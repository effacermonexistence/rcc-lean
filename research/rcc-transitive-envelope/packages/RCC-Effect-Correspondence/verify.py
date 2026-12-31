"""Rebuild in an empty directory, audit both recorded trials, optionally run a new native pair.
No service, credentials, packages, external devices or network required after setup."""
from pathlib import Path
import hashlib,os,sys,json,re,zipfile,shutil,tempfile,subprocess as sp,collections,argparse
sys.dont_write_bytecode=True
from observe import audit,observe,check,h,write,root
from jitter_grid import grid
import metal_lab
new=['Aperture','Finality','BridgeAll','Enforced','Bench','TraceCheck','ScopeLaw','Jitter']
def load(p):return json.loads(p.read_text())
def inventory():
    seen=set()
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        val,name=line.split('  ',1);p=root/name
        check(p.is_file() and p.resolve().is_relative_to(root) and not p.is_symlink() and name not in seen and h(p.read_bytes())==val,name)
        seen.add(name)
    check(seen=={str(f.relative_to(root)) for f in root.rglob('*') if f.is_file() and f.name!='SHA256SUMS.txt'},'coverage')
    print(len(seen),'inventory hashes OK',flush=True)

def frozen():
    parent=root/'continuity.zip'
    check(h(parent.read_bytes())=='bb2e65bffc38c02ca9d825ebfa48cfabb50a40b62dc7b2e3f93943880517e440','old proof bytes')
    prior=load(root/'ancestors.json')
    check(len(prior)==36 and set(new).isdisjoint(prior))
    check({p.stem for p in (root/'proof').glob('*.lean')}==set(new)|set(prior),'module list')
    with zipfile.ZipFile(parent) as z:
        check(z.testzip() is None)
        for module,v in prior.items():
            p=root/'proof'/(module+'.lean')
            check(h(p.read_bytes())==v['sha256'],p.name)
            if v['origin']=='RCC-Trip-Continuity':
                check(p.read_bytes()==z.read('RCC-Trip-Continuity/proof/'+p.name))
    return list(prior)+new

def compile_all(b,log):
    env=dict(os.environ,LEAN_PATH=str(b));env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
    shutil.copyfile(root/'lean-toolchain',b/'lean-toolchain')
    def lean(*args,reject=False):
        c=sp.run(['lean',*args],cwd=b,env=env,capture_output=True,timeout=240)
        msg=(c.stdout+c.stderr).decode()
        check(c.returncode==int(reject),(args,c.returncode,msg[:740]))
        return msg
    ver=lean('--version').strip();check('version 4.19.0,' in ver,ver)
    print(ver,flush=True)
    names={};joined='import Std\n'
    mods=frozen()
    for mod in mods:
        path=root/'proof'/(mod+'.lean')
        s=path.read_text()
        check(not (b/(mod+'.olean')).exists())
        shutil.copyfile(path,b/path.name)
        check(lean('-DwarningAsError=true','-o',mod+'.olean',path.name)=='',mod)
        joined+='\n'+re.sub(r'^import .*$','',s,flags=re.M)+'\n'
        src=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s,flags=re.S)
        check(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|extern|partial|set_option|run_tac|implemented_by|opaque)\b|^\s*#',src,re.M),mod)
        ns=[]
        for ln,text in enumerate(src.splitlines(),1):
            if text.startswith('namespace '):ns.append(text.split()[1])
            if text.startswith('end '):check(ns.pop()==text.split()[1])
            token=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|abbrev|inductive) (\w+)',text)
            if token:
                id='.'.join(ns+[token[2]])
                check(id not in names,id)
                names[id]=dict(file='proof/'+path.name,line=ln,kind=token[1],added=mod in new)
        check(not ns)
    tests=''.join('#print axioms '+i+'\n' for i in names)
    (b/'Audit.lean').write_text('import Jitter\n'+tests)
    dep=lean('-DwarningAsError=true','Audit.lean')
    (b/'Aggregate.lean').write_text(joined+tests)
    strict=lean('--trust=0','-DwarningAsError=true','Aggregate.lean')
    check(strict==dep and len(dep.splitlines())==len(names),'proof dependency mismatch')
    for (n,v),s in zip(names.items(),dep.splitlines()):
        check(s.startswith("'"+n+"' "),n)
        if s.endswith('does not depend on any axioms'):ax=[]
        else:
            m=re.search(r'depends on axioms: \[(.*)\]$',s)
            check(m,n);ax=m[1].split(', ')
        check(set(ax)<={'Classical.choice','Quot.sound','propext'},n)
        v['axioms']=ax
    th=[x for x,v in names.items() if v['kind'] in ['theorem','lemma']]
    recent=[i for i in th if names[i]['added']]
    check(len(recent)==47,(len(recent),recent))
    (log/'axioms.txt').write_text(dep)
    write(log/'index.json',names)
    (b/'Types.lean').write_text('import Jitter\n'+''.join('#check '+i+'\n' for i in recent))
    (log/'types.txt').write_text(lean('-DwarningAsError=true','Types.lean'))
    for fn in ('Emit.lean','Check.lean','Reject.lean'):shutil.copyfile(root/fn,b/fn)
    reject=lean('-DwarningAsError=true','Reject.lean',reject=True)
    check(list(map(int,re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",reject,re.M)))==list(range(3,28))
          and reject.count('error:')==reject.count('is false')==25,'not the intended rejections')
    (log/'rejected.txt').write_text(reject)
    check(lean('-DwarningAsError=true','--run','Emit.lean')=='','reference output')
    for f in ['lean.csv','state.csv']:shutil.copyfile(b/f,log/f)
    stats=dict(modules=len(mods),strict_source=h((b/'Aggregate.lean').read_bytes()),
         dependencies=h(dep.encode()),explicit_declarations=len(names),theorems=len(th),
         new_statements=len(recent),new_explicit=sum(v['added'] for v in names.values()),
         rejected=25,nonstandard_axioms=0)
    print('Lean',stats,flush=True)
    return lean,stats

def compare(b,log,trials,lean):
    ref=(log/'lean.csv').read_bytes()
    state=(log/'state.csv').read_bytes()
    rows=ref.splitlines(keepends=True)
    check(len(rows)==2104 and len(state.splitlines())==6144)
    def key(x):return tuple(int(z) for z in x.split(b',')[:2])
    labels=[key(x) for x in rows]
    check(labels==sorted(set(labels)),'nonunique slot')
    base=dict(zip(labels,rows))
    setRows=set(rows)
    hits=collections.Counter(a for a,i in labels)
    check(len(hits)==512 and max(hits.values())<=6)
    active=[r for r in state.splitlines() if r.endswith(b',1')]
    check([key(x) for x in active]==labels)
    reports=[]
    for p in trials:
        tests=audit(p)
        out=(p/'fresh/effects.csv').read_bytes()
        snap=(p/'fresh/state.csv').read_bytes()
        stale=(p/'stale/effects.csv').read_bytes()
        check(out==ref and snap==state,'real endpoint does not match reference')
        excess=[x for x in stale.splitlines(keepends=True) if x not in setRows]
        check(len(excess)==32 and all(key(x)==(16*i+13,3) for i,x in enumerate(excess)),'late veto mismatch')
        check(b''.join(x for x in stale.splitlines(keepends=True) if x in setRows)==ref,'stale branch also changed others')
        check(len(stale.splitlines())==2136)
        reports.append(dict(observer=tests,slot_rows=len(snap.splitlines()),records=len(rows),
            exact_bytes=len(out),exact_sha256=h(out),record_disagreements=0,state_disagreements=0,
            excess_on_cached_control=len(excess)))
    check(len(reports)==2)
    alt=rows.copy();alt[0],alt[1]=alt[1],alt[0]
    dat=[('host1',(trials[0]/'fresh/effects.csv').read_bytes(),'MATCH 2104'),
         ('host2',(trials[1]/'fresh/effects.csv').read_bytes(),'MATCH 2104'),
         ('actual_stale',(trials[0]/'stale/effects.csv').read_bytes(),'DIFFERENT'),
         ('missing',b''.join(rows[1:]),'DIFFERENT'),
         ('duplicate',rows[0]+ref,'DIFFERENT'),
         ('order',b''.join(alt),'DIFFERENT'),
         ('payload',ref.replace(b',11,1,7,',b',11,99,7,',1),'DIFFERENT'),
         ('replace_same_count',rows[1]+b''.join(rows[1:]),'DIFFERENT'),
         ('malformed',ref[:-1],'INVALID'),
         ('forbidden_kind',ref.replace(b'0,1,0,',b'0,1,3,',1),'INVALID')]
    for i,(label,blob,_) in enumerate(dat):
        (b/f'input{i}.csv').write_bytes(blob)
    out=lean('-DwarningAsError=true','--run','Check.lean').splitlines()
    check(out==[x[2] for x in dat],out)
    checks={k:dict(bytes=len(v),sha256=h(v),observed=u) for (k,v,_),u in zip(dat,out)}
    print('Actual streams: 2 x 2104 rows; negative log checks:',len(checks)-2,flush=True)
    return dict(per_trial=reports,log_checks=checks,independent_fixtures=len(hits))
def main(record,hardware):
    os.umask(0o077)
    if not record:
        inventory()
        sp.run([sys.executable,'-B','field_test.py'],cwd=root,check=True,timeout=40)
    with tempfile.TemporaryDirectory(prefix='rcc-compare-') as td:
        b=Path(td);log=b/'prooflog';log.mkdir()
        lean,stats=compile_all(b,log)
        samples=[root/'evidence'/('host'+str(i)) for i in (1,2)]
        paired=compare(b,log,samples,lean)
        devices=[root/'evidence'/('gpu'+str(i)) for i in (1,2)]
        gpu=[metal_lab.audit(g,c,log) for g,c in zip(devices,samples)]
        check(gpu[0]==gpu[1] and gpu[0]==load(root/'evidence/metal.json'),'GPU archived results')
        print('Metal paired streams matched all CPU rows and reference in the fresh mode:',gpu[0],flush=True)
        sim=grid()
        if hardware:
            fresh=[b/('trial'+str(i)) for i in (1,2)]
            for f in fresh:observe(f)
            check(compare(b,log,fresh,lean)==paired,'new pair')
            for k,d in zip(samples,fresh):
                for x in k.rglob('*'):
                    if x.is_file() and x.name!='capture.json':
                        check(x.read_bytes()==(d/x.relative_to(k)).read_bytes(),str(x))
            for i,ref in enumerate(devices):
                f=b/('gpu'+str(i));metal_lab.run(f)
                check(metal_lab.audit(f,fresh[i],log)==gpu[i],'fresh GPU')
                for src in ref.iterdir():
                    if src.name!='capture.json':check(src.read_bytes()==(f/src.name).read_bytes(),src.name)
            print('Two new GPU trial pairs matched all stored input, output and table bytes.',flush=True)
            print('Two fresh native trials recovered all original data files. Clocks and binary identity are per trial.',flush=True)
        write(log/'summary.json',dict(lean=stats,paired=paired,jitter=sim,
            verdict='EXACT_RECORDED_FILE_TRACE_ONLY',field='HOLD',physical_certificate=False))
        print('Timing model:',sim)
        gold=root/'evidence/proof'
        if record:shutil.copytree(log,gold)
        else:
            check(sorted(x.name for x in log.iterdir())==sorted(x.name for x in gold.iterdir()))
            for x in log.iterdir():check(x.read_bytes()==(gold/x.name).read_bytes(),x.name)
    if not record:inventory()
    print('PASS bounded laboratory comparison. No field authority.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--record',action='store_true',help='development only, new absent proof-log directory')
    ap.add_argument('--mac-lab',action='store_true',help='run two additional temporary native trials')
    args=ap.parse_args()
    main(args.record,args.mac_lab)
