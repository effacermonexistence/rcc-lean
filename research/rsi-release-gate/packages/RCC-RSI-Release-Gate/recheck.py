"""Fresh Lean kernel build in a new directory. Requires lean 4.19.0 + Std, Python >=3.10.
By default verifies published results without modifying this package.
Use --record NEW_DIRECTORY for a distinct observation transcript.
"""
import argparse,datetime,hashlib,json,os,re,shutil,subprocess,sys,tempfile,zipfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
MODULES='Count Observation Collision Deadline Separation Physical Guard Triplet Interlock Planes Logic Retain Net Sequential Domains Upgrade Clock Closure StrictContact Inside EnvelopeGame Builder Desk Runs LastMile Useful Privacy Boundary Resilient Continuity System Anchor Allocation Handoff Catalog Drift Protected Restore Witness Capture Binding Refinement Latent HistoryBinding Horizon Frontier WitnessWindow DeviceCapture Fidelity Residual CutExample ActualBridge GrantTime EvidenceScope Release Assurance Lineage Service CaseStudy Burst Deployment'.split()
ARCHIVE='RCC-Implementation-Fidelity'
PARENT='1b411e531fb351d4083606c1bd6df40c0cdee3040c365acf6cb142e326f14b65'
def check(ok,msg):
    if not ok:raise RuntimeError(msg)
def h(b):return hashlib.sha256(b).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def inventory():
    db={};sources={}
    files={p.stem:p for p in (HERE/'proof').glob('*.lean')}
    check(set(files)==set(MODULES),'unexpected module set')
    for mod in MODULES:
        p=files[mod];name='proof/'+p.name
        sources[name]=h(p.read_bytes())
        s=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),p.read_text(),flags=re.S)
        check(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|partial|extern|implemented_by|opaque|run_tac|set_option)\b|^\s*#',s,re.M),name)
        ns=[]
        for line,v in enumerate(s.splitlines(),1):
            if v.startswith('namespace '):ns.append(v.split()[1])
            if v.startswith('end '):check(ns.pop()==v.split()[1],'namespace mismatch')
            m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|abbrev|inductive|structure) (\w+)',v)
            if m:
                ident='.'.join(ns+[m[2]])
                check(ident not in db,'duplicate '+ident)
                db[ident]=dict(module=mod,source=name,line=line,kind=m[1])
        check(not ns,'open namespace')
    return db,sources
def nested():
    p=HERE/'parent'/(ARCHIVE+'.zip')
    check(h(p.read_bytes())==PARENT,'parent bytes')
    with zipfile.ZipFile(p) as z:
        check(z.testzip() is None and len(set(z.namelist()))==len(z.namelist()),'ZIP check')
        def read(f):return z.read(ARCHIVE+'/'+f)
        rows=read('SHA256SUMS.txt').decode().splitlines()
        check(len(rows)==348,'parent payload count')
        for line in rows:
            digest,f=line.split('  ',1)
            check(digest==h(read(f)),f)
        for m in MODULES[:52]:
            name='proof/'+m+'.lean'
            check(read(name)==(HERE/name).read_bytes(),'changed ancestor')
        old=json.loads(read('logs/INDEX.json'))
        check(len(old)==859,'wrong parent index')
        return {4:read('logs/lean4.bin'),5:read('logs/lean5.bin')},old
def run(tmp,log):
    when=now()
    lean=shutil.which(os.environ.get('LEAN','lean'))
    check(lean,'lean not on PATH')
    env=os.environ.copy()
    env['LEAN_PATH']=str(tmp)
    env.pop('LEAN_SYSROOT',None)
    env.pop('LEAN_SRC_PATH',None)
    cmds=[]
    def invoke(name,args,expect_error=False):
        cp=subprocess.run([lean,*args],cwd=tmp,env=env,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,timeout=240)
        s=cp.stdout.decode()
        (log/(name+'.log')).write_text(s)
        cmds.append(dict(command=['lean',*args],returncode=cp.returncode,expected_rejection=expect_error))
        check(cp.returncode==1 if expect_error else cp.returncode==0,(name,s[:1200]))
        return s
    shutil.copyfile(HERE/'lean-toolchain',tmp/'lean-toolchain')
    version=invoke('version',['--version']).strip()
    check('version 4.19.0,' in version,version)
    print(version,flush=True)
    db,sources=inventory();rom,old=nested()
    sys.path.insert(0,str(HERE/'scripts'))
    import oracle,independent
    sources['scripts/oracle.py']=h((HERE/'scripts/oracle.py').read_bytes())
    for name in MODULES:
        shutil.copyfile(HERE/'proof'/(name+'.lean'),tmp/(name+'.lean'))
    for name in ['Tables','Reject','Matrix','Maps','Apply','Readback']:
        f=HERE/'controls'/(name+'.lean')
        shutil.copyfile(f,tmp/f.name);sources['controls/'+f.name]=h(f.read_bytes())
    flags=['-DwarningAsError=true']
    for name in MODULES:
        check(not (tmp/(name+'.olean')).exists(),name+' stale olean')
        invoke(name,flags+['-o',name+'.olean',name+'.lean'])
        check((tmp/(name+'.olean')).stat().st_size>0,name)
        print('Built',name,flush=True)
    imp=''.join('import '+m+'\n' for m in MODULES)
    def inspect(label,body):
        path=tmp/(label+'.lean')
        path.write_text(imp+body)
        shutil.copyfile(path,log/path.name)
        return invoke(label,flags+[path.name])
    scan=inspect('Dependencies',''.join('#print axioms '+n+'\n' for n in db))
    lines=scan.splitlines()
    check(len(lines)==len(db),(len(lines),len(db),lines[:6]))
    for (ident,meta),s in zip(db.items(),lines):
        start="'"+ident+"' "
        check(s.startswith(start),s)
        tail=s[len(start):]
        if tail=='does not depend on any axioms':ax=[]
        else:
            m=re.fullmatch(r'depends on axioms: \[(.*)\]',tail)
            check(m,s);ax=sorted(m[1].split(', '))
        check(set(ax)<={'propext','Classical.choice','Quot.sound'},(ident,ax))
        meta['axioms']=ax
    th=[n for n,m in db.items() if m['kind'] in ('theorem','lemma')]
    check(len(th)==474,'theorem set changed')
    check(all(db[k]==v for k,v in old.items()),'ancestor changed')
    inherited=[n for n in th if n in old]
    check(len(inherited)==419,'overlap')
    inspect('Types',''.join('#check '+n+'\n' for n in th))
    errors=invoke('Reject',flags+['Reject.lean'],True)
    bad=[int(k) for k in re.findall(r"^Reject\.lean:(\d+):\d+: error: tactic 'decide' proved that the proposition",errors,re.M)]
    check(bad==[*range(4,80),*range(81,106)] and errors.count('error:')==101 and errors.count('is false')==101,errors[:1100])
    invoke('Tables',flags+['--run','Tables.lean'])
    hashes={}
    for j in (4,5):
        p=tmp/('lean%d.bin'%j)
        data=p.read_bytes()
        check(len(data)==131072 and data==rom[j],('table difference',j))
        hashes[str(j)]=h(data);shutil.copyfile(p,log/p.name)
    trace=invoke('Matrix',flags+['--run','Matrix.lean'])
    tab=(tmp/'matrix.bin').read_bytes()
    matrix=oracle.verify(tab,trace)
    check(len(tab)==18432 and matrix['emitted']==12,'unexpected positive service')
    (log/'matrix.bin').write_bytes(tab)
    (log/'Matrix.json').write_text(json.dumps(matrix,indent=2)+'\n')
    invoke('Maps',flags+['--run','Maps.lean'])
    maps=independent.verify(tmp)
    for stem in maps:shutil.copyfile(tmp/(stem+'.bin'),log/(stem+'.bin'))
    (log/'MapCheck.json').write_text(json.dumps(maps,indent=2)+'\n')
    fixture=independent.lab(HERE/'evidence/mac',HERE)
    sources['scripts/independent.py']=h((HERE/'scripts/independent.py').read_bytes())
    (tmp/'work').write_bytes(b'W'+bytes(range(16)))
    (tmp/'sink').write_bytes(b'S')
    event=invoke('Apply',flags+['--run','Apply.lean'])
    lab=json.loads((HERE/'evidence/mac/capture.json').read_text())
    check((tmp/'sink').read_bytes()==b'S)' and event.strip()==lab['trials']['confined-A']['lean_receipt'],'decision replay')
    sys.path.insert(0,str(HERE/'lab'))
    import verify_capture
    invoke('Readback',flags+['--run','Readback.lean'])
    payload=(tmp/'observed.bin').read_bytes()
    (log/'observed.bin').write_bytes(payload)
    cross=verify_capture.run(HERE/'evidence',payload)
    neg=verify_capture.adverse(payload)
    check(len(neg)==11,'negative controls')
    (log/'telemetry.json').write_text(json.dumps(dict(cross=cross,rejected=neg),indent=2)+'\n')
    for sf in ('capture.py','native.c','metal.m','device.metal','gpu.py','evidence.py','gpubinding.py','verify_capture.py'):
        sources['lab/'+sf]=h((HERE/'lab'/sf).read_bytes())
    entry=HERE/'gate/Decide.lean'
    sources['gate/Decide.lean']=h(entry.read_bytes())
    shutil.copyfile(entry,tmp/'Decide.lean')
    invoke('Decide',flags+['Decide.lean'])
    stats=dict(cross=cross,rejected_evidence=len(neg),maps=maps,fixture=fixture,matrix=matrix,inherited=len(inherited),added=len(th)-len(inherited),proof_modules=len(MODULES),theorems=len(th),audited_explicit_declarations=len(db),
        theorems_without_axioms=sum(not db[n]['axioms'] for n in th),forbidden_dependencies=0,
        rejected_assertions=len(bad),table_rows_per_setting=65536,table_sha256=hashes,
        parent_sha256=PARENT,sources=sources)
    for name,data in [('INDEX',db),('SUMMARY',stats),('RECEIPT',dict(start=when,end=now(),lean=version,commands=cmds))]:
        (log/(name+'.json')).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
    print({k:v for k,v in stats.items() if k!='sources'},flush=True)
    return stats,db
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--record',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='rcc-lean-') as w:
        tmp=Path(w)
        log=a.record.resolve() if a.record else tmp/'fresh'
        log.mkdir(mode=0o700,exist_ok=False)
        stats,db=run(tmp,log)
        if not a.record:
            check(stats==json.loads((HERE/'logs/SUMMARY.json').read_text()),'summary mismatch')
            check(db==json.loads((HERE/'logs/INDEX.json').read_text()),'declaration mismatch')
            print('Fresh build matches the frozen declaration and axiom index.')
if __name__=='__main__':main()
