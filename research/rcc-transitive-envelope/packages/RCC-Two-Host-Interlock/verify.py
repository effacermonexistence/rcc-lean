"""Lean reference and bounded, offline implementation checks. Field = HOLD."""
from pathlib import Path
import json,sys,os,re,zipfile,tempfile,subprocess as sp,shutil,argparse
sys.dont_write_bytecode=True
import stimuli,lab
from interlock import check,sha,canon,csv
from inspect_receipt import inspect,result_ref
from build_probe import pack
root=Path(__file__).resolve().parent
ev=root/'evidence'
recent=['OwnerLock','Partition','Handoff','Transfer','Examples','Adequacy']
def write(p,d):p.write_text(json.dumps(d,indent=2)+'\n')
def inventory():
    seen=set()
    for r in (root/'SHA256SUMS.txt').read_text().splitlines():
        digest,k=r.split('  ',1);q=root/k
        check(q.is_file() and not q.is_symlink() and q.resolve().is_relative_to(root) and k not in seen and sha(q.read_bytes())==digest,k)
        seen.add(k)
    check(seen=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'})
    print('Delivery inventory matched:',len(seen),flush=True)
def compile_all(b,d):
    ancestors=json.loads((root/'ancestors.json').read_text())
    check(len(ancestors)==38 and set(ancestors).isdisjoint(recent))
    check(sha((root/'parent.zip').read_bytes())=='6354916f989bbb71de81d7b06f5035286e60764a433cc3e54696d195f5064647','parent')
    with zipfile.ZipFile(root/'parent.zip') as a:
        check(a.testzip() is None,'prior')
        for n in ancestors:check((root/'proof'/(n+'.lean')).read_bytes()==a.read('RCC-Effect-Correspondence/proof/'+n+'.lean'),n)
    env=dict(os.environ,LEAN_PATH=str(b.resolve()));env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
    shutil.copyfile(root/'lean-toolchain',b/'lean-toolchain')
    def lean(*cmd,rc=0):
        q=sp.run(['lean',*cmd],cwd=b,env=env,capture_output=True,timeout=200)
        txt=(q.stdout+q.stderr).decode()
        check(q.returncode==rc,(cmd,q.returncode,txt[:540]));return txt
    ver=lean('--version').strip()
    check('version 4.19.0,' in ver,ver);print(ver,flush=True)
    names={};merged='import Std\n'
    allmods=ancestors+recent
    check(set(allmods)=={p.stem for p in (root/'proof').glob('*.lean')})
    for n in allmods:
        f=root/'proof'/(n+'.lean')
        shutil.copyfile(f,b/f.name)
        check(not (b/(n+'.olean')).exists())
        check(lean('-DwarningAsError=true','-o',n+'.olean',f.name)=='',n)
        text=f.read_text();merged+='\n'+re.sub(r'^import .*$','',text,flags=re.M)+'\n'
        src=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),text,flags=re.S)
        check(not re.search(r'\b(sorry|admit|unsafe|axiom|sorryAx|native_decide|opaque|set_option|partial|implemented_by|extern|run_tac)\b|^\s*#',src,re.M),n)
        namespace=[]
        for l,r in enumerate(src.splitlines(),1):
            if r.startswith('namespace '):namespace.append(r.split()[1])
            if r.startswith('end '):check(namespace.pop()==r.split()[1],r)
            m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|abbrev|inductive) (\w+)',r)
            if m:
                k='.'.join(namespace+[m[2]]);check(k not in names,k)
                names[k]=dict(file='proof/'+n+'.lean',line=l,kind=m[1],new=n in recent)
        check(not namespace,n)
    tests=''.join('#print axioms '+n+'\n' for n in names)
    (b/'Audit.lean').write_text('import Adequacy\n'+tests)
    (b/'All.lean').write_text(merged+tests)
    log=lean('-DwarningAsError=true','Audit.lean')
    strict=lean('--trust=0','-j2','-DwarningAsError=true','All.lean')
    check(log==strict and len(log.splitlines())==len(names),'strict mismatch')
    th=[];fresh=[]
    for (n,v),l in zip(names.items(),log.splitlines()):
        check(l.startswith("'"+n+"' "),n)
        if l.endswith('does not depend on any axioms'):ax=[]
        else:
            m=re.search(r'depends on axioms: \[(.*)\]$',l);check(m,n)
            ax=m[1].split(', ')
        check(set(ax)<={'Classical.choice','Quot.sound','propext'},n)
        v['axioms']=ax
        if v['kind'] in ('theorem','lemma'):
            th.append(n)
            if v['new']:fresh.append(n)
    check(len(fresh)==40,(len(fresh),fresh))
    write(d/'index.json',names);(d/'axioms.log').write_text(log)
    (b/'Types.lean').write_text('import Adequacy\n'+''.join('#check '+n+'\n' for n in fresh))
    (d/'types.log').write_text(lean('-DwarningAsError=true','Types.lean'))
    for f in ('Grid.lean','Reject.lean'):shutil.copyfile(root/f,b/f)
    r=lean('-DwarningAsError=true','Reject.lean',rc=1)
    check(list(map(int,re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",r,re.M)))==list(range(3,20)) and r.count('is false')==r.count('error:')==17,'negative assertions')
    (d/'negative.log').write_text(r)
    result=dict(modules=len(allmods),explicit=len(names),all_theorems=len(th),added_theorems=len(fresh),
                forbidden_axioms=0,rejections=17,strict_source=sha((b/'All.lean').read_bytes()),strict_dependencies=sha(log.encode()))
    print(result,flush=True);return lean,result

def reference(lean,b,table):
    (b/'events.csv').write_bytes(table)
    (b/'reference.csv').unlink(missing_ok=True)
    check(lean('-DwarningAsError=true','--run','Grid.lean')=='','emit')
    return (b/'reference.csv').read_bytes()

def mutations(tmp,proof):
    good=ev/'local1.zip'
    with zipfile.ZipFile(good) as z:base={p:z.read(p) for p in z.namelist()}
    results=[]
    for name in ['swap','skip','alter','repeat','old_run','bad_metadata','empty','bad_state']:
        a=dict(base);x=a['readback.csv'].splitlines(keepends=True);binding=json.loads(a['binding.json'])
        if name=='swap':x[0],x[1]=x[1],x[0]
        if name=='skip':x.pop()
        if name=='alter':x[0]=b'0,3,1,1,999,0\n'
        if name=='repeat':x[1]=x[0]
        if name=='empty':x=[]
        if name=='old_run':binding['run_id']='old'
        if name=='bad_metadata':a['metadata.json']=canon(dict(json.loads(a['metadata.json']),reports=1))
        if name=='bad_state':a['state.csv']=a['state.csv'][1:]
        a['readback.csv']=b''.join(x)
        binding['outputs']={k:sha(v) for k,v in a.items() if k!='binding.json'}
        a['binding.json']=canon(binding)
        dst=tmp/(name+'.zip')
        with zipfile.ZipFile(dst,'x') as f:
            for k,v in a.items():f.writestr(k,v)
        try:inspect(dst,proof)
        except (RuntimeError,ValueError):results.append(name)
        else:raise ValueError(name)
    try:inspect(good,proof,True)
    except RuntimeError:results.append('air_is_not_pro')
    else:raise ValueError('false host')
    return results

def timing(folder,lean,b):
    measured=lab.audit(folder)
    table=reference(lean,b,(folder/'timed-input.csv').read_bytes())
    check(table==(folder/'timed-state.csv').read_bytes(),'clocked implementation')
    check(result_ref(table)==(folder/'timed-readback.csv').read_bytes(),'timed readback')
    return measured,table

def run(record,native):
    os.umask(0o077)
    if not record:inventory()
    with tempfile.TemporaryDirectory(prefix='rcc-probe-proof-') as tmp:
        t=Path(tmp);b=t/'build';b.mkdir();d=t/'proof';d.mkdir()
        lean,result=compile_all(b,d)
        air=(ev/'air.json').read_bytes()
        check(air==sp.check_output([sys.executable,'-B',root/'stimuli.py'],timeout=15))
        seq=stimuli.csv(stimuli.events(json.loads(air)))
        check(seq==(ev/'events.csv').read_bytes())
        probe=root/'RCC-Pro-Trial.pyz'
        with zipfile.ZipFile(probe) as z:req=json.loads(z.read('request.json'))
        check(req['air_sha256']==sha(air))
        pack(t/'built.pyz',req,air)
        check((t/'built.pyz').read_bytes()==probe.read_bytes(),'receiver reproduction')
        (d/'reference.csv').write_bytes(reference(lean,b,seq))
        with zipfile.ZipFile(ev/'local1.zip') as z:loop=z.read('loop-input.csv')
        (d/'loop-input.csv').write_bytes(loop)
        (d/'loop-reference.csv').write_bytes(reference(lean,b,loop))
        one=inspect(ev/'local1.zip',d);two=inspect(ev/'local2.zip',d);check(one==two)
        check(one['actual_device_role']=='LOCAL_OR_UNVERIFIED')
        bad=mutations(t,d);check(len(bad)==9)
        measured,timed=timing(ev/'timed',lean,b)
        (d/'timed-reference.csv').write_bytes(timed)
        print('Readback',one,'negative receipt tests:',len(bad),'clock',measured,flush=True)
        if native:
            review=t/'air-only';review.mkdir()
            shutil.copyfile(probe,review/probe.name)
            sp.run([sys.executable,'-IB',str(review/probe.name)],cwd=review,check=True,timeout=120,capture_output=True)
            got,=review.glob('RCC-Receipt*.zip')
            replica=inspect(got,d)
            check(all(replica[k]==one[k] for k in one if k!='actual_device_role'))
            lab.lab(t/'live')
            check(timing(t/'live',lean,b)[0]==measured,'live timer changes')
            print('Replayed receiver + fresh timed events checked against Lean. One computer only.',flush=True)
        write(d/'summary.json',dict(formal=result,repeated_runs=2,per_run=one,negative_receipts=bad,monotonic=measured,
           pro_executed=False,field='HOLD',frontier_evaluation=False))
        if record:shutil.copytree(d,ev/'proof')
        else:
            check(sorted(p.name for p in d.iterdir())==sorted(p.name for p in (ev/'proof').iterdir()))
            for p in d.iterdir():check(p.read_bytes()==(ev/'proof'/p.name).read_bytes(),p.name)
    if not record:inventory()
    print('PASS: formal contract + approved finite laboratory trace scope only.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--record',action='store_true');ap.add_argument('--mac-lab',action='store_true')
    args=ap.parse_args();run(args.record,args.mac_lab)
