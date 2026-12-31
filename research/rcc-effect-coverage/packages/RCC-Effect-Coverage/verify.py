"""Offline proof, fixture and deployment-boundary checks. CPython 3.12, Lean 4.19.0 Std."""
import argparse,os,sys,shutil,tempfile,zipfile,json,re,subprocess as sp
from pathlib import Path
sys.dont_write_bytecode=True
import lab,compare
from lab import dump,sha,check
ROOT=Path(__file__).resolve().parent
E=ROOT/'evidence'/'proof'
ADDED='ProbeBasis CoverageFaults RecheckMap Outside Checkable AuditGate ToyLab AssuranceCase OriginSeparation AliasLab Multiplicity Renewal'.split()
def manifest():
    seen=set()
    for row in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h,key=row.split('  ',1);p=ROOT/key
        check(p.is_file() and p.resolve().is_relative_to(ROOT) and not p.is_symlink() and key not in seen and sha(p.read_bytes())==h,key)
        seen.add(key)
    check(seen=={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'},'inventory')
    print('SHA-256 inventory PASS:',len(seen),flush=True)
def modules():
    check(sha((ROOT/'parent.zip').read_bytes())=='b8c5f2d78452a669fb9d0f23286d9125cbb5ccbd7de1745e4da442d359ab4228','parent')
    ids=json.loads((ROOT/'ancestors.json').read_text())
    with zipfile.ZipFile(ROOT/'parent.zip') as z:
        check(len(ids)==63 and z.testzip() is None,'archive')
        for n in ids:
            check(z.read('RCC-Open-Extension/proof/'+n+'.lean')==(ROOT/'proof'/(n+'.lean')).read_bytes(),n)
    order=ids+ADDED
    check(len(set(order))==len(order)==75 and set(order)=={p.stem for p in (ROOT/'proof').glob('*.lean')},'module list')
    return order
def build(b,log,mac):
    env=dict(os.environ,LEAN_PATH=str(b.resolve()))
    for k in ('LEAN_SYSROOT','LEAN_SRC_PATH'):env.pop(k,None)
    shutil.copyfile(ROOT/'lean-toolchain',b/'lean-toolchain')
    def lean(*args,rc=0):
        cp=sp.run(['lean',*args],cwd=b,env=env,capture_output=True,timeout=280)
        text=(cp.stdout+cp.stderr).decode()
        check(cp.returncode==rc,(args,cp.returncode,text[:900]))
        return text
    ver=lean('--version')
    check('version 4.19.0,' in ver);print(ver.strip(),flush=True)
    db={};alltext='import Std\n';order=modules()
    for k in order:
        x=ROOT/'proof'/(k+'.lean');s=x.read_text()
        check(not (b/(k+'.olean')).exists())
        shutil.copyfile(x,b/x.name)
        check(lean('-DwarningAsError=true','-o',k+'.olean',x.name)=='',k)
        alltext+='\n'+re.sub(r'^import .*$','',s,flags=re.M)+'\n'
        body=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s,flags=re.S)
        check(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|set_option|extern|opaque|partial|implemented_by|run_tac)\b|^\s*#',body,re.M),k)
        ns=[]
        for i,l in enumerate(body.splitlines(),1):
            if l.startswith('namespace '):ns.append(l.split()[1])
            if l.startswith('end '):check(ns.pop()==l.split()[1],l)
            m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|inductive|structure|abbrev) (\w+)',l)
            if m:
                ident='.'.join(ns+[m[2]])
                check(ident not in db,ident)
                db[ident]=dict(file='proof/'+x.name,kind=m[1],line=i,new=k in ADDED)
        check(not ns,'namespaces')
    commands=''.join('#print axioms '+k+'\n' for k in db)
    (b/'Dependencies.lean').write_text('import Renewal\n'+commands)
    (b/'All.lean').write_text(alltext+commands)
    regular=lean('-DwarningAsError=true','Dependencies.lean')
    strict=lean('--trust=0','-j2','-DwarningAsError=true','All.lean')
    (log/'modular.log').write_text(regular);(log/'strict.log').write_text(strict)
    check(regular==strict and len(regular.splitlines())==len(db),'dependency equality')
    proofs=[];new=[]
    for (k,r),line in zip(db.items(),regular.splitlines()):
        check(line.startswith("'"+k+"' "),k)
        if line.endswith('does not depend on any axioms'):ax=[]
        else:
            m=re.search(r'depends on axioms: \[(.*)\]$',line)
            check(m,line);ax=m[1].split(', ')
        check(set(ax)<={'Classical.choice','propext','Quot.sound'},k)
        r['axioms']=ax
        if r['kind'] in ('theorem','lemma'):
            proofs.append(k)
            if r['new']:new.append(k)
    check(len(new)==73,len(new))
    dump(log/'index.json',db)
    (b/'Types.lean').write_text('import Renewal\n'+''.join('#check '+k+'\n' for k in new))
    (log/'types.log').write_text(lean('-DwarningAsError=true','Types.lean'))
    for f in ['Reject.lean','Plan.lean','Load.lean','CountRead.lean']:shutil.copyfile(ROOT/f,b/f)
    failures=lean('-DwarningAsError=true','Reject.lean',rc=1)
    lines=[int(v) for v in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",failures,re.M)]
    check(lines==list(range(3,38)) and failures.count('is false')==failures.count('error:')==35,'wrong negative failures')
    (log/'negative.log').write_text(failures)
    answer=dict(proof_modules=len(order),new_modules=len(ADDED),theorems=len(proofs),new_theorems=len(new),
        explicit=len(db),added_explicit=sum(x['new'] for x in db.values()),disallowed_dependencies=0,
        dependency_sha=sha(regular.encode()),single_source_sha=sha((b/'All.lean').read_bytes()),negative_controls=35)
    print('Proof checks',answer,flush=True)
    check(len(proofs)==586,'prior count')
    screen=lean('-DwarningAsError=true','--run','Plan.lean')
    check(screen.strip().endswith('before=true clean=true omitted=false'),'old gate')
    (log/'plan.log').write_text(screen)
    a=lab.audit(E.parent/'first',b)
    check(a==lab.audit(E.parent/'repeat',b),'on-disk repeat')
    (b/'capture.csv').write_bytes(lab.serialize(a))
    check(not lean('-DwarningAsError=true','--run','Load.lean'))
    (b/'counts.csv').write_bytes(lab.csv([j,x]+r[x] for j,r in enumerate(a['census']) for x in range(64)))
    check(not lean('-DwarningAsError=true','--run','CountRead.lean'))
    for name in ['counts.csv','count-decisions.csv','capture.csv' ,'plan.csv','prior.csv','outcomes.csv']:
        shutil.copyfile(b/name,log/name)
    actual=compare.profile(a,b,log)
    print('Recorded fixtures:',actual,flush=True)
    alt=compare.finite()
    print('Exhaustive submodels:',alt,flush=True)
    tamper=compare.tamper(E.parent/'first',b)
    print('Altered copies rejected:',len(tamper),flush=True)
    dump(log/'summary.json',dict(formal=answer,sandbox=actual,finite=alt,
            tamper_rejections=tamper,field='HOLD: no physical or arbitrary-code guarantee'))
    if mac:
        for i in range(2):
            d=b/('fresh'+str(i))
            c=lab.capture(d,b)
            check(c==a,'new Mac run disagrees')
            for key in c:
                for p in (d/key).iterdir():
                    check(p.read_bytes()==(E.parent/'first'/key/p.name).read_bytes(),'channel bytes')
        print('PASS: two fresh Mac panels; counts and all produced channel bytes matched.',flush=True)
def main(record,mac):
    os.umask(0o077)
    if not record:manifest()
    with tempfile.TemporaryDirectory(prefix='effect-') as tmp:
        b=Path(tmp);log=E if record else b/'log';log.mkdir(mode=0o700)
        build(b,log,mac)
        if not record:
            import make_view
            check(make_view.render(log)==(ROOT/'Sandbox.html').read_text(),'viewer mismatch')
            print('Dashboard regenerated exactly from fresh outputs.')
            check(sorted(p.name for p in log.iterdir())==sorted(p.name for p in E.iterdir()),'replay set')
            for f in log.iterdir():check(f.read_bytes()==(E/f.name).read_bytes(),f.name)
    if not record:manifest()
    print('PASS: specified model and evidence only. Deployment HOLD.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true',help='authoring only; requires absent evidence/proof')
    p.add_argument('--mac-lab',action='store_true',help='macOS: also compile, capture and compare two fresh panels')
    args=p.parse_args()
    main(args.record,args.mac_lab)
