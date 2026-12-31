"""Offline proof, fixture and deployment-boundary checks. CPython 3.12, Lean 4.19.0 Std."""
import argparse,os,sys,shutil,tempfile,zipfile,json,re,subprocess as sp
from pathlib import Path
sys.dont_write_bytecode=True
import observe,check as audit
from observe import dump,sha,check
ROOT=Path(__file__).resolve().parent
E=ROOT/'evidence'/'proof'
ADDED='Transient ShortTrace Reserve TransientCases CountTransfer Peak PairLab'.split()
def manifest():
    seen=set()
    for row in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h,key=row.split('  ',1);p=ROOT/key
        check(p.is_file() and p.resolve().is_relative_to(ROOT) and not p.is_symlink() and key not in seen and sha(p.read_bytes())==h,key)
        seen.add(key)
    check(seen=={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'},'inventory')
    print('SHA-256 inventory PASS:',len(seen),flush=True)
def modules():
    check(sha((ROOT/'parent.zip').read_bytes())=='9f04a3af61417f43a9470acf111910d35a2f2a202e45813bd4108f1a5bfd3f11','parent')
    ids=json.loads((ROOT/'ancestors.json').read_text())
    with zipfile.ZipFile(ROOT/'parent.zip') as z:
        check(len(ids)==75 and z.testzip() is None,'archive')
        for n in ids:
            check(z.read('RCC-Effect-Coverage/proof/'+n+'.lean')==(ROOT/'proof'/(n+'.lean')).read_bytes(),n)
    order=ids+ADDED
    check(len(set(order))==len(order)==82 and set(order)=={p.stem for p in (ROOT/'proof').glob('*.lean')},'module list')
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
    (b/'Dependencies.lean').write_text('import PairLab\n'+commands)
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
    check(len(new)==54,len(new))
    dump(log/'index.json',db)
    (b/'Types.lean').write_text('import PairLab\n'+''.join('#check '+k+'\n' for k in new))
    (log/'types.log').write_text(lean('-DwarningAsError=true','Types.lean'))
    for f in ['Reject.lean','Matrix.lean']:shutil.copyfile(ROOT/f,b/f)
    failures=lean('-DwarningAsError=true','Reject.lean',rc=1)
    lines=[int(v) for v in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",failures,re.M)]
    check(lines==list(range(3,50)) and failures.count('is false')==failures.count('error:')==47,'wrong negative failures')
    (log/'negative.log').write_text(failures)
    answer=dict(proof_modules=len(order),new_modules=len(ADDED),theorems=len(proofs),new_theorems=len(new),
        explicit=len(db),added_explicit=sum(x['new'] for x in db.values()),disallowed_dependencies=0,
        dependency_sha=sha(regular.encode()),single_source_sha=sha((b/'All.lean').read_bytes()),negative_controls=47)
    print('Proof checks',answer,flush=True)
    check(len(proofs)==640,'prior count')
    with zipfile.ZipFile(ROOT/'parent.zip') as z:
        old=json.loads(z.read('RCC-Effect-Coverage/evidence/proof/index.json'))
        prev={k:r for k,r in db.items() if not r['new']}
        check(set(old)==set(prev))
        for k in old:
            check(all(old[k][q]==prev[k][q] for q in ('file','line','kind','axioms')),k)
    check(not lean('-DwarningAsError=true','--run','Matrix.lean'))
    for f in ['graphs.csv','predicted.csv']:shutil.copyfile(b/f,log/f)
    grids=audit.exhaustive(b)
    src=E.parent/'first'
    trial=audit.test(src,b);second=audit.test(E.parent/'repeat',b)
    check(trial==second)
    changes=audit.alterations(src,b)
    print('Graph table:',grids,flush=True)
    print('Seven scenarios (events, credits, peak gap, after stop):',
       [(r['effects'],r['credits'],r['max_prefix_gap'],r['after_veto']) for r in trial],flush=True)
    print('Rejected altered copies:',len(changes),flush=True)
    dump(log/'summary.json',dict(formal=answer,graphs=grids,scenarios=trial,
       altered=changes,field='HOLD: conditional mathematics and a synchronized synthetic writer only'))
    if mac:
        for j in range(2):
            folder=b/('lab'+str(j))
            observe.capture(folder)
            check(audit.test(folder,b)==trial)
            for f in ('observations.csv','book.csv','final.csv'):
                check((folder/f).read_bytes()==(src/f).read_bytes(),f)
        print('PASS: two fresh Mac runs; barriers, booking and final images matched.',flush=True)
def main(record,mac):
    os.umask(0o077)
    if not record:manifest()
    with tempfile.TemporaryDirectory(prefix='transient-') as tmp:
        b=Path(tmp);log=E if record else b/'log';log.mkdir(mode=0o700)
        build(b,log,mac)
        if not record:
            check(sorted(p.name for p in log.iterdir())==sorted(p.name for p in E.iterdir()),'replay set')
            for f in log.iterdir():check(f.read_bytes()==(E/f.name).read_bytes(),f.name)
    if not record:manifest()
    print('PASS: specified graph model and trace only. Deployment HOLD.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',action='store_true',help='authoring only; refuses to replace packaged evidence')
    p.add_argument('--mac-lab',action='store_true',help='also compile the cooperative test fixture and run two fresh trials')
    args=p.parse_args()
    main(args.record,args.mac_lab)
