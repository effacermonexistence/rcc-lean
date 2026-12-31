"""Offline proof, fixture and deployment-boundary checks. CPython 3.12, Lean 4.19.0 Std."""
import argparse,os,sys,shutil,tempfile,zipfile,json,re,subprocess as sp
from pathlib import Path
sys.dont_write_bytecode=True
import matrix,router,scenarios,host,terminal
from matrix import dump,sha,check
ROOT=Path(__file__).resolve().parent
E=ROOT/'evidence'
ADDED='Ingredients CarryScope PolicyFrontier Router Confinement VersionGate UpgradeLink FixtureMap DenseEval AtReceiver TerminalFence'.split()
def manifest():
    seen=set()
    for row in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        h,key=row.split('  ',1);p=ROOT/key
        check(p.is_file() and p.resolve().is_relative_to(ROOT) and not p.is_symlink() and key not in seen and sha(p.read_bytes())==h,key)
        seen.add(key)
    check(seen=={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'},'inventory')
    print('SHA-256 inventory PASS:',len(seen),flush=True)
def modules():
    check(sha((ROOT/'parent.zip').read_bytes())=='a148d08f3f814f4855c4a042f571ce10c31886be2a11fed79f7c4c3f75ea12ff','prior')
    with zipfile.ZipFile(ROOT/'parent.zip') as z:
        root='RCC-Two-Host-Interlock/'
        ids=json.loads(z.read(root+'ancestors.json'))+['OwnerLock','Partition','Handoff','Transfer','Examples','Adequacy']
        check(len(ids)==44 and z.testzip() is None)
        for k in ids:
            check((ROOT/'proof'/(k+'.lean')).read_bytes()==z.read(root+'proof/'+k+'.lean'),k)
    check(sha((ROOT/'proof/Anchor.lean').read_bytes())=='1bfcb52f264df8b09ae00dbdbc8404b8d0c9a797358533e55788b853db225c0c','Anchor')
    order=ids+['Anchor']+ADDED
    check(len(set(order))==len(order)==56 and set(order)=={p.stem for p in (ROOT/'proof').glob('*.lean')},'module order')
    return order
def build(b,log):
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
    (b/'Dependencies.lean').write_text('import TerminalFence\n'+commands)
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
    check(len(new)==74,len(new))
    dump(log/'index.json',db)
    (b/'Types.lean').write_text('import TerminalFence\n'+''.join('#check '+k+'\n' for k in new))
    (log/'types.log').write_text(lean('-DwarningAsError=true','Types.lean'))
    for f in ['Reject.lean','Export.lean','ReceiverGrid.lean']:shutil.copyfile(ROOT/f,b/f)
    failures=lean('-DwarningAsError=true','Reject.lean',rc=1)
    lines=[int(v) for v in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",failures,re.M)]
    check(lines==list(range(3,27)) and failures.count('is false')==failures.count('error:')==24,'wrong negative failures')
    (log/'negative.log').write_text(failures)
    answer=dict(proof_modules=len(order),new_modules=len(ADDED),theorems=len(proofs),new_theorems=len(new),
        explicit=len(db),added_explicit=sum(x['new'] for x in db.values()),disallowed_dependencies=0,
        dependency_sha=sha(regular.encode()),single_source_sha=sha((b/'All.lean').read_bytes()),negative_controls=24)
    print('Proof checks',answer,flush=True)
    rows=list(scenarios.vectors())
    check(scenarios.tobytes(rows)==(E/'input.csv').read_bytes(),'source change')
    shutil.copyfile(E/'input.csv',b/'input.csv')
    for k in ['Export.lean','ReceiverGrid.lean']:check(lean('-DwarningAsError=true','--run',k)=='',k)
    for f in ['reference.csv','terminal.csv','layers.bin']:shutil.copyfile(b/f,log/f)
    return answer,rows
def pair(t,ref,term,live):
    results=[]
    for i in (1,2):
        hd=t/('host'+str(i))
        if live:host.live(hd)
        counts=host.audit(hd,ref)
        rec={}
        for bounded in [False,True]:
            stem='capped' if bounded else 'inbox'
            dest=t/(stem+str(i))
            if live:terminal.run(dest,bounded)
            rec[stem]=terminal.audit(dest,term,bounded)
        results.append(dict(host=counts,terminal=rec))
    check(results[0]==results[1])
    return results[0]
def adverse(t,ref,term):
    # Alter each observation, updating the untrusted transport hash as well.
    # This intentionally goes beyond just checking the digest.
    ret=[]
    d=t/'altered'
    shutil.copytree(E/'host1',d)
    original=json.loads((d/'capture.json').read_text())
    for name in ['tool','file','tcp','state','observer']:
        f=d/(name+'.csv')
        data=f.read_bytes();lines=data.splitlines(keepends=True)
        lines[0],lines[1]=lines[1],lines[0];f.write_bytes(b''.join(lines))
        meta=json.loads((E/'host1/capture.json').read_text());meta['digest'][f.name]=sha(f.read_bytes())
        dump(d/'capture.json',meta)
        try:host.audit(d,ref)
        except ValueError:ret.append(name)
        else:raise RuntimeError(name)
        f.write_bytes(data);dump(d/'capture.json',original)
    for name in ('inbox','capped'):
        p=t/('bad'+name);shutil.copytree(E/(name+'1'),p)
        a=json.loads((p/'receipts.json').read_text())
        v=a['history'][1]['rows'];v.append(v[0]);dump(p/'receipts.json',a)
        try:terminal.audit(p,term,name=='capped')
        except ValueError:ret.append(name)
        else:raise RuntimeError(name)
    return ret
def main(dest,live):
    os.umask(0o077)
    if not dest:manifest()
    with tempfile.TemporaryDirectory(prefix='env-review-') as tmp:
        t=Path(tmp);b=t/'lean';b.mkdir()
        log=dest or t/'proof';log.mkdir(mode=0o700)
        proofs,rows=build(b,log)
        ref=(log/'reference.csv').read_bytes();term=(log/'terminal.csv').read_bytes()
        checks=dict(formal=proofs,layers=matrix.layers((log/'layers.bin').read_bytes()),frontier=matrix.frontier(),
            policy=router.verify(rows,ref),paired=pair(E,ref,term,False),tamper_rejections=adverse(t,ref,term),
            field='HOLD',frontier_model=False,remote_machine=False,scope='Local inert endpoints and conditional mathematics')
        dump(log/'summary.json',checks)
        print('Static and dynamic:',checks['layers'],flush=True)
        print('Reduction:',checks['frontier'],flush=True)
        print('Dispatcher:',checks['policy'],flush=True)
        print('Receiver:',checks['paired'],flush=True)
        if live:
            check(pair(t,ref,term,True)==checks['paired'],'fresh live replay')
            for i in (1,2):
                for f in ['tool.csv','file.csv','tcp.csv','state.csv']:
                    source=Path('host'+str(i))/f
                    check((E/source).read_bytes()==(t/source).read_bytes(),str(source))
                for n in ('inbox','capped'):
                    key=Path(n+str(i))/'receipts.json'
                    check((E/key).read_bytes()==(t/key).read_bytes(),str(key))
            print('PASS: two fresh loopback/tool/file runs and receiver restart pairs; no external service.',flush=True)
        if not dest:
            from make_view import render
            check(render(log)==(ROOT/'Sandbox.html').read_text(),'offline dashboard vs proof output')
            print('Dashboard regenerated exactly from fresh outputs.',flush=True)
            other=E/'proof'
            check(sorted(x.name for x in other.iterdir())==sorted(x.name for x in log.iterdir()),'names')
            for f in log.iterdir():check(f.read_bytes()==(other/f.name).read_bytes(),f.name)
    if not dest:manifest()
    print('PASS: specified safety model and test trace only. No field certification.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--record',type=Path,help='development only, choose a new directory')
    p.add_argument('--local-lab',action='store_true',help='optional local TCP, pipes, calculator and SQLite test')
    v=p.parse_args();main(v.record.resolve() if v.record else None,v.local_lab)
