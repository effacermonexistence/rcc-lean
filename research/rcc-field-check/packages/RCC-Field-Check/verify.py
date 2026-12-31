"""Offline proof/trace replay. Optional local-only hardware reproduction to a new folder."""
import sys,os,re,tempfile,json,argparse,shutil,subprocess as sp
from pathlib import Path
sys.dont_write_bytecode=True
import capture,audit
from capture import ROOT,check,digest,save
E=ROOT/'evidence'
modules=['Drain','Arrival','Tail','Sink']

def inventory():
    files=set()
    for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        sha,k=line.split('  ',1)
        p=ROOT/k
        check(k not in files and p.resolve().is_relative_to(ROOT) and not p.is_symlink() and p.is_file() and digest(p.read_bytes())==sha,k)
        files.add(k)
    check(files=={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'})
    print('Inventory PASS',len(files),flush=True)

def prove(b,out):
    env=dict(os.environ,LEAN_PATH=str(b))
    for k in ('LEAN_SYSROOT','LEAN_SRC_PATH'):env.pop(k,None)
    def lean(*args,status=0):
        r=sp.run(['lean',*args],cwd=b,env=env,timeout=180,capture_output=True)
        text=(r.stdout+r.stderr).decode()
        check(r.returncode==status,(args,text[:860]));return text
    shutil.copyfile(ROOT/'lean-toolchain',b/'lean-toolchain')
    version=lean('--version');check('version 4.19.0,' in version)
    print(version.strip(),flush=True)
    joint='import Std\n';index={}
    pinned=json.loads((ROOT/'basis.json').read_text())['files']
    for m in modules:
        path=ROOT/'proof'/(m+'.lean')
        if m!='Sink':check(digest(path.read_bytes())==pinned[m])
        s=path.read_text()
        shutil.copyfile(path,b/path.name)
        check(lean('-DwarningAsError=true','-o',m+'.olean',path.name)=='',m)
        joint+='\n'+re.sub(r'^import .*','',s,flags=re.M)+'\n'
        body=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s,flags=re.S)
        check(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|set_option|extern|opaque|partial|implemented_by|run_tac)\b|^\s*#',body,re.M),m)
        ns=[]
        for n,line in enumerate(body.splitlines(),1):
            if line.startswith('namespace '):ns.append(line.split()[1])
            if line.startswith('end '):check(ns.pop()==line.split()[1])
            found=re.match(r'^(theorem|lemma|def|inductive|structure|abbrev) (\w+)',line)
            if found:
                name='.'.join(ns+[found[2]])
                check(name not in index)
                index[name]=dict(source=path.name,line=n,kind=found[1],new=m=='Sink')
        check(not ns)
    checks=''.join('#print axioms '+k+'\n' for k in index)
    (b/'CheckAxioms.lean').write_text('import Sink\n'+checks)
    (b/'All.lean').write_text(joint+checks)
    modular=lean('-DwarningAsError=true','CheckAxioms.lean')
    strict=lean('--trust=0','-DwarningAsError=true','All.lean')
    check(modular==strict and len(modular.splitlines())==len(index))
    (out/'axioms.log').write_text(strict)
    extra=0;proofs=0
    for (k,v),line in zip(index.items(),strict.splitlines()):
        check(line.startswith("'"+k+"' "))
        if line.endswith('does not depend on any axioms'):ax=[]
        else:
            hit=re.search(r'depends on axioms: \[(.*)\]$',line)
            check(hit,line);ax=hit[1].split(', ')
        check(set(ax)<={'Classical.choice','Quot.sound','propext'})
        v['axioms']=ax
        if v['kind'] in ('theorem','lemma'):
            proofs+=1;extra+=int(v['new'])
    check(extra==9 and proofs==39,(extra,proofs))
    save(out/'index.json',index)
    for f in ['Check.lean','Reject.lean']:shutil.copyfile(ROOT/f,b/f)
    err=lean('-DwarningAsError=true','Reject.lean',status=1)
    lines=[int(v) for v in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",err,re.M)]
    check(lines==list(range(3,15)) and err.count('error:')==err.count('is false')==12,err[:250])
    (out/'negative.log').write_text(err)
    check(not lean('-DwarningAsError=true','--run','Check.lean'))
    shutil.copyfile(b/'expect.csv',out/'expect.csv')
    print('Lean PASS: 30 retained + 9 added,',len(index),'explicit declarations; 12 expected rejections',flush=True)

def replay(record=False):
    if not record:inventory()
    with tempfile.TemporaryDirectory(prefix='rcc-proof-') as tmp:
        b=Path(tmp)
        out=E/'proof' if record else b/'review'
        out.mkdir(mode=0o700)
        prove(b,out)
        plan=audit.numbers(out/'expect.csv')
        results=audit.combined(plan,[E/'first',E/'repeat'],out)
        check(len(results['negative_controls'])==10)
        print('Capture replay PASS: 40 trials, 392 full-file samples, 10 mutations rejected.')
        if not record:
            check({p.name:p.read_bytes() for p in out.iterdir()}=={p.name:p.read_bytes() for p in (E/'proof').iterdir()},'replay differs')
    if not record:inventory()
    print('Only the controlled file endpoint was tested. Electrical and installation verdict: HOLD.')

def fresh(to):
    inventory()
    check(not to.exists() and not to.is_symlink(),'choose an absent path')
    to.mkdir(mode=0o700)
    d=[to/'first',to/'repeat']
    for x in d:capture.capture(x)
    res=audit.combined(audit.numbers(E/'proof'/'expect.csv'),d,to)
    check(res['groups']==json.loads((E/'proof'/'checks.json').read_text())['groups'])
    print('Mac bench PASS: two new 20-case captures, reference matched. Not an electrical certificate.')
    inventory()
if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser()
    g=p.add_mutually_exclusive_group()
    g.add_argument('--record',action='store_true',help='authoring only; requires absent evidence/proof')
    g.add_argument('--fresh',type=Path,help='run new synthetic Metal trials using the sealed reference; no Lean needed')
    a=p.parse_args()
    if a.fresh:fresh(a.fresh.resolve())
    else:replay(a.record)
