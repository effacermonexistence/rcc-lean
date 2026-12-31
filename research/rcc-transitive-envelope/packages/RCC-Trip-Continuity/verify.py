"""Replay from source. Lean 4.19.0 with Std; Python 3.12. No network."""
import datetime,hashlib,shutil,io,os,json,sys,zipfile,subprocess as sp,re,tempfile
from pathlib import Path
sys.dont_write_bytecode=True
import sandbox
from sandbox import check,write
here=Path(__file__).resolve().parent
old='Count Observation Collision Deadline Guard Trip'.split()
added='ServiceWindow ContinuityCut ShiftRig ExactRig'.split()
def sha(b):return hashlib.sha256(b).hexdigest()
def inventory():
    files=set()
    for row in (here/'SHA256SUMS.txt').read_text().splitlines():
        target,name=row.split('  ',1);p=here/name
        check(p.resolve().is_relative_to(here) and not p.is_symlink() and name not in files and sha(p.read_bytes())==target,name)
        files.add(name)
    check(files=={str(f.relative_to(here)) for f in here.rglob('*') if f.is_file() and f.name!='SHA256SUMS.txt'},'inventory')
    print(len(files),'SHA-256 digests OK')
def audit(b):
    parent=(here/'parent.zip').read_bytes()
    check(sha(parent)=='cd149ea556471b4e88505a95ce51db5cae3922cf85598f88bf0ee24c10971f56','predecessor hash')
    with zipfile.ZipFile(io.BytesIO(parent)) as z:
        check(z.testzip() is None,'predecessor ZIP')
        for k in old:
            check(z.read('RCC-Trip-Sandbox/proof/'+k+'.lean')==(here/'proof'/(k+'.lean')).read_bytes(),k)
    env=dict(os.environ,LEAN_PATH=str(b))
    for v in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(v,None)
    shutil.copyfile(here/'lean-toolchain',b/'lean-toolchain')
    def lean(*args,negative=False):
        p=sp.run(['lean',*args],cwd=b,env=env,capture_output=True,timeout=150)
        text=(p.stdout+p.stderr).decode()
        check(p.returncode==int(negative),(args,p.returncode,text[:900]))
        return text
    v=lean('--version').strip()
    check('version 4.19.0,' in v,v);print(v)
    names={};src='import Std\n'
    for k in old+added:
        f=here/'proof'/(k+'.lean');shutil.copyfile(f,b/f.name);s=f.read_text()
        src+='\n'+re.sub(r'^import .*$','',s,flags=re.M)+'\n'
        check(lean('-DwarningAsError=true','-o',k+'.olean',f.name)=='',k)
        if k in old:continue
        check(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|extern|opaque|partial|implemented_by|native_decide|run_tac|set_option)\b',s),'unapproved construct '+k)
        for line,t in enumerate(s.splitlines(),1):
            if t.startswith('namespace '):ns=t.split()[1]
            m=re.match(r'^(theorem|lemma|def|abbrev|inductive|structure) (\w+)',t)
            if m:
                a=ns+'.'+m[2]
                check(a not in names,'duplicate '+a)
                names[a]=dict(file='proof/'+f.name,line=line,kind=m[1])
    commands=''.join('#print axioms '+k+'\n' for k in names)
    (b/'Dependencies.lean').write_text('import ExactRig\n'+commands)
    (b/'Combined.lean').write_text(src+commands)
    dep=lean('-DwarningAsError=true','Dependencies.lean')
    strict=lean('--trust=0','-DwarningAsError=true','Combined.lean')
    check(dep==strict and len(dep.splitlines())==len(names),'dependency mismatch')
    th=[]
    for (k,meta),raw in zip(names.items(),dep.splitlines()):
        check(raw.startswith("'"+k+"' "),k)
        if raw.endswith('does not depend on any axioms'):ax=[]
        else:
            a=re.search(r'depends on axioms: \[(.*)\]$',raw)
            check(a and set(a[1].split(', '))<={'Classical.choice','propext','Quot.sound'},k)
            ax=a[1].split(', ')
        meta['axioms']=ax
        if meta['kind'] in ('theorem','lemma'):th.append(k)
    check(len(th)==38,'wrong number of statements '+str(len(th)))
    write(b/'index.json',names);(b/'axioms.log').write_text(dep)
    text='import ExactRig\n'+''.join('#check '+k+'\n' for k in th)
    (b/'Types.lean').write_text(text)
    (b/'types.log').write_text(lean('-DwarningAsError=true','Types.lean'))
    print('PASS fresh modules:',len(old+added),'new theorems:',len(th),'new explicit declarations:',len(names),'modular / trust=0 equal')
    for f in ['Grid.lean','Reject.lean']:shutil.copyfile(here/f,b/f)
    reject=lean('-DwarningAsError=true','Reject.lean',negative=True)
    bad=list(map(int,re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved that the proposition",reject,re.M)))
    check(bad==list(range(3,19)) and reject.count('error:')==reject.count('is false')==16,(bad,reject[:400]))
    (b/'negative.log').write_text(reject)
    print('PASS 16 expected false statements rejected')
    check(lean('-DwarningAsError=true','--run','Grid.lean')=='','grid')
    summary=sandbox.run(b)
    print(json.dumps(summary,indent=2))
    return ['index.json','axioms.log','types.log','negative.log','transition.bin','contracts.bin','rulings.bin','results.json','sweep.csv','traces.json']
def main(record):
    if not record:inventory()
    with tempfile.TemporaryDirectory(prefix='trip-recheck-') as td:
        b=Path(td);files=audit(b)
        dst=here/'evidence'
        if record:dst.mkdir(exist_ok=False)
        for f in files:
            if record:shutil.copyfile(b/f,dst/f)
            else:check((b/f).read_bytes()==(dst/f).read_bytes(),f)
        if not record:
            from make_view import render
            check(render(b)==(here/'Sandbox.html').read_text(),'UI vs model')
            print('Offline viewer tables match fresh sweep')
    if not record:inventory()
    print('PASS discrete verification only, field operation HOLD')
if __name__=='__main__':
    check(sys.argv[1:] in [[],['--record']],'usage: python3 -B verify.py')
    main(sys.argv[1:]==['--record'])
