"""Causal ceiling. Lean 4.19.0 and Python stdlib. No downloads."""
import sys, re, os, json, hashlib, tempfile, subprocess, shutil
from pathlib import Path
sys.dont_write_bytecode=True
def require(v,msg):
    if not v:raise ValueError(msg)
here=Path(__file__).resolve().parent
order='Least Mandate Endpoint SeparationE Topology MobileE ThresholdE RealizationE RegimesE ForceE SelectiveE PipeRows ClockE Ceiling Intervention Lineage Cutoff InverseCap Consequence Workshop FiniteFlow ExposureCap ArbitraryCore ScopeGrowth TrialCost'.split()
def sha(b):return hashlib.sha256(b).hexdigest()
def inventory():
    paths=sorted(p for p in here.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt')
    require(not any(p.is_symlink() for p in here.rglob('*')),'symlink')
    lines=[sha(p.read_bytes())+'  '+str(p.relative_to(here)) for p in paths]
    require(lines==(here/'SHA256SUMS.txt').read_text().splitlines(),'inventory changed')
    print('Inventory PASS',len(paths),flush=True)

def run(b,out):
    env=dict(os.environ,LEAN_PATH=str(b))
    for k in ('LEAN_SYSROOT','LEAN_SRC_PATH'):env.pop(k,None)
    def lean(*args,code=0):
        p=subprocess.run(['lean',*args],cwd=b,env=env,capture_output=True,timeout=720)
        s=(p.stdout+p.stderr).decode()
        require(p.returncode==code,(args,'; '.join(x for x in s.splitlines() if 'error:' in x)[:1600],s[-450:]));return s
    for k in ['lean-toolchain','Reject.lean','Emit.lean']:
        shutil.copyfile(here/k,b/k)
    v=lean('--version').strip()
    require('version 4.19.0,' in v,v)
    print(v,flush=True)
    root=here/'proof'
    require({x.stem for x in root.glob('*.lean')}==set(order),'modules')
    prior=json.loads((here/'ORIGINS.json').read_text())['modules']
    require(len(prior)==13 and all(sha((root/k).read_bytes())==v['local_sha256'] for k,v in prior.items()),'parent modules')
    for name in ('pipes.py','contact.py'):require(sha((here/name).read_bytes())==json.loads((here/'ORIGINS.json').read_text())['files'][name],name)
    index={}
    allin='import Std\n'
    flags=['-DwarningAsError=true']
    for m in order:
        f=m+'.lean';shutil.copyfile(root/f,b/f)
        src=(b/f).read_text()
        lines=lean(*flags,'-o',m+'.olean',f)
        require(len(lines.splitlines())==src.count('#print axioms ') and
                all('axioms' in z for z in lines.splitlines()),(m,lines[:400]))
        s=re.sub(r'^(?:import .*|#print axioms .*)$','',src,flags=re.M)
        allin+='\n'+s+'\n'
        clean=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s,flags=re.S)
        require(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|set_option|extern|opaque|partial|implemented_by|run_tac)\b|^\s*#',clean,re.M),m)
        st=[]
        for line,z in enumerate(clean.splitlines(),1):
            if z.startswith('namespace '):st.append(z.split()[1])
            if m=='RCCBoundary' and z=='end Model':continue
            if z.startswith("end "):require(st.pop()==z.split()[1],z)
            k=re.match(r'^(?:noncomputable )?(theorem|lemma|def|inductive|structure|abbrev|instance) (\w+)',z)
            if k:
                name='.'.join(st+[k[2]])
                require(name not in index,name)
                index[name]=dict(file=f,line=line,kind=k[1],
                    new=f not in prior)
        require(not st,st)
    proofs={k:v for k,v in index.items() if v['kind'] in ('theorem','lemma')}
    additions=[k for k,v in proofs.items() if v['new']]
    require((len(index),len(proofs),len(additions))==(384,219,118),'counts')
    prints=''.join('#print axioms '+k+'\n' for k in index)
    (b/'Combined.lean').write_text(allin+'\n'+prints)
    (b/'Imported.lean').write_text('import TrialCost\n'+prints)
    (b/'Types.lean').write_text('import TrialCost\n'+''.join('#check '+k+'\n' for k in additions))
    (out/'types.log').write_text(lean(*flags,'Types.lean'))
    report=lean(*flags,'Imported.lean')
    require(lean('--trust=0',*flags,'Combined.lean')==report,'combined vs imported')
    (out/'axioms.log').write_text(report)
    for (k,x),line in zip(index.items(),report.splitlines(),strict=True):
        require(line.startswith("'"+k+"' "),k)
        limits=[] if line.endswith('does not depend on any axioms') else re.search(r'depends on axioms: \[(.*)\]$',line)[1].split(', ')
        require(set(limits)<={'Classical.choice','propext','Quot.sound'},(k,limits))
        x['axioms']=limits
    (out/'index.json').write_text(json.dumps(index,indent=2)+'\n')
    print('Proof modules 25 | statements 219 | added 118 | explicit 384 | nonstandard axioms 0')
    print('Added statements without axioms:',sum(not index[k]['axioms'] for k in additions))
    err=lean(*flags,'Reject.lean',code=1)
    neg=[int(x) for x in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",err,re.M)]
    require(neg==list(range(3,37)) and err.count('error:')==err.count('is false')==34,err[:400])
    (out/'negative.log').write_text(err)
    print('Expected rejections:',len(neg))
    prev={q:r for q,r in index.items() if not r['new']}
    require(sha(json.dumps(prev,sort_keys=True).encode())==json.loads((here/'ORIGINS.json').read_text())['retained_index'],'retained proof identity')
    (out/'rules.csv').write_text(lean(*flags,'--run','Emit.lean'))
    import synthesis,sandbox,seal
    ans=synthesis.test(out)
    sandbox.test(out,ans)
    require(seal.generate(out).encode()==(root/'TrialCost.lean').read_bytes(),'record drift')
    print('TrialCost.lean reproduced from worker events and measured masks')
    for p in out.glob('*.json'):json.loads(p.read_bytes())
def main():
    record=sys.argv[1:]==['--record']
    require(record or not sys.argv[1:],'arguments')
    expect=here/'evidence'
    if not record:inventory()
    with tempfile.TemporaryDirectory(prefix='ceiling-') as tmp:
        b=Path(tmp)
        out=expect if record else b/'evidence'
        out.mkdir()
        run(b,out)
        if not record:
            files=lambda path:{x.name:x.read_bytes() for x in path.iterdir()}
            require(files(out)==files(expect),'evidence mismatch')
    if not record:inventory()
    print('PASS: cumulative authority, interventions, inverse design, arbitrary core, OS probes and counterexamples')
if __name__=='__main__':main()
