"""Mutable release gates. Lean 4.19.0 and Python stdlib. No downloads."""
import sys, re, os, json, hashlib, tempfile, subprocess, shutil
from pathlib import Path
sys.dont_write_bytecode=True
import check as tests
from check import require
here=Path(__file__).resolve().parent
order='RCCBoundary Mind Cosmos HorizonR Rhythm Separation ThreeBlocks RepairCode AtlasBridge Renewal Circulation Birth Sight Tape Spacing Deadline Calibration Design Trains Coalition Higher Orders Distrust Adaptive Reset Drift Thousand ReadGame Policy Fork RingRead Lift Array Critical Economy Static Residue Ceiling DesignLaw Limits NoCopies NoRepeat Gate Three CoverPair Moment OneLess Exposure Last OneFault InverseTree Compile TwoResidues RingInverse Trade Triad Star ExactCost Distances Frontier Reduction Rivals TailLower Bank Rectangle BoundaryLower BoundaryUpper AllDepth Price Histogram MatchingDepth ResiduePrice Rounds Version PriceThree LimitsAll Statistics LivePort KernelM EnvelopeM JointM SwitchM CommonM ReadFuse TransportM FiniteM TripM HitM'.split()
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
        require(p.returncode==code,(args,s[:1000]));return s
    for k in ['lean-toolchain','Reject.lean','Grid.lean']:
        shutil.copyfile(here/k,b/k)
    v=lean('--version').strip()
    require('version 4.19.0,' in v,v)
    print(v,flush=True)
    root=here/'proof'
    require({x.stem for x in root.glob('*.lean')}==set(order),'modules')
    prior=json.loads((here/'ORIGINS.json').read_text())['modules']
    require(len(prior)==77 and all(sha((root/k).read_bytes())==v for k,v in prior.items()),'parent modules')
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
    require((len(index),len(proofs),len(additions))==(980,583,67),'counts')
    prints=''.join('#print axioms '+k+'\n' for k in index)
    (b/'Combined.lean').write_text(allin+'\n'+prints)
    (b/'Imported.lean').write_text('import HitM\n'+prints)
    (b/'Types.lean').write_text('import HitM\n'+''.join('#check '+k+'\n' for k in additions))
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
    parent_index={k:v for k,v in index.items() if not v['new']}
    require(sha(json.dumps(parent_index,sort_keys=True).encode())==json.loads((here/'ORIGINS.json').read_text())['retained_index'],'origin index')
    print('Proof modules 88 | statements 583 | added 67 | explicit 980 | nonstandard axioms 0')
    print('Added statements without axioms:',sum(not index[k]['axioms'] for k in additions))
    require(lean(*flags,'-o','Grid.olean','Grid.lean')=='','grid')
    err=lean(*flags,'Reject.lean',code=1)
    neg=[int(x) for x in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",err,re.M)]
    require(neg==list(range(3,73)) and err.count('error:')==err.count('is false')==70,err[:400])
    (out/'negative.log').write_text(err)
    print('Expected rejections:',len(neg))
    require(lean(*flags,'--run','Grid.lean')=='','grid output')
    for name in ('birth','time','clock','triad','design','fees','ring27'):
        shutil.copyfile(b/(name+'.csv'),out/(name+'.csv'))
    tests.verify(b,out)
    import adversary
    adversary.verify(b,out)
    import census
    census.verify(out)
    import verify_cost
    verify_cost.verify(b,out)
    import audit_mutation
    audit_mutation.verify(out)
def main():
    record=sys.argv[1:]==['--record']
    require(record or not sys.argv[1:],'arguments')
    expect=here/'evidence'
    if not record:inventory()
    with tempfile.TemporaryDirectory(prefix='mutable-') as tmp:
        b=Path(tmp)
        out=expect if record else b/'evidence'
        out.mkdir()
        run(b,out)
        if not record:
            files=lambda path:{x.name:x.read_bytes() for x in path.iterdir()}
            require(files(out)==files(expect),'evidence mismatch')
    if not record:inventory()
    print('PASS: circulation, deadlines, static and adaptive coalitions, drift, robust sensing, inverse design, all budgets, joint resources, switching and veto.')
if __name__=='__main__':main()
