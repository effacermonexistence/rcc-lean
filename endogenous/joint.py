"""Join the original 4.37.1 weighted proof and actual delivered packets.
Run after building the pinned Matveev.StatementCheck; see BUILD.md.
"""
from pathlib import Path
import hashlib,json,os,re,subprocess as sp,sys,tempfile
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'rate'))
from prepare import payload
from reproduce import check
def inputs(native=True):
    result={'RateCore':payload()}
    for m in ['Numeric','Series','VerifiedRate']:
        text=(root/'rate/math'/(m+'.lean')).read_text()
        if m=='VerifiedRate' and native:
            assert text.count('public import Layer6')==1
            text=text.replace('public import Layer6','public import Matveev.StatementCheck')
        result[m]=text
    parts=['module','public import RateCore','@[expose] public section']
    for m in ['stream/lean/TreeSlots']+['endogenous/lean/'+s for s in
        ('EClasses','EWire','ECoherent','EOriginCost','EPayment')]:
        text=(root/(m+'.lean')).read_text()
        parts.append(re.sub(r'^(?:import [\w.]+|#print axioms [\w.]+)\n','',text,flags=re.M))
    result['Transfer17']='\n\n'.join(parts)
    result['Joint']=(root/'endogenous/Joint.lean').read_text()
    return result

def audit(name,output):
    if name=='VerifiedRate':check(output)
    if name=='Joint':
        for n in ['jointLaw','autonomousIff','insufficientTotal','physicalRate']:
            line,=[l for l in output.splitlines() if l.startswith("'RCC17."+n+"' depends on axioms: [")]
            assert set(line.split('[')[1][:-1].split(', '))=={'propext','Quot.sound','Classical.choice'}
    assert 'sorryAx' not in output and 'declaration uses' not in output and 'error:' not in output

def run(lean,d,extra=None):
    version=sp.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.37.1,' in version and '6be762c4573d' in version and __debug__
    print(version,flush=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),os.environ['LEAN_PATH']]))
    for name,source in inputs(extra is None).items():
        flags=['-DmaxHeartbeats=440000']
        if name not in ['RateCore','Transfer17']:
            flags+=['-DmaxSynthPendingDepth=3','-DrelaxedAutoImplicit=false']
            if extra:
                setup=d/(name+'.setup.json')
                setup.write_text(json.dumps(dict(name=name,isModule=True,importArts=extra,plugins=[],options={},dynlibs=[])))
                flags+=['--setup',str(setup)]
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by)\b',
                            re.sub(r'/-.*?-/|--[^\n]*','',source,flags=re.S))
        (d/(name+'.lean')).write_text(source)
        t=sp.run([lean,'-j3',*flags,'-o',name+'.olean',name+'.lean'],cwd=d,env=env,text=True,
                 stdout=sp.PIPE,stderr=sp.STDOUT)
        if t.returncode or not (d/(name+'.olean')).is_file():
            print(t.stdout)
            raise SystemExit('failed '+name)
        audit(name,t.stdout)
        print('CHECK',name,hashlib.sha256(source.encode()).hexdigest(),'warnings',t.stdout.count('warning:'),flush=True)
        if name in ('VerifiedRate','Joint'):print(t.stdout,end='')
    print('PASS: RCC17 closed origin and delivery laws')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Python assertions required')
    with tempfile.TemporaryDirectory(prefix='rcc17-') as td:
        run(sys.argv[1],Path(td))
