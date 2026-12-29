"""RCC 1.8 analytic link; invoked AFTER the unchanged 1.7 proof.
Builds the native modules, not a declaration-only substitute.
"""
from pathlib import Path
import re,sys,hashlib,json,tempfile,subprocess as sp,os
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'endogenous'))
from joint import inputs as previous, audit as prior_audit

def inputs(native=True):
    result=previous(native)
    chunks=['module','public import Transfer17','@[expose] public section']
    for name in ('VPulse','VClock'):
        text=(here/'lean'/(name+'.lean')).read_text()
        chunks.append(re.sub(r'^(?:import [\w.]+|#print axioms [\w.]+)\n','',text,flags=re.M))
    result['Transfer18']='\n\n'.join(chunks)
    for name in ('Phase','Physical','Risk'):
        result[name]=(here/(name+'.lean')).read_text()
    names=[]
    for file in ('lean/VPulse.lean','lean/VClock.lean','Phase.lean','Physical.lean','Risk.lean'):
        names.extend(re.findall(r'^#print axioms (\S+)',(here/file).read_text(),re.M))
    assert len(names)==len(set(names))==47
    result['Transitive18']='module\npublic import Physical\npublic import Risk\n'+''.join(
        '#print axioms '+n+'\n' for n in names)
    return result

def digest(data):return hashlib.sha256(data).hexdigest()

def audit(name,source,log):
    prior_audit(name,log)
    if name in ('Transfer18','Phase','Physical','Risk','Transitive18'):
        if name=='Transfer18':return
        names=['RCC18.'+name+'.'+x for x in re.findall(r'^theorem (\w+)',source,re.M)]
        prints=re.findall(r'^#print axioms (\S+)',source,re.M)
        if name=='Transitive18':
            names=prints
            assert len(names)==len(set(names))==47
        assert len(names)==len(set(names)) and set(names)==set(prints)
        for n in names:
            line,=[l for l in log.splitlines() if l.startswith("'"+n+"' ")]
            if line.endswith('does not depend on any axioms'):continue
            assert 'depends on axioms: [' in line and set(line.split('[')[-1][:-1].split(', '))<={
                'propext','Quot.sound','Classical.choice'}

def run(lean,d,extra=None):
    version=sp.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.37.1,' in version and '6be762c4573d' in version and __debug__
    print('RCC18 '+version,flush=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),os.environ['LEAN_PATH']]))
    sources=inputs(extra is None)
    pins=json.loads((here/'evidence/analytic.json').read_text())
    assert {n:digest(s.encode()) for n,s in sources.items()}==pins['assemblies']['native' if extra is None else 'grouped']
    for name,source in sources.items():
        flags=['-DmaxHeartbeats=600000','-DmaxSynthPendingDepth=3','-DrelaxedAutoImplicit=false']
        if extra:
            setup=d/(name+'.setup.json')
            setup.write_text(json.dumps(dict(name=name,isModule=True,importArts=extra,plugins=[],options={},dynlibs=[])))
            flags+=['--setup',str(setup)]
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern)\b',
                            re.sub(r'/-.*?-/|--[^\n]*','',source,flags=re.S))
        (d/(name+'.lean')).write_text(source)
        t=sp.run([lean,'-j3',*flags,'-o',name+'.olean',name+'.lean'],cwd=d,env=env,text=True,
                 stdout=sp.PIPE,stderr=sp.STDOUT)
        if t.returncode or not (d/(name+'.olean')).is_file():
            print(t.stdout)
            raise SystemExit('failed '+name)
        audit(name,source,t.stdout)
        print('CHECK',name,digest(source.encode()),'warnings',t.stdout.count('warning:'),flush=True)
        if name in ('VerifiedRate','Joint','Phase','Risk','Physical','Transitive18'):print(t.stdout,end='')
    print('PASS: RCC18 calendar equivalence, critical exponents and hazard results')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Python assertions required')
    with tempfile.TemporaryDirectory(prefix='rcc18-') as td:
        run(sys.argv[1],Path(td))
