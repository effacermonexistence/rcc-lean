"""Recheck the RCC research release with stock Lean; no network or third-party Python libraries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
ORDER = ('RCCBoundary RCCDynamics RCCScope RCCPremises RCCRecurrence RCCAdoption '
         'RCCChannels RCCReduction RCCFutureEvidence RCCGraph RCCExample RCCAlphabet '
         'RCCSeparation RCCBattery RCCRounds RCCActive').split()
SHARED = {'RCCAdoption', 'RCCChannels', 'RCCFutureEvidence'}
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}

def require(ok, message):
    if not ok:
        raise SystemExit('FAIL: ' + message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check_inputs():
    for folder in ('audit', 'audit/original', 'study'):
        d = ROOT / folder
        for line in (d/'SHA256SUMS.txt').read_text().splitlines():
            digest, rel = line.split('  ', 1)
            path = (d/rel).resolve()
            require(d in path.parents and sha(path) == digest, 'source differs: ' + rel)
    zpath = ROOT/'audit/original/RCC-Lean-4.19.0.zip'
    require(sha(zpath)=='7a67ccfc2a4f4220a491be71cff777c9d4ad0eb469bfce48db69bb4d813793a2','frozen ZIP digest')
    with zipfile.ZipFile(zpath) as z:
        require(len(z.namelist())==8 and z.testzip() is None, 'frozen ZIP inventory')
        for name in z.namelist():
            rel = Path(name).name
            require(name == 'RCC-Lean/'+rel and z.read(name) == (zpath.parent/rel).read_bytes(), name)
    print('Original archive and source manifests: OK')

def collect():
    modules, shared, declarations = {},set(),{}
    streams = {}
    for folder in ('audit','study'):
        names = set()
        for path in sorted((ROOT / folder).rglob('*.lean')):
            mod = path.stem
            if mod in modules:
                require(mod in SHARED and sha(modules[mod]) == sha(path), 'conflicting module '+mod)
                shared.add(mod)
            else:
                modules[mod] = path
            source = path.read_text(encoding='utf-8')
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', source), 'inspect '+mod)
            declared = re.findall(r'^theorem (\w+)',source,re.M)
            public = re.findall(r'^#print axioms ([\w.]+)$',source,re.M)
            require([n.split('.')[-1] for n in public] == declared, 'unaccounted public theorem: '+mod)
            require(not names.intersection(public) and len(public)==len(set(public)), 'duplicate theorem in '+folder)
            names.update(public)
            declarations[mod] = public
        streams[folder] = names
    a,b=streams['audit'],streams['study']
    require(set(modules)==set(ORDER) and shared==SHARED, 'module inventory')
    require((len(a),len(b),len(a&b),len(a|b))==(54,40,17,77),'declaration inventory')
    print('Audit 54 | study 40 | identical overlap 17 | distinct 77')
    return modules,declarations

def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export-audit',type=Path,help='Save checked declaration/dependency metadata to a new directory')
    parser.add_argument('--lean',default='lean',help='path to the Lean 4.19.0 executable')
    parser.add_argument('--experiment',action='store_true',help='test a scratch edit, skipping frozen hashes')
    args=parser.parse_args()
    path=shutil.which(args.lean)
    require(path is not None,'Lean 4.19.0 missing; see REPRODUCE.md')
    lean=os.path.abspath(path)
    env=os.environ.copy()
    def compile_in(d, *flags):
        return subprocess.run([lean,*flags],cwd=d,env=env,text=True,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    version=compile_in(ROOT,'--version')
    print(version.stdout.strip())
    require(version.returncode==0 and re.search(r'version 4\.19\.0\b',version.stdout),'Lean version')
    if args.experiment:
        print('EXPERIMENT ONLY: no frozen source checks')
    else:
        check_inputs()
    modules,decl=collect()
    with tempfile.TemporaryDirectory(prefix='rcc-reproduce-') as build:
        d=Path(build)
        env['LEAN_PATH']=str(d)
        # Elan consults this file even while compiling from the temporary directory.
        shutil.copyfile(ROOT/'lean-toolchain',d/'lean-toolchain')
        for mod in ORDER:
            path=modules[mod]
            shutil.copyfile(path,d/path.name)
            print('Checking',path.relative_to(ROOT),sha(d/path.name))
            result=compile_in(d,'-DwarningAsError=true','-o',mod+'.olean',path.name)
            if result.returncode!=0:
                print(result.stdout)
            require(result.returncode==0 and (d/(mod+'.olean')).is_file() and
                    sha(path)==sha(d/path.name),mod)
        names=[name for mod in ORDER for name in decl[mod]]
        imports=''.join('import '+mod+'\n' for mod in ORDER)
        (d/'All.lean').write_text(imports+''.join('#print axioms '+n+'\n' for n in names),encoding='utf-8')
        result=compile_in(d,'-DwarningAsError=true','All.lean')
        print(result.stdout,end='')
        require(result.returncode==0 and len(set(names))==77,'joint import')
        empty=0
        for name in names:
            pattern=("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
            hits=list(re.finditer(pattern,result.stdout))
            require(len(hits)==1,'missing axiom report: '+name)
            deps={x.strip() for x in (hits[0].group(1) or '').split(',') if x.strip()}
            require(deps<=ALLOWED,'unexpected axiom: '+name)
            empty+=int(not deps)
        print('Joint Lean check:',len(names),'distinct public declarations;',empty,'without axioms')
        # Only the conclusion changes. A successful compile here would be a failure.
        test='import RCCActive\nexample : RCC.Active.Works 2 1 1 := by\n  apply (RCC.Active.exactCapacity 2 1 1 (by decide) (by decide)).mpr\n  decide\n'
        (d/'Impossible.lean').write_text(test)
        bad=compile_in(d,'Impossible.lean')
        require(bad.returncode!=0 and 'decide' in bad.stdout and 'false' in bad.stdout.lower(),
                'expected an arithmetic rejection of 2 <= 1*1, got:\n'+bad.stdout)
        print('Negative control: rejected Works 2 1 1 at the false inequality')
        from fidelity.check import verify as verify_fidelity
        graph,imports,decls,controls=verify_fidelity(d,env,lean,modules,ALLOWED)
        from boundary.check import audit
        joint=audit(d,lean,env,imports,ALLOWED,args.experiment)
        from scope.check import verify as verify_scope
        corrected=verify_scope(d,lean,env,joint,ALLOWED)
        from verification.check import verify as latest
        final=latest(d,lean,env,corrected,ALLOWED)
        from stream.check import verify as stream_verify
        extended=stream_verify(d,lean,env,final,ALLOWED)
        from rate.check import verify as rate_verify
        rate_result=rate_verify(d,lean,env,extended,ALLOWED)
        from endogenous.check import verify as endogenous_verify
        origin_result=endogenous_verify(d,lean,env,rate_result,ALLOWED)
        from sustainable.check import verify as sustainable_verify
        sustain_result=sustainable_verify(d,lean,env,origin_result,ALLOWED)
        if args.export_audit:
            args.export_audit.mkdir(parents=True,exist_ok=False)
            for key,value in sustain_result.items():
                (args.export_audit/('sustain-'+key+'.json')).write_text(
                    json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
            for key,value in origin_result.items():
                (args.export_audit/('origin-'+key+'.json')).write_text(
                    json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
            for key,value in rate_result.items():
                (args.export_audit/('rate-'+key+'.json')).write_text(
                    json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
            for key,value in extended.items():
                (args.export_audit/('stream-'+key+'.json')).write_text(
                    json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
            for key,value in [('kernel',graph),('imports',imports),('declarations',decls),('negative-controls',controls)]:
                (args.export_audit/(key+'.json')).write_text(json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
            for key,value in joint.items():
                (args.export_audit/('release-'+key+'.json')).write_text(
                    json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
            for key,value in final.items():
                (args.export_audit/('final-'+key+'.json')).write_text(
                    json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
            for key,value in corrected.items():
                (args.export_audit/('scope-'+key+'.json')).write_text(
                    json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
    for script in ('audit/check_small.py','study/enumerate_cases.py'):
        print('Replaying',script,flush=True)
        subprocess.run([sys.executable,str(ROOT/script)],cwd=ROOT,check=True)
    example=subprocess.check_output([sys.executable,'examples/challenge.py'],cwd=ROOT,text=True)
    print(example,end='')
    results=[json.loads(row) for row in example.splitlines()]
    require(results==[
        {'encoder':'left','checked':5,'criterion':True,'losses':[]},
        {'encoder':'right','checked':5,'criterion':False,'losses':[[[0,1,0],['hard']]]}],
        'unexpected five-world result')
    # Re-score recorded synthetic actions without contacting an inference server.
    for filename, groups, expected in (
        ('run.py', [('supplied', [16]*4), ('search', [8]*4)], (128,62,8199,739)),
        ('probe.py', [('required', [16,12,10,10])], (64,61,8153,570)),
    ):
        command=[sys.executable, '-B', filename]
        out=subprocess.check_output(command,cwd=ROOT/'experiments'/'route-memory',text=True)
        result=json.loads(out)
        require(tuple(result[x] for x in ('rows','actual_calls','actual_input','actual_output'))==expected,
                'pilot coverage or usage: '+filename)
        for arm,scores in groups:
            cells=[r for r in result['cells'] if r.get('mode','required')==arm]
            require([r['k'] for r in cells]==[8,4,2,1] and [r['correct'] for r in cells]==scores,
                    'pilot score: '+arm)
            require(all(r['n']==16 and r['invalid']==0 and r['regress_vs_no']==0 for r in cells),
                    'pilot floor: '+arm)
            require(all(r['probes']==(31 if arm=='required' else 0) for r in cells),
                    'pilot probes: '+arm)
            print('Offline pilot replay:',arm,'correct per 16 at k=8,4,2,1:',scores)
    sys.stdout.flush()
    subprocess.run([sys.executable,'-B',str(ROOT/'experiments/verify14.py')],cwd=ROOT,check=True)
    for f in ['stream/enumerate.py','experiments/deadlines/pilot.py','rate/cube.py','rate/noise_check.py','endogenous/examples.py','sustainable/effective.py','sustainable/tables.py']:
        subprocess.run([sys.executable,'-B',str(ROOT/f)],cwd=ROOT,check=True)
    print('PASS: '+('scratch experiment only' if args.experiment else 'v1.8.0 | 797 stock declarations; packet, window, rate and queue checks; analytic targets separate'))

if __name__=='__main__':
    run()
