"""Explicit opt-in builder for the analytic lane. No hosted inference or account needed.
Use with Lean 4.37.1, exact pinned sources and the matching Mathlib cache.
Pass an EMPTY output folder. Does not modify the stock proof files.
"""
from pathlib import Path
import argparse,sys,subprocess as sp,os,hashlib,json,re
from bundle import prepare,REV
from prepare import payload
R=Path(__file__).resolve().parent
def insist(ok,k):
    if not ok:raise SystemExit('FAIL: '+k)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(s):
    for n in ('Matveev.StatementCheck.two_three','RCC16.Math.dyadic','RCC16.powerSpacing',
              'RCC16.verifiedRate','RCC16.exactThreshold','RCC16.verifiedLinear',
              'RCC16.realRate','RCC16.infiniteBudget'):
        m=re.search("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]+)\]",s)
        insist(m and set(x.strip() for x in m[1].split(','))<={'Classical.choice','propext','Quot.sound'},n)
    insist('sorryAx' not in s and 'error:' not in s,'transcript')
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('matveev',type=Path)
    p.add_argument('destination',type=Path)
    p.add_argument('--lean',type=Path,required=True,help='Absolute path to the Lean 4.37.1 binary')
    p.add_argument('--artifacts',type=Path,action='append',help='Trusted Mathlib/dependency public artifact root(s) instead of Lake defaults')
    a=p.parse_args()
    lean=a.lean.resolve()
    d=a.destination.resolve()
    m=a.matveev.resolve()
    v=sp.check_output([str(lean),'--version'],text=True).strip()
    insist('version 4.37.1,' in v and '6be762c4573d' in v,v)
    insist(not d.exists() and sys.flags.optimize==0,'new output path, no -O')
    d.mkdir(parents=True)
    info=prepare(m,d)
    insist(info==json.loads((R/'upstream.json').read_text()) and info['revision']==REV,'upstream content')
    manifest=json.loads((m/'lake-manifest.json').read_text())
    deps={x['name']:x['rev'] for x in manifest['packages']}
    insist(deps==json.loads((R/'pins.json').read_text()),'Mathlib source pins')
    roots=a.artifacts or [m/'.lake/packages'/n/'.lake/build/lib/lean' for n in deps]
    arts={}
    for lib in roots:
        lib=lib.resolve()
        for f in lib.rglob('*.olean'):
            name='.'.join(f.relative_to(lib).with_suffix('').parts)
            if name.startswith('Cache.'):continue
            insist(name not in arts and not name.startswith(('Matveev.','RCC16.')),'conflicting libraries: '+name)
            arts[name]=[[str(f)],[str(f.with_suffix(s)) for s in ['.ir.sig','.ir'] if f.with_suffix(s).exists()]]
    insist('Mathlib.Analysis.Complex.ExponentialBounds' in arts,'populate the pinned Mathlib cache first')
    (d/'RateCore.lean').write_text(payload())
    for mod in ('Numeric','Series','VerifiedRate'):(d/(mod+'.lean')).write_bytes((R/'math'/(mod+'.lean')).read_bytes())
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[d,*roots])))
    cmds=['RateCore','Numeric','Series']+[r['name'] for r in info['layers']]+['VerifiedRate']
    for mod in cmds:
        setup=d/(mod+'.setup.json')
        setup.write_text(json.dumps(dict(name=mod,isModule=True,importArts=arts,plugins=[],options={},dynlibs=[])))
        log=d/(mod+'.log')
        flags=['-DmaxHeartbeats=400000']
        if mod!='RateCore':flags+=['-DmaxSynthPendingDepth=3','-DrelaxedAutoImplicit=false','--setup',str(setup)]
        with log.open('w') as fp:
            x=sp.run([str(lean),'-j4',*flags,'-o',mod+'.olean',mod+'.lean'],env=env,cwd=d,stdout=fp,stderr=sp.STDOUT)
        insist(x.returncode==0 and (d/(mod+'.olean')).exists() and
               'declaration uses' not in log.read_text(),str(log))
        print('Checked',mod,digest(d/(mod+'.lean')),flush=True)
    raw=(d/'VerifiedRate.log').read_text()
    check(raw)
    print(raw,end='')
    print('PASS: closed analytic lane')
if __name__=='__main__':main()
