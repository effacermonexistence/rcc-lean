"""Python 3.9+, Lean 4.19.0. Rebuild everything in an empty directory."""
from pathlib import Path
import subprocess, tempfile, datetime, re, hashlib, sys, argparse, shutil, os
root=Path(__file__).resolve().parent
tools = argparse.ArgumentParser()
tools.add_argument('--lean', default='lean')
exe = shutil.which(tools.parse_args().lean)
if not exe:
    raise SystemExit('Supply Lean 4.19.0 via PATH or --lean')
lean = os.path.abspath(exe)
files = [
    ('RCCAdoption','REVAS',6),
    ('RCCChannels','REVAS',6),
    ('RCCFutureEvidence','Future',5),
    ('RCCAlphabet','Alphabet',4),
    ('RCCSeparation','Separation',5),
    ('RCCBattery','Battery',4),
    ('RCCRounds','Battery',5),
    ('RCCActive','Active',5),
]
def check(test,msg):
    if not test:
        raise SystemExit(msg)

check({x.stem for x in root.glob('*.lean')} == {x for x,_,_ in files},'Unexpected Lean inventory')
print('UTC',datetime.datetime.now(datetime.timezone.utc).isoformat())
with tempfile.TemporaryDirectory(prefix='rcc-study-') as tmp:
    env=dict(os.environ,LEAN_PATH=tmp)
    cmd = [lean, '--version']
    version = subprocess.check_output(cmd,cwd=root,env=env,text=True).strip()
    print(version)
    check(re.search(r'version 4\.19\.0\b',version), 'Need Lean 4.19.0')
    names=[]
    for file,space,count in files:
        src=root/(file+'.lean')
        data=src.read_bytes()
        text=data.decode()
        check(not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide)\b',text),'Review '+file)
        decls = ['RCC.'+space+'.'+s for s in re.findall(r'^theorem (\w+)',text,re.M)]
        check(len(decls)==count and decls==re.findall(r'^#print axioms ([.\w]+)$',text,re.M),'Declaration mismatch '+file)
        print(src.name,hashlib.sha256(data).hexdigest())
        target=Path(tmp)/(file+'.olean')
        proc=subprocess.run([lean,'-DwarningAsError=true','-o',str(target),src.name],
                            env=env,cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(proc.stdout,end='')
        print('exit',proc.returncode)
        check(proc.returncode==0 and src.read_bytes()==data and target.is_file(),'Lean rejected '+file)
        for name in decls:
            pat="'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            matches=list(re.finditer(pat,proc.stdout))
            check(len(matches)==1,'Missing or duplicate receipt '+name)
            deps={s.strip() for s in (matches[0].group(1) or '').split(',') if s.strip()}
            check(deps <= {'propext','Classical.choice','Quot.sound'},'Unexpected dependencies '+name)
            names.append(name)
    check(len(set(names))==len(names),'Duplicate declarations')
    print('Lean PASS:',len(names),'public theorem declarations;',sum(x[2] for x in files[:3]),'from the earlier audit;',sum(x[2] for x in files[3:]),'from this study.')
print('Independent finite enumeration:',flush=True)
subprocess.run([sys.executable,'enumerate_cases.py'],check=True,cwd=root)
