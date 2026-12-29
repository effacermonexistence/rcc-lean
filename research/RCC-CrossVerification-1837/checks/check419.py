"""Isolated 4.19 build of the original script, adapter and both private constructions."""
from pathlib import Path
import sys,os,shutil,hashlib,json,subprocess as sp,zipfile,tempfile
from index import base as a,generate,report,hashfile
assert __debug__
py=sys.executable
if len(sys.argv)!=2:raise SystemExit('pass a non-existent audit output folder')
out=Path(sys.argv[1]).resolve();out.mkdir()
src=a/'original'
sp.run([py,'-B',str(a/'checks/obtain.py'),str(src)],check=True)
lean=shutil.which('lean')
with tempfile.TemporaryDirectory(prefix="cross419-") as td:
 tmp=Path(td)
 root=tmp/'rcc-lean-1.8.0'
 rel=a/'reference/rcc-lean-1.8.0.zip'
 assert hashfile(rel)=='6d58de37ed7113e2468d3ff82089217006072f63d2019f52e6d397b31143c1ff'
 with zipfile.ZipFile(rel) as z:z.extractall(tmp)
 raw=tmp/'original'
 with zipfile.ZipFile(src/'RCC-Selector-Lean.zip') as z:z.extractall(raw)
 assert (raw/'RCC-Independent-Audit.ko.md').read_bytes()==(src/'RCC-Independent-Audit.ko.md').read_bytes()
 for line in (raw/'SHA256SUMS').read_text().splitlines():
    h,p=line.split(maxsplit=1);assert hashfile(raw/p)==h
 env=dict(PATH=str(Path(lean).parent)+':'+os.environ['PATH'],HOME=str(tmp),TMPDIR=str(tmp),LANG='en_US.UTF-8',PYTHONDONTWRITEBYTECODE='1')
 def run(cmd,cwd,log,positive=True):
    p=sp.run(cmd,env=env,cwd=cwd,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    (out/log).write_text(p.stdout)
    if bool(p.returncode)==positive:raise SystemExit(p.stdout[-1600:])
    return p.stdout
 text=run(['bash','verify.sh'],raw,'original.log')
 assert 'version 4.19.0,' in text and text.splitlines()[1:]==(raw/'run.log').read_text().splitlines()[1:]
 print('Original verified including both arithmetic rejections; log matches except platform.',flush=True)
 d=tmp/'joint';run([py,'-B',str(a/'checks/upstream.py'),str(root),str(d)],tmp,'imports.json')
 env['LEAN_PATH']=str(d)
 def compile(n,f):
    target=d/(n+'.lean')
    if f!=target:shutil.copyfile(f,target)
    opt=['-c',n+'.c'] if n in ('Selector','Bridge','FiniteTables') else []
    log=run([lean,'-DwarningAsError=true','-DmaxHeartbeats=1600000','-o',n+'.olean',*opt,n+'.lean'],d,n+'.log')
    assert 'sorryAx' not in log and 'declaration uses' not in log
    print(n,hashfile(target),flush=True)
    return log
 old=a/'reference/earlier'
 for m in ['Causality','Cuts','Block','AuditSelect','AuditDecode']:
    if m=='AuditDecode':
        p=d/'AuditDecode.lean'
        p.write_text((old/'Decode.lean').read_text().replace('import Selector\n','import AuditSelect\n'))
    else: p=old/(('Selector' if m=='AuditSelect' else m)+'.lean')
    compile(m,p)
 files=[raw/'Selector.lean']+[a/'lean'/(n+'.lean') for n in ['Bridge','FiniteTables','RunBound','Stretch','Separation']]
 for f in files:compile(f.stem,f)
 ops=['l_Wire_System_packet','l_Wire_System_decode','l_Cross_Stream_receive','l_Cross_Table_emit','l_Cross_Table_read']
 c='\n'.join(p.read_text() for p in sorted(d.glob('*.c')))
 assert all(n+'(' in c for n in ops)
 assert 'l_Classical_choose' not in c
 (out/'emit.txt').write_text('C emitted; required entry points found, no l_Classical_choose symbol:\n'+'\n'.join(ops)+'\n')
 names=generate(files,d,['Separation','Stretch','FiniteTables'],'Index419')
 report(names,compile('Index419',d/'Index419.lean'),out/'theorems.json')
 probes="""import FiniteTables
open Cross.Table Wire
def a : Cross.Stream.Digits demo.t := Cross.Stream.unpack _ 4 7
#eval (pre demo demoCap 7, packTest) 
#eval (List.range 4).map (fun i => read demo demoCap 1 i (63 / demo.r.n (i+1) 4))
#eval (List.range 4).map (fun i => (a i).val)
""".replace('packTest','demo.cut demoCap 1')
 # Finite-table input 7 is the first rank; no deep suffix enumeration.
 (d/'Probes.lean').write_text(probes)
 sample=compile('Probes',d/'Probes.lean').splitlines()
 assert sample[0]=='(1, 4)' and sample[1]==sample[2],sample
 bad="""import Separation
example : Cross.Compare.covered Cross.Compare.small Cross.Compare.monotone 1 (by decide) :=
  Cross.Compare.limitFails
example : RCC18.Causal.Now Cross.Compare.small := Cross.Compare.strict.2.2
example : Wire.demo.cut Wire.demoCap 1 = 5 := by decide
"""
 (d/'No.lean').write_text(bad)
 neg=run([lean,'No.lean'],d,'counter.log',False)
 assert neg.count('error:')==3 and neg.count('type mismatch')==2 and 'is false' in neg
 print('PASS: new negative controls 3; observed digits',sample)
