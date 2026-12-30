from pathlib import Path
import hashlib,subprocess as sp,tarfile,zipfile,concurrent.futures
P=[
 ('z3.whl','https://files.pythonhosted.org/packages/63/33/a3d5d2eaeb0f7b3174d57d405437eabb2075d4d50bd9ea0957696c435c7b/z3_solver-4.15.4.0-py3-none-macosx_13_0_arm64.whl','407e825cc9211f95ef46bdc8d151bf630e7ab2d62a21d24cd74c09cc5b73f3aa'),
]
def acquire(t):
 n,u,h=t
 f=Path(n)
 if not f.exists() or hashlib.sha256(f.read_bytes()).hexdigest()!=h:
  sp.run(['curl','-fsSL','--retry','2','--proto','=https','--max-time','60',u,'-o',n],check=True)
 if hashlib.sha256(f.read_bytes()).hexdigest()!=h:raise ValueError(n+str(f.stat().st_size))
 print(n,'hash OK',flush=True)
 if n=='z3.whl':
  with zipfile.ZipFile(f) as z:
   Path('z3').write_bytes(z.read(next(k for k in z.namelist() if k.endswith('/bin/z3'))))
   Path('z3').chmod(0o700)
acquire(P[0])
