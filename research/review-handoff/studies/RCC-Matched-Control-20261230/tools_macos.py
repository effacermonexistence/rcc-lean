from pathlib import Path
import hashlib,subprocess as sp,tarfile,zipfile,concurrent.futures
P=[
 ('z3.whl','https://files.pythonhosted.org/packages/63/33/a3d5d2eaeb0f7b3174d57d405437eabb2075d4d50bd9ea0957696c435c7b/z3_solver-4.15.4.0-py3-none-macosx_13_0_arm64.whl','407e825cc9211f95ef46bdc8d151bf630e7ab2d62a21d24cd74c09cc5b73f3aa'),
 ('sat.whl','https://files.pythonhosted.org/packages/3d/40/1cd1b053009cac47855ca6d7c505cb48a23ab0406e3da4ec8916c91114ac/python_sat-1.9.dev28-cp312-cp312-macosx_11_0_arm64.whl','5807fb9f4f9701df532345d525d9482f1878e32d5ef49f950aa4c775aa2410b6'),
 ('tla2tools.jar','https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar','660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8'),
 ('runtime.tar.gz','https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_aarch64_mac_hotspot_21.0.13.1_2.tar.gz','848feb1906c7de79de4f8391636042193fbd46eff86e26299506c4656f62c260')]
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
 if n=='sat.whl':
  with zipfile.ZipFile(f) as z:z.extractall('libs')
 if n=='runtime.tar.gz':
  with tarfile.open(f) as z:z.extractall('jre',filter='data')
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(acquire,P))
