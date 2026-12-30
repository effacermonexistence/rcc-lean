"""Optional tools for add-on B. Run only in a private scratch directory."""
from pathlib import Path
import hashlib,subprocess as sp,tarfile,zipfile,concurrent.futures
P=[
 ('storm.whl','https://files.pythonhosted.org/packages/72/59/52e090f15c5060d95f403ec2828c60661067d5929256357ea886dbfc88ab/stormpy-2.0.0-cp312-cp312-macosx_15_0_arm64.whl','bcfe923cc5e2d60dedb4410bf9ce5dcbff6353ba16ed34400858ca90b34534d9'),
 ('deprecated.whl','https://files.pythonhosted.org/packages/82/f0/07de837adfa09d592747b82fd74316e88285d2d7057551f30e4b5ef81bd8/deprecated-3.0.1-py3-none-any.whl','eda314c115e8bc0fe52b90a6869e19240ac3cedb7449adfdba5981cf9ef693e1'),
 ('wrapt.whl','https://files.pythonhosted.org/packages/d5/ca/a61d994df49fa422abd859e525e04b95ef2888e3818a0f451aa7d4d3527f/wrapt-2.5.2-cp312-cp312-macosx_11_0_arm64.whl','e57d79e3338b3cecee1dd80d6ef8f945f8ea7b92f0d8d5591f840ffa0afc14dc'),
 ('prism.tar.gz','https://github.com/prismmodelchecker/prism/releases/download/v4.12/prism-4.12-mac64-arm.tar.gz','1a87711b93c68d50a943010dfb85eb7c183c3f8a020004f770beb4965ab4bde4')]
def acquire(t):
 n,u,h=t
 f=Path(n)
 if not f.exists() or hashlib.sha256(f.read_bytes()).hexdigest()!=h:
  sp.run(['curl','-fsSL','--retry','2','--proto','=https','--max-time','90',u,'-o',n],check=True)
 if hashlib.sha256(f.read_bytes()).hexdigest()!=h:raise ValueError(n+str(f.stat().st_size))
 print(n,'hash OK',flush=True)
 if n.endswith('.whl'):
  with zipfile.ZipFile(f) as z:z.extractall('libs')
 else:
  with tarfile.open(f) as z:z.extractall('prism',filter='data')
with concurrent.futures.ThreadPoolExecutor(4) as e:list(e.map(acquire,P))
