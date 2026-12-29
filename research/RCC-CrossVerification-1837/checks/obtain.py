"""Acquire both public files into an empty folder; write only verified bytes."""
from pathlib import Path
import subprocess as sp,sys,hashlib,zipfile,io
pin='676d4979bf794ed618fec30f5908f994c685e5d6'
base=f'https://raw.githubusercontent.com/effacermonexistence/rcc-lean/{pin}/selector-review/'
expected={'RCC-Selector-Lean.zip':(17900,'87bfb86e479845936c07444e2b25bbf726214508ed7eaba4e8f0f29f8475fb19'),'RCC-Independent-Audit.ko.md':(13617,'8e5efca517ba332e2dd2f7e087f99a7a8dad32df4aa66b5b5f293a1001bc3d69')}
assert __debug__
p=Path(sys.argv[1])
p.mkdir(exist_ok=True)
for name, pair in expected.items():
 file=p/name
 if not file.is_file():
  data=sp.check_output(['curl','-qfsSL','--proto','=https','--max-time','25','--retry','2',base+name])
  assert pair==(len(data),hashlib.sha256(data).hexdigest()),'Bad response: '+name
  with file.open('xb') as f:f.write(data)
 data=file.read_bytes()
 assert pair==(len(data),hashlib.sha256(data).hexdigest())
 print(base+name,*pair,'MATCH',flush=True)
z=zipfile.ZipFile(p/'RCC-Selector-Lean.zip')
assert sum(x.file_size for x in z.infolist()) < 4000000
assert z.testzip() is None
for i in z.infolist(): print(i.filename,i.file_size,hashlib.sha256(z.read(i)).hexdigest())
