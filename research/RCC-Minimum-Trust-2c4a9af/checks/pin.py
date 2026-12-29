from pathlib import Path
import hashlib,sys,zipfile,json
assert __debug__
root=Path(__file__).resolve().parents[1]
base=root/'original'
commit='2c4a9affe6d3a5ae35289239a1b33fde75b56a94'
wanted='69be04b88b45e035def5afdbfe1fcb91277649adc82d6192390f968a0a556ef3'
t=json.loads((root/'evidence/tree.json').read_text())
assert not t['truncated'] and len(t['files'])==41 and json.loads((root/'evidence/commit.json').read_text())['sha']==commit
def sha(b):return hashlib.sha256(b).hexdigest()
if len(sys.argv)>1:
 p=Path(sys.argv[1])
 base.mkdir()
 with zipfile.ZipFile(p/'main.zip') as tree:
  assert tree.comment.decode()==commit and tree.testzip()==None
  for f in t['files']:
   dst=base/Path(f['path']).name
   assert f['path']=='safety-design/'+dst.name
   v=tree.read('effacermonexistence-rcc-lean-'+commit[:7]+'/'+f['path'])
   if dst.suffix=='.zip':assert v==(p/'original.zip').read_bytes() and sha(v)==wanted
   with dst.open('xb') as out:out.write(v)
for f in t['files']:
 v=(base/Path(f['path']).name).read_bytes()
 assert len(v)==f['size'] and hashlib.sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest()==f['sha']
print(commit,'41 Git objects match')
for name in ['ARCHIVE.sha256','SHA256SUMS']:
 lines=(base/name).read_text().splitlines()
 for line in lines:
  h,n=line.split(maxsplit=1)
  assert sha((base/n).read_bytes())==h
 print(name,len(lines),'verified')
arc=base/'RCC-Safety-Design-Lean.zip'
assert sha(arc.read_bytes())==wanted
with zipfile.ZipFile(arc) as z:
 assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==38
 for f in z.namelist():
  assert Path(f).name==f and z.read(f)==(base/f).read_bytes()
 print(wanted,'38/38 identical; outside ZIP:',sorted(set(x.name for x in base.iterdir())-set(z.namelist())))
