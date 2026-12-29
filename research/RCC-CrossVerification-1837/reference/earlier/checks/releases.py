"""Check public release hashes, tag objects and per-file packaged content. No extraction."""
from pathlib import Path
import hashlib, io, json,sys,subprocess as s,zipfile
ev=Path(__file__).resolve().parents[1]/'evidence'
tags=dict(x.split() for x in (ev/'public-tags.tsv').read_text().splitlines())
base=Path(sys.argv[1])
def git(*args):return s.check_output(['git',*args],cwd=base)
def sha(x):return 'sha256:'+hashlib.sha256(x).hexdigest()
for entry in json.loads((ev/'public-releases.json').read_text()):
 tag=entry['tag']
 assert git('rev-parse',tag).decode().strip()==tags['refs/tags/'+tag]
 print(tag,git('rev-parse',tag+'^{commit}').decode().strip(),flush=True)
 manifest={x['name']:x['digest'] for x in entry['manifest']}
 src=zipfile.ZipFile(io.BytesIO(git('archive','--format=zip',tag)))
 tree={n:sha(src.read(n)) for n in src.namelist() if not n.endswith('/')}
 for n,expected in manifest.items():
  url=entry['url'].replace('/tag/','/download/')+'/'+n
  r=s.run(['curl','-qfsSL','--retry','1','--proto','=https','--max-time','48',url],stdout=s.PIPE)
  if r.returncode or sha(r.stdout)!=expected:print(n,'UNCONFIRMED',len(r.stdout),flush=True);continue
  print(n,expected,'MATCH',flush=True)
  if n=='rcc-lean-'+tag[1:]+'.zip':
   z=zipfile.ZipFile(io.BytesIO(r.stdout))
   paths=[x for x in z.namelist() if not x.endswith('/')]
   assert len(paths)==len(set(paths))
   zp={x:sha(z.read(x)) for x in paths}
   arch=max([zp, {x.partition('/')[2]:h for x,h in zp.items()}],key=lambda p:len(set(tree)&set(p)))
   print('tag files',len(tree),'package files',len(paths),'same content',sum(tree.get(x)==v for x,v in arch.items()),'tag-only',sorted(tree.keys()-arch.keys())[:5],'package-only',sorted(arch.keys()-tree.keys())[:5],'different',sorted(k for k in arch.keys()&tree.keys() if arch[k]!=tree[k])[:5],flush=True)
