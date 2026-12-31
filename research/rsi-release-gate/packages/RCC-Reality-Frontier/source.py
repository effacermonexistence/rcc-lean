"""Read-only file, tree and lineage checks; use Python 3.12 without -O."""
from pathlib import Path
import json,hashlib,zipfile
from build import root,sha
pins={
 'RCC-Reality.zip':'9236f6e442345d20209efbf29f97446735468cc96cb1e986106aeb1c02abfdf9',
 'RCC-Reality.ko.md':'27e594909e9bc0c903fda9f5f923d2375bde859fd7ab2ff3ad0553f9ab8858be',
 'RCC-Autonomy-Frontier.zip':'d055f776b12555329fb69c470bf7f9544d0264da6ba0ea21ae4fc43f891d1a3c',
 'RCC-Autonomy.zip':'c157c676fcb70e0282839b460341a4648d7c75c92df5b997d3a54420038b8ce4',
 'RCC-Moving.zip':'3d904b096778204997bdede0fa319d5f3f45d045f2637617969f81ff89f46d1d',
 'RCC-Minimum-Trust-Lean.zip':'e76b22dd7822ceb80220012b6d7f6ad543e2cf1d3525039c7dfc367e05da9bf1',
 'RCC-Five-Rate-Frontier.zip':'d76c2f5a97db6e80be44805b6dcc2b5782bb2a0adaddcbd7014f7912ab499b8f'}
a=root/'originals'
def archive(name):
    with zipfile.ZipFile(a/name) as z:
        assert z.testzip() is None
        fs={i.filename:z.read(i) for i in z.infolist() if not i.is_dir()}
        assert len(fs)==sum(not i.is_dir() for i in z.infolist())
    return fs
def compare():
    assert __debug__
    for p,h in pins.items():
        assert sha((a/p).read_bytes())==h,p
        print(h,p)
    c=json.loads((a/'commit.json').read_text())
    assert c['sha']=='87f98ac760f162a21c1088bce847ab2b54202a74'
    assert c['parents']==['609579a469f4c1cd04c240cc445c500731dc0c8b']
    tree={v['filename'].split('research/rcc-reality/')[1]:v['sha'] for v in c['files']}
    top=archive('RCC-Reality.zip')
    assert set(top)|{'RCC-Reality.zip'}==set(tree) and len(tree)==12
    assert (a/'RCC-Reality.zip').stat().st_size==11901
    assert (a/'RCC-Reality.ko.md').stat().st_size==6935
    assert top['RCC-Reality.ko.md']==(a/'RCC-Reality.ko.md').read_bytes()
    for f,h in tree.items():
        data=(a/f).read_bytes() if f.endswith('.zip') else top[f]
        assert hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()==h,f
    for fn,v in top.items():assert v==(root/'reality'/fn).read_bytes()
    for row in top['SHA256SUMS'].decode().splitlines():
        h,f=row.split(None,1);assert sha(top[f])==h
    print('Reality: 12 Git blobs; 11 members; 10 manifest rows; identical standalone report')
    front=archive('RCC-Autonomy-Frontier.zip')
    for line in front['RCC-Autonomy-Frontier/SHA256SUMS.txt'].decode().splitlines():
        h,f=line.split('  ',1);assert sha(front['RCC-Autonomy-Frontier/'+f])==h
    src={Path(f).name:v for f,v in front.items() if Path(f).parts[1] in ['prior','proof','upstream'] and f.endswith('.lean') and not f.endswith('/Reject.lean')}
    assert len(src)==125
    for k,v in src.items():assert (root/'inherited'/k).read_bytes()==v
    print('Local integration: 125 modules identical to the frozen parent')
    for name,num in [('RCC-Minimum-Trust-Lean',8),('RCC-Five-Rate-Frontier',103),('RCC-Autonomy',8),('RCC-Moving',5)]:
        z=archive(name+'.zip')
        seen=0
        for k,b in z.items():
            p=Path(k)
            if p.suffix!='.lean' or p.stem=='Reject':continue
            if name=='RCC-Five-Rate-Frontier':
                if p.parts[1] not in ('base','proof'):continue
            elif len(p.parts)!=1:continue
            value=src.get(p.name) if p.name in src else (root/'trust'/p.name).read_bytes()
            assert value==b,k
            seen+=1
        assert seen==num,(name,seen)
        print(name,seen,'research modules byte matched')
if __name__=='__main__': compare()
