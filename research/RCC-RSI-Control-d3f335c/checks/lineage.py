"""Optional audit against both previous private bundles. No changes to either."""
from pathlib import Path
import zipfile,sys,json,hashlib
root=Path(__file__).resolve().parents[1]
P=root/'prior'
D=root/'original'
def sha(b):return hashlib.sha256(b).hexdigest()
def compare(x,y):
    assert x.read_bytes()==y.read_bytes(),x
    return sha(x.read_bytes())
assert __debug__
earlier=Path(sys.argv[1])
cross=Path(sys.argv[2])
def authority(base,h):
    z=base.with_suffix('.zip')
    assert sha(z.read_bytes())==h
    with zipfile.ZipFile(z) as arc:
        assert arc.testzip() is None
        for name in arc.namelist():
            assert name.startswith(base.name+'/') and arc.read(name)==(base.parent/name).read_bytes()
    print(base.name,h,'matches archived bytes')
authority(earlier,'6c13142221a3905b88e383a6ffe966d3dac2a7ad3bd00ce5ce03dc3801c75c45')
authority(cross,'e6fcf149ad9e4b1a9b8c8f2dff1310399207fd23da7d727aaaaa1a6accfb340b')
with zipfile.ZipFile(cross/'reference/rcc-lean-1.8.0.zip') as release:
    assert release.comment.decode()=='573500af82302f4cf9cb842994eca4438d4d2f4d'
    for n,key in json.loads((root/'evidence/history.json').read_text()).items():
        assert (P/(n+'.lean')).read_bytes()==release.read('rcc-lean-1.8.0/'+key)
    idx=json.loads(release.read('rcc-lean-1.8.0/sustainable/index.json'))
    mapping={Path(v).name:v for v,_ in idx.values()}
    for f in sorted((D/'Joint-Control').glob('*.lean')):
        if f.stem in 'Cuts Block Decode Selector'.split():print('Cross',f.name,compare(f,cross/'reference/earlier/lean'/f.name))
        elif f.stem in 'Team Growth Stop Control Design'.split():print('Safety',f.name,compare(f,earlier/'original'/f.name))
        elif f.stem=='Lease':
            assert f.read_bytes()==(earlier/'original'/f.name).read_bytes().replace(b'import Projection',b'import Control',1)
            print('Lease identical except first import')
        elif f.stem not in ('Joint','Online','Example'):
            assert f.read_bytes()==release.read('rcc-lean-1.8.0/'+mapping[f.name])
            print('Public 1.8',f.name,'MATCH')
for f in sorted(P.glob('*.lean')):
    if f.stem not in json.loads((root/'evidence/history.json').read_text()):
        ref=cross/'reference/earlier/lean' if f.stem=='Causality' else earlier/('reference' if (earlier/'reference'/f.name).exists() else 'lean')
        print('Prior',f.name,compare(f,ref/f.name))
for stem in ['Team','Growth','Stop']:
    print('Shared',stem,compare(D/'Minimum-Trust'/(stem+'.lean'),D/'Joint-Control'/(stem+'.lean')))
