"""Read-only independent comparison to parent packages, or check the embedded digests."""
import hashlib,sys,json,zipfile
from pathlib import Path
from compile import root,sha
def canonical(data):
    p={k:{q:v[q] for q in ('kind','line','sha256','axioms')} for k,v in data.items()}
    return hashlib.sha256(json.dumps(p,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def compare(index,folder=None):
    b=json.loads((root/'BASE.json').read_text())
    report={}
    for tag in b['packages']:
        rows={k:v for k,v in index.items() if tag in v['origins']}
        expected=canonical(rows)
        src=(folder/tag if folder is not None else None) if tag not in ('RCC-Local-Audit.zip','RCC-Moving.zip') else root/'originals'/tag
        if src is None:continue
        assert sha(src)==b['packages'][tag]['sha256'],tag
        with zipfile.ZipFile(src) as z:
            assert z.testzip() is None
            count=0
            for name,r in b['modules'].items():
                for p in r['origins']:
                    if p.startswith(tag+'!'):
                        assert z.read(p.split('!',1)[1])==(root/'base'/(name+'.lean')).read_bytes()
                        count+=1
            assert count==b['packages'][tag]['input_modules']
            where=[p for p in z.namelist() if p.endswith('/INDEX.json')][-1]
            original=json.loads(z.read(where))
            if 'Local-Audit' in tag:
                expected=canonical({k:v for k,v in index.items() if 'RCC-Action-Dependent-Control-20261230.zip' in v['origins']})
            if 'Moving' in tag:
                expected=canonical({k:v for k,v in index.items() if 'RCC-Control-Integration.zip' in v['origins']})
            assert canonical(original)==expected,tag
            report[tag]=dict(sha256=sha(src),source_modules_checked=count,index_path=where,
                    compared_declarations=len(original),index_projection_sha256=expected)
    return report
def check(index):
    logged=json.loads((root/'logs/parents.json').read_text())
    for tag,v in logged.items():
        src=tag if 'Local-Audit' not in tag else 'RCC-Action-Dependent-Control-20261230.zip'
        if 'Moving' in tag:src='RCC-Control-Integration.zip'
        assert v['index_projection_sha256']==canonical({k:r for k,r in index.items() if src in r['origins']})
    for tag,r in compare(index).items():assert r==logged[tag]
if __name__=='__main__':
    assert __debug__
    print(json.dumps(compare(json.loads(Path(sys.argv[1]).read_text()),Path(sys.argv[2])),indent=1))
