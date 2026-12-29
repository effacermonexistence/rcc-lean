from pathlib import Path
import hashlib,re,json,shutil,zipfile
def hashb(b):return hashlib.sha256(b).hexdigest()
order='Retire AuthorityFree Quorum Swap Memory Transport Channel Shield Margin JointShield Limits Refusal Cover Engine Implementation Omission Trace EventStack Infinity BoundaryAdaptive Change ScopeTest'.split()
def stage(lua,d):
    table={}
    for name in ['Execution-Boundary','Replaceable-Control','Hostile-Coalition','Refusal']:
        p=lua/'originals'/('RCC-'+name+'-Lean.zip')
        with zipfile.ZipFile(p) as z:
            for f in (lua/'src'/name).glob('*.lean'):
                raw=f.read_bytes()
                assert z.read(f.name)==raw
                if f.stem=='Run':continue
                n={'Stack':'EventStack','Adaptive':'BoundaryAdaptive'}.get(f.stem,f.stem)
                b=raw.replace(b'import Stack\n',b'import EventStack\n') if n=='BoundaryAdaptive' else raw.replace(b'import Adaptive\n',b'import BoundaryAdaptive\n') if n=='Change' else raw
                dest=d/(n+'.lean')
                if dest.exists():assert dest.read_bytes()==b,(name,n)
                else:dest.write_bytes(b)
                table[name+'/'+f.name]=dict(source=hashb(raw),module=n,compiled=hashb(b))
    f=lua/'originals/RCC-ScopeTest.lean'
    shutil.copyfile(f,d/'ScopeTest.lean')
    table[f.name]=dict(source=hashb(f.read_bytes()),module='ScopeTest',compiled=hashb(f.read_bytes()))
    assert {v['module'] for v in table.values()}==set(order+['Team','Growth','Stop'])
    return table
if __name__=='__main__':
    import sys
    print(json.dumps(stage(*map(Path,sys.argv[1:])),indent=1,sort_keys=True))
