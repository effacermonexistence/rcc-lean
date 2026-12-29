"""Group pinned dependency sources in topological order for low-I/O builds.
No external proofs are distributed here. Preserve the licensed upstream files.
Each source's body is unchanged; only header imports and section boundaries move.
"""
from pathlib import Path
import re,hashlib,json,sys
REV='75e0bc940574298e3fdd1cf77934328d544fe1ee'
def prepare(root,destination):
    sections={}
    def visit(module):
        if module in sections:return
        path=root/(module.replace('.','/')+'.lean')
        data=path.read_text()
        header,body=data.split('@[expose] public section')
        own=re.findall(r'^(?:public )?import (Matveev\.[A-Za-z0-9_.]+)',header,re.M)
        ml=re.findall(r'^(?:public )?import (Mathlib\.[A-Za-z0-9_.]+)',header,re.M)
        assert 'module' in header and path.resolve().is_relative_to(root.resolve())
        assert not re.sub(r'/-[\s\S]*?-/|--[^\n]*|^module$|^(?:public )?import [\w.]+','',header,flags=re.M).strip()
        for child in sorted(own):visit(child)
        sections[module]=(body,ml,hashlib.sha256(data.encode()).hexdigest())
    visit('Matveev.StatementCheck')
    assert len(sections)==160
    dst=destination;dst.mkdir(exist_ok=True)
    # Preserve original import order and private imports for this source.
    source='Matveev.WeightedLength'
    content=(root/'Matveev/WeightedLength.lean').read_bytes()
    (dst/'HeightPrelude.lean').write_bytes(content)
    entry=sections.pop(source)
    old='HeightPrelude'; groups=[dict(name=old,sources={source:entry[2]},imports=entry[1],sha=entry[2])]
    for i in range(0,len(sections),24):
        names=list(sections)[i:i+24]
        name='Layer'+str(i//24)
        libs=sorted(set(x for k in names for x in sections[k][1]))
        text='module\n'+('public import '+old+'\n' if old else '')+''.join('public import '+x+'\n' for x in libs)
        for n in names:
            text+='\n-- '+n+'\n@[expose] public section'+sections[n][0]+'\nend\n'
        if i+24>=len(sections):text+='\n#print axioms Matveev.StatementCheck.two_three\n'
        (dst/(name+'.lean')).write_text(text)
        groups.append(dict(name=name,sources={n:sections[n][2] for n in names},imports=libs,sha=hashlib.sha256(text.encode()).hexdigest()))
        old=name
    return dict(revision=REV,layers=groups)

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    result=prepare(Path(sys.argv[1]),Path(sys.argv[2]))
    locked=here/'upstream.json'
    if locked.exists():assert json.loads(locked.read_text())==result
    else:
        with locked.open('x') as f:f.write(json.dumps(result,indent=1)+'\n')
    print('Verified dependency inputs: 160 source files,',len(result['layers']),'groups.')
