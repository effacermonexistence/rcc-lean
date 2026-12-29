"""Fail closed on source or evidence mismatch. Pass --write only for a fresh index."""
import json,re,sys,hashlib,subprocess as sp
from pathlib import Path
assert __debug__
root=Path(__file__).resolve().parents[1]
ev=root/'evidence'
logs=ev/'proofs'
index=json.loads((logs/'INDEX.json').read_text())
files=json.loads((logs/'modules.json').read_text())
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
assert len(files)==47 and len(index)==617
assert all(digest(p)==files[p.stem] for g in ['original','reference','lean'] for p in (root/g).glob('*.lean'))
sp.run([sys.executable,'-B',root/'checks/pin.py'],check=True)
assert (logs/'original.log').read_bytes()==(ev/'replay.log').read_bytes()
assert (logs/'original.log').read_text().splitlines()[1:]==(root/'original/verification.log').read_text().splitlines()[1:]
assert (ev/'build.log').read_text().strip().endswith('named axiom closures, paired controls')
statements=(logs/'Statements.log').read_text().splitlines()
deps=(logs/'Everything.log').read_text().splitlines()
assert len(deps)==len(index)
assert not (logs/'Positive.log').read_text().strip()
assert (logs/'Negative.log').read_text().count('error: type mismatch')==12
out=['# Theorem index · minimum trust','',
'P = propext, C = Classical.choice, Q = Quot.sound, – = no axiom dependency. The references are comparison inputs, not discoveries. The JSON also includes definitions and structures.','',
'[All signatures](evidence/proofs/Statements.log) · [Every explicit name and SHA-256](evidence/proofs/INDEX.json) · [Transitive dependencies](evidence/proofs/Everything.log)','']
for folder,expected in [('lean',(234,106,4)),('original',(238,131,30)),('reference',(145,72,32))]:
 batch={k:r for k,r in index.items() if r['file'].startswith(folder+'/')}
 th=[s for s in batch.values() if s['kind']=='theorem']
 numbers=(len(batch),len(th),sum(not s['axioms'] for s in th))
 assert numbers==expected
 print(folder,numbers)
 out+=['## '+folder+' · '+str(len(th))+' theorems and lemmas','']
 for path in dict.fromkeys(r['file'] for r in batch.values()):
    p=root/path
    lines=p.read_text().splitlines()
    out+=['### ['+p.name+']('+path+')','','Line | Name | Axioms','---:|---|:---']
    for k,r in batch.items():
        if r['file']!=path: continue
        assert digest(p)==r['sha256'] and k.split('.')[-1] in lines[r['line']-1]
        x,=[x for x in deps if x.startswith("'"+k+"' ")]
        assert sorted(x.split('[')[1][:-1].split(', ') if '[' in x else [])==r['axioms']
        label=''.join({'Classical.choice':'C','Quot.sound':'Q','propext':'P'}[ax] for ax in r['axioms'])
        if r['kind']=='theorem':
            assert any(v.startswith(k+' ') for v in statements),k
            out.append(f"{r['line']} | `{k}` | {label or '–'}")
    out.append('')
s='\n'.join(out)+'\n'
if '--write' in sys.argv:
 with (root/'INDEX.md').open('x') as f:f.write(s)
assert (root/'INDEX.md').read_text()==s
for py,name in [('finite','finite'),('synthesize','construct')]:
 assert json.loads(sp.check_output([sys.executable,'-B',root/('checks/'+py+'.py')]))==json.loads((ev/(name+'.json')).read_text())
for page in root.glob('*.md'):
 for ref in re.findall(r'\]\(([^)\n]+)\)',page.read_text()):
    if not ref.startswith(('http:','https:','#')):
        assert (root/ref.split('#')[0]).exists(),(page,ref)
print('PASS. Sources, explicit names, generated index, all 309 theorem signatures, numerical replay and internal document links.')
