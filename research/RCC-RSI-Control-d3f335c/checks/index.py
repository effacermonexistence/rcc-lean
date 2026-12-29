"""Verify source-level evidence and generate a 56-row claim file + full index."""
from pathlib import Path
import re,json,csv,hashlib,sys,subprocess as sp
assert __debug__
root=Path(__file__).resolve().parents[1]
ev=root/'evidence'
logs=ev/'build'
raw=(logs/'Integrated.json').read_text()
ix=json.loads(raw)
sha=lambda x:hashlib.sha256(x).hexdigest()
make='--make' in sys.argv
def emit(path,s):
    if make:
        with (root/path).open('x') as f:f.write(s)
    assert (root/path).read_text()==s,path
assert len(ix)==971
assert len([k for k,v in ix.items() if v['kind']=='theorem'])==503
assert (ev/'verify.log').read_text().strip().endswith('named axiom audit and controls')
sp.run([sys.executable,'-B',root/'checks/pins.py'],check=True)
for key in ('Joint-Control','Minimum-Trust','Integrated'):
    names=json.loads((logs/(key+'.json')).read_text())
    axs=(logs/(key+'-axioms.log')).read_text().splitlines()
    statements=(logs/(key+'-check.log')).read_text().splitlines()
    assert len(axs)==len(names)
    for (k,v),l in zip(names.items(),axs):
        f=root/v['file']
        assert sha(f.read_bytes())==v['sha256'] and k.split('.')[-1] in f.read_text().splitlines()[v['line']-1]
        assert k in ix and ix[k]['sha256']==v['sha256']
        assert l.startswith("'"+k+"' ") and sorted(l.split('[')[-1][:-1].split(', ') if '[' in l else [])==v['axioms']==ix[k]['axioms']
        assert set(v['axioms'])<=set(['propext','Classical.choice','Quot.sound'])
        assert '[' in l or l.endswith('does not depend on any axioms')
        if v['kind']=='theorem':assert any(row.startswith(k+' ') for row in statements),k
    if key!='Integrated':
        assert (logs/(key+'-replay.log')).read_text().splitlines()[1:]==(root/'original'/key/'verification.log').read_text().splitlines()[1:]
mods=json.loads((logs/'modules.json').read_text())
assert len(mods)==71
for k,m in mods.items():
    b=(root/m['file']).read_bytes()
    assert sha(b)==m['raw']
    assert sha(b.replace(b'import Cuts\n',b'import AuthorityCuts\n',1) if k=='Relay' else b)==m['compiled']
assert (logs/'Negative.log').read_text().count('error: type mismatch')==16
assert not (logs/'Positive.log').read_text().strip()
with (root/'CLAIMS.tsv').open() as f: rows=list(csv.DictReader(f,delimiter='\t'))
assert len(rows)==56 and {v['name'] for v in rows}=={k for k,v in ix.items() if v['kind']=='theorem' and v['group'].endswith('/new')}
def ax(v):return ''.join(dict(zip(['propext','Quot.sound','Classical.choice'],'PQC'))[s] for s in v['axioms']) or '–'
legend='P = propext · C = Classical.choice · Q = Quot.sound · – = no axiom dependencies. File links point to the archived original, not a rewritten source. Lines are one-based.'
ls=['# GPT handoff · Claim-by-claim comparison','',
'Target: [d3f335cf](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust). All 56 new named theorems reproduced. PASS refers to the exact Lean types. The final column is our interpretation and adversarial comparison, not an upstream claim.','',legend,'',
'[Integrated findings](HANDOFF.md) · [Axiom audit](evidence/build/Integrated-axioms.log) · [Source and version inventory](evidence/build/Integrated.json) · [Reductions](PRIOR.md)','']
for pack in ('Joint-Control','Minimum-Trust'):
    ls+=['## '+pack,'','Declaration · line | Dependencies | Assessment | Exact scope and adversarial result','---|---|---|---']
    for row in rows:
        k=row['name'];v=ix[k]
        if not v['group'].startswith(pack):continue
        path='https://github.com/effacermonexistence/rcc-lean/blob/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust/'+v['file'].split('/',1)[1]
        ls.append(f"[`{k}` · {v['line']}]({path}#L{v['line']}) | {ax(v)} | {row['assessment']} | {row['meaning and test']}")
    ls+=['']
emit('CLAIMS.md','\n'.join(ls)+'\n')
ls=['# Integrated theorem index · 503 distinct source-level theorems','',legend,'',
'The three shared modules are counted once. The 71 added here include helper lemmas and counterexamples. This is not a count of new scientific findings. See [machine-readable inventory](evidence/build/Integrated.json).','']
for g,num in [('lean',71),('Joint-Control/new',26),('Minimum-Trust/new',30),('Joint-Control/inherited',202),('prior',174)]:
    records={k:v for k,v in ix.items() if v['kind']=='theorem' and v['group']==g}
    assert len(records)==num
    ls+=['## '+g+' · '+str(num),'']
    for p in dict.fromkeys(v['file'] for v in records.values()):
        ls+=['### ['+p+']('+p+')','','Line | Name | Dependencies','---:|---|---']
        for k,v in records.items():
            if v['file']==p:ls.append(f"{v['line']} | `{k}` | {ax(v)}")
        ls+=['']
emit('INDEX.md','\n'.join(ls)+'\n')
print('PASS 56 submitted claim reviews; 503 unique theorems; 971 source names; 71 module identities')
if not make:
    assert json.loads(sp.check_output([sys.executable,'-B',root/'checks/finite.py']))==json.loads((ev/'finite.json').read_text())
    assert json.loads(sp.check_output([sys.executable,'-B',root/'checks/solver.py']))==json.loads((ev/'witnesses.json').read_text())
    for f in root.glob('*.md'):
        for link in re.findall(r'\]\(([^)\n]+)\)',f.read_text()):
            if not link.startswith(('https:','http:','#')):assert (root/link.split('#')[0]).exists(),(f,link)
    print('PASS finite results and relative document links')

