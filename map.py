"""Generate the source occurrence map. Never total different snapshots."""
from pathlib import Path
import json,hashlib,zipfile,collections
from replay_originals import root
def sha(b):return hashlib.sha256(b).hexdigest()
def read(f):return json.loads((root/f).read_bytes())
ledger=collections.defaultdict(list)
def add(name,group,path,line,source,ax,detail=''):
    assert set(ax)<={'propext','Classical.choice','Quot.sound'}
    ledger[name].append([group,path,str(line),source,','.join(sorted(ax)),detail])
for group,index in [('RCC-Minimum-Trust-2c4a9af','proofs/INDEX'),('RCC-RSI-Control-d3f335c','build/Integrated'),('RCC-RSI-Endogenous','logs/INDEX'),('RCC-RSI-Mutable-Trust','logs/INDEX')]:
    with zipfile.ZipFile(root/'artifacts'/(group+'.zip')) as z:
        a=json.loads(z.read(group+'/evidence/'+index+'.json'))
        files={}
        for name,v in a.items():
            if v['kind']!='theorem':continue
            f=v['file']
            if f not in files:files[f]=z.read(group+'/'+f)
            assert sha(files[f])==v['sha256'] and name.split('.')[-1] in files[f].decode().splitlines()[v['line']-1]
            add(name,group,f,v['line'],v['sha256'],v['axioms'])
cat=read('evidence/catalog.json')
for k,v in cat.items():
    if not v['theorem']:continue
    for p in v['snapshots']:
        f='src/'+p+'/'+v['module']+'.lean'
        if v['module']=='ScopeTest':f='originals/RCC-ScopeTest.lean'
        add(v['name'],'Lua/'+p,f,v['line'],v['source'],v['axioms'],k)
idx=read('evidence/bridge/INDEX.json')
out=['# Integrated theorem index','','See [types](evidence/bridge/Types.log), [transitive axioms](evidence/bridge/Axioms.log), [all snapshot occurrences](evidence/map.tsv) and the [strict Lua dependency index](evidence/catalog.json). This is not a sum across releases.','','|Theorem|Source|Dependencies|','|---|---|---|']
for name,v in idx.items():
    if v['kind']!='theorem':continue
    assert sha((root/v['source']).read_bytes())==v['sha']
    add(name,'Cross',v['source'],v['line'],v['sha'],v['axioms'])
    out+=['| '+name+' | ['+v['source'][6:]+':'+str(v['line'])+']('+v['source']+'#L'+str(v['line'])+') | '+(', '.join(v['axioms']) or 'none')+' |']
(root/'INDEX.md').write_text('\n'.join(out)+'\n')
def emit(path,rows):
    (root/'evidence'/path).write_text('\n'.join('\t'.join(a) for a in rows)+'\n')
emit('map.tsv',[['name','package','file','line','source-sha256','axioms','lua-key']]+
    [[n,*r] for n,rs in sorted(ledger.items()) for r in rs])
collision=[['name','different-source-hashes','different-lua-provenances','lua-type-forms','lua-direct-proof-dep-sets']]
for name,rs in sorted(ledger.items()):
    keys={r[-1] for r in rs if r[-1]}
    hashes={r[3] for r in rs}
    if len(keys)>1 or len(hashes)>1:
        collision.append([name,str(len(hashes)),str(len(keys)),str(len({cat[k]['type'] for k in keys})),str(len({tuple(cat[k]['deps']) for k in keys}))])
emit('collisions.tsv',collision)
print('Same spelling, different source or closure:',len(collision)-1)
print('Cross-snapshot theorem totals intentionally not inferred.')

