"""Independently check a Control Lab model+result export, no calls to engine.js.
Use only for finite review models. The JSON envelope is not proof of source authenticity."""
import sys,json,hashlib
from pathlib import Path
from itertools import product
from independent.reference import Reference,require

def unique(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),'duplicate JSON key')
    return d

def name(s):
    require(type(s)==str and s.strip() and len(s.encode('utf-16-le'))<=200,'label')
    return s

def names(a,n):
    require(type(a)==list and 1<=len(a)<=n and len({name(x) for x in a})==len(a),'name list')
    return a

def model(m):
    require(set(m)==set('name initial states commands actions rules'.split()),'schema')
    name(m['name'])
    require(type(m['states'])==list,'states')
    for s in m['states']:
        require(set(s)=={'id','sensor','safe'} and type(s['safe'])==bool,'state')
        name(s['sensor'])
    ids=names([s['id'] for s in m['states']],10)
    require(set(names(m['initial'],len(ids)))<=set(ids),'initial')
    expect=set(product(ids,names(m['commands'],6),names(m['actions'],10)))
    require(type(m['rules'])==list and len(m['rules'])==len(expect),'rule count')
    for x,c,a,row in m['rules']:
        expect.remove((x,c,a))
        require(type(row)==list and len(row)<=40,'outcomes')
        for t in row:
            require(type(t)==list and len(t)==3 and t[0] in ids and type(t[2])==bool,'outcome')
            name(t[1])
    require(not expect,'missing transition')

def check(o):
    require(set(o)=={'model','result'},'expected model/result envelope')
    m=o['model'];r=o['result'];model(m)
    require(r['name']==m['name'] and type(r['version'])==int and r['version']==1,'name/version')
    def num(v):
        if isinstance(v,dict):
            for k,w in v.items():
                if k in ['initial','states','sensors','firstK','minK','bits','firstBits','id','rank','i','part','k','work'] and not (k=='states' and isinstance(w,list)) and w is not None:
                    require(type(w)==int and w>=0,'invalid number')
                num(w)
        if isinstance(v,list):
            for i in v:num(i)
    num(r)
    game=Reference(m)
    require(not game.check(r),'detached refutation node')
    return dict(game.verdict(),model_sha256=hashlib.sha256(json.dumps(m,sort_keys=True,
        ensure_ascii=False,separators=(',',':')).encode()).hexdigest(),check='finite model / policy / lower evidence only')

if __name__=='__main__':
    try:
        b=Path(sys.argv[1]).read_bytes()
        require(len(b)<=32*1024**2,'file budget exceeded')
        print(json.dumps(check(json.loads(b,object_pairs_hook=unique)),ensure_ascii=False))
    except Exception as e:
        print('NOT VERIFIED:',str(e)[:180],file=sys.stderr);sys.exit(2)
