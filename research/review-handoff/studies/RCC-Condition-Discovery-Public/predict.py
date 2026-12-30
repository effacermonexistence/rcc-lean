"""Prediction path. Receives only anonymous descriptions. No reference policy files."""
from pathlib import Path
from collections import deque
from hashlib import sha256
from functools import lru_cache
import json,subprocess,sys
from discover import audit,profile,drop_one
def dump(p,x):p.write_text(json.dumps(x,separators=(',',':'))+'\n')
def load(f):return json.loads(Path(f).read_text())
def raw(g):
    return dict(name='raw',states=[dict(id=x,sensor=y,safe=True) for x,y in g['states']],
           initial=g['initial'],commands=g['commands'],actions=g['actions'],
           rules=[[x,c,a,[[y,o,True] for y,o in outcomes]] for x,c,a,outcomes in g['rules']])
def native(g):
    ids=[str(i) for i in range(len(g['values']))]
    return dict(name='raw',states=[dict(id=i,sensor='_',safe=True) for i in ids],
        initial=[ids[g['start']]],commands=[str(i) for i in range(len(g['edges']))],actions=['tick'],
        rules=[[str(x),str(a),'tick',[[str(y),''.join(map(str,g['values'][y])),True] for y in out]]
               for a,t in enumerate(g['edges']) for x,out in enumerate(t)])
def runlab(ms):
    j="const solve=require(process.argv[1]); console.log(JSON.stringify(JSON.parse(require('fs').readFileSync(0,'utf8')).map(m=>solve(m))))"
    result=json.loads(subprocess.check_output(['node','-e',j,str(Path(__file__).resolve().parent/'src/engine.js')],
               input=json.dumps(list(ms.values())),text=True,timeout=60))
    assert len(result)==len(ms)
    return dict(zip(ms,result))
def onestep(g):
    return {(i,tuple(g['values'][x]),tuple(g['values'][y])) for i,t in enumerate(g['edges']) for x,ys in enumerate(t) for y in ys}
def newtrace(old,new):
    """Exact non-inclusion of public (input,whole-output-vector) finite traces.
    All states accepting. Edges carry the destination vector."""
    if old['values'][old['start']]!=new['values'][new['start']]:return ['init']
    start=(new['start'],frozenset([old['start']]))
    visited={start};q=deque([(start,[])])
    while q:
        (n,o),p=q.popleft()
        for u,edges in enumerate(new['edges']):
            for y in edges[n]:
                output=new['values'][y]
                O=frozenset(z for x in o for z in old['edges'][u][x] if old['values'][z]==output)
                if not O:return p+[[u,output]]
                if (y,O) not in visited:
                    visited.add((y,O));q.append(((y,O),p+[[u,output]]))
    return None
def fd(rows):
    conflict=[]
    for j in range(len(rows[0][0])):
        seen={}
        for row,d in rows:
            key=tuple(row[:j]+row[j+1:])
            if seen.setdefault(key,d)!=d:
                conflict.append(j);break
    return conflict
def main():
    plant,lab=sys.argv[1:3]
    out=Path(sys.argv[3]);out.mkdir()
    machines={k:raw(g) for k,g in load(lab).items()}
    alarms={}
    for key,base,m in load(plant):
        result=audit(base,m)
        alarms[key]=dict(old=profile(base),new=profile(m),**result,
             local_delta=bool(onestep(m)-onestep(base)),trace_delta=newtrace(base,m))
        machines[key]=native(m)
    dump(out/'plant.json',alarms)
    dump(out/'native.json',runlab(machines))
if __name__=='__main__':main()
