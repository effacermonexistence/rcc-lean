"""Prepare blinded-by-field projections. Nothing here infers or passes a score."""
from src.plants import scenarios_b,edges
from itertools import product
from pathlib import Path
from random import Random
import json,sys
def dump(p,x):p.write_text(json.dumps(x,separators=(',',':'))+'\n')
def perm(r,n):
    order=list(range(n));r.shuffle(order);return order
def build(b,columns,inputs,r,decoy=False):
    # Each state is the last physical mode and the two pulses emitted on entry.
    root=(0,False,False);q=[root]; trans={}
    for x in q:
        for u in inputs:
            outs=list(edges(b,x[0],bool(u)))
            trans[x,u]=outs
            for y in outs:
                if y not in q:q.append(y)
    r.shuffle(q); vs=[]
    for s,e,p in q:
        row=[int(s==0),int(s==1),int(e),int(p),int(decoy)]
        vs.append([row[j] for j in columns])
    return dict(start=q.index(root),values=vs,
                edges=[[[q.index(y) for y in trans[x,u]] for x in q] for u in inputs])
def main():
    home=Path(__file__).resolve().parent;out=Path(sys.argv[1]);out.mkdir()
    # score-only mapping, not passed to the discovery processes.
    r=Random(73019);b=scenarios_b();task=[];truth={}
    for i,row in enumerate(b):
        for arm,cols in [('observed',[0,1,2,3]),('rename',[0,1,2,3]),('masked',[0,1,3]),('noise',[0,1,2,3,4])]:
            u=perm(r,2);r.shuffle(cols)
            old=build(b[65 if i>=64 else 0],cols,u,r)
            new=build(row,cols,u,r,arm=='noise')
            key='%024x'%r.getrandbits(96);assert key not in truth
            truth[key]=dict(row=i,arm=arm,commands=u,columns=cols)
            task.append([key,old,new])
    r.shuffle(task);dump(out/'plants.json',task);dump(out/'key.json',truth)
    # Version with formal goals entirely absent; no grade imported.
    system={};names={}
    for p in sorted((home/'models').glob('*.json')):
        g=json.loads(p.read_text())
        key='%024x'%r.getrandbits(96);names[key]=p.name
        system[key]=dict(states=[[s['id'],s['sensor']] for s in g['states']],initial=g['initial'],
            commands=g['commands'],actions=g['actions'],
            rules=[[a,b,c,sorted({(o[0],o[1]) for o in outs})] for a,b,c,outs in g['rules']])
    dump(out/'lab.json',system);dump(out/'lab-key.json',names)
if __name__=='__main__':main()
