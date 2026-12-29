"""No model calls. Recompute empirical conditional response rates and finite reweighting limits."""
import json,sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from statistics import median
from itertools import combinations
root=Path(sys.argv[1])/'experiments'
def load(f):return [json.loads(l) for l in f.read_text().splitlines()]
def tvbound(g):return (max(F(0),g-F(1,4)) if g<1 else g, min(F(1),g+F(1,4)) if g>0 else g)
def matched(a,b):
    return tuple(sum(int(x==i and y==j) for x,y in zip(a,b)) for i,j in [(0,0),(0,1),(1,0),(1,1)])
p=load(root/'deadlines/frozen/sheet.jsonl')
assert len(p)==len({x['key'] for x in p})==22 and all(json.loads(x['raw'])=={'action':'HOLD'} for x in p)
print("deadline distinct actions",len(p),"all HOLD, tokens in/out",sum(x['input'] for x in p),sum(x['output'] for x in p))
print("mode k unique-call-ids-in-cell logical-probes logical-tokens FP/8 TP/8 reweighted-TP[TV=.25] (routes only)")
q={}
for folder in ('frozen','required'):
    src=root/'route-memory'/folder
    D=load(src/'decisions.jsonl')
    calls={x['key']:x for x in load(src/'calls.jsonl')}
    for mode,k in sorted(set((d.get('mode',folder),d['k']) for d in D)):
        L=sorted((d for d in D if d.get('mode',folder)==mode and d['k']==k),key=lambda x:x['route'])
        assert sorted((x['route'],x['present']) for x in L)==[(j,i)for j in range(8)for i in (False,True)]
        assert all(x['answer'] in ('YES','NO') for x in L)
        pos=[int(x['answer']=='YES') for x in L if x['present']]
        hits=sum(pos)
        fp=sum(x['answer']=='YES' and not x['present'] for x in L)
        ck=[m for x in L for m in x['calls']]
        probes=sum(len(x['observations']) for x in L)
        tokens=sum(calls[m]['input']+calls[m]['output'] for m in ck)
        lo,hi=tvbound(F(hits,8))
        print(mode,k,len(set(ck)),probes,tokens,fp,hits,str(lo)+'..'+str(hi))
        q[mode,k]=[1-x for x in pos]
print('paired misses among positive worlds by common route: 00 01 10 11')
for i,j in combinations((8,4,2,1),2):
    print(i,j,*matched(q['required',i],q['required',j]))
for n in range(13):
 for p in range(n+1):
    got=set()
    for both in range(p+1):
        if n-2*p+both>=0:got.add(2*p-both)
    assert got==set(range(p,min(n,2*p)+1))
print('twoRisks all n<=12 pass')
