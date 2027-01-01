"""Small offline minimax solver. No network, service or actuator access.
One surviving route, pre-action binary checks, optional wrong and missing
answers. Each distinct index can be read once. Unsuccessful tries harmless
unless --irreversible. No effect on the hidden state during reading.
"""
import argparse, json
from functools import lru_cache
from itertools import combinations,product

def solve(table,b,h,u,v,irreversible=False):
    N=len(table)
    assert N>0 and min(b,h,u,v)>=0 and all(len(r)==len(table[0]) for r in table)
    assert all(set(r)<=set('01') for r in table)
    @lru_cache(None)
    def search(costs,unused,holes,cap):
        S=[i for i,d in enumerate(costs) if d<=b]
        if not S:return (0,0,None)
        best=(len(S),v*len(S),{'try':S}) if len(S)==1 or not irreversible else (N+1,None,None)
        if cap and len(S)>1:
            for i in unused:
                branches={}
                for ans in ('0','1','?') if holes else ('0','1'):
                    updated=tuple(min(b+1,d+int(ans!='?' and table[w][i]!=ans)) for w,d in enumerate(costs))
                    if min(updated)>b: continue
                    branches[ans]=search(updated,tuple(x for x in unused if i!=x),holes-int(ans=='?'),cap-1)
                worst=max(x[0] for x in branches.values())
                if worst>N:continue
                # Optimize the two objectives independently. Return policy for scalar cost.
                value=u+max(x[1] for x in branches.values())
                new={'read':i,'branches':{k:x[2] for k,x in branches.items()}}
                if best[1] is None or value<best[1]:
                    best=(min(best[0],worst),value,new)
                else:best=(min(best[0],worst),best[1],best[2])
        return best
    L=len(table[0])
    out=[search((0,)*N,tuple(range(L)),h,m) for m in range(L+1)]
    return dict(frontier=[[m,x[0]] for m,x in enumerate(out) if x[0]<=N and (not m or x[0]<out[m-1][0])],
                minimum_worst_cost=out[-1][1],policy=out[-1][2])

def bits(n):
    return [format(i,'0%db'%max(1,(n-1).bit_length())) for i in range(n)]

def replay(t,b,h,u,v,result,irr):
    # Independently enumerate complete corrupted reply strings, including unread bits.
    values=[]
    for w,row in enumerate(t):
        for seq in product('01?',repeat=len(row)):
            if seq.count('?')>h or sum(a!='?' and a!=c for a,c in zip(seq,row))>b:continue
            node=result['policy']; used=set()
            while 'read' in node:
                i=node['read'];assert i not in used
                used.add(i);node=node['branches'][seq[i]]
            assert w in node['try'] and (not irr or node['try']==[w])
            values.append(u*len(used)+v*len(node['try']))
    assert max(values)==result['minimum_worst_cost']
    return len(values)

def test():
    cases=0; paths=0
    for n in range(1,33):
        for u,v in product([0,1,3,7],[1,2,5]):
            t=bits(n)
            # Natural binary columns, least significant bit first can balance arbitrary n.
            a=solve(t,0,0,u,v)
            assert a['minimum_worst_cost']==min(u*m+v*((n+2**m-1)//2**m) for m in range(len(t[0])+1))
            paths+=replay(t,0,0,u,v,a,False);cases+=1
    for n,b,h,irr in product([2,4,8,16],[0,1,2],[0,1],[True,False]):
        t=bits(n);a=solve(t,b,h,3,2,irr)
        if a['policy']:paths+=replay(t,b,h,3,2,a,irr)
        else:assert irr and (b or h)
        cases+=1
    for b,h in [(0,0),(1,0),(0,1),(1,1)]:
        print('16 routes',b,'lies',h,'omissions', {k:v for k,v in solve(bits(16),b,h,3,2).items() if k!='policy'})
    print(cases,'instances,',paths,'feasible policy paths checked')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k,d in [('routes',16),('lies',0),('missing',0),('read',3),('act',2)]:p.add_argument('--'+k,type=int,default=d)
    p.add_argument('--table',help='JSON file with one binary string per route')
    p.add_argument('--irreversible',action='store_true')
    p.add_argument('--test',action='store_true')
    a=p.parse_args()
    if a.test:test()
    else:
        table=json.load(open(a.table)) if a.table else bits(a.routes)
        print(json.dumps(solve(table,a.lies,a.missing,a.read,a.act,a.irreversible),indent=2))
