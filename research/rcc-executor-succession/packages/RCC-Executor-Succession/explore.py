"""Finite oracle by language inclusion. It does not use the Lean handoff test."""
from pathlib import Path
import itertools,csv,hashlib,json
def require(x,msg='mismatch'):
    if not x:raise ValueError(msg)
def save(p,x):
    with p.open('x') as f: json.dump(x,f,sort_keys=True,indent=2);f.write('\n')
def digest(b):return hashlib.sha256(b).hexdigest()
def tuples(path):
    with path.open() as f:
        for row in csv.reader(f):yield tuple(map(int,row))

def system(n,h):
    # Enumerate the actual partial transition table independently.
    # 0 spent, 1 free, 2+d pending with d ticks of slack.
    states=[(z,tuple(reversed(row))) for z in range(2)
            for row in itertools.product(range(h+3),repeat=n)]
    at={s:k for k,s in enumerate(states)}
    edges=[]
    for i,(z,row) in enumerate(states):
        e={'status'+str(z):i,'veto':at[1,row]}
        if z and all(x<2 for x in row):e['quiet']=i
        if 2 not in row:e['tick']=at[z,tuple(v-1 if v>=3 else v for v in row)]
        for j,v in enumerate(row):
            def put(t):return at[z,row[:j]+(t,)+row[j+1:]]
            if v>=2:e['emit'+str(j)]=put(0)
            if not z and v==1:
                for d in range(h+1):e[f'reserve{j}:{d}']=put(2+d)
        edges.append(e)
    reached={at[0,(1,)*n]}
    while True:
        more=reached|{j for i in reached for j in edges[i].values()}
        if more==reached:break
        reached=more
    require(len(reached)==len(states),'inaccessible state')
    return states,edges

def inclusion(edges):
    # Synchronous elimination on ordered pairs yields a shortest bad
    # suffix for every rejected pair, not just an acceptance bit.
    n=len(edges);good=[set(range(n)) for _ in edges];bad={}
    while True:
        delta={}
        for i,old in enumerate(edges):
            for j in good[i]:
                for op,target in edges[j].items():
                    if op not in old:
                        delta[i,j]=(op,);break
                    if (old[op],target) in bad:
                        delta[i,j]=(op,)+bad[old[op],target];break
        if not delta:break
        bad.update(delta)
        for i,j in delta:good[i].remove(j)
    for (old,new),path in bad.items():
        for op in path:
            new=edges[new][op]
            old=edges[old].get(op,-1) if old!=-1 else -1
        require(old==-1,'false counterexample')
    return good,bad

def possible(edges):
    # Least fixed point of individually reachable output labels.
    p=[{k for k in e if k.startswith('emit')} for e in edges]
    while True:
        r=[p[i].union(*(p[j] for j in e.values())) for i,e in enumerate(edges)]
        if r==p:return p
        p=r

def review(n,h,rs,rp,rejections):
    states,edges=system(n,h)
    q,bad=inclusion(edges);future=possible(edges)
    for (i,j),w in sorted(bad.items()):
        rejections.write(f"{n},{h},{i},{j},"+" ".join(w)+"\n")
    N=len(states);codes=[];low=[];symbols=set();small=set();clones=[]
    for i in range(N):
        a,b,j,v,m,k,z,decode=next(rs)
        require((a,b,j)==(n,h,i))
        codes.append(v);low.append(k);clones.append(decode);symbols.add(m);small.add(z)
    exact=len({frozenset(u) for u in q})
    require(symbols=={exact} and set(codes)==set(range(exact)),'exact memory')
    # Find disjoint groups by search for a common future, no pending-ID test.
    compat=[{j for j in range(N) if not q[i].isdisjoint(q[j])} for i in range(N)]
    cheap=len({frozenset(u) for u in compat})
    require(small=={cheap} and set(low)==set(range(cheap)),'weak memory')
    index={v:i for i,v in enumerate(codes)}
    count=both=shared=lost=quiet=over=swappable=late1=late2=0
    for i in range(N):
        require(index[clones[i]] in q[i],'weak decoder unsafe')
        a=edges[i].get('tick',-1);b=edges[a].get('tick',-1) if a!=-1 else -1
        for j in range(N):
            nr,hr,fromId,toId,allow,rev,common,merged,race,p1,p2=next(rp)
            require((nr,hr,fromId,toId)==(n,h,i,j))
            accepts=j in q[i]
            equal=accepts and i in q[j]
            require((equal, j in compat[i])==(codes[i]==codes[j],low[i]==low[j]),'alias')
            rc=not future[i].isdisjoint(future[j])
            t1=a!=-1 and j in q[a];t2=b!=-1 and j in q[b]
            require((allow,rev,common,race,p1,p2)==(accepts,i in q[j],j in compat[i],rc,t1,t2),(n,h,i,j))
            if common:
                require(merged in index and q[index[merged]]==q[i]&q[j],'not greatest')
            else:require(merged==exact)
            require(not accepts or rc==bool(future[j]),'overlap')
            count+=accepts;both+=equal;shared+=common;over+=rc
            quiet+=accepts and not future[j]
            swappable+=accepts and rc
            late1+=t1;late2+=t2
            if states[i][0]==states[j][0] and not accepts:
                # A one-number handoff rule knows only latch and number pending.
                lost+=sum(x>=2 for x in states[i][1])==sum(x>=2 for x in states[j][1])
    summary=dict(n=n,h=h,raw=N,pairs=N*N,exact=exact,conservative=cheap,accepted=count,
        equivalent=both,common=shared,rejected=len(bad),equal_count_unsafe=lost,
        longest_witness=max(map(len,bad.values())),overlap_conflicts=over,
        safe_handoff_but_unsafe_overlap=swappable,safe_overlap_no_successor_rights=quiet,
        one_tick_accepted=late1,two_tick_accepted=late2)
    data=None
    if (n,h)==(2,1):
        data=dict(states=states,word=codes,weak=low,pairs=[
          dict(ok=int(j in q[i]),common=int(j in compat[i]),race=int(bool(future[i]&future[j])),
               witness=bad.get((i,j),[])) for i in range(N) for j in range(N)])
    return summary,data

def verify(b,out):
    rs=tuples(b/'states.csv');rp=tuples(b/'pairs.csv')
    groups=[]
    with (out/'rejected.csv').open('x') as stream:
        for n,h in itertools.product(range(4),range(3)):
            s,d=review(n,h,rs,rp,stream);groups.append(s)
            if d:save(out/'witnesses.json',d)
    require(next(rs,None)==next(rp,None)==None)
    total={k:sum(s[k] for s in groups) for k in groups[0]
        if k not in ('n','h','longest_witness','exact','conservative')}
    require(total['pairs']==85860 and total['raw']==562)
    result=dict(groups=groups,total=total,disagreements=0)
    save(out/'summary.json',result)
    return result
