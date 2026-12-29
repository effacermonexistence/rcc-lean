"""Exhaustive miniatures for the nonrecursive finite zero-error formula."""
from itertools import product
from functools import lru_cache

@lru_cache(None)
def polynomial(n,edges,k):
    out=0
    for keep in product(range(2),repeat=len(edges)):
        components=list(range(n))
        for bit,(i,j) in zip(keep,edges):
            if bit:
                a,b=components[i],components[j]
                components=[a if v==b else v for v in components]
        out+=(-1)**sum(keep)*k**len(set(components))
    return out

def explicit(labels,reports,targets,k):
    # This check works with actual decoder constraints indexed by
    # deadline, reliable label and possible observation, never with edges.
    count=0
    for c in product(range(k),repeat=max(labels)+1):
        table={};ok=True
        for t,row in enumerate(reports):
            for j,mask in enumerate(row):
                for z in range(2):
                    if mask>>z&1:
                        key=t,c[labels[j]],z
                        if table.setdefault(key,targets[t][j])!=targets[t][j]:
                            ok=False;break
                if not ok:break
            if not ok:break
        count+=int(ok)
    return count

def closed(labels,reports,targets,k):
    edges=set()
    for t,row in enumerate(reports):
        for i in range(len(row)):
            for j in range(i):
                if row[i]&row[j] and targets[t][i]!=targets[t][j]:
                    edges.add(tuple(sorted((labels[i],labels[j]))))
    return polynomial(max(labels)+1,tuple(sorted(edges)),k)

def run():
    n=0
    for views in [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]:
        h=max(views)+1
        for reports in product(product((1,2,3),repeat=3),repeat=2):
            # Include two plans or available observation channels.
            plans=[reports,(reports[0],(1,3,2))]
            for targets in [((0,0,1),(0,1,0)), ((0,1,2),(1,2,0)),((1,0,0),(1,0,0))]:
                counts=[]
                for k in range(1,h+1):
                    a=sum(closed(views,p,targets,k) for p in plans)
                    b=sum(explicit(views,p,targets,k) for p in plans)
                    if a!=b:raise ValueError((a,b))
                    counts.append(a);n+=1
                if counts[-1]:
                    if counts.index(next(t for t in counts if t))!=counts.count(0):
                        raise ValueError('threshold')
                elif any(counts):raise ValueError('infeasible')
    print('Heterogeneous channel: direct decoder enumeration = inclusion-exclusion in',n,'cases')
if __name__=='__main__':run()
