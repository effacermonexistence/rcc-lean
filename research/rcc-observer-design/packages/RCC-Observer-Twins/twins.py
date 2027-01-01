import itertools as it
from matching import *
def signature(S):
    return tuple(sum(not equals(t,i,j) for t in S) for i,j in it.combinations(range(4),2))
def fmin(S,b,h):
    for m in range(len(S)+1):
        if any(distance(t)>2*b+h for t in it.combinations(S,m)):return m
def search():
    for m in range(4,9):
        for b,h in [(1,0),(1,1),(2,0)]:
            groups={}
            for S in combinations_with_replacement(range(7),m):
                if distance(S)<=2*b+h:continue
                sig=signature(S); q=Q(S,(b,)*4,h)
                groups.setdefault(sig,{}).setdefault(q,[]).append(S)
            for sig,gr in groups.items():
                for c,u in it.combinations(sorted(gr),2):
                    for X,Y in it.product(gr[c],gr[u]):
                        k=fmin(X,b,h)
                        if k==fmin(Y,b,h):
                            return dict(m=m,b=b,h=h,sig=sig,X=X,Y=Y,QX=c,QY=u,static=k)
if __name__=='__main__':print(json.dumps(search(),indent=2))
