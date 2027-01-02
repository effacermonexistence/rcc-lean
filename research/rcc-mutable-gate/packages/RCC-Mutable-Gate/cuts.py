"""Exact static minimax formula for mixed-triple-free binary panels.
A row in cols is ONE test's vector of ordinary responses in world order.
First left worlds have label zero, remaining right worlds label one."""
from itertools import combinations,product

def sets(X):
    for n in range(1,len(X)+1):yield from combinations(X,n)

def mixed_free(cols,n,left):
    return all(all(c.count(r)<=2 for r in set(c[:left])&set(c[left:])) for c in cols)

def test(cols,n,left,b,h):
    if not (type(n) is int and type(left) is int and 0<left<n and
            type(b) is type(h) is int and min(b,h)>=0 and all(len(c)==n for c in cols)):
        raise ValueError('Need a nonconstant labeled table and nonnegative budgets')
    if not mixed_free(cols,n,left):raise ValueError('mixed triple present: use the general decision tree')
    l,r=range(left),range(left,n)
    d=2*b+h+1
    rows=[(sum(c[x]!=c[y] for c in cols),x,y) for x in l for y in r]
    gap,x,y=min(rows)
    if gap<d:return dict(reads=None,distance=gap,failed_pair=[x,y])
    # For k+1 opponents compute U=max(0,A-h,M-b-h), the count that
    # cannot be neutralized by marked erasures and center lies.
    extra=0;block=None
    for X,Y in ((l,r),(r,l)):
        for x in X:
            for T in sets(Y):
                k=len(T)-1
                if not k:continue
                A=M=0
                for c in cols:
                    hits={c[j] for j in T}
                    if c[x] not in hits:
                        M+=1
                        A+=int(len(hits)>1)
                U=max(0,A-h,M-b-h)
                charge=max(0,(b+1-U+k-1)//k)
                if charge>extra:
                    extra=charge;block=dict(center=x,opponents=T,A=A,M=M,unavoidable=U)
    # Tight deadline only. Hall obstructions on two non-singleton shores.
    if not extra:
        for P,Q in product(sets(l),sets(r)):
            if min(len(P),len(Q))<2:continue
            N=V=W=D=0
            for c in cols:
                a={c[i] for i in P};z={c[i] for i in Q}
                if not a.isdisjoint(z):continue
                D+=1;V+=int(len(a)>1);W+=int(len(z)>1);N+=int(min(len(a),len(z))>1)
            if N<=h and max(V,W)<=b+h and D<=2*b+h:
                extra=1;block=dict(shores=[P,Q],both=N,left=V,right=W,total=D)
                break
    return dict(reads=d+extra,distance=gap,extra=extra,lower_witness=block)

def sorted_depth(cols,n,left,b,h):
    """Faster special case: conditionally injective columns."""
    if not (type(n) is int and type(left) is int and 0<left<n and
            type(b) is type(h) is int and min(b,h)>=0 and all(len(c)==n for c in cols)):
        raise ValueError('need valid inputs')
    L,R=range(left),range(left,n)
    if not all(len({c[i] for i in Z})==len(Z) for c in cols for Z in (L,R)):
        raise ValueError('not conditionally injective')
    extra=0
    if len(L)>=2 and len(R)>=2:
        extra=int(sum(set(c[:left]).isdisjoint(c[left:]) for c in cols)<=h)
    for X,Y in ((L,R),(R,L)):
        for x in X:
            overlap=sorted([sum(c[x]==c[y] for c in cols) for y in Y],reverse=True)
            rest=len(cols)-overlap[0]
            if rest<=2*b+h:return None
            for k,value in enumerate(overlap[1:],1):
                rest-=value
                extra=max(extra,(b+1-max(0,rest-h)+k-1)//k)
    return 2*b+h+1+extra
def query(cols,n,left,b,h,history):
    """Compute the next index solely from the table and public history.
    None denotes erasure. No encoder or truth variable is supplied."""
    if n>18:raise ValueError('small reader limit; sorted_depth also works on larger matching tables')
    if any(any(y is None for y in c) for c in cols):raise ValueError('null is reserved')
    stats=test(cols,n,left,b,h)
    if stats['reads'] is None:return dict(state='impossible',**stats)
    r=stats['extra']
    l=[0]*n;U=list(range(len(cols)));t=0;g=0
    for i,y in history:
        if i not in U:raise ValueError('unknown or repeated site')
        U.remove(i)
        if y is None:g+=1
        else:
            t+=1
            l=[j+int(k!=y) for j,k in zip(l,cols[i])]
    P=[x for x in range(left) if l[x]<=b]
    Q=[x for x in range(left,n) if l[x]<=b]
    result=dict(live_left=P,live_right=Q,remaining=stats['reads']-len(history),**stats)
    if g>h or not (P or Q):return dict(state='outside-model',**result)
    if not P or not Q:return dict(state='left' if P else 'right',**result)
    if any(t>r+l[x]+l[y] for x,y in product(P,Q)):return dict(state='invalid-path',**result)
    tight=[(x,y) for x,y in product(P,Q) if t==r+l[x]+l[y]]
    choices=[i for i in U if all(cols[i][x]!=cols[i][y] for x,y in tight)]
    if not choices:raise ValueError('no permitted continuation; check history')
    return dict(state='ask',index=choices[0],permitted=choices,tight=tight,**result)

if __name__=='__main__':
    import sys,json
    from pathlib import Path
    data=json.loads(Path(sys.argv[1]).read_text())
    fields=['cols','n','left','b','h']
    args=[data[k] for k in fields]
    hist=[]
    for i,y in data.get('history',[]):
        policy=query(*args,hist)
        if type(i)!=int or i not in policy.get('permitted',[]):raise ValueError('history did not use the certified policy')
        hist.append((i,y))
    print(json.dumps(query(*args,hist),indent=2))
