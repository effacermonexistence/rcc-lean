"""Binary hypercube general position. Pure finite math; no solver or network."""
from itertools import combinations,product
from collections import Counter
from math import comb
import json,sys
from pathlib import Path

def cyclic(d):
    t=[1,0,0,0,0]
    for j in range(26):t.append(t[j]^t[j+2])
    words=[0]
    for m in (1,d):
        for j in range(5):
            a=sum(t[(m*i+j)%31]<<i for i in range(31))
            words += [v^a for v in words]
    return words

def size(x):return bin(x).count('1')

def holes(words):
    pos={}
    for i in range(1,len(words)):
        for j in range(1,i):
            common=words[i]&words[j]
            if size(common)<=3:pos.setdefault(common,[]).append((i,j))
    return pos

def obstruction(pairs):
    # Each vector touching a lost witness forces a flip. Track its partner.
    origin={}
    for u,v in pairs:
        origin[u]=v;origin[v]=u
    basis={}
    for u in sorted(origin):
        x=u; used={u}
        while x:
            pos=x.bit_length()
            if pos not in basis:
                basis[pos]=(x,used);break
            k,t=basis[pos]
            x^=k;used=used.symmetric_difference(t)
        if x==0 and len(used)%2:
            return [(v,origin[v]) for v in sorted(used)]
    return None

def check(words,deleted,ob):
    assert ob and 1<=len(ob)<=11 and len(ob)%2
    assert 3*len(ob)*24<1024
    x=0
    for u,v in ob:
        assert 0<u<1024 and 0<v<1024 and u!=v
        assert (words[u]&words[v]) & ~deleted == 0
        x^=u
    assert not x

def submasks(mask):
    yield 0
    x=mask
    while x:
        yield x
        x=(x-1)&mask

def test(d):
    words=cyclic(d)
    assert len(set(words))==1024 and min(map(size,words[1:]))>=4
    overlap=holes(words)
    assert 0 not in overlap and min(map(size,overlap))>=2
    lengths=Counter()
    for deleted in combinations(range(31),3):
        mask=sum(1<<i for i in deleted)
        constraints=[pair for r in submasks(mask) for pair in overlap.get(r,[])]
        ob=obstruction(constraints)
        check(words,mask,ob)
        lengths[len(ob)]+=1
    return dict(multiplier=d,masks=sum(lengths.values()),odd_lengths=sorted(lengths.items()))

def projection(words,n):
    # Scale-free counting implications on finite examples of odd dimension.
    t=n//2;R=comb(n,t);m=len(words);A=B=S=T=E=U=X=0
    for I in combinations(range(n),t):
        mask=sum(1<<i for i in I)
        v=Counter(w&mask for w in words);a=Counter(w&~mask for w in words)
        s=sum(z==1 for z in v.values());r=sum(z==1 for z in a.values())
        assert all(v[w&mask]==1 or a[w&~mask]==1 for w in words)
        e=2**t-len(v)
        S+=s;T+=r;E+=e;U+=m-r;B+=len(v)-s;A+=len(a)-r
        for x,y in combinations(words,2):
            if x&~mask!=y&~mask:continue
            D=x^y
            assert sum((z&D)==(x&D) for z in words)==1
            assert e>=2*(2**(t-size(D))-1)
        for j in range(n):
            if mask>>j&1:continue
            z=Counter(w&(mask|1<<j) for w in words)
            assert len(z)<=len(v)+(len(v)-s)
            assert len(z)+s<=2*len(v)
        X+=sum(1 for x,y in combinations(words,2) if (x^y)==((1<<n)-1)^mask)
    assert X<=comb(m,2) and S+T>=m*R and S+T+A+2*E<=2**(t+1)*R
    assert 2*(B-X)<=(t+1)*(2**(t+1)*R-S-T) and T<=2**t*R+B

def shadows():
    n=0
    for l in [1,3]:
        for m in range(1,2**l+1):
            for c in combinations(range(1<<l),m):
                if all((a^x)&(a^y) for a in c for x,y in combinations([t for t in c if t!=a],2)):
                    projection(c,l);n+=1
    for l in (5,7,9):
        for j in range(1,l+1):
            c=[0]+[((1<<l)-1)^(1<<k) for k in range(j)]
            projection(c,l);n+=1
    assert comb(19,9)==92378 and comb(1000,2)==499500
    # M=993. Total 10-projection multiplicity is too small.
    R=comb(19,9)
    assert 993*R > (512+15*(1024-993))*R+499500
    return n

if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    print('projection checks',shadows(),flush=True)
    for d in [3,5]:print(test(d),flush=True)
