#!/usr/bin/env python3
"""Independent tests of the supplied Selector.lean (source hash 76934555…).
Python >=3.9; no file I/O. Use: python3 -B checks/literal.py
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod
import json


@dataclass(frozen=True)
class Box:
    a: int
    u: int
    fans: tuple
    bits: tuple
    T: int
    R: int
    grids: tuple
    C: int
    v: int
    w: int

    @property
    def b(self):
        return self.a + len(self.bits)

    def y(self, x):
        return x*self.v + sum((x//f)*r for f,r in self.grids)

    def send(self, x, z=0):
        assert 0 <= x < self.T and 0 <= z < self.v
        p,t = divmod(self.y(x),self.w)
        return p,t+z

    def cell(self, x, z=0):
        p,t = self.send(x,z)
        return p*self.R+t

    def scan(self, r, h):
        """Exactly the search order of Wire.System.readAt."""
        for x in reversed(range(self.T)):
            for z in reversed(range(self.v)):
                if self.cell(x,z)//r == h:
                    return x,z
        return None

    def search(self, r, h):
        """NEW inverse, tested against scan, not attributed to Selector.lean."""
        lo,hi = 0,self.T
        stop = (h+1)*r
        while lo < hi:
            mid = (lo+hi)//2
            if self.cell(mid) < stop:
                lo = mid+1
            else:
                hi = mid
        if not lo:
            return None
        first = self.cell(lo-1)
        if first+self.v <= h*r:
            return None
        return lo-1,min(self.v,stop-first)-1


def make(a,u,fans,bits):
    """System.grids, cost, slots, Box. Return None for failed local promises."""
    T,R = prod(fans), 1 << sum(bits)
    grids = tuple((prod(fans[i:]),1 << sum(bits[i:])) for i in reversed(range(1,len(fans))))
    C = sum(((T-1)//f+1)*r for f,r in grids)
    assert C == sum(prod(fans[:i])*(1 << sum(bits[i:])) for i in range(1,len(fans)))
    v = max(u*R+u-C,0)//(T+u)
    if not (T >= u and v >= 1):
        return None
    w = R+1-v
    assert w >= 1 and T*v+C <= u*w and T*v <= u*R
    return Box(a,u,tuple(fans),tuple(bits),T,R,grids,C,v,w)


def cuts(d,k,N):
    """Strict second cut inequality as implemented, checked at each visited cut."""
    assert d(0)==0 and k>=1 and N>=1
    a,u,P,F,q,H = 0,k,N,0,1,N*k-1
    while True:
        D = 1 << d(a)
        assert q*(P*u+F) >= q*H*D+D
        assert P*u <= k*N*D
        target = max(u,((q+1)*q*P*u*u)//D+1)
        b,scale,newF = a,P,F
        fans,bits = [],[]
        while scale < P*target:
            b += 1
            fan = 3 if 3*scale <= N << b else 1
            scale *= fan
            delta = d(b)-d(b-1)
            assert delta >= 0 and scale <= N << b < 3*scale
            fans.append(fan)
            bits.append(delta)
            newF = (newF << delta)+scale
            assert newF <= H << d(b)
        assert b <= a+1+3*target
        B = make(a,u,fans,bits)
        assert B is not None and B.T*D > (q+1)*q*P*u*u
        assert newF == F*B.R+P*(B.C+B.T)
        assert (q+1)*(scale*B.v+newF) >= (q+1)*H*D*B.R + D*B.R
        yield B
        a,u,P,F,q = b,B.v,scale,newF,q+1


def rank(digits,fans):
    x = 0
    assert len(digits) == len(fans)
    for a,f in zip(digits,fans):
        assert 0 <= a < f
        x = x*f+a
    return x


def encode(stream, n, read):
    def block(B):
        return rank([read(i) for i in range(B.a+1,B.b+1)],B.fans)
    B = next(stream)
    x = block(B)
    out = [B.send(x)[0]]
    while len(out) <= n:
        J = next(stream)
        xx = block(J)
        z = J.send(xx)[0]
        p,q = B.send(x,z)
        assert p == B.send(x)[0]
        for i,width in enumerate(B.bits):
            if len(out) > n:
                break
            out.append((q >> sum(B.bits[i+1:])) % (1 << width))
        B,x = J,xx
    return tuple(out)


def online(stream, transcript):
    """NEW per-stage wrapper; no reading the future part of a block."""
    n = len(transcript)-1
    out = []
    label = transcript[0]
    if n == 0:
        return ()
    for B in stream:
        h = label
        for i,width in enumerate(B.bits,1):
            h = (h << width) + transcript[B.a+i]
            answer = B.search(1 << sum(B.bits[i:]),h)
            if answer is None:
                return tuple(out+[0]*(n-len(out)))
            y,z = answer
            out.append((y // prod(B.fans[i:])) % B.fans[i-1])
            if len(out)==n:
                return tuple(out)
            if i == len(B.bits):
                label = z


def exhaustive():
    counts = dict(trials=0,boxes=0,pairs=0,deadline_addresses=0,unoccupied=0)
    for m in range(1,5):
        for fans in product((1,3),repeat=m):
            for bits in product(range(3),repeat=m):
                if sum(bits)>6:
                    continue
                for u in range(1,6):
                    counts['trials'] += 1
                    B = make(0,u,fans,bits)
                    if B is None:
                        continue
                    counts['boxes'] += 1
                    seen,order = {},{}
                    for x,word in enumerate(product(*(range(f) for f in fans))):
                        assert rank(word,fans)==x
                        for z in range(B.v):
                            p,q = B.send(x,z)
                            counts['pairs'] += 1
                            assert p==B.send(x)[0] and p < u and q < B.R
                            for i in range(1,m+1):
                                h = (p << sum(bits[:i])) + (q >> sum(bits[i:]))
                                value = word[:i], z if i==m else None
                                assert seen.setdefault((i,h),value)==value
                                order[i,h]=x,z
                    # Includes every unused prefix address and both ends of every row.
                    for i in range(1,m+1):
                        r = 1 << sum(bits[i:])
                        for h in range(u << sum(bits[:i])):
                            counts['deadline_addresses'] += 1
                            counts['unoccupied'] += (i,h) not in seen
                            assert B.scan(r,h) == B.search(r,h) == order.get((i,h))
    return counts


def linked(d,k,N):
    it = cuts(d,k,N)
    blocks = [next(it) for _ in range(4)]
    n = blocks[2].b
    fans = sum((B.fans for B in blocks),())
    checks = 0
    for t in range(5):
        x = tuple(0 if t==0 else f-1 if t==1 else (t*31+i*17+((1+i)**t//11)) % f
                  for i,f in enumerate(fans))
        whole = encode(cuts(d,k,N),n,lambda i:x[i-1])
        for stop in range(n+1):
            reads = []
            def oracle(i):
                reads.append(i)
                return x[i-1]
            partial = encode(cuts(d,k,N),stop,oracle)
            assert partial == whole[:stop+1]
            end = 0 if stop==0 else next(j+1 for j,B in enumerate(blocks) if stop<=B.b)
            assert reads == list(range(1,blocks[end].b+1))
            assert online(cuts(d,k,N),partial)==x[:stop]
            checks += 1
    return dict(K=k,N=N,blocks=[(B.a,B.b,B.T,B.u,B.v) for B in blocks],
                path_truncations=checks,through=n)


def controls():
    # These negative controls use local boxes, not feasibility of an infinite calendar.
    B = make(0,2,[3],[2])
    assert (B.v,B.w) == (2,3)
    assert (B.y(0)+0)%B.w == (B.y(1)+1)%B.w and B.send(0,0)!=B.send(1,1)
    B = make(0,2,[3],[3])
    assert B.y(2)%B.R+2 == B.R and B.send(2,2)==(1,2)
    B = make(0,3,[3,1],[1,1])
    assert B.cell(0)//2 != B.cell(1)//2 and 0//2 == B.v//2
    B = make(0,3,[3,1],[1,2])
    assert B.send(0,0)==(0,0) and B.send(1,0)==(0,6)
    assert B.send(0,0)[1]%2 == B.send(1,0)[1]%2
    B = make(0,3,[1,3],[0,1])
    assert (2*B.v+(2//1)*2)//B.w==B.u
    B = make(0,3,[3],[1])
    v0 = (B.u*B.R-B.C)//B.T
    assert (v0,B.v)==(2,1) and 2*v0//(B.R+1-v0)>=B.u
    B = make(0,3,[3],[0])
    assert B.send(1,0)==(1,0) and B.send(0,0)==(0,0)
    return ["modulo_after_z","R_instead_of_w","drop_gap","reverse_endian",
            "wrong_suffix_count","drop_parent_overhead","ignore_parent"]


def compare(d,eta):
    """The first two scheduled cut endpoints; A uses the §2 hand budget."""
    P = [1]
    for i in range(1,80):
        P.append(P[-1]*(3 if 3*P[-1]<=1<<i else 1))
    a,u = 0,1
    ends = []
    for q in (1,2):
        eps = eta/(q*(q+1))
        b = next(i for i in range(a+1,len(P)) if (P[i]//P[a])*eps>=u)
        cost = sum(Fraction(P[i],1<<d(i)) for i in range(a+1,b))
        u = (Fraction(P[a]*u,1<<d(a))-cost-eps)//Fraction(P[b],1<<d(b))
        ends.append(b)
        a = b
    it = cuts(d,1,-(1//-eta))
    return ends,[next(it).b for _ in range(2)]


def main():
    if not __debug__:
        raise SystemExit("Assertions required; run without -O.")
    demo = lambda n:2*n
    regular = lambda n:n+2*n.bit_length()
    paired = lambda n:regular(n+n%2)
    drought = lambda n:max(0,2*(n-3))
    it = cuts(demo,2,1)
    B = next(it)
    p,q = B.send(7,0)
    assert (B.b,p,q)==(4,1,63)
    recovered = []
    for i in range(1,5):
        r = 1 << sum(B.bits[i:])
        h = (p*B.R+q)//r
        x,z = B.scan(r,h)
        assert (x,z) == B.search(r,h)
        recovered.append(x//prod(B.fans[i:]))
    assert recovered==[0,2,2,7]
    B = next(it)
    B = next(it)
    assert B.T*B.v == 747143990165871  # calculated, not enumerated
    A1 = compare(regular,Fraction(2,9))
    A2 = compare(regular,Fraction(1,8))
    assert A1==([4,15],[5,16]) and A2==([5,18],[5,16])
    results = dict(model="original B formulas, independent Python",demo=[4,p,q,recovered],
                   scan_count_at_third_demo_cut_zero_address=B.T*B.v,
                   first_two_cuts_A_B={"2/9":A1,"1/8":A2},
                   negative_controls=controls(),sweep=exhaustive(),
                   linked=dict(regular=linked(regular,1,2),paired=linked(paired,1,2),
                               demo=linked(demo,2,1),drought=linked(drought,16,2)))
    print(json.dumps(results,indent=2))


if __name__ == "__main__":
    main()
