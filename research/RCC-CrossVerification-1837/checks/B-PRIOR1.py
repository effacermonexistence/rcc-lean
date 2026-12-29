from fractions import Fraction as F
from itertools import product, accumulate
from operator import mul
from math import prod
boxes = pairs = 0
for b in range(1,5):
    for fan in product((1,2,3), repeat=b):
        t = [1] + list(accumulate(fan,mul))
        T = t[-1]
        for bits in product((0,1,2), repeat=b):
            d = [0] + list(accumulate(bits))
            r = [2**(d[-1]-di) for di in d]
            R = r[0]
            C = sum((t[i]-t[i-1])*(r[i]-1) for i in range(1,b))
            assert C+T-1 == sum((t[i]-t[i-1])*r[i] for i in range(1,b+1))
            for u in range(1,min(T,4)+1):
                v = (u*(R+1)-C)//(T+u)
                if v <= 0: continue
                boxes += 1
                w = R+1-v
                seen = {}
                for x in range(T):
                    h = [x//(T//ti) for ti in t]
                    pad = sum((h[i]-h[i-1])*(r[i]-1) for i in range(1,b))
                    if x == T-1: assert pad == C
                    s, a = divmod(x*v+pad,w)
                    assert 0 <= s < u and a+v <= R
                    for z in range(v):
                        pairs += 1
                        cell = s*R + a + z
                        for i in range(1,b+1):
                            key = i,cell//r[i]
                            value = h[i] if i<b else (x,z)
                            assert seen.setdefault(key,value) == value
p = [1,1,3,3,9]
assert sum(F(p[i],2**(2*i-1)) for i in range(1,5)) == F(133,128)
assert sum(F(p[i]-p[i-1],2**(2*i-1)) for i in range(1,5)) == F(19,64)
print(boxes,pairs)
