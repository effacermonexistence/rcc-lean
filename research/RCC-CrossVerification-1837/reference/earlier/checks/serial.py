#!/usr/bin/env python3
"""Finite differential checks for FEEDBACK.md. No dependencies or network calls."""
from fractions import Fraction as F
from itertools import product
import json


def explicit(m, c, a, b, h, r, g):
    # Enumerate every clean-batch schedule (not just full recovery).
    repairs = {}
    for widths in product(range(1, m+1), repeat=c):
        time = 0
        count = 0
        for width in widths:
            time += h + a*width + b*width
            count += width
        repairs[count] = time
    assert sorted(repairs) == list(range(c, c*m+1))
    rates = []
    for k in range(1, m+1):
        outcomes = [F(k, h+a*k+b*k)]
        for j in range(k):
            # Simulate unit-slot bookkeeping in the offered speculative chain.
            queue = list(range(k))
            time = h + a*len(queue)
            accepted = []
            while queue:
                time += b
                if queue[0] == j:
                    time += r
                    while queue:
                        queue.pop()
                        time += g
                    break
                accepted.append(queue.pop(0))
            assert accepted == list(range(j))
            assert not queue
            outcomes.append(max(F(len(accepted)+z, time+t) for z,t in repairs.items()))
        rates.append(min(outcomes))
    return rates


def predicted(m, c, a, b, h, r, g):
    def guaranteed(k):
        clean = h + (a+b)*k
        bad = (c+1)*h + b+r + (a+g)*k + (a+b)*c*m
        return min(F(k, clean), F(c*m, bad))
    return [guaranteed(k) for k in range(1, m+1)]


def inverse(p, q, c, a, b, h, r, g):
    if p == 0:
        return 1
    s = q-p*(a+b)
    if s <= 0 or c == 0:
        return None
    k = max(1, (p*h+s-1)//s)
    return max(k, (p*((c+1)*h + b+r + (a+g)*k)+c*s-1)//(c*s))


def check_game():
    count = cuts = 0
    for args in product(range(1,7),range(4),range(1,4),range(1,4),(0,1,4),(0,2,7),(0,1,5)):
        m,c,a,b,h,r,g = args
        rates = explicit(*args)
        assert rates == predicted(*args), args
        count += 1
        p,q = max(rates).as_integer_ratio()
        for u,v in ((p,q),(p+1,q),(10*p+1,10*q),(1,10),(1,5),(1,3),(2,9),(0,1)):
            need = inverse(u,v,c,a,b,h,r,g)
            assert (need is not None and need <= m) == (F(u,v) <= max(rates)), (args,u,v)
            cuts += 1
    args = 6,1,1,1,4,2,1
    x = explicit(*args)
    assert x[1] == max(x) == F(2,9)
    m,c,a,b,h,r,g = args
    fixed = [F(c*k, (c+1)*h+b+r+(a+g)*k+(a+b)*c*k) for k in range(1,m+1)]
    assert max(fixed) == F(6,35)
    assert inverse(2,9,*args[1:]) == 6
    return dict(configurations=count, inverse_checks=cuts, sample=[str(y) for y in x],
                best_fixed_width=str(max(fixed)), example_minimum_slots=6)


def check_cache():
    # Distinct recurrences: constant, parity-like, and index-dependent.
    primitives = (lambda c,n,b: True, lambda c,n,b: not b,
                  lambda c,n,b: b != ((c+3*n) % 5 < 2))
    paths = tests = 0
    for f, script in product(primitives, product(range(3),repeat=6)):
        cache = [[True] for _ in range(3)]
        for i,c in enumerate(script,1):
            col = cache[c]
            col.append(f(c,len(col)-1,col[-1]))
            assert sum(len(t)-1 for t in cache) == i
            for d,table in enumerate(cache):
                for n in range(9):
                    truth = True
                    for s in range(n):
                        truth = f(d,s,truth)
                    # Cold queries replay independently, never modifying cache.
                    if n < len(table):
                        value,used = table[n],0
                    else:
                        value,used = True,0
                        while used < n:
                            value = f(d,used,value)
                            used += 1
                    assert value == truth and used == (n if n >= len(table) else 0)
                    tests += 1
        paths += 1
    return dict(scripts=paths, queries=tests)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    print(json.dumps(dict(game=check_game(), cache=check_cache()), sort_keys=True))
