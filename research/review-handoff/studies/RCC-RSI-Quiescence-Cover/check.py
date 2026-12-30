"""Independent finite reference for sparse residual work. Python 3.10+, stdlib only.

Machine level: every hidden world (a set of at most t live lanes, B units on
each) is simulated pulse by pulse. Private pulse: one lane -1, no harm.
Shared pulse: every lane -1, one harm unit. Loads saturate at 0. A quiet
world absorbs later pulses at no cost. A shared pulse on a live world with
no harm left fails that world. All words are searched exhaustively by
merging identical joint states. Nothing here uses the frontier formula,
unions of live sets, lane groups or covering designs.

Combinatorial level: m*(n,t,K) = least m such that K subsets of size m
contain every subset of size min(t,n). Computed by a separate exact search.
"""
import itertools as it, json
from functools import lru_cache
if not __debug__: raise SystemExit("Use assertions")
LIVE, DONE, FAIL = 0, 1, 2

def worlds(n, t):
    return [c for s in range(t + 1) for c in it.combinations(range(n), s)]

def world_table(n, T, B, H):
    """Transition table of one world; lanes outside T carry zero load forever."""
    def step(s, a):
        loads, h, st = s
        if st != LIVE: return s
        if a == n:
            if h < 1: return (loads, h, FAIL)
            loads, h = tuple(max(0, x - 1) for x in loads), h - 1
        elif a in T:
            k = T.index(a)
            loads = loads[:k] + (max(0, loads[k] - 1),) + loads[k + 1:]
        return (loads, h, DONE if not any(loads) else LIVE)
    loads = tuple(B for _ in T)
    s0 = (loads, H, DONE if not any(loads) else LIVE)
    code, todo, table = {s0: 0}, [s0], []
    while todo:
        s = todo.pop(0); row = []
        for a in range(n + 1):
            q = step(s, a)
            if q not in code: code[q] = len(code); todo.append(q)
            row.append(code[q])
        table.append(row)
    done = [False] * len(code)
    for s, c in code.items(): done[c] = s[2] == DONE
    return table, done

@lru_cache(None)
def machine_masks(n, t, B, H, Dmax):
    W = worlds(n, t)
    tabs = [world_table(n, T, B, H) for T in W]
    start = tuple(0 for _ in W)
    seen, frontier, acc, served = {start}, [start], set(), []
    for D in range(Dmax + 1):
        for js in frontier:
            acc.add(sum(1 << k for k, c in enumerate(js) if tabs[k][1][c]))
        served.append(tuple(maximal(acc)))
        nxt = []
        for js in frontier:
            for a in range(n + 1):
                q = tuple(tabs[k][0][c][a] for k, c in enumerate(js))
                if q not in seen: seen.add(q); nxt.append(q)
        frontier = nxt
    return len(W), served, len(seen)

def maximal(masks):
    out = []
    for m in sorted(set(masks), key=lambda x: -bin(x).count('1')):
        if not any(m | o == o for o in out): out.append(m)
    return out

def coverable(universe, sets, K):
    @lru_cache(None)
    def go(rest, k):
        if not rest: return True
        if k == 0: return False
        low = rest & -rest
        return any(go(rest & ~s, k - 1) for s in sets if s & low)
    return go(universe, K)

def machine_optimum(n, t, B, H, K):
    Dmax = n * B + 1
    nw, served, _ = machine_masks(n, t, B, H, Dmax)
    for D, masks in enumerate(served):
        if coverable((1 << nw) - 1, masks, K): return D
    return None

@lru_cache(None)
def m_star(n, t, K):
    s = min(t, n)
    targets = list(it.combinations(range(n), s))
    for m in range(s, n + 1):
        gm = tuple(sum(1 << i for i, T in enumerate(targets) if set(T) <= set(g))
                   for g in it.combinations(range(n), m))
        if coverable((1 << len(targets)) - 1, gm, K): return m
    raise AssertionError

def formula(n, t, K, B, H):
    return m_star(n, t, K) * max(B - H, 0) + min(B, H)

def main():
    out = {'machine_cases': 0, 'combinatorial_cases': 0, 'mismatches': 0, 'joint_states_8_lanes': {}, 'table_8_lanes_B3_H1': {}}
    grid = [(n, t, B, H) for n in range(1, 5) for t in range(1, n + 1) for B in range(4) for H in range(3)]
    grid += [(5, t, B, H) for t in range(1, 6) for B in range(3) for H in range(3)]
    grid += [(6, t, B, H) for t in range(1, 4) for B in range(1, 3) for H in range(2)]
    for n, t, B, H in grid:
        for K in range(1, n + 2):
            got, want = machine_optimum(n, t, B, H, K), formula(n, t, K, B, H)
            assert got == want, (n, t, B, H, K, got, want)
            out['machine_cases'] += 1
    for n in range(1, 9):
        for t in range(1, 4):
            for K in range(1, t + 2):
                m = m_star(n, t, K)
                assert m == (n if K <= t else n - n // (t + 1)), (n, t, K, m)
                out['combinatorial_cases'] += 1
    for t in (1, 2):
        row = {}
        for K in range(1, 9):
            got = machine_optimum(8, t, 3, 1, K)
            assert got == formula(8, t, K, 3, 1), (t, K, got)
            row[K] = got
        out['table_8_lanes_B3_H1'][f'at_most_{t}_live'] = row
        out['joint_states_8_lanes'][f'at_most_{t}_live'] = machine_masks(8, t, 3, 1, 25)[2]
    print(json.dumps(out, indent=1))

if __name__ == '__main__':
    main()
