"""L=2: exact scalar jump vs independent small set-cover oracle.
L=3: exhaustive orbit/dominance test on the recurring three-word anchors.
Standalone Python 3.9+. These are finite checks, not the infinite proof.
"""
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from operator import or_

RADICES = (1, 2, 4, 8, 16)  # 16 is already greater than the 9 pending pairs.
INF = 100
POINTS = range(3)


def bound(m, M, r, kind, R=None):
    assert 1 <= m <= min(3, M)
    q = (3+m-1)//m
    if kind == "AB":
        return min(3, M, r//q)
    if kind == "BA":
        return min(3, M, m*r)
    assert kind == "BCA"
    return min(3, M, r*R//q, M*R//3)


def partitions(m):
    """Every unlabeled partition of 3 rows into <= m nonempty cells."""
    return [p for p in product(range(m), repeat=3)
            if p[0] == 0 and p[2] <= p[1]+1 and p[1] <= 1]


def tables(m, n, M, r, R):
    """Construct B -> C -> A transitions. Jobs are (row, column color)."""
    jobs = list(product(POINTS, range(n)))
    cells = [[j for j in jobs if j[0] % m == g] for g in range(m)]
    def split(a):
        return [a[i:i+R] for i in range(0, len(a), R)]
    if m == 1:
        bins = split(jobs)
    elif m == 2:
        if 2*n <= R:
            bins = cells
        else:
            bins = split(cells[0]+cells[1])
    elif n <= R:
        bins = cells
    elif R == 1:
        bins = split(jobs)
    else:
        assert m == n == 3 and R == 2
        bins = split(jobs)
    assert len(bins) <= M and all(0 < len(z) <= R for z in bins)
    assert sorted(sum(bins, [])) == sorted(jobs)
    routing = [[i for i, z in enumerate(bins)
                if any(job[0] % m == g for job in z)] for g in range(m)]
    assert all(len(t) <= r for t in routing)
    # The decoder sees only the B state and first packet, then C state
    # and second packet. The second packet must determine row and A state.
    for x, y in product(POINTS, repeat=2):
        g, job = x % m, (x, y % n)
        idx = next(i for i in routing[g] if job in bins[i])
        first, second = routing[g].index(idx), bins[idx].index(job)
        assert first < r and second < R
        c = routing[g][first]
        row, color = bins[c][second]
        assert row == x and color == y % n
    return len(bins)


def antichains():
    """Full-cover antichains on three points; bits of a mask are members."""
    for n in range(1, 8):
        for F in combinations(range(1, 8), n):
            if reduce(or_, F) == 7 and all((x & y) != x for x in F for y in F if x != y):
                yield F


def costs(F):
    """Minimum subcover for each target subset of the next three points."""
    return [min(len(C) for n in range(len(F)+1) for C in combinations(F, n)
                if (reduce(or_, C, 0) & s) == s) for s in range(8)]


def oracle(F, r, R):
    """Independent family search for B->C->A.

    Enumerate all 511 nonempty C masks. Within a B partition every pair
    needs one serving C state, so assigned C masks may be taken disjoint.
    Search over all such disjoint covers, not a preselected job packing.
    """
    cost = costs(F)
    legal = [sum(cost[(mask >> (3*x)) & 7] for x in POINTS) <= R
             for mask in range(512)]
    result = [INF]*4
    for part in partitions(3):
        k = max(part)+1
        touched = [tuple(sorted({part[x] for x in POINTS if mask & (7 << (3*x))}))
                   for mask in range(512)]
        @lru_cache(None)
        def need(left, budget):
            if left == 0:
                return 0
            if legal[left] and all(budget[g] > 0 for g in touched[left]):
                return 1
            bit = left & -left
            sub, best = left, INF
            while sub:
                if (sub & bit) and legal[sub] and all(budget[g] > 0 for g in touched[sub]):
                    rem = tuple(v - (i in touched[sub]) for i, v in enumerate(budget))
                    best = min(best, 1+need(left ^ sub, rem))
                    if best == 2:
                        break
                sub = (sub-1) & left
            return best
        answer = need(511, (r,)*k)
        for m in range(k, 4):
            result[m] = min(result[m], answer)
    return result


def test():
    # More than 9 intermediate states are redundant: take any solution
    # and assign each of the 9 pairs to just one serving bin, deleting
    # unassigned copies and unused bins. This cannot raise packet usage.
    Fs = list(antichains())
    assert len(Fs) == 9
    counts = {"AB": 0, "BA": 0, "BCA": 0}
    good = 0
    for F in Fs:
        cover = costs(F)
        n = cover[7]  # may be smaller than len(F)
        for r in RADICES:
            for m in (1, 2, 3):
                parts = partitions(m)
                def sets(p):
                    return [sum(1 << x for x, i in enumerate(p) if i == j)
                            for j in range(max(p)+1)]
                a_ok = any(all(bin(s).count("1")*cover[7] <= r for s in sets(p))
                           for p in parts)
                b_ok = any(all(cover[s] <= r for s in sets(p)) for p in parts)
                for M in range(max(len(F), m), 10):
                    for kind, ok in (("AB", a_ok), ("BA", b_ok)):
                        assert (n <= bound(m, M, r, kind)) == ok, (F, r, M, m, kind)
                        counts[kind] += 1
            for R in RADICES:
                opt = oracle(F, r, R)
                for M in range(len(F), 10):
                    for m in range(1, min(3, M)+1):
                        scalar = (n <= bound(m, M, r, "BCA", R))
                        assert scalar == (opt[m] <= M), (F, r, R, M, m, opt)
                        counts["BCA"] += 1
                        if scalar:
                            tables(m, n, M, r, R)
                            good += 1
    print(f"families={len(Fs)}; decisions={counts}; mismatches=0")
    print(f"positive BCA rows={good}; tested row/column pairs={9*good}")


def anchors():
    def orbit(F):
        return {tuple(sorted(sum(1 << p[i] for i in POINTS if mask & (1 << i))
                             for mask in F)) for p in permutations(POINTS)}
    Fs = list(antichains())
    reps = [(1, 2, 4), (1, 6), (3, 5), (3, 5, 6), (7,)]
    def rank(F):
        return next(i for i, G in enumerate(reps) if F in orbit(G))
    assert set().union(*(orbit(F) for F in reps)) == set(Fs)
    for F, G in product(Fs, repeat=2):
        relation = any(all(any(x & y == x for y in H) for x in F) for H in orbit(G))
        assert relation == (rank(F) <= rank(G))
    print(f"L=3 anchor: {len(reps)} permutation types; {len(Fs)**2} ordered comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    test()
    anchors()
