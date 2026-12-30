"""Finite checks by direct simulation. The Lean proof covers unbounded time."""
from itertools import product


def can_stop(n, h, d, c, v, b):
    # Minimize blind cost over all feasible counts of shared pulses.
    blind = min((n + 1) * (b - u) + u for u in range(min(b, h) + 1))
    return blind <= d or (b <= v and c + b <= d)


def trace(m, q, f):
    post = 0
    for t in range(6):
        b = post + q
        post = max(0, b - (1 if t == 0 else 2 * m - 1))
        v = f(t * q)
        yield (can_stop(1, 0, 2 * m, 1, v, b),
               can_stop(1, 0, 2 * m, 1, v, post))


def main():
    if not __debug__:
        raise RuntimeError("assertions disabled")
    inverse = patterns = paths = false_safe = 0
    for n, h, d, c, v, b in product(range(4), range(5), range(10),
                                     range(7), range(8), range(11)):
        cut = max(min(d, (d + n * h) // (n + 1)), min(v, max(0, d - c)))
        assert can_stop(n, h, d, c, v, b) == (b <= cut)
        inverse += 1
    for m in range(1, 21):
        lo = (m + 1) // 2
        for mask in range(1 << (m - lo)):
            flags = {x for x in range(lo + 1, m + 1)
                     if (mask >> (x - lo - 1)) & 1}

            def f(x):
                return min(2 * m - 1, max(0, 2 * x - (1 if x in flags else 2)))

            assert f(0) == 0 and all(f(x) <= f(x + 1) for x in range(m + 2))
            for q in range(m + 3):
                results = list(trace(m, q, f))
                safe = all(a and b for a, b in results)
                assert safe == (q <= lo or q in flags)
                if lo < q <= m and q not in flags:
                    assert not results[1][0] and all(b for _, b in results)
                    false_safe += 1
                paths += 1
            patterns += 1
    print(f"inverse={inverse} patterns={patterns} paths={paths} "
          f"interior_post_only_false_positive={false_safe} epochs_per_path=6")


if __name__ == "__main__":
    main()
