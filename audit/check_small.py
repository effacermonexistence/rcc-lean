"""Finite cross-check independent of Lean. No provider, API or benchmark data.

Enumerate the safe gates directly, not via the proposed pair criterion.
Use all partitions of four labelled worlds, including neutral cases.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product


N = 4
IDX = range(N)


def partitions(k, head=()):
    if len(head) == k:
        yield head
        return
    for i in range(2 + max(head, default=-1)):
        yield from partitions(k, head + (i,))


def coarsen(part):
    for mapping in partitions(1 + max(part)):
        yield tuple(mapping[i] for i in part)


def combine(v, s):
    pairs = list(zip(v, s))
    return tuple(pairs.index(p) for p in pairs)


@lru_cache(None)
def repairs(kinds, observations):
    # Try all Boolean choices on observed classes. A neutral world never
    # changes correctness, irrespective of whether both outputs pass or fail.
    classes = sorted(set(observations))
    best = set()
    for choices in product([False, True], repeat=len(classes)):
        gate = dict(zip(classes, choices))
        used = [i for i in IDX if gate[observations[i]]]
        if any(kinds[i] == 'H' for i in used):
            continue
        best.update(i for i in used if kinds[i] == 'G')
    return frozenset(best)


def covered(kinds, view, code, raw):
    for i, j in product(IDX, repeat=2):
        if kinds[i] != 'G' or kinds[j] != 'H' or code[i] != code[j]:
            continue
        if not any(kinds[k] == 'H' and view[k] == view[i] and
                   raw[k] in (raw[i], raw[j]) for k in IDX):
            return False
    return True


def main():
    example = ('GGHH', (0, 1, 1, 2), (1, 0, 0, 0), (0, 0, 1, 2))
    kinds, v, c, raw = example
    for name, signal, expected in [
        ('none', (0, 0, 0, 0), ({0}, {0})),
        ('full', raw, ({0, 1}, {0, 1})),
        ('one bit: raw == 1', (0, 0, 1, 0), ({0, 1}, {0})),
    ]:
        actual = tuple(repairs(kinds, combine(a, signal)) for a in (v, c))
        if actual != expected:
            raise ValueError((name, actual))
        print(name, 'before', sorted(actual[0]), 'after', sorted(actual[1]))
    count = hidden = 0
    for v in partitions(N):
        for c in coarsen(v):
            for raw in partitions(N):
                signals = list(coarsen(raw))
                tests = [tuple(x in pair for x in raw) for pair in
                         combinations_with_replacement(sorted(set(raw)), 2)]
                checks = [(combine(v, s), combine(c, s)) for s in signals]
                bits = [(combine(v, s), combine(c, s)) for s in tests]
                for kinds in map(''.join, product('GHN', repeat=N)):
                    all_ok = all(repairs(kinds, a) == repairs(kinds, b) for a, b in checks)
                    bit_ok = all(repairs(kinds, a) == repairs(kinds, b) for a, b in bits)
                    test = covered(kinds, v, c, raw)
                    if not all_ok == bit_ok == test:
                        raise ValueError((kinds, v, c, raw, all_ok, bit_ok, test))
                    count += 1
                    if not all_ok and repairs(kinds, v) == repairs(kinds, c) and (
                        repairs(kinds, combine(v, raw)) == repairs(kinds, combine(c, raw))):
                        hidden += 1
    if count != 72900 or not hidden:
        raise ValueError((count, hidden))
    print('Four labelled worlds. Configurations:', count)
    print('Criterion / all readouts / pair tests disagreements: 0')
    print('Configurations passing both endpoints but failing an intermediate readout:', hidden)


if __name__ == '__main__':
    main()
