"""Finite checks of the one-block-lookahead construction in EFFECTIVE.md.
Standalone Python 3.9+, standard library only. No network, file or model access.
"""
from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Tuple


@dataclass(frozen=True)
class Block:
    a: int
    b: int
    ua: int
    ub: int
    widths: Tuple[int, ...]   # P_a,...,P_b
    bits: Tuple[int, ...]     # d_a,...,d_b
    starts: Tuple[int, ...]   # first terminal cell of each source suffix
    bumps: int

    @property
    def radix(self) -> int:
        return 1 << (self.bits[-1] - self.bits[0])

    def parent(self, suffix: int) -> int:
        return self.starts[suffix] // self.radix

    def send(self, suffix: int, terminal: int) -> Tuple[int, int]:
        """Return the incoming slot and all wire bits as a fixed-width number."""
        assert 0 <= terminal < self.ub
        return divmod(self.starts[suffix] + terminal, self.radix)

    def receive(self, incoming: int, i: int, wire_prefix: int) -> Tuple[int, int]:
        """Use only bits delivered through absolute stage i; -1 = not at cut."""
        assert self.a < i <= self.b
        width = self.bits[i-self.a] - self.bits[0]
        assert 0 <= wire_prefix < (1 << width)
        address = (incoming << width) + wire_prefix
        remain = self.bits[-1] - self.bits[i-self.a]
        lo, hi = address << remain, (address+1) << remain
        j = bisect_left(self.starts, hi) - 1
        if j < 0 or self.starts[j] + self.ub <= lo:
            raise ValueError("unused address")
        copies = self.widths[-1] // self.widths[i-self.a]
        return j // copies, lo - self.starts[j] if i == self.b else -1


def build(d: Callable[[int], int], k: int, j: int, a: int, ua: int, pa: int) -> Block:
    """Build block j starting at a. pa is the integer source width P_a."""
    eps = Fraction(1, 8*(j+1)*(j+2))  # eta = 1/8
    widths, bits = [pa], [d(a)]
    assert k > 0 and ua > 0 and bits[0] >= 0
    balance = Fraction(ua * pa, 1 << bits[0]) - eps
    b = a
    while widths[-1] * eps < pa * ua * k:
        b += 1
        bits.append(d(b))
        assert bits[-1] >= bits[-2]
        w = widths[-1]
        widths.append(w*3 if w*3 <= (1 << b) else w)
        if widths[-1] * eps < pa * ua * k:  # terminal grid causes no rounding
            balance -= Fraction(widths[-1], 1 << bits[-1])
    assert b > a
    ub = balance // Fraction(widths[-1], 1 << bits[-1])
    if ub < 1:
        raise ValueError("reserve insufficient for this allocation")
    radix = 1 << (bits[-1] - bits[0])
    starts, cursor, bumps = [], 0, 0
    for q in range(widths[-1] // pa):
        # First differing source letter (first suffix: cursor already zero).
        level = next(i for i in range(1, len(widths)) if q % (widths[-1] // widths[i]) == 0)
        grid = 1 << (bits[-1] - bits[level])
        cursor = ((cursor + grid - 1) // grid)*grid
        if cursor % radix + ub > radix:
            cursor += radix - cursor % radix
            bumps += 1
        starts.append(cursor)
        cursor += ub
    return Block(a, b, ua, ub, tuple(widths), tuple(bits), tuple(starts), bumps)


def check(block: Block) -> int:
    """Verify intervals, independent of greedy rounding formula or budget proof.

    At each deadline compare the first/last occupied wire cells for each
    suffix. Disjointness at source-prefix changes suffices by monotonicity;
    this checks every terminal slot without looping over each bit string.
    """
    r = block.radix
    assert len(block.starts) * block.widths[0] == block.widths[-1]
    assert block.ub > 0 and block.starts[0] >= 0
    assert block.starts[-1] + block.ub <= r * block.ua
    assert all(x+block.ub <= y for x, y in zip(block.starts, block.starts[1:]))
    for x in block.starts:
        assert x//r == (x+block.ub-1)//r
    for i in range(block.a+1, block.b+1):
        shift = block.bits[-1] - block.bits[i-block.a]
        group = block.widths[-1] // block.widths[i-block.a]
        prev = -1
        for q, x in enumerate(block.starts):
            if q % group == 0:
                assert prev < (x >> shift)
            prev = (x+block.ub-1) >> shift
            for terminal in (0, block.ub-1):
                incoming, word = block.send(q, terminal)
                got, slot = block.receive(incoming, i, word >> shift)
                assert got == q // group
                assert slot == (terminal if i == block.b else -1)
    return len(block.starts) * block.ub


def schedule(n: int) -> int:
    return n + 2*n.bit_length()


def paired(n: int) -> int:
    return schedule(n + n % 2)


def burst_checks() -> None:
    """Compare two clipped calendars from ADVERSARY.md by backward recursion."""
    width, cuts = [1], [0]
    for n in range(1, 1625):
        p = width[-1]
        width.append(3*p if 3*p <= (1 << n) else p)
        j = len(cuts)
        f = Fraction(width[-1], 1 << n) - Fraction(1, 2)
        if n >= 2**j and 2 < f*(1 << (j+3)) < 3:
            cuts.append(n)
    assert cuts == [0, 7, 23, 31, 58, 104, 337, 738, 1139, 1624]

    def need(a: int, b: int, d: Callable[[int], int]) -> int:
        k = 1
        for t in range(b, a, -1):
            r = 1 << (d(t) - d(t-1))
            fan = width[t] // width[t-1]
            k = (fan*k + r-1) // r
        return k

    for a, b in zip(cuts, cuts[1:]):
        assert need(a, b, lambda t: a if t == a else min(b, schedule(t)+6)) == 1

    def dyadic(t: int) -> int:
        return min(1 << (t-1).bit_length(), schedule(t)+6) if t else 0

    assert [need(0, n, dyadic) for n in (8, 256, 1624)] == [2, 3, 3]


def main() -> None:
    burst_checks()
    for d in (schedule, paired):
        left = build(d, 1, 0, 0, 1, 1)
        right = build(d, 1, 1, left.b, left.ub, left.widths[-1])
        cells = check(left) + check(right)
        assert left.bumps + right.bumps > 0
        # Link two adjacent cuts. The next block chooses the preceding slot.
        for q in range(len(right.starts)):
            p = q % len(left.starts)
            incoming = left.parent(p)
            middle = right.parent(q)
            x, v = left.send(p, middle)
            y, w = right.send(q, right.ub//2)
            assert (x, y) == (incoming, middle)
            assert left.receive(incoming, left.b, v) == (p, middle)
            assert right.receive(middle, right.b, w) == (q, right.ub//2)
        print(f"{d.__name__}: cuts 0/{left.b}/{right.b}; {cells} terminal cells checked by interval; "
              f"{left.bumps+right.bumps} bumps; {len(right.starts)} linked samples passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
