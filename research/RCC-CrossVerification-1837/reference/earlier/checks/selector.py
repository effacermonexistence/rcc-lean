"""Exact-K selector from SELECTOR.md; standalone Python 3.9+, no dependencies.

Input d(n) counts cumulative whole bits (excluding K). The selector is uniform
given a computable calendar and a feasible seed. Checks below are finite; they
are not a decision procedure for infinite feasibility or a formal proof.
"""
from dataclasses import dataclass
from itertools import accumulate, product
from typing import Callable, Tuple


class Infeasible(ValueError):
    pass


def widths(n):
    p = 1
    for i in range(1, n+1):
        if 3*p <= (1 << i):
            p *= 3
    return p


def unpack(addr, increments):
    """MSB-first packets including one zero symbol for every empty packet."""
    out = []
    for m in reversed(increments):
        addr, r = divmod(addr, 1 << m)
        out.append(r)
    return addr, tuple(reversed(out))


@dataclass(frozen=True)
class Block:
    a: int
    s: int
    h: int
    b: int
    bits: Tuple[int, ...]  # packet sizes, not cumulative, starting at a
    fan: Tuple[int, ...]
    u: Tuple[int, ...]     # U_a through U_b

    def placement(self, word):
        """Original and final starts of the U_b-cell interval."""
        if len(word) != len(self.fan):
            raise ValueError("wrong suffix length")
        base = 0
        for j, digit in enumerate(word):
            if not 0 <= digit < self.fan[j]:
                raise ValueError("bad digit")
            if self.a+j == self.h:
                unused = (base << self.bits[j]) + self.fan[j]*self.u[j+1]
                spare = unused << sum(self.bits[j+1:])
            base = (base << self.bits[j]) + digit*self.u[j+1]
        k = sum(self.bits)
        split = (base >> k) != ((base+self.u[-1]-1) >> k)
        return base, (spare if split else base)

    def send(self, word, slot):
        if not 0 <= slot < self.u[-1]:
            raise ValueError("bad terminal slot")
        return unpack(self.placement(word)[1]+slot, self.bits)

    def decode(self, incoming, packets):
        """Use only received packets. Reject malformed local addresses.

        At the marker the receiver recovers the *unique* split word using
        the hypothetical interior boundary with zero packet extensions.
        This subroutine never queries later actual packets.
        """
        if not 0 <= incoming < self.u[0] or len(packets) > len(self.fan):
            raise ValueError("bad incoming slot or length")
        state = addr = incoming
        decoded = []
        forced = None
        for j, pkt in enumerate(packets):
            m = self.bits[j]
            if not 0 <= pkt < (1 << m):
                raise ValueError("bad packet")
            if forced is not None:
                state = (state << m) + pkt
                decoded.append(forced[j])
                continue
            label = (state << m) + pkt
            x, next_state = divmod(label, self.u[j+1])
            if x < self.fan[j]:
                decoded.append(x)
                state, addr = next_state, (addr << m)+pkt
                continue
            if self.a+j != self.h or label != self.fan[j]*self.u[j+1]:
                raise ValueError("unused slot")
            # addr-state is the canonical start A_h. The first strictly
            # later incoming-slot boundary is offset delta from that start.
            stride = 1 << sum(self.bits[:j])
            delta = stride - (addr-state) % stride
            if delta >= self.u[j]:
                raise ValueError("no interior boundary")
            forced = decoded.copy()
            for t in range(j, len(self.fan)):
                y, delta = divmod(delta << self.bits[t], self.u[t+1])
                if y >= self.fan[t]:
                    raise ValueError("boundary lies in an unused region")
                forced.append(y)
            if delta == 0:
                raise ValueError("boundary is not interior to a terminal word")
            decoded.append(forced[j])
            state = 0
        if len(decoded) < len(self.fan):
            return tuple(decoded), None
        if state >= self.u[-1]:
            raise ValueError("spare address outside the replacement interval")
        if forced is None:
            base, k = addr-state, sum(self.bits)
            if (base >> k) != ((base+self.u[-1]-1) >> k):
                raise ValueError("old interval was replaced")
        return tuple(decoded), state


def build(d: Callable[[int], int], a: int, ua: int):
    """Build one block. Fail on a witnessed zero, never guess future viability."""
    if ua < 1 or d(0) != 0:
        raise ValueError("bad reserve or calendar origin")
    p = p0 = widths(a)
    i, di = a, d(a)
    fan, bits, u = [], [], [ua]
    s = h = None
    while True:
        if s is None and p >= ua*p0:
            s = i
        nxt = d(i+1)
        if not isinstance(nxt, int) or nxt < di:
            raise ValueError("calendar must be nondecreasing and integral")
        r = nxt-di
        f = 3 if 3*p <= (1 << (i+1)) else 1
        v, e = divmod(u[-1] << r, f)
        if not v:
            raise Infeasible(i+1)
        if h is None and s is not None and e:
            h, target = i, p*f*v
        fan.append(f); bits.append(r); u.append(v)
        p, i, di = p*f, i+1, nxt
        if h is not None and p >= target:
            return Block(a, s, h, i, tuple(bits), tuple(fan), tuple(u))


class Selector:
    def __init__(self, d, k):
        self.d, self.k = d, k
        self.blocks = []

    def block(self, j):
        while len(self.blocks) <= j:
            if self.blocks:
                prev = self.blocks[-1]
                self.blocks.append(build(self.d, prev.b, prev.u[-1]))
            else:
                self.blocks.append(build(self.d, 0, self.k))
        return self.blocks[j]

    def required(self, n):
        if n < 0:
            raise ValueError("negative stage")
        j = 0
        while self.block(j).b < n:
            j += 1
        return self.block(j+1 if n else 0).b

    def encode(self, n, digit):
        """Return preamble and packets through n using a zero-indexed path oracle."""
        stop = self.required(n)
        words = []
        for t in self.blocks:
            words.append(tuple(digit(i) for i in range(t.a, t.b)))
            if t.b == stop:
                break
        starts = [t.placement(w)[1] for t, w in zip(self.blocks, words)]
        colors = [v >> sum(t.bits) for v, t in zip(starts, self.blocks)]
        packets = []
        for j, color in enumerate(colors[1:]):
            parent, seq = unpack(starts[j]+color, self.blocks[j].bits)
            assert parent == colors[j]
            packets.extend(seq)
        return colors[0], tuple(packets[:n])

    def decode(self, preamble, packets):
        """Total on packet prefixes: after the first local rejection emit zeros."""
        slot, out, j = preamble, [], 0
        while len(out) < len(packets):
            t = self.block(j)
            chunk = packets[t.a:t.b]
            try:
                xs, slot = t.decode(slot, chunk)
                out.extend(xs)
            except ValueError:
                # Keep the earlier valid outputs, even on malformed transcripts.
                for m in range(1, len(chunk)+1):
                    try:
                        xs, _ = t.decode(slot, chunk[:m])
                    except ValueError:
                        return tuple(out) + (0,)*(len(packets)-len(out))
                    out.append(xs[-1])
            j += 1
        return tuple(out)


def check_block(t):
    """All legal pairs, all deadlines. Independent prefix-dictionary verifier."""
    bad, count = [], 0
    seen = [{} for _ in t.fan]
    length = sum(t.bits)
    for xs in product(*(range(f) for f in t.fan)):
        old, new = t.placement(xs)
        if old != new:
            bad.append((old, new))
        assert 0 <= new <= (t.u[0] << length)-t.u[-1]
        assert new >> length == (new+t.u[-1]-1) >> length
        for z in range(t.u[-1]):
            a = new+z
            parent, seq = unpack(a, t.bits)
            assert t.decode(parent, seq) == (xs, z)
            # Map each wire prefix to a unique source prefix independently
            # of decoder arithmetic. At terminal depth also check slot identity.
            bits_left = length
            for j, size in enumerate(t.bits):
                bits_left -= size
                value = (xs, z) if j+1 == len(t.bits) else xs[:j+1]
                assert seen[j].setdefault(a >> bits_left, value) == value
            count += 1
    assert len(seen[-1]) == count
    return count, bad


def finite_sweep():
    # Every complete *first block* with length <=8, packet sizes 0..2,
    # <=8 cumulative bits, and K=1..5. Incomplete prefixes are not cases.
    class PrefixExhausted(Exception):
        pass
    blocks = pairs = redirects = moved_blocks = 0
    modes = set()
    for n in range(1, 9):
        for steps in product(range(3), repeat=n):
            if sum(steps) > 8:
                continue
            clock = (0, *accumulate(steps))
            def d(i):
                if i > n:
                    raise PrefixExhausted()
                return clock[i]
            for k in range(1, 6):
                try:
                    t = build(d, 0, k)
                except (PrefixExhausted, Infeasible):
                    continue
                if t.b != n:
                    continue
                num, moves = check_block(t)
                blocks += 1; pairs += num; redirects += len(moves)
                if moves:
                    moved_blocks += 1
                    modes.add((t.bits[t.h], (t.u[t.h] << t.bits[t.h]) % 3))
    assert {m for m, _ in modes} == {0, 1, 2}
    assert {e for _, e in modes} == {1, 2}
    print(f"sweep: {blocks} distinct first blocks; {pairs} suffix-slot pairs; "
          f"{redirects} redirected suffixes in {moved_blocks} blocks, "
          f"(marker packet bits, slack)={sorted(modes)}")


def irregular():
    """Exact minimum K=4. Signed surplus, empty marker, divergent sum."""
    ds = [0, *accumulate((0, 2, 1, 2, 0, 0, 2, 1, 0, 0))]
    def d(n):
        while n >= len(ds):
            a = len(ds)-1
            b, p, q = a, widths(a), widths(a)
            while p << a >= q << b:
                b += 1
                if 3*p <= (1 << b):
                    p *= 3
            ds.extend([b-2]*(b-a))
        return ds[n]
    return d


def stress():
    d = irregular()
    # Backward ceiling independent of the forward algorithm.
    required = 1
    for i in reversed(range(10)):
        f = widths(i+1)//widths(i)
        r = 1 << (d(i+1)-d(i))
        required = (f*required+r-1)//r
    assert required == 4
    code = Selector(d, 4)
    t = code.block(0)
    assert (t.a, t.s, t.h, t.b, t.u[-1]) == (0, 4, 4, 8, 3)
    num, moves = check_block(t)
    assert moves == [(511, 520), (767, 840)]
    # Test every first-block wire address, occupied or not, and every prefix.
    outcomes = set()
    for v in range(t.u[0] << sum(t.bits)):
        parent, seq = unpack(v, t.bits)
        full = code.decode(parent, seq)
        for n in range(t.b+1):
            assert code.decode(parent, seq[:n]) == full[:n]
        try:
            pair = t.decode(parent, seq)
        except ValueError:
            continue
        assert pair not in outcomes
        outcomes.add(pair)
    assert len(outcomes) == num
    print(f"irregular: horizon-10 minimum K={required}; {num} valid of {v+1} "
          f"first-block addresses; redirected starts {moves}")
    # Active markers linked through all three U_8 colors, not just one.
    nxt = code.block(1)
    representatives = {}
    for xs in product(*(range(f) for f in nxt.fan)):
        representatives.setdefault(nxt.send(xs, 0)[0], xs)
    assert len(representatives) == t.u[-1]
    for xs in product(*(range(f) for f in t.fan)):
        for y in representatives.values():
            pre, pkts = code.encode(t.b, (xs+y).__getitem__)
            assert code.decode(pre, pkts) == xs
    print(f"linked: {num//t.u[-1]} first suffixes × {t.u[-1]} reachable colors; "
          f"cuts 0/{t.b}/{nxt.b}")


def prefix_tests():
    for name, cal, k, n in [
        ("regular", lambda i: i+2*i.bit_length(), 1, 80),
        ("paired", lambda i: i+i%2+2*(i+i%2).bit_length(), 1, 80),
        ("irregular", irregular(), 4, 24),
    ]:
        code = Selector(cal, k)
        end = code.required(n)
        fans = tuple(f for t in code.blocks for f in t.fan)
        assert len(fans) == end
        for pattern in range(5):
            xs = tuple((pattern+i*(pattern//3)) % f for i, f in enumerate(fans))
            full_pre, full_pkts = code.encode(n, xs.__getitem__)
            for t in range(n+1):
                short = xs[:code.required(t)]
                pre, pkts = code.encode(t, short.__getitem__)
                assert (pre, pkts) == (full_pre, full_pkts[:t])
                assert code.decode(pre, pkts) == xs[:t]
        print(f"{name}: five deterministic paths through {n}; all prefixes; "
              f"required source length {end}")


def obstruction():
    """Contrast: naive contiguous allocation can fail to admit a section.

    Ignore forced unary stages with radix one. For every tested ambiguous
    cylinder, find two finite descendant cylinders forcing opposite flags.
    """
    def step(u):
        r = next(1 << k for k in range(3, 9) if (u << k) % 9 == 4)
        v, e = divmod(r*u, 3)
        assert v % 3 == 1 and e == 1
        return r, v

    u, delta, longest = 2, 1, 0
    for _ in range(64):
        low_end, high_start, boundary = u, 0, delta
        t = 0
        while low_end > boundary or high_start < boundary:
            r, low_end = step(low_end)
            high_start = r*high_start + 2*low_end
            boundary *= r
            t += 1
            assert t <= u.bit_length()+1
        longest = max(longest, t)
        r, u = step(u)
        child, delta = divmod(r*delta, u)
        assert 0 <= child < 3 and 0 < delta < u
    print("naive allocation: opposite forced flags for all 64 nested mixed "
          f"prefixes tested; maximum extra ternary depth {longest}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    stress()
    prefix_tests()
    obstruction()
    finite_sweep()
