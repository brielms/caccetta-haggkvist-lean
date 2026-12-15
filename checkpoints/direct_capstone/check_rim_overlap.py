"""Exact out-neighborhood cut tests for overlapping centers. Run on Colab."""
from fractions import Fraction
from itertools import combinations
from math import comb


def bits(vertices):
    return sum(1 << j for j in vertices)


def members(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length()-1
        mask ^= lowest


def example(d, blocks, r):
    m = 3*d+1
    t = m-d+1
    n0 = 3*r+1
    assert r >= t and blocks*comb(m, t) < r
    out = [bits((i+j) % n0 for j in range(1, r+1)) for i in range(n0)]
    centers = {}
    middle = {}
    for _ in range(blocks):
        s = len(out)
        for i in range(s, s+m):
            middle[i] = s
            inside = bits(s+(i-s+j) % m for j in range(1, d+1))
            out.append(inside | bits(range(r-d)))
        for T in combinations(range(s, s+m), t):
            centers[len(out)] = bits(T)
            out.append(bits(T) | bits(range(r-t)))
    out[n0-1] = bits(centers) | bits(range(r-len(centers)))
    return out, centers, middle


def reachable(rows):
    seen, pending = 0, 1
    while pending:
        seen |= pending
        step = 0
        for j in members(pending):
            step |= rows[j]
        pending = step & ~seen
    return seen.bit_count()


def check(d, blocks, r):
    out, centers, middle = example(d, blocks, r)
    n = len(out)
    m, t, n0 = 3*d+1, 2*d+2, 3*r+1
    assert n == n0+blocks*(m+comb(m, t))
    parents = [0]*n
    for i, row in enumerate(out):
        assert row.bit_count() == r and not (row >> i) & 1
        for j in members(row):
            parents[j] |= 1 << i
    assert reachable(out) == reachable(parents) == n
    bad = 0
    for i, row in enumerate(out):
        assert not parents[i] & row
        assert all(not parents[i] & out[j] for j in members(row))
        core = centers.get(i, 0)
        rest = row & ~core
        # A set meeting rest has a sink. Check a topological order on rest
        # and certify that rest sends no arcs to the core.
        def key(j):
            if j in centers:
                return -2, j
            if j in middle:
                return -1, (j-i) % m
            return 0, (j-i) % n0 if i < n0 else j

        seen = core
        for j in sorted(members(rest), key=key):
            assert not out[j] & seen
            seen |= 1 << j
        if not core:
            continue
        assert core.bit_count() == t
        subset = core
        while subset:
            reach = 0
            for j in members(subset):
                reach |= out[j]
            f = subset.bit_count() - (reach & ~row).bit_count()
            assert f == 1 if subset == core else f <= 0
            bad += int(f > 0)
            subset = (subset-1) & core
    assert bad == blocks*comb(m, t)
    # The uniform price 1/t and the uniform dual weight 1/C(m-1,t-1)
    # have equal objectives. The smallest integral hitting set has m-t+1 members.
    x = Fraction(blocks*m, t)
    assert x == Fraction(bad, comb(m-1, t-1))
    integral = blocks*(m-t+1)
    assert integral == d*blocks
    if d == 2 and r == blocks**2 and blocks >= 17:
        assert x*x <= n+x and integral**2 > n+integral
    print(f'd={d} blocks={blocks} r={r} n={n} cuts={bad} fractional={x} integral={integral}')


if __name__ == '__main__':
    for case in [(2, 1, 8), (2, 17, 289), (2, 24, 576), (3, 1, 48), (4, 1, 300)]:
        check(*case)
