#!/usr/bin/env python3
"""Deterministic exact checks accompanying report.md. No packages or files needed."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm

checks = Counter()
pop = int.bit_count


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def mask_of(vertices):
    z = 0
    for u in vertices:
        z |= 1 << u
    return z


def image(rows, x):
    result = 0
    while x:
        low = x & -x
        result |= rows[low.bit_length() - 1]
        x ^= low
    return result


def closed(rows, x, steps=1):
    for _ in range(steps):
        x |= image(rows, x)
    return x


def transpose(rows):
    rev = [0] * len(rows)
    for u, row in enumerate(rows):
        for v in bits(row):
            rev[v] |= 1 << u
    return rev


def balls(rows, k):
    # Positive lengths 1..k, never erase a possible return to the root.
    res = rows[:]
    for _ in range(1, k):
        cache = {x: x | image(res, x) for x in set(rows)}
        res = [cache[x] for x in rows]
    return res


def strongly_connected(rows, rev, x):
    if not x:
        return False
    for data in (rows, rev):
        seen = front = x & -x
        while front:
            front = image(data, front) & x & ~seen
            seen |= front
        if seen != x:
            return False
    return True


class Graph:
    def __init__(self):
        self.rows = []

    def block(self, n):
        start = len(self.rows)
        self.rows.extend([0] * n)
        return range(start, start + n)

    def link(self, x, y):
        assert not (self.rows[x] >> y & 1)
        self.rows[x] |= 1 << y

    def join(self, xs, ys):
        targets = mask_of(ys)
        for u in xs:
            assert not self.rows[u] & targets
            self.rows[u] |= targets

    def internal(self, block, r):
        for i, u in enumerate(block):
            for step in range(1, r + 1):
                self.link(u, block[(i + step) % len(block)])

    def verify(self, k, d):
        rows = self.rows
        n = len(rows)
        rev = transpose(rows)
        assert all(pop(x) == d for x in rows + rev)
        assert strongly_connected(rows, rev, (1 << n) - 1)
        fwd, back = balls(rows, k), balls(rev, k)
        assert all(not (row >> i & 1) for i, row in enumerate(fwd))
        assert max(map(pop, back)) >= k * d
        assert max(map(pop, fwd)) >= k * d
        checks["regular graphs"] += 1
        checks["regular PB roots"] += n
        checks["regular PB bad roots"] += sum(pop(x) < k * d for x in back)
        checks["regular OAI bad roots"] += sum(pop(x) < k * d for x in fwd)
        return rev, fwd, back


def complete_sources(g, tails, demands):
    """Consecutive intervals, each of size <= d, use each source exactly d times."""
    d = len(tails)
    cursor = 0
    for v, slots in demands.items():
        assert 0 <= slots <= d
        for j in range(slots):
            g.link(tails[(cursor + j) % d], v)
        cursor += slots
    assert cursor == d*d


def check_fragment_rows(rows, fwd, k, s):
    """Independently recompute internal balls and the exact saturated surplus."""
    c = image(rows, s) & ~s
    t = ((1 << len(rows)) - 1) ^ (s | c)
    inner = balls([row & s for row in rows], k)
    for u in bits(s):
        e = pop(rows[u] & c)
        internal = inner[u]
        assert not internal & ~fwd[u]
        surplus = pop(internal) - k*pop(rows[u] & s)
        total = pop(fwd[u]) - k*pop(rows[u])
        loss = (k-1)*e - pop(t)
        assert pop(fwd[u] & ~s) >= k*e-max(0, loss)
        assert total >= surplus-max(0, loss)
        checks["regular transfer rows"] += 1
        if loss >= 0:
            assert not t & ~fwd[u]
            extra = pop(fwd[u] & s & ~internal) + pop(fwd[u] & c) - e
            assert total == surplus + extra - loss
            checks["regular saturated identities"] += 1
        if surplus >= 0 and total < 0:
            assert loss > 0
            checks["internally good failed lifts"] += 1


def sharp(k, r, a, h):
    assert k >= 2 and r >= 2*k + 2 and a >= (k+1)*r + 1 and 0 <= h <= r-k-1
    g = Graph()
    d = a + r
    w = [g.block(d) for _ in range(k+1)]
    x = [g.block(r) for _ in range(k)]
    z = [g.block(a)] + [g.block(a+1) for _ in range(k-2)]
    z.append(g.block(a-k+2-h))
    rr, other = w[0][:r], w[0][r:]
    for left, right in zip(w, w[1:]):
        g.join(left, right)
    for left, right in zip(x, x[1:] + [rr]):
        g.join(left, right)
        g.join(left, z[0])
    for i, block in enumerate(z):
        q = r - int(i == 0 or (i == k-1 and k >= 3))
        assert k*q < len(block)
        g.internal(block, q)
        if i == k-1:
            break
        if 1 <= i <= k-3:
            for j, u in enumerate(block):
                g.join([u], [v for l, v in enumerate(z[i+1]) if l != j])
        else:
            g.join(block, z[i+1])
    p = h + (1 if k == 2 else k-2)
    for i, u in enumerate(z[-2]):
        for j in range(p):
            g.link(u, rr[(p*i+j) % r])
    for i, u in enumerate(z[-1]):
        g.join([u], [v for j, v in enumerate(other) if k != 2 or j != i])
        g.link(u, rr[i % r])
    incoming = transpose(g.rows)
    demands = {v: d - pop(incoming[v]) for block in x + [z[0], w[0]] for v in block}
    assert all(1 <= demands[v] <= d for v in w[0])
    assert all(demands[v] <= a for v in rr)
    assert all(demands[v] <= r + k + h for v in other)
    assert sum(demands[v] for v in w[0]) == 2*a*r - a
    complete_sources(g, w[-1], demands)
    rev, fwd, _ = g.verify(k, d)
    rows = g.rows
    all_v = (1 << len(rows)) - 1
    s = mask_of(v for block in w + x for v in block)
    c = mask_of(z[0])
    t = all_v ^ (s | c)
    assert closed(rows, s) == s | c and pop(t) == (k-1)*a - h
    assert strongly_connected(rows, rev, s) and not strongly_connected(rows, rev, all_v ^ c)
    # Check the robust paths used in the cut proof on actual adjacency.
    base = mask_of(w[-1])
    for block in x + [z[0]]:
        assert min(pop(rev[v] & base) for v in block) > a
        base |= mask_of(block)
    assert all(pop(rev[v] & (base | t)) == d for v in w[0])
    assert all(rev[v] & mask_of(w[-1]) for v in w[0])
    assert all(rows[u] & mask_of(x[0]) == mask_of(x[0]) for u in w[-1])
    assert image(rows, mask_of(z[-2])) & mask_of(rr) == mask_of(rr)
    assert min(pop(rows[u] & mask_of(w[0])) for u in z[-1]) >= a
    assert pop(image(rows, mask_of(z[-1])) & mask_of(w[0])) > a
    for i in range(1, len(z)):
        assert min(pop(rows[u] & mask_of(z[i])) for u in z[i-1]) >= min(a, len(z[i]))
        assert min(pop(rev[v] & mask_of(z[i-1])) for v in z[i]) >= a
    for left, right in zip(w, w[1:]):
        right_mask = mask_of(right)
        assert all(rows[u] == right_mask for u in left)
    for block in z:
        assert strongly_connected(rows, rev, mask_of(block))
    assert all(pop(rows[u] & mask_of(rr)) == p for u in z[-2])
    deletions_left = a-len(z[-1])
    for i, u in enumerate(z[-2]):
        for step in range(1, deletions_left+2):
            assert rows[u] >> z[-2][(i+step) % len(z[-2])] & 1
    # Near-saturating cuts exercising both directions of the reachability proof.
    difficult = {mask_of(w[0][:a]), mask_of(w[-1][:a]), mask_of(z[-1]) | mask_of(rr[:deletions_left])}
    for i in range(1, k-1):
        difficult.add(mask_of(z[i][1:]))
    if k == 2:
        difficult.add(rows[z[-1][0]] & mask_of(w[0]))
    for dead in difficult:
        assert pop(dead) == a and strongly_connected(rows, rev, all_v ^ dead)
        checks["sharp nonseparating deletions"] += 1
    check_fragment_rows(rows, fwd, k, s)
    checks["sharp cut certificates"] += 1
    for u in x[0]:
        inner = outer = 1 << u
        for j in range(1, k+1):
            prev = outer
            inner = closed(rows, inner) & s
            outer = closed(rows, outer)
            assert inner == outer & s and pop(inner) == 1 + j*r
            assert outer & ~s == mask_of(v for block in z[:j] for v in block)
            assert pop(outer) == 1 + j*d + (j-1 if j < k else -h)
            checks["sharp root-radius equalities"] += 1
        assert pop(fwd[u]) == k*d-h
        f = prev ^ (1 << u)
        assert pop(closed(rows, f) ^ f) == d-k+2-h
        assert pop(closed(rows, f & s) ^ (f & s)) == d
        assert closed(rows, s | f) == all_v and pop(all_v ^ (s | f)) == a-k+2-h
        checks["sharp uncrossings"] += 1
    assert all(pop(fwd[v]) == k*d for v in w[0])


def uncross(k, r, p_loss, length):
    # Last small layer with an admissible union, using alternating inner blocks.
    assert r > k*p_loss
    g = Graph()
    half = k//2 + 1
    layers = []
    for _ in range(length):
        blocks = [g.block(r - (p_loss if i % 2 == 0 else 0)) for i in range(2*half)]
        for i, block in enumerate(blocks):
            g.join(block, blocks[(i+1) % len(blocks)])
            if i % 2:
                g.internal(block, p_loss)
        layers.append([v for b in blocks for v in b])
    a = len(layers[0])
    d = a + r
    for i, layer in enumerate(layers):
        g.join(layer, layers[(i+1) % length])
    rev, fwd, _ = g.verify(k, d)
    s = mask_of(layers[0])
    assert strongly_connected(g.rows, rev, s)
    check_fragment_rows(g.rows, fwd, k, s)
    j = 2*(k//2)
    for m in range(1, k+1):
        assert pop(closed(g.rows, s, m) ^ s) == m*a
        checks["outer power cut equalities"] += 1
    for u in layers[0][:r-p_loss]:
        assert pop(fwd[u]) == k*d - (k//2)*p_loss
        f = closed(g.rows, 1 << u, j-1) ^ (1 << u)
        assert pop(f & s) == (j-1)*r - (j//2-1)*p_loss
        assert pop(closed(g.rows, f) ^ f) == d-p_loss
        assert pop(closed(g.rows, f & s) ^ (f & s)) == d-p_loss
        assert pop(closed(g.rows, f | s) ^ (f | s)) == a
        assert (pop(closed(g.rows, f | s)) < len(g.rows)) == (length > j+1)
        checks["no-drop-below-kappa roots"] += 1


def tiny(k, r, d, gaps=2, exhaust=False):
    a = d-r
    t = k*r + 1
    assert t <= a and gaps >= 2
    g = Graph()
    w = [g.block(d) for _ in range(gaps*(k+2))]
    cuts = []
    for idx, left in enumerate(w):
        right = w[(idx+1) % len(w)]
        if idx % (k+2) != k+1:
            g.join(left, right)
            continue
        c, z = g.block(a), g.block(t)
        cuts.append((idx, mask_of(c), mask_of(z)))
        g.join(left, c)
        g.join(c, z)
        g.internal(z, r)
        for i, u in enumerate(left):
            for j in range(r):
                g.link(u, right[(i+j) % d])
        for i, u in enumerate(c):
            holes = {(i+j) % d for j in range(t)}
            g.join([u], [v for l, v in enumerate(right) if l not in holes])
            for j, v in enumerate(z):
                g.link(v, right[(i+j) % d])
    rev, fwd, _ = g.verify(k, d)
    rows = g.rows
    n = len(rows)
    full = (1 << n) - 1
    assert not any(strongly_connected(rows, rev, full ^ c) for _, c, _ in cuts)
    for m in range(1, k+1):
        minimizers = []
        for idx, c, z in cuts:
            removed = mask_of(v for i in range(m-1) for v in w[idx-i])
            x = full ^ (c | z | removed)
            if m == 1:
                check_fragment_rows(rows, fwd, k, x)
            xp = closed(rows, x, m)
            assert xp == full ^ z and pop(xp ^ x) == m*d-r
            minimizers.append(x)
            v = w[idx][0]
            y = full ^ (1 << v) ^ mask_of(u for i in range(1, m+1) for u in w[idx-i])
            assert closed(rows, y, m) == full ^ (1 << v)
            assert pop(y) == n-m*d-1
            assert Fraction(r, pop(y) - pop(x)) == Fraction(1, k-1)
            checks["power/tilt equalities"] += 1
        assert all(x != y and x & y for x, y in combinations(minimizers, 2))
        checks["overlapping atom pairs"] += gaps*(gaps-1)//2
    if exhaust:
        found = set()
        for j in range(a+1):
            for dead in combinations(range(n), j):
                removed = mask_of(dead)
                if not strongly_connected(rows, rev, full ^ removed):
                    found.add(removed)
                checks["exhaustive deletion sets"] += 1
        assert found == {c for _, c, _ in cuts}
        checks["exhaustive minimum cuts"] += len(found)


def perturb(k, jump):
    # Solve (I+k(P+...+P^jump))x = 1 - N e_0 over the rationals, then clear denominators.
    n = jump*k+1
    mat = []
    for i in range(n):
        row = [Fraction(0)] * (n+1)
        row[i] = Fraction(1)
        for j in range(1, jump+1):
            row[(i+j) % n] = Fraction(k)
        row[-1] = Fraction(1 - n*int(i == 0))
        mat.append(row)
    for i in range(n):
        j = next(j for j in range(i, n) if mat[j][i])
        mat[j], mat[i] = mat[i], mat[j]
        pivot = mat[i][i]
        mat[i] = [v / pivot for v in mat[i]]
        for j, row in enumerate(mat):
            if i != j and row[i]:
                mat[j] = [x - row[i]*y for x, y in zip(row, mat[i])]
    c = 2*lcm(*(row[-1].denominator for row in mat))
    x = [int(c*row[-1]) for row in mat]
    assert sum(x) == 0 and all(
        x[i]+k*sum(x[(i+j) % n] for j in range(1, jump+1)) == c*(1-n*int(i == 0))
        for i in range(n))
    return x, c


def mass(weights, x):
    return sum(weights[i] for i in bits(x))


def portal(k, jump, forward, scale, exhaustive):
    x, c = perturb(k, jump)
    n = jump*k+1
    m0 = 1 + max(map(abs, x))
    base = 100*n*m0
    low, high = scale*(base-m0), scale*(base+m0)
    weights = [scale*(base+v) for v in x] + [1]
    old, z = (1 << n)-1, 1 << n
    full = old | z
    rows = [mask_of((i+j) % n for j in range(1, jump+1)) for i in range(n)] + [0]
    if forward:
        rows[0] |= z
        rows[n] = mask_of(range(1, jump+1))
    else:
        for i in range(n-jump, n):
            rows[i] |= z
        rows[n] = 1
    assert low > k
    rev = transpose(rows)
    assert strongly_connected(rows, rev, full)
    out, inc = balls(rows, k), balls(rev, k)
    degrees = [mass(weights, row) + int(i < n) for i, row in enumerate(rows)]
    volumes = [size*d for size, d in zip(weights, degrees)]
    for i in range(n+1):
        assert not ((out[i] | inc[i]) >> i & 1)
        # The internal cycle adds 1 to the degree and k to either ball.
        for b in (out, inc):
            margin = k*degrees[i] - mass(weights, b[i]) - k*int(i < n)
            if i < n:
                assert (b[i] & old) == old ^ (1 << i)
                if i:
                    assert margin >= scale*c - 1
                else:
                    assert margin < 0
        checks["portal root types"] += 1
    # On WHOLE layers the cycle contributes a self-image, even at exact length 1.
    exact = [row | (1 << i) if i < n else row for i, row in enumerate(rows)]
    boundary_rows = exact if forward else transpose(exact)
    shell = [image(balls(exact, k-1), row) for row in exact]
    assert k*mass(weights, exact[0]) < (k-1)*weights[0] + mass(weights, shell[0])
    checks["portal SSG failures at layer zero"] += 1
    for step in range(1, k+1):
        length = jump*(step-1)+1
        w = mask_of([(-i if forward else i) % n for i in range(length)])
        xstar = old ^ w
        bstar = mass(weights, w)
        assert closed(boundary_rows, xstar, step) == old
        assert (length+1)*low > length*high + 1
        assert (length+1)*low*jump*low > (length*high+1)*(jump*high+2)
        assert Fraction((length+1)*low, jump*high+2) > Fraction(length*high, jump*low)
        assert k*mass(weights, image(exact, xstar)) > (k-1)*mass(weights, xstar) + mass(weights, image(shell, xstar))
        checks["portal radius certificates"] += 1
        if not exhaustive:
            continue
        power = balls(boundary_rows, step)
        size_star, vol_star = mass(weights, xstar), mass(volumes, xstar)
        min_star = min(degrees[i] for i in bits(xstar))
        for y in range(1, full):
            g = y | image(power, y)
            if g == full:
                continue
            b = mass(weights, g ^ y)
            assert b >= bstar
            if y != xstar:
                assert b >= (length+1)*low > bstar
                assert mass(weights, y) < size_star and mass(volumes, y) < vol_star
                assert b*min_star > bstar*min(degrees[i] for i in bits(y))
                checks["portal dominated whole-layer sets"] += 1
            if not y & ~xstar:
                assert not y & (z | 1)
                assert (k*mass(weights, image(exact, y))
                        > (k-1)*mass(weights, y) + mass(weights, image(shell, y)))
                checks["portal strict whole-layer sets"] += 1


def blowup_tests():
    # Independent clones. All positive lengths project and lift, no return to a clone.
    for k in range(2, 15):
        for jump in (1, 2, 3, 5, 9):
            n = k*jump + 1
            for kinds in (1, 3):
                rows = []
                for i in range(n):
                    for p in range(kinds):
                        row = 0
                        for step in range(jump+1):
                            for q in range(kinds):
                                if (step == 0 and q == p+1) or (step > 0 and q-p < 2):
                                    row |= 1 << (((i+step) % n)*kinds+q)
                        rows.append(row)
                rev = transpose(rows)
                back = balls(rev, k)
                assert all(not (row >> i & 1) for i, row in enumerate(back))
                for seed in range(8):
                    if seed == 0:
                        w = [97] * len(rows)
                    elif seed == 1 and kinds == 3:
                        w = [max(1, 5*(k-2)), 25, 6]*n
                    elif seed == 2 and kinds == 3:
                        w = [10*k, 20, 9]*n
                    else:
                        w = [73 + ((i*i*17 + i*(31+seed) + seed**3) % 101)
                             for i in range(len(rows))]
                    margins = [mass(w, b) - k*mass(w, o) for b, o in zip(back, rows)]
                    assert max(margins) >= 0
                    checks["D21 blowups" if kinds == 3 else "cycle-power blowups"] += 1
                    checks["blowup root types"] += len(rows)
                    checks["blowup bad root types"] += sum(v < 0 for v in margins)
                    checks["largest blowup order"] = max(checks["largest blowup order"], sum(w))
                    checks["largest blowup minimum outdegree"] = max(
                        checks["largest blowup minimum outdegree"], min(mass(w, o) for o in rows))


def census():
    # All labeled oriented graphs on 2..4 vertices. No degree regularity assumed.
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        v = (1 << n) - 1
        for signs in product((0, 1, 2), repeat=len(pairs)):
            rows = [0]*n
            for (i, j), sign in zip(pairs, signs):
                if sign == 1:
                    rows[i] |= 1 << j
                if sign == 2:
                    rows[j] |= 1 << i
            checks["labeled oriented graphs"] += 1
            cl = [closed(rows, x) for x in range(v+1)]
            b = [pop(g ^ x) for x, g in enumerate(cl)]
            kap = min(b[x] for x in range(1, v) if cl[x] != v)
            fragments = [x for x in range(1, v) if cl[x] != v and b[x] == kap]
            for s in fragments:
                t = v ^ cl[s]
                for y in range(v+1):
                    if not y & s:
                        assert pop(cl[y] & t) >= min(pop(y), pop(t))
                        checks["fragment expansion tests"] += 1
            for k in (2, 3, 4):
                fwd = balls(rows, k)
                if any(fwd[i] >> i & 1 for i in range(n)):
                    continue
                checks["QFree graph-radius pairs"] += 1
                for s in fragments:
                    t = v ^ cl[s]
                    for u in bits(s):
                        inner = 1 << u
                        for _ in range(k):
                            inner = cl[inner] & s
                        e = pop(rows[u] & ~s)
                        y = pop(fwd[u] & ~s)
                        assert y >= e + min((k-1)*e, pop(t))
                        assert pop(fwd[u]) >= pop(inner)-1 + y
                        if (k-1)*e >= pop(t):
                            assert not t & ~fwd[u]
                        checks["fragment root transfers"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute")
    census()
    for k in range(2, 9):
        r = 2*k+2
        for h in (0, 1, r-k-1):
            sharp(k, r, (k+1)*r+1, h)
    for k in range(2, 7):
        for length in (k+1, k+2):
            uncross(k, k+1, 1, length)
    for k in range(2, 8):
        for r in (1, 2, 4):
            tiny(k, r, (k+1)*r+1, exhaust=(k == 2 and r == 1))
    for d in (5, 6, 7, 8, 9, 10, 24, 48):
        tiny(2, 1, d, gaps=3)
    for k in range(2, 15):
        for forward in (False, True):
            for scale in (1, 137):
                portal(k, 2, forward, scale, exhaustive=(k <= 6 and scale == 1))
    for k, jump in ((2, 3), (2, 6), (3, 4), (3, 11), (5, 9), (7, 5)):
        for forward in (False, True):
            portal(k, jump, forward, 7, exhaustive=(k*jump <= 12))
    blowup_tests()
    for name, number in sorted(checks.items()):
        print(f"{name} = {number}")
    print("PASS: sharp transfer loss, admissible uncrossing, cuts, powers, tilts, portal exclusions")
    print("PB counterexamples in tested families = 0")


if __name__ == "__main__":
    main()
