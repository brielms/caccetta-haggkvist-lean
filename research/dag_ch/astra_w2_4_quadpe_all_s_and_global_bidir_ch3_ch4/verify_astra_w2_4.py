"""Exact checks for the shifted objective and uniform backward packing.
Run with -u -B -W error. No data files, random inputs or solvers.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def graph(n, edges):
    out = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        out[i] |= 1 << j
    return tuple(out)


def circle(n, steps):
    return graph(n, ((i, (i + t) % n) for i in range(n) for t in steps))


def path(n):
    return graph(n, ((i, i + 1) for i in range(n - 1)))


def reverse(g):
    inc = [0] * len(g)
    for i, row in enumerate(g):
        for j in bits(row):
            inc[j] |= 1 << i
    return tuple(inc)


def union(g, mask):
    ans = 0
    for i in bits(mask):
        ans |= g[i]
    return ans


def reach(g, depth):
    ans = g
    for _ in range(1, depth):
        ans = tuple(row | union(g, row) for row in ans)
    return ans


def free(g, q):
    r = reverse(g)
    return all(not (row & (r[i] | (1 << i)))
               for i, row in enumerate(reach(g, q - 1)))


def closes(g, q, x, y):
    """The new arc x -> y is on a cycle of length at most q."""
    seen = layer = 1 << y
    for _ in range(q-1):
        layer = union(g, layer) & ~seen
        if layer >> x & 1:
            return True
        seen |= layer
    return False


def strong(g):
    for adj in (g, reverse(g)):
        seen = new = 1
        while new:
            new = union(adj, new) & ~seen
            seen |= new
        if seen.bit_count() < len(g):
            return False
    return True


def prime(g):
    inc, n = reverse(g), len(g)
    for i in range(n):
        distinguish = [(g[i] ^ g[v]) | (inc[i] ^ inc[v]) for v in range(n)]
        for j in range(i):
            seen, new = (1 << i) | (1 << j), 1 << j
            while new:
                v = (new & -new).bit_length() - 1
                new ^= 1 << v
                add = distinguish[v] & ~seen
                if (seen | add).bit_count() == n:
                    seen |= add
                    break
                seen |= add
                new |= add
            if seen.bit_count() < n:
                return False
    return True


def induced(g, m):
    return tuple(sum(1 << j for j, v in enumerate(bits(m)) if (g[x] >> v) & 1)
                 for x in bits(m))


def local(g, q):
    deg = [row.bit_count() for row in g]
    m = len(g) * (len(g) - 1) // 2 - sum(deg)
    p = [min(deg[j] for j in bits(row | (1 << i)))
         for i, row in enumerate(reach(g, q - 2))]
    return 2 * m // (q - 2) - sum(p), p


def classify(q):
    m = q + 1
    base = [(i, (i + 1) % m) for i in range(m)] + [(m, i) for i in range(m)]
    found = Counter()
    for word in product((-1, 0, 1), repeat=m + 1):
        edges = base + [((m+1, i) if sign > 0 else (i, m+1))
                        for i, sign in enumerate(word) if sign]
        g = graph(m + 2, edges)
        if not free(g, q):
            continue
        val, p = local(g, q)
        if val < 0:
            assert min(word[:-1]) >= 0 and p == [1] * (m + 2)
            assert val == word.count(0) - 2
            found[val] += 1
    assert found == ({-2: 2} if q == 3 else {-2: 2, -1: 2*m + 1})
    print("local classification", q, sorted(found.items()))


def packing(g, q, audit=False):
    """Evaluate d U directly by centers, independently audit its allocation."""
    d = g[0].bit_count()
    assert d and all(row.bit_count() == d for row in g)
    inc = reverse(g)
    h = tuple(row | union(g, row) for row in g)
    back = reverse(h)
    n2 = [a & ~b for a, b in zip(h, g)]
    S = [(q - 2) * (row.bit_count() - d) +
         ((row & ~back[i]).bit_count() if q == 3 else 0)
         for i, row in enumerate(n2)]
    pairs = sum((parents & ~(h[x] | back[x] | (1 << x))).bit_count()
                for parents in inc for x in bits(parents))
    score = d * sum(S) + pairs
    var = sum((row.bit_count() - d) ** 2 for row in inc)
    if audit:
        assert free(g, q)
        check = lower = var
        for x, row in enumerate(g):
            D = induced(g, row)
            low, ps = local(D, q)
            m = d * (d - 1) // 2
            loss = extra = 0
            for j, w in enumerate(bits(row)):
                t = (row & g[w]).bit_count()
                m -= t
                e = (n2[x] & ~(g[w] | inc[w] | (1 << w))).bit_count()
                assert t - e <= ps[j]
                loss += t - e
                if q == 3:
                    extra += (n2[x] & ~(back[x] | inc[w])).bit_count()
            check += 2 * m - (q - 2) * loss + extra
            lower += (q - 2) * low + extra
        assert score == check and score >= lower
        assert score <= d * len(g) * (len(g) - q * d - 1)
    return score, var, min(S)


class Rng:
    """Park-Miller generator with explicit integer sampling."""
    def __init__(self, seed):
        self.state = seed

    def pick(self, n):
        self.state = self.state * 48271 % 2147483647
        return self.state % n


def ring(q, a, omit):
    m = q * a + 1
    n = (q + 1) * m
    E = []
    for i in range(n):
        base, x = divmod(i, m)
        E.extend((i, base * m + (x + t) % m) for t in range(1, a + 1))
        dest = (base + 1) * m % n
        E.extend((i, dest + (x + t) % m) for t in range(m - omit))
    return graph(n, E)


def exceptional(q, h, many):
    m, d = q + 1, q + 1 + h
    first, cycle = many + d, many + h
    n = first + (q + 1) * d
    E = [(x, j) for x in range(many) for j in range(many, first)]
    for w in range(many, cycle):
        E.extend((w, j) for j in range(w + 1, w + 1 + d))
    for i in range(m):
        E.append((cycle + i, cycle + (i + 1) % m))
        E.extend((cycle + i, first + j) for j in range(d - 1))
    for i in range(first, n):
        dest = first + ((i - first) // d + 1) * d
        row = list(range(dest, dest + d)) if dest < n else list(range(first, first + d))
        if dest == n:
            row[0] = (i - first) % many
        E.extend((i, j) for j in row)
    return graph(n, E)


def anneal(q):
    rng = Rng(102 + q)
    counts = Counter()
    minima = {}
    seeds = [circle(q*d + 4, range(1, d + 1)) for d in (3, 5, 8)]
    seeds += [circle(31, [1, 2, 4, 5, 7]), ring(q, 1, 1), ring(q, 2, 2)]
    seeds += [exceptional(q, h, c) for h, c in ((1, 1), (2, 3))]
    for seed in seeds:
        n, d = len(seed), seed[0].bit_count()
        assert free(seed, q) and strong(seed)
        packing(seed, q, True)
        regular = all(r.bit_count() == d for r in reverse(seed))
        for swap in ([True, False] if regular else [False]):
            G = seed
            cost = packing(G, q)[0]
            steps = 4200 if swap else 3000
            for it in range(steps):
                i = rng.pick(n)
                a = tuple(bits(G[i]))[rng.pick(d)]
                R = list(G)
                if swap:
                    j = (i + 1 + rng.pick(d + 2)) % n
                    targets = G[j] & ~G[i]
                    if not targets:
                        continue
                    b = tuple(bits(targets))[rng.pick(targets.bit_count())]
                    if i == j or j == a or R[j] >> a & 1:
                        continue
                    R[j] ^= (1 << a) | (1 << b)
                else:
                    b = rng.pick(n)
                if i == b or R[i] >> b & 1:
                    continue
                R[i] ^= (1 << a) | (1 << b)
                H = tuple(R)
                if closes(H, q, i, b) or (swap and closes(H, q, j, a)):
                    continue
                if not strong(H):
                    continue
                audit = counts["tested"] % (11 if swap else 73) == 0
                val, var, bad = packing(H, q, audit)
                assert val >= 0
                key = "irregular" if var else "Eulerian"
                counts["tested"] += 1
                counts[key] += 1
                minima[key] = min(minima.get(key, val), val)
                if bad < 0:
                    counts["negative row"] += 1
                if audit:
                    if 4 * sum(r.bit_count() < d for r in reverse(H)) >= n:
                        counts["quarter deficient"] += 1
                    tt = sum((row & H[w]).bit_count() for row in H for w in bits(row))
                    if 4 * tt >= n * d * (d - 1) and prime(H):
                        counts["prime dense " + key] += 1
                delta = val - cost
                temp = 1 + (steps - it) * d * d // steps
                if delta <= 0 or rng.pick((temp + delta)**3) < temp**3:
                    G, cost = H, val
                    counts["accepted"] += 1
            packing(G, q, True)
    print("packing", q, dict(sorted(counts.items())), minima)


def mass(g, w):
    return [sum(w[j] for j in bits(row)) for row in g]


def data(g, w, s, complementary=False):
    """Integer doubled D, exact C. Here the tested s are positive integers."""
    d, ell = mass(g, w), mass(reverse(g), w)
    D = [2 * (s*a - b) for a, b in zip(d, ell)]
    if complementary:
        q = s + 1
        assert s > 1 and free(g, q)
        for radius in (q // 2, q - q // 2):
            h = tuple(u & ~v for u, v in zip(reach(g, radius), g))
            for z in (h, reverse(h)):
                D = [a - b for a, b in zip(D, mass(z, w))]
        C = F(s * sum(x*y for x, y in zip(w, D)), 2 * (s-1))
    else:
        h = tuple(union(g, row) & ~row for row in g)
        f, b = mass(h, w), mass(reverse(h), w)
        D = [a - (s-1)*(u+v) for a, u, v in zip(D, f, b)]
        C = s * sum(x*(a-u) for x, a, u in zip(w, d, f))
    return D, C


def gain(x, s, z):
    u = max(-2*s*x, min(z, 2*x))
    return 2*u*z-u*u


def objective(w, s, D, C, r2=0):
    return C + F(gain(sum(w), s, r2) -
                 sum(gain(x, s, z+r2) for x, z in zip(w, D)), 8)


def profile(w, s, D, C):
    """Sweep 8 E as a quadratic in t=2r. Each gain is affine off its box."""
    events = {}
    a, b, c = 0, 0, 8*C
    for x, z, sign in [(sum(w), 0, 1)] + [(u, v, -1) for u, v in zip(w, D)]:
        lo, hi = -2*s*x, 2*x
        b += sign*2*lo
        c += sign*(2*z*lo-lo*lo)
        for t, v in ((lo-z, sign), (hi-z, -sign)):
            events[t] = events.get(t, 0) + v
    assert b == 0
    knots = sorted(events)
    best, arg = c, knots[0]
    for j, t in enumerate(knots):
        value = (a*t+b)*t+c
        if value > best:
            best, arg = value, t
        k = events[t]
        a, b, c = a+k, b-2*t*k, c+t*t*k
        if a < 0 and j+1 < len(knots) and 2*a*t >= -b >= 2*a*knots[j+1]:
            value = c - F(b*b, 4*a)
            if value > best:
                best, arg = value, F(-b, 2*a)
    assert a == b == 0
    assert F(best, 8) == objective(w, s, D, C, arg)
    assert F(best, 8) >= objective(w, s, D, C)
    return F(best, 8)


W7 = [79,100,60,69,81,87,86,87,90,93,94,94,95,96,96,96,95,
      94,93,92,90,88,86,83,79,75,71,66,60,53,46,38,30,13]
W8 = [75,100,54,63,72,81,82,79,83,85,87,87,87,88,88,87,86,
      85,83,81,79,76,73,69,65,60,54,47,41,34,27,13]


def counterexamples():
    for q, w, expected, scale in (
            (7, W7, F(5759, 40), 56), (8, W8, F(4867, 6), 10),
            (9, [i*i*(99-i)**2 for i in range(1, 99)], F(3761385974896, 7), 1)):
        g, s = path(len(w)), q-1
        D, C = data(g, w, s, True)
        pad = [0]*q + w + [0]*q
        assert D == [2*s*pad[i+1] - 2*pad[i-1] -
                     sum(pad[i+t]+pad[i-t] for h in (q//2, (q+1)//2)
                         for t in range(2, h+1)) for i in range(q, q+len(w))]
        val = objective(w, s, D, C)
        two_cap_check(g, w, q, D, C)
        assert val == expected > 0
        assert profile(w, s, *data(g, w, s)) <= 0
        # Exact doubled score sums after transitive refinement.
        P = N = 0
        for x, z in zip(w, D):
            length = scale*x
            start = scale*z + 2*s*(length-1)
            count = min(length, max(0, (start+2*q-1)//(2*q)))
            positive = count*(start-q*(count-1))
            P += positive
            N += positive-length*(start-q*(length-1))
        assert P > s*s*N > 0
        print("complementary", q, "C", C, "E(0)", val, "chain",
              scale*sum(w), P, N, P-s*s*N)
    # Check the two cleared polynomial identities on more than degree-many inputs.
    for h in range(4, 14):
        for q in (2*h, 2*h+1):
            num = sum(t*t-1 for r in (q//2, q-q//2) for t in range(2, r+1))
            coeff = F((q-1)*num, q-2) - q*q
            u = h-4
            rhs = (F(4*u**4+52*u**3+230*u**2+374*u+123, 3*(2*h-1))
                   if q % 2 else F(h*(4*h*h-16*h-5), 6))
            assert coeff == rhs and (q == 8 or coeff > 0)


def first_gradient(g, a, b):
    """Four times the first gradient at kappa=5/4."""
    h = tuple(union(g, row) & ~row for row in g)
    y = [u-v for u, v in zip(a, b)]
    t = [4*u+5*v for u, v in zip(a, b)]
    return [4*(y[i]+x+v)+18*c-u-r for i, (x, v, c, u, r) in enumerate(zip(
        mass(g, y), mass(reverse(g), y), mass(reverse(g), b), mass(h, t), mass(reverse(h), t)))]


def tree():
    return graph(7, [(0,1), (1,2), (2,3), (3,4), (5,3), (5,6)])


def gradient_checks():
    g = tree()
    assert prime(g)
    a = [37285,10756,10116,11240,0,0,35973]
    b = [1024,12052,0,10880,0,11484,0]
    left = [x-4*24669 for x in first_gradient(g, a, b)]
    right = [x+4*24669 for x in first_gradient(reverse(g), b, a)]
    assert left == [720]*6+[205992]
    assert right == [101844,720,73755,720,720,849114,720]
    for H in (circle(11, (1, 3)), circle(23, (1, 4, 7)), grid(5, 7, True)):
        assert all(not row & union(H, row) for row in H)
        u = [1]*len(H)
        assert max(first_gradient(H, u, u)+first_gradient(reverse(H), u, u)) <= 0


def grid(n, m, wrap=False):
    return graph(n*m, ((i*m+j, (x % n)*m + y % m)
                       for i in range(n) for j in range(m)
                       for x, y in ((i+1, j), (i, j+1)) if wrap or (x < n and y < m)))


def dense(k):
    n = 3*k+4
    H = graph(n+4, [(a, (a+t) % n) for a in range(n) for t in range(1, k+1)]
              + [(0, j+n) for j in range(4)] + [(n+j, n+(j+1) % 4) for j in range(4)]
              + [(n, 3)])
    assert prime(H) and strong(H) and free(H, 3)
    assert sum(row.bit_count() for row in induced(H, reverse(H)[0])) == k*(k-1)//2
    return H


def flow_check(g, w):
    d, ell = mass(g, w), mass(reverse(g), w)
    y = [F(0)]*len(g)
    for i, row in enumerate(g):
        for j in bits(row):
            f = F(w[i]*w[j], max(d[i], ell[j]))
            y[i] += f
            y[j] -= f
    assert sum(y) == 0 and all(abs(z) <= x for z, x in zip(y, w))
    D, C = data(g, w, 1)
    assert 2*C + sum(t*(t-z) for t, z in zip(y, D)) <= 0


def two_cap_check(g, w, q, D, C):
    """Independent Eq. (12) evaluation with entries of 2Z."""
    W = sum(w)
    a, c = q//2, (q+1)//2
    H = [mass(h, w) for j in (a, c) for h in (reach(g, j), reverse(reach(g, j)))]
    out, inc = mass(g, w), mass(reverse(g), w)
    Z2 = [2*(W-x)-sum(h[i] for h in H) for i, x in enumerate(w)]
    F0 = [W-x-d-l for x, d, l in zip(w, out, inc)]
    assert all(0 <= z <= 2*f for z, f in zip(Z2, F0))
    const = F(sum(x*(q*f-z) for x, f, z in zip(w, F0, Z2)), q*q*(q-2))
    for b in (F(W, q), F(2*W, 3)):
        val = const - b*b
        for x, d, z in zip(w, out, Z2):
            r = b-d-F(z, 2*q)
            val += max(r, 0)**2 - max(r-x, 0)**2
        assert q*q*val == -2*objective(w, q-1, D, C, 2*(W-q*b))


def tests():
    rng = Rng(4133)
    count = Counter()
    ttfree = [tree(), grid(5, 6), grid(5, 7, True), circle(11, (1, 3)),
              circle(23, (1, 4, 7))]
    for _ in range(45):
        n = 8+rng.pick(16)
        E = []
        for i in range(1, n):
            j = rng.pick(i)
            E.append((i, j) if rng.pick(2) else (j, i))
        ttfree.append(graph(n, E))
    for H in ttfree:
        assert all(not row & union(H, row) for row in H)
        for _ in range(4):
            w = [1+rng.pick(2**rng.pick(14)) for _ in H]
            flow_check(H, w)
            for s in (1, 2, 5, 32, 1024):
                assert profile(w, s, *data(H, w, s)) <= 0
                count["TT-free"] += 1
    for k in range(2, 9):
        H = dense(k)
        for _ in range(24):
            w = [1 + rng.pick(200) for _ in H]
            two_cap_check(H, w, 3, *data(H, w, 2, True))
            assert data(H, w, 2, True) == data(H, w, 2)
            assert profile(w, 2, *data(H, w, 2)) <= 0
            count["prime"] += 1
    for q in range(3, 11):
        s = q-1
        for k in range(1, 6):
            H = circle(q*k+1, range(1, k+1))
            for _ in range(10):
                w = [1+rng.pick(120) for _ in H]
                D, C = data(H, w, s, True)
                assert D == [2*(x+q*y-sum(w)) for x, y in zip(w, mass(H, w))]
                assert profile(w, s, D, C) <= 0
                count["tight"] += 1
                # General monotone intervals at the K endpoint.
                mask = rng.pick(1 << len(H)) or 1
                J = induced(H, mask)
                v = [w[i] for i in bits(mask)]
                K = [2*(x+q*y-sum(v)) for x, y in zip(v, mass(J, v))]
                C0 = F(s*sum(x*y for x, y in zip(v, K)), 2*(s-1))
                assert profile(v, s, K, C0) <= 0
                count["K restrictions"] += 1
    print("nonpositive complete profiles", dict(count))


def main():
    gradient_checks()
    counterexamples()
    tests()
    for q in (3, 4):
        classify(q)
        for d in range(1, 10):
            H = circle(q*d+1, range(1, d+1))
            assert packing(H, q, True) == (0, 0, 0)
        anneal(q)
    print("all exact checks passed")


if __name__ == "__main__":
    main()
