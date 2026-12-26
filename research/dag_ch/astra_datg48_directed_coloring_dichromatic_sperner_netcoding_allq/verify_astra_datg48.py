#!/usr/bin/env python3
"""Exact finite certificates for Pillar 48. No packages or input files."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from resource import RUSAGE_SELF, getrusage

if not __debug__:
    raise RuntimeError("Run without -O")


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def mask_of(vertices):
    return sum(1 << i for i in set(vertices))


def graph(n, edges=()):
    rows = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        rows[i] |= 1 << j
    return tuple(rows)


def edges(d):
    return [(i, j) for i, row in enumerate(d) for j in bits(row)]


def rev(d):
    return graph(len(d), ((j, i) for i, j in edges(d)))


def bar(d):
    return tuple(((1 << len(d)) - 1) ^ (1 << i) ^ r for i, r in enumerate(d))


def interval(n, h):
    return graph(n, ((i, (i + j) % n) for i in range(n) for j in range(1, h + 1)))


def cycle(n):
    return interval(n, 1)


def subst(g, children):
    assert len(g) == len(children) and all(children)
    tags = [(i, x) for i, h in enumerate(children) for x in range(len(h))]
    return graph(len(tags), ((u, v) for u, (i, x) in enumerate(tags)
                             for v, (j, y) in enumerate(tags)
                             if (g[i] >> j) & 1 or (i == j and (children[i][x] >> y) & 1)))


def free(d, q, strong=False):
    for i in range(len(d)):
        layer = seen = 1 << i
        step = 0
        while layer:
            step += 1
            nxt = 0
            for j in bits(layer):
                nxt |= d[j]
            assert step > q or not (nxt >> i) & 1
            layer = nxt & ~seen
            seen |= nxt
        if strong:
            assert seen.bit_count() == len(d)


def dag(d, s):
    while s:
        x = next((i for i in bits(s) if not d[i] & s), None)
        if x is None:
            return False
        s ^= 1 << x
    return True


@lru_cache(maxsize=64)
def acyclic_data(d):
    """Direct subset DP. Retain maximal DAGs for LPs and all counts for comparison."""
    n = len(d)
    assert n <= 18
    good = bytearray(1 << n)
    good[0] = 1
    counts = [1] + [0] * n
    maximal = []
    for s in range(1, 1 << n):
        for i in bits(s):
            if not d[i] & s:
                good[s] = good[s ^ (1 << i)]
                break
        counts[s.bit_count()] += good[s]
    for s, yes in enumerate(good):
        if yes and not any(good[s | (1 << i)] for i in bits(((1 << n) - 1) ^ s)):
            maximal.append(s)
    return tuple(maximal), tuple(counts)


def alpha(d, w=None):
    if w is None:
        w = [1] * len(d)
    return max(sum(w[i] for i in bits(s)) for s in acyclic_data(d)[0])


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def lp(rows, cost):
    """Maximize cost*x subject to rows*x <= 1 and x >= 0. Bland's rule."""
    m, n = len(rows), len(cost)
    basis = list(range(n, n+m))
    tab = [[F(z) for z in row] + [F(i == j) for j in range(m)] + [F(1)]
           for i, row in enumerate(rows)]
    obj = [-F(z) for z in cost] + [F(0)]*(m+1)
    while True:
        j = next((i for i, z in enumerate(obj[:-1]) if z < 0), None)
        if j is None:
            break
        _, _, k = min((row[-1]/row[j], basis[i], i)
                      for i, row in enumerate(tab) if row[j] > 0)
        scale = tab[k][j]
        pivot = [z/scale for z in tab[k]]
        tab[k], basis[k] = pivot, j
        live = [(a, v) for a, v in enumerate(pivot) if v]
        for i, row in enumerate(tab + [obj]):
            if i != k and row[j]:
                t = row[j]
                for a, v in live:
                    row[a] -= t*v
    x = [F(0)]*n
    for i, row in zip(basis, tab):
        if i < n:
            x[i] = row[-1]
    y = obj[n:-1]
    assert min(x+y) >= 0 and obj[-1] == dot(cost, x) == sum(y)
    assert all(dot(row, x) <= 1 for row in rows)
    assert all(dot(col, y) >= c for col, c in zip(zip(*rows), cost, strict=True))
    return obj[-1], x, y


def cover(d, demand=None):
    a = acyclic_data(d)[0]
    rows = [[(s >> j) & 1 for j in range(len(d))] for s in a]
    return lp(rows, demand if demand is not None else [1]*len(d))


def scores(d, q, w, diag=1):
    return [diag*w[i] + q*sum(w[j] for j in bits(row)) for i, row in enumerate(d)]


def saddle(d, q, w, p, value, diag=1):
    assert min(w+p) >= 0 and sum(w) == sum(p) == 1
    assert min(scores(d, q, w, diag)) == value == max(scores(rev(d), q, p, diag))


def game(d, q, diag=1):
    n = len(d)
    rows = [[diag*(i == j) + q*((d[i] >> j) & 1) for i in range(n)] for j in range(n)]
    a, p, w = lp(rows, [1]*n)
    saddle(d, q, [z/a for z in w], [z/a for z in p], 1/a, diag)
    return 1/a


def valid_color(d, r, s, colors):
    assert len(colors) == len(d) and all(0 <= x < r for x in colors)
    return (all(colors[i] == colors[j] or (colors[j]-colors[i]) % r >= s for i, j in edges(d))
            and all(dag(d, mask_of(i for i, x in enumerate(colors) if x == c))
                    for c in set(colors)))


def circular(d):
    """Exhaust the rational weak palette candidates, with rotation fixed."""
    n = len(d)
    incoming = rev(d)
    order = sorted(range(n), key=lambda i: -(d[i] | incoming[i]).bit_count())
    for t in sorted({F(r, s) for r in range(1, n+1) for s in range(1, r+1)}):
        r, s = t.numerator, t.denominator
        slots = [0]*r
        c = [-1]*n

        def visit(k):
            if k == n:
                return True
            i = order[k]
            for b in range(r if k else 1):
                if any(d[i] & slots[(b+j) % r] or incoming[i] & slots[(b-j) % r]
                       for j in range(1, s)):
                    continue
                slots[b] |= 1 << i
                c[i] = b
                if dag(d, slots[b]) and visit(k+1):
                    return True
                slots[b] ^= 1 << i
            return False

        if visit(0):
            assert valid_color(d, r, s, c)
            return t
    raise AssertionError("missing integer coloring")


def ceil(x):
    return -(-x.numerator // x.denominator)


def multicover(g, demands):
    sets = acyclic_data(g)[0]

    @lru_cache(None)
    def solve(w):
        if not any(w):
            return 0
        i = w.index(max(w))
        return 1 + min(solve(tuple(max(0, x-((a >> j) & 1)) for j, x in enumerate(w)))
                       for a in sets if (a >> i) & 1)
    return solve(tuple(demands))


def palette_test(g, children):
    d = subst(g, children)
    w = [F(1+(i*i+3*i) % 7, 1+i % 4) for i in range(len(d))]
    inner, a = [], 0
    for h in children:
        inner.append(alpha(h, w[a:a+len(h)]))
        a += len(h)
    assert alpha(d, w) == alpha(g, inner)
    assert cover(d)[0] == cover(g, [cover(h)[0] for h in children])[0]
    c = [circular(h) for h in children]
    b = [ceil(t) for t in c]
    reduced = [interval(k, k-1) if g[i] | rev(g)[i] else children[i]
               for i, k in enumerate(b)]
    actual = circular(d)
    assert actual == circular(subst(g, reduced))
    assert ceil(actual) == multicover(g, b) == multicover(d, [1]*len(d))
    return actual


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mul(a, b, p=0):
    cols = list(zip(*b))
    out = [[dot(row, c) for c in cols] for row in a]
    return [[z % p for z in row] for row in out] if p else out


def rank(a, p=0):
    b = [[v % p if p else F(v) for v in row] for row in a]
    h = 0
    for j in range(len(b[0])):
        k = next((i for i in range(h, len(b)) if b[i][j]), None)
        if k is None:
            continue
        b[h], b[k] = b[k], b[h]
        scale = pow(b[h][j], -1, p) if p else 1/b[h][j]
        for i in range(h+1, len(b)):
            if b[i][j]:
                f = b[i][j]*scale
                for a0 in range(j, len(b[i])):
                    x = b[i][a0] - f*b[h][a0]
                    b[i][a0] = x % p if p else x
        h += 1
    return h


def fitting(d, a, p, expected):
    assert len(d) == len(a) and all(len(row) == len(d) for row in a)
    for i, row in enumerate(a):
        assert (row[i] % p if p else row[i])
        assert all(not row[j] for j in bits(bar(d)[i]))
    assert rank(a, p) == expected


def mds(d, p):
    """Each row interpolates on k successors at distinct integer nodes."""
    n, k = len(d), min(z.bit_count() for z in d)
    assert not p or n <= p
    a = eye(n)
    for i, row in enumerate(d):
        targets = list(bits(row))[:k]
        for j in targets:
            z = -1
            for h in targets:
                if h != j:
                    z *= (i-h)*(pow(j-h, -1, p) if p else F(1, j-h))
            a[i][j] = z % p if p else z
        for power in range(k):
            value = sum(v*(j**power) for j, v in enumerate(a[i]))
            assert (value % p if p else value) == 0
    return a


def tensor(a, b):
    return [[x*y for x in u for y in v] for u in a for v in b]


def strong(d, e):
    m = len(e)
    return graph(len(d)*m, ((i*m+j, u*m+v) for i, a in enumerate(d)
                             for j, b in enumerate(e) for u in bits(a | (1 << i))
                             for v in bits(b | (1 << j)) if (i, j) != (u, v)))


def lifted_fit(g, blocks, p):
    """Compress the diagonal blocks, fit the outer blow-up, then expand."""
    dims = [rank(a, p) for a in blocks]
    size, total = sum(dims), sum(map(len, blocks))
    left = [[0]*size for _ in range(total)]
    right = [[0]*total for _ in range(size)]
    x = y = 0
    for block, k in zip(blocks, dims):
        # For these inputs the leading principal k-minor is nonsingular.
        z = [row[:k]+unit for row, unit in zip(block[:k], eye(k))]
        for j in range(k):
            i = next(i for i in range(j, k) if z[i][j])
            z[j], z[i] = z[i], z[j]
            s = pow(z[j][j], -1, p) if p else 1/F(z[j][j])
            z[j] = [(u*s) % p if p else u*s for u in z[j]]
            for i in range(k):
                if i != j:
                    t = z[i][j]
                    z[i] = [(a-t*b) % p if p else a-t*b for a, b in zip(z[i], z[j])]
        l = [row[:k] for row in block]
        r = mul([row[k:] for row in z], block[:k], p)
        assert mul(l, r, p) == block
        for i, row in enumerate(l):
            left[x+i][y:y+k] = row
        for i, row in enumerate(r):
            right[y+i][x:x+len(block)] = row
        x += len(block)
        y += k
    blow = subst(g, [graph(k) for k in dims])
    return mul(mul(left, mds(blow, p), p), right, p)


def hom(d, m, requirements):
    return sum(all(x[i] == x[j] or (d[x[i]] >> x[j]) & 1 for i, j in requirements)
               for x in product(range(len(d)), repeat=m))


def hom_sub(g, hs, m, requirements):
    ans = 0
    for z in product(range(len(g)), repeat=m):
        if any(z[i] != z[j] and not (g[z[i]] >> z[j]) & 1 for i, j in requirements):
            continue
        term = 1
        for a in set(z):
            ind = [i for i in range(m) if z[i] == a]
            sub = [(ind.index(i), ind.index(j)) for i, j in requirements if z[i] == z[j] == a]
            term *= hom(hs[a], len(ind), sub)
        ans += term
    return ans


def code_count(g, hs, m, k):
    d = subst(g, hs)
    pairs = list(permutations(range(m), 2))
    total = 0
    for mask in range(1 << len(pairs)):
        req = [pairs[i] for i in bits(mask)]
        h = hom_sub(g, hs, m, req)
        assert h == hom(d, m, req)
        total += (-1)**len(req) * h**k
    power = d
    for _ in range(1, k):
        power = strong(power, d)
    direct = sum(all(not (power[u] >> v) & 1 for u, v in permutations(xs, 2))
                 for xs in permutations(range(len(power)), m))
    assert direct == total


def check_powers():
    for q in range(2, 6):
        g = q+1
        for d, cap in [(cycle(g), q), (bar(cycle(g)), 2)]:
            power = strong(d, d)
            for p in (0, 101):
                a = mds(d, p)
                fitting(power, tensor(a, a), p, cap*cap)
            # All words of the same sum of ranks in a topological alphabet.
            letters = range(cap) if cap == q and d == cycle(g) else range(cap-1, -1, -1)
            assert dag(d, mask_of(letters))
            for k in range(1, 5):
                levels = {}
                for w in product(letters, repeat=k):
                    levels.setdefault(sum(w), []).append(w)
                best = max(levels.values(), key=len)
                assert len(best)*(k*(cap-1)+1) >= cap**k
                assert all(any(x != y and not (d[x] >> y) & 1 for x, y in zip(a1, a2))
                           for a1, a2 in permutations(best, 2))
    for q in range(2, 5):
        hs = [graph(2)] + [graph(1)]*q
        for g, h in ((cycle(q+1), hs), (bar(cycle(q+1)), list(map(bar, hs)))):
            for k in (1, 2):
                code_count(g, h, 3, k)
    print("Strong powers, independent codes and both homomorphism recursions passed")


def check_substitutions():
    for q in range(2, 6):
        m = q+1
        base = cycle(m)
        hs = [cycle(m)] + [graph(1)]*(m-1)
        d = subst(base, hs)
        free(d, q, True)
        assert palette_test(base, hs) == 2
        assert palette_test(graph(3, [(0, 1)]), [graph(1), graph(1), cycle(m)]) == F(m, q)
        assert palette_test(graph(2, [(0, 1)]), [cycle(m), graph(1)]) == 2
        # The integrated lower bound on a clique palette can be strict.
        if 1+q*m <= 16:
            almost = [graph(1)]+[cycle(m)]*q
            assert palette_test(base, almost) > F(2*m-1, m-1)
        for b, c in ((base, hs), (bar(base), list(map(bar, hs)))):
            target = alpha(b, [alpha(h) for h in c])
            full = subst(b, c)
            assert alpha(full) == target
            for p in (0, 101):
                block = lifted_fit(b, [mds(h, p) for h in c], p)
                fitting(full, block, p, target)
        # A nonconstant set of child orders with equal integral demand two.
        hs = [cycle(m+(i % 2)) for i in range(m)]
        d = subst(base, hs)
        colors = [(m*(x == len(h)-1)-i) % (2*m) for i, h in enumerate(hs) for x in range(len(h))]
        assert valid_color(d, 2*m, q, colors)
        assert multicover(base, [2]*m) == ceil(F(2*m, q))
        if len(d) <= 12:
            assert palette_test(base, hs) == F(2*m, q)
        for k in range(2, 6):
            h = 1
            for _ in range(k-1):
                h = ceil(F(m*h, q))
            candidates = []
            for digits in product(range(q), repeat=k):
                num = m**k + sum(v*q**i*m**(k-1-i) for i, v in enumerate(digits))
                if num % (q**k) == 0:
                    candidates.append(num // (q**k))
            assert candidates == [ceil(F(m*h, q))]
            assert multicover(base, [h]*m) == ceil(F(m*h, q))
            palettes = [[(m*j-i) % (m*h) for j in range(h)] for i in range(m)]
            reduced = subst(base, [interval(h, h-1)]*m)
            assert valid_color(reduced, m*h, q, sum(palettes, []))
        if m*m <= 16:
            z = subst(base, [base]*m)
            assert alpha(z) == q*q
            assert game(z, q) == 1
            if m*m <= 10:
                assert cover(z)[0] == F(m, q)**2
                assert circular(z) == F(2*m, q)
            for b, u, cap in ((base, z, q*q), (bar(base), bar(z), 4)):
                for p in (0, 101):
                    fitting(u, lifted_fit(b, [mds(b, p)]*m, p), p, cap)
    print("Weighted DAG and LP substitution, Mohar palettes, towers and block ranks passed")


def check_anchors(d, q):
    n = len(d)
    full = (1 << n)-1
    threshold = F(q, q-1)
    maxima = acyclic_data(d)[0]
    sink_rows = []
    for r in range(n):
        value, _, y = cover(d, [threshold if i == r else 1 for i in range(n)])
        if value > threshold:
            return False
        assert value == threshold
        p = [F(0)]*n
        for s, mass in zip(maxima, y):
            if mass:
                assert (s >> r) & 1
                x = next(i for i in bits(s) if not d[i] & s)
                p[x] += mass/value
                assert d[x] & s == 0 and dag(d, s)
        assert sum(p) == 1
        assert all(q*sum(p[i] for i in bits(row)) <= (j != r) for j, row in enumerate(rev(d)))
        sink_rows.append(p)
    if n > 1 and min(a.bit_count() for a in d)*q == n-1:
        k = (n-1)//q
        assert k > 0 and {r.bit_count() for r in d+rev(d)} == {k}
        nxt = {}
        for s in range(n):
            tset = full ^ d[s]
            assert dag(d, tset)
            assert [i for i in bits(tset) if not tset & d[i]] == [s]
            tset ^= 1 << s
            t = next(i for i in bits(tset) if not d[i] & tset)
            assert t not in nxt
            nxt[t] = s
        order = [0]
        while nxt[order[-1]] != 0:
            order.append(nxt[order[-1]])
            assert len(order) <= n
        assert len(order) == n
        for i, u in enumerate(order):
            assert d[u] == mask_of(order[(i+j) % n] for j in range(1, k+1))
            assert sink_rows[u] == [F(int(v in {order[(i+j*k) % n] for j in range(q)}), q)
                                    for v in range(n)]
    return True


def check_intervals():
    for q in range(2, 10):
        for h in range(1, 5):
            n = q*h + 1
            d = interval(n, h)
            free(d, q, True)
            assert valid_color(d, n, n-h, [(-i) % n for i in range(n)])
            for b, size in ((d, n-h), (bar(d), h+1)):
                assert dag(b, (1 << size)-1)
                for p in (0, 101):
                    fitting(b, mds(b, p), p, size)
                if n <= 16:
                    a = [1+(i*i+q*i) % 5 for i in range(n)]
                    assert alpha(b) == size
                    assert alpha(b, a) == max(sum((a+a)[i:i+size]) for i in range(n))
                    blow = subst(b, [graph(x) for x in a])
                    optimum = alpha(b, a)
                    for p in (0, 101):
                        fitting(blow, mds(blow, p), p, optimum)
            uniform = [F(1, n)]*n
            saddle(d, q, uniform, uniform, F(1))
            if n <= 14:
                assert cover(d)[0] == F(n, n-h)
                assert game(d, q) == 1 and game(d, 1, 0) == F(h, n)
                assert check_anchors(d, q)
            if n <= 9:
                assert circular(d) == F(n, n-h)
            # Explicit rooted laws and the sharp sink-budget charges.
            for r in range(n):
                tails = [(r+j*h) % n for j in range(q)]
                assert sum(d[x] for x in tails) == (1 << n)-1-(1 << r)
                assert all(dag(d, ((1 << n)-1) ^ d[x]) for x in tails)
                assert all(sum((d[x] >> i) & 1 for x in tails) == (i != r) for i in range(n))
            assert all(1 + q*row.bit_count() == n for row in rev(d))
    print("Tight intervals, weighted blow-ups, anchored equality and both capacities passed")


def classify_law(d, q, w):
    n = len(d)
    u = [i for i in range(n) if w[i]]
    if len(u) == 1:
        return all((d[i] >> u[0]) & 1 for i in range(n) if i != u[0])
    k, rem = divmod(len(u)-1, q)
    if rem or not k or any(w[i] != F(1, len(u)) for i in u):
        return False
    if any((d[i] & mask_of(u)).bit_count() < k+1 for i in range(n) if i not in u):
        return False
    return any(all(d[v] & mask_of(u) == mask_of(z[(j+h) % len(z)] for h in range(1, k+1))
                   for j, v in enumerate(z)) for y in permutations(u[1:]) for z in [(u[0],)+y])


def check_criteria():
    for q in range(2, 8):
        m = q+1
        base = cycle(m)
        assert check_anchors(cycle(m+1), q)
        assert game(cycle(m+1), q) == F(m, m+1)
        # A tight proper support and an actual obstruction to any anchored cover.
        larger = graph(m+1, edges(base)+[(m, 0), (m, 1)])
        w = [F(1, m)]*m+[F(0)]
        assert check_anchors(larger, q) and classify_law(larger, q, w)
        assert game(larger, q) == min(scores(larger, q, w)) == 1
        k = q*q
        assert cover(base)[0]*F(k, k-1) == F(q, q-1)
        assert F(m*k, q*(k-1)) == F(q, q-1)
        assert q*(m*k-q*(k-1)) == m*k
        if m*k <= 16:
            a = subst(base, [cycle(k)]*m)
            assert alpha(a) == q*(k-1) and not check_anchors(a, q)
            assert game(a, q) == F(q+F(m, k), m)
        # All single-arc changes of a rim that preserve freeness (plus deletions).
        n = m+1
        for j in (None, *range(2, n)):
            d = graph(n, edges(cycle(n))[1:] if j is None else edges(cycle(n))+[(0, j)])
            if j is not None and n-j+1 <= q:
                continue
            free(d, q)
            v = game(d, q)
            f, _, y = cover(d)
            assert f <= F(m, q) and v <= 1
            if all(d):
                assert game(d, 1, 0) < F(1, q)
                prob = [F(0)]*n
                for t, mass in zip(acyclic_data(d)[0], y):
                    if mass:
                        prob[next(x for x in bits(t) if not d[x] & t)] += mass/f
                assert max(scores(rev(d), q, prob)) <= m*(1-1/f)
            if n <= 7:
                assert check_anchors(d, q)
            if j is not None:
                a = eye(n)
                for i in [0]+list(range(j, n)):
                    a[i][j if i == 0 else (i+1) % n] = -1
                for p in (0, 2, 101):
                    fitting(d, a, p, n-1)
                assert alpha(d) == n-1
        # A C = n-2 boundary from two vertex-disjoint cycles and no other edges.
        u = graph(2*m, edges(base)+[(x+m, y+m) for x, y in edges(base)])
        a = eye(2*m)
        for i, j in edges(u):
            a[i][j] = -1
        fitting(u, a, 0, 2*m-2)
        assert alpha(u) == 2*m-2
    # Nonuniform finite probes. Test helper functions on feasible and infeasible laws.
    for q in range(2, 6):
        d = cycle(q+1)
        for x in product(range(3), repeat=len(d)):
            if sum(x):
                w = [F(t, sum(x)) for t in x]
                assert (min(scores(d, q, w)) == 1) == classify_law(d, q, w)
    print("Scalar and rooted CH, equality supports, feedback and separation probes passed")


def star(r, b):
    return graph(r+1, ((0, i) if i <= b else (i, 0) for i in range(1, r+1)))


def poly_mul(x, y):
    z = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a*b
    return z


def check_blindness():
    for q in range(2, 8):
        m = q+1
        for r in range(2, 5):
            s, base = r+1, cycle(m)
            n = m*s
            all_live = [1]
            for _ in range(m):
                all_live = poly_mul(all_live, [0]+[comb(s, j) for j in range(1, s+1)])
            poly = tuple(comb(n, j)-all_live[j] for j in range(n+1))
            assert max(i for i, z in enumerate(poly) if z) == q*s
            values = []
            for b in range(r+1):
                h = star(r, b)
                d = subst(base, [h]*m)
                free(d, q, True)
                assert rev(h) == graph(s, ((i, 0) if i <= b else (0, i) for i in range(1, s)))
                assert valid_color(d, m, q, [(-i) % m for i in range(m) for _ in range(s)])
                assert dag(d, (1 << (q*s))-1)
                x = [F(0)]*s
                y = x.copy()
                if not b:
                    x[0] = y[0] = F(1)
                else:
                    for i in range(1, b+1):
                        x[i] = y[i] = F(1)
                    if b < r:
                        x[0] = y[r] = F(1, q)
                v = 1/sum(x)
                assert game(h, q) == v
                law = [z*v/m for z in x]*m
                dual = [z*v/m for z in y]*m
                value = (q+v)/m
                saddle(d, q, law, dual, value)
                values.append(value)
                if n <= 16:
                    assert game(d, q) == value
                    assert acyclic_data(d)[1] == poly
                    assert cover(d)[0] == F(m, q)
                    assert check_anchors(d, q)
                direct4 = mask_of([0, 1, s, s+1])
                assert dag(bar(d), direct4)
                for p in (0, 101):
                    fit = eye(m)
                    for i, j in edges(base):
                        fit[i][j] = -1
                    fitting(d, tensor(fit, eye(s)), p, q*s)
                    bip = [[int((i == 0) == (j == 0)) for j in range(s)] for i in range(s)]
                    fitting(bar(d), tensor(mds(bar(base), p), bip), p, 4)
            assert values[0] == 1 and all(a > b for a, b in zip(values, values[1:]))
            assert values[-1] == (q+F(1, r))/m
    print("Strong stars, both reversals and intermediate orientations, polynomial and games passed")


def transfer(d, q, p):
    """Truncated inverse by matrix products vs independent simple path sums."""
    n = len(d)
    a = [[(1+(i+2*j) % (p-1)) if (d[i] >> j) & 1 else 0 for j in range(n)]
         for i in range(n)]
    b = [eye(n)]
    for _ in range(q):
        b.append(mul(b[-1], a, p))
    direct = [[[0]*n for _ in range(n)] for _ in range(q+1)]
    for root in range(n):
        def visit(i, seen, length, coeff):
            direct[length][root][i] = (direct[length][root][i]+coeff) % p
            if length < q:
                for j in bits(d[i] & ~seen):
                    visit(j, seen | (1 << j), length+1, coeff*a[i][j] % p)
        visit(root, 1 << root, 0, 1)
    assert direct == b
    for k in range(1, q+1):
        assert mul(a, b[k-1], p) == b[k] == mul(b[k-1], a, p)
        assert all(b[k][i][i] == 0 for i in range(n))
    if d == cycle(q+1):
        assert mul(b[-1], a, p)[0][0] != 0


def check_trees(q, h):
    d = interval(q*h+1, h)
    n = len(d)
    used, interiors = set(), set()
    for i in range(1, h+1):
        block = list(range(i, n, h))
        assert len(block) == q and not (set(block) & interiors)
        interiors.update(block)
        seq = [0]+block+[0]
        assert all((d[u] >> v) & 1 for u, v in zip(seq, seq[1:]))
        tree = {(0, i)} | {(u, v) for u in block for v in bits(d[u]) if v}
        assert len(tree) == n-1 and not used & tree and tree <= set(edges(d))
        used.update(tree)
        assert {v for _, v in tree} == set(range(1, n))
        seen = {0}
        for _ in range(n):
            seen |= {v for u, v in tree if u in seen}
        assert len(seen) == n
    assert len(interiors) == n-1 and d[0].bit_count() == h


def combination(q, m, r, p):
    sinks = list(combinations(range(m), r))
    end = 1+m+len(sinks)
    routes = list(combinations(range(m), m-r+1))
    for size in range(m+1):
        for subset in combinations(range(m), size):
            assert all(set(subset) & set(t) for t in sinks) == (size >= m-r+1)
    rate = F(m, m-r+1)
    for i in range(m):
        assert sum(rate/len(routes) for t in routes if i in t) == 1
    assert r/rate == F(r*(m-r+1), m)
    arcs = [(0, i+1) for i in range(m)]
    for j, t in enumerate(sinks):
        v = 1+m+j
        assert rank([[pow(i, k, p) for k in range(r)] for i in t], p) == r
        arcs.extend((1+i, v) for i in t)
        arcs.append((v, 0))
    length = q+3
    next_id, expanded, phases = end, [], [0]+[length]*m+[2*length]*len(sinks)
    paths = []
    for u, v in arcs:
        path = [u] + list(range(next_id, next_id+length-1)) + [v]
        phases += [(phases[u]+j) % (3*length) for j in range(1, length)]
        next_id += length-1
        expanded.extend(zip(path, path[1:]))
        paths.append(path)
    d = graph(next_id, expanded)
    free(d, q, True)
    assert valid_color(d, 3*length, 3*length-1, [(-i) % (3*length) for i in phases])
    assert dag(d, (1 << next_id)-2)
    assert all(rev(d)[i].bit_count() == r for i in range(m+1, end))
    # In a strong graph a proper module must have an external predecessor and successor.
    for row in d:
        assert all(not d[x] & d[y] for x, y in combinations(bits(row), 2))
    path = paths[0]
    prob = [F(int(i in path[1:-1]), length-1) for i in range(next_id)]
    assert max(scores(rev(d), q, prob)) <= F(q+1, length-1) < 1


def check_networks():
    for q in range(2, 9):
        for h in range(1, 5):
            check_trees(q, h)
        for d in (cycle(q+1), interval(2*q+1, 2), interval(3*q+1, 3)):
            for p in (2, 5, 101):
                transfer(d, q, p)
        line = edges(cycle(q+1))
        transfer(graph(len(line), ((i, j) for i, (_, v) in enumerate(line)
                                   for j, (u, _) in enumerate(line) if u == v)), q, 5)
        for m, r in ((4, 2), (5, 3), (6, 4)):
            combination(q, m, r, 7)
        multiple_unicast(q, q+1)
    print("Truncated field transfers, disjoint broadcast trees, prime combination networks passed")


def multiple_unicast(q, k):
    """Check both directions of the two-link routing bound and the linear decoder."""
    s = list(range(k))
    u = list(range(k, 2*k))
    t = list(range(2*k, 3*k))
    a, b, c, d = range(3*k, 3*k+4)
    shared = {(a, b), (c, d)}
    links = set(shared)
    for i in range(k):
        links.update([(s[i], u[i]), (u[i], a), (b, t[i]), (t[i], c), (d, s[i])])
        links.update((u[i], t[j]) for j in range(k) if i != j)
    cut = graph(3*k+4, links-shared)
    load = {e: F(0) for e in links}
    for i in range(k):
        seen = {s[i]}
        for _ in cut:
            seen |= {v for x in seen for v in bits(cut[x])}
        assert t[i] not in seen
        j = (i+1) % k
        for path in ([s[i], u[i], a, b, t[i]], [s[i], u[i], t[j], c, d, s[j], u[j], t[i]]):
            for e in zip(path, path[1:]):
                load[e] += F(1, k)
        # Check subtraction and the terminal transfer on every input basis vector.
        for p in (2, 7):
            for word in eye(k):
                side = sum(word[x] for x in range(k) if (u[x], t[i]) in links)
                assert (sum(word)-side) % p == word[i]
    assert max(load.values()) == 1 and all(load[e] == 1 for e in shared)
    n = 3*k+4
    expanded = []
    for x, y in sorted(links):
        vertices = [x]+list(range(n, n+q+2))+[y]
        n += q+2
        expanded.extend(zip(vertices, vertices[1:]))
    network = graph(n, expanded)
    free(network, q, True)
    assert all(network[x].bit_count() == 1 for x in s)
    for row in network:
        assert all(not network[x] & network[y] for x, y in combinations(bits(row), 2))


def boundary(q):
    """A rim with equal-length paths from one vertex and a long return."""
    m = q+1
    z = m
    phase = list(range(q))+[q-1, 0]
    arcs = edges(cycle(m))

    def path(a, b, length, advance):
        v = a
        for j in range(1, length):
            h = len(phase)
            phase.append((phase[a]+min(j, advance)) % q)
            arcs.append((v, h))
            v = h
        arcs.append((v, b))

    for j in range(m):
        path(z, j, q-1, phase[j])
    path(0, z, q+1, q)
    d = graph(len(phase), arcs)
    free(d, q, True)
    assert valid_color(d, q, q-1, [(-i) % q for i in phase])
    assert dag(d, (1 << len(d))-2)
    if len(d) <= 10:
        assert circular(d) == F(q, q-1)
    return d


def check_boundary():
    for q in range(2, 10):
        b = boundary(q)
        if len(b) <= 25:
            assert game(b, q) <= 1
        # Explicit map from an ordered triple in a cyclic blow-up to a tight interval.
        g = q+1
        d = subst(cycle(g), [star(2, 1)]*g)
        e = 2*g+1
        n = q*e+1
        labels = [(e-2)*i+x for i in range(g) for x in (1, 2, 0)]
        assert all(1 <= (labels[v]-labels[u]) % n <= e for u, v in edges(d))
    print("Circular endpoint and strict interval-target certificates passed")



if __name__ == "__main__":
    check_intervals()
    check_substitutions()
    check_powers()
    check_criteria()
    check_blindness()
    check_networks()
    check_boundary()
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    assert rss < 580000
    print("PASS. Linux peak RSS", rss, "KiB")
