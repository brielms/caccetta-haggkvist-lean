"""Exact replay for Wave 5 slot 2. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

if not __debug__:
    raise RuntimeError("Assertions are part of the verification. Disable -O.")


def dot(row, x):
    return sum(a*b for a, b in zip(row, x, strict=True))


def dual(m):
    """Maximize sum(y) with (M+offset J)^t y <= 1. Stop at a dual certificate."""
    n, h = len(m), len(m[0])
    offset = max(1, 1 - min(map(min, m)))
    a = [[z + offset for z in row] + [1] for row in zip(*m, strict=True)]
    a.append([-1] * n + [0])
    free, basis = list(range(n)), list(range(n, n+h))
    den = 1
    while a[-1][-1] * offset < den:
        j = min((j for j in range(n) if a[-1][j] < 0),
                key=free.__getitem__, default=None)
        if j is None:
            x = [0] * h
            for t, index in enumerate(free):
                if index >= n:
                    x[index-n] = a[-1][t]
            assert min(x) >= 0 and min(dot(row, x) for row in m) > 0
            raise AssertionError(("strict primal", x, m))
        r = min((r for r in range(h) if a[r][j] > 0),
                key=lambda i: (Fraction(a[i][-1], a[i][j]), basis[i]))
        pivot = a[r]
        v = pivot[j]
        for i, row in enumerate(a):
            if i != r:
                t = row[j]
                a[i] = [(v*u-t*z)//den for u, z in zip(row, pivot)]
                a[i][j] = -t
        pivot[j], den = den, v
        free[j], basis[r] = basis[r], free[j]
    y = [0] * n
    for i, index in enumerate(basis):
        if index < n:
            y[index] = a[i][-1]
    g = gcd(*y)
    y = [v//g for v in y]
    assert min(y) >= 0 and sum(y) and max(dot(col, y) for col in zip(*m)) <= 0
    return y


def transpose(a):
    b = [set() for _ in a]
    for i, row in enumerate(a):
        for j in row:
            b[j].add(i)
    return b


def balls(a, k):
    h = a
    for _ in range(1, k):
        h = [row.union(*(a[j] for j in row)) for row in h]
    assert all(i not in row for i, row in enumerate(h))
    return h


def girth_class(a, h2):
    if any(i in h2[j] for i, row in enumerate(a) for j in row):
        return 2
    return 3 if any(i in h2[j] for i, row in enumerate(h2) for j in row) else 4


def matrix(a, h, k=0, c=0):
    """c is twice lambda. Return P_k or 2M."""
    return [[k*v - h[j][i] if k else
             (2+c)*v + (2-c)*a[j][i] - h[i][j] - h[j][i]
             for j, v in enumerate(row)] for i, row in enumerate(a)]


def dense(a):
    return [[int(j in row) for j in range(len(a))] for row in a]


counts, classes, radii = Counter(), Counter(), Counter()


def games(a, h2, hk, k, q, tag):
    for p, c in ((k, 0), (0, 1), (0, 2), (0, 3)):
        m = matrix(a, hk if p else h2, p, c)
        if c == 3:
            scores = list(map(sum, m))
            assert min(scores) < 0 or max(scores) == 0, (a, scores)
            counts["zero row vector"] += int(not any(scores))
        dual(m)
    counts[tag] += 1
    radii[k] += 1
    classes[q] += 1


def direct(a, k, tag):
    h2 = balls(a, 2)
    games(dense(a), dense(h2), dense(balls(a, k)), k, girth_class(a, h2), tag)


def graph(n, arcs):
    a = [set() for _ in range(n)]
    for i, j in arcs:
        a[i].add(j)
    return a


def periodic(s, links, k, tag):
    """Rows of (shift, target type) pairs. Test quotient on translation orbits."""
    top = max(r for row in links for r, j in row)
    h = k*top+1
    assert all(0 <= r and (r or i < j)
               for i, row in enumerate(links) for r, j in row)

    def aggregate(rows):
        return [[sum(y == j for _, y in row) for j in range(s)] for row in rows]
    f = links
    q = 4
    for l in range(2, max(4, k)+1):
        f = [row | {((r+t) % h, z) for r, y in row for t, z in links[y]}
             for row in f]
        if l == 2:
            h2 = aggregate(f)
        if l == k:
            hk = aggregate(f)
        if any((0, i) in row for i, row in enumerate(f)):
            assert l > k
            q = min(q, l-1)
    games(aggregate(links), h2, hk, k, q, tag)
    if tag == "stair" and s == 3 and top == 3:
        full = graph(h*s, ((s*b+i, ((b+r) % h)*s+j) for b in range(h)
                           for i, row in enumerate(links) for r, j in row))
        for mat, sets in ((h2, balls(full, 2)), (hk, balls(full, k))):
            assert all(mat[i % s] == [sum(z % s == j for z in row) for j in range(s)]
                       for i, row in enumerate(sets))


def family_sweep():
    rng = Random(5232026)
    for k in range(2, 13):
        for s, m in product(range(3, 7), (1, 2, 3, 5)):
            for c in range(1, s):
                for d in range(1, s):
                    links = [{(0, j) for j in range(i+1, min(s, i+c+1))}
                             | {(r, j) for r in range(1, m+1)
                                for j in range(min(i+d, s))} for i in range(s)]
                    periodic(s, links, k, "stair")
        for rep in range(150):
            s, m = rng.randrange(3, 9), rng.randrange(1, 6)
            links = [{(0, i+1)} if i+1 < s else {(1, 0)} for i in range(s)]
            for i, row in enumerate(links):
                for r in range(m+1):
                    for j in range(s):
                        if (r or j > i) and rng.randrange(10) < (7 if not r or
                                j <= (i+r) % s or i == s-1 else 1):
                            row.add((r, j))
            periodic(s, links, k, "funnel")
        for rep in range(12):
            n = 2*k+1 + rep % 3
            a = [{(i+1) % n} for i in range(n)]
            for i in range(n):
                if rng.randrange(5):
                    a[i].add((i+2) % n)
            for _ in range(2*n):
                i, j = rng.randrange(n), rng.randrange(n)
                if i != j and i not in balls(a, k-1)[j]:
                    a[i].add(j)
            direct(a, k, "irregular")
        for rep in range(3):
            sizes = [1+(i+rep) % 3 for i in range(k+1)]
            t = [i for i, size in enumerate(sizes) for _ in range(size)]
            a = [{j for j, z in enumerate(t) if z == (u+1) % (k+1)
                  and (not rep or rng.randrange(7))} for u in t]
            direct(a, k, "saw")
        for strong in (0, 1):
            n = k+1
            arcs = [(i, (i+1) % n) for i in range(n)]
            arcs += [(n, 2), (n, n+1), (n+1, 2), (n+1, 3 % n)]
            if strong:
                trail = [1] + list(range(n+2, n+2+k)) + [n]
                arcs += list(zip(trail, trail[1:]))
            direct(graph(n+2+strong*k, arcs), k, "D84")
    for n in range(5, 13):
        for _ in range(24):
            a = [set() for _ in range(n)]
            for j in range(n):
                for i in range(j):
                    if rng.randrange(9) < 7:
                        u, v = (i, j) if rng.randrange(2) else (j, i)
                        a[u].add(v)
            direct(a, 2, "dense")
            for i in range(n-1):
                a[i].discard(n-1)
            a[-1] = set(range(n//2))
            for i in range(n//2, n-1):
                a[i].add(n-1)
            direct(a, 2, "cone")
    for q, w in [(7, [79,100,60,69,81,87,86,87,90,93,94,94,95,96,96,96,95,
                       94,93,92,90,88,86,83,79,75,71,66,60,53,46,38,30,13]),
                 (8, [75,100,54,63,72,81,82,79,83,85,87,87,87,88,88,87,
                       86,85,83,81,79,76,73,69,65,60,54,47,41,34,27,13])]:
        n = len(w)
        for close in (0, 1, 2):
            a = graph(n, ((i, i+1) for i in range(n-1)))
            if close:
                a[-1].add(0)
            if close == 2:
                for i in range(0, n, 3):
                    a[i].add((i+2) % n)
            direct(a, q, "D87")
            for k, c in ((q, 0), (0, 1), (0, 2), (0, 3)):
                m = matrix(dense(a), dense(balls(a, k or 2)), k, c)
                assert min(dot(row, w) for row in m) <= 0


def d83():
    """Astra U1 section 2, g=4. The u2 -> c00 arc breaks translation."""
    g, r = 4, 29
    roots = set(range(r))
    groups = [roots]
    def new(size):
        start = sum(map(len, groups))
        groups.append(set(range(start, start+size)))
        return list(range(start, start+size))

    c = [new(r) for _ in range(7)]
    t = new(r*(r-1))
    e, z = new(r), new(r)
    u = [new(1)[0] for _ in range(4)]
    a = [set() for _ in range(u[-1]+1)]
    for i in range(r):
        for p in range(7):
            block = {(i+p*g+j+1) % r for j in range(g)}
            a[i].add(c[p][i])
            a[c[p][i]] = ((roots - block - {i}) | {e[j] for j in block}
                          | {c[(p+1) % 7][i], c[(p+2) % 7][i]})
            if p == 0:
                a[c[p][i]].add(z[i])
            for j in block:
                v = t[i*(r-1)+(j-i) % r-1]
                a[i].add(v)
                a[v] = (roots - {i, j}) | {c[p][i]}
        a[e[i]].add(u[0])
        a[z[i]] = (roots-{i}) | {c[1][i], c[2][i], c[0][(i+1) % r]}
    for i, v in enumerate(u):
        a[v].add(u[(i+1) % 4])
    a[u[2]].add(c[0][0])
    assert len(a) == 1106 and sum(map(len, groups)) == len(a)
    h2, h3 = balls(a, 2), balls(a, 3)
    assert girth_class(a, h2) == 3
    b, rev = transpose(a), transpose(h2)
    assert min(5*len(x)-len(y)-len(z1)-len(z2)
               for x, y, z1, z2 in zip(a, b, h2, rev)) < 0
    for k, c2 in ((2, 0), (3, 0), (0, 1), (0, 2), (0, 3)):
        # Keep every column. Rows sum scores over proposed dual classes.
        mat = [[k*len(pred & group)-len(h & group) if k else
                (2+c2)*len(pred & group)+(2-c2)*len(out & group)
                - len(h & group)-len(back & group)
                for pred, out, h, back in zip(b, a, h3 if k == 3 else h2, rev)]
               for group in groups]
        y = ([51, 2] if c2 == 1 else [1, 0]) + [0]*(len(groups)-2)
        assert max(dot(col, y) for col in zip(*mat)) <= 0
    print("D83: 5 integer duals checked on all 1106 columns")


def d84_large():
    """Both exact graphs of Astra U2 section 3 at the two separation thresholds."""
    total = 0
    for q in (46, 126):
        h, s, t = (q+1)//2, q+1, q+2
        cycle = set(range(q+1))
        arcs = [(i, (i+1) % (q+1)) for i in cycle]
        arcs += [(s, 2), (s, t), (t, 2), (t, 3)]
        for strong in (False, True):
            n = q+3
            if strong:
                path = [0] + list(range(n, n+2*q)) + [s]
                n += 2*q
                arcs.extend(zip(path, path[1:]))
                for j in range(1, 2*q+1):
                    u = j if j <= h else 2
                    arcs.extend([(path[j], u), (path[j], u+1)])
                    if j <= h and j % 2 == 0:
                        arcs.extend([(path[j-1], n), (n, j), (n, j+1)])
                        n += 1
            a = graph(n, arcs)
            b = transpose(a)
            if strong:
                for adj in (a, b):
                    seen, todo = {0}, [0]
                    while todo:
                        for j in adj[todo.pop()] - seen:
                            seen.add(j)
                            todo.append(j)
                    assert len(seen) == n
            h2 = balls(a, 2)
            rev2 = transpose(h2)
            for i in range(n):
                r, u = len(b[i] & cycle), len(a[i] & cycle)
                assert r <= 1 and u >= r
                cost = len(h2[i] & cycle) + len(rev2[i] & cycle)
                assert all((2+c)*r+(2-c)*u <= cost for c in (1, 2, 3))
                if i == t:
                    assert 5*r-u < cost
                # Forward distance shells give the column of -H_k^t on the core.
                frontier, seen = {i}, set()
                for k in range(1, q+1):
                    frontier = set().union(*(a[j] for j in frontier)) - seen
                    assert i not in frontier
                    seen.update(frontier)
                    assert len(seen & cycle) >= k*r
            total += q-1 + 3
    assert total == 352
    print("D84: 352 duals on both original graphs at q=46,126")


def cut_bases():
    # k0 and the two successive (minimum S contribution, T) base cases.
    table = {4: (3, (8, 4), (11, 8)), 5: (6, (17, 13), (21, 17)),
             6: (10, (34, 28), (38, 33)), 7: (14, (52, 46), (57, 51)),
             8: (20, (84, 77), (89, 82)), 9: (27, (125, 118), (130, 123)),
             10: (42, (214, 207), (220, 212)), 11: (67, (373, 364), (379, 370)),
             12: (116, (701, 691), (707, 697)), 13: (266, (1734, 1724), (1741, 1730))}
    for d, (start, lo, hi) in table.items():
        h = d-3
        if d <= 5:
            a, b, den = 5*d*d-10*d+6, 4*d-6, d*d
            assert 3*(2*d-3) <= d*d and 2*d*(d-3) <= d*d
        else:
            assert start >= 2*d-2
            a, b, den = 19*d+7, 18, d+25
            for i, j in product(range(d+1), repeat=2):
                if i*j and i+j > 3:
                    continue
                assert (i*min(i-1, 9) + j*min(j-1, 9) >= 9*(i+j)-25)
        assert 2*a >= d*den and b*d > den
        for k, expected in ((start, lo), (start+1, hi)):
            def iterate(p, j):
                thresholds = [p - (b*(d*(j+t)-p)-a*(k+1))//den for t in range(d)]
                s = (1-d*j if p else -d*(h-1))
                assert s < min(thresholds) and len(set(thresholds)) == d
                for _ in range(k-2+2*p):
                    s += sum(s < t for t in thresholds)
                return s
            left = [iterate(1, j)+j-1 for j in range(1, h+1)]
            right = iterate(0, h)
            assert (min(left), right) == expected and min(left)+right >= k*d
            if d <= 5:
                assert left == {3: [8], 4: [11], 6: [20, 17], 7: [23, 21]}[k]
    print("Cut growth: 20 exact base cases and all threshold inequalities")


def test_cuts():
    # Two regular powers with one head swap. The cross links force connectivity 1.
    for d in range(4, 14):
        for k in (3, 6, 12):
            m = d*k+1
            a = [{b*m+(i+j) % m for j in range(1, d+1)}
                 for b in range(2) for i in range(m)]
            for b in (0, 1):
                a[b*m].remove(b*m+1)
                a[b*m].add((1-b)*m+1)
            assert all(len(row) == d for row in a+transpose(a))
            assert max(map(len, balls(transpose(a), k))) >= k*d
    print("Regular head swaps: 30 cases")


def test_shells():
    rng = Random(411)
    for k in range(2, 13):
        for _ in range(12):
            n = 5*k+1
            a = [{(i+j) % n for j in range(1, rng.randrange(2, 7))}
                 for i in range(n)]
            w = [rng.randrange(1, 61) for _ in a]
            def mass(row):
                return sum(w[j] for j in row)
            d = min(map(mass, a))
            for adj in (a, transpose(a)):
                for i in range(n):
                    seen, layer = {i}, {i}
                    for _ in range(k):
                        layer = set().union(*(adj[x] for x in layer)) - seen
                        assert mass(layer) >= d
                        seen |= layer
            # Independently generated bipartite examples with even-length returns.
            n = 2*(3*k+1)
            a = [{(i+1) % n} | {(i+j) % n for j in (3, 5) if rng.randrange(2)}
                 for i in range(n)]
            w = [rng.randrange(1, 10) for _ in a]
            for adj in (a, transpose(a)):
                assert min(map(mass, balls(adj, k))) >= k*min(map(mass, adj))
    print("Weighted intervals and bipartite balls: 132 each")


def check_svb():
    # Every labeled orientation (arcs may be absent) on five vertices.
    n = 5
    pairs = [(i, j) for i in range(n) for j in range(i)]
    zero = 0
    for code in product(range(3), repeat=len(pairs)):
        a = graph(n, ((i, j) if t == 1 else (j, i)
                      for (i, j), t in zip(pairs, code) if t))
        h = balls(a, 2)
        scores = [5*len(x)-len(y)-len(s)-len(t)
                  for x, y, s, t in zip(a, transpose(a), h, transpose(h))]
        if min(scores) >= 0:
            assert max(scores) == 0
            zero += 1
    print("SVB: all 59049 labeled oriented graphs on 5 vertices,", zero, "zero vectors")


def controls():
    # PB beyond its freeness hypothesis and the wrong exact-length convention.
    cycle = [{1}, {2}, {0}]
    assert girth_class(cycle, balls(cycle, 2)) == 2
    for k in range(3, 13):
        assert [k*len(x)-2 for x in cycle] == [k-2]*3
    # Check the sign of the bridge on one arc.
    a = [{1}, set()]
    assert matrix(dense(a), dense(a), c=1)[0][1] == 2 < 3
    for n in (3, 4, 5, 7):
        a = [{(i+1) % n} for i in range(n)]
        two_only = [{(i+2) % n} for i in range(n)]
        assert list(map(sum, matrix(dense(a), dense(two_only), c=3))) == [2]*n
        assert list(map(sum, matrix(dense(a), dense(balls(a, 2)), c=3))) == [0]*n
    print("Wrong-domain, bridge and exact-length controls passed")


def parity_controls():
    # Two cycles with one common return segment. Only the short branch
    # participates in cycles through 2k. Put a shortcut on the long one.
    for k in range(2, 13):
        for odd in (False, True):
            m = k+1 + ((k+1) % 2 != odd)
            n = 2*k + 3
            trail = [0] + list(range(m, n)) + [1]
            arcs = [(i, (i+1) % m) for i in range(m)]
            arcs += list(zip(trail, trail[1:])) + [(0, m+1)]
            a = graph(n, arcs)
            assert m+1 in a[0] & a[m]
            for adj in (a, transpose(a)):
                h = adj
                for t in range(1, 2*k+1):
                    assert any(i in row for i, row in enumerate(h)) == (t == m)
                    h = [set().union(*(adj[j] for j in row)) for row in h]
                dual(matrix(dense(adj), dense(balls(adj, k)), k=k))
    print("Parity exclusions: 44 PB duals on graphs with mixed path parities")


def equality_examples():
    # Independent blow-ups of powers. The sink orbit advances by r.
    # L coprime to r tests overlapping lifted layers, including m>1.
    for r in range(1, 6):
        for sizes in ([1]*r, list(range(1, r+1))):
            d = sum(sizes)
            length = max(3, d*r + (1 if d == r else r))
            cls = [i for i in range(length) for _ in range(sizes[i % r])]
            a = [{j for j, v in enumerate(cls) if 1 <= (v-u) % length <= r}
                 for u in cls]
            rev = transpose(a)
            assert all(len(row) == d for row in a+rev)
            h = balls(a, 2)
            assert all(len(row) == 2*d for row in h+transpose(h))
            if d == 1:
                continue
            w = [60//sizes[t % r] for t in cls]
            for adj in (a, rev):
                for k in (1, 2, d):
                    assert all(sum(w[j] for j in row) == 60*r*k for row in balls(adj, k))
            x, layers = 0, []
            while not layers or x != 0:
                layers.append(a[x])
                x = next(i for i, v in enumerate(cls) if v == (cls[x]+r) % length)
            occ = [sum(i in layer for layer in layers) for i in range(len(a))]
            assert set(occ) == {r//gcd(length, r)}
    print("Layer examples: uniform scores, overlapping occurrences and clone weights")


def bisection_checks():
    # Scale a and b by two. Check all breakpoints in [-1,1] of the
    # strengthened signed norm inequality. Both sides are piecewise affine.
    def verify(a, w):
        m = matrix(dense(a), dense(balls(a, 2)))
        x = [2*w[i]*(sum(w[j] for j in o)-sum(w[j] for j in inc))
             for i, (o, inc) in enumerate(zip(a, transpose(a)))]
        b = [w[i]*dot(row, w) for i, row in enumerate(m)]
        neg = sum(w[i]*w[j]*max(-u, 0) for i, row in enumerate(m)
                  for j, u in enumerate(row))
        candidates = {Fraction(t) for t in (-1, 0, 1)}
        candidates.update(Fraction(-p, q) for p, q in zip(x, b) if q and abs(p) <= abs(q))
        for t in candidates:
            assert sum(abs(p+t*q) for p, q in zip(x, b)) >= sum(b)+(1-abs(t))*neg

    pairs = [(i, j) for i in range(5) for j in range(i)]
    for code in product(range(2), repeat=len(pairs)):
        verify(graph(5, ((i, j) if t else (j, i) for (i, j), t in zip(pairs, code))),
               [1, 2, 5, 9, 19])
    a = graph(6, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
              + [(i, 5) for i in range(5)])
    for w in product((1, 3), repeat=6):
        verify(a, w)
    print("Signed cut bounds: 1024 tournaments and 64 weighted cases with gaps")


def main():
    family_sweep()
    assert classes == {2: 745, 3: 382, 4: 3476}
    assert sum(radii.values()) == 4603 and counts["zero row vector"] == 52
    print("Exact duals on 4 games per case:", dict(counts))
    print("Girth 3 / 4 / >=5:", dict(classes), "PB by radius:", dict(radii))
    d83()
    d84_large()
    controls()
    cut_bases()
    test_cuts()
    test_shells()
    check_svb()
    parity_controls()
    equality_examples()
    bisection_checks()
    print("PASS")


if __name__ == "__main__":
    main()
