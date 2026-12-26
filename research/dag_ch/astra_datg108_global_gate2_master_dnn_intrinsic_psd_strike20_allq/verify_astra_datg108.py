"""DATG 108. Rational Gram replay. No inputs, solver or numerical tolerance."""
from fractions import Fraction as F
from math import gcd, lcm

assert __debug__, "run with assertions"
stats = {}


def count(key, n=1):
    stats[key] = stats.get(key, 0) + n


def profile(q):
    s = (q+1)//2
    p = [F(0)]*(s+1)
    for j in range(s, 0, -1):
        p[j-1] = (1+(2*j <= q)-p[j])/q
    b = (1-p[0])/(q+1)
    assert sum(p)+b == 1 and min(p) >= 0 and p[0]+b+q*b == 1
    assert b <= p[1] and q*b < 1
    return p, b


def add(d, i, x):
    if x:
        d[i] = d.get(i, 0)+x


def gram(n, factors):
    # Each factor consists of a nonnegative weight and a sparse column.
    factors = list(factors)
    scale = lcm(*(wt.denominator for wt, _ in factors))
    k = [[0]*n for _ in range(n)]
    for wt, col in factors:
        assert wt >= 0
        wt = wt.numerator*(scale//wt.denominator)
        for i, x in col.items():
            for j, y in col.items():
                k[i][j] += (x*y)*wt
        count("Gram columns")
    return [[F(x, scale) if x else 0 for x in row] for row in k]


class Graph:
    def __init__(self, q, out):
        self.q, self.out, self.n = q, out, len(out)
        self.v = range(self.n)
        self.inc = [set() for _ in self.v]
        for i in self.v:
            assert out[i] and i not in out[i]
            for j in out[i]:
                self.inc[j].add(i)
        self.h = [[set() for _ in self.v]]
        for _ in range(q):
            prev = self.h[-1]
            layer = [out[i].union(*(prev[j] for j in out[i])) for i in self.v]
            assert all(i not in layer[i] for i in self.v)
            self.h.append(layer)
        self.s = (q+1)//2
        self.bare = self.mask(False)
        self.om = self.mask(True)

    def mask(self, twin):
        a, b = self.h[self.s], self.h[self.q//2]
        raw = []
        for i in self.v:
            raw.append([int(i == j or j in a[i] or i in b[j] or
                            (twin and bool((self.out[i] & self.out[j]) or
                                           (self.inc[i] & self.inc[j]))))
                        for j in self.v])
        return [[raw[i][j]+raw[j][i] for j in self.v] for i in self.v]

    def check(self, rows, factors, level=1, forward=False):
        k = gram(self.n, factors)
        d = 1
        for i, row in enumerate(rows):
            assert min(row.values()) >= 0 and sum(row.values()) == level
            if forward:
                assert set(row) <= self.h[self.s-1][i] | {i}
            for a in row.values():
                d = lcm(d, a.denominator)
            for a in k[i]:
                d = lcm(d, a.denominator)
        w = [[0]*self.n for _ in self.v]
        for i, row in enumerate(rows):
            for u, x in row.items():
                t = x.numerator*(d//x.denominator)
                w[i][u] += t
                for j in self.out[u]:
                    w[i][j] += self.q*t
        for i in self.v:
            for j in self.v:
                z = k[i][j]
                assert w[i][j]+w[j][i]+2*z.numerator*(d//z.denominator) <= (
                    d*self.om[i][j]), (self.q, i, j, z)
        count("primal matrices")
        count("ordered primal entries", self.n**2)

    def structural(self):
        for rel in (self.out, self.inc):
            todo, dist = [0], {0: 0}
            for i in todo:
                for j in rel[i]:
                    if j not in dist:
                        todo.append(j)
                        dist[j] = dist[i]+1
            assert len(todo) == self.n and len(set(map(len, rel))) > 1
        assert gcd(*(dist[i]+1-dist[j] for i in self.v for j in self.inc[i])) == 1
        assert any(len(self.out[i] & self.out[j]) != len(self.inc[i] & self.inc[j])
                   for i in self.v for j in self.v)
        # Close every pair under all vertices distinguishing it from its anchor.
        def bits(u):
            return sum(1 << i for i in u)
        o, a = map(lambda r: list(map(bits, r)), (self.out, self.inc))
        full = (1 << self.n)-1
        for i in self.v:
            split = [(o[i] ^ o[j]) | (a[i] ^ a[j]) for j in self.v]
            below = (1 << i)-1
            for j in range(i):
                todo = 1 << j
                seen = todo | (1 << i)
                while todo and seen != full:
                    k = todo & -todo
                    new = split[k.bit_length()-1] & ~seen
                    seen |= new
                    # If closure contains a second vertex below i, that pair
                    # already generated the entire graph at an earlier anchor.
                    if new & below:
                        seen = full
                        break
                    todo = (todo ^ k) | new
                assert seen == full, (i, j)
        count("strong prime controls")


def paths(g, core, marks):
    # marks[y] = (inserted group, safe representative).
    q, s = g.q, g.s
    p, b = profile(q)
    origin = {x: y for y, (w, _) in marks.items() for x in w}
    raw, advanced, vec = [], [], [{} for _ in g.v]
    for i in g.v:
        u = origin.get(i, i)
        pivot = marks[u][1] if u in marks else u
        row = {pivot: p[0]}
        walk, used = [u], set(core[u])
        for j in range(1, s):
            v = min(core[walk[-1]])
            assert not used & core[v]
            used |= core[v]
            walk.append(v)
            add(row, v, p[j])
        raw.append(row)
        r = row.copy()
        add(vec[i], i, -1)
        if len(core[u]) == 1 or not b:
            add(r, pivot, b)
            if b:
                add(vec[next(iter(core[u]))], i, 1)
        else:
            alt = next(v for v in sorted(core[u]-{walk[1]})
                       if not core[v] & used)
            add(r, alt, b)
        advanced.append(r)
    g.check(raw, [], 1-b, True)
    g.check(advanced, [(q*b/2, v) for v in vec], forward=True)
    if marks:
        # Explicit lift through the inverse of I-F. Rows of the inverse
        # are indicators of the deterministic chains up to the first branch.
        chains = []
        for i in g.v:
            chain = {i}
            while len(core[origin.get(i, i)]) == 1:
                i = next(iter(core[origin.get(i, i)]))
                assert i not in chain
                chain.add(i)
            chains.append(chain)
        boost(g, advanced, chains, vec, q*b/2)
    return raw


def boost(g, rows, chains, vec, weight):
    d = lcm(*(a.denominator for row in rows for a in row.values()))
    hit = [[0]*g.n for i in g.v]
    for i, row in enumerate(rows):
        for u, a in row.items():
            x = a.numerator*(d//a.denominator)
            hit[i][u] += x
            for j in g.out[u]:
                hit[i][j] += g.q*x
    # Verify the inverse and the exact middle matrix by its diagonal
    # and edge-square coefficients. vec is F-I, with the opposite sign.
    assert all(sum(v.get(u, 0) for u in chains[i]) == -(i == j)
               for i in g.v for j, v in enumerate(vec))
    left = [[sum(hit[u][j] for u in c) for j in g.v] for c in chains]
    m = [[sum(row[j] for j in c) for c in chains] for row in left]
    eps = weight/(2*g.n**3*g.q)
    assert eps > 0
    for i in g.v:
        off = sum(m[i][j]+m[j][i] for j in g.v if i != j)
        assert min(m[i]) >= 0 and 2*d*weight > eps*(off+2*m[i][i])
    count("positive boosts")


def pure_parent(g):
    p, b = profile(g.q)
    a = b*g.q/(g.q-1)
    rows = []
    for i in g.v:
        row = {i: p[0]-a/g.q}
        add(row, min(g.inc[i]), a)
        u = i
        for j in range(1, g.s):
            u = min(g.out[u])
            add(row, u, p[j])
        rows.append(row)
    g.check(rows, [])


def pooled(g, raw, cover, pack):
    # One unit atom per displayed group and per selected row.
    _, b = profile(g.q)
    assert len(cover) == len(pack)
    assert sorted(i for part in cover for i in part) == list(g.v)
    assert len(set(pack)) == len(pack)
    assert len(set().union(*(g.out[k] for k in pack))) == sum(
        len(g.out[k]) for k in pack)
    wt = b/(2*len(pack))
    rows = [r.copy() for r in raw]
    for row in rows:
        for k in pack:
            add(row, k, 2*wt)

    def columns():
        for group in cover:
            for k in pack:
                for a, endpoints in ((1, {k}), (g.q, g.out[k])):
                    col = dict.fromkeys(group, 1)
                    for i in endpoints:
                        add(col, i, -1)
                    yield wt*a, col

    g.check(rows, columns())


def petals(q, n, ring):
    g = q+1
    out = [{i+1} for i in range(n*g)]
    for i in range(n):
        out[i*g+q] = {i*g}
        if ring or i+1 < n:
            out[i*g+q].add(((i+1) % n)*g)
    d = Graph(q, out)
    paths(d, out, {})
    pure_parent(d)
    if n == 4 and ring:
        assert d.om[q][2*g+q] == 0
    count("petal graphs")


def strike(q, ell, h, extra=False):
    # Indices 0..ell-1 are ordinary cycle arcs. U[0] is the last.
    s, t = (q+1)//2, 2*q
    ends = [(i, (i+1) % ell) for i in range(ell)]
    u = [ell-1]+list(range(ell, ell+h-1))
    ends += [(ell-1, 0)]*(h-1)
    v = list(range(len(ends), len(ends)+h))
    ends += [(0, t)]*h+[(ell-j, t) for j in range(1, s+1)]
    first = [[i for i, (a, _) in enumerate(ends) if a == j] for j in range(ell)]
    last = [[i for i, (_, b) in enumerate(ends) if b == j] for j in range(ell)]
    core = [set(first[b]) for _, b in ends]
    for i in range(1, h):
        core[u[i]].remove(v[i])
    out = [x.copy() for x in core]
    o = len(core)
    out[0].add(o)
    out.append({1})
    if extra:
        out[0].add(o+1)
        out.append({1, o, t})
    w = set(range(o, len(out)))
    d = Graph(q, out)
    d.structural()
    assert len(set().union(*(d.out[i] for i in v))) < len(v)
    assert 1+q*max(map(len, d.inc)) > d.n
    raw = paths(d, core, {0: (w, o)})
    if not extra:
        cover = [set(a) for a in last]
        cover[1].add(o)
        pack = [min(a) for a in last]
        pack[1] = o
        pooled(d, raw, cover, pack)
        x = [F(1)]*d.n
        for i in d.v:
            if i == o or o in d.h[s][i]:
                x[i] = F(0)
        for j in range(1, s+1):
            x[j] = (1-F(-1, q)**j)/(q+1)
        assert min(x[i]+q*sum(x[j] for j in out[i]) for i in d.v) == 1
        assert sum(x[j]*d.om[o][j] for j in d.v) == 1-profile(q)[1]
        assert any(o not in out[j] | {j} for j in d.v)
        z = [F(0)]*d.n
        for i in range(ell):
            z[i] = F(1, q+1)
        z[1] = z[t] = z[v[0]] = F(1, q)
        assert min(z[i]+q*sum(z[j] for j in out[i]) for i in d.v) >= 1
        assert sum((d.om[i][j]-d.bare[i][j])*z[i]*z[j] for i in d.v if z[i]
                   for j in d.v if z[j]) == 4*z[v[0]]*(z[t-1]+z[0])
        count("exact pure stars")
    count("decorated graphs")


def residual(q):
    p, b = profile(q)
    s, ell = (q+1)//2, 20*q**3
    assert p[1] >= F(1, q)
    assert (1-F(2, q))*(ell+5)+6 < (ell-3*s-4)*(q+1)*b
    count("residual bounds")


def plane(k, q, tail):
    # Full expansion for small controls, slope k means vertical.
    pts = k*k
    m = k*(k+1)
    s = (q+1)//2
    lines = [{x*k+(a*x+b) % k for x in range(k)} if a < k else
             {b*k+y for y in range(k)} for a in range(k+1) for b in range(k)]
    inc = [set(i for i in range(m) if j in lines[i]) for j in range(pts)]
    assert all(len(v) == k+1 for v in inc)
    out = [set(m+j for j in a) for a in lines]
    out += [{m+pts} for j in range(pts)]
    out += [{m+pts+j+1} for j in range(s-1)]
    a, r = list(range(m)), [m+j for j in range(pts)]
    z = list(range(m+pts, m+pts+s-1))
    last = r[0]
    for j in range(tail):
        i = len(out)
        if j % 2:
            out.append({z[0]})
            out[last].add(i)
            r.append(i)
        else:
            out.append({last})
            a.append(i)
        last = i
    layer = a
    for _ in range(q+1-s):
        first = len(out)
        out.extend({x} for x in layer)
        layer = list(range(first, len(out)))
    out[z[-1]] = set(layer)
    g = Graph(q, out)
    # Compute diameter inside the distinguished junction.
    diameter = 0
    for i in a+r:
        seen, todo = {i}, [i]
        dist = {i: 0}
        for j in todo:
            for h in (out[j] if j in a else g.inc[j]) - seen:
                todo.append(h)
                seen.add(h)
                dist[h] = dist[j]+1
        assert len(seen) == len(a+r)
        diameter = max(diameter, max(dist.values()))
    assert diameter == max(4, 3+tail)
    t, c, val, rhs, lhs = symbolic(q, k, False)
    factors = []
    for j in range(pts):
        col = dict.fromkeys(inc[j], t)
        col[m+j] = 1
        col.update(zip(z, c[2:]))
        factors.append((1, col))
    for a1 in range(k+1):
        for a2 in range(a1):
            col = {a1*k+j: t for j in range(k)}
            col.update({a2*k+j: -t for j in range(k)})
            factors.append((1, col))
    y = gram(g.n, factors)
    fwd = 0
    total = 0
    for i, row in enumerate(y):
        assert min(row) >= 0
        for j, x in enumerate(row):
            if i < m and j < m:
                assert x == k*t*t*((i == j)+(i//k == j//k))
        scores = [row[j]+q*sum(row[h] for h in out[j]) for j in g.v]
        assert min(scores) == 0
        best = min(scores[j] for j in g.h[s-1][i] | {i})
        assert best == (val if i < m else c[s] if i < m+pts else 0)
        fwd += best
        total += sum(row[j]*g.om[i][j] for j in g.v)
    assert (fwd, total) == (rhs, 2*lhs)
    pure_parent(g)
    count("expanded incidence controls")
    count("expanded Y entries", g.n**2)


def symbolic(q, k, strict=True):
    # Exhaustive pair types of the affine plane, including parallel lines.
    # The two sweeps over slopes in plane() are compressed by the number
    # of occurrences of a slope and of any ordered pair of distinct slopes.
    assert k >= 2
    d = 2
    while d*d <= k:
        assert k % d
        d += 1
    s, n, m, t = (q+1)//2, k*k, k*(k+1), F(1, 16)
    x = 2*k*t*t
    c = [0, F(1), 1+(2*t-F(1, k))/q]
    for _ in range(3, s+1):
        c.append(1+(2*t-c[-1])/q)
    assert min(c[1:]) > 0
    # Each line has 1 equal, k-1 parallel and k^2 transverse partners.
    cases = [(1, k, k, x), (k-1, 0, k, k*t*t), (n, 1, -1, 0)]
    assert sum(num for num, _, _, _ in cases) == m
    for num, overlap, contrast, y in cases:
        assert num > 0 and t*t*(overlap+contrast) == y >= 0
    assert k+(n-k) == n and k*m == (k+1)*n
    # The remaining Gram entries are dot products with indicators or ones.
    assert all(a*b*n >= 0 for a in c[2:] for b in c[2:])
    assert all(min(t, 0, 1, a, a*k*t) >= 0 for a in c[2:])
    val = x+q*k*t
    line_scores = [val, t+q*k*t*c[2]]
    line_scores.extend(k*t*(c[j]+q*c[j+1]) for j in range(2, s))
    assert min(line_scores) == max(line_scores) == val
    assert min([1+q*c[2], c[s]]+
               [c[j]+q*c[j+1] for j in range(2, s)]) == c[s]
    # Every later root sees a zero-score pipe vertex. It is also available
    # to every unrestricted row, and zero rows have all scores zero.
    line_cost = x+k*t*sum((1+(2*j <= q))*c[j] for j in range(1, s+1))
    rhs, lhs = m*val+n*c[s], m*line_cost+n*sum(c)**2
    # Second calculation by a partition of ALL ordered pairs at diameter 4.
    # Each term records multiplicity, dot product of the rational factors,
    # and doubled visibility. Zero-vector pairs need no visibility test.
    active = m+n+s-1
    order = active+m*(q+1-s)
    types = [(order**2-active**2, 0, 0),
             (m, x, 2), (m*(k-1), k*t*t, 0), (m*n, 0, 2),
             (2*m*k, t, 2), (2*m*(n-k), 0, 0),
             (n, 1, 2), (n*(n-1), 0, 2)]
    for j in range(2, s+1):
        types.extend([(2*m, k*t*c[j], 1+(2*j <= q)), (2*n, c[j], 2)])
        for i in range(2, s+1):
            types.append((1, n*c[i]*c[j], 2))
    assert sum(num for num, _, _ in types) == order**2
    assert all(min(num, dot, price) >= 0 for num, dot, price in types)
    assert sum(num*dot*price for num, dot, price in types) == 2*lhs
    if strict:
        assert k > 40*q**3 and rhs > lhs
        assert val-line_cost >= F(k, 40*q)
        assert all(1-F(1, q) <= a < 2 for a in c[2:])
        count("strict symbolic separators")
    return t, c, val, rhs, lhs


def sharp_scan(q, k):
    # A tight interval with a tightly constrained extra vertex.
    n = q*k+1
    out = [{(i+j) % n for j in range(1, k+1)} for i in range(n)]
    out.append(set(range(k+1)))
    for i in (n-1, n-2):
        out[i].add(n)
    d = Graph(q, out)
    d.structural()
    assert min(map(len, out)) >= 2 and min(map(len, d.inc)) >= 2
    assert min(d.om[n]) < 2
    best = None
    for a in range(n):
        for width in (1, k, n//2):
            z = [1 if (i-a) % n < width else -1 for i in range(n)]
            for u, v in ((0, 0), (1, 1), (1, -1), (2, 1), (2, -1)):
                for t in (0, 1, 3):
                    # Explicit two-coordinate Gram on every ordered pair.
                    vec = [(4, t*x) for x in z]+[(u, v)]
                    y = [[b*c+e*f for c, f in vec] for b, e in vec]
                    assert min(map(min, y)) >= 0
                    den = sum(min(row[j]+q*sum(row[h] for h in out[j])
                                  for j in d.v) for row in y)
                    slack = sum(row[j]*d.om[i][j] for i, row in enumerate(y)
                                for j in d.v)-2*den
                    assert slack >= 0, (q, k, a, width, u, v, t)
                    best = slack if best is None else min(best, slack)
                    count("unrestricted Gram probes")
    assert best == 0


def reverse(q, skip):
    # Seven labels per vertex of two cycles meeting just at vertex zero.
    size = 2*q+5
    base = [set() for _ in range(2*size)]
    for cycle in ([0]+list(range(1, size)), [0]+list(range(size, 2*size))):
        for i, j in zip(cycle, cycle[1:]+[0]):
            base[i].add(j)
    out = [{7*j+(x+t) % 7 for j in dest for t in (0, 1, 3)}
           for dest in base for x in range(7)]
    if skip:
        out[7].add(21)
    g = Graph(q, out)
    g.structural()
    assert len(set.union(*(g.inc[i] for i in list(range(7, 14))+
                           list(range(7*size, 7*size+7))))) == 7
    assert 1+q*max(map(len, g.inc)) <= g.n
    p, b = profile(q)
    a = b*q/(q-1)
    pure, rows = [], []
    load = [F(0)]*g.n
    for i in g.v:
        row = {i: p[0]}
        for j in range(1, g.s):
            ball = g.h[j][i]
            u = min(x for x in ball if not out[x] & ball)
            assert u not in g.h[j-1][i]
            add(row, u, p[j])
        parent = min(v for v in g.inc[i] if v != 7)
        z = row.copy()
        add(z, i, -a/q)
        add(z, parent, a)
        pure.append(z)
        opts = [v for v in range(parent//7*7, parent//7*7+7)
                if v != 7 and i not in out[v]]
        assert len(opts) >= 3
        for v in opts:
            for j in out[v]:
                assert g.om[i][j]-g.bare[i][j] == 2
            load[v] += F(1, len(opts))
            add(row, v, b/len(opts))
        rows.append(row)
    assert max(load) <= 5
    g.check(pure, [])
    # Residual (1-2/q)I-b Sym(T), expressed as a weighted Laplacian and diagonal.
    fac = []
    for i in g.v:
        parent = min(v for v in g.inc[i] if v != 7)
        opts = [v for v in range(parent//7*7, parent//7*7+7)
                if v != 7 and i not in out[v]]
        for v in opts:
            fac.append((b/(2*len(opts)), {i: 1, v: -1}))
        fac.append((1-F(2, q)-b*(1+load[i])/2, {i: 1}))
    g.check(rows, fac)
    count("reverse comparisons")



def fractional(q):
    # Full three-label joins minus equality, and a source sharing one exit set.
    n = 3*(q+2)
    out = [{(i//3*3+3+j) % n for j in range(3) if j != i % 3}
           for i in range(n)]
    out.append(out[0].copy())
    g = Graph(q, out)
    p, b = profile(q)
    assert not g.inc[n]
    assert all(len(a) == 2 for a in out)
    assert all(len(g.inc[j]-{n}) == 2 for j in range(n))
    rows = []
    for i in g.v:
        row = dict.fromkeys(range(n), b/n)
        for a in p[:-1]:
            add(row, i, a)
            i = min(out[i])
        rows.append(row)

    def factors():
        # mu_j = lambda_j = 1/2 on the old vertices, tau = n/2.
        for j in range(n):
            for u in range(n):
                for wt, dest in ((1, {u}), (q, out[u])):
                    v = dict.fromkeys(g.inc[j], 1)
                    for i in dest:
                        add(v, i, -1)
                    yield b*wt/(4*n), v

    g.check(rows, factors())
    count("fractional source controls")


def pentagon():
    a = [[F(5 if i == j else 3 if (i-j) % 5 in (1, 4) else 0)
          for j in range(5)] for i in range(5)]
    rest = [row.copy() for row in a]
    factors = []
    det = 1
    for i, expected in enumerate((5, 16, 35, 31, 11)):
        pivot = rest[i][i]
        det *= pivot
        assert pivot > 0 and det == expected
        v = {j: rest[j][i]/pivot for j in range(i, 5)}
        factors.append((pivot, v))
        for j, x in v.items():
            for k, y in v.items():
                rest[j][k] -= pivot*x*y
    assert gram(5, factors) == a
    count("pentagon LDL")



def transfer(q, m):
    # Disconnected starting graph, a source, then one private chain per old row.
    old = [{(i+1) % (q+1)} for i in range(q+1)]
    old += [{q+1+(i+1) % (q+2)} for i in range(q+2)]
    old.append({0, q+1})
    base = Graph(q, old)
    out = [a.copy() for a in old]
    owner = list(base.v)
    for i in base.v:
        u, v = i, i
        for t in range(1, q+1):
            v = min(old[v]) if t < q else (i+1) % base.n
            j = len(out)
            owner.append(v)
            out[u].add(j)
            out.append({v} | old[v])
            u = j
    extra = len(out)+1
    first = len(out)
    for _ in range(extra):
        out[0].add(len(out))
        out.append({1} | old[1])
        owner.append(1)
    core = Graph(q, out)
    for i in base.v:
        assert core.om[i][:base.n] == base.om[i]
        assert core.h[core.s-1][i] & set(base.v) == base.h[base.s-1][i]
        for j in core.v:
            if j >= base.n:
                assert {owner[j]} | old[owner[j]] <= out[j]
                if j in core.h[core.s-1][i]:
                    assert owner[j] in base.h[base.s-1][i] | {i}
    blocks = [{m*j+y for j in out[i] for y in range(m) if y != x or not x}
              | ({m*i} if x else set()) for i in core.v for x in range(m)]
    g = Graph(q, blocks)
    g.structural()
    assert min(map(len, g.inc)) >= m-1 and min(map(len, blocks)) >= m-1
    assert 1+q*len(g.inc[m]) > g.n
    scarce = [m*i+x for i in range(first, core.n) for x in range(1, m)]
    assert len(set.union(*(g.inc[i] for i in scarce))) < len(scarce)
    for u in g.v:
        i = u//m
        for v in g.v:
            j = v//m
            assert g.om[u][v] == core.om[i][j]
            bound = int(i == j)+q*(j in out[i])
            assert (m*i == v)+q*(v in blocks[m*i]) <= bound
            assert (u == m*j)+q*(m*j in blocks[u]) >= bound
            if v in g.h[g.s-1][u]:
                assert i == j or j in core.h[core.s-1][i]
        if q > 2:
            assert {m*j for j in core.h[core.s-1][i] | {i}} <= g.h[g.s-1][u] | {u}
    count("transfer entries", g.n**2)
    count("strongification controls")



def main():
    for q, m in ((2, 4), (3, 4), (5, 3)):
        transfer(q, m)
    pentagon()
    for q in (2, 3, 5, 8, 13):
        fractional(q)
    for q in range(2, 17):
        for n, ring in ((4, True), (7, True), (6, False)):
            petals(q, n, ring)
    for q in range(3, 10):
        ell = 6*q+10
        strike(q, ell, ell)
        strike(q, ell, ell, True)
    for q in (5, 6, 9):
        reverse(q, False)
        reverse(q, True)
    for q in range(5, 10):
        sharp_scan(q, 3)
    for q in range(3, 129):
        residual(q)
    for q, k in ((5, 2), (6, 3), (7, 5)):
        for tail in (0, 2, 5):
            plane(k, q, tail)
    for q in range(5, 33):
        _, _, _, rhs, lhs = symbolic(q, 2147483647)
        if q == 5:
            print("q=5 large forward gap", rhs-lhs)
    _, _, _, rhs, lhs = symbolic(5, 1009, False)
    assert rhs > lhs
    print("q=5 k=1009 forward gap", rhs-lhs)
    print(stats)
    print("PASS")


if __name__ == "__main__":
    main()
