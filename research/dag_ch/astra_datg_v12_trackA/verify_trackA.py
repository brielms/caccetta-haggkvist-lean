"""Finite regression checks for Track A. Python 3.10+, standard library only.

All comparisons use integers or Fraction. No numerical eigensolver or random draws.
Run without -O. The paper, not these finite experiments, proves the theorems.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, factorial, isqrt, prod


def indices(n):
    return product(range(n), repeat=2)


def subsets(seq):
    seq = tuple(seq)
    return (frozenset(t) for k in range(len(seq) + 1) for t in combinations(seq, k))


def mat(n, m, f):
    return [[F(f(i, j)) for j in range(m)] for i in range(n)]


def eye(n):
    return mat(n, n, lambda i, j: i == j)


def diag(v):
    return mat(len(v), len(v), lambda i, j: v[i] if i == j else 0)


def tr(a):
    return list(map(list, zip(*a)))


def dot(x, y):
    return sum((u * v for u, v in zip(x, y, strict=True)), F(0))


def mv(a, x):
    return [dot(row, x) for row in a]


def mul(a, b, *more):
    bt = tr(b)
    out = [[dot(row, col) for col in bt] for row in a]
    return mul(out, *more) if more else out


def lin(a, b, scale=1):
    return [[x + scale * y for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def times(c, a):
    return [[c * x for x in row] for row in a]


def diff(x, y):
    return [u - v for u, v in zip(x, y, strict=True)]


def rref(a):
    a = [list(map(F, row)) for row in a]
    piv = []
    for j in range(len(a[0])):
        k = len(piv)
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[p], a[k] = a[k], a[p]
        a[k] = [x / a[k][j] for x in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[k])]
        piv.append(j)
    return a, piv


def inv(a):
    n = len(a)
    b, p = rref([r + s for r, s in zip(a, eye(n))])
    assert p == list(range(n))
    return [r[n:] for r in b]


def null(a):
    b, piv = rref(a)
    ans = []
    for j in range(len(a[0])):
        if j not in piv:
            u = [F(i == j) for i in range(len(a[0]))]
            for i, col in enumerate(piv):
                u[col] = -b[i][j]
            assert not any(mv(a, u))
            ans.append(u)
    return ans


def inertia(a):
    """Positive and negative indices by symmetric rational elimination."""
    assert a == tr(a)
    pos = neg = 0
    while a:
        n = len(a)
        i = next((j for j in range(n) if a[j][j]), None)
        if i is None:
            cross = next(((j, k) for j, k in indices(n) if a[j][k]), None)
            if cross is None:
                break
            j, k = cross
            a = [row[:] for row in a]
            a[j] = [x + y for x, y in zip(a[j], a[k])]
            for row in a:
                row[j] += row[k]
            i = j
        x = a[i][i]
        pos += int(x > 0)
        neg += int(x < 0)
        keep = [j for j in range(n) if j != i]
        a = [[a[j][k] - a[j][i] * a[i][k] / x for k in keep] for j in keep]
    return pos, neg


def psd(a):
    assert inertia(a)[1] == 0


def gram(rows, weights):
    return mul(tr(rows), diag(weights), rows)


def covariance(features, weights):
    j = mv(tr(features), weights)
    return lin(gram(features, weights), mul([[v] for v in j], [j]), -1 / sum(weights))


def station(p):
    n = len(p)
    assert mv(p, [1] * n) == [1] * n and min(map(min, p)) >= 0
    pi, = null(lin(tr(p), eye(n), -1))
    pi = [x / sum(pi) for x in pi]
    assert min(pi) > 0
    return pi


def dual(p, pi):
    return mat(len(p), len(p), lambda i, j: pi[j] * p[j][i] / pi[i])


def arcs(p):
    return [(i, j) for i, j in indices(len(p)) if p[i][j]]


def enumerate_walks(p, k, t):
    pi, edges = station(p), arcs(p)
    level = [(i, i, F(1), [0] * len(edges), (i,)) for i in range(len(p))]
    for length in range(k + 1):
        more = []
        for i, j, prob, count, path in level:
            yield path, pi[i] * t**length * prob, count
            if length < k:
                for e, (a, b) in enumerate(edges):
                    if a == j:
                        cc = count[:]
                        cc[e] += 1
                        more.append((i, b, prob * p[j][b], cc, path + (b,)))
        level = more


def finite(p, k, t, check_pairs=False):
    walks = list(enumerate_walks(p, k, t))
    groups = defaultdict(list)
    for i, (path, _, _) in enumerate(walks):
        groups[path[0], path[-1]].append(i)
    m = len(arcs(p))
    c = times(0, eye(m))
    for ids in groups.values():
        if len(ids) < 2:
            continue
        x = [walks[i][2] for i in ids]
        w = [walks[i][1] for i in ids]
        block = covariance(x, w)
        if check_pairs:
            pairs = list(combinations(range(len(ids)), 2))
            assert block == gram([diff(x[i], x[j]) for i, j in pairs],
                                 [w[i] * w[j] / sum(w) for i, j in pairs])
        c = lin(c, block)
    return c, walks


def geometric(p, t):
    """Two marked occurrences in the resolvent, including the coincident term."""
    n, pi, e = len(p), station(p), arcs(p)
    d = [pi[i] * p[i][j] for i, j in e]
    r = inv(lin(eye(n), p, -t))
    eps = 1 - t

    def ordered(i, j):
        return t*t / eps * d[i] * r[e[i][1]][e[j][0]] * p[e[j][0]][e[j][1]]

    g = mat(len(e), len(e), lambda i, j: ordered(i, j) + ordered(j, i)
            + (d[i] * t / eps if i == j else 0))
    rows, weights = [], []
    for a, b in indices(n):
        rows.append([eps * t * r[a][i] * p[i][j] * r[j][b] for i, j in e])
        weights.append(pi[a] / (eps * r[a][b]))
    return lin(g, gram(rows, weights), -1)


def arc_weights(p):
    pi = station(p)
    return [pi[i] * p[i][j] for i, j in arcs(p)]


def check_spectrum(p, c, expected):
    """Sum of claimed multiplicities equals rank, each eigenspace checked."""
    d = diag(arc_weights(p))
    rank, neg = inertia(c)
    assert not neg and rank == sum(expected.values())
    for val, mult in expected.items():
        assert val > 0 and len(null(lin(c, d, -val))) == mult


def load(k, output_w, input_w, price):
    lengths = [dot(list(map(abs, row)), price) for row in k]
    return max(sum(output_w[i] * abs(row[j]) * lengths[i] for i, row in enumerate(k))
               / (input_w[j] * price[j]) for j in range(len(input_w)))


def route(p, k, t, c, walks):
    pi, d = station(p), arc_weights(p)
    paths = {path: i for i, (path, _, _) in enumerate(walks)}
    refs = {}
    for path in paths:
        refs.setdefault((path[0], path[-1]), path)
    pairs, cols = [], []
    for path in refs.values():
        if len(path) <= k:
            for j, v in enumerate(p[path[-1]]):
                if v:
                    a, b = paths[path + (j,)], paths[refs[path[0], j]]
                    if a != b:
                        pairs.append((a, b))
                        cols.append(diff(walks[a][2], walks[b][2]))
    rank = inertia(c)[0]
    if not cols:
        assert rank == 0
        return 0, None
    keep = rref(tr(cols))[1]
    assert len(keep) == rank
    basis = [cols[i] for i in keep]
    piv = rref(basis)[1]
    transform = inv([[row[j] for j in piv] for row in basis])
    signed = [[F(a == j) - F(b == j) for j in range(len(walks))]
              for a, b in (pairs[i] for i in keep)]
    traffic = mul(transform, signed)
    weights = [w for _, w, _ in walks]
    best = min(load(traffic, [d[i] for i in piv], weights, price)
               for price in ([1] * len(walks), [1 / w for w in weights]))
    # Quotient projection from the arc metric, independent of the pivot lift.
    di = diag([1 / v for v in d])
    q = mul(tr(basis), inv(mul(basis, di, tr(basis))), basis)
    psd(lin(c, q, -1 / best))
    extended = [[F(0)]*len(walks) for _ in d]
    for i, row in zip(piv, traffic):
        extended[i] = row
    projected = mul(di, q, extended)
    assert mul(basis, projected) == mul(basis, extended)
    for prices in ([1]*len(walks), [1/w for w in weights]):
        psd(lin(c, q, -1/load(projected, d, weights, prices)))
    z = [[F(0)] * len(p) for _ in p]
    for path, w, _ in walks:
        if len(path) <= k:
            z[path[0]][path[-1]] += w / pi[path[0]]
    beta = [min(x / v for x, v in zip(row, pi)) for row in z]
    total = dot(pi, beta)
    if total:
        slots = [defaultdict(F), defaultdict(F)]
        for path, w, _ in walks:
            o, i = path[0], path[-1]
            if not beta[o] or len(path) > k:
                continue
            for j, v in enumerate(p[i]):
                if v:
                    amt = beta[o] * w * pi[i] * v / (total * z[o][i])
                    slots[0][path] += amt
                    slots[1][path + (j,)] += amt
        bounds = [max(val / weights[paths[key]] for key, val in slot.items())
                  for slot in slots]
        assert bounds == [1 / total, 1 / (total * t)]
        if t == F(1, 4):
            psd(lin(c, q, -total / 9))
        assert rank == len(d) - len(p) + 1
    return rank, best


def cycle(n, eta=F(0)):
    return mat(n, n, lambda i, j: (1-eta) * ((j-i) % n == 1)
               + eta * ((i-j) % n == 1))


def layers(laws):
    ids = [(i, F(x)) for i, law in enumerate(laws) for x in law]
    return mat(len(ids), len(ids), lambda i, j:
               ids[j][1] if (ids[j][0]-ids[i][0]) % len(laws) == 1 else 0)


def chord(eta):
    p = cycle(4)
    p[0][1:3] = [1-eta, eta]
    return p


def hs(t, pi):
    return sum(pi[i] * t[i][j]**2 / pi[j] for i, j in indices(len(pi)))


def alternating(p, expected=None):
    n, pi, e = len(p), station(p), arcs(p)
    d = arc_weights(p)
    basis = null(mat(2*n, len(e), lambda i, j:
                     (e[j][0] == i) if i < n else (e[j][1] == i-n)))
    if not basis:
        assert expected is None
        return
    active = [i for i, col in enumerate(tr(basis)) if any(col)]
    l = [pi[:] for _ in pi]
    s = lin(inv(lin(lin(eye(n), p, -1), l)), l, -1)
    ps = dual(p, pi)
    cells = list(indices(n))
    masses = [pi[i]*pi[j] for i, j in cells]
    jrows = [[pi[i]*pi[j]*(F(i == u)-p[i][u])*(F(j == v)-ps[j][v])
              for u, v in cells] for i, j in e]
    flows = [[x[i] for i in active] for x in basis]
    terms = []
    for x in basis:
        b = mat(n, n, lambda i, j: x[e.index((i, j))] / pi[i] if p[i][j] else 0)
        t = mul(s, b, s)
        y = [t[i][j] / pi[j] for i, j in cells]
        assert mv(jrows, y) == x
        terms.append(y)
    g = gram(tr(terms), masses)
    metric = gram(tr(flows), [1 / d[i] for i in active])
    ratios = [p[e[i][0]][e[i][1]] / pi[e[i][1]] for i in active]
    psd(lin(g, metric, -min(ratios) / 16))
    if expected is not None:
        gap = lin(g, metric, -expected)
        psd(gap)
        assert null(gap)
    # Direct, tail-cut, head-cut, and split routings on the bipartite support.
    direct = [jrows[i] for i in active]
    routes = [direct]
    for side in (0, 1):
        routes.append([[-sum(jrows[h][j] for h in active if h != i and e[h][side] == e[i][side])
                        for j in range(n*n)] for i in active])
    routes.append(times(F(1, 2), lin(routes[0], routes[2])))
    for rows in routes:
        assert mul(rows, tr(terms)) == tr(flows)
        for prices in ([1] * len(cells), masses):
            congestion = load(rows, [1 / d[i] for i in active], masses, prices)
            psd(lin(g, metric, -1 / congestion))
    # Directed shortest routes. Empty paths for diagonal demands.
    dist = {}
    for path, _, counts in enumerate_walks(p, n-1, F(1, 2)):
        dist.setdefault((path[0], path[-1]), counts)
        if len(dist) == n*n:
            break
    rho = max(sum(pi[i]*pi[j]*sum(v)*v[a] for (i, j), v in dist.items()) / d[a]
              for a in range(len(e)))
    psd(lin(times(rho**4 * max(ratios), metric), g, -1))
    # Equation (7) versus independent geometric derivatives, then scaled limit.
    reward = [x / w for x, w in zip(basis[0], d)]
    b = mat(n, n, lambda i, j: p[i][j] * reward[e.index((i, j))] if p[i][j] else 0)
    for eps in (F(1, 3), F(1, 10**7)):
        t = 1-eps
        r = inv(lin(eye(n), p, -t))
        st = lin(r, l, -1 / eps)
        u = mul(st, b, st)
        scaled = t*t*sum(pi[i]*u[i][j]**2/(eps*r[i][j]) for i, j in cells)
        val = dot(reward, mv(geometric(p, t), reward))
        assert val == t / eps * metric[0][0] - eps**2 * scaled
        if eps < F(1, 100):
            assert abs(scaled / g[0][0] - 1) < F(1, 10000)


def spectral():
    for n in range(3, 8):
        p = cycle(n)
        for t in (F(1, 4), F(1, 2), F(4, 5)):
            check_spectrum(p, finite(p, n-1, t)[0], {})
            check_spectrum(p, finite(p, n, t)[0], {n*n*t**n/(1+t**n): 1})
            check_spectrum(p, geometric(p, t), {n*n*t**n/(1-t**n)**2: 1})
        alternating(p)
    for laws in ([[1], [F(1, 17), F(16, 17)], [1]],
                 [[1], [F(1, 3), F(2, 3)], [F(3, 4), F(1, 4)], [1], [1]]):
        p = layers(laws)
        n = len(laws)
        a = sum(len(u)-1 for u in laws)
        b = sum((len(u)-1)*(len(v)-1) for u, v in zip(laws, laws[1:]+laws[:1]))
        for k in range(2, n):
            t = F(1, 2)
            c, walks = finite(p, k, t, True)
            vals = defaultdict(int)
            vals[2*sum((l-1)*t**l for l in range(2, k+1))] += a
            vals[sum(l*t**l for l in range(2, k+1))] += b
            check_spectrum(p, c, vals)
            route(p, k, t, c, walks)
        alternating(p, F(n) if b else None)
    for eta in (F(1, 2), F(1, 5), F(1, 101)):
        p, a = chord(eta), 1-eta
        t = F(1, 4)
        check_spectrum(p, finite(p, 2, t)[0], {t*t*(2*eta+a)/(t*a+eta): 1})
        alternating(p)
        for kernel, k, low, high in (
                (p, 3, t*t*eta/9, 9*station(p)[0]*eta*sum(l*t**l for l in range(1, 4))),
                (cycle(3, eta), 2, 3*t*eta/9, t*eta+(8*a*eta+eta**2)*t*t)):
            c = finite(kernel, k, t)[0]
            metric = diag(arc_weights(kernel))
            assert inertia(lin(c, metric, -low))[1] == len(kernel)-1
            assert sum(map(sum, c)) <= high
        p = cycle(3, eta)
        assert times(F(1, 2), lin(p, tr(p))) == cycle(3, F(1, 2))
        alternating(p, 2*a*eta/(3*(1-a*eta)**2))
        sharp = mat(4, 4, lambda i, j: eta/2 if i//2 != j//2 else a*(i != j))
        alternating(sharp, 2*eta/(2-eta)**4)
    for p in (cycle(3, F(1, 5)), chord(F(1, 7)), cycle(5)):
        u, t = F(1, 4), F(3, 4)
        cu, ct = geometric(p, u), geometric(p, t)
        psd(lin(times(1-t, ct), cu, -(1-u)))
        metric = diag(arc_weights(p))
        prev = 0
        for k in range(1, len(p)+1):
            c, walks = finite(p, k, u, True)
            rank, cost = route(p, k, u, c, walks)
            psd(lin(cu, c, -(1-u)))
            if rank > prev:
                upper = (4*u**k/min(arc_weights(p)) *
                         (k*k+2*k*u/(1-u)+u*(1+u)/(1-u)**2))
                assert inertia(lin(cu, metric, -upper))[0] <= prev
                assert inertia(lin(cu, metric, -(1-u)/cost))[1] <= len(metric)-rank
            prev = rank
    print("1-3  exact spectral ranks, routing, bands, amplification and alternating loss")


def orientation():
    for p in (cycle(3), cycle(5), chord(F(2, 5)), cycle(3, F(1, 2)), cycle(3, F(1, 8))):
        pi, n = station(p), len(p)
        ps = dual(p, pi)
        fwd = arcs(p)
        ix = [arcs(ps).index((j, i)) for i, j in fwd]
        for fn in (lambda kernel: finite(kernel, 3, F(1, 2))[0],
                   lambda kernel: geometric(kernel, F(2, 3))):
            c, cs = fn(p), fn(ps)
            assert c == [[cs[i][j] for j in ix] for i in ix]
        for a in (F(1), F(2, 3), F(1, 11)):
            u = 1-a
            r = inv(lin(eye(n), p, -u))
            q = times(a, mul(p, r))
            skew = lin(q, dual(q, pi), -1)
            assert skew == times(a, mul(r, lin(p, ps, -1), dual(r, pi)))
            assert mul(q, inv(lin(times(a, eye(n)), q, u))) == p
            # Implicit derivative of (I-uP)Q = aP.
            deriv = mul(r, times(a, mul(p, lin(q, eye(n), -1))))
            assert deriv == lin(mul(q, q), q, -1)
            h0, h = hs(lin(p, ps, -1), pi), hs(skew, pi)
            assert a*a*h0/(1+u)**4 <= h <= h0/a**2
            sym = times(F(1, 2), lin(q, dual(q, pi)))
            assert hs(lin(q, sym, -1), pi) == h/4 and bool(h) == (p != ps)
            if p == cycle(n):
                assert sum(pi[i]*skew[i][j] for i, j in fwd) == a*(1-u**(n-2))/(1-u**n)
        # Closed finite-length truncation of the mixture, no renormalization.
        a = F(1, 3)
        u = 1-a
        law = {w: mass*a/u for w, mass, _ in enumerate_walks(p, n, u) if len(w) > 1}
        cells = defaultdict(list)
        for path in set(law) | {w[::-1] for w in law}:
            x, y = law.get(path, F(0)), law.get(path[::-1], F(0))
            cells[path[0], path[-1]].append(((x+y)/2, (x-y)/(x+y)))
        full = projected = lost = F(0)
        for (i, j), vals in cells.items():
            total = sum(x for x, _ in vals)
            score = sum(x*y for x, y in vals) / total
            if i == j:
                assert score == 0
            full += sum(x*y*y for x, y in vals)
            projected += total*score**2
            lost += sum(x*(y-score)**2 for x, y in vals)
            assert sum(x*y for x, y in vals + cells[j, i]) == 0
        assert full == projected + lost and (lost > 0) == (p != ps)
        for path, mass in law.items():
            if path[0] == path[-1]:
                rev = law.get(path[::-1], F(0))
                assert lost >= (mass-rev)**2/(mass+rev)
    print("4    reversal, labeled binary masks, Riccati congruence and score loss")


def distance(n, edges, r, allowed=None):
    """All positive distances through r, including returns."""
    keep = set(range(n)) if allowed is None else set(allowed)
    out = [set() for _ in range(n)]
    for i, j in edges:
        if i in keep and j in keep:
            out[i].add(j)
    ans = {}
    for i in keep:
        front = {i}
        seen = set()
        for k in range(1, r+1):
            front = {v for u in front for v in out[u]} - seen
            if not front:
                break
            for v in front:
                ans[i, v] = k
            seen |= front
    return ans


def ball(n, edges, k, allowed=None):
    dist = distance(n, edges, k, allowed)
    return mat(n, n, lambda i, j: i != j and (i, j) in dist)


def geodesics():
    n = 4
    universe = set(range(n))
    count = 0
    for graph in subsets((i, j) for i, j in indices(n) if i != j):
        dist = distance(n, graph, n)
        for (a, b), length in dist.items():
            if length < 2:
                continue
            paths = []
            for mid in permutations(universe - {a, b}, length-1):
                route = (a,) + mid + (b,)
                if all(e in graph for e in zip(route, route[1:])):
                    paths.append(route)
            assert paths
            sets = {frozenset(p[1:-1]) for p in paths}
            for s in subsets(universe - {a, b}):
                assert any(e <= s for e in sets) == (
                    (a, b) in distance(n, graph, length, s | {a, b}))
            if a == b:
                continue
            count += 1
            if len(paths) == 1:
                # The deterministic mean is itself the only maximal clique.
                assert sets == {frozenset(v for v in universe if v in paths[0][1:-1])}
                continue
            edges = sorted(graph)
            weights = [F(j+1, comb(len(paths)+1, 2)) for j in range(len(paths))]
            x = [[int(v in path[1:-1]) for v in range(n)] for path in paths]
            c = [[int(e in list(zip(path, path[1:]))) for e in edges] for path in paths]
            m = mat(n, len(edges), lambda i, j: i not in (a, b) and edges[j][1] == i)
            p = mv(tr(x), weights)
            k = covariance(x, weights)
            assert k == mul(m, covariance(c, weights), tr(m))
            raw = lin(k, mul([[v] for v in p], [p]))
            assert raw == gram(x, weights)
            cliques = [s for s in subsets(i for i in universe if p[i])
                       if all(raw[i][j] > 0 for i, j in combinations(s, 2))]
            assert {s for s in cliques if not any(s < t for t in cliques)} == sets
    print(f"6    geodesic reconstruction and sampled flags on 4096 digraphs ({count} nonarcs)")


def spectral_bridge():
    # A layered DAG with several terminal cells and overlapping, non-product choices.
    n = 8
    edges = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
             (3, 6), (4, 6), (4, 7), (5, 7)]
    for length in (2, 3):
        groups = defaultdict(list)
        for path in permutations(range(n), length+1):
            if all(e in edges for e in zip(path, path[1:])):
                groups[path[0], path[-1]].append(path)
        walks = [w for cell in groups.values() for w in cell]
        weights = [F(i+1, comb(len(walks)+1, 2)) for i in range(len(walks))]
        counts = [[int(e in set(zip(w, w[1:]))) for e in edges] for w in walks]
        metric = [F(i+1, len(edges)) for i in range(len(edges))]
        heads = mat(n, len(edges), lambda v, j: edges[j][1] == v)
        c = times(0, eye(len(edges)))
        overlap = avglen = F(0)
        comparisons = []
        cell_masses = {}
        d = length-1
        for pair, paths in groups.items():
            ix = [walks.index(w) for w in paths]
            mass = [weights[i] for i in ix]
            total = cell_masses[pair] = sum(mass)
            block = covariance([counts[i] for i in ix], mass)
            c = lin(c, block)
            occupancy = [[int(v in w[1:-1]) for v in range(n)] for w in paths]
            assert mul(heads, block, tr(heads)) == covariance(occupancy, mass)
            p = mv(tr(occupancy), mass)
            overlap += dot(p, p)/total
            avglen += total*d
            comparisons.extend((i, ix[0]) for i in ix[1:])
            raw = gram(occupancy, mass)
            cliques = [s for s in subsets(i for i in range(n) if p[i])
                       if all(raw[i][j] for i, j in combinations(s, 2))]
            assert {s for s in cliques if not any(s < u for u in cliques)} == {
                frozenset(w[1:-1]) for w in paths}
        rows = [diff(counts[i], counts[j]) for i, j in comparisons]
        keep = rref(tr(rows))[1]
        basis = [rows[i] for i in keep]
        piv = rref(basis)[1]
        signed = [[F(i == a)-F(i == b) for i in range(len(walks))]
                  for a, b in (comparisons[j] for j in keep)]
        route_rows = mul(inv([[row[i] for i in piv] for row in basis]), signed)
        lam = 1/load(route_rows, [metric[i] for i in piv], weights, [1]*len(walks))
        q = mul(tr(basis), inv(mul(basis, diag([1/v for v in metric]), tr(basis))), basis)
        psd(lin(c, q, -lam))
        bd = sum(dot(h, mv(q, h)) for h in heads)
        assert 0 < lam*bd <= avglen-overlap == sum(dot(h, mv(c, h)) for h in heads)
        for b in (d, d+2):
            sigma = F(1, n)
            tb = sum(comb(d, j)*sigma**(-j)/falling(b, j) for j in range(1, d+1))/d
            success = sum(z*(1-miss_ie({frozenset(w[1:-1]) for w in groups[pair]},
                                       lambda j: sum((-1)**i*comb(len(j), i)*F(n-i, n)**b
                                                     for i in range(len(j)+1))))
                          for pair, z in cell_masses.items())
            assert success >= 1/(1+tb*(avglen-lam*bd))
        s = F(2, 5)
        tab = [(u, s**len(u)*(1-s)**(n-len(u))) for u in subsets(range(n))]
        success = sum(z*sum(pr for u, pr in tab if any(set(w[1:-1]) <= u for w in groups[pair]))
                      for pair, z in cell_masses.items())
        assert success >= 1/(1+(s**(-d)-1)/d*(avglen-lam*bd))
    print("6    routed arc gap to weighted witness survival, including interacting layers")


def falling(b, j):
    return prod(range(b-j+1, b+1)) if j <= b else 0


def miss_ie(family, contain):
    return sum((-1)**len(sub) * contain(frozenset().union(*sub)) for sub in subsets(family))


def lp_vertices(inequalities, n):
    """All vertices of a tiny bounded polytope A x <= b."""
    for active in combinations(inequalities, n):
        eq = [list(v) + [b] for v, b in active]
        r, piv = rref(eq)
        if piv == list(range(n)):
            x = [row[-1] for row in r]
            if all(dot(a, x) <= b for a, b in inequalities):
                yield x


def cover_check(n, fam):
    nu = max(len(sub) for sub in subsets(fam) if len(set().union(*sub)) == sum(map(len, sub)))
    covers = [t for t in subsets(range(n)) if all(t & e for e in fam)]
    tau = min(map(len, covers))
    inc = [[F(i in e) for i in range(n)] for e in fam]
    price = [(row, 1) for row in eye(n)] + [(row, 0) for row in times(-1, eye(n))]
    price += [(row, -1) for row in times(-1, inc)]
    star = min(sum(v) for v in lp_vertices(price, n))
    # Compare against minimizing max marginal on the probability simplex.
    h = len(fam)
    constraints = [(row, 0) for row in times(-1, eye(h+1))]
    constraints += [([1]*h+[0], 1), ([-1]*h+[0], -1), ([0]*h+[1], 1)]
    constraints += [(row+[-1], 0) for row in tr(inc)]
    peak = min(x[-1] for x in lp_vertices(constraints, h+1))
    assert star * peak == 1 and nu <= star <= tau <= max(map(len, fam))*nu
    return nu, covers


def min_energy(family, factor):
    """Minimize the pair-intersection energy by checking all support faces."""
    costs = []
    for sub in subsets(family):
        if not sub:
            continue
        edges = sorted(sub, key=lambda x: tuple(sorted(x)))
        k = mat(len(sub), len(sub), lambda i, j:
                sum(factor(s) for s in subsets(edges[i] & edges[j])))
        # Strict positivity of all feature prices makes the inclusion matrix full rank.
        z = mv(inv(k), [1]*len(k))
        if min(z) >= 0:
            costs.append(1/sum(z))
    return min(costs)


def witness_trial(n, family):
    fam = tuple(frozenset(e) for e in family)
    d, vertices = max(map(len, fam)), range(n)
    nu, covers = cover_check(n, fam)
    weights = [F(i+1, comb(len(fam)+1, 2)) for i in range(len(fam))]
    moments = {j: sum((w for e, w in zip(fam, weights) if j <= e), F(0))
               for j in subsets(vertices)}
    features = [[int(i in e) for i in vertices] for e in fam]
    k = covariance(features, weights)
    overlap = dot(weights, list(map(len, fam))) - sum(k[i][i] for i in vertices)
    assert overlap == sum(moments[frozenset([i])]**2 for i in vertices)
    assert nu * overlap >= 1
    mean_size = dot(weights, list(map(len, fam)))
    pivot = max(vertices, key=lambda i: moments[frozenset([i])])
    small = (mean_size-overlap)/mean_size
    assert 1-moments[frozenset([pivot])] <= small
    if small < min(weights):
        assert all(pivot in e for e in fam) and nu == 1
    for i, j in combinations(vertices, 2):
        assert k[i][j] + moments[frozenset([i])]*moments[frozenset([j])] == moments[frozenset([i, j])]

    def won(s):
        return any(e <= s for e in fam)

    for b in range(n+1):
        exact = F(sum(not won(set(s)) for s in combinations(vertices, b)), comb(n, b))
        assert exact == miss_ie(fam, lambda j: F(falling(b, len(j)), falling(n, len(j))))
    for prob in ([F(1, n)]*n, [F(i+1, comb(n+1, 2)) for i in vertices]):
        for b in range(5):
            samples = [(seq, prod((prob[i] for i in seq), start=F(1)))
                       for seq in product(vertices, repeat=b)]
            win = sum((w for seq, w in samples if won(set(seq))), F(0))

            def contain(j):
                return sum((-1)**len(s) * (1-sum(prob[i] for i in s))**b for s in subsets(j))

            assert 1-win == miss_ie(fam, contain)
            assert win <= contain({pivot})+small/min(weights)*max(
                (contain(e) for e in fam if pivot not in e), default=0)
            assert win <= sum(contain(e) for e in fam)
            assert all(1-win >= (1-sum(prob[i] for i in t))**b for t in covers)
            if d == 1:
                assert 1-win == (1-sum(prob[i] for i in set().union(*fam)))**b
                if prob == [F(1, n)]*n:
                    assert 1-win <= (1-1/(n*overlap))**b
            for j in range(1, b+1):
                theta = sum(prod(prob[i] for i in seq) for seq in product(vertices, repeat=j)
                            if won(set(seq)))
                lower = factorial(j)*sum(prod(prob[i] for i in e) for e in fam if len(e) == j)
                assert theta >= lower and 1-win <= (1-theta)**(b//j)
                if j == d:
                    assert win <= comb(b, d)*theta
            usable = [e for e in fam if len(e) <= b]
            if not usable:
                assert not win
                continue

            def price(j):
                return F(1, falling(b, len(j))) / prod(prob[i] for i in j)

            assert 1 <= win * min_energy(usable, price) <= 2**d
            if b < d:
                continue
            # Evaluate the normalized injection estimator on actual draws.
            y2 = F(0)
            for seq, mass in samples:
                y = sum(w*price(e)*prod(seq.count(i) for i in e)
                        for e, w in zip(fam, weights))
                y2 += mass*y*y
            exact2 = sum(weights[i]*weights[j] *
                         sum(F(falling(b, len(e)+len(f)-len(t)),
                               falling(b, len(e))*falling(b, len(f))) /
                             prod(prob[v] for v in t) for t in subsets(e & f))
                         for i, e in enumerate(fam) for j, f in enumerate(fam))
            energy = sum(v*v*price(j) for j, v in moments.items() if v)
            assert exact2 == y2 <= energy and y2*win >= 1
    for probs in ([F(2, 5)]*n, [F(i+1, n+1) for i in vertices]):
        win = y2 = F(0)
        for s in subsets(vertices):
            pr = prod(probs[i] if i in s else 1-probs[i] for i in vertices)
            win += pr*won(s)
            y2 += pr*sum(w/prod(probs[i] for i in e) for e, w in zip(fam, weights) if e <= s)**2

        def price(j):
            return prod(1/probs[i]-1 for i in j)

        assert 1 <= win*min_energy(fam, price) <= 2**d
        assert y2 == sum(v*v*price(j) for j, v in moments.items())
        if len(set(probs)) == 1:
            s = probs[0]
            assert (1/s-1)*overlap <= y2-1 <= (s**(-d)-1)*overlap/d
        for pack in subsets(fam):
            if sum(map(len, pack)) == len(set().union(*pack)):
                assert 1-win <= prod(1-prod(probs[i] for i in e) for e in pack)


def witnesses():
    for n, family in ((3, [(0, 2)]), (4, [(0,), (2,), (3,)]),
                      (3, [(0, 1), (1, 2), (0, 2)]),
                      (4, [(0, 1), (2, 3)]), (5, [(0, 1, 2), (1, 2, 3), (0, 4)]),
                      (5, [(0, 1, 2), (0, 3, 4)])):
        witness_trial(n, family)
    for d in (1, 2, 3):
        c, s = 3, F(2, 7)
        n = c*d+2
        edges = [set(range(j*d, j*d+d)) for j in range(c)]
        assert sum(s**len(v)*(1-s)**(n-len(v)) for v in subsets(range(n))
                   if any(e <= v for e in edges)) == 1-(1-s**d)**c
        for b in (d, d+1, d+3):
            success = 1-miss_ie(edges_as_sets(edges), lambda j:
                                sum((-1)**l*comb(len(j), l)*F(n-l, n)**b
                                    for l in range(len(j)+1)))
            cost = 1+sum(F(comb(d, j)*n**j, c*falling(b, j)) for j in range(1, d+1))
            assert 1/cost <= success <= F(c*falling(b, d), n**d)
    for j in range(1, 8):
        paths = [[1]+list(seq) for seq in product((0, 1), repeat=j)]
        probs = [F(1, 2**j)]*len(paths)
        k = covariance(paths, probs)
        assert sum(map(sum, k)) == F(j, 4) and not any(k[0])
        delta = F(1, 10**j)
        middle_probs = [1-delta]+[delta/j]*j
        assert 1-dot(middle_probs, middle_probs) <= 2*delta
    print("5-6  exact design misses, LP covers, covariance, injection moments and capacities")


def edges_as_sets(edges):
    return tuple(map(frozenset, edges))


def degrees(n, edges):
    out, inc = [0]*n, [0]*n
    for i, j in edges:
        out[i] += 1
        inc[j] += 1
    return out, inc


def qfree(n, edges, q):
    dist = distance(n, edges, q)
    assert all((i, i) not in dist for i in range(n))
    return dist


def cyclic_joins(h, width, jumps, copies=1):
    return {(off+i*width+a, off+(i+j)%h*width+b)
            for off in range(0, copies*h*width, h*width)
            for i in range(h) for j in jumps for a, b in indices(width)}


def protected_factor(n, edges, fixed, d):
    """Integral row/column flow. Returns None if the demanded factor is impossible."""
    out, inc = degrees(n, fixed)
    if max(out+inc) > d:
        return None
    source, sink = 2*n, 2*n+1
    cap = [defaultdict(int) for _ in range(2*n+2)]
    for i in range(n):
        cap[source][i] = d-out[i]
        cap[n+i][sink] = d-inc[i]
    for i, j in sorted(edges - fixed):
        cap[i][n+j] = 1
    for _ in range(n*d-len(fixed)):
        parent = {source: None}
        queue = [source]
        for i in queue:
            for j, rem in cap[i].items():
                if rem and j not in parent:
                    parent[j] = i
                    queue.append(j)
            if sink in parent:
                break
        if sink not in parent:
            return None
        v = sink
        while v != source:
            u = parent[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
    ans = fixed | {(i, j) for i, j in edges-fixed if not cap[i][n+j]}
    assert fixed <= ans <= edges and degrees(n, ans) == ([d]*n, [d]*n)
    return ans


def realize(m, old_edges, total, q, radius, k):
    """Extract (19) from shortest paths, then discard the old witnesses and rebuild."""
    full = qfree(total, old_edges, q)
    labels = {(i, j): v for (i, j), v in full.items() if max(i, j) < m and v <= radius}
    old = set(range(m))
    twin = lambda i: range(i*k, (i+1)*k)
    graph, protected = set(), set()
    n = m*k
    sides = []
    for (x, y), l in sorted(labels.items()):
        if l == 1:
            graph.update(product(twin(x), twin(y)))
            continue
        path = [x]
        for rem in range(l-1, 0, -1):
            path.append(next(v for v in range(total)
                             if (path[-1], v) in old_edges and full.get((v, y)) == rem))
        incoming = [{i for i in old if (i, v) in old_edges} for v in path[1:]]
        outgoing = [{j for j in old if (v, j) in old_edges} for v in path[1:]]
        assert x in incoming[0] and y in outgoing[-1]
        for a, left in enumerate(incoming):
            for b in range(a, l-1):
                assert all(labels.get((i, j), q+1) <= 2+b-a for i, j in product(left, outgoing[b]))
            sides.append((len(left), len(outgoing[a])))
            graph.update((u, n+a) for i in left for u in twin(i))
            graph.update((n+a, u) for j in outgoing[a] for u in twin(j))
        protected.update((u, n) for u in twin(x))
        protected.update((n+l-2, u) for u in twin(y))
        protected.update((v, v+1) for v in range(n, n+l-2))
        n += l-1
    graph.update(protected)
    assert len(sides) == n-m*k <= (radius-1)*m*(m-1)
    rebuilt = qfree(n, graph, q)
    for i, j in indices(m*k):
        got = rebuilt.get((i, j), q+1)
        assert (got if got <= radius else None) == labels.get((i//k, j//k))
    olddeg = degrees(m, {e for e, val in labels.items() if val == 1})
    for side, deg in enumerate(degrees(n, graph)):
        for i in range(m*k):
            assert 0 <= deg[i]-k*olddeg[side][i//k] <= len(sides)
        for i, counts in enumerate(sides):
            assert deg[m*k+i]-k*counts[1-side] in (0, 1)
    return n, graph, protected, labels


def rectangles_and_factors():
    # A one-way crossing with a prescribed bottleneck size.
    for width in (1, 2, 3):
        h, q = 5, 4
        m = 2*h*width
        for u in range(1, width+1):
            edges = cyclic_joins(h, width, [1], 2)
            edges |= {(i, m) for i in range(u)} | {(m, h*width+j) for j in range(u)}
            dist = qfree(m+1, edges, q)
            assert min(sum(degrees(m+1, edges), [])) == u
            x, y = 0, h*width
            rows = {i for i in range(m) if dist.get((i, y), 3) <= 2}
            maximum = max(min(len(s), sum(all(dist.get((i, j), 3) <= 2 for i in s)
                                           for j in range(m)))
                          for s in subsets(rows) if x in s)
            assert maximum == u
            if width == 1:
                n, graph, protected, labels = realize(m, edges, m+1, q, 4, 3)
                assert min(sum(degrees(n, graph), [])) >= 3
            # No reverse H3 rectangle. The single relay breaks cut balance.
            assert not any(i >= h*width and i < m and j < h*width and l <= 3
                           for (i, j), l in dist.items())
            left = set(range(h*width))
            assert sum((i in left)-(j in left) for i, j in edges) == u

    # All cuts versus an actual augmenting-path algorithm for a tiny bipartite graph.
    n = 4
    edges = cyclic_joins(n, 1, [1, 2])
    for fixed in (set(), {(0, 1)}, {(0, 1), (3, 1)}):
        for d in (1, 2, 3):
            feasible = all(sum(i in a and j in b for i, j in edges)
                           >= d*(len(a)+len(b)-n) + sum(i not in a and j not in b for i, j in fixed)
                           for a in subsets(range(n)) for b in subsets(range(n)))
            assert feasible == (protected_factor(n, edges, fixed, d) is not None)

    # Robust template: verify each almost-balanced cut at kappa = 1/h^2.
    h = 10
    old = cyclic_joins(h, 1, [1, 2])
    for a in subsets(range(h)):
        if 0 < len(a) < h:
            assert len({j for i, j in old if i in a}) > len(a)
    old |= {(0, h), (1, h), (h, 5), (h, 6)}
    for k in (5, 9):
        n, graph, fixed, labels = realize(h, old, h+1, 3, 2, k)
        assert labels[0, 6] == 2
        fac = next(f for d in range(2*k, k-1, -1)
                   if (f := protected_factor(n, graph, fixed, d)) is not None)
        got = qfree(n, fac, 3)
        for i, j in indices(h*k):
            val = labels.get((i//k, j//k))
            if val == 2:
                assert got[i, j] == 2
            if val != 1:
                assert (got.get((i, j), 3) <= 2) == (val == 2)
    print("7    rectangle certificates, bottlenecks, protected cuts and exact factors")


def regular_hidden():
    for q, jumps, width in ((2, [3], 3), (3, [4], 4), (4, [3, 5], 5)):
        h, p = q*max(jumps)+1, len(jumps)
        n = h*(width+p)
        edges = {(i, j) for i, j in cyclic_joins(h, width, [1])
                 if (j-i) % width >= p}
        for i in range(h):
            for r, jump in enumerate(jumps):
                z = h*width+i*p+r
                edges.update((i*width+t, z) for t in range(width))
                edges.update((z, (i+jump)%h*width+t) for t in range(width))
        got = qfree(n, edges, q)
        assert degrees(n, edges) == ([width]*n, [width]*n)
        # Independent shortest-cost calculation at the type level.
        costs = {0: 0}
        for _ in range(q):
            for i, val in list(costs.items()):
                for jump in [1]+jumps:
                    j = (i+jump) % h
                    costs[j] = min(costs.get(j, q+1), val+(1 if jump == 1 else 2))
        hidden = 0
        for i, j in indices(h*width):
            shift = (j//width-i//width) % h
            if shift == 1 and (i, j) not in edges:
                continue
            expected = costs.get(shift, q+1) if shift else q+1
            assert got.get((i, j), q+1) == expected
            if shift in jumps:
                hidden += 1
                assert sum((i, z) in edges and (z, j) in edges for z in range(n)) == 1
        assert F(hidden, (h*width)**2) == F(p, h)
        assert F(sum((0, z) not in edges or (z, jumps[0]*width) not in edges
                     for z in range(n)), n) == 1-F(1, n)
    print("7    exactly regular multi-shift relays, short distances and unique witnesses")


def pencil(n, edges, q, r, allowed=None):
    a = mat(n, n, lambda i, j: (i, j) in edges)
    def supplied(k):
        if allowed is None:
            return ball(n, edges, k)
        keep = set(allowed)
        return mat(n, n, lambda i, j: i != j and
                   (i, j) in distance(n, edges, k, keep | {i, j}))
    hr = supplied(r)
    hs = supplied(q-r)
    g = lin(lin(times(q, a), hr, -1), hs, -1)
    e = times(F(1, 2*(q-2)), lin(g, tr(g)))
    u = lin(a, tr(a), -1)
    assert max(abs(v) for row in e for v in row) <= 1
    return u, e, hr, hs


def scores(core, w):
    return [(w[i]*u, w[i]*e) for i, (u, e) in enumerate(zip(mv(core[0], w), mv(core[1], w)))]


def deficit(rows, phi):
    return (1+phi*phi/4)*sum(b for a, b in rows) - sum(abs(a+phi*b) for a, b in rows)


def knots(rows):
    return sorted({F(-2), F(2)} | {a/b for a, b in rows if b and abs(a) <= 2*abs(b)})


def repair(rows):
    if sum(b for a, b in rows) <= 0:
        return F(0)
    return max([F(0)] + [deficit(rows, -z) for z in knots(rows)])


def uniform_difference(a, b):
    # Exact supremum of an absolute piecewise quadratic over the whole interval.
    cuts = sorted(set(-v for v in knots(a)+knots(b)))
    candidates = cuts[:]
    h = sum(v for u, v in a)-sum(v for u, v in b)
    for l, r in zip(cuts, cuts[1:]):
        mid = (l+r)/2
        slope = sum(sign*v*(1 if u+mid*v >= 0 else -1)
                    for sign, rows in ((1, a), (-1, b)) for u, v in rows)
        if h and l <= 2*slope/h <= r:
            candidates.append(2*slope/h)
    return max(abs(deficit(a, x)-deficit(b, x)) for x in candidates)


def signed_certificate(rows, coeff, extra):
    z = knots(rows)
    h = sum(b for a, b in rows)
    masses = [(z[min(i+1, len(z)-1)]-z[max(0, i-1)])/8 for i in range(len(z))]
    assert sum(masses) == 1 and h > 0
    assert all(sum(map(abs, row)) <= 1 for row in coeff)
    assert sum(map(abs, extra)) == repair(rows)
    for j, t in enumerate(z):
        assert sum(p*abs(s-t) for p, s in zip(masses, z)) == 1+t*t/4
        assert sum(row[j]*v for row, (v, _) in zip(coeff, rows))+extra[j] == h*masses[j]*t
        assert sum(row[j]*v for row, (_, v) in zip(coeff, rows)) == h*masses[j]
        assert deficit(rows, -t) <= sum(map(abs, extra))


def nonnegative(a, b, square):
    """Exact sign test for a+b sqrt(square)."""
    if b == 0 or square == 0:
        return a >= 0
    if b > 0:
        return a >= 0 or b*b*square >= a*a
    return a >= 0 and a*a >= b*b*square


def sharp_endpoint(rows, direction, square):
    # Pair of rational coefficients in 1, sqrt(square).
    const, radical = (1+square/4)*sum(b for _, b in rows), F(0)
    for a, b in rows:
        sign = 1 if nonnegative(a, direction*b, square) else -1
        const -= sign*a
        radical -= sign*direction*b
    return const, radical


def mask_error(core, small, w, q):
    a, b = scores(core, w), scores(small, w)
    missing = [dot(w, mv(lin(core[j], small[j], -1), w)) for j in (2, 3)]
    d = sum(missing)/(q-2)
    assert d == sum(v for u, v in b)-sum(v for u, v in a)
    for phi in [F(i, 4) for i in range(-8, 9)] + [-z for z in knots(a)+knots(b)]:
        delta = deficit(b, phi)-deficit(a, phi)
        assert (1-abs(phi)/2)**2*d <= delta <= (1+abs(phi)/2)**2*d
        if 0 < phi < 2:
            lam = (q-2)/phi
            ratio = (2+phi)/(2-phi)
            pencil_rows = mv(lin(times(q-2, core[1]), core[0], lam), w)
            clipped = sum(v*(max(0, x)-ratio**2*max(0, -x)) for v, x in zip(w, pencil_rows))
            assert clipped == (ratio**2-1)*lam*deficit(a, phi)/2
    if q >= 4:
        square = 4-F(16, q)
        for direction in (-1, 1):
            ca, ra = sharp_endpoint(a, direction, square)
            cb, rb = sharp_endpoint(b, direction, square)
            mid = (1+square/4)*d
            assert nonnegative(cb-ca-mid, rb-ra+d, square)
            assert nonnegative(mid-cb+ca, d-rb+ra, square)
    assert 0 <= repair(b)-repair(a) <= 4*d
    return d


def huber(x, w):
    p, q = mv(x, w), mv(tr(x), w)
    val = 2*dot(w, p)+dot(w, w)/2
    other = F(0)
    for a, b, c in zip(p, q, w):
        z = a-b
        val -= z*z/2 if abs(z) <= c else c*abs(z)-c*c/2
        v = min(F(1), max(F(-1), z/c)) if c else F(0)
        other += c*((1-v)*a+(1+v)*b+(1+v*v)*c/2)
    assert val == other and 0 <= val <= 1
    return val


def transport_checks():
    # Dual lower value from knots, primal upper value from actual signed arrays.
    for h in (F(1), F(2, 7)):
        signed_certificate([(F(0), h)], [[F(1, 4), F(1, 2), F(1, 4)]], [-h/2, 0, h/2])
    pos = [F(-5, 48), F(0), F(1, 24), F(5, 12), F(5, 16)]
    neg = pos[::-1]
    signed_certificate([(F(1), F(1))]*3+[(-F(1), F(1))]*3+[(F(0), -F(1))],
                       [pos]*3 + [neg]*3 + [[0, 0, -1, 0, 0]], [0]*5)
    # Both a DAG with a hidden relay and a graph with short returns.
    for graph in ({(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)},
                  {(0, 1), (1, 2), (2, 3), (3, 0), (3, 1), (1, 4), (4, 1)}):
        w = [F(1, 6), F(0), F(1, 3), F(0), F(1, 2)]
        for q in range(3, 10):
            for r in range(1, q):
                core = pencil(5, graph, q, r)
                for keep in ({0, 2, 4}, {0, 1, 2, 4}, {0, 2, 3, 4}):
                    mask_error(core, pencil(5, graph, q, r, keep), w, q)
    for q in range(4, 10):
        w = [F(1, 2), F(0), F(1, 2)]
        graph = {(0, 1), (1, 2)}
        a = scores(pencil(3, graph, q, 2), w)
        for phi in (F(0), F(-1), F(2), F(2*(q-2), q)):
            assert deficit(a, phi) == -(1+abs(phi)/2)**2/(2*(q-2))
    for size in range(2, 6):
        n = 2*size+1
        w = [F(1, n-1)]*(n-1)+[F(0)]
        edges = {(i, j) for i, j in indices(n) if i != j and
                 (max(i, j) == n-1 or i//size == j//size)}
        base = scores(pencil(n, edges, 4, 2), w)
        missed = scores(pencil(n, edges, 4, 2, range(n-1)), w)
        assert sum(v for u, v in base) == -F(1, 2*size)
        assert repair(base) == 0 and repair(missed) == F(size-1, 2*size)
        one_way = {(i, j) for i, j in edges if (i != n-1 or j >= size)
                   and (j != n-1 or i < size)}
        for q in (4, 5, 8):
            a = scores(pencil(n, one_way, q, 2), w)
            b = scores(pencil(n, one_way, q, 2, range(n-1)), w)
            for phi in (F(-2), F(-1, 2), F(0), F(1), F(3, 2)):
                assert deficit(b, phi)-deficit(a, phi) == (1-abs(phi)/2)**2/(2*(q-2))
    w = [F(i, 8) for i in (3, 1, 1, 3)]
    x = mat(4, 4, lambda i, j: j == i+1)
    for fraction in (F(0), F(1, 3), F(3, 4)):
        y = [r[:] for r in x]
        y[1][2] = fraction
        assert huber(x, w)-huber(y, w) == 4*(1-fraction)*w[1]*w[2]
    for n in (4, 9, 17):
        w = [F(1, 2)]+[F(1, 2*(n-1))]*(n-1)
        star = {(0, j) for j in range(1, n)}
        assert deficit(scores(pencil(n, star, 4, 2), w), F(0)) == -F(1, 4)
        assert huber(times(0, eye(n)), w) == F(1, 8)+F(1, 8*(n-1))
    print("8-9  signed budgets, sharp-window endpoints, exact mask errors and failure families")


def sqrt_lower(x):
    """Lower rounding makes every asserted upper bound a slightly stronger test."""
    x = F(x)
    scale = 10**12
    k = isqrt(x.numerator*scale**2 // x.denominator)
    assert F(k, scale)**2 <= x < F(k+1, scale)**2
    return F(k, scale)


def sampling_cost(second, m, b, lip, dim, deriv):
    v = second/m
    return ((3*b+4*deriv)*sqrt_lower(v)+lip*sqrt_lower(dim*v)+(b+2*lip)*v)


def sample_games():
    # Full enumeration of a nonuniform sample, including repetitions and Z=0.
    n = 4
    graph = {(0, 1), (1, 2), (2, 3)}
    roots = range(n)
    q, r, m = 5, 2, 3
    cores = {s: pencil(n, graph, q, r, s) for s in subsets(roots)}
    base = cores[frozenset(roots)]
    x = mat(n, n, lambda i, j: F(2, 3) if i < j else F(0))
    gate = lambda core: mat(n, n, lambda i, j: x[i][j]*core[2][i][j])
    w = [F(1, 2), F(0), F(1, 3), F(1, 6)]
    ambient = scores(base, w)
    h = huber(gate(base), w)
    aux = [F(1, 4), F(1, 2), F(0), F(1, 4)]
    # Compute the bad-pair profiles directly from ordered two-draw samples.
    omega = [F(0), F(0)]
    auxsets = defaultdict(F)
    for seq in product(roots, repeat=2):
        auxsets[frozenset(seq)] += prod(aux[i] for i in seq)
    for j in (2, 3):
        miss = mat(n, n, lambda a, b: sum(mass*(base[j][a][b]-cores[s][j][a][b])
                                          for s, mass in auxsets.items()))
        omega[j-2] = dot(w, mv(miss, w))
        # One block of either one or two draws, calibrated conditional on the pair.
        for size in (1, 2):
            theta = mat(n, n, lambda a, b: sum(prod(aux[i] for i in seq)
                        * cores[frozenset(seq)][j][a][b] for seq in product(roots, repeat=size)))
            for threshold in (F(1, 4), F(3, 4)):
                bad = {(a, b) for a, b in indices(n) if base[j][a][b] and
                       (a, b) not in graph and theta[a][b] < threshold}
                low = sum(w[a]*w[b] for a, b in bad)
                assert omega[j-2] <= low+(1-threshold)**(2//size)
                if size == j-1:
                    assert omega[j-2] >= max(0, 1-comb(2, size)*threshold)*low
                assert low <= len(bad)*max(w)**2
                assert low**2 <= len(bad)*dot(w, w)**2
                assert low <= max(sum(i == a for i, j0 in bad) for a in roots)*max(w)
    assert omega[0] == w[0]*w[2]*F(1, 4)
    assert omega[1] == omega[0]+w[0]*w[3]
    for law in (w, [F(1, 4)]*n, [F(1, 10), F(1, 5), F(1, 5), F(1, 2)]):
        ratio = [a/b if b else F(0) for a, b in zip(w, law)]
        second = dot(w, ratio)
        assert 1 <= second <= max(ratio)
        if law == w:
            assert second == 1
        if len(set(law)) == 1:
            assert second == n*dot(w, w) <= n*max(w)
        z1 = z2 = err_pe = err_h = err_fixed = err_pop = F(0)
        for seq in product(roots, repeat=m):
            pr = prod(law[i] for i in seq)
            if not pr:
                continue
            mu = [seq.count(i)*ratio[i]/m for i in roots]
            z = sum(mu)
            v = [val/z for val in mu] if z else [F(i == seq[0]) for i in roots]
            z1 += pr*z
            z2 += pr*z*z
            err_pop += pr*uniform_difference(scores(base, v), ambient)
            err_fixed += pr*abs(huber(x, v)-huber(x, w))
            for s, mass in auxsets.items():
                chosen = s | set(seq)
                sample = cores[chosen]
                # Direct induced graph versus the pair-supplied mask on weighted roots.
                assert all(sample[2][i][j] == a for (i, j), a in
                           [((i, j), F((i, j) in distance(n, graph, 2, chosen)))
                            for i, j in product(set(seq), repeat=2)])
                actual = scores(sample, v)
                diff_pe = uniform_difference(ambient, actual)
                assert abs(repair(ambient)-repair(actual)) <= diff_pe
                err_pe += pr*mass*diff_pe
                val = huber(gate(sample), v)
                assert huber(gate(cores[s]), v) <= val <= huber(gate(base), v)
                assert h-huber(gate(cores[s]), w) <= 4*dot(w, mv(lin(base[2], cores[s][2], -1), w))
                err_h += pr*mass*abs(val-h)
        assert z1 == 1 and z2-1 == (second-1)/m
        ap, ah = sampling_cost(second, m, 5, 5, 2, 2), sampling_cost(second, m, 1, 3, 3, 0)
        assert err_pop <= ap and err_fixed <= ah
        assert err_pe <= 2*ap+4*sum(omega)/(q-2)
        assert err_h <= 2*ah+4*omega[0]
    print("8    all ordered root/reservoir draws, atomic and importance weights, uniform-angle errors")


def optimized_game():
    # Directed 3-cycle: the linear triangle price certifies the symmetric feasible marks.
    p, w = cycle(3), [F(1, 3)]*3
    marks = times(F(1, 3), p)
    opt = huber(marks, w)
    price, a = F(2, 9), F(6)
    assert opt == F(7, 18) == dot(w, w)/2+price
    assert price == a*prod(w) and a*w[0] == 2
    gamma_sq = (3*w[0]**2)**2 * a*a*w[0]
    assert gamma_sq == F(4, 3)
    m = 3
    avg = tri = residual = diagcost = F(0)
    for seq in product(range(3), repeat=m):
        v = [F(seq.count(i), m) for i in range(3)]
        if min(v):
            assert v == w
            value = opt
        else:
            # On <=2 vertices monotonicity makes the single possible arc optimal.
            edge = mat(3, 3, lambda i, j: p[i][j] if v[i]*v[j] else 0)
            value = huber(edge, v)
            assert value == F(1, 2)
        y = a*prod(v)
        slack = sum(v[i]*v[j]*max(0, 2-a*v[3-i-j]) for i, j in arcs(p))
        assert value <= dot(v, v)/2+y+slack
        avg += value / 27
        tri += y / 27
        residual += slack / 27
        diagcost += dot(v, v)/54
    assert avg == F(77, 162)
    assert tri == price*F(falling(m, 3), m**3)
    assert diagcost <= dot(w, w)/2+F(1, m)
    bound = sqrt_lower(gamma_sq/m)+6*price/m
    assert residual <= bound
    assert avg-opt <= (F(2, m)+bound+2*sqrt_lower(F(1, m))+
                       2*sampling_cost(F(1), m, 1, 3, 3, 0))
    print("9    reoptimized fractional triangle, primal and dual, expected price scaling")


def calibration():
    # Rational bounds enclose exp(-1) using the alternating series remainder.
    lower = sum(F((-1)**i, factorial(i)) for i in range(20))
    upper = lower+F(1, factorial(20))
    n = 6
    fam = edges_as_sets([{0, 1}, {2, 3}, {4, 5}])
    for b in (2, 4, 6, 9):
        exact = miss_ie(fam, lambda j: sum((-1)**i*comb(len(j), i)*F(n-i, n)**b
                                           for i in range(len(j)+1)))
        # Poisson mean n and uniform draws give iid vertex selection 1-exp(-1).
        poisson_cdf_upper = upper**n*sum(F(n**i, factorial(i)) for i in range(b+1))
        assert exact*poisson_cdf_upper <= (1-(1-lower)**2)**3
    # Simultaneous trace sampling: sixth central moment versus counting bound.
    for m in (3, 8, 20, 50):
        for p in (F(1, 5), F(1, 2), F(3, 4)):
            moment = sum(comb(m, j)*p**j*(1-p)**(m-j)*(j-m*p)**6 for j in range(m+1))
            assert moment <= (1+2**6+3**6)*m**3
        # Source-relay-sink: exactly one nonintrinsic rectangle.
        n = 2*m+1
        assert F(m*m, n*(n-1)) == F(m, 2*(2*m+1))
        assert F(m*m, n*(n-1))*(1-F(1, n))**2 < F(1, 4)
    print("5-7  Poisson calibration, sixth moments and finite rare-relay densities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    spectral()
    orientation()
    witnesses()
    geodesics()
    spectral_bridge()
    calibration()
    rectangles_and_factors()
    regular_hidden()
    transport_checks()
    sample_games()
    optimized_game()
    print("Track A: all deterministic finite checks passed.")

