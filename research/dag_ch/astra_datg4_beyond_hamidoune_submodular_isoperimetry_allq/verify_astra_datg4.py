"""Finite exact regression checks for the directed isoperimetry chapter.

No randomness, external data, numerical LP solver or third-party modules.
These checks do not decide unrestricted CH.
"""
from fractions import Fraction as F
from itertools import combinations, product


def subsets(s):
    a = sorted(s)
    for k in range(len(a) + 1):
        yield from map(frozenset, combinations(a, k))


def vertices(g):
    return frozenset(range(len(g)))


def out(g, s):
    return frozenset().union(*(g[x] for x in s))


def rev(g):
    return [{i for i, row in enumerate(g) if j in row} for j in range(len(g))]


def ball(g, s, k):
    s = frozenset(s)
    for _ in range(k):
        s |= out(g, s)
    return s


def free(g, q):
    return all(x not in ball(g, g[x], q-1) for x in range(len(g)))


def mass(w, s):
    return sum(w[x] for x in s)


def power(n, d=1):
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]


def subst(g, parts):
    blocks, h = [], []
    for a in parts:
        k = len(h)
        blocks.append(set(range(k, k+len(a))))
        h.extend({j+k for j in row} for row in a)
    for i, b in enumerate(blocks):
        for x in b:
            h[x] |= out(blocks, g[i])
    return h, blocks


def add(g, arcs):
    h = [set(row) for row in g]
    for x, y in arcs:
        h[x].add(y)
    return h


def contract(g, s):
    blocks = [s] + [{x} for x in sorted(vertices(g)-s)]
    return [{j for j, b in enumerate(blocks) if i != j and out(g, a) & b}
            for i, a in enumerate(blocks)]


def kernel(g, w, x):
    """Enumerate the lattice independently of the split network."""
    v = vertices(g)
    s = v - rev(g)[x] - {x}
    best, least = sum(w)+1, v
    for a in subsets(s):
        u = a | {x}
        b = mass(w, out(g, u)-u)
        if b < best:
            least, best = u, b
        elif b == best:
            least &= u
    assert mass(w, out(g, least)-least) == best
    return best, least


def max_flow(edges, source, sink):
    cap = {}
    for u, v, c in edges:
        cap.setdefault(u, {}).setdefault(v, 0)
        cap.setdefault(v, {}).setdefault(u, 0)
        cap[u][v] += c
    value = 0
    while True:
        path = {source: None}
        queue = [source]
        for u in queue:
            for v, c in cap.get(u, {}).items():
                if c > 0 and v not in path:
                    path[v] = u
                    queue.append(v)
        if sink not in path:
            return value
        steps, v = [], sink
        while v != source:
            steps.append((path[v], v))
            v = path[v]
        d = min(cap[u][v] for u, v in steps)
        value += d
        for u, v in steps:
            cap[u][v] -= d
            cap[v][u] += d


def returns(g, w, x):
    e = [(2*i, 2*i+1, w[i]) for i in vertices(g)-{x}]
    e += [(2*i+1, 2*j, sum(w)+1) for i, row in enumerate(g) for j in sorted(row)]
    return max_flow(e, 2*x+1, 2*x)


def check_small():
    n = 4
    v = frozenset(range(n))
    sets = list(subsets(v))
    pairs = list(combinations(range(n), 2))
    w = [F(i+2, i+1) for i in range(n)]
    f = [F(-5, 2), F(4, 3), F(4, 3), F(1, 7)]
    levels = sorted(set(f))
    counts = [0]*5
    for a in product(range(3), repeat=len(pairs)):
        g = add([set() for _ in v], [(i, j) if k == 1 else (j, i)
                                    for (i, j), k in zip(pairs, a) if k])
        strong = all(ball(g, {x}, n-1) == v for x in v)
        for k in (1, 2, 3):
            b = {s: mass(w, ball(g, s, k)-s) for s in sets}
            assert min(b[s] for s in sets if s and s != v) == (min(w) if strong else 0)
            for s in sets:
                for x, y in combinations(sorted(v-s), 2):
                    slack = b[s | {x}]+b[s | {y}]-b[s]-b[s | {x, y}]
                    excess = (ball(g, s | {x}, k) & ball(g, s | {y}, k))-ball(g, s, k)
                    assert slack == mass(w, excess) >= 0
            base = [-z for z in w]
            for j in v:
                i = max(sorted(ball(rev(g), {j}, k)), key=f.__getitem__)
                base[i] += w[j]
            assert sum(base) == 0 and all(mass(base, s) <= b[s] for s in sets)
            coarea = sum((hi-lo)*b[frozenset(i for i in v if f[i] >= hi)]
                         for lo, hi in zip(levels, levels[1:]))
            assert sum(t*u for t, u in zip(f, base)) == coarea
        for x in v:
            c, _ = kernel(g, w, x)
            assert c == returns(g, w, x) == kernel(rev(g), w, x)[0]
        for q in range(2, 7):
            if not free(g, q):
                continue
            counts[q-2] += 1
            # Check safe insertion for both neighborhood orders.
            for a0 in (g, rev(g)):
                for x, y in product(v, repeat=2):
                    if x != y and a0[x] <= a0[y]:
                        assert free(add(a0, [(y, x)]), q)
            for s in sets:
                if len(s) < 2 or s == v:
                    continue
                convex = not ((out(g, s)-s) & ball(rev(g), s, q-1))
                assert free(contract(g, s), q) == convex
            if all(g):
                for x in v:
                    c = ball(g, {x}, q-1)
                    hit = [s for s in sets if all(g[y] & s for y in c)]
                    assert min(map(len, hit)) >= q
                    cells = bipartite_cells(g, c)
                    if cells:
                        assert matching_size(cells) == min(map(len, hit))
                    for s in hit:
                        if len(s) == q:
                            assert len(s-ball(g, {x}, q-1)) == 1
                            assert sum(len(g[y] & s) for y in s) == q-1
    assert counts == [3**6, 549, 543, 543, 543]
    print("Four labeled vertices, all orientations with omissions. QFree counts", counts)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    cols = tr(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def plus(a, b, c=1):
    return [[x+c*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def invdet(a):
    n = len(a)
    m = [list(map(F, u+v)) for u, v in zip(a, eye(n))]
    det = F(1)
    for i in range(n):
        k = next(k for k in range(i, n) if m[k][i])
        if k != i:
            m[k], m[i] = m[i], m[k]
            det = -det
        t = m[i][i]
        det *= t
        m[i] = [x/t for x in m[i]]
        for j in range(n):
            if j != i and (c := m[j][i]):
                m[j] = [x-c*y for x, y in zip(m[j], m[i])]
    return [row[n:] for row in m], det


def adj(g):
    return [[int(j in row) for j in range(len(g))] for row in g]


def score(g, q):
    return plus(eye(len(g)), adj(g), q)


def walk(g):
    p = [[F(int(i in s), len(s)) for i in range(len(g))] for s in g]
    assert all(sum(row) == 1 for row in p)
    return p


def stationary(p):
    n = len(p)
    z, _ = invdet(plus(plus(eye(n), p, -1), [[1]*n]*n))
    mu = mul([[1]*n], z)
    assert mul(mu, p) == mu and sum(mu[0]) == 1 and min(mu[0]) > 0
    return mu


def unequal_twins(q, bilateral):
    g = [{3} for _ in range(3)]
    g.extend({i+1} for i in range(3, q+1))
    g.append(set(range(q+2, q+5)))
    g.extend([{0, 1, 2}]*3 if bilateral else [{0}, {0, 1, 2}, {2}])
    return g


def rank_data(g, w, x):
    u = vertices(g)-x
    t = g[min(x)]
    rc, fc = {}, {}
    costs = {s: mass(w, ((out(g, s) | t) & u)-s) for s in subsets(u)}
    for y in subsets(x):
        options = [s for s in costs if not (out(g, s) & y)]
        rc[y] = min(costs[s] for s in options)
        fc[y] = frozenset.intersection(*(s for s in options if costs[s] == rc[y]))
    assert rc[frozenset()] == 0
    for y, z in product(rc, repeat=2):
        assert rc[y]+rc[z] >= rc[y & z]+rc[y | z]
        if y <= z:
            assert rc[y] <= rc[z] and fc[z] <= fc[y]
    for y in rc:
        for i in x-y:
            assert (rc[y | {i}] == rc[y]) == (i not in out(g, fc[y]))
    for i in x:
        y = frozenset({i})
        assert kernel(g, w, i) == (rc[y], y | fc[y] | (out(g, fc[y]) & x))
    for i, j in combinations(sorted(x), 2):
        a, b = kernel(g, w, i), kernel(g, w, j)
        c = rc[frozenset({i, j})]
        assert (a[1] < b[1]) == (c == a[0] > b[0])
        assert (b[1] < a[1]) == (c == b[0] > a[0])
    return rc


def update_matrices(g, h, q, arcs):
    n = len(g)
    l, d = invdet(score(g, q))
    lp, dp = invdet(score(h, q))
    assert all((l[i][j]-int(i == j)).numerator % (q**(q+1)) == 0
               for i in range(3) for j in range(3))
    assert all(l[i][j]-int(i == j) == l[0][j]-int(j == 0)
               for i in range(3) for j in range(n))
    a = [[l[0][j]-int(j == 0) for j in range(3)]]
    t = adj(add([set() for _ in range(3)], arcs))
    k_inv, dk = invdet(plus(eye(3), t, q))
    e = plus(eye(3), k_inv, -1)
    z = [[sum(row)] for row in e]
    delta = 1 + mul(a, z)[0][0]
    assert dp == d*dk*delta and (delta-1).numerator % (q**(q+2)) == 0
    core = plus(e, mul(mul(z, a), e), -1/delta)
    assert lp == plus(l, mul(mul([row[:3] for row in l], core), l[:3]), -1)
    if len(arcs) == 1:
        u, v = arcs[0]
        assert dp/d == 1+q*l[v][u]
        assert lp == plus(l, mul([[row[u]] for row in l], [l[v]]), -q*d/dp)
    if len(arcs) == 3:
        assert all(sum(lp[i]) == (1-q)*sum(lp[i+1]) for i in (0, 1))
    p, pp = walk(g), walk(h)
    mu = stationary(p)
    r = [[F(int((i, j) in arcs), len(h[i])) for j in range(n)] for i in range(n)]
    assert plus(eye(n), pp, -1) == mul(plus(eye(n), r, -1), plus(eye(n), p, -1))
    nu = mul(mu, invdet(plus(eye(n), r, -1))[0])
    assert [[x/sum(nu[0]) for x in nu[0]]] == stationary(pp)
    # Direct perturbation with the fundamental matrix, also for in-twins.
    for a, b in [(g, h), (rev(g), rev(h))]:
        p, pp = walk(a), walk(b)
        mu = stationary(p)
        z = invdet(plus(plus(eye(n), p, -1), mu*n))[0]
        assert mul(mu, invdet(plus(eye(n), mul(plus(pp, p, -1), z), -1))[0]) == stationary(pp)


def check_twins():
    x = frozenset(range(3))
    count = 0
    for q, full in product(range(2, 8), (False, True)):
        g = unequal_twins(q, full)
        w = [F(1, 2), F(2), F(3, 2)] + [10]*(q-1)+[1]*3
        assert free(g, q) and free(contract(g, x), q)
        r = rank_data(g, w, x)
        # Compute each rank independently as a minimum separator.
        for y in r:
            e = [(2*i, 2*i+1, w[i]) for i in vertices(g)-x]
            e += [("s", 2*i, sum(w)+1) for i in sorted(g[0])]
            for i in vertices(g)-x:
                e.extend((2*i+1, 2*j, sum(w)+1) for j in sorted(g[i]-x))
                if g[i] & y:
                    e.append((2*i+1, "t", sum(w)+1))
            assert r[y] == max_flow(e, "s", "t")
        assert r[x] == 3
        assert [r[frozenset({i})] for i in range(3)] == ([3]*3 if full else [2, 1, 2])
        base = [returns(g, w, i) for i in vertices(g)]
        for a in subsets(combinations(range(3), 2)):
            arcs = sorted(a)
            h = add(g, arcs)
            assert free(h, q)
            pred = rev(add([set() for _ in x], arcs))
            for i in vertices(g):
                new = returns(h, w, i)
                if full or i not in x:
                    assert new == base[i]
                if i in x:
                    assert new == min(r[y]+mass(w, out(pred, y)-y) for y in r if i in y)
                if q <= 5:
                    assert kernel(h, w, i)[0] == new
            for s in subsets(vertices(g)):
                if q > 4 and len(s) > 2:
                    continue
                extra = {j for i, j in arcs if i in s} - (s | out(g, s))
                assert out(h, s)-s == (out(g, s)-s) | extra
                if len(arcs) >= 2:
                    for k in range(1, q+1):
                        expected = ball(g, s, k)
                        internal = add([set() for _ in x], arcs)
                        for j in range(1, min(k, len(x)-1)+1):
                            expected |= ball(internal, ball(g, s, k-j) & x, j)
                        assert ball(h, s, k) == expected
            if len(arcs) in (1, 3):
                update_matrices(g, h, q, arcs)
            count += 1
    print("Twin rank, kernels and perturbed flows:", count, "DAG edits, 48 matrix checks")


def trace_parts(g, c):
    a = {frozenset(row & c) for row in rev(g)} - {frozenset()}
    return sorted((s for s in a if not any(s < b for b in a)), key=sorted)


def bipartite_cells(g, c):
    traces = trace_parts(g, c)
    color = {}
    for i in range(len(traces)):
        if i not in color:
            color[i] = 0
            queue = [i]
            for j in queue:
                for k in range(len(traces)):
                    if k == j or not (traces[j] & traces[k]):
                        continue
                    if k not in color:
                        color[k] = 1-color[j]
                        queue.append(k)
                    elif color[k] == color[j]:
                        return None
    cells = []
    for b in (0, 1):
        part = [a for i, a in enumerate(traces) if color[i] == b]
        part.extend(frozenset({x}) for x in sorted(c-frozenset().union(*part)))
        assert sum(map(len, part)) == len(c)
        cells.append(part)
    return cells


def matching_size(cells):
    a, b = cells
    e = [("s", (0, i), 1) for i in range(len(a))]
    e += [((1, j), "t", 1) for j in range(len(b))]
    e += [((0, i), (1, j), 1) for i, s in enumerate(a) for j, t in enumerate(b) if s & t]
    return max_flow(e, "s", "t")


def balanced(g, q, p):
    v = vertices(g)
    e = [(("x", i), "t", q*p[i]) for i in v]
    parts = []
    for i in range(len(g)):
        c = ball(g, {i}, q-1)
        a = trace_parts(g, c)
        assert sum(map(len, a)) == len(c)
        parts.append(a)
        e.append(("s", ("r", i), q*p[i]))
        for j, s in enumerate(a):
            e.append((("r", i), (i, j), p[i]))
            e.extend(((i, j), ("x", z), q+1) for z in sorted(s))
    val = max_flow(e, "s", "t")
    if len(g) <= 12:
        gap = max(q*mass(p, s)-sum(p[i]*min(q, sum(bool(t & s) for t in parts[i]))
                                    for i in v) for s in subsets(v))
        assert val == q-gap
    return val == q


def windmill(q, d):
    g = [set()]
    for k in (q+1, q+2):
        blocks = [[0]+list(range(len(g), len(g)+d-1))]
        g.extend(set() for _ in range(d-1))
        for _ in range(1, k):
            blocks.append(list(range(len(g), len(g)+d)))
            g.extend(set() for _ in range(d))
        for i, b in enumerate(blocks):
            for z in b:
                targets = blocks[(i+1) % k]
                g[z].update(targets if z else targets[:1] if k == q+1 else targets[1:])
    return g


def check_pack(g, q, r, coeff):
    assert sum(coeff.values()) == q and min(coeff.values()) > 0
    assert set(coeff) <= ball(g, {r}, q-1)
    loads = [sum(coeff[x] for x in coeff if y in g[x]) for y in range(len(g))]
    assert not loads[r] and max(loads) <= 1
    return loads


def fractional_example(q):
    # A chain, a directed cycle, a separate terminal for each pair of
    # cycle vertices, and one common path returning to the chain.
    b = q-2
    ring = list(range(b+1, b+q+2))
    g = [{i+1} for i in range(b)]+[set(ring)]
    g.extend([{ring[(i+1) % len(ring)]} for i in range(len(ring))])
    pairs = list(combinations(ring, 2))
    end = len(g)+len(pairs)
    for u, v in pairs:
        g[u].add(len(g))
        g[v].add(len(g))
        g.append({end})
    g.extend([{i+1} for i in range(end, end+q-1)]+[{0}])
    assert free(g, q)
    assert ball(g, {0}, q-1) == set(range(b+1)) | set(ring)
    assert all(g[u] & g[v] for u, v in combinations([b]+ring, 2))
    for r in range(len(g)):
        if r <= b:
            coeff = {i: 1 for i in range(r, b)}
            coeff.update({i: F(2, q+1) for i in ring})
            # r additional centers, beginning with one pair terminal.
            coeff.update({i: 1 for i in range(end-1, end-1+r)})
        else:
            coeff, i = {}, r
            for _ in range(q):
                coeff[i] = 1
                i = max(g[i])
        check_pack(g, q, r, coeff)


def check_packing():
    for q in range(2, 9):
        for d in range(1, 5):
            n = q*d+1
            g = power(n, d)
            assert free(g, q)
            ell = [[int((j-r) % n in range(0, q*d, d)) for j in range(n)] for r in range(n)]
            identity = [[int(i != j) for j in range(n)] for i in range(n)]
            assert mul(ell, adj(g)) == mul(adj(g), ell) == identity
            inverse, _ = invdet(adj(g))
            assert inverse == [[F(1, d)-x for x in row] for row in ell]
            for r in range(n):
                c = ball(g, {r}, q-1)
                order = sorted(c, key=lambda i: (i-r) % n)
                for a in trace_parts(g, c):
                    idx = [order.index(i) for i in a]
                    assert max(idx)-min(idx)+1 == len(a)
                rows = {(r+i*d) % n: 1 for i in range(q)}
                assert check_pack(g, q, r, rows) == [int(r != i) for i in range(n)]
                cells = bipartite_cells(g, c)
                if cells:
                    assert matching_size(cells) == q
            if d == 1:
                assert balanced(g, q, [F(1, n)]*n)
                assert not balanced(g, q, [F(1)]+[F(0)]*(n-1))
        g = windmill(q, 2)
        assert free(g, q) and all(len(row) == 2 for row in g)
        assert all(ball(g, {i}, len(g)) == vertices(g) for i in vertices(g))
        assert ball(g, {1}, len(g)) != ball([row-{0} for row in g], {1}, len(g)) | {0}
        for r in vertices(g):
            c = ball(g, {r}, q-1)
            cells = bipartite_cells(g, c)
            assert cells and matching_size(cells) >= q
        assert balanced(g, q, stationary(walk(g))[0])
        m = q+1
        h, blocks = subst(power(m), [power(m)]*m)
        assert free(h, q) and all(len(row) == q+2 for row in h)
        # Cover every eligible row by pricing block 1 at 1/m and blocks
        # 2,...,q at 1/(m+1), with price zero elsewhere.
        c = ball(h, {0}, q-1)
        assert not c & blocks[q]
        prices = [F(0)]*m+[F(1, m)]*m+[F(1, m+1)]*(m*(q-1))
        # A block-zero center sees all of block 1. Other eligible
        # centers also see a priced internal successor.
        assert all(mass(prices, h[i]) >= 1 for i in c)
        assert sum(prices) == 1+F((q-1)*m, m+1) < q
        if q >= 3:
            fractional_example(q)
    print("28 sharp powers, 7 windmills, 7 strict cover obstructions, 6 fractional-only roots")


def check_separated():
    for q, t, b in product(range(2, 9), (1, 2, 3), (2, 3)):
        n = q*t+1
        g, blocks = subst(power(n, t), [[set() for _ in range(b)]]*n)
        x = blocks[0]
        assert free(g, q) and len(g) == q*b*t+b and all(len(s) == b*t for s in g)
        assert all(g[i] == g[0] and rev(g)[i] == rev(g)[0] for i in x)
        loads = check_pack(g, q, 0, {j*t*b: 1 for j in range(q)})
        assert loads == [0]*b+[1]*(q*t*b)
        paths = [[0]+[(j+k*t)*b+i for k in range(q)]+[0]
                 for j in range(1, t+1) for i in range(b)]
        assert all(v in g[u] for path in paths for u, v in zip(path, path[1:]))
        assert sorted(y for path in paths for y in path[1:-1]) == list(range(b, n*b))
        assert returns(g, [1]*len(g), 0) == b*t
    print("42 equality examples with separated twin blocks above tight order")


def check_substitution():
    for q in range(2, 8):
        outer = power(q+1)
        parts = [power(q+1)] + [[set()] for _ in range(q)]
        g, blocks = subst(outer, parts)
        w = [1+(i % 4) for i in range(len(g))]
        a = [mass(w, b) for b in blocks]
        assert free(g, q)
        for i, b in enumerate(blocks):
            wi = [w[x] for x in sorted(b)]
            u, k = kernel(outer, a, i)
            for j, x in enumerate(sorted(b)):
                v, l = kernel(parts[i], wi, j)
                assert returns(g, w, x) == u+v
                if q <= 5:
                    assert kernel(g, w, x) == (u+v, out(blocks, k-{i}) |
                                              {sorted(b)[y] for y in l})
        m = q+1
        nested = subst(outer, [outer]*m)[0]
        h = power(m*m, q+2)
        b, _ = subst(outer, [nested]+[h]*q)
        assert len(b) == q*(m*m+q+2)+1 and all(len(row) == m*m+q+2 for row in b)
        # The two internal outgoing rows have different cycle structure.
        assert all((m+(j+1) % m) in nested[m+j] and m+j in nested[0] for j in range(m))
        assert all(i < j for i in h[0] for j in h[i] & h[0])
        # Full q-freeness is checked directly on each factor.
        assert free(h, q) and free(nested, q)
    print("6 weighted substitution and nontransitive tight tower tests")


def check_strict():
    # Outside QFree: exercise the perturbation on genuine weak/slack data
    # and check inverse positivity on a minimal short cycle.
    for q in range(2, 10):
        g = power(q+1)
        g[0].add(2)
        m = score(g, q)
        inv, _ = invdet(m)
        p = [sum(row) for row in tr(inv)]
        assert all(p)
        b = [1-sum(p)/p[0]]+[F(1)]*q
        z = mul(inv, tr([b]))
        eps = 1/(1+max(abs(i[0]) for i in z)+abs(b[0]))
        a = [[1+eps*i[0]] for i in z]
        assert min(a)[0] > 0 and sum(tr(a)[0]) == q+1
        assert min(mul(m, a))[0] > q+1 and not free(g, q)
        h = power(q)
        c = invdet(plus(score(h, q), [[1]*q for _ in range(q)], -1))[0]
        assert min(map(min, c)) >= 0 and all(c[i][j] > 0 for i in range(q) for j in range(q) if i != j)
        for u in subsets(vertices(h)):
            if 1 < len(u) < q:
                for t in [[int(x in u) for x in range(q)]]+eye(q):
                    w = tr(mul(c, tr([t])))[0]
                    assert mass(w, u)+q*mass(w, out(h, u)-u) > sum(w)+min(t[i] for i in u)
    print("8 deliberately non-QFree perturbation and inverse-cone controls")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_small()
    check_twins()
    check_packing()
    check_separated()
    check_substitution()
    check_strict()
    print("PASS (exact finite checks only)")

