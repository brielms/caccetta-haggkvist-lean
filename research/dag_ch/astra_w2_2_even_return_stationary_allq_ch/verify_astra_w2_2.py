"""Finite exact checks for the stationary return and matching report. No I/O."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd

ZERO = Q(0)
ONE = Q(1)


def ids(g):
    return range(len(g))


def compose(g, h):
    return [set().union(*(h[y] for y in row)) for row in g]


def union(*rels):
    return [set().union(*rows) for rows in zip(*rels)]


def transpose(g):
    r = [set() for _ in g]
    for x, row in enumerate(g):
        for y in row:
            r[y].add(x)
    return r


def powers(g, top):
    a = [{x} for x in ids(g)]
    out = [a]
    for _ in range(top):
        a = compose(a, g)
        out.append(a)
    return out


def returns(pw):
    return {j for j, a in enumerate(pw) if j and any(x in a[x] for x in ids(a))}


def circ(n, d):
    return [{(i + j) % n for j in range(1, d + 1)} for i in range(n)]


def mass(b, row):
    return sum((b[x] for x in row), ZERO)


def score(g, b, r):
    return min(b[x] + r * mass(b, g[x]) for x in ids(g))


def lift(g, w, r):
    n = len(g)
    fans = [set(g[x]) | {x+n} for x in ids(g)]
    a = fans + compose(g, fans)
    b = [r * t for t in w] + list(w)
    assert min(mass(b, row) for row in a) == score(g, w, r)
    return a, b


def stochastic(g, b):
    return [{y: Q(b[y], mass(b, row)) for y in row} for row in g]


def multiply(p, k):
    result = []
    for row in p:
        a = {}
        for y, u in row.items():
            for z, v in k[y].items():
                a[z] = a.get(z, ZERO) + u * v
        result.append(a)
    return result


def power(p, i):
    t = [{x: ONE} for x in ids(p)]
    for _ in range(i):
        t = multiply(t, p)
    return t


def solve(rows):
    # Unique solution of the augmented system, by exact elimination.
    a = [list(map(Q, row)) for row in rows]
    for j in ids(a):
        k = next(i for i in range(j, len(a)) if a[i][j])
        a[j], a[k] = a[k], a[j]
        u = a[j][j]
        a[j] = [v/u for v in a[j]]
        for i in ids(a):
            u = a[i][j]
            if i != j and u:
                a[i] = [v-u*w for v, w in zip(a[i], a[j])]
    return [row[-1] for row in a]


def stationary(p):
    a = [[p[x].get(y, ZERO) - int(x == y) for x in ids(p)] + [0]
         for y in ids(p)]
    a[-1] = [1] * (len(p)+1)
    return solve(a)


def law(p, g, b, d, mu):
    assert sum(mu) == 1 and min(mu) >= 0 and min(b) > 0 and d > 0
    col = [ZERO] * len(p)
    for x, row in enumerate(p):
        assert sum(row.values()) == 1 and row.keys() <= g[x]
        for y, t in row.items():
            assert isinstance(t, Q) and 0 <= d*t <= b[y]
            col[y] += mu[x] * t
    assert col == mu


def phi(g, mu):
    return sum(mu[x]*mass(mu, row) for x, row in enumerate(g))


def beta(mu, b, d):
    return d * sum(u*u/v for u, v in zip(mu, b))


def start(lft, t, b, d, mu):
    law(t, lft, b, d, mu)
    j = sum(mu[x]*mu[y]*(1-d*t[x].get(y, ZERO)/b[y])
            for x in ids(lft) for y in lft[x])
    assert j >= 0 and phi(lft, mu) == beta(mu, b, d) + j
    return j


def step(old, lft, right, t, k, b, d, mu):
    """Pointwise (1), including unused arcs, then (2)."""
    law(t, lft, b, d, mu)
    law(k, right, b, d, mu)
    new = union(lft, compose(compose(lft, old), right))
    rev = transpose(old)
    slacks = []
    loss = sum(mu[z]*mu[y]*d*v/b[y] for z in ids(k)
               for y, v in k[z].items() if y in rev[z])
    for x in ids(old):
        row = []
        for z in ids(old):
            u = rev[z]
            left = sum((v for y, v in k[z].items() if y in new[x]), ZERO)
            first = sum((v for y, v in t[x].items() if y in u), ZERO)
            ov = sum((v*d*k[z].get(y, ZERO)/b[y] for y, v in t[x].items()
                      if y not in u), ZERO)
            if first:
                assert right[z] <= new[x] and left == 1
                s = sum((v*(1-d*k[z].get(y, ZERO)/b[y])
                         for y, v in t[x].items() if y not in u), ZERO)
            else:
                s = sum((v for y, v in k[z].items()
                         if y in new[x] - lft[x]), ZERO)
                s += sum((v*(1-d*t[x].get(y, ZERO)/b[y])
                          for y, v in k[z].items() if y in lft[x]), ZERO)
            assert left == first + ov + s and s >= 0
            row.append(s)
        slacks.append(row)
    total = sum(mu[x]*mu[z]*slacks[x][z] for x in ids(old) for z in ids(old))
    assert phi(new, mu) == phi(old, mu) + beta(mu, b, d) - loss + total
    return new, total, loss, slacks


def first_return(g, y, z, ell, c, h):
    # Independent breadth-first search with a length residue, starting after c.
    frontier = {(y, c % ell)}
    seen = set(frontier)
    for length in range(c+1, ell*h+1):
        frontier = {(v, (r+1) % ell) for u, r in frontier for v in g[u]} - seen
        if (z, 0) in frontier:
            assert length % ell == 0
            return length // ell
        seen.update(frontier)
        if not frontier:
            break
    return h


def identity(g, b, d, p, mu, a, c, h):
    ell = a+c
    pw = powers(g, ell*h)
    lft, right = pw[a], pw[c]
    t, k = power(p, a), power(p, c)
    law(p, g, b, d, mu)
    j0 = start(lft, t, b, d, mu)
    rel = lft
    s = loss = ZERO
    local = [[ZERO]*len(g) for _ in g]
    for j in range(1, h):
        rel, gain, sub, loc = step(rel, lft, right, t, k, b, d, mu)
        assert rel == union(*(pw[a+i*ell] for i in range(j+1)))
        s += gain
        loss += sub
        for x in ids(g):
            for z in ids(g):
                local[x][z] += loc[x][z]
    tail = 1-phi(rel, mu)
    raw = ZERO
    costs = [[0]*len(g) for _ in g]
    for z in ids(g):
        for y in right[z]:
            length = first_return(g, y, z, ell, c, h)
            assert length == next((i for i in range(1, h) if z in pw[i*ell-c][y]), h)
            costs[z][y] = h-length
            raw += mu[z]*mu[y]*d*k[z].get(y, ZERO)*length/b[y]
    assert raw + loss == h*beta(mu, b, d)
    assert raw + j0 + s + tail == 1 and tail >= 0
    total = sum(b)
    energy = sum((mu[x]-Q(b[x], total))**2/b[x] for x in ids(b))
    assert Q(h*d, total) + h*d*energy - loss + j0 + s + tail == 1
    if c == 1 and all(v == 1 for v in b) and all(len(row) == d for row in g):
        for x in ids(g):
            for z in ids(g):
                local[x][z] += int(z not in rel[x])
        for v in ([1]*len(g), [x+1 for x in ids(g)]):
            prices = []
            for x in ids(g):
                price = ZERO
                for z in ids(g):
                    diff = (costs[x][z]+costs[z][x]-local[x][z]-local[z][x])/2
                    price += diff if x == z else max(ZERO, diff)*v[z]/v[x]
                prices.append(price)
            assert sum((h*d-prices[x])*mu[x]**2 for x in ids(g)) <= 1
            assert len(g) >= h*d-max(prices)
    return raw, j0, s, tail, costs


def split(g, b, d, p, mu, q):
    pw = powers(g, q)
    assert not returns(pw)
    m, k = (q+1)//2, q//2
    j = start(g, p, b, d, mu)
    rel = g
    odd = [(g, j)]
    for _ in range(1, m):
        rel, s, sub, _ = step(rel, g, g, p, p, b, d, mu)
        assert sub == 0
        odd.append((rel, odd[-1][1]+s))
    u, eu = odd[-1]
    pp = multiply(p, p)
    if k == 1:
        v = pw[2]
        ev = start(v, pp, b, d, mu)
    else:
        rel, ev = odd[k-2]
        v, s, sub, _ = step(rel, pw[2], g, pp, p, b, d, mu)
        assert sub == 0
        ev += s
    assert u == union(*pw[1::2]) and v == union(*pw[2::2])
    assert phi(u, mu) == m*beta(mu, b, d)+eu
    assert phi(v, mu) == k*beta(mu, b, d)+ev
    tr = transpose(u)
    overlap = [a & c for a, c in zip(v, tr)]
    empty = [set(ids(g)) - v[x] - tr[x] - {x} for x in ids(g)]
    h, z = phi(overlap, mu), phi(empty, mu)
    assert sum(t*t for t in mu) + q*beta(mu, b, d)+eu+ev+z-h == 1
    odd_returns = {i for i in returns(powers(g, 2*q-1)) if i % 2}
    assert bool(odd_returns) == any(overlap)
    if not odd_returns:
        assert sum(Q(t, t+q*d) for t in b) >= 1
    return eu, ev, z, h


def test_circulants():
    for q, d in [(3, 2), (3, 3), (4, 2), (5, 3), (6, 2), (7, 2)]:
        n = q*d+1
        g = circ(n, d)
        b = [1]*n
        mu = [Q(1, n)]*n
        p = stochastic(g, b)
        eu, ev, z, h = split(g, b, d, p, mu, q)
        eps = int(q % 2 == 0)
        assert n*eu == ((q+1)//2-1)*d and n*ev == (q//2)*d-1
        assert n*z == eps and n*h == (q-1)*d-1+eps
        if q == 3:
            assert ev+z < h == eu+ev+z
        for a, c in [(1, 1), (2, 1), (1, 2), (2, 2), (4, 1)]:
            identity(g, b, d, p, mu, a, c, q+1 if d == 2 else 3)
    for r in (4, 5, 6, 7):
        g = [{(2*(i//2+1)+j) % (2*r) for j in range(2)} for i in range(2*r)]
        b = [1]*(2*r)
        for ell in (2, 3, 4, 5, 6):
            out = identity(g, b, 2, stochastic(g, b), [Q(1, 2*r)]*(2*r),
                           ell-1, 1, r)
            assert out[0] == Q(1, gcd(r, ell))


def test_tilt():
    d = 2
    g = [{(2*(x//2+s)+j) % 16 for j in range(2)
          for s in ((1,) if x//2 % 2 else (1, 2))} for x in range(16)]
    assert not returns(powers(g, 3))
    b = [1]*16
    for u in (ZERO, Q(1, 3), Q(1, 2), Q(4, 5), ONE):
        p = []
        for x in ids(g):
            if x//2 % 2:
                p.append({y: Q(1, d) for y in g[x]})
            else:
                p.append({y: (u if (y//2-x//2) % 8 == 1 else 1-u)/d for y in g[x]})
        mu = [(u if x//2 % 2 else ONE)/(4*(1+u)*d) for x in ids(g)]
        raw, j, s, tail, costs = identity(g, b, d, p, mu, 1, 1, 4)
        sigma = sum(t*t for t in mu)
        naive = sum(mu[x]*mu[y]*(4-costs[x][y]) for x in ids(g) for y in g[x])
        assert naive/sigma == d*(6*u+2)/(1+u*u)
        assert raw/sigma == d*(3-(1-u)/(1+u*u))
        for y in ids(g):
            incoming = sum(mu[x]*p[x].get(y, ZERO)*costs[x][y] for x in ids(g))
            assert incoming == mu[y]*(1 if y//2 % 2 else 2-u)
        if u == 1:
            assert j == Q(1, 16) and raw/sigma == 3*d
        if u == 0:
            assert j == 0 and raw/sigma == 2*d
    # Nonconstant masses, spare row capacity, nonuniform law and a zero arc.
    g = circ(7, 2)
    b = [2, 7, 3, 6, 4, 8, 2]
    p = stochastic(g, b)
    p[0] = {1: ONE}
    mu = stationary(p)
    assert len(set(mu)) > 1
    for a, c, h in [(1, 1, 2), (2, 1, 4), (1, 3, 5), (3, 2, 3)]:
        out = identity(g, b, 2, p, mu, a, c, h)
        assert out[1] > 0 and out[2] > 0
    split(g, b, 2, p, mu, 3)
    w = [1, 4, 2, 1, 5, 4, 3]
    a, b = lift(g, w, 3)
    d = score(g, w, 3)
    p = stochastic(a, b)
    for i, j in [(1, 1), (2, 1), (1, 2)]:
        identity(a, b, d, p, stationary(p), i, j, 4)


def detours(q, last):
    c = q+2-q % 2
    g = circ(c, 1)
    for size in list(range(c+2, 2*c, 2)) + [last]:
        x = 0
        for _ in range(size-c):
            g[x].add(len(g))
            x = len(g)
            g.append(set())
        g[x].add(1)
    return g


def test_marks():
    for q in range(3, 10):
        k = q//2
        marks = list(range(0, 2*k+1, 2)) + list(range(2*k+3, 2*q+2, 2))
        assert len(marks) == q+1
        diffs = {y-x for x, y in combinations(marks, 2)}
        assert min(diffs) >= 2
        for last in (2*q+1, 2*q+3):
            g = detours(q, last)
            ret = returns(powers(g, 12*q))
            assert min(ret) == q+2-q % 2
            assert min(t for t in ret if t % 2) == last
            assert all(any(j*ell in ret for j in range(1, q+1)) for ell in range(2, 13))
            assert bool(ret & diffs) == (last == 2*q+1)
            w = [1+(2*x+q) % 5 for x in ids(g)]
            if q <= 6:
                p = stochastic(g, w)
                split(g, w, min(mass(w, row) for row in g), p, stationary(p), q)
            if last == 2*q+1:
                continue
            a, b = lift(g, w, q)
            assert returns(powers(a, 2*q+1)) == {t for t in ret if t <= 2*q+1}
            if q > 5:
                continue
            d = score(g, w, q)
            p = stochastic(a, b)
            mu = stationary(p)
            pw = powers(a, 2*q+1)
            gaps = [y-x for x, y in zip(marks, marks[1:])]
            rel = pw[gaps[0]-1]
            gain = start(rel, power(p, gaps[0]-1), b, d, mu)
            for i, gap in enumerate(gaps[1:], 2):
                rel, slack, loss, _ = step(rel, pw[gap-1], a, power(p, gap-1), p, b, d, mu)
                assert loss == 0
                assert rel == union(*(pw[marks[i]-marks[j]-1] for j in range(i)))
                gain += slack
            assert all(not (r & s) for r, s in zip(rel, transpose(a)))
            gain += start(a, p, b, d, mu)
            assert phi(rel, mu)+phi(a, mu) == (q+1)*beta(mu, b, d)+gain <= 1
            assert d <= sum(w)


def test_pentagons():
    points = list(product(range(7), repeat=3))
    ind = {v: x for x, v in enumerate(points)}
    g = [{ind[v[:i]+((v[i]+s) % 7,)+v[i+1:]] for i in range(3) for s in (1, 2)}
         for v in points]
    pw = powers(g, 5)
    assert returns(pw) == {4, 5}
    pred = transpose(g)
    backward = transpose(pw[3])
    for x, row in enumerate(g):
        assert len(row) == 6 and all(x in pw[3][y] and x in pw[4][y] for y in row)
        conflicts = pw[2][x] & backward[x]
        assert conflicts
        for z in conflicts:
            c, a = len(row & pred[z]), len(row & g[z])
            assert 1 <= c <= 2 and a <= 1 and 2*c+a <= len(row)


def connected(g, removed=()):
    allowed = set(ids(g)) - set(removed)
    for adj in (g, transpose(g)):
        done = set()
        todo = {min(allowed)}
        while todo:
            x = todo.pop()
            done.add(x)
            todo |= (adj[x] & allowed) - done
        if done != allowed:
            return False
    return True


def full_connectivity(g, d):
    return all(connected(g, cut) for cut in combinations(ids(g), d-1))


def prescribed(g, q):
    p = solve([[int(x == y)+q*int(y in g[x]) for x in ids(g)] + [1] for y in ids(g)])
    d = len(g[0])
    assert all(len(row) == d for row in g)
    assert sum(p) == Q(len(g), 1+q*d) and all(p)
    return p


def matching(g, p, perm):
    assert sorted(perm) == list(ids(g))
    deg = [ZERO] * len(g)
    for x, y in enumerate(perm):
        assert x != y and not g[x] & g[y]
        deg[x] += p[x]/2
        deg[y] += p[x]/2
    assert deg == p


def topo(g, subset):
    left = set(subset)
    ordered = []
    while left:
        y = next(x for x in sorted(left) if not (g[x] & left))
        ordered.append(y)
        left.remove(y)
    return ordered[::-1]


def classification(g, q):
    n, d = len(g), len(g[0])
    rev = transpose(g)
    assert n == q*d+1 and all(len(r) == d for r in g+rev)
    assert not returns(powers(g, q))
    for a in (g, rev):
        reach = [{x} for x in ids(g)]
        for j in range(1, q):
            reach = union(reach, compose(reach, a))
            assert all(len(row) == j*d+1 for row in reach)
        assert all(not row & pred for row, pred in zip(reach, transpose(a)))
        for row in a:
            assert len(topo(a, row)) == d
    k = {(x, y): len(g[x] & g[y]) for x in ids(g) for y in g[x]}
    for (x, y), label in k.items():
        assert label == len(rev[x] & rev[y])
        for z in g[x] & g[y]:
            assert label+k[y, z] >= d
    for x in ids(g):
        order = topo(g, g[x])
        for u in rev[x]:
            assert g[x] & g[u] == set(order[:k[u, x]])
        for j, v in enumerate(order, 1):
            assert k[x, v] == sum(k[u, x] >= j for u in rev[x])
    if max(k.values()):
        m = min(t for t in k.values() if t)
        assert m == 1 and max(k.values()) == d-m
        for lab in (0, d-m):
            a = [{y for y in row if k[x, y] == lab} for x, row in enumerate(g)]
            assert all(len(row) == m for row in a+transpose(a))
        f = [next(iter(row)) for row in a]
        for x, y in enumerate(f):
            for z in g[x]-{y}:
                assert z in g[y] and k[y, z] == k[x, z]+m
    else:
        assert d == 1
        f = [next(iter(row)) for row in g]
    order = [0]
    for _ in range(1, n):
        order.append(f[order[-1]])
    assert len(set(order)) == n and f[order[-1]] == 0
    perm = [None]*n
    for i, x in enumerate(order):
        assert g[x] == {order[(i+j) % n] for j in range(1, d+1)}
        perm[x] = order[(i+d) % n]
    p = prescribed(g, q)
    assert p == [Q(1, n)]*n
    matching(g, p, perm)


def small_regular():
    # All labeled 3-free 2-regular graphs on seven vertices with O(0)={1,2}.
    # Every isomorphism class has such a labeling.
    g = [set() for _ in range(7)]
    counts = [0, 0]
    indeg = [0]*7

    def visit(x):
        if x == 7:
            assert indeg == [2]*7 and not returns(powers(g, 3))
            counts[0] += 1
            if full_connectivity(g, 2):
                classification(g, 3)
                counts[1] += 1
            return
        choices = [y for y in ids(g) if x != y and indeg[y] < 2 and x not in g[y]
                   and all(x not in g[z] for z in g[y])]
        for a, b in (combinations(choices, 2) if x else [(1, 2)]):
            g[x] = {a, b}
            indeg[a] += 1
            indeg[b] += 1
            if all(indeg[y]+6-x-int(y > x) >= 2 for y in ids(g)):
                visit(x+1)
            indeg[a] -= 1
            indeg[b] -= 1
            g[x] = set()

    visit(0)
    assert counts == [48, 48]
    return tuple(counts)


def packing(g, q, perm, p):
    """Convert a permutation shipment to full-fan pairs, checking joint loads."""
    n = len(g)
    a, _ = lift(g, [1]*n, q)
    load = [ZERO]*(2*n)
    reward = ZERO
    for u, v in enumerate(perm):
        gamma = p[u]/2
        weight = (q+1)*gamma/2
        assert not a[u] & a[v]
        parts = [a[u], a[u], a[v], a[v]]
        for j, part in enumerate(parts):
            assert not part & parts[(j+2) % 4]
            for x in part:
                load[x] += weight
        reward += 4*weight
    assert reward == q+1 and all(q*load[x]+load[n+x] == q+1 for x in ids(g))


def test_substitution():
    for q, degree, inner_d in [(3, 1, 1), (3, 2, 1), (4, 1, 2)]:
        h = circ(q*degree+1, degree)
        b = q*inner_d+1
        inner = circ(b, inner_d)
        ph, pi = prescribed(h, q), prescribed(inner, q)
        g = [{i*b+y for y in inner[x]} | {j*b+y for j in h[i] for y in range(b)}
             for i in ids(h) for x in ids(inner)]
        p = prescribed(g, q)
        assert not returns(powers(g, q))
        assert p == [s*t for s in ph for t in pi]
        for x, r in enumerate(g):
            i = x//b
            for y, t in enumerate(g):
                j = y//b
                assert bool(r & t) == bool((h[i] | {i}) & (h[j] | {j}))
        perm = [(x+b*(degree+1)) % len(g) for x in ids(g)]
        matching(g, p, perm)
        packing(g, q, perm, p)


def test_matching():
    for q, d in [(3, 1), (3, 3), (3, 4), (4, 3), (5, 2), (7, 2)]:
        g = circ(q*d+1, d)
        assert full_connectivity(g, d)
        classification(g, q)
    for q in (3, 4, 5):
        r = q+1
        g = [{(x//r)*r+(x+1) % r} |
             {((x//r+1) % r)*r+j for j in range(r)} for x in range(r*r)]
        assert not returns(powers(g, q)) and not connected(g, range(r))
        matching(g, prescribed(g, q), [(x+2*r) % len(g) for x in ids(g)])
    # Exercise both padding constructions on a cyclic core violating q-freeness.
    # This tests their algebra only, without assuming a CH counterexample.
    g = circ(5, 2)
    padded = g+[{0, 1}, {0, 1}]
    p = prescribed(padded, 3)
    assert p[-2:] == [1, 1] and min(p) < 0
    clones = [{3*y+j for y in g[x//3] for j in range(3)} for x in range(15)]
    targets = {0, 1, 3, 6, 9, 12}
    aug = clones+[targets]*4
    assert len(aug) == 3*6+1 and all(len(row) == 6 and row & targets for row in aug)
    return small_regular()


def test_layers():
    for q, n in [(3, 8), (5, 8), (8, 12), (10, 12)]:
        # A_i=i and B_i=n+i. Work on the actual graph including all shortcuts.
        g = [{n+(i+1) % n} for i in range(n)]
        g += [{(i+1) % n, n+(i+1) % n} for i in range(n)]
        g[n].add(n+2)
        assert connected(g) and returns(powers(g, n)) == {n-1, n}
        centers = [{j for j in range(n) if (j+1) % 4 == i} for i in range(4)]
        targets = [{n+j for j in range(n) if j % 4 == i} for i in range(4)]
        for i in range(4):
            assert all(g[v] <= targets[i] for v in centers[i])
            assert all(g[x] & centers[(i+2) % 4] for x in targets[i])
            assert g[i] == {n+i+1}
        assert {n+1, n+2} <= g[n] and n+2 in g[n+1]
        h = 1+q//4
        m = 4*h
        w = [1+(i*i+3*i) % 7 for i in ids(g)]
        for r in (m-1, m, Q(5, 2)):
            a, b = lift(g, w, r)
            d = score(g, w, r)
            rr = compose(a, a)
            shores = [targets[i] | {x+len(g) for x in centers[i]} for i in range(4)]
            for i in (0, 1):
                xset, yset = shores[i], shores[i+2]
                vertices = sorted(xset | yset)
                label = {x: j for j, x in enumerate(vertices)}
                cross = []
                for x in vertices:
                    j = i+2 if x in xset else i
                    row = rr[x] & shores[j]
                    assert any(a[c] <= row for c in centers[j])
                    assert mass(b, row) >= d
                    cross.append({label[y] for y in row})
                assert not returns(powers(cross, 2*(h-1)))
                assert mass(b, vertices) >= 2*h*d
            assert m*d <= r*sum(w[n:])+sum(w[:n])
            if r == m:
                assert d <= sum(w)
    # Partial control of fibers over a four-cycle, q=3.
    g = [{(2*(i//2+1)+j) % 8 for j in range(2)} if i % 2 == 0
         else {i-1, (i+2) % 8} for i in range(8)]
    assert not returns(powers(g, 3))
    for w in product((0, 1, 3), repeat=8):
        totals = [w[x]+w[x+1] for x in range(0, 8, 2)]
        assert score(g, w, 3) <= score(circ(4, 1), totals, 3) <= sum(w)


def test_branch_credit():
    for t in (1, 2, 3):
        g = [{t*((x//t+j) % 8)+i for i in range(t) for j in (1, 2)}
             for x in range(8*t)]
        assert returns(powers(g, 6)) == {4, 5, 6}
        b, d = [1]*len(g), 2*t
        p, mu = stochastic(g, b), [Q(1, len(g))]*len(g)
        costs = identity(g, b, d, p, mu, 1, 1, 4)[-1]
        rel = g
        for _ in range(2):
            rel, _, _, s = step(rel, g, g, p, p, b, d, mu)
            assert all(s[x][z] == Q(1, 2) for x in ids(g) for z in g[x])
        before, after = [], []
        for x in ids(g):
            assert all(costs[x][z] == (z//t-x//t) % 8 for z in g[x])
            charges = [costs[x][z]+costs[z][x] for z in ids(g)]
            before.append(Q(sum(charges), 2))
            after.append(Q(sum(max(0, c-1) for c in charges), 2))
        assert 4*d-max(before) == 5*t < 3*d < 7*t == 4*d-max(after)


def test_omissions():
    for q in (3, 4, 6, 8):
        m = 4*(1+q//4)
        n = m*q
        core = set(range(n))
        cell = [set(range(j*q, (j+1)*q)) for j in range(m)]
        g = [cell[(x//q+1) % m] | {n+x} for x in range(n)]
        g += [cell[(x//q+1) % m] for x in range(n)]
        assert returns(powers(g, m+1)) == {m, m+1}
        y = [set().union(*cell[i::4]) for i in range(4)]
        c = [y[i-1] for i in range(4)]
        w = [1+(3*x*x+x) % 13 for x in ids(g)]
        a, b = lift(g, w, q)
        rel = compose(a, a)
        shores = [y[i] | {v+len(g) for v in c[i]} for i in range(4)]
        eta = 0
        for i in range(4):
            for v in c[i]:
                assert g[v] & y[i] and g[v]-y[i] == {n+v}
                assert g[n+v] <= g[v]
            for x in y[i]:
                dest = (i+2) % 4
                candidates = g[x] & c[dest]
                assert len(candidates) == q
                omitted = [g[v]-y[dest] for v in candidates]
                sites = set().union(*omitted)
                assert not sites & core and sum(map(len, omitted)) == len(sites) == q
                eta = max(eta, min(mass(w, row) for row in omitted))
        d = score(g, w, q)
        for i in range(4):
            for x in shores[i]:
                assert mass(b, rel[x] & shores[(i+2) % 4]) >= d-q*eta
        assert q*eta <= sum(w[n:])
        assert m*(d-q*eta) <= (q+1)*sum(w[:n])
        assert d <= sum(w)


def main():
    test_tilt()
    test_circulants()
    test_marks()
    test_pentagons()
    counts = test_matching()
    test_substitution()
    test_layers()
    test_branch_credit()
    test_omissions()
    print("PASS | exact int/Fraction | seven-vertex normalized regular cases", counts)


if __name__ == "__main__":
    main()

