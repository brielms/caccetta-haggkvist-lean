#!/usr/bin/env python3
"""Exact finite certificates for DATG 41. Run with -B -W error (without -O)."""
from fractions import Fraction as Q
from itertools import combinations
from resource import RUSAGE_SELF, getrusage
from time import monotonic_ns

if not __debug__:
    raise RuntimeError("Verification needs assertions enabled")

ZERO, ONE = Q(0), Q(1)


def mat(n, m=None):
    return [[ZERO] * (n if m is None else m) for _ in range(n)]


def diag(v):
    a = mat(len(v))
    for i, x in enumerate(v):
        a[i][i] = Q(x)
    return a


def eye(n):
    return diag([1] * n)


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def tp(a):
    return list(map(list, zip(*a)))


def part(a, ii, jj):
    return [[a[i][j] for j in jj] for i in ii]


def plus(a, b, c=1):
    assert len(a) == len(b) and len(a[0]) == len(b[0])
    return [[x+c*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def sub(a, b):
    return plus(a, b, -1)


def scale(a, c):
    return [[x*c for x in row] for row in a]


def dot(v, w):
    assert len(v) == len(w)
    return sum((x*y for x, y in zip(v, w) if x and y), ZERO)


def mv(a, v):
    return [dot(row, v) for row in a]


def mm(*factors):
    a = factors[0]
    for b in factors[1:]:
        assert len(a[0]) == len(b)
        c = mat(len(a), len(b[0]))
        sparse = [[(j, x) for j, x in enumerate(row) if x] for row in b]
        for row, out in zip(a, c):
            for k, x in enumerate(row):
                if x:
                    for j, y in sparse[k]:
                        out[j] += x*y
        a = c
    return a


def eliminate(a, rhs=None):
    """Gauss-Jordan with an optional multi-column RHS and determinant."""
    n = len(a)
    rows = [list(map(Q, r)) + ([] if rhs is None else list(map(Q, rhs[i])))
            for i, r in enumerate(a)]
    det = ONE
    for j in range(n):
        i = next((k for k in range(j, n) if rows[k][j]), None)
        if i is None:
            assert rhs is None
            return ZERO, []
        if i != j:
            rows[j], rows[i] = rows[i], rows[j]
            det = -det
        pivot = rows[j][j]
        det *= pivot
        rows[j] = [x/pivot for x in rows[j]]
        active = [(k, x) for k, x in enumerate(rows[j]) if x]
        for i in (range(n) if rhs is not None else range(j+1, n)):
            if i != j and (t := rows[i][j]):
                for k, x in active:
                    rows[i][k] -= t*x
    return det, [row[n:] for row in rows]


def inv(a):
    return eliminate(a, eye(len(a)))[1]


def det(a):
    return eliminate(a)[0]


def solve(a, v):
    return [r[0] for r in eliminate(a, [[x] for x in v])[1]]


def normalize(v):
    s = sum(v)
    assert s > 0 and min(v) >= 0
    return [Q(x, s) for x in v]


def stationary(p):
    n = len(p)
    assert all(sum(r) == 1 and min(r) >= 0 for r in p)
    a = tp(sub(eye(n), p))
    a[-1] = [ONE]*n
    pi = solve(a, [0]*(n-1)+[1])
    assert min(pi) > 0 and mm([pi], p) == [pi]
    return pi


def reverse(p, pi):
    return [[pi[j]*p[j][i]/pi[i] for j in range(len(p))] for i in range(len(p))]


def green(p):
    n = len(p)
    pi = stationary(p)
    proj = [pi]*n
    t = sub(eye(n), p)
    z = inv(plus(t, proj))
    g = sub(z, proj)
    assert mm(t, g) == mm(g, t) == sub(eye(n), proj)
    assert mm([pi], g) == [[ZERO]*n] and all(sum(r) == 0 for r in g)
    return pi, z, g


def support(p):
    return [{j for j, x in enumerate(row) if x} for row in p]


def qfree(adj, q):
    for x in range(len(adj)):
        reach = {x}
        for _ in range(q):
            reach = set().union(*(adj[u] for u in reach))
            assert x not in reach
        seen, todo = {x}, [x]
        while todo:
            for u in adj[todo.pop()] - seen:
                seen.add(u)
                todo.append(u)
        assert len(seen) == len(adj)


def pairform(a):
    return [[a[i][i]+a[j][j]-a[i][j]-a[j][i] for j in range(len(a))]
            for i in range(len(a))]


def center(n):
    return sub(eye(n), [[Q(1, n)]*n]*n)


class Walk:
    def __init__(self, p, q, killed=True):
        n = len(p)
        self.p, self.n, self.q = p, n, q
        self.adj = support(p)
        qfree(self.adj, q)
        self.pi, self.z, self.g = pi, z, g = green(p)
        self.rev = reverse(p, pi)
        self.b = mm(diag(pi), sub(eye(n), p))
        self.h = h = [[(z[j][j]-z[i][j])/pi[j] for j in range(n)] for i in range(n)]
        self.c = c = plus(h, tp(h))
        self.k = k = tr(g)
        self.var = var = [(2*g[i][i]-1+pi[i])/pi[i]**2 for i in range(n)]
        assert min(var) >= 0 and 2*k == n-1+dot(var, [x*x for x in pi])
        assert 2*k >= n-1 >= q and (2*k == n-1) == all(len(x) == 1 for x in self.adj)
        assert mv(h, pi) == [k]*n and tr(z) == k+1
        assert sum(pi[i]*pi[j]*c[i][j] for i in range(n) for j in range(i)) == k
        assert sum(pi[i]*p[i][j]*h[j][i] for i in range(n) for j in self.adj[i]) == n-1
        for i in range(n):
            assert pi[i]*(1+dot(p[i], [row[i] for row in h])) == 1
            assert all(h[j][i] >= q and z[i][i]-z[j][i] >= q*pi[i] for j in self.adj[i])
            assert all(i == j or c[i][j] >= q+1 for j in range(n))
            if killed:
                # Independent first and second moment solves with target i removed.
                w = [j for j in range(n) if j != i]
                d = inv(sub(eye(n-1), part(p, w, w)))
                first = list(map(sum, d))
                assert first == [h[j][i] for j in w]
                second = mv(d, [2*x-1 for x in first])
                assert 1+dot([p[i][j] for j in w], [2*x+y for x, y in zip(first, second)]) == (
                    var[i]+1/pi[i]**2)
        f = center(n)
        self.flux = mm(f, g, diag([1/x for x in pi]), f)
        assert mm(self.b, self.flux) == mm(self.flux, self.b) == f
        assert pairform(self.flux) == c
        for a in (self.flux, g):
            assert sum(map(sum, pairform(a))) == 2*n*tr(a)

    def reconstruct(self):
        n, h = self.n, self.h
        pi = normalize(solve(h, [1]*n))
        assert pi == self.pi
        t = mm(sub([[ONE]*n]*n, diag([1/x for x in pi])), inv(h))
        assert sub(eye(n), t) == self.p
        zi = inv(self.z)
        assert [zi[i][i]-1 for i in range(n)] == pi
        assert sub(zi, [pi]*n) == t
        # Reconstruct independently from commutes and oriented triangle sums.
        tri = mat(n)
        for i, j in combinations(range(1, n), 2):
            tri[i][j] = h[0][i]+h[i][j]+h[j][0]-h[0][j]-h[j][i]-h[i][0]
            tri[j][i] = -tri[i][j]
        f = center(n)
        d = scale(mm(f, plus(self.c, tri), f), Q(-1, 2))
        assert d == self.flux
        constants = sub(eye(n), f)
        b = sub(inv(plus(d, constants)), constants)
        assert b == self.b
        assert sub(eye(n), mm(diag([1/b[i][i] for i in range(n)]), b)) == self.p


def harmonic(p, u, v):
    assert u and v and u.isdisjoint(v)
    w = sorted(set(range(len(p)))-u-v)
    h = [Q(i in u) for i in range(len(p))]
    if w:
        vals = solve(sub(eye(len(w)), part(p, w, w)),
                     [sum(p[i][j] for j in u) for i in w])
        for i, x in zip(w, vals):
            h[i] = x
    assert all(0 <= x <= 1 for x in h)
    assert all(dot(p[i], h) == h[i] for i in w)
    return h


def cap(walk, u, v, flows=False):
    p, pi, b, n = walk.p, walk.pi, walk.b, walk.n
    h, hs = harmonic(p, u, v), harmonic(walk.rev, u, v)
    bh = mv(b, h)
    c = sum(bh[i] for i in u)
    assert c > 0 and c == dot(h, bh) == dot(hs, bh) == dot(hs, mv(b, hs))
    assert c == sum(pi[i]*(1-dot(p[i], h)) for i in u)
    assert c == sum(mv(tp(b), hs)[i] for i in u)
    if len(u) == len(v) == 1:
        i, j = next(iter(u)), next(iter(v))
        assert c*walk.c[i][j] == 1
        a = walk.flux
        assert h == [c*(a[k][i]-a[k][j]-a[j][i]+a[j][j]) for k in range(n)]
    if flows:
        # The two minimizing flows in (6), using one orientation per edge.
        for unit in (0, 1):
            f = [(y+(1-2*unit)*x)/(2*(c if unit else 1)) for x, y in zip(h, hs)]
            div, energy = [ZERO]*n, ZERO
            for i, j in combinations(range(n), 2):
                a, d = pi[i]*p[i][j], pi[j]*p[j][i]
                if not (a or d):
                    continue
                s = (a+d)/2
                current = a*f[i]-d*f[j]
                phi = current + (1/c if unit else -1)*s*(h[i]-h[j])
                div[i] += phi
                div[j] -= phi
                energy += (current-phi)**2/s
            assert all(not div[i] for i in range(n) if i not in u | v)
            assert sum(div[i] for i in u) == unit
            assert energy == (1/c if unit else c)
    return c, h, hs


def skew_test(walk, u, v):
    b, n = walk.b, walk.n
    s = scale(plus(b, tp(b)), Q(1, 2))
    j = sub(b, s)
    w = sorted(set(range(n))-u-v)
    assert w
    h0 = harmonic(scale(plus(walk.p, walk.rev), Q(1, 2)), u, v)
    c0 = dot(h0, mv(s, h0))
    y = [mv(j, h0)[i] for i in w]
    last = None
    for t in (ZERO, Q(1, 3), ONE, -ONE):
        p = plus(scale(walk.p, (1+t)/2), walk.rev, (1-t)/2)
        h = harmonic(p, u, v)
        # Equivalent to (7) without extracting square roots.
        delta = solve(part(plus(s, j, t), w, w), [-t*x for x in y])
        assert delta == [h[i]-h0[i] for i in w]
        value = dot(h, mv(s, h))
        assert value == c0+dot(delta, mv(part(s, w, w), delta))
        if last is not None:
            assert value >= last
        last = value
    assert last == cap(walk, u, v, True)[0]
    assert (last == c0) == (not any(y))
    return last, c0


def lyapunov(walk, normal=False):
    n = walk.n
    f, t = center(n), sub(eye(n), walk.p)
    u = sub(eye(n), f)
    a = plus(mm(f, t, f), u)
    if normal:
        assert mm(a, tp(a)) == mm(tp(a), a)
        x = sub(inv(scale(plus(a, tp(a)), Q(1, 2))), u)
    else:
        # Symmetric unknowns, one equation per unordered pair including diagonal.
        pairs = [(i, j) for i in range(n) for j in range(i, n)]
        index = {ij: k for k, ij in enumerate(pairs)}
        lhs = mat(len(pairs))
        for row, (i, j) in zip(lhs, pairs):
            for k in range(n):
                row[index[tuple(sorted((k, j)))]] += a[i][k]
                row[index[tuple(sorted((i, k)))]] += a[j][k]
        sol = solve(lhs, [2*f[i][j] for i, j in pairs])
        x = mat(n)
        for (i, j), val in zip(pairs, sol):
            x[i][j] = x[j][i] = val
    assert plus(mm(a, x), mm(x, tp(a))) == scale(f, 2)
    assert x == tp(x) and all(sum(row) == 0 for row in x)
    assert sum(map(sum, pairform(x))) == 2*n*tr(x) > 2*n*walk.k
    return x


def packing(rows, caps):
    """Maximize sum of nonnegative row masses subject to coordinate capacities.

    A primal slack basis is feasible. Bland pivots give the dual cover as
    the final prices of the slacks. Both inequalities are checked afterwards.
    """
    m, n = len(caps), len(rows)
    assert n and all(len(r) == m and min(r) >= 0 and any(r) for r in rows)
    assert min(caps) >= 0
    a = [list(map(Q, r))+e+[Q(c)] for r, e, c in zip(tp(rows), eye(m), caps)]
    cost = [-ONE]*n+[ZERO]*(m+1)
    base = list(range(n, n+m))
    while True:
        j = next((k for k, x in enumerate(cost[:-1]) if x < 0), None)
        if j is None:
            break
        i = min((r for r in range(m) if a[r][j] > 0),
                key=lambda r: (a[r][-1]/a[r][j], base[r]))
        base[i] = j
        a[i] = [x/a[i][j] for x in a[i]]
        active = [(k, x) for k, x in enumerate(a[i]) if x]
        for r in a+[cost]:
            if r is not a[i] and (v := r[j]):
                for k, x in active:
                    r[k] -= v*x
    b, cover = [ZERO]*n, cost[n:-1]
    for i, j in enumerate(base):
        if j < n:
            b[j] = a[i][-1]
    assert min(b) >= 0 and min(cover) >= 0 and min(mv(rows, cover)) >= 1
    assert all(x <= y for x, y in zip(mm([b], rows)[0], caps))
    assert cost[-1] == sum(b) == dot(cover, caps)
    return b, cover


def score(adj, q):
    return [[Q(i == j)+q*Q(j in nbrs) for j in range(len(adj))] for i, nbrs in enumerate(adj)]


def saddle(adj, q, row, col):
    a = score(adj, q)
    r, w = normalize(row), normalize(col)
    lo, hi = min(mv(a, w)), max(mm([r], a)[0])
    assert lo == hi == dot(r, mv(a, w))
    return lo


def game(adj, q):
    r, w = packing(score(adj, q), [1]*len(adj))
    return saddle(adj, q, r, w)


def interval(n, d):
    p = mat(n)
    for i in range(n):
        for j in range(1, d+1):
            p[i][(i+j) % n] = Q(1, d)
    return p


def fourier(p):
    """Evaluate the nontrivial root sums in Q[X]/(1+X+...+X^(n-1)).

    Invert 1-sum a_j X^j in this quotient and use sum_{k!=0} zeta^(ik).
    """
    n = len(p)
    f = sub(eye(n), p)[0]
    cols = []
    for j in range(n-1):
        shifted = f[-j:]+f[:-j]
        cols.append([x-shifted[-1] for x in shifted[:-1]])
    coeff = solve(tp(cols), [1]+[0]*(n-2))+[ZERO]
    return [x-sum(coeff)/n for x in coeff]


def small_degree_formula(w, d):
    # Multiplication by X in Q[X]/sum_{j<d}(j+1)X^j.
    # Traces evaluate root sums exactly in degree d-1.
    n = w.n
    if d == 1:
        assert w.h[0] == list(range(n)) and w.k == Q(n-1, 2)
        return
    a = mat(d-1)
    for j in range(d-2):
        a[j+1][j] = ONE
    for j in range(d-1):
        a[j][-1] = -Q(j+1, d)
    powers = [eye(d-1)]
    for _ in range(n):
        powers.append(mm(powers[-1], a))
    den = inv(sub(powers[0], powers[n]))
    assert w.k == (n-1+n*tr(den)-Q(2*(d-1), 3))/(d+1)
    for j in range(n):
        value = (2*j+n*tr(mm(sub(powers[0], powers[j]), den)))/(d+1)
        assert value == w.h[0][j] and w.z[0][j] == (1+w.k-value)/n


def interval_tests(q, d):
    n = q*d+1
    p = interval(n, d)
    w = Walk(p, q, killed=n <= 12)
    pi = [Q(1, n)]*n
    assert w.pi == pi
    small_degree_formula(w, d)
    z = fourier(p)
    assert w.k == n*z[0]
    gy = fourier(scale(plus(p, tp(p)), Q(1, 2)))
    x = lyapunov(w, normal=True)
    for i in range(n):
        for j in range(n):
            assert z[(j-i) % n] == w.g[i][j]
            assert w.h[i][j] == n*(z[0]-z[(j-i) % n])
            assert x[i][j] == gy[(j-i) % n]
            assert w.flux[i][i]+w.flux[j][j]-2*w.flux[i][j] == 2*w.h[i][j]
    assert tr(w.flux) == n*w.k
    assert saddle(w.adj, q, pi, pi) == 1
    assert saddle(support(interval(n, 1)), q, pi, pi) == Q(q+1, n)
    assert cap(w, {0}, w.adj[0], True)[0] == pi[0]
    for j in range(1, n):
        cap(w, {0}, {j}, j == 1)
    for r in range(1, q):
        for s in range(1, q-r+1):
            u = set(range(1, r*d+1))
            v = set(range(n-s*d, n))
            assert cap(w, u, v)[0] == Q(d+1, 2*n)
    c, c0 = skew_test(w, {0}, {n//2})
    if d == 1:
        j = n//2
        assert w.k == Q(q, 2) and c/c0 == Q(2*j*(n-j), n)
    if n <= 10:
        w.reconstruct()
    # Uniformly translated shortest cycles give the vertex blocking witness.
    points = [j*d for j in range(q+1)]
    assert len(set(points)) == q+1 and all(
        points[(i+1) % (q+1)] in w.adj[u] for i, u in enumerate(points))
    for power in (1, 2, 5):
        rho = Q(1, q+1)
        mult = rho**(power-1)/(q+1)
        assert n*mult == n*rho**power
        assert all(sum(mult for j in range(n) if (i-j) % n in points) == rho**(power-1)
                   for i in range(n))


def words(n, d, length=None):
    """All one-turn count vectors, optionally only those of a fixed length."""
    def visit(j, remain, count):
        if remain < 0 or (count is not None and not count <= remain <= j*count):
            return
        if j == 1:
            yield [remain]
            return
        for x in range(remain//j+1):
            for row in visit(j-1, remain-j*x, None if count is None else count-x):
                yield row+[x]
    return list(visit(d, n, length))


def arc_mod(q, d, power, b=0):
    n, g = q*d+1, q+1
    rho = [Q(j+b, n+g*b) for j in range(1, d+1)]
    loads = [x**(power-1) for x in rho]
    mean = dot(range(1, d+1), normalize(loads))
    assert (mean == Q(n, g) if b else mean <= Q(n, g))
    if b:
        assert dot(range(1, d+1), normalize([j**(power-1) for j in range(1, d+1)])) > mean
    rows = words(n, d, g if b else None)
    assert all(sum(row) >= g and dot(row, rho) == 1 for row in rows)
    pack, _ = packing(rows, loads)
    assert mm([pack], rows) == [loads]
    # Each selected word carries its multiplier on every translate.
    assert n*sum(pack) == n*sum(x**power for x in rho)
    if power == 1:
        assert n*sum(pack) == Q(d*(d+1), 2)
    if power == 2:
        assert n*sum(pack) == Q(d*(d+1)*(2*d+1), 6*n)


def high_binary(q):
    # p=2q+1, t^(p-1)=q. Clear the common density denominator 1+qt.
    # 1<t<2, so step costs (1,t) are an affine function with positive intercept.
    assert 1 < q < 2**(2*q)
    row = words(2*q+1, 2, q+1)
    assert row == [[1, q]]
    assert mm([[ONE]], row)[0] == [1, q]  # exact (p-1)-st powers
    # The two endpoint checks certify the affine inequality throughout [1,2].
    for a, b in words(2*q+1, 2):
        assert a+2*b == 1+2*q and a+b >= 1+q


def check_coupling_arithmetic():
    # For every suffix in this range verify existence directly by rational LP.
    for q in range(2, 8):
        for d in range(2, 7):
            n = q*d+1
            for i in range(1, d+1):
                mean = Q(d+i, 2)
                if mean > Q(n, q+1):
                    continue
                c = n/mean
                k = c.numerator//c.denominator
                rows = [r[i-1:] for r in words(n, d)
                        if not any(r[:i-1]) and sum(r) in {k, k+1}]
                loads = [c/(d-i+1)]*(d-i+1)
                pack, _ = packing(rows, loads)
                assert sum(pack) == 1 and mm([pack], rows) == [loads]
    # Uniform margins in the equal-sum lemma, including odd numbers of groups.
    for m in range(3, 9):
        for d in range(1, 7):
            for a in range(d+1):
                for b in range(a+1, d+1):
                    if not m*a <= 2*d <= m*b:
                        continue
                    t = Q(2*d-m*a, m*(b-a))
                    caps = [m*((1-t)*Q(j <= a, a+1)+t*Q(j <= b, b+1)) for j in range(d+1)]
                    rows = words(d+m, d+1, m)
                    pack, _ = packing(rows, caps)
                    assert sum(pack) == 1 and mm([pack], rows) == [caps]


def blockdiag(blocks):
    n = sum(map(len, blocks))
    out, cells, start = mat(n), [], 0
    for b in blocks:
        cell = list(range(start, start+len(b)))
        cells.append(cell)
        for i, row in zip(cell, b):
            out[i][start:start+len(b)] = row
        start += len(b)
    return out, cells


def reduced(k0, u, v, s, cells):
    n, m = len(k0), len(v)
    d, determinant = mat(n), ONE
    for cell in cells:
        if not cell:
            continue
        block = sub(scale(eye(len(cell)), 1+s), part(k0, cell, cell))
        factor, inverse = eliminate(block, eye(len(cell)))
        determinant *= factor
        for i, row in zip(cell, inverse):
            for j, x in zip(cell, row):
                d[i][j] = x
    e = sub(eye(m), mm(v, d, u))
    return plus(d, mm(d, u, inv(e), v, d)), determinant*det(e)


def lagrange_low(i, n):
    # First three coefficients of the i-th cardinal polynomial at 1,...,n+1.
    a, b, c = ONE, ZERO, ZERO
    for j in range(1, n+2):
        if j != i:
            a, b, c = -j*a/(i-j), (a-j*b)/(i-j), (b-j*c)/(i-j)
    return a, b, c


def resolvent_check(w, k0, u, v, cells):
    n = w.n
    n0, n1, f0, f1, f2 = mat(n), mat(n), ZERO, ZERO, ZERO
    for s in range(1, n+2):
        res, f = reduced(k0, u, v, s, cells)
        a = sub(scale(eye(n), s+1), w.p)
        assert mm(a, res) == eye(n) and f == det(a)
        x, y, z = lagrange_low(s, n)
        n0, n1 = plus(n0, res, x*f), plus(n1, res, y*f)
        f0, f1, f2 = f0+x*f, f1+y*f, f2+z*f
    assert not f0 and f2/f1 == w.k
    assert scale(n0, 1/f1) == [w.pi]*n
    assert sub(scale(n1, 1/f1), scale(n0, f2/f1**2)) == w.g
    d = inv(sub(eye(n), k0))
    eta = stationary(mm(v, d, u))
    assert normalize(mm([eta], v, d)[0]) == w.pi
    # Punctured forward/backward balls of radius one around a singleton.
    root = cells[-1][0]
    aa = w.adj[root]
    bb = {x for x in range(n) if root in w.adj[x]}
    assert aa.isdisjoint(bb) and root not in aa | bb
    interior = sorted(set(range(n))-aa-bb)
    groups = [[interior.index(x) for x in cell if x in interior] for cell in cells]
    d0, _ = reduced(part(k0, interior, interior), part(u, interior, range(len(v))),
                    part(v, range(len(v)), interior), ZERO, groups)
    h = mv(d0, list(map(sum, part(w.p, interior, sorted(aa)))))
    c, full, _ = cap(w, aa, bb, True)
    assert h == [full[i] for i in interior]
    assert c == sum(w.pi[i]*(1-dot(w.p[i], full)) for i in aa)


def lex_tests(q):
    g = q+1
    sizes = [g, 2]+[1]*(g-2)
    blocks = [mat(h) for h in sizes]
    for i in range(g):
        blocks[0][i][(i+1) % g] = Q(i+1, 2*g+1)
    blocks[1][0][1] = Q(1, 3)
    k0, cells = blockdiag(blocks)
    n = len(k0)
    # Two distinct landing channels per cell, chosen by the departing vertex.
    u, v = mat(n, 2*g), mat(2*g, n)
    for i, cell in enumerate(cells):
        for k, x in enumerate(cell):
            v[2*i][x] = Q(1, len(cell))
            v[2*i+1][x] = Q(2*(k+1), len(cell)*(len(cell)+1))
            j = 2*((i+1) % g)
            exit_mass = 1-sum(k0[x])
            u[x][j] = exit_mass*Q(k+1, len(cell)+1)
            u[x][j+1] = exit_mass-u[x][j]
    w = Walk(plus(k0, mm(u, v)), q)
    resolvent_check(w, k0, u, v, cells)
    w.reconstruct()
    if q <= 3:
        lyapunov(w)
    # Stationary entrance specialization, with nonconstant cell exit rates.
    blocks = [scale(interval(g, 1), Q(1, 3)), mat(2)]+[mat(1) for _ in range(g-2)]
    k0, cells = blockdiag(blocks)
    u, v = mat(n, g), mat(g, n)
    macro = mat(g)
    for i, cell in enumerate(cells):
        for x in cell:
            v[i][x] = Q(1, len(cell))
            u[x][(i+1) % g] = 1-sum(k0[x])
        macro[i][i] = sum(k0[cell[0]])
        macro[i][(i+1) % g] = 1-macro[i][i]
    w = Walk(plus(k0, mm(u, v)), q, False)
    omega, _, gm = green(macro)
    inner = [mm(inv(sub(eye(len(b)), b)), center(len(b))) for b in blocks]
    residual, _ = blockdiag(inner)
    assert w.k == tr(gm)+sum(map(tr, inner))
    for i, ci in enumerate(cells):
        for x in ci:
            assert w.pi[x] == omega[i]/len(ci)
            for j, cj in enumerate(cells):
                for y in cj:
                    assert w.g[x][y] == gm[i][j]/len(cj)+residual[x][y]
                    assert w.h[x][y] == ((gm[j][j]-gm[i][j])/omega[j]
                                         +(residual[y][y]-residual[x][y])/w.pi[y])
        c = cap(w, set(ci), set(cells[(i+1) % g]))[0]
        assert c == omega[i]*(1-macro[i][i])


def cycle_vectors(adj, vertex=True):
    """Enumerate each simple directed cycle once, starting at its least site."""
    n = len(adj)
    arcs = [(i, j) for i in range(n) for j in sorted(adj[i])]
    index = {e: i for i, e in enumerate(arcs)}
    def extend(path):
        for y in sorted(adj[path[-1]]):
            if y == path[0]:
                r = [0]*(n if vertex else len(arcs))
                for i, j in zip(path, path[1:]+[y]):
                    r[i if vertex else index[i, j]] += 1
                yield r
            elif y > path[0] and y not in path:
                yield from extend(path+[y])
    return [r for i in range(n) for r in extend([i])]


def dual_mod(rows, rho, power, mult=None):
    assert all(dot(r, rho) >= 1 for r in rows)
    loads = [x**(power-1) for x in rho]
    if mult is None:
        tight = [r for r in rows if dot(r, rho) == 1]
        mult, _ = packing(tight, loads)
        rows = tight
    assert min(mult) >= 0 and mm([mult], rows) == [loads]
    energy = sum(x**power for x in rho)
    assert sum(mult) == energy
    return energy


def lex_mod_tests(q):
    g = q+1
    # One C_g child, then g singleton cells in a C_(g+1) base.
    adj = [{(i+1) % g, g} for i in range(g)]
    adj += [{i+1} for i in range(g, 2*g-1)]+[set(range(g))]
    qfree(adj, q)
    vrows, erows = cycle_vectors(adj), cycle_vectors(adj, False)
    assert len(vrows) == len(erows) == g*g+1
    t = Q(g-1, g*g)
    vval = dual_mod(vrows, [Q(1, g)]*g+[t]*g, 2)
    assert vval == Q(1, g)+g*t*t
    resistance = g-1+Q(2, g)
    rho = []
    for x, nb in enumerate(adj):
        for y in sorted(nb):
            if x < g and y < g:
                rho.append(Q(1, g))
            else:
                rho.append(1/(resistance*(g if x < g or y < g else 1)))
    assert dual_mod(erows, rho, 2) == Q(1, g)+1/resistance
    # Return to zero and all q-step escapes on the bare directed ring.
    assert dual_mod([[1]*g], [Q(1, g)]*g, 2) == Q(1, g)
    paths = [[int((j-i) % g < q) for j in range(g)] for i in range(g)]
    assert dual_mod(paths, [Q(1, q)]*g, 2) == Q(g, q*q)
    assert dual_mod([[1]*g]*g, [Q(1, g)]*g, 2) == Q(1, g)


def rooted_modulus(q):
    g = q+1
    n = 3*g-1
    p = mat(n)
    petals = [[0]+list(range(1, g)), [0]+list(range(g, n))]
    for path in petals:
        for i, j in zip(path, path[1:]+[0]):
            p[i][j] = Q(1, 2) if i == 0 else ONE
    w = Walk(p, q, False)
    assert w.pi[0] == Q(2, 3*g) and w.var[0] == Q(g*g, 4)
    rows = cycle_vectors(w.adj, False)
    assert sorted(map(sum, rows)) == [g, 2*g]
    costs = [w.pi[i]*p[i][j] for i in range(n) for j in sorted(w.adj[i])]
    assert costs == [Q(1, 3*g)]*(3*g)
    rho = [sum(Q(row[j], sum(row)) for row in rows) for j in range(3*g)]
    for power in (1, 2, 3):
        raw = dual_mod(rows, rho, power)
        val = raw/(3*g)
        assert val == (Q(1, g)**(power-1)+Q(1, 2*g)**(power-1))/(3*g)
        assert (val == w.pi[0]**power) == (power == 1)
        if power == 2:
            extra = w.pi[0]*sum(max(ZERO, 1-w.pi[0]*l)**2/l for l in (g, 2*g))/2
            assert val >= w.pi[0]**2+extra > w.pi[0]**2
    # Stationary escape counts, with initial and final vertices both included.
    vcounts = w.pi[:]
    ecounts = [ZERO]*len(costs)
    law = w.pi
    for _ in range(q):
        flow = [law[i]*p[i][j] for i in range(n) for j in sorted(w.adj[i])]
        ecounts = [x+y for x, y in zip(ecounts, flow)]
        law = mm([law], p)[0]
        vcounts = [x+y for x, y in zip(vcounts, law)]
    assert ecounts == [q*c for c in costs] and vcounts == [g*c for c in w.pi]


def clock_witness(q):
    g, n = q+1, 3*(q+1)
    eps = Q(1, n*n)
    p = interval(n, 1)
    p[0][1], p[0][2] = 1-eps, eps
    w = Walk(p, q, False)
    defect = 2*w.k-n+1
    assert defect == eps*(n-1)/(n-eps)
    assert w.var[1] == (n-1)**2*eps/(1-eps)**2
    assert all(w.var[i] == eps*(1-eps) for i in range(n) if i != 1)
    # BFS over killed prefixes up to the second predecessor visit.
    for y in range(n):
        pred = {i for i, row in enumerate(w.adj) if y in row}
        if y != 2:
            assert len(pred) == 1  # repeated visits are separated by at least the girth
            continue
        states = {(y, 0)}
        for steps in range(1, n+1):
            states = {(z, count+(z in pred)) for i, count in states for z in w.adj[i] if z != y}
            if any(k == 2 for _, k in states):
                break
        assert steps+1 == n
        mean = 1/w.pi[y]
        aa, bb = mean-n+1, (mean-g)/q
        assert bb > 2 and aa == 1-eps
        assert w.var[y] <= defect*mean**2 < 1 < 4*bb*(bb-aa)
    assert max(mm([w.pi], score(w.adj, q))[0]) < 1
    assert game(w.adj, q) < 1


def electrode_witness(q):
    g, n = q+1, 2*q+1
    cells = [set(range(g))]+[{i} for i in range(g, n)]
    r = [Q(1, 2)]
    for _ in range(g-1):
        r.append(r[-1]**2/(1+r[-1]))
    a = [x/(1+x) for x in r]
    p = mat(n)
    for i in range(g):
        p[i][(i+1) % g], p[i][g] = a[i], 1-a[i]
        p[-1][i] = (1+r[i]-r[i-1])/g
    for i in range(g, n-1):
        p[i][i+1] = ONE
    w = Walk(p, q)
    assert mm(w.p, w.rev) != mm(w.rev, w.p)
    mu = [Q(1, g*g)]*g+[Q(1, g)]*q
    m = score(w.adj, q)
    assert saddle(w.adj, q, mu, mu) == game(w.adj, q) == 1
    assert solve(m, [1]*n) == solve(tp(m), [1]*n) == mu
    assert max(mm([w.pi], m)[0]) > 1 and max(map(sum, tp(m))) > n
    z = sum(a)/(g*g)
    assert 0 < z < 1/w.h[g][0]
    assert mu == [w.pi[i]+z*(w.g[g][i]-w.g[0][i]) for i in range(n)]
    c = 1/(g+sum(r)/g)
    assert w.pi == [c*(1+x)/g for x in r]+[c]*q
    mix, upper_load = [ZERO]*n, [ZERO]*n
    for i, u in enumerate(cells):
        v = cells[(i+2) % g]
        flux, h, _ = cap(w, u, v, True)
        assert flux == c
        bh = mv(w.b, h)
        for x in u:
            mix[x] += bh[x]/(g*c)
        cache = {frozenset(): ZERO}
        for y in range(n):
            pred = {j for j in range(n) if y in w.adj[j]}
            for s, coeff in ((u & {y}, 1), (u & pred, q)):
                key = frozenset(s)
                if key not in cache:
                    val, hh, _ = cap(w, s, v, True)
                    cache[key] = val-sum(w.pi[x]*p[x][j]*(1-hh[j]) for x in s for j in u-s)
                assert cache[key] == sum(bh[x] for x in s)
                upper_load[y] += coeff*cache[key]/(g*c)
    assert mix == mu and upper_load == [1]*n
    # Each individual deletion suffices by monotonicity.
    for x, row in enumerate(w.adj):
        for y in row:
            adj = [set(u) for u in w.adj]
            adj[x].remove(y)
            assert game(adj, q) < 1


def modulus_witness(q):
    m = 2*q+1
    k = 3*(q-1)*m
    n = m+k
    adj = [{(i+1) % m} for i in range(m)]+[{m+(j+1) % k, 0} for j in range(k)]
    adj[m-1].add(m)
    qfree(adj, q)
    # Every simple mixed cycle traverses the entire first ring.
    rows = cycle_vectors(adj)
    assert len(rows) == k+2
    pure = [[1]*m+[0]*k, [0]*m+[1]*k]
    assert all(r == pure[1] or all(r[:m]) for r in rows)
    rho = [Q(1, m)]*m+[Q(1, k)]*k
    def load(v):
        out = v[:]
        for i, row in enumerate(adj):
            for j in row:
                out[j] += q*v[i]
        return max(out)/sum(v)
    for p in (1, 2, 3):
        a, b = Q(1, m)**(p-1), Q(1, k)**(p-1)
        assert all(dot(r, rho) >= 1 for r in rows)
        assert dual_mod(pure, rho, p, [a, b]) == a+b
        test = load([a]*m+[b]*k)
        assert (test < 1) == (p == 3)
        assert (test <= 1) == ((q-1)*Q(k, m)**(2-p) <= Q(m-q-1, m))
    # Two-edge cycles on the old rings, each with multiplier 1/4, give
    # the load 1/2 at every site of the symmetrized graph.
    assert load([Q(1, 2)]*n) > 1
    col, row = [ZERO]*n, [ZERO]*n
    col[0] = Q(1, q)
    for j in range(1, m):
        col[j] = (1-col[j-1])/q
        row[m-1-j] = (1-row[m-j])/q
    row[m:] = [(1-row[0])/(q*k)]*k
    mass = sum((1-Q(-1, q)**(j+1))/(q+1) for j in range(m))
    assert sum(col) == sum(row) == mass > 1
    assert saddle(adj, q, row, col) == 1/mass


def blind_graph(q, flipped):
    g, k = q+1, 2
    h = g+k
    child = mat(h)
    for i in range(g):
        child[i][(i+1) % g] = Q(1, 2*h)
    for i in range(g, h):
        child[i][:g] = [Q(1, 2*h)]*g
    blocks = [tp(child) if i in flipped else child for i in range(g)]
    p, cells = blockdiag(blocks)
    for i in range(g):
        j = (i+1) % g
        b = [1-sum(row) for row in blocks[i]]
        a = [1-sum(row) for row in tp(blocks[j])]
        assert sum(a) == sum(b)
        for x, bx in zip(cells[i], b):
            for y, ay in zip(cells[j], a):
                p[x][y] = bx*ay/sum(b)
    assert list(map(sum, tp(p))) == [1]*len(p)
    # Exact saddle vectors from the compressed game, then lifted.
    cost = [Q(1, k) if i in flipped else ONE for i in range(g)]
    macro = plus(diag(cost), interval(g, 1), q)
    col, row = solve(macro, [1]*g), solve(tp(macro), [1]*g)
    assert min(col+row) > 0 and sum(col) == sum(row)
    core, sinks = [Q(1, g)]*g+[ZERO]*k, [ZERO]*g+[Q(1, k)]*k
    def lift(v):
        return [v[i]*x for i in range(g) for x in (sinks if i in flipped else core)]
    value = saddle(support(p), q, lift(row), lift(col))
    assert value == 1/sum(col)
    return Walk(p, q, False), value, blocks


def blindness(q):
    g = q+1
    a, va, blocks = blind_graph(q, set())
    b, vb, other = blind_graph(q, {0})
    c, vc, _ = blind_graph(q, set(range(g)))
    n = a.n
    assert va == 1 > vb > vc == (q+Q(1, 2))/g
    assert a.pi == b.pi == c.pi == [Q(1, n)]*n
    assert a.k == b.k == c.k and a.c == b.c == c.c
    assert pairform(a.g) == pairform(b.g) == pairform(c.g)
    assert all(a.z[i][i] == b.z[i][i] == c.z[i][i] for i in range(n))
    diff, _ = blockdiag([sub(inv(sub(eye(len(y)), y)), inv(sub(eye(len(x)), x)))
                         for x, y in zip(blocks, other)])
    f = center(n)
    assert sub(b.g, a.g) == mm(f, diff, f)
    rev = Walk(tp(a.p), q, False)
    assert rev.g == tp(a.g) and rev.b == tp(a.b) and rev.c == a.c
    assert game(rev.adj, q) == vc and game(b.adj, q) == vb
    for u, v in [({0}, {g}), ({0, g, n-2}, {1, n-1}),
                 (set(range(0, n, 3)), set(range(1, n, 3)))]:
        value, h, hs = cap(a, u, v, True)
        assert cap(rev, u, v, True) == (value, hs, h)
        if len(u) == len(v) == 1:
            assert cap(b, u, v)[0] == value
    if n <= 16:
        assert tr(lyapunov(a)) == tr(lyapunov(rev))
    # All one-interior-point marks are direct solves.
    for i in range(n):
        for j in range(n):
            if i != j:
                assert harmonic(a.p, {j}, set(range(n))-{i, j})[i] == a.p[i][j]
    a.reconstruct()


def main():
    start = monotonic_ns()
    cutoffs = (2, 3, 5, 7)
    for q in cutoffs:
        for d in (1, 2, 3):
            interval_tests(q, d)
            for p in (1, 2):
                arc_mod(q, d, p)
        high_binary(q)
    print("PASS  interval Green, return moments, capacity, flows, skew and resistance")
    arc_mod(2, 23, 3, 10)  # strictly positive rational intercept
    check_coupling_arithmetic()
    print("PASS  interval blocking duals, both regimes, integer word couplings")
    for q in cutoffs:
        lex_tests(q)
        lex_mod_tests(q)
        rooted_modulus(q)
    print("PASS  heterogeneous resolvent, killed reduction, stationary and modulus substitutions")
    for q in cutoffs:
        clock_witness(q)
        electrode_witness(q)
        modulus_witness(q)
    print("PASS  CH tests, exact minimax, positive rigidity, deletion and p separation")
    for q in (2, 3, 5):
        blindness(q)
    print("PASS  partial and total reversal, equal marked data, unequal values, reconstruction")
    elapsed_ms = (monotonic_ns()-start)//1_000_000
    rss_kib = getrusage(RUSAGE_SELF).ru_maxrss
    print(f"Elapsed {elapsed_ms} ms, peak RSS {rss_kib} KiB (Linux)")


if __name__ == "__main__":
    main()

