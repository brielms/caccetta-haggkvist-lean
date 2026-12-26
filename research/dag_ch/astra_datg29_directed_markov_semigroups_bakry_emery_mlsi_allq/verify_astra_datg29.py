#!/usr/bin/env python3
"""Exact finite checks for DATG 29. Run with Python 3 and -B -W error.

Theorems are proved in report.md. No approximation of a logarithm,
eigenvalue or matrix exponential enters a decision here.
"""
from fractions import Fraction as F
from math import comb, factorial


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def product(a, b):
    # Exploit short outgoing rows, including in the generator.
    c = [[F(0)] * len(b[0]) for _ in a]
    nz = [[(j, v) for j, v in enumerate(row) if v] for row in b]
    for i, row in enumerate(a):
        for k, x in enumerate(row):
            if x:
                for j, y in nz[k]:
                    c[i][j] += x*y
    return c


def linear(*terms):
    a = terms[0][1]
    return [[sum(c*t[i][j] for c, t in terms) for j in range(len(row))]
            for i, row in enumerate(a)]


def inverse(a):
    n = len(a)
    b = [r+s for r, s in zip(a, eye(n))]
    for i in range(n):
        p = next(k for k in range(i, n) if b[k][i])
        b[p], b[i] = b[i], b[p]
        b[i] = [x/b[i][i] for x in b[i]]
        for k in range(n):
            if k != i and b[k][i]:
                b[k] = [x-b[k][i]*y for x, y in zip(b[k], b[i])]
    assert [r[:n] for r in b] == eye(n)
    return [r[n:] for r in b]


def powers(p, end):
    a = [eye(len(p))]
    for _ in range(end):
        a.append(product(p, a[-1]))
    return a


def cycle(n, d=1):
    return [[F(0 < (j-i) % n <= d, d) for j in range(n)] for i in range(n)]


def check_heat(p, pi, q):
    """All entries, not just the trace. Compare the generator and Poisson jets."""
    n, end = len(p), q+4
    assert sum(pi) == 1 and min(pi) > 0 and product([pi], p) == [pi]
    assert all(sum(r) == 1 and min(r) >= 0 for r in p)
    L = linear((1, p), (-1, eye(n)))
    pp, lp = powers(p, end), powers(L, end)
    for k in range(end+1):
        fact = factorial(k)
        # Coefficient of exp(-t) exp(tP) versus the direct power of L.
        poisson = linear(*[(F((-1)**(k-j), factorial(j)*factorial(k-j)), pp[j])
                           for j in range(k+1)])
        assert poisson == linear((F(1, fact), lp[k]))
        assert all(sum(r) == (k == 0) for r in poisson)
        if k <= q:
            assert all(poisson[x][x] == F((-1)**k, fact) for x in range(n))
            assert sum(lp[k][x][x] for x in range(n)) == (-1)**k*n
    for x in range(n):
        # Independently kill at x and convolve first returns.
        mass = eye(n)[x]
        first, renewal = [F(0)], [F(1)]
        for k in range(1, end+1):
            mass = product([mass], p)[0]
            first.append(mass[x])
            mass[x] = F(0)
            assert k > q or first[k] == 0
            renewal.append(sum(first[i]*renewal[k-i] for i in range(1, k+1)))
            assert renewal[-1] == pp[k][x][x]
        quadratic = sum((lp[1][x][y]**2 + lp[2][x][y]*int(x == y))/pi[y]
                        for y in range(n))
        assert quadratic == 2/pi[x]+sum(t*t/w for t, w in zip(p[x], pi))
    return pp


def check_energy(p, pi):
    """Integrate the pointwise forms, check the signed defect and the gap pencil."""
    n = len(p)
    lin = linear
    L = lin((1, p), (-1, eye(n)))
    adj = [[L[j][i]*pi[j]/pi[i] for j in range(n)] for i in range(n)]
    S = lin((F(1, 2), L), (F(1, 2), adj))
    C = lin((1, product(L, adj)), (-1, product(adj, L)))
    assert sum(C[x][x] for x in range(n)) == 0
    assert all(sum(r) == 0 for r in C)
    assert all(pi[i]*C[i][j] == pi[j]*C[j][i] for i in range(n) for j in range(n))
    def dot(u, v):
        return sum(w*x*y for w, x, y in zip(pi, u, v))
    def apply(a, f):
        return [sum(x*y for x, y in zip(row, f)) for row in a]
    def gamma(a, f, h):
        return [sum(v*(f[j]-f[i])*(h[j]-h[i]) for j, v in enumerate(row))/2
                for i, row in enumerate(a)]
    pencil = [[pi[i]*int(i == j)-(pi[i]*p[i][j]+pi[j]*p[j][i])/2
               for j in range(n)] for i in range(n)]
    assert pencil == transpose(pencil)
    # Polarize on a spanning basis for every matrix entry.
    for i in range(n):
        for j in range(i+1):
            f = [F(int(k == i)+int(k == j)) for k in range(n)]
            sf = apply(S, f)
            assert -dot(f, sf) == sum(f[k]*t for k, t in enumerate(apply(pencil, f)))
            for A, corr in ((L, dot(f, apply(C, f))/4), (S, 0)):
                gam = gamma(A, f, f)
                assert sum(w*z for w, z in zip(pi, gam)) == -dot(f, sf)
                g2 = [x/2-y for x, y in zip(apply(A, gam), gamma(A, f, apply(A, f)))]
                assert sum(w*z for w, z in zip(pi, g2)) == dot(sf, sf)-corr
    return C


def check_returns_and_scores():
    for q in (2, 3, 5, 8):
        g = q+1
        for d in (1, 2, 3):
            n = q*d+1
            p = cycle(n, d)
            pp = check_heat(p, [F(1, n)]*n, q)
            # Compositions into positive steps with upper bound d (inclusion-exclusion).
            for k in range(1, q+5):
                counts = [0]*n
                for s in range(k, k*d+1):
                    counts[s % n] += sum((-1)**j*comb(k, j)*comb(s-1-j*d, k-1)
                                         for j in range((s-k)//d+1))
                assert [F(a, d**k) for a in counts] == pp[k][0]
            M = linear((1, eye(n)), (q*d, p))
            assert all(sum(row) == n for row in M + transpose(M))
            assert all(sum(row) == F(1, n) for row in inverse(M))
            for j in range(n):
                slots = [(j-i-k*d) % n for i in range(1, d+1) for k in range(q)]
                assert sorted(slots) == [i for i in range(n) if i != j]
            if d == 1:
                assert pp[g] == eye(n)
                z = F(3, 5)
                res = inverse(linear((1/z, eye(n)), (-1, p)))
                assert all(res[i][i] == z/(1-z**g) for i in range(n))
        n = 2*q+1
        for d in (1, 2):
            p = cycle(n, d)
            assert n*sum(t*t for t in p[0]) == F(n, d)
            # The two-level heat entropy derivative, divided by log(2).
            f = [2, 2] + [1]*(n-2)
            coeff = sum(f[i]-sum(a*b for a, b in zip(p[i], f)) for i in (0, 1))/n
            assert coeff == F(2*d-1, d*n)
        # A two-cycle bouquet with nontrivial renewal polynomial.
        n = 2*g
        p = [[F(0)]*n for _ in range(n)]
        pi = [F(0)]*n
        pi[0] = F(3, 3*g+2)
        for start, stop, weight in ((1, g, F(1, 3)), (g, n, F(2, 3))):
            p[0][start] = weight
            for j in range(start, stop):
                p[j][(j+1) if j+1 < stop else 0] = F(1)
                pi[j] = pi[0]*weight
        pp = check_heat(p, pi, q)
        assert pp[g][0][0] == F(1, 3) and pp[g+1][0][0] == F(2, 3)
        z = F(2, 3)
        res = inverse(linear((1/z, eye(n)), (-1, p)))
        assert res[0][0] == z/(1-(z**g+2*z**(g+1))/3)
        assert all(z < res[i][i] < z/(1-z**g) for i in range(n))
        if q <= 5:
            C = check_energy(p, pi)
            assert min(C[i][i] for i in range(n)) < 0 < max(C[i][i] for i in range(n))
            assert not any(map(any, check_energy(cycle(g), [F(1, g)]*g)))
    print("OK  heat coefficients through q+4, renewals, score rigidity, Poincare and signed drift")


def check_substitution():
    for q in (2, 4, 6):
        g = q+1
        sizes = [g+i % 2 for i in range(g)]
        # Cells with unequal sizes and distinct exit probabilities.
        # Use smaller subfamilies for the full all-entry coefficient test.
        if q > 4:
            sizes = [g] + [1]*(g-1)
        vertices = [(i, j) for i in range(g) for j in range(sizes[i])]
        n = len(vertices)
        b = [F(i+1, i+3) if sizes[i] > 1 else F(1) for i in range(g)]
        mu = [(1/x)/sum(1/y for y in b) for x in b]
        pi = [mu[i]/sizes[i] for i, _ in vertices]
        Q = [[(1-b[i])*int(j == i)+b[i]*int(j == (i+1) % g)
              for j in range(g)] for i in range(g)]
        p = [[b[i]/sizes[j] if j == (i+1) % g else
              (1-b[i])*int(j == i and v == (u+1) % sizes[i])
              for j, v in vertices] for i, u in vertices]
        pp = check_heat(p, pi, q)
        qp = powers(Q, q+4)
        for k in range(q+5):
            for x, (i, u) in enumerate(vertices):
                for y, (j, v) in enumerate(vertices):
                    a = qp[k][i][j]/sizes[j]
                    if i == j:
                        a += (1-b[i])**k*(int(v == (u+k) % sizes[i])-F(1, sizes[i]))
                    assert pp[k][x][y] == a
        # Arbitrary uniform substitutions with a directed path and singleton cells.
        vertices = [(0, j) for j in range(3)] + [(i, 0) for i in range(1, g)]
        n = len(vertices)
        U, V, R, p = [], [], [], []
        for i, u in vertices:
            inside = [int(i == j == 0 and v == u+1) for j, v in vertices]
            cross = [int(j == (i+1) % g) for j, v in vertices]
            deg = sum(inside)+sum(cross)
            U.append([F(i == j, deg) for j in range(g)])
            V.append([F(i == j) for j in range(g)])
            R.append([F(x, deg) for x in inside])
            p.append([F(x+y, deg) for x, y in zip(inside, cross)])
        vt = transpose(V)
        b = cycle(g)
        assert p == linear((1, R), (1, product(product(U, b), vt)))
        for z in (F(1, 2), F(3, 4)):
            G = inverse(linear((1, eye(n)), (-z, R)))
            GU = product(G, U)
            bv = product(b, vt)
            Z = inverse(linear((1, eye(g)), (-z, product(bv, GU))))
            rhs = linear((1, G), (z, product(product(GU, Z), product(bv, G))))
            assert rhs == inverse(linear((1, eye(n)), (-z, p)))
    print("OK  variable-rate quotient and centered heat blocks, irregular substitution resolvents")


def check_curvature():
    """Test local CD by two independent constructions of the quadratic forms."""
    def cayley(n, steps):
        p = F(1, len(steps))
        assert len({s % n for s in steps} | {0}) == len(steps) + 1
        return lambda x: {(x + s) % n: p for s in steps}

    def raw(row, x, f):
        # (2 Gamma, 4 Gamma_2, Lf) directly from the definitions.
        def first(y):
            a = [(p, f(z) - f(y)) for z, p in row(y).items()]
            return sum(p * t * t for p, t in a), sum(p * t for p, t in a)
        g, u = first(x)
        c = -g
        for y, p in row(x).items():
            h, v = first(y)
            c += p * (h - 2 * (f(y) - f(x)) * (v - u))
        return g, c, u

    def zero(n):
        return [[F(0)] * n for _ in range(n)]

    def outer(matrix, a, b, weight):
        for i, x in a.items():
            for j, y in b.items():
                matrix[i][j] += weight * x * y

    def local(row):
        # Pin the root at 0. Hessians here represent quadratic forms,
        # without the extra factor 2 from differentiating twice.
        first = row(0)
        second = {z for y in first for z in row(y)} - {0} - first.keys()
        coords = list(first) + sorted(second)
        index = {z: i for i, z in enumerate(coords)}
        size, degree = len(coords), len(first)
        c = zero(size)
        def delta(z):
            return {} if z == 0 else {index[z]: 1}
        drift = {index[z]: p for z, p in first.items()}
        for y, p in first.items():
            # L Gamma and the two symmetric products in -4 Gamma(f,Lf).
            a = delta(y)
            outer(c, a, a, -p)
            b = {i: -t for i, t in drift.items()}
            b[index[y]] -= 1
            for z, t in row(y).items():
                edge = delta(z)
                edge[index[y]] = -1
                outer(c, edge, edge, p * t)
                if z:
                    k = index[z]
                    b[k] = b.get(k, 0) + t
            outer(c, a, b, -p)
            outer(c, b, a, -p)
        assert all(c[i][j] == c[j][i] for i in range(size) for j in range(i))
        for i in range(degree, size):
            assert c[i][i] > 0 and all(not c[i][j] for j in range(degree, i))
        reduced = [r[:degree] for r in c[:degree]]
        for k in range(degree, size):
            support = {i: c[k][i] for i in range(degree) if c[k][i]}
            outer(reduced, support, support, -1 / c[k][k])
        for mode in range(2):
            a = [F((i * i + 5 * i + 1) % 11 - 4, 3) if mode else F(1)
                 for i in range(degree)]
            vals = a + [-sum(c[k][i] * a[i] for i in range(degree)) / c[k][k]
                        for k in range(degree, size)]
            f = dict(zip(coords, vals))
            f[0] = F(0)
            g, h, u = raw(row, 0, f.__getitem__)
            assert g == sum(t * t * p for t, p in zip(a, first.values()))
            assert u == sum(t * p for t, p in zip(a, first.values()))
            assert h == quad(reduced, a)
            if not mode:
                overlap = sum(p * t for y, p in first.items()
                              for z, t in row(y).items() if z in first)
                returned = sum(p * row(y).get(0, 0) for y, p in first.items())
                assert h == overlap + 4 * returned
        return reduced

    def quad(c, a):
        return sum(x * y * z for x, r in zip(a, c) for y, z in zip(a, r))

    def inertia(c):
        # These inputs admit diagonal pivots through the nonzero rank.
        a = [r[:] for r in c]
        pos = neg = 0
        while a:
            k = next((i for i, r in enumerate(a) if r[i]), None)
            if k is None:
                assert all(not any(r) for r in a)
                break
            p = a[k][k]
            pos += int(p > 0)
            neg += int(p < 0)
            keep = [i for i in range(len(a)) if i != k]
            a = [[a[i][j] - a[i][k] * a[k][j] / p for j in keep] for i in keep]
        return pos, neg, len(a)

    for q in range(2, 6):
        for d in range(1, 6):
            n = q * d + 1
            for sym in (False, True):
                steps = list(range(1, d + 1))
                if sym:
                    steps += list(range(-d, 0))
                r = len(steps)
                c = local(cayley(n, steps))
                # Independently eliminate each free sum in the abelian square.
                by_sum = {}
                for i, s in enumerate(steps):
                    for j, t in enumerate(steps):
                        v = {i: -1}
                        v[j] = v.get(j, 0) - 1
                        by_sum.setdefault((s + t) % n, []).append(v)
                square = zero(r)
                for z, terms in by_sum.items():
                    if not z:
                        fill = {}
                    elif z in {s % n for s in steps}:
                        fill = {next(i for i, s in enumerate(steps) if s % n == z): 1}
                    else:
                        fill = {i: -F(sum(v.get(i, 0) for v in terms), len(terms))
                                for i in range(r)}
                    for v in terms:
                        for i, t in fill.items():
                            v[i] = v.get(i, 0) + t
                        outer(square, v, v, F(1, r * r))
                assert c == square
                nullity = int(not sym or n > 4 * d)
                assert inertia(c) == (r - nullity, 0, nullity)
                assert (quad(c, steps) == 0) == bool(nullity)
                for dim in (2 * d, 2 * d + 3):
                    finite = [[t - F(4, dim * r * r) for t in row] for row in c]
                    if sym:
                        assert inertia(finite)[1] == 0
                    else:
                        assert inertia(finite) == (d - 1, 1, 0)
                        assert quad(finite, steps) == -F((d + 1) ** 2, dim)
                        # The secular root lies between the two Rayleigh tests.
                        # Compare its sign to the inertia of the actual CD pencil.
                        lo, hi = -F(2, dim), -F(3*(d+1), (2*d+1)*dim)
                        for bound in (lo, hi, (lo+hi)/2):
                            base = linear((1, c), (-2*bound/d, eye(d)))
                            secular = F(4, dim*d*d)*sum(map(sum, inverse(base)))-1
                            pencil = linear((1, finite), (-2*bound/d, eye(d)))
                            _, neg, null = inertia(pencil)
                            assert neg == int(secular > 0) and null == int(secular == 0)
                            if bound == lo:
                                assert secular <= 0
                            if bound == hi:
                                assert secular >= 0

        m = q + 1
        n = (1 << m) - 1
        steps = [1 << i for i in range(m)]
        c = local(cayley(n, steps))
        expected = zero(m)
        for i in range(m):
            v = {i: -2, (i + 1) % m: 1}
            outer(expected, v, v, F(1, m * m))
        assert c == expected
        for invdim in (F(0), F(1, m), F(1, 4 * m + 1)):
            floor = F(1, 2 * m) - 2 * invdim
            shifted = [[t - 4 * invdim / (m * m) - (2 * floor / m if i == j else 0)
                        for j, t in enumerate(row)] for i, row in enumerate(c)]
            assert inertia(shifted) == (m - 1, 0, 1)
            assert quad(shifted, [1] * m) == 0
        k = 2 * q + 1
        big = (1 << k) - 1
        enlarged = [1 << i for i in range(k)] + [5]
        assert all((5 + t) % big not in enlarged for t in enlarged)
        assert inertia(local(cayley(big, enlarged))) == (k + 1, 0, 0)
        for modulus, generators in ((n, steps), (big, enlarged)):
            reach = {0}
            for _ in range(q):
                reach = {(x + s) % modulus for x in reach for s in generators}
                assert 0 not in reach

        # Nonnegative LLY with strict improvement, negative Gamma_2.
        colors = (0, 1, -1)
        eps = F(1, 32)
        def color_row(x):
            i, a = x
            return {((i + s) % n, b): (eps / 3 + (1 - eps) *
                    (F(int(b != 0), 2) if a == 0 else int(a == b))) / m
                    for s in steps for b in colors}
        for a in colors:
            assert sum(color_row((0, a)).values()) == 1
            assert min(color_row((0, a)).values()) >= eps / (3 * m)
        for s in steps:
            # Improved translation plan exchanges s and 2s as increments.
            t = 2 * s % n
            assert t in steps
            plan = {z: (s + (t if z == s else s if z == t else z)) % n for z in steps}
            assert set(plan.values()) == {(s + z) % n for z in steps}
            assert sum(z == w for z, w in plan.items()) == 1
            assert all((w - z) % n in steps + [0] for z, w in plan.items())
        g, h, u = raw(color_row, (0, 0), lambda y: y[1] * (1 if y[0] in steps else 2))
        assert g == 1 - eps / 3 and not u and h < 0
        # Pointwise drift defect takes both signs even for a normal cycle.
        for z, sign in ((2, 1), (-2, -1)):
            f = lambda i: int(i == z % (q + 3))
            a = raw(cayley(q + 3, [1]), 0, f)[1]
            b = raw(cayley(q + 3, [1, -1]), 0, f)[1]
            assert sign * (a - b) > 0

        # A reset substitution with unequal fibers and nonuniform stationary laws.
        base_n = 2 * q + 1
        base = cayley(base_n, [1, 2])
        size = lambda j: m + j % 2
        def law(j):
            return {(a, b): F(1 + b, 3 * size(j))
                    for a in range(size(j)) for b in (0, 1)}
        def internal(j, y):
            return {((y[0] + 1) % size(j), b): F(1 + b, 3) for b in (0, 1)}
        for variable in (False, True):
            beta = lambda j: F(2 + (j % 3 if variable else 0), 6)
            def lazy(j):
                return {j: 1 - beta(j), **{k: p * beta(j) for k, p in base(j).items()}}
            def reset(x):
                j, y = x
                a = {(j, z): (1 - beta(j)) * p for z, p in internal(j, y).items()}
                for k, p in base(j).items():
                    a.update({(k, z): beta(j) * p * t for z, t in law(k).items()})
                return a
            for i in (0, 1):
                x = (i, (0, 0))
                assert sum(reset(x).values()) == 1
                def fun(y):
                    j, (a, b) = y
                    return F((a * a + 5 * j + 3 * b + 2 * a * b) % 13 - (5 * i) % 13, 4)
                assert fun(x) == 0
                means = {j: sum(p * fun((j, y)) for y, p in law(j).items())
                         for j in range(base_n)}
                means[i] = 0
                var, energy = {}, {}
                for j in range(base_n):
                    hfun = lambda y: fun((j, y)) - means[j]
                    var[j] = sum(p * hfun(y) ** 2 for y, p in law(j).items())
                    energy[j] = sum(p * t * (hfun(z) - hfun(y)) ** 2 / 2
                                    for y, p in law(j).items()
                                    for z, t in internal(j, y).items())
                g, c, u = raw(reset, x, fun)
                gi, ci, ui = raw(lambda y: internal(i, y), x[1], lambda y: fun((i, y)))
                gb, cb, ub = raw(lazy, i, means.__getitem__)
                b = beta(i)
                a = 1 - b
                rhs = a * a * ci + cb + 2 * a * b * gi
                for j, p in base(i).items():
                    t = 1 - beta(j)
                    rhs += b * p * ((2 + a - 3 * t) * var[j] + 4 * t * energy[j])
                    rhs += b * p * beta(j) * sum(w * var[k] for k, w in base(j).items())
                assert g == a * gi + gb + b * sum(p * var[j] for j, p in base(i).items())
                assert u == a * ui + ub and c == rhs
                assert c - 4 * u * u / m == rhs - 4 * (a * ui + ub) ** 2 / m
    # A phase erasure walk improves the minimum relative to the symmetric walk.
    for q in (2, 4, 7, 12):
        period = q+3
        laws = [{1: F(1, 2), -1: F(1, 2)},
                {1: F(1, 4), -1: F(1, 4), 2: F(1, 2)},
                {1: F(1, 16), -1: F(1, 16), 0: F(1, 8), 2: F(3, 4)}]
        laws += [{0: F(1)} for _ in range(period-3)]
        states = [(i, s) for i, law in enumerate(laws) for s in law]
        pi = {(i, s): laws[i][s]/period for i, s in states}

        def erasure(x):
            i, s = x
            j = (i+1) % period
            if i == 0:
                return {(j, s): F(1, 2), (j, 2): F(1, 2)}
            if i == 1:
                if s == 2:
                    return {(j, 2): F(1)}
                return {(j, s): F(1, 4), (j, 0): F(1, 4), (j, 2): F(1, 2)}
            return {(j, a): p for a, p in laws[j].items()}

        def symmetric(x):
            return {y: p for y in states if (p := (erasure(x).get(y, 0)
                    + pi[y]*erasure(y).get(x, 0)/pi[x])/2)}

        for x in states:
            assert sum(pi[y]*erasure(y).get(x, 0) for y in states) == pi[x]
            assert sum(symmetric(x).values()) == 1
            # Relabel x as zero for the generic Schur construction.
            def shifted(y):
                return {z: p for z, p in erasure(x if y == 0 else y).items()}
            mat = local(shifted)
            assert inertia(mat)[1] == 0 and quad(mat, [1]*len(mat)) == 0
        def value(x):
            i, s = x
            return (1 if i == 1 else 2)*s if abs(s) == 1 else 0
        assert raw(symmetric, (2, 0), value) == (F(1, 2), -F(1, 8), 0)
    print("OK  direct forms, Schur complements, secular roots, CD inertia, drift and reset identities")

def check_entropy():
    """Check scalar profiles, formal logarithms, and the separation families."""
    from collections import deque
    from itertools import combinations, product

    def formal_log(terms):
        # A linear combination of logs of positive rationals, in the prime basis.
        out = {}
        for coef, z in terms:
            assert z > 0
            for sign, a in ((1, z.numerator), (-1, z.denominator)):
                p = 2
                while p * p <= a:
                    while a % p == 0:
                        out[p] = out.get(p, 0) + sign * coef
                        a //= p
                    p += 1
                if a > 1:
                    out[a] = out.get(a, 0) + sign * coef
        return {p: c for p, c in out.items() if c}

    def profile(pi, f, pf, a, u, v):
        assert sum(pi) == sum(w * x for w, x in zip(pi, f)) == 1
        assert sum(w * x for w, x in zip(pi, pf)) == 1
        return [(w * (a * (x - y) + u * x - v), x)
                for w, x, y in zip(pi, f, pf)]

    for q in (2, 5, 8):
        n = q + 1
        # A quotient cycle, unequal cyclic cells, unequal escape rates.
        b = [F(i + 1, i + 3) for i in range(n)]
        mu = [(1 / x) / sum(1 / y for y in b) for x in b]
        mean = sum(mu[i] * (i + 1) for i in range(n))
        m = [(i + 1) / mean for i in range(n)]
        qm = m[1:] + m[:1]
        bm = [(1 - x) * y + x * z for x, y, z in zip(b, m, qm)]
        cells = []
        pi, f, pf = [], [], []
        for i in range(n):
            size = n + i % 2
            law = [F(1, size)] * size
            g = [F(2 * (j + 1), size + 1) for j in range(size)]
            cells.append((law, g, g[1:] + g[:1]))
        for i, (law, g, rg) in enumerate(cells):
            nxt, ng, _ = cells[(i + 1) % n]
            ext = sum(w * y * qm[i] for w, y in zip(nxt, ng))
            pi.extend(mu[i] * w for w in law)
            f.extend(m[i] * x for x in g)
            pf.extend((1 - b[i]) * m[i] * y + b[i] * ext for y in rg)
        for a, u, v in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (F(3, 2), -2, F(1, 4))):
            rhs = profile(mu, m, bm, a, u, v)
            for i, cell in enumerate(cells):
                terms = profile(*cell, a * (1 - b[i]), a * b[i] + u,
                                (a * b[i] * qm[i] + v) / m[i])
                rhs.extend((mu[i] * m[i] * c, z) for c, z in terms)
            assert formal_log(profile(pi, f, pf, a, u, v)) == formal_log(rhs)

        # Geometric reverse walk, with full refresh within the next cell.
        size = 3
        N = n * size
        h = [N * F(i == j == 0, 2) + F(n, 2 * (2**n - 1)) * 2**i
             for i in range(n) for j in range(size)]
        ph = [sum(h[((i + 1) % n) * size + j] for j in range(size)) / size
              for i in range(n) for _ in range(size)]
        assert all(2 * h[i] == N * (i == 0) + ph[i] for i in range(N))
        assert formal_log(profile([F(1, N)] * N, h, ph, 1, 1, 0)) == formal_log([(1, h[0])])

    def kernel(a, b, M, k):
        # Integrate the geometric polynomial in the Bernstein basis.
        x, y = 1 - a / M, 1 - b / M
        return sum(F(j - i + 1, M * (j + 1) * (j + 2)) * x**i * y**(j - i)
                   for j in range(k) for i in range(j + 1))

    def brackets(h, t, k):
        M = len(h)
        y = [1 + t * (x - 1) for x in h]
        N = E = V = W = F(0)
        for i, x in enumerate(h):
            j = (i + 1) % M
            V += (x - 1)**2
            W += (x - h[j])**2
            N += (x - h[j])**2 * kernel(y[j], y[i], M, k)
            E += (x - 1)**2 * kernel(y[i], F(1), M, k)
        lo = N / (E + V * F(M, k + 1))
        if t == 1:
            return lo, None
        tail = (1 - (1 - t) / M)**k / (2 * (1 - t))
        return lo, (N + W * tail) / E

    # A compactified mesh including theta = 0 and the singular faces.
    k = 2
    grid = k**4
    pts = [brackets([F(3 * i, grid), F(3 * (grid - i), grid), F(0)], F(j, grid), k)
           for i in range(grid + 1) for j in range(grid + 1)]
    assert 0 < min(a for a, _ in pts) <= 4
    assert min(a for a, _ in pts) <= min(b for _, b in pts if b is not None)
    for n in (3, 6, 9):
        # All logarithms cancel to a ratio of rational coefficients of log 2.
        f = [F(2), F(1, 2), F(1, 2)] + [F(1)] * (n - 3)
        rows = ([F(1, n)] * n, f, f[1:] + f[:1])
        num = formal_log(profile(*rows, 1, 0, 0))
        den = formal_log(profile(*rows, 0, 1, 0))
        assert set(num) == set(den) == {2}
        for k in (1, 4, 12):
            lo, hi = brackets([2 * z - 1 for z in f], F(1, 2), k)
            assert lo <= num[2] / den[2] <= hi

    # Enumerate stationary points on faces for the Nash profile. A singular
    # bordered system at a maximizer allows moving to a proper face at equal value.
    def face_value(A, s, d, n):
        r = len(A)
        m = [[(1 - s) * (i == j) + s * F(0 < min(abs(i - j), n - abs(i - j)) <= d, 2*d)
              for j in A] + [F(-1), F(0)] for i in A]
        m.append([F(1)] * r + [F(0), F(1)])
        for i in range(r + 1):
            p = next((j for j in range(i, r + 1) if m[j][i]), None)
            if p is None:
                return None
            m[i], m[p] = m[p], m[i]
            m[i] = [z / m[i][i] for z in m[i]]
            for j in range(r + 1):
                if i != j and m[j][i]:
                    m[j] = [z - m[j][i] * w for z, w in zip(m[j], m[i])]
        if all(row[-1] > 0 for row in m[:-1]):
            return n * m[-1][-1]
        return None

    for q, d in ((2, 2), (3, 2), (5, 1), (6, 1)):
        n = q * d + 1
        omega = n if n == 2*d + 1 else d + 1
        for s in (F(1, 2), F(2*d, 2*d+1), F(4*d+1, 4*d+2), F(1)):
            # Rotate the support to include zero.
            vals = [face_value((0,) + A, s, d, n)
                    for r in range(n) for A in combinations(range(1, n), r)]
            assert max(z for z in vals if z is not None) == n * max(
                1 - s, (1 - s) / omega + s * F(omega - 1, 2*d*omega))

    # Explicit rank-one increments. Character bias before sprinkling equals
    # 1 / |im M|, including the constant character.
    for s in (2, 3):
        b = 2**s
        inc = [sum((u >> i & 1) * v * b**i for i in range(s))
               for u in range(b) for v in range(b)]
        for M in range(b**s):
            bias = F(sum((-1)**((M & x).bit_count()) for x in inc), b*b)
            outputs = {tuple(((M >> (s*i)) & v).bit_count() % 2 for i in range(s))
                       for v in range(b)}
            assert bias * len(outputs) == 1
            if M:
                assert 0 <= bias * F(s-1, s) < F(1, 2)

    # Binary shift with a rotating clock. Check the two adjoint actions on
    # every Walsh character, then the chains on the nonconstant supports.
    for q, r in product((2, 5, 8), (1, 2, 4, 6)):
        L, b = q + 1, 2**r
        def chi(a, w):
            return (-1)**((a & w).bit_count())

        for a, w in product(range(b), repeat=2):
            p = sum(chi(a, (2*w + bit) % b) for bit in range(2))
            pt = sum(chi(a, (w + bit*b) // 2) for bit in range(2))
            assert p == (0 if a % 2 else 2 * chi(a // 2, w))
            assert pt == (0 if 2*a >= b else 2 * chi(2*a, w))
        seen = set()
        lengths = []
        for phase, a in product(range(L), range(b//2, b)):
            k = 0
            while True:
                assert (phase, a) not in seen
                seen.add((phase, a))
                k += 1
                if a % 2:
                    break
                phase, a = (phase - 1) % L, a // 2
            lengths.append(k)
        assert len(seen) == L * (b - 1) and max(lengths) == r

        def adj(x, rev=False):
            i, w = divmod(x, b)
            if rev:
                return [((i-1) % L)*b + (w + bit*b)//2 for bit in range(2)]
            return [((i+1) % L)*b + (2*w + bit) % b for bit in range(2)]

        # Optimal potential for the zero-word arc and the uniform distance cap.
        dist = {x: 0 for x in adj(b)}
        todo = deque(dist)
        while todo:
            x = todo.popleft()
            for y in adj(x, True):
                if y not in dist:
                    dist[y] = dist[x] + 1
                    todo.append(y)
        cap = 1 + L * ((r - 1 + L - 1) // L)
        assert len(dist) == L * b and dist[0] == 2 and dist[b] == 1 and dist[b+1] == cap
        assert all(dist[x] <= 1 + dist[y] for x in dist for y in adj(x))
        assert cap >= r and cap % L == 1
        for w in range(b):
            reach = {b+w}
            for _ in range(cap):
                reach = {y for x in reach for y in adj(x)}
            assert reach == set(range(2*b, 3*b))
        slope = 1 + F(sum(dist[y] for y in adj(b)) - sum(dist[y] for y in adj(0)), 2)
        assert slope == F(1-cap, 2)

        # Polarize both local quadratic forms by checking basis vectors and pairs.
        ball = sorted(set(adj(0) + [z for y in adj(0) for z in adj(y)]))
        tests = [{x: 1 for x in S} for k in (1, 2) for S in combinations(ball, k)]
        for u in ((1, 1), (1, -1)):
            witness = dict(zip(adj(0), u))
            for y in adj(0):
                for z in adj(y):
                    witness[z] = sum(u) if r == 1 else 2*witness[y]
            tests.append(witness)
        quotients = []
        for values in tests:
            def f0(x):
                return values.get(x, 0)

            def gen(x):
                return F(sum(f0(y) - f0(x) for y in adj(x)), 2)

            def gam(x):
                return F(sum((f0(y) - f0(x))**2 for y in adj(x)), 4)

            cross = F(sum((f0(y)-f0(0)) * (gen(y)-gen(0)) for y in adj(0)), 4)
            g2 = F(sum(gam(y)-gam(0) for y in adj(0)), 4) - cross
            var = 2*gam(0) - gen(0)**2
            sq = sum((f0(z) - 2*(gen(0) if r == 1 else f0(y)))**2
                     for y in adj(0) for z in adj(y))
            assert g2 == (var if r == 1 else -var) / 2 + F(sq, 16)
            if gam(0):
                quotients.append((g2 / gam(0), gen(0)**2 / gam(0)))
        for invN in (F(0), F(1, 7), F(1, 2), F(1)):
            assert min(k - invN*d for k, d in quotients) == min(0 if r == 1 else -1, -2*invN)

    print("OK  entropy profiles, rational MLSI brackets, Nash faces, character and shift witnesses")

def check_weighted():
    """Formal entropy calculations and compressed all-cutoff fan-in witnesses."""
    from functools import lru_cache
    from math import factorial, lcm
    from collections import defaultdict

    @lru_cache(None)
    def factors(n):
        assert n > 0
        out, d = [], 2
        while d*d <= n:
            while n % d == 0:
                out.append(d)
                n //= d
            d += 1 if d == 2 else 2
        return tuple(out + ([n] if n > 1 else []))

    def logs(terms):
        # Each pair represents a rational coefficient times the log of a rational.
        v = defaultdict(F)
        for a, u in terms:
            if a:
                u = F(u)
                for p in factors(u.numerator):
                    v[p] += a
                for p in factors(u.denominator):
                    v[p] -= a
        return {p: x for p, x in v.items() if x}

    def combine(*pairs):
        return logs((c*x, p) for c, v in pairs for p, x in v.items())

    def nonnegative(v):
        d = lcm(*(x.denominator for x in v.values()))
        u = F(1)
        for p, x in v.items():
            u *= F(p) ** int(d*x)
        return u >= 1

    def tr(a):
        return list(map(list, zip(*a)))

    def mat(a, b):
        cols = tr(b)
        return [[sum(x*y for x, y in zip(r, s)) for s in cols] for r in a]

    def lin(*terms):
        return [[sum(c*a[i][j] for c, a in terms) for j in range(len(row))]
                for i, row in enumerate(terms[0][1])]

    def eye(n):
        return [[F(i == j) for j in range(n)] for i in range(n)]

    def psd(a):
        assert a == tr(a)
        a = [row[:] for row in a]
        for k, row in enumerate(a):
            assert row[k] >= 0
            if not row[k]:
                assert not any(row[k:])
                continue
            for r in a[k+1:]:
                b = r[k]/row[k]
                for j in range(k+1, len(a)):
                    r[j] -= b*row[j]

    def entropy(law):
        return logs((-x, x) for x in law if x)

    def marginal(law, *axes):
        out = defaultdict(F)
        for t, w in law.items():
            out[tuple(t[i] for i in axes)] += w
        return out

    # Two-bit refresh, the commutator and the centered singular estimate.
    V = range(4)
    U = [[F(i % 2 == j // 2, 2) for j in V] for i in V]
    I = eye(4)
    J = [[F(1, 4)]*4 for _ in V]
    B = lin((F(1, 2), I), (F(1, 2), U))
    A = mat(tr(U), U)
    C = lin((1, mat(U, tr(U))), (-1, A))
    assert mat(U, U) == J and mat(A, A) == A and A != J
    assert lin((1, I), (-1, mat(A, A)), (1, mat(tr(U), mat(C, U)))) == lin((1, I), (-1, J))
    assert lin((1, mat(B, tr(B))), (-1, mat(tr(B), B))) == lin((F(1, 4), C))
    psd(lin((1, I), (-1, mat(tr(B), B)), (F(-1, 16), I), (F(1, 16), J)))
    assert max(sum(x > 0 for x in row) for row in tr(B)) == 3
    assert all(x > 0 for row in mat(B, B) for x in row)
    c = F(1, 128)

    # Conditional tensorization for a correlated input and two reverse channels.
    law = {(i, j, k, l): F(1+(i+2*j) % 3)*B[k][i]*B[l][j]
           for i in V for j in V for k in V for l in V if B[k][i]*B[l][j]}
    total = sum(law.values())
    law = {t: x/total for t, x in law.items()}

    def deficit(axis, *given):
        joint, past = marginal(law, *given, axis), marginal(law, *given)
        return logs((x, 4*x/past[t[:-1]]) for t, x in joint.items())

    for axis in (0, 2):
        joint = marginal(law, axis, axis+1)
        assert logs((x, 16*x) for x in joint.values()) == combine(
            (1, deficit(axis)), (1, deficit(axis+1, axis)))
    assert nonnegative(combine((1-c, deficit(0)), (-1, deficit(2))))
    assert nonnegative(combine((1-c, deficit(1, 2)), (-1, deficit(3, 2))))
    assert nonnegative(combine((1, deficit(1, 0)), (-1, deficit(1, 2))))
    assert deficit(1, 0, 2) == deficit(1, 0)

    for q in (2, 5, 8, 11):
        m = 4*q+1
        cut = 2*q-1
        exceptional = set(range(cut, m))
        f = [i//2 for i in range(m)]
        steps = [[(i+1) % m, (i+2) % m] for i in range(m)]
        for i in range(m):
            heads = steps[i] + ([0] if i in exceptional else [])
            assert all(f[j] <= f[i]+1 for j in heads)
            assert (i in exceptional) or 0 not in heads
        assert f[2] == f[0]+1
        assert all(sum(f[j]-f[i] for j in steps[i]) == 1 for i in (0, 2))
        assert set(steps[cut]) <= exceptional and 2*len(exceptional) > m
        reached = {0}
        for k in range(1, m):
            reached = {j for i in reached for j in steps[i]}
            if k < q:
                assert reached.isdisjoint(exceptional)
            if k <= q:
                assert 0 not in reached
        assert len(reached) == m

        # The large tensor exponents enter only through compressed counts.
        weights = [F(1, factorial(k)) for k in range(q)]
        h = q+1
        N = 2**h-1
        assert F(h+1, N) <= F(2, 3)
        assert all(any(N <= 4*((j << i) % N) <= 3*N for i in range(h)) for j in range(1, N))
        for rate, denominator in ((c, 4), (F(1, 8*h*N), 3)):
            r = (2*denominator*m*q*rate.denominator + cut-1)//cut
            gain = 1-sum(v*(1-rate)**k for k, v in enumerate(weights))/sum(weights)
            assert gain >= rate/2 and gain*F(cut*r, denominator*m) >= q
        P = [[F(j in steps[i], 2) for j in range(m)] for i in range(m)]
        H = [[F(i == j)-F(1, m) for j in range(m)] for i in range(m)]
        psd(lin((1, eye(m)), (-1, mat(tr(P), P)), (F(-1, 2*m*m), H)))
        rate = F(1, 4*m**3)
        t = rate/2
        r0 = (8*m*(q+1)*rate.denominator**2 + cut-1)//cut
        assert rate*t/2-t*t/2 == rate**2/8
        assert rate**2*cut*r0/(8*m) >= q+1

    for h in range(3, 6):
        n = 2**h-1
        binary = {1 << i for i in range(h)}
        T = [[F((j-i) % n in binary, h) for j in range(n)] for i in range(n)]
        H = [[F(i == j)-F(1, n) for j in range(n)] for i in range(n)]
        psd(lin((1, eye(n)), (F(-1, 2), T), (F(-1, 2), tr(T)), (F(-1, h), H)))
        lazy = lin((F(1, 2), eye(n)), (F(1, 2), T))
        psd(lin((1, eye(n)), (-1, mat(tr(lazy), lazy)), (F(-1, 2*h), H)))

    # On a cyclic clock with a two-bit fiber, compare an early Poisson
    # prefix, a finite tail and their mixture. A nonuniform terminal channel
    # is formed from score weights, independently of the prefix.
    for q in (2, 5, 8):
        g = q+1
        n = 4*g
        w = [F(1+i % 3) for i in range(n)]
        out = [{4*((x//4+1) % g)+j for j in V if B[x % 4][j]} for x in range(n)]
        inc = [{x for x in range(n) if y in out[x]} for y in range(n)]
        mass = [sum(w[j] for j in row) for row in out]
        P = [{j: w[j]/mass[x] for j in row} for x, row in enumerate(out)]
        nu = [sum(P[x][j] for x in inc[j])/n for j in range(n)]
        assert sum(nu) == 1
        hP = logs((-p/n, p) for row in P for p in row.values())
        iP = logs((p/n, p/nu[j]) for row in P for j, p in row.items())
        assert iP == combine((1, entropy(nu)), (-1, hP))
        conditional = logs((p/n, p/(g*nu[j])) for row in P for j, p in row.items())
        leftover = logs((p/n, p*len(inc[j])/(n*nu[j])) for row in P for j, p in row.items())
        support = logs((p/n, F(4, len(inc[j]))) for row in P for j, p in row.items())
        assert conditional == combine((1, support), (1, leftover))
        assert iP == combine((1, conditional), (1, logs([(1, g)])))

        powers = [I]
        for _ in range(q+1):
            powers.append(mat(powers[-1], B))

        def response(times):
            norm = sum(F(1, factorial(k)) for k in times)
            Q = [defaultdict(F) for _ in range(n)]
            for x in range(n):
                for k in times:
                    for z, prob in enumerate(powers[k][x % 4]):
                        if prob:
                            for j, p in P[4*((x//4+k) % g)+z].items():
                                Q[x][j] += prob*p/(factorial(k)*norm)
            assert all(sum(row.values()) == 1 for row in Q)
            assert [sum(row.get(j, 0) for row in Q)/n for j in range(n)] == nu
            info = logs((p/n, p/nu[j]) for row in Q for j, p in row.items())
            return norm, Q, info

        a, early, iE = response(range(q))
        b, late, iL = response(range(q, q+2))
        d, both, iM = response(range(q+2))
        assert a+b == d and all(x not in row for x, row in enumerate(early))
        hE = logs((-p/n, p) for row in early for p in row.values())
        score = logs((F(1, n), (sum(w)-w[x])/mass[x]) for x in range(n))
        kl = logs((p/n, p*(sum(w)-w[x])/w[j])
                  for x, row in enumerate(early) for j, p in row.items())
        assert combine((1, hE), (-1, hP)) == combine((1, iP), (-1, iE)) == combine((1, score), (-1, kl))
        reveal = logs((v*p/(d*n), p/both[x][j]) for v, Q in ((a, early), (b, late))
                      for x, row in enumerate(Q) for j, p in row.items())
        hidden = logs((-v*p/(d*n), v*p/(d*both[x][j])) for v, Q in ((a, early), (b, late))
                      for x, row in enumerate(Q) for j, p in row.items())
        assert reveal == combine((a/d, iE), (b/d, iL), (-1, iM))
        assert reveal == combine((1, entropy((a/d, b/d))), (-1, hidden))
    print("Weighted certificates passed for formal entropy, tensor, commutator and fan-in tests.")



def check_full_support_and_boundary():
    """Section 7.3 control permutations and the equal-versus-strict pair (35)."""
    for q in (2, 3, 6, 11, 19):
        m, cut = 4*q+1, 2*q-1
        theta = 1-F(1, 2*m)
        assert theta*F(m-cut, m) > F(1, 2)
        prob = [theta, 1-theta]
        pairs = [(i, j) for i in range(2) for j in range(2)]
        V = [[prob[v]*int(u == j) for u, v in pairs] for i, j in pairs]
        nu = [prob[i]*prob[j] for i, j in pairs]
        assert product([nu], V) == [nu]
        left = [F(i == 0)-theta for i, j in pairs]
        right = [F(j == 0)-theta for i, j in pairs]
        assert all(sum(x*y for x, y in zip(row, left)) == r for row, r in zip(V, right))
        assert sum(p*(x*x-y*y) for p, x, y in zip(nu, left, right)) == 0
        for u in range(cut, m):
            perm = [(z+1) % m if u == m-1 else
                    (0 if z == u else (z+1+int(z < u or z == m-1)) % m)
                    for z in range(m)]
            assert sorted(perm) == list(range(m)) and perm[u] == 0
            assert all((y-z) % m in (1, 2) for z, y in enumerate(perm) if z != u)
            assert perm[0]//2 == perm[2]//2-1
        mass = [F(1, factorial(j)) for j in range(q)]
        for c in (F(1, 128), F(1, 8*(q+1)*(2**(q+1)-1))):
            gain = sum(p*(1-F(1, 2*q))**j*(1-(1-c)**j) for j, p in enumerate(mass))
            assert gain/sum(mass) >= c/4

    for q in (2, 4, 7, 10):
        g = q+1
        beta = F(1, (g+1)**4)
        alpha = 1-beta
        assert 8*alpha/(g+1)**3 > 4*beta
        observed = []
        for s in (g, g+1):
            n = s*g
            val = F(1+q*(1+s), n)
            assert val == 1-F(s-g, n) and (val == 1) == (s == g)
            # The normalized first-layer form has only two scalar means,
            # plus the centered oscillation of the receiving cycle.
            def row(x):
                i, j = x
                out = {(i, (j+1) % s): alpha}
                out.update({((i+1) % g, k): beta/s for k in range(s)})
                return out
            layer = {(0, 0)}
            for _ in range(q):
                layer = {z for y in layer for z in row(y)}
                assert (0, 0) not in layer
            low = []
            for u, w, scale in ((1, 0, 0), (0, 1, 0), (1, 1, 0), (3, -2, 1)):
                h = [F(scale*(2*i+1-s), 3) for i in range(s)]
                assert sum(h) == 0
                f = {(0, 0): F(0), (0, 1): F(u), (0, 2): 2*F(u)}
                f.update({(1, k): w+h[k] for k in range(s)})
                f.update({(2, k): 2*F(w) for k in range(s)})
                def drift(x):
                    return sum(v*(f[y]-f[x]) for y, v in row(x).items())
                def gam(x):
                    return sum(v*(f[y]-f[x])**2 for y, v in row(x).items())/2
                x = (0, 0)
                a, b = drift(x), gam(x)
                c = sum(v*(gam(y)-b-(f[y]-f[x])*(drift(y)-a))
                        for y, v in row(x).items())/2
                var = sum(t*t for t in h)/s
                energy = sum((t-h[i-1])**2 for i, t in enumerate(h))/(2*s)
                assert 2*b == alpha*u*u+beta*(w*w+var)
                assert 2*c == alpha*beta*u*u + beta**2*var + 2*alpha*beta*energy
                assert a == alpha*u+beta*w
                if not scale:
                    low.append((a, b, c))
            observed.append(low)
        assert observed[0] == observed[1]

        # Bias the tight interval toward step 1. Compare two exact rational
        # perturbations, keeping the entire support and the two flat directions.
        d = q+2
        n = q*d+1
        for eps in (F(1, d), F(1, d*d)):
            law = [eps/d+(1-eps)*int(j == 1) for j in range(1, d+1)]
            assert min(law) > 0 and sum(law) == 1 and 2*d < n
            radial = lambda i: (i+d-1)//d
            assert all(radial(i) == 1 and radial(i+d) == 2 for i in range(1, d+1))
            assert all((i+j) % n == i+j for i in range(1, d+1) for j in range(1, d+1))
    print("OK  full-support permutations, stationary memory, common CD and distinct game values")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_curvature()
    check_returns_and_scores()
    check_substitution()
    check_entropy()
    check_weighted()
    check_full_support_and_boundary()
    print("All exact finite checks passed.")
