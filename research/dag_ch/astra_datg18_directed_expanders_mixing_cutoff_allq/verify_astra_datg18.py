#!/usr/bin/env python3
"""DATG 18. Exact finite regression certificates, with no third-party imports.
Integer counts, characteristic coefficients, rational inequalities and symbolic
identities only. Infinite statements and the external asymptotic input are in
report.md. Run with -B -W error. Requires Python 3.10+ on Linux.
"""
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import lcm, comb
import resource

if not __debug__:
    raise RuntimeError("This certificate requires assertions enabled.")


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a, b):
    # Sparse row AXPY, also supports rectangular blocks.
    out = []
    B = [[(j, y) for j, y in enumerate(row) if y] for row in b]
    for row in a:
        v = [0] * len(b[0])
        for i, x in enumerate(row):
            if x:
                for j, y in B[i]:
                    v[j] += x*y
        out.append(v)
    return out


def add(a, b, scale=1):
    return [[x+scale*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def det(a):
    # Bareiss elimination after clearing each row individually.
    m, denom = [], 1
    for row in a:
        d = lcm(*(x.denominator for x in row))
        denom *= d
        m.append([int(x*d) for x in row])
    n, prev = len(m), 1
    for k in range(n-1):
        if not m[k][k]:
            i = next((i for i in range(k+1, n) if m[i][k]), None)
            if i is None:
                return F(0)
            m[i], m[k] = m[k], m[i]
            denom *= -1
        pivot = m[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                value = m[i][j]*pivot - m[i][k]*m[k][j]
                m[i][j], rem = divmod(value, prev)
                assert rem == 0
        prev = pivot
    return F(m[-1][-1], denom)


def char(a):
    # Exact coefficients of det(I-uA), preserving all zero multiplicities.
    t, c, p = [0], [1], eye(len(a))
    for i in range(1, len(a)+1):
        p = mul(p, a)
        t.append(tr(p))
        c.append(-F(sum(c[i-j]*t[j] for j in range(1, i+1)), i))
    assert c[-1] == (-1)**len(a) * det(a)
    return c


def transition(a):
    return [[F(x, sum(row)) for x in row] for row in a]


def interval(n, d):
    return [[int(1 <= (j-i) % n <= d) for j in range(n)] for i in range(n)]


def adjoint(a, pi):
    return [[F(a[j][i]*pi[j], pi[i]) for j in range(len(pi))] for i in range(len(pi))]


def hs(a, pi):
    return sum(F(pi[i]*v*v, pi[j]) for i, row in enumerate(a)
               for j, v in enumerate(row) if v)


def chi(row, pi):
    return sum(F(x*x, y) for x, y in zip(row, pi) if x) - 1


def tv(row, pi):
    return sum(abs(x-y) for x, y in zip(row, pi))*F(1, 2)


def norm_sq_upper(P, pi):
    # Loewner certificate for ||P-Pi||^2 in the stationary metric.
    n = len(P)
    a = [[sum(pi[k]*P[k][i]*P[k][j] for k in range(n))-pi[i]*pi[j]
          for j in range(n)] for i in range(n)]
    def positive(x):
        b = [[int(i == j)*pi[i]*x-a[i][j] for j in range(n)] for i in range(n)]
        for k in range(n):
            if b[k][k] <= 0:
                return False
            for i in range(k+1, n):
                factor = b[i][k]/b[k][k]
                for j in range(k+1, n):
                    b[i][j] -= factor*b[k][j]
        return True
    low, high = F(0), F(1)
    # The closed upper endpoint 1 follows from Jensen.
    for _ in range(9):
        x = (low+high)/2
        if positive(x):
            high = x
        else:
            low = x
    assert high == 1 or positive(high)
    return high


def check_score(a, q, raw, powers, stats):
    n = len(a)
    M = add(eye(n), a, q)
    scale = min(sum(x*b for x, b in zip(raw, row)) for row in M)
    w = [F(x, scale) for x in raw]
    s = [sum(b*x for b, x in zip(row, w)) for row in M]
    K = [[b*x/h for b, x in zip(row, w)] for row, h in zip(M, s)]
    nu = stationary_law(K)
    assert min(nu) > 0 and mul([nu], K)[0] == nu
    u = [x/h for x, h in zip(w, s)]
    S2 = sum(x*x for x in u)
    budget = q*sum(w)-1-(q-1)*S2
    slack = q*sum(nu[i]/nu[j]*w[j]*v*(1-1/s[i])
                  for i, row in enumerate(K) for j, v in enumerate(row) if v)
    assert hs(K, nu)-1 == budget-slack >= 0 and slack >= 0
    p, total = eye(n), 0
    for t, Q in enumerate(powers[1:], 1):
        p = mul(p, K)
        assert tr(p) == sum(x**t for x in u)
        avg = mul([nu], Q)[0]
        var = hs([ [x-y for x, y in zip(row, avg)] for row in Q], nu)
        e = sum(x*chi(row, nu) for x, row in zip(nu, Q))
        assert var == e - chi(avg, nu)
        total += e
        if t < q:
            assert tr(mul(K, Q)) == 0 and (budget-slack)*var >= 1
            if (q-1)*(1-S2)*var <= 1:
                assert sum(w) >= 1
        else:
            assert var*(n-1) >= 1
        stats["score powers"] += 1
    if S2 < 1 and total <= 1/(1-S2)+F(1, n-1):
        assert sum(w) >= 1
    assert min(s) == 1 and sum(w) >= 1  # direct check, independent of hypotheses
    stats["score walks"] += 1


def support_tests(a, q, P, pi, powers, stats):
    n = len(a)
    cond = []
    for y in range(n):
        f = [i for i in range(n) if any(p[y][i] for p in powers[1:q])]
        assert y not in f and all(not a[i][y] for i in f)
        mass = sum(pi[i] for i in f)
        frac = mass/(1-pi[y])
        ref = [x/(1-pi[y]) if i != y else F(0) for i, x in enumerate(pi)]
        row = [pi[i]/mass if i in f else F(0) for i in range(n)]
        assert tv(row, ref) == 1-frac and chi(row, ref) == 1/frac-1
        assert all(not x or x*frac == z for x, z in zip(row, ref))  # exact KL ratio
        price = pi[y]+q*sum(pi[i] for i in range(n) if a[i][y])
        assert price <= pi[y]+q*(1-pi[y]-mass)
        if frac*q >= q-1:
            assert price <= 1
        cond.append(frac)
        s = sum(pi[i] for i in range(n) if a[y][i])
        b = sum(pi[i] for i in range(n) if a[i][y] or i == y)
        assert s*b <= stats["_norm"]**(q-2)*(1-s)*(1-b)
        assert all(chi(Q[y], ref) == (1-pi[y])*(1+chi(Q[y], pi))-1
                   for Q in powers[1:q])
        for t, Q in enumerate(powers[1:], 1):
            B = [j for j in range(n) if any(p[j][y] for p in powers[:q-t+1])]
            assert all(Q[y][j] == 0 for j in B)
            b = sum(pi[j] for j in B)
            missing = sum(x for x, v in zip(pi, Q[y]) if not v)
            dist = tv(Q[y], pi)
            assert dist >= missing >= b >= pi[y]
            assert (1+chi(Q[y], pi))*(1-missing) >= 1
            assert 4*dist**2 <= chi(Q[y], pi) <= (1/pi[y]-1)*stats["_norm"]**t
            lazy = [sum(comb(t, k)*powers[k][y][j] for k in range(t+1))*F(1, 2**t)
                    for j in range(n)]
            z = F(1, 2**t)
            assert lazy[y] == z and tv(lazy, pi) >= max(b-pi[y], abs(z-b), abs(z-pi[y]))
            assert chi(lazy, pi)+1 >= z*z/pi[y]+(1-z)**2/(1-b)
            stats["support rows"] += 1
    if min(cond)*q >= q-1:
        assert all(sum(pi[i]*(q*a[i][j]+int(i == j)) for i in range(n)) <= 1
                   for j in range(n))
        stats["optimized dual passes"] += 1
    if all(x*q == q-1 for x in cond):
        stats["sharp dual passes"] += 1
    if all(stats["_norm"]**(q-1)*(q-1)*(1-pi[y])**2 <= pi[y]*(1+(q-1)*pi[y])
           for y in range(n)):
        assert min(cond)*q >= q-1


def verify_operators():
    stats = dict.fromkeys(("operators", "moments", "set pairs", "score walks",
                           "score powers", "support rows", "optimized dual passes",
                           "sharp dual passes", "diagonal sharpness", "tree returns"), 0)
    for q, d in product((2, 3, 5, 7), (1, 2, 3)):
        n = q*d+1
        ring = interval(n, d)
        # Endpoints at the order-only moment bound and exact exterior exclusions.
        if d == 1:
            H = add([[n*x for x in row] for row in eye(n)], [[1]*n for _ in range(n)], -1)
            assert det(H) == 0 and det([row[:-1] for row in H[:-1]]) > 0
        else:
            def pencil(s):
                return [[n*int(i == j)-s**abs(i-j) for j in range(q+1)] for i in range(q+1)]
            def pd(s):
                h = pencil(s)
                return all(det([row[:i] for row in h[:i]]) > 0 for i in range(1, q+2))
            lo, hi = F(1), F(n)
            for _ in range(12):
                mid = (lo+hi)/2
                if pd(mid):
                    lo = mid
                else:
                    hi = mid
            assert pd(lo) and not pd(hi) and lo**q < n-1
        # Endpoint score-metric projection, including the diagonal correction.
        M = add(eye(n), ring, q)
        p0 = [F(1, n)]*n
        Q = transition([[q-x for x in row] for row in transpose(M)])
        K = transition(M)
        mass = tr(mul(K, Q))
        assert mass == Q[0][0] and mass < 1
        assert (1-mass)**2 == (q-1)*(1-F(1, n))*(hs(Q, p0)-1)
        stats["diagonal sharpness"] += 1
        tests = [ring]
        if d > 1:
            irregular = [row.copy() for row in ring]
            irregular[0][d] = 0
            tests.append(irregular)
        for a in tests:
            P = transition(a)
            pi = stationary_law(P)
            assert min(pi) > 0 and sum(pi) == 1 and mul([pi], P)[0] == pi
            assert max(pi)*(q+1) <= 1
            star = adjoint(P, pi)
            assert mul(star, P) == adjoint(mul(star, P), pi)
            C = add(P, [pi]*n, -1)
            E = hs(C, pi)
            assert E == sum(star[j][i]/sum(a[i]) for j in range(n) for i in range(n))-1
            assert hs(add(C, adjoint(C, pi)), pi) == 2*(E-1)
            norm = stats["_norm"] = norm_sq_upper(P, pi)
            assert E <= (n-1)*norm
            powers, e = [eye(n)], [n-1]
            for t in range(1, q+1):
                B = mul(powers[-1], P)
                powers.append(B)
                assert tr(B) == 0 and tr(add(B, [pi]*n, -1)) == -1
                e.append(hs(B, pi)-1)
                assert e[t] == sum(x*chi(row, pi) for x, row in zip(pi, B))
                assert e[t] <= (n-1)*norm**t
                if a == ring:
                    assert e[t]+1 >= F(n, d**t) and E == F(n, d)-1
                assert all(e[i]*e[t-i] >= 1 for i in range(t+1))
                if t >= 2:
                    assert E*E*norm**(t-2) >= 1
                stats["moments"] += 1
            support_tests(a, q, P, pi, powers, stats)
            check_score(a, q, [1]*n, powers, stats)
            check_score(a, q, [1+(i*i+3*i)%7 for i in range(n)], powers, stats)
            sets = [list(range(i)) for i in range(1, n)]
            if n <= 5:
                sets = [[i for i in range(n) if mask >> i & 1] for mask in range(1, 2**n-1)]
            cuts = [(s, sum(pi[i] for i in s)) for s in sets]
            for t in sorted({1, q-1, q}):
                for U, u in cuts:
                    flow = [sum(pi[i]*powers[t][i][j] for i in U) for j in range(n)]
                    for V, v in cuts:
                        assert (sum(flow[j] for j in V)-u*v)**2 <= norm**t*u*(1-u)*v*(1-v)
                        stats["set pairs"] += 1
            stats["operators"] += 1
        # Trace domination by the regular-tree return counts on both covers.
        # The bipartite even moments equal those of AA^T on one side.
        if d >= 2:
            for deg, B in ((d, mul(ring, transpose(ring))),
                           (2*d, mul(add(ring, transpose(ring)), add(ring, transpose(ring))))):
                walks = [1]
                power = eye(n)
                for step in range(1, 13):
                    nxt = [0]*(len(walks)+1)
                    for j, z in enumerate(walks):
                        if j:
                            nxt[j-1] += z
                        nxt[j+1] += (deg-1 if j else deg)*z
                    walks = nxt
                    if step % 2 == 0:
                        power = mul(power, B)
                        assert tr(power) >= n*walks[0]
                        stats["tree returns"] += 1
    assert stats["sharp dual passes"] >= 12
    del stats["_norm"]
    return stats

# Periodic-orbit splitting and integral in-splitting of a word shift.


def _sp_marked(q, d, h, copies):
    """Length-h base-d words as integers. One lexicographically least phase per orbit."""
    assert h >= 2*q-1 and d >= 2
    size = d**h
    ids = [[v] for v in range(size)]
    orbits, count, common = [], size, 1
    for ell in range(1, q+1):
        k = copies[ell-1]
        assert k*ell > q
        common = lcm(common, (d**(ell*k)-1)//(d**ell-1))
        for word in product(range(d), repeat=ell):
            if any(word >= word[j:]+word[:j] for j in range(1, ell)):
                continue
            orbit = []
            for j in range(ell):
                v = 0
                for i in range(h):
                    v = d*v + word[(j+i) % ell]
                assert len(ids[v]) == 1
                ids[v].extend(range(count, count+k-1))
                count += k-1
                orbit.append(v)
            orbits.append((orbit, k))
    edges = [set() for _ in range(count)]
    for v, fiber in enumerate(ids):
        for x in fiber:
            edges[x] = {(d*v+a) % size for a in range(d)}
    weights = [common]*count
    expected = [1, -d]
    for orbit, k in orbits:
        ell = len(orbit)
        scale = common * (d**ell-1) // (d**(ell*k)-1)
        for j, v in enumerate(orbit):
            w = orbit[(j+1) % ell]
            for i, x in enumerate(ids[v]):
                edges[x].remove(w)
                edges[x].add(ids[w][(i + (j+1 == ell)) % k])
                if i:
                    weights[x] = scale * d**((k-i)*ell-j-1)
            weights[v] = common - sum(weights[x] for x in ids[v][1:])
        factor = [0] * (len(expected) + ell*(k-1))
        for i in range(k):
            for j, c in enumerate(expected):
                factor[ell*i+j] += c
        expected = factor
    assert min(weights) > 0 and sum(weights) == common*size
    for fiber in ids:
        assert sum(weights[v] for v in fiber) == common
    return edges, weights, expected, len(orbits)


def _sp_graph_check(a, weights, d, q, regular):
    """Tests actual reachability in both directions, short returns and balance."""
    n = len(a)
    pred = [set() for _ in a]
    for i, row in enumerate(a):
        assert len(row) == d and i not in row
        for j in row:
            pred[j].add(i)
    for i, inc in enumerate(pred):
        assert sum(weights[x] for x in inc) == d*weights[i]
        assert not regular or len(inc) == d
    for b in (a, pred):
        seen, stack = {0}, [0]
        while stack:
            for y in b[stack.pop()]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        assert len(seen) == n
    for x in range(n):
        reach = {x}
        for _ in range(q):
            reach = {y for z in reach for y in a[z]}
            assert x not in reach
    return pred


def _sp_regularize(a, pred, w, d):
    """An explicit divisible proper incoming subset from d prefix sums."""
    total = sum(w)
    todo = deque(i for i, row in enumerate(pred) if len(row) > d)
    while todo:
        x = todo.popleft()
        if len(pred[x]) <= d:
            continue
        seen, prefix, mass = {0: 0}, [], 0
        for y in pred[x]:
            prefix.append(y)
            mass += w[y]
            if mass % d in seen:
                break
            seen[mass % d] = len(prefix)
        part = set(prefix[seen[mass % d]:])
        assert part and len(part) <= d < len(pred[x])
        value, rem = divmod(sum(w[y] for y in part), d)
        assert rem == 0 and 0 < value < w[x]
        new = len(a)
        w.append(value)
        w[x] -= value
        pred.append(part)
        pred[x] -= part
        for y in part:
            a[y].remove(x)
            a[y].add(new)
        a.append(a[x].copy())
        for y in a[x]:
            pred[y].add(new)
            if len(pred[y]) == d+1:
                todo.append(y)
        if len(pred[x]) > d:
            todo.append(x)
        assert len(a) <= total
    assert sum(w) == total
    return a, w


def _sp_polynomial(a, compress):
    """Independent det(I-uA) via traces and Newton, including every zero tail.

    Before computing large determinants, quotient equal rows by RS -> SR.
    Repeated targets in quotient rows are retained with multiplicity. This
    procedure knows neither the marked orbits nor the in-split history.
    """
    rows = [tuple(sorted(row)) for row in a]
    if compress:
        while True:
            distinct = dict.fromkeys(rows)
            if len(distinct) == len(rows):
                break
            index = {r: i for i, r in enumerate(distinct)}
            ids = [index[r] for r in rows]
            rows = [tuple(sorted(ids[x] for x in r)) for r in distinct]
    n = len(rows)
    traces = [0]*(n+1)
    for x in range(n):
        vec = [0]*n
        vec[x] = 1
        if len(rows[0]) == 2:
            for t in range(1, n+1):
                vec = [vec[i]+vec[j] for i, j in rows]
                traces[t] += vec[x]
        else:
            for t in range(1, n+1):
                vec = [sum(vec[i] for i in row) for row in rows]
                traces[t] += vec[x]
    coeff = [1]
    for t in range(1, n+1):
        value, rem = divmod(-sum(coeff[t-j]*traces[j] for j in range(1, t+1)), t)
        assert rem == 0
        coeff.append(value)
    while coeff[-1] == 0:
        coeff.pop()
    return coeff


def _sp_prefix_quotient(a, w, d, h, q):
    # The original word IDs are 0,...,d^h-1. A marked original word
    # has at least one additional copy. Recover marking from the alphabet,
    # independently of the builder's orbit traversal and weights.
    words = list(product(range(d), repeat=h))
    marked = {x for x in words if any(x[k:] == x[:-k] for k in range(1, q+1))}
    prefixes = {x[:k] for x in marked for k in range(1, h)}
    labels = []
    for i in range(len(a)):
        if i >= len(words) or words[i] in marked:
            label = i
        else:
            label = next(words[i][j:] for j in range(1, h) if words[i][j:] in prefixes)
        labels.append(label)
    code = {key: i for i, key in enumerate(dict.fromkeys(labels))}
    z, mass = [None]*len(code), [0]*len(code)
    for x, row in enumerate(a):
        i = code[labels[x]]
        nxt = {code[labels[y]] for y in row}
        assert len(nxt) == d and (z[i] is None or z[i] == nxt)
        z[i] = nxt
        mass[i] += w[x]
    assert d**q + 1 <= len(z) <= 1 + (3*q-1)*sum(d**j for j in range(1, q+1))
    _sp_graph_check(z, mass, d, q, False)
    return z


def verify_split():
    compressed = saved = 0
    vertices = splits = orbits = regularized = basic = 0
    for q, d, h, copies, balance in (
            (2, 2, 3, (4, 2), True), (2, 3, 3, (3, 3), True),
            (3, 2, 5, (4, 2, 2), True), (3, 2, 6, (6, 3, 2), True),
            (4, 2, 7, (5, 3, 2, 2), False),
            (5, 2, 9, (6, 3, 2, 2, 2), False)):
        a, w, expected, marked = _sp_marked(q, d, h, copies)
        pred = _sp_graph_check(a, w, d, q, False)
        assert _sp_polynomial(a, len(a) > 200) == expected
        if h == 2*q-1:
            z, weights, c, _ = _sp_marked(q, d, h, [1+q//i for i in range(1, q+1)])
            quotient = _sp_prefix_quotient(z, weights, d, h, q)
            assert _sp_polynomial(quotient, len(quotient) > 150) == c
            compressed += 1
            saved += len(z)-len(quotient)
        old = len(a)
        vertices += old
        orbits += marked
        basic += 1
        if balance:
            a, w = _sp_regularize(a, pred, w, d)
            _sp_graph_check(a, w, d, q, True)
            assert len(set(w)) == 1
            assert _sp_polynomial(a, len(a) > 150) == expected
            vertices += len(a)
            splits += len(a)-old
            regularized += 1
    return {"prefix quotients": compressed, "saved states": saved, "marked graphs": basic, "marked orbits": orbits,
            "regularized graphs": regularized, "in-splits": splits,
            "split graph vertices tested": vertices}


# Section 2.6. Quadratic exponential sums in exact finite fields.


def field18_rank(rows, p):
    a = [list(v) for v in rows]
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r, len(a)) if a[k][j] % p), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, p)
        for i in range(r + 1, len(a)):
            t = a[i][j] * inv % p
            if t:
                a[i] = [(x - t*y) % p for x, y in zip(a[i], a[r])]
        r += 1
    return r


class Field18:
    """Power basis, modulus X^m + b X^k + c over F_p."""
    def __init__(self, p, m, k, b, c):
        self.p, self.m, self.k, self.b, self.c = p, m, k, b, c
        self.E = [tuple(int(i == j) for j in range(m)) for i in range(m)]
        self.zero = (0,) * m
        t = self.E[0]
        for _ in range(p):
            t = self.mul(t, self.E[1])
        cols = [self.E[0]]
        for _ in range(1, m):
            cols.append(self.mul(cols[-1], t))
        self.F = list(zip(*cols))
        self.Fs = [[(i,a) for i,a in enumerate(row) if a] for row in self.F]

    def frob(self, x, j=1):
        p = self.p
        for _ in range(j):
            x = tuple(sum(x[i]*a for i,a in row) % p for row in self.Fs)
        return x

    def irreducible(self):
        # X^(p^m) = X mod f proves squarefree. Fixed-space dimension
        # counts factors by CRT since each residue field has p fixed points.
        return (self.frob(self.E[1], self.m) == self.E[1] and
                field18_rank([[a-b for a,b in zip(x,y)]
                              for x,y in zip(self.F,self.E)], self.p) == self.m-1)

    def mul(self, x, y):
        m, k = self.m, self.k
        z = [0] * (2*m-1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    z[i+j] += a*b
        for i in range(2*m-2, m-1, -1):
            z[i-m] -= self.c*z[i]
            z[i-m+k] -= self.b*z[i]
        return tuple(a % self.p for a in z[:m])

    def add(self, *xs):
        return tuple(sum(v) % self.p for v in zip(*xs))

    def setup_trace(self):
        self.T = []
        for e in self.E:
            x, s = e, self.zero
            for _ in range(self.m):
                s = self.add(x, s)
                x = self.frob(x)
            assert x == e and s[1:] == self.zero[1:]
            self.T.append(s[0])
        assert any(self.T)

    def tr(self, x):
        return sum(a*b for a, b in zip(x, self.T)) % self.p

    def step(self, x, q):
        return (x, self.add(self.E[0], self.mul(x,x))) + tuple(
            self.mul(x, self.frob(x,j)) for j in range(1,q))


def field18_norm_witness(F, a, b):
    """Verify squared Gauss norm from radical, polarization and residue counts."""
    q, m, p = len(a), F.m, F.p
    r, d = q-1, p**m
    zero, E, mul, add, tr, fr = F.zero, F.E, F.mul, F.add, F.tr, F.frob

    def phase(x):
        return tr(add(*(mul(u, v) for u, v in zip((b,)+a, F.step(x,q)))))

    def radical(h):
        L = add(mul(a[0], h), mul(a[0], h),
                *(add(mul(a[j], fr(h,j)), fr(mul(a[j],h),m-j))
                  for j in range(1,q)))
        y = fr(mul(a[0],h),r)
        assert fr(L,r) == add(y,y,*(add(mul(fr(a[j],r),fr(h,r+j)),
                                         fr(mul(a[j],h),r-j))
                                     for j in range(1,q)))
        return L

    B = [[tr(mul(v,y)) for v in E] for y in map(radical,E)]
    assert B == list(map(list, zip(*B)))
    ell = [tr(mul(b,e)) for e in E]
    rank = field18_rank(B,p)
    assert rank >= m - 2*r or not any(u != zero for u in a)
    norm = d * p**(m-rank) if field18_rank(B+[ell],p) == rank else 0
    assert 0 <= norm <= d * p**(2*r) < d*d
    c = phase(zero)
    assert all((phase(e)-c-ell[i]-B[i][i]*pow(2,-1,p)) % p == 0
               for i,e in enumerate(E))
    assert all((phase(add(E[i],E[(i+1)%m]))-phase(E[i])-
                phase(E[(i+1)%m])+c-B[i][(i+1)%m]) % p == 0 for i in range(m))
    if d <= 3125:
        h = [0] * p
        for x in product(range(p), repeat=m):
            h[phase(x)] += 1
        ac = [sum(h[j]*h[(j+k)%p] for j in range(p)) for k in range(p)]
        # |sum h_j zeta^j|^2 evaluated in Z[zeta], all off-zero
        # coefficients equal by the cyclotomic relation.
        assert sum(h) == d and len(set(ac[1:])) == 1 and ac[0]-ac[1] == norm
    return norm


def verify_field():
    # (q,p,m,k,b,c) defines the graph and the field modulus.
    cases = [(2,3,3,1,2,1), (2,3,4,1,1,2), (3,5,5,1,4,1),
             (3,5,8,1,0,2), (4,5,7,1,1,1), (4,5,12,1,1,4),
             (5,7,16,1,2,3), (6,7,20,2,2,3), (7,11,24,1,1,2)]
    grams = modes = full = sharp = sufficient = 0
    for q,p,m,k,b,c in cases:
        assert all(p % i for i in range(2,p)) and p > q and m > 2*(q-1)
        F = Field18(p,m,k,b,c)
        assert F.irreducible()
        F.setup_trace()
        E, z = F.E, F.zero
        for t in range(1,q+1):
            xs = E[1:t] + [tuple(-sum(e[j] for e in E[1:t]) % p for j in range(m))]
            assert F.add(*xs) == z and 0 < t < p
            X = [[F.frob(x,i) for x in xs] for i in range(q)]
            assert all(F.add(*row) == z for row in X)
            S = [F.add(*col) for col in zip(*(F.step(x,q) for x in xs))]
            assert S[0] == z and any(s != z for s in S[1:])
            for i in range(q):
                for j in range(i,q):
                    g = F.add(*(F.mul(u,v) for u,v in zip(X[i],X[j])))
                    if i == j:
                        g = F.add(g, *(E[0] for _ in xs))
                    assert g == F.frob(S[1+j-i],i)
            grams += 1
        d = p**m
        n = d**(q+1)
        assert (n-1)*p**(2*(q-1)*(q+2))*d <= d**(q+2)*p**(2*(q-1)*(q+2))
        assert d**q < n and 1+q*d <= n
        # Test the regular spectral CH criterion without extracting roots.
        if (q-1)**2 * p**(2*(q-1)*(q-2)) < d**(q-2):
            assert (n-d)**2 > (q-1)**2*d**2
            sufficient += 1
        for a,lin in [((z,)*q, E[0]), ((z,)*(q-1)+(E[0],), z),
                      (tuple(E[:q]), E[q]), ((E[0],)+(z,)*(q-1), E[1])]:
            norm = field18_norm_witness(F,a,lin)
            if a == (z,)*q:
                assert norm == 0
            if lin == z and m % (4*(q-1)) == 0:
                assert norm == d*p**(2*(q-1))
                sharp += 1
            modes += 1
            full += int(d <= 3125)
    return dict(fields=len(cases), field_grams=grams, field_modes=modes,
                field_full_sums=full, field_exact_maxima=sharp, field_CH_passes=sufficient)
# Exact ordering in Proposition 6.1, with y = zeta^k + zeta^(-k).


def _mx_diff(p, r):
    return [a - (r[i] if i < len(r) else 0) for i, a in enumerate(p)]


def _mx_sign(p, x, den):
    # Sign of p(x/den) without algebraic-number software.
    value, scale = 0, 1
    for c in reversed(p):
        value = value*x + c*scale
        scale *= den
    return (value > 0) - (value < 0)


def _mx_isolate(p, n):
    # Disjoint sign-changing intervals and exact mesh roots. The degree
    # count below certifies exhaustion without assuming root separation.
    den = n*n
    last = _mx_sign(p, -2*den, den)
    assert last
    roots = []
    for x in range(-2*den + 1, 2*den + 1):
        sign = _mx_sign(p, x, den)
        if sign == 0:
            roots.append((F(x, den), F(x, den)))
        elif last * sign < 0:
            lo, hi, s = x-1, x, den
            for _ in range(24):
                mid = lo+hi
                lo, hi, s = 2*lo, 2*hi, 2*s
                side = _mx_sign(p, mid, s)
                if not side:
                    lo = hi = mid
                    break
                if side == last:
                    lo = mid
                else:
                    hi = mid
            roots.append((F(lo, s), F(hi, s)))
        last = sign
    assert len(roots) == len(p)-1
    assert all(a[1] < b[0] for a, b in zip(roots, roots[1:]))
    return roots


def _mx_range(p, root):
    left, right = root
    a = b = 0
    for c in reversed(p):
        products = (a*left, a*right, b*left, b*right)
        a = c + min(products)
        b = c + max(products)
    return a, b


def verify_interval_max():
    count = modes = 0
    for q in (2, 3, 5, 8):
        for d in (1, 2, 3, 5):
            n = q*d + 1
            m = n//2
            # C_j(y) = z^j + z^(-j) when y=z+1/z.
            C = [[2], [0, 1]]
            for _ in range(2, m+1):
                C.append(_mx_diff([0]+C[-1], C[-2]))
            if n % 2:
                # 1 + sum_{j=1}^m C_j is the symmetric geometric sum.
                p = [1] + [0]*m
                for poly in C[1:]:
                    for j, c in enumerate(poly):
                        p[j] += c
                roots = _mx_isolate(p, n)
            else:
                # (z^m-z^(-m))/(z-z^(-1)), with the -2 endpoint added.
                old, p = [], [1]
                for _ in range(1, m):
                    old, p = p, _mx_diff([0]+p, old)
                roots = [(F(-2), F(-2))] + _mx_isolate(p, n)
            # H = |sum_{a=1}^d z^a|^2. Check the squared sine ratio in Z[y].
            H = [d] + [0]*(d-1)
            for i in range(1, d):
                for j, c in enumerate(C[i]):
                    H[j] += (d-i)*c
            assert _mx_diff([2*x for x in H]+[0], [0]+H) == _mx_diff([2]+[0]*d, C[d])
            bands = [_mx_range(H, r) for r in roots]
            assert len(bands) == m
            if d > 1:
                assert 0 < bands[-1][0] <= bands[-1][1] < d*d
                assert all(hi < bands[-1][0] for _, hi in bands[:-1])
            else:
                assert all(a == b == 1 for a, b in bands)
            count += 1
            modes += m
    return {"interval maxima": count, "isolated cosine values": modes}

# Section 6. Independent integer walks, character inversion and transport.


def _pr_step(v, a, b, d):
    """Multiply by a+b(z+...+z^d) on one cyclic digit."""
    n = len(v)
    return [a * x + b * sum(v[(i - j) % n] for j in range(1, d + 1))
            for i, x in enumerate(v)]


def _pr_inclusion(n, d, t, a, b):
    """Count bounded compositions independently of cyclic convolution."""
    out = [a ** t] + [0] * (n - 1)
    for k in range(1, t + 1):
        mult = comb(t, k) * a ** (t - k) * b ** k
        if not mult:
            continue
        for x in range(k, k * d + 1):
            out[x % n] += mult * sum(
                (-1) ** j * comb(k, j) * comb(x - j * d - 1, k - 1)
                for j in range((x - k) // d + 1))
    return out


def _pr_transport(v, d):
    """Primal quantile coupling and the prefix lower bound, integer masses."""
    n, z = len(v), sum(v)
    total = z * n
    gaps, h = [], 0
    for c in v:
        h += z - n * c
        gaps.append(h)
    shift = max(gaps)
    mass = [0] * n
    i = cost = wrap = graph = 0
    for x, c in enumerate(v):
        end = i + n * c
        while i < end:
            y, offset = divmod((i + shift) % total, z)
            amount = min(end - i, z - offset)
            mass[y] += amount
            advance = (y - x) % n
            wrap += amount * (y < x)
            cost += amount * advance
            graph += amount * ((advance + d - 1) // d)
            i += amount
    assert mass == [z] * n and wrap == shift
    assert cost == n * shift - sum(gaps)
    assert cost <= d * graph < cost + d * total


def _pr_entropy(c, p):
    """Check the KL chain identity as formal linear forms in log(integer)."""
    z = sum(c)
    if p == 0 or p == z:
        return
    residual = c.copy()
    residual[0] -= p
    assert residual[0] >= 0
    terms = {}

    def add(key, m):
        if key > 1:
            terms[key] = terms.get(key, 0) + m

    def divergence(w, sign):
        s = sum(w)
        add(len(w), sign * s)
        add(s, -sign * s)
        for y in w:
            add(y, sign * y)

    # z*(mean conditional KL - mixture KL - H(event) + H(event | X)).
    divergence(residual, 1)
    add(len(c), p)
    divergence(c, -1)
    for r, sign in ((z, -1), (c[0], 1)):
        add(r, sign * r)
        add(p, -sign * p)
        add(r - p, -sign * (r - p))
    assert all(v == 0 for v in terms.values())


def _pr_words(q, d, m, hold, stats):
    n = q * d + 1
    N = n ** m
    D = (N - 1) // q
    digits = list(product(range(n), repeat=m))
    # Direct definition by the first differing digit, no Fourier data.
    adj = []
    for x in digits:
        row = []
        for i, y in enumerate(digits):
            if x != y:
                delta = next((b - a) % n for a, b in zip(x, y) if a != b)
                if delta <= d:
                    row.append(i)
        assert len(row) == D
        adj.append(row)
    assert sorted(y for row in adj for y in row) == [i for i in range(N) for _ in range(D)]
    c = [1] + [0] * (N - 1)
    prefix = c.copy()
    levels = [[1] + [0] * (n - 1) for _ in range(m)]
    base = (1 + hold) * D
    # Infinite-word projection makes extra holds of probability (1-alpha)/N.
    a0, b0 = (N * hold + 1) * D, N - 1
    prev = F(1)
    for t in range(q + 5):
        z = base ** t
        assert sum(c) == z and sum(prefix) == z * N ** t
        assert all(w >= 0 for w in c)
        if hold == 0 and 1 <= t <= q:
            assert not c[0]
        # Exact Fourier inversion using sum_{k != 0} zeta^(kh) = n[0=h]-1.
        totals = [sum(h) for h in levels]
        for i, x in enumerate(digits):
            rhs = z
            for j, k in enumerate(x):
                rhs += n ** j * (n * levels[j][k] - totals[j])
                if k:
                    break
            assert N * c[i] == rhs
        ss = sum(n ** j * (n * sum(y*y for y in h) - sum(h) ** 2)
                 for j, h in enumerate(levels))
        assert ss == N * sum(y*y for y in c) - z*z
        if t == 1 and not hold:
            assert F(ss, z*z) == F(N, D) - 1
        top = [sum(c[k * (N//n):(k+1) * (N//n)]) for k in range(n)]
        assert top == levels[0]
        assert all(c[i] * (N//n) == top[x[0]]
                   for i, x in enumerate(digits) if x[0] != 0)
        tv = F(sum(abs(N * y - z) for y in c), 2*N*z)
        tv_top = F(sum(abs(n * y - z) for y in top), 2*n*z)
        beta = F(hold * D + (N//n - 1)//q, base)
        assert 0 <= tv - tv_top <= min(beta ** t, F(1, n))
        assert tv <= prev and 4 * tv ** 2 <= F(ss, z*z)
        prev = tv
        err = sum(abs(y * N**t - u) for y, u in zip(c, prefix))
        assert F(err, 2*z*N**t) <= F(t, N*(1 + hold))
        _pr_transport(top, d)
        if t and hold:
            _pr_entropy(c, (hold*D)**t)
            # Exact no-move atom decomposition of (6.9) including its cross term.
            atom = (hold*D)**t
            residual = c.copy()
            residual[0] -= atom
            moved = z-atom
            assert sum(residual) == moved and min(residual) >= 0
            assert N*max(residual) <= (q+1)*moved
            centered = N*sum(u*u for u in residual)-moved**2
            assert ss == (N-1)*atom**2 + centered + 2*atom*(N*residual[0]-moved)
            # Removing the no-move event from every Fourier mode.
            removed = 0
            for j, h in enumerate(levels):
                tmp = h.copy()
                tmp[0] -= atom
                removed += n**j*(n*sum(u*u for u in tmp)-sum(tmp)**2)
            assert removed == centered
            stats["atom splits"] += 1
            stats["KL chain rules"] += 1
        stats["tower profiles"] += 1
        stats["Fourier entries"] += N
        nxt = [hold * D * y for y in c]
        pnxt = [a0 * u for u in prefix]
        for i, row in enumerate(adj):
            for k in row:
                nxt[k] += c[i]
                pnxt[k] += b0 * prefix[i]
        c, prefix = nxt, pnxt
        for j, h in enumerate(levels):
            suffix = n ** (m - j - 1)
            levels[j] = _pr_step(h, hold * D + (suffix - 1)//q, suffix, d)


def verify_profiles():
    stats = dict.fromkeys(("interval profiles", "tower profiles",
                           "Fourier entries", "KL chain rules", "atom splits"), 0)
    for q, d, hold in product((2, 3, 5, 8), (1, 2, 3, 5), (0, 1)):
        n = q*d + 1
        v = [1] + [0] * (n - 1)
        # hold=1 gives alpha=1/3, distinct from the tower tests at 1/2.
        a, b = hold*d, 2
        denom = a + b*d
        mean = F(b*sum(range(1, d+1)), denom)
        var = F(b*sum(i*i for i in range(1, d+1)), denom) - mean*mean
        beta = F(a, denom)
        assert var == ((1-beta) * (d*d-1) / 12
                       + beta*(1-beta)*(d+1)**2 / 4)
        prev = F(1)
        for t in range(2*q+6):
            assert v == _pr_inclusion(n, d, t, a, b)
            z = denom**t
            assert sum(v) == z
            tv = F(sum(abs(n*y-z) for y in v), 2*n*z)
            assert tv <= prev
            if not hold and 1 <= t <= q:
                assert [j for j, y in enumerate(v) if y] == list(range(t, t*d+1))
            if d == 1 and not hold:
                assert tv == F(n-1, n)
            _pr_transport(v, d)
            stats["interval profiles"] += 1
            prev = tv
            v = _pr_step(v, a, b, d)
    for q, d, m in ((2, 1, 3), (2, 2, 3), (2, 3, 2), (3, 1, 3),
                    (3, 2, 2), (3, 3, 2), (5, 1, 3), (5, 2, 2),
                    (6, 1, 2), (7, 2, 2)):
        for hold in (0, 1):
            _pr_words(q, d, m, hold, stats)
    return stats


# Section 7. Long path memories, cuts and residuals.


def _mem_graph(q, d, m, r, inflate):
    n = q * d + 1
    if inflate:
        b = d ** (m - 1)
        out = [[((x // b + j) % n) * b + c
                for j in range(1, d + 1) for c in range(b)] for x in range(n * b)]
        proj = [x // b for x in range(n * b)]
    else:
        points = list(product(range(n), repeat=m))
        code = {x: i for i, x in enumerate(points)}
        out = [[code[tuple((u + j) % n for u, j in zip(x, a))]
                for a in product(range(1, d + 1), repeat=m)] for x in points]
        proj = [x[0] for x in points]
    paths = [(i,) for i in range(len(out))]
    for _ in range(r):
        paths = [x + (j,) for x in paths for j in out[x[-1]]]
    index = {x: i for i, x in enumerate(paths)}
    adj = [[index[x[1:] + (j,)] for j in out[x[-1]]] for x in paths]
    words = [tuple((proj[v] - proj[u]) % n for u, v in zip(x, x[1:])) for x in paths]
    return out, paths, adj, words


def _mem_move(row, adj):
    nxt = [0] * len(adj)
    for i, v in enumerate(row):
        if v:
            for j in adj[i]:
                nxt[j] += v
    return nxt


def _mem_tv(row):
    n, z = len(row), sum(row)
    return F(sum(abs(x * n - z) for x in row), 2 * n * z)


def _mem_chi(row):
    return F(len(row) * sum(x*x for x in row), sum(row)**2) - 1


def _mem_structure(adj, q):
    # Check strong connectivity in both directions, every forbidden return,
    # and the singleton bound on the intersection forced by module boundaries.
    n = len(adj)
    out = [sum(1 << v for v in row) for row in adj]
    inc = [0] * n
    for i, row in enumerate(adj):
        assert len(row) == len(set(row))
        for j in row:
            inc[j] |= 1 << i
    assert all(x.bit_count() == len(adj[0]) for x in inc)
    for sets in (out, inc):
        seen, todo = 1, 1
        while todo:
            bit = todo & -todo
            todo -= bit
            found = sets[bit.bit_length() - 1] & ~seen
            seen |= found
            todo |= found
        assert seen == (1 << n) - 1
    assert all((a & b).bit_count() <= 1 for a in out for b in inc)
    reach = out
    for _ in range(q):
        assert all((a >> i) & 1 == 0 for i, a in enumerate(reach))
        nxt = []
        for row in adj:
            mask = 0
            for j in row:
                mask |= reach[j]
            nxt.append(mask)
        reach = nxt
    if n <= 48:
        # Independent pair-closure test for primality.
        for i in range(n):
            for j in range(i):
                members = (1 << i) | (1 << j)
                todo = 1 << j
                while todo and members.bit_count() < n:
                    bit = todo & -todo
                    todo -= bit
                    k = bit.bit_length() - 1
                    add = ((out[i] ^ out[k]) | (inc[i] ^ inc[k])) & ~members
                    members |= add
                    todo |= add
                assert members.bit_count() == n


def _mem_char(adj):
    # Coefficients of det(I-uA) via every integral trace.
    n = len(adj)
    sums = [0] * (n + 1)
    for start in range(n):
        row = [int(i == start) for i in range(n)]
        for k in range(1, n + 1):
            row = _mem_move(row, adj)
            sums[k] += row[start]
    c = [1]
    for k in range(1, n + 1):
        z = -sum(sums[j] * c[k-j] for j in range(1, k+1))
        assert z % k == 0
        c.append(z // k)
    return c


def _mem_positive(a):
    # Sylvester test by fraction-free elimination on a symmetric integer matrix.
    prev = 1
    for k in range(len(a)):
        z = a[k][k]
        assert z > 0
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = z * a[i][j] - a[i][k] * a[k][j]
                assert num % prev == 0
                a[i][j] = num // prev
        prev = z


def _mem_flow(base, adj, r):
    # Certify a rational centered norm bound for the base and test its
    # additive-gap and conductance consequences, enumerating every small cut.
    n, v, D = len(base), len(adj), len(base[0])
    c = 2 * n * n
    a = [[n * int(j in row) - D for j in range(n)] for row in base]
    _mem_positive([[(n * D * (c-1))**2 * int(i == j)
                    - c*c*sum(row[i]*row[j] for row in a)
                    for j in range(n)] for i in range(n)])
    h = c * (r+1)**2
    _mem_positive([[2 * D * (v * (h-1) * int(i == j) + h)
                    - h * v * (int(j in adj[i]) + int(i in adj[j]))
                    for j in range(v)] for i in range(v)])
    out = [sum(1 << x for x in row) for row in adj]
    phi = F(1)
    for s in range(1, 1 << v):
        size = s.bit_count()
        if 2*size <= v:
            e = sum((mask & ~s).bit_count() for i, mask in enumerate(out) if s >> i & 1)
            phi = min(phi, F(e, size * D))
    assert phi >= F(1, 2 * c * (r+1))


def verify_memory():
    cases = profiles = lazy = chars = cuts = markers = 0
    # (q,d,m,r,independent blowup)
    tests = [(q, d, 1, r, False) for q in (2, 3, 5, 7)
             for d, r in ((2, 1), (2, 3), (3, 2))]
    tests += [(q, 2, 2, 1, inflate) for q in (2, 3, 5) for inflate in (False, True)]
    tests += [(2, 2, 2, 2, False), (3, 2, 2, 2, True), (2, 2, 3, 1, True)]
    for q, d, m, r, inflate in tests:
        n, D = q*d + 1, d**m
        base, paths, adj, words = _mem_graph(q, d, m, r, inflate)
        N, V = len(base), len(adj)
        assert V == N * D**r and V >= 1 + q*D
        _mem_structure(adj, q)
        cases += 1
        if V <= 45:
            assert _mem_char(adj) == _mem_char(base) + [0] * (V-N)
            chars += 1
        if V <= 14:
            _mem_flow(base, adj, r)
            cuts += 1
        # Indicator correlation exactly one, and the orthogonal shift basis.
        assert all(all(paths[j][0] == paths[i][1] for j in row)
                   for i, row in enumerate(adj))
        fs = [[d * int(w[k] == 1) - 1 for w in words] for k in range(r)]
        for k, f in enumerate(fs):
            assert sum(f) == 0
            assert all(sum(a*b for a, b in zip(f, g)) == V*(d-1)*int(k == l)
                       for l, g in enumerate(fs))
            assert all(sum(f[j] for j in row) == (D*fs[k+1][i] if k+1 < r else 0)
                       for i, row in enumerate(adj))
        for a, b in ((1, 2), (3, 4), (1, 1)):
            # v scaled by b^(r-1), and b*D*(K-zI)v. No irrational norms.
            v = [sum(f[i]*a**(r-k-1)*b**k for k, f in enumerate(fs)) for i in range(V)]
            error = [b*sum(v[j] for j in row) - a*D*v[i] for i, row in enumerate(adj)]
            assert error == [-D*a**r*x for x in fs[0]]
            assert sum(x*x for x in v) == V*(d-1)*sum(a**(2*k)*b**(2*(r-1-k)) for k in range(r))
        circ = [[(i+k) % n for k in range(1, d+1)] for i in range(n)]
        for start in (0, V-1):
            rows = [[int(i == start) for i in range(V)]]
            lazy_row = rows[0]
            main_row = [int(i == paths[start][-1]) for i in range(N)]
            single = [1] + [0]*(n-1)
            distances = []
            for t in range(r + 9):
                row = rows[-1]
                assert sum(row) == D**t
                if t <= r:
                    assert set(row) <= {0, 1}
                    assert _mem_tv(row) == 1 - F(D**t, V)
                    assert _mem_chi(row) == N * D**(r-t) - 1
                if t >= r:
                    # Pointwise equality of likelihood ratios also certifies KL.
                    assert row == [main_row[x[0]] for x in paths]
                    assert _mem_tv(row) == _mem_tv(main_row)
                    assert _mem_chi(row) == _mem_chi(main_row)
                    if not inflate:
                        assert 1+_mem_chi(row) == (1+_mem_chi(single))**m
                    elif t > r:
                        assert _mem_tv(row) == _mem_tv(single)
                    distances.append(_mem_tv(main_row))
                    main_row = _mem_move(main_row, base)
                    single = _mem_move(single, circ)
                profiles += 1
                # K_alpha at alpha=1/2 by recursion and independent binomial mixture.
                weights = [comb(t, i)*D**(t-i) for i in range(t+1)]
                assert lazy_row == [sum(c*p[j] for c, p in zip(weights, rows)) for j in range(V)]
                if t > r:
                    b0 = min(t-r, r)
                    lo = F(sum(comb(t, i) for i in range(r-b0+1)), 2**t)
                    hi = F(sum(comb(t, i) for i in range(r+b0)), 2**t)
                    assert lo - F(1, D**(b0-1)*N*(D-1)) <= _mem_tv(lazy_row) <= hi + distances[b0]
                    lazy += 1
                lazy_row = [D*x + y for x, y in zip(lazy_row, _mem_move(lazy_row, adj))]
                rows.append(_mem_move(row, adj))
    # Enumerate the independent word factor to test long-memory cuts directly.
    for d, r in ((2, 8), (2, 11), (3, 8)):
        ell = 1
        while d**ell < 2*r:
            ell += 1
        h, mark = r-ell+1, (0,)*(ell-1) + (1,)
        event = {w for w in product(range(d), repeat=r)
                 if any(w[j:j+ell] == mark for j in range(h))}
        e = sum(w[1:] + (a,) not in event for w in event for a in range(d))
        p = F(1, d**ell)
        assert h*p - comb(h, 2)*p*p <= F(len(event), d**r) <= h*p <= F(1, 2)
        assert F(e, d*len(event)) <= F(2, h) <= F(4, r)
        markers += 1
    return dict(memory_graphs=cases, memory_rows=profiles, memory_lazy=lazy,
                memory_determinants=chars, memory_full_cuts=cuts, memory_markers=markers)


# Stationary linear algebra and the prime extensions in Section 7.4.


def stationary_law(L):
    # Solve pi L = pi with one equation replaced by normalization.
    n = len(L)
    a = [[L[j][i] - int(i == j) for j in range(n)] + [F(0)] for i in range(n-1)]
    a.append([F(1)] * (n + 1))
    for j in range(n):
        i = next(i for i in range(j, n) if a[i][j])
        a[j], a[i] = a[i], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j]*y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def certify_positive(a):
    # Outward rational enclosure. Entry errors after scaling have norm at
    # most n, so strict positivity of floor(M*a)-nI suffices. Use Bareiss.
    n, M = len(a), 10**22
    z = [[(M*x.numerator)//x.denominator - n*int(i == j)
          for j, x in enumerate(row)] for i, row in enumerate(a)]
    prev = 1
    for k in range(n):
        pivot = z[k][k]
        assert pivot > 0
        for i in range(k+1, n):
            for j in range(i, n):
                v = pivot*z[i][j] - z[k][i]*z[k][j]
                z[i][j], rem = divmod(v, prev)
                assert rem == 0
        prev = pivot


def _portal_check(q, d, b):
    # Old C_(q+1), base I(N,d) with equally spaced disjoint portal balls.
    # The proof requires no hypothetical violating weights for this test.
    g, width = q+1, (q-2)*d+2
    N = g * width
    assert N > q*d
    v = N+g
    classes = [0]*g + [1 + i % width for i in range(N)]
    out, targets = [], []
    for u in range(g):
        out.append({(u+1)%g: F(1, b+1), g+u*width: F(b, b+1)})
    for i in range(N):
        u, h = divmod(i, width)
        dist = (h+d-1)//d
        near = [(j, k) for j in range(g) for k in range(q-1)
                if k <= (i-j*width) % N <= k*d]
        if near:
            assert {s for s, _ in near} == {u} and min(k for _, k in near) == dist
            y = (u+dist+1) % g
            heads = {y, (y+1)%g}
            # Coefficientwise score domination and excursion compression.
            for z in range(g):
                assert q * int(z in heads) >= int(z == y) + q * int(z == (y+1) % g)
            assert all(1 <= (z-u) % g <= dist+2 for z in heads)
        else:
            heads = set(range(g))
        targets.append(heads)
        denom = d*(b-1)+len(heads)
        row = {x: F(1, denom) for x in heads}
        row.update({g+(i+k)%N: F(b-1, denom) for k in range(1, d+1)})
        out.append(row)
    assert any(len(h) == g for h in targets)
    lump = [[F(0)]*(width+1) for _ in range(width+1)]
    for i in range(v):
        vals = [F(0)]*(width+1)
        for j, val in out[i].items():
            vals[classes[j]] += val
        assert sum(vals) == 1
        if any(lump[classes[i]]):
            assert lump[classes[i]] == vals
        lump[classes[i]] = vals
    weights = stationary_law(lump)
    pi = [weights[i]/g for i in classes]
    assert sum(pi) == 1 and min(pi) > 0
    assert all(sum(pi[j]*out[j].get(i, 0) for j in range(v)) == pi[i] for i in range(v))
    if b > 20:
        # Certify sigma < 1 - 1/(4N^2) on the cell quotient by stationary
        # centering and on the zero-sum label subspace by a weighted norm bound.
        bound = 1 - F(1, 4*N*N)
        gram = [[pi[i]*pi[j] + int(i == j)*bound**2*pi[i]
                 for j in range(v)] for i in range(v)]
        for k, row in enumerate(out):
            for i, p in row.items():
                for j, t in row.items():
                    gram[i][j] -= pi[k]*p*t
        certify_positive(gram)
        assert max(pi[g:]) / min(pi[g:]) < (b-1)**2 * bound**2
        assert all(F(1, 4*N*d) < b*x < 2 for x in pi[:g])
    # For a pair of old states with equal stationary mass, compare the two
    # products in the conjugated basis without extracting any square roots.
    assert pi[0] == pi[1]
    forward = sum(pi[0]*out[0].get(k, 0)*out[1].get(k, 0)/pi[k] for k in range(v))
    backward = sum(pi[k]*out[k].get(0, 0)*out[k].get(1, 0)/pi[0] for k in range(v))
    assert backward > forward
    if b > 20:
        return 0
    # Construct the actual simple graph separately from the quotient.
    size = g + N*b
    def loc(i, j):
        return g + i*b + j
    adj = [[(u+1)%g] + [loc(u*width, j) for j in range(b)] for u in range(g)]
    for i in range(N):
        for j in range(b):
            adj.append(sorted(targets[i]) + [loc((i+k)%N, l) for k in range(1, d+1)
                                             for l in range(b) if l != j])
    cells = list(range(g)) + [g+i//b for i in range(N*b)]
    stationary = pi[:g] + [pi[c]/b for c in cells[g:]]
    col = [F(0)]*size
    masks, rev = [], [0]*size
    for i, row in enumerate(adj):
        masses = {}
        for j in row:
            col[j] += stationary[i]/len(row)
            rev[j] |= 1 << i
            masses[cells[j]] = masses.get(cells[j], 0) + F(1, len(row))
        assert masses == out[cells[i]]
        masks.append(sum(1 << j for j in row))
    assert col == stationary
    # The old-cycle strategies simultaneously certify sharp weighted CH.
    assert min(int(i < g)+q*sum(j < g for j in row) for i, row in enumerate(adj)) == g
    assert max(int(i < g)+q*sum(i in adj[j] for j in range(g)) for i in range(size)) == g
    for edges in (masks, rev):
        seen = todo = 1
        while todo:
            bit = todo & -todo
            todo -= bit
            x = edges[bit.bit_length()-1] & ~seen
            seen |= x
            todo |= x
        assert seen == (1 << size)-1
    reach = masks
    for _ in range(q):
        assert all(not (x >> i & 1) for i, x in enumerate(reach))
        nxt = []
        for row in adj:
            value = 0
            for j in row:
                value |= reach[j]
            nxt.append(value)
        reach = nxt
    for i in range(size):
        for j in range(i):
            seen, todo = (1 << i) | (1 << j), 1 << j
            while todo and seen.bit_count() < size:
                bit = todo & -todo
                todo -= bit
                k = bit.bit_length()-1
                x = ((masks[i]^masks[k]) | (rev[i]^rev[k])) & ~seen
                seen |= x
                todo |= x
            assert seen.bit_count() == size
    # Exact adjoint density contraction on the label component. Start in each
    # kind of cell and compare full chi-square with the directly lumped law.
    checks = 0
    for root in (0, g, size-1):
        row = [F(int(x == root)) for x in range(size)]
        for t in range(max(q, 2*q-4)+4):
            collapsed = [F(0)]*v
            for x, p in enumerate(row):
                collapsed[cells[x]] += p
            full = sum(x*x/y for x, y in zip(row, stationary)) - 1
            main = sum(x*x/y for x, y in zip(collapsed, pi)) - 1
            extra = sum((row[x]-collapsed[cells[x]]/b)**2/stationary[x]
                        for x in range(g, size))
            assert full == main + extra
            if t:
                assert extra <= last * max(pi[g:])/min(pi[g:])/(b-1)**2
            last = extra
            nxt = [F(0)]*size
            for i, mass in enumerate(row):
                for j in adj[i]:
                    nxt[j] += mass/len(adj[i])
            row = nxt
            checks += 1
    return checks


def verify_portals():
    tests = [(2, 2), (3, 2), (4, 3), (5, 2)]
    checks = sum(_portal_check(q, d, 3) for q, d in tests)
    for q, d in tests:
        _portal_check(q, d, 10**8)
    return dict(portal_graphs=len(tests), portal_norms=len(tests), portal_rows=checks)


# Section 4. Weighted line graphs and arbitrary substitutions.


def line_matrix(a, r):
    paths = [(i,) for i in range(len(a))]
    for _ in range(r):
        paths = [x+(j,) for x in paths for j, w in enumerate(a[x[-1]]) if w]
    number = {x: i for i, x in enumerate(paths)}
    b = [[0]*len(paths) for _ in paths]
    E = [[0]*len(a) for _ in paths]
    C = [[0]*len(paths) for _ in a]
    for i, x in enumerate(paths):
        E[i][x[-1]] = 1
        c = 1
        for j, k in zip(x, x[1:]):
            c *= a[j][k]
        C[x[0]][i] = c
        for j, w in enumerate(a[x[-1]]):
            if w:
                b[i][number[x[1:]+(j,)]] = w
    return paths, b, E, C


def inverse(a):
    n = len(a)
    z = [[F(x) for x in u+v] for u, v in zip(a, eye(n))]
    for k in range(n):
        i = next(i for i in range(k, n) if z[i][k])
        z[k], z[i] = z[i], z[k]
        z[k] = [x/z[k][k] for x in z[k]]
        for i in range(n):
            if i != k and z[i][k]:
                z[i] = [x-z[i][k]*y for x, y in zip(z[i], z[k])]
    r = [row[n:] for row in z]
    assert mul(a, r) == eye(n)
    return r


def line_check(a, r, q, stats):
    paths, b, E, C = line_matrix(a, r)
    n, h = len(a), len(b)
    assert all(len(set(x)) == r+1 for x in paths)
    assert all(len(set(paths[i]+(paths[j][-1],))) == r+2
               for i, row in enumerate(b) for j, w in enumerate(row) if w)
    assert mul(b, E) == mul(E, a) and mul(C, b) == mul(a, C)
    P, Q = eye(n), eye(h)
    for _ in range(r):
        P, Q = mul(P, a), mul(Q, b)
    assert mul(E, C) == Q and mul(C, E) == P
    # Integer-scaled power traces give the full polynomial, not just a prefix.
    L = lcm(*(v.denominator for row in a for v in row))
    def scale(z):
        return [[int(v*L) for v in row] for row in z]
    poly = char(scale(a))
    assert char(scale(b)) == poly + [0]*(h-n)
    assert not any(poly[1:q+1])
    stats["line polynomials"] += 1
    if h <= 42:
        u = F(1, 11*max(1, max(map(sum, a))))
        R = inverse(add(eye(n), a, -u))
        formula = [[0]*h for _ in paths]
        X = eye(h)
        for j in range(r):
            formula = add(formula, X, u**j)
            X = mul(X, b)
        formula = add(formula, mul(mul(E, R), C), u**r)
        assert mul(add(eye(h), b, -u), formula) == eye(h)
        S = [[v if a[paths[i][0]][paths[j][-1]] else 0 for j, v in enumerate(row)]
             for i, row in enumerate(b)]
        mod = add(b, S, -1)
        assert det(add(eye(h), mod, -u)) == det(add(eye(n), a, -u))*det(
            add(eye(h), mul(formula, S), u))
        Z = eye(h)
        for _ in range(q):
            Z = mul(Z, mod)
            assert tr(Z) == 0
        if r == 1 and a == interval(2*q+1, 2):
            for _ in range(q+1):
                Z = mul(Z, mod)
            W = eye(n)
            for _ in range(2*q+1):
                W = mul(W, a)
            assert tr(Z) < tr(W)
            stats["strict shortcut losses"] += 1
        stats["resolvents"] += 1
    if max(map(sum, a)) == 1:
        pi = stationary_law(a)
        left = mul([pi], C)
        assert mul(left, b) == left and mul(left, E) == [pi]
        assert all(x > 0 for x in left[0])
        stats["Perron lifts"] += 1
    return paths, b, E


def substitute(G, cells):
    points = [(i, j) for i, c in enumerate(cells) for j in range(len(c))]
    return [[cells[i][j][k] if i == h else G[i][h] for h, k in points]
            for i, j in points]


def lex_check(G, cells, q, stochastic, stats):
    a = substitute(G, cells)
    n = len(a)
    factors = [F(1, sum(row) if stochastic else 1) for row in a]
    Z = transition(a) if stochastic else a
    sizes = list(map(len, cells))
    coeff = char(Z)
    assert not any(coeff[1:q+1])
    regular = all(len(set(map(sum, x))) == 1 for x in cells)
    # n+1 evaluations identify the polynomial. Each cleared cell factor occurs
    # at most once per column in the smaller determinant.
    for k in range(n+1):
        u, c, factor, internal, reduced = F(k, (n+1)**2), [], 1, 1, []
        first = 0
        for i, H0 in enumerate(cells):
            m = len(H0)
            h = factors[first:first+m]
            first += m
            F0 = add(eye(m), [[v*s for v in row] for row, s in zip(H0, h)], -u)
            value = det(F0)
            factor *= value
            # Border determinant independently extracts the scalar coronal.
            c.append(-det([row+[x] for row, x in zip(F0, h)]+[[1]*m+[0]])/value)
            if regular:
                e = sum(H0[0])
                internal *= value/(1-u*h[0]*e)
                reduced.append([h[0]*(e*int(i == j)+x*sizes[j]) for j, x in enumerate(G[i])])
        small = [[x*y for x, y in zip(row, c)] for row in G]
        left = sum(x*u**i for i, x in enumerate(coeff))
        assert left == det(add(eye(n), Z, -u)) == factor*det(add(eye(len(G)), small, -u))
        if regular:
            assert left == internal*det(add(eye(len(G)), reduced, -u))
        stats["substitution evaluations"] += 1
    stats["substitutions"] += 1
    if n <= 12:
        line_check(Z, 1, q, stats)


def verify_lines():
    stats = dict.fromkeys(("line polynomials", "resolvents", "strict shortcut losses",
                           "Perron lifts", "projected failures", "substitutions",
                           "substitution evaluations"), 0)
    for q in (2, 3, 4, 5, 7):
        a = interval(2*q+1, 2)
        for r in range(1, min(q, 4)):
            if len(a)*2**r > 65:
                continue
            paths, b, E = line_check(a, r, q, stats)
            cycle = list(range(0, 2*q+1, 2))
            lift = [paths.index(tuple(cycle[(i+j) % (q+1)] for j in range(r+1)))
                    for i in range(q+1)]
            assert all(b[x][y] for x, y in zip(lift, lift[1:]+lift[:1]))
            p = [F(int(i in lift), q+1) for i in range(len(b))]
            line_score = mul([p], add(eye(len(b)), b, q))
            assert max(line_score[0]) <= 1
            pushed = mul([p], E)
            base_score = mul(pushed, add(eye(len(a)), a, q))
            assert mul(line_score, E) == base_score and max(base_score[0]) > 1
            stats["projected failures"] += 1
        # Unequal cell sizes and nonregular cells include nonconstant row denominators.
        if q <= 5:
            G = interval(q+1, 1)
            for head in (G, [[0, 1, 1], [0, 0, 1], [0, 0, 0]]):
                cells = [head, [[0, 0], [0, 0]]] + [[[0]] for _ in range(q-1)]
                for stochastic in (False, True):
                    lex_check(G, cells, q, stochastic, stats)
            w = [[F(x*(1+j%3)) for j, x in enumerate(row)] for row in a]
            line_check(transition(w), min(2, q-1), q, stats)
    for q, d in ((2, 3), (3, 3), (5, 3)):
        line_check(interval(q*d+1, d), 1, q, stats)
    return stats


def verify_finite_mixing():
    """Exact threshold crossings and rational entropy comparisons."""
    crossings = entropies = cheeger = 0
    for q, d, hold in product((2, 3, 5, 8, 11), (2, 3, 6), (0, 1)):
        n = q*d+1
        row, prev = [1]+[0]*(n-1), F(1)
        eps = (F(3, 4), F(1, 2), F(1, 4), F(1, 8))
        when = {}
        for t in range(30*q*q):
            z = sum(row)
            tv0 = F(sum(abs(n*x-z) for x in row), 2*n*z)
            assert tv0 <= prev
            for e in eps:
                if tv0 <= e and e not in when:
                    assert prev > e
                    when[e] = t
                    # Recover the threshold row by polynomial binary powering.
                    p = [1]+[0]*(n-1)
                    b = [hold*d]+[1]*d+[0]*(n-d-1)
                    k = t
                    while k:
                        if k & 1:
                            p = [sum(x*b[(i-j) % n] for j, x in enumerate(p)) for i in range(n)]
                        k //= 2
                        if k:
                            b = [sum(x*b[(i-j) % n] for j, x in enumerate(b)) for i in range(n)]
                    assert row == p
                    crossings += 1
            if t <= min(q, 4) and d <= 3 and z <= 4096:
                # Exponentiate z times the KL lower bound on the three sets
                # {root}, excluded nonroot and reachable. All exponents integral.
                m = row[0]
                avail = n-1-(q-t)*d if t else n-1
                if t:
                    assert m == (hold*d)**t and sum(x > 0 for x in row[1:]) <= avail
                    lhs = avail**(z-m)
                    for x in row[1:]:
                        lhs *= x**x
                    assert lhs >= (z-m)**(z-m)
                    entropies += 1
            if len(when) == len(eps):
                break
            prev = tv0
            row = _pr_step(row, hold*d, 1, d)
        assert len(when) == len(eps) and list(when.values()) == sorted(when.values())
        if n <= 13 and not hold:
            a = interval(n, d)
            masks = [sum(1 << i for i, b in enumerate(u) if b) for u in a]
            phi = min(F(sum((v & ~s).bit_count() for i, v in enumerate(masks)
                            if s >> i & 1), s.bit_count()*d)
                      for s in range(1, 1 << n) if 2*s.bit_count() <= n)
            # Cheeger lower and upper bounds by exact matrix inequalities.
            sym = add(a, transpose(a))
            cap = 1-phi*phi/2
            certify_positive([[int(i == j)*cap+F(1, n)-F(x, 2*d)
                               for j, x in enumerate(row0)] for i, row0 in enumerate(sym)])
            # A minimizing indicator has Rayleigh quotient at least 1-2 Phi.
            assert all(1-phi/(1-F(k, n)) >= 1-2*phi for k in range(1, n//2+1))
            cheeger += 1
    return dict(mixing_crossings=crossings, entropy_bounds=entropies, cheeger_checks=cheeger)


def min_transport(a, mu, pi):
    """Rational transshipment and an independently checked dual potential.

    The residual graph contains the unit-cost forward arcs and cancellation
    edges of cost -1. A shortest augmentation from any surplus to a deficit
    maintains absence of negative cycles. Only the final certificates matter.
    """
    n = len(a)
    arcs = [(i, j) for i, row in enumerate(a) for j, x in enumerate(row) if x]
    scaled = [x-y for x, y in zip(mu, pi)]
    den = lcm(*(v.denominator for v in scaled))
    need = [int(x*den) for x in scaled]
    supply = need.copy()
    flow = {(i, j): 0 for i, j in arcs}
    while any(x > 0 for x in need):
        edges = [(i, j, 1) for i, j in arcs]
        edges.extend((j, i, -1) for i, j in arcs if flow[i, j])
        dist = [0 if v > 0 else 10*n for v in need]
        parent = [None]*n
        for _ in range(n):
            changed = False
            for i, j, c in edges:
                if dist[i]+c < dist[j]:
                    dist[j], parent[j] = dist[i]+c, i
                    changed = True
            if not changed:
                break
        assert not changed
        v = min((i for i in range(n) if need[i] < 0), key=dist.__getitem__)
        u = v
        take = -need[v]
        path = []
        while parent[u] is not None:
            i = parent[u]
            path.append((i, u))
            assert len(path) < n
            if (i, u) not in flow:
                take = min(take, flow[u, i])
            u = i
        take = min(take, need[u])
        assert take > 0
        for i, j in path:
            if (i, j) in flow:
                flow[i, j] += take
            else:
                flow[j, i] -= take
        need[u] -= take
        need[v] += take
    # Recover a feasible potential on the final residual graph.
    h = [0]*n
    for _ in range(n):
        for i, j in arcs:
            h[j] = min(h[j], h[i]+1)
            if flow[i, j]:
                h[i] = min(h[i], h[j]-1)
    divergence = [0]*n
    for (i, j), x in flow.items():
        assert x >= 0 and h[j]-h[i] <= 1
        divergence[i] += x
        divergence[j] -= x
    assert divergence == supply
    assert sum(flow.values()) == -sum(x*y for x, y in zip(h, supply))
    return F(sum(flow.values()), den)


def verify_transport():
    solves = 0
    for q, d in product((2, 3, 5, 7), (1, 2, 3)):
        n = q*d+1
        a = interval(n, d)
        pi = [F(1, n)]*n
        for hold in (0, 1):
            v = [1]+[0]*(n-1)
            previous = q
            for t in range(q+3):
                mu = [F(x, sum(v)) for x in v]
                w = min_transport(a, mu, pi)
                dist = tv(mu, pi)
                assert dist <= w <= q*dist and w <= previous
                previous = w
                if 1 <= t <= q:
                    assert w >= (q+1-t)*max(0, pi[0]-mu[0])
                gaps = []
                s = F(0)
                for x, y in zip(mu, pi):
                    s += y-x
                    gaps.append(s)
                clockwise = max(gaps)-sum(gaps)/n
                assert clockwise <= w/q <= clockwise+F(1, q)+F(1, n-1)
                solves += 1
                v = _pr_step(v, hold*d, 1, d)
    return {"directed transport duals": solves}


def verify_saturation():
    """Arc-by-arc completion and a forced-zero optimal dual."""
    count = insertions = zero_columns = laws = 0
    for q, d in product((2, 3, 5, 7, 9), (1, 2, 4)):
        n = q*d+1
        base = interval(n, d)
        a = substitute(base, [[[0, 1], [0, 0]] for _ in range(n)])
        N = len(a)
        p = [F(j % 2, n) for j in range(N)]
        M = add(eye(N), a, q)
        assert min(x[0] for x in mul(M, [[v] for v in p])) == 1
        assert max(mul([p], M)[0]) == 1
        masks = [sum(1 << i for i, v in enumerate(row) if v) for row in a]
        for y in range(N):
            assert sum(M[y][j] for j in range(1, N, 2)) == n+(q-1)*(1-y%2)
            zero_columns += int(y % 2 == 0)
            # Recover first-visit levels, retaining separate exact-length
            # frontiers through time q to check the original diagonal.
            frontier, reached = 1 << y, 0
            for t in range(1, q+1):
                nxt = 0
                for i in range(N):
                    if frontier >> i & 1:
                        nxt |= masks[i]
                frontier = nxt
                assert not (frontier >> y & 1)
                if t < q:
                    reached |= frontier
            for x in range(N):
                assert (reached >> x & 1) == int(x != y and not a[x][y])
                insertions += int(x != y and not a[x][y])
            mass = sum(x for j, x in enumerate(p) if reached >> j & 1)
            assert mass*q >= (q-1)*(1-p[y]) > 0
            ref = [x/(1-p[y]) if j != y else F(0) for j, x in enumerate(p)]
            row = [x/mass if reached >> j & 1 else F(0) for j, x in enumerate(p)]
            assert tv(row, ref) <= F(1, q) and chi(row, ref) <= F(1, q-1)
            assert all(not x or x*mass == z*(1-p[y]) for x, z in zip(row, ref))
            laws += 1
        count += 1
        # Longer bare cycles are legal but fail the optimized column sum.
        cycle = interval(n+q, 1)
        power = eye(n+q)
        total = [[0]*(n+q) for _ in cycle]
        for _ in range(q-1):
            power = mul(power, cycle)
            total = add(total, power)
        assert all(sum(x != 0 for x in col) == q-1 for col in transpose(total))
        assert q*(q-1) < (q-1)*(len(cycle)-1)
    return dict(saturated_graphs=count, blocked_insertions=insertions,
                forced_zeros=zero_columns, conditioned_laws=laws)



def main():
    tests = (verify_operators, verify_saturation, verify_split, verify_field, verify_lines,
             verify_profiles, verify_interval_max, verify_finite_mixing,
             verify_transport, verify_memory, verify_portals)
    for test in tests:
        result = test()
        assert all(isinstance(x, int) and x > 0 for x in result.values())
        print(test.__name__, result, flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert rss*1024 < 600_000_000
    print("PASS | exact finite certificates | peak RSS (KiB)", rss)


if __name__ == "__main__":
    main()

