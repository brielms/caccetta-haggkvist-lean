#!/usr/bin/env python3
"""Exact finite checks for DATG 15. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm, prod
from collections import Counter
import resource


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(t) for t in zip(*a)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True) if a and b)


def mv(a, x):
    return [dot(r, x) for r in a]


def mm(a, b):
    t = tr(b)
    return [[dot(r, s) for s in t] for r in a]


def diag(x):
    return [[a if i == j else 0 for j in range(len(x))] for i, a in enumerate(x)]


def reduce_rows(a, n):
    """Gauss-Jordan in the first n columns. Track determinant for square inputs."""
    b = [list(map(F, r)) for r in a]
    piv, d = [], F(1)
    for j in range(n):
        k = len(piv)
        i = next((i for i in range(k, len(b)) if b[i][j]), None)
        if i is None:
            d = 0
            continue
        if k != i:
            b[k], b[i] = b[i], b[k]
            d = -d
        p = b[k][j]
        d *= p
        b[k] = [x / p for x in b[k]]
        for l, row in enumerate(b):
            p = row[j]
            if l != k and p:
                b[l] = [x - p * y for x, y in zip(row, b[k])]
        piv.append(j)
    return b, piv, d


def invdet(a):
    n = len(a)
    b, piv, d = reduce_rows([r + e for r, e in zip(a, eye(n))], n)
    assert len(piv) == n
    return [r[n:] for r in b], d


def det(a):
    return reduce_rows(a, len(a))[2]


def kernel(rows, n):
    b, piv, _ = reduce_rows(rows, n)
    out = []
    for j in range(n):
        if j not in piv:
            v = [0] * n
            v[j] = 1
            for i, p in enumerate(piv):
                v[p] = -b[i][j]
            out.append(v)
    return out


def denom(x):
    return lcm(*(a.denominator for a in x))


def cyc(n, d=1):
    return [{(i + j) % n for j in range(1, d + 1)} for i in range(n)]


def empty(n):
    return [set() for _ in range(n)]


def rev(g):
    h = empty(len(g))
    for i, r in enumerate(g):
        for j in r:
            h[j].add(i)
    return h


def adj(g):
    return [[int(j in r) for j in range(len(g))] for r in g]


def score(g, q, hold=1):
    return [[q * x + (hold if i == j else 0) for j, x in enumerate(r)]
            for i, r in enumerate(adj(g))]


def union(g, s):
    return set().union(*(g[i] for i in s))


def ball(g, r, k):
    s = {r}
    for _ in range(k):
        s |= union(g, s)
    return s


def free(g, q):
    return all(i not in union(g, ball(g, i, q - 1)) for i in range(len(g)))


def strong(g):
    return all(len(ball(h, 0, len(g))) == len(g) for h in (g, rev(g)))


def prime(g):
    h = rev(g)
    for i, j in combinations(range(len(g)), 2):
        s = {i, j}
        todo = [j]
        while todo and len(s) < len(g):
            x = todo.pop()
            more = ((g[i] ^ g[x]) | (h[i] ^ h[x])) - s
            todo.extend(sorted(more))
            s.update(more)
        if len(s) < len(g):
            return False
    return True


def sub(g, hs):
    assert len(g) == len(hs)
    blocks, n = [], 0
    for h in hs:
        blocks.append(list(range(n, n + len(h))))
        n += len(h)
    out = []
    for i, h in enumerate(hs):
        ext = set().union(*(blocks[j] for j in g[i]))
        out.extend(ext | {blocks[i][x] for x in r} for r in h)
    return out, blocks


def mask(g, q):
    n, h = len(g), rev(g)
    hi = [ball(g, i, (q + 1) // 2) for i in range(n)]
    lo = [ball(g, i, q // 2) for i in range(n)]

    def hit(i, j):
        return int(j in hi[i] or i in lo[j] or bool(g[i] & g[j] or h[i] & h[j]))

    return [[F(hit(i, j) + hit(j, i), 2) for j in range(n)] for i in range(n)]


def conic(g, q, gram):
    m, o = score(g, q), mask(g, q)
    return (sum(min(row) for row in mm(gram, tr(m))),
            sum(dot(list(map(abs, x)), y) for x, y in zip(gram, o)))


def states(g, q, hs, vectors):
    d, blocks = sub(g, hs)
    z = mm(vectors, tr(vectors))
    p, budget = conic(d, q, z)
    outer = mask(g, q)
    b = 0
    local = []
    for i, a in enumerate(blocks):
        u = [vectors[k] for k in a]
        alone = not (g[i] or rev(g)[i])
        internal = mask(hs[i], q) if alone else [[1] * len(a) for _ in a]
        for j, c in enumerate(blocks):
            for r, k in enumerate(a):
                for s, l in enumerate(c):
                    b += abs(z[k][l]) * (internal[r][s] if i == j else outer[i][j])
        shift = [q * sum(vectors[k][t] for j in g[i] for k in blocks[j])
                 for t in range(len(u[0]))]
        local.extend([[x + y for x, y in zip(r, shift)] for r in mm(score(hs[i], q), u)])
    assert local == mm(score(d, q), vectors) and b == budget
    assert sum(min(dot(v, w) for w in local) for v in vectors) == p


def cut(g, r, x):
    allowed = sorted(set(range(len(g))) - rev(g)[r] - {r})
    costs = {}
    for bits in product((0, 1), repeat=len(allowed)):
        s = frozenset([r] + [i for i, b in zip(allowed, bits) if b])
        costs[s] = sum(x[j] for j in union(g, s) - s)
    c = min(costs.values())
    return c, set.intersection(*(set(s) for s, t in costs.items() if t == c))


def arithmetic(g, hs, q):
    d, _ = sub(g, hs)
    a, b = invdet(score(d, q))
    for base, pieces, inv in ((g, hs, a), (rev(g), list(map(rev, hs)), tr(a))):
        xs, ds = [], []
        for h in pieces:
            u, v = invdet(score(h, q))
            xs.append(list(map(sum, u)))
            ds.append(v)
        s = list(map(sum, xs))
        l = [[int(i == j) + q * int(j in r) * s[j] for j in range(len(base))]
             for i, r in enumerate(base)]
        li, ld = invdet(l)
        assert b == ld * prod(ds)
        c = list(map(sum, li))
        x = list(map(sum, inv))
        assert x == [v * t for v, u in zip(c, xs) for t in u]
        assert denom(x) == lcm(*((v / denom(u)).denominator for v, u in zip(c, xs)))
        for u in xs:
            assert gcd(*(int(z * denom(u)) for z in u)) == 1
    hr, hl = denom(list(map(sum, a))), denom(list(map(sum, tr(a))))
    h0 = sum(map(sum, a)).denominator
    assert int(b) % (hr * hl // h0) == 0 and b % q == 1


def operad_checks():
    for q in (2, 5, 6, 9):
        g = cyc(q + 1)
        hs = [empty(2), cyc(q + 1), [{1}, set()]] + [empty(1)] * (q - 2)
        d, blocks = sub(g, hs)
        assert free(d, q) and not free(d, q + 1)
        assert sub(g, [empty(1)] * len(g))[0] == g == sub(empty(1), [g])[0]
        ks = [empty(1 + (i % 3 == 0)) for i in range(len(d))]
        assert sub(d, ks)[0] == sub(g, [sub(h, [ks[x] for x in b])[0]
                                        for h, b in zip(hs, blocks)])[0]
        p = list(reversed(range(len(g))))
        gp = [{p[j] for j in g[i]} for i in p]
        perm = [k for i in p for k in blocks[i]]
        assert sub(gp, [hs[i] for i in p])[0] == [
            {perm.index(j) for j in d[i]} for i in perm]
        arithmetic(g, hs, q)
        arithmetic([{1}, set(), set()], [empty(q), [{1}, set()], cyc(q + 1)], q)
        # The reciprocal of max mass under unit column capacities is the game value.
        # Test the profile with charges constant on each block, including the zero charge.
        for eps in (F(0), F(1, q+2)):
            base = score(g, q)
            full = score(d, q, 1-eps)
            charges = []
            for i, h in enumerate(hs):
                base[i][i] = 1/matrix_lp(score(h, q, 1-eps), [1]*len(h))
                charges.extend([eps*i]*len(h))
            for row in full:
                for j in range(len(row)):
                    row[j] += charges[j]
            for row in base:
                for j in range(len(row)):
                    row[j] += eps*j
            assert matrix_lp(full, [1]*len(d)) == matrix_lp(base, [1]*len(g))
        for outer, parts in ((g, hs), ([{1}, set(), set()], [empty(2), cyc(q+1), empty(3)])):
            n = sum(map(len, parts))
            for off in (0, -3):
                states(outer, q, parts, [[((i + 2) * k + i * i) % 7 + off
                                         for k in (1, 3, 4)] for i in range(n)])
        parts = [empty(1 + (i % 2)) for i in range(len(g))]
        big, bs = sub(g, parts)
        for off in (0, -3):
            u = [[(i * i + 3 * j * i + j) % 7 + off for j in range(3)] for i in range(len(g))]
            y = mm(u, tr(u))
            full = [[F(z, len(b)) for z in row] for row, b in zip(u, bs) for _ in b]
            obj, cost = conic(big, q, mm(full, tr(full)))
            effective = score(g, q)
            for i, b in enumerate(bs):
                effective[i][i] = F(1, len(b))
            assert obj == sum(map(min, mm(y, tr(effective))))
            assert cost == sum(dot(list(map(abs, r)), s) for r, s in zip(y, mask(g, q)))
    for q in (2, 5):
        g = cyc(q + 1)
        hs = [cyc(q + 1), empty(2)] + [empty(1)] * (q - 1)
        d, bs = sub(g, hs)
        w = [F(1 + (5 * i) % 7, 3) for i in range(len(d))]
        a = [sum(w[k] for k in b) for b in bs]
        for i, b in enumerate(bs):
            c, s = cut(g, i, a)
            for j, r in enumerate(b):
                e, t = cut(hs[i], j, [w[k] for k in b])
                assert cut(d, r, w) == (c + e, {b[l] for l in t} |
                                        set().union(*(bs[l] for l in s - {i})))
    print("operad, marked inverses, signed Gram states, and rooted cuts passed")


def paths(g, n, left=None, right=None):
    words = [()]
    for _ in range(n):
        words = [p + (j,) for p in words for j in
                 (sorted(g[p[-1]]) if p else sorted(g[left]) if left is not None else range(len(g)))]
    if right is None:
        return words
    return [p for p in words if (not p and left is None) or
            right in g[p[-1] if p else left]]


def chains(g, n, left=None, right=None, metric=None):
    """Bases, allowed boundary images, and ambient squared norms by free-letter count."""
    words = paths(g, n, left, right)
    prev = paths(g, n-1, left, right) if n else []
    rows = {p: [0] * len(words) for p in prev}
    for j, p in enumerate(words):
        if n == 1 and left is None and right is None:
            continue
        for k in range(n):
            face = p[:k] + p[k+1:]
            rows.setdefault(face, [0] * len(words))[j] += (-1)**k
    z = kernel([rows[p] for p in rows if p not in prev], len(words))
    w = [prod(metric[j] for j in p) if metric else 1 for p in words]
    return z, [[dot(r, v) for v in z] for r in (rows[p] for p in prev)], w


def gram(vectors, w):
    return [[dot(u, [a*b for a, b in zip(v, w)]) for v in vectors] for u in vectors]


def upper_trace(g, n, l=None, r=None, metric=None):
    z, dz, w = chains(g, n, l, r, metric)
    if not z:
        return 0, 0
    prev = chains(g, n-1, l, r, metric)[2] if n else []
    a = invdet(gram(z, w))[0]
    b = gram(tr(dz), prev) if dz else [[0]*len(z) for _ in z]
    return len(z), sum(dot(u, v) for u, v in zip(a, b))


def glmy(g, parts, degree):
    """Compare dimension and trace of d* d via the marked tensor expansion."""
    big, _ = sub(g, parts)
    metric = [F(1, len(h)) for h in parts]
    memo = {}

    def factor(key, n):
        if (key, n) not in memo:
            if isinstance(key, int):
                d, t = upper_trace(parts[key], n) if n else (0, 0)
                d -= int(n == 1)
            else:
                d, t = upper_trace(g, n, *key, metric=metric)
            memo[key, n] = d, t
        return memo[key, n]

    def expand(keys, n):
        if not keys:
            return int(n == 0), 0
        dim = trace = 0
        for i in range(n + 1):
            d, t = factor(keys[0], i)
            if d:
                e, u = expand(keys[1:], n - i)
                dim += d*e
                trace += d*u + t*e
        return dim, trace

    for n in range(1, degree + 1):
        d, t = upper_trace(g, n, metric=metric)
        for k in range(1, n + 1):
            for word in product(range(len(g)), repeat=k):
                keys = []
                last = None
                for i in word:
                    keys.extend([(last, i), i])
                    last = i
                a, b = expand(keys + [(last, None)], n)
                d += a
                t += b
        assert upper_trace(big, n) == (d, t)


def facets(g, r, q):
    work = [(r,)]
    for _ in range(q):
        work = [p + (j,) for p in work for j in sorted(g[p[-1]]) if j != r]
    return {p[1:] for p in work if r in g[p[-1]]}


def top(faces):
    rows = {}
    for j, p in enumerate(sorted(faces)):
        for k in range(len(p)):
            rows.setdefault(p[:k] + p[k+1:], [0] * len(faces))[j] = (-1)**k
    return len(kernel(list(rows.values()), len(faces)))


def topology_checks():
    glmy(cyc(3), [empty(2), [{1}, set()], empty(1)], 4)
    glmy([{1, 2}, {3}, {3}, set()], [empty(1), empty(2), empty(2), empty(1)], 4)
    glmy(cyc(6), [cyc(6)] + [empty(1)] * 5, 3)
    for q in (2, 5, 6):
        g = cyc(q + 1)
        parts = [cyc(q + 1)] + [empty(2)] * q
        d, bs = sub(g, parts)
        for i, b in enumerate(bs[:2]):
            r = b[0]
            f = facets(d, r, q)
            inner = {tuple(b[a] for a in p) for p in facets(parts[i], 0, q)}
            outer = {v for p in facets(g, i, q) for v in product(*(bs[a] for a in p))}
            assert f == inner | outer and not (inner & outer)
            assert top(f) == prod(len(bs[k]) - 1 for k in range(q + 1) if k != i)
    print("GLMY tensor dimensions and differential energies, return facets and top ranks passed")


def normalize(x):
    return [F(z, sum(x)) for z in x]


def trace(a):
    return sum(r[i] for i, r in enumerate(a))


def bilateral(g, q, witness=False):
    n = len(g)
    m = score(g, q)
    inv, d = invdet(m)
    x, y = list(map(sum, inv)), list(map(sum, tr(inv)))
    assert min(x+y) > 0 and sum(x) == sum(y) and free(g, q)
    w, h = sum(x), lcm(denom(x), denom(y))
    assert all(h*(a-b) % q == 0 for a, b in zip(x, y))
    assert x == y or sum((a-b)**2 for a, b in zip(x, y)) * h*h >= 2*q*q
    k, l = mm(m, diag(x)), mm(tr(m), diag(y))
    assert mv(tr(k), y) == x and mv(tr(l), x) == y
    f = mm(diag(y), k)
    assert list(map(sum, f)) == y and list(map(sum, tr(f))) == x
    c = mm(k, l)
    a0 = q*w-1-(q-1)*dot(x, y)
    pd = d*d*prod(x)*prod(y)
    assert trace(c)-1 == a0 and det(c) == pd
    hz = []
    for law, walk in ((x, k), (y, l)):
        u = tr(walk)
        basis = kernel([[r[j] - int(i == j) for j in range(n)] for i, r in enumerate(u)], n)
        assert len(basis) == 1
        pi = normalize(basis[0])
        assert min(pi) > 0 and mv(u, pi) == pi
        hs = sum(pi[i]*a*a/pi[j] for i, row in enumerate(walk)
                 for j, a in enumerate(row)) - 1
        assert hs == q*w-1-(q-1)*dot(law, law)
        hz.append(hs)
        power = eye(n)
        for j in range(1, q+1):
            power = mm(power, walk)
            assert trace(power) == sum(a**j for a in law)
        assert hs+(q-1)*(dot(law, law)-1) == q*(w-1)
    assert 2*a0-sum(hz) == (q-1)*sum((a-b)**2 for a, b in zip(x, y))
    eps = 1-w
    t = [[eps*inv[i][j]+x[i]*y[j] for j in range(n)] for i in range(n)]
    z = [[a/x[i] for a in r] for i, r in enumerate(t)]
    assert mm(k, z) == [[eps*int(i == j)+y[j] for j in range(n)] for i in range(n)]
    assert mm(z, k) == [[eps*int(i == j)+x[j] for j in range(n)] for i in range(n)]
    if witness:
        p = F(-1, q)**(q-1)
        assert trace(mm(k, k))-trace(mm(l, l)) == 2*q*q*(1-p*p)/((6*q*q-p)**2*(q*q-1))
        xy = [a*b for a, b in zip(x, y)]
        assert mv(tr(k), xy) != xy and w > 1
    for r in range(n):
        s, vals = {r}, []
        t0 = [a*(1-b) for a, b in zip(x, y)]
        total = (q+1)*t0[r]
        for _ in range(q):
            nx = s | union(g, s)
            jump = sum(f[i][j] for i in range(n) if i not in s for j in nx-{r} if j in g[i])
            drift = sum(y[i]-x[i] for i in s)
            assert sum(t0[j] for j in nx-s) == drift+t0[r]+jump
            total += drift+jump
            vals.append(s)
            s = nx
        assert total + sum(t0[j] for j in range(n) if j not in s) == sum(t0)
        if n >= 5:
            multicut(f, x, y, vals[:2], a0, pd)
        if n <= 10:
            _, least = cut(g, r, x)
            vals.append(least)
        for s in vals:
            mass = sum(y[i] for i in s)
            cap = sum(x[i] for i in s | union(g, s))
            assert cap >= mass+x[r]*(1-y[r])
            norm = mass*(1-mass/w)
            low = (x[r]*y[r]**2+(mass-x[r]*y[r])**2/(cap-x[r])-mass**2/w)/norm
            exact = (sum(sum(f[i][j] for i in s)**2/x[j] for j in range(n))-mass**2/w)/norm
            assert 0 <= low <= exact <= 1
            if low**(n-1) >= pd:
                assert (a0-low)**(n-2)*low >= (n-2)**(n-2)*pd
            else:
                assert a0**(n-1) >= (n-1)**(n-1)*pd
    return x, y


def inverse_controls():
    # Here we deliberately DROP the girth condition to test a positive inverse.
    for q in (5, 6, 7, 9):
        g = cyc(q)
        assert not free(g, q)
        m = score(g, q)
        mi, d = invdet(m)
        x, y = list(map(sum, mi)), list(map(sum, tr(mi)))
        w, n = sum(x), len(g)
        h, b = invdet([[t-1 for t in row] for row in m])
        delta = 1-w
        assert 0 < delta and b == d*delta
        z = [[t*delta for t in row] for row in h]
        floors = [[max(F(int(i != j), abs(d)), delta*int(i in g[j])/q)
                   for j in range(n)] for i in range(n)]
        assert all(a >= t for u, v in zip(z, floors) for a, t in zip(u, v))
        alpha = w*min(sum(a*b/y[k] for k, (a, b) in enumerate(zip(r, s)))/(x[i]*x[j])
                      for i, r in enumerate(floors) for j, s in enumerate(floors))
        assert 0 < alpha < 1
        forward = mm(m, diag(x))
        back = mm(diag([1/a for a in x]), z)
        star = mm(diag([1/a for a in y]), tr(z))
        p = mm(back, star)
        assert all(p[i][k] >= alpha*x[k]/w for i in range(n) for k in range(n))
        alternating = mm(mm(tr(m), diag(y)), forward)
        assert mm(alternating, p) == [
            [delta**2*int(i == j)+(1-delta**2)*x[j]/w for j in range(n)] for i in range(n)]
        assert trace(alternating)-1 >= (n-1)*delta**2/(1-alpha)
    print("inverse minorization and reciprocal products passed on girth-negative controls")


def cover_lp(g, q, r, eps):
    """Exact max sum u with u^T(M-eps I) <= 1-eps e_r, via Bland pivots."""
    return matrix_lp(score(g, q, 1-eps), [1-eps*int(i == r) for i in range(len(g))])


def matrix_lp(matrix, caps):
    n = len(matrix)
    a, ident = tr(matrix), eye(n)
    tab = [list(map(F, row + ident[i] + [caps[i]])) for i, row in enumerate(a)]
    tab.append([F(-1)]*n + [F(0)]*(n+1))
    basic = list(range(n, 2*n))
    while True:
        j = next((j for j, z in enumerate(tab[-1][:-1]) if z < 0), None)
        if j is None:
            break
        _, _, i = min((row[-1]/row[j], basic[i], i)
                      for i, row in enumerate(tab[:-1]) if row[j] > 0)
        tab[i] = [z/tab[i][j] for z in tab[i]]
        basic[i] = j
        for k, row in enumerate(tab):
            if k != i and row[j]:
                tab[k] = [x-row[j]*y for x, y in zip(row, tab[i])]
    u = [F(0)]*n
    for i, j in enumerate(basic):
        if j < n:
            u[j] = tab[i][-1]
    v = tab[-1][n:2*n]
    assert min(u+v) >= 0 and min(mv(tr(a), v)) >= 1
    assert all(t <= b for t, b in zip(mv(a, u), caps))
    assert sum(u) == dot(v, caps) == tab[-1][-1]
    return sum(u)


def punctured(q):
    m = q+1
    g, bs = sub(cyc(m), [cyc(m)]*m)
    for i in range(m):
        g[bs[i][1]].remove(bs[(i+1) % m][0])
    return g, bs


def packing_checks():
    for q in (5, 6, 7, 9):
        m = q+1
        g, bs = punctured(q)
        n = len(g)
        assert free(g, q) and strong(g) and prime(g)
        assert len(set(map(len, g))) == 2
        a = F(-1, q)
        perturb = [a**((k-2) % m)/(1-a**m) for k in range(m)]
        c = 1-perturb[0]
        u0 = 1/(m*m*c+F(q*q, m))
        u = [(c+z)*u0 for z in perturb]
        x, y = u*m, [u[(1-k) % m] for k in range(m)]*m
        assert min(x+y) > 0 and sum(x) == sum(y) == 1+F(q, m)*u0
        assert mv(score(g, q), x) == mv(score(rev(g), q), y) == [1]*n
        assert [j for j in range(m) if u[j] == max(u)] == [2]
        assert [j for j in range(m) if y[j] == max(y)] == [m-1]
        assert all(not (r <= s or s <= r) for h in (g, rev(g)) for r, s in combinations(h, 2))
        assert all(g[i] & g[j] or (i % m == 1 and j % m == m-1)
                   for i, row in enumerate(g) for j in row)
        assert all(set(bs[(i+1) % m][2:]) <= set.intersection(*(g[t] for t in b))
                   for i, b in enumerate(bs))
        assert max(map(len, rev(g)))*q+1 == n
        # Simultaneous strict covers for every nonspecial root, rotated from block zero.
        for i, b in enumerate(bs):
            price = [F(0)] * n
            price[bs[(i+1) % m][2]] = 1
            for j in bs[(i+2) % m]:
                price[j] = F(1, m)
            price[bs[(i+3) % m][2]] = F(m-1, m)
            for k in range(4, m):
                price[bs[(i+k) % m][2]] = 1
            assert sum(price) == q-F(1, m)
            for r in b[1:]:
                assert all(sum(price[t] for t in row) >= 1 for row in g if r not in row)
            raised = price.copy()
            raised[b[2]] += 1
            protect = 1-F(1, 2*m)
            assert sum(raised)-protect*raised[b[2]] < q
            assert all(sum(raised[t] for t in row) >= 1 for row in g)
            assert g[b[0]] & g[bs[(i+1) % m][0]]
        assert all(o == 1 for row in mask(g, q) for o in row)
        ext = g + [g[0].copy()]
        assert prime(ext) and free(ext, q) and mask(ext, q)[-1][bs[q-1][0]] == 0
        assert 2*min(mv(score(ext, q), [1]*n+[0])) > n
        assert F(m, 2)+1 < q
        # Direct positive discounted selector on the full square, valid after deletion.
        if q <= 7:
            full = sub(cyc(m), [cyc(m)]*m)[0]
            eps = F(q-1, 4*n)
            mat = score(full, q, 1-eps)
            v, _ = invdet(mat)
            p = [[1/(n-eps)-eps*z for z in row] for row in v]
            assert all(min(row) > 0 and sum(row) == 1 for row in p)
            assert mm(p, mat) == [[1-eps*int(i == j) for j in range(n)] for i in range(n)]
            reduced = F(1, n)
            s = reduced/eps
            geom = [[int(i == j)-(1-s)*v for j, v in enumerate(row)]
                    for i, row in enumerate(p)]
            pp = mm([[s*v for v in row] for row in invdet(geom)[0]], p)
            assert all(min(row) >= 0 and sum(row) == 1 for row in pp)
            loads = mm(pp, score(g, q, 1-reduced))
            assert all(v <= 1-reduced*int(i == j)
                       for i, row in enumerate(loads) for j, v in enumerate(row))
        # Strict conic comparison in value for a longer outer cycle.
        long_g, _ = sub(cyc(q+2), [cyc(m)]*(q+2))
        assert sum(map(sum, mask(long_g, q))) == len(long_g)*m*m
        assert 1+q*len(long_g[0]) == m*m < len(long_g)
        # Explicit equal optimal values of the compressed primal and dual for C_m[C_m].
        t = [F(1)]
        for _ in range(q-1):
            t.append(1-t[-1]/m)
        assert sum(t) < q
        full, blocks = sub(cyc(m), [cyc(m)]*m)
        centers = ball(full, 0, q-1)
        ell, cover = [F(0)]*n, [F(0)]*n
        for i in range(q):
            eligible = centers.intersection(blocks[i])
            for v in eligible:
                ell[v] = t[q-1-i]/len(eligible)
            for v in blocks[i+1]:
                cover[v] = t[i]/m
        assert sum(ell) == sum(cover) == sum(t)
        assert max(mv(tr(adj(full)), ell)) == min(mv(adj(full), cover)[i] for i in centers) == 1
        assert all(not (full[i] & full[j]) for i, j in
                   combinations([blocks[k][0] for k in range(0, m-1, 2)], 2))
        # Two copies. Select every other block starting at the omitted root's block.
        sel = [blocks[k][0] for k in range(0, m-1, 2)]
        assert 2*len(sel) >= q and 0 not in union(full, sel)
        if q <= 7:
            fractional_layers(q)
    print("strong prime and conic separators, selector and ball LP certificates passed")


def fractional_layers(q):
    m, s = q+1, 4*q
    words = ("000", "011", "101", "110")
    g = empty(m*2*s)

    def vertex(i, j, b):
        return 2*((i % m)*s+j % s)+b

    for i, j, b in product(range(m), range(s), range(2)):
        r = vertex(i, j, b)
        g[r] = {vertex(i, j+1, a) for a in (0, 1)}
        g[r].update(vertex(i+1, k, int(words[j % 4][k % 3])) for k in range(s))
    assert free(g, q)
    assert all(g[i] & g[j] for i in range(2*s) for j in range(4*s))
    assert all(len(row) == s+2 for row in rev(g))
    use = set(range(4*s, q*2*s))
    assert all(use <= ball(g, v, q-1) for v in range(2*s))
    assert F(q, len(use))*(s+2) <= 1


def layer_graph(q, pattern):
    h = q+1
    return [{3*((i+1) % h)+k for k in range(3)
             if (k == j) == bool(pattern[i])} for i in range(h) for j in range(3)]


def pair_hulls(g, q):
    """Closure under all walks of length <= q, via their possible interior points."""
    n = len(g)
    dist = [[q+1]*n for _ in g]
    for i in range(n):
        for k in range(q, -1, -1):
            for j in ball(g, i, k):
                dist[i][j] = k
    pairs = [[sum(1 << z for z in range(n)
                  if min(dist[i][z]+dist[z][j], dist[j][z]+dist[z][i]) <= q)
              for j in range(n)] for i in range(n)]
    for i, j in combinations(range(n), 2):
        todo, seen = (1 << i) | (1 << j), 0
        while todo and (todo | seen).bit_count() < n:
            bit = todo & -todo
            todo ^= bit
            u = bit.bit_length()-1
            prev = seen
            while prev:
                v = (prev & -prev).bit_length()-1
                todo |= pairs[u][v]
                prev &= prev-1
            seen |= bit
            todo &= ~seen
        if (todo | seen).bit_count() != n:
            return False
    return True


def conjecture_checks():
    counts = Counter()
    tested = set()

    def test(g, q):
        key = (q, tuple(map(tuple, map(sorted, g))))
        if key in tested:
            return
        tested.add(key)
        assert free(g, q) and strong(g)
        n = len(g)
        inv, _ = invdet(score(g, q))
        x, y = list(map(sum, inv)), list(map(sum, tr(inv)))
        if min(x+y) <= 0:
            return
        counts["positive pairs"] += 1
        if (prime(g) and all(len(set(map(len, b))) > 1 and all(
                not (u <= v or v <= u) for u, v in combinations(b, 2)) for b in (g, rev(g)))):
            counts["prime irregular antichains"] += 1
            counts["all pair hulls full"] += int(pair_hulls(g, q))
        for graph, law in ((g, x), (rev(g), y)):
            r = law.index(max(law))
            opt = cover_lp(graph, q, r, F(1, n))
            counts["exact LPs"] += 1
            counts["exactly one"] += int(opt == 1)
            assert opt >= 1, (key, r, opt)
    for q in (2, 5, 6, 7, 8):
        for d in (1, 2, 3):
            g = cyc(q*d+1, d)
            test(g, q)
            for a in range(1, d+1):
                if d > 1:
                    h = list(map(set, g))
                    h[0].remove(a)
                    test(h, q)
        for k in range(1, q+1):
            test(layer_graph(q, [1]*k+[0]*(q+1-k)), q)
        for pos in range(1, q+1):
            test(sub(cyc(q+1), [empty(2 if i == 0 else 3 if i == pos else 1)
                                for i in range(q+1)])[0], q)
    for q in (5, 6, 7):
        test(punctured(q)[0], q)
    for q in (5, 6, 7, 8, 9):
        for d in (4, 5):
            for missing in (2, d-1):
                g = cyc(q*d+1, d)
                for i in range(1, len(g)):
                    g[i].remove((i+missing) % len(g))
                test(g, q)
    assert counts["all pair hulls full"] >= 10
    assert counts["prime irregular antichains"] and counts["exactly one"]
    print("one-root conjecture:", len(tested), "inputs,", dict(counts))


def multicut(f, x, y, sets, energy, pd):
    n, w = len(x), sum(x)
    functions = [[int(i in s)-sum(y[j] for j in s)/w for i in range(n)] for s in sets]
    r = gram(functions, y)
    a = gram(mm(functions, f), [1/b for b in x])
    ri, rd = invdet(r)
    t, p = trace(mm(ri, a)), det(a)/rd
    left = n-1-len(sets)
    assert left > 0 and p > 0 and energy > t
    assert (energy-t)**left*p >= left**left*pd


def survivors(g, q):
    """Prune the overlap digraph of good words to its infinite part."""
    words = {(i,) for i in range(len(g))}
    for _ in range(q-1):
        words = {w+(j,) for w in words for j in g[w[-1]] if not (g[j] & union(g, w))}
    all_roots = len({w[0] for w in words}) == len(g)
    while words:
        left = {w[:-1] for w in words}
        smaller = {w for w in words if w[1:] in left}
        if smaller == words:
            return all_roots, True
        words = smaller
    return all_roots, False


def branches(q):
    g = [set()]

    def chain(size):
        vs = list(range(len(g), len(g)+size))
        g.extend(empty(size))
        for i, j in zip(vs, vs[1:]):
            g[i].add(j)
        return vs

    p = chain(q)[::-1]
    g[p[0]].add(0)
    z = chain(q)
    g[z[-1]].add(0)
    for b in range(2):
        a = chain(q)
        g[0].add(a[0])
        g[a[-1]].add(p[-1])
        u = chain(q+1)
        g[u[-1]].add(u[0])
        for i in u:
            g[i].add(z[0])
        for i in ((p[0], a[q-3]) if b == 0 else (p[q-3], a[0])):
            g[i].update(u)
    return g


def bypass_counts(g, q):
    counts = [0]*(q-1)
    for row in g:
        dist = {j: 1 for j in row}
        for k in range(q-1):
            z = Counter()
            for v, a in dist.items():
                for j in g[v]:
                    z[j] += a
            counts[k] += sum(z[j] for j in row)
            dist = z
    return counts


def hierarchy_checks():
    for q in (5, 6, 8):
        m = q+1
        g = branches(q)
        assert strong(g) and free(g, q) and survivors(g, q) == (True, False)
        h = [row | {m} for row in cyc(m)] + [{i+1} for i in range(m, m+q)] + [{0}]
        assert strong(h) and free(h, q) and survivors(h, q) == (True, True)
        d = m+2
        g = [row | {m} for row in cyc(m)] + [set()]
        for owner in range(m+1):
            a = len(g)
            g[owner].update(range(a, a+d))
            for i in range(m):
                j = a + ((i+1) % m)*d
                g.extend([set(range(j, j+d)) for _ in range(d)])
        assert free(g, q) and min(map(len, g)) == d
        counts = bypass_counts(g, q)
        assert counts == [m]*(q-1) and sum(F(z, d**i) for i, z in enumerate(counts, 1)) < 1
        boundary = Counter()
        for i in range(m):
            j = (i+1) % m
            assert {m, j} <= g[i] and m in g[j]
            boundary[i, j] += 1
            boundary[j, m] += 1
            boundary[i, m] -= 1
        assert +boundary == Counter({(i, (i+1) % m): 1 for i in range(m)}) and not -boundary
        g = cyc(2*q+1, 2)
        assert bypass_counts(g, q)[0] == 2*q+1
        for k in range(2, q+1):
            for p in paths(g, k+1):
                if p[-1] in g[p[0]]:
                    assert sum((v-u) % len(g) for u, v in zip(p, p[1:])) == (p[-1]-p[0]) % len(g)
        for r in range(len(g)):
            picked = [(r+2*j) % len(g) for j in range(q)]
            assert union(g, picked) == set(range(len(g)))-{r}
        g = layer_graph(q, [0]*m)
        reach = ball(g, 0, q-1)
        traces = {frozenset(t & reach) for t in rev(g)}
        pairs = {frozenset(p) for p in combinations((6, 7, 8), 2)}
        assert pairs <= traces and all(len(s) <= 2 for s in traces)
    for m in (10, 11, 12):
        n, q = 2**m-1, m-1
        steps = [2**j for j in range(m)]
        g = [{(i+s) % n for s in steps} for i in range(n)]
        assert all(g[0] & g[a] for a in steps)
        candidates = ball(g, 0, q-1)
        assert len(candidates) == n-m and n-m > (m-2)*(m*(m-1)+1)
        targets = set()
        for _ in range(q):
            u = min(i for i in candidates if not g[i] & targets)
            targets |= g[u]
        assert len(targets) == q*m and 0 not in targets
    print("window, HH, cochain, exterior and trace separations passed")


def main():
    assert __debug__, "assertions must be enabled"
    operad_checks()
    topology_checks()
    for q in (2, 5, 6, 7, 8, 10):
        g, _ = sub(cyc(q+1), [empty(2), empty(3)]+[empty(1)]*(q-1))
        bilateral(g, q, True)
        bilateral(cyc(q+1), q)
    print("two stationary metrics, asymmetric traces, cut and determinant tests passed")
    inverse_controls()
    packing_checks()
    hierarchy_checks()
    conjecture_checks()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert rss*1024 < 600_000_000
    print("PASS | peak RSS (KiB):", rss)


if __name__ == "__main__":
    main()
