#!/usr/bin/env python3
"""Finite exact checks for DATG 46. Run with -B -W error, without -O."""
from fractions import Fraction as Q
from functools import cmp_to_key, lru_cache
from itertools import product
from math import comb, gcd

if not __debug__:
    raise RuntimeError("The certificates require assertions")


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return list(map(list, zip(*a)))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mv(a, x):
    return [dot(row, x) for row in a]


def mm(a, b):
    t = tr(b)
    return [[dot(row, col) for col in t] for row in a]


def score(a, q):
    return [[int(i == j) + q*x for j, x in enumerate(row)] for i, row in enumerate(a)]


def interval(q, d=1):
    n = q*d+1
    return [[int(0 < (j-i) % n <= d) for j in range(n)] for i in range(n)]


def lex(base, fibers):
    ids = [(i, x) for i, h in enumerate(fibers) for x in range(len(h))]
    return [[base[i][j] if i != j else fibers[i][x][y] for j, y in ids] for i, x in ids]


def induced(a, s):
    return [[a[i][j] for j in s] for i in s]


def reach(a, t, k):
    layer, seen = {t}, set()
    for _ in range(k):
        layer = {j for i in layer for j, e in enumerate(a[i]) if e}
        seen.update(layer)
    return seen


def graph_check(a, q, strong=False):
    n = len(a)
    assert all(len(r) == n and set(r) <= {0, 1} for r in a)
    for i in range(n):
        assert i not in reach(a, i, q)
        if strong:
            assert len(reach(a, i, n) | {i}) == n


def inverse(a):
    n = len(a)
    rows = [list(map(Q, r+s)) for r, s in zip(a, eye(n))]
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    return [r[n:] for r in rows]


def game(a, q, x, y):
    assert sum(x) == sum(y) == 1 and min(x+y) >= 0
    m = score(a, q)
    v = min(mv(m, x))
    assert v == max(mv(tr(m), y))
    return v


def bareiss(a):
    a = [row[:] for row in a]
    if not a:
        return 1
    sign = prev = 1
    for j in range(len(a)-1):
        if not a[j][j]:
            k = next((i for i in range(j+1, len(a)) if a[i][j]), None)
            if k is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        for row in a[j+1:]:
            for l in range(j+1, len(a)):
                row[l], rem = divmod(row[l]*a[j][j] - row[j]*a[j][l], prev)
                assert not rem
        prev = a[j][j]
    return sign*a[-1][-1]


def unpencil(a, u, r, s):
    return [[int(i == j)*u+r*x+s*a[j][i] for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def char_plus(a):
    """Descending coefficients det(uI+a), sparse Faddeev-LeVerrier."""
    n, c = len(a), [1]
    b = eye(n)
    rows = [[(j, x) for j, x in enumerate(row) if x] for row in a]
    for k in range(1, n+1):
        ab = []
        for row in rows:
            out = [0]*n
            for j, x in row:
                out = [t+x*y for t, y in zip(out, b[j])]
            ab.append(out)
        ck, rem = divmod(sum(ab[i][i] for i in range(n)), k)
        assert not rem
        c.append(ck)
        b = [[(ck if i == j else 0)-x for j, x in enumerate(row)]
             for i, row in enumerate(ab)]
    assert all(not any(r) for r in b)
    return c


def interpolate(values):
    # Newton basis at 0,1,... . Divisibilities follow from integral coefficients.
    out, p, fact = [0]*len(values), [1], 1
    for j in range(len(values)):
        c, rem = divmod(values[0], fact)
        assert not rem
        for i, x in enumerate(p):
            out[i] += c*x
        p = [y-j*x for x, y in zip(p+[0], [0]+p)]
        fact *= j+1
        values = [b-a for a, b in zip(values, values[1:])]
    return out


def kip(a):
    """Return G=det(uI+rA+sA^t), and integral F(u,2v,2w), indexed by monomials."""
    n = len(a)
    samples = [char_plus(unpencil(a, 0, 1, t)) for t in range(n+1)]
    g, f = {}, {}
    for k in range(n+1):
        cs = interpolate([row[k] for row in samples[:k+1]])
        assert cs == cs[::-1]
        for j, c in enumerate(cs):
            if not c:
                continue
            g[n-k, k-j, j] = c
            # Pull out i^h, reinstate it below after odd terms cancel.
            for l in range(k-j+1):
                for m in range(j+1):
                    h = l+m
                    key = n-k, k-h, h
                    f[key] = f.get(key, 0) + c*(-1)**l*comb(k-j, l)*comb(j, m)
    assert all(h % 2 == 0 or not c for (_, _, h), c in f.items())
    f = {(i, j, h): c*(-1)**(h//2) for (i, j, h), c in f.items() if c}
    assert f[n, 0, 0] == 1
    assert value(g, 3, -2, 4) == bareiss(unpencil(a, 3, -2, 4))
    return g, f


def value(poly, u, v, w):
    return sum(c*u**i*v**j*w**k for (i, j, k), c in poly.items())


def realify(a, u, v, w):
    b = unpencil(a, u, v, v)
    c = unpencil(a, 0, -w, w)
    return [x+[-z for z in y] for x, y in zip(b, c)] + [y+x for x, y in zip(b, c)]


def inertia(a):
    """Symmetric LDL^t by Schur complements, dropping common positive factors."""
    assert tr(a) == a
    pos = neg = 0
    while a:
        n = len(a)
        k = next((i for i in range(n) if a[i][i]), None)
        if k is not None:
            p = a[k][k]
            pos += int(p > 0)
            neg += int(p < 0)
            t = [i for i in range(n) if i != k]
            s = 1 if p > 0 else -1
            a = [[s*(p*a[i][j]-a[i][k]*a[k][j]) for j in t] for i in t]
        else:
            pair = next(((i, j) for i in range(n) for j in range(i) if a[i][j]), None)
            if pair is None:
                return pos, neg, n
            l, k = pair
            p = a[l][k]
            pos += 1
            neg += 1
            t = [i for i in range(n) if i not in pair]
            s = 1 if p > 0 else -1
            a = [[s*(p*a[i][j]-a[i][l]*a[k][j]-a[i][k]*a[l][j])
                  for j in t] for i in t]
        common = gcd(*(x for row in a for x in row))
        if common > 1:
            a = [[x//common for x in row] for row in a]
    return pos, neg, 0


def plane(a, f, u, v, w):
    """Independent inertia tests via LDL and Descartes for a real-rooted polynomial."""
    n = len(a)
    c = [0]*(n+1)
    for (i, j, k), b in f.items():
        for h in range(i+1):
            c[h] += b*v**j*w**k*comb(i, h)*u**(i-h)
    def changes(seq):
        nz = [x > 0 for x in seq if x]
        return sum(x != y for x, y in zip(nz, nz[1:]))
    neg = changes(c)
    pos = changes([x*(-1)**j for j, x in enumerate(c)])
    z = next(j for j in range(n+1) if c[j])
    assert pos+neg+z == n
    assert inertia(realify(a, u, v, w)) == (2*pos, 2*neg, 2*z)
    return pos, neg, z


def check_sub(q, base, fibers, uniform=False):
    # Check all coefficients by unisolvence on the triangle u=1.
    a = lex(base, fibers)
    graph_check(a, q)
    n, m = len(a), len(base)
    g, f = kip(a)
    bg, _ = kip(base)
    for r in range(n+1):
        for s in range(n+1-r):
            ds, ns = [], []
            for h in fibers:
                b = unpencil(h, 1, r, s)
                ds.append(bareiss(b))
                ns.append(bareiss([[x+1 for x in row] for row in b])-ds[-1])
            c = unpencil(base, 0, r, s)
            joined = [[int(i == j)*ds[i]+ns[i]*c[i][j] for j in range(m)]
                      for i in range(m)]
            actual = value(g, 1, r, s)
            assert actual == bareiss(joined)
            if uniform:
                assert actual == value(bg, ds[0], r*ns[0], s*ns[0])
    for args in ((0, 1, 2), (1, -1, 0), (2, 0, 3)):
        plane(a, f, *args)


def cycle_moments(q, d, g):
    # Independent traces in the cyclic group ring, then Newton identities.
    n = q*d+1
    layer, moments = [[1]+[0]*(n-1)], []
    for k in range(1, n+1):
        step = [[0]*n for _ in range(k+1)]
        for j, row in enumerate(layer):
            for i, x in enumerate(row):
                if x:
                    for h in range(1, d+1):
                        step[j][(i+h) % n] += x
                        step[j+1][(i-h) % n] += x
        layer = step
        moments.append([n*row[0] for row in layer])
        if k <= q:
            assert moments[-1][0] == 0
        if k == q+1:
            assert moments[-1][0] > 0
        for j in range(k+1):
            rhs = sum((-1)**(l-1)*v*g.get((n-k+l, k-l-j+t, j-t), 0)
                      for l in range(1, k+1) for t, v in enumerate(moments[l-1]))
            assert k*g.get((n-k, k-j, j), 0) == rhs


# Polynomials in X = 2 cos(2 pi/n), constant coefficient first.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def add(p, r, t=1):
    a = list(p)+[0]*max(0, len(r)-len(p))
    for i, x in enumerate(r):
        a[i] += t*x
    return trim(a)


def mul(p, r):
    a = [0]*(len(p)+len(r))
    for i, x in enumerate(p):
        for j, y in enumerate(r):
            a[i+j] += x*y
    return trim(a)


def divide(p, r):
    assert r[-1] == 1
    a = [0]*max(0, 1+len(p)-len(r))
    while len(p) >= len(r):
        j = len(p)-len(r)
        a[j] = p[-1]
        p = add(p, (0,)*j+r, -a[j])
    return trim(a), p


def cheb(n, init):
    v = [init, (0, 1) if init else (1,)]
    for _ in range(n-1):
        v.append(add((0,)+v[-1], v[-2], -1))
    return v


@lru_cache(None)
def roots(n):
    # Polynomial with the distinct nontrivial real parts, except -2.
    if n % 2 == 0:
        return cheb(n//2, ())[n//2]
    p = (1,)
    for c in cheb(n//2, (2,))[1:]:
        p = add(p, c)
    return p


@lru_cache(None)
def minimal(n):
    p = roots(n)
    for m in range(3, n):
        if n % m == 0:
            p, rem = divide(p, minimal(m))
            assert not rem
    return p


def at_scaled(p, x, scale):
    val, den = 0, 1
    for c in reversed(p):
        val = x*val + c*den
        den *= scale
    return val


def ordering(n):
    # The largest root is isolated: 4 sin^2(pi/n)<40/n^2, next gap >=64/n^2.
    scale = 1 << 128
    lo, hi = 2*scale-40*scale//(n*n), 2*scale
    p = roots(n)
    assert at_scaled(p, lo, scale) < 0 < at_scaled(p, hi, scale)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if at_scaled(p, mid, scale) <= 0:
            lo = mid
        else:
            hi = mid

    @lru_cache(None)
    def sign(a):
        r = divide(a, minimal(n))[1]
        if not r:
            return 0
        val = at_scaled(r, lo, scale)
        deriv = sum(abs(c)*i*2**(i-1) for i, c in enumerate(r) if i)
        assert abs(val)*scale > deriv*scale**(len(r)-1)
        return (val > 0)-(val < 0)
    return sign


def geometry(q, d):
    n = q*d+1
    c, s, sign = cheb(n, (2,)), cheb(n, ()), ordering(n)
    # The common positive coordinate scaling preserves all orientations.
    z = []
    for k in range(n):
        x, y = (), ()
        for l in range(1, d+1):
            x = add(x, c[k*l % n])
            y = add(y, s[k*l % n])
        z.append((x, y))

    def diff(a, b):
        return add(a[0], b[0], -1), add(a[1], b[1], -1)

    def cross(a, b):
        return sign(add(mul(a[0], b[1]), mul(a[1], b[0]), -1))

    def side(a):
        x, y = map(sign, a)
        assert x or y
        return int(y < 0 or (not y and x < 0))

    def cmp(a, b):
        return side(a)-side(b) or -cross(a, b)

    # Verify the entire boundary, including strict turns and all flat portions.
    j = min(range(1, q+1), key=cmp_to_key(lambda i, k: sign(diff(z[i], z[k])[0])))
    hull = list(range(j+1))
    hull += [n-i for i in range(j-int(sign(z[j][1]) == 0), 0, -1)]
    for i, h in enumerate(hull):
        e = diff(z[hull[(i+1) % len(hull)]], z[h])
        assert cross(e, diff(z[hull[i-1]], z[h])) > 0
        assert all(cross(e, diff(b, z[h])) >= 0 for b in z)
    rays = [(add((2,), x, q), add((), y, q)) for x, y in z]
    if q > 2:
        for r in range(1, q+1):
            part = rays[r::q]
            assert all(cmp(a, b) < 0 for a, b in zip(part, part[1:]))
            if len(part) > 1:
                assert cross(part[0], part[-1]) > 0

    def inside(a, b):
        t = cross(a, b)
        return t > 0 or (not t and side(a) == side(b))

    # Exhaustive line counts, independently checked by a rotating pointer.
    depth = n-max(sum(inside(a, b) for b in rays) for a in rays)
    order = sorted(rays, key=cmp_to_key(cmp))*2
    p, best = 0, 0
    for i in range(n):
        while p < i+n and inside(order[i], order[p]):
            p += 1
        best = max(best, p-i)
    assert n-best == depth and 1 <= depth <= n//2
    if q == 2:
        assert depth == d
    return depth


def check_intervals():
    for q in range(2, 10):
        depths = []
        for d in range(1, 5):
            k = geometry(q, d)
            depths.append(k)
            a = interval(q, d)
            graph_check(a, q, True)
            n = len(a)
            if n > 21:
                continue
            g, f = kip(a)
            cycle_moments(q, d, g)
            for r, s in ((1, 0), (0, 1), (-2, 3), (3, -4)):
                p, m, z = plane(a, f, 2*r, q*r, q*s)
                assert max(p, m) <= n-k
            # Find a rational separating direction and verify its strict count.
            found = False
            for b in range(1, 65):
                for r in range(b+1):
                    if gcd(b, r) != 1:
                        continue
                    for v, w in ((b, r), (r, b)):
                        coeff = [0]*(n+1)
                        for (i, j, l), t in f.items():
                            t *= (v*q)**j*(w*q)**l
                            for h in range(i+1):
                                coeff[h] += t*comb(i, h)*(2*v)**(i-h)
                        signs = [x > 0 for x in coeff if x]
                        m = sum(x != y for x, y in zip(signs, signs[1:]))
                        if coeff[0] and max(m, n-m) == n-k:
                            assert max(plane(a, f, 2*v, q*v, q*w)) == n-k
                            found = True
                            break
                    if found:
                        break
                if found:
                    break
            assert found
        print("interval q =", q, "depths d=1..4", depths)


def child(q, switched):
    core = interval(q, 2)
    m = len(core)
    a = [row+[0]*4 for row in core]
    for l in range(4):
        row = [0]*(m+4)
        row[1] = row[2] = 1
        for j, col in enumerate((0, 3, 4), 1):
            row[col] = int((l in (0, j)) != switched)
        a.append(row)
    x = [Q(1, m)]*m+[Q(0)]*4
    y = x[:]
    if switched:
        r = inverse(score(core, q))
        h = [int(i == 0)-r[0][i] for i in range(m)]
        t = 1/(m*max(h))
        j = h.index(max(h))
        assert t <= Q(1, q)
        for i in range(m):
            x[i] += t*r[i][j]
            y[i] -= t*h[i]
        y[m] = t
        assert sum(x) == sum(y) == 1+t/m
    mass = sum(x)
    x, y = [e/mass for e in x], [e/mass for e in y]
    assert game(a, q, x, y) == 1/mass
    return a, x, y, 1/mass


def joined(q, switched):
    a, x, y, alpha = child(q, switched)
    b = interval(q)
    z = lex(b, [a]+[[[0]]]*q)
    graph_check(z, q, True)
    quotient = score(b, q)
    quotient[0][0] = alpha
    r = inverse(quotient)
    totals, dual = list(map(sum, r)), list(map(sum, tr(r)))
    c = Q((-1)**q, q**(q+1))
    assert totals[0] == dual[0] == (1+c)/((q+1)*(1+c*alpha))
    mass = sum(totals)
    assert mass == 1+(1-alpha)*totals[0]/(q+1)
    def lift(w, p):
        return [u*w[0]/mass for u in p]+[u/mass for u in w[1:]]
    v = game(z, q, lift(totals, x), lift(dual, y))
    assert v == 1/mass
    return z, v


def blind(q):
    a, v = joined(q, False)
    b, w = joined(q, True)
    assert v == 1 and 0 < w < 1
    assert sorted(map(sum, a)) not in (sorted(map(sum, b)), sorted(map(sum, tr(b))))
    n, start = len(a), 2*q+1
    r = [[2*x for x in row] for row in eye(n)]
    for i in range(start, start+4):
        for j in range(start, start+4):
            r[i][j] = 1-2*int(i == j)
    assert list(map(sum, r)) == [2]*n
    assert mm(r, tr(r)) == [[4*x for x in row] for row in eye(n)]
    assert mm(r, a) == mm(b, r)
    assert sum(row[i] == 2 for i, row in enumerate(r)) == n-4
    g, f = kip(a)
    assert (g, f) == kip(b)
    for args in ((2, q, 0), (0, 0, 1), (6, 3*q, 4*q)):
        assert plane(a, f, *args) == plane(b, f, *args)
    print("switch q =", q, "n =", n, "F terms", len(f), "values", v, w)


def marked_triples():
    # A labelled bidegree ambiguity is possible only for directed triangles.
    types = {}
    for edges in product((-1, 0, 1), repeat=3):
        a = [[0]*3 for _ in range(3)]
        for (i, j), t in zip(((0, 1), (1, 2), (2, 0)), edges):
            a[i][j], a[j][i] = int(t > 0), int(t < 0)
        key = tuple(map(sum, a+tr(a)))
        if key in types:
            assert key == (1,)*6 and a == tr(types[key])
        types[key] = a
    assert len(types) == 26


def prime(a):
    # A module containing a pair contains the closure under outside distinguishers.
    n = len(a)
    for i in range(n):
        for j in range(i):
            m = {i, j}
            while len(m) < n:
                extra = {k for k in range(n) if k not in m and
                         len({(a[k][l], a[l][k]) for l in m}) > 1}
                assert extra
                m.update(extra)


def scaled(a, q, d, u, v):
    # Twice the Hermitian part of (u+i v) diag(d) M, realified.
    b = [[di*x for x in row] for di, row in zip(d, score(a, q))]
    return realify(b, 0, u, -v)


def local_test(a, q, t):
    n = len(a)
    block = reach(a, t, q)
    assert t not in block
    order = []
    while len(order) < len(block):
        rem = block-set(order)
        order.append(next(i for i in sorted(rem) if not any(a[j][i] for j in rem)))
    h = induced(a, order)
    d = [(4*n*q)**(2*i) for i in range(len(order))]
    assert inertia(scaled(h, q, d, 3, 4)) == (2*len(order), 0, 0)
    level = {i: 0 for i in range(n) if i not in block}
    for i in reversed(order):
        level[i] = 1+min(level[j] for j, e in enumerate(a[i]) if e)
    g = 1+min(level[j] for j, e in enumerate(a[t]) if e)
    assert g >= q+1
    rows = [t]+[next(i for i in reversed(order) if level[i] == j) for j in range(1, g)]
    assert max(sum(a[i][j] for i in rows) for j in range(n)) == 1
    y = [Q(int(i in rows), g) for i in range(n)]
    assert max(mv(tr(score(a, q)), y)) <= Q(q+1, g)
    return g


def chord(q):
    n = q+4
    s = interval(n-1)
    a = [row[:] for row in s]
    a[0][3] = 1
    graph_check(a, q, True)
    prime(a)
    assert mm(a, tr(a)) != mm(tr(a), a)
    assert local_test(a, q, 0) == q+1
    m = score(a, q)
    b = mm(tr(s), m)
    # b=qB. Verify H(B)>=I/10 and the raw pole obstruction.
    assert inertia(unpencil(b, -q, 5, 5))[1] == 0
    assert inertia(unpencil(m, 0, 1, 1))[1] > 0
    u, z = Q(1, q+1), Q(-1, q)
    h = u/(1+z*z)
    y = [u]*n
    for j in range(6):
        y[(2-j) % n] -= h*z**j
    residual = [1-t for t in mv(tr(m), y)]
    assert residual == [-q*h*z**6*int(i == n-3) for i in range(n)]
    err = 10*h/q**6
    assert dot(residual, residual)*100 == q*q*err*err
    assert min(y) > err and sum(y)-1 > n*err
    exact = mv(inverse(tr(m)), [1]*n)
    assert min(exact) > 0 and sum(exact) > 1
    assert sum((t-v)**2 for t, v in zip(y, exact)) <= err*err
    # On a cycle the marked bound is attained, with both positive laws.
    cycle = interval(q)
    assert local_test(cycle, q, 0) == q+1
    assert game(cycle, q, [u]*(q+1), [u]*(q+1)) == 1
    weak = inertia(scaled(cycle, q, [1]*(q+1), 1, 0))
    assert (weak[1] == 0) == (q == 2)


def stationary(q):
    # Independent cyclic cells. Store 6P and 6(q+1)diag(pi) as integers.
    sizes = [2, 3]+[1]*(q-1)
    labels = [i for i, m in enumerate(sizes) for _ in range(m)]
    n, length = len(labels), q+1
    a = lex(interval(q), [[[0]*m for _ in range(m)] for m in sizes])
    graph_check(a, q, True)
    d = [6//sizes[i] for i in labels]
    p = [[x*d[j] for j, x in enumerate(row)] for row in a]
    assert list(map(sum, p)) == [6]*n and mv(tr(p), d) == [6*x for x in d]
    dp = [[x*t for x in row] for t, row in zip(d, p)]
    gram = mm(tr(p), dp)
    slack = [[36*d[i]*int(i == j)-x for j, x in enumerate(row)]
             for i, row in enumerate(gram)]
    assert inertia(slack) == (n-length, 0, length)
    # Equation (23) in weighted coordinates, and all lag blocks through q.
    power = eye(n)
    for k in range(1, q+1):
        power = mm(power, p)
        assert all(power[i][i] == 0 for i in range(n))
        for i, row in enumerate(power):
            assert row == [6**(k-1)*d[j]*int((labels[j]-labels[i]) % length == k)
                           for j in range(n)]
        for i in range(n):
            x = [6*length*int(i == j)-d[i] for j in range(n)]
            dx = [t*r for t, r in zip(d, x)]
            assert (6*length-d[i])*dot(dx, mv(power, x)) == -d[i]*6**k*dot(dx, x)
    for v, w in ((1, 0), (-2, 1), (0, 1)):
        full = inertia(realify(dp, 0, v, w))
        pc, nc, zc = inertia(realify(interval(q), 0, v, w))
        assert full == (pc, nc, zc+2*(n-length))
    # The q-step inverse polynomial identity holds without a convergence claim.
    poly = eye(n)
    for _ in range(q):
        poly = [[int(i == j)-q*x for j, x in enumerate(row)]
                for i, row in enumerate(mm(a, poly))]
    assert sum(poly[i][i] for i in range(n)) == n
    power = eye(n)
    for _ in range(q+1):
        power = mm(power, a)
    assert mm(score(a, q), poly) == [
        [int(i == j)-(-q)**(q+1)*x for j, x in enumerate(row)]
        for i, row in enumerate(power)]


def main():
    check_intervals()
    edge, one = [[0, 1], [0, 0]], [[0]]
    for q in range(2, 8):
        check_sub(q, interval(q), [edge]*(q+1), True)
        check_sub(q, interval(q), [edge, interval(q)]+[one]*(q-1))
        check_sub(q, interval(q, 2), [edge, [[0, 0], [0, 0]]]+[one]*(2*q-1))
    print("uniform and mixed substitution identities passed")
    for q in range(2, 15):
        chord(q)
        stationary(q)
    print("stationary powers, rotated metric, marked balls, prime graphs and residuals passed")
    marked_triples()
    for q in range(2, 9):
        blind(q)
    print("DATG 46: all exact checks passed")


if __name__ == "__main__":
    main()
