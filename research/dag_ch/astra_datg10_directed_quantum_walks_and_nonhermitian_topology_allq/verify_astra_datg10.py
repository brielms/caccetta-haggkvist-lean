"""Exact finite checks for DATG 10. Standard library only. Run without -O."""
import resource
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path


# Polynomials in ascending order. The zero polynomial is [].
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def pmul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def peval(a, x):
    y = 0
    for c in reversed(a):
        y = x*y+c
    return y


def signed_chain(a, b):
    """Euclidean chain with negative remainders, positive rescalings only."""
    seq = [a]
    while b:
        seq.append(b)
        r = a.copy()
        while len(r) >= len(b):
            k, t = len(r) - len(b), F(r[-1], b[-1])
            for i, c in enumerate(b):
                r[i+k] -= t*c
            trim(r)
        a, b = b, [F(-c, abs(r[-1])) for c in r]
    return seq


def variations(values):
    values = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(values, values[1:]))


def index(seq):
    return (variations([p[-1] * (-1)**(len(p)-1) for p in seq])
            - variations([p[-1] for p in seq]))


def winding(poly, x=0, y=0):
    """Point-gap winding of a real polynomial about x+iy, None on its curve."""
    d = len(poly) - 1
    if peval(poly, -1) == x and not y:
        return None
    # (1-it)^d [p((1+it)/(1-it)) - (x+iy)].
    a, b = [0] * (d+1), [0] * (d+1)
    for j, c in enumerate(poly):
        coeff = pmul([comb(j, k) for k in range(j+1)],
                     [(-1)**k * comb(d-j, k) for k in range(d-j+1)])
        for k, v in enumerate(coeff):
            re, im = (c, 0) if j else (c-x, -y)
            for _ in range(k % 4):
                re, im = -im, re
            a[k] += re*v
            b[k] += im*v
    if not b[-1]:
        a, b = [-t for t in b], a
    chain = signed_chain(trim(b), trim(a))
    gcd = chain[-1]
    if len(gcd) > 1 and index(signed_chain(gcd, [k*gcd[k] for k in range(1, len(gcd))])):
        return None
    twice = d + index(chain)
    assert 0 <= twice <= 2*d and twice % 2 == 0
    return twice // 2


def chamber(d, x, y):
    """Independent half-turn count, using Gaussian rational signs."""
    y = abs(y)
    if not y:
        if x in (-1, d) or (x == 0 and d > 1):
            return None
        return d if -1 < x < 0 else int(0 <= x < d)
    a, b, k = 1, 0, 0
    u = x*(1+x) + y*y
    for _ in range(d):
        a, b = a*u-b*y, a*y+b*u
        if b < 0 or (not b and a < 0):
            a, b, k = -a, -b, k+1
    cross = b*(1+x) - a*y
    return None if not cross else k + int(cross > 0)


def check_winding():
    tests = boundary = 0
    for d in range(1, 13):
        poly = [0] + [1]*d
        samples = [(x, 0) for x in (-2, -1, 0, F(1, 2), d, d+1)]
        samples += [(-F(1, q), 0) for q in range(2, 13)]
        samples += [(F(x, 3), F(y, 3)) for x in range(-5, 7, 2) for y in (-3, 1, 5)]
        for u, v in [(0, 1), (F(3, 5), F(4, 5)), (-F(5, 13), F(12, 13))]:
            a, b, x, y = 1, 0, 0, 0
            for _ in range(d):
                a, b = a*u-b*v, b*u+a*v
                x, y = x+a, y+b
            assert chamber(d, x, y) is None
            samples.append((x, y))
        for x, y in samples:
            got = winding(poly, x, y)
            assert got == chamber(d, x, y), (d, x, y, got)
            boundary += got is None
            tests += 1
    assert winding([2, -5, 2]) == 1  # reciprocal pair
    assert winding([1, -4, 4]) == 2  # repeated interior root
    assert winding([1, 0, 2, 0, 1]) is None
    print(f"Winding: {tests} chamber/Sturm comparisons ({boundary} boundary), 3 degeneracies")


def check_voltages():
    """Independent Laurent, cycle, and dual-certificate checks on finite lifts."""
    from itertools import permutations, product

    def large_index(b, edges, modify):
        # Leibniz expansion of det(I - B_modified(x)), including Laurent powers.
        entries = [[{} for _ in range(b)] for _ in range(b)]
        for i in range(b):
            entries[i][i][0] = 1
        for i, j, a in edges:
            row = entries[i][j]
            k = modify(a)
            row[k] = row.get(k, 0) - 1
        poly = {}
        for p in permutations(range(b)):
            inv = sum(i > j for k, i in enumerate(p) for j in p[k+1:])
            term = {0: (-1)**inv}
            for i, j in enumerate(p):
                new = {}
                for e, c in term.items():
                    for f, d in entries[i][j].items():
                        new[e+f] = new.get(e+f, 0) + c*d
                term = new
            for k, c in term.items():
                poly[k] = poly.get(k, 0) + c
        assert poly[0] == 1
        top = max(k for k, c in poly.items() if c)
        # On |x|=R, lower terms sum to at most lower * R**(top-1).
        lower = sum(abs(c) for k, c in poly.items() if k < top)
        radius = lower + 1
        assert abs(poly[top]) * radius > lower
        return top

    def packing_index(b, edges, q, m):
        # Expand det(I + weighted B) with one term per directed packing.
        # The dummy diagonal is distinguished from a loop of shift zero.
        terms = []
        options = {(i, j): ([None] if i == j else []) for i in range(b) for j in range(b)}
        for edge in edges:
            options[edge[:2]].append(edge)
        for p in permutations(range(b)):
            sign = (-1)**sum(i > j for k, i in enumerate(p) for j in p[k+1:])
            for choice in product(*(options[i, j] for i, j in enumerate(p))):
                arcs = frozenset(e for e in choice if e is not None)
                h = sum(e[2] for e in arcs)
                assert (not arcs and not h) or (0 < q*h < m*len(arcs))
                terms.append((h, sign, arcs))
        degree, _, best = max(terms, key=lambda item: item[0])
        # Give the maximizing packing large weights. Even the sum of
        # absolute contributions from all other terms is smaller.
        base = len(terms)+1
        poly = [0]*(degree+1)
        for h, sign, arcs in terms:
            poly[h] += sign * F(base**len(arcs & best), base**len(arcs - best))
        assert abs(poly[-1]) > sum(map(abs, poly[:-1]))
        assert winding(poly) == degree and q*degree < b*m

    def cycle_means(b, edges):
        def visit(start, i, path, total):
            for tail, j, a in edges:
                if tail != i:
                    continue
                if j == start:
                    yield F(total+a, len(path))
                elif j > start and j not in path:
                    yield from visit(start, j, path+(j,), total+a)
        for i in range(b):
            yield from visit(i, i, (i,), 0)

    def dual(b, edges, D):
        # Difference constraints with a dummy source. Perturb only left ends.
        left, right = [F(0)]*b, [F(0)]*b
        for _ in range(b-1):
            for i, j, a in edges:
                left[j] = max(left[j], left[i] - a + F(1, 2*b))
                right[j] = min(right[j], right[i] - a + D)
        left = [x + F(i, 4*b*b) for i, x in enumerate(left)]
        offset = 1 + max(left) - min(right)
        right = [x + offset for x in right]
        assert len({x % 1 for x in left}) == b
        assert all(left[j]+a > left[i] and right[j]+a <= right[i]+D
                   for i, j, a in edges)

        def contains(i, j):
            shift = (right[i] - right[j]) // 1
            return i != j and left[i] < left[j]+shift

        keep = [i for i in range(b) if not any(contains(i, j) for j in range(b))]
        path, advance = [], []
        i = keep[0]
        while i not in path:
            path.append(i)
            choices = []
            for j in keep:
                a = (D + right[i] - right[j]) // 1
                if left[j]+a > left[i]:
                    choices.append((right[j]+a - right[i], j, a))
            if not choices:
                return [i], 0, len(keep)
            step, i, a = max(choices)
            assert 0 < step <= D
            advance.append(a)
        k = path.index(i)
        return path[k:], sum(advance[k:]), len(keep)

    count = passed = tight = pruned = 0

    def test(b, edges, q, m, expect_tight=False):
        nonlocal count, passed, tight, pruned
        assert len(set(edges)) == len(edges)
        count += 1
        L = b + 1
        low = large_index(b, edges, lambda a: 1 - L*a)
        high = large_index(b, edges, lambda a: 1 + L*(q*a - m))
        means = list(cycle_means(b, edges))
        D = max(means, default=F(0))
        assert (low == 0) == all(x > 0 for x in means)
        assert (high == 0) == (q*D < m)
        if low or high:
            assert not expect_tight
            return
        passed += 1
        packing_index(b, edges, q, m)
        orbit, H, size = dual(b, edges, D)
        h = len(orbit)
        pruned += size < b
        assert 0 <= H <= h*D and 1 + q*H <= h*m
        loads = [sum(i in orbit and j == v for i, j, _ in edges) for v in range(b)]
        assert max(loads) <= H
        assert min(sum(i == v for i, _, _ in edges) for v in range(b)) <= b*D

        # Construct the simple lift, coalescing collisions. Check all columns
        # against the uniform dual on the selected types and all deck translates.
        adj = [set() for _ in range(b*m)]
        for i, j, a in edges:
            for t in range(m):
                adj[i*m+t].add(j*m + (t+a) % m)
        load = [0]*(b*m)
        for i, row in enumerate(adj):
            if i//m in orbit:
                load[i] += 1
                for j in row:
                    load[j] += q
            level = {i}
            for _ in range(q):
                level = set().union(*(adj[j] for j in level))
                assert i not in level
        assert max(load) <= h*m
        degree = min(map(len, adj))
        assert 1 + q*degree <= b*m
        if expect_tight:
            assert 1 + q*degree == b*m
            tight += 1
            assert h == b and H == degree and D == F(degree, b)
            # This generator's vertex (i,t) has circular coordinate b*t+i.
            for v, row in enumerate(adj):
                i, t = divmod(v, m)
                assert {(b*(j % m - t) + j//m - i) % (b*m) for j in row} == set(range(1, degree+1))

    options = [(), (-1,), (0,), (1,), (2,), (0, 2)]
    for labels in product(options, repeat=4):
        test(2, [(k//2, k % 2, a) for k, shifts in enumerate(labels) for a in shifts], 5, 8)
    test(2, [(0, 1, -3), (0, 1, 3), (0, 1, 4), (1, 1, 1)], 5, 6)
    test(3, [(0, 1, a) for a in range(3)] + [(1, 2, 0), (2, 0, 1)], 7, 8)
    for q, b in product((2, 5, 7, 11), range(1, 6)):
        for d in range(b+1, 2*b+1):
            m, rem = divmod(q*d+1, b)
            if rem == 0:
                edges = [(i, (i+s) % b, (i+s)//b) for i in range(b) for s in range(1, d+1)]
                test(b, edges, q, m, True)
                test(b, [(i, j, a + i*i - j*j) for i, j, a in edges], q, m)
    assert 0 < tight < passed < count and pruned
    print(f"Voltage windings: {count} pairs, {passed} dual and packing certificates, {pruned} pruned, {tight} tight templates")


# Matrices act on columns. Metrics below are diagonal.
def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def transp(a):
    return list(map(list, zip(*a)))


def plus(a, b, k=1):
    return [[x+k*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(c, a):
    return [[c*x for x in r] for r in a]


def mul(a, b):
    rows = [[(j, x) for j, x in enumerate(r) if x] for r in b]
    out = []
    for r in a:
        line = [0] * len(b[0])
        for i, x in enumerate(r):
            if x:
                for j, y in rows[i]:
                    line[j] += x*y
        out.append(line)
    return out


def block(a, b, c, d):
    return [r+s for r, s in zip(a, b)] + [r+s for r, s in zip(c, d)]


def adj(a, pi):
    return [[F(pi[j]*a[j][i], pi[i]) for j in range(len(a))] for i in range(len(a))]


def elim(a):
    """Fractional elimination. Return determinant and upper matrix, with optional RHS."""
    a = [r[:] for r in a]
    ans = 1
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return 0, a
        if i != j:
            ans = -ans
            a[i], a[j] = a[j], a[i]
        ans *= a[j][j]
        for i in range(j+1, len(a)):
            if a[i][j]:
                k = F(a[i][j], a[j][j])
                for t in range(j, len(a[i])):
                    a[i][t] -= k*a[j][t]
    return ans, a


def solve(a, b):
    det, t = elim([r+[v] for r, v in zip(a, b)])
    assert det
    x = [0]*len(a)
    for i in reversed(range(len(a))):
        x[i] = F(t[i][-1] - sum(t[i][j]*x[j] for j in range(i+1, len(a))), t[i][i])
    return x


def charpoly(a):
    n = len(a)
    b = eye(n)
    coeff = [1]
    for k in range(1, n+1):
        b = mul(a, b)
        coeff.append(-F(tr(b), k))
        for i in range(n):
            b[i][i] += coeff[-1]
    assert not any(map(any, b))
    return coeff[::-1]


def shift(n, twist=1):
    return eye(n)[1:] + [[twist]+[0]*(n-1)]


def band(n, d, twist=1):
    return [[sum((twist if i+s >= n else 1)
                 for s in range(1, d+1) if (i+s) % n == j)
             for j in range(n)] for i in range(n)]


def check_hermitization(a, pi, z):
    n = len(a)
    b = plus(a, eye(n), -z)
    c = adj(b, pi)
    zero = scale(0, eye(n))
    h = block(zero, b, c, zero)
    g = mul(b, c)
    p = charpoly(h)
    assert p[1::2] == [0]*n and p[::2] == charpoly(g) == charpoly(mul(c, b))
    assert p[0] == (-1)**n * elim(b)[0]**2
    t = 1 + max(sum(map(abs, row)) for row in h)
    lhs = plus(scale(t, eye(2*n)), h, -1)
    rhs = plus(scale(t, eye(2*n)), h)
    assert mul(lhs, rhs) == block(plus(scale(t*t, eye(n)), g, -1), zero, zero,
                                  plus(scale(t*t, eye(n)), mul(c, b), -1))
    return p


def complex_gap(a, pi, x, y):
    """Recover the genuine complex Hermitized polynomial from its realification."""
    n = len(a)
    real, imag = plus(a, eye(n), -x), scale(y, eye(n))
    doubled = block(real, imag, scale(-1, imag), real)
    # In real coordinates each eigenvalue of the Hermitization occurs twice.
    full = check_hermitization(doubled, pi+pi, 0)
    top = full[::-1]
    root = [1]
    for k in range(1, 2*n+1):
        root.append(F(top[k]-sum(root[j]*root[k-j] for j in range(1, k)), 2))
    assert pmul(root, root) == top and not any(root[1::2])
    # Independent evaluation of |det(A-zI)|^2 by Gaussian Horner.
    re, im = 0, 0
    for value in reversed(charpoly(a)):
        re, im = re*x-im*y+value, re*y+im*x
    assert root[-1] == (-1)**n*(re*re+im*im)
    return root[::-1]


def below(a, threshold):
    """Inertia of AA^t - threshold I by exact symmetric elimination."""
    g = plus(mul(a, transp(a)), eye(len(a)), -threshold)
    neg = 0
    for k in range(len(a)):
        pivot = g[k][k]
        assert pivot
        neg += pivot < 0
        for i in range(k+1, len(a)):
            if g[i][k]:
                ratio = F(g[i][k], pivot)
                for j in range(k+1, i+1):
                    g[i][j] -= ratio*g[j][k]
    return neg


def check_bands():
    tests = 0
    for q in range(2, 8):
        for d in range(1, 4):
            n = q*d+1
            a, t = band(n, d), band(n, d, 0)
            delta = plus(a, t, -1)
            assert sum(map(sum, delta)) == d*(d+1)//2
            assert abs(elim([r[:d] for r in delta[-d:]])[0]) == 1
            assert not any(map(any, delta[:-d]))
            assert charpoly(t) == [0]*n+[1]
            w = eye(n)
            for j in range(1, q+2):
                w = mul(w, a)
                assert tr(w) == (n*comb(d+q-1, q) if j == q+1 else 0)
            # The companion polynomial has zeros alpha^n for p(alpha)=-1/q.
            c = shift(d, 0)
            c[-1] = [-F(1, q)] + [-1]*(d-1)
            cn = eye(d)
            for _ in range(n):
                cn = mul(cn, c)
            seam = charpoly(cn)
            assert winding(seam) == d
            for u in range(d+1):
                f = plus(band(n, d, u), eye(n), F(1, q))
                assert elim(f)[0] == (-1)**((n+1)*d) * peval(seam, u)
            if n <= 14:
                p = check_hermitization(t, [1]*n, -F(1, q))
                check_hermitization(a, [1]*n, -F(1, q))
                assert p[0] == (-1)**n * F(1, q)**(2*n)
            tests += 1
    counts = []
    for q, d in [(2, 18), (5, 12), (7, 9)]:
        n = q*d + 1
        threshold = F(1, q*q)
        assert below(band(n, d), threshold) == 0
        count = below(band(n, d, 0), threshold)
        assert 1 < count <= d
        counts.append(count)
    # Exact finite gap below the bulk floor. For d=2, p+1/2 has
    # both roots of squared modulus 1/2.
    for n in (20, 27, 35):
        assert below(plus(band(n, 2, 0), eye(n), F(1, 2)), F(1, 1024)) == 2
    for a in (band(5, 2), band(5, 2, 0), shift(4, 0)):
        for x, y in ((0, 1), (F(3, 5), F(4, 5))):
            complex_gap(a, [1]*len(a), x, y)
    print(f"Bands: {tests} seam polynomials and cuts, 6 complex shifts, 3 skin splits, subgap counts {counts}")


def stationary(p):
    n = len(p)
    a = plus(transp(p), eye(n), -1)
    a[-1] = [1]*n
    pi = solve(a, [0]*(n-1) + [1])
    assert min(pi) > 0 and mul([pi], p) == [pi] and sum(pi) == 1
    return pi


def check_dilation(p, pi, q):
    """Decompose the stationary q-step word law into weighted cycles."""
    n = len(p)
    paths = {(i,): mass for i, mass in enumerate(pi)}
    for _ in range(q):
        paths = {w+(j,): mass*t for w, mass in paths.items()
                 for j, t in enumerate(p[w[-1]]) if t}
    nxt = {}
    for w in paths:
        nxt.setdefault(w[:-1], set()).add(w)
    joint = [[[0]*n for _ in range(n)] for _ in range(q+1)]
    while paths:
        v = next(iter(paths))[:-1]
        seen, walk = {}, []
        while v not in seen:
            seen[v] = len(walk)
            edge = min(nxt[v])
            walk.append(edge)
            v = edge[1:]
        cycle = walk[seen[v]:]
        c = min(paths[e] for e in cycle)
        for t, e in enumerate(cycle):
            paths[e] -= c
            if not paths[e]:
                del paths[e]
                nxt[e[:-1]].remove(e)
            for k in range(q+1):
                j = cycle[(t+k) % len(cycle)][0]
                assert e[k] == j
                joint[k][e[0]][j] += c
    pk = eye(n)
    for k in range(q+1):
        assert joint[k] == [[pi[i]*x for x in row] for i, row in enumerate(pk)]
        if k:
            assert all(pk[i][i] == p[i][i]**k for i in range(n))
        pk = mul(pk, p)


def check_szegedy(p, pi, q):
    """Orthogonal projections in L^2(pi_i p_ij), without square roots."""
    n = len(p)
    edges = [(i, j) for i, row in enumerate(p) for j, v in enumerate(row) if v]
    m = len(edges)
    rev = adj(p, pi)
    mu = [pi[i]*p[i][j] for i, j in edges]
    x = [[int(i == v) for v in range(n)] for i, j in edges]
    y = [[int(j == v) for v in range(n)] for i, j in edges]
    xt = [[p[i][j] if i == v else 0 for i, j in edges] for v in range(n)]
    yt = [[rev[j][i] if j == v else 0 for i, j in edges] for v in range(n)]
    assert mul(xt, y) == p and mul(yt, x) == rev
    assert mul(xt, x) == mul(yt, y) == eye(n)
    rx = plus(scale(2, mul(x, xt)), eye(m), -1)
    ry = plus(scale(2, mul(y, yt)), eye(m), -1)
    u = mul(rx, ry)
    assert adj(u, mu) == mul(ry, rx) and mul(u, adj(u, mu)) == eye(m)
    g = mul(p, rev)
    # Clear all endpoint factors before comparing characteristic polynomials.
    cp, cg = charpoly(u), charpoly(g)
    for t in range(2, 3+m+2*n):
        assert (peval(cp, t)*(t-1)**(2*n)
                == (t-1)**m * (4*t)**n * peval(cg, F((t+1)**2, 4*t)))
    ut = eye(m)
    a, b = plus(scale(2, g), eye(n), -1), plus(scale(2, mul(rev, p)), eye(n), -1)
    ax, bx, ay, by = eye(n), a, eye(n), b
    for k in range(1, q+1):
        ut = mul(ut, u)
        assert mul(mul(xt, ut), x) == bx and mul(mul(yt, ut), y) == by
        assert tr(ut) == m-2*n+2*tr(bx)
        ax, bx = bx, plus(scale(2, mul(a, bx)), ax, -1)
        ay, by = by, plus(scale(2, mul(b, by)), ay, -1)
    check_dilation(p, pi, q)


def check_flux(a, q):
    """Coefficients of (v A - v^-1 A^t)^k and the Dirac return blocks."""
    n = len(a)
    at, zero = transp(a), scale(0, eye(n))
    h = block(zero, a, at, zero)
    gram = mul(a, at)
    hk, gg, sk, ak = eye(2*n), eye(n), eye(n), eye(n)
    coeff = {0: eye(n)}
    for k in range(1, q+2):
        new = {}
        for e, mat in coeff.items():
            new[e+1] = plus(new.get(e+1, zero), mul(mat, a))
            new[e-1] = plus(new.get(e-1, zero), mul(mat, at), -1)
        coeff = new
        ak = mul(ak, a)
        assert coeff[k] == ak and coeff[-k] == scale((-1)**k, transp(ak))
        assert (tr(ak) == 0) == (k <= q)
        sk = mul(sk, plus(a, at, -1))
        total = zero
        for mat in coeff.values():
            total = plus(total, mat)
        assert sk == total and (k % 2 == 0 or all(not sk[i][i] for i in range(n)))
        if k == 2:
            assert all(sk[i][i] == -sum(a[i])-sum(at[i]) for i in range(n))
        hk = mul(hk, h)
        if not k % 2:
            gg = mul(gg, gram)
            assert [r[:n] for r in hk[:n]] == gg and tr(hk) == 2*tr(gg)
        else:
            assert not any(hk[i][i] for i in range(2*n))


def check_budget(q, a, raw):
    n = len(a)
    m = plus(eye(n), a, q)
    scores = [r[0] for r in mul(m, [[x] for x in raw])]
    w = [F(x, min(scores)) for x in raw]
    s = [F(x, min(scores)) for x in scores]
    p = [[val*w[j]/s[i] for j, val in enumerate(row)] for i, row in enumerate(m)]
    pi = stationary(p)
    check_szegedy(p, pi, q)
    check_hermitization(p, pi, F(1, 3))
    t = plus(p, [pi]*n, -1)
    b = tr(mul(t, adj(t, pi)))
    u = [p[i][i] for i in range(n)]
    e = q*sum(pi[i]/pi[j]*w[j]*p[i][j]*(1-1/s[i]) for i in range(n) for j in range(n))
    assert e >= 0 and b == q*sum(w)-1-(q-1)*sum(x*x for x in u)-e
    powers = [eye(n), t]
    for k in range(2, q+1):
        powers.append(mul(powers[-1], t))
        assert tr(powers[-1]) == sum(x**k for x in u)-1
    for r in range(1, q):
        # Include random stopping times, independently in the two factors.
        for c in (0, F(1, 3)):
            f, g = [plus(scale(1-c, powers[j]), t, c) for j in (r, q-r)]
            h = sum(((1-c)*x**r+c*x)*((1-c)*x**(q-r)+c*x) for x in u)
            assert tr(mul(f, g)) == h-1
            prod = tr(mul(f, adj(f, pi))) * tr(mul(g, adj(g, pi)))
            assert prod >= (1-h)**2
            if b*b >= (q-1)**2 * prod:
                assert sum(w) >= 1
    return e


def check_walks():
    count = 0
    for q in (2, 5, 6, 7):
        for irregular in (False, True):
            n = q+3 if irregular else q+1
            a = shift(n)
            if irregular:
                a[0][2] = a[2][4] = 1
            p = [[F(x, sum(row)) for x in row] for row in a]
            check_szegedy(p, stationary(p), q)
            check_flux(a, q)
            e = check_budget(q, a, list(range(1, n+1)) if irregular else [1]*n)
            assert (e > 0) == irregular
            count += 2
    for q in (2, 5):
        n = 2*q+1
        a = band(n, 2)
        p = scale(F(1, 2), a)
        check_szegedy(p, stationary(p), q)
        check_flux(a, q)
        assert check_budget(q, a, [1]*n) == 0
        count += 2
    print(f"Walks: {count} exact Szegedy matrices and word dilations, {count//2} flux and score checks")


def stein_tail(t, pi, R):
    """Solve the rational Stein equation on the full, centered space."""
    n = len(t)
    star = adj(t, pi)
    square = mul(t, t)
    rhs = scale(F(1, R**4), mul(square, adj(square, pi)))
    pairs = [(i, j) for i in range(n) for j in range(n)]
    a = [[int((i, j) == (k, l))-F(t[i][k]*star[l][j], R**2)
          for k, l in pairs] for i, j in pairs]
    x = solve(a, [rhs[i][j] for i, j in pairs])
    mat = [x[i*n:(i+1)*n] for i in range(n)]
    assert mat == plus(rhs, mul(mul(t, mat), star), F(1, R**2))
    return tr(mat)


def check_resolvent():
    # Compare Stein sums to closed periodic tails on the cycle and to
    # two-sided partial-series bounds on a non-normal holding chain.
    for n in (3, 5, 7):
        t = plus(shift(n), [[F(1, n)]*n for _ in range(n)], -1)
        assert stein_tail(t, [1]*n, 2) == F(n-1, 12)
    for q in (2, 5):
        n = q+2
        a = shift(n)
        a[0][2] = 1
        m = plus(eye(n), a, q)
        p = [[F(x, sum(row)) for x in row] for row in m]
        pi = stationary(p)
        t = plus(p, [pi]*n, -1)
        assert mul(t, adj(t, pi)) != mul(adj(t, pi), t)
        R = F(q+1, q)
        exact = stein_tail(t, pi, R)
        power, partial = t, 0
        for j in range(2, 2*q+3):
            power = mul(power, t)
            term = tr(mul(power, adj(power, pi))) / R**(2*j)
            partial += term
            assert partial <= exact <= partial + term/(R**2-1)
        complex_gap(p, pi, F(1, 3), F(1, 4))

    # On the word-shift example, P^k for k>=2 is a layer shift times
    # averaging. Direct small matrices check the whole Fourier tail at R=2
    # by grouping terms periodically for the open P, including centering.
    for q in (2, 5, 7):
        d, L = 2, 2*q
        n = L*d*d
        p = [[0]*n for _ in range(n)]
        for i in range(n):
            for z in range(d):
                p[i][((i//(d*d)+1) % L)*d*d+(i % d)*d+z] = F(1, d)
        center = [[F(1, n)]*n for _ in range(n)]
        power = eye(n)
        energies = []
        for j in range(1, L+3):
            power = mul(power, p)
            if j == 2:
                second = power
            t = plus(power, center, -1)
            energies.append(sum(x*x for row in t for x in row))
        assert second == power and energies[0] == L*d-1
        assert set(energies[1:]) == {L-1}
        assert sum(energies[j-1]*F(1, 4**j) for j in range(2, L+2))/(1-F(1, 4**L)) == F(L-1, 12)
    # The inequalities at large d require no large matrices.
    for q in range(3, 51):
        d = 64*q**3
        h, L, R = F(1, 1+q*d), 2*q, 1+F(1, q)
        b = L*d*d*h*h + L*d*(1-h)**2-1
        assert 2*b >= L*d
        assert (q-1)**2*R**(2*q-2)*6*L <= b*R*R*(R*R-1)
        assert (q-1)*(L*d-1)*(1-2*h)**q > b
    print("Resolvent: 5 Stein solves, 2 complex score shifts, 3 exact periodic tails and 48 phase/gap separations")


def check_obstructions():
    def masses(q, size, reverse):
        L = len(size)
        c = [[int(i == j)*F(1, size[i])+q*int(j == (i+reverse) % L)
              for j in range(L)] for i in range(L)]
        x = solve(c, [1]*L)
        assert min(x) > 0
        return sum(x)

    for q in range(2, 15):
        L, t = max(q+1, 6), -F(1, q)
        laws, blocks = [], []
        for a in (2, 3):
            size = [1+int(i in (0, a)) for i in range(L)]
            blocks.append(sorted(zip(size, size[1:]+size[:1])))
            w = masses(q, size, 1)
            assert w == masses(q, size, -1) and w >= 1
            laws.append(w)
        assert blocks[0] == blocks[1]
        assert laws[0]-laws[1] == sum(t**k for k in range(3, L-2))/(4*q*(1-t**L/4)) < 0
        # Imperfect packing on a cycle of cycles.
        m = 2*q
        n = (q+1)*m
        incoming = set(range(n-m, n)) | {m-1}
        seen = set()
        charge = 0
        for k in range(q):
            tails = {(v-k*m) % n for v in incoming}
            seen |= tails
            if k:
                charge += 2*(q-k)*len(incoming & tails)
        assert 0 not in seen and n-len(seen)-1 == charge == 2*(q-1)
    print("Obstructions: 13 isospectral game pairs and 13 compensated packings")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_winding()
    check_voltages()
    check_bands()
    check_walks()
    check_resolvent()
    check_obstructions()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert rss * (1 if sys.platform == "darwin" else 1024) < 600_000_000
    assert not (Path(__file__).parent / "__pycache__").exists()
    print("PASS: exact finite checks, peak resident memory below 600 MB")


if __name__ == "__main__":
    main()
