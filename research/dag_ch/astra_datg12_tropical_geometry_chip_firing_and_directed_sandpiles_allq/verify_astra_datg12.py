"""Deterministic finite checks for DATG 12. Python standard library only.

All mathematical operations are integer or Fraction operations. Assertions are
the tests. No files, randomness, cached data, network, or numerical solvers.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, lcm, prod
import sys


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return list(map(list, zip(*a)))


def mv(a, v):
    return [sum(x*y for x, y in zip(row, v)) for row in a]


def mm(a, b):
    cols = tr(b)
    return [mv(cols, row) for row in a]


def add(a, b, c=1):
    return [[x+c*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(a, c):
    return [[c*x for x in row] for row in a]


def block(a, b, c, d):
    return [r+s for r, s in zip(a, b)] + [r+s for r, s in zip(c, d)]


def diagonal(ds):
    return [[int(i == j)*v for j in range(len(ds))] for i, v in enumerate(ds)]


def direct(blocks):
    n = sum(map(len, blocks))
    result = []
    for mat in blocks:
        k = len(result)
        result.extend([0]*k + row + [0]*(n-k-len(mat)) for row in mat)
    return result


def minor(a, r, s=None):
    if s is None:
        s = r
    return [row[:s]+row[s+1:] for i, row in enumerate(a) if i != r]


def det(a):
    """Bareiss, row pivoting. The determinant of the empty matrix is one."""
    if not a:
        return 1
    b = [r[:] for r in a]
    sign = last = 1
    for k in range(len(a)-1):
        p = next((i for i in range(k, len(a)) if b[i][k]), None)
        if p is None:
            return 0
        if p != k:
            b[p], b[k] = b[k], b[p]
            sign = -sign
        pivot = b[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                x = pivot*b[i][j] - b[i][k]*b[k][j]
                b[i][j], rem = divmod(x, last)
                assert rem == 0
        last = pivot
    return sign*b[-1][-1]


def inverse(a):
    n = len(a)
    b = [list(map(F, r+s)) for r, s in zip(a, eye(n))]
    for j in range(n):
        i = next(i for i in range(j, n) if b[i][j])
        b[j], b[i] = b[i], b[j]
        b[j] = [v/b[j][j] for v in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                b[i] = [x-b[i][j]*y for x, y in zip(b[i], b[j])]
    return [r[n:] for r in b]


def lcd(v):
    return lcm(*(x.denominator for x in v))


def smith(a, transforms=False):
    """Euclidean row/column operations, with divisibility repair at each pivot."""
    b = [r[:] for r in a]
    n, m = len(b), len(b[0]) if b else 0
    p, t = (eye(n), eye(m)) if transforms else ([], [])

    def row(i, j, c):
        for x in (b, p) if transforms else (b,):
            x[i] = [u+c*v for u, v in zip(x[i], x[j])]

    def col(i, j, c):
        for x in (b, t) if transforms else (b,):
            for r in x:
                r[i] += c*r[j]

    def swap(i, j, k):
        for x in (b, p) if transforms else (b,):
            x[k], x[i] = x[i], x[k]
        for x in (b, t) if transforms else (b,):
            for r in x:
                r[k], r[j] = r[j], r[k]

    for k in range(min(n, m)):
        pivot = min(((abs(b[i][j]), i, j) for i in range(k, n)
                     for j in range(k, m) if b[i][j]), default=None)
        if pivot is None:
            break
        swap(pivot[1], pivot[2], k)
        while True:
            if b[k][k] < 0:
                row(k, k, -2)
            h = b[k][k]
            for i in range(k+1, n):
                if b[i][k]:
                    row(i, k, -((b[i][k]+h//2)//h))
                    if b[i][k]:
                        swap(i, k, k)
                        break
            else:
                for j in range(k+1, m):
                    if b[k][j]:
                        col(j, k, -((b[k][j]+h//2)//h))
                        if b[k][j]:
                            swap(k, j, k)
                            break
                else:
                    bad = next((i for i in range(k+1, n)
                                if any(x % h for x in b[i][k+1:])), None)
                    if bad is None:
                        break
                    row(k, bad, 1)
    ds = [b[i][i] for i in range(min(n, m))]
    assert all(b[i][j] == 0 for i in range(n) for j in range(m) if i != j)
    assert all((not v or (u and v % u == 0)) for u, v in zip(ds, ds[1:]))
    if transforms:
        assert mm(mm(p, a), t) == b and abs(det(p)) == abs(det(t)) == 1
        return ds, p, t
    return ds


def factors(a):
    return tuple(d for d in smith(a) if d != 1)


def interval(n, d):
    return [[int(1 <= (j-i) % n <= d) for j in range(n)] for i in range(n)]


def graph(out):
    return [[int(j in s) for j in range(len(out))] for s in out]


def lap(a):
    return add(diagonal(list(map(sum, a))), a, -1)


def shifted(a, q):
    return add(eye(len(a)), a, q)


def girth(a):
    best = len(a)+1
    for i in range(len(a)):
        seen, todo = {i}, [(i, 0)]
        for v, k in todo:
            for j, hit in enumerate(a[v]):
                if hit and j == i:
                    best = min(best, k+1)
                if hit and j not in seen:
                    todo.append((j, k+1))
                    seen.add(j)
    return best


def companion(coeff):
    """Multiplication by X in the ascending power basis."""
    d = len(coeff)-1
    assert coeff[-1] == 1
    return [[int(i == j+1) if j < d-1 else -coeff[i] for j in range(d)]
            for i in range(d)]


def powers(t, n):
    ps = [eye(len(t))]
    for _ in range(n):
        ps.append(mm(ps[-1], t))
    return ps


def classical(n, d):
    if d == 1:
        return []
    t = companion(list(range(d, 0, -1)))
    return [list(map(sum, zip(*rows))) for rows in zip(*powers(t, n-1))]


def check_intervals():
    cases = tight = 0
    for q in range(2, 9):
        for d in range(1, 6):
            for n in sorted({d+2, q*d+1, q*d+2}):
                a = interval(n, d)
                assert girth(a) == (n+d-1)//d
                red = minor(lap(a), 0)
                jac = classical(n, d)
                kappa = det(red)
                assert kappa == abs(det(jac)) and factors(red) == factors(jac)
                m = shifted(a, q)
                rev = companion([q]*d+[1])
                small = add(powers(rev, n)[n], eye(d), -1)
                ds = factors(m)
                assert ds == factors(small)
                signed = det(m)
                assert abs(signed) == abs(det(small)) == prod(ds)
                assert gcd(signed, q) == 1
                if n > q*d:
                    assert (signed-1) % q**girth(a) == 0 and kappa >= d**q
                if d == 2:
                    assert 3*kappa == 2**n - (-1)**n
                cases += 1
                if n != q*d+1:
                    continue
                tight += 1
                # Y=P^d. Multiply the two reduced polynomials in the group ring.
                k = [q-1]+[-1]*(q-1)
                poly = [u-v for u, v in zip(k+[0], [0]+k)]
                ps = powers(companion(poly), n)
                f = eye(q)
                for j in range(1, d+1):
                    f = add(f, ps[n-q*j], q)
                rect = [r+s for r, s in zip(add(ps[n], eye(q), -1), f)]
                assert factors(rect) == ds
                dual = classical(n, q-1)
                tau = abs(det(dual))
                assert abs(signed) == n*n*tau and len(ds) <= min(q, d)
                # Zero row and column sums split off one free factor. Consecutive
                # row differences on the minor are unimodular and limit fill.
                surplus = minor([[x-1 for x in row] for row in m], 0)
                sparse = add(surplus, surplus[1:]+[[0]*(n-1)], -1)
                assert factors(sparse) == factors(dual)
                odd = tau
                while odd % 2 == 0:
                    odd //= 2
                cyclic = (len(factors(dual)) <= 1 and gcd(n, odd) == 1
                          and gcd(n, q*d*(d+1)//2) == 1)
                assert (len(ds) <= 1) == cyclic
                # Quotient by the right mark AND restrict to zero total degree.
                u = [[m[i][j]-m[i][-1] for j in range(n-1)] for i in range(n-1)]
                assert prod(factors(u)) == n*tau
                assert factors([r+[1-m[i][-1]] for i, r in enumerate(u)]) == factors(dual)
    print(f"Interval Smith and tree formulas: {cases} instances, {tight} tight filtrations")


def substitute(g, hs):
    idx = [i for i, h in enumerate(hs) for _ in h]
    u = [[int(i == j) for j in range(len(g))] for i in idx]
    return add(direct(hs), mm(mm(u, g), tr(u))), u


def bordered(blocks, r):
    """Track both ones vectors through local Smith operations, then cancel units."""
    border = len(blocks)
    diag, b, c = [], [], []
    for i, a in enumerate(blocks):
        if not a:
            continue
        ds, p, t = smith(a, True)
        for d, x, y in zip(ds, map(sum, p), map(sum, tr(t))):
            diag.append(d)
            b.append([x*int(i == j) for j in range(border)])
            c.append([-y*row[i] for row in r])
    e = eye(border)
    for i, d in enumerate(diag):
        if d == 1:
            e = add(e, [[x*y for y in b[i]] for x in c[i]], -1)
    keep = [i for i, d in enumerate(diag) if d != 1]
    if not keep:
        return e
    return block(diagonal([diag[i] for i in keep]), [b[i] for i in keep],
                 tr([c[i] for i in keep]), e)


def check_substitution(g, hs, q):
    a, u = substitute(g, hs)
    sizes = list(map(len, hs))
    c = mv(g, sizes)
    base = add(diagonal(c), mm(g, diagonal(sizes)), -1)
    blocks = [add(lap(h), eye(len(h)), t) for h, t in zip(hs, c)]
    # Coefficients of z in det(B+zI) at c=0.
    rs = [det(b)//t if t else sum(det(minor(b, i)) for i in range(len(b)))
          for b, t in zip(blocks, c)]
    l = lap(a)
    for i, b in enumerate(blocks):
        total = 0
        other = prod(rs[:i]+rs[i+1:])
        for j in range(len(b)):
            r = sum(sizes[:i])+j
            k = det(minor(l, r))
            total += k
            colsum = sum((-1)**(s+j)*det(minor(b, j, s)) for s in range(len(b)))
            assert k*len(b) == det(minor(base, i))*other*colsum
            local = blocks[:i]+[minor(b, j)]+blocks[i+1:]
            assert factors(minor(l, r)) == factors(bordered(local, scale(g, -1)))
        assert total == det(minor(base, i))*prod(rs)
    ms = [shifted(h, q) for h in hs]
    m = shifted(a, q)
    assert factors(m) == factors(bordered(ms, scale(g, q)))
    xs = [list(map(sum, inverse(t))) for t in ms]
    orders = list(map(lcd, xs))
    b = [int(h*sum(x)) for h, x in zip(orders, xs)]
    mark = add(diagonal(orders), mm(g, diagonal(b)), q)
    assert det(m)*prod(orders) == det(mark)*prod(map(det, ms))
    assert lcd(map(sum, inverse(m))) == lcd(map(sum, inverse(mark)))
    quotient = factors([r+s for r, s in zip(m, u)])
    external = direct(ms)
    assert quotient == factors([r+s for r, s in zip(external, u)])
    assert abs(det(m)) == abs(det(mark))*prod(quotient)


def vp2(x, cap):
    return min(cap, (abs(x) & -abs(x)).bit_length()-1) if x else cap


def check_cycle_modules(q, t):
    m, h = q*t+1, q+1
    g = interval(m, t)
    a, _ = substitute(g, [interval(h, 1)]*m)
    assert girth(a) == h and len(a) == 1+q*(t*h+1)
    for shift in (False, True):
        aa, coeff = (-1, -q) if shift else (t, -1)
        alpha = 1+h*aa
        total = sum(sum(alpha**i for i in range(j)) for j in range(h))
        w = 1+aa*total
        assert h*w == sum(alpha**i for i in range(h))
        d = add(scale(eye(m), aa), g, coeff)
        k = add(scale(d, total), eye(m), -w)
        e = block(scale(d, h), k, scale(eye(m), 0), scale(eye(m), h*w))
        full = shifted(a, q) if shift else lap(a)
        ds = smith(e)
        assert factors(full) == tuple(x for x in ds if x != 1)
        base = abs(det(d)) if shift else det(minor(d, 0))
        order = abs(det(full)) if shift else det(minor(full, 0))
        assert order == h**(2*m-2+2*shift)*abs(w)**m*base
        assert prod(x for x in ds if x) == order
        if not shift:
            assert factors(minor(full, 0)) == tuple(x for x in ds if x > 1)
        predicted = smith(direct([scale(d, h*h), scale(eye(m), w)]))
        if h % 4 != 2:
            assert ds == predicted
        else:
            def odd(x):
                return x >> vp2(x, x.bit_length())
            assert list(map(odd, ds)) == list(map(odd, predicted))
            b = vp2(w, w.bit_length())
            dd, kk = smith(d), smith(k)
            for ell in range(1, 4+max(x.bit_length() for x in ds)):
                expected = (ell*m+sum(vp2(x, ell) for x in kk) if ell <= b+1
                            else (b+1)*m+sum(vp2(2*x, ell-1) for x in dd))
                assert sum(vp2(x, ell) for x in ds) == expected


def check_blocks():
    empty = [[0]]
    split = graph([[], []])
    asym = graph([[1, 2], [2], [3], [4], [0]])
    c = interval(4, 1)
    for g, hs in [(empty, [asym]), (graph([[1], []]), [c, asym]),
                  (graph([[1], []]), [empty, split]), (split, [asym, c]),
                  (asym, [split, c, empty, asym, empty]),
                  (interval(5, 1), [c, empty, split, asym, c])]:
        check_substitution(g, hs, 2)
    cases = [(q, t) for q in range(2, 8) for t in (1, 2) if (q*t+1)*(q+1) <= 70]
    for q, t in cases:
        check_cycle_modules(q, t)
    print(f"Substitution: 6 mixed bases (all roots), {len(cases)} cycle products, both lattices")


def abelian_class(a):
    """Map effective divisors of a fixed degree to sink-free Picard coordinates."""
    ds, p, _ = smith(tr(lap(a)), True)
    assert ds[-1] == 0 and all(ds[:-1])
    return [(r, v) for r, v in zip(p, ds) if v > 1]


def gonality(a, limit):
    """Independent rank-one test using the union of supports in every class."""
    n = len(a)
    chars = abelian_class(a)
    for k in range(1, limit+1):
        cover = {}
        for cells in combinations_with_replacement(range(n), k):
            key = tuple(sum(r[i] for i in cells) % v for r, v in chars)
            mask = cover.get(key, 0)
            for i in cells:
                mask |= 1 << i
            if mask == (1 << n)-1:
                return k
            cover[key] = mask
    raise AssertionError("No rank-one class within the claimed bound")


def burn(a, root, f):
    """Outgoing parking test. Return parent pointers or None for a stalled burn."""
    todo, parent = [root], {root: root}
    left = list(f)
    for v in todo:
        for u in range(len(a)):
            if u in parent or not a[u][v]:
                continue
            if left[u]:
                left[u] -= 1
            else:
                parent[u] = v
                todo.append(u)
    return tuple(parent[i] for i in range(len(a))) if len(parent) == len(a) else None


def trees(a, r):
    choices = [[j for j, y in enumerate(row) if y] if i != r else [r]
               for i, row in enumerate(a)]
    for p in product(*choices):
        ok = True
        for v in range(len(a)):
            for _ in a:
                if v == r:
                    break
                v = p[v]
            else:
                ok = False
                break
        if ok:
            yield p


def stabilize(a, r, chips, rev):
    n = len(a)
    d = list(map(sum, a))
    fire = [0]*n
    chips = chips[:]
    idx = list(range(n))[::(-1 if rev else 1)]
    while True:
        v = next((i for i in idx if i != r and chips[i] >= d[i]), None)
        if v is None:
            return chips, fire
        chips[v] -= d[v]
        fire[v] += 1
        chips = [x+y for x, y in zip(chips, a[v])]


def check_burning(a, r):
    n = len(a)
    l = lap(a)
    kr = det(minor(l, r))
    g = girth(a)
    assert kr >= min(map(sum, a))**(g-1)
    ts = set(trees(a, r))
    found = set()
    # Outgoing parking uses L_r. Outgoing firing uses its transpose.
    ds, p, _ = smith(minor(l, r), True)
    residues = set()
    parked = 0
    for f in product(*(range(sum(row)) if i != r else [0] for i, row in enumerate(a))):
        tree = burn(a, r, f)
        if tree is not None:
            parked += 1
            found.add(tree)
            residues.add(tuple(u % d for u, d in zip(mv(p, f[:r]+f[r+1:]), ds)))
    assert found == ts and len(ts) == kr == len(residues) == parked
    cert = [0]*n
    start = a[r].index(1)
    cap = sum(sum(a[i])-1 for i in range(n) if i != r)
    cert[start] = cap+5
    end, od = stabilize(a, r, cert, False)
    assert (end, od) == stabilize(a, r, cert, True)
    assert add([cert], [mv(tr(l), od)], -1)[0] == end
    assert end[r] >= 5 and sum(x*sum(row) for x, row in zip(od, a)) >= (g-1)*end[r]
    ks = [det(minor(l, v)) for v in range(n)]
    assert mv(tr(l), ks) == [0]*n
    assert prod(x for x in factors(l) if x) == gcd(*ks)
    delta = a[r][:r]+a[r][r+1:]
    assert lcd(mv(inverse(tr(minor(l, r))), delta)) == kr//gcd(*ks)


def check_superstables(a, r):
    """Bound every feasible script by C^{-1} f, then test the entire box."""
    c = tr(minor(lap(a), r))
    inv = inverse(c)
    ds, p, _ = smith(c, True)
    reps = set()
    for f in product(*(range(row[i]) for i, row in enumerate(c))):
        box = [range(int(t)+1) for t in mv(inv, f)]
        if any(any(z) and all(u <= v for u, v in zip(mv(c, z), f))
               for z in product(*box)):
            continue
        key = tuple(x % d for x, d in zip(mv(p, f), ds))
        assert key not in reps
        reps.add(key)
    assert len(reps) == det(c)


def check_rr(n, d):
    """Compute all ranks recursively, using no genus bound in the recurrence."""
    a = interval(n, d)
    chars = abelian_class(a)
    mod = [v for _, v in chars]
    classes = list(product(*(range(v) for v in mod)))
    steps = [tuple(r[i] % v for r, v in chars) for i in range(n)]
    canonical = tuple(sum(r)*(d-2) % v for r, v in chars)

    def subtract(x, y):
        return tuple((s-t) % v for s, t, v in zip(x, y, mod))

    kd = n*(d-2)
    tau = d*(d+1)//2
    top = n*d-tau-n+1
    bottom = tau-n+1
    prev = {x: [subtract(x, step) for step in steps] for x in classes}
    dual = {x: subtract(canonical, x) for x in classes}
    ranks = {0: {x: (0 if not any(x) else -1) for x in classes}}
    for k in range(1, top+2):
        last = ranks[k-1]
        ranks[k] = {}
        for x in classes:
            before = [last[y] for y in prev[x]]
            ranks[k][x] = 1+min(before) if max(before) >= 0 else -1
    observed = set()
    degrees = range(kd-top-1, top+2)
    for k in degrees:
        for x in classes:
            rank = ranks[k][x] if k >= 0 else -1
            other = ranks[kd-k][dual[x]] if kd >= k else -1
            observed.add(k+1-rank+other)
    assert min(observed) == bottom and max(observed) == top
    return len(classes)*len(degrees)


def check_games():
    cases = [(n, d) for d in range(1, 5) for n in range(d+1, 12)
             if d <= 3 or n <= 10] + [(11, 5), (13, 3), (16, 2)]
    for n, d in cases:
        expected = 1 if d == 1 else min(d*(d+1)//2, n-n//d)
        assert gonality(interval(n, d), expected) == expected
    # One extra chord. The choice of n makes the sink-free group trivial.
    for q in range(2, 12):
        n = 2*q+2
        n += int(n % 3 == 0)
        a = interval(n, 2)
        a[0][3] = 1
        assert girth(a) > q and gonality(a, 1) == 1
    for a in (interval(5, 2), interval(7, 2), interval(7, 3),
              graph([[1, 2], [2], [3], [4], [0]])):
        for r in range(len(a)):
            check_burning(a, r)
    for n in (6, 8, 10):
        a = interval(n, 2)
        a[0][3] = 1
        f = [0]*(n-2)+[1, 1]
        assert burn(a, 0, f) is None
        assert burn(tr(interval(n, 2)), 0, f) is not None
    for r in range(6):
        a = interval(6, 2)
        a[0][3] = 1
        check_superstables(a, r)
    ranks = sum(check_rr(n, d) for n, d in ((5, 2), (7, 2), (9, 2), (11, 2), (7, 3)))
    print(f"Firing: {len(cases)} exhaustive interval gonality tests, 10 chord examples, 24 roots")
    print(f"Divisors: 6 full script tests, {ranks} Riemann-Roch rank comparisons")


def gamma_direct(a, q, target):
    """Enumerate chip multisets in increasing degree."""
    n = len(a)
    m = shifted(a, q)
    for degree in range(n*target+1):
        for cells in combinations_with_replacement(range(n), degree):
            if min(mv(m, [cells.count(i) for i in range(n)])) >= target:
                return degree
    raise AssertionError("uniform allocation missing")


def interval_feasible(n, d, q, target, mass):
    """Least monotone prefix sums with prescribed drift."""
    s = [0]*n

    def at(i):
        t, j = divmod(i, n)
        return s[j]+t*mass

    while True:
        changed = False
        for j in range(n):
            rhs = target+(q-1)*at(j-d)+at(j-d-1)
            need = max(at(j-1), (rhs+q-1)//q)
            if need > s[j]:
                if j == 0 or need > mass:
                    return False
                s[j] = need
                changed = True
        if not changed:
            w = [at(i)-at(i-1) for i in range(n)]
            assert min(w) >= 0 and sum(w) == mass
            assert min(mv(shifted(interval(n, d), q), w)) >= target
            return True


def gamma_interval(n, d, q, target):
    lo, hi = -1, n*target
    while hi-lo > 1:
        mid = (lo+hi)//2
        if interval_feasible(n, d, q, target, mid):
            hi = mid
        else:
            lo = mid
    return hi


def check_costs(a, q):
    """Compute the entire staircase of least representatives by shortest paths."""
    from heapq import heappop, heappush

    m = shifted(a, q)
    inv = inverse(m)
    x, y = list(map(sum, inv)), list(map(sum, tr(inv)))
    assert min(x+y) > 0
    n, h, size = len(a), lcd(x), abs(det(m))
    zero = (0,)*n

    def key(v):
        return tuple(t % 1 for t in mv(inv, v))

    best = {}
    queue = [(F(0), zero)]
    while queue:
        cost, s = heappop(queue)
        k = key(s)
        if k in best:
            continue
        best[k] = cost, s
        for i in range(n):
            step = s[:i]+(s[i]+1,)+s[i+1:]
            heappush(queue, (cost+y[i], step))
    assert len(best) == size
    for _, s in best.values():
        assert sum(s) < size
        for i, z in enumerate(s):
            if z:
                t = s[:i]+(z-1,)+s[i+1:]
                assert best[key(t)][1] == t
    for target in range(1, 3*h+1):
        cost, s = best[key([-target]*n)]
        assert (cost == 0) == (target % h == 0)
        lift = mv(inv, [target+z for z in s])
        assert lcd(lift) == 1
        exact = gamma_interval(n, sum(a[0]), q, target)
        assert exact >= target*sum(x)+cost
        if min(lift) >= 0:
            assert exact == sum(lift) == target*sum(x)+cost
        if target > 2*h:
            assert exact == target*sum(x)+cost
    return size


def check_quotas():
    for q in range(2, 12):
        h = q+1
        for target in range(1, 4*h+1):
            k, r = divmod(target, h)
            want = k*h+(0 if not r else (h+1)//2 if r == 1 else h)
            assert gamma_interval(h, 1, q, target) == want
        for d in range(1, 7):
            n = q*d+1
            for target in range(1, q+1):
                expect = (n+d)//(d+1) if target == 1 else q+1
                assert gamma_interval(n, d, q, target) == expect
    for q, d in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]:
        n = q*d+1
        for target in range(1, n+1):
            assert gamma_direct(interval(n, d), q, target) == gamma_interval(n, d, q, target)
    cases = [(3, 1, 2), (4, 1, 2), (5, 2, 2), (6, 2, 2), (4, 1, 3)]
    sizes = [check_costs(interval(n, d), q) for n, d, q in cases]
    for q, stop in ((2, 6), (3, 4)):
        h = q+1
        base = interval(h, 1)
        a, _ = substitute(base, [base]*h)
        costs = [0]+[gamma_interval(h, 1, q, k) for k in range(1, stop+1)]
        for k in range(1, stop+1):
            direct_cost = gamma_direct(a, q, k)
            best = min(sum(z) for z in product(range(costs[k]+1), repeat=h)
                       if all(v >= costs[max(0, k-q*w)] for v, w in zip(z, mv(base, z))))
            assert direct_cost == best
    print(f"Integer game: exact prefix relaxation, direct covers, {sum(sizes)} least representatives")


def check_marks(a, q):
    """Check the common quotient and signed inverse identity independently of signs."""
    n = len(a)
    m = shifted(a, q)
    b = [[x-1 for x in row] for row in m]
    inv = inverse(m)
    x, y = list(map(sum, inv)), list(map(sum, tr(inv)))
    sigma, hr, hl = sum(x), lcd(x), lcd(y)
    dm, db = abs(det(m)), abs(det(b))
    size, rem = divmod(dm*sigma.denominator, hr*hl)
    assert not rem and db == dm*abs(1-sigma)
    assert factors([r+[1] for r in m]) == factors([r+[1] for r in b])
    if not db:
        ds = factors(b)
        assert ds[-1] == 0 and prod(ds[:-1]) == size
        return
    tinv = inverse(b)
    assert lcd(map(sum, tinv)) == hr*abs(1-sigma)
    assert lcd(map(sum, tr(tinv))) == hl*abs(1-sigma)
    signed = int(dm*(1-sigma))
    table = scale(tinv, signed)
    assert list(map(sum, table)) == [dm*t for t in x]
    assert list(map(sum, tr(table))) == [dm*t for t in y]
    power, series = eye(n), scale(eye(n), 0)
    for ell in range(1, q+1):
        series = add(series, power)
        power = scale(mm(power, a), -q)
        for i, row in enumerate(table):
            for j, value in enumerate(row):
                assert value.denominator == 1
                err = value-signed*series[i][j]-dm*x[i]*y[j]
                assert err.numerator % q**ell == 0 and gcd(err.denominator, q) == 1
                if a[j][i]:
                    assert series[i][j] == 0


def pair(q, second):
    h = q+1
    u, a, b, t, z = range(h, h+5)
    out = [[(i+1) % h] for i in range(h)]
    out[0].append(u)
    out += [[1, 2, a, b], [1, t, z] if second else [1, 2, t],
            [1, 2, 3 % h] if second else [1, 3 % h, z], [1, 2], [1, 2]]
    return graph(out)


def check_barrier(q):
    h = q+1
    data = []
    for second in (False, True):
        a = pair(q, second)
        assert girth(a) == h
        check_marks(a, q)
        m, l = shifted(a, q), lap(a)
        inv = inverse(m)
        x, y = list(map(sum, inv)), list(map(sum, tr(inv)))
        ks = [det(minor(l, i)) for i in range(len(a))]
        assert ks == [144, 216, 276]+[288]*(q-2)+[36, 12, 12, 6, 6]
        assert factors(l) == (6, 0) and factors(minor(l, h)) == (6, 6)
        core = [1]*h+[0]*5
        assert mv(tr(m), core) == [h]*h+[q, 0, 0, 0, 0]
        assert (min(mv(m, core)) >= h) == (not second)
        # Eliminate the two middle vertices, tracking both marks.
        keep = list(range(h+1))+[h+3, h+4]
        elim = [h+1, h+2]
        def get(rows, cols):
            return [[m[i][j] for j in cols] for i in rows]
        assert get(elim, elim) == eye(2)
        left, right = get(keep, elim), get(elim, keep)
        schur = add(get(keep, keep), mm(left, right), -1)
        data.append((list(map(sum, a)), list(map(sum, tr(a))), ks, factors(m),
                     lcd(x), lcd(y), sum(x), schur, mv(left, [1, 1]), mv(tr(right), [1, 1])))
    assert data[0] == data[1]


def check_period(q):
    # Test firing potentials on an asymmetric, sparse graph with long returns.
    h = q+1
    a = graph([[1, h]]+[[i+1] for i in range(1, h-1)]+[[0]]
              +[[i+1] for i in range(h, 2*h-2)]+[[0]])
    assert girth(a) == h
    l = lap(a)
    k = [det(minor(l, v)) for v in range(len(a))]
    assert k == [1]*len(a)
    for v in range(len(a)):
        od = list(map(sum, inverse(minor(l, v))))
        load = sum(z*x for z, x in zip(a[v][:v]+a[v][v+1:], od))
        assert (1+load)*k[v] == sum(k)
        assert load >= q*sum(a[v])
    assert max(mv(tr(shifted(a, q)), k)) == sum(k)
    x = list(map(sum, inverse(shifted(a, q))))
    assert min(x) > 0 and lcd(x) == abs(1-2*(-q)**h) >= 1+q+q**h
    check_marks(a, q)
    # Two separated singleton layers among doubletons. For h=3 take one.
    single = {0, 2} if h >= 4 else {0}
    sizes = [1 if i in single else 2 for i in range(h)]
    a, _ = substitute(interval(h, 1), [scale(eye(t), 0) for t in sizes])
    script = [F(1, sizes[i]*sizes[(i+1) % h]) for i in range(h) for _ in range(sizes[i])]
    assert not any(mv(tr(lap(a)), script))
    m = tr(shifted(a, q))
    assert max(mv(m, script)) > sum(script)
    corrected = [F(1, 2*sizes[i]) for i in range(h) for _ in range(sizes[i])]
    assert sum(corrected) == F(h, 2) and max(mv(m, corrected)) == F(h, 2)
    if len(single) == 2:
        assert max(map(sum, m)) > len(a)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_intervals()
    check_blocks()
    check_games()
    check_quotas()
    for q in range(2, 10):
        check_period(q)
        check_barrier(q)
        check_marks(interval(2*q+1, 2), q)
    print("Period potentials, overload correction and paired obstruction: 8 cutoffs")
    if sys.platform.startswith("linux"):
        from resource import RUSAGE_SELF, getrusage
        peak = getrusage(RUSAGE_SELF).ru_maxrss
        assert peak*1024 < 600_000_000
        print(f"Peak process RSS: {peak} KiB")
    print("PASS: all finite checks exact")


if __name__ == "__main__":
    main()
