"""Exact rational checks for directed Coffee Drop. Run with Python -B -W error."""
from fractions import Fraction as F
from math import lcm

import numpy as np
from sympy import Matrix

HI = [4106, 4116, 32808, 51536, 9440, 1345, 18304, 28421, 514, 43015,
      769, 34, 32860, 2085, 44802, 2096]
NSC = [10278, 25692, 56, 50416, 160, 49472, 35456, 5377, 20994, 4117,
       16928, 1300, 8199, 19580, 33344, 6784]
END = [18442, 16660, 8744, 5200, 8352, 321, 4738, 9221, 55944, 13329,
       34850, 16468, 42128, 1057, 4124, 2069]
P8 = [14, 20, 24, 80, 32, 193, 130, 7]


def graph(rows, n):
    return np.array([[(row >> j) & 1 for j in range(n)] for row in rows[:n]], dtype=object)


def substitution(blocks):
    v = [(i, j) for i, (n, _) in enumerate(blocks) for j in range(n)]
    return np.array([[int((k - i) % 4 == 1 or (
        k == i and (b - a) % blocks[i][0] in blocks[i][1]))
        for k, b in v] for i, a in v], dtype=object)


def suite():
    yield 'PrimeSat8v', graph(P8, 8), F(1, 10), True
    yield 'PrimeSat10v_NSC', graph(NSC, 10), F(1, 4), True
    yield 'PrimeSat10v_Hi', graph(HI, 10), F(1, 20), True
    yield 'Cov12', graph([2058, 276, 552, 1104, 2208, 321, 642, 1029, 2696, 1041, 34, 1092], 12), F(1, 20), True
    for name, rows, first in [('Hi', HI, 11), ('NSC', NSC, 11), ('End', END, 9)]:
        for n in range(first, 17):
            t = F(1) if name == 'End' else F(3, 10) if name == 'NSC' and n == 11 else F(1, 20)
            yield name + str(n), graph(rows, n), t, True
    single = (1, ())
    a = substitution([(8, (1, 3)), single, single, single])
    b = substitution([single, (4, (1,)), (5, (1,)), (7, (1, 2))])
    marker = substitution([single, (4, (1,)), single, (8, (1, 3))])
    for t in (F(1, 2), F(1, 4)):
        yield f'Sat14@{t}', marker, t, False
    for t in (F(1, 2), F(1)):
        yield f'Astra11@{t}', a, t, False
        yield f'C17@{t}', b, t, False


def equalizer(a, t):
    c = np.eye(len(a), dtype=object) + (2+t)*a + (1-t)*a.T
    inv = Matrix(c.tolist()).inv()
    v = Matrix.ones(len(a), 1)
    right, left = inv*v, inv.T*v
    value = F(1) / F(sum(right))
    x, p = [np.array([F(q)*value for q in y], dtype=object) for y in (right, left)]
    assert min(x) > 0 and min(p) > 0 and sum(x) == sum(p) == 1
    assert all(c @ x == value) and all(c.T @ p == value)
    return value, p @ (a-a.T) @ x, x, p


def stars(a):
    return [set(map(int, np.flatnonzero(row))) for row in a]


def mass(x, s):
    return sum((x[i] for i in s), F(0))


def hall(a, x, y):
    """Row Hall deficits with x on first heads and y on gap endpoints."""
    out = stars(a)
    gaps = stars(1-np.eye(len(a), dtype=object)-a-a.T)
    result = []
    for i, row in enumerate(out):
        cuts = [(F(0), set())]
        for j in sorted(row):
            cuts += [(v+x[j], shadow | (gaps[i] & out[j])) for v, shadow in cuts]
        result.append(max(v-mass(y, shadow) for v, shadow in cuts))
    return np.array(result, dtype=object)


def price(a, x, y, w, *, surcharge=True):
    """First-head law x, gap law y, reverse routing law w. Return a function of z."""
    n = len(a)
    g = 1-np.eye(n, dtype=object)-a-a.T
    out, inc, gaps = stars(a), stars(a.T), stars(g)
    b = hall(a.T, y, x)
    h = np.zeros(n, dtype=object)
    h[:] = F(0)
    coeff = {}
    mult = a @ np.diag(x) @ a
    rev = a @ np.diag(w) @ a
    for i in range(n):
        load = {s: F(0) for s in out[i]}
        for k in gaps[i]:
            if mult[i, k]:
                for s in out[i] & inc[k]:
                    load[s] += y[k]*x[s]/mult[i, k]
        e = {s: max(0, x[s]-load[s]) for s in out[i]}
        h[i] = sum(e.values(), F(0))
        for k in gaps[i]:
            extra = sum((x[s]/mult[i, k])*e[s]/load[s] for s in out[i] & inc[k])
            coeff[i, k] = 1 + (extra if surcharge else 0)
    assert all(h >= hall(a, x, y))
    def bound(z, all_cuts=True):
        rebate = F(0)
        for s in range(n):
            if b[s] == 0:
                continue
            fees = [(sum((z[k]*coeff[k, i]/rev[i, k] for k in gaps[i] & out[s]), F(0)), i)
                    for i in inc[s]]
            if all_cuts:
                old = F(0)
                cuts = [(F(0), set())]
                total = F(0)
                for cost, i in sorted(fees, reverse=True):
                    if not cost:
                        break
                    more = [(v+y[i], shadow | (gaps[s] & inc[i])) for v, shadow in cuts]
                    cuts += more
                    new = max(old, max(v-mass(x, shadow) for v, shadow in more))
                    total += (new-old)*cost
                    old = new
                rebate += w[s]*total
                continue
            need = b[s]
            for cost, i in sorted(fees):
                take = min(need, y[i])
                rebate += w[s]*take*cost
                need -= take
                if need == 0:
                    break
            assert need == 0
        ans = z @ h - rebate
        assert ans >= z @ (a @ x-g @ y)
        return ans
    return bound


def prime(a):
    """Close every pair under outside distinguishers."""
    n = len(a)
    u = a-a.T
    for i in range(n):
        for j in range(i):
            seen, todo = {i, j}, [j]
            while todo and len(seen) < n:
                b = todo.pop()
                for k in range(n):
                    if k not in seen and u[k, i] != u[k, b]:
                        seen.add(k)
                        todo.append(k)
            if len(seen) < n:
                return False
    return True


def column_cuts(a, x, y):
    inc = stars(a.T)
    gaps = stars(1-np.eye(len(a), dtype=object)-a-a.T)
    for s, row in enumerate(inc):
        cuts = [((), F(0), set())]
        for i in sorted(row):
            cuts += [(r+(i,), v+y[i], shadow | (gaps[s] & inc[i]))
                     for r, v, shadow in cuts]
        for r, v, shadow in cuts:
            rhs = v-mass(x, shadow)
            if rhs > 0:
                yield s, r, rhs


def certified_bound(a, x, y, z):
    """Maximize the all-subset pruning score. Certify an upper bound over Q.

    A numerical LP only proposes nonnegative row prices. For any such prices h,
    c.t <= h.b + sum positive_part(c - M^T h) on 0<=t<=1, Mt<=b.
    """
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    out = stars(a)
    gaps = stars(1-np.eye(len(a), dtype=object)-a-a.T)
    edges = [(i, j) for i, row in enumerate(out) for j in sorted(row)]
    pairs = [(i, j) for i, row in enumerate(gaps) for j in sorted(row)]
    c = []
    def variables(keys, cost):
        start = len(c)
        c.extend(cost(i, j) for i, j in keys)
        return {ij: start+k for k, ij in enumerate(keys)}
    P = variables(edges, lambda i, j: z[i]*x[j])
    Q = variables(edges, lambda i, j: F(0))
    U = variables(pairs, lambda i, k: -z[i]*y[k])
    V = variables(pairs, lambda k, i: -z[i]*y[k])
    rows = []
    for i, j in edges:
        for k in sorted(gaps[i] & out[j]):
            rows.append(({P[i, j]: 1, U[i, k]: -1}, 0))
            rows.append(({Q[i, j]: 1, V[i, k]: -1}, 0))
    for i, k in pairs:
        rows.append(({U[i, k]: 1, V[k, i]: 1}, 1))
    for s, r, need in column_cuts(a, x, y):
        rows.append(({Q[i, s]: -y[i] for i in r}, -need))
    rr, cc, vals = zip(*[(k, j, float(v)) for k, (row, _) in enumerate(rows)
                         for j, v in row.items()])
    mat = csc_matrix((vals, (rr, cc)), shape=(len(rows), len(c)))
    result = linprog(-np.array(c, dtype=float), A_ub=mat,
                     b_ub=[float(b) for _, b in rows], bounds=(0, 1), method='highs')
    assert result.success
    reduced = c.copy()
    obj = F(0)
    for (row, b), dual in zip(rows, result.ineqlin.marginals, strict=True):
        h = max(F(0), F(-float(dual)))
        obj += h*b
        for j, v in row.items():
            reduced[j] -= h*v
    return obj + sum(max(0, r) for r in reduced)


def score(a, x, y, z, P, Q, all_cuts):
    """A feasible point gives an exact lower bound on the maximum."""
    n = len(a)
    assert all(0 <= v <= a[i, j] for vmat in (P, Q) for (i, j), v in np.ndenumerate(vmat))
    assert all(Q.T @ y >= hall(a.T, y, x))
    if all_cuts:
        assert all(sum(y[i]*Q[i, s] for i in r) >= b for s, r, b in column_cuts(a, x, y))
    inc = stars(a.T)
    gap = stars(1-np.eye(n, dtype=object)-a-a.T)
    ans = z @ P @ x
    for i in range(n):
        for k in gap[i]:
            cost = max((P[i, j] for j in inc[k]), default=0) + max((Q[k, j] for j in inc[i]), default=0)
            assert cost <= 1
            ans -= z[i]*y[k]*cost
    return ans


def sharp_example(a, x, p):
    """Blocks 0 | 1..4 | 5 | 6..13. Give both sides of all three optima."""
    assert list(x*642) == [167]+[39]*4+[159]+[20]*8
    assert list(p*642) == [159]+[39]*4+[167]+[20]*8
    P = np.zeros_like(a)
    P[6:, 0] = 1
    Q = np.zeros_like(a)
    Q[6:, 0] = F(1, 160)
    Q[5, 6:] = F(3, 159)
    Q[1:5, 1:5] = a[1:5, 1:5]*F(7, 39)
    upper = price(a, x, x, p)
    assert score(a, x, x, x, P, Q, False) == upper(x, False) == F(11, 642**2)
    assert Q[0, 1] == 0 and (1, (0,), F(7, 642)) in list(column_cuts(a, x, x))
    Q[1:5, 1:5] = 0
    Q[0, 1:5] = F(7, 167)
    assert score(a, x, x, x, P, Q, True) == upper(x) == F(-10, 642**2)
    P[5, 6:] = 1
    Q[0, 1:5] = 0
    Q[5, 6:] = F(11, 167)
    assert score(a, x, p, p, P, Q, True) == price(a, x, p, p)(p) == F(22, 642**2)
    # Swap singleton blocks and reverse the cyclic orders in blocks 1 and 3.
    rev = [5, 1, 4, 3, 2, 0, 6, 13, 12, 11, 10, 9, 8, 7]
    assert (a[np.ix_(rev, rev)] == a.T).all() and all(x[rev] == p)
    assert (p-x) @ (p-x) == F(128, 642**2)
    assert p @ (a-a.T) @ x == F(64, 642**2)


def check_geometry(a, t, val, slope, x, p):
    """Also works for a nonnegative fractional orientation with TF support."""
    n = len(a)
    eye = np.eye(n, dtype=object)
    g = 1-eye-a-a.T
    u, h, kappa = a-a.T, eye+3*g, 1+2*t
    m, d = (x+p)/2, p-x
    assert all(kappa*(u @ m) == -(h @ d)/2)
    assert all(h @ m + kappa*(u @ d)/2 == 3-2*val)
    assert d @ h @ d == -2*kappa*slope < 0
    assert x @ h @ x == p @ h @ p == 3-2*val
    assert min((a-g) @ m) <= 0 and min((a.T-g) @ m) <= 0
    bonus = ((1-t)*slope+d @ d/2)/3
    assert p @ a @ x-(p @ g @ p + x @ g @ x)/2 == val-1+bonus
    assert ((a @ a)*a.T == 0).all()
    for b, law in [(a, x), (a.T, p)]:
        c = (b+F(1, 2)*eye) * law
        assert 8*np.trace(c @ c @ c) == sum(law**3)

    # Mixed two-step mass splits into the gap and transitive contributions.
    M = a @ np.diag(m) @ a
    L = p @ (M*g) @ x
    T = p @ (M*a) @ x
    assert L+T == p @ M @ x
    c = m+(1-t)*(u @ d)/2
    f = d/2-(1-t)*(h @ d)/(2*kappa)
    mu = m @ c
    assert mu == m @ m-(1-t)*slope/2
    assert 9*(L+T) == m @ ((val-c)**2-f**2)
    assert 9*(L+T)+m @ (f**2-(c-mu)**2) == (val-mu)**2

    # Directed square transport and gradient covariance.
    r = d/(2*m)
    delta = r[:, None]-r[None, :]
    W = M*M.T
    B = a*(M @ np.diag(m) @ a).T
    assert m @ W @ m == m @ B @ m
    assert m @ (B*delta) @ m == 0
    assert 2*m @ (a*delta) @ m == slope
    assert (W*(a+a.T) == 0).all()
    out = stars(a)
    sq = F(0)
    for i in range(n):
        for j in out[i]:
            for k in out[j]:
                for l in out[k]:
                    if a[l, i]:
                        prod = a[i, j]*a[j, k]*a[k, l]*a[l, i]
                        sq += prod*m[i]*m[j]*m[k]*m[l]*(r[i]-r[j]+r[k]-r[l])**2
    assert 2*m @ (B*delta**2) @ m - m @ (W*delta**2) @ m == sq/2
    flow = a*((1+t)*np.outer(p, x)+t*np.outer(x, p))
    net = flow-flow.T-2*g*np.outer(m, m)*delta
    assert all(net.sum(axis=1) == (val-1)*d)
    return (m @ (W*delta**2) @ m)*(m @ g @ m)/((m @ W @ m)*(m @ (g*delta**2) @ m))


def threshold_barrier(a, t, x, p):
    """Every ratio prefix has a Hall violation for the one-square payment rule."""
    order = sorted(range(8), key=lambda i: p[i]/x[i], reverse=True)
    assert order == [0, 2, 3, 5, 4, 6, 7, 1]
    assert len(set(p/x)) == 8
    subsets = [[1, 2], [1, 24], [1, 24, 34], [1, 24, 34, 56, 57],
               [1, 56, 57], [1, 57], [1, 71]]
    out = stars(a)
    def flux(i, j):
        return (1+t)*p[i]*x[j]+t*p[j]*x[i]
    losses = []
    for h, subset in enumerate(subsets, start=1):
        S = set(order[:h])
        incoming, gaps = set(), set()
        demand = F(0)
        for code in subset:
            i, j = divmod(code, 10)
            assert i in S and j not in S and j in out[i]
            demand += flux(i, j)
            for k in out[j]:
                for l in out[k]:
                    if i not in out[l]:
                        continue
                    for b, c in [(j, k), (k, l), (l, i)]:
                        if b not in S and c in S:
                            incoming.add((b, c))
                    for b, c in [(i, k), (l, j)]:
                        if b in S and c not in S:
                            gaps.add((b, c))
        capacity = sum(flux(i, j) for i, j in incoming)
        capacity += sum(p[i]*x[j]-x[i]*p[j] for i, j in gaps)
        losses.append(demand-capacity)
    assert min(losses) == F(10379765990364, 104361740213745125)
    assert losses == losses[::-1]
    print('BARRIER  seven threshold Hall deficits:', *(str(q) for q in losses[:4]), '(then reflected)')


def continuous_checks():
    """Polynomial identities are certified by interpolation at distinct rationals."""
    a = graph(END, 9)
    for j in range(5):
        # Equalization has degree <=3 and the slope numerator degree <=4.
        t = F(j, 4)
        u = t*(t+1)
        den = 160*u+91
        b, c, e = 20*u-5*t+9, 20*u+5*t+14, 20*u+10
        x = np.array([e, b, e, c, e, b, e, c, F(5)], dtype=object)/den
        p = x[[0, 3, 2, 1, 4, 7, 6, 5, 8]]
        val, slope = (140*u+79)/den, 100*(2*t+1)/den**2
        assert sum(x) == sum(p) == 1
        assert all(x+(2+t)*(a @ x)+(1-t)*(a.T @ x) == val)
        assert all(p+(2+t)*(a.T @ p)+(1-t)*(a @ p) == val)
        assert p @ (a-a.T) @ x == slope
        check_geometry(a, t, val, slope, x, p)
    print('BARRIER  prime End9 rises throughout [0,1] by polynomial identity')

    # One diluted arc on a saturated support. Gap saturation fails for soft G.
    b = np.array([[int(1 <= (j-i) % 7 <= 2) for j in range(7)] for i in range(7)], dtype=object)
    assert prime(b) and (b @ b >= 1-np.eye(7, dtype=object)-b-b.T).all()
    t = F(1, 2)
    for j in range(1, 7):
        # Cleared identities for the equalizers, slope and correction have degree <=5.
        eps = F(j, 30)
        a = b.copy()
        a[0, 2] = 1-eps
        den = 26803-29512*eps-3260*eps**2
        x = np.array([3829-u*eps-v*eps**2 for u, v in
                      [(4310, 0), (5266, 680), (-442, 0), (9271, 770), (686, 1200),
                       (7102, -400), (3319, 1010)]], dtype=object)/den
        p = x[[2, 1, 0, 6, 5, 4, 3]]
        val = (26803-31153*eps-3110*eps**2)/den
        slope = 128*eps**2*(79436+171037*eps-9550*eps**2)/den**2
        assert (val, slope) == equalizer(a, t)[:2]
        assert sum(x) == sum(p) == 1
        assert all(x+(2+t)*(a @ x)+(1-t)*(a.T @ x) == val)
        assert all(p+(2+t)*(a.T @ p)+(1-t)*(a @ p) == val)
        assert p @ (a-a.T) @ x == slope
        check_geometry(a, t, val, slope, x, p)
        loss = p @ (b-a) @ x + p @ (b-a) @ p + x @ (b-a) @ x
        assert val-1+loss == 6*eps**2*(4368889-448636*eps-81500*eps**2)/den**2 > 0
        assert (a @ a)[2, 0] == 0 and 1-a[0, 2] > 0
        bonus = ((1-t)*slope+(p-x) @ (p-x)/2)/3
        upper = (certified_bound(b, x, p, p)+certified_bound(b.T, p, x, x))/2
        assert val-1 <= upper-bonus-loss < 0
        assert (price(b, x, p, p)(p)+price(b.T, p, x, x)(x))/2 > bonus+loss
    print('BARRIER  diluted C7, support-only extension fails for 0 < epsilon <= 1/5')


def whole_line_barrier(a, t, x, p):
    """Check the matching lower certificate, including all breakpoints and endpoints."""
    assert list(x*1658) == [433]+[100]*4+[409]+[52]*8
    assert list(p*1658) == [409]+[100]*4+[433]+[52]*8
    blocks = [[0], list(range(1, 5)), [5], list(range(6, 14))]
    g = 1-np.eye(len(a), dtype=object)-a-a.T
    for r in [0, 1, 409, 416, 433, 442, 500, 842]:
        y = x+(p-x)*F(433-r, 24)
        P, Q = np.zeros_like(a), np.zeros_like(a)
        for l in range(4):
            i, j, k, h = [blocks[(l+d) % 4] for d in range(4)]
            supply, cap = mass(x, j), mass(y, k)
            if supply > cap:
                P[np.ix_(i, j)] = 1
            if cap > supply:
                Q[np.ix_(k, h)] = 1-supply/cap
        for b in [0, 409, 433, 842]:
            z = x+(p-x)*F(433-b, 24)
            correction = z @ (t*((a-a.T) @ x)+g @ (y-x))
            ans = score(a, x, y, z, P, Q, True)+correction
            assert ans == F(78, 1658**2)
            if min(y) > 0 and b == 409:
                assert price(a, x, y, p)(z)+correction == ans
    print('BARRIER  Sat14 affine weights at t=1/4 give +78/1658^2')


def main():
    nprime = ntests = npositive = 0
    for name, a, t, is_prime in suite():
        n = len(a)
        g = 1-np.eye(n, dtype=object)-a-a.T
        assert np.trace(a) == 0 and (g >= 0).all() and np.trace(a @ a @ a) == 0
        reach = a.copy()
        for _ in range(n):
            reach = ((reach + reach @ a) > 0).astype(object)
        assert reach.all() and prime(a) == is_prime
        sat = (a @ a >= g).all() and (a.T @ a.T >= g).all()
        assert sat == (not name.startswith('C17'))
        val, slope, x, p = equalizer(a, t)
        assert val < 1 and slope > 0
        ratio = check_geometry(a, t, val, slope, x, p)
        d = p-x
        bonus = ((1-t)*slope+d @ d/2)/3
        assert bonus > 0
        cheap = (price(a, x, p, p)(p)+price(a.T, p, x, x)(x))/2-bonus
        dual = (certified_bound(a, x, p, p)+certified_bound(a.T, p, x, x))/2-bonus
        assert val-1 <= min(cheap, dual)
        if name == 'PrimeSat8v':
            assert F(924, 1000) < ratio < F(925, 1000)
            assert F(825, 100000) < cheap < F(827, 100000)
            threshold_barrier(a, t, x, p)
        if name == 'Cov12':
            assert F(1314, 1000) < ratio < F(1315, 1000)
        if name in ('PrimeSat8v', 'Cov12'):
            assert (a*(a @ a @ a).T >= a).all()
        if name == 'PrimeSat10v_NSC':
            assert a[3, 4] == 1 and (a @ a @ a)[4, 3] == 0
        if name == 'Sat14@1/2':
            sharp_example(a, x, p)
            assert cheap == F(-10, 642**2)
            print('PROVED   Sat14 scalar +11, all cuts -10, mixed +22, bonus 32 (units 1/642^2)')
        if name == 'Sat14@1/4':
            whole_line_barrier(a, t, x, p)
            assert cheap == F(78, 1658**2) <= dual
        else:
            assert dual < 0
        if is_prime:
            nprime += 1
            npositive += int(cheap > 0)
        ntests += 1
        print(f'{name:17} t={str(t):>4}  value={float(val):.7f}  slope={float(slope):+.7f}'
              f'  ratio={float(ratio):.5f}  normalized={float(cheap):+.8f}  upper={float(dual):+.8f}')
    assert nprime == 24 and ntests == 30
    print(f'PROVED   {nprime} prime cases certified, {npositive} positive normalized bounds')
    continuous_checks()
    print('PASS     exact checks complete. OPEN unrestricted CH(3).')


if __name__ == '__main__':
    main()
