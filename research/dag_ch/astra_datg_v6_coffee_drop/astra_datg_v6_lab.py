#!/usr/bin/env python3
"""DATG v6. Exact arithmetic and finite verification for the companion report.
No input files. SciPy proposes bases only. Every accepted LP value has
matching rational feasible primal and dual certificates.
"""
from fractions import Fraction as Q


def verify_bounds():
    """Outward rational bounds in Sections 1 and 2. All decimals are exact."""
    L, U = Q('.342701892999'), Q('.342701894')
    target = Q('.342701893')
    b, B = 1-U, 1-L
    D = Q('3.4e-9')
    poly = lambda x: 2 - 8*x + 7*x**2 - 2*x**3
    assert L < target < U and poly(U) < 0 < poly(Q('.34270189386')) < poly(target) < poly(L) < D
    assert 14*U < 8 and b+b*b > 1
    q, qhi = b*b/(1+b), B*B/(1+B)
    m, mhi = b*q, B*qhi
    assert Q('.2606') < q < qhi < Q('.2607')
    assert Q('.1713') < m < mhi < Q('.1714')
    assert B**2 < Q('.433')
    h, r = Q('.00004'), Q('.00008')
    Msum = 2*U*h + D*U**2/r
    Mavg = D*(2*U+U**2)
    assert Msum < Q('.0000325') and Mavg < Q('.805')*D
    # Integrate e <= 2(M_S+M_T)/(alpha*s) + (d_S+r_i)/s.
    # The coefficient of h is exactly 2*2 + 1 + 2 = 7.
    ecoef = 2*U + 2*(2+U) + U
    assert ecoef < Q('5.8')
    ebar = 7*h + Q('5.8')*D/r
    assert ebar <= Q('.0005265')
    assert B*ebar + D + Msum < Q('.00038')
    assert L-B*(1-2*L) > U**2 + Q('.079')*U*B + ebar + Msum
    F = r + D/h
    assert F == Q('.000165')
    qerr = F/(1+b)
    assert qerr < Q('.0001')
    deficit = Q('.00038') + Q('.0001') + 3*D + (mhi*Q('.0001')+Mavg)/q
    assert deficit < Q('.00055')
    assert m - Q('.00055')/Q('.079') > Q('.164')
    cost = (1+1/b)*Q('.00055') + F + 5000*D
    assert cost < Q('.00157')
    tau = Q('.010')
    bad = Q('.00157')/tau
    dmax = tau/5000
    miss, loss = Q('.002'), Q('.0007')
    assert 2*U*dmax + D*U**2 < miss*loss
    assert m-tau/(1+1/B)-loss > Q('.166') > bad
    smin = q - (tau/(1+1/B)+dmax)/b
    assert smin > Q('.2545')
    assert 3*m+2*q-3*tau-3*loss-miss > 1
    small, cap = Q('.2545'), Q('.433')
    assert 2*small-3*miss > cap
    assert 2*small-2*miss-cap > Q('.07')
    M = miss*loss
    assert miss + M/(Q('.07')-miss) < Q('.0021')
    assert miss + M/(small-miss) < Q('.0021')
    assert 2*M/(2*small-miss-cap) < Q('.0001')
    assert 2*(L+b*small) - miss - 2*Q('.0021') - Q('.0001') > 1
    # Minimal-CE improvement. Polynomial identity by interpolation.
    cubic = lambda t: 50*t**3+114*t**2+81*t-2
    for t in map(Q, (0, 1, 2, 3)):
        beta = Q(2, 3)+t/(2+t)
        test = 2*(1+beta+beta**2)*t-(1-beta)**2*(1-t/2)
        assert 9*(2+t)**2*test == 2*cubic(t)
    assert cubic(Q('.023880348')) < 0 < cubic(Q('.023880349'))
    print("All rational bounds checked. D(lower endpoint) =", poly(L))
    print("Upper bound on total cost =", cost)


# Two-sided directed coffee-drop LP. Numerical simplex suggests a face,
# then rational sparse elimination recovers and checks both certificates.
from fractions import Fraction as CQ
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def cd_cycle(n, steps):
    return np.array([[(j-i) % n in steps for j in range(n)] for i in range(n)], dtype=int)


def cd_expand(A, blocks):
    ids = np.repeat(np.arange(len(A)), [len(B) for B in blocks])
    D = A[np.ix_(ids, ids)]
    k = 0
    for B in blocks:
        D[k:k+len(B), k:k+len(B)] = B
        k += len(B)
    return D


def cd_twist(n, pairs):
    """The triple u,v,r twists a join u -> v on two blocks of size r."""
    sizes = [1] * n
    for u, v, r in pairs:
        sizes[u] = sizes[v] = r
    L = np.cumsum([0] + sizes)
    A = cd_expand(cd_cycle(n, range(1, 1+(n-1)//3)),
                  [np.zeros((r, r), dtype=int) for r in sizes])
    for u, v, r in pairs:
        for k in range(r):
            A[L[u]+k, L[v]+k], A[L[v]+k, L[u]+k] = 0, 1
    return A


def cd_graphs():
    yield 'C7_sep3', cd_twist(7, [(0, 1, 3), (3, 4, 3)]), None
    for r in range(3, 11):
        yield f'C7_r{r}', cd_twist(7, [(2, 3, r)]), None
    yield 'C10_5pair', cd_twist(10, [(2*i, 2*i+1, r)
                                     for i, r in enumerate([2, 4, 4, 2, 2])]), None
    e = np.zeros((1, 1), dtype=int)
    C8 = cd_cycle(8, [1, 3])
    yield 'C7_2xC8', cd_expand(cd_cycle(7, [1, 2]), [e, e, C8, C8, e, e, e]), None
    yield 'C4_short', cd_cycle(4, [1]), [CQ(1), CQ(4, 5), CQ(4, 5), CQ(1)]


def cd_equalizers(A, diag=None, t=CQ(1)):
    n = len(A)
    B = np.diag([CQ(d) for d in diag] if diag is not None else [CQ(1)]*n)
    B = B + (2+t)*A + (1-t)*A.T

    def solve(M):
        rows = [list(row)+[CQ(1)] for row in M]
        for k in range(n):
            r = next(i for i in range(k, n) if rows[i][k])
            rows[k], rows[r] = rows[r], rows[k]
            rows[k] = [a/rows[k][k] for a in rows[k]]
            for i in range(n):
                if i != k and rows[i][k]:
                    rows[i] = [a-rows[i][k]*b for a, b in zip(rows[i], rows[k])]
        return np.array([row[-1] for row in rows], dtype=object)

    x, p = solve(B), solve(B.T)
    assert min(x) > 0 and min(p) > 0 and sum(x) == sum(p)
    v = 1/sum(x)
    x, p = x*v, p*v
    assert all(B@x == v) and all(B.T@p == v)
    return x, p, v-1, (x-p)@(x-p)/6


def cd_linear(keys, rows):
    """Recover the unique solution of an overdetermined sparse system over Q."""
    basis = {}
    for lhs, rhs in sorted(rows, key=lambda row: len(row[0])):
        while lhs:
            j = min(lhs)
            scale = lhs.pop(j)
            if j not in basis:
                basis[j] = ({k: v/scale for k, v in lhs.items()}, rhs/scale)
                break
            row, b = basis[j]
            rhs -= scale*b
            for k, v in row.items():
                w = lhs.get(k, 0)-scale*v
                if w:
                    lhs[k] = w
                else:
                    lhs.pop(k, None)
        else:
            assert not rhs
        if len(basis) == len(keys):
            break
    assert len(basis) == len(keys), (len(basis), len(keys))
    sol = {}
    for j, (row, b) in sorted(basis.items(), reverse=True):
        sol[j] = b - sum((v*sol[k] for k, v in row.items()), CQ(0))
    return sol


def cd_lp(rows, c, free=None):
    """Maximize c*w subject to rows and unit boxes, except one optional free variable."""
    trip = [(i, j, float(v)) for i, (row, _) in enumerate(rows) for j, v in row.items()]
    ii, jj, vv = zip(*trip)
    mat = csc_matrix((vv, (ii, jj)), shape=(len(rows), len(c)))
    bounds = [(0, 1)]*len(c)
    if free is not None:
        bounds[free] = (None, None)
    ans = linprog(-np.array(c, dtype=float), A_ub=mat, b_ub=[float(b) for _, b in rows],
                  bounds=bounds, method='highs-ds',
                  options={'primal_feasibility_tolerance': 1e-9, 'dual_feasibility_tolerance': 1e-9})
    assert ans.success
    # The tolerance selects candidate equations only. All acceptance tests are exact.
    tol = 1e-8
    fixed = {j: CQ(round(float(v))) for j, v in enumerate(ans.x)
             if j != free and (v < tol or v > 1-tol)}
    keys = set(range(len(c))) - fixed.keys()
    primal = []
    for (row, b), slack in zip(rows, ans.ineqlin.residual):
        if slack < tol:
            rest = {j: CQ(v) for j, v in row.items() if j in keys and v}
            if rest:
                primal.append((rest, b - sum((v*fixed[j] for j, v in row.items() if j in fixed), CQ(0))))
    w = fixed | cd_linear(keys, primal)
    assert all(j == free or 0 <= v <= 1 for j, v in w.items())
    assert all(sum(v*w[j] for j, v in row.items()) <= b for row, b in rows)
    lo = sum(v*w[j] for j, v in enumerate(c))
    support = {i for i, v in enumerate(ans.ineqlin.marginals) if v < -1e-12}
    tight = {j: {} for j, r in enumerate(ans.lower.marginals+ans.upper.marginals)
             if abs(r) < 1e-11}
    for i in sorted(support):
        for j, v in rows[i][0].items():
            if j in tight and v:
                tight[j][i] = CQ(v)
    h = cd_linear(support, [(row, CQ(c[j])) for j, row in tight.items() if row])
    assert all(v >= 0 for v in h.values())
    rc = list(c)
    hi = CQ(0)
    for i, price in h.items():
        row, b = rows[i]
        hi += price*b
        for j, v in row.items():
            rc[j] -= price*v
    assert free is None or rc[free] == 0
    hi += sum(max(0, v) for v in rc)
    assert lo == hi and isinstance(lo, CQ)
    return lo, h


def cd_solve(A, x, y, z=None, shift=None, conflict=True):
    """Fixed z computes R + z.shift. With z omitted, minimize this over all z."""
    n = len(A)
    x, y = [CQ(v) for v in x], [CQ(v) for v in y]
    shift = [CQ(0)]*n if shift is None else [CQ(v) for v in shift]
    assert min(x+y) >= 0
    E = [(i, j) for i in range(n) for j in range(n) if A[i, j]]
    G = [(i, k) for i in range(n) for k in range(n) if i != k and not A[i, k] and not A[k, i]]
    c = []

    def make(indices):
        cols = {}
        for key in indices:
            cols[key] = len(c)
            c.append(CQ(0))
        return cols

    P, Qc, U, V = make(E), make(E), make(G), make(G)
    paths = [(i, j, k) for i, k in G for j in range(n) if A[i, j] and A[j, k]]
    flow = make(paths)
    pay = [{} for _ in range(n)]
    for i, j in E:
        pay[i][P[i, j]] = x[j]
    for i, k in G:
        pay[i][U[i, k]] = pay[i][V[k, i]] = -y[k]
    rows = []
    free = None
    if z is None:
        free = len(c)
        c.append(CQ(1))
        for row, b in zip(pay, shift):
            lhs = {j: -v for j, v in row.items()}
            lhs[free] = CQ(1)
            rows.append((lhs, b))
    else:
        z = [CQ(v) for v in z]
        for row, zi in zip(pay, z):
            for j, v in row.items():
                c[j] += zi*v
    demands = {(i, s): {Qc[i, s]: -y[i]} for i, s in E}
    caps = {(i, k): {} for i, k in G}
    for i, j, k in paths:
        rows.append(({P[i, j]: 1, U[i, k]: -1}, 0))
        rows.append(({Qc[i, j]: 1, V[i, k]: -1}, 0))
        demands[j, k][flow[i, j, k]] = -1
        caps[i, k][flow[i, j, k]] = 1
    if conflict:
        rows.extend(({U[i, k]: 1, V[k, i]: 1}, 1) for i, k in G)
    # Nonnegative flow i -> j -> k transports the discarded y_j(1-Q_jk)
    # to i with capacity x_i in column k. These enforce all subset cuts.
    rows.extend((row, -y[j]) for (j, k), row in demands.items())
    rows.extend((row, x[i]) for (i, k), row in caps.items() if row)
    val, h = cd_lp(rows, c, free)
    if z is None:
        z = [h.get(i, CQ(0)) for i in range(n)]
        assert sum(z) == 1
    else:
        val += sum(zi*b for zi, b in zip(z, shift))
    return val, np.array(z, dtype=object)


def cd_core(A, x, p):
    """Small examples only. Intersect all maximizing subsets for each row and column."""
    n = len(A)
    G = 1-np.eye(n, dtype=int)-A-A.T
    C = A.copy()
    while True:
        prev = C.copy()
        for D, H, head, cost in [(A, C, x, p), (A.T, C.T, p, x)]:
            for i in range(n):
                subsets = [(set(), set(), CQ(0))]
                for j in np.flatnonzero(H[i]):
                    N = set(np.flatnonzero(G[i] & D[j]))
                    subsets += [(S | {j}, T | N, v+head[j]) for S, T, v in subsets]
                loss = [(v-sum(cost[k] for k in T), S) for S, T, v in subsets]
                m = max(v for v, _ in loss)
                core = set.intersection(*(S for v, S in loss if v == m))
                H[i, :] = [int(j in core) for j in range(n)]
        if np.array_equal(C, prev):
            return C


def cd_graph_check(A):
    n = len(A)
    G = 1-A-A.T-np.eye(n, dtype=int)
    assert G.min() >= 0 and not np.trace(A@A@A)
    assert np.all(A@A >= G) and np.all(A@A@A >= A.T)
    for H in [G, A, A.T]:
        seen = {0}
        for _ in range(n):
            seen |= set(np.flatnonzero(H[list(seen)].sum(axis=0)))
        assert len(seen) == n
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            assert np.any(A[:, i] > A[:, j])
            if i > j:
                continue
            # Every module containing i,j must contain all distinguishers.
            S, todo = {i, j}, [j]
            while todo and len(S) < n:
                h = todo.pop()
                diff = (A[i] != A[h]) | (A[:, i] != A[:, h])
                extra = set(np.flatnonzero(diff)) - S
                S.update(extra)
                todo.extend(extra)
            assert len(S) == n


def cd_corners():
    A = cd_expand(cd_cycle(7, (1, 2)), [np.zeros((2, 2), dtype=int)] +
                  [np.zeros((1, 1), dtype=int)]*6)
    G = 1-A-A.T-np.eye(8, dtype=int)
    x, p, delta, _ = cd_equalizers(A)
    assert delta == CQ(-43, 4256)
    # A direct inverse certificate, in units of 1/4256.
    Pi = np.array([
        [0, 43, 43, 43, 43, 43, 43, 43],
        [43, 0, 43, 43, 43, 43, 43, 43],
        [43, 43, 87, 79, 100, 61, 115, 70],
        [43, 43, 103, 96, 109, 91, 106, 115],
        [43, 43, 58, 67, 81, 55, 91, 61],
        [43, 43, 112, 76, 106, 81, 109, 100],
        [43, 43, 73, 91, 76, 67, 96, 79],
        [43, 43, 94, 73, 112, 58, 103, 87]], dtype=object)*CQ(1, 4256)
    assert np.array_equal((np.eye(8, dtype=int)+3*A-1)@Pi, delta*np.eye(8, dtype=int))
    assert all(Pi.sum(axis=0) == p) and all(Pi.sum(axis=1) == x)
    assert Pi.min() == 0 and np.count_nonzero(Pi == 0) == 2
    vals = []
    for k in range(8):
        mu, nu = Pi[:, k]/p[k], Pi[k]/x[k]
        shift = (A-A.T)@mu
        phi = cd_solve(A, mu, mu, shift=shift)[0]
        mix = cd_solve(A, mu, nu, shift=shift+G@(nu-mu))[0]
        assert phi == mix == (0 if k < 2 else delta/p[k])
        vals.append(str(phi))
    print('Full coupling on C7 with a doubled vertex, pure and mixed', *vals)


def cd_rising():
    for pairs, t, expected in [
        ([(0, 1, 8), (2, 3, 8)], CQ(1),
         (CQ(-174130, 2685443), CQ(1368030381, 2685443**2),
          CQ(5309977683, 2685443**2), CQ(6362716775, 2685443**2))),
        ([(2, 3, 12)], CQ(1, 3),
         (CQ(-376307, 10495454), CQ(7157691225, 110154554666116),
          CQ(86164881300, 27538638666529), CQ(99992389064, 27538638666529)))]:
        A = cd_twist(7, pairs)
        cd_graph_check(A)
        x, p, delta, b = cd_equalizers(A, t=t)
        s = p@(A-A.T)@x
        b += (1-t)*s/3
        rf = cd_solve(A, x, p, p)[0]
        rr = cd_solve(A.T, p, x, x)[0]
        assert (delta, s, b, rf) == expected and rf == rr > b and s > 0
        phi = cd_solve(A, x, x, shift=t*(A-A.T)@x)[0]
        assert phi == delta and cd_solve(A, x, p, p, conflict=False)[0] == rf
        if t == 1:
            assert list(x*2685443) == ([39742]*8+[45919]*8+[62803]*8+[34954]*8+
                                      [571492, 191158, 455449])
            z = np.eye(len(A), dtype=int)[32]
            assert cd_solve(A, x, x, z, (A-A.T)@x)[0] == phi
        print('L04 prime rising', len(A), t, 'delta, s, B, R, R-B, Phi', delta, s, b, rf, rf-b, phi)


def cd_suite():
    print('Graph | delta | slope | B | R | Phi | raw xp | raw px | corrected xp')
    for name, A, diag in cd_graphs():
        x, p, delta, b = cd_equalizers(A, diag)
        G = 1-np.eye(len(A), dtype=int)-A-A.T
        shift = (A-A.T)@x
        s = p@shift
        rf = cd_solve(A, x, p, p)[0]
        rr = cd_solve(A.T, p, x, x)[0]
        pure, z = cd_solve(A, x, x, shift=shift)
        xp = cd_solve(A, x, p, shift=shift)[0]
        px = cd_solve(A, p, x, shift=shift)[0]
        corr = cd_solve(A, x, p, shift=shift+G@(p-x))[0]
        corr_px = cd_solve(A, p, x, shift=shift+A@(x-p))[0]
        assert rf == rr and pure == corr == corr_px == delta and xp < 0 and px < 0
        assert (rf > b) == (name == 'C4_short')
        assert (s > 0) == (name in ('C4_short', 'C7_2xC8'))
        assert np.count_nonzero(z) == 1
        if name in ('C7_sep3', 'C7_r3'):
            cd_graph_check(A)
            C = cd_core(A, x, p)
            if name == 'C7_r3':
                assert not C.any() and rf == CQ(6561, 208855922)
                assert cd_solve(A, x, x, np.eye(len(A), dtype=int)[0], shift)[0] == delta
            else:
                assert list(zip(*np.nonzero(C))) == [(13, 14)]
                k = (p[13]-sum(x[(G[14] & A[:, 13]) == 1]))*(x[14]-sum(p[(G[13] & A[14]) == 1]))
                assert k == CQ(69139225, 15268803489) and rf == CQ(-123353852, 15268803489)
                assert cd_solve(A, x, x, np.eye(len(A), dtype=int)[7], shift)[0] == delta
        print(name, delta, s, b, rf, pure, xp, px, corr)
    cd_rising()
    cd_corners()

# Exact distinction between the block and vertex corner tests.
def check_v6_corners():
    import sympy as sp

    def coupling(B):
        n = B.rows
        H = (B - sp.ones(n)).inv()
        d = 1 / sum(H)
        P = d * H
        u, v = P * sp.ones(n, 1), P.T * sp.ones(n, 1)
        assert sum(P) == 1 and B * u == B.T * v == (1+d)*sp.ones(n, 1)
        assert B*P == sp.ones(n, 1)*v.T + d*sp.eye(n)
        return d, P, u, v

    # One block of order 11 and nine of order 8.
    outer = cd_cycle(10, [1, 2, 3])
    blocks = [cd_cycle(11, [1, 2, 4])] + [cd_cycle(8, [1, 3])]*9
    sizes = list(map(len, blocks))
    adj = cd_expand(outer, blocks)
    n = len(adj)
    gap = 1 - np.eye(n, dtype=int) - adj - adj.T
    a2 = adj @ adj
    assert n == 83 and np.min(gap) == 0 and not np.any(np.diag(adj))
    assert not np.any(a2 * adj.T) and np.all(a2 >= gap)
    assert np.all(a2 @ adj >= adj.T)
    reached = np.arange(n) == 0
    for _ in range(n):
        reached |= (gap @ reached > 0)
    assert reached.all()
    labels = np.repeat(np.arange(10), sizes)
    for i in range(10):
        j = (i+1) % 10
        # Entire i -> j rectangle has exactly these outer gap targets.
        in_targets = np.any(adj[:, labels == i], axis=1) & np.any(gap[:, labels == j], axis=1)
        out_targets = np.any(adj[labels == j], axis=0) & np.any(gap[labels == i], axis=0)
        assert np.array_equal(in_targets, labels == (i-3) % 10)
        assert np.array_equal(out_targets, labels == (j+3) % 10)
    diag = [sp.Rational(r-1, r) for r in sizes]
    for B, r in zip(blocks, sizes):
        assert np.all(1 + 3*B.sum(0) == r-1) and np.all(1 + 3*B.sum(1) == r-1)
    d, P, x0, p0 = coupling(sp.diag(*diag) + 3*sp.Matrix(outer))
    assert min(P) > 0 and x0 != p0 and d == -sp.Rational(647019763289, 53216719423891)
    assert 1+n*d < 0  # Full coupling cannot be nonnegative, by the trace identity.
    ratios = []
    for i in range(10):
        a = P.row(i).T / x0[i]
        for k in range(10):
            b = P.col(k) / p0[k]
            diff = [a[t] - b[(t-3) % 10] for t in range(10)]
            low = sum(max(0, diff[t]) * max(0, -diff[(t+4) % 10]) for t in range(10))
            norm = sum((a[t] - b[t])**2 / (6*sizes[t]) for t in range(10))
            assert low > norm > 0
            ratios.append((low / norm, i, k))
    q, i, k = min(ratios)
    assert sp.Rational(1107251, 10**6) < q < sp.Rational(1107252, 10**6)
    print(f"Block corners: all 100 k/B_vtx >= {q}, minimum lower bound at {(i, k)}.")
    print(f"Full vertex sign obstruction: 1+83*delta = {1+83*d}.")

    # Strict vertex-level sign audit on the benchmark digraphs.
    for name, A, diag0 in cd_graphs():
        if diag0 is None:
            d, P, _, _ = coupling(sp.eye(len(A)) + 3*sp.Matrix(A))
            assert d < 0 and min(P) < 0
            print(f"{name} vertex min Pi = {min(P)}")

    # Replace vertex 0 of C7 by two independent twins, labelled 0,1.
    twins = cd_expand(cd_cycle(7, [1, 2]), [np.zeros((2, 2), dtype=int)] +
                      [np.zeros((1, 1), dtype=int)]*6)
    d, P, x0, p0 = coupling(sp.eye(8) + 3*sp.Matrix(twins))
    assert d == -sp.Rational(43, 4256)
    assert {(i, j) for i in range(8) for j in range(8) if P[i, j] <= 0} == {(0, 0), (1, 1)}
    assert min(P) == 0 and x0 != p0
    A = sp.Matrix(twins)
    G = sp.ones(8) - sp.eye(8) - A - A.T
    zeros, counts, mx = set(), [], (0, -1, -1)
    for i in range(8):
        for j in range(8):
            a, b = P.row(i).T/x0[i], P.col(j)/p0[j]
            norm = sum(z**2 for z in a-b)/6
            signed = norm + d*(P[i,i]/x0[i]**2 + P[j,j]/p0[j]**2 + P[i,j]/(x0[i]*p0[j]))/3
            assert signed == (a.T*A*b - (a.T*G*a + b.T*G*b)/2)[0]
            aa, bb = [a[0]+a[1]] + list(a)[2:], [b[0]+b[1]] + list(b)[2:]
            kernel = v6_interval_kernel(aa, bb, bb, aa)
            assert signed <= 0 <= kernel
            if (i,j) == (0,1):
                assert norm == sp.Rational(1,147) and signed == 0
            if kernel == 0:
                zeros.add((i, j))
            if norm:
                mx = max(mx, (kernel/norm, i, j))
            counts.append((kernel < norm, kernel == norm, kernel > norm, kernel == signed))
    assert zeros == {(0,0), (0,1), (1,0), (1,1), (3,6), (6,3)}
    assert tuple(sum(map(bool, row)) for row in zip(*counts)) == (38, 2, 24, 4)
    assert mx == (sp.Rational(3024,1261), 4, 5)
    print('Full nonnegative twin coupling, 64 pairs: 38 < B, 2 = B, 24 > B, 0 < signed RHS.')
    v6_interval_rank_checks()

    # Genuine undiluted quotient test. Period four leaves 160 orbits.
    from math import lcm
    N = 40
    sizes = [89, 86, 86, 86] * 10
    outer = cd_cycle(N, range(1, 14))
    for m in set(sizes):
        r = m // 3
        adj = cd_cycle(m, list(range(1, r)) + [r+1])
        gap = 1 - np.eye(m, dtype=int) - adj - adj.T
        assert np.all(adj.sum(0) == r) and np.all(adj.sum(1) == r)
        assert np.min(gap) == 0 and np.all(adj @ adj >= gap)
        assert not np.any((adj @ adj) * adj.T)
    diag = [sp.Rational(m-1, m) for m in sizes]
    d, P, x0, p0 = coupling(sp.diag(*diag) + 3*sp.Matrix(outer))
    assert min(P) > 0 and x0 != p0 and d < 0 and 1+sum(sizes)*d < 0
    u = P.col(1)/p0[1]
    assert 3*u[14]-2*u[1]-u[0] < -sp.Rational(1,100)
    # Scale the rays to integers once. Both k and B are homogeneous of degree two.
    mul = lcm(*(int(t.q) for t in P))
    W = [[int(t*mul) for t in row] for row in P.tolist()]
    assert all(W[i][j] == W[(i+4)%N][(j+4)%N] for i in range(N) for j in range(N))
    ratios, first = [], []
    for i in range(4):
        row = W[i]
        for j in range(N):
            col = [u[j] for u in W]
            p, x = sum(col), sum(row)
            aa = [z*p for z in row]
            bb = [z*x for z in col]
            norm6 = sum((a-b)**2 for a, b in zip(aa, bb))
            k = v6_interval_kernel(aa, bb, bb, aa)
            assert 6*k > norm6 > 0
            ratios.append((sp.Rational(6*k, norm6), i, j))
            diff = [aa[t]-bb[(t-13) % N] for t in range(N)]
            k1 = sum(max(0, diff[t])*max(0, -diff[(t+14) % N]) for t in range(N))
            first.append((sp.Rational(6*k1,norm6), i, j))
    q, i, j = min(ratios)
    assert {(a,b) for k,a,b in ratios if k == q} == {(2,25),(3,26)}
    assert d == -sp.Rational(13099091,45443837950)
    assert sp.Rational(1005453,10**6) < q < sp.Rational(1005454,10**6)
    print(f'Undiluted 40-block test: delta={d}, min ratio at {(i,j)} = {q}.')
    print(f'Full vertex sign obstruction: 1+{sum(sizes)}*delta = {1+sum(sizes)*d}.')
    assert sp.Rational(587013,10**6) < max(first)[0] < sp.Rational(587014,10**6)
    print('All 1600 isolated s=1 contributions fall below 0.587014 times B.')


def v6_interval_kernel(a, b, c, d):
    """Generic k1 on the (3r+1)-cycle with steps 1,...,r, for four weights."""
    n = len(a)
    assert n % 3 == 1 and len(b) == len(c) == len(d) == n
    r = n // 3
    left = [a[i] - c[(i-r) % n] for i in range(n)]
    right = [b[j] - d[(j+r) % n] for j in range(n)]
    k = 0
    for i in range(n):
        for s in range(1, r+1):
            j = (i+s) % n
            l = min(sum(left[(i+h) % n] for h in range(t)) for t in range(1, s+1))
            q = min(sum(right[(j-h) % n] for h in range(t)) for t in range(1, s+1))
            k += max(l, 0) * max(q, 0)
    return k


def v6_interval_rank_checks():
    """Small direct checks of the interval formula with unrelated dimensions."""
    from random import Random

    def rank(M, prime):
        t = 0
        for j in range(M.shape[1]):
            hits = np.flatnonzero(M[t:, j])
            if not len(hits):
                continue
            u = t + hits[0]
            M[[t, u]] = M[[u, t]]
            M[t] = M[t] * pow(int(M[t, j]), -1, prime) % prime
            rows = np.flatnonzero(M[t+1:, j]) + (t+1)
            M[rows] = (M[rows] - M[rows, j, None] * M[t]) % prime
            t += 1
        return t

    src = Random(3751)
    for r in (1, 2, 3, 4):
        n = 3*r+1
        A = cd_cycle(n, range(1, r+1))
        G = 1 - np.eye(n, dtype=int) - A - A.T
        a = [src.randint(1, 3) for _ in range(n)]
        b = [src.randint(1, 3) for _ in range(n)]
        c = [src.randint(0, 2) for _ in range(n)]
        d = [src.randint(0, 2) for _ in range(n)]
        la, lb, lc, ld = [np.repeat(np.arange(n), w) for w in (a, b, c, d)]
        dom = np.argwhere(A[np.ix_(la, lb)])
        gi = np.argwhere(G[np.ix_(lc, lb)])
        gj = np.argwhere(G[np.ix_(la, ld)])
        expect = v6_interval_kernel(a, b, c, d)
        for prime in (1000000007, 1000000009):
            rng = np.random.default_rng(2394 + r)
            U = A[np.ix_(lc, la)] * rng.integers(1, prime, (len(lc), len(la)))
            V = A[np.ix_(lb, ld)] * rng.integers(1, prime, (len(lb), len(ld)))
            L = U[gi[:, 0, None], dom[:, 0]] * (gi[:, 1, None] == dom[:, 1])
            R = V[dom[:, 1], gj[:, 1, None]] * (gj[:, 0, None] == dom[:, 0])
            assert len(dom) - rank(np.vstack((L, R)), prime) == expect
    print('Interval kernel formula checked on four sizes over both prime fields.')


def verify_extremal_rows():
    """Four-vector kernels at optimal pure z, by exact row and column Hall cuts."""
    from itertools import combinations
    for name, A, diag in cd_graphs():
        if name not in ('C7_sep3', 'C7_r3'):
            continue
        x, _, delta, _ = cd_equalizers(A, diag)
        i = 7 if name == 'C7_sep3' else 0
        G = 1-np.eye(len(A), dtype=int)-A-A.T
        z = np.eye(len(A), dtype=int)[i]
        skew = ((A-A.T)@x)[i]

        def hall(H, u, v):
            N = np.flatnonzero(H[i])
            return max(sum((u[j] for j in S), Q(0)) -
                       sum((v[j] for j in np.flatnonzero(G[i])
                            if any(H[k, j] for k in S)), Q(0))
                       for size in range(len(N)+1) for S in combinations(N, size))

        for beta in (Q(1), Q(2, 3)):
            k1 = hall(A, beta*x, x)
            k2 = beta*hall(A.T, x, beta*x)
            chi = beta*((A+A.T)@x)[i] - (1+beta**2)*(G@x)[i]
            h1 = k1+k2-chi
            assert h1 >= 0
            print(name, 'row', i, 'beta, k1, k2, chi, h1:', beta, k1, k2, chi, h1)
            if beta == 1:
                assert cd_solve(A, x, x, z, conflict=False)[0]+skew == delta
                if i == 0:
                    assert (k1, k2, h1, skew) == (Q(170,10219), 0, Q(171,929), Q(394,10219))
                else:
                    assert (k1, k2, h1, skew) == (Q(1148,41189), Q(15493,123567), 0, Q(-12049,123567))
            else:
                assert k1 == 0
        for w in (x, Q(2, 3)*x):
            val = cd_solve(A, x, w, z)[0]
            assert val == cd_solve(A, x, w, z, conflict=False)[0]
            print(name, 'row', i, 'gap-law mass', sum(w), 'R', val)




def verify_rising_flow():
    """A sparse rational lower witness independent of the LP basis."""
    A = cd_twist(7, [(0, 1, 8), (2, 3, 8)])
    n = len(A)
    G = 1 - np.eye(n, dtype=int) - A - A.T
    D = 2685443
    x, p, _, b0 = cd_equalizers(A)
    lab = np.repeat(np.arange(7), [8]*4 + [1]*3)
    a, b, c, d, e, f, g = [sum(x[lab == j])*D for j in range(7)]
    assert [sum(p[lab == j])*D for j in range(7)] == [d,c,b,a,g,f,e]
    L = c+d-g-f
    assert L == 135449
    retained = {(1,2): L/c}
    score = Q()
    for i in range(n):
        for j in np.flatnonzero(A[i]):
            if lab[i] == 1 and lab[j] in (2, 3):
                score += p[i]*x[j]
        for k in np.flatnonzero(G[i]):
            forward = int(any(lab[i] == 1 and lab[j] in (2,3)
                              for j in np.flatnonzero(A[i]*A[:,k])))
            reverse = max((retained.get((lab[k],lab[s]), Q())
                           for s in np.flatnonzero(A[k]*A[:,i])), default=Q())
            assert forward+reverse <= 1
            score -= p[i]*p[k]*(forward+reverse)
    assert score == (c-g)*L/D**2 > b0
    # ijk denotes the three successive labels on a path h -> v -> s.
    amounts = {'010': c/8, '350': f, '460': e, '101': 7*d/8, '461': e,
               '502': f, '602': d-f, '612': g-d+f, '232': a/8, '613': g,
               '013': c-g, '323': 7*d/8, '023': 7*(b-d)/8, '024': a,
               '124': b-a, '134': a, '135': a, '245': g, '246': g, '356': f}
    for s in range(n):
        sent, used = [Q()]*n, [Q()]*n
        for triple, w in amounts.items():
            i, j, k = map(int, triple)
            if k != lab[s]:
                continue
            paths = [(h,v) for h in np.flatnonzero(G[:,s]*(lab==i))
                     for v in np.flatnonzero(A[h]*A[:,s]*(lab==j))]
            assert paths and w >= 0
            for h,v in paths:
                sent[v] += w/(D*len(paths))
                used[h] += w/(D*len(paths))
        assert all(used[h] <= x[h] for h in range(n))
        assert all(sent[v] >= p[v]*(1-retained.get((lab[v],lab[s]), Q()))
                   for v in np.flatnonzero(A[:,s]))
    perm = [8*(3-j)+k for j in range(4) for k in range(8)]+[34,33,32]
    assert np.array_equal(A[np.ix_(perm,perm)], A.T) and all(x[perm] == p)
    print('Independent explicit 35-vertex flow certificate passed.')

    # Force one neighbor j by adding the x_i bonus to its source capacity.
    # An integral flow saturating all demands certifies all Hall cuts containing j.
    from scipy.sparse.csgraph import maximum_flow
    mass = np.array(x*D, dtype=np.int64)
    assert all(mass == x*D)
    for i,j in np.argwhere(A):
        caps = np.zeros((n+2,n+2), dtype=np.int64)
        caps[n,:n] = 2*mass*A[i]
        caps[n,j] += mass[i]
        caps[:n,n+1] = 3*mass*G[i]
        caps[:n,:n] = 4*D*np.outer(A[i],G[i])*A
        f = maximum_flow(csc_matrix(caps).tocsr(), n, n+1).flow.toarray()
        assert np.all(f == -f.T) and np.all(f <= caps)
        assert np.all(f[:n].sum(axis=1) == 0) and np.all(f[n] == caps[n])
    print("35-vertex witness satisfies all primal and, by reflection, dual expansion cuts.")


if __name__ == '__main__':
    verify_bounds()
    cd_suite()
    verify_rising_flow()
    verify_extremal_rows()
    check_v6_corners()
    print('All checks passed.')
