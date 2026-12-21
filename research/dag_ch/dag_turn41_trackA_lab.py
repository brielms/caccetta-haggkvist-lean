"""Turn 41, Track A. Offline replay. Run with python -B in research/dag_ch.

Only the read-only Turn 39 verification primitives and offline libraries are used.
Floating proposals have no authority over the assertions in this lab.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import numpy as np
import sympy as sp
import dag_turn39_trackA_lab as t39


# Fractional comparison. A continuous box has its max-min upper envelope
# at the all-unit rates. Match primal and dual values with Python integers.
def fc_value(B):
    one = np.ones(len(B), dtype=np.int64)
    sol = t39.lp(one, -B, -one)
    x = t39.approx(sol.x, 10**6)
    y = t39.approx(-sol.ineqlin.marginals, 10**6)
    assert min(x) >= 0 and min(y) >= 0 and min(sum(x), sum(y)) > 0
    lo, hi = min(B @ x), max(B.T @ y)
    assert lo * sum(y) == hi * sum(x) and 0 < lo <= sum(x)
    return Q(lo, sum(x)), y


def fc_stress():
    rng = np.random.default_rng(411932)
    counts, next_best = [0] * 5, Q(0)
    for n in range(7, 17):
        cycle, seen = t39.interval(n), set()
        for u in range(8):
            champion, best = cycle, (-1,)
            for _ in range(8):
                keep = rng.integers(100, size=(n, n)) >= 25
                G = t39.saturate((champion * keep) | cycle, 3, rng)
                key = t39.codes(G)
                if key in seen:
                    continue
                seen.add(key)
                assert t39.free(G, 3) and t39.saturated(G, 3) and (G >= cycle).all()
                value, _ = fc_value(np.eye(n, dtype=np.int64) + 3*G)
                prime = t39.prime(G)
                counts[0] += 1
                counts[1] += value == 1
                counts[2] += prime
                counts[3] += prime and value == 1
                if value < 1:
                    next_best = max(next_best, value)
                score = (value, prime, min(G.sum(1)), min(G.sum(0)), G.sum())
                if score > best:
                    champion, best = G, score
            if u == 0:
                for A in (champion, champion.T):
                    I = np.eye(n, dtype=np.int64)
                    B = I + 3*A
                    for i in range(n):
                        D = np.flatnonzero(A[i])
                        _, y = fc_value(B[np.ix_(D, D)])
                        theta = np.zeros(n, dtype=object)
                        theta[D] = y
                        # Row of 3 B^T + 4 I + (2 I + 3 Theta) B <= 9 J.
                        lhs = (3*B[:, i] + 4*I[i] + 2*B[i])*sum(y) + 3*B.T@theta
                        assert max(lhs) <= 9*sum(y)
                        counts[4] += 1
        assert seen
    assert counts == [495, 297, 217, 102, 230] and next_best == Q(1089, 1094)
    print("Fractional boxes, tight, prime, prime tight, local rows:", counts,
          "largest subunit value", next_best)


def fc_check():
    # New inequalities on the old algebraic control, not a search over triangles.
    I = sp.eye(6)
    B = I.copy()
    for i, j, rate in [(0, 1, 2999), (1, 2, 2999), (2, 3, 2999), (3, 0, 2999),
                       (4, 0, 3000), (3, 4, 3000), (5, 2, 3000), (1, 5, 3000),
                       (4, 1, 1067), (0, 5, 1067), (2, 4, 1056), (5, 3, 1056),
                       (4, 5, 600)]:
        B[i, j] = sp.Rational(rate, 1000)
    K = B - sp.ones(6)
    H = K.inv()
    one = sp.ones(6, 1)
    p = H*one/(1 + sum(H))
    lam = H.T*one/(1 + sum(H))
    x, z = H.T*(I[:, 4] - 2*I[:, 5]), H*(I[:, 5] - 2*I[:, 4])
    x, z = x/sum(x), z/sum(z)
    assert min(x) > 0 and min(z) > 0
    assert [j for j in range(6) if j != 2 and B[2, j]] == [3, 4]
    assert max(B[4, 3], B[4, 4]) == 1
    for v, excess in [(z, sp.Rational(981131223995744, 53009985771177875)),
                      (p/sum(p), sp.Rational(440466755359071752, 18308975543157548875))]:
        c = K*v
        assert 3*(B.T*v)[2] + 4*v[2] + 2*c[2] + 3*min(c[3], c[4]) - 4 == excess > 0
    eta = I[:, 2]/10000
    r, ell = p, lam - 2*eta/3 - I[:, 4]/10000
    assert min(r) > 0 and min(ell) > 0
    P = (r - 2*ell).applyfunc(lambda a: max(a, 0))
    W = (ell - 2*r).applyfunc(lambda a: max(a, 0))
    gap = (2*(2*(1-sum(p)) - 4*sum(eta)/3)
           + z.dot(B.T*P + 2*(B + 4*I/3)*eta) + x.dot(B*W) - sum(P+W))
    assert gap == sp.Rational(122641402999468, 99393723320958515625) > 0
    # Telescoping coefficients for a path of arbitrary layer number s.
    q, t, u = sp.symbols('q t u')
    k = q - 1
    assert sp.expand(k*t + t + q*(1-t) - q) == 0
    assert sp.cancel(q*u + (1-u)/(1-k/q) - q) == 0
    fc_stress()


# Original parallel round. The LP solver proposes a basis for each exposed
# face, then both signs and exact optima are checked with Python integers.

def pr_model(A):
    b, x, y, d, _, _ = t39.forms(A, 3)
    s = x + 3*A@x - b
    E = x + 3*t39.gap(A)@x - y - 3*A.T@y
    return np.vstack((b-x, s, d)), E, d, b, x, y, s


def pr_margin(L, E, f):
    """Exactly minimize the displayed nonnegative face coordinate at b=1."""
    r = t39.lp(f[1:], -L[:, 1:], L[:, 0], E[:, 1:], -E[:, 0])
    assert r.success
    w = t39.vertex(L, E, np.r_[1, r.x])
    m = Q(int(f@w), int(w[0]))
    assert m >= 0
    if m == 0:
        return m
    # Recover a supporting hyperplane f - m*b >= z @ [L; E].
    H = np.vstack((L, E))
    rhs = f.astype(object)*m.denominator
    rhs[0] -= m.numerator
    a = np.r_[-r.ineqlin.marginals, r.eqlin.marginals]
    for den in (10000, 10000000):
        z = t39.approx(np.r_[1, a], den)
        if min(z[1:1+len(L)]) >= 0 and max((z[1:]@H)*m.denominator-z[0]*rhs) <= 0:
            break
    else:
        for tol in (1e-8, 1e-10, 1e-6):
            J = np.flatnonzero(abs(a) > tol)
            C = np.flatnonzero(abs(r.lower.marginals) < tol) + 1
            U = H[J][:, C]
            ix = C[t39.qr(U, pivoting=True, mode="economic")[2][:len(J)]]
            try:
                v, den = t39.unique(H[J][:, ix].T, f[ix])
            except (sp.polys.matrices.exceptions.DMError, ValueError):
                continue
            if min(v[J<len(L)], default=0) >= 0 and max((v@H[J])*m.denominator-den*rhs) <= 0:
                break
        else:
            raise AssertionError("unverified face minimum")
    return m


def pr_faces(model, w):
    L, E, d, b, x, y, s = model
    assert w[0] > 0 and d@w > 0
    assert min(w) >= 0 and min(L@w) >= 0 and not any(E@w)
    M = [Q(0) if f@w == 0 else pr_margin(L, E, f) for f in np.vstack((s, y))]
    batch = [g for g, m in zip(np.vstack((y, s)), M) if m]
    assert batch and t39.solve(L, np.vstack([E]+batch), d) is None
    n = len(s)
    double = any(M[j] and M[n+j] for j in range(n))
    if not double:
        # In the six annealing cases with no double-empty pair, only
        # the forced equation y[1] = 0 suffices by itself.
        single = [j for j, (f, m) in enumerate(zip(np.vstack((y,s)),M))
                  if m and t39.solve(L,np.vstack((E,f)),d) is None]
        assert single == [1]
    return max(M), len(batch), double, M


def pr_seed(n):
    A = t39.masks((64,65,779,273,35,7,128,828,19,283))
    # E is transitive with alternating types relative to 2.
    G = np.zeros((n, n), dtype=np.int64)
    G[:10,:10] = A
    G[10:, [0,1,4,8]] = 1
    G[[7,9], 10:] = 1
    G[2, 10::2] = 1
    G[10:, 10:] = np.tril(np.ones((n-10, n-10), dtype=np.int64), -1)
    return G


def pr_admissible(A):
    return (t39.free(A, 3) and min(A.sum(0)) > 0 and min(A.sum(1)) > 0
            and t39.reach(A, len(A)-1).all() and t39.prime(A))


def pr_hunt():
    rng = np.random.default_rng(414111)
    seen = set()
    strict = doubles = improves = 0
    best = None
    for n in range(10, 23):
        A = pr_seed(n)
        assert pr_admissible(A)
        model = pr_model(A)
        w = t39.solve(*model[:3])
        score, count, two, _ = pr_faces(model, w)
        strict += 1
        doubles += two
        best = score if best is None else min(best, score)
        seen.add(t39.codes(A))
        # Prime-only legal states and trials. Anneal with a rational downhill
        # probability, using exact worst distance to any individual zero face.
        for step in range(6):
            for ij in rng.permutation(n*n)[:90]:
                i, j = divmod(int(ij), n)
                if i == j:
                    continue
                G = A.copy()
                G[i,j] ^= 1
                if not pr_admissible(G) or t39.codes(G) in seen:
                    continue
                seen.add(t39.codes(G))
                model = pr_model(G)
                w = t39.solve(*model[:3])
                if w is None:
                    continue
                m, c, two, _ = pr_faces(model, w)
                strict += 1
                doubles += two
                best = min(best, m)
                improves += int((m,c)<(score,count))
                temp = Q(6-step, 30)
                if (m,c) <= (score,count) or Q(int(rng.integers(10**6)), 10**6) < temp/(temp+m-score+Q(1,100)):
                    A, score, count = G, m, c
                break
    assert (len(seen), strict, doubles, improves, best) == (305,91,85,43,Q(1,2))
    print("Prime anneal", len(seen), "strict", strict, "double empty", doubles,
          "improving steps", improves, "least worst face distance", best, flush=True)


def pr_check():
    # Quotient proof on the two isomorphic strict primes from Turn 39.
    seeds = ((6,92,24,368,96,449,384,773,513,23),
             (66,452,264,785,33,71,132,284,528,113))
    A = t39.masks(seeds[0])
    for mult, rows in zip((1,3), seeds):
        J = [2*(mult*i % 5)+j for i in range(5) for j in (0,1)]
        G = t39.masks(rows)
        assert np.array_equal(G[np.ix_(J,J)], A) and pr_admissible(G)
        w = np.array([207]+[51,1]*5+[0,40]*5, dtype=object)
        L,E,d,b,x,y,s = model = pr_model(G)
        assert np.array_equal(s@w, [0,256]*5) and d@w == 7
        _, count, double, M = pr_faces(model, w)
        assert [m > 0 for m in M] == [False, True]*10 and double and count == 10
    P = np.roll(np.eye(5, dtype=np.int64), 1, axis=1)
    I = np.eye(5, dtype=np.int64)
    D = I+3*P
    R = sum((-3)**i * np.linalg.matrix_power(P,i) for i in range(5))
    assert np.array_equal(D@R, 244*I)
    assert np.array_equal(A[::2,::2],P) and np.array_equal(A[::2,1::2],I)
    assert np.array_equal((np.eye(10,dtype=np.int64)+3*t39.gap(A))[1::2].sum(0), [3,7]*5)
    assert np.array_equal((np.eye(10,dtype=np.int64)+3*A.T)[1::2].sum(0), [3,4]*5)
    for i,j in combinations(range(5),2):
        assert min(R[i]+R[j]) >= -30 and max(R[i]+R[j]) <= 90
    assert Q(30,3) <= Q(270,19) and Q(1,2)-Q(270,19*244) > Q(1,3)
    # Five layers, many simultaneous price equations.
    D,R,U,X,Z,W,P,Qp,V,b = np.eye(10, dtype=np.int64)
    A2,A3,A4 = R+3*U-b, U+3*X-b, X+3*D-b
    CR,CU = P+3*(W+Z)-R-3*X, Qp+3*P-U-3*D
    CD,A54 = Z+3*V-3*U-D, 4*V+12*Qp-3*X-12*R
    assert np.array_equal(432*(Z+W+P+Qp+V),
        115*A2+87*A3+144*A4+108*(CR+CU+CD)+27*A54+317*R+346*b+108*W)
    assert Q(317,3)+346 > 432

    # Infinite family. All old/exterior comparisons in the module proof.
    base = pr_seed(12)
    assert pr_admissible(base[:10,:10])
    for j in (10,11):
        assert base[j,:10].any() and base[:10,j].any()
        for i in range(10):
            assert any(k != i and (base[i,k],base[k,i]) !=
                       (base[j,k],base[k,j]) for k in range(10))
    assert not (base[10:,:10].any(0) & base[:10,10:].any(1)).any()
    for n in (12,13,14):
        G = pr_seed(n)
        assert pr_admissible(G)
        L,E,d,b,x,y,s = pr_model(G)
        w = np.array([270060,101400,0,0,528,46527,2904,56220,71280,14365,1584,352]
                     +[0]*(n-11)+[0,49908,0,0,0,43095,105276,59652,11725,0,352]
                     +[0]*(n-11), dtype=object)
        assert d@w == 52 and min(w) >= 0 and min(L@w) >= 0 and not any(E@w)
        assert all((s@w)[11:] == 217872)
    # Every additional coefficient depends only on type and incidence to 11.
    for a,b1 in ((0,0), (1,0), (0,1)):
        G = pr_seed(14)
        G[11,12:], G[12:,11] = a,b1
        L,E,d,b,x,y,s = pr_model(G)
        for P,Z,v,r,c,f in (
            ([37620,0,0,6693,6858,11094,6204,0,0,0,0,0],
             [0,4245,2286,224,0,0,6693,5877,0,0,0,3639],24324,31308,12837,s[1]),
            ([35370,0,9060,0,16380,5640,33288,37938,0,0,0,0],
             [28107,6660,7200,0,0,10800,36198,33501,0,8400,0,8000],136701,62874,975,y[1])):
            assert max(np.array(P)@s[:12]-np.array(Z)@E[:12]+v*d-r*f+c*b) <= 0
    print("Original primes, layered identity, infinite strict primes OK", flush=True)
    pr_hunt()



# Unsigned stationarity and the stronger selected-sink test at three.
def raw_optimum(A):
    b, x, y, d, s, f = t39.forms(A, 3)
    L = np.vstack((s, f))
    a = t39.lp(-d[1:], -L[:, 1:], L[:, 0])
    assert a.success
    w = t39.vertex(L, np.empty((0, len(b)), int), np.r_[1, a.x])
    # Reconstruct the dual as a feasible nonnegative column. Large
    # denominators use an exact solve on independent tight equations.
    dual_rows = np.column_stack((-d[1:], -L[:, 1:].T))
    eq = np.array([[(y @ w).sum()] + list(w[0]*L[:, 0].astype(object))], dtype=object)
    z = t39.approx(np.r_[1, -a.ineqlin.marginals], 10**6)
    if min(dual_rows @ z) < 0 or (eq @ z)[0]:
        z = t39.vertex(dual_rows, np.asarray(eq, dtype=np.int64), np.r_[1, -a.ineqlin.marginals])
    # Exact nonnegative dual and equality of primal and dual objectives.
    assert min(z) >= 0 and z[0] > 0
    assert max(z[1:] @ L[:, 1:] + z[0]*d[1:].astype(object)) <= 0
    assert (z[1:] @ L[:, 0])*w[0] == -z[0]*(y @ w).sum()
    return Q((y @ w).sum(), w[0])


def raw_selector(A, targets):
    n = len(A)
    I = np.eye(n, dtype=np.int64)
    P = I[targets]
    F = t39.gap(A)
    assert np.all(P <= A) and np.all(P @ A <= F)
    same = P @ P.T
    G, T = F*same, A*same
    C = 3*A + P.T - 1
    H = (2*I + P) @ C - 4*T + G + 3*(F - P@A - G) + (I-P)@(I-P.T)
    assert not (H + H.T).any()
    # Even if the sufficient tests miss, certify the selected game directly.
    R = 3*A.T + P
    r = t39.lp(np.ones(n), -R, -np.ones(n))
    assert r.success
    b, x, t = np.split(np.eye(2*n+1, dtype=np.int64), [1, n+1])
    y = t39.vertex(np.vstack((R@x-b, b-R.T@t)), (x-t).sum(axis=0, keepdims=True),
                   np.r_[1, r.x, -r.ineqlin.marginals])
    z, u, v = y[0], y[1:n+1], y[n+1:]
    assert z > 0 and min(y) >= 0 and min(R@u) >= z >= max(R.T@v)
    assert sum(u) == sum(v)
    # Translate the selected dual to (11), keeping its integer scale.
    assert min(F@v - A.T@(P.T@v)) >= 0
    return Q(sum(v), z), T, P


def raw_collision(width, blocks):
    # Core a->b->c->d. Send d to a bypass vertex and the first
    # clique member. Both routes exit to the next core.
    n0 = width + 5
    n = n0*blocks
    A = np.zeros((n, n), dtype=np.int64)
    targets = list(range(n))
    for i in range(0, n, n0):
        j = (i+n0) % n
        for k in range(i, i+3):
            A[k, k+1] = 1
            targets[k] = k+1
        A[i+3, [i+4, i+n0-1]] = 1
        targets[i+3] = i+n0-1
        for k in range(i+4, i+n0):
            A[k, k+1:i+n0-1] = 1
            A[k, j] = 1
            targets[k] = j
    assert t39.free(A, 3) and t39.easy(A) and t39.reach(A, n).all()
    val, T, P = raw_selector(A, targets)
    assert val >= 1 and T.sum() == blocks*width*(width-1)//2
    assert not P[:, (T+T.T).any(0)].any()
    assert A[3, 4] and not A[3, 5] and A[4, 5] and T[4, 5]
    # All coefficient signs for the last-member charge, including the
    # exterior gap restriction. The square estimate holds by its Gram form.
    G = t39.gap(A)
    D = G - P@A - G*(P@P.T)
    C = 3*A + P.T - 1
    for i in np.flatnonzero(T.any(1)):
        k = np.flatnonzero(T[i])[-1]
        assert min(3*D[i] + C[i] - C[k] - 3*T[i]) >= 0
    assert max((T + T.T).sum(1)) <= 2
    return A


def raw_terminal():
    # A selected fiber contains a directed cycle of nonterminals.
    # Their terminal pairs overlap, and one has a nonempty preimage.
    for m in (4, 7, 11):
        n = 4 + 2*m
        A = np.zeros((n, n), dtype=np.int64)
        U, Z = np.arange(4, 4+m), np.arange(4+m, n)
        A[np.arange(4), np.arange(1, 5)] = 1
        A[U, np.roll(U, -1)] = 1
        A[U, Z] = A[U, np.roll(Z, 1)] = A[4:, 0] = 1
        assert t39.free(A, 3) and t39.easy(A) and t39.reach(A, n).all()
        val, T, P = raw_selector(A, [1, 2, 3, 4] + [0]*(2*m))
        assert val >= 1 and not P[:, Z].any() and P[:, U].any()
        K = (T + T.T)[np.ix_(U, U)]
        assert not ((K @ K)*K).any()
        assert not T[Z].any() and T[U, Z].all()
        D = t39.gap(A)*(1 - P @ P.T) - P @ A
        C = 3*A + P.T - 1
        for i, k in zip(U, Z):
            assert min(3*D[i] + C[i] - C[k] - 3*T[i] - P[:, i]) >= 0
            assert min(D[k] - P @ T[:, k]) >= 0
    a, b, d, x, u, v = sp.symbols("a b d x u v")
    assert sp.expand((a+b)**2 - 3*(a*a/4 + a*b - d)
                     - (a/2 - b)**2 - 3*d) == 0
    assert sp.expand(4*(a/2 - b)**2 - (a-3*b)**2 - b*(2*a-5*b)) == 0
    assert sp.expand(4*(u**2 - (x-3*v)*u) + (x-3*v)**2
                     - (2*u - x + 3*v)**2) == 0
    assert sp.expand((x-3*v)**2 - (x-3*b)**2
                     - 3*(b-v)*(2*x-3*(v+b))) == 0


def raw_repair(G, rng):
    while not t39.easy(G):
        for u in rng.permutation(len(G)):
            J = np.flatnonzero(G[u])
            V = G[np.ix_(J, J)]
            edges = np.argwhere(V & t39.reach(V, len(J)).T)
            if len(edges):
                i, k = edges[rng.integers(len(edges))]
                if rng.integers(2):
                    G[J[i], J[k]] = 0
                else:
                    G[u, J[i]] = 0
                break
    return G


def raw_check():
    raw_terminal()
    rng = np.random.default_rng(41003)
    R = t39.masks((7686,15884,15896,16176,16224,16321,16259,16135,
                   2561,1024,10240,4096,8704,256))
    seeds = [t39.ramp(3), t39.ramp(4), t39.ramp(6), R, R.T,
             t39.lex(t39.interval(4), [t39.interval(4)]*4),
             t39.lex(t39.interval(5), [t39.interval(4)]*5),
             raw_collision(2, 1), raw_collision(3, 2), raw_collision(2, 3),
             t39.interval(13, 4), t39.interval(19, 6)]
    seen = set()
    counts = [0]*6
    per_seed = []
    for T in seeds:
        start = len(seen)
        A, current = T.copy(), Q(100)
        for t in range(120):
            G = raw_repair(A.copy() if not t else t39.edit(A, 3, rng), rng)
            if not t39.reach(G, len(G)).all() or t39.codes(G) in seen:
                continue
            seen.add(t39.codes(G))
            assert t39.free(G, 3) and t39.easy(G)
            val = raw_optimum(G)
            selected, H, _ = raw_selector(G, np.argmax(G & (G @ G.T == 0), axis=1))
            assert val >= 1 and selected >= 1
            for k, event in enumerate((True, val == 1, selected == 1,
                                       t39.prime(G), H.any(),
                                       any(np.any(G[:,i] > G[:,j]) for i,j in np.argwhere(H)))):
                counts[k] += int(event)
            # Linear cooling with an exact rational acceptance comparison.
            if val <= current or (val-current)*int(rng.integers(1, 101)) <= Q(120-t, 4):
                A, current = G, val
        per_seed.append(len(seen)-start)
    assert counts == [537, 26, 27, 129, 535, 239]
    assert per_seed == [43, 51, 27, 47, 7, 73, 37, 27, 63, 27, 59, 76]
    print("Raw, tight, selector tight, prime, collision, incomparable:", counts,
          "per seed", per_seed, flush=True)


def radius_check():
    rng = np.random.default_rng(41014)
    trials = 0
    for q in (4, 5, 6, 7, 11, 19):
        m, h = q+1, q-2
        A, C = t39.ramp(q), t39.interval(m)
        phi = list(range(m)) + [1, 2]
        lift = np.eye(m, dtype=np.int64)[phi]
        R, D = t39.reach(A,h), t39.reach(C,h)
        assert t39.free(A,q) and t39.easy(A) and t39.reach(A,2*m).all()
        assert (A[:m,m+2:] == 0).all() and (A[:m,:m+2] <= C@lift.T).all()
        assert (t39.gap(A)[:m+2,:m+2] >= lift@t39.gap(C)@lift.T).all()
        assert (R[:m+2,:m] >= D[phi]).all() and R[m+2:,:m].all()
        P = t39.interval(m,h)
        assert np.array_equal(P@C,t39.gap(C)) and (P <= D).all()
        if q > 6:
            continue
        I = np.eye(2*m,dtype=np.int64)
        for W in [I[-1], I[-1]+I[2], I[m]+I[0], I[m+2:].sum(0),
                  np.ones(2*m,dtype=np.int64), I[:m].sum(0)] + [
                      rng.integers(1,31,2*m)**e for e in (1,2,4) for _ in range(4)]:
            x = sp.Matrix(W)/int(W.sum())
            u = sp.Matrix(lift).T*x[:m+2,:]
            a = sum(u)
            if a:
                v = u/a
                g = v.dot(sp.Matrix(t39.gap(C))*v)
                H = sp.eye(m) if q*g >= h*(1-v.dot(v)) else sp.Matrix(P)/h
                p = H.T*v
            else:
                H, p = sp.eye(m), sp.eye(m)[:,0]
            flow = sp.Matrix(2*m,m,lambda i,j: x[i]*(H[phi[i],j] if i<m+2 else p[j]))
            assert flow*sp.ones(m,1)==x and flow.T*sp.ones(2*m,1)==p
            assert min(flow)>=0 and all(R[i,j] or not flow[i,j] for i in range(2*m) for j in range(m))
            cost = x.dot(sp.Matrix(t39.gap(A))*x)/(q*h)
            explicit = cost*(1-p.dot(p))-p.dot(sp.Matrix(A[:m])*x)**2
            assert t39.qp(A,q,W) >= explicit >= 0
            trials += 1
    assert trials == 54
    print("Radius folded shipments and exact global QP minima", trials, flush=True)

def price_check():
    I, o = sp.eye(3), sp.ones(3,1)
    for trial, (rows, i, Zn, Mn, den) in enumerate([
        ([[10,10,3],[14,10,17],[7,10,10]],1,[280,1453,120],[773,0,884],1769),
        ([[10,22,23],[6,10,9],[7,8,10]],0,[562,467,372],[0,999,80],1139)]):
        B = sp.Matrix(rows)/10
        L, U = 3*o*o.T-B-B.T, B.inv()
        T = U.T*L*U
        z, mu = sp.Matrix(Zn)/den, sp.Matrix(Mn)/den
        s, m = B*z-o, sum(mu)
        assert min(L)>=0 and min(z)>0 and min(mu)==0 and m<1
        assert m==z.dot(L*z) and L*z==B.T*mu and mu.dot(s)==0
        assert s==sp.Rational((280,1306)[trial],den)*I[:,i] and T[i,i]>0
        assert sum(T)>=1
        v, gamma = z+mu, 3*sum(z)-1
        assert B.T*v==gamma*o-s and U*L*v==3*m*(z-U*s)-mu
        assert v.dot(L*v)==m*(gamma**2-6*z.dot(s))
        for d in [s, U.T*s, (B.T-I)*s]:
            a = v+d
            r = sp.Matrix(sp.symbols('r:3'))
            loss = (a+U.T*r).dot(L*(a+U.T*r))-m*gamma**2
            base = 2*d.dot(L*v)+d.dot(L*d)-6*m*z.dot(s)
            assert sp.expand(loss-base-2*r.dot(3*m*z-mu+U*(L*d-3*m*s))-r.dot(U*L*U.T*r))==0
        if trial==0:
            assert mu[2]>3*z[2] and s[i]<2*z[i]
            E = sp.eye(7)
            b, x, y = E[0,:], E[1:4,:], E[4:,:]
            sig, w = B*x-o*b, B.T*y-L*x
            g = w-sig+2*I[:,i]*(x-y)[i,:]
            rows = sp.Matrix.vstack(3*x-y,b-o.T*y,sig,g,3*w[i,:]-2*y[i,:])
            mult = sp.Matrix([196,0,665,2994,3916,0,448,490,0,880,812])
            assert min(mult)>=0 and mult.T*rows==sp.zeros(1,7)
            continue
        assert min(3*z-mu)>0 and s[i]>2*z[i]+3*(1-m)
        assert z[i]*(s[i]-2*z[i])>1-m
        E = sp.eye(6)
        b,y,r,margin = E[0,:],E[1:4,:],E[4,:],E[5,:]
        X = z*b-U[:,0]*r
        sig, w = B*X-o*b, B.T*y-L*X
        g = w[0,:]-sig[0,:]+2*(X-y)[0,:]
        R = sp.Matrix.vstack(3*X-y,b-o.T*y,sig[0,:],g-margin,w[1,:]-margin,
                             w[2,:]-margin,w[0,:]-2*y[0,:]/3-margin)
        for c,p,d in [
            (r,[304113,0,144653,159460,9280,0],[267,0,0,0,88,0,80,40,0,0]),
            (-r,[713014,10251,162877,539886,38480,0],[313,0,0,10,148,0,0,40,0,180]),
            (-margin,[102510,0,51255,51255,3640,1139],[180,0,0,0,132,0,31,60,0,89])]:
            u = sp.Matrix(p)/p[0]
            a = sp.Matrix(d[1:])/d[0]
            assert min(u)>=0 and min(a)>=0 and min(R*u)>=0
            assert max(a.T*R-c+(c*u)[0]*b)<=0
        assert sp.Rational(1139,102510)==sp.Rational(1,90)
    q = sp.symbols('q', positive=True)
    h,k = q-2,q-1
    A = sp.Matrix(3,3,sp.symbols('A:9'))
    B = I+q*A
    L = (q*o*o.T-B-B.T)/h
    x,y,u,v = [sp.Matrix(sp.symbols(t+':3')) for t in ('x','y','u','v')]
    u[1] = 0
    D = sp.diag(1,0,1)
    g = h*(B.T*y-L*x)-(B*x-o)+k*D*(x-y)
    f = h*(B.T*y-L*x)-k*y/q
    price = h*B*(u+v)-k*D*v-k*u/q
    diff = v.dot(g)+u.dot(f)-price.dot(y)+h*(u+v).dot(L*x)+v.dot(B*x-o)-k*v.dot(D*x)
    assert sp.cancel(diff)==0
    assert sp.expand((1+q*h)-k*k)==0
    print("Covering price barrier and exact protected-line optimization OK", flush=True)

def matrix_game(A,q):
    H = np.eye(len(A),dtype=np.int64)+A-1
    return np.block([[H,(q-1)*A],[(q-1)*A.T,H.T]])


def apex_graph(n):
    e = n-4
    w = n+4+e+1
    N = w+n+3
    A = np.zeros((N,N),dtype=np.int64)
    for j,k in [(0,n),(n,4),(w+1,n)]:
        A[j:j+k,j:j+k] = t39.interval(k)
    A[n:n+4,n+4:w] = 1
    A[n+4:w-1,w-1] = 1
    A[n+4:w,:n] = 1
    A[w,:w-1] = 1
    A[w+1:-1,n:n+4] = 1
    for j in range(n):
        A[[j,(j+1)%n],w+1+j] = 1
        A[w+1+j,[(j+h)%n for h in range(2,n-1)]] = 1
    A[w+1,-2] = A[-2,w+3] = A[-2,-1] = A[-1,w] = 1
    A[-1,:w-1] = 1
    return A,w


def apex_check():
    for n,t,p,dual,totals in [
        (4,[0,172,0,282,0,0,0,180],[109,0,0,264,0,234,0,0],
         [0,0,17,22,15,26,0,0,0,0,0,0,0,0,0,24,
          0,0,0,18,0,22,0,0,0,0,0,0,0,0,30,30], (701,420,54)),
        (5,[0,510,840,0,558,26,0,282],[387,0,1005,0,0,761,0,0],
         [32,0,0,0,0,38,14,0,0,0,0,0,0,0,0,0,14,0,0,
          0,0,0,0,0,0,0,0,21,14,0,1,5,0,28,21,28,0,0], (7100,3548,252))]:
        A,w = apex_graph(n)
        N = len(A)
        assert t39.free(A,3) and t39.reach(A,N).all()
        assert list(np.flatnonzero(A[w-1]))==list(range(n))
        assert list(np.flatnonzero(A[:,w-1]))==list(range(n,w-1))
        assert max(A[:n,w:].sum(0))==2
        M = matrix_game(A,3)
        u = np.repeat(t+p, [n,4,n-4,1,1,n,1,1]*2)
        score = M@u
        assert min(u)>=0 and min(score[:N+w])==(4 if n==4 else 20) and max(score[N+w:])<0
        assert min(dual)>=0 and sum(dual)>0 and max(M.T@dual)<=0
        # Check that the only contracted block really is a module.
        J = [j for j in range(N) if not n<j<n+4]
        G = A[np.ix_(J,J)]
        blocks = [t39.interval(4) if i==n else np.zeros((1,1),dtype=np.int64) for i in range(len(J))]
        assert np.array_equal(t39.lex(G,blocks),A)
        out,inc = t39.codes(G),t39.codes(G.T)
        strong = pairs = tested = 0
        for D in range(1,1<<len(G)):
            if D.bit_count()<4:
                continue
            V = [i for i in range(len(G)) if D>>i & 1]
            if any(not out[i]&D or not inc[i]&D for i in V):
                continue
            H = G[np.ix_(V,V)]
            if not t39.reach(H,len(H)).all():
                continue
            strong += 1
            if any((inc[i]^inc[j])&D&~((1<<i)|(1<<j))==0 for i,j in combinations(V,2)):
                continue
            pairs += 1
            if t39.easy(H):
                continue
            tested += 1
            assert t39.raw(H,3) is None
        assert (strong,pairs,tested)==totals
        print("Half-contact core obstruction, full dual and hereditary V", n, totals, flush=True)
    # Exact specializations of the two contact envelopes for a predecessor
    # packing, with no arcs from predecessors into the cycle.
    for n in (4,5):
        r = Q(1,n)
        a = Q(6-n,n)
        t = 1-a/3
        assert (n-3)*r+a==3*r and 2*r<=1 and t+a/3==1
        for b in range(3):
            for j in range(n-b+1-int(b>0)):
                req = max(Q(0),(3*b*r-t-(n-b-j)*r)/a)
                assert t+(n-b-j)*r+a*req >= 3*b*r
                if b==2:
                    assert req == ({0:Q(1,3),1:Q(5,6)} if n==4 else
                                   {0:0,1:0,2:Q(1,3)})[j]
                assert 1-b*r >= 0


def transport_check():
    # Corrected scores and joint dual pairing, as identities in q and all entries.
    q = sp.symbols('q')
    k,h = q-1,q-2
    o = sp.ones(3,1)
    A = sp.Matrix(3,3,sp.symbols('a:9'))
    K = sp.eye(3)+q*A-o*o.T
    r,l,d,x,y = [sp.Matrix(sp.symbols(c+':3')) for c in ('r','l','d','x','y')]
    t,z,R = l-d,r+d,r-l-h*d
    sig = sum(r-l+d)
    u,v = K*r+sig*o-k*d,K.T*l-sig*o+k*d
    f,g = A*(t+k*z)+t-sum(t)*o,A.T*(z+k*t)+z-sum(z)*o
    assert all(sp.expand(e)==0 for e in f-u+R+A*R)
    assert all(sp.expand(e)==0 for e in g-v-R-A.T*R)
    assert sp.expand(x.dot(f)+y.dot(g)-x.dot(u)-y.dot(v)+(x+A.T*x-y-A*y).dot(R))==0
    s,X = sp.symbols('s X')
    Y = 1-X
    assert sp.expand(2*s-(k*X+(s-1)*Y+k*Y+(s-1)*X)-(s+1-k))==0
    for j in (0,1):
        # Extreme unequal two-point grouping at q=3.
        assert -4+5*Q(1,2)+3*Q(j,2) <= 0
    for q in (3,4,5,8,13):
        k = q-1
        for d in range(3,q+1):
            N = d+2*k+2
            A = t39.interval(N)
            x,y = np.zeros((2,N),dtype=np.int64)
            x[np.arange(-k+1,1)] = y[d:d+k] = 1
            M = matrix_game(A,q)
            assert t39.free(A,q) and not t39.reach(A,d-1)[0,d] and t39.reach(A,d)[0,d]
            assert max(M.T@np.r_[x,y]) <= 0 and sum(x)==sum(y)==k
            r = x+A.T@x-y-A@y
            assert r[0]-r[d]==4
            assert sp.Matrix(M).to_DM().det()!=0
    # A long-pair incidence discount on a saturated legal support.
    A = t39.interval(7,2)
    assert t39.saturated(A,3) and not t39.reach(A,2)[0,6]
    for G,i,j in ((A,0,6),(A.T,6,0)):
        assert set(np.flatnonzero(G[:,i])) <= {j}|set(np.flatnonzero(G[:,j]))
    # Positive-cost deletion test outside legality. A common zero even
    # gives positive scores on the omitted rows in this algebraic control.
    A = t39.masks((6,12,56,49,3,3))
    K = sp.eye(6)+3*sp.Matrix(A)-sp.ones(6)
    t = sp.Matrix([1]*5+[0])
    assert not t39.free(A,3) and K.det()==127
    assert min(K*t)>0 and min(K.T*t)>0 and min(sp.Matrix(matrix_game(A,3))*t.col_join(t))>0
    # Proper games on the two old primes and the new strong obstructions.
    count = 0
    for G in [t39.masks((6,92,24,368,96,449,384,773,513,23)),
              t39.masks((66,452,264,785,33,71,132,284,528,113)),
              apex_graph(4)[0],apex_graph(5)[0]]:
        for j in range(len(G)):
            A = np.delete(np.delete(G,j,axis=0),j,axis=1)
            M = matrix_game(A,3)
            # A unit-mass nonnegative dual obstructs every strict witness.
            L = np.column_stack([np.zeros(len(M),dtype=np.int64),-M.T])
            E = np.array([[-1]+[1]*len(M)],dtype=np.int64)
            z = t39.solve(L,E,np.eye(len(M)+1,dtype=np.int64)[0],weak=True)
            assert z is not None and sum(z[1:])==z[0]>0 and max(M.T@z[1:])<=0
            count += 1
    assert count==55
    print("Transport costs, correction algebra and deletion duals",count,flush=True)


def outer_cycle_check():
    q = sp.symbols('q')
    m = q+1
    S,T,U,V = sp.symbols("S T U V")
    assert sp.expand(m*(q*S+m*T-q*U-m*V)-q*(m*S+q*T-m*U-2*q*V)
                     -(m**2-q**2)*T-(2*q*q-m**2)*V)==0
    for a in (m*m-q*q,2*q*q-m*m):
        assert min(sp.Poly(a.subs(q,q+3),q).all_coeffs())>0
    h = q-2
    bound = q-1-2/q-3-h/q-2*h/(2*q-1)+h*(q-1)/(q*(2*q-1))
    assert sp.cancel(bound-(q-5-h*(q+1)/(q*(2*q-1))))==0
    assert min(sp.Poly((q*(2*q-1)*bound).cancel().subs(q,q+6),q).all_coeffs())>0
    assert sp.cancel(2*q/(2*q-1)-1+(1-q/(2*q-1))/(q-1)-2/(2*q-1))==0
    small = {
        3: ([74,141,0,74,105,216,324,0,33],[-33,-24,-99,-2],183),
        4: ([25,35,0,14,6,24,92,121,0,6,4],[-2,-2,-14,1,-3],54),
        5: ([54,70,0,19,17,9,44,260,321,0,8,6,6],[-2,-2,-19,1,-3,-2],117)}
    for q in (3,4,5,6,7,11):
        m,h = q+1,q-2
        P = t39.interval(m)
        A = np.block([[P,np.eye(m,dtype=int)],[P+P@P,P]])
        assert t39.free(A,q)
        B = np.eye(2*m,dtype=np.int64)+q*A
        L = h*np.eye(2*m,dtype=np.int64)+q*t39.gap(A)
        for j,l,r in ((0,[m,q],[m,2*q]),(m,[q,m],[q,m])):
            assert np.array_equal(L[j:j+m].sum(0),h*np.repeat(l,m))
            assert np.array_equal(B.T[j:j+m].sum(0),np.repeat(r,m))
        I = np.eye(4*m+1,dtype=np.int64)
        o,x,y = I[0],I[1:2*m+1],I[2*m+1:]
        E = L@x-h*B.T@y
        G = P@x[:m]-x[m:]-(q-1)*y[m:]
        assert np.array_equal(P@E[:m]-E[m:],h*(G-P@y[:m]))
        G[0] -= y[1]
        R = np.vstack([(B@x-o)[:m],o-y.sum(0),G])
        if q in small:
            mult,signed,cost = small[q]
            assert min(mult)>=0 and cost>0
            assert max(np.array(mult)@R+np.array(signed)@E[:m]
                       +cost*(o-q*(x[1]+x[2]))+o)<=0
    # A separate prime-only search. Some of the four types can be absent.
    rng = np.random.default_rng(41420)
    checked,full = 0,0
    for n in range(6,19):
        for _ in range(30):
            A = np.zeros((4+n,4+n),dtype=np.int64)
            A[:4,:4] = t39.interval(4)
            J = rng.integers(0,4,n)
            for j,k in enumerate(J):
                A[k,4+j] = 1
                A[4+j,[(k+1)%4,(k+2)%4]] = 1
            for pair in rng.permutation(n*n):
                i,j = divmod(int(pair),n)
                if i!=j and (J[j]-J[i])%4 in (0,1) and not A[j+4,i+4] and rng.integers(3):
                    A[i+4,j+4] = 1
                    if not t39.free(A,3):
                        A[i+4,j+4] = 0
            if not pr_admissible(A):
                continue
            L,E,d,b,x,y,s = pr_model(A)
            w = np.array([4]+([1]*4+[0]*n)*2,dtype=object)
            assert min(L@w)>=0 and not any(E@w) and d@w==0
            assert t39.solve(L,E,d) is None
            checked += 1
            full += len(set(J))==4
    assert checked == 244
    print("Additional prime cyclic attachments, all types present",checked,full,flush=True)


def identity_check():
    # The block equations, including the contributions of the internal price.
    D,T,R,U,X,W,P,Q0,V,b = sp.eye(10).columnspace()
    for theta,kappa,coef,base,extra in [
            (1,1,[99,63,123,39,84,80],324,179*D),
            (sp.Rational(1,2),sp.Rational(3,4),[96,68,108,56,84,80],328,4*R+7*X+128*D)]:
        rows = [theta*T+3*R-b,R+3*U-b,U+3*X-b,X+3*(T+D)-b,
                V+3*Q0-kappa*X-3*R,3*V-3*U-D]
        lower = sum((c*r for c,r in zip(coef,rows)),sp.zeros(10,1))
        lower += 108*(P+3*W-R-3*X)+72*(Q0+3*P-U-3*(T+D))+extra
        assert 324*(W+P+Q0+V)-base*b == lower
    S,T,E = sp.symbols('S T E')
    assert sp.expand(4*(3*S+7*T)-15-3*(4*S+3*T-5)-19*T)==0
    # Symmetric game energy, unsigned gap equation, price mass identities.
    q,m,Z,c = sp.symbols('q m Z c')
    h,k = q-2,q-1
    A = sp.Matrix(3,3,sp.symbols('a:9'))
    o = sp.ones(3,1)
    F = o*o.T-sp.eye(3)-A-A.T
    t,p = [sp.Matrix(sp.symbols(n+':3')) for n in ('t','p')]
    u,v = t+k*p,p+k*t
    f,g = t+A*u-sum(t)*o,p+A.T*v-sum(p)*o
    assert all(sp.expand(j)==0 for j in F*u+f+k*g-q*h*A.T*t)
    excess = q*h*(t.dot(t)+p.dot(p)-sum(t)**2-sum(p)**2)+u.dot(F*u)+v.dot(F*v)
    assert sp.expand(excess+2*(u.dot(f)+v.dot(g)))==0
    gamma = q*Z-1
    assert sp.expand(gamma**2-1-q*(q*Z**2-2*Z-2*c)-2*q*c)==0
    assert sp.expand(q*m*(Z+h*m)-gamma*m-m*(1+q*h*m))==0
    assert sp.expand(1+q*h-k**2)==0
    assert Q(9280,304113)<Q(3640,102510)<Q(38480,713014)
    assert Q(38480,713014)**2*Q(1139,256)<Q(60,1139)
    assert Q(3640,102510)*Q(9,2)==Q(182,1139)
    # Every exterior row of the two explicit game contact tests, including
    # arbitrary subsets of reverse neighbors allowed by triangle exclusion.
    for n in (4,5):
        d = Q(n-4,5)
        e = Q(1,2)
        assert 3*Q(1,n)<=1 and Q(3,n)+2*d<=e+Q(1,2)
        assert 2*e+Q(n-4,n)<=1+d
        for b0 in range(3):
            for J in combinations(range(n),b0):
                avail = [j for j in range(n) if j not in J and (j+1)%n not in J]
                for a0 in range(len(avail)+1):
                    if n==4 and a0+4*b0>8:
                        continue
                    assert Q(a0+b0,n)<=1+d and Q(a0+4*b0,2*n)<=e+Q(1,2)
    # The two independent pools at q=3. For the X >= Y half the slope is
    # nonpositive on the four extreme choices of l,r, normalized m0=1.
    for l,r in product((Q(0),Q(1,2)),repeat=2):
        assert -4+5*l+3*r<=0
    X,L,R,M = sp.symbols("X L R M")
    Y = 1-X
    bound = 4*Y*M+(2*X-3*Y)*L+(X-2*Y)*R
    assert sp.expand(bound.subs(X,sp.Rational(1,2))-2*M+(L+R)/2)==0
    assert sp.expand(bound.diff(X)+4*M-5*L-3*R)==0
    print("Symbolic identities and contact inequalities OK",flush=True)


if __name__ == "__main__":
    identity_check()
    radius_check()
    price_check()
    transport_check()
    apex_check()
    fc_check()
    raw_check()
    pr_check()
    outer_cycle_check()
    print("Turn 41 Track A exact replay passed.")
