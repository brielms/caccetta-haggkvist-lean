"""Turn 14 Track A. In-memory, no file output. See accompanying note for scope.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn14_trackA_lab.py
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import exp
import numpy as np
import sympy as sp
from dag_controls import controls, circulant, interval, lex, masks


def gap(A):
    return 1 - np.eye(len(A), dtype=np.int64) - A - A.T


def reach(A, t):
    M = np.eye(len(A), dtype=bool)
    Z = A.astype(bool)
    for _ in range(t):
        M |= M @ Z
    return M


def free(A, q):
    return (np.array_equal(A, A.astype(bool)) and
            not np.any(A & reach(A, q-1).T))


def saturated(A, q):
    return np.array_equal(A, ~reach(A, q-1).T)


def prime(A):
    rows = [int.from_bytes(np.packbits(row, bitorder='little'), 'little')
            for M in (A, A.T) for row in M]
    n = len(A)
    allbits = (1 << n)-1
    for i, j in combinations(range(n), 2):
        included = 1 << i
        todo = 1 << j
        while todo and included != allbits:
            b = todo & -todo
            k = b.bit_length()-1
            included |= b
            todo = (todo | (rows[i] ^ rows[k]) | (rows[n+i] ^ rows[n+k])) & ~included
        if included != allbits:
            return False
    return True


one = interval(1)
base = masks((48, 5, 128, 70, 544, 524, 19, 337, 75, 270))


def crown(m):
    I = np.eye(m, dtype=np.int64)
    return np.block([[0*I, I], [1-I, 0*I]])


def insert(A, i, B):
    return lex(A, [B if u == i else one for u in range(len(A))])


def two_price(q, t=2, M=2, k=1):
    s = 2*q*t
    l = M*s
    pkt = np.r_[np.arange(s), np.arange(l)//M]
    block = np.block([[interval(s, t), ((pkt[s:][None, :] -
                      pkt[:s, None]) % s < t).astype(np.int64)],
                      [np.zeros((l, s), dtype=np.int64), interval(l, (M+1)*t)]])
    outer = interval(q*k+1, k)
    A = np.kron(np.eye(len(outer), dtype=np.int64), block) + np.kron(
        outer, (pkt[:, None] != pkt[None, :]).astype(np.int64))
    assert (A.sum(1) == k*(M+1)*(s-1)+(M+1)*t).all()
    return A


def named():
    yield from controls()[5:]
    yield from dense_squares()
    for m in range(5, 11):
        yield 'crown'+str(m), 3, crown(m)
    C = insert(base, 1, crown(5))
    yield 'base[crown5]', 3, C
    yield 'double', 3, insert(interval(4), 0, insert(interval(7, 2), 0, C))
    for q in range(3, 7):
        yield 'two_price', q, two_price(q)
        yield "Paley43", q, paley(q)
        I = np.eye(5, dtype=np.int64)
        yield 'product', q, np.kron(interval(q+1), I+interval(5)+interval(5)@interval(5))
        yield 'binary', q, circulant(2**(q+1)-1, (2**j for j in range(q+1)))


def exact_score(A, F, q, x):
    # Scale to ensure no int64 overflow even on the largest fixtures.
    n, h = len(A), q-2
    t = 100_000_000//n
    assert n <= 1024 and 3 <= q <= 6
    w = np.rint(np.clip(x, 0, 1/q)*t).astype(np.int64)
    y = np.maximum(t-q*(A@w), 0)
    v = Q(h*int(y@y)+q*int(w@(F@w)), h*t*t)
    if v < 1:
        print("STRICT WITNESS", q, A.tolist(), w.tolist(), t, v, flush=True)
        raise AssertionError("exact threshold failure")
    return v, np.count_nonzero(y), bool(min(w) > 0)


def optimize(A, F, q, x, steps):
    C = q/(q-2)*F
    B = q*A
    def obj(z):
        r = np.maximum(1-B@z, 0)
        return r@r+z@(C@z)
    x = np.clip(x, 0, 1/q)
    v = obj(x)
    alpha = 1/(q*q*max(1, int(A.sum(0).max())))
    for it in range(steps):
        g = C@x-B.T@np.maximum(1-B@x, 0)
        d = np.clip(x-alpha*g, 0, 1/q)-x
        Bd = B@d
        beta = min(1., -float(g@d)/max(1e-30, float(Bd@Bd+d@(C@d))))
        z = x+beta*d
        w = obj(z)
        if w < v:
            x, v = z, w
        alpha = min(0.5, alpha*max(0.35, 1.8*beta))
        if it in (steps//2, steps-1) and len(A) <= 80:
            U = np.flatnonzero(x > 1.e-10)
            D = B[(B@x <= 1+1.e-10)][:, U]
            H = C[np.ix_(U, U)] + D.T@D
            try:
                candidate = np.linalg.solve(H, D.sum(0))
            except np.linalg.LinAlgError:
                continue
            z = np.zeros_like(x)
            z[U] = np.clip(candidate, 0, 1/q)
            w = obj(z)
            if w < v:
                x, v = z, w
    return x


def saturate(A, q, rng):
    # A new shortest simple path uses a just inserted arc at most once.
    n = len(A)
    D = np.where(A, 1, q).astype(np.int16)
    np.fill_diagonal(D, 0)
    for i in range(n):
        np.minimum(D, D[:, i, None]+D[i, :], out=D)
    for b in rng.permutation(np.flatnonzero(((D.T >= q) & (A == 0)).ravel())):
        i, j = divmod(int(b), n)
        if D[j, i] >= q:
            A[i, j] = 1
            np.minimum(D, D[:, i, None]+1+D[j, :], out=D)
    assert saturated(A, q)
    return A


def mutate(A, q, rng, x):
    n = len(A)
    missing = np.flatnonzero(((1-A)-np.eye(n, dtype=int)).ravel())
    pool = rng.choice(missing, size=int(rng.choice([1, 5, 18])))
    i, j = pool//n, pool % n
    gain = x[j]*(np.maximum(0., 1-q*(A@x))[i]+x[i]/(q-2))
    u, v = divmod(int(pool[np.argmax(gain)]), n)
    rev = bool(rng.integers(2))
    Z = (A.T if rev else A).copy()
    if rev:
        u, v = v, u
    # Delete all first legs of short returns, including the opposite arc.
    Z[v, reach(Z, q-2)[:, u]] = 0
    Z[u, v] = 1
    if rng.random() < .16:
        Z[rng.random(Z.shape) < .085] = 0
    return saturate(Z.T.copy() if rev else Z, q, rng)


def stress():
    rng = np.random.default_rng(140314)
    stats = {q: Counter() for q in range(3, 7)}
    def probe(A, q, x, steps, kind):
        F = gap(A)
        x = optimize(A, F, q, x, steps)
        val, s, positive = exact_score(A, F, q, x)
        c = stats[q]
        c[kind] += 1
        c['eq'] += int(val == 1)
        c['clipped'] += int(s < len(x))
        c['full_support'] += int(positive)
        return x, val
    for name, q, A in named():
        assert free(A, q), name
        n = len(A)
        if n < 100:
            start = np.linalg.solve(np.eye(n)+q*A, np.ones(n))
        else:
            start = 1/(1+q*A.sum(1))
        for z in [start, np.full(n, 1/n), rng.exponential(1/n, n),
                  (rng.random(n) < .25)/q, rng.random(n)/q]:
            probe(A, q, z, 70, "named")
    print("Named probes passed", flush=True)
    for q in range(3, 7):
        for n in (q+5, 2*q+7, 19, 23, 28):
            for mode in range(4):
                if mode == 0:
                    A = interval(n, (n-1)//q)
                elif mode == 1:
                    A = lex(interval(q+1), [np.triu(np.ones((n-q, n-q),
                            dtype=np.int64), 1)]+[one]*q)
                elif mode == 2 and q == 3:
                    A = crown(n//2)
                else:
                    A = interval(n)
                A = saturate(A, q, rng)
                x, score = probe(A, q, rng.exponential(1/len(A), len(A)), 40, "start")
                for step in range(160):
                    if step % 10 == 0:
                        Z = saturate(interval(len(A)), q, rng)
                    else:
                        Z = mutate(A, q, rng, x)
                    if not reach(Z, len(Z)-1).all():
                        continue
                    isprime = prime(Z)
                    stats[q]['prime'] += int(isprime)
                    if isprime:
                        stats[q]['max_n'] = max(stats[q]['max_n'], len(Z))
                    z = x*np.exp(rng.normal(0, .45, len(Z)))
                    if step % 5 == 0:
                        z = (rng.random(len(Z)) < rng.uniform(.12, .92))*rng.random(len(Z))/q
                    z, v = probe(Z, q, z, 18, "joint")
                    tau = .23*(.02**((step % 40)/40))
                    if v <= score or rng.random() < exp(float(score-v)/tau):
                        A, x, score = Z, z, v
                        stats[q]['accepted'] += 1
        assert stats[q]["max_n"] == 28
        print("stress", q, dict(stats[q]), flush=True)


def lifted(A, q, rich=False):
    """Strict all-weight certificate. Only the nonnegative integer identity
    checked at the end is trusted, including sign checks on free multipliers.
    Coordinates are b, t=q*x, y. Matrix columns are homogeneous products.
    """
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix
    n = len(A)
    m = 1+2*n
    I = np.eye(m, dtype=np.int64)
    e, x, y = I[:1], I[1:1+n], I[1+n:]
    s = A@x+y-e
    f = gap(A)@x-q*(q-2)*A.T@y
    G = dict(e=e, x=x, y=y, s=s, f=f, t=e-x, d=e-y.sum(axis=0))
    products = ['es', 'ed', 'xd', 'yd', 'xs', 'ys']
    if rich:
        products += ['ts', 'yf', 'sd']
    mats = [np.outer(a, b) for k in products for a in G[k[0]] for b in G[k[1]]]
    mats.extend(np.outer(a, b) for a, b in zip(x, e-x))
    for k in range(1, n//2+1):
        r = np.rint(100*np.cos(2*np.pi*k*np.arange(n)/n)).astype(np.int64)
        M = r[(np.arange(n)[:, None]+np.arange(n)[None, :]) % n]@x
        mats.append(M.T@M)
    slack = len(mats)
    for L, R in [(x, f), (y, s)]:
        mats.extend(np.outer(a, b) for a, b in zip(L, R))
    i, j = np.triu_indices(m)
    V = np.stack([D[i, j]+D[j, i] for D in mats], axis=1)
    del mats
    scale = np.maximum(V.max(axis=0), 1)
    lp = linprog(np.r_[np.ones(slack), np.zeros(2*n)], csc_matrix(V/scale),
                 -np.ones(len(i)), bounds=[(0, None)]*slack+[(None, None)]*(2*n))
    assert lp.success
    z = np.rint(10**10*lp.x/scale).astype(np.int64)
    assert min(z[:slack]) >= 0
    assert sum(int(a)*abs(int(b)) for a, b in zip(abs(V).max(0), z)) < 2**63
    coefficients = V@z
    assert max(coefficients) < 0
    return len(z), int(np.count_nonzero(z)), int(max(coefficients))


def prove_named():
    for name, q, A in named():
        if (name in ('Z31', 'Z31edit', 'SplitCrown18', 'Z31binary', 'product')
                or (name == 'binary' and q == 3)):
            assert free(A, q)
            print("integer polynomial", name, q, lifted(
                A, q, name in ('Z31edit', 'SplitCrown18')), flush=True)


def is_pd(M):
    # Sylvester via the fraction-free Schur complement.
    R = M.astype(object)
    prev, pivots = 1, []
    while R.size:
        a = R[0, 0]
        if a <= 0:
            return False, pivots
        pivots.append(a)
        N = a*R[1:, 1:]-np.outer(R[1:, 0], R[0, 1:])
        assert not (N % prev).any()
        R = N//prev
        prev = a
    return True, pivots


def barriers():
    for name, q, A in controls()[5:7]:
        assert q == 3 and saturated(A, q) and prime(A) and reach(A, 30).all()
        inv = (sp.eye(31)+3*sp.Matrix(A)).inv(method='DM')
        p, r = inv*sp.ones(31, 1), inv.T*sp.ones(31, 1)
        expected = Q(1, 25) if name == 'Z31' else Q(5539804842657220, 5720592870017448007)
        assert min(p) == min(r) == expected and sum(p) == sum(r) > 1
        H = gap(A)+3*A.T@A
        m, value = (18, -2) if name == 'Z31' else (26, -1)
        u = np.zeros(31, dtype=np.int64)
        u[:m] = (-1)**np.arange(m)
        assert u@H@u == value
        print("negative curvature", name, value)
    for q in range(3, 7):
        D = lex(interval(q+1), [np.zeros((2, 2), dtype=np.int64)]+[one]*q)
        u = np.r_[1, -1, np.zeros(q, dtype=np.int64)]
        assert free(D, q) and u@(gap(D)+q*(q-2)*D.T@D)@u == -2
    A = masks((7686, 15884, 15896, 16176, 16224, 16321, 16259, 16135,
               2561, 1024, 10240, 4096, 8704, 256))
    x = np.array((12, 12, 12, 12, 3907, 21, 12, 12, 3970, 3979, 4000, 3979, 4000, 3991))
    y = np.array((0, 12, 24, 12, 12, 12, 3907, 3991, 0, 0, 0, 0, 0, 90))
    assert saturated(A, 3) and prime(A) and reach(A, 13).all()
    u = 3*A@x+y-12000
    assert min(u) >= 0 and (gap(A)@x == A.T@y).all()
    assert y.sum() == 8060 and y@u == 508308320
    ok, pivots = is_pd(gap(A)+3*A.T@A)
    assert ok and pivots[-1] == 16468000
    print("relaxation kill", pivots)
    print("split relaxation witness", split_certificate(A, 3), flush=True)


    # Two separate controls OUTSIDE the girth hypothesis.
    for q in range(3, 7):
        A = interval(q)
        assert not free(A, q) and is_pd(gap(A)+q*(q-2)*A.T@A)[0]
        assert q*(q-3) < (q-2)*q  # V(1/q)=(q-3)/(q-2)
    A = np.zeros((21, 21), dtype=np.int64)
    A[:20, :20] = crown(10)
    assert not free(A, 20) and not A[-1].any()
    p = np.array([19]*10+[179]*10+[3599])
    r = np.array([179]*10+[19]*10+[3599])
    B = np.eye(21, dtype=np.int64)+20*A
    assert (B@p == 3599).all() and (B.T@r == 3599).all()
    z = np.array([1]*10+[3]*10+[0])
    val = sum(Q(int(a*b*b), int(c)) for a, b, c in zip(gap(A)@p, z, p))
    val -= 9*int(z@(A+A.T)@z)
    assert val == Q(-2708000, 3401)
    print("relaxed A2", val)


def local_patterns():
    # Freeze a chordless cycle in the sinkless neighborhood. At each
    # extension, a new out-neighbor cannot send to a new in-neighbor.
    def extend(d, out, inc):
        k = len(out)
        if k == d:
            if all(b and (b.bit_count() > 2 or a.bit_count() >= d-1-2*b.bit_count())
                   for b, a in zip(out, inc)):
                yield out, inc
            return
        for a in range(1 << k):
            forbid = a
            for i, r in enumerate(out):
                if a >> i & 1:
                    forbid |= r
            b = (1 << k)-1-forbid
            z = b
            while True:
                yield from extend(d, [r+((z >> i & 1) << k) for i, r in enumerate(out)]+[a],
                                  [r+((a >> i & 1) << k) for i, r in enumerate(inc)]+[z])
                if not z:
                    break
                z = (z-1) & b
    for d, expected in zip(range(4, 8), [(1, 0), (1, 0), (3, 0), (25, 24)]):
        count = [0, 0]
        for m in range(4, d+1):
            for out, inc in extend(d, [1 << ((i+1) % m) for i in range(m)],
                                  [1 << ((i-1) % m) for i in range(m)]):
                assert m == 4
                A = masks(out)
                assert (masks(inc) == A.T).all() and free(A, 3)
                if A[4:, :4].all():
                    count[0] += 1
                else:
                    assert d == 7 and (A.sum(1) == 2).all() and (A.sum(0) == 2).all()
                    count[1] += 1
        assert tuple(count) == expected
        print("rooted cycle patterns", d, count)


def comm(A, q):
    B = sp.eye(len(A))+q*sp.Matrix(A)
    inv = B.inv(method='DM')
    e = sp.ones(len(A), 1)
    p = inv*e
    assert p == inv.T*e and min(p) > 0 and sum(p) == 1
    X = sp.diag(*p)
    C = (B*X*B.T-B.T*X*B)*inv
    assert C.trace() == 0 and C*e == sp.zeros(len(A), 1)
    ratio = C*sp.diag(*(1/a for a in p))
    return p, ratio


def check_sub(A, blocks, q):
    D = lex(A, blocks)
    p, C = comm(A, q)
    u, M = comm(D, q)
    pos = 0
    labels = [i for i, G in enumerate(blocks) for _ in G]
    expected = C.extract(labels, labels)
    for i, G in enumerate(blocks):
        v, N = comm(G, q)
        s = slice(pos, pos+len(G))
        assert u[s, :] == p[i]*v
        expected[s, s] += N
        pos += len(G)
    assert M == expected
    return D, M, max(M[int(i), int(j)] for j, i in zip(*np.nonzero(D)))


def comm_tests():
    for q in (3, 4):
        c, b = interval(q+1), interval(2*q+1, 2)
        graphs = [(O, [interval(q*r+1, r)]+[one]*(len(O)-1))
                  for O in (c, b) for r in (1, 2, 3, 5, 9)]
        graphs.append((c, [b, c]+[one]*(q-1)))
        tree = c
        for depth in range(1, 5):
            outer = c if depth % 2 else b
            blocks = [tree, c]+[one]*(len(outer)-2)
            graphs.append((outer, blocks))
            tree = lex(outer, blocks)
        graphs.append((c, [c]*len(c)))
        for O, blocks in graphs:
            D, M, v = check_sub(O, blocks, q)
            assert free(D, q) and M.is_zero_matrix and v == 0
        for d in range(1, 8 if q == 3 else 5):
            D = interval(q*d+1, d)
            assert free(D, q) and comm(D, q)[1].is_zero_matrix
        print("tight products", q, len(graphs), "max ratio 0", flush=True)
        # Regression: nonzero products. The switched exterior has short cycles.
        W = interval(3*q+1, 3)
        W[0, 1] = W[5, 6] = 0
        W[0, 6] = W[5, 1] = 1
        assert not free(W, q)
        p, R = comm(W, q)
        a = max(range(len(W)), key=lambda i: R[i, i])
        assert R[a, a] > 0
        blocks = [one]*len(W)
        blocks[a] = W
        D, M, v = check_sub(W, blocks, q)
        old = max(R[int(i), int(j)] for j, i in zip(*np.nonzero(W)))
        assert v == old+R[a, a]
        print("excluded switch", q, a, R[a, a], old, v)


def paley(q):
    n = 43
    residues = sorted({i*i % n for i in range(1, n)})
    steps = []
    for a in residues:
        if free(circulant(n, steps+[a]), q):
            steps.append(a)
    return circulant(n, steps)


def orbit_certificate(A, q):
    """Sum each polynomial over rotations before checking coefficients."""
    from scipy.optimize import linprog
    n = len(A)
    assert (np.roll(A, (1, 1), axis=(0, 1)) == A).all() and free(A, q)
    m = 1+2*n
    I = np.eye(m, dtype=np.int64)
    e, x, y = I[:1], I[1:1+n], I[1+n:]
    s, f = A@x+y-e, gap(A)@x-q*(q-2)*A.T@y
    G = dict(e=e, x=x, y=y, s=s, f=f, t=e-x, d=e-y.sum(axis=0))
    # Each coefficient bin is ONE monomial orbit (unordered).
    idx = np.zeros((m, m), dtype=int)
    idx[0, 1:n+1] = 1
    idx[0, n+1:] = 2
    idx[:, 0] = idx[0]
    k = (np.arange(n)[None, :]-np.arange(n)[:, None]) % n
    D = np.minimum(k, (-k) % n)
    idx[1:n+1, 1:n+1] = 3+D
    idx[1:n+1, n+1:] = 4+n//2+k
    idx[n+1:, 1:n+1] = idx[1:n+1, n+1:].T
    idx[n+1:, n+1:] = 4+n//2+n+D
    def coeff(a, b):
        # Signed integer sums, including both orders of off-diagonals.
        z = np.zeros(int(idx.max())+1, dtype=np.int64)
        np.add.at(z, idx, np.outer(a, b))
        return z
    rows = []
    for t in ['es', 'ed', 'xd', 'yd', 'xs', 'ys', 'ts', 'yf', 'sd']:
        U, W = G[t[0]], G[t[1]]
        for b in (W if len(U) > 1 else W[:1]):
            rows.append(coeff(U[0], b))
    rows.append(coeff(x[0], e[0]-x[0]))
    for k in range(1, n//2+1):
        r = np.rint(100*np.cos(2*np.pi*k*np.arange(n)/n)).astype(np.int64)@x
        rows.append(coeff(r, r))
    rows.extend([coeff(x[0], f[0]), coeff(y[0], s[0])])
    V = np.stack(rows, axis=1)
    L = V.shape[1]-2
    scale = np.maximum(V.max(axis=0), 1)
    lp = linprog(np.r_[np.ones(L), 0., 0.], V/scale, -np.ones(len(V)),
                 bounds=[(0, None)]*L+[(None, None)]*2)
    assert lp.success, lp.message
    w = np.rint(10**10*lp.x/scale).astype(np.int64)
    assert min(w[:L]) >= 0
    assert sum(int(a)*abs(int(b)) for a, b in zip(abs(V).max(0), w)) < 2**63
    assert max(V@w) < 0
    return len(w), int(np.count_nonzero(w)), int(max(V@w))


def prove_cyclic():
    for name, q, A in named():
        if name in ('Z31', 'Z63extra', 'binary', 'Paley43'):
            print("orbit", name, q, orbit_certificate(A, q), flush=True)


def dense_squares():
    for m, expected in zip((6, 8, 10, 12, 14), (43, 118, 325, 655, 1128)):
        rng = np.random.default_rng(420+m)
        for _ in range(4000):
            X = rng.integers(0, 2, (m, m))
            Z = np.zeros_like(X)
            A = np.block([[Z, X], [1-X.T, Z]])
            if saturated(A, 3) and prime(A) and reach(A, 2*m-1).all():
                assert int(np.trace(np.linalg.matrix_power(A, 4))) == 4*expected
                yield 'overlap'+str(m), 3, A
                break
        else:
            raise AssertionError("missing square fixture")


def stationary(A, q, S):
    """Integer replay of a proposed (27) system, with deletion at every row."""
    assert is_pd(gap(A)+q*(q-2)*A[S].T@A[S])[0]
    h = q-2
    C = sp.Matrix(A)
    G = sp.Matrix(gap(A))
    D = sp.Matrix(A[S])
    H = G+q*h*D.T*D
    v = D.T*sp.ones(D.rows, 1)
    x = H.inv(method='DM')*(h*v)
    y = (sp.ones(len(A), 1)-q*C*x).applyfunc(lambda t: max(t, 0))
    assert min(x) > 0 and list(S) == [u <= 1 for u in q*C*x]
    Y = sum(y)
    assert G*x == h*C.T*y
    assert Y == D.rows-q*v.dot(x) == y.dot(y)+sp.Rational(q, h)*x.dot(G*x)
    assert 2*y.dot(G*x) == h*(Y**2-y.dot(y)-y.dot(G*y))
    assert x.dot(G*C*x) == h*y.dot(C*C*x)
    if free(A, q):
        assert C*C == (C*C).multiply_elementwise(C+G)
    for i in range(len(A)):
        keep = [j for j in range(len(A)) if j != i]
        z = x.extract(keep, [0])
        b = C.extract(keep, keep)
        u = (sp.ones(len(A)-1, 1)-q*b*z).applyfunc(lambda t: max(t, 0))
        val = u.dot(u)+sp.Rational(q, h)*z.dot(G.extract(keep, keep)*z)
        diff = sum(max(0, q*x[i]-max(0, q*(C*x)[j]-1))**2 for j in keep if A[j, i])
        assert val-Y == diff-y[i]**2
    return Y


def identities():
    for q in range(3, 7):
        for n in (q, q+1, q+2):
            A = interval(n)
            Y = stationary(A, q, np.ones(n, dtype=bool))
            assert Y == Q(n*(n-3), n-3+q*(q-2)) and (Y < 1) == (n == q)
    for m in (5, 10):
        A = crown(m)
        assert stationary(A, 3, np.ones(2*m, dtype=bool)) > 1
    print("stationary and deletion checks passed", flush=True)


def split_certificate(A, q, max_nodes=10000):
    """Binary split by the two complementary pairs.
    All pruning is by verified integer linear combinations.
    """
    from scipy.optimize import linprog
    n = len(A)
    I = np.eye(2*n+1, dtype=np.int64)
    e, t, y = I[0], I[1:n+1], I[n+1:]
    s = A@t+y-e
    f = gap(A)@t-q*(q-2)*A.T@y
    L = np.vstack([t, y, f, s, e-t, e-y.sum(0)])
    count = Counter()
    def node(rows):
        count['nodes'] += 1
        assert count['nodes'] <= max_nodes
        depth = len(rows)
        count['depth'] = max(count['depth'], depth)
        M = np.vstack([L, -L[list(rows)]])
        lp = linprog(np.ones(len(M)), M.T, -np.ones(len(e)))
        if lp.success:
            w = np.rint(lp.x*10**8).astype(np.int64)
            assert min(w) >= 0 and sum(map(int, w))*int(abs(M).max()) < 2**63
            assert max(w@M) < 0
            count['leaves'] += 1
            return
        # A feasible relaxation suggests a split, never justifies pruning.
        lp = linprog(y.sum(0)[1:], -M[:, 1:], M[:, 0])
        assert lp.success
        u = L@np.r_[1, lp.x]
        bad = u[:2*n]*u[2*n:4*n]
        i = int(bad.argmax())
        assert bad[i] > 1.e-9 and i not in rows and i+2*n not in rows
        count['t_f' if i < n else 'y_s'] += 1
        node(rows+(i,))
        node(rows+(i+2*n,))
    node(())
    return dict(count)


def splits():
    for name, q, A in [('base10', 3, base)]+controls()[7:10]+controls()[13:16]:
        assert free(A, q)
        print("split", name, split_certificate(A, q), flush=True)


def run():
    stress()
    barriers()
    identities()
    splits()
    prove_named()
    prove_cyclic()
    local_patterns()
    comm_tests()
    print("All Turn 14 checks passed.", flush=True)


if __name__ == "__main__":
    run()
