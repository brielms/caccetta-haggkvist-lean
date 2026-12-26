#!/usr/bin/env python3
"""Exact, dependency-free finite checks for DATG 47. Run with -B -W error."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from collections import deque
from resource import getrusage, RUSAGE_SELF


def zero(n, m=None):
    return [[0] * (n if m is None else m) for _ in range(n)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(A):
    return list(map(list, zip(*A)))


def mv(A, x):
    return [sum(v*t for v, t in zip(r, x)) for r in A]


def mm(A, B):
    C = zero(len(A), len(B[0]))
    rows = [[(j, u) for j, u in enumerate(b) if u] for b in B]
    for c, a in zip(C, A):
        for t, b in zip(a, rows):
            if t:
                for j, u in b:
                    c[j] += t*u
    return C


def plus(A, B, t=1):
    return [[a+t*b for a, b in zip(r, s)] for r, s in zip(A, B)]


def score(A, q):
    return plus(eye(len(A)), A, q)


def interval(q, d):
    n = q*d + 1
    return [[int(1 <= (j-i) % n <= d) for j in range(n)] for i in range(n)]


def cycle(g):
    return interval(g-1, 1)


def sub(G, H):
    V = [(i, a) for i, h in enumerate(H) for a in range(len(h))]
    return [[H[i][a][b] if i == j else G[i][j] for j, b in V] for i, a in V]


def edges(A):
    return [(i, j) for i, r in enumerate(A) for j, a in enumerate(r) if a]


def paths(A):
    n = len(A)
    D = []
    for x in range(n):
        d = [n+1]*n
        d[x] = 0
        queue = deque([x])
        while queue:
            u = queue.popleft()
            for v, b in enumerate(A[u]):
                if b and d[v] > d[u]+1:
                    d[v] = d[u]+1
                    queue.append(v)
        D.append(d)
    return D


def strong_free(A, q):
    D = paths(A)
    assert max(map(max, D)) < len(A)
    assert all(D[j][i] >= q for i, j in edges(A))


def lap(A):
    L = plus(A, tr(A))
    return [[sum(r) if i == j else -v for j, v in enumerate(r)] for i, r in enumerate(L)]


def moment_poly(B):
    """Traces 1..n, descending monic coefficients by Newton identities."""
    n = len(B)
    P = eye(n)
    c, s = [1], [n]
    for k in range(1, n+1):
        P = mm(B, P)
        s.append(sum(P[i][i] for i in range(n)))
        t = -sum(c[k-j]*s[j] for j in range(1, k+1))
        assert t % k == 0
        c.append(t//k)
    return s, c


def spectral(A, q, kind):
    n = len(A)
    if kind == "B":
        T, b = lap(A), len(edges(A))
    else:
        X, b = (A if kind == "A" else score(A, q)), n
        T = mm(tr(X), X)
    s, c = moment_poly(T)
    poly = [0]*(n+b+1)
    for j, v in enumerate(c):
        if 2*j <= n+b:
            poly[2*j] = v
        else:
            assert not v
    return [n+b] + [2*t for t in s[1:]], poly


def convolution(x, y):
    z = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a*b
    return z


def eliminate(A):
    """Determinant and inverse when nonsingular."""
    n = len(A)
    B = [list(map(F, r+s)) for r, s in zip(A, eye(n))]
    v = 1
    for i in range(n):
        j = next((k for k in range(i, n) if B[k][i]), None)
        if j is None:
            return 0, None
        if i != j:
            B[i], B[j] = B[j], B[i]
            v = -v
        v *= B[i][i]
        r = B[i] = [x/B[i][i] for x in B[i]]
        for j, s in enumerate(B):
            if i != j and s[i]:
                B[j] = [a-s[i]*b for a, b in zip(s, r)]
    return v, [r[n:] for r in B]


def herm(X):
    n = len(X)
    return [[0]*n+r for r in tr(X)] + [r+[0]*n for r in X]


def check_fourier(q, d):
    A = interval(q, d)
    n = len(A)
    strong_free(A, q)
    for kind in ("A", "M", "B"):
        moments, poly = spectral(A, q, kind)
        u = [0]*n
        if kind == "B":
            u[0] = 2*d
            for j in range(1, d+1):
                u[j] = u[-j] = -1
        else:
            b = [int(kind == "M")] + [q if kind == "M" else 1]*d
            for i, a in enumerate(b):
                for j, v in enumerate(b):
                    u[(i-j) % n] += a*v
        z = [1] + [0]*(n-1)
        for m in moments[1:]:
            z = [sum(z[(i-j) % n]*v for j, v in enumerate(u)) for i in range(n)]
            assert m == 2*n*z[0]
        assert len(poly) == moments[0]+1
        if kind == "M":
            assert poly[-1] % q != 0
    M = score(A, q)
    assert mv(M, [F(1, n)]*n) == mv(tr(M), [F(1, n)]*n) == [1]*n


def check_sub(q):
    l = q+1
    G = cycle(l)
    H = [cycle(l), zero(2)] + [zero(1) for _ in range(q-1)]
    X = sub(G, H)
    strong_free(X, q)
    sizes = list(map(len, H))
    for kind in ("A", "M", "B"):
        p = [1]
        C, Ct = zero(l), zero(l)
        for i, h in enumerate(H):
            k = len(h)
            t = sum((G[i][j]+G[j][i])*sizes[j] for j in range(l))
            if kind == "B":
                B = plus(lap(h), eye(k), t)
                a = C[i][i] = t
            else:
                U = h if kind == "A" else score(h, q)
                B = mm(tr(U), U)
                C[i][i] = Ct[i][i] = sum(U[0])
                a = C[i][i]**2
            for j in range(l):
                if kind == "B":
                    C[i][j] -= (G[i][j]+G[j][i])*sizes[j]
                else:
                    scale = q if kind == "M" else 1
                    C[i][j] += scale*G[i][j]*sizes[j]
                    Ct[i][j] += scale*G[j][i]*sizes[j]
            c = moment_poly(B)[1]
            b = [1]
            for v in c[1:]:
                b.append(v+a*b[-1])
            assert b.pop() == 0
            p = convolution(p, b)
        p = convolution(p, moment_poly(C if kind == "B" else mm(Ct, C))[1])
        pol = spectral(X, q, kind)[1]
        assert pol[::2] == (p+[0]*len(pol))[:len(pol[::2])]
    # Nonregular child and two evaluations of the determinant lemma.
    H[1] = [[0, 1], [0, 0]]
    X = sub(G, H)
    n = len(X)
    P = [eye(l)[i] for i, h in enumerate(H) for _ in h]
    Z = zero(n, l)
    W = [r+s for r, s in zip(P, Z)] + [r+s for r, s in zip(Z, P)]
    for a in (1, q):
        Y = X if a == 1 else score(X, q)
        C = herm([[a*v for v in r] for r in G])
        B = sub(zero(l), H)
        D0 = herm(B if a == 1 else score(B, q))
        assert plus(D0, mm(mm(W, C), tr(W))) == herm(Y)
        for t in (2*q+3, -3*q-5):
            tI = [[t*v for v in r] for r in eye(2*n)]
            v, R = eliminate(plus(tI, D0, -1))
            U = mm(tr(W), mm(R, W))
            lhs = eliminate(plus(tI, herm(Y), -1))[0]
            assert lhs == v*eliminate(plus(eye(2*l), mm(C, U), -1))[0]


def add(v, i, a):
    if a:
        v[i] = v.get(i, 0)+a
        if not v[i]:
            del v[i]


def pivot(basis, v):
    """Sparse fraction-free column elimination over Q, with primitive pivots."""
    v = v.copy()
    while v:
        i = min(v)
        if i not in basis:
            g = gcd(*v.values())
            basis[i] = {j: a//g for j, a in v.items()}
            return True
        w = basis[i]
        a, b = v[i], w[i]
        g = gcd(a, b)
        a, b = a//g, b//g
        if b != 1:
            v = {j: t*b for j, t in v.items()}
        for j, t in w.items():
            add(v, j, -a*t)
    return False


def lift(A, kind):
    n = len(A)
    E = edges(A)
    if kind == "A":
        labels = list(range(n))*2
        links = [(i, n+j) for i, j in E]
    else:
        labels = list(range(n))+[i for i, j in E]
        links = [(n+k, j) for k, (i, j) in enumerate(E)]
    S = [[] for _ in labels]
    for i, j in links:
        S[i].append(j)
        S[j].append(i)
    return labels, S


def calculus(A, kind, top):
    """Joint images of pi and its internal insertions, separated by endpoints."""
    label, S = lift(A, kind)
    h = len(S)
    offset = h*h
    state = {}
    for i, x in enumerate(label):
        state.setdefault((x, x), {0: {}})[0][i*h+i] = 1
    raw, junk, diff = [], [0], [0]
    for k in range(top+1):
        nxt, raw_basis, d_basis = {}, {}, {}
        sign = (-1)**(k+1)
        for (x, y), basis in state.items():
            for col in basis.values():
                out, deriv, rc = {}, {}, {}
                for index, a in col.items():
                    i, j = divmod(index % offset, h)
                    if index < offset:
                        rc[index] = a
                        for u in S[i]:
                            add(deriv, u*h+j, a)
                        for u in S[j]:
                            add(deriv, i*h+u, sign*a)
                            add(out.setdefault(label[u], {}), i*h+u, a)
                            for v in S[u]:
                                if label[v] != y:
                                    add(out.setdefault(label[v], {}), offset+i*h+v, sign*a)
                    else:
                        add(deriv, i*h+j, a)
                        for u in S[j]:
                            add(out.setdefault(label[u], {}), offset+i*h+u, a)
                pivot(raw_basis, rc)
                pivot(d_basis, deriv)
                for z, v in out.items():
                    pivot(nxt.setdefault((x, z), {}), v)
        raw.append(len(raw_basis))
        junk.append(sum(map(len, state.values()))-len(raw_basis))
        diff.append(len(d_basis)-junk[-1])
        state = nxt
    a = [r-j for r, j in zip(raw, junk)]
    betti = [v-diff[k]-diff[k+1] for k, v in enumerate(a)]
    assert all(t >= 0 for t in betti)
    return raw, junk[:-1], a, diff[:-1], betti


def direct_words(A, kind, top):
    """Independent normalized universal forms, inserting one label in every gap."""
    label, S = lift(A, kind)
    n, h = len(A), len(label)
    def unit(word):
        paths_now = [(i, i) for i, x in enumerate(label) if x == word[0]]
        for x in word[1:]:
            paths_now = [(i, v) for i, j in paths_now for v in S[j] if label[v] == x]
        r = {}
        for i, j in paths_now:
            add(r, i*h+j, 1)
        return r
    raw, junk, diff = [], [0], [0]
    for k in range(top+1):
        R, T, D = {}, {}, {}
        for w in product(range(n), repeat=k+1):
            if any(a == b for a, b in zip(w, w[1:])):
                continue
            r, d = unit(w), {}
            for i in range(k+2):
                for x in range(n):
                    if (i and x == w[i-1]) or (i <= k and x == w[i]):
                        continue
                    for j, v in unit(w[:i]+(x,)+w[i:]).items():
                        add(d, j, (-1)**i*v)
            pivot(R, r)
            pivot(D, d)
            pivot(T, {**r, **{h*h+i: v for i, v in d.items()}})
        raw.append(len(R))
        junk.append(len(T)-len(R))
        diff.append(len(D)-junk[-1])
    a = [r-j for r, j in zip(raw, junk)]
    return raw, junk[:-1], a, diff[:-1], [v-diff[k]-diff[k+1] for k, v in enumerate(a)]


def check_incidence(A, top=5):
    n, m = len(A), len(edges(A))
    P = [set(i for i, t in enumerate(row) if t) for row in tr(A)]
    t = sum(len(p) == 1 for p in P)
    even = sum(1+len(p)**2 for p in P if p)
    def adjacent(i, j):
        return A[i][j] or A[j][i]
    rho, garbage = {}, 0
    def edge(c, i, j, a):
        add(c, min(i, j)*n+max(i, j), a if i < j else -a)
    for x in range(n):
        for y in range(x):
            heads = [j for j, p in enumerate(P) if {x, y} <= p]
            if heads and not adjacent(x, y):
                garbage += 2
            for j in heads:
                c = {}
                edge(c, x, j, 1)
                edge(c, j, y, 1)
                if adjacent(x, y):
                    edge(c, y, x, 1)
                else:
                    edge(c, y, heads[0], 1)
                    edge(c, heads[0], x, 1)
                pivot(rho, c)
    raw, junk, a, ranks, betti = calculus(A, "B", top)
    assert raw == [n]+[2*m if k % 2 else even for k in range(1, top+1)]
    assert junk[2] == garbage and a[3:] == [2*t]*(top-2)
    assert ranks[2:] == [m+len(rho)]+[t]*(top-2)
    assert not any(betti[3:])
    return betti


def check_forms(q, d):
    A = interval(q, d)
    n = len(A)
    raw, junk, a, ranks, betti = calculus(A, "A", 5)
    assert raw[1:] == [2*n*min(n, 1+k*(d-1)) for k in range(1, 6)]
    assert junk[2] == 0 and betti[:2] == [1, 1]
    b = check_incidence(A)
    assert b[:2] == [1, 1]
    if d == 1:
        assert a == raw and ranks == [0, n-1]+[n]*4 and b == betti
    else:
        h = 5-2*int(n == 2*d+1 and d >= 4)
        K = 2*n if d == 2 else n+int(d == 3 and n % 2 == 0)
        assert a == [n, 2*n*d, 2*n*(2*d-1), h*n, 2*n*(d == 2), 0], (q, d, a)
        assert ranks == [0, n-1, 2*n*d-n, h*n-K, (2*n-1)*(d == 2), 0], (q, d, ranks)
        assert b[2] == n*(d*d-2*d+2)


def psd(B):
    """Exact Schur tests, including zero pivots."""
    Q = [list(map(F, r)) for r in B]
    for i, r in enumerate(Q):
        if r[i] < 0:
            return False
        if not r[i]:
            if any(r[i+1:]):
                return False
            continue
        for j in range(i+1, len(Q)):
            if Q[j][i]:
                t = Q[j][i]/r[i]
                for k in range(i+1, len(Q)):
                    Q[j][k] -= t*r[k]
    return True


def norm_bound(C, square=1):
    B = mm(tr(C), C)
    return psd(plus([[square*x for x in r] for r in eye(len(B))], B, -1))


def metric_lp(A):
    """All point pairs. A shortest unit flow and a feasible potential of equal cost."""
    D = paths(A)
    for i, f in enumerate(D):
        assert max(f) < len(A) and f[i] == 0
        assert all(f[v]-f[u] <= 1 for u, v in edges(A))
        for j in range(len(A)):
            x, flow = i, [0]*len(A)
            for _ in range(f[j]):
                v = next(v for v, a in enumerate(A[x]) if a and D[v][j]+1 == D[x][j])
                flow[x] -= 1
                flow[v] += 1
                x = v
            assert x == j and flow == [int(k == j)-int(k == i) for k in range(len(A))]
    return D


def dual_distance(A, f, x, y, kind, atoms):
    """Certificate (10). Give Y as a positive sum of rank-one matrices.
    Each atom is (cost, left unit vector, right unit vector) in sparse form.
    For incidence the row keys are arcs. For adjacency they are tails.
    """
    n = len(A)
    C = [[a*(f[j]-f[i]) for j, a in enumerate(r)] for i, r in enumerate(A)]
    if kind == "A":
        assert norm_bound(C)
    else:
        assert max(sum(t*t for t in r) for r in tr(C)) <= 1
    divergence = [0]*n
    total = 0
    for cost, left, right in atoms:
        assert sum(v*v for v in left.values()) == sum(v*v for v in right.values()) == 1
        assert cost >= 0
        total += cost
        for i, j in edges(A):
            t = cost*left.get(i if kind == "A" else (i, j), 0)*right.get(j, 0)
            divergence[i] -= t
            divergence[j] += t
    assert divergence == [int(i == y)-int(i == x) for i in range(n)]
    assert f[y]-f[x] == total
    return total


def check_distances(q):
    g = q+1
    for d in (1, 2, 5):
        A = interval(q, d)
        n = len(A)
        U = plus(A, tr(A))
        D, W = metric_lp(A), metric_lp(U)
        assert D[0] == [(t+d-1)//d for t in range(n)]
        assert W[0] == [(min(t, n-t)+d-1)//d for t in range(n)]
        if d == 1:
            for f in (D[0], W[0]):
                C = [[max(f[j]-f[i], 0) if a else 0 for j, a in enumerate(r)]
                     for i, r in enumerate(A)]
                if f == W[0]:
                    C = [[a*(f[j]-f[i]) for j, a in enumerate(r)] for i, r in enumerate(A)]
                assert norm_bound(C) and max(mv(tr([[a*a for a in r] for r in C]), [1]*n)) == 1
        if d == 2:
            # Unit separation. The 2-by-2 block is optimal by averaging it
            # with its reflected transpose. Its top squared singular value
            # is the root > 1 of 16X^2 - 24X + 1. The rest has norm <= 1.
            f = [F(1, 2)]*n
            f[0], f[2] = 0, 1
            C = [[a*(f[j]-f[i]) for j, a in enumerate(r)] for i, r in enumerate(A)]
            B = [r[1:3] for r in C[:2]]
            assert B == [[F(1, 2), 1], [0, F(1, 2)]]
            assert tr(B)[::-1] == [r[::-1] for r in B]
            T = mm(tr(B), B)
            assert T[0][0]+T[1][1] == F(3, 2) and eliminate(T)[0] == F(1, 16)
            assert 16-24+1 < 0 < 16*4-24*2+1
            for i in (0, 1):
                C[i][1:3] = [0, 0]
            assert not any(C[0]+C[1]+tr(C)[1]+tr(C)[2]) and norm_bound(C)
    # Eikonal recurrence, all targets, including a nontrivial radical-free case.
    A = interval(q, 4)
    # The first two full fronts cost 1 and 1/2. Later times are not assumed rational.
    f = [F(0)]+[F(1)]*4+[F(3, 2)]*(len(A)-5)
    loads = [sum(max(0, f[j]-f[i])**2 for i, t in enumerate(r) if t)
             for j, r in enumerate(tr(A))]
    assert max(loads) == loads[5] == 1 and loads[1:5] == [1]*4
    assert adjacent_root(g, 2) == (1,)
    assert len(adjacent_root(g, g+6)) == 5
    for m in (4, 9):
        root = 2 if m == 4 else 3
        check_blowup(g, m, root)


def check_blowup(g, m, root):
    """Primal potentials and sharp mean/column tests on independent fibers."""
    X = sub(cycle(g), [zero(m)]*g)
    D = metric_lp(X)
    assert all(D[0][v] == (v//m or g) for v in range(1, len(X)))
    p = F(1, root)
    a = 2*p
    s = F(3*m-4, m*root)
    assert s*s+(m-1)*(s-a)**2 == 1 and s >= a
    for t in range(1, g//2+1):
        # Incidence, first mean gain s then t-1 gains p.
        dist = s+(t-1)*p
        f = [[a/2]*m for _ in range(g)]
        f[0] = [0]+[a]*(m-1)
        if t == 1:
            f[t] = [s]+[a/2]*(m-1)
        else:
            f[t] = [dist]+[dist-a]*(m-1)
            for k in range(1, t):
                f[k] = [s+(k-1)*p]*m
            for k in range(1, g-t):
                f[g-k] = [min(k, t-1)*p]*m
        assert max(sum((x-y)**2 for x in f[i-1]) for i in range(g) for y in f[i]) == 1
        assert f[t][0]-f[0][0] == dist
        if t >= 2:
            # Adjacency. Check each rectangular block, including reverse wrap.
            dist = 2*p+F(t-2, m)
            f = [[0]*m for _ in range(g)]
            f[0] = [0]+[p]*(m-1)
            f[t] = [dist]+[dist-p]*(m-1)
            for k in range(1, t):
                f[k] = [p+F(k-1, m)]*m
            for k in range(1, g-t):
                f[g-k] = [p+F(min(k-1, t-2), m)]*m
            for i in range(g):
                C = [[y-x for y in f[i]] for x in f[i-1]]
                assert norm_bound(C)
            assert dist == sum([p]+[F(1, m)]*(t-2)+[p])
    # Full rational optimality certificates, factored as PSD atoms in (10).
    if g >= 4:
        f = [p]*len(X)
        f[0], f[2*m] = 0, 2*p
        uniform = {j: p for j in range(m, 2*m)}
        atoms = [(p, {0: 1}, uniform), (p, uniform, {2*m: 1})]
        assert dual_distance(X, f, 0, 2*m, "A", atoms) == 2*p
    # Incoming stars at a common predecessor layer certify the twin optimum.
    f = [0]*len(X)
    f[0], f[1] = -p, p
    atoms = [(p, {(i, j): sign*p for i in range(len(X)-m, len(X))}, {j: 1})
             for j, sign in ((0, -1), (1, 1))]
    assert dual_distance(X, f, 0, 1, "B", atoms) == 2*p
    # One-sided incidence. Each step is witnessed by a tight head constraint.
    arrival = [0]+[1+(g-1)*p]*(m-1)
    for i in range(1, g):
        arrival.extend([1+(i-1)*p]*m)
    for j, row in enumerate(tr(X)):
        assert sum(max(0, arrival[j]-arrival[i])**2 for i, u in enumerate(row) if u) == (j != 0)
    # Positive adjacency for every nonadjacent forward separation, including twins.
    for length in range(2, g+1):
        dist = 2*p+F(length-2, m)
        f = [[p]*m for _ in range(g)]
        f[0][0] = 0
        if length == g:
            f[0][1] = dist
        else:
            f[length] = [dist]+[dist-p]*(m-1)
        for k in range(1, length):
            f[k] = [p+F(k-1, m)]*m
        for i in range(g):
            C = [[max(0, y-x) for y in f[i]] for x in f[i-1]]
            assert norm_bound(C)
        assert sum([p]+[F(1, m)]*(length-2)+[p]) == dist
    # Same-fiber twins, normalized to separation 2. The two blocks are disjoint.
    f = [1, -1]+[0]*(m-2)
    C = [f]*m
    assert norm_bound(C, 2*m) and sum(map(sum, mm(C, tr(C)))) == 2*m*m
    assert max(sum(u*u for u in f), m) == m
    # Complete-join adjacent formula at square m-1. Dual is a 2x2 nuclear test.
    m = root*root+1
    s = F(2*root, m)
    a = F(1, root)
    x, y = [0]+[a]*(m-1), [s]+[s-a]*(m-1)
    for left, right in ((x, y), (y, [s/2]*m), ([s/2]*m, x)):
        assert norm_bound([[v-u for v in right] for u in left])
    assert F(1+root, m)-F(1-root, m) == s


def adjacent_root(g, m):
    """Exact root specification for (18), using a quadratic extension for B."""
    # B = b + sqrt(c). A tuple represents u + v*sqrt(c), no numerical roots.
    b, c = F(g-3, m), F(4, m*(m-1))
    if b >= 1 or (1-b)**2 <= c:
        return (1,)
    def mul(x, y):
        return (x[0]*y[0]+c*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
    def sign(x):
        u, v = x
        if not u or not v or (u > 0) == (v > 0):
            return (u+v > 0)-(u+v < 0)
        z = u*u-c*v*v
        return ((z > 0)-(z < 0))*(1 if u > 0 else -1)
    # The determinant of I minus the compressed central block changes sign
    # on [B,1]. Its derivative is strictly negative there.
    B, one = (b, 1), (F(1), 0)
    def determinant(t):
        a = (t[0]-b, t[1]-1)
        u, v = mul(a, a)
        return (1-t[0]-(m-1)*u/4, -t[1]-(m-1)*v/4)
    assert sign(determinant(B)) == 1 and sign(determinant(one)) == -1
    # The two outer blocks have squared norm m(m-1)c/4. Each middle
    # block rises by 1/m. Their rises sum to exactly B.
    assert m*(m-1)*c == 4 and m*b == g-3
    return (b, c, m, B, one)


def check_hub(q):
    """Prime hub family. Return the exact game value by matching certificates."""

    assert q >= 2
    Q = q + 1
    K = 4 * Q**2
    L = 2*K//(q-1)
    n = K+L
    assert 8*Q <= L <= 2*K and (q-1)*L > K
    w, b = n - 2, n - 2 - q
    V = range(n)
    out = [{(i + 1) % n} for i in V]
    for i in range(K, n - 1):
        out[i].add(0)
    out[w].add(b)
    inc = [set() for _ in V]
    for i in V:
        for j in out[i]:
            inc[j].add(i)
    assert len(inc[0]) == L and len(out[0]) == 1 and 1 + q*L > n
    assert all((i + 1) % n in out[i] for i in V)
    # Every cycle uses a backward arc. Test the shortest return at each head.
    assert {j for i in V for j in out[i] if j <= i} == {0, b}
    for root, expected in ((0, K + 1), (b, q + 1)):
        dist = {root: 0}
        queue = [root]
        for i in queue:
            for j in out[i]:
                if j not in dist:
                    queue.append(j)
                    dist[j] = dist[i] + 1
        assert len(dist) == n
        assert 1 + min(dist[i] for i in inc[root]) == expected > q
    # Module argument at all sizes, then exhaustive pair closures at small n.
    assert all(out[j - 1] - {0} == {j} for j in range(1, n - 1))
    assert out[0] == {1} and out[n - 1] == {0}
    if n <= 120:
        om = [sum(1 << j for j in s) for s in out]
        im = [sum(1 << j for j in s) for s in inc]
        full = (1 << n) - 1
        for i in V:
            diff = [(om[i] ^ om[k]) | (im[i] ^ im[k]) for k in V]
            for j in range(i + 1, n):
                pending = 1 << j
                seen = (1 << i) | pending
                while pending and seen != full:
                    bit = pending & -pending
                    new = diff[bit.bit_length() - 1] & ~seen
                    pending = (pending ^ bit) | new
                    seen |= new
                assert seen == full

    def score(vector, adjacency):
        return [vector[i] + q*sum(vector[j] for j in adjacency[i]) for i in V]

    def gram(vector):
        return score(score(vector, inc), out)

    # Dual cover and packing.
    terms = [F(1, q)]
    for _ in range(K):
        terms.append((1 - terms[-1]) / q)
    x = terms + [0]*(n - K - 1)
    y = terms[K - 1::-1] + [0]*(n - K - 1) + [terms[K]]
    cover, pack = score(x, out), score(y, inc)
    assert min(cover) == max(pack) == 1
    assert all(v == 1 for v in cover[:K] + pack[:K + 1])
    assert min(x) == min(y) == 0 and sum(x) == sum(y) > 1
    value = 1 / sum(x)

    # One-sided commutator: the drop matrix is a weighted partial permutation.
    a = [F(1, L)] + [max(F(1, L), min(F(1), F(K-i, 2*Q))) for i in range(1, n)]
    drops = [(i, j, a[i] - a[j]) for i in V for j in out[i] if a[i] > a[j]]
    assert len({i for i, _, _ in drops}) == len({j for _, j, _ in drops}) == len(drops)
    rho = max(v for _, _, v in drops)
    assert rho == F(1, 2*Q)
    N = sum(t*t for t in a)
    bound = [a[j]**2 + q*len(inc[j])*(a[j] + rho)**2 for j in V]
    loads = score([t*t for t in a], inc)
    assert all(loads[j] <= bound[j] for j in V)
    assert max(bound) <= 1 + 8*q < K - 2*Q <= N and value*N <= max(bound)

    # Degree-one marked score action, independently reconstructed from moments.
    H = 1 + q*L
    h, delta = q*H, q*(Q + q)
    g = h + delta
    t = Q**2 + g
    powers = [[1]*n]
    for _ in range(3):
        powers.append(gram(powers[-1]))
    moments = [sum(vec) for vec in powers]
    m0, m1, m2, m3 = moments
    assert max(powers[1]) == t and min(powers[1]) == Q**2
    assert powers[1][0] == H + q*Q
    assert [powers[1][i] for i in (b - 1, b, w, n - 1)] == [
        Q**2 + h + q**2, Q**2 + h + q, t, Q + h]
    y = [t - v for v in powers[1]]
    assert min(y) == 0 and max(y) == g and max(y[K:]) <= 3*q*Q
    assert y[1:K] == [g]*(K - 1)
    z = score(y, inc)
    assert z[0] <= 4*Q*g and z[b] <= 2*Q*g
    assert all(z[j] <= Q*g for j in V if j not in (0, b))
    S, B, C = sum(y), sum(z), sum(v*v for v in z)
    assert S == t*m0 - m1 and C == t*t*m1 - 2*t*m2 + m3
    assert C <= (3*K + 19)*Q**2*g**2 < (K - 1)**2*g**2 <= S*S
    assert (n*max(z) - B)**2 <= (n - 1)*(n*C - B*B) < (n*S - B)**2
    assert value*S <= max(z)
    # The normalized degree-one optimum without the sign constraint.
    det = m1*m3 - m2*m2
    u0, u1 = m3*m0 - m2*m1, m1*m1 - m2*m0
    den = m0*u0 + m1*u1
    assert det > 0 and den > 0
    opt = [F(u0 + u1*v, den) for v in powers[1]]
    assert sum(opt) == 1
    assert sum(v*v for v in score(opt, inc)) == F(det, den) <= F(C, S*S)

    # Junk corners in the original graph, localized afterwards.
    U = set(range(1, K))
    for common_tails in (False, True):
        probabilities = [0]*n
        for i in U:
            adj = out[i] | inc[i]
            for j in out[i]:
                adj.update(inc[j])
            if common_tails:
                for j in inc[i]:
                    adj.update(out[j])
            local = (adj & U) - {i}
            assert local == {i - 1, i + 1} & U
            probabilities[i] = F(1, 1 + len(local))
        assert sum(probabilities) >= F(K - 1, 3) > q
        assert value*sum(probabilities) <= max(score(probabilities, inc)) <= q

    # Incidence H^1 via an independent wedge basis (Theorem 3).
    relations = {}
    num_edges = sum(map(len, out))
    missing = 0
    for i in V:
        for j in range(i):
            shared = out[i] & out[j]
            if not shared:
                continue
            adjacent = j in out[i] or i in out[j]
            missing += 2*int(not adjacent)
            first = min(shared)
            for v in shared:
                walk = [i, v, j, i] if adjacent else [i, v, j, first, i]
                col = {}
                for u, z in zip(walk, walk[1:]):
                    add(col, n*min(u, z)+max(u, z), 1 if u < z else -1)
                assert 1 not in col
                pivot(relations, col)
    assert num_edges == n+L and len(relations) == L
    b1 = num_edges-n+1-len(relations)
    budget = 3*n-2+2*b1+sum(len(p)*(len(p)-1) for p in inc)
    assert b1 == 1 and budget == L*L+3*K+2*L+2
    assert n+2*num_edges+missing <= budget and q*budget < n*n
    # Pure trace test, computing both fourth moments from sparse Gram entries.
    S4 = M4 = triangles = 0
    for i in V:
        for j in V:
            c = len(out[i] & out[j])
            S4 += c*c
            M4 += (int(i == j)+q*((i in out[j])+(j in out[i]))+q*q*c)**2
            if j in out[i]:
                triangles += c
    assert triangles >= L
    assert S4 == n+3*L+2+L*(L-1)+6
    assert M4 == n+4*q*q*num_edges+4*q**3*triangles+q**4*S4
    trace_bound = n+2*num_edges+S4-(num_edges**2+n-1)//n-2*triangles
    assert n+2*num_edges+missing <= trace_bound <= L*L+3*K+5*L+8
    assert q*trace_bound < n*n
    # Disjoint consecutive pairs exclude a nonnegative full inverse.
    for i in (K, K + 2):
        assert i + 1 < b and inc[i + 1] == {i} and {i, i + 1} <= inc[0]
    # Sum the GLMY triangles with apex zero, checking their full arc boundary.
    boundary = {}
    cycle = {(i, i + 1) for i in range(b, w)} | {(w, b)}
    for i, j in cycle:
        assert {j, 0} <= out[i] and 0 in out[j]
        for edge, sign in (((j, 0), 1), ((i, 0), -1), ((i, j), 1)):
            boundary[edge] = boundary.get(edge, 0) + sign
    assert {e: v for e, v in boundary.items() if v} == dict.fromkeys(cycle, 1)
    return value


def check_blindness():
    """Check both labeled switches. Return the two q=2 adjacency matrices."""

    def inverse_row(n, q):
        # Solve (I+qB)^t z=e_0 on the circulant core.
        rows = [[F((i == j) + q * ((i-j) % n in (1, 2)))
                 for j in range(n)] + [F(i == 0)] for i in range(n)]
        for i in range(n):
            k = next(k for k in range(i, n) if rows[k][i])
            rows[k], rows[i] = rows[i], rows[k]
            rows[i] = [x / rows[i][i] for x in rows[i]]
            for j in range(n):
                if j != i and rows[j][i]:
                    rows[j] = [x - rows[j][i]*y for x, y in zip(rows[j], rows[i])]
        return [r[-1] for r in rows]

    def child(n, switch):
        h = 2*n+8
        C, S = set(range(n)), set(range(n, n+4))
        K = [set() for _ in range(h)]
        for j in C:
            K[j] = {(j+1) % n, (j+2) % n}
            K[n+4+j] = (C - {j}) | S
        K[2*n+4] = C
        for s in S:
            K[s] = {1, 2}
        for i, z in enumerate((0, 3, 4), 1):
            pair = {n, n+i}
            if switch:
                pair = S - pair
            for s in pair:
                K[s].add(z)
            K[2*n+4+i] = C | (S - pair)
        return K

    def relations(O, I, x, y, co, ci):
        # The two coordinates are [T_x,H_y], [H_x,T_y].
        for p in O[x] & I[y]:
            yield ci[p][y]-co[x][p], 0
        for p in I[x] & O[y]:
            yield 0, co[p][y]-ci[x][p]
        mids = O[x] & O[y]
        if mids:
            z = next(iter(mids))
            for p in mids:
                yield ci[p][y]-ci[z][y], ci[x][z]-ci[x][p]
        mids = I[x] & I[y]
        if mids:
            z = next(iter(mids))
            for p in mids:
                yield co[x][z]-co[x][p], co[p][y]-co[z][y]
        for p in (O[x] | I[x]) - (O[y] | I[y] | {y}):
            yield (ci[p][y], 0) if p in O[x] else (0, co[p][y])
        for p in (O[y] | I[y]) - (O[x] | I[x] | {x}):
            yield (0, ci[x][p]) if p in O[y] else (co[x][p], 0)

    def geometry(q, n, h, O, I):
        g, r, N = q+1, n+4, len(O)
        V = range(N)
        assert min(map(len, O)) > h == min(map(len, I))
        for x in V:
            seen = front = {x}
            for k in range(1, g+1):
                front = set().union(*(O[p] for p in front))
                if k <= q:
                    assert x not in front
                seen = seen | front
            assert len(seen) == N
            for y in O[x]:
                assert I[y] - (O[x] | I[x] | {x})  # incidence J^3
        co = [[len(O[x] & O[y]) for y in V] for x in V]
        ci = [[len(I[x] & I[y]) for y in V] for x in V]
        R2 = J2 = R3 = J3 = 0
        for x in V:
            for y in V:
                i, j = x//h, y//h
                assert bool(co[x][y]) == ((i-j) % g in (0, 1, g-1))
                assert bool(ci[x][y]) == (i == j or ((j-i) % g == 1 and x%h < r)
                                          or ((i-j) % g == 1 and y%h < r))
                R2 += bool(co[x][y]) + bool(ci[x][y])
                if x != y and y not in O[x] | I[x]:
                    assert bool(co[x][y]) == bool(ci[x][y]) == (i == j)
                    J2 += bool(co[x][y])
                rep = (any(ci[p][y] for p in O[x]) + any(co[p][y] for p in I[x]))
                rank = 0
                for u, v in relations(O, I, x, y, co, ci):
                    if u or v:
                        if not rank:
                            rank, a, b = 1, u, v
                        elif a*v != b*u:
                            rank = 2
                            break
                expect = int(x == y) + int(3 % g != 0 and (
                    ((i-j) % g == 1 and y%h < r) or ((j-i) % g == 1 and x%h < r)))
                assert rep-rank == expect
                R3 += rep
                J3 += rank
        assert R3-J3 == N + 2*g*h*r*(3 % g != 0)
        return sum(map(len, O)), sum(len(z)**2 for z in I), R2, J2, R3, J3

    pair = []
    for q in (2, 5):
        n, g = 2*q+1, q+1
        h, N = 2*n+8, g*(2*n+8)
        z = inverse_row(n, q)
        a = [int(i == 0)-z[i] for i in range(n)]
        j = a.index(max(a))
        t = 1 / (n*a[j])
        data = []
        for switch in (False, True):
            K = child(n, switch)
            O = [{(x//h)*h+p for p in K[x%h]} |
                 set(range(((x//h+1) % g)*h, ((x//h+1) % g+1)*h)) for x in range(N)]
            I = [set() for _ in range(N)]
            for x in range(N):
                for y in O[x]:
                    I[y].add(x)
            data.append((O, I, geometry(q, n, h, O, I)))
            if q == 2:
                pair.append([[int(y in row) for y in range(N)] for row in O])
            s = t if switch else F(0)
            mass = 1+s/n
            x = [F(1, n)+s*z[(j-i) % n] for i in range(n)] + [F(0)]*(h-n)
            y = [F(1, n)-s*a[i] for i in range(n)] + [s] + [F(0)]*(h-n-1)
            assert min(x+y) >= 0 and sum(x) == sum(y) == mass
            x = [u/(mass*g) for u in x]*g
            y = [u/(mass*g) for u in y]*g
            v = (q+1/mass)/g
            assert (v < 1) == switch and (v == 1) == (not switch)
            assert min(x[i]+q*sum(x[p] for p in O[i]) for i in range(N)) == v
            assert max(y[i]+q*sum(y[p] for p in I[i]) for i in range(N)) == v
        (O, I, d0), (P, J, d1) = data
        assert d0 == d1
        # Verify 2U A_0=A_1 2U on the full graph and degree commutation.
        U = [set(range((x//h)*h+n, (x//h)*h+n+4)) if n <= x%h < n+4
             else set() for x in range(N)]
        for x in range(N):
            for y in U[x] or {x}:
                assert len(O[y])+len(I[y]) == len(P[x])+len(J[x])
            for y in range(N):
                left = len(U[x] & I[y]) + (-2 if U[x] else 2)*(y in O[x])
                right = len(P[x] & U[y]) + (-2 if U[y] else 2)*(y in P[x])
                assert left == right
        print("simultaneous blindness", q, N, "strict value", v, "R2,J2,R3,J3", d0[2:])
    return pair


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    cases = [(2, 1), (2, 2), (2, 3), (2, 4), (3, 3), (4, 2), (5, 2), (5, 4), (8, 1)]
    for q, d in cases:
        check_fourier(q, d)
        check_forms(q, d)
    print("interval spectra, moments, ranks and cohomology", len(cases), "cases")
    tiny = [cycle(3), sub(cycle(3), [[[0, 1], [0, 0]], zero(1), zero(1)]),
            [[0, 1, 1], [0, 0, 1], [0, 0, 0]], zero(2)]
    for A in tiny:
        for kind in "AB":
            assert calculus(A, kind, 4) == direct_words(A, kind, 4)
        check_incidence(A)
    # A nontrivial junk-free component (P4) and a component destroyed by J^2.
    _, J, a, _, b = calculus(tiny[2], "A", 9)
    assert not any(J) and a[2:] == [8]*8 and b == [1]+[0]*9
    fork = [[0, 1, 1], [0, 0, 0], [0, 0, 0]]
    _, J, a, _, _ = calculus(fork, "A", 9)
    assert J[2] == 2 and not any(a[3:])
    for q in (2, 5):
        check_sub(q)
        X = sub(cycle(q+1), [zero(2), [[0, 1], [0, 0]]]+[zero(1)]*(q-1))
        check_incidence(X)
        assert calculus(X, "A", 3) == direct_words(X, "A", 3)
    print("substitution, direct universal forms and compressed elimination passed")
    for q in (2, 5, 8):
        check_distances(q)
        assert 0 < check_hub(q) < 1
    print("distance certificates, prime examples and all three CH tests passed")
    X, Y = check_blindness()
    for kind in ("B", "A", "M"):
        v, p = spectral(X, 2, kind)
        assert (v, p) == spectral(Y, 2, kind)
        print(kind, "characteristic degree", len(p)-1, "even moments 2,4,6", v[1:4])
    print("PASS | peak RSS (KiB, Linux)", getrusage(RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
