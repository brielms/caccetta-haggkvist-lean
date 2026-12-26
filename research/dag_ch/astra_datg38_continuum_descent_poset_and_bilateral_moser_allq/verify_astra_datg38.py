#!/usr/bin/env python3
"""Exact finite tests for Pillar 38. No I/O other than the run summary.

Sets are frozensets, rows are indexed by their tails. For integer vertex
weights of total N we keep row masses in units 1/N and pair masses in 1/N².
Every LP pivot uses Fraction. The cut routine uses only integer flows.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import product
from math import factorial
from types import SimpleNamespace

counts = Counter()
games = {}


def check(proposition, name):
    if not proposition:
        raise AssertionError(name)
    counts[name] += 1


def mass(w, vertices):
    return sum(w[i] for i in vertices)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def transpose(A):
    return tuple(frozenset(i for i, row in enumerate(A) if j in row)
                 for j in range(len(A)))


def freeze(A):
    return tuple(map(frozenset, A))


def image(A, F):
    return frozenset().union(*(A[i] for i in F))


def balls(A, q):
    V = frozenset(range(len(A)))
    out = []
    for x, row in enumerate(A):
        B = [frozenset(), row]
        for _ in range(1, q):
            B.append(B[-1] | image(A, B[-1]))
        check(x not in B[q], "girth")
        seen = row | {x}
        while seen != V:
            extended = seen | image(A, seen)
            check(extended != seen, "strong")
            seen = extended
        out.append(B)
    return out


def cut(A, w, x, lower, forbidden, brute=False):
    """A split vertex has two variables G_i,F_i with cost w_i[G_i > F_i].
    Reachable and non-coreachable sides give both canonical minimum cuts.
    """
    n = len(A)
    V = frozenset(range(n))
    s, t, inf = 2*n, 2*n+1, sum(w)+1
    cap = [{} for _ in range(2*n+2)]

    def edge(i, j, c):
        cap[i][j] = c
        cap[j].setdefault(i, 0)

    for i in V:
        edge(n+i, i, w[i])
        edge(i, n+i, inf)
        for j in A[i]:
            edge(i, n+j, inf)
    for i in A[x]:
        edge(s, n+i, inf)
    for i in lower:
        edge(s, i, inf)
    for i in forbidden:
        edge(i, t, inf)
    value = 0
    while True:
        parent = {s: s}
        bfs = deque([s])
        while bfs and t not in parent:
            i = bfs.popleft()
            for j, c in cap[i].items():
                if c and j not in parent:
                    parent[j] = i
                    bfs.append(j)
        if t not in parent:
            break
        j, delta = t, inf
        while j != s:
            i = parent[j]
            delta = min(delta, cap[i][j])
            j = i
        j = t
        while j != s:
            i = parent[j]
            cap[i][j] -= delta
            cap[j][i] += delta
            j = i
        value += delta
    seen = {t}
    bfs = deque([t])
    while bfs:
        i = bfs.popleft()
        for j in cap[i]:
            if cap[j][i] and j not in seen:
                seen.add(j)
                bfs.append(j)
    K, U = V.intersection(parent), V.difference(seen)

    def boundary(F):
        return (A[x] | image(A, F)) - F

    for F in (K, U):
        check(lower <= F <= V-forbidden and mass(w, boundary(F)) == value,
              "cut certificate")
    if brute:
        free = list(V-lower-forbidden)
        best, lo, hi = inf, V, frozenset()
        for bits in product((0, 1), repeat=len(free)):
            F = lower | {i for i, bit in zip(free, bits) if bit}
            cost = mass(w, boundary(F))
            if cost < best:
                best, lo, hi = cost, F, F
            elif cost == best:
                lo, hi = lo & F, hi | F
            counts["subsets"] += 1
        check((value, K, U) == (best, lo, hi), "exhaustive cut lattice")
    return value, K, U


def game(A, q):
    """Solve max 1'z with (I+qA)^T z <= 1 by Bland's simplex rule.
    The slack prices give the other strategy. Verify both on the input.
    """
    if (A, q) in games:
        return games[A, q]
    n = len(A)
    I = range(n)
    tab = [[Q(int(i == j) + q*(i in A[j])) for j in I] +
           [Q(i == j) for j in I] + [Q(1)] for i in I]
    tab.append([Q(-1)]*n + [Q(0)]*(n+1))
    basis = list(range(n, 2*n))
    while True:
        c = next((j for j, v in enumerate(tab[n][:-1]) if v < 0), None)
        if c is None:
            break
        _, _, r = min((tab[i][-1]/tab[i][c], basis[i], i)
                      for i in I if tab[i][c] > 0)
        a = tab[r][c]
        tab[r] = [v/a for v in tab[r]]
        for i, row in enumerate(tab):
            if i != r and row[c]:
                b = row[c]
                tab[i] = [v-b*u if u else v for v, u in zip(row, tab[r])]
        basis[r] = c
        counts["rational pivots"] += 1
    value = 1/tab[n][-1]
    z = [Q(0)]*(2*n)
    for i in I:
        z[basis[i]] = value*tab[i][-1]
    p, w = z[:n], [value*a for a in tab[n][n:2*n]]
    check(min(p+w) >= 0 and sum(p) == sum(w) == 1 and
          min(w[i]+q*mass(w, A[i]) for i in I) == value ==
          max(p[i]+q*mass(p, row) for i, row in enumerate(transpose(A))) and
          value <= 1, "minimax")
    games[A, q] = value
    return value


def side(A, q, w, B, Bm, full, brute):
    n, N = len(A), sum(w)
    V = frozenset(range(n))
    pairs = ([(j, s) for j in range(q) for s in range(1, q-j+1)]
             if full else sorted({(0, 1)} | {(j, q-j) for j in range(q)}))
    T = [{(j, s): cut(A, w, x, B[x][j], Bm[x][s], brute)
          for j, s in pairs} for x in range(n)]
    kap, K, U = map(list, zip(*(t[0, 1] for t in T)))
    k = [mass(w, F) for F in K]
    d = [mass(w, row) for row in A]
    M = freeze(A[x] & K[x] for x in range(n))
    images = [image(A, F) for F in K]
    bd = [(A[x] | images[x]) - K[x] for x in range(n)]
    D = freeze({y for y in row if x not in images[y]} for x, row in enumerate(M))
    R = freeze(m-b for m, b in zip(M, D))
    Ri = transpose(R)
    Di = transpose(D)
    L = [mass(w, bd[x]-(A[x]-K[x])-Ri[x]) for x in range(n)]
    C = [N-d[x]-(q-1)*kap[x] for x in range(n)]
    g = [a-b for a, b in zip(d, kap)]
    H = [C[x]-mass(w, Bm[x][1])+kap[x] for x in range(n)]
    ds, ls, cs = sum(w[x]*mass(w, D[x]) for x in V), dot(w, L), dot(w, C)
    check(ds-ls == dot(w, g) and cs == dot(w, H)+ds-ls and
          (q-1)*(ds-ls)-cs == q*dot(w, d)-N*N and
          ds+dot(w, w) <= (q-1)*ls+cs, "excess and ratio")
    cap = 0
    for x in V:
        t = T[x]
        check(x not in (K[x] | bd[x]) and Ri[x] <= bd[x] and
              g[x] >= 0 and H[x] >= w[x] and C[x] >= w[x], "local losses")
        for y in D[x]:
            check(K[y] < K[x] and K[y] | bd[y] < K[x] | bd[x],
                  "two nested sets")
        lower = mass(w, {y for y in V if k[y] < k[x]})
        cap += w[x]*min(d[x], k[x], lower)
        rin = mass(w, Ri[x])
        check(k[x] >= mass(w, M[x])+(q-2)*mass(w, bd[x] & Bm[x][1])
              and g[x]+L[x]+rin == mass(w, M[x]), "delayed charge")
        prev, gain = frozenset(), 0
        for j in range(q):
            s = q-j
            v, F, _ = t[j, s]
            forced = B[x][j+1] & Bm[x][s]
            check(prev <= F and mass(w, forced) <= v <=
                  mass(w, B[x][j+1]-B[x][j]), "ladder")
            prev = F
            if j:
                gain += v-kap[x]
        check(0 <= gain <= C[x]-w[x], "tower gain")
        middle = sum(t[j, q-j][0] for j in range(1, q-1))
        adjusted = middle+mass(w, Bm[x][1])-(q-1)*kap[x]
        residual = N-w[x]-mass(w, Bm[x][1])-mass(w, B[x][q-1])
        residual += mass(w, B[x][q-1])-d[x]-middle
        check(gain <= adjusted and residual >= 0 and
              adjusted+residual == C[x]-w[x], "endpoint refinement")
        if full:
            for (j, s), (v, F, Ux) in t.items():
                if j+s < q:
                    a, lo, hi = t[j+1, s]
                    b, l2, h2 = t[j, s+1]
                    check(v <= min(a, b) and l2 <= F <= lo and h2 <= Ux <= hi,
                          "pin monotonicity")
                    if j+s+1 < q:
                        check(t[j+1, s+1][0]+v >= a+b, "supermodular")
    check(ds <= cap, "rank cap")
    # Count all descent chains by dynamic programming.
    dp, h = list(w), [1]*n
    for x in sorted(V, key=lambda i: k[i]):
        h[x] = 1 + max((h[y] for y in D[x]), default=0)
        check(k[x] >= min(w)*(h[x]-1), "chain length")
    for j in range(1, max(h)+2):
        check(factorial(j)*sum(dp) <= N**j, "chain volume")
        dp = [w[x]*mass(dp, D[x]) for x in V]
    check(sum(dp) == 0, "chain termination")
    for f in ([1]*n, [a+1 for a in k], [N+1-a for a in k],
              [1+(7*x+2)%11 for x in range(n)],
              *([int(z <= b) for z in k] for b in sorted(set(k)))):
        wf = [a*b for a, b in zip(w, f)]
        def flux(E):
            return sum(w[x]*sum(w[y]*(f[x]-f[y]) for y in E[x]) for x in V)
        lhs = dot(wf, g)+dot(wf, L)
        out = sum(wf[x]*mass(w, D[x]) for x in V)
        inc = sum(wf[x]*mass(w, Di[x]) for x in V)
        check(lhs == out+flux(R) == inc+flux(M) and
              (q-1)*dot(wf, g)-dot(wf, [C[x]-w[x] for x in V]) ==
              dot(wf, [q*d[x]+w[x]-N for x in V]), "tilted equalities")
    return SimpleNamespace(A=A, T=T, K=K, U=U, d=d, k=k, bd=bd, kap=kap,
                           D=D, R=R, M=M, L=L, C=C, H=H, ds=ds, ls=ls, cs=cs)


def audit(A, q, w, *, full=True, brute=False, solve=True):
    A, w = freeze(A), tuple(w)
    n = len(A)
    assert n == len(w) and min(w) > 0
    V = frozenset(range(n))
    At = transpose(A)
    B, Bm = balls(A, q), balls(At, q)
    p = side(A, q, w, B, Bm, full, brute)
    r = side(At, q, w, Bm, B, full, brute)
    width = 0
    for x in V:
        for (j, s), (v, F, U) in p.T[x].items():
            a, E, Z = r.T[x][s-1, j+1]
            check(v == a and V-(F | A[x] | image(A, F)) == Z and
                  V-(U | A[x] | image(A, U)) == E, "complement duality")
        h = mass(w, p.U[x]-p.K[x])
        width += w[x]*h
        check(h == mass(w, r.U[x]-r.K[x]) ==
              sum(w)-p.kap[x]-p.k[x]-r.k[x] and
              mass(w, p.bd[x] ^ r.bd[x]) <= 2*h, "width")
        for y in A[x]:
            check((y in p.D[x]) == (y in p.K[x] and x in r.U[y]) and
                  (x in r.D[y]) == (x in r.K[y] and y in p.U[x]),
                  "bilateral edge")
    joint = sum(w[x]*mass(w, p.D[x] & row) for x, row in enumerate(transpose(r.D)))
    check(max(p.ds, r.ds)-joint <= width and p.ds-p.ls == r.ds-r.ls and
          2*(p.ds-p.ls) == sum(w[i]*(abs(p.d[i]-r.d[i]) +
          2*(min(p.d[i], r.d[i])-p.kap[i])) for i in V), "bilateral integrals")
    counts["inputs"] += 1
    if solve:
        game(A, q)
    return p, r


def mixed(p, r, w, z):
    """Cross two separately optimized costs, including compatible distinct roots."""
    N, Z = sum(w), sum(z)
    a, b = [u*Z for u in w], [u*N for u in z]
    tv2 = sum(abs(u-v) for u, v in zip(a, b))
    # Sum (4) in both directions. Use the uncorrected C to compare qd-1,
    # so the finite equations have the same form as in the atomless case.
    q = max(j+s for j, s in p.T[0])
    def pairs(E, u, v):
        return sum(u[i]*mass(v, row) for i, row in enumerate(E))
    residual = 0
    for side, u, v in ((p, z, w), (r, w, z)):
        residual += (q-1)*(pairs(side.D, u, v)+pairs(side.R, u, v)
                           -pairs(side.R, v, u)-dot(u, side.L))-dot(u, side.C)
    check(residual == 2*(q*pairs(p.A, z, w)-N*Z), "mixed excess")
    for x, F in enumerate(p.K):
        for y, E in enumerate(r.K):
            if p.A[x] & E or r.A[y] & F:
                continue
            X, Y = p.bd[x] & E, r.bd[y] & F
            s = mass(a, Y)-mass(a, X)
            t = mass(b, X)-mass(b, Y)
            check(min(s, t) >= 0 and s+t <= tv2 and
                  (not (F & E or X or Y) or min(s, t) > 0), "mixed pruning")
            if s+t:
                counts["strict prunings"] += 1


def cycle(q, t=1):
    n = q*t+1
    return freeze({(i+j) % n for j in range(1, t+1)} for i in range(n))


def ordered(q, t):
    n = (q+1)*t
    return freeze(set(range(i+1, (i//t+1)*t)) |
                  {((i//t+1)*t+j) % n for j in range(t)} for i in range(n))


def corridor(q, clones=False, modified=False):
    # Cyclic labels 0,...,q, then b, then the successive independent layers.
    b, m = q+1, 2 if clones else 1
    layers = [set(range(b+1+m*j, b+1+m*(j+1))) for j in range(q)]
    A = [{(i+1) % b, b} for i in range(b)] + [layers[0]]
    for j in range(q):
        A.extend([layers[j+1] if j+1 < q else {0, b if modified else 1}]*m)
    return freeze(A), [1]*(b+1)+[2//m]*(m*q), layers


def necklace(q, m):
    n = 2*q+1
    A = []
    for i in range(n*m):
        # Wrap across a seam only on a visit to label zero.
        A.append({(i+j) % (n*m) if (i+j) % n == 0 else
                  (i//n)*n+(i+j) % n for j in (1, 2)})
    return freeze(A)


def regular_tilts(q):
    d, l = 2*q+1, q+2
    size = [d-2, d, d-1]+[d]*(l-3)
    N = sum(size)
    layers = [list(range(sum(size[:i]), sum(size[:i+1]))) for i in range(l)]
    u = [d-size[(i+1) % l] for i in range(l)]
    A = freeze(set(layers[(i+1) % l]) |
               {a[(j+s) % len(a)] for s in range(1, u[i]+1)}
               for i, a in enumerate(layers) for j in range(len(a)))
    # Compute the priced cut directly on a representative of each layer.
    # All remaining roots are translates under independent rotations.
    At = transpose(A)
    K = []
    for i, a in enumerate(layers):
        j = a[0]
        cost, F, _ = cut(A, [1]*N, j, frozenset(), At[j])
        target = set(layers[1]) if i == 0 else set().union(*layers[i+1:])
        check(cost == u[i]+min(size[:i]+size[i+1:]) and F == target,
              "regular tilt cuts")
        K.extend([F]*len(a))
    images = [image(A, F) for F in K]
    R = freeze({j for j in row & K[i] if i in images[j]} for i, row in enumerate(A))
    check(R == freeze(set(layers[1]) if i in layers[0] else set() for i in range(N))
          and set(map(len, A)) == {d}, "paid rectangle")
    balls(A, q)
    pi = [Q(1, size[i]*size[(i+1) % l]) for i, a in enumerate(layers) for _ in a]
    pi = [p*N/sum(pi) for p in pi]
    dual = [Q(size[(i+2) % l], size[i]) for i, a in enumerate(layers) for _ in a]
    check(pi != dual and sum(pi) == sum(dual) == N and
          all(mass(pi, row) == d*pi[i] and mass(dual, row) == d
              for i, row in enumerate(At)), "stationary and dual")
    for f in (pi, dual):
        check(sum(sum(f[i]-f[j] for j in row) for i, row in enumerate(R)) > 0,
              "stationary and dual flux")
    c = [Q(1+q*u[i], q*size[i]) for i in range(l)]
    def lap(v):
        for a in reversed(c):
            v = 1-a*v
        return v
    v = lap(Q(0))/(1-lap(Q(1))+lap(Q(0)))
    z = [v]*l
    for i in reversed(range(l)):
        z[i-1] = 1-c[i]*z[i]
    check(v == z[-1] and min(z) > 0, "cyclic fixed point")
    value = Q(1+q*d, N)
    p = [value*z[i]/(q*size[i]) for i, a in enumerate(layers) for _ in a]
    check(sum(p) == 1 and value <= 1 and
          all(p[i]+q*mass(p, row) == value for i, row in enumerate(At)),
          "regular tilt game")
    games[A, q] = value


def deletion(q):
    e = q+1
    d = 2*e+1
    A = cycle(q, d)
    n = len(A)
    return freeze(row-{(i+e) % n} if i % e == 0 else row
                  for i, row in enumerate(A)), d


def deletion_value(A, q):
    e, size = q+1, 2*q+1
    t = Q(1, e)
    h = Q(-1, q)
    beta = t/(1-(1+h)*h**q)
    x = [t+h**q*beta]+[t+h**j*beta for j in range(q)]
    total = sum(x)
    w = [x[i % e]/(total*size) for i in range(len(A))]
    p = [x[-i % e]/(total*size) for i in range(len(A))]
    v = (2*q+1/total)/size
    check(min(w+p) > 0 and sum(w) == sum(p) == 1 and v < 1 and
          all(w[i]+q*mass(w, row) == v for i, row in enumerate(A)) and
          all(p[i]+q*mass(p, row) == v for i, row in enumerate(transpose(A))),
          "deleted equalizers")
    if q <= 5:
        check(game(A, q) == v, "simplex vs formula")
    games[A, q] = v


def forced_test(A, q, law):
    B, C = balls(A, q), balls(transpose(A), q)
    n = len(A)
    for y in range(n):
        price = sum(law[x]*(sum(y in B[x][j+1] & C[x][q-j] for j in range(1, q))
                            -(q-1)*(y in A[x])) for x in range(n))
        check(price >= 0, "robust cover")
        if n == 2*(q+1):
            w = [int(i == y) for i in range(n)]
            for x in range(n):
                for j in range(q):
                    value, _, _ = cut(A, w, x, B[x][j], C[x][q-j])
                    check(value == int(y in B[x][j+1] & C[x][q-j]),
                          "point-price pin")
                check(cut(A, w, x, B[x][0], C[x][1])[0] == 0,
                      "point-price base")
    return B, C


def variation(q):
    # The cycle has all singleton cuts other than the root. Perturb the
    # equal prices by a mean-zero vector in each direction, in integer units.
    A = cycle(q)
    I = transpose(A)
    h = [2*i-q for i in range(q+1)]
    for x in range(q+1):
        for sign in (-1, 1):
            w = [q+1+sign*a for a in h]
            v, _, _ = cut(A, w, x, frozenset(), I[x], brute=True)
            check(v-q-1 == min(sign*a for i, a in enumerate(h) if i != x),
                  "one-sided variation")


def families(q):
    n = q+1
    variation(q)
    regular_tilts(q)
    for t in (2, 4):
        A = ordered(q, t)
        law = [int(i % t == t-1) for i in range(len(A))]
        forced_test(A, q, law)
        for w in ([1]*len(A), list(range(1, t+1))*n):
            a, N = sum(w[:t]), sum(w)
            p, r = audit(A, q, w, full=t == 2, brute=len(A) <= 9)
            check(all(p.K[x] == set(range(x+1, (x//t+1)*t)) and
                      r.K[x] == set(range((x//t)*t, x)) and p.kap[x] == a
                      for x in range(len(A))), "ordered shores")
            check(p.ds*2 == N*a-dot(w, w) and p.ls == 0 and
                  2*p.cs == N*a+dot(w, w) and game(A, q) == 1, "sharp ratio")
        w = [j+1 for j in range(len(A))]
        p, r = audit(A, q, w, full=False)
        check(sum(sum(p.T[i][j, q-j][0] for j in range(1, q)) -
                  (q-1)*p.d[i] for i in range(t-1, len(A), t)) == 0 and
              sum(p.kap[i]-p.d[i] for i in range(t-1, len(A), t)) < 0,
              "gain on anchors")

    for clones in (False, True):
        A, w, layers = corridor(q, clones)
        p, _ = audit(A, q, w, full=not clones, brute=len(A) <= 9)
        check(p.ds == 6*q-2 and p.ls == 3*q-1 and p.cs == 6*q*q+4*q+5 and
              p.M == p.D and set(p.d) == {2}, "original corridor")
        core = set(range(n))
        for i in range(n):
            goal = set() if i < 2 else set(range(i+1, n)) | {0, n} | set.union(*layers)
            check(p.K[i] == goal, "corridor core")
        check(not p.K[n], "corridor hub")
        for j, layer in enumerate(layers):
            for x in layer:
                check(p.K[x] == core.union(*layers[j+1:]), "corridor tail")

    A, w, layers = corridor(q, modified=True)
    p, r = audit(A, q, w)
    x = min(layers[-1])
    check(p.kap[x] == r.kap[x] == 1 and p.d[x] == r.d[x] == 2 and
          all(p.T[x][j, q-j][0] == 2 for j in range(1, q)), "full ladder recovery")

    m = 2
    A = necklace(q, m)
    N = len(A)
    p, r = audit(A, q, [1]*N, full=False)
    for i in range(N):
        base = i % (2*q+1) == 0
        check(p.kap[i] == (1 if base else 2) and
              p.K[i] == (set(range(i+1, i+2*q+1)) if base else set()),
              "necklace shores")
    check(p.ds == r.ds == 2*m and p.ls == r.ls == m and
          p.cs == N*(N-2*q)+(q-1)*m and game(A, q) == Q(1, m), "balanced gap")

    # Heterogeneous cycle, including both signs of the R tilt.
    A = cycle(q+1)
    for H, sign in ((4, -1), (5*q, 1)):
        w = [1, H, 2]+[3]*(q-1)
        z = w[1:]+w[:1]
        p, _ = audit(A, q, w, brute=True)
        _, r = audit(A, q, z, brute=True)
        mixed(p, r, w, z)
        check(p.R[0] == {1} and not any(p.R[1:]) and
              (p.k[0]-p.k[1])*sign > 0, "signed tilt")
    # Independent anchor weights. The fixed-test criterion is checked columnwise.
    A, d = deletion(q)
    deletion_value(A, q)
    law = [1]*len(A)
    B, C = forced_test(A, q, law)
    check(all(len(b[2]) == len(c[2]) == 2*d for b, c in zip(B, C)),
          "two-ball completion")
    if q <= 5:
        w = [1]*len(A)
        w[1] = len(A)
        p, r = audit(A, q, w, full=False, solve=False)
        check(p.ds > p.ls and all(p.T[x][q-1, 1][0] == r.d[x] for x in range(len(A)))
              and all(p.T[x][j, q-j][0] == mass(w, {((j*d+i)+x) % len(A)
                  for i in range(1, d+1)}) for x in range(len(A)) for j in range(1, q-1)),
              "deleted steps")

    rows = ({1}, {0, 2}, {0, 3}, {2, 3})
    A = freeze({4*((i+1) % n)+j for j in row} for i in range(n) for row in rows)
    w, z = [1, 2, 1, 1]*n, [2, 1, 1, 1]*n
    p, _ = audit(A, q, w, full=False)
    _, r = audit(A, q, z, full=False)
    check(set(p.d) == set(r.d) == {2}, "distinct bilateral laws")
    mixed(p, r, w, z)
    print(f"q={q}: ordered value 1, necklace value {Q(1, m)}, "
          f"corridor value {game(corridor(q)[0], q)}, "
          f"corridor gap {Q(3*q-1, (3*q+2)**2)}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    for q in range(2, 9):
        families(q)
    check(counts["strict prunings"] > 0, "mixed separation")
    for label in sorted(counts):
        print(f"{label:26} {counts[label]}")
    print(f"PASS: {counts['inputs']} weighted inputs, {len(games)} exact games.")


if __name__ == "__main__":
    main()
