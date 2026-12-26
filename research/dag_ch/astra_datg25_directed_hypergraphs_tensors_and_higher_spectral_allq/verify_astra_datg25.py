#!/usr/bin/env python3
"""Exact finite checks for Pillar 25. Only integers and Fraction for numbers.

All universal arguments are in report.md. This program uses no external packages,
writes no files and does not rely on a numerical eigenvalue solver.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, lcm
from resource import RUSAGE_SELF, getrusage


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def mul(xs):
    z = 1
    for x in xs:
        z *= x
    return z


def graph(rows):
    return tuple(frozenset(r) for r in rows)


def interval(n, d=1):
    return graph(((i + a) % n for a in range(1, d + 1)) for i in range(n))


def empty(n):
    return graph([] for _ in range(n))


def order(n):
    return graph(range(i + 1, n) for i in range(n))


def transpose(A):
    return graph((i for i, r in enumerate(A) if j in r) for j in range(len(A)))


def lex(B, cells):
    parts = []
    n = 0
    for C in cells:
        parts.append(tuple(range(n, n + len(C))))
        n += len(C)
    rows = []
    for i, C in enumerate(cells):
        external = {u for j in B[i] for u in parts[j]}
        rows.extend(external | {parts[i][u] for u in r} for r in C)
    return graph(rows), parts


def distances(A):
    ans = []
    n = len(A)
    for i in range(n):
        d = [n + 1] * n
        d[i] = 0
        queue = [i]
        for j in queue:
            for v in A[j]:
                if d[v] == n + 1:
                    queue.append(v)
                    d[v] = d[j] + 1
        ans.append(d)
    return ans


def girth(A, strong=False):
    d = distances(A)
    if strong:
        require(max(map(max, d)) < len(A), "connectivity")
    return min((1 + d[j][i] for i, r in enumerate(A) for j in r), default=len(A) + 2)


def words(A, k, kind="P", q=None):
    d = distances(A) if kind == "R" else None

    def visit(w):
        if len(w) == k:
            if d is None or (d[w[-1]][w[0]] == q + 1 - (k - 1) < len(A)):
                yield w
            return
        for j in A[w[-1]]:
            if kind != "T" or all(j in A[i] for i in w):
                yield from visit(w + (j,))

    for i in range(len(A)):
        yield from visit((i,))


def maps(A, k, x, kind="P", q=None):
    F = [0] * len(A)
    for w in words(A, k, kind, q):
        F[w[0]] += mul(x[i] for i in w[1:])
    return F, sum(a * b for a, b in zip(x, F))


def walk_map(A, h, x):
    f = [1] * len(A)
    for _ in range(h):
        f = [sum(x[j] * f[j] for j in r) for r in A]
    return f


def score(A, x, q):
    return [x[i] + q * sum(x[j] for j in r) for i, r in enumerate(A)]


def independent_det(A):
    """Coefficients of det(I-zA) via Newton sums from ordinary matrix powers."""
    n = len(A)
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    tr, c = [0], [1]
    for k in range(1, n + 1):
        P = [[sum(P[v][j] for v in row) for j in range(n)] for row in A]
        tr.append(sum(P[i][i] for i in range(n)))
        v = -sum(c[k-j] * tr[j] for j in range(1, k + 1))
        require(v % k == 0, "Newton")
        c.append(v // k)
    return c


def solve(A, b):
    n = len(b)
    M = [list(map(Q, r)) + [Q(t)] for r, t in zip(A, b)]
    for j in range(n):
        i = next(i for i in range(j, n) if M[i][j])
        M[i], M[j] = M[j], M[i]
        M[j] = [x / M[j][j] for x in M[j]]
        for i in range(n):
            if i != j and M[i][j]:
                M[i] = [a - M[i][j] * c for a, c in zip(M[i], M[j])]
    return [r[-1] for r in M]


def game(A, q):
    # Only applied to examples with strictly positive equalizers on both sides.
    totals = []
    for G in (A, transpose(A)):
        n = len(G)
        x = solve([[int(i == j) + q * int(j in G[i]) for j in range(n)]
                   for i in range(n)], [1] * n)
        require(min(x) > 0 and score(G, x, q) == [1] * n, "equalizer", n)
        totals.append(sum(x))
    require(totals[0] == totals[1])
    return 1 / totals[0]


def compositions(k, s):
    for cuts in combinations(range(1, k), s - 1):
        yield tuple(b - a for a, b in zip((0,) + cuts, cuts + (k,)))


def run_maps(B, cells, parts, k, x, kind):
    series = [[None] + [maps(C, a, [x[v] for v in parts[i]], kind)
                         for a in range(1, k + 1)] for i, C in enumerate(cells)]
    F, f = [0] * len(x), 0
    for s in range(1, k + 1):
        for w in words(B, s, kind):
            for lengths in compositions(k, s):
                seq = [series[i][a] for i, a in zip(w, lengths)]
                suffix = mul(p[1] for p in seq[1:])
                f += seq[0][1] * suffix
                for v, z in zip(parts[w[0]], seq[0][0]):
                    F[v] += z * suffix
    return F, f


def check_composition():
    count = 0
    for q in range(2, 7):
        B = interval(2*q + 1, 2)
        cells = [interval(q+1), order(3), empty(2)] + [empty(1)] * (len(B) - 3)
        A, parts = lex(B, cells)
        require(girth(A, True) == q + 1)
        x = [Q((7*i + q) % 11 - 5, i % 3 + 1) for i in range(len(A))]
        m = [sum(x[v] for v in P) for P in parts]
        for i, C in enumerate(cells):
            local = score(C, [x[v] for v in parts[i]], q)
            for a, v in enumerate(parts[i]):
                require(score(A, x, q)[v] == local[a] + q * sum(m[j] for j in B[i]))
        for k in range(2, max(q, 5) + 1):
            for kind in ("P", "T"):
                direct = maps(A, k, x, kind)
                require(direct == run_maps(B, cells, parts, k, x, kind), "run", kind, q, k)
                if kind == "P":
                    require(direct[0] == walk_map(A, k-1, x))
                count += 1
            if k <= q:
                F, f = maps(B, k, m, "R", q)
                G = []
                for i, C in enumerate(cells):
                    J, j = maps(C, k, [x[v] for v in parts[i]], "R", q)
                    G.extend(F[i] + y for y in J)
                    f += j
                require((G, f) == maps(A, k, x, "R", q), "return substitution")
                count += 1
    return count


def check_intervals():
    count = 0
    for q in range(2, 9):
        for d in range(1, 4):
            n = q*d+1
            A = interval(n, d)
            require(girth(A, True) == q + 1)
            require(score(A, [1]*n, q) == score(transpose(A), [1]*n, q) == [n]*n)
            # Enumerate shortest cycles independently, rooted at the least letter.
            cycles = [w for w in words(A, q+1) if w[0] in A[w[-1]] and min(w) == w[0]]
            require(len(cycles)*(q+1) == n*comb(d+q-1, q))
            degrees = [sum(i in w for w in cycles) for i in range(n)]
            require(len(set(degrees)) == 1)
            require(score(transpose(A), degrees, q) == [sum(degrees)]*n)
            if d > 1:
                require(max(score(transpose(A), [int(i in cycles[0]) for i in range(n)], q))
                        > q+1)
            for k in range(2, q+1):
                h = k-1
                support = {tuple((w+w)[i:i+k]) for w in cycles for i in range(q+1)}
                for kind, r in (("P", d**h), ("T", comb(d, h)), ("R", comb(d+h-1, h))):
                    edges = list(words(A, k, kind, q))
                    if kind == "R":
                        require(set(edges) == support, "completion")
                    orientations = {tuple(sorted(w)) for w in edges}
                    require(len(edges) == len(orientations) == n*r)
                    roots, incidences = [0]*n, [0]*n
                    for w in edges:
                        roots[w[0]] += 1
                        for j in w:
                            incidences[j] += 1
                    require(roots == [r]*n and incidences == [k*r]*n)
                    # Uniform eigenvalues squared, from root and from incidence counts.
                    require(Q(incidences[0]**2, k*k*n**(k-2)) == Q(r*r, n**(k-2)))
                    count += 1
            for k in (q+1, q+3):
                require(walk_map(A, k-1, [1]*n) == [d**(k-1)]*n)
                require(maps(A, k, [1]*n, "T")[0] == [comb(d, k-1)]*n)
            x = [(i*i+q*i+3) % 9 for i in range(n)]
            U = walk_map(A, 1, x)
            y = [a*b for a, b in zip(x, U)]
            F = walk_map(A, 2, x)
            # (9) before substituting the eigen-equation.
            require(all(F[i-1]-F[i] == y[i]-y[(i+d) % n] for i in range(n)))
            require(2*sum(y[i]*(x[i-1]-x[i]) for i in range(n)) ==
                    sum(x[i]**2*(U[(i+1) % n]-U[i])-U[i]*(x[i-1]-x[i])**2
                        for i in range(n)))
    return count


# Univariate polynomial arithmetic. Lists begin with the constant coefficient.
def trim(p):
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def add(a, b):
    c = [0]*max(len(a), len(b))
    for p in (a, b):
        for j, t in enumerate(p):
            c[j] += t
    return trim(c)


def scale(a, t):
    return trim([t*x for x in a])


def times(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return trim(c)


def power(a, n):
    b = [1]
    for _ in range(n):
        b = times(b, a)
    return b


def at(p, x):
    v = 0
    for t in reversed(p):
        v = v*x+t
    return v


def remainder(a, b):
    c = list(map(Q, a))
    while c != [0] and len(c) >= len(b):
        t = c[-1] / b[-1]
        for j in range(1, len(b)+1):
            c[-j] -= t*b[-j]
        trim(c)
    return c


def variations(seq):
    signs = [x > 0 for x in seq if x]
    return sum(i != j for i, j in zip(signs, signs[1:]))


def sturm(p, lo, hi):
    require(at(p, lo) and at(p, hi))
    chain = [p, [i*p[i] for i in range(1, len(p))]]
    while len(chain[-1]) > 1:
        r = remainder(chain[-2], chain[-1])
        if r == [0]:
            break
        chain.append(scale(r, -1))
    return variations(at(a, lo) for a in chain)-variations(at(a, hi) for a in chain)


def hermite_count(g):
    """Univariate specialization of (7), z=1/t. Matrices are cleared by t>0."""
    r = len(g)  # deg(g) even, D = deg(g)+2
    D = r+1
    require(D % 2 == 0)
    # X^r + z^2 g'(X)/D. Newton sums are polynomials in z.
    c = [[0, 0, Q(j*g[j], D)] for j in range(1, r)] + [[0]]
    tr = [[r]]
    for j in range(1, 4*r+1):
        p = [0]
        for i in range(1, min(j, r)+1):
            p = add(p, times(c[-i], [i] if j == i else tr[j-i]))
        tr.append(scale(p, -1))
    u = [[1, -g[0]]] + [[0, -a] for a in g[1:]]
    uu = [[0] for _ in range(2*r-1)]
    for i, a in enumerate(u):
        for j, b in enumerate(u):
            uu[i+j] = add(uu[i+j], times(a, b))

    def signature(v):
        moments = []
        for a in range(2*r-1):
            p = [0]
            for j, b in enumerate(v):
                p = add(p, times(b, tr[a+j]))
            moments.append(p)
        # Subset expansion of det(sI-H) with coefficients in Q[z].
        dp = {0: [[1]]}
        for i in range(r):
            nxt = {}
            for mask, row in dp.items():
                for j in range(r):
                    if (mask >> j) & 1:
                        continue
                    sign = (-1)**((mask >> j).bit_count())
                    out = nxt.setdefault(mask | (1 << j), [[0] for _ in range(i+2)])
                    for a, p in enumerate(row):
                        out[a] = add(out[a], scale(times(p, moments[i+j]), -sign))
                        if i == j:
                            out[a+1] = add(out[a+1], scale(p, sign))
            dp = nxt
        co = [p[-1] for p in dp[(1 << r)-1]]
        return variations(co) - variations([x*(-1)**i for i, x in enumerate(co)])

    total = signature(u) + signature(uu)
    require(total >= 0 and total % 2 == 0)
    return total // 2


def check_hermite():
    count = 0
    for m in range(2, 6):
        n = m*m
        # Constant profiles on C_n, P_3. The residual is n(x²-lambda*x)²
        # plus (n*x²-1)². Both signs occur at distinct unit profiles.
        for lam in (Q(1, m), -Q(1, m), Q(0), Q(1, m+1), Q(2, m)):
            g = add(scale(power([0, -lam, 1], 2), n), power([-1, 0, n], 2))
            require(hermite_count(g) == int(n*lam*lam == 1), "Hermite Z", lam)
            count += 1
        for lam in (0, 1, -1):
            g = add([0, 0, 0, 0, n*(1-lam)**2], power([-1, 0, n], 2))
            require(hermite_count(g) == (2 if lam == 1 else 0), "Hermite H", lam)
            count += 1
    return count


def star_cell(e, t):
    d = e // t
    return graph(range(t+i*d, t+(i+1)*d) if i < t else [] for i in range(2*e))


def path_bracket(e, t, h):
    S, c = [2*e, 1], [1, Q(1, t)]
    T = scale(c, e)
    a, b = [1], S
    for _ in range(2, h+1):
        a, b = b, add(times(S, b), times(T, a))
    p = add(times(add(power(c, h), [-1]), b), scale(a, -Q(e, t)))
    lo, hi = Q(0), Q(1, 2*h)
    require(at(p, lo) < 0 < at(p, hi), "bracket", e, t, h)
    require(all(v >= 0 for v in b))
    if h <= 4:
        require(sturm(p, lo, hi) == 1)
    # All signs are rational. Strict comparison uses disjoint closed bounds.
    for _ in range(26):
        mid = (lo+hi)/2
        if at(p, mid) < 0:
            lo = mid
        else:
            hi = mid
    require(at(p, lo) <= 0 <= at(p, hi))
    return at(b, lo), at(b, hi)


def check_separation():
    count = 0
    for e in (2, 3, 5, 9, 16):
        N = 2*e
        for t in (1, e):
            # H cubic c^3-2c-(N/t-1) has one root above 1.
            p = [1-N//t, -2, 0, 1]
            require(sturm(p, Q(1), Q(N+1)) == 1)
            # Z computations modulo r²=N/D2, without evaluating a square root.
            D2 = e*e//t
            mod = [-Q(N, D2), 0, 1]
            lam, norm = [e, D2], [N, 2*e, D2]
            require(remainder(add(times([0, 1], lam), [-N, -e]), mod) == [0])
            # 2*lambda² = norm*(D2 + e*D2*r/N).
            require(remainder(add(scale(power(lam, 2), 2),
                                  scale(times(norm, [D2, Q(e*D2, N)]), -1)), mod) == [0])
        require(e*e >= 2*e and e > 0)  # strict after adding the positive radical
        for h in range(2, 11):
            s, m = path_bracket(e, 1, h), path_bracket(e, e, h)
            require(s[0] > m[1], "H separation", e, h)
            count += 1
    for L, e in ((3, 2), (4, 3), (5, 2), (7, 2), (9, 2)):
        N = 2*e
        for t in (1, e):
            C = star_cell(e, t)
            A, parts = lex(interval(L), [C]*L)
            require(girth(A, True) == L)
            char = independent_det(A)
            predicted = [1] + [0]*(N*L)
            for j in range(L+1):
                predicted[L+j] = -comb(L, j)*N**(L-j)*e**j
            require(char == predicted, "star characteristic polynomial", L, e)
            x = [((3*j+1) % 7)-2 for j in range(N*L)]
            S = [sum(x[j] for j in P) for P in parts]
            T = [sum(x[P[j]]*x[P[l]] for j in range(N) for l in C[j]) for P in parts]
            F = maps(A, 3, x, "T")[0]
            for i, P in enumerate(parts):
                b = (i+1) % L
                for j in range(N):
                    require(F[P[j]] == T[b] + S[b]*sum(x[P[l]] for l in C[j]))
            # Test (17) as a polynomial identity away from its Perron root.
            for u in (1, 3):
                c = 1+Q(u, t)
                v = [c if j % N < t else 1 for j in range(N*L)]
                a, b = 1, N+u
                for h in range(2, 8):
                    a, b = b, (N+u)*b + e*c*a
                    direct = walk_map(A, h, v)
                    require(direct == [b + (e//t)*a*int(j % N < t) for j in range(N*L)])
            if t == 1:
                # At x=1, tangent e_center-e_isolate has zero norm variation.
                for k, kind in [(3, "T")] + [(j, "P") for j in range(2, min(L, 5)+1)]:
                    diff = sum(w.count(0)-w.count(N-1) for w in words(A, k, kind))
                    require(diff > 0, "symmetric derivative", L, k, kind)
            count += 1
    return count


def check_blindness():
    count = 0
    for q in range(2, 11):
        J = q//3 + 1
        L = 3*J
        vals = []
        for seed in ((1, 5, 8), (2, 2, 10)):
            m = seed*J
            A, parts = lex(interval(L), [empty(a) for a in m])
            require(girth(A, True) == L and len(A) == 14*J)
            if q in (2, 5, 8):
                c = [1] + [0]*len(A)
                c[L] = -40**J
                require(independent_det(A) == c)
            v = game(A, q)
            vals.append(v)
            require(Q(q, J)*(1+Q(1, 40*q**3))/v ==
                    3-sum(Q(1, a) for a in seed)/q + Q(14, 40*q*q))
            # b_i^2, square of normalized Perron Z coordinate and lambda^2.
            b2 = [Q(a, 40) for a in m]
            z2 = [Q(1, L*a) for a in m]
            require(sum(a*x for a, x in zip(m, z2)) == 1)
            for i in range(L):
                j, l = (i+1) % L, (i+2) % L
                require(b2[i] == m[i]**2*b2[j]*b2[l])
                require(m[j]**2*z2[j]*m[l]**2*z2[l] == Q(40, L)*z2[i])
            for h in range(1, 11):
                # Solve H-profile exponents independently for each formal seed size.
                M = [[h*int(i == j)-sum((i+s) % 3 == j for s in range(1, h+1))
                      for j in range(3)] for i in range(3)]
                for a in range(3):
                    rhs = [sum((i+s) % 3 == a for s in range(1, h+1))-Q(h, 3)
                           for i in range(3)]
                    u = solve(M[:2] + [[1]*3], rhs[:2] + [0])
                    for i in range(L):
                        require(sum(u[(i+s) % 3] + int((i+s) % 3 == a) for s in range(1, h+1))
                                == Q(h, 3)+h*u[i % 3])
                count += 1
        require(vals[0] > vals[1] and vals[0] <= 1)
    return count


def rational_log_product(terms):
    """Compare a sum of rational multiples of logarithms to zero, exactly."""
    den = lcm(*(a.denominator for a, _ in terms))
    return mul(Q(b)**int(a*den) for a, b in terms)


def entropy_check(A, pi, K, k):
    """Verify (24) after clearing all entropy denominators on a small chain."""
    n = len(A)
    require(sum(pi) == 1 and all(x > 0 for x in pi))
    require(all(sum(row.values()) == 1 and set(row) == set(A[i])
                for i, row in enumerate(K)))
    require([sum(pi[i]*K[i].get(j, 0) for i in range(n)) for j in range(n)] == pi)
    event = list(words(A, k))
    mass = sum(mul(pi[i] for i in w) for w in event)
    info = [(pi[i]*p, p/pi[j]) for i in range(n) for j, p in K[i].items()]
    loss = []
    for w in event:
        P = pi[w[0]]*mul(K[i][j] for i, j in zip(w, w[1:]))
        loss.append((P, P*mass/mul(pi[j] for j in w)))
    require(sum(a for a, _ in loss) == 1)
    require(rational_log_product(loss) >= 1)
    require(rational_log_product(loss+[((1-k)*a, b) for a, b in info]+[(-1, mass)]) == 1)


def check_scores():
    count = 0
    for q in range(2, 11):
        s = q+1
        C = interval(s)
        require(game(C, q) == 1)
        for k in range(2, q+1):
            w = [Q(1, s)]*s
            require(maps(C, k, w)[1] == Q(1, s**(k-1)))
            # All k-set words on the tight cycle at k=q, no order duplication.
            if k == q:
                require({frozenset(e) for e in words(C, k)} ==
                        set(map(frozenset, combinations(range(s), k))))
            count += 1
        # A strongly connected graph with one shortcut. Compute the shadow itself.
        L = 3*q+1
        A = list(interval(L))
        A[0] = A[0] | {2}
        A = graph(A)
        require(girth(A, True) == L-1)
        W = list(words(A, q))
        require(len(W) == len({frozenset(w) for w in W}))
        require(all(min((i-j) % L, (j-i) % L) <= q
                    for w in W for i, j in combinations(w, 2)))
        require(Q(q+1, (q+1)**q) < (Q(L-2, q*(L-1)))**(q-1))
        # Independent blow-up in (25a). Compare the actual full path map
        # with its quotient without listing the exponentially many lifts.
        X, parts = lex(A, [empty(L)]*L)
        require(q*min(map(len, X)) > L-2)
        x = [(3*i+7) % 11 for i in range(len(X))]
        y = [sum(x[i] for i in P) for P in parts]
        short = walk_map(A, q-1, y)
        require(walk_map(X, q-1, x) == [f for f in short for _ in range(L)])
        require(walk_map(C, q-1, [Q(1, s)]*s) == [Q(1, s**(q-1))]*s)
        tri = [Q(int(i < 3), 3) for i in range(L)]
        require(maps(A, 2, tri)[1] == Q(1, 3))
        if q > 2:
            require(Q(1, 3) > Q(L-2, q*(L-1)))
        # This stationary flow takes the shortcut with probability 1/2.
        pi = [Q(2-int(i == 1), 2*L-1) for i in range(L)]
        K = [{j: Q(1, len(r)) for j in r} for r in A]
        entropy_check(A, pi, K, q)
        entropy_check(C, [Q(1, s)]*s, [{j: Q(1) for j in r} for r in C], q)
        for p in (pi, [Q(1, s)]*s):
            n = len(p)
            a = max(p)
            for nums in ([1]*n, [1 + (3*i+q) % 5 for i in range(n)], [3*n]+[1]*(n-1)):
                w = [Q(x, sum(nums)) for x in nums]
                for v in (Q(1), Q(q+2, q+1)):
                    exp = rational_log_product([(u, x*(v-a)/(u*(v-x))) for u, x in zip(p, w)])
                    require(exp <= 1 and (exp == 1) == (w == p and len(set(p)) == 1))
        # Return mixture can fail even though a direct normalized dual works.
        rows = [set(r) for r in C] + [set() for _ in range(2*s)]
        rows[0].add(s)
        rows[1].add(s)
        for j in range(s, 3*s):
            rows[j].add(j+1 if j+1 < 3*s else 0)
        G = graph(rows)
        require(girth(G, True) == s)
        cycles = [w for w in words(G, s) if w[0] == min(w) and w[0] in G[w[-1]]]
        require(cycles == [tuple(range(s))])
        p = [Q(int(i in range(s+1, s+2*q, 2)), q) for i in range(len(G))]
        require(sum(p) == 1 and max(score(transpose(G), p, q)) <= 1)
        require(max(score(transpose(G), [Q(int(i < s), s) for i in range(len(G))], q)) > 1)
    return count


def min_heads(h, r):
    lo, hi = 0, h
    while comb(hi, h) < r:
        hi *= 2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if comb(mid, h) >= r:
            hi = mid
        else:
            lo = mid
    return hi if r else 0


def check_links():
    total = 0
    require(1+Q(7, 10)+Q(7, 10)**2/2+Q(7, 10)**3/6 > 2)
    for q in range(2, 12):
        alpha = Q(7, 5*q)
        require((1-alpha)**(q//2)+(1-alpha)**((q+1)//2) < 1)
        for h in range(1, q+1):
            d = h+2
            n = q*d+1
            A = interval(n, d)
            require(girth(A, True) == q+1)
            x = [1+(i*7+q) % 13 for i in range(n)]
            r = comb(d, h)
            require(min_heads(h, r) == d and q*min_heads(h, r)+1 == n)
            for row in A:
                L = sum(mul(x[j] for j in S) for S in combinations(row, h))
                require(L*d**h <= r*sum(x[j] for j in row)**h)
            if h > 1:
                require(factorial(h)**2 * 2**h <= h**(2*h))
                t = 192
                b = min_heads(h, t**h)
                require(7*b <= 5*h*t)
                require((7*t)**h <= 5**h*comb(h*t, h))
                sums = [1+(3*i*i+q) % 23 for i in range(h)]
                require((7*b)**h*mul(sums) <= (5*t*sum(sums))**h)
            total += 1
    return total


def check_obstructions():
    require(17**12 > 2*16**12)
    require(Q(19, 16)*(Q(3, 5)+Q(1, 8)) < 1)
    count = 0
    for q in range(2, 14):
        if 4*q >= 3*(q+1):
            require((12*(q+1)+q)**12 > 2*(12*(q+1))**12)
        A = interval(q+1)
        for h in range(1, q):
            weights = [[1+(i*i+3*j+i*j) % 7 for i in range(q+1)] for j in range(h)]
            laws = [[Q(x, sum(w)) for x in w] for w in weights]
            scores = [score(A, w, q) for w in laws]
            row_products = [mul(r) for r in zip(*scores)]
            require(min(row_products) <= 1)
            for row, prod in zip(zip(*scores), row_products):
                require(prod*h**h <= sum(row)**h)
        for k in range(3, q+1):
            rows = list(order(k+1))
            rows[0] = rows[0] - {2}
            B = graph(rows)
            edges = {tuple(w) for w in words(B, k)}
            expected = set(combinations(range(k+1), k))
            expected.remove(tuple(i for i in range(k+1) if i != 1))
            require(edges == expected and k**(k+1) > (k+1)**k)
            L = k**4 + q
            require(L > q and L**(k-2) > k**k)
            require(Q(1, k**k) > Q(1, L**(k-2)))
            count += 1
    return count


def main():
    for label, test in (
        ("run, flag and first-return composition", check_composition),
        ("interval row sums, symmetrization and completions", check_intervals),
        ("Hermite signatures on constant cyclic profiles", check_hermite),
        ("cospectral substitutions and isolated H comparisons", check_separation),
        ("cyclic H profiles, Z squares and exact games", check_blindness),
        ("path thresholds, entropy products and cycle packing", check_scores),
        ("uniform hypergraph links and degree calibration", check_links),
        ("score polarization and obstructions", check_obstructions),
    ):
        print("PASS", label, test())
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    require(rss*1024 < 600_000_000, "memory cap (Linux KiB)", rss)
    print("PASS all exact checks. Peak RSS", rss, "KiB")


if __name__ == "__main__":
    main()

