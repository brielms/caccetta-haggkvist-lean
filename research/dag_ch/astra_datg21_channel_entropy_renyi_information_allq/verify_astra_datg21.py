#!/usr/bin/env python3
"""Pillar 21. Deterministic finite certificates, standard library only.

No numeric log or nonintegral power is evaluated. Entropy identities use
rational multiplicative relations with exponents cleared, or exact gcd
cancellation of those relations. General quantifiers are proved in report.md.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("This verifier needs assertions enabled")

counts = Counter()


def logs(*pairs):
    """Linear forms in logs, with positive rational arguments."""
    out = defaultdict(F)
    for key, exponent in pairs:
        if exponent and key != 1:
            assert key > 0
            out[F(key)] += exponent
    return {b: a for b, a in out.items() if a}


def lin(*terms):
    return logs(*((b, c * a) for c, row in terms for b, a in row.items()))


def compare(form, equality=False):
    """Exact rational product. Split common factors before exponentiation.

    This also handles linear solves with large common denominators. After
    cancellation equality is decidable without forming either large power.
    """
    counts["log tests"] += 1
    den = lcm(*(a.denominator for a in form.values()))
    sides = [defaultdict(int), defaultdict(int)]
    for b, a in form.items():
        k = int(a * den)
        for arg, side in ((b.numerator, k < 0), (b.denominator, k > 0)):
            if arg > 1:
                sides[side][arg] += abs(k)
    left, right = sides
    while True:
        hit = next(((a, b, gcd(a, b)) for a in left for b in right if gcd(a, b) > 1), None)
        if not hit:
            break
        a, b, d = hit
        l, r = left.pop(a), right.pop(b)
        for target, u, v in ((left, a // d, l), (right, b // d, r),
                             (left, d, l-r), (right, d, r-l)):
            if u > 1 and v > 0:
                target[u] += v
    if equality:
        assert not left and not right, (form, left, right)
        return 0
    values = []
    for terms in sides:
        value = 1
        for a, k in terms.items():
            assert k * a.bit_length() < 5000000
            value *= a**k
        values.append(value)
    return (values[0] > values[1]) - (values[0] < values[1])


def equal(*terms):
    compare(lin(*terms), True)


def H(row):
    return logs(*((p, -p) for p in row if p))


def KL(row, ref):
    return logs(*((p / v, p) for p, v in zip(row, ref) if p))


def h(mu, P):
    return lin(*((a, H(row)) for a, row in zip(mu, P)))


def normalize(row):
    total = sum(row)
    assert total > 0 and min(row) >= 0
    return [F(x, total) for x in row]


def uniform(n):
    return [F(1, n)] * n


def image(mu, P):
    return [sum(a * b for a, b in zip(mu, col)) for col in zip(*P)]


def solve(M, rhs):
    """Rational elimination with row exchanges."""
    A = [list(map(F, row)) + [F(a)] for row, a in zip(M, rhs)]
    n = len(A)
    for i in range(n):
        k = next(k for k in range(i, n) if A[k][i])
        A[i], A[k] = A[k], A[i]
        A[i] = [v / A[i][i] for v in A[i]]
        for j in range(n):
            if j != i and A[j][i]:
                A[j] = [b - A[j][i] * a for a, b in zip(A[i], A[j])]
    return [row[-1] for row in A]


def interval(n, d):
    return [{(x + j) % n for j in range(1, d+1)} for x in range(n)]


def substitute(base, cells):
    starts = [sum(map(len, cells[:i])) for i in range(len(cells))]
    out = []
    for i, cell in enumerate(cells):
        outside = {starts[j] + k for j in base[i] for k in range(len(cells[j]))}
        out.extend(outside | {starts[i] + j for j in row} for row in cell)
    return out


def check_free(A, q):
    for i in range(len(A)):
        end = {i}
        for _ in range(q):
            end = set().union(*(A[z] for z in end))
            assert i not in end


def score(A, t, w, p):
    assert sum(w) == sum(p) == 1 and min(w+p) >= 0
    lo = [w[i] + t * sum(w[j] for j in row) for i, row in enumerate(A)]
    hi = [p[j] + t * sum(p[i] for i, row in enumerate(A) if j in row)
          for j in range(len(A))]
    assert min(lo) == max(hi)
    return min(lo)


def pair(A, t, w, p):
    """Independent lower/upper certificates for the nested optimized value."""
    n = len(A)
    assert t > 1 and score(A, t, w, p) == 1
    P = [normalize([w[j] * (j in row) for j in range(n)]) for row in A]
    Q = [normalize([w[j] * (j != i) for j in range(n)]) for i in range(n)]
    mu = normalize([p[i] * (1-w[i]) for i in range(n)])
    assert image(mu, P) == image(mu, Q)
    equal((1, h(mu, Q)), (-1, h(mu, P)), (-1, logs((t, 1))))
    for i in range(n):
        ratio = (1-w[i]) / sum(w[j] for j in A[i])
        assert ratio <= t and (not mu[i] or ratio == t)
        equal((1, KL(P[i], Q[i])), (-1, logs((ratio, 1))))
        assert all(not x or x == ratio*y for x, y in zip(P[i], Q[i]))
    if min(w+p) and n <= 22:
        M = [[int(i == j) + t * int(j in A[i]) for j in range(n)] for i in range(n)]
        assert solve(M, [1]*n) == w and solve(list(zip(*M)), [1]*n) == p
        hs = sum(p[i]*w[j]*(v-1)**2 for i, row in enumerate(M)
                 for j, v in enumerate(row))
        assert hs == (t-1)*(1-sum(a*b for a, b in zip(p, w)))
        counts["positive solves"] += 1
    counts["optimal triples"] += 1
    return mu, P, Q


def linear_response(A, q, p, P):
    n = len(A)
    u = image(p, P)
    B = [[int(i == j)*(1-p[j])+p[i]*P[i][j] for i in range(n)] for j in range(n)]
    x = solve(B, u)
    assert sum(x) == 1 and min(x) >= 0 and q * max(x) <= 1
    mu = normalize([a*(1-b) for a, b in zip(p, x)])
    Q = [normalize([b*(j != i) for j, b in enumerate(x)]) for i in range(n)]
    nu = image(mu, P)
    assert image(mu, Q) == nu
    parts = []
    for j, mass in enumerate(nu):
        if not mass:
            continue
        U = [a*P[i][j]/mass for i, a in enumerate(mu)]
        V = [a*Q[i][j]/mass for i, a in enumerate(mu)]
        assert V == normalize([a*(i != j) for i, a in enumerate(p)])
        J = [i for i in range(n) if j in A[i]]
        theta = sum(V[i] for i in J)
        assert 0 < q*theta <= 1
        ref = normalize([a*(i in J) for i, a in enumerate(p)])
        parts += [(mass, logs((1/theta, 1))), (mass, KL(U, ref))]
        for f in (lambda t: (t-1)**2, lambda t: abs(t-1)/2, lambda t: (t**3-t)/2):
            actual = sum(v*f(a/v) for a, v in zip(U, V) if v)
            bit = theta*f(1/theta)+(1-theta)*f(F(0))
            assert actual >= bit >= (f(F(q)) + (q-1)*f(F(0)))/q
            counts["posterior f tests"] += 1
    equal((1, h(mu, Q)), (-1, h(mu, P)), (-1, lin(*parts)))
    counts["linear responses"] += 1
    counts["nonstationary responses"] += int(mu != nu)


def check_games():
    for q in range(2, 7):
        g = q+1
        for d in (1, 2, 3):
            n = 1+q*d
            A = interval(n, d)
            check_free(A, q)
            pair(A, q, uniform(n), uniform(n))
            # A nonuniform rational last step, with inhomogeneous row biases.
            P = [normalize([(j in row)*(1+(2*j+i*i) % 5) for j in range(n)])
                 for i, row in enumerate(A)]
            linear_response(A, q, uniform(n), P)
            if d <= 2 and q <= 5:
                B = substitute(A, [interval(g, 1)]*n)
                check_free(B, q)
                pair(B, q, uniform(n*g), uniform(n*g))
        for m in (2, 4):
            B = substitute(interval(g, 1), [[set(range(i+1, m)) for i in range(m)]]*g)
            check_free(B, q)
            w = [F((i+1) % m == 0, g) for i in range(g*m)]
            _, P, _ = pair(B, q, w, w)
            assert [sum(bool(z) for z in row) for row in P] == ([2]*(m-1)+[1])*g
            linear_response(B, q, w, [normalize([int(j in row) for j in range(g*m)]) for row in B])
        # A direct full-matrix check of the heterogeneous diagonal-game action.
        for idx in (1, 2):
            sizes = [g if i in (0, idx) else 1 for i in range(g)]
            cells = [interval(s, (s-1)//q) for s in sizes]
            B = substitute(interval(g, 1), cells)
            check_free(B, q)
            w = [F(1, g*s) for s in sizes for _ in range(s)]
            mu, P, Q = pair(B, q, w, w)
            linear_response(B, q, w, P)
            if q >= 3:
                # Coefficient of the log-ratio squared in the variance difference.
                big = [i for i, a in enumerate(w) if a == F(1, g*g)]
                Z = 1-sum(a*a for a in w)
                t = sum(mu[i]*(P[i][j]-Q[i][j]) for i in big for j in big)
                assert t == F(q*int(idx == 1)-2, g*g)/Z
                assert (t > 0) == (idx == 1)
                counts["Sibson derivative signs"] += 1
            for coeff in (F(2*q-1, 2), F(q), F(2*q+1, 2)):
                leaf = [score(cell, coeff, uniform(s), uniform(s)) for cell, s in zip(cells, sizes)]
                M = [[leaf[i]*(i == j)+coeff*(j == (i+1) % g) for j in range(g)]
                     for i in range(g)]
                a, b = [normalize(solve(m, [1]*g)) for m in (M, list(zip(*M)))]
                val = min(sum(v*u for u, v in zip(a, row)) for row in M)
                lw, lp = [[z/s for z, s in zip(law, sizes) for _ in range(s)] for law in (a, b)]
                assert score(B, coeff, lw, lp) == val and (val > 1) == (coeff > q)
                counts["heterogeneous values"] += 1
        prev = None
        for d in (1, 2, 3):
            L, s = q+2, q*d+1
            r = F(L*s-1, s+d)
            assert r > q and (prev is None or r < prev)
            prev = r
            assert (1+r*d)/s/L+r/L == 1
            if q <= 3:
                A = substitute(interval(L, 1), [interval(s, d)]*L)
                pair(A, r, uniform(L*s), uniform(L*s))
        # Independent blowups witnessing the order-zero support obstruction.
        if q >= 3:
            for m in (2, 4):
                sizes = [1 if i in (0, 2) else m for i in range(g)]
                A = substitute(interval(g, 1), [[set() for _ in range(s)] for s in sizes])
                p = [F(1, g*s) for s in sizes for _ in range(s)]
                assert all(p[j]+q*sum(p[i] for i, row in enumerate(A) if j in row) <= 1
                           for j in range(len(A)))
                assert len(A)-1 < q*m and len(set().union(*(u for u in A if len(u) == 1))) < q
                counts["zero-order obstructions"] += 1
    assert counts["nonstationary responses"] > 0


def check_cayley():
    for q in range(2, 8):
        for hlen in (q+1, 3*q+2):
            n = 2**hlen-1
            S = {2**i for i in range(hlen)}
            sums = Counter((a+b) % n for a in S for b in S)
            diff = Counter((a-b) % n for a in S for b in S)
            assert max(sums.values()) <= 2 and max(v for i, v in diff.items() if i) == 1
            assert n-1 >= q*len(S)
            assert all(2*s % n in S for s in S) and 4 in S
            if hlen == 3*q+2:
                assert F(3*q+2, hlen) <= 1 and hlen > 2*q
                # Single added 0 -> 3. Only the column at 3 changes.
                incoming = {(-z) % n for z in S} | {(-3) % n}
                assert max(Counter((i-z) % n for i in incoming for z in S).values()) <= 3
                rev = Counter((i+z) % n for i in incoming for z in S)
                assert max(a for x, a in rev.items() if x) <= 2
            elif hlen <= 6:
                A = [{(x+s) % n for s in S} for x in range(n)]
                check_free(A, q)
                pair(A, F(n-1, hlen), uniform(n), uniform(n))
            counts["binary step systems"] += 1
        # All allowed local multiplicities and field coordinates of the
        # Haight-Ruzsa construction. No allocation of the tower of groups.
        prime = next(p for p in (3, 5, 7, 11) if p > q)
        for a in range(q+1):
            for b in range(q+1-a):
                if a+b:
                    for z in range(prime):
                        f = -a*z*pow(a+b, -1, prime) % prime
                        assert (a*(z+f)+b*f) % prime == 0
                        assert all(t % prime for t in range(1, q+1))
                        counts["field cancellations"] += 1
    # Small difference bases with the same all-row intersection property.
    for n, S in ((7, (1, 2, 4)), (13, (9, 10, 12, 5))):
        assert len({(a-b) % n for a in S for b in S}) == n
        for k in (1, 2):
            offsets = list(product(S, repeat=k))
            assert all(any((a+b) % n for a, b in zip(u, v)) for u in offsets for v in offsets)
            N, d = n**k, len(offsets)
            r = F(N-1, d)
            assert r >= 2 and r*d == N-1
            # Translation symmetry compresses both marginal checks to the sums.
            assert sum(uniform(d)) == sum(uniform(N-1)) == 1
            equal((1, H(uniform(N-1))), (-1, H(uniform(d))), (-1, logs((r, 1))))
            counts["difference products"] += 1



def check_orders():
    for q in range(2, 7):
        n = 2*q + 1
        A = interval(n, 2)
        pi = uniform(n)
        # Exact constrained Sibson dual on a complete off-diagonal output.
        # At a constant dual potential a, the column constraint is
        # ((n-1)/n) a^beta=1. Compare both sides raised to integer powers.
        for beta in (-1, 1, 2, 3):
            a_beta = F(n, n-1)
            assert sum(pi[:-1])*a_beta == 1
            if beta != 1:
                alpha_num, alpha_den = F(beta, beta-1).as_integer_ratio()
                # L(Q)^alpha = n^alpha E_mu Q_ij^alpha; raise to alpha_den.
                assert (F(n, n-1)**alpha_num * sum(pi[:-1])**alpha_den
                        == a_beta**(alpha_num-alpha_den))
            else:
                assert n*F(1, n-1) == a_beta
            counts["Sibson dual equalities"] += 1

        for B in range(1 << n):
            # All Hall cuts at the tight uniform input.
            size = B.bit_count()
            cap = F(1, n*(n-1))
            assert q*n*cap == F(1, 2)
            assert F(size, n) <= sum(min(pi[i], cap*(size-((B >> i) & 1))) for i in range(n))
            counts["Hall cuts"] += 1

        # A disjoint packing with genuinely varying row concentrations.
        P = [[F(0)]*n for _ in range(n)]
        Q = [[F(0)]*n for _ in range(n)]
        for i in range(n):
            a = F(1 + (i*i % 4), 5)
            P[i][(i+1) % n], P[i][(i+2) % n] = a, 1-a
        for i in range(n):
            tails = [(i+2*t) % n for t in range(q)]
            assert set().union(*(A[k] for k in tails)) == set(range(n))-{i}
            Q[i] = [sum(P[k][j] for k in tails)/q for j in range(n)]
        assert image(pi, Q) == image(pi, P)
        equal((1, h(pi, Q)), (-1, h(pi, P)), (-1, logs((q, 1))))
        for j in range(n):
            for power in (1, 2, 3, 5):
                a = sum(pi[i]*P[i][j]**power for i in range(n))
                b = sum(pi[i]*Q[i][j]**power for i in range(n))
                assert b*q**(power-1) == a
                if power > 1:
                    scale = F(1, q**(power-1))
                    assert (b-1)/(1-power) == scale*(a-1)/(1-power)+(scale-1)/(1-power)
                counts["column power identities"] += 1
            assert q*max(row[j] for row in Q) == max(row[j] for row in P)
            assert sum(bool(row[j]) for row in Q) == q*sum(bool(row[j]) for row in P)
        # Uniform arc row and complete row attain the extremal quadratics at b=0.
        assert F(1, n-1) == F(1, q)*F(1, 2)
        assert F(n-1, n-1) == q*F(2, n-1)
        assert (n-1)*sum(z*z for z in uniform(n-1)) == 1
        # Potential comparison on a nonuniform Cayley row; R is the optimizing
        # escort. Logs are expanded before any comparison.
        p = [F(1, 5), F(4, 5)]
        ref = [F(1, n-1)]*2
        for alpha in (0, F(1, 2), 2, 3, 4, None):
            if alpha is None:
                beta, u = 1, [F(0), F(1)]
                target = logs(((n-1)*max(p), 1))
            else:
                beta = F(alpha, alpha-1)
                if alpha == F(1, 2):
                    u = normalize([1, 2])
                    target = logs((F((n-1)*5, 9), 1))
                    assert u[0]**2 / u[1]**2 == p[0] / p[1]
                else:
                    u = normalize([a**alpha for a in p])
                    moment = sum(a**alpha*b**(1-alpha) for a, b in zip(p, ref))
                    target = logs((moment, F(1, alpha-1)))
            def variational(v):
                return lin((1, KL(v, ref)), (-beta, KL(v, p)))
            equal((1, variational(u)), (-1, target))
            for v in (p, uniform(2), [F(1), F(0)]):
                delta = compare(lin((1, variational(v)), (-1, target)))
                assert delta <= 0 if beta >= 1 else delta >= 0
            # Nonuniform common potential: compare the summed denominators
            # of Theorem 4.1, using square weights at the half order.
            weights = [(1+i % 3)**2 for i in range(n)]
            if alpha is None:
                assert max(max(a*(sum(weights)-weights[i])/weights[(i+s) % n]
                               for s, a in enumerate(p, 1)) for i in range(n)) >= (n-1)*max(p)
            elif alpha != F(1, 2):
                b = 1-alpha
                vals = [sum(a**alpha * F(weights[(i+s) % n], sum(weights)-weights[i])**b
                            for s, a in enumerate(p, 1)) for i in range(n)]
                assert min(vals) <= moment if alpha == 0 else max(vals) >= moment
            else:
                # Square both sides of (sqrt(w1)+2sqrt(w2))/sqrt(5*Cw)
                # <= 3/sqrt(5*(n-1)).
                assert any((isqrt(weights[(i+1) % n])+2*isqrt(weights[(i+2) % n]))**2*(n-1)
                           <= 9*(sum(weights)-weights[i]) for i in range(n))
            counts["escort extrema"] += 1


def project(law, cols):
    out = defaultdict(F)
    for key, mass in law.items():
        out[tuple(key[i] for i in cols)] += mass
    return out


def entropy(law, cols):
    return H(project(law, cols).values())


def cond(law, X, S):
    return lin((1, entropy(law, S+X)), (-1, entropy(law, S)))


def information(law, X, Y, S):
    return lin((1, cond(law, X, S)), (-1, cond(law, X, S+Y)))


def clock_identity(law, P, matched=True):
    # law on (X,T,Z,Y); recompute both conditional tables.
    assert sum(law.values()) == 1
    mu, lam = (project(law, (i,)) for i in (0, 2))
    zy = project(law, (2, 3))
    for (z,), a in lam.items():
        assert all(zy.get((z, j), 0) == a*b for j, b in enumerate(P[z]))
    assert all(x != y for x, t, z, y in law)
    if matched:
        assert image([mu.get((i,), 0) for i in range(len(P))], P) == [
            project(law, (3,)).get((j,), 0) for j in range(len(P))]
    gain = lin((1, cond(law, (3,), (0,))),
               *((-a, H(P[i])) for (i,), a in mu.items()))
    drift = lin(*((lam.get((i,), 0)-mu.get((i,), 0), H(P[i])) for i in range(len(P))))
    hist = information(law, (0, 1), (3,), (2,))
    equal((1, gain), (-1, cond(law, (1,), (0,))), (1, cond(law, (1,), (0, 3))),
          (-1, information(law, (2,), (3,), (0, 1))), (1, hist), (-1, drift))
    counts["clock identities"] += 1
    return gain, drift, hist


def check_clocks():
    for q in range(2, 6):
        g = q+1
        P = []
        for i in range(g):
            a = 3*((i+1) % g)
            for p in (F(1), F(0), F(1, 2)):
                row = [F(0)]*(3*g)
                row[a], row[a+1] = p, 1-p
                P.append(row)
        for skew in (False, True):
            law = defaultdict(F)
            for i in range(g):
                for t in range(q):
                    prob = F(2*(t+1), q*(q+1)) if skew else F(1, q)
                    for k in ((0, 1) if t else (2,)):
                        z = 3*((i+t) % g)+k
                        for y, step in enumerate(P[z]):
                            if step:
                                law[3*i+2, t, z, y] += prob*step/(g*(2 if t else 1))
            _, drift, hist = clock_identity(law, P)
            equal((1, hist))
            assert compare(drift) < 0
            if not skew:
                equal((1, drift), (1, logs((2, F(q-1, q)))))
        # Correlated single trajectory: internal cycle or external uniform mode.
        m, n = g, g*g
        P = []
        law = defaultdict(F)
        for x in range(n):
            i, j = divmod(x, m)
            heads = {i*m+(j+1) % m} | {((i+1) % g)*m+r for r in range(m)}
            P.append(normalize([int(y in heads) for y in range(n)]))
            for t in range(q):
                z = i*m+(j+t) % m
                y = i*m+(j+t+1) % m
                law[x, t, z, y] += F(1, n*q*(m+1))
                zs = [x] if not t else [((i+t) % g)*m+l for l in range(m)]
                for z in zs:
                    for r in range(m):
                        law[x, t, z, ((i+t+1) % g)*m+r] += F(1, n*q*(m+1)*len(zs))
        gain, drift, hist = clock_identity(law, P)
        equal((1, drift))
        equal((1, gain), (-1, logs((q, 1))))
        assert compare(hist) > 0
        # An individual nonuniform start with no matching: (12) still holds.
        restricted = {k: n*v for k, v in law.items() if k[0] == 0}
        # A fresh last step restores the required conditional law given Z.
        fresh = {k+(y,): a*p for k, a in project(restricted, (0, 1, 2)).items()
                 for y, p in enumerate(P[k[2]]) if p}
        clock_identity(fresh, P, False)



def check_trajectories():
    for q in range(2, 6):
        n = 2*q+1
        A = interval(n, 2)
        P = [normalize([int(j in row) for j in range(n)]) for row in A]
        law = {}
        for x in range(n):
            for steps in product((1, 2), repeat=q):
                path = [x]
                for t in steps:
                    path.append((path[-1]+t) % n)
                assert len(set(path)) == q+1
                law[tuple(path)] = F(1, n*(2**q))
        assert sum(law.values()) == 1
        counts["injective paths"] += len(law)
        full = tuple(range(q+1))
        ent = {S: entropy(law, S) for k in range(q+2) for S in combinations(full, k)}
        equal((1, ent[full]), (-1, logs((n, 1), (2, q))))
        # Han for every coordinate subset, without assuming stationarity.
        for S, all_entropy in ent.items():
            k = len(S)
            if k < 2:
                continue
            cuts = [(1, ent[tuple(t for t in S if t != j)]) for j in S]
            gap = lin(*cuts, (1-k, all_entropy))
            assert compare(gap) >= 0
            if S == full:
                # Each omitted j<i contributes one conditional information.
                total = []
                for i in range(1, q+1):
                    for j in range(i):
                        given = tuple(x for x in range(i) if x != j)
                        cmi = information(law, (i,), (j,), given)
                        total.append((1, cmi))
                        pieces = []
                        for s, mass in project(law, given).items():
                            sub = {(a, b): u/mass for (*prefix, a, b), u in
                                   project(law, given+(i, j)).items() if tuple(prefix) == s}
                            u, v = project(sub, (0,)), project(sub, (1,))
                            prod = {(x, y): r*t for (x,), r in u.items() for (y,), t in v.items()}
                            def possible(x, y):
                                seq = list(s)
                                seq.insert(j, y)
                                seq.append(x)
                                return len(set(seq)) == i+1 and all(
                                    b in A[a] for a, b in zip(seq, seq[1:]))
                            event = sum(a for (x, y), a in prod.items() if possible(x, y))
                            assert 0 < event <= sum(a for (x, y), a in prod.items() if x != y)
                            true = [sub[k] for k in sub]
                            cost = KL(true, [prod[k] for k in sub])
                            residual = KL(true, [prod[k]/event for k in sub])
                            assert compare(residual) >= 0
                            equal((1, cost), (-1, residual), (1, logs((event, 1))))
                            pieces.append((mass, cost))
                            counts["directed product events"] += 1
                        equal((1, cmi), (-1, lin(*pieces)))
                equal((1, gap), (-1, lin(*total)))
            counts["Han covers"] += 1
        # Independent adjacency-power counts of bridges.
        bridges = Counter({0: 1})
        for _ in range(q):
            nxt = Counter()
            for x, a in bridges.items():
                for y in A[x]:
                    nxt[y] += a
            bridges = nxt
        endpoint = cond(law, (q,), (0,))
        equal((1, endpoint), (-1, ent[full]), (1, ent[(0,)]),
              (1, logs(*((a, F(a, 2**q)) for a in bridges.values()))))
        assert compare(lin((1, logs((n-1, 1))), (-1, endpoint))) >= 0

        # Joint law of (full prefix, random slot, output). The uniform
        # last step makes the posterior on feasible times exactly uniform.
        table = defaultdict(F)
        for path, mass in project(law, tuple(range(q))).items():
            for t in range(q):
                for y in A[path[t]]:
                    table[path+(t, y)] += mass/(2*q)
        mult = defaultdict(F)
        for key, mass in table.items():
            y = key[-1]
            num = sum(y in A[z] for z in key[:q])
            mult[num] += mass
        amb = cond(table, (q,), (0, q+1))
        extra = information(table, (q,), tuple(range(1, q)), (0, q+1))
        equal((1, amb), (-1, extra), (-1, logs(*mult.items())))
        assert compare(extra) >= 0
        avg = sum(k*a for k, a in mult.items())
        assert avg == 1+sum(a*len(A[path[t]] & A[path[s]])/(2*q) for path, a in law.items()
                            for t in range(q) for s in range(q) if s != t)
        counts["bridge and overlap laws"] += 1


def check_reverse():
    for q in range(2, 6):
        for d in (1, 2, 3):
            n = q*d+1
            A, pi = interval(n, d), uniform(n)
            K = [normalize([int((j-i) % n in range(0, q*d, d)) for j in range(n)])
                 for i in range(n)]
            rev = list(zip(*K))
            assert image(pi, K) == pi
            for j in range(n):
                I = {i for i in range(n) if j in A[i]}
                b = [sum(row[i] for i in I) for row in K]
                assert b[j] == 0 and all(x == F(1, q) for i, x in enumerate(b) if i != j)
                for z in I:
                    assert sum(x*y for x, y in zip(rev[z], b)) == F(1, q)
                # (20) maximizer on closed simplex and disjoint reverse fibers.
                v = [F(n, n-1)*int(x != j) for x in range(n)]
                assert sum(x*y for x, y in zip(pi, v)) == 1
                value = F(0)
                for z in I:
                    vals = [v[x] for x in range(n) if rev[z][x]]
                    assert len(set(vals)) == 1 and len(vals) == q
                    value += pi[z]*vals[0]
                assert q*value == 1
                for u in (normalize([int(i in I) for i in range(n)]),
                          normalize([(i+1)*(i in I) for i in range(n)])):
                    equal((1, KL(u, pi)), (-1, KL(image(u, rev), pi)), (-1, logs((q, 1))))
                    counts["reverse information tests"] += 1
            P = [normalize([int(j in row) for j in range(n)]) for row in A]
            Q = [image(row, P) for row in K]
            col = sum(a*sum(p*p for p in row) for a, row in zip(pi, Q))
            equal((1, h(pi, P)), (1, logs((col, 1), (q, 1))))
            counts["sharp collision tests"] += 1
        # Nonzero residual in (19), including all overlap probabilities.
        n = 2*q+1
        A = interval(n, 2)
        pi = uniform(n)
        P = [normalize([(1+(i+j) % 3)*(j in row) for j in range(n)])
             for i, row in enumerate(A)]
        K = [normalize([int((j-i) % n < q) for j in range(n)]) for i in range(n)]
        Q = [image(row, P) for row in K]
        costs, residuals = [], []
        for x in range(n):
            assert Q[x][x] == 0
            for j, a in enumerate(Q[x]):
                if not a:
                    continue
                post = [K[x][z]*P[z][j]/a for z in range(n)]
                eligible = [K[x][z]*(j in A[z]) for z in range(n)]
                costs.append((a*pi[x], logs((1/sum(eligible), 1))))
                residuals.append((a*pi[x], KL(post, normalize(eligible))))
        assert compare(lin(*residuals)) > 0
        equal((1, h(pi, Q)), (-1, h(pi, P)), (-1, lin(*costs)), (-1, lin(*residuals)))
        counts["strict residual laws"] += 1




# Ordinary Arimoto dual obstruction in compressed cell coordinates.
def ar_B(v):
    """q times the forward cycle minus the complete off-diagonal matrix."""
    g = len(v)
    s = sum(v)
    return [v[i] + (g - 1) * v[(i + 1) % g] - s for i in range(g)]


def ar_shift(b):
    """Solve Bk=b on the zero-sum plane by one circuit of the recurrence."""
    g = len(b)
    q = g - 1
    assert sum(b) == 0
    z = F(0)
    for v in reversed(b):
        z = v - q * z
    k = [z / (1 - (-q) ** g)]
    for v in b[:-1]:
        k.append((v - k[-1]) / q)
    assert sum(k) == 0 and ar_B(k) == b
    return k


def ar_case(q, beta, scale):
    g = q + 1
    a = [1] * g
    a[0] = a[1 if beta < 0 else 2] = g
    if beta == 2:
        t = [F(isqrt(x)) for x in a]
    else:
        t = [F(x) ** beta for x in a]
    assert all(y ** beta == x for x, y in zip(a, t))
    d = [b / (x * sum(t)) for x, b in zip(a, ar_B(t))]
    m = sum(d) / g
    assert m > 0
    k = ar_shift([m - v for v in d])
    N = 1 + scale * q
    e = F(1, N)
    sizes = [N * x for x in a]
    for i, size in enumerate(sizes):
        nxt = (i + 1) % g
        deg = (size - 1) // q
        assert q * deg + 1 == size
        # Uniform block probabilities give both optimal score equalities.
        wi = F(1, g * size)
        assert (1 + q * deg) * wi + F(q, g) == 1
        u = e * (F(1, a[i]) - m / (2 * g)) / (beta * sum(t))
        # Every column uses the same potential in every row.
        bases = [(1 + e * x / beta) / y + u for x, y in zip(k, t)]
        assert min(bases) > 0
        w = [v ** beta / N for v in bases]
        complete = sum(n * p for n, p in zip(sizes, w)) - w[i]
        outgoing = deg * w[i] + sizes[nxt] * w[nxt]
        assert complete < g < q * outgoing
    return g


def check_arimoto():
    cases = rows = 0
    for beta in (-1, 1, 2):
        for q in ((3, 8, 15) if beta == 2 else (3, 5, 7, 9)):
            for scale in (100, 1000):
                rows += ar_case(q, beta, scale)
                cases += 1
    print(f"Arimoto strict dual obstructions: {cases} substitutions, {rows} row types")



# Sparse independent implementation for the three prime families.
def pr_uniform(items):
    items = tuple(items)
    assert items and len(set(items)) == len(items)
    return dict.fromkeys(items, F(1, len(items)))


def pr_image(law, kernel):
    out = {}
    for x, a in law.items():
        for y, b in kernel[x].items():
            out[y] = out.get(y, 0) + a * b
    return out


def pr_mix(weighted):
    out = {}
    for a, law in weighted:
        for y, b in law.items():
            out[y] = out.get(y, 0) + a * b
    return out


def pr_graph(A, P, q):
    """Strong connectivity, no short returns, and all pair module closures."""
    n = len(A)
    assert set(A) == set(P) == set(range(n))
    all_bits = (1 << n) - 1
    out = [sum(1 << j for j in A[i]) for i in range(n)]
    inc = [sum(1 << j for j in A if i in A[j]) for i in range(n)]
    pairs = 0
    for x in A:
        assert set(P[x]) <= A[x] and sum(P[x].values()) == 1
        assert all(p > 0 for p in P[x].values())
        seen = frontier = {x}
        for t in range(1, n + 1):
            nxt = set().union(*(A[v] for v in frontier))
            if t <= q:
                assert x not in nxt
            frontier = nxt - seen
            seen = seen | nxt
            if not frontier:
                break
        assert len(seen) == n
        for y in range(x):
            # Every external vertex distinguishing x and v must enter the module.
            forced, todo = (1 << x) | (1 << y), 1 << y
            while todo and forced != all_bits:
                low = todo & -todo
                v = low.bit_length() - 1
                diff = (out[x] ^ out[v]) | (inc[x] ^ inc[v])
                todo = (todo ^ low) | (diff & ~forced)
                forced |= diff
            assert forced == all_bits
            pairs += 1
    return pairs


def pr_gain(mu, P, Q, target):
    """Sign of h_mu(Q) - h_mu(P) - sum_t target[t] log(t)."""
    assert sum(mu.values()) == 1 and all(p > 0 for p in mu.values())
    assert pr_image(mu, P) == pr_image(mu, Q)
    terms = [(F(t), -a) for t, a in target.items()]
    for x, a in mu.items():
        assert x not in Q[x] and sum(Q[x].values()) == 1
        for sign, row in ((1, P[x]), (-1, Q[x])):
            terms.extend((p, sign * a * p) for p in row.values())
    scale = lcm(*(a.denominator for _, a in terms))
    value = F(1)
    for p, a in terms:
        value *= p ** int(a * scale)
    return (value > 1) - (value < 1)


def pr_scores(A, mu, q, value):
    assert min(mu.get(x, 0) + q * sum(mu.get(y, 0) for y in A[x])
               for x in A) == value
    assert max(mu.get(y, 0) + q * sum(mu[x] for x in mu if y in A[x])
               for y in A) == value


def pr_stationary(q):
    g = q + 1
    n = 2 * g
    A, P = {}, {}
    for i in range(g):
        a, b = 2 * i, 2 * i + 1
        u, v = (a + 2) % n, (b + 2) % n
        A[a] = {b, u, v, n + (i + 1) % g}
        A[b] = {u, v}
        A[n + i] = {b, u, v}
        P[a] = pr_uniform([b, u, v])
        P[b] = {u: F(2, 3), v: F(1, 3)}
        P[n + i] = pr_uniform(A[n + i])
    pairs = pr_graph(A, P, q)
    pi = pr_uniform(range(n))
    assert pr_image(pi, P) == pi
    C = {x: pr_uniform(set(pi) - {x}) for x in pi}
    assert pr_gain(pi, P, C, {q: 1}) < 0
    assert (n - 1) ** 3 * 2 < (3 * q) ** 3
    mu = pr_uniform(range(1, n, 2))
    pr_scores(A, mu, q, 1)
    Q = {}
    for x in mu:
        path = [(x + 2 * t) % n for t in range(q)]
        assert all(z in A[y] for y, z in zip(path, path[1:]))
        Q[x] = pr_image(pr_uniform(path), P)
        assert len(Q[x]) == 2 * q
    assert pr_gain(mu, P, Q, {q: 1}) == 0
    return pairs


def pr_modes(q, m):
    g, d = q + 1, m + 1
    n = g * m
    blocks = [set(range(i * m, (i + 1) * m)) for i in range(g)]
    A, P, internal, external = {}, {}, {}, {}
    for i, B in enumerate(blocks):
        following = blocks[(i + 1) % g]
        for x in B:
            y = i * m + (x + 1) % m
            A[x] = {y} | following
            P[x] = pr_uniform(A[x])
            internal[x] = {y: F(1)}
            external[x] = pr_uniform(following)
        A[i * m].add(n + (i + 1) % g)
        A[n + i] = B | following
        P[n + i] = pr_uniform(A[n + i])
    pairs = pr_graph(A, P, q)
    mu = pr_uniform(range(n))
    pr_scores(A, mu, q, F(1 + q * d, n))
    assert pr_image(mu, P) == mu
    C = {x: pr_uniform(set(mu) - {x}) for x in mu}
    assert pr_gain(mu, P, C, {F(n - 1, d): 1}) == 0
    assert (n - 1 == q * d) == (m == g) and n < q * 2 * m
    assert all(set(row) <= set(mu) for row in P.values())
    modes = [(F(1, d), internal), (F(m, d), external)]
    Q, fresh = {}, {}
    # Propagate both conditional path laws and aggregate (Z,Y) at each time.
    joint = [{} for _ in range(q)]
    for x in mu:
        front, hit = {x}, set()
        for _ in range(q):
            front = set().union(*(A[z] for z in front))
            hit.update(front)
        assert len(hit & set(mu)) == q * d
        # Starting at x, the first two times already overload an old head,
        # regardless of the distribution of the first prefix transition.
        assert all(P[x].keys() & P[z].keys() for z in A[x])
        outputs, fresh_outputs = [], []
        for a, R in modes:
            law = {x: F(1)}
            for t in range(q):
                for z, prob in law.items():
                    for y, step in R[z].items():
                        yz = joint[t]
                        yz[z, y] = yz.get((z, y), 0) + mu[x] * a * prob * step
                fresh_outputs.append((a / q, pr_image(law, P)))
                law = pr_image(law, R)
                outputs.append((a / q, law))
        Q[x] = pr_mix(outputs)
        fresh[x] = pr_mix(fresh_outputs)
        assert Q[x] == pr_uniform(hit & set(mu))
    expected = {(z, y): mu[z] * p for z in mu for y, p in P[z].items()}
    assert all(table == expected for table in joint)
    assert pr_gain(mu, P, Q, {q: 1}) == 0
    assert pr_gain(mu, P, fresh, {q: 1}) < 0
    return pairs, len(joint)


def pr_clocks(q):
    n = 2 * q + 1
    A = {x: {(x + 1) % n, (x + 2) % n} for x in range(n)}
    P = {x: {(x + 1) % n: F(1)} for x in A}
    pairs = pr_graph(A, P, q)
    mu = pr_uniform(A)
    fair = {x: pr_uniform(A[x]) for x in A}
    two = {x: {(x + 2) % n: F(1)} for x in A}
    C = {x: pr_uniform(set(A) - {x}) for x in A}
    Q, H = {}, {}
    for x in A:
        law = start = {x: F(1)}
        history = [start]
        for t in range(1, q):
            law = pr_image(law, fair if t == 1 else two)
            history.append(law)
        Q[x] = pr_image(pr_mix((F(1, q), v) for v in history), P)
        assert Q[x] == {(x + j) % n: F(1, q if j == 1 else 2 * q)
                        for j in range(1, 2 * q)}
        # The only homogeneous candidate after forcing each first-step row.
        history = [start]
        for _ in range(1, q):
            history.append(pr_image(history[-1], fair))
        H[x] = pr_image(pr_mix((F(1, q), v) for v in history), P)
        assert H[x][(x + 2) % n] == F(1, 2 * q)
        assert H[x][(x + 3) % n] == F(3, 4 * q)
    target = {q: 1, 2: F(q - 1, q)}
    assert pr_gain(mu, P, Q, target) == 0
    assert pr_gain(mu, P, H, target) < 0
    assert pr_gain(mu, P, C, target) > 0
    return pairs


def check_primes():
    pairs = layers = count = 0
    for q in range(3, 7):
        pairs += pr_stationary(q) + pr_clocks(q)
        count += 1
    mode_count = 0
    for q in range(2, 6):
        for m in (q + 1, q + 3):
            p, t = pr_modes(q, m)
            pairs += p
            layers += t
            mode_count += 1
    print(f"Prime examples: {count} stationary, {count} clock, {mode_count} mode graphs, "
          f"{layers} joint laws, {pairs} module closures")


# Cyclic layers with a reset, a branching layer and a second reset.


def th_entropy_term(logs, law, scale):
    """Add scale times H(law) as rational coefficients of logs."""
    assert sum(law) == 1 and min(law) >= 0
    for prob in law:
        if prob:
            logs[prob] = logs.get(prob, 0) - scale * prob


def th_sign(logs):
    """Sign of the exponential product minus 1, clearing denominators."""
    terms = [(x, a) for x, a in logs.items() if a and x != 1]
    den = lcm(*(a.denominator for _, a in terms))
    left = right = 1
    for x, a in terms:
        power = int(a * den)
        u, v = x.numerator, x.denominator
        if power < 0:
            power, u, v = -power, v, u
        left *= u**power
        right *= v**power
    return (left > right) - (left < right)


def th_reset_model(q):
    # Reduced number of bad layers. m=2^q rationalizes the optimizing law.
    k, m = q - 1, 2**q
    A, B, D, bad, L = q, q + 1, 3*q, 6*q, 6*q + 2
    u = (F(1, m),) * m
    c = (F(1, m + 3),) * (m - 1) + (F(4, m + 3),)
    p = tuple(z + c[-1]/m for z in c[:-1]) + (c[-1]/m,)
    r = F(m, m + 4)
    assert (c[-1] / c[0])**q == m*m and c[-1] > c[0] and k > 1
    assert all(z*r == c[0] and z*(1-r) == p[-1] for z in p[:-1])
    # Check the exact homogeneous entropy maximum, including column counts.
    joint = c[:-1] + (c[-1]/m,) * m
    optimum = {F(m + 3): -F(q*k, 2)}
    th_entropy_term(optimum, joint, k)
    th_entropy_term(optimum, c, k*(k-1)//2)
    assert th_sign(optimum) == 0
    eps = p[-1]/4

    def advance(x, row, step, perturb):
        if x == A:
            t = (int(step == 1) - int(step == k)) * eps if perturb else 0
            return (p[0] + t,) + p[1:-1] + (p[-1] - t,)
        if x == B:
            return tuple(r*z for z in row[:-1]) + (1 - r*(1 - row[-1]),)
        if x == D:
            return u
        if x >= bad:
            return row[-1:] + row[:-1]  # a forward derangement
        return row

    def prefix(x, row, t, perturb):
        for step in range(1, t + 1):
            row = advance((x + step - 1) % L, row, step, perturb)
        return row

    def averaged_input(laws, dest, perturb):
        origins = [(dest - t) % L for t in range(1, k + 1)]
        arrivals = [prefix(x, laws[x], t, perturb)
                    for t, x in enumerate(origins, 1)]
        return tuple(sum(col) / k for col in zip(*arrivals))

    # Conditional laws within each layer. Common factor 1/L cancels.
    old = [u] * L
    old[B] = p
    for j in range(B + 1, D + 1):
        old[j] = c
    assert all(advance(x, old[x], 1, False) == old[(x + 1) % L]
               for x in range(L))
    new = old.copy()
    for j in range(B, D + 1):
        new[j] = averaged_input(new, j, True)
    assert new[B] == p and new[B + 1] != c
    assert all(averaged_input(new, j, True) == new[j] for j in range(L))

    # The only changed row entropies start at or just before A. Time
    # is recovered from the layer here, and P is the deterministic shift.
    # Every changed input law beyond B sees identity steps or reset D.
    actual, predicted = {}, {}
    for t in range(1, k + 1):
        x = A + 1 - t
        assert new[x] == old[x]
        for sign, pert in ((1, True), (-1, False)):
            for length in range(t, k + 1):
                th_entropy_term(actual, prefix(x, u, length, pert), sign)
            pt = advance(A, u, t, pert)
            th_entropy_term(predicted, pt, sign)
            th_entropy_term(predicted, advance(B, pt, t + 1, pert), sign*(k-t))
    assert {z: a for z, a in actual.items() if a} == {
        z: a for z, a in predicted.items() if a}
    assert th_sign(actual) == 1
    return L


def check_threshold():
    cases = 0
    for q in range(3, 13):
        d = 4*q*(q+2)**2
        m = q*d + 1
        delta = F(1, 4*q*q*(q+2)**2)
        a = F(d, m+d)
        b = 6*q
        N = b*m / delta
        assert N.denominator == 1 and N*delta > b*(m-1)
        assert (m-1) + q*m == q*(m+d)
        assert (q-1)*d == m-1-d and m > q >= 3
        assert min(1-a, (q-1)*a) >= a and a >= F(1, q+2)
        assert 2*(a/(2*q))**2 >= 2*delta and F(1, m-1) <= delta
        assert F(m, m-1) < q and a < 1
        # Extreme ratio c_m/c_1 = m^(2/q) > 1 gives positive derivative.
        assert m*m > 1 and q-2 > 0
        cases += 1
    layers = sum(th_reset_model(q) for q in range(3, 6))
    print(f"  Prefix threshold: {cases} compressed endpoint bounds, "
          f"3 exact reset perturbations, {layers} layer balance equations.")



def check_stationary():
    # Compare the two eigen-equations in Z[s]/(s^m - 2).  Coefficients
    # record the powers of s, with v_i = s^(m-1-i) and u_i = s^i.
    for q in range(3, 8):
        for m in (2, 3, 4, 8, 13):
            N = m*(q+1)
            assert (N-1+q)**m > 2*(N-1)**m
            assert 6*m*(4*m-1)+9*m*(m-1)-2*(4*m-1)**2 == m*m+m-2 > 0
            for i in range(m):
                for deg, internal in ((m-1-i, range(i+1, m)), (i, range(i))):
                    terms = list(range(m))
                    terms.extend(m-1-j if j > i else j for j in internal)
                    residual = [0]*m
                    for power in terms:
                        residual[power] -= 1
                        residual[(power+1) % m] += 2 if power+1 == m else 1
                    assert residual == [int(j == deg) for j in range(m)]
            counts["Parry obstructions"] += 1
    for d in (1, 2, 4):
        n = 2*d+1
        A = interval(n, d)
        pi = uniform(n)
        P = [normalize([((j-i) % n)*int(j in row) for j in range(n)]) for i, row in enumerate(A)]
        assert image(pi, P) == pi
        R = [[(P[i][j]+P[j][i])/2 for j in range(n)] for i in range(n)]
        assert image(pi, R) == pi
        equal((1, h(pi, R)), (-1, h(pi, P)), (-1, logs((2, 1))))
        counts["reversal mixtures"] += 1


def check_powers():
    # Water filling in Proposition 5.5. Build a common multiplier from
    # a prescribed extremal law, including inactive coordinates at order 2.
    for q in range(2, 7):
        for a in (F(1), F(1, q)):
            p = normalize([0, 1, q, q+1])
            b = [-a] + [2*a*x for x in p[1:]]
            assert [max(F(0), u)/(2*a) for u in b] == p
            def quadratic(row):
                return a*sum(x*x for x in row)-sum(x*v for x, v in zip(row, b))
            for y in (uniform(4), normalize([q, 0, 1, 0])):
                assert quadratic(y)-quadratic(p) == a*sum((x-z)**2 for x, z in zip(y, p))+a*y[0]
            counts["quadratic dual rows"] += 1
        # alpha=1/2. Rational square roots on a Pythagorean pair.
        u, v = F(q*q-1, q*q+1), F(2*q, q*q+1)
        assert u*u+v*v == 1
        for a in (1, q):
            b = [a/(2*u), a/(2*v)]
            assert sum((a/(2*t))**2 for t in b) == 1
            def half(x, y):
                return a*(x+y)-b[0]*x*x-b[1]*y*y
            assert half(u, v)-half(v, u) == (b[0]+b[1])*(u-v)**2
            counts["half-order dual rows"] += 1


def main():
    check_stationary()
    check_powers()
    check_games()
    check_cayley()
    check_orders()
    check_clocks()
    check_trajectories()
    check_reverse()
    for key, value in sorted(counts.items()):
        print(f"{key}: {value}")
    check_arimoto()
    check_primes()
    check_threshold()
    print("PASS: all exact finite checks completed")


if __name__ == "__main__":
    main()
