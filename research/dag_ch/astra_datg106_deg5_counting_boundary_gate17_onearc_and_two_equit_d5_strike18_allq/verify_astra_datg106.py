#!/usr/bin/env python3
"""Exact checks for DATG 106. Run from the repository root with -u -B -W error."""
from itertools import combinations, product
from math import comb
from fractions import Fraction


def check_layers106():
    """Local first-layer lemma. No search over full ambient graphs."""
    counts = []
    for d in (4, 5):
        pairs = list(combinations(range(d), 2))
        valid = fillings = exceptional = 0
        for pattern in product((0, 1, -1), repeat=len(pairs)):
            rows = [set() for _ in range(d)]
            for (i, j), v in zip(pairs, pattern):
                if v:
                    rows[i if v == 1 else j].add(j if v == 1 else i)
            if not all(rows) or any(a in rows[c] for a in range(d)
                                    for b in rows[a] for c in rows[b]):
                continue
            valid += 1
            assert min(map(len, rows)) == 1
            omissions = sum(map(len, rows))-d
            assert omissions <= (0 if d == 4 else 3)
            if omissions == 3:
                exceptional += 1
                assert sorted(map(len, rows)) == [1, 1, 1, 1, 4]
                s = next(i for i, r in enumerate(rows) if len(r) == 4)
                assert all(s not in r for r in rows)
            for omitted in product(*(tuple(combinations(range(d-1), len(r)-1))
                                     for r in rows)):
                fillings += 1
                for a, r in enumerate(rows):
                    for b in omitted[a]:
                        assert any(b not in omitted[j] for j in r)
                if omissions <= 2:
                    for k in range(1, d):
                        for incoming in combinations(range(d-1), k):
                            hits = sum(set(incoming).issubset(o) for o in omitted)
                            assert hits <= max(0, d-2-k)
        counts.append((valid, fillings, exceptional))
        for r in range(d+3):
            upper = (d-2)*r-(d-1)**2+2+(2 if d == 5 else 0)
            assert 2*upper < r*(r-3)
    assert counts == [(6, 6, 0), (774, 4344, 30)]
    assert all(2*(r+2) < r*(r-3) for r in (6, 7))
    assert 2*(5-2) < 5*(5-3) and 7-4 < 4
    # The five-cycle at the complementary two/two split.
    occ = 0
    for miss in product(range(5), repeat=5):
        if len(set(miss)) < 2:
            continue
        occ += 1
        bad = {miss[i] for i in range(5)
               if miss[i] == miss[(i+1) % 5] == miss[(i+2) % 5]}
        assert len(bad) <= 1
        assert any(miss[i] != miss[(i+1) % 5] and bad <= {miss[i]}
                   for i in range(5))
    assert occ == 3120 and all(2*r < 10+r*(r-1) for r in range(1, 22))
    print("First layers (sinkless, omission fillings, exceptional)", counts,
          "cycle omission words", occ)


def check_contractions106():
    """A backward word starts with a first point and ends at the mth deletion."""
    total = 0
    for d in range(3, 11):
        m = d-2
        words = 0
        for r in range(1, d+1):
            for inner in combinations(range(1, m+r-1), r-1):
                kept = [0, *inner]
                erased = set(range(m+r))-set(kept)
                assert len(erased) == m and max(erased) <= 2*d-3
                # Assign each erased point to its next retained endpoint
                # in the forward direction. Verify maximal-run redirections.
                far = sorted(i for i in erased if i+1 not in erased)
                images = [max(x for x in kept if x < y) for y in far]
                assert len(set(images)) == len(images) <= m < d
                runs = [set(range(x+1, y+1)) for x, y in zip(images, far)]
                assert set().union(*runs) == erased and sum(map(len, runs)) == m
                for x, y in zip(images, far):
                    assert y-x <= m and set(range(x+1, y+1)) <= erased
                    assert y+1 >= m+r or y+1 in kept
                words += 1
        assert words == comb(d+m-1, m)
        total += words
        for i in range(m):
            for j in range(i+2, m+1):
                assert (m+1-j)+1+i <= m  # forbidden extra predecessor
        for k in range(3, 36):
            Q = max(2*d-3, k+d-3)
            assert k-1+m <= Q and d*k-1-m == d*(k-1)+1
            for e in range(1, d):
                for n_del in range(d):
                    assert (d*k-e-n_del <= d*(k-1)+1) == (n_del >= d-1-e)
        assert (m <= 2) == (d <= 4)
    # Order estimates at the only two extra radii of the descent.
    for b in (3, 4):
        assert 19-b-2+(7-b)*(b-2) <= 19
    for d in range(2, 129):
        for b in range(d):
            assert b*(2*d-1-b) <= d*(d-1)
            assert b*(2*d-2-b) <= (d-1)**2
    # Sharp examples, explicitly expanding positive balls from one root.
    samples = 0
    for d, q in product(range(1, 13), range(2, 28)):
        n, S = q*d+1, set()
        for k in range(1, q+1):
            S |= {(i+j) % n for i in (S | {0}) for j in range(1, d+1)}
            assert S == set(range(1, k*d+1))
        samples += 1
    assert total == 33097 and samples == 312
    print("Contraction words", total, "sharp circular examples", samples)


def check_cells106():
    # Quadratic polynomials in s=q-3. Nonnegative coefficients and a
    # positive constant prove a strict ordering throughout s>=0.
    def poly(a, b):
        return ((3*a-1)*(3*b-1), a*(3*b-1)+b*(3*a-1), a*b)

    def strict(x, y):
        assert x[0] < y[0] and all(a <= b for a, b in zip(x, y))

    order = [(1, 1), (1, 3), (1, 5), (1, 7), (3, 3), (3, 5), (5, 5)]
    for a, b in zip(order, order[1:]):
        strict(poly(*a), poly(*b))
    # Unequal cells. Test both factors bounding the r1=0 alternative,
    # and the single surviving identity r1=1, r2=2.
    def mul(a, b, c, d):
        return (b*d, a*d+b*c, a*c)
    rhs = mul(2, 4, 4, 11)
    strict(mul(5, 13, 1, 2), rhs)
    strict(rhs, mul(5, 13, 4, 11))
    assert [(i, j) for i in range(2) for j in range(4)
            if mul(5-3*i, 13-9*i, 10-3*j, 29-9*j) == rhs] == [(1, 2)]
    assert [(c, e) for c in range(3, 6) for e in range(c+1, 6)] == [
        (3, 4), (3, 5), (4, 5)]
    profiles = [(1, 1, (2, 3), (4, 1), (6, 4)),
                (1, 1, (2, 3), (5, 0), (7, 3)),
                (1, 1, (1, 4), (5, 0), (6, 4)),
                (1, 2, (1, 4), (3, 2), (7, 4))]
    for a, b, x, y, expected in profiles:
        assert sum(x) == sum(y) == 5
        h = (x[0]+Fraction(b*y[0], a), y[1]+Fraction(a*x[1], b))
        assert h == expected and max(h) > 5
        assert a*h[0]+b*h[1] == 5*(a+b)
    print("Two-cell degree-five matrices excluded", len(profiles))



def check_gate106():
    """Gate 17. Above-order free controls and nonfree matrix controls."""
    from fractions import Fraction as F
    from itertools import combinations
    from math import comb

    def rev(g):
        return [{i for i, r in enumerate(g) if j in r} for j in range(len(g))]

    def ball(g, U, r):
        S = set(U)
        for _ in range(r):
            S |= set().union(*(g[i] for i in S))
        return S

    def free(g, q):
        return all(i not in ball(g, r, q - 1) for i, r in enumerate(g))

    def strong_above(g, b, k):
        V = set(range(len(g)))
        for j in range(k):
            for W in combinations(V, j):
                U = V.difference(W)
                for h in (g, b):
                    S = {min(U)}
                    while S != U:
                        R = S | (set().union(*(h[i] for i in S)) & U)
                        if S == R:
                            return False
                        S = R
        return True

    def prime(g, b):
        V = set(range(len(g)))
        for u, v in combinations(V, 2):
            S, todo = {u, v}, {v}
            while todo and S != V:
                a = todo.pop()
                W = ((g[u] ^ g[a]) | (b[u] ^ b[a])) - S
                todo |= W
                S |= W
            if S != V:
                return False
        return True

    def interval(m, d):
        return [{(i+j) % m for j in range(1, d+1)} for i in range(m)]

    def extend(H, s):
        x = len(H)
        return [r | ({x} if 0 in r else set()) for r in H] + [(H[0] | {0}) - {s}]

    def verify_config(g, d, s):
        b = rev(g)
        x = len(g)-1
        assert all(len(r) == d for r in g)
        assert b[0] == b[x] | {x} and g[x] == (g[0] - {s}) | {0}
        assert 0 in g[x] and s in g[0] and s not in g[x]
        assert all(i not in g[i] and not g[i] & b[i] for i in range(len(g)))
        return b

    above = splits = 0
    for q in range(3, 8):
        d = 5
        for c in (2, 3):
            x, k = q*d+1, d-c
            H = interval(x, d)
            for j in range(1, d+1):
                H[x-j].remove(1 if j <= c else x-j+1)
            g = extend(H, 1)
            b = verify_config(g, d, 1)
            assert len(g) == q*d+2 and free(g, q)
            assert prime(g, b)
            for rows in (g, b):
                assert len(set(map(frozenset, rows))) == len(g)
            assert len(b[1]) == k and strong_above(g, b, k)
            twin = extend(H, 0)
            assert free(twin, q) and strong_above(twin, rev(twin), k)
            A, B = g[0], b[x]
            for i in range(q-1):
                S, T = ball(g, A, i), ball(b, B, q-2-i)
                assert S == set(range(1, (i+1)*d+1))
                assert T == set(range(x-(q-1-i)*d, x))
                assert S.isdisjoint(T) and S | T == set(range(1, x))
                excess = len(S)+len(T)-len(A)-len(B)-(q-2)*k
                assert len(B)-k+excess == (q-1)*c
                splits += 1
            above += 1

    def matrix(g, q):
        return [[int(i == j)+q*int(j in r)-1 for j in range(len(g))]
                for i, r in enumerate(g)]

    def inverse(B):
        m = len(B)
        A = [[F(x) for x in r]+[F(int(i == j)) for j in range(m)]
             for i, r in enumerate(B)]
        for j in range(m):
            i = next(i for i in range(j, m) if A[i][j])
            A[i], A[j] = A[j], A[i]
            a = A[j][j]
            A[j] = [F(x, a) for x in A[j]]
            for i in range(m):
                if i != j and A[i][j]:
                    a = A[i][j]
                    A[i] = [x-a*y for x, y in zip(A[i], A[j])]
        return [r[m:] for r in A]

    def mul(A, v):
        return [sum(x*y for x, y in zip(row, v)) for row in A]

    signs = [0, 0]
    equalizers = 0
    for q in range(3, 8):
        for d in (2, 3):
            m = q*d
            H = interval(m, d)
            if d == 2:
                H[m-2], H[m-1] = {m-1, 1}, {0}
            else:
                for j in range(1, d+1):
                    H[m-j].remove(1 if j == 1 else m-j+1)
            assert not free(H, q)  # These only test the inverse identities.
            B = matrix(H, q)
            Q = inverse(B)
            a = [2]+[1]*(m-1)
            assert mul(B, a) == [1]+[0]*(m-1)
            assert [r[0] for r in Q] == a
            for j, row in enumerate(Q):
                assert all(row)
                assert mul(zip(*B), row) == [int(k == j) for k in range(m)]
            X = list(map(sum, Q))
            eps = F(1, 1+max(map(abs, X)))
            w = [v+eps*u for v, u in zip(a, X)]
            assert min(w) > 0 and min(mul(B, w)) > 0
            positive = min(map(min, Q)) > 0
            assert positive == (d == 2)
            signs[int(positive)] += 1
            if not positive:
                u = next(c for c in zip(*Q) if min(c) < 0)
                step = min(F(-x, y) for x, y in zip(w, u) if y < 0)
                v = [x+step*y for x, y in zip(w, u)]
                assert min(v) == 0 and min(mul(B, v)) > 0
            for s in H[0] | {0}:
                g = extend(H, s)
                if s:
                    verify_config(g, d, s)
                p = [q*Q[s][j]-(q-1)*Q[0][j]-int(j == 0) for j in range(m)] + [1]
                assert mul(zip(*matrix(g, q)), p) == [0]*(m+1)
                assert sum(p) and p[0] == (1-q if s else 1)
                if positive and not s:
                    assert min(p) > 0
                if positive and s:
                    C = [r[:] for r in B]
                    C[0][s] -= q
                    assert mul(zip(*C), Q[s]) == [(1-q)*int(j == s) for j in range(m)]
                equalizers += 1

    # Independent check of the matching identity used in (G4) and (G5).
    for code in range(1 << 12):
        rows = [(code >> (4*i)) & 15 for i in range(3)]
        used = {0}
        for r in rows:
            used |= {m | (1 << j) for m in used for j in range(4)
                     if r & (1 << j) and not m & (1 << j)}
        covers = []
        for I in range(8):
            R = 0
            for i, r in enumerate(rows):
                if I & (1 << i):
                    R |= r
            covers.append(3-I.bit_count()+R.bit_count())
        assert max(m.bit_count() for m in used) == min(covers)
    for q in range(3, 26):
        for c in (2, 3):
            for k in range(1, q*(c+3)+3):
                d = k+c
                values = [u+max(k, d-(u-1)//q) for u in range(1, q*d+2)]
                assert all(y-x in (0, 1) for x, y in zip(values, values[1:]))
                for r in range(k, d):
                    l = r
                    for _ in range(q-1):
                        l += max(k, d-(l-1)//q)
                    eta = l-r-(q-1)*k
                    assert eta >= 0
                    assert l-q*d == -q*(d-r)-(q-1)*(r-k)+eta
    # The coefficient checks for (G6)-(G8), plus boundary substitutions.
    z = F(1, 320)+F(1, 57600)
    assert (F(1, 16)-F(1, 360))**2 > z
    assert 1-F(1, 180)-24*z >= F(11, 12)
    assert F(1, 2)+F(1, 32)+F(1, 24)+F(1, 320)+F(3, 720) <= F(7, 12)
    assert (F(11, 12)-F(7, 12))*F(1, 24)-F(7, 2*24**2) == F(1, 128)
    assert 4*(F(1, 128)-F(1, 8*180)) > F(1, 40)
    assert F(1, 160)+F(1, 720) < F(1, 128)
    assert (F(1, 12)-F(1, 1000))**2 > F(1, 200)
    assert 1-F(1, 180)-F(1, 10) > F(4, 5)
    assert 1-(1-F(1, 12)-F(1, 10)-F(1, 1000))*F(1, 2) <= F(3, 5)
    for h in range(5, 1025):
        d = 40*h*h
        q = 2*d-h
        s, t = h//2, (h+1)//2
        assert 4*d > (h+3)**2+(h+2)**2
        assert 4*(comb(t+2, 2)+comb(s+2, 2)) <= (h+3)**2
        assert 4*(comb(t, 2)+comb(s, 2)) <= h*h
        assert 320*comb(t-1, 2) <= d and 8*(h-2) <= h*h
        assert 180*(h-1) <= d and 360*(t-1) <= d
        assert 160*t*(t-1) <= d
        assert 8*(q//2) > 5*d and 8*q >= 15*d
    assert (above, splits, signs, equalizers) == (10, 40, [5, 5], 35)
    print("Gate 17 controls", above, "free at qD+2,", splits, "splits,",
          signs, "nonfree inverse signs,", equalizers, "equalizers,",
          4096, "matchings,", 1020, "Shen boundary substitutions")


def check_residual106():
    """Tests for the three-cutoff, excess-six zero-diagonal residue."""
    from itertools import combinations, permutations, product
    idx = range(4)
    u, v = (1, 1, 2, 2), (2, 2, 1, 1)
    triple = ((0, 2), (2, 1), (0, 1))
    # Recompute the scalar order digit and all ordinary incidence types.
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    def types(edges):
        return sorted((r for r in product((-1, 0, 1), repeat=4)
                       if dot(u, r) % 3 == 1 and
                       all((r[i], r[j]) != (1, -1) for i, j in edges)),
                      key=lambda r: (sum(map(abs, r)), r))

    def adj(x, y):
        return not any(a == -1 and b == 1 for a, b in zip(x, y))

    for edges in ((), triple):
        c = sum(v[i]*u[j] for i, j in edges)
        assert c == (7 if edges else 0)
        allowed = []
        for t in range(3, 30, 3):
            h = (t-6)//3 + 8 - 3*c
            n = 3*t+2
            total = 12-3*(12*t+24)+9*(12*t*t+16*t+4*c)
            if h % 3 == 1 and (total+3*n*h) % 27 == 0:
                allowed.append(t)
        assert allowed == ([3] if edges else [12])
        R = types(edges)
        assert len(R) == (20 if edges else 27)
        for r in R:
            w = sum(a if k==1 else b if k==-1 else 0 for a,b,k in zip(u,v,r))
            assert w in (1, 4, 7)
            assert (w == 7) == (0 not in r and max(r.count(1), r.count(-1)) == 3)
        assert 16 + 8 - sum(u[j]+v[i] for i, j in edges) == (15 if edges else 24)

    # Singleton exception in a putative module. The coefficients of m
    # cancel identically. A positive first sign makes a directed triangle.
    for a, b in product((1, 2), repeat=2):
        k = [((1-b-r*a)*b+1) % 3-1 for r in (-1, 1, 0)]
        assert sum(k) == 0
        assert k[0] == 1 or dot(k, (a, 2-a, -2))-1 != 2*a-3

    # Mixed two-exception module. Enumerate the possible two-step route
    # through the module from the weight-two outsider to weight one.
    for edges in ((), triple):
        feasible = []
        for h, j in product((0, 1), (2, 3)):
            W = set(idx)-{h, j}
            for root in (h, j, None):
                ext = {h, j}-{root}
                if any(len({((a, s) in edges, (s, a) in edges)
                            for a in W}) > 1 for s in ext):
                    continue
                assert (h, j) not in edges and (j, h) not in edges
                if j in ext and not all((j, a) in edges for a in W):
                    continue
                if h in ext and not all((a, h) in edges for a in W):
                    continue
                feasible.append((h, j, root))
        assert feasible == ([(1, 3, 3)] if edges else [])
    assert not any((r[0], r[1], r[3]) == (1, 1, -1) for r in types(triple))

    # Integer Phase I. Each infeasible leaf is checked against the actual
    # system by a separating linear combination. Feasible nodes are checked
    # by substitution with a positive common denominator.
    def lp(A, b):
        k = len(b)
        n = len(A[0])
        for i, v in enumerate(b):
            if v < 0:
                b[i] = -v
                A[i] = [-z for z in A[i]]
        orig = [r.copy() for r in A]
        rhs = b.copy()
        for i, r in enumerate(A):
            r.extend((int(i == j) for j in range(k)))
            r.append(b[i])
        cost = list(map(sum, zip(*A)))
        for j in range(k):
            cost[n + j] -= 1
        A.append(cost)
        basis = list(range(n, n + k))
        den = 1
        while cost[-1]:
            j = next((i for i, a in enumerate(cost[:-1]) if a > 0), None)
            if j is None:
                y = [den + a for a in cost[n:-1]]
                assert sum((a * b for a, b in zip(y, rhs))) == cost[-1] > 0
                assert all((sum((a * b for a, b in zip(y, col))) <= 0 for col in zip(*orig)))
                return None
            m = None
            for i, r in enumerate(A[:-1]):
                if r[j] <= 0:
                    continue
                if m is None or r[-1] * A[m][j] < A[m][-1] * r[j] or (r[-1] * A[m][j] == A[m][-1] * r[j] and basis[i] < basis[m]):
                    m = i
            assert m is not None
            basis[m] = j
            u = A[m]
            w = u[j]
            for i, r in enumerate(A):
                if i == m:
                    continue
                x = r[j]
                if x or w != den:
                    r[:] = [(a * w - x * c) // den for a, c in zip(r, u)]
            den = w
        x = [0] * n
        for i, j in enumerate(basis):
            if j < n:
                x[j] = A[i][-1]
        assert den > 0 and min(x) >= 0 and all((sum((a * b for a, b in zip(row, x))) == den * v for row, v in zip(orig, rhs)))
        return x, den

    def test(edges, cap):
        stats = [0, 0, 0, 0]  # roots, rejection leaves, path forks, growth forks
        def branch(rows, required, cuts):
            # Each ordinary incidence multiplicity and t are nonnegative.
            A, b, slack = [], [], []
            def add(coeffs, time_coeff, rhs, equality=False):
                A.append(list(coeffs)+[time_coeff])
                b.append(rhs)
                if not equality:
                    slack.append(len(A)-1)

            add([1]*len(rows), -3, -2, True)
            for i in idx:
                for sign in (1, -1):
                    degree = (v if sign == 1 else u)[i]
                    internal = sum((j if sign == 1 else h) == i for h, j in edges)
                    add((int(r[i] == sign) for r in rows), -1, degree-internal, True)
            for i, j in permutations(idx, 2):
                if (i, j) not in edges and (j, i) not in edges:
                    z = sum((i, k) in edges and (k, j) in edges for k in idx)
                    add((int(r[i] == -1 and r[j] == 1) for r in rows), 0, 2-z)

            def go(r, s, d):
                return adj(r, s) if d == 1 else adj(s, r)

            def path(r, j, d):
                z = sum(r[k] == d and ((k, j) if d == 1 else (j, k)) in edges
                        for k in idx)
                return [int(go(r, s, d) and s[j] == d) for s in rows], 2-z

            for r in required:
                add((int(r == s) for s in rows), 0, 1)
                for d in (1, -1):
                    add((3*int(go(r, s, d))-2*int(r == s) for s in rows),
                        -3, 1-3*r.count(d))
                    for j in idx:
                        if r[j] == 0:
                            coeffs, z = path(r, j, d)
                            add(coeffs, 0, z)
            add([0]*len(rows), 1, 30 if edges else 12)
            add([0]*len(rows), -1, -cap)
            for G, d, r in cuts:
                add((3*int(go(r, s, d) and s not in G)+int(s in G) for s in rows),
                    -3, 1-3*r.count(d))
            sol = lp([a+[-int(h == j) for h in slack] for j, a in enumerate(A)], b)
            if sol is None:
                stats[1] += 1
                return
            x, den = sol
            t = x[len(rows)]
            counts = {r: z for r, z in zip(rows, x) if z}
            for r in counts:
                if r in required:
                    continue
                for d in (1, -1):
                    for j in idx:
                        if r[j]:
                            continue
                        coeffs, z = path(r, j, d)
                        if dot(coeffs, x) < den*z:
                            stats[2] += 1
                            branch([s for s in rows if s != r], required, cuts)
                            branch(rows, required+[r], cuts)
                            return
            for d in (1, -1):
                possible = [r for r in counts if r.count(-d) >= 2]
                for size in range(1, 5):
                    for G in combinations(possible, size):
                        total = sum(counts[r] for r in G)
                        if any(3*sum(z for s, z in counts.items()
                                     if go(r, s, d) and s not in G)+total >=
                               3*t+den*(1-3*r.count(d)) for r in G):
                            continue
                        stats[3] += 1
                        if not any(r in required for r in G):
                            branch([s for s in rows if s not in G], required, cuts)
                        for r in G:
                            branch(rows, required if r in required else required+[r],
                                   cuts+[(G, d, r)])
                        return
            raise AssertionError("unexcluded incidence relaxation")

        R = types(edges)
        H = [r for r in R if max(r.count(-1), r.count(1)) == 3]
        assert len(H) == (6 if edges else 8)
        # Reversal and swapping the two classes, and arbitrary permutations
        # within each class, act on the independent exceptional set.
        def orbit(mask):
            for a, b, rev in product((0, 1), repeat=3):
                perm = [a, 1-a, 2+b, 3-b]
                if rev:
                    perm = perm[2:]+perm[:2]
                yield sum(1 << H.index(tuple((1-2*rev)*r[i] for i in perm))
                          for j, r in enumerate(H) if mask >> j & 1)
        for mask in range(1 << len(H)):
            Y = [r for j, r in enumerate(H) if mask >> j & 1]
            if not any(0 not in r for r in Y):
                continue
            if not edges and mask != min(orbit(mask)):
                continue
            stats[0] += 1
            branch([s for s in R if s not in H or s in Y], Y, [])
        return tuple(stats)

    ans = [test((), 12), test(triple, 84)]
    print("E=6 residue, roots/leaves/path forks/growth forks", ans)
    assert ans == [(49, 49, 0, 0), (48, 71, 12, 9)]
    # Sum the four signed digits. Two unknown bilinear moments remain.
    for t0, z in ((12, 0), (30, 7)):
        for j in range(9):
            t = t0+27*j
            n = 3*t+2
            c = t//3+6-3*z
            for L, R in product(range(9), range(3)):
                terms = [12*t+20, 12*t*t+16*t+4*z,
                         12*t**3+16*t*t+2*t*z+5*L,
                         12*t**4+16*t**3+2*t*t*z+2*t*L+6*R]
                rhs = sum((-3)**i*h for i, h in enumerate(terms))-n*(c+9*L-27*R)
                assert rhs % 9 == 0
                assert (rhs//9 - (2-2*j+3*(L-R))) % 9 == 0

    # Algebraic controls for the block inverse and local diagonal expansion.
    from fractions import Fraction
    def matmul(A, B):
        return [[dot(r, s) for s in zip(*B)] for r in A]
    def diff(A, B):
        return [[a-b for a, b in zip(r, s)] for r, s in zip(A, B)]
    def eye(n):
        return [[int(i==j) for j in range(n)] for i in range(n)]
    def inv(A):
        n = len(A)
        B = [list(map(Fraction, r+s)) for r, s in zip(A, eye(n))]
        for j in range(n):
            k = next(i for i in range(j, n) if B[i][j])
            B[j], B[k] = B[k], B[j]
            B[j] = [Fraction(z, B[j][j]) for z in B[j]]
            for i in range(n):
                if i != j:
                    B[i] = [a-B[i][j]*b for a, b in zip(B[i], B[j])]
        return [r[n:] for r in B]

    for n in (5, 8, 11):
        m = n-4
        A = [[int((j-i) % n in range(1, 1+(n-1)//3)) for j in range(n)] for i in range(n)]
        M = [[int(i==j)+3*a for j, a in enumerate(r)] for i, r in enumerate(A)]
        N = [[a-1 for a in r] for r in M]
        B = [r+[1] for r in M]+[[1]*(n+1)]
        G = inv([r[:m] for r in B[:m]])
        C = [r[m:] for r in B[:m]]
        D = [r[:m] for r in B[m:]]
        F = [r[m:] for r in B[m:]]
        GC, DG = matmul(G, C), matmul(D, G)
        R = inv(diff(F, matmul(DG, C)))
        x = matmul(GC, R)
        y = matmul(R, DG)
        P = [[a+b for a,b in zip(r,s)] for r,s in zip(G,matmul(x,DG))]
        T = [r+[-a for a in s[:-1]] for r, s in zip(P, x)]
        T += [[-a for a in r]+s[:-1] for r,s in zip(y[:4], R[:4])]
        assert T == inv(N) and matmul(T, N) == eye(n)
        powers = [eye(n)]
        for _ in range(5):
            powers.append(matmul(powers[-1], A))
        H = inv(M)
        for i in range(n):
            a = H[i][i]-1-81*powers[4][i][i]+243*powers[5][i][i]
            assert a.numerator % 729 == 0 and a.denominator % 3 != 0
    print("E=6 order/cycle carry cases", 2*9*9*3, "Schur checks", 3)
    # Two nonfree algebraic examples with the exact exceptional degrees.
    # Build the ordinary incidence by a bipartite unit-capacity flow.
    # Lower cycle terms and the diagonal defect are retained, not set to zero.
    for edges in ((), triple):
        t = 6
        n = 3*t+2
        S = set(idx)
        U = [*u]+[0]*(n-4)
        V = [*v]+[0]*(n-4)
        cap = [[0]*(2*n+2) for _ in range(2*n+2)]
        start, sink = 2*n, 2*n+1
        for i in range(n):
            cap[start][i] = t+U[i]-sum(h == i for h, j in edges)
            cap[n+i][sink] = t+V[i]-sum(j == i for h, j in edges)
            for j in range(n):
                cap[i][n+j] = int(i != j and not (i in S and j in S))
        while any(cap[start]):
            par = {start: None}
            queue = [start]
            for i in queue:
                for j, value in enumerate(cap[i]):
                    if value and j not in par:
                        par[j] = i
                        queue.append(j)
            assert sink in par
            j = sink
            while j != start:
                i = par[j]
                cap[i][j] -= 1
                cap[j][i] += 1
                j = i
        A = [[cap[n+j][i]+int((i,j) in edges) for j in range(n)] for i in range(n)]
        assert list(map(sum, A)) == [t+x for x in U]
        assert list(map(sum, zip(*A))) == [t+x for x in V]
        M = [[int(i==j)+3*a for j, a in enumerate(row)] for i, row in enumerate(A)]
        N = [[a-1 for a in row] for row in M]
        T, H = inv(N), inv(M)
        X, Y = list(map(sum, T)), list(map(sum, zip(*T)))
        x, y = list(map(sum, H)), list(map(sum, zip(*H)))
        W = sum(x)
        assert matmul(T,N) == matmul(N,T) == eye(n)
        powers = [eye(n)]
        for _ in range(5):
            powers.append(matmul(powers[-1], A))
        assert any(powers[2][i][i]+powers[3][i][i] for i in range(n))
        aa = [[dot(row,U) for row in P] for P in powers]
        bb = [[dot(col,V) for col in zip(*P)] for P in powers]
        z, L, R = [dot(V, a) for a in aa[1:4]]
        assert z == (7 if edges else 0)
        g = 1+3*t
        for i in range(n):
            assert 3*dot(T[i], U) == X[i]+1
            assert 3*dot([r[i] for r in T], V) == Y[i]+1
            assert x[i]*y[i] == (W-1)*(H[i][i]-T[i][i])
            for j in S:
                assert dot(T[i], [row[j] for row in M]) == X[i]+(i==j)
                assert dot(M[i], [row[j] for row in T]) == Y[j]+(i==j)
            digits = [aa[h][i]+bb[h][i]+sum(aa[r][i]*bb[h-1-r][i] for r in range(h))
                      -int(h==1 and i in S) for h in range(1,5)]
            phi = 1+9*sum((-3)**j*a for j,a in enumerate(digits))
            assert (g*g*x[i]*y[i]-phi).numerator % 729 == 0
            factor = 1+9*(t//3+6-3*z+9*L-27*R)
            diag = sum((-3)**j*powers[j][i][i] for j in range(6))
            assert (factor*(diag-T[i][i])-phi).numerator % 729 == 0
    print("E=6 nonfree degree and deletion-identity controls", 2)



def check_moment106():
    """Four exceptions. All support, reachability and digit checks are integral."""
    from itertools import combinations, product
    from math import gcd
    from collections import Counter

    idx = range(4)
    pairs = tuple(combinations(idx, 2))
    vertices = [r for r in product((-1, 0, 1), repeat=4)
                if all((r[i], r[j]) != (1, -1) for i, j in pairs)]
    assert len(vertices) == 48

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    def det(a, b, c):
        return (a[0] * (b[1]*c[2] - b[2]*c[1]) +
                a[1] * (b[2]*c[0] - b[0]*c[2]) +
                a[2] * (b[0]*c[1] - b[1]*c[0]))

    def cross(a, b, c, d):
        x, y, z, t = [(j-i, k-i, l-i) for i, j, k, l in zip(a, b, c, d)]
        return (det(y, z, t), -det(x, z, t), det(x, y, t), -det(x, y, z))

    # Each requested witness becomes a bit mask of rows which supply it.
    demands = []
    for bits in product((0, 1), repeat=6):
        edges = tuple(e for flag, e in zip(bits, pairs) if flag)
        conditions = set()
        for sign in (-1, 1):
            graph = edges if sign == 1 else tuple((j, i) for i, j in edges)
            nbr = [{i for i, j in graph if j == k} for k in idx]
            for i in idx:
                if len(nbr[i]) < 3:
                    conditions.add((sign, i, -1))
                for j in idx:
                    if i != j and j not in nbr[i] and len(nbr[i]-nbr[j]) < 2:
                        conditions.add((sign, i, j))
        demands.append((edges, conditions))

    def mask_for(z, i, j):
        return sum(1 << k for k, r in enumerate(vertices)
                   if r[i] == z and (j == -1 or r[j] != z))

    masks = {p: mask_for(*p) for _, cond in demands for p in cond}
    universal = [masks[p] for p in set.intersection(*(cond for _, cond in demands))]
    tests = [(e, tuple(masks[p] for p in cond)) for e, cond in demands]

    def passes(code, query):
        return all(code & m for m in query)

    def valid(code):
        if passes(code, universal):
            for e, query in tests:
                if passes(code, query):
                    yield e

    def missing(code):
        return all(code & z for z in missed)

    missed = [sum(1 << k for k, r in enumerate(vertices) if r[i] == r[j] == 0)
              for i, j in pairs]

    # Affine dimension at most two gets embedded in a generated plane.
    old_planes = 0
    for a, b, c in combinations(vertices, 3):
        x = [(j-i, k-i) for i, j, k in zip(a, b, c)]
        pivot = next(((i, j) for i, j in pairs if
                      x[i][0]*x[j][1] != x[i][1]*x[j][0]), None)
        if pivot is None:
            continue
        i, j = pivot
        other = [h for h in idx if h not in pivot]
        def inside(r):
            return all(det((*x[i], r[i]-a[i]), (*x[j], r[j]-a[j]),
                           (*x[h], r[h]-a[h])) == 0 for h in other)
        code = sum(1 << k for k, r in enumerate(vertices) if inside(r))
        if next(valid(code), None) is not None:
            old_planes += 1
            assert not missing(code)
    assert old_planes == 4

    planes = {}
    for a, b, c, d in combinations(vertices, 4):
        v = cross(a, b, c, d)
        g = gcd(*v)
        if not g:
            continue
        s = g if next(x for x in v if x) > 0 else -g
        w = tuple(x // s for x in v)
        key = (w, dot(a, w))
        planes[key] = max(planes.get(key, 0), g)
    assert len(planes) == 12706

    # All actual ordinary types are present in R. An arc from r to s is
    # forbidden if there is a return of length at most seven via S.
    def abstract_connected(rows, edges):
        adj = [set() for _ in range(4 + len(rows))]
        for i, j in edges:
            adj[i].add(j)
        for a, r in enumerate(rows, 4):
            for i, v in enumerate(r):
                if v == 1:
                    adj[a].add(i)
                if v == -1:
                    adj[i].add(a)

        def visit(i, length):
            seen = {i}
            for _ in range(length):
                seen = seen.union(*(adj[j] for j in seen))
            return seen

        via = [visit(i, 5) for i in idx]
        for a, r in enumerate(rows, 4):
            for b, s in enumerate(rows, 4):
                if not any(j in via[i] for i in idx if s[i] == 1
                           for j in idx if r[j] == -1):
                    adj[a].add(b)
        return all(len(visit(i, len(adj))) == len(adj) for i in idx)

    extra = Counter()
    old = []
    offsets = []
    central = {}
    for (w, c), g in planes.items():
        ids = [i for i, r in enumerate(vertices) if dot(r, w) == c]
        code = sum(1 << i for i in ids)
        if next(valid(code), None) is None:
            continue
        old.append((c, 2*g*dot(w, w)))
        if not missing(code):
            continue
        count = 0
        # Once a determinant is primitive, every superset remains primitive.
        for size in range(4, len(ids)+1):
            for sub in combinations(ids, size):
                bits = sum(1 << i for i in sub)
                if not missing(bits):
                    continue
                rows = [vertices[i] for i in sub]
                if c:
                    for edges in valid(bits):
                        count += 1
                        assert not abstract_connected(rows, edges)
                    continue
                if next(valid(bits), None) is None:
                    continue
                count += 1
                if not sum(w) and all(sum(w[k] for k in idx if r[k]==1)==0 for r in rows):
                    R=[(*r[1:],r.count(-1)) for r in rows]
                    def det4(a,b,c,d):
                        return dot(a, cross((0,)*4,b,c,d))
                    g=0
                    for t in combinations(R[1:],4):
                        g=gcd(g,det4(*[tuple(j-i for i,j in zip(R[0],r)) for r in t]))
                    extra[g]+=1
                    assert g in (0, 2, 4)
                    if g != 2:
                        for edges in valid(bits):
                            impact = sum(w[i]-w[j] for i, j in edges)//2
                            assert abs(impact) <= int(g == 4)
                g0 = 0
                for b, d, e in combinations(rows[1:], 3):
                    g0 = gcd(g0, *cross(rows[0], b, d, e))
                    if g0 == 1:
                        break
                assert g0 == 1
        if c:
            offsets.append(count)
        else:
            central[w] = count
            if sum(w):
                # Reverse graph and reverse column order for the second case.
                reverse = sum(w) == 1
                assert w in [(1, 1, -2, -1), (1, 2, -1, -1)]
                f = (1, 1, -1, -1)
                for i in ids:
                    r = tuple(-x for x in vertices[i][::-1]) if reverse else vertices[i]
                    assert sum(f[k] for k in idx if r[k] == -1) >= 0
                for edges in valid(code):
                    e = [(3-j, 3-i) for i, j in edges] if reverse else edges
                    assert (0, 2) in e and (1, 2) in e
                    assert all(sum(f[i] for i, j in e if j == k) >= (k == 2)
                               for k in range(3))
    assert extra == {2: 210, 0: 1, 4: 1}
    # A nonzero b would give q | g*b^2. Lift the unique residue at 9.
    survivors = set()
    for g, lim in [(2, 4), (4, 1)]:
        for b in range(1, lim+1):
            for q in range(8, g*b*b+1):
                for a in range(q):
                    if (4*a-b) % q == 0 and g*a*a % q == 0:
                        survivors.add((g,b,q,a))
    assert survivors == {(2, 3, 9, 3)}
    assert all(2*a*a % 81 for a in range(3, 81, 9))
    print("Separate balance, augmented gcd histogram", sorted(extra.items()),
          "no nonzero moments after the extra digit")
    assert len(old) == 51 and max(z for _, z in old) == 88
    assert sum(not c for c, _ in old) == 5 and max(z for c, z in old if not c) == 56
    assert sorted(offsets) == [4, 4, 8, 8, 16, 16, 20, 41, 41, 94, 94]
    assert central == {(1, -1, -1, 1): 640, (1, -1, 1, -1): 544,
                       (1, 1, -1, -1): 148, (1, 1, -2, -1): 6, (1, 2, -1, -1): 6}

    # Residues of the positive scaled carries. Here Q is q mod 32 and
    # t0 is (4*alpha-b)/q mod 4, unrelated to the order parameter.
    floor = {}
    freq = Counter()
    for w in central:
        if sum(w):
            continue
        for edges, _ in demands:
            b = sum(w[i]-w[j] for i, j in edges) // 2
            r = [sum(w[j] for i, j in edges if i == k) -
                 sum(w[i] for i, j in edges if j == k) for k in idx]
            assert sum(r) == -2*b and abs(b) <= 4
            assert all(4*b*v - b*b < 16 for v in r)
            for Q, t0 in product(range(32), range(4)):
                if (b + t0*Q) % 4:
                    continue
                m = sum(1 + (4*t0*v - 2*b*t0 - Q*t0*t0 - 1) % 16 for v in r)
                if (m*Q - 12*b*b) % 32:
                    m += 16
                    if (m*Q - 12*b*b) % 32:
                        continue
                key = (abs(b), Q % 4)
                floor[key] = min(floor.get(key, m), m)
                freq[key] += 1
    assert sum(freq.values()) == 6144
    assert [[floor.get((b, j), 0) for j in idx] for b in range(5)] == [
        [16, 64, 32, 64], [0, 12, 0, 20], [0, 16, 8, 16],
        [0, 12, 0, 20], [16, 64, 32, 64]]
    print("Four exceptions: 12706 hyperplanes, 51 initial, 11 offset planes excluded",
          sum(offsets), "cases,", sum(central.values()), "primitive supports,",
          sum(freq.values()), "carry checks")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_layers106()
    check_contractions106()
    check_cells106()
    check_gate106()
    check_residual106()
    check_moment106()
    print("DATG 106 exact verification passed")


if __name__ == "__main__":
    main()



