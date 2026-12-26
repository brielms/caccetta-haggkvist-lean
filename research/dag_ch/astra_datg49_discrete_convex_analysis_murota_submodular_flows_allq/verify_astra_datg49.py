#!/usr/bin/env python3
"""Exact finite regression suite for DATG 49. Run with -B -W error."""
from fractions import Fraction
from itertools import combinations, product
from math import floor, ceil
import resource


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def shift(x, i, j):
    return tuple(a - (i == k) + (j == k) for k, a in enumerate(x))


def check_exchange(F):
    for x, y in product(F, repeat=2):
        for i, a in enumerate(x):
            if a > y[i]:
                for j in [-1] + [k for k, b in enumerate(y) if b > x[k]]:
                    s, t = shift(x, i, j), shift(y, j, i)
                    if s in F and t in F and F[x] + F[y] >= F[s] + F[t]:
                        break
                else:
                    raise AssertionError((x, y, i))


def check_midpoints(table):
    for x, y in product(table, repeat=2):
        lo = tuple((a+b)//2 for a, b in zip(x, y))
        hi = tuple((a+b+1)//2 for a, b in zip(x, y))
        assert table[lo]+table[hi] <= table[x]+table[y]


def value_table(plans):
    table = {}
    for x, c in plans:
        if x not in table or c < table[x]:
            table[x] = c
    return table


def assignment(n, lists, toll, disposal):
    def enumerate_plans():
        opts = [tuple(S) + ((-1,) if disposal else ()) for S in lists]
        for dest in product(*opts):
            yield (tuple(dest.count(i) for i in range(n)),
                   sum(toll[j][i] for j, i in enumerate(dest) if i != -1))
    return value_table(enumerate_plans())


def div(n, edges, f):
    z = [0]*n
    for (i, j), a in zip(edges, f, strict=True):
        z[i] += a
        z[j] -= a
    return tuple(z)


def interval(q, d):
    n = q*d+1
    return [(i, (i+j) % n) for i in range(n) for j in range(1, d+1)]


def distances(n, edges):
    D = [[0 if i == j else n+1 for j in range(n)] for i in range(n)]
    for i, j in edges:
        D[i][j] = 1
    for k, i, j in product(range(n), repeat=3):
        D[i][j] = min(D[i][j], D[i][k]+D[k][j])
    return D


def subsets(n):
    return [frozenset(i for i in range(n) if m >> i & 1) for m in range(1 << n)]


def check_prices():
    for q in range(2, 6):
        n = q+1
        E = interval(q, 1)
        costs = [j % 3 - 1 for i, j in E]
        F = value_table((div(n, E, f), dot(costs, f)) for f in product(range(2), repeat=n))
        check_exchange(F)
        Z = {x: 0 for x in F}
        V = range(n)
        cutrows = [(S, sum(i in S and j not in S for i, j in E)) for S in subsets(n)]
        for z in product(range(-1, 2), repeat=n):
            assert (z in Z) == (sum(z) == 0 and all(sum(z[i] for i in S) <= b
                                                    for S, b in cutrows))
        prices = list(product(range(-1, 2), repeat=n))
        def arc(p, c):
            return sum(max(0, p[i]-p[j]-a) for (i, j), a in zip(E, c))
        for table, cost in ((F, costs), (Z, [0]*n)):
            H = {p: arc(p, cost) for p in prices}
            for p, v in H.items():
                assert v == max(dot(p, z)-c for z, c in table.items())
            if n <= 5:
                check_midpoints(H)
                # Every divergence admits a supporting integral price. Search
                # a normalized box a little larger than the midpoint box.
                need = set(table)
                for p in product(range(-n, 1), repeat=n):
                    if max(p) != 0:
                        continue
                    h = arc(p, cost)
                    need = {z for z in need if dot(z, p)-h != table[z]}
                    if not need:
                        break
                assert not need
        bell = {p: 0 for p in prices if all(p[j]-p[i] <= 1 for i, j in E)}
        if n <= 5:
            check_midpoints(bell)
        D = distances(n, E)
        # Pinned Bellman conjugate. Enumerate feasible cyclic differences,
        # and independently route the positive and negative units.
        labels = []
        for diff in product(range(1-n, 2), repeat=n-1):
            if -sum(diff) <= 1:
                labels.append(tuple(sum(diff[:i]) for i in V))
        assert all(max(p[j]-p[i] for p in labels) == D[i][j] for i in V for j in V)
        for i, j, a, b in product(V, repeat=4):
            assert max(p[j]+p[b]-p[i]-p[a] for p in labels) == min(
                D[i][j]+D[a][b], D[i][b]+D[a][j])
        if n > 4:
            continue
        lists = [tuple(i for i in V if D[i][j] <= q-1) for j in V]
        toll = [[(2*j+i*i) % 3-1 for i in V] for j in V]
        for opt in (False, True):
            K = assignment(n, lists, toll, opt)
            check_exchange(K)
            def price(p):
                return sum(max([p[i]-toll[j][i] for i in P]+([0] if opt else []))
                           for j, P in enumerate(lists))
            H = {p: price(p) for p in prices}
            check_midpoints(H)
            for p, h in H.items():
                assert h == max(dot(p, x)-v for x, v in K.items())
            need = set(K)
            for p in product(range(-4, 5), repeat=n):
                h = price(p)
                need = {x for x in need if dot(x, p)-h != K[x]}
                if not need:
                    break
            assert not need
            # Exact common rounding, including half-integral ties.
            for z in product(range(-1, 2), repeat=n):
                p = tuple(Fraction(i, 2) for i in z)
                for fun in (price, lambda y: arc(y, costs)):
                    assert 2*fun(p) == fun(tuple(map(floor, p))) + fun(tuple(map(ceil, p)))
    print("Cut, Bellman and assignment conjugates, envelopes and exchanges passed")


def cut_rank(D, w, r):
    return {S: sum(w[j] for j in range(len(w)) if j not in S and
                   any(D[i][j] <= r for i in S)) for S in subsets(len(w))}


def trace_rank(rank, groups):
    def eligible(F, T):
        return all(A <= F if k in T else A.isdisjoint(F) for k, A in enumerate(groups))
    return {T: min(c for F, c in rank.items() if eligible(F, T))
            for T in subsets(len(groups))}


def pin(D, rank, i, j, s):
    P = {a for a in range(len(D)) if D[i][a] <= j}
    N = {a for a in range(len(D)) if 0 < D[a][i] <= s}
    assert P.isdisjoint(N)
    return min(c for S, c in rank.items() if P <= S and not N & S)


def check_substitution():
    for q in range(2, 6):
        for d in (1, 2):
            E = interval(q, d)
            n = q*d+1
            D = distances(n, E)
            assert all(D[i][j] == (((j-i) % n)+d-1)//d for i, j in product(range(n), repeat=2))
            for r in range(1, q+1):
                rank = cut_rank(D, [1]*n, r)
                for S, v in rank.items():
                    if S:
                        gaps = [next(k for k in range(n) if (i+k+1) % n in S) for i in S]
                        assert v == sum(min(g, r*d) for g in gaps)
                if r == 1:
                    for j in range(q):
                        for s in range(1, q-j+1):
                            assert pin(D, rank, 0, j, s) == d
                            groups = [{a for a in range(n) if D[0][a] <= j},
                                      {a for a in range(n) if 0 < D[a][0] <= s}]
                            assert trace_rank(rank, groups)[frozenset([1])] == min(d, 1+j*d)
        # A cycle substituted into slot zero, with unequal item weights.
        m, n = q+1, 2*q+1
        base = interval(q, 1)
        blocks = [tuple(range(m))]+[(m+i,) for i in range(q)]
        loc = [0]*m + list(range(1, m))
        E = base + [(a, b) for i, j in base for a in blocks[i] for b in blocks[j]]
        D, G = distances(n, E), distances(m, base)
        w = [1+(j % 3) for j in range(n)]
        W = [sum(w[j] for j in H) for H in blocks]
        for r in range(1, q+1):
            rank = cut_rank(D, w, r)
            for S, val in rank.items():
                U = {i for j in S for i in range(m) if 0 < G[loc[j]][i] <= r}
                internal = {j for i in S for j in blocks[loc[i]] if i == j or
                            (loc[i] == 0 and G[i][j] <= r)}
                assert val + sum(w[j] for j in S) == (
                    sum(W[i] for i in U)+sum(w[j] for j in internal if loc[j] not in U))
            if r == 1:
                inner, outer = cut_rank(G, w[:m], 1), cut_rank(G, W, 1)
                for i in range(n):
                    for j in range(q):
                        for s in range(1, q-j+1):
                            assert pin(D, rank, i, j, s) == pin(G, outer, loc[i], j, s) + (
                                pin(G, inner, i, j, s) if not loc[i] else 0)
        if n > 7:
            continue
        # Compare complete cost tables for internal and joining arcs with
        # direct flow enumeration on a substitution. Unit arc boxes.
        def boundary_table(arcs):
            prices = [(2*i-j) % 5-2 for i, j in arcs]
            return value_table((div(n, arcs, f), dot(prices, f))
                               for f in product(range(2), repeat=len(arcs)))
        joined = boundary_table(E[m:])
        inside = boundary_table(base)
        convolution = value_table((tuple(a+b for a, b in zip(x, y)), u+v)
                                  for x, u in joined.items() for y, v in inside.items())
        assert convolution == boundary_table(E)
        # Compare item-by-item delivery to the export and local receipt DP.
        idx = [0, 1, m, n-1]
        for r in (1, q):
            lists = [[a for a in range(n) if D[a][y] <= r] for y in idx]
            toll = [[(y+2*(a if loc[a] == loc[y] else loc[a])) % 5-2
                     for a in range(n)] for y in idx]
            F = assignment(n, lists, toll, False)
            choices = [[("i", a) for a in P if loc[a] == loc[y]] +
                       [("e", j) for j in range(m) if 0 < G[j][loc[y]] <= r]
                       for P, y in zip(lists, idx)]
            compressed = {}
            for plan in product(*choices):
                z = tuple(plan.count(("i", a)) for a in range(n))
                s = tuple(plan.count(("e", j)) for j in range(m))
                c = sum(row[a if kind == "i" else blocks[a][0]] for row, (kind, a)
                        in zip(toll, plan))
                compressed[z, s] = min(c, compressed.get((z, s), c))
            def lift():
                for (z, s), c in compressed.items():
                    for dest in product(*(blocks[j] for j in range(m) for _ in range(s[j]))):
                        yield tuple(v+dest.count(i) for i, v in enumerate(z)), c
            assert value_table(lift()) == F
            for p in [tuple((i*k+2) % 7-3 for i in range(n)) for k in range(7)]:
                assert max(dot(p, x)-v for x, v in F.items()) == sum(
                    max((p[a]-row[a] if kind == "i" else max(p[i] for i in blocks[a])
                         - row[blocks[a][0]]) for kind, a in P)
                    for P, row in zip(choices, toll))
    print("Cyclic gaps, contracted pins, additive tower and priced substitutions passed")


def check_frank():
    # Enumerate the actual projected system (10). An integral multiplier
    # vector and a feasible flow at the same value also solve the rational LP.
    count = 0

    def solve(b, n, E, lower, upper, c):
        nonlocal count
        assert b[frozenset()] == b[frozenset(range(n))] == 0
        assert all(b[S]+b[T] >= b[S & T]+b[S | T] for S in b for T in b)
        incidence = {S: tuple(int(i in S)-int(j in S) for i, j in E) for S in b}
        def mn(row):
            return sum(a*(l if a >= 0 else u) for a, l, u in zip(row, lower, upper))
        feasible = all(mn(row) <= b[S] for S, row in incidence.items())
        best = min((dot(c, f) for f in product(*(range(i, j+1) for i, j in zip(lower, upper)))
                    if all(dot(f, row) <= b[S] for S, row in incidence.items())), default=None)
        assert feasible == (best is not None)
        if not feasible:
            return None
        bound = max(map(abs, c), default=0)*n
        for tail in product(sorted(range(-bound, bound+1), key=abs), repeat=n-1):
            p = (0,)+tail
            levels = [frozenset(i for i in range(n) if p[i] >= k)
                      for k in range(min(p)+1, max(p)+1)]
            reduced = [a+p[i]-p[j] for a, (i, j) in zip(c, E)]
            dual = mn(reduced)-sum(b[S] for S in levels)
            assert dual <= best
            if dual == best:
                # Reconstruct the coefficients on the original inequality
                # rows without referring to the auxiliary flow network.
                assert all(a+sum(incidence[S][k] for S in levels) -
                           max(0, v)+max(0, -v) == 0
                           for k, (a, v) in enumerate(zip(c, reduced)))
                count += 1
                return best
        raise AssertionError("missing integral LP dual")

    for q in range(2, 7):
        D = distances(q+1, interval(q, 1))
        b = cut_rank(D, [1+(i % 2) for i in range(q+1)], 1)
        groups = [{0}, {1}, {q}]
        rho = trace_rank(b, groups)
        check_midpoints({p: sum(rho[frozenset(i for i in range(3) if p[i] >= t)]
                                for t in range(min(p)+1, max(p)+1))
                         for p in product(range(-1, 2), repeat=3)})
        E = [(0, 1), (1, 2), (2, 0), (0, 2)]
        for lo, hi in [([0]*4, [2]*4), ([1, -1, 0, 0], [2, 2, 1, 2]),
                       ([3, 0, 0, 3], [3, 0, 0, 3])]:
            for c in [[-2, 1, -1, 2], [2, -1, -2, -1], [1, 1, 1, 1]]:
                result = solve(rho, 3, E, lo, hi, c)
                assert (result is None) == (lo[0] == 3)
        # Co-disjoint counterexample to the disjoint subfamily test.
        cycle = interval(q, 1)
        assert all(min(dot(f, [int(u != i)-int(v != i) for u, v in cycle])
                       for f in product(range(2), repeat=q+1)) <= -1 for i in range(q+1))
        assert all(max(-x for x in div(q+1, cycle, f)) > -1
                   for f in product(range(2), repeat=q+1))
    for n in range(3, 5):
        q = n-1
        E = interval(q, 1)
        D = distances(n, E)
        for r in range(1, q+1):
            rank = cut_rank(D, [1]*n, r)
            for S in subsets(n):
                if not S:
                    continue
                K = r+1
                costs = [1-K*(int(i in S)-int(j in S)) for i, j in E]
                value = solve(rank, n, E, [0]*n, [n]*n, costs)
                assert value == -sum(max(0, K-min(D[i][j] for i in S))
                                     for j in range(n) if j not in S)
    print("Frank cut feasibility, infeasibility and projected integral LP duals", count)


def prefix_solution(n, jumps, B):
    arcs = []
    for i, length, cap in jumps+[(a, -1, 0) for a in range(n)]:
        turns, j = divmod(i+length, n)
        arcs.append((i, j, cap-turns*B))
    p = [0]*n
    for _ in range(n):
        changed = False
        for i, j, c in arcs:
            if p[j] > p[i]+c:
                changed = True
                p[j] = p[i]+c
        if not changed:
            break
    if changed:
        return None
    x = [p[i+1]-p[i] for i in range(n-1)]+[B+p[0]-p[-1]]
    assert min(x) >= 0 and sum(x) == B
    assert all(sum(x[(i+j) % n] for j in range(length)) <= cap for i, length, cap in jumps)
    return x


def check_ch():
    # Enumerate both sets of acceptable row vectors, independently of the
    # support-function separator. Include failed demands and nonconstant prices.
    for q in range(2, 6):
        n = q+1
        V = range(n)
        D = distances(n, interval(q, 1))
        Q = [tuple(i for i in V if 0 < D[0][i] <= j+1 and 0 < D[i][0] <= q-j)
             for j in range(1, q)]
        assert Q == [(i,) for i in range(2, n)]
        lists = Q+[(0, 1), (0, 1)]
        Y = assignment(n, lists, [[0]*n for _ in lists], True)
        Y = {x: 0 for x in Y if max(x) <= 1}
        check_exchange(Y)
        for k in (0, 1):
            Z = assignment(n, [(i,) for i in range(k, n)], [[0]*n for _ in V], True)
            opt = max(sum(x) for x in Y if x in Z)
            assert opt == n-k
            def support(T, p):
                return max(dot(x, p) for x in T)
            def sep(c, val):
                for p in product(*(range(max(0, a)+1) for a in c)):
                    other = tuple(a-b for a, b in zip(c, p))
                    h, g = support(Y, p), support(Z, other)
                    assert h+g >= val
                    if h+g == val:
                        assert all(dot(x, p)-h <= 0 for x in Y)
                        assert all(dot(x, c)-val <= dot(x, p)-h for x in Z)
                        return
                raise AssertionError("no separating price")
            sep([1]*n, opt)
            c = [(i+1) % 4-1 for i in V]
            sep(c, max(dot(x, c) for x in Y if x in Z))
            u = [1]*n
            assert min(sum(any(parts[i] == 0 for i in P) for P in lists)
                       +sum(u[i] for i in V if parts[i] == 1)
                       +sum(parts[i] == 2 for i in range(k, n))
                       for parts in product(range(3), repeat=n)) == opt
    for q, d in product(range(2, 9), range(1, 6)):
        n = q*d+1
        jumps = [(i, 1, 1) for i in range(n)]+[(i, d, d) for i in range(n)]
        x = prefix_solution(n, jumps, n)
        assert x == [1]*n and prefix_solution(n, jumps, n+1) is None
        assert all(x[j]+q*sum(x[j-i] for i in range(1, d+1)) == n for j in range(n))
        # The structural interval test at a larger order.
        N = n+q
        jumps = [(i, 1, 1) for i in range(N)]+[(i, d, d) for i in range(N)]
        x = prefix_solution(N, jumps, n)
        assert sum(x) == n and min(x) == 0
        assert max(x[j]+q*sum(x[j-i] for i in range(1, d+1)) for j in range(N)) <= n
        # The full-radius return positions are the d-element blocks.
        D = distances(n, interval(q, d))
        for j in range(1, q):
            assert [a for a in range(1, n) if D[0][a] <= j+1 and D[a][0] <= q-j] == (
                list(range(j*d+1, (j+1)*d+1)))
    # Exhaust one jump per start of length at most three, including wraps.
    for n in range(2, 7):
        for widths in product(range(1, min(n, 3)+1), repeat=n):
            jumps = [(i, w, 1) for i, w in enumerate(widths)]
            mx = max(sum(x) for x in product(range(2), repeat=n)
                     if all(sum(x[(i+k) % n] for k in range(w)) <= c for i, w, c in jumps))
            assert prefix_solution(n, jumps, mx) is not None
            assert prefix_solution(n, jumps, mx+1) is None
    # The cyclic interval lemma also applies to nonuniform lengths. The
    # smallest cover and a binary witness are computed independently.
    for n in range(4, 8):
        masks = range(1 << n)
        full = (1 << n)-1
        for lengths in product((1, 2), repeat=n):
            cells = [sum(1 << ((i+j) % n) for j in range(l)) for i, l in enumerate(lengths)]
            covered = [0]*(1 << n)
            for m in range(1, 1 << n):
                bit = m & -m
                covered[m] = covered[m-bit] | cells[bit.bit_length()-1]
            tau = min(m.bit_count() for m in masks if covered[m] == full)
            for q in range(2, tau):
                assert any(s.bit_count() == q*k+1 and
                           all((s & cell).bit_count() <= k for cell in cells)
                           for k in range(1, (n-1)//q+1) for s in masks)
    # Two return markets of adequate individual rank, with a strict
    # common deficit certified by the price of the second copy in layer zero.
    for q in range(2, 7):
        m, n = q+1, 2*(q+1)
        E = [(a, 2*((a//2+1) % m)+b) for a in range(n) for b in range(2)]
        D = distances(n, E)
        sets = []
        for j in range(m):
            r = 2*((j-2) % m)
            sets.append(tuple(i for i in range(n) if 0 < D[r][i] <= 2 and 0 < D[i][r] <= q-1))
            assert sets[-1] == (2*j, 2*j+1)
        assert all(sum(i == a for a, _ in E) == sum(i == b for _, b in E) == 2
                   for i in range(n))
        assert Fraction(1+2*q, n) < 1
        zeros = [[0]*n for _ in range(m)]
        x = tuple(int(i % 2 == 0) for i in range(n))
        assert sum(x) == m and max(x[i]+q*sum(x[a] for a, b in E if b == i)
                                   for i in range(n)) == m
        X, Y = [assignment(n, [(a,)]+sets[1:], zeros, True) for a in (0, 1)]
        assert max(map(sum, X)) == max(map(sum, Y)) == m
        assert max(map(sum, X.keys() & Y.keys())) == m-1
        assert max(x[1] for x in X) + max(sum(y)-y[1] for y in Y) == m-1
    print("Fenchel separators, return positions, CH rigidity and winding tests passed")


def check_score():
    """Enumerate score-lattice exchange, exact LP vertices, and cyclic optima."""
    from fractions import Fraction as F
    from itertools import combinations, product

    def exchange(X):
        for x, y in product(X, repeat=2):
            for i, a in enumerate(x):
                if a <= y[i]:
                    continue
                for j in [-1] + [j for j, b in enumerate(x) if b < y[j]]:
                    h = [(i == t) - (j == t) for t in range(len(x))]
                    if (tuple(b - u for b, u in zip(x, h)) in X and
                            tuple(b + u for b, u in zip(y, h)) in X):
                        break
                else:
                    return False
        return True

    def basis(A, rhs):
        B = [list(map(F, row)) + [F(v)] for row, v in zip(A, rhs)]
        for i in range(len(B)):
            k = next((j for j in range(i, len(B)) if B[j][i]), None)
            if k is None:
                return None
            B[i], B[k] = B[k], B[i]
            B[i] = [z / B[i][i] for z in B[i]]
            for j in range(len(B)):
                if j != i and B[j][i]:
                    B[j] = [v - B[j][i]*w for v, w in zip(B[j], B[i])]
        return [r[-1] for r in B]

    def inspect(q, n, E):
        V = range(n)
        O = [{j for a, j in E if i == a} for i in V]
        I = [{i for i, a in E if a == j} for j in V]
        C = [O[i] | {i} for i in V]
        M = [[int(i == j) + q*(i in I[j]) for i in V] for j in V]

        def feasible(x):
            return all(a >= 0 for a in x) and all(
                sum(b*a for b, a in zip(row, x)) <= q for row in M)

        X = {x for x in product(*(range(2 if o else q + 1) for o in O)) if feasible(x)}
        U, S = {i for i in V if O[i]}, {i for i in V if not O[i]}
        transitive = all(C[i] & C[k] for i, j, k in product(U, repeat=3)
                         if C[i] & C[j] and C[j] & C[k])
        assert exchange(X) == (all(not I[s] for s in S) and transitive)
        midpoint = all(tuple((a+b+1)//2 for a, b in zip(x, y)) in X and
                       tuple((a+b)//2 for a, b in zip(x, y)) in X
                       for x, y in product(X, repeat=2))
        assert midpoint == (not E)

        # For at most four vertices the graph on nonsinks is always perfect.
        assert n <= 4
        covered = all(any(I[i] | {i} <= I[s] for s in S) for i in U)
        conformal = all(any(set(T) <= I[s] for s in S)
                        for r in range(2, len(U)+1) for T in combinations(U, r)
                        if all(any({i, j} <= I[s] for s in S)
                               for i, j in combinations(T, 2)))
        rows = M + [[int(i == j) for i in V] for j in V]
        integral = True
        for B in combinations(range(2*n), n):
            z = basis([rows[j] for j in B], [q*(j < n) for j in B])
            if z is not None and feasible(z) and any(a.denominator != 1 for a in z):
                integral = False
                break
        assert integral == (covered and conformal)
        if E:
            s = next((j for j in S if I[j]), None)
            x = [F(0)]*n
            if s is not None:
                i = min(I[s])
                x[s], x[i] = 1, F(q-1, q)
                assert feasible(x) and q*x[i]+x[s] == q and x[i].denominator != 1
            else:
                j = max(V, key=lambda i: len(I[i]))
                m = len(I[j])
                x[j] = F(1, 2*q*m)
                for i in I[j]:
                    x[i] = (1-x[j]/q)/m
                T = I[j] | {j}
                assert feasible(x) and sum(x[i] for i in T) > 1
                assert all(sum(z[i] for i in T) <= 1 for z in X)

    pairs = list(combinations(range(3), 2))
    for orient in product((-1, 0, 1), repeat=3):
        E = {e[::s] for e, s in zip(pairs, orient) if s}
        inspect(2, 3, E)
    for q in range(2, 7):
        for E in [{(0, 1)}, {(0, 1), (1, 2)}, {(0, 1), (1, 2), (0, 2)},
                  {(0, 1), (0, 2), (1, 3), (2, 3)}]:
            inspect(q, 4, E)

    for q in range(2, 9):
        for d in range(1, 6):
            n = q*d + 1
            V = range(n)
            O = [{(i+t) % n for t in range(1, d+1)} for i in V]
            C = [O[i] | {i} for i in V]
            assert all(bool(C[i] & C[j]) == (min(abs(i-j), n-abs(i-j)) <= d)
                       and bool(O[i] & O[j]) == (min(abs(i-j), n-abs(i-j)) < d)
                       for i, j in product(V, repeat=2))
            p = F(q, n)
            assert n*p == q and (1+q*d)*p == q
            # Enumerate all feasible supports by disjoint closed footprints.
            masks = [sum(1 << t for t in c) for c in C]

            def supports(start, used, count):
                yield count
                for i in range(start, n):
                    if not (used & masks[i]):
                        yield from supports(i+1, used | masks[i], count+1)

            k = max(supports(0, 0, 0))
            assert k == n//(d+1) and 0 < k < n
            x = [int(i % (d+1) == 0 and i < k*(d+1)) for i in V]
            assert all(x[j] + q*sum(x[(j-t) % n] for t in range(1, d+1)) <= q for j in V)
            assert max(abs(a-p) for a in x) == max(p, 1-p)
            blocks = [list(V)] if n == 2*d+1 or d == 1 else (
                [list(range(d+1))] + [list(range(t*d+1, (t+1)*d+1)) for t in range(1, q)])
            if d == 1 and n > 3:
                blocks = [[i] for i in V]
            assert sorted(i for B in blocks for i in B) == list(V)
            assert all(C[i] & C[j] for B in blocks for i, j in combinations(B, 2))
            load = max(sum(max(q*(j in O[i]) + (i == j) for i in B) for B in blocks)
                       for j in V)
            assert load == (q if n == 2*d+1 else q+1 if d == 1 else 2*q)
            if n > 2*d+1:
                assert C[0] & C[d] and C[d] & C[d+1] and not C[0] & C[d+1]
                if d >= 2:
                    assert all(O[i] & O[(i+1) % n] for i in V)

    # Uncovered triangle and covered imperfect odd cycles as sink incidences.
    for r in range(3, 12, 2):
        B = [[int(i in (j, (j+1) % r)) for i in range(r)] for j in range(r)]
        z = basis(B, [1]*r)
        assert z == [F(1, 2)]*r and sum(z) > r//2
        assert max(sum(y) for y in product(range(2), repeat=r)
                   if all(y[i]+y[(i+1) % r] <= 1 for i in range(r))) == r//2

    # Tight base with a mix of tight cycles and singletons as children.
    for q in range(2, 8):
        d, n = 2, 2*q+1
        h = [q+1 if i % 2 == 0 else 1 for i in range(n)]
        V = [(i, a) for i in range(n) for a in range(h[i])]
        C = {(i, a): {(j, b) for j, b in V if 1 <= (j-i) % n <= d or
                      (i == j and (b-a) % h[i] <= 1)} for i, a in V}
        p = {(i, a): F(q, n*h[i]) for i, a in V}
        assert sum(p.values()) == q
        for u in V:
            assert p[u]+q*sum(p[v] for v in V if u != v and u in C[v]) == q
            assert p[u]+q*sum(p[v] for v in C[u] if v != u) == q
            for v in V:
                t = abs(u[0] - v[0])
                assert bool(C[u] & C[v]) == (min(t, n-t) <= d)
        for S in combinations(range(n), n//(d+1)):
            if any(C[i, 0] & C[j, 0] for i, j in combinations(S, 2)):
                continue
            X = {(i, 0) for i in S}
            assert max(abs(int(v in X)-p[v]) for v in V) == max(
                1-min(F(q, n*h[i]) for i in S), max(p[v] for v in V if v not in X))

    # Arbitrary dilations. States remember the last d entries. Maximize
    # mass, then minimize n times sup distance by lexicographic comparison.
    def cyclic_optimum(q, d, t):
        n = q*d+1
        cap = t//q
        states = [s for s in product(range(cap+1), repeat=d) if sum(s) <= cap]
        succ = {s: [(s[1:]+(j,), j, -abs(n*j-t))
                    for j in range(min(cap-sum(s[1:]), t-q*sum(s))+1)] for s in states}
        best = (-1, 0)
        for first in states:
            dp = {first: (sum(first), -max(abs(n*j-t) for j in first))}
            for _ in range(n-d):
                nxt = {}
                for s, (mass, err) in dp.items():
                    for v, j, e in succ[s]:
                        z = mass+j, min(err, e)
                        if v not in nxt or z > nxt[v]:
                            nxt[v] = z
                dp = nxt
            for s, z in dp.items():
                if z <= best:
                    continue
                word = s + first
                if all(q*sum(word[j:j+d])+word[j+d] <= t for j in range(d)):
                    best = z
        return best

    for q in range(2, 10):
        for d in range(1, 6):
            n = q*d+1
            for t in range(4*n):
                a, r = divmod(t, n)
                k, b = divmod(r, q)
                K = q*k if b else n*k//(d+1)
                dist = max(r, n-r) if K else r
                x = [a+(i+1)*K//n-i*K//n for i in range(n)]
                assert sum(x) == a*n+K and max(abs(n*j-t) for j in x) == dist
                assert all(x[i]+q*sum(x[i-j] for j in range(1, d+1)) <= t for i in range(n))
                if d == 1 or (d == 2 and a < 2) or (d == 3 and a == 0):
                    assert cyclic_optimum(q, d, t) == (a*n+K, -dist)

    def lift_cycle(q, t, child):
        # Block masses on C_(q+1), wrapping the last edge back to the first.
        L = range(t//q+1)
        records = []
        for first in L:
            dp = {first: first}
            for _ in range(q):
                nxt = {}
                for i, m in dp.items():
                    for j in L:
                        if j <= child[t-q*i]:
                            nxt[j] = max(nxt.get(j, -1), m+j)
                dp = nxt
            records.extend(m for i, m in dp.items() if first <= child[t-q*i])
        return max(records)

    def enumerate_two_levels(q, t):
        # Vertex-by-vertex search on the actual graph C_(q+1)[C_(q+1)].
        # Remaining column capacities are the only pruning rule.
        h = q+1
        remaining = [t]*(h*h)
        rows = []
        for v in range(h*h):
            i, a = divmod(v, h)
            row = [(v, 1), (i*h+(a+1) % h, q)]
            row += [(((i+1) % h)*h+b, q) for b in range(h)]
            rows.append(row)

        def search(v):
            if v == h*h:
                return 0
            if remaining[v] == 0:
                return search(v+1)
            best = search(v+1)
            for a in range(1, 1+min(remaining[j]//c for j, c in rows[v])):
                for j, c in rows[v]:
                    remaining[j] -= c*a
                best = max(best, a+search(v+1))
                for j, c in rows[v]:
                    remaining[j] += c*a
            return best

        return search(0)

    for q in range(2, 9):
        grades = range(5*q+1)
        F_prev = list(grades)
        for h in range(1, 5):
            F_next = [lift_cycle(q, t, F_prev) for t in grades]
            for t, m in enumerate(F_next):
                assert 0 <= t-m <= h*(q-1)
                if h == 1:
                    assert m == cyclic_optimum(q, 1, t)[0]
                if h == 2 and q <= 6 and t < 2*q:
                    assert m == enumerate_two_levels(q, t)
            F_prev = F_next
        # Sharp depth-two loss. Compute child optima independently and
        # enumerate all candidate blocks, even those rejected by transfer.
        t = 3*q-1
        child = [cyclic_optimum(q, 3, T)[0] for T in range(t+1)]
        assert all(child[t-q*i] == t-q*i-(q-1) for i in range(3))
        m = max(sum(s) for s in product(range(3), repeat=q+1)
                if all(s[j] <= child[t-q*s[j-1]] for j in range(q+1)))
        assert m == lift_cycle(q, t, child) == q+1 and t-m == 2*(q-1)


def check_plucker():
    """Enumerate actual shortest paths and compatible packings, including ties."""
    from itertools import combinations

    pack_count = exchange_count = quad_count = 0
    for q, d in ((2, 7), (5, 6), (8, 4), (11, 3), (13, 1)):
        n = q * d + 1
        out = [tuple((u + j) % n for j in range(1, d + 1)) for u in range(n)]
        dist = [n] * n
        dist[0] = 0
        queue = [0]
        for v in queue:
            for u in range(n):
                if v in out[u] and dist[u] == n:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        assert set(dist[1:d + 1]) == {q}

        def enumerate_paths(u, used, cost, squares):
            if u == 0:
                yield used, cost, squares
                return
            for v in out[u]:
                if dist[v] + 1 == dist[u]:
                    delta = d - (v - u) % n
                    toll = delta * delta + (2 * d * delta if u > d else 0)
                    yield from enumerate_paths(v, used | (1 << u), cost + toll, squares + delta * delta)

        ground = frozenset(out[0])
        paths = {t: list(enumerate_paths(t, 0, 0, 0)) for t in ground}
        best, ties, natural = {}, {}, {}

        def pack(first, selected, used, cost, squares):
            nonlocal pack_count
            pack_count += 1
            natural[selected] = min(squares, natural.get(selected, squares))
            if selected not in best or cost < best[selected]:
                best[selected], ties[selected] = cost, 1
            elif cost == best[selected]:
                ties[selected] += 1
            for t in range(first, d + 1):
                for mask, toll, square in paths[t]:
                    if not used & mask:
                        pack(t + 1, selected | {t}, used | mask, cost + toll, squares + square)

        pack(1, frozenset(), 0, 0, 0)
        assert len(best) == 1 << d
        assert set(ties.values()) == {1}
        def h(m):
            u, rem = divmod(m, q - 1)
            return (q - 1) * u * u + rem * (2 * u + 1)

        def suffix_formula(T):
            a = [t - j for j, t in enumerate(sorted(T), 1)]
            val = sum(h(m) + i * i for i, m in enumerate(a))
            for p in range(1, max(a, default=0) + 1):
                total = low = 0
                for i in reversed(range(len(a))):
                    if a[i] < p:
                        break
                    total += 2 * (p + i) - 1 - h(a[i] - p + 1) + h(a[i] - p)
                    low = min(low, total)
                val += low
            return val

        for T, value in best.items():
            assert natural[T] == suffix_formula(T)
            assert value == sum((t - j)**2 + 2*d*(j - 1) + (j - 1)**2
                                for j, t in enumerate(sorted(T), 1))
            for U in best:
                if len(U) != len(T):
                    continue
                for a in T - U:
                    exchange_count += 1
                    for w in (best, natural):
                        assert any(w[T] + w[U] >= w[T - {a} | {b}] + w[U - {b} | {a}]
                                   for b in U - T)
            for a, b, c, e in combinations(sorted(ground - T), 4):
                quad_count += 1
                direct = best[T | {a, b}] + best[T | {c, e}]
                cross = best[T | {a, c}] + best[T | {b, e}]
                nested = best[T | {a, e}] + best[T | {b, c}]
                assert cross == nested == direct - 2 * (c - b)
                direct0 = natural[T | {a, b}] + natural[T | {c, e}]
                cross0 = natural[T | {a, c}] + natural[T | {b, e}]
                nested0 = natural[T | {a, e}] + natural[T | {b, c}]
                assert cross0 == min(direct0, nested0)
    print(f"Return packings {pack_count}, exchanges per toll {exchange_count}, Pluecker tests per toll {quad_count}")




def check_tower():
    """Prime nested cycles, the two interval partitions and the deficit test."""
    from fractions import Fraction as Q

    def slot_law(q, c):
        # Compose the q+1 forward recurrences as an affine map of slot zero.
        a, b = Q(0), Q(1)
        for k in [c] + [1] * q:
            a, b = (1 - k * a) / q, -k * b / q
        t = [a / (1 - b)]
        for k in [c] + [1] * (q - 1):
            t.append((1 - k * t[-1]) / q)
        assert t[-1] + q * t[0] == 1 and min(t) > 0
        return t

    def instance(q, h, bottom):
        m, total = q + 1, (q + 1) ** h
        slots, edges = {}, set()
        x = y = [Q(1, bottom)] * bottom
        c = Q(1, bottom)
        caps = [1] * bottom
        for j in range(h, 0, -1):
            old = len(x)
            row = slots[j] = list(range(old, old + q))
            edges.update((v, row[0]) for v in range(old))
            edges.update(zip(row, row[1:]))
            edges.update((row[-1], v) for v in range(old))
            t = slot_law(q, c)
            r = Q(1, (-q) ** m)
            assert t[0] == (1 - r) / (m * (1 - r * c))
            assert sum(t) == 1 + (1 - c) * t[0] / m
            c = 1 / sum(t)
            x = [c * t[0] * v for v in x] + [c * v for v in t[1:]]
            y = [c * t[0] * v for v in y] + [c * v for v in t[:0:-1]]
            assert sum(x) == sum(y) == 1 and 0 < c <= 1
            caps.extend([m ** (h - j)] * q)
        z, n = len(x), len(x) + 1
        one, two = slots[1][:2]
        edges.update([(0, z), (z, one), (z, two)])
        caps.append(1)
        x = [v / c for v in x] + [Q(0)]
        y = [v / c for v in y] + [Q(0)]
        assert sum(x) == sum(y) == 1 / c and (c == 1) == (bottom == 1)
        if bottom == 2:
            shift = 1 + m * m * r / (1 - r)
            assert 1 / (1 - c) == 2 * total**2 + shift * (total**2 - 1) / (m*m - 1)
        assert min(x[:-1] + y[:-1]) > 0
        out, inc = [0] * n, [0] * n
        for i, j in edges:
            out[i] |= 1 << j
            inc[j] |= 1 << i
        full = (1 << n) - 1
        assert inc[z].bit_count() != out[z].bit_count()  # nonnormal
        for i in range(n):
            reached = active = 1 << i
            length = 0
            while active:
                nxt = 0
                length += 1
                while active:
                    bit = active & -active
                    nxt |= out[bit.bit_length() - 1]
                    active -= bit
                if length <= q:
                    assert not (nxt & (1 << i))
                active = nxt & ~reached
                reached |= nxt
            assert reached == full
            for j in range(i):
                closure, active = (1 << i) | (1 << j), 1 << j
                while active and closure != full:
                    bit = active & -active
                    active -= bit
                    k = bit.bit_length() - 1
                    diff = (out[i] ^ out[k]) | (inc[i] ^ inc[k])
                    active |= diff & ~closure
                    closure |= diff
                assert closure == full

        def action(w, transpose=False, diagonal=1):
            s = [diagonal * a for a in w]
            for i, j in edges:
                if transpose:
                    s[j] += q * w[i]
                else:
                    s[i] += q * w[j]
            return s

        mx, my = action(x), action(y, True)
        assert mx[:-1] == my[:-1] == [1] * z and mx[z] > 1 and my[z] < 1
        # The continuing slot at level 2 puts all of its mass on b.
        w = [Q(0)] * n
        for i in [0] + slots[2] + [two]:
            w[i] = Q(1, q * m)
        w[one] = Q(1, m)
        for i in slots[1][2:]:
            w[i] = Q(1, q)
        assert sum(w) == 1
        deficit = [max(0, 1 - v) for v in action(w, diagonal=0)]
        assert sum(deficit) == deficit[one] == Q(q, m) < 1

        order = list(range(one)) + [z] + slots[1]
        large = m ** (h - 1)
        red = [(order[:one + 1], large)] + [([i], large) for i in slots[1]]
        blue = [(list(range(bottom)), 1), ([z, one], large)]
        blue += [([i], caps[i]) for i in range(bottom, z) if i != one]
        for part in (red, blue):
            assert sorted(i for cell, _ in part for i in cell) == list(range(n))
            for cell, _ in part:
                p = order.index(cell[0])
                assert order[p:p + len(cell)] == cell
        cells = red + blue + [([i], caps[i]) for i in range(n)]
        # Interval cover DP. Cover the first remaining point, then skip the cell.
        for i in range(n):
            opt = [0] * (n + 1)
            for k in range(n - 1, -1, -1):
                v = order[k]
                if inc[i] & (1 << v):
                    opt[k] = min(cost + opt[order.index(cell[-1]) + 1]
                                 for cell, cost in cells if v in cell)
                else:
                    opt[k] = opt[k + 1]
            assert opt[0] <= (total - caps[i]) // q

        # Test both directions of the interval-potential equivalence on
        # this prime example. The red cut at B rules out even one extra unit.
        jumps = [(order.index(cell[0]), len(cell), price) for cell, price in cells]
        x_pref = prefix_solution(n, jumps, total)
        assert x_pref is not None and prefix_solution(n, jumps, total+1) is None
        assert max(action([x_pref[order.index(i)] for i in range(n)], True)) == total
        assert sum(price for _, price in red) == total

        for chosen in range(bottom):
            p = [int(i == chosen) for i in range(bottom)] + caps[bottom:z] + [0]
            assert sum(p) == total and p[chosen] == 1
            assert sum(a > 0 for a in p) == q * h + 1
            assert all(sum(p[i] for i in cell) <= bound for cell, bound in cells)
            assert max(action(p, True)) == total
            # Recover the unit bottom residual independently from the column loads.
            residual = total
            for j in range(1, h + 1):
                residual -= q * p[slots[j][-1]]
                assert residual == m ** (h - j)
            assert residual == 1

    for q in range(2, 9):
        for h in (2, 3, 5):
            for bottom in (1, 2):
                instance(q, h, bottom)


def check_blind():
    """Two cycles meeting at 0. Use outflow minus inflow for this test."""
    from fractions import Fraction as Q

    def balls_and_girth(n, edges, q):
        adj = [0] * n
        for u, v in edges:
            adj[u] |= 1 << v
        balls = []
        for i in range(n):
            seen = frontier = 1 << i
            for _ in range(q):
                nxt = 0
                while frontier:
                    bit = frontier & -frontier
                    nxt |= adj[bit.bit_length() - 1]
                    frontier -= bit
                assert not (nxt >> i) & 1
                seen |= nxt
                frontier = nxt
            balls.append(seen)
        return balls

    def solve(n, edges, balls, costs):
        # Fixed unit i -> token i. A token t can feed i iff t in B_q(i).
        arcs = [(u, v, 1, c) for (u, v), c in zip(edges, costs)]
        flow = [0] * len(edges)
        for t in range(n):
            for i in range(n):
                if (balls[i] >> t) & 1:
                    arcs.append((n + t, i, 2, 0))
                    flow.append(int(i == t))
        while True:
            residual = []
            for k, (u, v, cap, c) in enumerate(arcs):
                if flow[k] < cap:
                    residual.append((u, v, c, k, 1))
                if flow[k]:
                    residual.append((v, u, -c, k, -1))
            dist = [0] * (2 * n)
            pred = [None] * (2 * n)
            for _ in range(2 * n):
                last = None
                for u, v, c, k, sign in residual:
                    if dist[v] > dist[u] + c:
                        dist[v] = dist[u] + c
                        pred[v] = (u, k, sign)
                        last = v
                if last is None:
                    break
            if last is None:
                break
            for _ in range(2 * n):
                last = pred[last][0]
            v, change = last, 0
            while True:
                v, k, sign = pred[v]
                flow[k] += sign
                change += sign * arcs[k][3]
                if v == last:
                    break
            assert change < 0
        bal = [1] * n + [-1] * n
        for f, (u, v, cap, c) in zip(flow, arcs):
            assert 0 <= f <= cap
            bal[u] += f
            bal[v] -= f
        assert not any(bal)
        p = dist[:n]
        cost = sum(c * f for c, f in zip(costs, flow))
        support = sum(max(p[i] for i in range(n) if (balls[i] >> t) & 1)
                      for t in range(n)) - sum(p)
        dual = sum(min(0, c + p[u] - p[v])
                   for (u, v), c in zip(edges, costs)) - support
        assert cost == dual
        return cost, flow[:len(edges)]

    for q in range(2, 8):
        h, n = q + 1, 2 * q + 1
        core = [(i, (i + 1) % h) for i in range(h)]
        common = core + [(i, 1) for i in range(h, n)]
        common += [(i, 2) for i in range(h, n - 1)]
        ring = [0] + list(range(h, n)) + [0]
        ear = list(zip(ring, ring[1:]))
        graphs = [common + ear, common + [(v, u) for u, v in ear]]
        balls = [balls_and_girth(n, edges, q) for edges in graphs]
        beta = 1 + (1 - Q(1, (-q) ** h)) / (h * h)
        for a, edges in enumerate(graphs):
            assert len(edges) == len(set(edges))
            if a == 0:
                x = y = [Q(1, h)] * h + [Q(0)] * q
            else:
                x, y = [Q(0)] * n, [Q(0)] * n
                for z, order in [(x, list(range(1, h)) + [0]),
                                 (y, list(range(q, 0, -1)) + [n - 1])]:
                    val = Q(0)
                    for i in order:
                        val = z[i] = (1 - val) / q
            mx, mty = x.copy(), y.copy()
            for u, v in edges:
                mx[u] += q * x[v]
                mty[v] += q * y[u]
            assert min(x + y) >= 0 and min(mx) >= 1 and max(mty) <= 1
            assert sum(x) == sum(y) == (beta if a else 1)
        assert beta > 1
        # Close each pair under distinguishers. The smallest module
        # containing any two distinct labels must be the whole graph.
        for E in map(set, graphs):
            for i, j in combinations(range(n), 2):
                module = {i, j}
                pending = [j]
                while pending:
                    k = pending.pop()
                    for v in range(n):
                        if v not in module and (((i, v) in E) != ((k, v) in E)
                                                or ((v, i) in E) != ((v, k) in E)):
                            pending.append(v)
                            module.add(v)
                assert len(module) == n
        # Exhaust the full labelled cut and closed q-ball ranks.
        interior = ((1 << h) - 1) ^ 1
        for s in range(1 << n):
            expect = (n if s & ~interior else h + s.bit_length() - 2 if s else 0)
            cuts = []
            for edges, reach in zip(graphs, balls):
                union = 0
                for i in range(n):
                    if (s >> i) & 1:
                        union |= reach[i]
                assert union.bit_count() == expect
                cuts.append(sum(((s >> u) & 1) * (1 - ((s >> v) & 1)) for u, v in edges))
            assert cuts[0] == cuts[1]
        for mode in range(3):
            fixed = [-(v == 1) if not mode else ((u + 3 * v) % 7) - 3
                     for u, v in common]
            toll = [v - u if mode == 2 else 0 for u, v in ear]
            assert sum(toll) == 0
            c0, c1 = fixed + toll, fixed + [-c for c in toll]
            opt, f = solve(n, graphs[0], balls[0], c0)
            other, _ = solve(n, graphs[1], balls[1], c1)
            reflected = f[:len(common)] + [1 - z for z in f[len(common):]]
            assert opt == other == sum(z * c for z, c in zip(reflected, c1))
            if not mode:
                assert opt == -2 and sum(min(0, c) for c in c0) == -(q + 1)
            divs = []
            for edges, flow in zip(graphs, (f, reflected)):
                div = [0] * n
                for (u, v), z in zip(edges, flow):
                    div[u] += z
                    div[v] -= z
                divs.append(div)
            assert divs[0] == divs[1]
        # Direct min-cost LP on the original graph. All original arcs have
        # unit boxes. Use r=1, K=2 so (14) is attained by one shipment
        # on a single incoming arc for each outside neighbor.
        if q <= 5:
            for s in (set(range(1, h)), {0, n-1}):
                E = graphs[0]
                one = balls_and_girth(n, E, 1)
                costs = [1-2*(int(i in s)-int(j in s)) for i, j in E]
                val, _ = solve(n, E, one, costs)
                assert val == -len({j for i, j in E if i in s and j not in s})
        # Inflate 1 by I(qd+1,d). Check the column permutation on all ball rows.
        d = 2
        block = [1] + list(range(n, n + q * d))
        total = n + q * d
        lifted_balls = []
        lifted_opts = []
        for a, edges in enumerate(graphs):
            blown = [(i, j) for u, v in edges
                     for i in (block if u == 1 else [u])
                     for j in (block if v == 1 else [v])]
            blown.extend((i, block[(k+r) % len(block)]) for k, i in enumerate(block)
                         for r in range(1, d + 1))
            lifted_balls.append(balls_and_girth(total, blown, q))
            if q <= 5:
                c = [int(i in block)-int(j in block) for i, j in blown]
                lifted_opts.append(solve(total, blown, lifted_balls[-1], c)[0])
            if a:
                xx, yy = x, y  # x,y still hold the reversed-ear certificates.
            else:
                xx = yy = [Q(1, h)] * h + [Q(0)] * q
            def distribute(z):
                return [z[1] / len(block) if i in block else z[i] for i in range(total)]
            xx, yy = distribute(xx), distribute(yy)
            lift_x, lift_y = xx.copy(), yy.copy()
            for u, v in blown:
                lift_x[u] += q * xx[v]
                lift_y[v] += q * yy[u]
            assert min(lift_x) >= 1 and max(lift_y) <= 1
            assert sum(xx) == sum(yy) == (beta if a else 1)
        if lifted_opts:
            assert lifted_opts[0] == lifted_opts[1] < 0
        for row, mirror in zip(*lifted_balls):
            assert mirror == sum(1 << (h + n - 1 - i if h <= i < n else i)
                                 for i in range(total) if (row >> i) & 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_prices()
    check_substitution()
    check_frank()
    check_score()
    print("Score polytope, exchange, distortion, dilation and depth tests passed")
    check_plucker()
    check_ch()
    check_tower()
    print("Prime towers, interval covers, scalar deficit and exact saddles passed")
    check_blind()
    print("Full cut and ball profiles, reflected min-cost circulations and saddles passed")
    print("PASS. Peak RSS in KiB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
