#!/usr/bin/env python3
"""Pillar 22. Exact finite regression and certificate replay. No external packages."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm
from functools import lru_cache


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(M):
    return list(map(list, zip(*M)))


def mv(M, v):
    return [sum(a*b for a, b in zip(row, v, strict=True)) for row in M]


def mm(M, N):
    return transpose([mv(M, v) for v in transpose(N)])


def eliminate(M, inverse):
    n = len(M)
    E = eye(n)
    B = [list(map(F, row + (E[i] if inverse else []))) for i, row in enumerate(M)]
    d = F(1)
    for i in range(n):
        j = next((j for j in range(i, n) if B[j][i]), None)
        if j is None:
            if inverse:
                raise ValueError("singular")
            return F(0)
        if i != j:
            B[i], B[j] = B[j], B[i]
            d = -d
        t = B[i][i]
        d *= t
        B[i] = [x/t for x in B[i]]
        for k in (range(n) if inverse else range(i+1, n)):
            if k != i and B[k][i]:
                t = B[k][i]
                B[k] = [a-t*b for a, b in zip(B[k], B[i])]
    return [row[n:] for row in B] if inverse else d


def inv(M):
    return eliminate(M, True)


def det(M):
    return eliminate(M, False)


def rev(G):
    H = [set() for _ in G]
    for i, row in enumerate(G):
        for j in row:
            H[j].add(i)
    return H


def ball(G, r, k):
    seen, layer = set(), {r}
    for _ in range(k):
        layer = set().union(*(G[i] for i in layer)) - seen
        if not layer:
            break
        seen.update(layer)
    return seen


def check_graph(G, q):
    assert G and all(G)
    assert len(ball(G, 0, len(G)) | {0}) == len(G)
    assert len(ball(rev(G), 0, len(G)) | {0}) == len(G)
    assert all(r not in ball(G, r, q) for r in range(len(G)))


def check_dual(G, q, p):
    assert len(p) == len(G) and min(p) >= 0 and sum(p) == 1
    assert all(p[j]+q*sum(p[i] for i in row) <= 1 for j, row in enumerate(rev(G)))


def check_pack(G, q, r, ell):
    assert len(ell) == len(G) and min(ell) >= 0 and sum(ell) >= q
    if r is not None:
        assert {i for i, x in enumerate(ell) if x} <= ball(G, r, q-1) | {r}
    assert all(sum(ell[i] for i in row) <= 1 for row in rev(G))


def check_cover(G, q, r, a, b=1):
    assert min(a) >= 0 and len(a) == len(G)
    assert all(sum(a[j] for j in G[i]) >= b for i in ball(G, r, q-1) | {r})
    return sum(a)


def traces(G, r, q):
    C = sorted(ball(G, r, q-1) | {r})
    columns = {frozenset(row.intersection(C)) for row in rev(G)} - {frozenset()}
    maximal = sorted((c for c in columns if not any(c < d for d in columns)),
                     key=lambda h: tuple(sorted(h)))
    return [[int(x in c) for c in maximal] for x in C]


def integer_cover(M, b):
    """Residual-demand DP. Branch only on columns covering one unsatisfied row."""
    columns = transpose(M)

    @lru_cache(None)
    def solve(d):
        if not any(d):
            return 0
        i = min((i for i, v in enumerate(d) if v), key=lambda i: (sum(M[i]), -d[i]))
        return 1+min(solve(tuple(max(0, x-y) for x, y in zip(d, c))) for c in columns if c[i])

    value = solve((b,)*len(M))
    solve.cache_clear()
    return value


def priced_vertices(M):
    m, n = len(M), len(M[0])
    for s in range(1, min(m, n)+1):
        for J in combinations(range(n), s):
            R = [[row[j] for j in J] for row in M]
            if any(not any(row) for row in R):
                continue
            for I in combinations(range(m), s):
                H = [R[i] for i in I]
                d = abs(det(H))
                if not d:
                    continue
                t = mv(inv(H), [1]*s)
                if min(t) > 0 and min(mv(R, t)) >= 1:
                    yield H, t, int(d)


def nu(M):
    return min(sum(t) for _, t, _ in priced_vertices(M))


def complete_prices(G, r, q, a, b):
    C = ball(G, r, q-1) | {r}
    copies = [r]*b + [i for i, t in enumerate(a) if i != r for _ in range(t)]
    H = [{j for j, y in enumerate(copies) if y != r and y in G[x]}
         if x in C else set(range(b)) for x in copies]
    assert min(map(len, H)) >= b and len(ball(H, 0, q)) <= sum(a)
    # Take a closed strong component if some copies are inaccessible.
    if len(ball(H, 0, len(H)) | {0}) < len(H) or (
            len(ball(rev(H), 0, len(H)) | {0}) < len(H)):
        S = min((ball(H, i, len(H)) | {i} for i in range(len(H))), key=len)
        names = {x: i for i, x in enumerate(sorted(S))}
        H = [{names[y] for y in H[x]} for x in sorted(S)]
    check_graph(H, q)
    assert min(map(len, H)) >= b and len(ball(H, 0, q)) <= sum(a)
    return H


def layered(q, m, d):
    G = [set(range(1, m+1))]
    for i in range(q):
        for t in range(m):
            row = {1+i*m+(t+j) % m for j in range(1, d+1)}
            row.update(range(1+(i+1)*m, 1+(i+2)*m) if i+1 < q else [0])
            G.append(row)
    return G


def ramp(q, m, d, b, integral):
    h = b
    a = [0]
    for _ in range(q):
        if integral:
            a += [((j+1)*h)//m-(j*h)//m for j in range(m)]
            h = b-(h*d)//m
        else:
            a += [F(h, m)]*m
            h = b-F(h*d, m)
    return a


def check_fans():
    cases = copies = independent = 0
    for q in range(2, 9):
        for m, d in [(q+1, 1), (2*q+1, 2), (q+3, 1), (q, 0)]:
            G = layered(q, m, d)
            check_graph(G, q)
            a = ramp(q, m, d, 1, False)
            opt = check_cover(G, q, 0, a)
            assert opt == sum((-F(d, m))**i*(q-i) for i in range(q))
            z = [F(1)]
            for _ in range(q-1):
                z.append(1-F(d, m)*z[-1])
            z.reverse()
            ell = [z[0]]+[v/m for v in z[1:] for _ in range(m)]+[0]*m
            assert sum(ell) == opt and min(ell) >= 0
            assert max(sum(ell[i] for i in row) for row in rev(G)) == 1
            for b in range(1, 2*q+5):
                a = ramp(q, m, d, b, True)
                cost = check_cover(G, q, 0, a, b)
                # Optimize over layer totals independently of the proposed recurrence.
                f = [0]*(b+1)
                for _ in range(q-1):
                    f = [min(y+f[y] for y in range(b+1) if m*y+d*x >= m*b)
                         for x in range(b+1)]
                assert cost == b+f[b]
                if d == 1 and m == q+1 and b > q:
                    assert cost < b*q
                if b <= min(3, q):
                    assert cost >= b*q
                if b in {2, q+1} and m == q+1:
                    complete_prices(G, 0, q, a, b)
                    copies += 1
                if q <= 3 and m <= q+1 and b <= 4:
                    assert cost == integer_cover(traces(G, 0, q), b)
                    independent += 1
                cases += 1
        for b in range(1, 2*q+6):
            d = (b-1)//q
            G = layered(q, b, d)
            cost = check_cover(G, q, 0, ramp(q, b, d, b, True), b)
            assert cost <= b*q-(q//2)*d
    print(f"Layer formulas: {cases} integer covers, {independent} unrestricted DP comparisons,"
          f" {copies} strong copy completions, 28 matched fractional certificates")


def check_threshold_two():
    for b in range(1, 30):
        m = b if b % 2 else b+1
        U = set(range(1, b+1))
        V = set(range(1+b, 1+2*b-(b-1)//2))
        G = [U]+[V | {j for j in U if 0 < (j-i) % m <= m//2} for i in sorted(U)]
        G.extend([{0} for _ in V])
        check_graph(G, 2)
        a = [0]+[1]*(len(G)-1)
        assert check_cover(G, 2, 0, a, b) == 2*b-(b-1)//2
        H = complete_prices(G, 0, 2, a, b)
        assert len(ball(H, 0, 2)) == sum(a)
    print("Boundary formula: 29 regular or nearly regular tournament constructions")


# Finite formulas. Heights impose upper bounds on forward steps. They need
# not be the actual distances in a candidate counted by inclusion-exclusion.
def _sv_widths(total, h, cap=None, factor=None):
    if h == 0:
        if not total:
            yield ()
        return
    upper = total-h+1
    if cap is not None:
        upper = min(upper, cap)
    for j in range(1, upper+1):
        bound = None if factor is None else j*factor
        for rest in _sv_widths(total-j, h-1, bound, factor):
            yield (j,) + rest


def sign_count(q, b, widths):
    """Count labeled partial graphs. The root sends to the first layer."""
    from itertools import permutations
    assert len(widths) == q and widths[0] == b and min(widths) > 0
    ht = [i for i, m in enumerate(widths, 1) for _ in range(m)]
    n = len(ht)-widths[-1]
    slots = [sum(h <= ht[x]+1 for h in ht)-1 for x in range(n)]
    if min(slots) < b:
        return 0
    rowmask = [(2**n-1) << (n*x) for x in range(n)]
    coef = {0: 1}
    for length in range(2, min(q, n)+1):
        for vertices in combinations(range(n), length):
            for suffix in permutations(vertices[1:]):
                cycle = (vertices[0],) + suffix
                edges = list(zip(cycle, cycle[1:]+cycle[:1]))
                if any(ht[y] > ht[x]+1 for x, y in edges):
                    continue
                arcs = sum(1 << (x*n+y) for x, y in edges)
                for old, v in tuple(coef.items()):
                    new = old | arcs
                    if any((new & rowmask[x]).bit_count() > b for x in cycle):
                        continue
                    coef[new] = coef.get(new, 0) - v
                    if not coef[new]:
                        del coef[new]
    ans = 0
    for mask, signed in coef.items():
        for x in range(n):
            d = (mask & rowmask[x]).bit_count()
            signed *= comb(slots[x]-d, b-d)
        ans += signed
    return ans


def _sv_rows(q, b, widths, prices=None):
    """Independent search. Each arc is tested by a backward BFS."""
    h = [0] + [i for i, m in enumerate(widths, 1) for _ in range(m)]
    n = len(h)
    stop = n-widths[-1]
    G, back = [set() for _ in h], [set() for _ in h]
    G[0] = set(range(1, widths[0]+1))
    possible = [()] + [
        tuple(y for y in range(1, n) if y != x and h[y] <= h[x]+1)
        for x in range(1, stop)]
    rows = []
    for heads in possible[1:]:
        if prices is None:
            row = list(combinations(heads, b))
        else:
            # Any feasible row can be reduced to an inclusion-minimal one.
            row = []
            for k in range(1, min(b, len(heads))+1):
                for choice in combinations(heads, k):
                    excess = sum(prices[j] for j in choice)-b
                    if 0 <= excess < min(prices[j] for j in choice):
                        row.append(choice)
        if not row:
            return
        rows.append(row)
    order = sorted(range(1, stop), key=lambda x: len(rows[x-1]))

    def rec(i):
        if i == len(order):
            yield [s.copy() for s in G]
            return
        x = order[i]
        seen = {x}
        for _ in range(q-1):
            seen |= set().union(*(back[v] for v in seen))
        for choice in rows[x-1]:
            if seen.isdisjoint(choice):
                G[x].update(choice)
                for y in choice:
                    back[y].add(x)
                yield from rec(i+1)
                for y in choice:
                    back[y].remove(x)
                G[x].clear()

    yield from rec(0)


def pattern(q, b, widths):
    assert len(widths) == q and widths[0] == b and min(widths) > 0
    return next(_sv_rows(q, b, widths), None)


def exact_f(q, b, witness=False):
    """Finite exact minimum. The enumerator is exponential."""
    assert q >= 2 and b >= 1
    for cost in range(b+q-1, q*b+1):
        for tail in _sv_widths(cost-b, q-1, b*b, b):
            widths = (b,) + tail
            partial = pattern(q, b, widths)
            if partial is not None:
                return (cost, widths, partial) if witness else cost
    raise AssertionError("missing layered cycle")


def _sv_prices(q, b, widths):
    from itertools import combinations_with_replacement

    def extend(i, used, a):
        if i == q:
            yield a
            return
        first = len(a)-1
        left = sum(widths[i+1:])
        for block in combinations_with_replacement(range(1, b+1), widths[i]):
            cost = sum(block)
            if used+cost+left >= q*b:
                continue
            # Before a deficient layer the positive heads must contain
            # a directed cycle. This also checks the root's demand.
            if cost < b and first < q+1:
                continue
            if cost < b and first == q+1:
                # Exactly one chordless (q+1)-cycle. Successors form a
                # permutation, and only the last inner layer can exit.
                if min(a[1:]) < b-cost or a.count(b) < first-widths[i-1]:
                    continue
            yield from extend(i+1, used+cost, a+list(block))

    yield from extend(0, 0, [0])


def smallest_tau_order(q, b):
    """Minimize the order of a strong rooted failure. None means none."""
    assert q >= 2 and b >= 1
    for t in range(q+2, q*b):
        for widths in _sv_widths(t, q):
            if t-widths[-1] < q+1:
                continue
            for a in _sv_prices(q, b, widths):
                G = next(_sv_rows(q, b, widths, a), None)
                if G is not None:
                    for z in range(len(G)-widths[-1], len(G)):
                        G[z].add(0)
                    check_graph(G, q)
                    assert check_cover(G, q, 0, a, b) < q*b
                    return t+1, G, a
    return None


def check_sieve():
    profiles = graphs = 0
    for q in range(2, 6):
        for b in range(1, 5):
            for m in range(b+q-2, 5):
                for tail in _sv_widths(m-b, q-2):
                    for z in (1, 2):
                        widths = (b,)+tail+(z,)
                        expected = sign_count(q, b, widths)
                        actual = sum(1 for _ in _sv_rows(q, b, widths))
                        assert expected == actual, (q, b, widths, expected, actual)
                        profiles += 1
                        graphs += actual
    cases = [(2, b, b+(b+2)//2) for b in range(1, 6)]
    cases += [(q, 1, q) for q in range(3, 8)] + [(3, 2, 6), (3, 3, 9), (4, 2, 8)]
    for q, b, expected in cases:
        cost, widths, G = exact_f(q, b, True)
        assert cost == expected
        U = set(range(len(G), len(G)+b-1))
        for z in range(len(G)-widths[-1], len(G)):
            G[z] = {0} | U
        G.extend(G[0].copy() for _ in U)
        check_graph(G, q)
        assert min(map(len, G)) == b and len(ball(G, 0, q)) == cost
    orders = []
    for q, b in [(2, 3), (3, 4), (4, 5)]:
        n, _, _ = smallest_tau_order(q, b)
        assert n == 2*q+1
        orders.append((q, b, n))
    print("sieve: profiles", profiles, "labeled graphs", graphs,
          "exact minima", len(cases), "smallest strong (q,b,n)", orders)

def reduced(H):
    """Solve a nonsingular positive basis of row size <=3 via pair propagation."""
    n = len(H)
    pairs = [set() for _ in H]
    pins, triples = set(), []
    for row in H:
        ids = [j for j, x in enumerate(row) if x]
        if len(ids) == 1:
            pins.add(ids[0])
        elif len(ids) == 2:
            i, j = ids
            pairs[i].add(j)
            pairs[j].add(i)
        else:
            assert len(ids) == 3
            triples.append(ids)
    offset = [F(0)]*n
    coeff = [0]*n
    part = [-1]*n
    seen = set()
    size = 0
    for i in range(n):
        if i in seen:
            continue
        sign = {i: 1}
        todo = [i]
        odd = False
        while todo:
            j = todo.pop()
            for k in pairs[j]:
                if k not in sign:
                    sign[k] = -sign[j]
                    todo.append(k)
                elif sign[k] == sign[j]:
                    odd = True
        seen.update(sign)
        if pins.intersection(sign):
            assert len(sign) == 1
            offset[i] = F(1)
        elif odd:
            for j in sign:
                offset[j] = F(1, 2)
        else:
            for j, s in sign.items():
                part[j], coeff[j], offset[j] = size, s, F(s < 0)
            size += 1
    K = [[sum(coeff[j] for j in row if part[j] == i)
          for i in range(size)] for row in triples]
    h = [1-sum(offset[j] for j in row) for row in triples]
    assert len(K) == size and all(sum(map(abs, row)) <= 3 for row in K)
    z = mv(inv(K), h)
    t = [offset[j]+(coeff[j]*z[part[j]] if part[j] >= 0 else 0) for j in range(n)]
    assert mv(H, t) == [1]*n
    den = lcm(*(x.denominator for x in t))
    d = int(abs(det(K)))
    assert (2*d) % den == 0
    if all(v.denominator == 1 for v in h):
        assert lcm(d, 2 if F(1, 2) in offset else 1) % den == 0
    return t


def trace_realization(M, q):
    end = q-2
    n, m = len(M), len(M[0])
    G = [{i+1} for i in range(end)] + [set(range(end+1, end+1+n))]
    G += [{end+1+n+j for j, t in enumerate(row) if t} for row in M]
    G += [{0} for _ in range(m)]
    check_graph(G, q)
    A = traces(G, 0, q)
    assert len(A) == q-1+n and len(A[0]) == q-1+m
    assert sorted(transpose(A)) == sorted(transpose(
        [row+[0]*m for row in eye(q-1)] + [[0]*(q-1)+row for row in M]))
    return G


def dyadic(h):
    M = []
    for i in range(h):
        x, z, y = 3*i, 3*i+1, 3*i+2
        for group in ({x, y}, {z, y}, {x, z} | ({x-1} if i else set())):
            M.append([int(j in group) for j in range(3*h)])
    return M


def balanced(M):
    for s in range(3, min(len(M), len(M[0]))+1, 2):
        for I in combinations(range(len(M)), s):
            for J in combinations(range(len(M[0])), s):
                A = [[M[i][j] for j in J] for i in I]
                if all(sum(r) == 2 for r in A+transpose(A)):
                    return False
    return True


def check_trace_systems():
    checked = bases = bal = 0
    for codes in product(range(1, 8), repeat=3):
        M = [[(i >> j) & 1 for j in range(3)] for i in codes]
        vertices = list(priced_vertices(M))
        assert vertices
        opt = min(sum(t) for _, t, _ in vertices)
        is_bal = balanced(M)
        for H, t, d in vertices:
            assert reduced(H) == t
            b = lcm(*(v.denominator for v in t))
            assert d % b == 0 and b <= 2
            if is_bal:
                assert b == 1
            bases += 1
        assert integer_cover(M, 2) == 2*opt
        if is_bal:
            assert integer_cover(M, 1) == opt
            bal += 1
        checked += 1
    regular = [[int(i != j) for j in range(4)] for i in range(4)]
    assert abs(det(regular)) == 3 and nu(regular) == F(4, 3)
    assert reduced(regular) == [F(1, 3)]*4 and not balanced(regular)
    assert integer_cover(regular, 3) == 4
    mixed = [row+[0]*4 for row in dyadic(1)] + [[0]*3+row for row in regular]
    assert lcm(*(x.denominator for x in reduced(mixed))) == 6
    for q in range(2, 9):
        G = trace_realization(regular, q)
        A = traces(G, 0, q)
        assert integer_cover(A, 3) == 3*(q-1)+4
        for h in (1, 2, 3, 5):
            M = dyadic(h)
            t = reduced(M)
            assert t == mv(inv(M), [1]*(3*h))
            assert abs(det(M)) == lcm(*(v.denominator for v in t)) == 2**h
            dual = mv(inv(transpose(M)), [1]*(3*h))
            assert min(dual) > 0 and sum(dual) == sum(t) == h+1-F(1, 2**h)
            G = trace_realization(M, q)
            assert max(map(sum, traces(G, 0, q))) <= 3
    print(f"Trace systems: {checked} matrices ({bal} balanced), {bases} positive bases,"
          " 7 regular and 28 dyadic realizations")


def check_rims_and_geometry():
    counts = bases = 0
    for q in range(2, 10):
        for L in (q+1, q+3):
            root_end = q-2
            start = root_end+1
            u = start+L
            Y = set(range(start, u))
            G = [{i+1} for i in range(root_end)] + [Y]
            G += [{u, start+(j+1) % L} for j in range(L)] + [{0}]
            check_graph(G, q)
            R = traces(G, 0, q)
            assert len(R) == len(R[0]) == q-1+L
            assert abs(det(R)) == L
            v = mv(inv(R), [1]*len(R))
            dual = mv(inv(transpose(R)), [1]*len(R))
            assert min(v+dual) > 0 and sum(v) == sum(dual) == q-F(1, L)
            assert lcm(*(x.denominator for x in v)) == L
            bases += 1
            for b in range(1, 2*L+2):
                j = b//L
                a = [0]+[b]*root_end+[j+(i < b % L) for i in range(L)]+[b-j]
                expected = q*b-j
                assert check_cover(G, q, 0, a, b) == expected
                assert min(c+max(b, L*(b-c)) for c in range(b+1))+root_end*b == expected
                if L <= 5 and b <= 5:
                    assert integer_cover(R, b) == expected
                counts += 1
        # The q tails of a cycle are disjoint. Use rational planes and
        # a complete intersection model, and check the tight interval bound.
        E = eye(2*q)
        H = [[sum(E[2*x][i]*E[2*x+1][j] - E[2*x][j]*E[2*x+1][i]
                  for x in range(q)) for j in range(2*q)] for i in range(2*q)]
        assert det(H) == 1
        for N in (q, 2*q):
            bound = sum(min(q-2, N-i) for i in range(1, N+1))
            assert sum(j-i <= q-2 for i, j in combinations(range(N), 2)) == bound
            assert comb(N, 2) > bound
    print(f"Single rims: {counts} exact costs, {bases} matched circuit bases,"
          " 8 parity and 16 interval checks")


def check_contractions():
    # Nonvacuous local model of the redirection, with a genuine shortened
    # cycle. No attempt to instantiate the impossible small-order hypothesis.
    for q in range(4, 14):
        a, c, b = 1, 2, 3
        G = [{a, c, b}, set(), set(), set()]
        layers = [{0}, {a, c, b}]
        extra = {}
        for j in range(2, q+1):
            layers.append(set(range(len(G), len(G)+3)))
            G.extend([set(), set(), set()])
            if j < q:
                extra[j] = len(G)
                G.append(set())
        G[a] = {c} | set(sorted(layers[2])[:2])
        G[c] = {b} | set(sorted(layers[2])[:2])
        G[b] = {extra[2]} | set(sorted(layers[2])[1:])
        for j in range(2, q):
            for y in layers[j]:
                G[y] = layers[j+1].copy()
            G[extra[j]] = set(sorted(layers[j+1])[:2]) | {a if j == q-1 else extra[j+1]}
        for y in layers[-1]:
            G[y] = {0}
        check_graph(G, q)
        x = extra[q-1]
        assert x in ball(G, a, q) - ball(G, a, q-1)
        assert rev(G)[a] == {x, 0}
        live = sorted(set(range(len(G)))-{0, x})
        index = {v: j for j, v in enumerate(live)}
        H = [{index[a if y == x else y] for y in (G[0] if v in layers[-1] else G[v])}
             for v in live]
        check_graph(H, q-1)
        assert min(map(len, H)) == 3
        assert index[a] in ball(H, index[a], q)
        Z = {index[z] for z in layers[-1]}
        for z in Z:
            assert not ball(H, z, q-1) & Z
        assert min(len(ball(H, z, q-1)) for z in range(len(H))) >= 3*(q-1)
    print("Contractions: 10 strong models, including loss of exactly one girth step")


# Separation witnesses. All vertex numbers for a cyclic layer construction
# start with consecutive old blocks, followed by auxiliary points.
def h22_prime(G, transitive=False):
    """Least module containing every pair, by adjoining all splitters."""
    n = len(G)
    full = (1 << n) - 1
    out = [sum(1 << j for j in row) for row in G]
    inc = [sum(1 << j for j in row) for row in rev(G)]
    for x in range(1 if transitive else n):
        split = [(out[x] ^ out[j]) | (inc[x] ^ inc[j]) for j in range(n)]
        for y in range(x + 1, n):
            seen = (1 << x) | (1 << y)
            todo = 1 << y
            while todo and seen != full:
                bit = todo & -todo
                add = split[bit.bit_length() - 1] & ~seen
                seen |= add
                todo = (todo ^ bit) | add
            assert seen == full, (x, y, seen)


def h22_family(q, m, chain):
    g = q + 1
    blocks = [set(range(i*g, (i+1)*g)) for i in range(m)]
    old = m*g
    G = [blocks[(i+1) % m] | {i*g + (j+1) % g}
         for i in range(m) for j in range(g)]
    x = g + 1
    if chain:
        # y = 0 is omitted by z, including when q = 2 and u_1 = z.
        G.extend([{x, old+i+1} for i in range(q-2)])
        G.append({j for j in range(old) if j % g})
        G[0].add(old)
    else:
        G.extend([G[i*g].copy() for i in range(m)])
        for i in range(m):
            G[((i-1) % m)*g].add(old+i)
    n = len(G)
    check_graph(G, q)
    h22_prime(G)
    check_dual(G, q, [F(1, old)] * old + [0] * (n-old))

    # All roots of the marker graph and one root of the chain graph fail.
    roots = [x] if chain else range(n)
    for r in roots:
        i = r // g if r < old else r-old
        a = [0] * n
        for d in range(1, g):
            for j in blocks[(i+d) % m]:
                a[j] = F(1, g if d == 1 else g+1)
        value = check_cover(G, q, r, a)
        assert value == 1 + F((q-1)*g, g+1) < q
    if chain:
        l = [F(1, g) if j < g*g and j % g else 0 for j in range(n)]
        check_pack(G, q, n-1, l)
        assert sum(l) == q

    if m == g:
        # A price strictly below q on V - {x} covers each tail avoiding x.
        a = [0] * n
        for i, block in enumerate(blocks):
            if i != 1:
                for j in block:
                    a[j] = F(1, g) if i == 2 else F(1, g+1)
        assert a[x] == 0 and sum(a) == 1 + F((q-1)*g, g+1) < q
        assert all(x in row or sum(a[j] for j in row) >= 1 for row in G)
    else:
        for r in range(n):
            i = r // g if r < old else (0 if chain else r-old)
            eligible = set(range(old)) - blocks[i] - blocks[i-1]
            assert len(eligible) == (m-2)*g
            load = [0] * n
            for t in eligible:
                for j in G[t]:
                    load[j] += q
            assert load[r] == 0 and max(load) <= len(eligible)
    return len(roots)


def h22_outer_shift(q, d):
    """Solve (I+qA)b = 1 - m e_0 by fraction-free elimination."""
    m = q*d + 1
    rows = [{(i+j) % m for j in range(1, d+1)} for i in range(m)]
    B = [[int(i == j) + q*(j in rows[i]) for j in range(m)]
         + [1 - m*(i == 0)] for i in range(m)]
    prev = 1
    for k in range(m-1):
        pivot = B[k][k]
        assert pivot  # every leading principal determinant is 1 mod q
        for i in range(k+1, m):
            for j in range(k+1, m+1):
                num = pivot*B[i][j] - B[i][k]*B[k][j]
                B[i][j], rem = divmod(num, prev)
                assert rem == 0
            B[i][k] = 0
        prev = pivot
    b = [F(0)] * m
    for i in reversed(range(m)):
        b[i] = (B[i][m] - sum(B[i][j]*b[j] for j in range(i+1, m))) / F(B[i][i])
    assert sum(b) == 0
    assert all(b[i] + q*sum(b[j] for j in rows[i]) == 1-m*(i == 0)
               for i in range(m))
    return rows, b


def h22_substitution(q, d):
    # A tight inner cycle tests the constant term of the lift. The formal
    # epsilon test below is conditional, never a q-free counterexample.
    outer, b = h22_outer_shift(q, d)
    m, g = len(outer), q+1
    h22_prime(outer)
    z = m + g - 1
    inner = {0} | set(range(m, z))
    ring = sorted(inner)
    G = [set() for _ in range(z+1)]
    for i in range(1, m):
        for j in outer[i]:
            G[i].update(inner if j == 0 else {j})
    for i, x in enumerate(ring):
        G[x] = outer[0] | {ring[(i+1) % g]}
    u, v = ring[:2]
    G[z] = G[v] | {v}
    G[u].add(z)
    check_graph(G, q)
    h22_prime(G)
    good = 0
    for r in range(1, m):
        tails = {(r+j*d) % m for j in range(q)}
        if 0 not in tails:
            check_pack(G, q, r, [int(i in tails) for i in range(z+1)])
            good += 1
    assert good == m-q

    eps = F(1, g)
    delta = eps / (2*(m+max(map(abs, b))))
    a = [1 + delta*x for x in b]
    assert min(a) > 0 and sum(a) == m
    w = [0 if i == z else (a[0]/g if i in inner else a[i]) for i in range(z+1)]
    assert sum(w) == m
    surplus = [w[i]+q*sum(w[j] for j in row)-m for i, row in enumerate(G)]
    assert all(surplus[i] == delta for i in range(1, m))
    assert all(surplus[i] == -(m-1)*delta for i in inner)
    assert surplus[z] == surplus[v] + (q-1)*w[v]
    assert min(surplus[i] + a[0]*eps for i in inner | {z}) > 0
    return good


def h22_spectral(q):
    # Two explicit branches suffice to check incidence types for all K.
    # For q <= 3 additionally build all q^5 branches.
    g, K = q+1, q**5
    branches = K if q <= 3 else 2
    first = q-1
    Y = set(range(first, first+g))
    u = first+g
    A = set(range(u+1, u+1+branches))
    B = {i+branches for i in A}
    G = [{i+1} for i in range(q-2)] + [Y.copy()]
    G += [{first + (i+1) % g, u} for i in range(g)]
    G += [A.copy()] + [{i+branches} for i in sorted(A)] + [{0} for _ in B]
    n = len(G)
    check_graph(G, q)
    a = [1 if 1 <= i < first else F(1, g) if i in Y else 0 for i in range(n)]
    a[u] = F(g-1, g)
    assert check_cover(G, q, 0, a) == q - F(1, g)
    # Prune 0, then successive classes using a single trace on the rim.
    live = set(range(n)) - {0}
    for group in (B, A, {u}, Y, set(range(1, first))):
        for r in group:
            S = ({r} | ball(G, r, q-1)) & live
            assert len(S-Y) + int(bool(S & Y)) < q
            assert all(u in G[y] for y in S & Y)
        live -= group
    assert not live
    # Actual permissible row choices, including the compressed long jump.
    rows = [{first} for _ in range(first)] + [{u} for _ in Y]
    rows += [A] + [{i+branches} for i in sorted(A)] + [{0} for _ in B]
    for r, row in enumerate(rows):
        assert row <= ({r} | ball(G, r, q-1))
        assert sum(len(G[i]) for i in row) == len(set().union(*(G[i] for i in row)))
    # Unnormalized left eigenweights per vertex on the five occupied types.
    p = [F(1, q**k) for k in range(5)]
    assert [K*p[4], *p[:4]] == [q*x for x in p]
    assert K == q**len(p)  # stationary geometric mean at equality
    if branches == K:
        weights = [0] * n
        weights[0], weights[first], weights[u] = p[:3]
        for i in A:
            weights[i], weights[i+branches] = p[3:]
        incoming = [0] * n
        for i, row in enumerate(rows):
            for j in row:
                incoming[j] += weights[i]
        assert incoming == [q*x for x in weights]
        mass = sum(weights)
        check_dual(G, q, [x / mass for x in weights])


def check_hierarchy():
    bad, lifts, good, patterns, spectral = 0, 0, 0, 0, 0
    for q in range(2, 7):
        g = q+1
        cycle = [{(i+1) % g} for i in range(g)]
        check_graph(cycle, q)
        h22_prime(cycle)
        check_dual(cycle, q, [F(1, g)] * g)
        for r in range(g):
            check_pack(cycle, q, r, [int(j != (r-1) % g) for j in range(g)])
        for m in (g, g+2):
            for chain in (False, True):
                bad += h22_family(q, m, chain)
                patterns += 1
        for d in (1, 3, 5):
            good += h22_substitution(q, d)
            lifts += 1
        h22_spectral(q)
        spectral += 1
    print(f"Hierarchy q=2..6: 5 cycles, {patterns} prime separations, {bad} bad-root covers, "
          f"{lifts} conditional lift tests ({good} good roots), {spectral} spectral tests")

# Rigidity identities. The positive-inverse controls below deliberately have
# a q-cycle. They check algebra, never the existence of a q-free obstruction.
def _rg_dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def _rg_coupling(A, q, T, r, s, ell, k):
    n = len(A)
    eps = 1 / F(sum(map(sum, T)))
    pi = [[eps*x for x in row] for row in T]
    w = list(map(sum, pi))
    p = list(map(sum, transpose(pi)))
    d = [1-u for u in mv(transpose(A), ell)]
    e = [1-u for u in mv(A, k)]
    assert min(d+e) >= 0 and d[r] == e[s] == 1
    nu, mu = sum(ell), sum(k)
    df, dr = q-nu, q-mu
    ak = _rg_dot(ell, mv(A, k))
    assert ak <= min(nu, mu)
    ew, pk = _rg_dot(ell, w), _rg_dot(p, k)
    assert df == eps*nu + q*_rg_dot(d, w) - ew
    assert dr == eps*mu + q*_rg_dot(e, p) - pk
    assert df*(1+eps-max(w)) >= q*(eps+w[r]-max(w))
    assert dr*(1+eps-max(p)) >= q*(eps+p[s]-max(p))
    lpi = mv(transpose(pi), ell)
    assert [q*x for x in mv(transpose(pi), d)] == [
        df*pj + v - eps*t for pj, v, t in zip(p, lpi, ell)]
    cross = _rg_dot(ell, k)
    lhs = q*q*_rg_dot(d, mv(pi, e)) + eps*(df*mu+dr*nu+cross+nu*mu-q*ak)
    rhs = df*dr + df*pk + dr*ew + _rg_dot(lpi, k)
    assert lhs == rhs >= q*q*pi[r][s] + eps*(max(df*mu, dr*nu)+cross)


def _rg_star(B, T, q, x, y):
    # Remove a fraction of one arc. Exactly at the predicted threshold
    # both right and left nonnegative kernels certify value one.
    n = len(B)
    idx = range(n)
    threshold = F(1)/(q*T[y][x])
    assert 0 < threshold <= 1
    for t in (threshold/2, threshold, F(1)):
        C = [row[:] for row in B]
        C[x][y] -= q*t
        scale = 1-q*t*T[y][x]
        assert det(C) == det(B)*scale
        if scale > 0:
            expected = [[T[i][j]+q*t*T[i][x]*T[y][j]/scale
                         for j in idx] for i in idx]
            assert inv(C) == expected and min(map(min, expected)) >= 0
        else:
            assert max(mv(transpose(C), T[y])) <= 0
            if scale == 0:
                assert not any(mv(C, [row[x] for row in T]))
                assert not any(mv(transpose(C), T[y]))


def check_rigidity():
    controls = cuts = paired = stars = edits = joint = geometry = folds = 0
    for q in range(2, 10):
        # A q-free tight cycle has the predicted diameter and extremal cut
        # geometry but is not a strict failure. Inspect both orientations.
        m = q+1
        H = [{(i+1) % m} for i in range(m)]
        for G in (H, rev(H)):
            d = [[0 if i == j else next(t for t in range(1, q+1)
                   if j in ball(G, i, t)) for j in range(m)] for i in range(m)]
            assert all(max(row) == q for row in d)
            assert all(d[j][i] == q for i in range(m) for j in G[i])
            for a in range(1, m):
                U, W = set(range(a)), set(range(a, m))
                (i, j), = [(i, j) for i in U for j in G[i] & W]
                (v, u), = [(v, u) for v in W for u in G[v] & U]
                assert d[u][i] == max(d[h][i] for h in U)
                assert d[j][v] == max(d[j][h] for h in W)
                assert d[u][i]+1+d[j][v] == q
                geometry += 1

        # A common corridor realizes a reciprocal pair in the order proof.
        # Only the degree, girth and antichain hypotheses are claimed here.
        a, k = m//2, (m+1)//2
        G0 = [row.copy() for row in H] + [{m+t+1} for t in range(k-1)] + [{1, a+1}]
        G0[0].add(m)
        G0[a].add(m)
        assert all(i not in ball(G0, i, q) for i in range(m+k))
        for G in (G0, rev(G0)):
            assert all(not x <= y for i, x in enumerate(G)
                       for j, y in enumerate(G) if i != j)
        tails = (set(range(m))-{0, a}) | {m, m+k-1}
        assert len(tails) == m
        assert all(not G0[i] & G0[j] for i in tails for j in tails if i != j)
        assert all((j in tails)+q*sum(j in G0[i] for i in tails) <= m
                   for j in range(len(G0)))
        folds += 1
        n = q
        idx = range(n)
        G = [{(i+1) % n} for i in idx]
        assert all(i in ball(G, i, q) for i in idx)  # outside QFree(q)
        A = [[F(j in G[i]) for j in idx] for i in idx]
        B = [[F(i == j) + q*A[i][j] - 1 for j in idx] for i in idx]
        T = inv(B)
        assert mm(B, T) == eye(n) == mm(T, B)
        assert min(map(min, T)) >= 0
        assert all(T[i][j] > 0 for i in idx for j in idx if i != j)
        mass = sum(map(sum, T))
        eps = 1 / F(mass)
        w, p = [[sum(row)*eps for row in mat] for mat in (T, transpose(T))]
        assert sum(w) == sum(p) == 1 and min(w+p) > 0
        assert mv(B, w) == mv(transpose(B), p) == [eps]*n
        determinant = det(B)
        assert all((determinant*T[i][j] - (1 + (1-n)*(i == j))) % q == 0
                   for i in idx for j in idx)
        arcs = [(i, (i+1) % n) for i in idx]
        assert mass == len(arcs)-n + sum(T[i][i] for i in idx) + sum(
            q*T[j][i]-1 for i, j in arcs)
        assert mass > len(arcs)-n
        # Check strict tilted cuts on both equalizers and nonnegative
        # inequalities on all extreme rays. The controls have no proper cycle.
        for graph, mat in ((G, T), (rev(G), transpose(T))):
            for mask in range(1, (1 << n)-1):
                S = {i for i in idx if mask >> i & 1}
                if len(S) < 2:
                    continue
                border = set().union(*(graph[i] for i in S))-S
                assert border
                g = mv(transpose(mat), [F(i in S)+q*F(i in border)-1 for i in idx])
                assert min(g) >= 0 and sum(g[i] for i in S) > 1
                assert sum(g) > 1
                cuts += 1
        for i, j in arcs:
            _rg_star(B, T, q, i, j)
            stars += 1
        # q A T has constant row and column sums q: use exact Perron
        # witnesses for simultaneous proportional thinning on all arcs.
        for alpha in (F(1, 2*q), F(1, q), F(1)):
            C = [[B[i][j]-q*alpha*A[i][j] for j in idx] for i in idx]
            R = [[q*alpha*t for t in row] for row in mm(A, T)]
            rho = q*alpha
            assert list(map(sum, R)) == list(map(sum, transpose(R))) == [rho]*n
            assert mm(C, T) == [[F(i == j)-R[i][j] for j in idx] for i in idx]
            if rho < 1:
                assert min(map(min, inv(C))) >= 0
            else:
                assert max(mv(transpose(C), p)) <= 0
                if rho == 1:
                    assert not any(mv(C, w))
            joint += 1
        # Two independent head-avoiding packings. C_q is not q-free:
        # these are algebraic tests using the constraints A^t ell <= 1-e_r,
        # A k <= 1-e_s, with no inference about its radius-q balls.
        for r in idx:
            for s in idx:
                ell = [F((i+1) % n != r) for i in idx]
                k = [F(i != (s+1) % n) for i in idx]
                _rg_coupling(A, q, T, r, s, ell, k)
                paired += 1
        # A small fractional star addition chosen so that the updated
        # inverse is strictly positive, then an arbitrary fractional deletion.
        # Such an addition is an algebraic control only, not a q-free edit.
        if n >= 3:
            x, y, z = 0, 1, 2
            amt = min(F(1, 2), min(map(min, T)) / (2*q*max(map(max, T))**2))
            assert amt > 0
            C = [row[:] for row in B]
            C[x][z] += q*amt
            U = inv(C)
            assert min(map(min, U)) > 0
            for i in idx:
                for j in idx:
                    assert U[i][j] == T[i][j]-q*amt*T[i][x]*T[z][j]/(1+q*amt*T[z][x])
                    assert q*amt*max(0, T[i][x]*T[z][j]-T[i][j]*T[z][x]) < T[i][j]
            A1 = [row[:] for row in A]
            A1[x][z] += amt
            for r in idx:
                s = (r+1) % n
                ell = [F(0) if A1[i][r] else F(i+1, 2*n) for i in idx]
                k = [F(0) if A1[s][j] else F(n-j, 2*n) for j in idx]
                _rg_coupling(A1, q, U, r, s, ell, k)
                paired += 1
            for t in (F(0), F(1, 2), F(1)):
                D = [row[:] for row in C]
                D[x][y] -= q*t
                criterion = q*((1-t)*T[y][x]+amt*T[z][x]) > sum(row[x] for row in T)-T[x][x]
                assert criterion == (q*t*U[y][x] < 1)
                if criterion:
                    assert min(map(min, inv(D))) >= 0
                else:
                    assert max(mv(transpose(D), U[y])) <= 0
                edits += 1
        controls += 1
    print(f"Rigidity: {geometry} tight-cycle cuts, {folds} corridors; outside QFree, {controls} cycles, "
          f"{cuts} cone cuts, {paired} coupling pairs, {stars} arc thresholds, "
          f"{edits} fractional star edits, {joint} simultaneous deletions")


def tournament_rows(indices):
    size = len(indices)
    m = size if size % 2 else size+1
    return [{y for j, y in enumerate(indices) if 0 < (j-i) % m <= m//2}
            for i in range(size)]


def check_minimum_degree_orders():
    for b in range(3, 32):
        t = (b-1)//2
        U, V, W = list(range(1, b+1)), list(range(b+1, 2*b)), {2*b, 2*b+1}
        G = [set(U)] + tournament_rows(U) + tournament_rows(V) + [{0} | set(U) for _ in W]
        for j, v in enumerate(V):
            G[v] |= W | {0} | {U[(j+x) % b] for x in range(t-1)}
            for u in U:
                if u not in G[v]:
                    G[u].add(v)
        check_graph(G, 2)
        assert len(G) == 2*b+2 and min(map(len, G)) == b
        assert ball(G, 0, 2) == set(U+V)
        H = tournament_rows(range(2*b+1))
        assert min(map(len, H)) == b
        assert all(len(ball(H, r, 2)) == 2*b for r in range(len(H)))
    print("Minimum degree orders: 29 strong failures and 29 regular controls")


def check_walk_count():
    from math import factorial
    cases = 0
    for q in range(2, 8):
        for b in range(1, 4):
            n = q*b+1
            G = [{(i+j) % n for j in range(1, b+1)} for i in range(n)]
            check_graph(G, q)
            paths = {(0,)}
            for _ in range(q):
                paths = {p+(j,) for p in paths for j in G[p[-1]]}
            unordered = {frozenset(p[1:]) for p in paths}
            assert len(unordered) == len(paths) == b**q
            assert all(len(s) == q and 0 not in s for s in unordered)
            assert comb(len(ball(G, 0, q)), q) >= b**q
            assert all(len(ball(G, 0, j)) == j*b for j in range(1, q+1))
            ell = [int(i in range(0, q*b, b)) for i in range(n)]
            check_pack(G, q, 0, ell)
            cases += 1
        G = layered(q, q+1, 1)
        a = ramp(q, q+1, 1, 1, False)
        coeff = [F(1)]+[F(0)]*q
        for v in a:
            for j in range(q, 0, -1):
                coeff[j] += v*coeff[j-1]
        assert sum(a)**q >= factorial(q)*coeff[q] >= factorial(q)
    print(f"Path counts: {cases} interval digraphs and 6 fractional product bounds")



def check_circuit_rectangles():
    """Use exact restricted covers on positive-inverse controls outside QFree."""
    total = signed = 0
    for q in range(2, 10):
        idx = range(q)
        for step in range(1 if q < 3 else 2):
            A = [[F((i+1) % q == j) for j in idx] for i in idx]
            B = [[F(i == j)+q*A[i][j]-1 for j in idx] for i in idx]
            T = inv(B)
            if step:
                amt = min(F(1, 2), min(map(min, T)) / (2*q*max(map(max, T))**2))
                A[0][2] += amt
                B[0][2] += q*amt
                T = inv(B)
            eps = 1/F(sum(map(sum, T)))
            P = [[eps*v for v in row] for row in T]
            w, p = [list(map(sum, M)) for M in (P, transpose(P))]
            assert min(map(min, P)) >= 0
            for r in idx:
                # A restricted basis consists of all successors except r,
                # with internal triangular perturbations when step = 1.
                cover = []
                for M, jmp in ((A, 1), (transpose(A), -1)):
                    cols = [j for j in idx if j != r]
                    rows = [(j-jmp) % q for j in cols]
                    H = [[M[i][j] for j in cols] for i in rows]
                    z = mv(inv(H), [1]*len(rows))
                    assert min(z) > 0
                    v = [F(0)]*q
                    for j, value in zip(cols, z):
                        v[j] = value
                    cover.append(v)
                a, b = cover
                # At some controls increase a positive price to overcover
                # a center, testing the sign convention on the residuals.
                if step and r == 0:
                    a[2] += F(1, 7)
                U = [1-t for t in mv(A, a)]
                V = [1-t for t in mv(transpose(A), b)]
                if min(U+V) < 0:
                    signed += 1
                nu_a, mu_b = sum(a), sum(b)
                delta, gamma = q-nu_a, q-mu_b
                assert [q*t for t in mv(P, U)] == [
                    delta*w[i]+t-eps*a[i] for i, t in enumerate(mv(P, a))]
                assert [q*t for t in mv(transpose(P), V)] == [
                    gamma*p[i]+t-eps*b[i] for i, t in enumerate(mv(transpose(P), b))]
                left = q*q*_rg_dot(V, mv(P, U))
                right = _rg_dot([v+gamma for v in b], mv(P, [v+delta for v in a]))
                right -= eps*(_rg_dot(b, a)+nu_a*mu_b-q*_rg_dot(b, mv(A, a))
                              +delta*mu_b+gamma*nu_a)
                assert left == right
                out = {i for i in idx if U[i] > 0} | {r}
                inc = {i for i in idx if V[i] > 0} | {r}
                X = {i for i in inc if not a[i]}
                Y = {j for j in out if not b[j]}
                area = q*sum(P[i][j] for i in inc for j in out)
                assert area >= sum(delta*w[i]+_rg_dot(P[i], a) for i in X)
                assert area >= sum(gamma*p[j]+_rg_dot(transpose(P)[j], b) for j in Y)
                assert area <= q*min(sum(w[i] for i in inc), sum(p[j] for j in out))
                total += 1
    print(f"Signed cover identities outside QFree: {total} rectangle tests,"
          f" {signed} with negative residuals")



def check_translations():
    roots = tests = 0
    for q in range(2, 6):
        d = 4*q
        L = q*d+1
        D0 = L+d-1
        for m in (q+1, q+3):
            n = m*L
            X = range(n)

            def shift(i, a, b):
                return ((i//L+a) % m)*L + (i % L+b) % L

            def neg(i):
                return (-(i//L) % m)*L + (-i) % L

            G = [{shift(i, 0, j) for j in range(1, d+1)}
                 | {shift(i, 1, j) for j in range(1, L)} for i in X]
            H = rev(G)
            assert len(set(map(frozenset, G))) == len(set(map(frozenset, H))) == n
            assert all(len(G[i]) == len(H[i]) == D0 for i in X)
            assert all({neg(j) for j in G[i]} == H[neg(i)] for i in X)
            for a, b in ((1, 0), (0, 1)):
                assert all({shift(j, a, b) for j in G[i]} == G[shift(i, a, b)] for i in X)
            # The generators just checked are transitive. It suffices
            # to close pairs containing 0 and to check girth at 0.
            h22_prime(G, transitive=True)
            assert 0 not in ball(G, 0, q)
            assert len(ball(G, 0, n)) == n
            assert (q+1)*L-(1+q*D0) == q
            check_dual(G, q, [F(1, n)]*n)
            # Translation and negation carry each tested certificate to
            # every vertex and both orientations. Also test all directly
            # with scaled integer prices at the two smallest parameters.
            price = [0]*L + [F(1, L-1)]*L + [F(1, D0)]*((q-1)*L) + [0]*((m-q-1)*L)
            assert check_cover(G, q, 0, price) == F(L, L-1)+(q-1)*F(L, D0) < q
            if m == q+1:
                alpha = F(1, 2*q)
                beta = (1-alpha/q)/(L-1)
                cert = [0]+[alpha/(L-1)]*(L-1)+[beta]*((q-1)*L)
                cert += [0]+[(1-alpha)/d]*d+[0]*(L-d-1)
                assert sum(cert) == 1+(q-1)*L*beta < q
                assert all(0 in G[i] or sum(cert[j] for j in G[i]) >= 1 for i in X)
            else:
                cert = [0]*L+[F(q, (m-2)*L)]*((m-2)*L)+[0]*L
                check_pack(G, q, None, cert)
                assert not sum(cert[i] for i in H[0])
            if q <= 3:
                scale = lcm(*(F(x).denominator for x in price))
                price = [int(x*scale) for x in price]
                for graph in (G, H):
                    for r in X:
                        rows = [0]*n
                        for j in X:
                            rows[shift(j if graph is G else neg(j), r//L, r % L)] = price[j]
                        assert check_cover(graph, q, r, rows, scale) < scale*q
                        tests += 1
            roots += 2*n
    print(f"Two-sided translation examples: 8 primes, {roots} oriented roots by symmetry,"
          f" {tests} direct integer cover checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions")
    check_sieve()
    check_threshold_two()
    check_minimum_degree_orders()
    check_walk_count()
    check_fans()
    check_rims_and_geometry()
    check_contractions()
    check_trace_systems()
    check_hierarchy()
    check_translations()
    check_rigidity()
    check_circuit_rectangles()
    print("PASS — all arithmetic and combinatorial certificate checks completed.")

