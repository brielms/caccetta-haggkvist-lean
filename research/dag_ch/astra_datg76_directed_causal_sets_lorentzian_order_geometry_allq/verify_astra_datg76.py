#!/usr/bin/env python3
"""Exact tests for directed causal diamonds. Run with -B -W error, without -O."""
import ast
import sys
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod
from pathlib import Path
from time import perf_counter_ns

INF = 10**9


def graph(n, edges):
    rows = [set() for _ in range(n)]
    for x, y in edges:
        rows[x].add(y)
    return tuple(map(frozenset, rows))


def circle(n, b=1):
    return graph(n, ((x, (x+s) % n) for x in range(n) for s in range(1, b+1)))


def alter(G, omit=(), add=()):
    drop = set(omit)
    return graph(len(G), [(x, y) for x, vs in enumerate(G) for y in vs
                          if (x, y) not in drop] + list(add))


def transpose(G):
    return graph(len(G), ((y, x) for x, vs in enumerate(G) for y in vs))


def distances(G):
    result = []
    for x in range(len(G)):
        d = [INF]*len(G)
        d[x] = 0
        work = deque([x])
        while work:
            u = work.popleft()
            for v in G[u]:
                if d[v] == INF:
                    d[v] = d[u]+1
                    work.append(v)
        result.append(d)
    return result


def girth(G, d):
    return min((1+d[y][x] for x, row in enumerate(G) for y in row), default=INF)


def walk_data(G, q):
    paths = defaultdict(list)
    for x in range(len(G)):
        level = [(x,)]
        for t in range(q+1):
            for p in level:
                assert len(set(p)) == len(p)
                paths[p[0], p[-1]].append(p)
            if t < q:
                level = [p+(v,) for p in level for v in G[p[-1]]]
    return paths


def links(G):
    inc = transpose(G)
    return graph(len(G), ((x, y) for x, row in enumerate(G)
                          for y in row if not row & inc[y]))


def diamonds(d, r):
    V = range(len(d))
    return {(x, y): frozenset(z for z in V if d[x][z]+d[z][y] <= r)
            for x in V for y in V if d[x][y] <= r}


def layers(d, r):
    return {pair: len(S)-2 for pair, S in diamonds(d, r).items() if pair[0] != pair[1]}


def closure_tests(G, q):
    d = distances(G)
    V = range(len(G))
    g = girth(G, d)
    assert g > q
    for r in range(1, q+1):
        D = diamonds(d, r)
        assert all((x, y) not in D or (y, x) not in D
                   for x in V for y in V if x != y) == (g > 2*r)
        assert any((x, z) not in D for x, y in D for z in V if (y, z) in D) == any(
            r+1 in row for row in d)
        for z in V:
            sizes = {x: sum(z in D.get((x, y), ()) for y in V) for x in V if x != z}
            assert all(v == sum(d[z][y] <= r-d[x][z] for y in V) for x, v in sizes.items())
            if max(a for a in d[z] if a < INF) >= r-1:
                assert {x for x in sizes if sizes[x] and sizes[x] == max(sizes.values())} == {
                    x for x in V if z in G[x]}


def chain_dp(paths, q):
    # Formal length-set product, with no multiplicity for time allocations.
    lengths = {xy: frozenset(len(p)-1 for p in ps) for xy, ps in paths.items()}
    gaps = defaultdict(list)
    for (u, v), times in lengths.items():
        if u != v:
            gaps[u].append((v, times))
    current = Counter({(x, x, frozenset([0])): 1 for x in gaps})
    totals = defaultdict(Counter)
    for steps in range(1, q+1):
        nxt = Counter()
        for (x, u, t), n in current.items():
            for v, s in gaps[u]:
                h = frozenset(a+b for a in t for b in s if a+b <= q)
                if h:
                    nxt[x, v, h] += n
                    for r in range(1, q+1):
                        if min(h) <= r:
                            totals[x, v, r, False][steps-1] += n
                        if r in h:
                            totals[x, v, r, True][steps-1] += n
        current = nxt
    return totals, lengths


def closed_curve(H):
    C = Counter()
    for j, value in H.items():
        for a in range(3):
            C[j+a] += value*comb(2, a)
    return C, tuple(F(C[i], C[1]**i) for i in range(max(C)+1))


def clock_check(G, q):
    d = distances(G)
    paths = walk_data(G, q)
    totals, lengths = chain_dp(paths, q)
    link_graph = links(G)
    reduced = walk_data(link_graph, q)
    for (x, y), ps in paths.items():
        assert min(lengths[x, y]) == d[x][y]
        assert (y in link_graph[x]) == (1 in lengths[x, y] and 2 not in lengths[x, y])
        assert set(reduced.get((x, y), ())) == {
            p for p in ps if all(2 not in lengths[u, v] for u, v in zip(p, p[1:]))}
        if x == y:
            continue
        for r in range(1, q+1):
            for exact in (False, True):
                selected = [p for p in ps if (len(p) == r+1 if exact else len(p) <= r+1)]
                vertices = set().union(*selected)
                if exact:
                    expected = {z for z in range(len(G)) if any(
                        r-a in lengths.get((z, y), ()) for a in lengths.get((x, z), ()))}
                else:
                    expected = {z for z in range(len(G)) if d[x][z]+d[z][y] <= r}
                assert vertices == expected
                H = totals[x, y, r, exact]
                if not selected:
                    assert not H
                    continue
                marks = {t for p in selected for k in range(len(p)-1)
                         for t in combinations(p[1:-1], k)}
                assert H == Counter(map(len, marks))
                C, ratios = closed_curve(H)
                assert C[1] == len(vertices) and ratios[1] == 1
                assert max(C)-1 == max(len(p)-1 for p in selected)
    return totals, lengths


def check_orders():
    for q in range(2, 9):
        chain = graph(q+2, ((i, i+1) for i in range(q+1)))
        full = graph(q+2, combinations(range(q+2), 2))
        assert links(full) == chain
        for G in (chain, circle(q+1), circle(2*q+1), full):
            closure_tests(G, q)
        A = graph(4, [(0, 1), (1, 2), (1, 3)])
        B = alter(A, add=[(0, 2), (0, 3)])
        assert diamonds(distances(A), q) == diamonds(distances(B), q)
        for G, t in ((A, F(1, q)), (B, F(0))):
            w = [0, t, 1, 1]
            p = [t, 0, 1, 1]
            assert min(w[i]+q*sum(w[z] for z in G[i]) for i in range(4)) == 1
            assert max(p[i]+q*sum(p[z] for z in transpose(G)[i]) for i in range(4)) == 1
            assert sum(w) == sum(p) == 2+t
    print("1, 3  order diagnostics, labeled recovery and two distinct DAG values verified")


def K(s, b, r):
    k = r-1
    return s-1 if s <= k*b else k*(r*b-s+1)


def interval_curves(b, r):
    # Multiply the one-gap series in displacement and minimum time.
    state = Counter({(0, 0): 1})
    totals = defaultdict(Counter)
    for j in range(r):
        nxt = Counter()
        for (a, t), val in state.items():
            for cost in range(1, r-t+1):
                for h in range((cost-1)*b+1, cost*b+1):
                    nxt[a+h, t+cost] += val
                    totals[a+h][j] += val
        state = nxt
    return totals


def check_intervals():
    for q in range(2, 8):
        for b in range(1, 6):
            n = q*b+1
            G = circle(n, b)
            assert links(G) == circle(n)
            d = distances(G)
            assert girth(G, d) == q+1
            assert all(d[x][y] == ((y-x) % n+b-1)//b for x in range(n) for y in range(n))
            curves = clock_check(G, q)[0] if b**q <= 400 else None
            for r in range(1, q+1):
                H = interval_curves(b, r)
                poly = Counter({j: n for j in range((r-1)*b)})
                for a in range(1, b+1):
                    poly[(r-1)*a] += n
                L = layers(d, r)
                assert Counter(L.values()) == poly
                assert all(K((y-x) % n, b, r) == v for (x, y), v in L.items())
                tm = Counter()
                for s in range(1, r*b+1):
                    C, ratios = closed_curve(H[s])
                    assert C[1] == 2+K(s, b, r) and ratios[2] == F(C[2], C[1]**2)
                    assert max(C)-1 == min(s, r)
                    tm[min(s, r)] += n
                    if curves is not None:
                        assert H[s] == curves[0, s, r, False]
                        assert (H[s] if r <= s else Counter()) == curves[0, s, r, True]
                assert tm == Counter({j: n if j < r else n*(r*b-r+1) for j in range(1, r+1)})
                for j in range(2, r+2):
                    assert sum(h[j-2] for h in H.values()) == b**(j-1)*comb(r, j-1)
    for u in range(1, 40):
        f = F(1, 2)*prod(F(2*j, u+2*j) for j in range(1, u))
        assert f == F(u, 4)*sum(F((-1)**i*comb(u-1, i)*2, u+2*i) for i in range(u))
        assert u == 1 or f < last
        last = f
        # Higher-chain reference curve, clearing the two half-step gammas
        # simultaneously by a factorial of length u.
        curve = base_value = F(1)
        for j in range(1, 10):
            curve *= F(1, j+1)*prod(F(2*a, j*u+2*a) for a in range(1, u))
            gamma_ratio = prod(F(2, j*u+2*a) for a in range(u))
            base_value *= F(j*factorial(u), 2*(j+1))*gamma_ratio
            assert curve == base_value
            if u <= 2:
                assert curve == F(1, factorial(j+1)**u)
            if j == 1:
                assert curve == f
    print("2  tight intervals, exact and cumulative chains, time and MM calibration verified")


def Pdim(dim, a):
    return prod(1+F(dim*a, 2*i) for i in range(1, dim//2+2))


@lru_cache(None)
def stencil(dim):
    h = dim//2+1
    v = [Pdim(dim, i) for i in range(h+3)]
    c = []
    while v:
        c.append(v[0])
        v = [a-b for a, b in zip(v, v[1:])]
    assert c[-2:] == [0, 0]
    c = c[:-2]
    assert all((-1)**i*x > 0 for i, x in enumerate(c))
    assert sum(c) == Pdim(dim, -1)
    assert all(c[j] == sum((-1)**i*comb(j, i)*Pdim(dim, i)
                           for i in range(j+1)) for j in range(h+1))
    T = F(2**(dim-1), dim+1) if dim % 2 else F(comb(dim, dim//2), dim+2)
    return T, c


def coeff(c, i):
    return c[i] if i < len(c) else F(0)


def bd_matrix(n, L, dim):
    T, c = stencil(dim)
    mat = [[-T if x == y else F(0) for x in range(n)] for y in range(n)]
    for (x, y), h in L.items():
        mat[y][x] = coeff(c, h)
    assert -sum(map(sum, mat)) == n*T-sum(count*coeff(c, k)
                                          for k, count in Counter(L.values()).items())
    return mat


def half_curv(dim, k, b):
    T, c = stencil(dim)
    return T-sum(c[:k*b])-sum(c[k:k*b+1:k])


def check_bd():
    single = graph(2, [(0, 1)])
    assert [-2*sum(row) for row in bd_matrix(2, layers(distances(single), 2), 2)] == [1, -1]
    table = {
        2: (["3/2", "5/2", "3/2"], ["1/2", "-1/2"], ["1/2"], ["1/2"]),
        3: (["27/8", "9/2", "9/4"], ["9/8", "-9/8"], ["9/8"], ["9/8"]),
        4: (["9", "2", "-6", "2"], ["-7", "-15"], ["1", "9"], ["1"])}
    for dim in range(2, 42):
        T, c = stencil(dim)
        h = len(c)-1
        if dim % 2:
            den = 2**h*factorial(h)
            assert T.denominator % 2
            assert all((den*v).denominator == 1 and int(den*v) % 2 == (j == 1)
                       for j, v in enumerate(c))
            assert (4-4*Pdim(dim, 1)+Pdim(dim, 2)).denominator % 2 == 0
            if h in (3, 5):
                assert T-half_curv(dim, 1, 3) == {3: F(59, 4), 5: F(-51607, 32)}[h]
            if h >= 7:
                assert Pdim(dim, 3) > 5*Pdim(dim, 2)
        for k in range(1, h+4):
            for b in range(1, h//k+5):
                U = min(k, h+1)
                V = min(b, 1+h//U)
                value = half_curv(dim, k, b)
                assert value == half_curv(dim, U, V)
                if k > h:
                    assert value == T-Pdim(dim, -1) > 0
                if dim % 2 or T.denominator == 2:
                    assert value != 0
                if dim in table:
                    row = table[dim][min(k, 4)-1]
                    assert value == F(row[min(b, len(row))-1])
    for q in range(2, 9):
        for b in range(1, 7):
            n = q*b+1
            G = circle(n, b)
            L = layers(distances(G), q)
            if b >= 4:
                changed = alter(G, [(0, 2)])
                newdist = distances(changed)
                assert all(newdist[x][y] == (2 if (x, y) == (0, 2) else ((y-x) % n+b-1)//b)
                           for x in range(n) for y in range(n))
                assert max(map(max, newdist)) == q
                assert layers(newdist, q) != L
                assert all(1+q*len(row) == n-q*(y == 2) for y, row in enumerate(transpose(changed)))
            if b >= 3:
                J = alter(G, [(0, 1)])
                ds = distances(J)
                assert all(ds[i][j] == ((j-i) % n+b-1)//b if (i, j) != (0, 1)
                           else ds[i][j] > q for i in range(n) for j in range(n))
                new = layers(ds, q)
                expect = L.copy()
                del expect[0, 1]
                for s in range(2, (q-1)*b+2):
                    for xy in ((0, s), ((1-s) % n, 1)):
                        expect[xy] -= 1
                assert new == expect
            for dim in (2, 3, 4, 5, 8, 11):
                T, c = stencil(dim)
                mat = bd_matrix(n, L, dim)
                assert all(-sum(row) == half_curv(dim, q-1, b) for row in mat)
                if b >= 3:
                    before = -sum(map(sum, mat))
                    mat[1][0] = F(0)
                    delta = F(1)
                    for s in range(2, (q-1)*b+2):
                        j = K(s, b, q)
                        diff = coeff(c, j-1)-coeff(c, j)
                        mat[s][0] += diff
                        mat[1][(1-s) % n] += diff
                        delta -= 2*diff
                    assert mat == bd_matrix(n, new, dim)
                    assert -sum(map(sum, mat)) == before+delta
    print("5  normalized BD coefficients, sign cells, perturbation entries and actions verified")


def compose(base, children):
    groups = []
    first = 0
    for H in children:
        groups.append(tuple(range(first, first+len(H))))
        first += len(H)
    rows = []
    for i, H in enumerate(children):
        cross = {v for j in base[i] for v in groups[j]}
        rows.extend(frozenset(cross | {groups[i][v] for v in row}) for row in H)
    return tuple(rows), groups


def marked_runs(i, j, x, y, groups, child_dist, h, r):
    # Expand the ordered subsequence of visited blocks in (2.5).
    out = Counter()
    for count in range(h):
        for middle in combinations(range(1, h), count):
            indices = [i]+[(i+a) % len(groups) for a in middle]+[j]
            state = Counter({(0, h): 1})
            for label in indices:
                d = child_dist[label]
                local = Counter()
                starts = [x] if label == i else range(len(d))
                stack = [(u, 1, 0) for u in starts]
                while stack:
                    u, k, t = stack.pop()
                    if label != j or y == u:
                        local[k, t] += 1
                    for v in range(len(d)):
                        if 0 < d[u][v] <= r-h-t:
                            stack.append((v, k+1, t+d[u][v]))
                nxt = Counter()
                for (a, t), c in state.items():
                    for (b, l), e in local.items():
                        if t+l <= r:
                            nxt[a+b, t+l] += c*e
                state = nxt
            for (k, t), c in state.items():
                out[k-2] += c
    return out


def substitution_check(base, children, q, cyclic):
    G, groups = compose(base, children)
    d = distances(G)
    base_d = distances(base)
    assert girth(G, d) > q
    closure_tests(G, q)
    curves, times = clock_check(G, q)
    paths = walk_data(G, q)
    inner_d = [distances(H) for H in children]
    inner_paths = [walk_data(H, q) for H in children]
    base_paths = walk_data(base, q)
    expected = {}
    # Formula (3.3) as a convolution of stays along each base walk.
    for i, left in enumerate(groups):
        for j, right in enumerate(groups):
            traces = base_paths.get((i, j), [])
            for x, X in enumerate(left):
                for y, Y in enumerate(right):
                    units = Counter()
                    max_time = {}
                    for trace in traces:
                        s = len(trace)-1
                        seq = Counter({s: 1})
                        best = s
                        for label in trace:
                            stays = Counter(len(p)-1 for (a, b), ps in inner_paths[label].items()
                                            if (label != i or a == x) and (label != j or b == y)
                                            for p in ps)
                            if not stays:
                                seq.clear()
                                break
                            best += max(stays)
                            nxt = Counter()
                            for a, m in seq.items():
                                for b, n in stays.items():
                                    if a+b <= q:
                                        nxt[a+b] += m*n
                            seq = nxt
                        units.update(seq)
                        if i != j:
                            for r in range(s, q+1):
                                max_time[r] = max(max_time.get(r, 0), min(best, r))
                    assert units == Counter(len(p)-1 for p in paths.get((X, Y), ()))
                    assert set(units) == times.get((X, Y), set())
                    if i == j:
                        continue
                    h = base_d[i][j]
                    assert d[X][Y] == h
                    for r in range(1, q+1):
                        assert max((a for a in units if a <= r), default=None) == max_time.get(r)
                        if r < h:
                            continue
                        expected[X, Y, r] = {
                            z for a, C in enumerate(groups) if a not in (i, j)
                            and base_d[i][a]+base_d[a][j] <= r for z in C}
                        expected[X, Y, r].update(z for v, z in enumerate(left)
                                                if inner_d[i][x][v] <= r-h)
                        expected[X, Y, r].update(z for v, z in enumerate(right)
                                                if inner_d[j][v][y] <= r-h)
                        if cyclic:
                            assert h == (j-i) % len(base) and len(traces) == 1
                            assert curves[X, Y, r, False] == marked_runs(
                                i, j, x, y, groups, inner_d, h, r)
    for r in range(1, q+1):
        actual = diamonds(d, r)
        poly = Counter()
        for i, group in enumerate(groups):
            for (u, v), S in diamonds(inner_d[i], r).items():
                assert actual[group[u], group[v]] == {group[a] for a in S}
                if u != v:
                    poly[len(S)-2] += 1
            for j, dest in enumerate(groups):
                h = base_d[i][j]
                if i == j or h > r:
                    continue
                W = sum(len(B) for a, B in enumerate(groups) if a not in (i, j)
                        and base_d[i][a]+base_d[a][j] <= r)
                U = Counter(sum(t <= r-h for t in row)-1 for row in inner_d[i])
                V = Counter(sum(t <= r-h for t in col)-1 for col in zip(*inner_d[j]))
                for a, ca in U.items():
                    for b, cb in V.items():
                        poly[W+a+b] += ca*cb
                for X, Y in product(group, dest):
                    assert actual[X, Y] == expected[X, Y, r]
        assert poly == Counter(layers(d, r).values())
    for dim in (2, 3, 4, 8):
        _, c = stencil(dim)
        mat = bd_matrix(len(G), layers(d, q), dim)
        action = F(0)
        for i, C in enumerate(groups):
            block = bd_matrix(len(C), layers(inner_d[i], q), dim)
            assert block == [[mat[y][x] for x in C] for y in C]
            action -= sum(map(sum, block))
            for j, B in enumerate(groups):
                if i == j:
                    continue
                for x, y in product(C, B):
                    S = expected.get((x, y, q))
                    entry = coeff(c, len(S)-2) if S else 0
                    assert mat[y][x] == entry
                    action -= entry
        assert action == -sum(map(sum, mat))


def check_substitution():
    one = graph(1, [])
    arrow = graph(2, [(0, 1)])
    pair = graph(2, [])
    fork = graph(3, [(0, 1), (0, 2)])
    triangle, _ = compose(arrow, [arrow, one])
    assert links(triangle) == graph(3, [(0, 1), (1, 2)])
    base = graph(5, [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)])
    for q in range(2, 6):
        substitution_check(base, [arrow, fork, one, arrow, pair], q, False)
        substitution_check(circle(q+1), [arrow, pair, fork]+[one]*(q-2), q, True)
        substitution_check(circle(q+1), [circle(q+1), arrow]+[one]*(q-1), q, True)
        sub = graph(2, [(0, 1)])
        first, _ = compose(sub, [arrow, pair])
        X, _ = compose(sub, [first, fork])
        Y, _ = compose(graph(3, [(0, 1), (0, 2), (1, 2)]), [arrow, pair, fork])
        assert X == Y
    print("2, 3, 5  all-clock substitution, cyclic runs, fields and actions verified")


def prime(G):
    # Least module containing a pair, by iterative addition of distinguishers.
    mask = (1 << len(G))-1
    rows, cols = ([sum(1 << v for v in R) for R in H] for H in (G, transpose(G)))
    for x in range(len(G)):
        diff = [(rows[x] ^ rows[y]) | (cols[x] ^ cols[y]) for y in range(len(G))]
        for y in range(x+1, len(G)):
            seen = (1 << x) | (1 << y)
            todo = 1 << y
            # A pair with a smaller first point or the same first and a
            # smaller second point has already been proved to generate V.
            earlier = ((1 << y)-1) ^ (1 << x)
            while todo and seen != mask and not seen & earlier:
                bit = todo & -todo
                extra = diff[bit.bit_length()-1] & ~seen
                seen |= extra
                todo = (todo ^ bit) | extra
            if seen != mask and not seen & earlier:
                return False
    return True


def weak_parts(G):
    reverse = transpose(G)
    remaining = set(range(len(G)))
    parts = []
    while remaining:
        work = [min(remaining)]
        reached = set()
        while work:
            u = work.pop()
            if u in reached:
                continue
            reached.add(u)
            work.extend((G[u] | reverse[u])-reached)
        parts.append(tuple(sorted(reached)))
        remaining -= reached
    return parts


def test_A(G, q):
    link = links(G)
    if any(len(R) != 1 for H in (link, transpose(link)) for R in H):
        return False
    cycles = weak_parts(link)
    charges = Counter()
    for C in cycles:
        order = [C[0]]
        while len(order) < len(C):
            order.append(next(iter(link[order[-1]])))
        assert set(order) == set(C)
        pos = {x: i for i, x in enumerate(order)}
        inc = {x: max((pos[y]-pos[x]) % len(C) for y in G[x] if y in pos) for x in C}
        mx = Counter()
        for x in C:
            trace = []
            cost = 0
            visit = Counter()
            for _ in range(q):
                trace.append(x)
                visit.update(y for y in G[x] if y not in pos)
                cost += inc[x]
                x = order[(pos[x]+inc[x]) % len(C)]
            if cost >= len(C):
                return False
            seen = {trace[0]}
            for u in trace:
                local = G[u].intersection(pos)
                assert not seen.intersection(local)
                seen.update(local)
            mx |= visit
        charges.update(mx)
    return max(charges.values(), default=0) <= len(cycles)-1


def check_load(G, q, p, y, L):
    assert L.get(y, 0) == 0 and all(a >= 0 for a in L.values())
    total = sum(L.values())
    assert total == q*sum(p[x] for x in range(len(G)) if y in G[x])
    energy = sum(a*a/p[x] for x, a in L.items())
    assert energy <= 1-p[y]
    assert 2*(1-p[y]-total) == 1-p[y]-energy+sum(
        (L.get(z, 0)-p[z])**2/p[z] for z in range(len(G)) if z != y)
    return energy


def route_B(G, q, groups, p):
    # Propagate the marginals of the prescribed path law without listing
    # exponentially many paths. Each kernel is the conditional coupling.
    g = q+1
    kernels = {}
    incoming = transpose(G)
    for i, C in enumerate(groups):
        H = groups[i-1]
        for a, x in enumerate(C):
            weights = {z: F(1, len(H)) for z in H}
            if C[0] not in G[H[0]] and a < 2:
                weights[H[a]] = F(0)
                weights[H[1-a]] *= 2
            assert sum(weights.values()) == 1
            assert all(x in G[z] or not w for z, w in weights.items())
            kernels[x] = weights
        for z in H:
            assert sum(p[x]*kernels[x][z] for x in C) == p[z]
    cache = {}
    for i, C in enumerate(groups):
        d = (len(C)-1)//q
        for a, y in enumerate(C):
            L = Counter()
            for x in incoming[y].intersection(C):
                h = (a-C.index(x)) % len(C)
                assert 1 <= h <= d
                path = [y]+[C[(a-h-t*d) % len(C)] for t in range(q)]
                assert all(u in G[v] for u, v in zip(path, path[1:]))
                for z in path[1:]:
                    L[z] += p[x]
            key = (i, frozenset(incoming[y].intersection(groups[i-1])))
            if key not in cache:
                state = {x: p[x] for x in key[1]}
                ext = Counter()
                for t in range(q):
                    assert set(state) <= set(groups[(i-1-t) % g])
                    ext.update(state)
                    if t+1 < q:
                        move = Counter()
                        for x, mass in state.items():
                            for z, w in kernels[x].items():
                                move[z] += mass*w
                        assert sum(move.values()) == sum(state.values())
                        state = move
                cache[key] = ext
            L.update(cache[key])
            assert all(a <= p[z] for z, a in L.items())
            check_load(G, q, p, y, L)


def check_additional():
    for q in range(2, 10):
        n = 4*q-1
        G = alter(circle(n), add=[(0, 2)])
        assert girth(G, distances(G)) == n-1 and links(G) == circle(n)
        p = [F(1, n)]*n
        for y, pred in enumerate(transpose(G)):
            L = Counter()
            for x in pred:
                for j in range(q):
                    L[(x-j) % n] += p[x]
            E = check_load(G, q, p, y, L)
            assert E == F(4*q-2 if y == 2 else q, n)
            if y == 2:
                assert L[0] > p[0] and transpose(G)[1] == {0}
            for u in ([1]*n, [1+(j+1)**2 for j in range(n)]):
                price = F(0)
                dp = u[:]
                for _ in range(1, q):
                    dp = [u[x]+min(dp[t] for t in predx) for x, predx in enumerate(transpose(G))]
                price = sum(p[x]*dp[x] for x in pred)
                assert price**2 <= (1-p[y])*sum(p[z]*u[z]**2 for z in range(n) if z != y)
        base = alter(circle(q+2), add=[(0, 2)])
        full, groups = compose(base, [circle(q+1)]*(q+2))
        part = graph(len(full), ((x, y) for x, row in enumerate(full) for y in row
                                 if x % (q+1) == 0 or x//(q+1) == y//(q+1)))
        assert weak_parts(links(part)) == groups
        assert test_A(part, q) and not test_A(full, q)
        assert 1+q*len(transpose(base)[2]) > len(base)
    print("6  external charges, individual overload, route prices and energies verified")


@lru_cache(None)
def uniform_phase(H, q, kind):
    # Verify the one-phase obstruction behind (7.3) independently by
    # subset enumeration on small phases and by the slack bounds at all sizes.
    n = len(H)
    assert n > 2*q
    if kind == "A":
        assert n % q == 2 % q
        for r in range(n+1):
            for u, v in product(range(2), repeat=2):
                if not u <= r <= n-1+u:
                    continue
                loss = r+q*(v-u)
                assert loss < 2*n
                if loss < n:
                    continue
                if r == n:
                    assert max(1+q*len(R) for R in transpose(H)[1:]) > r-1
                else:
                    a = n-r
                    assert u == 0 and v == 1 and 1 <= a <= q
                    slack = n*(r-1)+q-((n-1)*r+q*u)
                    assert slack == q-a
                    need = r*((r-2) % q)+(a-1)*((r-1) % q)
                    assert need > slack
    if n <= 14:
        pred = [sum(1 << j for j in R) for R in transpose(H)]
        for mask in range(1 << n):
            r = mask.bit_count()
            loads = [(mask >> i & 1)+q*(mask & R).bit_count() for i, R in enumerate(pred)]
            if kind == "big":
                assert max(loads) >= r and (max(loads) != r or r in (0, n))
            else:
                loads[0] -= q
                assert max(loads) >= r


def check_comparisons(G, q, b, groups, d):
    g = q+1
    chosen = []
    for C in groups:
        step = (len(C)-1)//q
        offsets = [step*t for t in range(g)]
        shift = next(a for a in range(len(C)) if all((a+j) % len(C) for j in offsets))
        chosen.append([C[(a+shift) % len(C)] for a in offsets])
    selected = frozenset(z for P in chosen for z in P)
    for i, P in enumerate(chosen):
        for j, x in enumerate(P):
            assert G[x] & selected == set(chosen[(i+1) % g]) | {P[(j+1) % g]}
    for graph_rows in (G, transpose(G)):
        for P in chosen:
            for x, y in combinations(P, 2):
                U, V = graph_rows[x] & selected, graph_rows[y] & selected
                assert U & V and U-V and V-U and selected-(U | V)
    assert F(g*g, q*q) > F(q, q-1) > F(g, q)
    x, w, y, z = groups[-1][1], groups[0][0], groups[0][b+2], groups[1][1]
    assert w in G[x] and y in G[x] and z in G[w] & G[y]
    def defect(i, j):
        return d[i][w]+d[w][j]-d[i][j]
    assert (defect(x, z), defect(x, y), defect(y, z)) == (0, 2, q-1)
    assert min(2, q-1) >= 1 and (g <= 4 or min(2, q-1) > 1)
    # The Isbell inclusion uses only the triangle inequality for one edge.
    assert all(d[x][t] <= 1+d[y][t] for x in selected for y in G[x] for t in selected)


def check_separations():
    count = 0
    for q in range(2, 8):
        g = q+1
        for b in (3, 4, 5):
            normal = circle(q*b+1, b)
            large = circle(q*(b+1)+1, b+1)
            for kind in ("A", "B", "tight"):
                special = {"A": alter(circle(q*b+2, b), add=[(0, b+1)]),
                           "B": alter(normal, [(0, 1)]), "tight": normal}[kind]
                blocks = [large, special]+[normal]*(q-1)
                G, groups = compose(circle(g), blocks)
                if kind != "tight":
                    G = alter(G, [(groups[i][0], groups[i+1][0]) for i in range(q)])
                inc = transpose(G)
                d = distances(G)
                assert girth(G, d) == g and max(map(max, d)) < INF
                assert weak_parts(links(G)) == groups
                assert test_A(G, q) == (kind != "B")
                # Equal phase law, with one excluded point only in the A family.
                omit = groups[1][0] if kind == "A" else -1
                p = [F(int(x != omit), g*(len(C)-(omit in C))) for C in groups for x in C]
                assert sum(p) == 1
                loads = [p[y]+q*sum(p[x] for x in inc[y]) for y in range(len(G))]
                assert max(loads) <= 1
                if kind != "A":
                    route_B(G, q, groups, p)
                if kind == "tight":
                    assert min(loads) == 1
                    assert all(p[x]+q*sum(p[y] for y in G[x]) == 1 for x in range(len(G)))
                    assert all(gcd((len(C)-1)//q, len(C)) == 1 for C in groups)
                    continue
                count += 1
                assert min(loads) < 1
                if kind == "A":
                    assert loads[omit] < 1 and loads[groups[1][1]] < 1
                    # Coefficients of P_i, P_{i-1} in the obstructing columns.
                    for i, C in enumerate(groups):
                        y = C[b+1 if i == 1 else 1]
                        factor = F(1+q*len(inc[y].intersection(C)), len(C))
                        assert factor >= 1 and (factor > 1) == (i == 1)
                        assert set(groups[i-1]) <= inc[y]
                assert len(set(map(len, G))) > 1 and len(set(map(len, inc))) > 1
                assert any(len(u) != len(v) for u, v in zip(G, inc))
                assert prime(G) and all(prime(H) for H in set(blocks))
                check_comparisons(G, q, b, groups, d)
                for i, H in enumerate(blocks):
                    uniform_phase(H, q, "big" if i == 0 else kind if i == 1 else "regular")
                    if i == 0:
                        assert all(set(groups[-1]) <= inc[y] for y in groups[0])
                    else:
                        assert sum(len(set(groups[i-1])-inc[y]) for y in groups[i]) == 1
                assert len(groups[0]) > min(map(len, groups)) and (-q)**g != 1
    print("7 ", count, "prime separations plus 18 positive equality towers verified")


def anti_families(g, q):
    # Enumerate walks and all sets of their marks. A slice contains no marked pair.
    marks = {0}

    def visit(i, mask, left):
        marks.add(mask)
        if left:
            for j in g[i]:
                assert not mask & (1 << j)
                visit(j, mask | (1 << j), left-1)

    for i in range(len(g)):
        visit(i, 1 << i, q)
    for mask in tuple(marks):
        sub = mask
        while sub:
            marks.add(sub)
            sub = (sub-1) & mask
    pairs = {x for x in marks if x.bit_count() == 2}
    slices = {x for x in range(1 << len(g)) if all(x & p != p for p in pairs)}
    return marks, slices


def anti_union(families):
    sets = {0}
    for family in families:
        sets = {x | y for x in sets for y in family}
    return max(x.bit_count() for x in sets)


def anti_profile(family, n):
    # A non-maximal member has a one-point extension by heredity.
    top = [x for x in family if all(x & (1 << i) or x | (1 << i) not in family
                                    for i in range(n))]
    levels, sets = [0], {0}
    while levels[-1] < n:
        sets = {x | y for x in sets for y in top}
        levels.append(max(x.bit_count() for x in sets))
    return levels + [n] * (n+1-len(levels))


def anti_partition(family, n, k):
    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0
        bit = mask & -mask
        return min(min(k, x.bit_count()) + best(mask ^ x)
                   for x in family if x & bit and x & mask == x)
    return best((1 << n)-1)


def anti_deletion(chains, n):
    # Each poset admits a linear extension ordering the comparable pairs.
    pairs = [x for x in chains if x.bit_count() == 2]
    for size in range(n, 0, -1):
        for order in permutations([1 << i for i in range(n)], size):
            if any((x | y) in pairs and (y | z) in pairs and (x | z) not in pairs
                   for i, y in enumerate(order) for x in order[:i] for z in order[i+1:]):
                continue
            masks = {0}
            for v in order:
                masks |= {m | v for m in masks if all((v | x) in pairs
                                                       for x in order if x & m)}
            if masks <= chains:
                return n-size
    raise AssertionError("singleton restriction missing")


def anti_test(g, q, poset=False):
    n = len(g)
    chains, slices = anti_families(g, q)
    c, a = anti_profile(chains, n), anti_profile(slices, n)
    tau = anti_deletion(chains, n) if n <= 6 else n
    if poset:
        assert tau == 0
    for primal, dual, family in [(c, a, slices), (a, c, chains)]:
        for k in range(1, n+1):
            cost = n-max(d-k*j for j, d in enumerate(dual))
            assert 0 <= cost-primal[k] <= tau
            if n <= 9:
                assert anti_partition(family, n, k) == cost
    return c, a


def anti_substitution(base, fs, q):
    g = compose(base, fs)[0]
    c, a = anti_test(g, q)
    m = len(base)
    spatial = anti_families(base, q)[1]
    inside = [[anti_families(h, t)[0] for t in range(q+1)] for h in fs]
    widths = [anti_profile(anti_families(h, q)[1], len(h)) for h in fs]

    @lru_cache(None)
    def contribution(i, budgets):
        return anti_union(inside[i][t] for t in budgets if t >= 0)

    @lru_cache(None)
    def templates(t):
        # Generate all block traces including visits at unmarked blocks.
        options = {(-1,)*m}

        def extend(i, left, u):
            for used in range(left+1):
                v = u[:i]+(used,)+u[i+1:]
                options.add(v)
                if used < left:
                    for j in base[i]:
                        assert v[j] < 0
                        extend(j, left-used-1, v)
        for i in range(m):
            extend(i, t, (-1,)*m)
        # Saturate local budgets at the largest possible simple path length.
        capped = {tuple(min(x, len(fs[i])-1) for i, x in enumerate(u)) for u in options}
        return {u for u in capped if not any(u != v and all(x <= y for x, y in zip(u, v))
                                              for v in capped)}

    for k in range(1, 4):
        value = max(sum(w[min(len(w)-1, sum((z >> i) & 1 for z in sl))]
                        for i, w in enumerate(widths)) for sl in product(spatial, repeat=k))
        assert a[k] == value
    for ts in [(q,), (q, q), (q, q, q), (0, q-1, q)]:
        value = max(sum(contribution(i, b) for i, b in enumerate(zip(*choices)))
                    for choices in product(*(templates(t) for t in ts)))
        assert value == (c[len(ts)] if min(ts) == q else
                         anti_union(anti_families(g, t)[0] for t in ts))


def check_anti():
    # All forward DAGs on four labels, both with and without a binding cutoff.
    arcs = [(i, j) for j in range(4) for i in range(j)]
    for mask in range(1 << len(arcs)):
        g = graph(4, (e for j, e in enumerate(arcs) if mask & (1 << j)))
        for q in range(2, 5):
            anti_test(g, q, q >= len(g)-1)
    one, two = graph(1, []), graph(2, [(0, 1)])
    base = graph(5, [(0, 1), (0, 2), (1, 3), (2, 3)])
    for q in range(2, 6):
        anti_substitution(base, [two, one, one, two, one], q)
        anti_substitution(circle(q+1), [two, two] + [one]*(q-1), q)
    for q in range(2, 10):
        length = q+1
        for n in range(length, 14):
            g = circle(n)
            c, a = anti_test(g, q)
            b = n//length
            assert all((c[k], a[k]) == (min(n, k*length), min(n, k*b)) for k in range(n+1))
            assert c.index(n) == (n+length-1)//length and a.index(n) == (n+b-1)//b
            if n > 3*q and n % length:
                assert c.index(n) > a[1] and a.index(n) > c[1]
                marks, slices = anti_families(g, q)
                edges = [x for x in slices if x.bit_count() == 2]
                assert all(x in marks or any(x & e == e for e in edges) for x in range(1 << n))
        for b in range(1, 1+12//q):
            n = q*b+1
            g = circle(n, b)
            c, a = anti_test(g, q)
            for k in range(1, n+1):
                assert a[k] == k and c[k] == min(n, k*length)
                assert n-max(z-k*j for j, z in enumerate(c)) == (
                    n//length*min(k, length)+min(k, n % length))
                assert n-max(z-k*j for j, z in enumerate(a)) == n
            assert c[1] == length and a[1] == 1
        sizes = [3, 2]+[1]*(q-1)
        g = compose(circle(length), [graph(b, []) for b in sizes])[0]
        c, a = anti_test(g, q)
        for k in range(len(g)+1):
            assert c[k] == sum(min(k, b) for b in sizes) and a[k] == sum(sizes[:k])
            assert a[k] == len(g)-max(z-k*j for j, z in enumerate(c))
            assert c[k] == len(g)-max(z-k*j for j, z in enumerate(a))
    print("4  chains, slices, partition duality, substitutions and cyclic gaps verified")


def check_blind():
    """Section 8. Check full graphs, cutoffs, rooted joins and lifted equalizers."""

    def one(q, m, h):
        n = 2*q + 4
        sizes = tuple(m if i in (0, h) else 1 for i in range(n))
        phase = [i for i, s in enumerate(sizes) for _ in range(s)]
        order = len(phase)
        vertices = range(order)
        out = tuple(frozenset(y for y in vertices if (phase[y]-i) % n == 1)
                    for i in phase)
        inc = tuple(frozenset(y for y in vertices if x in out[y]) for x in vertices)
        for hood in (out, inc):
            assert len(set(hood)) == n
            assert sorted(Counter(hood).values()) == sorted(sizes)
        dist = []
        for x in vertices:
            work = deque([x])
            d = {x: 0}
            while work:
                y = work.popleft()
                for z in out[y]:
                    if z not in d:
                        d[z] = d[y] + 1
                        work.append(z)
            assert len(d) == order and min(d[z]+1 for z in inc[x]) == n
            dist.append(d)

        # Generate all paths to the cutoff. Collect distinct marked tuples by
        # extending tuples from earlier vertices in each closed diamond.
        paths = {}
        for x in vertices:
            current = [(x,)]
            for t in range(1, q+1):
                current = [p + (y,) for p in current for y in out[p[-1]]]
                for p in current:
                    assert dist[x][p[-1]] == t and len(set(p)) == t+1
                    paths.setdefault((x, p[-1]), []).append(p)
        assert len(paths) == sum(0 < dist[x][y] <= q for x in vertices for y in vertices)
        table = Counter()
        global_chains = Counter({1: order})
        ratios = Counter()
        for (x, y), routes in paths.items():
            t = dist[x][y]
            closed = {z for z in vertices if dist[x][z]+dist[z][y] <= q}
            assert closed == set().union(*routes)
            levels = [sorted(z for z in closed if dist[x][z] == j) for j in range(t+1)]
            assert len(routes) == prod(map(len, levels))
            assert all((v in out[u]) == (dist[x][v] == dist[x][u]+1)
                       for u in closed for v in closed)
            chain = [1]
            forced = [1]
            for j, level in enumerate(levels):
                for poly_counts in (chain, forced):
                    if poly_counts is forced and j in (0, t):
                        continue
                    poly_counts.append(0)
                    for k in range(len(poly_counts)-1, 0, -1):
                        poly_counts[k] += len(level)*poly_counts[k-1]
            assert chain[1] == len(closed)
            ratios[t, tuple(F(c, chain[1]**k) for k, c in enumerate(chain))] += 1
            for k, c in enumerate(forced):
                global_chains[k+2] += c
            table[t, len(closed)-2, tuple(chain)] += 1
        want = Counter()
        want_chains = Counter({1: order})
        layers = Counter()
        for t in range(1, q+1):
            a, b = n-2*(t+1)+4*m, 2*(t-1)
            for weight, extra in ((a, 0), (b, m-1)):
                if weight:
                    poly = (1,) + tuple(comb(t+1, k)+extra*comb(t, k-1)
                                        for k in range(1, t+2))
                    want[t, t-1+extra, poly] += weight
                    for k in range(t):
                        want_chains[k+2] += weight*(comb(t-1, k) +
                            (extra*comb(t-2, k-1) if extra and k else 0))
                    layers[t-1+extra] += weight
            actual = Counter(len({z for z in vertices if dist[x][z]+dist[z][y] <= t})-2
                             for (x, y) in paths if dist[x][y] <= t)
            assert actual == layers
        assert table == want and global_chains == want_chains

        past = [Counter(dist[y][x] for y in vertices) for x in vertices]
        future = [Counter(dist[x].values()) for x in vertices]
        hist = {}
        for a in range(q+1):
            for b in range(min(q, q+1-a)+1):
                if a+b <= q:
                    hist[a, b] = Counter(
                        (tuple(past[x][j] for j in range(1, a+1)),
                         tuple(future[x][j] for j in range(1, b+1))) for x in vertices)
                else:
                    hits = sum(past[x][a] == future[x][b] == m for x in vertices)
                    assert hits == int(h == q+1)

        # Solve two affine recurrences from the fixed points, then test
        # every vertex inequality on the original adjacency lists.
        c = [F(1, s) for s in sizes]
        def equalizer(sign, neighborhood):
            base, slope = F(0), F(1)
            for j in range(n):
                idx = sign*j % n
                base, slope = (1-c[idx]*base)/q, -c[idx]*slope/q
            u = [base/(1-slope)]
            for j in range(n-1):
                u.append((1-c[sign*j % n]*u[-1])/q)
            mass = [u[sign*i % n]*c[i] for i in phase]
            assert min(mass) > 0
            assert all(mass[x]+q*sum(mass[y] for y in neighborhood[x]) == 1
                       for x in vertices)
            return sum(mass)

        w = equalizer(1, out)
        assert w == equalizer(-1, inc)
        e = 1-F(1, m)
        terms = []
        for t in range(n):
            run = sum(prod((c+c)[i:i+t]) for i in range(n))
            assert run == n-2*t*e+e*e*(max(0, t-h)+max(0, t-n+h))
            terms.append(run*F(-1, q)**t)
        assert w == sum(terms)/(q*(1-F(1, q**n*m*m)))
        actions = []
        for dim in range(2, 14):
            T, c = stencil(dim)
            action = order*T-sum(value*coeff(c, j) for j, value in layers.items())
            direct = order*T-sum(coeff(c, sum(dist[x][z]+dist[z][y] <= q for z in vertices)-2)
                                 for x, y in paths)
            assert action == direct
            actions.append(action)
        return w, table, global_chains, ratios, layers, hist, actions

    for q in range(2, 11):
        for m in (2, 3, 5):
            u, *left = one(q, m, q+1)
            v, *right = one(q, m, q+2)
            assert left == right
            assert u-v == (1-F(1, m))**2*F(-1, q)**(q+2)/(q*(1-F(1, q**(2*q+4)*m*m)))
            assert (1/u > 1/v) == bool(q % 2) and u != v
    print("Blindness: 27 pairs, full diamond and cone histograms, exact game gaps")


def main():
    start = perf_counter_ns()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    source = Path(__file__).resolve()
    assert not any(isinstance(n, ast.Constant) and type(n.value) is float
                   for n in ast.walk(ast.parse(source.read_text(encoding="utf-8"))))
    check_orders()
    check_intervals()
    check_substitution()
    check_anti()
    check_bd()
    check_additional()
    check_separations()
    check_blind()
    assert not list(source.parent.rglob("__pycache__"))
    status = Path("/proc/self/status")
    if status.is_file():
        print(next(row for row in status.read_text().splitlines() if row.startswith("VmHWM:")))
    t = perf_counter_ns()-start
    print(f"PASS  elapsed {t//10**9}.{t%10**9:09d} s, -B={sys.dont_write_bytecode}, no __pycache__")


if __name__ == "__main__":
    main()
