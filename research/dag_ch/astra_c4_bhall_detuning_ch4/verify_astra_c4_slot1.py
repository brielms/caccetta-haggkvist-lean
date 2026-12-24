#!/usr/bin/env python3
"""Exact deterministic checks for report.md. Execute with python3 -B -W error."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt, lcm
from random import Random


def graph(n, edges):
    out = [set() for _ in range(n)]
    for v, w in edges:
        assert 0 <= v < n and 0 <= w < n and v != w and v not in out[w]
        out[v].add(w)
    return out


def arcs(g):
    return [(v, w) for v, row in enumerate(g) for w in sorted(row)]


def rev(g):
    return graph(len(g), ((w, v) for v, w in arcs(g)))


def nbr(g, s):
    return set().union(*(g[v] for v in s))


def qfree(g, q):
    for v in range(len(g)):
        s = {v}
        for _ in range(q):
            s = nbr(g, s)
            if v in s:
                return False
    return True


def circ(n, d):
    return graph(n, ((i, (i + j) % n) for i in range(n) for j in range(1, d + 1)))


def expand(base, inside):
    groups, edges, n = [], [], 0
    for block in inside:
        groups.append(range(n, n + len(block)))
        edges.extend((n + i, n + j) for i, j in arcs(block))
        n += len(block)
    assert len(groups) == len(base)
    for i, j in arcs(base):
        edges.extend(product(groups[i], groups[j]))
    return graph(n, edges)


def transitive(n):
    return graph(n, combinations(range(n), 2))


def tournament(n, rng, threshold):
    return graph(n, ((a, b) if rng.randrange(32) >= threshold else (b, a)
                     for a, b in combinations(range(n), 2)))


def girth_five(n, rng):
    g = circ(n, 1)
    for _ in range(8 * n):
        c = rng.sample(range(n), 5 + rng.randrange(4))
        edges = list(zip(c, c[1:] + c[:1]))
        if any(v in g[u] or u in g[v] for u, v in edges):
            continue
        for u, v in edges:
            g[u].add(v)
        if not qfree(g, 4):
            for u, v in edges:
                g[u].remove(v)
    return g


def layered(k, h, fan):
    r = k + 2 if fan else k
    edges = []
    for a in range(h):
        for i, j in combinations(range(r), 2):
            if not fan or (i == 0) != (j == r - 1):
                edges.append((a * r + i, a * r + j))
        for step in range(1, (k if fan else k - 1) + 1):
            for i, j in product(range(r), repeat=2):
                omit = (i == 0 and j == r - 1) if fan else (i + j == r - 1 and step <= j - i)
                if not omit:
                    edges.append((a * r + i, (a + step) % h * r + j))
    return graph(r * h, edges)


# Dinic flow routine adapted from Cycle 3 Slot 1. Capacities are integers.
def dinic_maxflow(n_nodes, adj, s, t):
    flow = 0
    INF = 1 + sum(edge[1] for edge in adj[s])
    while True:
        level = [-1] * n_nodes
        level[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] < 0:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[t] < 0:
            break
        it = [0] * n_nodes

        def dfs(u, pushed):
            if u == t:
                return pushed
            while it[u] < len(adj[u]):
                edge = adj[u][it[u]]
                v, cap, rev = edge
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, pushed if pushed < cap else cap)
                    if tr > 0:
                        edge[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return 0

        while True:
            pushed = dfs(s, INF)
            if pushed == 0:
                break
            flow += pushed
    return flow


def add_edge(adj, u, v, cap):
    adj[u].append([v, cap, len(adj[v])])
    adj[v].append([u, 0, len(adj[u]) - 1])


def half_test(g):
    """Uniform (m) demands with a separate half of each non-arc per side."""
    h = rev(g)
    m = [min(len(a), len(b)) for a, b in zip(g, h)]
    scale = lcm(2, *(len(r) for rows in (g, h) for r in rows if r))
    target = 2 * sum(m) * scale
    adj, sinks = [[], []], {}
    for side, rows in enumerate((g, h)):
        for u, v in arcs(rows):
            if not m[u]:
                continue
            unit = m[u] * scale // len(rows[u])
            node = len(adj)
            adj.append([])
            add_edge(adj, 0, node, unit)
            for w in sorted(rows[v] | {v}):
                a, b = (w, u) if side else (u, w)
                shared = b in g[a]
                key = (a, b, 2 if shared else side)
                if key not in sinks:
                    sinks[key] = len(adj)
                    adj.append([])
                    add_edge(adj, sinks[key], 1, scale if shared else scale // 2)
                add_edge(adj, node, sinks[key], unit)
    actual = dinic_maxflow(len(adj), adj, 0, 1)
    assert actual == target, (arcs(g), target, actual, scale)
    return 2 * sum(m)


def stress():
    rng = Random(541824)
    count, demand = Counter(), Counter()
    seen = set()

    def check(label, g, euler=False):
        key = (len(g), tuple(arcs(g)))
        if key in seen:
            return False
        seen.add(key)
        if euler:
            assert list(map(len, g)) == list(map(len, rev(g)))
            assert len(set(map(len, g))) > 1 and qfree(g, 4) and not qfree(g, 5)
        count[label] += 1
        demand[label] += half_test(g)
        return True

    for n in range(5, 26):
        for t in (1, 3, 8, 16):
            done = 0
            while done < 4:
                done += check('tournaments', tournament(n, rng, t))
    for _ in range(32):
        k = 3 + rng.randrange(4)
        sizes = [1 + rng.randrange(8) for _ in range(k)]
        blocks = [tournament(s, rng, rng.randrange(17)) for s in sizes]
        check('dense blowups', expand(tournament(k, rng, 12), blocks))
    for _ in range(32):
        sizes = [1, 6 + rng.randrange(10), 2 + rng.randrange(5),
                 3 + rng.randrange(13), 1 + rng.randrange(7)]
        base = graph(5, [(0, 1), (0, 4), (1, 2), (1, 4), (2, 0),
                         (2, 3), (2, 4), (3, 0), (3, 1), (4, 3)])
        blocks = [transitive(s) if rng.randrange(2) else circ(s, (s - 1) // 2) for s in sizes]
        check('asymmetric', expand(base, blocks))
    for n in (14, 17, 20, 23, 26, 29, 32, 35):
        done = 0
        while done < 8:
            g = girth_five(n, rng)
            if not qfree(g, 5) and len(set(map(len, g))) > 1:
                done += check('irregular girth 5', g, True)
    for k in (2, 3, 4):
        check('D21 girth 5', layered(k, 4 * k + 1, True), True)
    for k in (4, 5):
        g = layered(k, 3 * k, False)
        assert list(map(len, g)) == list(map(len, rev(g)))
        check('Lift TT', g)
    for name in count:
        print('half uniform', name, count[name], 'demand', demand[name])
    print('half uniform total', sum(count.values()), 'demand', sum(demand.values()), 'violations 0')


def tournament_obstructions():
    def join(s, t):
        return expand(transitive(2), [circ(s, s // 2), circ(t, t // 2)])

    tests = [((3, 3, 5, 1, 5), (4, -2, 0, -6, 0), (14, 0, 12, 28)),
             ((5, 7, 9, 3, 7), (12, 0, -2, -14, 0), (0, 62, 60, 124))]
    for sizes, scores, expected in tests:
        a, b, c, d, e = sizes
        g = expand(circ(3, 1), [join(a, b), join(c, d), circ(e, e // 2)])
        n = len(g)
        assert len(arcs(g)) * 2 == n * (n - 1)
        x = [2 * len(row) - n + 1 for row in g]
        assert x == [s for size, s in zip(sizes, scores) for _ in range(size)]
        dom = {(i, j) for i, j in arcs(g) if g[j] <= g[i]}
        cross = sum(x[i] >= 0 > x[j] for i, j in dom)
        same = len(dom) - cross
        p = graph(n, dom)
        h = sum(max(0, z) for z in x)
        ell = sum(abs(len(r) - len(s)) for r, s in zip(p, rev(p)))
        assert (cross, same, h, ell) == expected
        assert ell > 2 * h >= len(dom) and max(cross, same) > h
        r = sum(x[i] < 0 <= x[j] for i, j in arcs(g))
        f = sum(x[i] >= 0 > x[j] and (i, j) not in dom for i, j in arcs(g))
        assert r - f == cross - h
        if cross:
            assert r > f
        half_test(g)
        print('S1-C2', n, 'cross, same, h, L1(P)', expected, 'R, N', r, f)


def nonabelian():
    group = list(permutations(range(4)))
    n = len(group)
    mul = [[group.index(tuple(a[b[i]] for i in range(4))) for b in group] for a in group]
    inv = [row.index(0) for row in mul]
    pairs = [(i, u) for i, u in enumerate(inv) if i < u]
    assert len(pairs) == 7
    masks, subsets, noncommuting = 0, 0, 0
    for signs in product(range(3), repeat=len(pairs)):
        d = [pair[t - 1] for t, pair in zip(signs, pairs) if t]
        if not d:
            continue
        assert all(inv[a] not in d for a in d)
        masks += 1
        noncommuting += any(mul[i][j] != mul[j][i] for i in d for j in d)
        for k in range(1, len(d) + 1):
            for s in combinations(d, k):
                ds = {mul[i][j] for i in d for j in s} - set(d)
                sd = {mul[j][i] for i in d for j in s} - set(d)
                assert min(len(ds), len(sd)) >= k
                subsets += 1
    assert masks == 3**7 - 1 and subsets == 5**7 - 3**7
    print('S4 nonempty D', masks, 'noncommuting', noncommuting, 'D,S pairs', subsets,
          'ordered product inequalities', 2 * subsets)


def support_counterexamples():
    # Monomials are sorted tuples of edge indices, with integral coefficients.
    def add_term(row, mon, c):
        row[mon] = row.get(mon, 0) + c
        if not row[mon]:
            del row[mon]

    def step(a, vec):
        out = [{} for _ in vec]
        for k, (i, j) in enumerate(a):
            for term, coefficient in vec[j].items():
                add_term(out[i], tuple(sorted(term + (k,))), coefficient)
        return out

    for length in range(2, 17):
        r = length
        a = ([(i, (i + 1) % r) for i in range(r)] + [(i, r) for i in range(r)]
             + [(r + i, r + i + 1) for i in range(r)])
        v = [{} for _ in range(2 * r + 1)]
        v[r][tuple(range(2 * r, 3 * r))] = 1
        v[2 * r][tuple(range(r))] = -1
        for _ in range(length):
            v = step(a, v)
        assert {i for i, row in enumerate(v) if row} == set(range(r + 1))
        assert all(len(row) == 1 and abs(next(iter(row.values()))) == 1
                   for row in v if row)
        pred = {i for i, j in a if v[j]}
        assert pred == set(range(r)) and len(pred) > 2 - 1
        assert not any(step(a, v))
        if r >= 3:
            g = graph(2 * r + 1, a)
            assert qfree(g, r - 1) and not qfree(g, r)
    print('C3-SS symbolic counterexamples 15, L = 2..16')


def rank(rows, p):
    """Sparse Gaussian elimination over the prime field."""
    pivots = {}
    for row in rows:
        u = {j: x % p for j, x in row.items() if x % p}
        while u:
            i = min(u)
            if i not in pivots:
                inv = pow(u[i], -1, p)
                pivots[i] = {j: a * inv % p for j, a in u.items()}
                break
            mult = u[i]
            for j, a in pivots[i].items():
                x = (u.get(j, 0) - mult * a) % p
                if x:
                    u[j] = x
                else:
                    u.pop(j, None)
    return len(pivots)


def algebra(g, p, rng):
    """Three separate maps on arc coordinates, and the full detuned operator."""
    a = arcs(g)
    m = len(a)
    x, y = ({edge: 1 + rng.randrange(p - 1) for edge in a} for _ in range(2))
    h, t = rev(g), 2 + rng.randrange(p - 2)
    maps = [{} for _ in range(4)]

    def inc(k, row, j, v):
        b = maps[k].setdefault(row, {})
        b[j] = b.get(j, 0) + v

    for k, (i, j) in enumerate(a):
        inc(3, (i, j), k, 1)
        inc(3, (i, j), k + m, 1)
        for v in h[i]:
            inc(0, (v, j), k, x[v, i])
            inc(1, (v, j), k, x[v, i])
            if j not in g[v]:
                inc(2, (0, v, j), k, x[v, i])
            inc(3, (v, j), k + m, x[v, i])
        for w in g[j]:
            inc(0, (i, w), k, -t * x[j, w])
            inc(1, (i, w), k, -y[j, w])
            if w not in g[i]:
                inc(2, (1, i, w), k, x[j, w])
            inc(3, (i, w), k, t * x[j, w])
    actual = [rank(b.values(), p) for b in maps]
    return tuple(want - found for want, found in zip((m, m, m, 2 * m), actual))


def chain(k):
    # Use constant 2-flow from each layer into the next, split at the singleton.
    sizes = [1] + [2] * k
    starts = [0] + [2 * j + 1 for j in range(k)]
    groups = [range(u, u + s) for u, s in zip(starts, sizes)]
    edges = []
    for u, v in zip(groups, groups[1:] + groups[:1]):
        edges.extend(zip(u, v) if len(u) == len(v) else product(u, v))
    return graph(sum(sizes), edges)


def check_algebra():
    rng = Random(223371)
    gs = [chain(k) for k in range(2, 15)]
    gs += [circ(2 * d + 1, d) for d in range(1, 10)]
    gs += [layered(2, 5, True), layered(2, 9, True), layered(3, 9, False)]
    gs += [girth_five(n, rng) for n in range(13, 30)]
    # All labeled nonempty Eulerian orientations on five vertices.
    for mask in product(range(3), repeat=10):
        a = [edge if bit == 1 else edge[::-1]
             for bit, edge in zip(mask, combinations(range(5), 2)) if bit]
        if a and Counter(i for i, _ in a) == Counter(j for _, j in a):
            gs.append(graph(5, a))
    for g in gs:
        assert list(map(len, g)) == list(map(len, rev(g)))
    for p in (1009, 1000003):
        assert all(p % a for a in range(2, 1 + isqrt(p)))
        losses = Counter()
        for index, g in enumerate(gs):
            nullities = algebra(g, p, rng)
            if any(nullities):
                losses[nullities] += 1
                # Keep every first trial in the tally. A bad evaluation does
                # not imply generic dependence. Certify the same graph again.
                assert not any(algebra(g, p, Random(812314 + index)))
        trials = len(gs) + sum(losses.values())
        print('mod', p, 'instances', len(gs), 'arcs', sum(len(arcs(g)) for g in gs),
              'first-trial nullities (exceptions)', dict(losses),
              'maps evaluated', 4 * trials, 'certified', 4 * len(gs))


def local_counts():
    # Fix one shortest directed cycle in positions 0,...,c-1. Enumerate every
    # remaining edge state for orders through seven, with no quotient by symmetry.
    count, maxima = Counter(), Counter()
    for n in range(5, 8):
        for c in range(5, n + 1):
            fixed = arcs(circ(c, 1))
            free = [(i, j) for i, j in combinations(range(n), 2) if j >= c]
            for mask in product(range(3), repeat=len(free)):
                g = graph(n, fixed + [e if bit == 1 else e[::-1]
                                      for bit, e in zip(mask, free) if bit])
                if not all(g) or not qfree(g, c - 1):
                    continue
                high = sum(len(row) >= 2 for row in g)
                assert high <= 2 * (n - 5)
                count[n] += 1
                maxima[n] = max(high, maxima[n])
    print('anchored shortest cycles', dict(count), 'maximum high counts', dict(maxima))

    # A radius-three ball excluding a predecessor fits on seven labels.
    # The root and all vertices through depth 2 have exactly two successors
    # after pruning. Depth 3 needs at least one successor in the ball if the
    # ball occupies all seven labels. Enumerate by anonymous new vertices.
    tested = Counter()

    def root_check(rows, dist):
        known = len(dist)
        i = len(rows)
        if i == known or dist[i] == 3:
            tested[known] += 1
            assert known == 7
            assert i >= 5
            return
        for a, b in combinations(range(min(7, known + 2)), 2):
            if i in (a, b) or a > known or (b > known and a != known):
                continue
            extra = max(0, b + 1 - known)
            new = rows + [{a, b}]
            if qfree(new + [set() for _ in range(known + extra - len(new))], 4):
                root_check(new, dist + [dist[i] + 1] * extra)

    root_check([], [0])
    print('pruned forward ball patterns', dict(tested))
    for d in (7, 8):
        g = circ(4 * d + 1, d)
        assert qfree(g, 4) and not qfree(g, 5)
        assert all(len(x) == d for x in g + rev(g))
        assert all(len(nbr(g, x) - x) == d for x in g)
    print('sharp regular examples 2 (d = 7, 8)')


def projection_check():
    # C[:,v]=(1,a_v,...,a_v^(s-1)). Each supported specialized column of B
    # is given by Lagrange interpolation on s predecessors.
    p = 1009
    tested = 0
    for g in [chain(12), layered(2, 9, True), circ(17, 8), circ(33, 8)]:
        for h in (g, rev(g)):
            incoming = rev(h)
            for s in range(1, max(map(len, incoming)) + 1):
                for v, pred in enumerate(incoming):
                    if len(pred) < s:
                        continue
                    chosen = sorted(pred)[:s]
                    b = {}
                    for i in chosen:
                        f = 1
                        for j in chosen:
                            if i != j:
                                f = f * (v - j) * pow(i - j, -1, p) % p
                        b[i] = f
                    for k in range(s):
                        assert sum(w * pow(i, k, p) for i, w in b.items()) % p == pow(v, k, p)
                    tested += 1
    print('Vandermonde specialization columns', tested)


def check_tt_free():
    count = edges = 0
    for mask in product(range(3), repeat=10):
        a = [e if k == 1 else e[::-1] for e, k in zip(combinations(range(5), 2), mask) if k]
        g = graph(5, a)
        if any(g[i] & g[j] for i, j in a):
            continue
        h = rev(g)
        count += 1
        edges += len(a)
        left, right = Counter(), Counter()
        for i, j in a:
            x = Fraction(min(len(g[i]), len(h[i])), len(g[i]))
            y = Fraction(min(len(g[j]), len(h[j])), len(h[j]))
            p = min(x, Fraction(len(g[j]), 2 * len(g[i])))
            q = min(y, Fraction(len(h[i]), 2 * len(h[j])))
            assert 0 <= x - p + y - q <= 1
            for w in g[j]:
                assert w not in g[i]
                left[i, w] += p / len(g[j])
            for u in h[i]:
                assert j not in g[u]
                right[u, j] += q / len(h[i])
        assert all(2 * load <= 1 for side in (left, right) for load in side.values())
    print('TT-free labeled five-vertex graphs', count, 'arcs', edges)


def component_check():
    # For one projective label and no diagonal variables, the local joint
    # map is T -> (Tu,T^t v). Its rank loses one per active component.
    p, cases = 1009, 0
    for mask in range(1, 1 << 9):
        pairs = [(i, j) for i, j in product(range(3), repeat=2) if mask >> (3*i+j) & 1]
        u, v = (2, 3, 5), (7, 11, 13)
        eq, adj = [{} for _ in range(6)], [set() for _ in range(6)]
        c, d = [0]*3, [0]*3
        for k, (i, j) in enumerate(pairs):
            adj[i].add(3+j)
            adj[3+j].add(i)
            eq[i][k] = u[j]
            eq[j+3][k] = v[i]
            c[i] += (k+1) * u[j]
            d[j] += (k+1) * v[i]
        active = {i for i, row in enumerate(adj) if row}
        expected = len(active)
        while active:
            part = {min(active)}
            while not nbr(adj, part) <= part:
                part |= nbr(adj, part)
            active -= part
            expected -= 1
            lhs = sum(v[i] * c[i] for i in part if i < 3)
            rhs = sum(u[j-3] * d[j-3] for j in part if j >= 3)
            assert lhs == rhs > 0
        assert rank(eq, p) == expected
        cases += 1
    print('shared-variable bipartite masks', cases)


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    stress()
    tournament_obstructions()
    nonabelian()
    support_counterexamples()
    projection_check()
    local_counts()
    check_tt_free()
    component_check()
    check_algebra()
    print('PASS')
