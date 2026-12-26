#!/usr/bin/env python3
"""Deterministic finite checks for DATG 7. Run with -B -W error.

All LP capacities are scaled to integers. Each flow is checked against a dual
potential, including the extra equality in the infinitesimal curvature LP.
No solver, network access, random choices or floating point arithmetic.
"""

from collections import deque
from fractions import Fraction as F
from itertools import product
from math import lcm
import resource
import sys


def interval(n, d):
    assert 1 <= d < n
    return [tuple(sorted((i + j) % n for j in range(1, d + 1))) for i in range(n)]


def cycle(n):
    return interval(n, 1)


def vertices(fibers):
    blocks = []
    start = 0
    for fiber in fibers:
        blocks.append(tuple(range(start, start + len(fiber))))
        start += len(fiber)
    return blocks


def lex(G, fibers):
    assert len(G) == len(fibers) and all(fibers)
    blocks = vertices(fibers)
    out = []
    for i, H in enumerate(fibers):
        exterior = [v for j in G[i] for v in blocks[j]]
        for row in H:
            out.append(tuple(sorted(exterior + [blocks[i][v] for v in row])))
    return out


def cycle_blocks(sizes):
    return lex(cycle(len(sizes)), [[()] * s for s in sizes])


def subdivide(G, L):
    out = [[] for _ in G]
    for x, row in enumerate(G):
        for y in row:
            u = x
            for _ in range(L - 1):
                out[u].append(len(out))
                u = len(out)
                out.append([])
            out[u].append(y)
    return [tuple(sorted(row)) for row in out]


def distances(G):
    D = []
    for x in range(len(G)):
        row = [None] * len(G)
        row[x] = 0
        todo = deque([x])
        while todo:
            u = todo.popleft()
            for v in G[u]:
                if row[v] is None:
                    row[v] = row[u] + 1
                    todo.append(v)
        D.append(row)
    return D


def check_girth(G, D, g):
    assert all(x not in row and len(set(row)) == len(row) for x, row in enumerate(G))
    assert all(None not in row for row in D)
    assert min(1 + D[y][x] for x, row in enumerate(G) for y in row) == g
    assert min(D[x][y] + D[y][x] for x in range(len(G)) for y in range(x)) == g


def uniform(G):
    return [{y: F(1, len(row)) for y in row} for row in G]


def arcs(G):
    return [(x, y, 1) for x, row in enumerate(G) for y in row]


LP_COUNTS = {"W": 0, "LLY": 0, "packing": 0}


def min_cost(supply, edges, label):
    """Uncapacitated transshipment, outflow minus inflow = supply.

    A residual Bellman-Ford path transports an integral amount on each
    iteration. Original arcs retain spare capacity for the final dual check.
    """
    LP_COUNTS[label] += 1
    scale = lcm(*(v.denominator for v in supply))
    b = [int(v * scale) for v in supply]
    assert sum(b) == 0 and all(i == v * scale for i, v in zip(b, supply))
    n = len(b)
    source, sink = n, n + 1
    total = sum(max(i, 0) for i in b)
    tail, head, cost, cap = [], [], [], []

    def add(u, v, c, a):
        tail.extend((u, v))
        head.extend((v, u))
        cost.extend((c, -c))
        cap.extend((a, 0))

    for u, v, c in edges:
        add(u, v, c, total + 1)
    for u, z in enumerate(b):
        if z > 0:
            add(source, u, 0, z)
        elif z < 0:
            add(u, sink, 0, -z)

    def bellman(dual):
        dist = [0 if dual or i == source else None for i in range(n + 2)]
        pred = [None] * (n + 2)
        for _ in range(n + 2):
            changed = False
            for j, a in enumerate(cap):
                u, v = tail[j], head[j]
                if a and dist[u] is not None:
                    alt = dist[u] + cost[j]
                    if dist[v] is None or dist[v] > alt:
                        dist[v], pred[v], changed = alt, j, True
            if not changed:
                return dist, pred
        raise AssertionError("negative residual cycle")

    remaining = total
    while remaining:
        _, pred = bellman(False)
        v, path = sink, []
        while v != source:
            j = pred[v]
            assert j is not None and len(path) <= n + 1
            path.append(j)
            v = tail[j]
        amount = min(cap[j] for j in path)
        assert 0 < amount <= remaining
        for j in path:
            cap[j] -= amount
            cap[j ^ 1] += amount
        remaining -= amount

    f = bellman(True)[0][:n]
    net, value = [0] * n, 0
    for i, (u, v, c) in enumerate(edges):
        flow = cap[2 * i + 1]
        assert cap[2 * i] > 0 and f[v] - f[u] <= c
        assert flow == 0 or f[v] - f[u] == c
        net[u] += flow
        net[v] -= flow
        value += c * flow
    assert net == b and value == -sum(t * z for t, z in zip(f, b))
    return F(value, scale), f


def transport(G, D, P, x, y, alpha=None):
    """Return W_alpha, or LLY if alpha is None. P is a list of sparse rows."""
    assert x != y
    ell = D[x][y]
    E = arcs(G)
    if alpha is None:
        E.append((y, x, -ell))
        hold, move, label = -1, 1, "LLY"
    else:
        assert 0 <= alpha <= 1
        hold, move, label = 1 - alpha, alpha, "W"
    b = [0] * len(G)
    for u, sign in ((x, 1), (y, -1)):
        assert sum(P[u].values()) == 1 and all(t >= 0 for t in P[u].values())
        b[u] += sign * hold
        for v, mass in P[u].items():
            b[v] += sign * move * mass
    value, f = min_cost(b, E, label)
    if alpha is None:
        assert f[y] - f[x] == ell
        return -value / ell
    return value


def radial_curvature(D, P, x, y):
    def average(u):
        return sum(a * D[x][v] for v, a in P[u].items())
    return 1 + (average(x) - average(y)) / D[x][y]


def check_intervals():
    pairs = 0
    for q, d in product(range(2, 8), range(1, 6)):
        n = q * d + 1
        G = interval(n, d)
        D, P = distances(G), uniform(G)
        check_girth(G, D, q + 1)
        total, edge_total = 0, 0
        for h in range(1, n):
            pairs += 1
            k, r = (h - 1) // d + 1, (h - 1) % d + 1
            s = d + 1 - r
            assert D[0][h] == k and D[h][0] + k == q + 1
            expected = F(d - r, k * d) if k < q else F(q * r + s, q * d)
            ric = transport(G, D, P, 0, h)
            assert ric == expected == radial_curvature(D, P, 0, h)
            total += k * ric
            if k == 1:
                edge_total += ric
            for a in (F(0), F(1, 3), F(d, d + 1), 1 - F(1, 2 * d + 2), F(1)):
                c = a / d
                H = 1 - a + (s - 1) * c
                want = k - (d - r) * c if k < q else max(q * H - s * c, q * s * c - H)
                assert transport(G, D, P, 0, h, a) == want
        assert total == n and edge_total / d == F(d - 1, 2 * d)
        assert sum(D[0]) * 2 == (q + 1) * (n - 1)
    print("tight intervals: 30 graphs,", pairs, "ordered offsets, 5 move probabilities each")


def packing(B, C, T, L):
    """Lb minus maximum savings. The dummy vertex buys unmatched exports at L."""
    n = len(T)
    b = [u - v for u, v in zip(B, C)]
    E = [(i, j, T[i][j]) for i in range(n) for j in range(n) if i != j]
    E += [(i, n, L) for i in range(n)] + [(n, i, 0) for i in range(n)]
    return min_cost(b + [-sum(b)], E, "packing")[0]


def check_lex_transport():
    cases = 0
    for q, d in ((2, 2), (5, 2), (6, 1)):
        n, L = q * d + 1, q + 1
        for internal in (False, True):
            fibers = [cycle(L + 1) if internal and i == 0 else cycle(L) if internal
                      else [()] * (1 + (i + 1) % 3) for i in range(n)]
            blocks = vertices(fibers)
            G = lex(interval(n, d), fibers)
            D = distances(G)
            check_girth(G, D, L)
            rho = F(2, 3) if internal else F(1)
            lam = [[F(2 * (j + 1), len(H) * (len(H) + 1)) for j in range(len(H))]
                   for H in fibers]
            P = []
            for i, H in enumerate(fibers):
                for j, row in enumerate(H):
                    p = {v: rho * mass / d for h in range(1, d + 1)
                         for t in [(i + h) % n] for v, mass in zip(blocks[t], lam[t])}
                    if internal:
                        p[blocks[i][row[0]]] = 1 - rho
                    P.append(p)
            T = [[D[i][j] for j in blocks[0]] for i in blocks[0]]
            assert all(T[i][j] == (min((j - i) % len(T), L) if internal
                                    else L * (i != j)) for i in blocks[0] for j in blocks[0])
            for h in range(1, n):
                k, r = (h - 1) // d + 1, (h - 1) % d + 1
                s, y = d + 1 - r, blocks[h][-1]
                ric = transport(G, D, P, 0, y)
                if k < q:
                    assert ric == rho * F(d - r, k * d)
                elif not internal:
                    assert ric == (q * r + s - L * (1 - lam[0][0])) / (q * d)
                for a in (F(1, 4), F(5, 6), F(1)):
                    cases += 1
                    b, c = 1 - a * rho, a * rho / d
                    H = b + (s - 1) * c
                    if k < q:
                        want = k - (d - r) * c
                    else:
                        B = [1 - a, a * (1 - rho)] + [0] * (len(T) - 2)
                        C = [c * v for v in lam[0]]
                        want = q * s * c - H + packing(B, C, T, L)
                        if not internal:
                            assert want == max(q * H - s * c + L * c * (1 - lam[0][0]),
                                               q * s * c - H)
                    assert transport(G, D, P, 0, y, a) == want
            for a in (F(1, 4), F(1)):
                same = transport(G, D, P, 0, 1, a)
                if not internal:
                    assert same == (1 - a) * L
                else:
                    b = 1 - a * rho
                    R = uniform(fibers[0])
                    # Use the capped internal costs as LP edges.
                    supply = [0] * len(T)
                    for i, sign in ((0, 1), (1, -1)):
                        supply[i] += sign * (1 - a)
                        for j, z in R[i].items():
                            supply[j] += sign * a * (1 - rho) * z
                    assert sum(supply) == 0 and b > 0
                    E = [(i, j, T[i][j]) for i in blocks[0] for j in blocks[0] if i != j]
                    assert same == min_cost(supply, E, "W")[0]
    print("lex transport: 6 substitutions,", cases, "cross-fiber costs plus internal pairs")


def binary_graph(m):
    n = (1 << m) - 1
    return [tuple(sorted((x + (1 << i)) % n for i in range(m))) for x in range(n)]


def long_diameter(m, length):
    h = 2 * m
    base = binary_graph(m)
    core = lex(base, [[()] * h for _ in base])
    out = [list(row) for row in core]
    last = 0
    for i in range(1, length + 1):
        out[last].append(len(out))
        last = len(out)
        out.append(list(core[(i % len(base)) * h]))
    return [tuple(row) for row in out]


def bouquet(g, h):
    # Directed cycles of lengths g and h with precisely one common vertex 0.
    G = [list(row) for row in cycle(g)]
    G[0].append(g)
    G.extend([[i + 1] for i in range(g, g + h - 2)] + [[0]])
    return [tuple(row) for row in G]


def check_curvature_examples():
    for m in range(3, 8):
        G = binary_graph(m)
        D, P = distances(G), uniform(G)
        check_girth(G, D, m)
        assert D[0] == [x.bit_count() for x in range(len(G))]
        for y in G[0]:
            assert transport(G, D, P, 0, y) == F(1, m)
            assert transport(G, D, P, 0, y, F(1)) == 1 - F(1, m)
    for m, length in ((3, 11), (4, 14)):
        G = long_diameter(m, length)
        D, P = distances(G), uniform(G)
        check_girth(G, D, m)
        assert D[0][-1] == length
        floor = F(m, 2 * m * m + 1)
        # For core to core, test representatives per type and distinguish z_0.
        h = 2 * m
        core_size = h * ((1 << m) - 1)
        seen = set()
        for x, y, _ in arcs(G):
            key = ((x // h, x == 0) if x < core_size else x,
                   (y // h, y == 0) if y < core_size else y)
            if key in seen:
                continue
            seen.add(key)
            assert 1 - transport(G, D, P, x, y, F(1)) >= floor
    for q in range(2, 10):
        g, h = q + 1, 2 * q + 1
        G = bouquet(g, h)
        D, P = distances(G), uniform(G)
        check_girth(G, D, g)
        assert transport(G, D, P, 0, 1) == -F(h, 2)
        for a in (F(1, 9), F(1)):
            assert transport(G, D, P, 0, 1, a) == 1 + a * F(h, 2)
        # A nonuniform outward law, stationary after weighting the two branches.
        P[0] = {1: F(2, 5), g: F(3, 5)}
        assert transport(G, D, P, 0, 1) == -F(3 * h, 5)
        pi = [F(5, 2 * g + 3 * h)] + [F(2, 2 * g + 3 * h)] * (g - 1)
        pi += [F(3, 2 * g + 3 * h)] * (h - 1)
        assert sum(pi) == 1
        for y in range(len(G)):
            assert pi[y] == sum(pi[x] * row.get(y, 0) for x, row in enumerate(P))
        for x in range(len(G)):
            radial_sum, curvature_sum = 0, 0
            for y in range(len(G)):
                if x == y:
                    continue
                r = radial_curvature(D, P, x, y)
                k = transport(G, D, P, x, y)
                assert k <= r
                radial_sum += pi[y] * r * D[x][y]
                curvature_sum += pi[y] * k * D[x][y]
            assert radial_sum == 1 and curvature_sum <= 1
    print("curvature: binary Cayley graphs, long diameters, weighted stationary sums, negative arcs")


def check_shells():
    for q in range(2, 9):
        d = 3
        G = interval(q * d + 1, d)
        D = distances(G)
        for shift in range(3):
            weights = [F((u * u + shift * u) % 11 + 1, 7) for u in range(len(G))]
            x = max(range(len(G)), key=weights.__getitem__)
            path = [(x + i * d) % len(G) for i in range(q)]
            assert all(x in G[z] for z in G[path[-1]])
            costs = [weights[v] + q * sum(weights[z] for z in G[v]) for v in path]
            assert sum(costs) <= q * sum(weights)
            # Test the signed slack estimate also on a path with radial leakage.
            for step in (d, d - 1):
                route = [(x + i * step) % len(G) for i in range(q)]
                P, mass = [], []
                for row in G:
                    mass.append(sum(weights[z] for z in row))
                    P.append({z: weights[z] / mass[-1] for z in row})
                # General paths use the lower bound from the actual radial drift.
                eps = [i + 1 - sum(a * D[x][z] for z, a in P[v].items())
                       for i, v in enumerate(route)]
                assert min(eps) >= 0
                cap = eps[:]
                for i in reversed(range(q - 1)):
                    u, v = route[i:i + 2]
                    if D[x][v] == D[x][u] + 1:
                        cap[i] = cap[i + 1] - transport(G, D, P, u, v)
                        assert cap[i] >= eps[i]
                assert sum(weights) >= weights[x] + sum(
                    mass[v] * (1 - cap[i]) for i, v in enumerate(route))
    print("weighted shell bounds: endpoint paths and signed curvature losses")


def check_wedge():
    for g in (3, 5, 7):
        # Attach g copies of the same interval at one root or at distinct roots.
        H = interval(2 * (g - 1) + 1, 2)
        t = F(1, 3)
        for separated in (False, True):
            out = [list(row) for row in cycle(g)]
            for i in range(g):
                new = [i if separated else 0] + list(range(len(out), len(out) + len(H) - 1))
                out.extend([] for _ in H[1:])
                for j, row in enumerate(H):
                    out[new[j]].extend(new[k] for k in row)
            G = [tuple(sorted(row)) for row in out]
            assert min(map(len, G)) == (2 if separated else 1)
            D = distances(G)
            check_girth(G, D, g)
            # Solve independently by the explicit weighting and check every row.
            a = 1 / sum(t ** i for i in range(g))
            b = 1 / (1 + 2 * sum(t ** i for i in range(1, g)))
            w = [a] * g + [b] * (len(G) - g)
            for i in range(g):
                w[i if separated else 0] += b - 1
            assert sum(w) == g * a + g * (len(H) * b - 1)
            assert all(sum(t ** k * z for k, z in zip(row, w)) == 1 for row in D)
    print("one-point unions: identical magnitude with different minimum degree")



# --- Exact magnitude, formal coefficients and substitution --------------------


def _mag_inverse(matrix):
    """Return determinant and inverse over Q. A singular input returns (0, None)."""
    n = len(matrix)
    a = [[F(x) for x in row] + [F(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    det = F(1)
    for j in range(n):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return F(0), None
        if p != j:
            a[j], a[p] = a[p], a[j]
            det = -det
        pivot = a[j][j]
        det *= pivot
        a[j] = [x / pivot for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i] = [x - c * y for x, y in zip(a[i], a[j])]
    return det, [row[n:] for row in a]


def _mag_z(dist, t):
    return [[F(0) if r is None else t ** r for r in row] for row in dist]


def _mag_data(dist, t):
    z = _mag_z(dist, t)
    det, inv = _mag_inverse(z)
    assert det and inv is not None
    w = list(map(sum, inv))
    u = list(map(sum, zip(*inv)))
    assert sum(w) == sum(u)
    assert all(sum(x * y for x, y in zip(row, w)) == 1 for row in z)
    assert all(sum(x * y for x, y in zip(col, u)) == 1 for col in zip(*z))
    # Two evaluations of the derivative. First solve Z w' = -Z' w.
    rhs = [-sum(r * t ** (r - 1) * v for r, v in zip(row, w) if r)
           for row in dist]
    derivative = sum(sum(x * y for x, y in zip(row, rhs)) for row in inv)
    assert derivative == sum(x * y for x, y in zip(u, rhs))
    return det, inv, w, u, derivative


def _mag_jet(graph, h):
    """B[k] = [t^k] Z^{-1}, with integer recursion and no series division."""
    dist = distances(graph)
    n = len(graph)
    eye = [[int(i == j) for j in range(n)] for i in range(n)]
    coeff = [eye]
    for k in range(1, h + 1):
        block = [[0] * n for _ in range(n)]
        for i, row in enumerate(dist):
            for j, r in enumerate(row):
                if r and r <= k:
                    for a, x in enumerate(coeff[k - r][j]):
                        block[i][a] -= x
        coeff.append(block)
    g = min((1 + dist[j][i] for i, row in enumerate(graph) for j in row
             if dist[j][i] is not None), default=h + 1)
    # Use Jacobi's determinant identity, as a second check of the girth gap.
    tr = [0] * (h + 1)
    determinant = [1]
    for k in range(1, h + 1):
        tr[k] = sum(r * coeff[k - r][j][i]
                    for i, row in enumerate(dist) for j, r in enumerate(row)
                    if r and r <= k)
        term = sum(determinant[k - r] * tr[r] for r in range(1, k + 1))
        assert term % k == 0
        determinant.append(term // k)
        if k < g:
            assert determinant[k] == 0
            assert all(coeff[k][i][i] == 0 for i in range(n))
    c = [sum(map(sum, b)) for b in coeff]
    assert c[0] == n and c[1] == -sum(map(len, graph))
    for i in range(n):
        for j in range(n):
            assert coeff[1][i][j] == -int(j in graph[i])
            assert coeff[2][i][j] == (sum(j in graph[v] for v in graph[i])
                                       - int(dist[i][j] == 2))
    return coeff, c


def _mag_separator_test(graph):
    dist = distances(graph)
    n = len(graph)
    h = max(map(max, dist)) + 1
    coeff, _ = _mag_jet(graph, h)
    # Direct deletion test for each possible intermediate vertex.
    separated = True
    for z in range(n):
        cut = [tuple(v for v in row if v != z) for row in graph]
        avoid = distances(cut)
        for x in range(n):
            for y in range(n):
                if z not in (x, y) and dist[x][y] == dist[x][z] + dist[z][y]:
                    if avoid[x][y] is not None:
                        separated = False
    nonarc = [(x, y) for x in range(n) for y in range(n)
              if x != y and y not in graph[x]]
    leading = [next((b[x][y] for b in coeff[1:] if b[x][y]), 0)
               for x, y in nonarc]
    assert separated == (not any(leading)) == all(x <= 0 for x in leading)
    _, inv, w, _, _ = _mag_data(dist, F(1, 4 * n))
    assert min(w) > 0
    assert all(inv[x][y] < 0 for x in range(n) for y in graph[x])
    assert separated == all(inv[x][y] <= 0 for x, y in nonarc)
    return separated


def _mag_lex_test(base, fibers, t):
    exterior = distances(base)
    dist = distances(lex(base, fibers))
    inner = []
    locations = []
    for i, fiber in enumerate(fibers):
        returns = [1 + exterior[j][i] for j in base[i]
                   if exterior[j][i] is not None]
        cap = min(returns, default=None)
        truncated = [[r if cap is None else cap if r is None else min(r, cap)
                      for r in row] for row in distances(fiber)]
        inner.append(truncated)
        locations.extend((i, j) for j in range(len(fiber)))
    for a, (i, x) in enumerate(locations):
        for b, (j, y) in enumerate(locations):
            expected = inner[i][x][y] if i == j else exterior[i][j]
            assert dist[a][b] == expected
    # Z = blockdiag(B_i) + P K P^T. Use I + diag(m) K, so no m_i is divided out.
    k = _mag_z(exterior, t)
    for i in range(len(k)):
        k[i][i] = F(0)
    blocks = [_mag_data(d, t) for d in inner]
    mass = [sum(data[2]) for data in blocks]
    reduced = [[int(i == j) + mass[i] * x for j, x in enumerate(row)]
               for i, row in enumerate(k)]
    det, inv = _mag_inverse(reduced)
    assert det and inv is not None
    for data in blocks:
        det *= data[0]
    totals = [sum(x * y for x, y in zip(row, mass)) for row in inv]
    actual_det, actual_inv, w, _, _ = _mag_data(dist, t)
    assert actual_det == det and sum(w) == sum(totals)
    correction = [[sum(x * y for x, y in zip(row, col)) for col in zip(*inv)]
                  for row in k]
    for a, (i, x) in enumerate(locations):
        scale = 1 - sum(r * s for r, s in zip(k[i], totals))
        assert w[a] == scale * blocks[i][2][x]
        for b, (j, y) in enumerate(locations):
            raw = blocks[i][1][x][y] if i == j else F(0)
            loss = blocks[i][2][x] * correction[i][j] * blocks[j][3][y]
            assert actual_inv[a][b] == raw - loss


def _mag_series_test(graph, q, degree, cartesian):
    _, c = _mag_jet(graph, q)
    n = len(graph)
    partial = 0
    for k, ck in enumerate(c):
        partial += int(k == 0) - F(ck + degree * sum(c[:k]), n)
        assert partial == int(cartesian and k >= 2)


def _mag_subdivision_test(graph, length, t):
    d0 = distances(graph)
    s = t ** length
    base_det, _, cores, _, _ = _mag_data(d0, s)
    full_det, _, w, u, _ = _mag_data(distances(subdivide(graph, length)), t)
    det = base_det
    expected = cores[:]
    internal = []
    correction = F(0)
    for x, row in enumerate(graph):
        for y in row:
            g = 1 + d0[y][x]
            det *= (1 - t ** (length * g)) ** (length - 1)
            value = (1 - t) / (1 - t ** (length * g))
            for j in range(1, length):
                expected[x] -= t ** j * value
                internal.append(value)
                correction += (1 - t ** j) * value
    assert full_det == det
    assert w == expected + internal
    assert u[len(graph):] == internal
    assert sum(w) == sum(cores) + correction


def check_magnitude():
    values = (F(1, 5), F(1, 2), F(4, 5))
    interval_count = 0
    for n, d in ((5, 1), (8, 3), (10, 4), (12, 4), (13, 2), (16, 3),
                 (17, 4), (19, 3), (22, 7), (11, 10)):
        dist = distances(interval(n, d))
        steps = [(i + d - 1) // d for i in range(n)]
        assert dist[0] == steps
        for t in values:
            det, _, w, u, derivative = _mag_data(dist, t)
            s = sum(t ** j for j in steps)
            assert det > 0 and w == u == [1 / s] * n
            assert derivative == -n * sum(j * t ** (j - 1) for j in steps if j) / s ** 2
            interval_count += 1
    jets = 0
    for q in (2, 5, 6, 8):
        for d in (1, 2, 3):
            _mag_series_test(interval(q * d + 1, d), q, d, False)
            jets += 1
        if q <= 5:
            m = q + 1
            square = [tuple(sorted((((i + 1) % m) * m + j, i * m + (j + 1) % m)))
                      for i in range(m) for j in range(m)]
            _mag_series_test(square, q, 2, True)
            jets += 1
    # Two cycles sharing 0, with a shortcut from the last vertex of the first.
    cactus = [(1, 5), (2,), (3,), (4,), (0, 5), (6,), (7,), (8,), (0,)]
    flags = [_mag_separator_test(g) for g in
             (cycle(7), cactus, interval(13, 2), cycle_blocks([1, 2] * 3))]
    assert flags == [True, True, False, False]
    print(f"  magnitude: {interval_count} interval evaluations, {jets} scalar jets,"
          f" {len(flags)} inverse sign tests")

    def path(n):
        return [(i + 1,) for i in range(n - 1)] + [()]

    substitutions = (
        (cycle(5), [cycle(7), [()] * 3, path(6), cycle(3), [()]]),
        (interval(7, 2), [path(3), [()], [()] * 2, cycle(5), path(2), [()], [()]]),
        ([(1, 2), (2,), (), ()], [cycle(5), path(4), [()] * 2, [()]]),
    )
    for base, fibers in substitutions:
        for t in (F(2, 7), F(1, 2)):
            _mag_lex_test(base, fibers, t)
    print(f"  substitution: {2 * len(substitutions)} full inverses and determinants")

    cases = 0
    for length, a, b in ((6, 1, 4), (8, 1, 4), (6, 2, 2)):
        graph = cycle_blocks([a + 1, b + 1] * (length // 2))
        dist = distances(graph)
        for t in (F(1, 5), F(1, 3), F(9, 20), F(1, 2), F(2, 3)):
            z = _mag_z(dist, t)
            det, inv = _mag_inverse(z)
            assert det == (1 - t ** length) ** (len(graph) - 1) * (
                1 - (a * b) ** (length // 2) * t ** length)
            s = sum(t ** j for j in range(length))
            if t == F(1, 2):
                assert det == 0 and inv is None
                if a == b:
                    assert all(sum(row) == s * (1 + a * t) for row in z)
                else:
                    # Lift a left null vector of the cyclic difference equations
                    # to the full matrix. Its pairing with 1 rules out a weighting.
                    signs = [F(1), -b * t] * (length // 2)
                    sizes = [a + 1, b + 1] * (length // 2)
                    null = [(signs[i] - t * signs[i - 1]) / size
                            for i, size in enumerate(sizes) for _ in range(size)]
                    assert sum(null) != 0
                    assert all(sum(x * y for x, y in zip(null, col)) == 0
                               for col in zip(*z))
            else:
                _, _, w, _, derivative = _mag_data(dist, t)
                scale = s * (1 - a * b * t ** 2)
                assert w == ([(1 - b * t) / scale] * (a + 1)
                             + [(1 - a * t) / scale] * (b + 1)) * (length // 2)
                if a != b:
                    if t == F(1, 3):
                        assert min(w) < 0 < sum(w)
                    if t == F(9, 20):
                        assert derivative > 0
            cases += 1
    # H is the loopless complement of two bidirected triangles with four
    # connecting arcs, a source pointing into the first, and two isolates.
    absent = {(i, j) for a in (0, 3) for i in range(a, a + 3)
              for j in range(a, a + 3) if i != j}
    absent.update({(3, 0), (3, 1), (4, 0), (4, 1), (6, 0)})
    divergent = [tuple(j for j in range(9) if i != j and (i, j) not in absent)
                 for i in range(9)]
    split = [tuple(j for j in range(6) if i != j and max(i, j) >= 3)
             for i in range(6)]
    for t in values + (F(19, 20),):
        det, _, w, _, _ = _mag_data(distances(divergent), t)
        assert det == (1 - t) ** 10 * (1 + t) ** 4 * (1 + 6 * t)
        assert sum(w) == (9 - 10 * t) / ((1 - t) * (1 + 6 * t))
        assert sum(_mag_data(distances(split), t)[2]) == 6 / (1 + 4 * t)
    for g, length in ((split, 2), (interval(5, 2), 3), (cactus, 3)):
        _mag_subdivision_test(g, length, F(2, 3))
    print(f"  real axis: {cases} alternating block cases, 8 endpoint evaluations,"
          " 3 subdivision identities")


def check_series_certificate():
    # Full vector series including the signed correction, with nonconstant p.
    for q in range(2, 8):
        g = q + 1
        G = cycle_blocks([1 + i % 3 for i in range(g)])
        n = len(G)
        block_sizes = [1 + i % 3 for i in range(g)]
        p = [F(1, g * s) for s in block_sizes for _ in range(s)]
        assert len(p) == n and sum(p) == 1
        for graph, prob in ((G, p), (bouquet(g, g + 1), [F(1, 2 * g)] * (2 * g))):
            D = distances(graph)
            B, _ = _mag_jet(graph, q)
            m = len(graph)
            def push(row, mat):
                return [sum(a * b for a, b in zip(row, col)) for col in zip(*mat)]
            shells = [[[int(k == z) for z in row] for row in D] for k in range(q + 1)]
            first = push(prob, shells[1])
            losses = [[0] * m]
            for k in range(1, q + 1):
                v = push(prob, B[k])
                for j in range(k):
                    term = push(first, B[j])
                    v = [a + b for a, b in zip(v, term)]
                losses.append([a - b for a, b in zip(losses[-1], v)])
            if graph is G:
                assert all(not any(row) for row in losses)
            left = [sum(prob[i] for i in range(m) if D[i][v] <= q)
                    - prob[v] - q * first[v] for v in range(m)]
            rhs = [push(losses[j], shells[q - j]) for j in range(q + 1)]
            assert left == list(map(sum, zip(*rhs)))
    print("vector series: 12 inverse-based transport identities")


def branch_certificate(G, q):
    """Construct the dual row of Theorem 8.3, recursively on induced graphs."""
    n = len(G)
    D = distances(G)
    if n == 1:
        return [F(1)]

    def on_subset(S):
        idx = {v: i for i, v in enumerate(S)}
        sub = [tuple(idx[u] for u in G[v] if u in idx) for v in S]
        p = branch_certificate(sub, q)
        return [p[idx[v]] if v in idx else F(0) for v in range(n)]

    if any(None in row for row in D):
        # A smallest forward reachable set is a sink component.
        root = min(range(n), key=lambda i: sum(d is not None for d in D[i]))
        S = [v for v, d in enumerate(D[root]) if d is not None]
        assert len(S) < n
        return on_subset(S)
    g, x, y = min((1 + D[v][u], u, v) for u, row in enumerate(G) for v in row)
    assert g > q
    cycle_vertices = [x]
    while y != x:
        cycle_vertices.append(y)
        y = next(v for v in G[y] if D[v][x] == D[y][x] - 1)
    assert len(cycle_vertices) == g
    inside = set(cycle_vertices)
    first = [[] for _ in range(n)]
    for v in range(n):
        if v in inside:
            continue
        reached, todo, hits = {v}, [v], set()
        while todo:
            for z in G[todo.pop()]:
                if z in inside:
                    hits.add(z)
                elif z not in reached:
                    reached.add(z)
                    todo.append(z)
        assert hits
        if len(hits) == 1:
            first[next(iter(hits))].append(v)
    p = [F(0)] * n
    for i, v in enumerate(cycle_vertices):
        if first[v]:
            r = on_subset(first[v])
            p = [a + b / g for a, b in zip(p, r)]
        else:
            p[cycle_vertices[i - 1]] += F(1, g)
    assert sum(p) == 1 and min(p) >= 0
    for v in range(n):
        assert p[v] + q * sum(p[i] for i, row in enumerate(G) if v in row) <= F(q + 1, g)
    return p


def check_branches_and_real_bounds():
    for q in range(2, 9):
        g = q + 1
        for shortcut in (False, True):
            G = bouquet(g, g + 1)
            if shortcut:
                G[g - 1] = (0, g)
            assert _mag_separator_test(G)
            p = branch_certificate(G, q)
            for v in range(len(G)):
                assert p[v] + q * sum(p[i] for i, row in enumerate(G) if v in row) <= 1
        for G in (interval(2 * q + 1, 2), cycle_blocks([1, 2] * g)):
            D = distances(G)
            t = F(1, 5)
            _, _, w, u, deriv = _mag_data(D, t)
            assert min(w) > 0 and min(u) > 0 and deriv < 0
            M = sum(w)
            p = [x / M for x in u]
            chi = sum(x * x for x in p)
            assert 1 / M <= chi + (t + t ** q) * (1 - chi) / 2
            diam = max(map(max, D))
            b = (t + (q - 1) * t ** diam) / q
            for v in range(len(G)):
                incoming = sum(p[i] for i, row in enumerate(G) if v in row)
                assert 1 / M >= b + (1 - b) * p[v] + (t - t ** diam) * (
                    incoming - (1 - p[v]) / q)
            if len(G) == 2 * q + 1:
                assert (1 / M == b + (1 - b) * min(p)) == (q == 2)
    print("weighted passage: 14 recursive dual rows, 14 real comparison tests")


def main():
    if not __debug__:
        raise RuntimeError("run without -O to enable the exact checks")
    check_intervals()
    check_lex_transport()
    check_curvature_examples()
    check_shells()
    check_magnitude()
    check_wedge()
    check_series_certificate()
    check_branches_and_real_bounds()
    print("primal/dual LP certificates:", LP_COUNTS)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_bytes = rss if sys.platform == "darwin" else 1024 * rss
    if peak_bytes >= 600_000_000:
        raise MemoryError("peak RSS reached the 600 MB limit")
    print("PASS (peak RSS below 600 MB)")


if __name__ == "__main__":
    main()
