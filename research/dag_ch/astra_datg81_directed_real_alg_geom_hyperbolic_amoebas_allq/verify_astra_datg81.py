#!/usr/bin/env python3
"""Pillar 81. Deterministic integer and rational checks, run with -B -W error."""
import ast
import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, lcm, prod


def audit_source():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    sys.dont_write_bytecode = True
    here = Path(__file__).resolve()
    assert not (here.parent / "__pycache__").exists()
    tree = ast.parse(here.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert isinstance(node.value, (int, str, bytes, type(None)))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex", "eval", "exec"}


# Section S. Signed principal minors, spectra, and cycle and forest tests.


def s81_det(rows):
    """Fraction-free elimination with sign and divisibility checks."""
    a = [list(row) for row in rows]
    n = len(a)
    if n == 0:
        return 1
    den = sign = 1
    for k in range(n - 1):
        if not a[k][k]:
            u = next((i for i in range(k + 1, n) if a[i][k]), None)
            if u is None:
                return 0
            a[k], a[u] = a[u], a[k]
            sign = -sign
        p = a[k][k]
        for i in range(k + 1, n):
            if a[i][k] == 0 and p == den:
                continue
            for j in range(k + 1, n):
                num = a[i][j] * p - a[i][k] * a[k][j]
                a[i][j], r = divmod(num, den)
                assert not r
        den = p
    return sign * a[-1][-1]


def s81_minor(a, u):
    return [[a[i][j] for j in u] for i in u]


def s81_pencil(a, z, c):
    return [[(z[i] if i == j else 0) + c * v for j, v in enumerate(row)]
            for i, row in enumerate(a)]


def s81_delta(a, i, j):
    u = range(len(a))
    def cut(r, s):
        return s81_det([[a[k][l] for l in u if l != s] for k in u if k != r])
    h = cut(i, i) * cut(j, j) - s81_det(a) * s81_det(
        s81_minor(a, [k for k in u if k not in (i, j)]))
    assert h == cut(i, j) * cut(j, i)
    return h


def s81_cycles(a, q):
    # The supplied matrix is a shortest cycle, or a one-vertex extension.
    n = len(a)
    det = s81_det(a)
    assert det * (-1) ** (n - 1) > 0
    old = [s81_det(s81_minor(a, [k for k in range(n) if k != j]))
           for j in range(n)]
    if not any(old):
        assert det == (-1) ** (n - 1)
        for c in (q, -1):
            m = s81_pencil(a, [2] * n, c)
            assert s81_det(m) == 2 ** n + det * c ** n
            assert s81_delta(m, 0, 1) == -det * c ** n * 2 ** (n - 2)
    else:
        assert sum(v != 0 for v in old) <= 2
        m = s81_pencil(a, [1] * n, 2 * n * q)
        c = 2 * n * q
        assert s81_det(m) == 1 + c ** (n - 1) * sum(old) + c ** n * det
        if n % 2:
            i, j = [k for k, v in enumerate(old) if not v][:2]
            assert s81_delta(m, i, j) < 0


def s81_intervals():
    count = 0
    for q in range(2, 13):
        for d in range(1, 10):
            n = q * d + 1
            residue_gap = min(abs(k + (k * d) % n - n) for k in range(1, n))
            assert residue_gap == int(gcd(q - 1, d + 1) == 1)
            assert (2 * d == n - 1) == (q == 2)
            for split in range(1 + int(d > 1)):
                u = [k * d for k in range(q + 1)]
                if split:
                    u.insert(1, 1)
                a = [[int(1 <= (j - i) % n <= d) for j in u] for i in u]
                s81_cycles(a, q)
            if n <= 32:
                # Traces through the order determine the characteristic
                # polynomial. Fourier summation keeps exponents divisible
                # by n. Count bounded compositions independently by exclusion.
                row = [1] + [0] * (n - 1)
                for h in range(1, n + 1):
                    row = [sum(row[(i - j) % n] for j in range(1, d + 1))
                           for i in range(n)]
                    total = sum((-1) ** j * comb(h, j)
                                * comb(k - d * j - 1, h - 1)
                                for k in range(n, h * d + 1, n)
                                for j in range((k - h) // d + 1))
                    assert row[0] == total
                    if h <= q + 1:
                        assert bool(total) == (h == q + 1)
            count += 1
    return count


def s81_towers():
    count = 0
    for g in range(3, 14):
        for m in range(1, 5):
            def arc(i, j):
                for h in reversed(range(m)):
                    r, s = (i // g ** h) % g, (j // g ** h) % g
                    if r != s:
                        return int((s - r) % g == 1)
                return 0
            n = g ** m
            r = [(g ** h - 1) // (g - 1) for h in range(m + 1)]
            assert 1 + sum((g - 1) * g ** (m - h) for h in range(1, m + 1)) == n
            for extra in range(1 + int(m > 1)):
                u = [i * g ** (m - 1) for i in range(g)]
                if extra:
                    u.insert(1, 1)
                s81_cycles([[arc(i, j) for j in u] for i in u], g - 1)
            if n <= 27:
                a = [[arc(i, j) for j in range(n)] for i in range(n)]
                assert all(sum(row) == r[-1] for row in a)
                for x in range(-n - 1, 0):
                    value = x - r[-1]
                    for h in range(1, m + 1):
                        f, rem = divmod((x - r[h - 1]) ** g - g ** ((h - 1) * g),
                                        x - r[h])
                        assert not rem
                        value *= f ** (g ** (m - h))
                    assert s81_det(s81_pencil(a, [x] * n, -1)) == value
            count += 1
    return count


def s81_claw():
    # Polynomial version of (S9), with the two formal variables independent.
    count = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        full = (1 << n) - 1
        for edges in range(1 << len(pairs)):
            adj = [0] * n
            for k, (i, j) in enumerate(pairs):
                if edges >> k & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
            masks = range(1 << n)
            nb = [0] * (1 << n)
            wt = [1] * (1 << n)
            for b in range(1, 1 << n):
                i = (b & -b).bit_length() - 1
                t = b ^ (1 << i)
                nb[b] = nb[t] | adj[i]
                wt[b] = wt[t] * (i + 1)
            indep = [b for b in masks if not b & nb[b]]
            if any(b.bit_count() == 3 and any(b & e == b for e in adj)
                   for b in indep):
                continue
            poly = [[0] * (n + 1) for _ in masks]
            for b in masks:
                for u in indep:
                    if u & b == u:
                        poly[b][u.bit_count()] += wt[u]
            matrix = [[(i - j) * x * y for j, y in enumerate(poly[full])]
                      for i, x in enumerate(poly[full])]
            for b in masks:
                h = b.bit_count()
                if h % 2 == 0:
                    continue
                deg = [(b & adj[i]).bit_count() for i in range(n) if b >> i & 1]
                if sum(deg) != 2 * (h - 1) or max(deg) > 2:
                    continue
                seen = b & -b
                while seen != (nxt := seen | (b & nb[seen])):
                    seen = nxt
                if seen != b:
                    continue
                p = poly[full ^ (b | nb[b])]
                k = h // 2
                for i, x in enumerate(p):
                    if x:
                        for j, y in enumerate(p):
                            if y:
                                matrix[i + k + 1][j + k] -= wt[b] * x * y
                                matrix[i + k][j + k + 1] += wt[b] * x * y
            assert not any(map(any, matrix))
            count += 1
    return count


def s81_models():
    # Both an oriented cycle with rooted exits and an acyclic control.
    count = 0
    for q in range(2, 7):
        g = q + 1
        n = g + 1
        for cyclic in (False, True):
            arcs = [(i, (i + 1) % g) for i in range(g - 1 + int(cyclic))]
            arcs += [(i, g) for i in range(g)]
            a = [[0] * n for _ in range(n)]
            for i, j in arcs:
                a[i][j] = 1 + (i + 2 * j) % 3
            u = range(n)
            z = [i + 2 for i in u]
            w = [2 * i + 1 for i in u]
            b = s81_pencil(a, [z[i] + sum(a[i]) for i in u], -1)
            assert all(s81_delta(b, i, j) >= 0 for i, j in combinations(u, 2))
            h = [[a[i][j] + a[j][i] for j in u] for i in u]
            signed = s81_pencil(h, [(-1) ** i * z[i] for i in u], 1)
            assert all(s81_delta(signed, i, j) >= 0 for i, j in combinations(u, 2))
            # Forest expansion and trimmed fixed-root factorization.
            total, rooted, monomers = 0, [], 0
            choices = [[-1] + [j for j in u if a[i][j]] for i in u]
            for sel in product(*choices):
                valid = True
                for i in u:
                    k = i
                    for _ in range(n):
                        if k == -1:
                            break
                        k = sel[k]
                    if k != -1:
                        valid = False
                        break
                if valid:
                    total += prod(z[i] if j == -1 else a[i][j]
                                      for i, j in enumerate(sel))
                    if sel.count(-1) == 1:
                        rooted.append(sel)
                heads = {j for j in sel if j >= 0}
                if len(heads) == n - sel.count(-1):
                    monomers += (prod(z[i] if j == -1 else -a[i][j]
                                          for i, j in enumerate(sel))
                                 * prod(w[i] for i in u if i not in heads))
            assert total == s81_det(b)
            assert (len(rooted) < prod(len(set(col)) for col in zip(*rooted))) == cyclic
            def match(i, heads):
                if i == n:
                    return prod(w[j] for j in heads)
                return z[i] * match(i + 1, heads) - sum(
                    a[i][j] * match(i + 1, heads - {j}) for j in heads if a[i][j])
            assert monomers == match(0, set(u))
            for c in (q, -1):
                symbol = expansion = 0
                for mask in range(1 << n):
                    sub = [i for i in u if mask >> i & 1]
                    ac = s81_minor(a, sub)
                    subdet = s81_det(ac)
                    if len(sub) <= q and sub:
                        assert subdet == 0
                    expansion += c ** len(sub) * subdet * prod(
                        z[i] for i in u if i not in sub)
                    symbol += s81_det(s81_pencil(ac, [z[i] for i in sub], c)) * prod(
                        w[i] for i in u if i not in sub)
                assert expansion == s81_det(s81_pencil(a, z, c))
                assert symbol == s81_det(s81_pencil(a, [z[i] + w[i] for i in u], c))
            count += 1
    return count


def check_stability():
    print("S | intervals, towers, claw-free graphs, forest/matching models:",
          s81_intervals(), s81_towers(), s81_claw(), s81_models())

def s81_signed_rayleigh():
    intervals = towers = 0
    for q in range(2, 13):
        for d in range(2, 10):
            a = d // 2
            if d % 2:
                gaps = [a, a + 1] * q + [a]
                gaps[2] = 1
            else:
                gaps = [1] + [a] * (2 * q)
            u = [0]
            for step in gaps:
                u.append(u[-1] + step)
            n = u.pop()
            assert n == q * d + 1
            small = [[int(1 <= (j - i) % n <= d) for j in u] for i in u]
            assert all(small[i][j] == int(1 <= (j - i) % len(u) <= 2)
                       for i in range(len(u)) for j in range(len(u)))
            assert s81_delta(s81_pencil(small, [0] * len(u), -1), 0, 2) == -1
            intervals += 1
        g = q + 1
        # C in the slot 0, then one representative per other slot.
        labels = [(0, i) for i in range(g)] + [(i, 0) for i in range(1, g)]
        adj = [[int((j - i) % g == 1 if i != j else (b - a) % g == 1)
                for j, b in labels] for i, a in labels]
        # Scale the entire pencil by two, making z_C = 1/2 and z_U = 1.
        signed = s81_pencil(adj, [1] * g + [2] * (g - 1), -2)
        assert s81_delta(signed, g, g + 1) < 0
        towers += 1
    print("S | signed Rayleigh interval and tower witnesses:", intervals, towers)


# F. Detour extensions of heterogeneous tight intervals.
def f81_graph(q, d, steps, length=1):
    """Outer interval, tight slots and one distinguished detour per large slot."""
    N = q * d + 1
    assert q >= 2 and d >= 2 and len(steps) == N and length >= 1
    assert all(t >= 0 for t in steps) and any(steps)
    blocks, C = [], 0
    for t in steps:
        n = q * t + 1
        blocks.append(list(range(C, C + n)))
        C += n
    adj = [set() for _ in range(C)]
    for i, (H, t) in enumerate(zip(blocks, steps)):
        targets = set().union(*(blocks[(i + j) % N] for j in range(1, d + 1)))
        for a, x in enumerate(H):
            adj[x].update(targets)
            adj[x].update(H[(a + k) % len(H)] for k in range(1, t + 1))
        if t:
            source = H[0]
            for _ in range(length):
                adj[source].add(len(adj))
                source = len(adj)
                adj.append(set().union(*(blocks[(i + j) % N] for j in range(1, d + 3))))
    return adj, blocks


def f81_prime(out, inc):
    """Close every pair under all vertices that distinguish a member from the anchor."""
    n = len(out)
    full = (1 << n) - 1
    for a in range(n - 1):
        split = [(out[a] ^ out[x]) | (inc[a] ^ inc[x]) for x in range(n)]
        for b in range(a + 1, n):
            pending = 1 << b
            inside = pending | (1 << a)
            while pending and inside != full:
                bit = pending & -pending
                pending ^= bit
                new = split[bit.bit_length() - 1] & ~inside
                inside |= new
                pending |= new
            assert inside == full


def f81_family_check(q, d, steps, length=1):
    adj, H = f81_graph(q, d, steps, length)
    N, n = len(H), len(adj)
    size = list(map(len, H))
    core = sum(size)
    rev = [set() for _ in adj]
    for x, row in enumerate(adj):
        assert x not in row
        for y in row:
            rev[y].add(x)
    assert len(set(map(len, adj))) > 1 and len(set(map(len, rev))) > 1
    assert any(len(a) != len(b) for a, b in zip(adj, rev))
    out = [sum(1 << y for y in row) for row in adj]
    inc = [sum(1 << y for y in row) for row in rev]
    f81_prime(out, inc)
    girth = n + 1
    for a in range(n):
        depth = [-1] * n
        depth[a] = 0
        queue = [a]
        for x in queue:
            if a in adj[x]:
                girth = min(girth, depth[x] + 1)
            for y in adj[x]:
                if depth[y] < 0:
                    depth[y] = depth[x] + 1
                    queue.append(y)
        assert len(queue) == n
    assert girth == q + 1
    budget = N * lcm(*size)
    mass = [budget // (N * s) for s in size for _ in range(s)] + [0] * (n - core)
    assert sum(mass) == budget and gcd(*mass) == 1
    assert (len(set(mass[:core])) > 1) == (len(set(size)) > 1)
    assert lcm(*(F(v, budget).denominator for v in mass)) == budget
    assert budget - max(mass) + 1 >= core
    for x in range(n):
        row = mass[x] + q * sum(mass[y] for y in adj[x])
        col = mass[x] + q * sum(mass[y] for y in rev[x])
        if x < core:
            assert row == col == budget
        else:
            assert row == q * (d + 2) * (budget // N) > budget > col
            assert len(rev[x]) == 1
            assert col == q * mass[next(iter(rev[x]))]
    # A nonempty surviving set would admit a cycle of successive disjoint stars.
    keep = set(range(n))
    legal = [{y for y in adj[x] if adj[x].isdisjoint(adj[y])} for x in range(n)]
    while keep:
        new = {x for x in keep if not legal[x].isdisjoint(keep)}
        assert len(new) < len(keep)
        keep = new
    # Test the gap-sum obstructions for all possible sizes of a quotient.
    assert d * (q + 1) > N and gcd(N, d) == 1
    for r in range(1, (n - 1) // q + 1):
        L = q * r + 1
        assert 2 * r < L
        if 1 not in size:
            assert (d + 1) * L > N * r
        elif L > N:
            assert max(mass) * L > budget
        elif r < d:
            assert d * L > N * r
        else:
            assert r == d and d * L == N * r and d + 2 < N
    # Positive terms of the even-stopping certificates, with incoming walk counts.
    prev = [1] * n
    for _ in range(2 * q + 2):
        nxt = [sum(prev[y] for y in row) for row in rev]
        assert all(q * a > b > 0 for a, b in zip(nxt, prev))
        prev = nxt
    return adj, H


def check_comparisons():
    cases = 0
    for q in range(2, 8):
        for d in (2, 3):
            N = q * d + 1
            choices = [(2,) + (0,) * (N - 1), (1, 2) + (0,) * (N - 2)]
            if d == 2:
                choices.append((2,) + (1,) * (N - 1))
            for steps in choices:
                f81_family_check(q, d, steps)
                cases += 1
        for steps, length in [((9,) + (0,) * (2 * q), 2),
                              ((1, 1) + (0,) * (2 * q - 1), 3)]:
            f81_family_check(q, 2, steps, length)
            cases += 1
    print("Prime comparison families:", cases)
# B. Two independent constructions and the bordered real-zero measurement.


def b81_graph(n, edges):
    rows = [set() for _ in range(n)]
    for i, j in edges:
        assert i != j and i not in rows[j]
        rows[i].add(j)
    return rows


def b81_transpose(rows):
    return b81_graph(len(rows), ((j, i) for i, row in enumerate(rows) for j in row))


def b81_audit(rows, q):
    # A breadth-first search from every label certifies both strength and girth.
    n = len(rows)
    girth = n + 1
    for i in range(n):
        level = {i}
        reached = {i}
        distance = 0
        while level:
            distance += 1
            targets = set().union(*(rows[j] for j in level))
            if i in targets:
                girth = min(girth, distance)
            level = targets - reached
            reached.update(level)
        assert len(reached) == n
    assert q < girth <= n
    return girth


def b81_saddle(rows, q, x, p, total):
    assert sum(x) == sum(p) == total and min(x + p) >= 0
    rev = b81_transpose(rows)
    assert min(x[i] + q * sum(x[j] for j in row) for i, row in enumerate(rows)) == 1
    assert max(p[i] + q * sum(p[j] for j in row) for i, row in enumerate(rev)) == 1


def b81_cycles(rows):
    # Full simple directed cycle inventory on labelled supports, up to rotation.
    found = {}
    def visit(root, i, used):
        for j in rows[i]:
            if j == root:
                found[used] = found.get(used, 0) + 1
            elif j > root and not (used >> j & 1):
                visit(root, j, used | (1 << j))
    for root in range(len(rows)):
        visit(root, root, 1 << root)
    return found


def b81_pencil(rows, alpha, beta, twins=False):
    n = len(rows)
    matrix = [[0] * n for _ in rows]
    for i, row in enumerate(rows):
        matrix[i][i] = 13 + (11 * i + 1) % 19
        for j in row:
            a, b = sorted((i, j))
            # In the one-edge construction give u,v identical edge weights
            # whenever they have a common neighbor in the first path.
            if twins and a == 1 and (b in rows[0] or 0 in rows[b]):
                a = 0
            weight = 1 + (a + 2 * b) % 7
            matrix[i][j] = alpha * weight
            matrix[j][i] = beta * weight
    return s81_det(matrix)


def b81_edge_pair(q, k, forward):
    # Vertex order u, v, a_1,...,a_l, b_1,...,b_l, then remaining layer vertices.
    l = 2 * q - 1
    a = list(range(2, 2 + l))
    b = list(range(2 + l, 2 + 2 * l))
    n0 = 2 + 2 * l
    layers = [[b[1]], list(range(n0, n0 + k)), [n0 + k], [n0 + k + 1]]
    cell = sum(layers, [])
    edges = [(1, 0) if forward else (0, 1)]
    edges.extend(zip(a, a[1:]))
    edges.extend([(0, a[0]), (1, a[0]), (a[-1], 0), (a[-1], 1)])
    edges.extend(zip(b[2:], b[3:]))
    edges.extend([(0, b[0]), (b[-1], 0)])
    edges.extend((b[0], j) for j in cell)
    edges.extend((j, b[2]) for j in cell)
    for i, earlier in enumerate(layers):
        edges.extend((j, t) for j in earlier for later in layers[i + 1:] for t in later)
    rows = b81_graph(n0 + k + 2, edges)
    assert b81_audit(rows, q) == 2 * q
    assert k + 2 in set(map(len, b81_transpose(rows))) and k + 2 not in set(map(len, rows))
    f = [F(1, q + 1) * (1 - F(-1, q) ** i) for i in range(l + 1)]
    d = f[-1]
    power = q ** (l + 1)
    y = (2 * power * d - 1) / (2 * power - 1)
    assert F(1, q + 1) < y < d < 1
    c = [(1 - y) / (2 * q)]
    while len(c) < l:
        c.append((1 - c[-1]) / q)
    t_minus = 2 * sum(f)
    t_plus = y + 2 * sum(c)
    assert t_minus - t_plus == d - y + d * y > 0
    if forward:
        x, p = [y, 0] + c + c, [y, 0] + c[::-1] + c[::-1]
        total = t_plus
    else:
        x = [d, 0] + f[1:] + f[:-1]
        p = [0, d] + f[:-1][::-1] + f[1:][::-1]
        total = t_minus
    for vec in (x, p):
        vec.extend([0] * (k + 2))
        vec[-1], vec[b[1]] = vec[b[1]], 0
    b81_saddle(rows, q, x, p, total)
    return rows, total


def b81_jet(rows, q, weights):
    # The numerator of (B6) is det(I+qXA+Xa 1^T)-det(I+qXA).
    # On two supported variables det(I+qXA)=1 because digons are forbidden.
    coeffs = {}
    for i, row in enumerate(rows):
        for j in range(i + 1, len(rows)):
            u, v = weights[i], weights[j]
            value = s81_det([[1 + u, u + q * (j in row)],
                             [v + q * (i in rows[j]), 1 + v]]) - 1 - u - v
            assert value == -q * (v * (j in row) + u * (i in rows[j]))
            coeffs[i, j] = value
    return coeffs


def b81_read(rows, q, alphabet, scalar=False):
    n = len(rows)
    r = 0
    while alphabet ** r < n:
        r += 1
    words = [tuple(1 + i // alphabet ** t % alphabet for t in range(r)) for i in range(n)]
    probes = [b81_jet(rows, q, a) for a in zip(*words)]
    decoded = [set() for _ in rows]
    for i, j in probes[0]:
        head = tuple(-probe[i, j] // q for probe in probes)
        if any(head):
            u = words.index(head)
            assert u in (i, j)
            decoded[i + j - u].add(u)
    assert rows == decoded
    if scalar:
        coeffs = b81_jet(rows, q, list(range(1, n + 1)))
        z = [(n + 1) ** (1 << (i + 1)) for i in range(n)]
        code = sum(-v * z[i] * z[j] for (i, j), v in coeffs.items()) // q
        for i, j in coeffs:
            assert code // (z[i] * z[j]) % (n + 1) == (
                (j + 1) * (j in rows[i]) + (i + 1) * (i in rows[j]))


def b81_prime(rows):
    # The least module on any pair must contain every outside distinguisher.
    n = len(rows)
    r = [sum(1 << j for j in row) for row in rows]
    s = [sum(1 << j for j in row) for row in b81_transpose(rows)]
    assert len(set(map(len, rows))) > 1 and len(set(map(int.bit_count, s))) > 1
    assert any(a.bit_count() != b.bit_count() for a, b in zip(r, s))
    full = (1 << n) - 1
    for i in range(n):
        split = [(r[i] ^ r[j]) | (s[i] ^ s[j]) for j in range(n)]
        for j in range(i + 1, n):
            todo = 1 << j
            seen = 1 << i
            while todo:
                bit = todo & -todo
                seen |= bit
                todo = (todo | split[bit.bit_length() - 1]) & ~seen
            assert seen == full


def b81_bouquet(q, m, mask):
    g = q + 1
    edges, bridges = [], []
    x = [0]
    for j in range(m + 1):
        k = 1 + (1 << j)
        c = list(range(len(x), len(x) + g))
        leaves = list(range(c[-1] + 1, c[-1] + 1 + g * k))
        piece = [(c[0], leaves[1]), (leaves[0], 0), (leaves[g], 0), (0, c[0]), (0, c[1])]
        for circle in (c, leaves):
            piece.extend(zip(circle, circle[1:] + circle[:1]))
        piece.extend((t, c[(i + h) % g]) for i, t in enumerate(leaves) for h in (0, 1))
        flip = mask >> j & 1
        bridges.append((c[0], leaves[1]))
        edges.extend((b, a) if flip else (a, b) for a, b in piece)
        x.extend([F(1 - flip, g)] * g + [F(flip, g)] * (g * k))
    rows = b81_graph(len(x), edges)
    assert b81_audit(rows, q) == g
    b81_saddle(rows, q, x, x, m + 1 + mask)
    for j, (i, t) in enumerate(bridges):
        digit = (t + 1) * (t in rows[i]) + (i + 1) * (i in rows[t])
        assert (2 * digit < i + t + 2) == bool(mask >> j & 1)
    return rows


def check_blindness():
    pairs = patterns = 0
    for q in range(2, 13):
        for k in (2, 3, q + 3):
            a, t_plus = b81_edge_pair(q, k, True)
            b, t_minus = b81_edge_pair(q, k, False)
            assert t_plus < t_minus and b81_cycles(a) == b81_cycles(b)
            assert sum(len(u ^ v) for u, v in zip(a, b)) == 2
            for alpha, beta in ((q, 0), (2, -3)):
                assert b81_pencil(a, alpha, beta, True) == b81_pencil(b, alpha, beta, True)
            tied = [1, 1] + list(range(2, len(a)))
            assert b81_jet(a, q, tied) == b81_jet(b, q, tied)
            for rows in (a, b):
                for alphabet in (2, 3, len(rows)):
                    b81_read(rows, q, alphabet, scalar=(len(rows) == 12 and alphabet == 2))
            pairs += 1
    for q in range(2, 8):
        for m in (1, 2):
            reference = None
            for mask in range(1 << (m + 1)):
                rows = b81_bouquet(q, m, mask)
                data = b81_cycles(rows)
                if reference is None:
                    reference = data
                    first = rows
                    if len(rows) <= 60:
                        b81_prime(rows)
                assert data == reference
                if len(rows) <= 45:
                    assert b81_pencil(rows, 2, -3) == b81_pencil(first, 2, -3)
                    b81_prime(rows)
                if mask < 1 << m:
                    assert (mask ^ ((1 << (m + 1)) - 1)) >= 1 << m
                patterns += 1
    print("B | single-edge pairs", pairs, "bouquet orientations", patterns)
# A and O. Independent tests of support, signs, circles and substitution.
def circle_matrix(g, d=1):
    return [[int(1 <= (j - i) % g <= d) for j in range(g)] for i in range(g)]


def shifted(mat, t):
    return [[a + t for a in row] for row in mat]


def boundary(mat):
    d = s81_det(mat)
    u = s81_det(shifted(mat, 1)) - d
    assert s81_det(shifted(mat, -2)) == d - 2 * u
    return d, u


def compose(C, pair):
    mat = [[int(i == j) * d + u * c for j, c in enumerate(row)]
           for i, (row, (d, u)) in enumerate(zip(C, pair))]
    update = [[a + pair[i][1] for a in row] for i, row in enumerate(mat)]
    return s81_det(mat), s81_det(update) - s81_det(mat)


def join(C, blocks):
    labels = [(i, j) for i, b in enumerate(blocks) for j in range(len(b))]
    return [[blocks[i][x][y] if i == j else C[i][j] for j, y in labels]
            for i, x in labels]


def scale(mat, c):
    return [[c * x for x in row] for row in mat]


def principal_pair(mat, bits):
    # The coefficient of the diagonal monomial with support bits.
    keep = [i for i in range(len(mat)) if not bits >> i & 1]
    return boundary(s81_minor(mat, keep))


def check_operad():
    num = coefficients = singular = 0
    for q in range(2, 9):
        g = q + 1
        outer = circle_matrix(g)
        H = [circle_matrix(g), [[0, 1], [0, 0]]] + [[[0]]] * (g - 2)
        adj = join(outer, H)
        for c in (q, -1):
            C = scale(outer, c)
            for t in (0, 1, -c, c + 1):
                z = [t + int(t == 1) * j for j in range(g)]
                blocks = [s81_pencil(h, z[:len(h)], c) for h in H]
                pairs = [boundary(block) for block in blocks]
                d, u = pairs[0]
                assert d == prod(z) - (-c) ** g
                assert u == sum((-c) ** j * prod(z[(i + k) % g] for k in range(j + 1, g))
                                for i in range(g) for j in range(g))
                expected = compose(C, pairs)
                assert expected[0] == prod(p[0] for p in pairs) - (-c) ** g * prod(
                    p[1] for p in pairs)
                assert expected == boundary(join(C, blocks))
                singular += int(any(d0 == 0 for d0, _ in pairs))
                # Nest this parent in an interval with d=2.
                G = scale(circle_matrix(2 * q + 1, 2), c)
                other = [[[1 + i]] for i in range(2 * q)]
                assert compose(G, [expected] + [boundary(b) for b in other]) == boundary(
                    join(G, [join(C, blocks)] + other))
                num += 1
            if q <= 4:
                local = [[principal_pair(scale(h, c), r) for r in range(1 << len(h))]
                         for h in H]
                ds, us = {}, {}
                full = scale(adj, c)
                for masks in product(*(range(len(b)) for b in local)):
                    bits = shift = 0
                    for mask, h in zip(masks, H):
                        bits |= mask << shift
                        shift += len(h)
                    val = compose(C, [b[r] for b, r in zip(local, masks)])
                    assert val == principal_pair(full, bits)
                    for field, coord in zip((ds, us), val):
                        if coord:
                            field[bits] = coord
                    coefficients += 1
                # For every listed order, exhibit large and small radii
                # and verify strict dominance in the flipped polydisc.
                for field in (ds, us):
                    R = sum(map(abs, field.values())) + 1
                    for a, v in field.items():
                        assert abs(v) * R ** len(full) > sum(
                            abs(w) * R ** (len(full) - (a ^ b).bit_count())
                            for b, w in field.items() if a != b)
            # A singular child with nonzero boundary coefficient.
            assert boundary(s81_pencil(outer, [-c] * g, c)) == (0, g * g * (-c) ** (g - 1))
            assert boundary([[0, c], [0, 0]]) == (0, -c)
            assert boundary([[0, 0], [0, 0]]) == (0, 0)
            # The symbol of the two-vertex directed arc.
            assert s81_delta(shifted([[0, 2 * c], [0, 0]], -c), 0, 1) == -c * c
    assert singular
    print("O | nested evaluations, singular cases, full coefficient pairs:", num,
          singular, coefficients)


def poly_convolve(a, b):
    result = {}
    for i, x in a.items():
        for j, y in b.items():
            k = tuple(u + v for u, v in zip(i, j))
            result[k] = result.get(k, 0) + x * y
    return {k: val for k, val in result.items() if val}


def check_amoebas():
    # Rational radii, Laurent moments. Independently use the multinomial
    # square of the marked linear model, also valid for a cycle binomial.
    count = 0
    for weights in ((1, 1), (1, 2), (1, 1, 1), (2, 3, 5), (2, 1, 8)):
        n = len(weights) - 1
        zero = (0,) * n
        f = {tuple(int(i == j) for j in range(n)): w
             for i, w in enumerate(weights)}
        C = sum(weights)
        star = {tuple(-v for v in key): w for key, w in f.items()}
        T = {key: -v for key, v in poly_convolve(f, star).items()}
        T[zero] += C * C
        t = {zero: 1}
        partial = F(0)
        for k in range(1, 15):
            t = poly_convolve(t, T)
            ct = F(t[zero], C ** (2 * k))
            assert 0 <= ct <= 1
            independent = 0
            for h in range(k + 1):
                square = 0
                for a in range(h + 1):
                    for b in range(h - a + 1 if n == 2 else 1):
                        amp = comb(h, a) * comb(h - a, b) * weights[0] ** a
                        amp *= weights[1] ** (h - a - b) * weights[-1] ** b
                        square += amp * amp
                independent += (-1) ** h * comb(k, h) * C ** (2 * (k - h)) * square
            assert independent == t[zero]
            partial += ct / (2 * k)
            count += 1
        # On a closed exterior chamber N=log(maximum). Bound log(C/max)
        # on both sides by geometric-series arithmetic. Use s=1/2 in A3.
        M = max(weights)
        if 2 * M >= C:
            r = F(C - M, C + M)
            lower = sum(2 * r ** (2 * j + 1) / (2 * j + 1) for j in range(22))
            upper = lower + 2 * r ** 45 / (45 * (1 - r * r))
            assert partial <= upper and lower >= partial
            assert (upper - partial) ** 4 * 14 <= (2 ** (n + 1)) ** 4 * F(C, M) ** 2
    # The phase test for 1+z+w at exact unit directions, including
    # collinearity and a simultaneous-zero slice of (1+z)(1+w).
    unit = [(1, 0), (-1, 0), (0, 1), (0, -1), (F(3, 5), F(4, 5)),
            (F(-3, 5), F(-4, 5))]
    phases = 0
    for (a, b), (c, d), r in product(unit, unit, (F(1, 2), F(1), F(2), F(5, 3))):
        assert a * a + b * b == c * c + d * d == 1
        for factored in (False, True):
            A, B = 1 + r * a, r * b
            C, D = (A * c - B * d, A * d + B * c) if factored else (c, d)
            ok = (not any((A, B, C, D))) or (B * C == A * D and A * C + B * D < 0)
            s = -A / C if C else (-B / D if D else F(1))
            assert ok == (s > 0 and A + s * C == B + s * D == 0)
            phases += 1
    # Independent shared-root bouquet cycles and their signed shell.
    for q in range(2, 10):
        h = q + 1
        paths = [list(range(1, h)), list(range(h, 2 * h))]
        edges = []
        for path in paths:
            edges.extend(zip([0] + path, path + [0]))
        rows = b81_graph(2 * h, edges)
        assert b81_audit(rows, q) == h
        assert sorted(key.bit_count() for key in b81_cycles(rows)) == [h, h + 1]
        z = list(range(2, 2 + len(rows)))
        A = [[int(j in row) for j in range(len(rows))] for row in rows]
        for c in (q, -1):
            assert s81_det(s81_pencil(A, z, c)) == prod(z) - sum(
                (-c) ** (len(path) + 1) * prod(z[j] for j in paths[1 - i])
                for i, path in enumerate(paths))
            # A zero on either binomial face, signs included.
            assert s81_det(s81_pencil(circle_matrix(h), [-c] * h, c)) == 0
    print("A | exact Laurent moments, rational phase slices, bouquets:", count, phases, 8)


# G. Signed residues, companion traces, principal subresultants.
def trim(a):
    a = [F(x) for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def pmul(a, b):
    if not a or not b:
        return []
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i + j] += v * w
    return trim(out)


def preduce(a, b):
    a, b = trim(a), trim(b)
    assert b
    while len(a) >= len(b):
        ratio = a[-1] / b[-1]
        delta = len(a) - len(b)
        for j, v in enumerate(b):
            a[delta + j] -= ratio * v
        a = trim(a)
    return a


def fdet(a):
    rows = [[F(z) for z in row] for row in a]
    ans = F(1)
    for i in range(len(a)):
        k = next((k for k in range(i, len(a)) if rows[k][i]), None)
        if k is None:
            return F(0)
        if k != i:
            rows[k], rows[i] = rows[i], rows[k]
            ans = -ans
        p = rows[i][i]
        ans *= p
        for row in rows[i + 1:]:
            r = row[i] / p
            for j in range(i, len(a)):
                row[j] -= r * rows[i][j]
    return ans


def sign(x):
    return int(x > 0) - int(x < 0)


def inertia(a):
    A = [[F(z) for z in row] for row in a]
    sig = rank = 0
    while A:
        n = len(A)
        assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n))
        pos = next((i for i in range(n) if A[i][i]), None)
        if pos is None:
            pair = next(((i, j) for i, j in combinations(range(n), 2) if A[i][j]), None)
            if pair is None:
                break
            i, j = pair
            for k in range(n):
                A[i][k] += A[j][k]
            for k in range(n):
                A[k][i] += A[k][j]
            continue
        pivot = A[pos][pos]
        sig += sign(pivot)
        rank += 1
        r = [i for i in range(n) if i != pos]
        A = [[A[i][j] - A[i][pos] * A[pos][j] / pivot for j in r] for i in r]
    return sig, rank


def hermite(p, g):
    # Trace of multiplication by t^j g using only univariate remainders.
    m = len(p) - 1
    u, coeff = preduce(g, p), []
    for _ in range(3 * m - 2):
        coeff.append(u + [F(0)] * (m - len(u)))
        u = preduce([0] + u, p)
    tr = [sum(coeff[h + j][j] for j in range(m)) for h in range(2 * m - 1)]
    return [[tr[i + j] for j in range(m)] for i in range(m)]


def verify_query(p, g, want):
    # Here p is square-free. A common factor in the signed remainder
    # list cancels from variations at infinity by a uniform sign change.
    m = len(p) - 1
    H = hermite(p, g)
    assert inertia(H)[0] == want
    Q = preduce(pmul([j * p[j] for j in range(1, m + 1)], g), p)
    for k in range(1, m + 1):
        cols = [[0] * j + h + [0] * (m + k) for h, end in ((Q, k), (p, k - 1))
                for j in range(end)]
        mat = [[v[j] for v in cols] for j in range(m - k, m + k - 1)]
        assert fdet([r[:k] for r in H[:k]]) == (-1) ** (k * (k - 1) // 2) * fdet(mat)
    seq = [p]
    rem = Q
    while rem:
        seq.append(rem)
        rem = [-a for a in preduce(seq[-2], seq[-1])]
    def variations(side):
        s = [sign(v[-1]) * side ** (len(v) - 1) for v in seq]
        return sum(a != b for a, b in zip(s, s[1:]))
    assert variations(-1) - variations(1) == want


def check_game():
    checks = 0
    for roots in ([-2, 0, 1], [-1, 1], [0], [-3, -1, 0, 1, 2], [F(-1, 3), F(2, 5)]):
        p = [1]
        for x in roots:
            p = pmul(p, [-x, 1])
        for poly in (p, pmul(p, [1, 0, 1])):
            for g in ([], [1], [0, 1], [0, 0, 1], [-1, 1], [1, 2, -3], [2, -1, 5, 3]):
                want = sum(sign(sum(v * x ** i for i, v in enumerate(g))) for x in roots)
                verify_query(poly, g, want)
                checks += 1
    for q in range(2, 9):
        for n in (q + 1, q + 2):
            A = circle_matrix(n)
            M = s81_pencil(A, [1] * n, q)
            assert s81_det(M) % q == 1
            p = [F(1, n)] * n
            slack = [1 - sum(p[i] * M[i][j] for i in range(n)) for j in range(n)]
            assert all(s == F(n - 1 - q, n) for s in slack)
            assert sum(s > 0 for s in p + slack) == n * (1 + int(n > q + 1))
            # Objective of the closed chamber and scaling of the optimal dual.
            assert sum(F(1, q + 1) for _ in p) * max(1 - s for s in slack) == 1
            for w in (p, [F(int(i == 0)) for i in range(n)],
                      [F(2 * i + 2, n * (n + 1)) for i in range(n)]):
                scores = [sum(a * b for a, b in zip(row, w)) for row in M]
                f = [1]
                for x in scores:
                    f = pmul(f, [-x, 1])
                rank = inertia(hermite(f, [1]))[1]
                assert rank == len(set(scores))
                for h in (0, 1, min(scores)):
                    sig = inertia(hermite(f, [-h, 1]))[0]
                    assert sig == sum(sign(x - h) for x in set(scores))
                    assert (sig < rank) == (min(scores) <= h)
                    checks += 1
                val = sum(u * (v - 2) for u, v in zip(p, scores))
                assert val + sum(a * b for a, b in zip(w, slack)) == -1
                # Evaluate the squared lift off its constraint set as well.
                y = list(range(n))
                z = list(reversed(y))
                lifted = sum(p[i] * (scores[i] - 2 - y[i] ** 2)
                             + slack[i] * (w[i] - z[i] ** 2) for i in range(n))
                assert lifted + sum(a * b * b for a, b in zip(p + slack, y + z)) == -1
            # Full-rank and singular positive semidefinite block elimination.
            assert inertia([[1, -1], [-1, 1]]) == (1, 1)
            assert inertia([[0, 1], [1, q]]) == (0, 2)
            assert inertia([[0, 0], [0, q]]) == (1, 1)
            h = [[q + 2, -1, 2], [-1, q, 1], [2, 1, q - 1]]
            k = [[F(h[i][j]) - F(h[i][0] * h[0][j], h[0][0])
                  for j in (1, 2)] for i in (1, 2)]
            assert inertia(h) == tuple(1 + a for a in inertia(k))
    print("G | signed subresultant queries and score signature tests:", checks)


# C and F. Verify the successful metrics and all-support obstructions.
def walk_returns(rows, h):
    result = []
    for i in range(len(rows)):
        layer = {i: 1}
        for _ in range(h):
            nxt = {}
            for x, v in layer.items():
                for y in rows[x]:
                    nxt[y] = nxt.get(y, 0) + v
            layer = nxt
        result.append(layer.get(i, 0))
    return result


def winding_threshold(g):
    # The ordered roots of 2*T_g(Y/2) are 2*cos((2k+1)pi/(2g)).
    # Largest root Y gives squared mark 4-Y^2 at angle pi/(2g).
    # Verify exactly that multiplying its radius by g saturates the wall.
    a, b = [2], [0, 1]
    for _ in range(1, g):
        c = [0] + b
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    assert len(b) == g + 1 and b[-1] == 1
    assert inertia(hermite(b, [1])) == (g, g)
    assert inertia(hermite(b, [4 * (g * g - 1), 0, -g * g])) == (g, g)
    return F(1, g)


def check_criteria():
    # Three-form ambient sharpness in C.1, by exact point-line distances.
    vertices = [(4, 0), (-4, 4), (-4, -4)]
    assert all(2 * a + b + c == 0 for a, b, c in zip(*vertices))
    for (a, b), (c, d) in combinations(vertices, 2):
        assert (a * d - b * c) ** 2 > (a - c) ** 2 + (b - d) ** 2
    count = 0
    for q in range(2, 10):
        g, N = q + 1, 2 * q + 1
        eta = winding_threshold(g)
        outer = [{(i + 1) % N, (i + 2) % N} for i in range(N)]
        cyc = b81_cycles(outer)
        assert all(v == 1 for mask, v in cyc.items() if mask.bit_count() == g)
        shortest = [mask for mask in cyc if mask.bit_count() == g]
        assert len(shortest) == N
        incidence = [sum((mask >> j & 1) * (mask & 1) for mask in shortest)
                     for j in range(N)]
        for j in range(1, N):
            gap = (j * g) % N
            assert 1 <= incidence[j] == max(0, g - gap) + max(0, g - N + gap) <= q
        assert incidence[1] == 1
        for a in (9, 10, 0):
            steps = [a] + [0] * (N - 1) if a else [1, 1] + [0] * (N - 2)
            rows, blocks = f81_family_check(q, 2, steps, 1 + q % 5)
            core = sum(map(len, blocks))
            internal = [{j for j in row if j < core} for row in rows[:core]]
            degree = list(map(len, internal))
            returns = walk_returns(internal, g)
            mass = [F(1, len(h)) for h in blocks for _ in h]
            assert sum(mass) == N
            expected = []
            for i, h in enumerate(blocks):
                local = comb(steps[i] + q - 1, q) if steps[i] else 0
                lifted = sum(prod(len(blocks[j]) for j in range(N) if j != i and mask >> j & 1)
                             for mask in shortest if mask >> i & 1)
                expected.extend([local + lifted] * len(h))
            assert returns == expected
            if a:
                m = F(q, (q - 1) * a)
                ell = m * (q - 2) * a
                assert ell ** 2 < 4 * (1 + q * a) * (1 + ell ** 2)
                assert comb(a + q - 1, q) > q * q * a
                assert min(returns[i] for i in blocks[0]) > max(returns[len(blocks[0]):])
                assert min(mass[i] for i in blocks[0]) < min(mass[len(blocks[0]):])
                assert set(degree) == {2, 2 + a, 2 + q * a}
                X = ((F(1), F(0)), (F(0), 1 + m + ell ** 2))
                Y = ((F(1 + q * a), ell / 2), (ell / 2, 1 + ell ** 2))
                assert fdet(X) > 0 and fdet(Y) > 0
                frame = [(1, d - 2 - a) for d in degree]
                def quadratic(form, v):
                    return sum(form[i][j] * v[i] * v[j] for i in range(2) for j in range(2))
                denom = [quadratic(Y, v) for v in frame]
                assert [quadratic(X, v) / z for v, z in zip(frame, denom)] == mass
                # Directly assemble and pair every matrix in C1.
                weighted = [[F(1, z), F(v[1], z), F(v[1] ** 2, z)]
                            for v, z in zip(frame, denom)]
                total = list(map(sum, zip(*weighted)))
                for j in range(len(rows)):
                    b = [sum((int(i == j) + q * int(j in rows[i])) * r[k]
                             for i, r in enumerate(weighted)) - total[k] for k in range(3)]
                    pairing = X[0][0] * b[0] + 2 * X[0][1] * b[1] + X[1][1] * b[2]
                    assert pairing <= 0 and (pairing == 0) == (j < core)
            else:
                assert set(returns[:2 * g]) == {2 * g} and min(returns[2 * g:]) > 2 * g
                assert [eta if r == 2 * g else F(1) for r in returns] == mass
                labels = [blocks[j][0] for j in (-1, -2, 2)]
                assert [degree[i] for i in labels] == [2 + 2 * q, 2 + q, 2]
                assert all(len(rows[i]) == degree[i] and mass[i] == 1 for i in labels)
                assert s81_det([[1, degree[i], degree[i] ** 2] for i in labels]) != 0
            # Test all original columns, the exact G4 rank and the loss from
            # deleting any individual core edge at the forced optimum.
            slack = [N - sum((int(i == j) + q * (j in rows[i])) * w
                             for i, w in enumerate(mass)) for j in range(len(rows))]
            assert all(s == 0 for s in slack[:core]) and min(slack[core:]) > 0
            assert core + sum(s > 0 for s in slack) == len(rows)
            for i, row in enumerate(internal):
                assert mass[i] + q * sum(mass[j] for j in row) == N
                assert all(N - q * mass[j] < N for j in row)
            count += 1
    print("C/F | independent degree, winding and separation instances:", count)


# S. Cycle packing and retained single-root edges.
def check_markings():
    cases = 0
    for q in range(2, 13):
        g = q + 1
        for d in range(1, 10):
            n = q * d + 1
            r, blanks = divmod(n, g)
            assert (r == 1) == (d <= 2) and (r <= 2) == (d <= 3)
            slots = []
            for row in range(g):
                slots.extend(range(r))
                if row < blanks:
                    slots.append(-1)
            assert len(slots) == n
            for label in range(r):
                cycle = [i for i, v in enumerate(slots) if v == label]
                assert len(cycle) == g
                assert all(1 <= (b - a) % n <= d
                           for a, b in zip(cycle, cycle[1:] + cycle[:1]))
            path = list(range(1, n))
            assert all(1 <= (j - i) % n <= d
                       for i, j in zip(path, path[1:] + path[:1])) == (d >= 2)
            cases += 1
        for m in range(1, 5):
            assert (g ** (m - 1) < 3) == (m == 1)
            # A spanning tour of all nonempty outer slots after one deletion.
            blocks = [g ** (m - 1) - 1] + [g ** (m - 1)] * (g - 1)
            assert (min(blocks) > 0) == (m > 1)
            assert sum(blocks) + 1 == g ** m
            cases += 1
    print("S | cycle packing and fixed-root cases:", cases)


# A. Pivot identities, including indefinite Hermitian couplings.
def check_pivots():
    count = 0
    for q in range(2, 7):
        A = circle_matrix(q + 1)
        matrices = (scale(A, q), [[A[i][j] + A[j][i] for j in range(len(A))]
                                   for i in range(len(A))])
        for kind, B in enumerate(matrices):
            n = len(B)
            for mask in range(1 << n):
                U = [i for i in range(n) if mask >> i & 1]
                T = [i for i in range(n) if not mask >> i & 1]
                k = len(U)
                minor = s81_minor(B, U)
                det = s81_det(minor)
                if not det:
                    continue
                # Independent inverse by cofactors and direct matrix assembly.
                inv = [[F((-1) ** (i + j) * s81_det(
                    [[minor[a][b] for b in range(k) if b != i] for a in range(k) if a != j]),
                    det) for j in range(k)] for i in range(k)]
                P = [[F(0) for _ in B] for _ in B]
                for i, u in enumerate(U):
                    for j, v in enumerate(U):
                        P[u][v] = inv[i][j]
                    for t in T:
                        P[u][t] = -sum(inv[i][j] * B[v][t] for j, v in enumerate(U))
                        P[t][u] = sum(B[t][v] * inv[j][i] for j, v in enumerate(U))
                for s in T:
                    for t in T:
                        P[s][t] = B[s][t] - sum(P[s][u] * B[u][t] for u in U)
                E = [1 if i in U else -1 for i in range(n)]
                z = [F(i + 2, 2) * (-1) ** i for i in range(n)]
                orig = fdet(s81_pencil(B, z, 1))
                flipped = [[int(i == j) + z[i] ** E[i] * P[i][j] for j in range(n)]
                           for i in range(n)]
                assert orig == det * fdet(flipped) * prod(z[i] for i in T)
                if kind:
                    H = [[E[i] * x for x in row] for i, row in enumerate(P)]
                    # An inner polydisc and the two limiting boundary inequalities.
                    r = 1 + max(sum(abs(x) for x in row) for row in H)
                    for c in (-1, 1):
                        assert inertia(s81_pencil(H, [r] * n, c)) == (n, n)
                    assert any(inertia(s81_pencil(H, [F(0)] * n, c))[0] < n
                               for c in (-1, 1))
                count += 1
        t = F(2, 3)
        assert t < 1 and 2 * t + t ** 2 == F(16, 9) > 1
    print("A | principal pivot and Hermitian chamber cases:", count)


if __name__ == "__main__":
    audit_source()
    check_stability()
    check_markings()
    s81_signed_rayleigh()
    check_amoebas()
    check_pivots()
    check_operad()
    check_game()
    check_criteria()
    check_comparisons()
    check_blindness()
    audit_source()
    print("PASS | all exact checks completed")
