#!/usr/bin/env python3
"""Pillar 6. Deterministic exact checks, with no input, caches or dependencies.

Use Python 3 on Linux, with -B -W error. All algebra is integral, including
primitive sparse elimination for ranks over Q. These tests are finite.
"""
import resource
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod


if not __debug__:
    raise RuntimeError("Run the verifier without optimization so assertions are enabled.")


def limit_memory():
    # Proactively cap the whole address space as well as checking peak RSS.
    old, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = 560_000_000
    if old == resource.RLIM_INFINITY or old > cap:
        resource.setrlimit(resource.RLIMIT_AS, (cap, hard))


# Positive cochains, prime obstructions and strict separations.


def pc_prime(n, edges):
    """Close every pair under outside vertices distinguishing two members."""
    out, inc = [0] * n, [0] * n
    for a, b in edges:
        out[a] |= 1 << b
        inc[b] |= 1 << a
    for a, b in combinations(range(n), 2):
        known, todo = (1 << a) | (1 << b), 1 << b
        while todo:
            bit = todo & -todo
            todo ^= bit
            i = bit.bit_length() - 1
            new = ((out[a] ^ out[i]) | (inc[a] ^ inc[i])) & ~known
            todo |= new
            known |= new
        if known != (1 << n) - 1:
            return False
    return True


def pc_strong(n, edges):
    for arcs in (edges, {(b, a) for a, b in edges}):
        reached, stack = {0}, [0]
        while stack:
            a = stack.pop()
            for u, v in arcs:
                if u == a and v not in reached:
                    reached.add(v)
                    stack.append(v)
        if len(reached) != n:
            return False
    return True


def pc_arcs(p):
    return tuple(zip(p, p[1:]))


def pc_cells(n, edges, q):
    """Check girth, collect shortcuts, and list cycles at the first possible level."""
    adj = [tuple(sorted(v for u, v in edges if u == a)) for a in range(n)]
    paths = [(u, v) for u, v in sorted(edges)]
    assert all(u != v for u, v in edges)
    cells = set()
    for _ in range(2, q + 1):
        paths = [p + (v,) for p in paths for v in adj[p[-1]]]
        assert all(len(set(p)) == len(p) for p in paths)
        cells.update(p for p in paths if (p[0], p[-1]) in edges)
    cycles = [p for p in paths if (p[-1], p[0]) in edges and p[0] == min(p)]
    return cells, cycles


def pc_add(z, cells, p, sign=1):
    """Add a signed shortcut boundary to an integral arc chain."""
    assert p in cells
    for e in pc_arcs(p):
        z[e] += sign
    z[p[0], p[-1]] -= sign


def pc_cone(cycle, y, tails, rev, cells):
    """Telescope the gap cells in either orientation."""
    g = len(cycle)
    z = Counter()
    for i in tails:
        j = i
        p = [cycle[j]]
        while True:
            j = (j + 1) % g
            p.append(cycle[j])
            if j in tails:
                break
        p.append(y)
        pc_add(z, cells, tuple(reversed(p) if rev else p))
    closed = cycle + (cycle[0],)
    target = pc_arcs(closed[::-1] if rev else closed)
    assert {e: v for e, v in z.items() if v} == dict.fromkeys(target, 1)


def pc_first(cells):
    rel = {((p[0], p[1]), (p[0], p[-1])) for p in cells}
    while rel:
        sources = {a for a, _ in rel} - {b for _, b in rel}
        if not sources:
            return False
        rel = {(a, b) for a, b in rel if a not in sources}
    return True


def pc_minimum(q):
    g = q + 1
    cycle = tuple(range(g))
    tails = tuple(range(g - 3, g))
    base = {(i, (i + 1) % g) for i in cycle} | {(i, g) for i in tails}
    for strong in (False, True):
        arcs = base.copy()
        if strong:
            arcs.update({(g, g + 1), (g + 1, 0)})
        elif q == 2:
            arcs.add((g + 1, 0))  # distinguish the full cycle from a module
        n = 1 + max(max(e) for e in arcs)
        for rev in (False, True):
            edges = {(b, a) for a, b in arcs} if rev else arcs
            cells, cycles = pc_cells(n, edges, q)
            assert cycles and n == g + 1 + int(strong or q == 2)
            assert pc_prime(n, edges) and pc_strong(n, edges) == strong
            pc_cone(cycle, g, tails, rev, cells)
            assert pc_first(cells) == (not rev and (not strong or q == 2))


def pc_separation(q, triangles):
    g = q + 1
    y = (3 if triangles else 2) * g
    n = y + g
    length = {e: 1 for e in pc_arcs(tuple(range(y, n)) + (0,))}
    for i in range(g):
        j = (i + 1) % g
        a, h, b = g + i, g + j, 2 * g + i
        length.update({(i, j): 1, (i, a): 1, (i, h): 2, (a, y): 2})
        if triangles:
            length.update({(i, b): 3, (a, b): 1, (h, b): 1, (b, y): 1})
    edges = set(length)
    assert pc_prime(n, edges) and pc_strong(n, edges)
    cells, _ = pc_cells(n, edges, q)
    slack = {length[p[0], p[-1]] - sum(length[e] for e in pc_arcs(p))
             for p in cells}
    assert slack == ({0, 1} if triangles else {0})
    z = Counter()
    for i in range(g):
        j = (i + 1) % g
        a, h, b = g + i, g + j, 2 * g + i
        pc_add(z, cells, (i, j, h))
        if triangles:
            for p, sign in (((i, h, b), 1), ((i, a, b), -1),
                            ((h, b, y), -1), ((a, b, y), 1)):
                pc_add(z, cells, p, sign)
        else:
            # An ordinary GLMY diamond, with the common missing face canceled.
            assert (i, y) not in edges
            for middle, sign in ((h, 1), (a, -1)):
                for e in pc_arcs((i, middle, y)):
                    assert e in edges
                    z[e] += sign
    assert {e: v for e, v in z.items() if v} == {(i, (i + 1) % g): 1 for i in range(g)}


def pc_classification(g):
    """All strong attachments to a fixed g-cycle with two extra vertices.

    Label the outside edge y -> z when present. A successful lift has integer
    forward lengths with every q-step sum strictly below one circumference.
    """
    q, y, z = g - 1, g, g + 1
    unit = 8 * g
    period = g * unit

    def short(a, b):
        return 0 < (b - a) % period <= unit + 4

    contacts = []
    for colors in product(range(3), repeat=g):
        incoming = tuple(i for i, v in enumerate(colors) if v == 1)
        outgoing = tuple(i for i, v in enumerate(colors) if v == 2)
        if any((s - t) % g > 2 for t in incoming for s in outgoing):
            continue
        lifts = [i * unit + r for i in range(g) for r in range(-2, 3)
                 if all(short(t * unit, i * unit + r) for t in incoming)
                 and all(short(i * unit + r, s * unit) for s in outgoing)]
        contacts.append((incoming, outgoing, lifts))

    counts = [0, 0]
    for cross in (False, True):
        for (a, b, ly), (c, d, lz) in product(contacts, repeat=2):
            if not a or not d or (not cross and (not b or not c)):
                continue
            if cross and any(not 1 <= (s - t) % g <= 3 for t in a for s in d):
                continue
            edges = {(i, (i + 1) % g) for i in range(g)}
            for v, inc, out in ((y, a, b), (z, c, d)):
                edges.update((t, v) for t in inc)
                edges.update((v, s) for s in out)
            if cross:
                edges.add((y, z))
            cells, cycles = pc_cells(g + 2, edges, q)
            assert pc_strong(g + 2, edges)
            witness = None
            for cyc in cycles:
                for v in set(range(g + 2)) - set(cyc):
                    for rev in (False, True):
                        oriented = cyc[::-1] if rev else cyc
                        ix = [i for i, t in enumerate(oriented)
                              if ((v, t) if rev else (t, v)) in edges]
                        for i, j in combinations(ix, 2):
                            if 2 <= j - i <= g - 2:
                                witness = (oriented, v, (i, j), rev)
            choice = next(((u, v) for u in ly for v in lz if not cross or short(u, v)), None)
            assert (witness is None) == (choice is not None)
            counts[int(witness is not None)] += 1
            if witness is not None:
                pc_cone(*witness, cells)
            else:
                phase = [i * unit for i in range(g)] + list(choice)
                assert q * (unit + 4) < period
                alpha = {(u, v): (phase[v] - phase[u]) % period for u, v in edges}
                assert 0 < min(alpha.values()) <= max(alpha.values()) <= unit + 4
                assert all(sum(alpha[e] for e in pc_arcs(p)) == alpha[p[0], p[-1]]
                           for p in cells)
                sums = {}
                for u, m in edges:
                    for k, v in edges:
                        if m == k:
                            value = alpha[u, m] + alpha[m, v]
                            assert sums.setdefault((u, v), value) == value
    return tuple(counts)


def check_prime():
    for q in (2, 5, 6, 8):
        pc_minimum(q)
        for triangles in (False, True):
            pc_separation(q, triangles)
    print("Prime obstructions: 16 oriented examples and 8 strong strict separations.")
    counts = pc_classification(6)
    assert counts == (1056, 120)
    print("Two-vertex attachments (lift, cone):", counts)


# Factorized convolution checks and a separating pair of rational laws.


def wt_random_walk(q):
    """Use Cayley translation invariance. Never materialize the product graph."""
    h = 2 * q + 1
    n = 2**h - 1
    steps = {1, 6, 10} | {1 << j for j in range(2, h)}
    reachable = {0}
    for _ in range(q):
        reachable = {(x + s) % n for x in reachable for s in steps}
        assert 0 not in reachable
    differences = {(s - t) % n for s in steps for t in steps}
    assert steps - differences == {1} and 2 in differences

    k = 4 * q
    m = 2 * k**2 + 1
    parabola = {(i, i * i) for i in range(1, k + 1)}
    group_steps = parabola | {(a, 0) for a in range(m)} | {(0, a) for a in range(m)}
    # The horizontal axis minus the vertical one gives every pair independently.
    assert all((a, 0) in group_steps and (0, -a % m) in group_steps for a in range(m))
    loads = Counter(
        ((x + u) % m) * m + (y + v) % m
        for x, y in parabola for u, v in group_steps
    )
    assert sum(loads.values()) == k * len(group_steps)
    assert max(loads.values()) <= 4
    assert 1 in steps and 16 in steps and (0, 0) in group_steps
    shifts = [1 + 16 * i for i in range(q - 1)]
    base_loads = Counter((r + s) % n for r in shifts for s in steps)
    assert 0 not in base_loads and steps.isdisjoint(base_loads)
    # Off the first row, the exact loads factor as C_base * C_group / k.
    assert max(base_loads.values()) * max(loads.values()) <= k


def wt_markers(q):
    """Check the two certificates on the same strong prime digraph."""
    h = q + 1
    old = h * h
    n = old + h
    adj = [set() for _ in range(n)]
    for i in range(h):
        root = h * i
        next_root = h * ((i + 1) % h)
        for j in range(h):
            adj[root + j].update(range(next_root, next_root + h))
            adj[root + j].add(root + (j + 1) % h)
        adj[old + i] = {v for v in adj[root] if v < old}
        adj[root].add(old + (i + 1) % h)
    edges = {(u, v) for u in range(n) for v in adj[u]}
    assert pc_prime(n, edges) and pc_strong(n, edges)
    assert all(adj[u] & adj[v] for u, v in edges)
    for x in range(n):
        front = {x}
        for _ in range(q):
            front = {v for u in front for v in adj[u]}
            assert x not in front
    # A uniform law on old rows proves weighted CH, including marker columns.
    for y in range(n):
        assert int(y < old) + q * sum(y in adj[x] for x in range(old)) <= old
    # A column law separates all possible fractional packings at root 0.
    w = [h] * old + [0] * h
    w[:h] = [h * h] + [0] * (h - 1)
    w[h:2*h] = [h + 1] * h
    assert sum(w) - w[0] == h * (q * (q + 2) - q + 1)
    assert q * min(sum(w[y] for y in row) for row in adj) > sum(w) - w[0]


def check_weighted():
    for q in (5, 6, 7, 8):
        wt_random_walk(q)
    for q in (2, 5, 6, 7, 8):
        wt_markers(q)
    print("Weighted tests passed for 4 product walks and 5 prime marker graphs.")




def _ret_distances(adj):
    """All directed distances, with None for unreachable pairs."""
    rows = []
    for x in range(len(adj)):
        d = [None] * len(adj)
        d[x] = 0
        queue = deque([x])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if d[v] is None:
                    d[v] = 1 + d[u]
                    queue.append(v)
        rows.append(d)
    return rows


def _ret_births(adj, dist):
    return [min((1 + dist[v][x] for v in adj[x] if dist[v][x] is not None),
                default=None) for x in range(len(adj))]


def _ret_orbit(word):
    """Signed cyclic coinvariants over Q. A sign-reversing stabilizer gives zero."""
    n = len(word)
    if n == 1:
        return word, 1
    if any(word[i - 1] == word[i] for i in range(n)):
        return word, 0
    best, sign = word, 1
    for j in range(1, n):
        rotated = word[j:] + word[:j]
        parity = -1 if j * (n - 1) % 2 else 1
        if rotated == word and parity < 0:
            return word, 0
        if rotated < best:
            best, sign = rotated, parity
    return best, sign


def _ret_faces(word, cyclic):
    """Unaugmented alternating deletion in the chosen orbit bases."""
    column = {}
    if len(word) > 1:
        for i in range(len(word)):
            sub = word[:i] + word[i + 1:]
            coeff = (-1) ** i
            if cyclic:
                sub, orientation = _ret_orbit(sub)
                coeff *= orientation
            elif 0 < i < len(word) - 1 and word[i - 1] == word[i + 1]:
                coeff = 0
            if coeff:
                column[sub] = column.get(sub, 0) + coeff
    return {key: a for key, a in column.items() if a}


def _ret_bases(adj, L, root, through):
    """Enumerate by metric cost alone. Include the incoming differential."""
    dist = _ret_distances(adj)
    births = _ret_births(adj, dist)
    cyclic = root is None
    levels = [{} for _ in range(through + 2)]
    vertices = range(len(adj))

    def extend(word, cost, anchor):
        v = word[-1]
        back = dist[v][anchor]
        if back is None or cost + back > L:
            return
        if not cyclic:
            levels[len(word) - 1][word] = cost + back
        elif len(word) == 1:
            levels[0][word] = births[v]
        else:
            canonical, sign = _ret_orbit(word)
            if sign and word == canonical:
                levels[len(word) - 1][word] = cost + back
        if len(word) >= through + 2:
            return
        # In a cyclic prefix the last letter may equal the first one temporarily.
        for w in vertices:
            if w == v or w == root or (cyclic and w < anchor):
                continue
            step = dist[v][w]
            if step is not None and cost + step <= L:
                extend(word + (w,), cost + step, anchor)

    for v in vertices:
        if cyclic:
            if births[v] is not None and births[v] <= L:
                extend((v,), 0, v)
        elif v != root and dist[root][v] is not None:
            extend((v,), dist[root][v], root)
    return levels


def _ret_rank(columns):
    """Exact Q-rank by sparse fraction-free elimination and primitive reduction."""
    pivots = {}
    for col in columns:
        while col:
            i = max(col)
            if i not in pivots:
                pivots[i] = col
                break
            saved = pivots[i]
            a, b = col[i], saved[i]
            common = gcd(a, b)
            a, b = a // common, b // common
            if b != 1:
                col = {j: b * value for j, value in col.items()}
            for j, value in saved.items():
                col[j] = col.get(j, 0) - a * value
                if col[j] == 0:
                    del col[j]
            divisor = gcd(*col.values())
            if divisor > 1:
                col = {j: value // divisor for j, value in col.items()}
    return len(pivots)


def _ret_image(adj, L, root, through, from_level):
    """Ordinary ranks im H_p(from_level) -> H_p(L), including p=0."""
    a = L if from_level is None else from_level
    assert 0 <= a <= L
    if through is None:
        through = max(0, L - (1 if root is None else 2))
    levels = _ret_bases(adj, L, root, through)
    dimensions = [sum(t <= a for t in basis.values()) for basis in levels]
    old_rank, full_rank, projected_rank = [0], [0], [0]
    for p in range(1, through + 2):
        rows = {face: index for index, face in enumerate(levels[p - 1])}

        def columns(cut, project, audit=False):
            for word, time in levels[p].items():
                if time > cut:
                    continue
                faces = _ret_faces(word, root is None)
                if audit:
                    total = {}
                    for face, c in faces.items():
                        assert levels[p - 1][face] <= time
                        for sub, b in _ret_faces(face, root is None).items():
                            total[sub] = total.get(sub, 0) + c * b
                    assert not any(total.values())
                yield {rows[face]: c for face, c in faces.items()
                       if not project or levels[p - 1][face] > a}

        full_rank.append(_ret_rank(columns(L, False, audit=True)))
        old_rank.append(full_rank[-1] if a == L else _ret_rank(columns(a, False)))
        projected_rank.append(0 if a == L else _ret_rank(columns(L, True)))
    # dim(B_p(L) intersect C_p(a)) = rank d_{p+1}(L) - rank(project d_{p+1}(L)).
    ranks = tuple(dimensions[p] - old_rank[p] - full_rank[p + 1] + projected_rank[p + 1]
                  for p in range(through + 1))
    assert min(ranks) >= 0
    return ranks


def rooted_betti(adj, L, root=0, through=None, from_level=None):
    return _ret_image(adj, L, root, through, from_level)


def cyclic_betti(adj, L, through=None, from_level=None):
    return _ret_image(adj, L, None, through, from_level)


def shortest_rooted_betti(adj, root=0):
    g = _ret_births(adj, _ret_distances(adj))[root]
    return () if g is None else rooted_betti(adj, g, root)


def shortest_cyclic_betti(adj):
    cycles = [g for g in _ret_births(adj, _ret_distances(adj)) if g is not None]
    return () if not cycles else cyclic_betti(adj, min(cycles))


def _ret_blowup(sizes):
    parts = [tuple(range(sum(sizes[:i]), sum(sizes[:i + 1]))) for i in range(len(sizes))]
    return tuple(parts[(i + 1) % len(parts)] for i, part in enumerate(parts) for _ in part)


def _ret_interval(q, d):
    n = q * d + 1
    return tuple(tuple(sorted((x + s) % n for s in range(1, d + 1))) for x in range(n))


def check_return_persistence():
    # Blowups with a missing root layer, a singleton layer, and multiple lifts.
    samples = [((1, 2, 2), 3), ((2, 2, 2), 2), ((3, 2, 2), 2),
               ((4, 2, 3), 2), ((2,) * 6, 1)]
    for sizes, limit in samples:
        graph = _ret_blowup(sizes)
        h = len(sizes)
        A = prod(m - 1 for m in sizes[1:])
        B = sizes[0] - 2 if sizes[0] > 1 else 1
        assert shortest_cyclic_betti(graph) == (1,) + (0,) * (h - 2) + ((sizes[0] - 1) * A,)
        assert shortest_rooted_betti(graph) == (1,) + (0,) * (h - 3) + (A,)
        assert rooted_betti(graph, h - 1) == (0,) * (h - 2)
        for k in range(1, limit + 1):
            L = k * h
            N = k * (h - 1) + (k - 1) * int(sizes[0] > 1)
            expected = [0] * (L - 1)
            expected[0], expected[N - 1] = 1, A ** k * B ** (k - 1)
            assert rooted_betti(graph, L) == tuple(expected)
            if k > 1:
                assert rooted_betti(graph, L, through=L - h - 2, from_level=L - h) == (
                    (1,) + (0,) * (L - h - 2))
            elif h <= 3:
                assert rooted_betti(graph, L + 1, through=L - 2, from_level=L) == tuple(expected)
    for q, d in [(2, 4), (5, 2), (5, 6)]:
        graph = _ret_interval(q, d)
        assert shortest_rooted_betti(graph) == (1,) + (0,) * (q - 2) + (comb(d - 1, q),)
        assert rooted_betti(graph, q + 2, through=q - 1, from_level=q + 1) == (
            (1,) + (0,) * (q - 1))
    # Two otherwise disjoint cycles with a common root. Their components merge.
    bouquet = ((1, 3), (2,), (0,), (4,), (0,))
    assert shortest_rooted_betti(bouquet) == (2, 0)
    assert rooted_betti(bouquet, 5, through=0, from_level=3) == (2,)
    assert rooted_betti(bouquet, 6, through=0, from_level=3) == (1,)
    assert _ret_orbit((0, 1, 2) * 2)[1] == 0
    assert _ret_orbit((1, 0) * 2) == ((0, 1, 0, 1), -1)
    triangle = _ret_blowup((1, 1, 1))
    stable = (1, 0, 0, 2, 0, 2)
    assert cyclic_betti(triangle, 14, through=5) == stable
    assert cyclic_betti(triangle, 15, through=5, from_level=14) == stable
    assert cyclic_betti(triangle, 14, through=2, from_level=3) == (1, 0, 0)
    print("Return checks: 5 blowups, 10 rooted levels, 3 tight intervals, stable cyclic C3 through H5")


def _circulant(n, steps):
    return tuple(tuple(sorted((v + s) % n for s in steps)) for v in range(n))


def check_cayley():
    # Compute the Betti ranks from distances. Obtain a and r independently
    # from all length-g multisets. No torus or product-of-chains matrices used.
    cases = []
    for g in (3, 6, 7):
        m = g + 3
        cases.extend([(g, 2 * g - 1, (1, 2)),
                      (g, g * m - g - 2, (2, m - 1, m))])
    cases += [(3, 7, (1, 2, 4)), (3, 14, (2, 4, 8)), (4, 15, (1, 2, 4, 8))]
    for g, n, steps in cases:
        adj = _circulant(n, steps)
        assert set(_ret_births(adj, _ret_distances(adj))) == {g}
        relations = [w for w in combinations_with_replacement(steps, g) if sum(w) % n == 0]
        assert len(relations) == 1
        a = len(set(relations[0]))
        components = gcd(n, *relations[0])
        expected = tuple(components * comb(a - 1, j) for j in range(g))
        assert shortest_cyclic_betti(adj) == expected
        assert shortest_rooted_betti(adj) == (1,) + (0,) * (g - 3) + (int(a == g),)
        if a == len(steps):
            box = prod(m + 1 for m in Counter(relations[0]).values())
            assert n >= box - 1 >= (g - 1) * a + 1
    # Higher-dimensional sphere link. Avoid building its full global matrix.
    adj = _circulant(63, (1, 2, 4, 8, 16, 32))
    assert shortest_rooted_betti(adj) == (1, 0, 0, 0, 1)
    edges = {(x, y) for x, row in enumerate(adj) for y in row}
    assert pc_prime(63, edges)
    assert all(set(adj[x]).intersection(adj[y]) for x, y in edges)
    print("Cayley torus quotient: 9 global and rooted calculations, plus the 63-vertex link.")


def check_more_returns():
    for g in (3, 6):
        # Right multiplication in UT_3(Z/g) using the two generating matrices.
        def idx(a, b, c):
            return ((a % g) * g + b % g) * g + c % g

        adj = tuple((idx(a + 1, b, c), idx(a, b + 1, c + a))
                    for a, b, c in product(range(g), repeat=3))
        assert shortest_rooted_betti(adj) == (2,) + (0,) * (g - 2)
        assert shortest_cyclic_betti(adj) == (1, g**3 - 2*g**2 + 1) + (0,) * (g - 2)

        # A Cartesian product with both coordinates active.
        adj = tuple((((i + 1) % g) * g + j, i * g + (j + 1) % g)
                    for i, j in product(range(g), repeat=2))
        assert shortest_rooted_betti(adj) == (2,) + (0,) * (g - 2)
        assert shortest_cyclic_betti(adj) == (1, (g - 1)**2) + (0,) * (g - 2)

        # Full first join. One directed edge inside the first rank kills
        # exactly one of two top cycles at the immediately following level.
        adj = list(_ret_blowup((1, 3) + (2,) * (g - 2)))
        adj[1] += (2,)
        assert shortest_rooted_betti(adj)[-1] == 2
        assert rooted_betti(adj, g + 1, through=g - 2, from_level=g)[-1] == 1

    # Heterogeneous inflation of the binary three-step example.
    # Here the rooted base is a polygon, so every face link is a sphere.
    base = _circulant(7, (1, 2, 4))
    sizes = (2, 3, 1, 2, 1, 2, 3)
    fibers = [range(sum(sizes[:i]), sum(sizes[:i + 1])) for i in range(len(base))]
    adj = tuple(tuple(v for j in base[i] for v in fibers[j])
                for i, fiber in enumerate(fibers) for _ in fiber)
    for x, fiber in enumerate(fibers):
        link = _ret_bases(base, 3, x, 1)
        predicted = 1 + sum(prod(sizes[v] - 1 for v in face)
                            for group in link for face in group)
        assert all(shortest_rooted_betti(adj, r) == (1, predicted) for r in fiber)
    print("Products, Heisenberg groups, partial deaths and heterogeneous link inflation passed.")


def _bal(r, budget):
    if budget < r:
        return 0
    low, more = divmod(budget, r)
    return low**(r - more) * (low + 1)**more


def _cost(q, b):
    s = 0
    while _bal(q, s) < b:
        s += 1
    return s


def _slice_bound(q, d, ell):
    return sum(_bal(q - 1, min(q * (d - 1) - ell, (q - 1) * (d - 1) - 1 - i // 2))
               for i in range(2, ell + 1))


def _classes(sizes, internal):
    adj = [set(row) for row in _ret_blowup(sizes)]
    start = 0
    for i, size in enumerate(sizes):
        if i in internal:
            for j in range(size):
                adj[start + j].add(start + (j + 1) % size)
        start += size
    return tuple(tuple(sorted(row)) for row in adj)


def _rank_components(adj, dist, x, g):
    # Only the adjacent rank incidence is needed to recover components
    # and test whether every component is a complete join.
    ranks = {v: dist[x][v] for v in range(len(adj))
             if v != x and dist[x][v] + dist[v][x] == g}
    nb = {v: set() for v in ranks}
    for u in ranks:
        for v in adj[u]:
            if ranks.get(v) == ranks[u] + 1:
                nb[u].add(v)
                nb[v].add(u)
    left = set(ranks)
    components = []
    while left:
        queue = [min(left)]
        seen = set(queue)
        for v in queue:
            for w in sorted(nb[v] - seen):
                seen.add(w)
                queue.append(w)
        left -= seen
        sets = [sorted(v for v in seen if ranks[v] == i) for i in range(1, g)]
        assert all(sets)
        for a, b in zip(sets, sets[1:]):
            assert all(set(b) <= nb[v] for v in a)
        components.append(tuple(map(len, sets)))
    return sorted(components)


def check_bounds():
    # Check the scalar optimization independently of the return examples.
    qs = (2, 5, 6, 7, 8, 9, 10, 12, 16, 20)
    for q in qs:
        for d in range(3, 19):
            old = (d - 2) * (d - 1)**(q - 1)
            assert _bal(q, q * (d - 1) - 1) == old
            assert max(_slice_bound(q, d, ell)
                       for ell in range(1, q * d - q + 1)) < old
    roots = 0
    for g in (3, 6, 7, 8):
        q = g - 1
        for tight in (True, False):
            d = g + 1 if tight else g + 2
            sizes = (g,) * g if tight else (d - 1, d - 1) + (d,) * (g - 2)
            active = set(range(g)) if tight else {0, g - 1}
            graph = _classes(sizes, active)
            assert min(map(len, graph)) == d
            dist = _ret_distances(graph)
            assert set(_ret_births(graph, dist)) == {g}
            threshold = (d - 2) * (d - 1)**(q - 1)
            top, costs = [], []
            for x in range(len(graph)):
                roots += 1
                blocks = _rank_components(graph, dist, x, g)
                assert len(blocks) == 1 + int(tight)
                b = [prod(l - 1 for l in block) for block in blocks]
                top.append(sum(b))
                costs.append(q * len(blocks) + sum(_cost(q, t) for t in b))
                if g == 3:
                    assert shortest_rooted_betti(graph, x) == (len(blocks), sum(b))
            assert max(top) <= threshold
            if tight:
                assert set(costs) == {q * d} and len(graph) == q * d + 1
                assert g * (g - 1)**g <= sum(top)
                if g == 3:
                    assert shortest_cyclic_betti(graph) == (1, g * (g - 1), (g - 1)**g)
            else:
                assert max(top) == threshold and min(top) < threshold
    print("CH thresholds: 160 integer optimizations and", roots, "rank-incidence checks.")


def check_choices():
    for q in (2, 5, 6, 7, 8):
        for d in (1, 2, 5):
            adj = _ret_interval(q, d)
            n = len(adj)
            dist = _ret_distances(adj)
            for x in range(n):
                slots = [(x + i * d) % n for i in range(q)]
                assert [dist[x][v] for v in slots] == list(range(q))
                load = Counter(z for y in slots for z in adj[y])
                assert load == Counter(set(range(n)) - {x})
                assert set(adj[slots[-1]]) == {v for v in range(n) if x in adj[v]}
                assert all(x in adj[v] for v in adj[slots[-1]])
            # Integer-weight instances include zeros.
            weights = [(i * i + 3 * i) % 11 for i in range(n)]
            assert min(weights[v] + q * sum(weights[z] for z in adj[v])
                       for v in range(n)) <= sum(weights)

    # Decoupled example. Compare every possible two-step prefix from x
    # with the separate radius slots, including all other roots.
    for q in (5, 6, 7, 8):
        g = q + 1
        x, y, z, t = range(4)
        markers = list(range(4, 4 + g))
        chain = list(range(4 + g, 4 + 2 * g))
        adj = [{y, *markers}, {z, t}, {t, chain[0]}, {markers[0]}]
        adj += [{markers[(i + 1) % g]} for i in range(g)]
        adj[markers[-1]].add(chain[0])
        adj += [{v} for v in chain[1:] + [x]]
        dist = _ret_distances(adj)
        assert min(_ret_births(adj, dist)) == g
        for a in adj[x]:
            if adj[x] & adj[a]:
                continue
            for b in adj[a]:
                assert adj[x] & adj[b] or adj[a] & adj[b]
        choices = {x: [x, y] + chain, t: [t] + markers,
                   y: [y, t] + markers, z: [z, t] + markers}
        for j, v in enumerate(markers):
            choices[v] = markers[j:] + markers[:j]
        for j, v in enumerate(chain):
            choices[v] = chain[j:] + choices[x]
        for u in range(len(adj)):
            slots = choices[u][:q]
            assert len(slots) == q and all(dist[u][v] <= i for i, v in enumerate(slots))
            seen = {u}
            for v in slots:
                assert seen.isdisjoint(adj[v])
                seen.update(adj[v])
    print("Capacity: 15 tight intervals and 4 decoupled examples.")


def check_windows():
    def good(adj, vertices):
        seen = {vertices[0]}
        for v in vertices:
            if not seen.isdisjoint(adj[v]):
                return False
            seen.update(adj[v])
        return True

    for q in (5, 6, 7, 8):
        g = q + 1
        # Good deterministic windows on the belt despite no local sink at x.
        x = 0
        ys, ms, chain = (list(range(1 + i*g, 1 + (i+1)*g)) for i in range(3))
        adj = [ys] + [[chain[0], v] for v in ms]
        adj += [[v] for v in ys[1:] + ys[:1] + chain[1:] + [x]]
        dist = _ret_distances(adj)
        assert min(_ret_births(adj, dist)) >= g
        assert all(any(0 < dist[y][v] < q for v in ys) for y in ys)
        for u in range(len(adj)):
            path = [u]
            while len(path) < q:
                path.append(adj[path[-1]][0])
            assert good(adj, path)

        # The two roots force opposite choices at the shared vertex 2.
        cycles = [list(range(5 + i*g, 5 + (i+1)*g)) for i in range(2)]
        chain = list(range(5 + 2*g, 5 + 3*g))
        adj = [[2] + cycle for cycle in cycles] + [[3, 4], [cycles[0][0]], [cycles[1][0]]]
        for cycle in cycles:
            adj.extend([[v] for v in cycle[1:]] + [[cycle[0], chain[0]]])
        adj.extend([[v] for v in chain[1:]] + [[0, 1]])
        assert min(_ret_births(adj, _ret_distances(adj))) >= g

        def extensions(path):
            if len(path) == q:
                yield path
                return
            for v in adj[path[-1]]:
                if good(adj, path + [v]):
                    yield from extensions(path + [v])

        assert all(next(extensions([v]), None) for v in range(len(adj)))
        for i in range(2):
            assert {tuple(path[1:3]) for path in extensions([i])} == {(2, 4 - i)}
    print("Local sinks, compatible successors and per-root windows separated in 8 examples.")


def main():
    limit_memory()
    check_prime()
    check_weighted()
    check_choices()
    check_windows()
    check_return_persistence()
    check_cayley()
    check_more_returns()
    check_bounds()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    assert peak * 1024 < 600_000_000
    print("PASS. Peak RSS (KiB):", peak)


if __name__ == "__main__":
    main()
