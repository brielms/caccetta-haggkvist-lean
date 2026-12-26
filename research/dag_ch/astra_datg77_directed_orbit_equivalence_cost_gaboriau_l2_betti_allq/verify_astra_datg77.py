#!/usr/bin/env python3
"""Pillar 77. Deterministic integer and rational checks only. Run with -u -B -W error."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
import sys

if not __debug__:
    raise RuntimeError("The verifier requires assertions enabled")
sys.dont_write_bytecode = True



# ---- Relation cost, preorder generators, forest and cofactor identities ----
from fractions import Fraction as ct_Q
from itertools import combinations as ct_choose, product as ct_product
from math import prod as ct_prod


def ct_reach(n, edges, weak=False):
    rows = [1 << i for i in range(n)]
    for i, j in edges:
        rows[i] |= 1 << j
        if weak:
            rows[j] |= 1 << i
    for k in range(n):
        for i in range(n):
            if (rows[i] >> k) & 1:
                rows[i] |= rows[k]
    return tuple(rows)


def ct_free(n, edges, q):
    out = [0]*n
    for i, j in edges:
        out[i] |= 1 << j
    rows = out
    for _ in range(q):
        if any((row >> i) & 1 for i, row in enumerate(rows)):
            return False
        new = [0]*n
        for i, j in edges:
            new[i] |= rows[j]
        rows = new
    return True


def ct_parts(rows):
    return [tuple(i for i, s in enumerate(rows) if r == s) for r in sorted(set(rows))]


def ct_preorder(n, edges):
    reach = ct_reach(n, edges)
    blocks = ct_parts(reach)
    below = {(i, j) for i, a in enumerate(blocks) for j, b in enumerate(blocks)
             if i != j and (reach[a[0]] >> b[0]) & 1}
    covers = {(i, j) for i, j in below
              if not any((i, k) in below and (k, j) in below for k in range(len(blocks)))}
    return blocks, covers


def ct_det(matrix, solve=False):
    """Determinant and, optionally, the sum of the solution to A x = one."""
    n = len(matrix)
    a = [[ct_Q(x) for x in row]+[ct_Q(1)] for row in matrix]
    det = ct_Q(1)
    for j in range(n):
        k = next((i for i in range(j, n) if a[i][j]), None)
        if k is None:
            assert not solve
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            det = -det
        pivot = a[j][j]
        det *= pivot
        a[j] = [x/pivot for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i] = [x-c*y for x, y in zip(a[i], a[j])]
    return (det, sum(row[-1] for row in a)) if solve else det


def ct_lap(n, weights):
    l = [[0]*n for _ in range(n)]
    for (i, j), w in weights.items():
        l[i][i] += w
        l[i][j] -= w
    return l


def ct_minor(l, root):
    return ct_det([[x for j, x in enumerate(row) if j != root]
                   for i, row in enumerate(l) if i != root])


def ct_shift(l, z):
    return [[x+(z[i] if i == j else 0) for j, x in enumerate(row)]
            for i, row in enumerate(l)]


def ct_forests(n, weights, z):
    """Enumerate parent choices, rejecting cycles without a determinant."""
    choices = [[None]+[j for i, j in weights if i == u] for u in range(n)]
    rooted = [0]*n
    full = 0
    minima = [n+1]*n
    for parent in ct_product(*choices):
        roots = tuple(i for i, j in enumerate(parent) if j is None)
        if not roots:
            continue
        seen = set(roots)
        for i in range(n):
            trail = set()
            while i not in seen and i not in trail:
                trail.add(i)
                i = parent[i]
            if i in trail:
                break
            seen.update(trail)
        else:
            factors = [weights[i, j] for i, j in enumerate(parent) if j is not None]
            val = ct_prod(factors)
            full += val*ct_prod(z[i] for i in roots)
            if len(roots) == 1:
                r = roots[0]
                rooted[r] += val
                minima[r] = min(minima[r], len(factors))
    l = ct_lap(n, weights)
    assert full == ct_det(ct_shift(l, z))
    assert rooted == [ct_minor(l, i) for i in range(n)]
    closure = ct_reach(n, weights)
    assert minima == [n-1 if all((row >> i) & 1 for row in closure) else n+1
                      for i in range(n)]
    return full


def ct_small(n, edges, q):
    """Minimize over actual subsets, and over the unrestricted finite relations."""
    edges = tuple(edges)
    assert ct_free(n, edges, q)
    weak, pre = ct_reach(n, edges, True), ct_reach(n, edges)
    parts, (blocks, covers) = ct_parts(weak), ct_preorder(n, edges)
    forest = n-len(parts)
    pred = len(covers)+sum(len(t) for t in blocks if len(t) > 1)
    p = [ct_Q(2*(i+1), n*(n+1)) for i in range(n)]
    # All possible directed edges of the preorder. For a weak relation it
    # suffices to price the cheaper orientation of each undirected edge.
    all_pre = [(i, j) for i in range(n) for j in range(n) if i != j and (pre[i] >> j) & 1]
    all_weak = [(i, j) for i in range(n) for j in range(i+1, n) if weak[i] == weak[j]]
    assert len(all_pre) <= 14 and len(all_weak) <= 12
    weak_costs = [(k, sum(min(p[u], p[v]) for u, v in f))
                  for k in range(len(all_weak)+1) for f in ct_choose(all_weak, k)
                  if ct_reach(n, f, True) == weak]
    assert min(k for k, _ in weak_costs) == forest
    assert min(w for _, w in weak_costs) == sum((len(t)-1)*min(p[u] for u in t)
                                               for t in parts)
    costs = [(k, sum(p[u] for u, _ in f))
             for k in range(len(all_pre)+1) for f in ct_choose(all_pre, k)
             if ct_reach(n, f) == pre and ct_free(n, f, q)]
    assert min(k for k, _ in costs) == pred
    predicted = (sum(sum(p[u] for u in t) for t in blocks if len(t) > 1)
                 + sum(min(p[u] for u in blocks[i]) for i, _ in covers))
    assert min(w for _, w in costs) == predicted
    restricted = min(k for k in range(len(edges)+1) for f in ct_choose(edges, k)
                     if ct_reach(n, f) == pre)
    # Strong internal pieces and one edge for each cover of the condensation.
    computed = len(covers)
    for t in blocks:
        inner = [(u, v) for u, v in edges if u in t and v in t]
        target = sum(1 << v for v in t)
        computed += min(k for k in range(len(inner)+1) for f in ct_choose(inner, k)
                        if all(ct_reach(n, f)[u] == target for u in t))
    assert computed == restricted
    assert min(k for k in range(len(edges)+1) for f in ct_choose(edges, k)
               if ct_reach(n, f, True) == weak) == forest
    # Enumerate the binary cycle space, including disconnected components.
    assert sum(all(sum(i in e for e in f) % 2 == 0 for i in range(n))
               for k in range(len(edges)+1) for f in ct_choose(edges, k)) == 1 << (len(edges)-forest)
    charges = {(i, j): p[i]*p[n-1-j] for i, j in edges}
    ct_forests(n, charges, p)
    ct_forests(n, {(j, i): w for (i, j), w in charges.items()}, p)
    # A base larger than the number of subsets prevents coefficient carries.
    radix = (1 << len(edges))+1
    lengths = {(i, j): 1+(2*i+j) % 4 for i, j in edges}
    marked = ct_lap(n, {e: radix**cost for e, cost in lengths.items()})
    for root in range(n):
        costs_in = [sum(lengths[e] for e in f) for f in ct_choose(edges, n-1)
                    if all((row >> root) & 1 for row in ct_reach(n, f))]
        value = ct_minor(marked, root)
        assert value == sum(radix**cost for cost in costs_in)
        if costs_in:
            assert value % (radix**min(costs_in)) == 0
            assert value % (radix**(min(costs_in)+1)) != 0
    undirected = {**charges, **{(j, i): w for (i, j), w in charges.items()}}
    l = ct_lap(n, undirected)
    tree_mass = sum(ct_prod(charges[e] for e in f) for f in ct_choose(edges, forest)
                    if ct_reach(n, f, True) == weak)
    assert tree_mass == ct_prod(ct_minor([[l[i][j] for j in t] for i in t], 0)
                                for t in parts)


def ct_join(base, children, q):
    sizes = [h for h, _ in children]
    n = sum(sizes)
    cells = [range(sum(sizes[:i]), sum(sizes[:i+1])) for i in range(len(sizes))]
    edges = {(cells[i][u], cells[i][v]) for i, (_, e) in enumerate(children) for u, v in e}
    edges.update((u, v) for i, j in base for u in cells[i] for v in cells[j])
    assert ct_free(n, edges, q)
    assert len(edges) == sum(len(e) for _, e in children)+sum(sizes[i]*sizes[j] for i, j in base)
    parts = ct_parts(ct_reach(len(sizes), base, True))
    components = sum(1 if len(t) > 1 else len(set(ct_reach(*children[t[0]], weak=True)))
                     for t in parts)
    assert components == len(set(ct_reach(n, edges, True)))
    blocks, _ = ct_preorder(n, edges)
    assert all(len(c) == 1 or len(c) > q for c in blocks)
    p = [ct_Q(2*(i+1), n*(n+1)) for i in range(n)]
    w = p[::-1]
    for a, b in ((p, [1]*n), ([1]*n, w), (p, w)):
        inner = sum(a[cells[i][u]]*b[cells[i][v]]
                    for i, (_, e) in enumerate(children) for u, v in e)
        outer = sum(sum(a[u] for u in cells[i])*sum(b[v] for v in cells[j]) for i, j in base)
        assert inner+outer == sum(a[u]*b[v] for u, v in edges)
        diagonal = sum(x*y for x, y in zip(a, b))
        assert diagonal+q*(inner+outer) == sum(a[u]*(b[u]+q*sum(b[v] for i, v in edges if i == u))
                                              for u in range(n))
    # Determinant lemma with nonconstant independent root activities.
    z = [ct_Q(i+2, i+1) for i in range(n)]
    direct = ct_forests(n, dict.fromkeys(edges, 1), z)
    factors, responses = [], []
    for i, (h, e) in enumerate(children):
        external = sum(sizes[j] for k, j in base if k == i)
        k = ct_shift(ct_lap(h, dict.fromkeys(e, 1)), [external+z[u] for u in cells[i]])
        det, response = ct_det(k, True)
        factors.append(det)
        responses.append(response)
    reduced = [[int(i == j)-(responses[j] if (i, j) in base else 0)
                for j in range(len(sizes))] for i in range(len(sizes))]
    assert direct == ct_prod(factors)*ct_det(reduced)


def check_cost():
    # Diamond with a redundant shortcut, an isolated point, and a two-level DAG.
    ct_small(5, ((0, 1), (0, 2), (1, 3), (2, 3), (0, 3)), 5)
    ct_small(5, ((0, 2), (1, 2), (2, 3), (2, 4), (1, 4)), 6)
    for g in range(3, 5):
        cycle = tuple((i, (i+1) % g) for i in range(g))
        ct_small(g, cycle, g-1)
    ct_small(5, ((0, 1), (1, 2), (2, 0), (1, 3), (2, 3), (3, 4), (0, 4)), 2)
    pair = (2, ((0, 1),))
    empty = (2, ())
    ct_join(((0, 1), (1, 2), (0, 2)), [pair, empty, (1, ()), pair], 7)
    for q in range(2, 8):
        g = q+1
        ct_join(tuple((i, (i+1) % g) for i in range(g)),
                [pair, empty]+[(1, ())]*(g-2), q)
    print("C  weak and preorder minima, cycle ranks, directed forests, reduced determinants")


# ---- Path and flag chain ranks, anchored factors and cyclic lifts ----
from fractions import Fraction as hx_Q
from math import gcd as hx_gcd


def hx_rank(columns):
    """Sparse exact rank by integer elimination, with primitive normalization."""
    basis = {}
    for c in columns:
        c = c.copy()
        while c:
            p = max(c)
            if p not in basis:
                basis[p] = c
                break
            b = basis[p]
            u, v = b[p], c[p]
            if u != 1:
                c = {j: u * z for j, z in c.items()}
            for j, z in b.items():
                a = c.get(j, 0) - v * z
                if a:
                    c[j] = a
                else:
                    c.pop(j, None)
            if c and abs(u) != 1:
                g = hx_gcd(*c.values())
                if g != 1:
                    c = {j: a // g for j, a in c.items()}
    return len(basis)


def hx_levels(graph, top, flag):
    """Levels indexed by vertex count, including the empty word."""
    graph = tuple(frozenset(row) for row in graph)
    levels = [[()], [(i,) for i in range(len(graph))]]
    for _ in range(2, top + 1):
        levels.append([w + (v,) for w in levels[-1] for v in graph[w[-1]]
                       if not flag or all(v in graph[x] for x in w[:-1])])
    return levels


def hx_series(levels, augmented):
    """Apply the full and forbidden deletion matrices to a graded word family."""
    dims = list(map(len, levels))
    full, bad = [0], [0]
    if not augmented:
        dims[0] = 0
    for r in range(1, len(levels)):
        legal = set(levels[r-1])
        columns, missing = [], []
        if augmented or r > 1:
            for w in levels[r]:
                col = {}
                for j in range(r):
                    v = w[:j] + w[j+1:]
                    # Inputs are oriented. A face has no adjacent repeat.
                    col[v] = col.get(v, 0) + (-1)**j
                col = {v: a for v, a in col.items() if a}
                columns.append(col)
                missing.append({v: a for v, a in col.items() if v not in legal})
        full.append(hx_rank(columns))
        bad.append(hx_rank(missing))
    result = tuple(dims[r] - full[r] - full[r+1] + bad[r+1]
                   for r in range(len(dims)-1))
    assert min(result) >= 0
    return result


def hx_betti(graph, degree, flag):
    """Ordinary Betti vector in edge degrees 0 through degree."""
    return hx_series(hx_levels(graph, degree+2, flag), False)[1:]


def hx_sum(terms, top):
    vec = [0] * (top+1)
    for term in terms:
        for i, a in enumerate(term):
            if i <= top:
                vec[i] += a
    return tuple(vec)


def hx_product(terms, top):
    p = [1] + [0]*top
    for f in terms:
        s = [0]*(top+1)
        for i, a in enumerate(p):
            if a:
                for j, b in enumerate(f[:top+1-i]):
                    s[i+j] += a*b
        p = s
    return tuple(p)


def hx_reduced(graph, top, flag):
    b = hx_betti(graph, top-1, flag)
    return (0, b[0]-1) + b[1:]


def hx_factorization(base, fibers, degree, flag):
    """Evaluate link or anchored-gap formula without building the join."""
    top = degree+1
    n = len(base)
    levels = hx_levels(base, top+1, flag)
    red = [hx_reduced(h, top, flag) for h in fibers]
    terms = [hx_series(levels, False)]
    if flag:
        for level in levels[1:top+1]:
            for w in level:
                m = set(w)
                link = [[tuple(i for i in v if i not in m)
                         for v in level_v if m.issubset(v)]
                        for level_v in levels[len(w):]]
                terms.append(hx_product([hx_series(link, True)] +
                                        [red[i] for i in w], top))
    else:
        def gap(i, j):
            def legal(w):
                t = (() if i is None else (i,)) + w + (() if j is None else (j,))
                return all(b in base[a] for a, b in zip(t, t[1:]))
            return hx_series([[w for w in line if legal(w)]
                              for line in levels], True)
        start = [gap(None, j) for j in range(n)]
        end = [gap(i, None) for i in range(n)]
        inner = [[gap(i, j) for j in range(n)] for i in range(n)]
        paths = [hx_product([start[i], red[i]], top) for i in range(n)]
        for _ in range(top):
            terms.extend(hx_product([paths[i], end[i]], top) for i in range(n))
            paths = [hx_sum((hx_product([paths[i], inner[i][j], red[j]], top)
                             for i in range(n)), top) for j in range(n)]
    return hx_sum(terms, top)[1:]


def hx_interval(d, fibers, degree):
    """Unnormalized flag Betti vector for any oriented interval substitution."""
    top = degree+1
    n = len(fibers)
    assert 2*d < n
    cache = {}
    reduced = []
    for h in fibers:
        key = tuple(map(tuple, h))
        if key not in cache:
            cache[key] = hx_reduced(h, top, True)
        reduced.append(cache[key])
    terms = [(0, 1, 1)]
    for i in range(n):
        window = [reduced[(i+j) % n] for j in range(d)]
        terms.append(hx_product([(0, 1)]+window, top))
        terms.append(hx_product(window+[reduced[(i+d) % n]], top))
    return hx_sum(terms, top)[1:]


def hx_circle(n, d=1):
    return tuple(tuple((i+j) % n for j in range(1, d+1)) for i in range(n))


def hx_join(base, fibers):
    offsets = [0]
    for f in fibers:
        offsets.append(offsets[-1]+len(f))
    ans = []
    for i, f in enumerate(fibers):
        others = tuple(v for j in base[i] for v in range(offsets[j], offsets[j+1]))
        ans.extend(tuple(offsets[i]+j for j in row)+others for row in f)
    return tuple(ans)


def hx_inverse(matrix):
    n = len(matrix)
    a = [[hx_Q(x) for x in row]+[hx_Q(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        h = next(h for h in range(j, n) if a[h][j])
        a[h], a[j] = a[j], a[h]
        a[j] = [x/a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def hx_weighted_projection(q):
    """Compare the local projection formula to an incidence pseudoinverse."""
    g = q+1
    labels = [0, 0, 1, 1, 1]+list(range(2, g))
    n = len(labels)
    sigma = [hx_Q(j+1, n*(n+1)//2) for j in range(n)]
    mass = [sum(sigma[j] for j in range(n) if labels[j] == i)
            for i in range(g)]
    edges = [(x, y) for x in range(n) for y in range(n)
             if (labels[y]-labels[x]) % g == 1]
    lap = [[0]*n for _ in range(n)]
    for x, y in edges:
        t = sigma[x]*sigma[y]
        lap[x][x] += t
        lap[y][y] += t
        lap[x][y] -= t
        lap[y][x] -= t
    inv = hx_inverse([row[:-1] for row in lap[:-1]])
    inv = [row+[0] for row in inv]+[[0]*n]
    diag = [1/(mass[i]*mass[(i+1) % g]) for i in range(g)]
    values = []
    for x, y in edges:
        i, j = labels[x], labels[y]
        a, b = sigma[x]/mass[i], sigma[y]/mass[j]
        p = 1-sigma[x]*sigma[y]*(inv[x][x]+inv[y][y]-2*inv[x][y])
        pred = (a*b*diag[i]/sum(diag)
                + (1-a)*b*mass[i-1]/(mass[i-1]+mass[j])
                + a*(1-b)*mass[(j+1) % g]/(mass[(j+1) % g]+mass[i])
                + (1-a)*(1-b))
        assert p == pred
        values.append(p)
    assert sum(values) == len(edges)-n+1
    assert sum(sigma[x]*p for (x, _), p in zip(edges, values)) != hx_Q(sum(values), n)


def check_homology():
    one, pair, edge = ((),), ((), ()), ((1,), ())
    forks = [(((1, 2), (3,), (3,), ()), [pair, one, pair, edge]),
             (((1, 2), (2,), ()), [pair, pair, pair]),
             (((1,), (2,), (3,), ()), [edge, pair, pair, pair]),
             (((1,), (), ()), [pair, edge, pair]),
             (hx_circle(6), [pair, edge, one, pair, pair, one])]
    for base, fibers in forks:
        graph = hx_join(base, fibers)
        for flag in (False, True):
            assert hx_betti(graph, 4, flag) == hx_factorization(base, fibers, 4, flag)
    for q in range(2, 8):
        hx_weighted_projection(q)
        g = q+1
        for d in range(1, 4):
            for m in (1, 2):
                graph = hx_circle((q*d+1)*m, d)
                for flag in (False, True):
                    assert hx_betti(graph, 3, flag) == (1, 1, 0, 0)
        for h in (2, 3):
            fibers = [hx_circle(g), ((),)*h]+[one]*(g-2)
            for m in (1, 2):
                base = hx_circle(g*m)
                graph = hx_join(base, fibers*m)
                expected = (1, 1+(h-1)*m, h*m, 0)
                assert hx_betti(graph, 3, True) == hx_interval(1, fibers*m, 3) == expected
                assert hx_betti(graph, 2, False) == (1, 1, 0)
                assert sum((-1)**i*b for i, b in enumerate(expected)) == m
                assert len(graph) == m*(g+g+h-2)
        # A length-two window sees both pairs of marks and triples.
        fibers = [pair, pair, pair, edge]+[one]*(2*q-3)
        base = hx_circle(2*q+1, 2)
        graph = hx_join(base, fibers)
        assert hx_betti(graph, 4, True) == hx_interval(2, fibers, 4)
        assert hx_betti(graph, 2, False) == (1, 1, 0)
    print("homology: anchored gaps, links, weighted diagonals, periodic towers passed")


# ---- Rooted first-return complexes and moving levels ----
from itertools import combinations as rx_combinations
from itertools import combinations_with_replacement as rx_chains
from math import prod as rx_prod


def rx_shortest(graph, root):
    """Direct positive returns, then all simplicial face ranks at first birth."""
    rev = [[] for _ in graph]
    for i, row in enumerate(graph):
        for j in row:
            rev[j].append(i)
    dist = {root: 0}
    queue = [root]
    for i in queue:
        for j in rev[i]:
            if j not in dist:
                dist[j] = dist[i]+1
                queue.append(j)
    size = min((dist[j]+1 for j in graph[root] if j in dist), default=0)
    if not size:
        return 0, ()
    paths = [(j,) for j in graph[root] if dist.get(j) == size-1]
    for r in range(size-2, 0, -1):
        paths = [p+(j,) for p in paths for j in graph[p[-1]] if dist.get(j) == r]
    assert paths and all(root in graph[p[-1]] for p in paths)
    levels = [sorted({w for p in paths for w in rx_combinations(p, r)})
              for r in range(size+1)]
    return size, hx_series(levels, False)[1:]


def rx_external(n, d, m, i, sizes):
    length = (m*n+d-1)//d
    c = d*length-m*n+1
    value = sum(rx_prod(sizes[(i+d*j-u) % n] - (u == prev)
                        for j, (u, prev) in enumerate(zip(chain, (0,)+chain), 1))
                for chain in rx_chains(range(c), length-1))
    return length, (1,)+(0,)*(length-3)+(value,)


def rx_at_level(graph, root, level):
    # First-hit walks, including repeated interior vertices at larger budgets.
    stack = [(root, ())]
    faces = [set() for _ in range(level+1)]
    while stack:
        u, w = stack.pop()
        for v in graph[u]:
            if v == root:
                for k in range(1, len(w)+1):
                    faces[k].update(t for t in rx_combinations(w, k)
                                    if all(x != y for x, y in zip(t, t[1:])))
            elif len(w)+1 < level:
                stack.append((v, w+(v,)))
    ranks = [0, 0]
    for k in range(2, level+1):
        columns = []
        for w in faces[k]:
            column = {}
            for j in range(k):
                t = w[:j]+w[j+1:]
                if all(x != y for x, y in zip(t, t[1:])):
                    assert t in faces[k-1]
                    column[t] = column.get(t, 0)+(-1)**j
            columns.append({t: x for t, x in column.items() if x})
        ranks.append(hx_rank(columns))
    return tuple(len(faces[k])-ranks[k]-ranks[k+1] for k in range(1, level))


def check_returns():
    one, pair = ((),), ((), ())
    for q in range(2, 8):
        g = q+1
        for d in range(1, 4):
            n = q*d+1
            for entries in ([one]*n, [one, pair, one, pair]+[one]*(n-4)
                            if n >= 4 else [one, pair, pair]):
                graph = hx_join(hx_circle(n, d), entries)
                for i in (0, 1):
                    forecast = rx_external(n, d, 1, i, list(map(len, entries)))
                    assert rx_shortest(graph, i) == forecast
        # Equal internal and external birth, then strictly earlier internal birth.
        fibers = [hx_circle(g), pair]+[one]*(g-2)
        for m in (1, 2):
            graph = hx_join(hx_circle(g*m), fibers*m)
            assert rx_shortest(graph, 0) == (g, (1+(m == 1),)+(0,)*(g-2))
        for level in (q, g, g+1):
            assert rx_at_level(graph, 0, level) == rx_at_level(fibers[0], 0, level)
            assert not any(rx_at_level(graph, g, level))
        triples = [((), (), ())]*g
        if 4**q <= 4096:
            assert rx_shortest(hx_join(hx_circle(g), triples), 0) == rx_external(
                g, 1, 1, 0, [3]*g)
        plain = hx_circle(g*2)
        assert rx_shortest(plain, 0) == (g*2, (1,)+(0,)*(2*g-2))
        assert rx_shortest(one, 0) == (0, ())
        assert rx_external(g, 1, 2, 0, [3]*g)[1][-1] == 2**(2*g-1)
    print("returns: heterogeneous first births, ties and escaping periods passed")


# ---- Mixed profiles, relative walk weights and interval models ----
from collections import Counter as sx_C
from fractions import Fraction as sx_Q
from itertools import product as sx_product
from math import prod as sx_prod


def sx_profiles():
    """Compare mixed-window assembly against direct enumeration, including holds."""
    # The target is a single arrow with two two-point ordered fibers.
    # Arbitrary cyclic test words include illegal patterns as in Bowen's definition.
    weights = (sx_Q(1, 9), sx_Q(2, 9), sx_Q(1, 6), sx_Q(1, 2))
    for n in range(3, 7):
        sites = range(n)
        direct, lifted = sx_C(), sx_C()
        for x in sx_product(range(4), repeat=n):
            names = tuple(sorted((x[u-1], x[u], x[(u+1) % n]) for u in sites))
            direct[names] += sx_prod(weights[b] for b in x)
        for y in sx_product(range(2), repeat=n):
            parts = []
            for i in range(2):
                indices = [u for u in sites if y[u] == i]
                terms = []
                for x in sx_product(range(2*i, 2*i+2), repeat=len(indices)):
                    child = dict(zip(indices, x))
                    partial = tuple(tuple((t, child[(u+t) % n]) for t in (-1, 0, 1)
                                          if (u+t) % n in child) for u in sites)
                    terms.append((partial, sx_prod(weights[b] for b in x)))
                parts.append(terms)
            total = 0
            for (a, p), (b, z) in sx_product(*parts):
                pattern = tuple(sorted(tuple(x for _, x in sorted(a[u]+b[u]))
                                       for u in sites))
                lifted[pattern] += p*z
                total += p*z
            assert total == sx_prod((sx_Q(1, 3), sx_Q(2, 3))[i] for i in y)
        assert direct == lifted and sum(lifted.values()) == 1


def sx_runs(q):
    """Decompose lifts over a projected word with unequal runs and child sizes."""
    g = q+1
    sizes = [1+i % 3 for i in range(g)]
    lengths = [min(s, 2) for s in sizes]
    word = tuple(i for i in range(g) for _ in range(lengths[i]))
    alphas = [sx_Q(2*(i+1), g*(g+1)) for i in range(g)]
    a = [[alphas[i]*sx_Q(2*(j+1), s*(s+1)) for j in range(s)]
         for i, s in enumerate(sizes)]
    mass = ways = 1
    for i, s in enumerate(sizes):
        children = [p for p in sx_product(range(s), repeat=lengths[i])
                    if all(u < v for u, v in zip(p, p[1:]))]
        ways *= len(children)
        mass *= sum(sx_prod(a[i][j] for j in p) for p in children)
    actual = count = 0
    for x in sx_product(*(range(sizes[i]) for i in word)):
        if all((word[u] == word[u-1] and x[u-1] < x[u]) or
               (word[u]-word[u-1]) % g == 1 for u in range(len(word))):
            count += 1
            actual += sx_prod(a[i][j] for i, j in zip(word, x))
    assert (count, actual) == (ways, mass)


def sx_source():
    """Source-side image-set summation versus all maps on a small substitution."""
    # Source is two ordered pairs then a singleton. Target is a transitive order.
    cells = ((0, 1), (2, 3), (4,))
    joins = ((0, 1), (0, 2))
    arrows = [(0, 1), (2, 3)] + [(i, j) for a, b in joins
                                  for i in cells[a] for j in cells[b]]
    for d in range(4, 7):
        weight = [sx_Q(2*(i+1), d*(d+1)) for i in range(d)]
        expected = sum(sx_prod(weight[j] for j in x)
                       for x in sx_product(range(d), repeat=5)
                       if all(x[i] < x[j] for i, j in arrows))
        types = []
        for c in cells:
            t = sx_C()
            for x in sx_product(range(d), repeat=len(c)):
                if len(c) == 1 or x[0] < x[1]:
                    t[frozenset(x)] += sx_prod(weight[j] for j in x)
            types.append(t)
        obtained = sum(sx_prod(t[s] for t, s in zip(types, sets))
                       for sets in sx_product(*types)
                       if all(max(sets[a]) < min(sets[b]) for a, b in joins))
        assert expected == obtained > 0


def sx_vertex_count(n, m, r, d):
    """Direct vertex constraints on I(n,r), without assuming increment inequalities."""
    out = [set((i+j) % m for j in range(1, d+1)) for i in range(m)]

    def extend(p):
        return set.intersection(*(out[v] for v in p))

    first = [(0,)]
    for _ in range(1, r):
        first = [p+(b,) for p in first for b in extend(p)]
    count = 0
    for p in first:
        states = sx_C({p: 1})
        for _ in range(n-r):
            new = sx_C()
            for word, c in states.items():
                for b in extend(word):
                    new[word[1:]+(b,)] += c
            states = new
        for word, c in states.items():
            if all(p[j] in out[word[i]] for i in range(r) for j in range(i+1)):
                count += c
    return m*count


def sx_transfer_count(n, m, r, d):
    """Compute the group-ring trace by exact convolution of exponent residues."""
    answer = 0
    for prefix in sx_product(range(1, d+1), repeat=r-1):
        if sum(prefix) >= d:
            continue
        states = sx_C({(prefix, 0): 1})
        for _ in range(n):
            new = sx_C()
            for (word, residue), c in states.items():
                for b in range(1, d+1-sum(word)):
                    new[((word+(b,))[1:], (residue+b) % m)] += c
            states = new
        answer += states[prefix, 0]
    return m*answer


def sx_bridge(m, r, d):
    size = m+(m+2)*r
    for delta in range(m):
        s = [1]*size
        for j in range((delta-size) % m):
            s[m+r-1+j*r] = 2
        assert sum(s) % m == delta and max(sum(s[j:j+r]) for j in range(size)) <= d
        assert s[:m] == [1]*m and s[-r:] == [1]*r


def sx_recurrence(r):
    # For d=r+1, check the linear-word recurrence by counting excess positions.
    words = [sum(all(sum(w[i:i+r]) <= 1 for i in range(n))
                 for w in sx_product(range(2), repeat=n)) for n in range(11)]
    assert all(words[n] == words[n-1]+words[n-r] for n in range(r, len(words)))
    assert all(words[i+j] <= words[i]*words[j] for i in range(6) for j in range(6))
    assert all(words[i+r+j] >= words[i]*words[j] for i in range(3) for j in range(3))


def check_entropy():
    sx_profiles()
    sx_source()
    checks = 0
    for r in range(1, 6):
        sx_recurrence(r)
    for q in range(2, 9):
        sx_runs(q)
        for d in range(1, 5):
            for r in range(1, d+2):
                for a, b in ((1, 1), (2, 1), (1, 2)):
                    n, m = a*(q*r+1), b*(q*d+1)
                    x = sx_vertex_count(n, m, r, d)
                    assert x == sx_transfer_count(n, m, r, d)
                    if r >= d:
                        assert x == (m if r == d and n % m == 0 else 0)
                    elif a == 1 and b == 1:
                        sx_bridge(m, r, d)
                    checks += 1
        # The no-model tower and the proportional target tower.
        for s in range(2, 6):
            for j in range(1, 4):
                t = q*s+1
                assert (t*(s+1)**j) % (s*t) != 0
                n = (q+1)*t*2**j
                m = s*n
                assert m % t == 0 and n % (q+1) == 0 and s*n-1 < m
        d = 2
        n = (q+1)*(q*d+1)
        assert sx_transfer_count(n, d*n, 1, d) == d*n
    print("E  mixed profiles, heterogeneous lifts, exact interval model pairs", checks)

# ---- Structural and spectral checks ----
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def mask_of(indices):
    mask = 0
    for i in indices:
        mask |= 1 << i
    return mask


def bit_rows(graph):
    rows = [mask_of(row) for row in graph]
    assert all(mask.bit_count() == len(row) for mask, row in zip(rows, graph))
    return rows


def transpose(rows):
    rev = [0]*len(rows)
    for i, row in enumerate(rows):
        b = 1 << i
        for j in bits(row):
            rev[j] |= b
    return rev


def step(rows, mask):
    result = 0
    for i in bits(mask):
        result |= rows[i]
    return result


def strong_free(graph, q):
    rows = bit_rows(graph)
    n = len(rows)
    rev = transpose(rows)
    assert all((r & u) == 0 for r, u in zip(rows, rev))
    full = (1 << n)-1
    for a in (rows, rev):
        seen = front = 1
        while front:
            front = step(a, front) & ~seen
            seen |= front
        assert seen == full
    # A walk from i of length <= q closes iff a predecessor is reached
    # at distance < q. Check all roots independently.
    for i in range(n):
        seen = front = 1 << i
        for _ in range(q):
            assert not (front & rev[i])
            front = step(rows, front) & ~seen
            seen |= front
            if not front:
                break
    return rows, rev


def is_prime(rows, rev):
    """Least module containing a pair by repeated distinguishing vertices."""
    n = len(rows)
    full = (1 << n)-1
    for i in range(n-1):
        for j in range(i+1, n):
            closure = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and closure != full:
                z = todo & -todo
                todo ^= z
                k = z.bit_length()-1
                new = ((rows[i] ^ rows[k]) | (rev[i] ^ rev[k])) & ~closure
                closure |= new
                todo |= new
            if closure != full:
                return False
    return True


def score(rows, law, q):
    return [law[x]+q*sum(law[y] for y in bits(row)) for x, row in enumerate(rows)]


def verify_packet(rows, rev, q, w, p, val):
    assert sum(w) == sum(p) == 1 and min(w+p) >= 0
    a, b = score(rows, w, q), score(rev, p, q)
    assert min(a) == val == max(b)
    assert all(v == val or t == 0 for v, t in zip(a, p))
    assert all(v == val or t == 0 for v, t in zip(b, w))
    return a, b


def cover_check(graph, base, proj):
    assert len(graph) == len(proj)
    assert len(set(Counter(proj).values())) == 1 and set(proj) == set(range(len(base)))
    for a, b in ((bit_rows(graph), bit_rows(base)),
                 (transpose(bit_rows(graph)), transpose(bit_rows(base)))):
        for i, r in enumerate(a):
            assert sorted(proj[x] for x in bits(r)) == list(bits(b[proj[i]]))


def count_below(lap, t):
    """Inertia by symmetric elimination. Nonintegral rational t cannot be an eigenvalue."""
    n = len(lap)
    a = [[Q(lap[i][j])-t*(i == j) for j in range(n)] for i in range(n)]
    neg = 0
    for i in range(n):
        # Every principal minor is nonzero by the monic polynomial argument.
        pivot = a[i][i]
        assert pivot
        neg += int(pivot < 0)
        for k in range(i+1, n):
            if a[k][i]:
                scale = a[k][i]/pivot
                for j in range(i+1, n):
                    a[k][j] -= scale*a[i][j]
    return neg


def spectral_sample(n, d):
    graph = hx_circle(n, d)
    und = {(i, j): 1 for i, row in enumerate(graph) for j in row}
    und.update({(j, i): 1 for i, j in tuple(und)})
    lap = ct_lap(n, und)
    # Multiply Laurent symbols in Z[z]/(z^n-1) vs direct Laplacian powers.
    coeff = {0: 2*d}
    for j in range(1, d+1):
        coeff[j] = coeff[-j] = -1
    poly = Counter({0: 1})
    vec = [1]+[0]*(n-1)
    for _ in range(6):
        temp = Counter()
        for i, v in poly.items():
            for j, a in coeff.items():
                temp[(i+j) % n] += v*a
        poly = temp
        vec = [sum(v*w for v, w in zip(row, vec)) for row in lap]
        assert vec == [poly[i] for i in range(n)]
    # (T1a) first moments for the incidence matrix with a rational scale.
    K = 4*d+1
    v = [1]+[0]*(n-1)
    previous = 0
    for m in range(1, 10):
        v = [K*v[i]-sum(x*y for x, y in zip(row, v)) for i, row in enumerate(lap)]
        estimate = 1-Q(v[0], K**m)
        assert previous < estimate <= Q(n-1, n)
        previous = estimate
    # Positive eigenvalue product is the sum of codimension-one principal minors.
    detp = n*ct_minor(lap, 0)  # all equal by translation
    assert detp.denominator == 1 and detp >= 1
    if d == 1:
        assert detp == n*n
        for j in range(1, 2*n+1):
            assert sum((x+j) % n == x for x in range(n)) == n*(j % n == 0)
    for a in (2, 5, 13, 64, 257):
        count = count_below(lap, Q(1, a))-1
        assert 0 <= count and a*count**2 <= 16*n*n
        assert a**count <= (4*d)**n


def check_towers():
    for q in range(2, 9):
        g = q+1
        for d in range(1, 4):
            n = q*d+1
            base = hx_circle(n, d)
            spectral_sample(n, d)
            for m in range(1, 4):
                graph = hx_circle(n*m, d)
                cover_check(graph, base, [i % n for i in range(m*n)])
                rows, rev = strong_free(graph, q)
                w = [Q(1, m*n)]*(m*n)
                verify_packet(rows, rev, q, w, w, Q(1, m))
                assert len(set(ct_reach(m*n, ((i, j) for i, row in enumerate(graph)
                                              for j in row), True))) == 1
                assert hx_betti(graph, 1, False)[1] == 1
                assert hx_betti(graph, 1, True)[1] == 1
                # All non-unit arcs admit a distinct triangular pivot.
                assert sum(len(row)-1 for row in graph) == m*n*(d-1)
        for m in (g, g+1):
            # A cycle of m sites with a private g-gon at each site.
            graph = []
            for i in range(m):
                for j in range(g):
                    row = [i*g+(j+1) % g]
                    if j == 0:
                        row.append(((i+1) % m)*g)
                    graph.append(tuple(row))
            strong_free(graph, q)
            for flag in (False, True):
                assert hx_betti(graph, 2, flag) == (1, m+1, 0)
            assert sum(map(len, graph))-len(graph) == m
        # Labeled separating covers on regular permutation sheets. For two
        # positive letters, residues 1 and a on a cyclic deck need not give a
        # tree, but a noncommuting lift separates all pairs of two-step words.
        p = 7
        group = [(a, b) for a in (1, 2, 4) for b in range(p)]
        idx = {ab: i for i, ab in enumerate(group)}
        def right(i, letter):
            a, b = group[i]
            c, e = letter
            return idx[a*c % p, (a*e+b) % p]
        letters = [(2, 0), (2, 1)]
        n = 2*q+1
        graph = [tuple(((i+d) % n)*len(group)+right(x, letter)
                       for d, letter in enumerate(letters, 1))
                 for i in range(n) for x in range(len(group))]
        cover_check(graph, hx_circle(n, 2), [i for i in range(n) for _ in group])
        for row in graph:
            paths = [z for y in row for z in graph[y]]
            assert len(set(paths)) == 4 and set(row).isdisjoint(paths)
        # Connectivity may vary with the period, so retain the exact b0 term.
        comps = len(set(ct_reach(len(graph), ((i, j) for i, row in enumerate(graph)
                                              for j in row), True)))
        for flag in (False, True):
            assert hx_betti(graph, 2, flag) == (comps, len(graph)+comps, 0)
        # The one-exit sharp bound as a weighted period mixture.
        periods = [g, g+1, 2*g]
        size = sum(periods)
        assert Q(len(periods), size) < Q(1, g)
        assert prod(periods)**g <= g**size
    print("T  cyclic, private-cycle and noncommuting covers, torsion and rational inertia passed")


# ---- Two CH criteria, moment bounds and support obstructions ----
def check_unicycles():
    scans = 0
    for q in range(2, 9):
        for d in (1, 2):
            n = q*d+1
            base = hx_circle(n, d)
            for graph in (base, (base[0][:1],)+base[1:]) if d > 1 else (base,):
                degrees = list(map(len, graph))
                rows, rev = strong_free(graph, q)
                lap = ct_lap(n, {(i, j): 1 for i, r in enumerate(graph) for j in r})
                trees = [ct_minor(lap, i) for i in range(n)]
                h = [0]*n
                census = Counter()
                for parent in product(*graph):
                    scans += 1
                    # A functional digraph has one cycle iff the orbit reached
                    # from 0 attracts every vertex. Peel the noncycle leaves.
                    deg = [0]*n
                    for x in parent:
                        deg[x] += 1
                    leaves = [i for i in range(n) if not deg[i]]
                    for i in leaves:
                        x = parent[i]
                        deg[x] -= 1
                        if not deg[x]:
                            leaves.append(x)
                    core = [i for i in range(n) if deg[i]]
                    v = parent[core[0]]
                    count = 1
                    while v != core[0]:
                        count += 1
                        v = parent[v]
                    if len(core) != count:
                        continue
                    assert count >= q+1
                    census[tuple(core)] += 1
                    for i in core:
                        h[i] += 1
                assert h == [d0*t for d0, t in zip(degrees, trees)]
                assert h == [sum(trees[x] for x in bits(mask)) for mask in rev]
                cost = {c: sum(Q(1, degrees[x]) for x in c) for c in census}
                total = sum(cost[c]*a for c, a in census.items())
                assert total == sum(trees)
                p = [a/total for a in trees]
                values = score(rev, p, q)
                for y in range(n):
                    reserve = sum(a*(cost[c]-(q+Q(1, degrees[y]))*(y in c))
                                  for c, a in census.items())
                    assert reserve == total*(1-values[y])
                b = sum(len(c)*a for c, a in census.items())/total
                assert b == sum(a*u for a, u in zip(p, degrees))
                mean = (1+q*b)/n
                var = sum((v-mean)**2 for v in values)/n
                assert mean == sum(values)/n
                assert (max(values)-mean)**2 <= (n-1)*var
                if mean <= 1 and (n-1)*var <= (1-mean)**2:
                    assert max(values) <= 1
                if graph == base:
                    assert mean == 1 and var == 0
                    verify_packet(rows, rev, q, p, p, 1)
    print("W  enumerated functional digraphs vs rooted cofactors", scans)


def shortcut_components(rows):
    cut = [row & ~step(rows, row) for row in rows]
    both = [a | b for a, b in zip(cut, transpose(cut))]
    unseen = (1 << len(rows))-1
    groups = []
    while unseen:
        comp = front = unseen & -unseen
        while front:
            front = step(both, front) & ~comp
            comp |= front
        unseen &= ~comp
        groups.append(comp)
    return groups


def extension(core):
    s = len(core)
    out = [tuple(row)+tuple(s+i for i in row) for row in core]
    return tuple(out+[(x,)+tuple(row) for x, row in enumerate(core)])


def check_pair(q, t, kind, flip):
    g = q+1
    a, n, b = q*t+1, g*(q*t+1), g*t+1
    assert n == q*b+1 and b == a+t
    selector = [(i % 2) ^ flip for i in range(g)]
    if kind == "A":
        nested = hx_join(hx_circle(g), [hx_circle(a, t)]*g)
        cells = [nested if v else hx_circle(n, b) for v in selector]
    else:
        cells = [hx_circle(q*(t+v)+1, t+v) for v in selector]
    core = hx_join(hx_circle(g), cells)
    s = len(core)
    graph = extension(core)
    rows, rev = strong_free(graph, q)
    sub = bit_rows(core)
    back = transpose(sub)
    ground = (1 << s)-1
    assert all(rows[x] == sub[x] | (sub[x] << s) and
               rows[x+s] == (sub[x] | (1 << x)) and rev[x+s] == back[x]
               for x in range(s))
    # The preceding identities and strength force module closure as in S2.
    # Also run an independent exhaustive distinguishing closure on small pairs.
    if s <= 70:
        assert is_prime(rows, rev)
    assert len({r.bit_count() for r in rows}) > 1
    assert len({r.bit_count() for r in rev}) > 1
    assert sum(r.bit_count()-a0.bit_count() for r, a0 in zip(rev[:s], rows[:s])) == s
    assert max((1+q*r.bit_count()) for r in rev) > 2*s
    assert all((rows[x] >> s) == 0 for x in range(s, 2*s))
    # Every open star contains an edge, excluding representative layers.
    for row in rows:
        u = (row & -row).bit_length()-1
        assert (row & rows[u]) or any(rows[y] & row for y in bits(row))
    starts = [sum(map(len, cells[:i])) for i in range(g)]
    assert all((rows[x] >> y) & 1 for x, y in zip(starts, starts[1:]+starts[:1]))
    assert rows[starts[-1]] & (1 << (s+starts[0]))
    assert rows[s+starts[0]] & (1 << starts[0])
    # Positive primal and dual on the core, strict complementary slackness off it.
    sizes = list(map(len, cells))
    tags = [i for i, size in enumerate(sizes) for _ in range(size)]
    p = [Q(1, g*sizes[i]) for i in tags]
    law = p+[Q(0)]*s
    sc, loads = verify_packet(rows, rev, q, law, law, 1)
    assert sc[s:] == [1+(q-1)*x for x in p]
    assert loads[s:] == [1-x for x in p]
    assert sc[:s] == loads[:s] == [1]*s and min(p) > 0
    # Complementarity and diagonal congruence give uniqueness. Test both
    # inverse signs directly too on small nonsingular instances.
    if s <= 30:
        inv = hx_inverse([[int(i == j)+q*((sub[i] >> j) & 1)
                           for j in range(s)] for i in range(s)])
        assert [sum(r) for r in inv] == [sum(r) for r in zip(*inv)] == p
    assert min(r.bit_count() for r in back) > 1
    # A's tree law is determined by (W5) and irreducibility.
    tree = [Q(1, sizes[i]*sizes[(i+1) % g]) for i in tags]
    tree_sum = sum(tree)
    tree = [z/tree_sum for z in tree]
    degrees = list(map(int.bit_count, sub))
    assert all(sum(tree[y] for y in bits(back[x])) == d*tree[x]
               for x, d in enumerate(degrees))
    z = [(1+q*d)*tree[x] for x, d in enumerate(degrees)]
    mean = sum(z)/s
    var = sum((v-mean)**2 for v in z)/s
    assert (max(z)-mean)**2 <= (s-1)*var
    passed = mean <= 1 and (1-mean)**2 >= (s-1)*var
    assert passed == (kind == "A") == (tree == p)
    # B's projection, including the actual componentwise excess bounds.
    comps = shortcut_components(sub)
    sizes_b = [v.bit_count() for v in comps]
    assert sum(comps) == ground
    projected = [None]*s
    good = True
    for i, component in enumerate(comps):
        m = sizes_b[i]
        active = tuple(bits(component))
        for y in active:
            projected[y] = Q(1, m*len(comps))
        own = [(back[y] & component).bit_count() for y in active]
        excess = sum(own)-m+1
        assert excess >= 0
        av = Q(m-1+excess, m)
        variance = sum((x-av)**2 for x in own)/m
        f = sum(Q(max((back[y] & part).bit_count() for y in active), sizes_b[j])
                for j, part in enumerate(comps) if i != j)
        margin = (len(comps)-q*f)*m-1-q*av
        good &= margin >= 0 and margin**2 >= q*q*(m-1)*variance
    assert good == (kind == "B") == (projected == p)
    if kind == "A":
        assert set(sizes_b) == {a, n} and s == q*(n+b)+1
        # Last core tail fails in any putative survivor order, even on supersets.
        assert len(set(p)) == 1 and max(degrees) == n+b
        assert min((step(back, sub[x]) & ~(1 << x)).bit_count()
                   for x in range(s)) >= 2*n-1 >= n+b
    else:
        assert sizes_b == sizes and len(set(p)) == 2
        assert any(sizes[i] != sizes[(i+1) % g] for i in range(g))
    return 2*s


def check_separations():
    orders = []
    for q, t in product(range(2, 7), (1, 2)):
        for kind in "AB":
            orders.append(check_pair(q, t, kind, (q+t) % 2))
    print("S  prime extension tests, both directions", len(orders), "max order", max(orders))


# ---- Common orbits, unequal values and one scalar of extra information ----
def polygon_family(k, j, length):
    graph = []
    for r in range(k):
        for t in range(length):
            start = r*length
            if r >= j:
                graph.append((start+(t+1) % length,))
            elif t % 2:
                graph.append(())
            else:
                graph.append((start+(t+1) % length, start+(t-1) % length))
    return tuple(graph)


def check_blindness():
    checked = direct = 0
    for q in range(2, 9):
        g = q+1
        for k in range(1, 4):
            length = 2*((q+3)//2)
            assert length >= q+2 and length % 2 == 0
            h = k*length
            for m in (1, 2):
                N = g*m
                common = None
                values, variances, observations = [], [], set()
                for j in range(k+1):
                    child = polygon_family(k, j, length)
                    assert sum(map(len, child)) == h
                    assert hx_betti(child, 3, True) == (k, k, 0, 0)
                    base = hx_join(hx_circle(g), [child]*g)
                    graph = hx_join(hx_circle(N), [child]*N)
                    cover_check(graph, base, [i % (g*h) for i in range(N*h)])
                    rows, rev = strong_free(graph, q)
                    weak = tuple(a | b for a, b in zip(rows, rev))
                    if common is None:
                        common = weak
                    assert common == weak
                    path = [(r*h)+u for u in range(h) for r in range(N)]
                    assert all((rows[i] >> v) & 1 for i, v in zip(path, path[1:]+path[:1]))
                    assert len(set(path)) == N*h
                    assert sum(map(len, graph)) == N*h*(h+1)
                    assert sum(map(len, graph))-len(graph)+1 == N*h*h+1
                    # Verify the substitution polynomial coefficient by coefficient.
                    expected = (1, 1+N*k*(k-1), N*(k+2*k*(k-1)), N*k*k, 0)
                    assert hx_interval(1, [child]*N, 4) == expected
                    if len(graph)*((h+1)**2) <= 3600:
                        assert hx_betti(graph, 4, True) == expected
                        assert hx_betti(graph, 1, False) == (1, 1)
                        direct += 1
                    if len(graph)*(h+1)**3 <= 5000:
                        assert hx_betti(graph, 2, False) == (1, 1, 0)
                    mass = Q((k-j)*length, g)+Q(j*length, 2)
                    local = [Q(u % 2) if r < j else Q(1, g)
                             for r in range(k) for u in range(length)]
                    assert sum(local) == mass
                    law = [v/mass for v in local]
                    c = bit_rows(child)
                    verify_packet(c, transpose(c), q, law, law, 1/mass)
                    val = (q+1/mass)/N
                    full_law = [v/N for v in law]*N
                    verify_packet(rows, rev, q, full_law, full_law, val)
                    assert 1/(val*len(graph)) == 1/(h*(q+1/mass))
                    values.append(val)
                    deg = list(map(len, graph))
                    assert Counter(deg) == Counter(map(int.bit_count, rev))
                    assert deg.count(h) == deg.count(h+2) == N*j*length//2
                    moment = Q(sum((d-h-1)**2 for d in deg), len(graph))
                    variances.append(moment)
                    assert moment == Q(j, k)
                    assert Q(sum(d*(1+q*d) for d in deg), len(graph)) == (
                        h+1+q*(moment+(h+1)**2))
                    recovered = h*((1-moment)/g+moment/2)
                    assert (q+1/recovered)/N == val
                    hist = tuple(sorted(Counter(deg).items()))
                    observations.add(hist)
                    checked += 1
                assert all(x > y for x, y in zip(values, values[1:]))
                assert len(set(variances)) == len(observations) == k+1
    print("B  blindness and recovery models", checked, "direct ambient rank pairs", direct)


def check_strong_layers():
    count = 0
    for q in range(2, 7):
        a = q+1
        length = 2*((q+3)//2)
        for k in (1, 2):
            h = k*length
            s = a*h
            for m in (1, 2):
                n = a*m
                weak = None
                previous = None
                for j in range(k+1):
                    child = polygon_family(k, j, length)
                    layer = hx_join(hx_circle(a), [child]*a)
                    strong_free(layer, q)
                    graph = hx_join(hx_circle(n), [layer]*n)
                    cover_check(graph, hx_join(hx_circle(a), [layer]*a),
                                [i % (a*s) for i in range(n*s)])
                    rows = bit_rows(graph)
                    rev = transpose(rows)
                    unoriented = [x | y for x, y in zip(rows, rev)]
                    if weak is None:
                        weak = unoriented
                    assert weak == unoriented
                    mean = s+h+1
                    assert sum(map(len, graph)) == n*s*mean
                    assert sum((len(row)-mean)**2 for row in graph)*k == n*s*j
                    # Two exact nested layer laws, verified on every vertex.
                    local = [Q(u % 2) if r < j else Q(1, a)
                             for r in range(k) for u in range(length)]
                    L = sum(local)
                    V = (q+1/L)/a
                    val = (q+V)/n
                    if previous is not None:
                        assert previous > val
                    previous = val
                    # Integer weights avoid repeating a rational addition at every arc.
                    w = [int(a*x) for x in local]*(n*a)
                    assert min(score(rows, w, q)) == max(score(rev, w, q)) == val*sum(w)
                    assert 1/(s*n*val) == 1/(s*(q+V))
                    # Check the common Betti series by actual child flag ranks.
                    R = (0, k-1, k)
                    U = hx_sum([(0,)+R, hx_product([R, R], 4)], 4)
                    marked = hx_sum([(0, 0, 1), tuple(a*x for x in U)], 4)
                    reduced = hx_reduced(layer, 4, True)
                    assert reduced == marked
                    zR = (0,)+marked
                    outer = hx_sum([zR, hx_product([marked, marked], 8)], 8)
                    predicted = hx_sum([(0, 1, 1), tuple(n*x for x in outer)], 8)
                    assert hx_interval(1, [layer]*n, 7) == predicted[1:]
                    # Across consecutive layers the minimum positive skeleton
                    # consists of a Hamilton cycle per layer plus a single edge.
                    circuit = [r*h+u for u in range(h) for r in range(a)]
                    assert all(y in layer[x] for x, y in zip(circuit, circuit[1:]+circuit[:1]))
                    assert all(((i+1)*s) in graph[i*s] for i in range(n-1))
                    count += 1
    print("B6 same positive reachability, nested substitution models", count)


def check_repairs():
    """Horizon repair cost and the strong-generator union polynomial."""
    for n in range(3, 6):
        allowed = [(i, j) for i in range(n) for j in range(n) if i != j]
        core = [(i, (i+1) % n) for i in range(n)]
        prices = {(i, j): 1+(3*i+j) % 5 for i, j in allowed}
        for weak in (True, False):
            menu = [(x, y) for x, y in allowed if x < y] if weak else core
            def cost(x, y):
                return min(prices[x, y], prices[y, x]) if weak else prices[x, y]
            best = repaired = None
            for b in range(1 << len(menu)):
                selected = [menu[i] for i in bits(b)]
                reach = ct_reach(n, selected, weak)
                value = sum(cost(x, y) for x, y in selected)
                penalty = sum(cost(x, y) for x, y in core if not (reach[x] >> y) & 1)
                if not penalty:
                    best = value if best is None else min(best, value)
                repaired = value+penalty if repaired is None else min(repaired, value+penalty)
            assert best == repaired
        # Work in the complete menu at cutoff n-1. Any minimizing strong,
        # admissible subset contains a Hamilton cycle, with no chords allowed.
        if n <= 4:
            trees_in, trees_out = [], []
            best = None
            for b in range(1 << len(allowed)):
                if b.bit_count() < n-1:
                    continue
                subset = [allowed[i] for i in bits(b)]
                reach = ct_reach(n, subset)
                if len(subset) == n-1:
                    if all(row & 1 for row in reach):
                        trees_in.append(b)
                    if reach[0] == (1 << n)-1:
                        trees_out.append(b)
                elif len(set(reach)) == 1 and ct_free(n, subset, n-1):
                    value = sum(prices[e] for e in subset)
                    best = value if best is None else min(value, best)
            unions = {a | b for a in trees_in for b in trees_out}
            candidates = [[allowed[i] for i in bits(mask)] for mask in unions]
            assert min(sum(prices[e] for e in edges) for edges in candidates
                       if ct_free(n, edges, n-1)) == best
    print("C8  finite horizon repair and priced tree unions passed")


def main():
    check_cost()
    check_repairs()
    check_towers()
    check_homology()
    check_returns()
    check_entropy()
    check_unicycles()
    check_separations()
    check_blindness()
    check_strong_layers()
    print("PASS  Pillar 77  |  exact integer and rational arithmetic")


if __name__ == "__main__":
    main()

