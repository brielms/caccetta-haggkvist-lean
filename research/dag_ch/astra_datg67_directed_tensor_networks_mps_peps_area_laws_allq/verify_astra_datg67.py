#!/usr/bin/env python3
"""Exact finite checks for Directed walk tensors and the first allowed return.

No numerical eigensolvers. Powers, rational factorizations, character ranks,
legal-word components and explicit witnesses check instances of the formulas.
The all-parameter proofs are in report.md.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, gcd


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matrix(adj, stay=0, move=1):
    return [[stay * (i == j) + move * (j in row) for j in range(len(adj))]
            for i, row in enumerate(adj)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in cols]
            for row in a]


def plus(a, b, k=1):
    return [[x + k*y for x, y in zip(row, line)] for row, line in zip(a, b)]


def trans(a):
    return [list(col) for col in zip(*a)]


def inverse_det(a):
    """Independent rational Gauss-Jordan inverse and determinant."""
    n = len(a)
    aug = [[F(x) for x in row + unit] for row, unit in zip(a, eye(n))]
    det = F(1)
    for i in range(n):
        pivot = next(j for j in range(i, n) if aug[j][i])
        if i != pivot:
            aug[i], aug[pivot] = aug[pivot], aug[i]
            det *= -1
        value = aug[i][i]
        det *= value
        aug[i] = [x / value for x in aug[i]]
        for j in range(n):
            if j != i and aug[j][i]:
                aji = aug[j][i]
                aug[j] = [x - aji*y for x, y in zip(aug[j], aug[i])]
    return [row[n:] for row in aug], det


def interval(n, d):
    return [[(i + k) % n for k in range(1, d+1)] for i in range(n)]


def substitute(base, children):
    cells, slot = [], []
    for i, child in enumerate(children):
        cells.append(list(range(len(slot), len(slot) + len(child))))
        slot += [i] * len(child)
    graph = []
    for i, child in enumerate(children):
        cross = [x for j in base[i] for x in cells[j]]
        for row in child:
            graph.append([cells[i][j] for j in row] + cross)
    return graph, cells, slot


def first_full(adj, cap):
    """Boolean support products, retaining all diagonal tests."""
    rows = [sum(1 << j for j in row) for row in adj]
    old = [1 << i for i in range(len(adj))]
    for step in range(1, cap+1):
        new = []
        for row in adj:
            mask = 0
            for j in row:
                mask |= old[j]
            new.append(mask)
        if all(mask == (1 << len(adj)) - 1 for mask in new):
            return step
        if step > 1 and new == rows:
            return None
        old = new
    return None


def check_walks():
    for q in (2, 3, 5, 8):
        for d in (1, 2, 3, q+1):
            n = q*d+1
            a = interval(n, d)
            assert first_full(a, 2*n) == ((q*d+d-2)//(d-1) if d > 1 else None)
            assert first_full([row+[i] for i, row in enumerate(a)], n) == q
            _, det = inverse_det(matrix(a, 1, q))
            assert det.denominator == 1 and det.numerator % q == 1
            mask = [sum(1 << j for j in row) for row in a]
            for s in range(n+1):
                left = (1 << s)-1
                right = ((1 << n)-1) ^ left
                assert bl_rank(mask, left, right) == bl_rank(mask, right, left) == min(s, n-s, d)
        b, child = interval(2*q+1, 2), interval(q+1, 1)
        tower, cells, _ = substitute(b, [child] * len(b))
        assert first_full(tower, q+1) == q+1
        rows = [sum(1 << j for j in row) for row in tower]
        for count, answer in ((1, len(b)), (len(child), 2)):
            left = sum(1 << c[0] for c in cells) if count == 1 else sum(
                1 << x for cell in cells[:q] for x in cell)
            right = ((1 << len(tower))-1) ^ left
            assert bl_rank(rows, left, right) == bl_rank(rows, right, left) == answer

    # Enumerate weighted edge words, independently of the matrix multiplications.
    for q in (2, 4):
        n = 2*q+1
        graph = interval(n, 2)
        for w in (matrix(graph), matrix(graph, 1, q)):
            powers = [eye(n)]
            for _ in range(q+2):
                powers.append(mul(powers[-1], w))
            for length in (2, q+1, q+2):
                cut = length//2
                open_mass, ring = [0]*n, [[0]*n for _ in range(n)]
                words = [((i,), 1) for i in range(n)]
                for _ in range(length):
                    words = [(path+(j,), wt*v) for path, wt in words
                             for j, v in enumerate(w[path[-1]]) if v]
                for path, wt in words:
                    open_mass[path[cut]] += (path[0]+1)*(n-path[-1])*wt
                    if path[0] == path[-1]:
                        ring[path[0]][path[cut]] += wt
                a, b = powers[cut], powers[length-cut]
                for i in range(n):
                    assert open_mass[i] == (sum((j+1)*a[j][i] for j in range(n)) *
                                            sum((n-j)*b[i][j] for j in range(n)))
                    for j in range(n):
                        assert ring[i][j] == a[i][j]*b[j][i]
                assert sum(map(sum, ring)) == sum(powers[length][i][i] for i in range(n))
    print("Time-cut masses, primitive indices, shifted MPO and spatial ranks verified.")


def check_renormalization():
    # Check the full resolvent, including endpoints, on unequal fibers.
    for q in (2, 3, 5):
        base = interval(q+1, 1)
        children = [interval(q+1, 1), [[], []], [[1], []]] + [[[]] for _ in range(q-2)]
        a, cells, slot = substitute(base, children)
        internal, _, _ = substitute([[] for _ in base], children)
        n = len(a)
        lift = [[int(i == j) for j in range(len(base))] for i in slot]
        for stay, move in ((0, 1), (1, q), (1, q*q)):
            z = F(1, 2*n*(move+1))
            exact, det = inverse_det(plus(eye(n), matrix(a, stay, move), -z))
            r, small_det = inverse_det(plus(eye(n), matrix(internal, stay, move), -z))
            c = matrix(base, 0, z*move)
            f = mul(mul(trans(lift), r), lift)
            h, coarse_det = inverse_det(plus(eye(len(base)), mul(c, f), -1))
            correction = mul(mul(mul(r, lift), mul(h, c)), mul(trans(lift), r))
            assert exact == plus(r, correction) and det == small_det*coarse_det
            assert all(f[i][j] == 0 for i in range(len(cells)) for j in range(i))
    print("Heterogeneous transfer resolvents and determinants verified.")

def bl_graph(g, rows, reverse_star):
    graph = []
    for i in range(g):
        h, j = 9 * i, 9 * ((i + 1) % g)
        graph.append(list(range(j, j + 9)) + (list(range(h + 1, h + 9)) if reverse_star else []))
        for row in rows:
            graph.append([j] + [j + 1 + a for a in row] + ([] if reverse_star else [h]))
    return graph


def bl_transpose(graph):
    rev = [[] for _ in graph]
    for x, row in enumerate(graph):
        assert x not in row and len(row) == len(set(row))
        for y in row:
            rev[y].append(x)
    return rev


def bl_prime_strong(graph, rev):
    n = len(graph)
    for adj in (graph, rev):
        seen, queue = {0}, [0]
        for x in queue:
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        assert len(seen) == n
    out = [sum(1 << y for y in row) for row in graph]
    inc = [sum(1 << y for y in row) for row in rev]
    full = (1 << n) - 1
    # Close each pair under all outside vertices distinguishing it from its anchor.
    for x in range(n):
        diff = [(out[x] ^ out[y]) | (inc[x] ^ inc[y]) for y in range(n)]
        for y in range(x + 1, n):
            todo = 1 << y
            seen_bits = todo | (1 << x)
            while todo and seen_bits != full:
                bit = todo & -todo
                new = diff[bit.bit_length() - 1] & ~seen_bits
                seen_bits |= new
                todo = (todo ^ bit) | new
            assert seen_bits == full


def bl_rank(rows, s, t):
    basis = {}
    while s:
        bit = s & -s
        s ^= bit
        r = rows[bit.bit_length() - 1] & t
        while r:
            j = r.bit_length() - 1
            if j not in basis:
                basis[j] = r
                break
            r ^= basis[j]
    return len(basis)


def bl_cuts(graphs, power, g):
    n = len(graphs[0])
    colors = []
    for graph, paths in zip(graphs, power):
        short = [sum(1 << y for y in row if paths[y][x]) for x, row in enumerate(graph)]
        other = [sum(1 << y for y in row if not paths[y][x]) for x, row in enumerate(graph)]
        for x, row in enumerate(graph):
            for y in row:
                assert bool(paths[y][x]) == (x // 9 != y // 9)
        colors.append((short, other))
    assert colors[0][0] == colors[1][0]
    assert all((colors[0][1][x] >> y & 1) == (colors[1][1][y] >> x & 1)
               for x, y in product(range(n), repeat=2))
    masks = {1 << x for x in range(n)}
    masks.update((1 << x) - 1 for x in range(1, n))
    for p in (2, 3, 5, 7, 9, g + 1):
        for a in range(p):
            masks.add(sum(1 << x for x in range(n) if (x * x + 3 * x + a) % p < p // 2))
    for s in masks:
        t = ((1 << n) - 1) ^ s
        ranks = [tuple(bl_rank(b, s, t) + bl_rank(b, t, s) for b in pair) for pair in colors]
        assert ranks[0] == ranks[1]


def bl_perron(graph, rev, reverse_star):
    # Pairs represent a+b*lambda in Z[lambda], lambda^2=4*lambda+13.
    r = [(-1, 1) if x % 9 else (8, 0) for x in range(len(graph))]
    l = [(1, 0) if x % 9 else (-3, 1) for x in range(len(graph))]
    if reverse_star:
        l, r = r, l
    for adj, v in ((graph, r), (rev, l)):
        for row, (a, b) in zip(adj, v):
            assert tuple(sum(v[y][i] for y in row) for i in (0, 1)) == (13 * b, a + 4 * b)
    return l, r


def bl_powers(graph, rev, limit):
    n = len(graph)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(limit):
        power = [[sum(row[i] for i in col) for col in rev] for row in power]
        yield power


def check_blindness():
    rows = [tuple(map(int, s)) for s in ('235', '012', '234', '345', '146', '567', '067', '017')]
    cols = [tuple(i for i, row in enumerate(rows) if j in row) for j in range(8)]
    for family, answer in ((rows, [0, 1, 1, 2, 2, 2, 2, 2]), (cols, [1, 1, 1, 1, 1, 2, 2, 3])):
        assert len(set(family)) == 8 and all(len(set(r)) == 3 for r in family)
        assert sorted(sum(len(set(r) & set(s)) == 2 for s in family) for r in family) == answer
    for q in (2, 3, 5, 7):
        g = q + 1
        n = 9 * g
        graphs = [bl_graph(g, rows, flag) for flag in (False, True)]
        revs = [bl_transpose(graph) for graph in graphs]
        assert [max(map(len, graph)) for graph in graphs] == [9, 17]
        perron = []
        for flag, (graph, rev) in enumerate(zip(graphs, revs)):
            bl_prime_strong(graph, rev)
            assert any(len(a) != len(b) for a, b in zip(graph, rev))
            assert len(set(map(len, graph))) == 2
            w = [F(int(x % 9 == 0), g) for x in range(n)]
            p = [F(int(x % 9 != 0), 8 * g) for x in range(n)] if flag else w
            assert sum(w) == sum(p) == 1
            lo = min(w[x] + q * sum(w[y] for y in row) for x, row in enumerate(graph))
            hi = max(p[x] + q * sum(p[y] for y in row) for x, row in enumerate(rev))
            assert lo == hi == (F(q, g) if flag else 1)
            perron.append(bl_perron(graph, rev, flag))
        swap = []
        (l, r), (ll, rr) = perron
        for x, y in product(range(n), repeat=2):
            a, b = x % 9, y % 9
            u, v = (x - a + b, y - b + a) if bool(a) != bool(b) else (x, y)
            assert (l[x], r[y]) == (rr[v], ll[u])
            swap.append((x, y, u, v))
        assert len({(u, v) for _, _, u, v in swap}) == n * n
        assert all(swap[y * n + x][2:] == (v, u) for x, y, u, v in swap)
        powers = list(zip(*(bl_powers(graph, rev, 9) for graph, rev in zip(graphs, revs))))
        for k, (a, b) in enumerate(powers, 1):
            assert all(a[x][y] == b[u][v] for x, y, u, v in swap)
            ta, tb = (sum(m[x][x] for x in range(n)) for m in (a, b))
            assert ta == tb
            if k <= g:
                assert (ta == 0) == (k < g)
        bl_cuts(graphs, powers[q - 1], g)
        for k in range(1, 9):
            a, b = powers[k - 1]
            for h in range(1, 10 - k):
                c, d = powers[h - 1]
                assert all(a[x][y] * c[y][x] == b[u][v] * d[v][u] for x, y, u, v in swap)
                assert sum(a[x][y] * c[y][x] for x, y, _, _ in swap) == sum(
                    powers[k + h - 1][0][x][x] for x in range(n))


def pa_interval(q, d):
    n = q * d + 1
    return [set((x + j) % n for j in range(1, d + 1)) for x in range(n)]


def pa_ring(adj, r):
    """List valid rooted words, then construct all single-site update classes."""
    words = [(x,) for x in range(len(adj))]
    for _ in range(r - 1):
        words = [w + (y,) for w in words for y in adj[w[-1]]]
    words = [w for w in words if w[0] in adj[w[-1]]]
    classes = [{} for _ in range(r)]
    for w in words:
        for k in range(r):
            classes[k].setdefault(w[:k] + w[k+1:], []).append(w)
    hops = {w: set() for w in words}
    for table in classes:
        for bucket in table.values():
            for w in bucket:
                hops[w].update(bucket)
                hops[w].discard(w)
    unseen = set(words)
    components = 0
    while unseen:
        components += 1
        stack = [unseen.pop()]
        while stack:
            fresh = hops[stack.pop()] & unseen
            unseen.difference_update(fresh)
            stack.extend(fresh)
    return classes, hops, components


def pa_unfold(adj, classes, hops):
    """The directed +1 defect switch visits every rooted word exactly once."""
    n = len(adj)
    r = len(classes)
    period = r * n
    first = next(iter(hops))
    seen = set()
    w = first
    for _ in range(period):
        assert w not in seen and len(hops[w]) == 2
        seen.add(w)
        token = [j for j in range(r) if (w[(j+1) % r] - w[j]) % n == 1]
        assert len(token) == 1
        k = (token[0] + 1) % r
        options = classes[k][w[:k] + w[k+1:]]
        assert len(options) == 2
        z, = set(options) - {w}
        assert z[k] == (w[k] + 1) % n
        w = z
    assert w == first and seen == hops.keys()


def pa_substitution(q, sizes):
    base = pa_interval(q, 2)
    r = q + 1
    fibers = [list(range(sum(sizes[:i]), sum(sizes[:i+1]))) for i in range(len(base))]
    macro = [i for i, cell in enumerate(fibers) for _ in cell]
    fine = [{y for j in base[i] for y in fibers[j]} for i in macro]
    for cell in fibers:
        if len(cell) == r:
            for j, x in enumerate(cell):
                fine[x].add(cell[(j + 1) % r])
    coarse, base_hops, base_count = pa_ring(base, r)
    classes, hops, count = pa_ring(fine, r)
    assert count == base_count + r * sizes.count(r)
    internal = 0
    for w in hops:
        a = tuple(macro[x] for x in w)
        if len(set(a)) == 1:
            internal += 1
            assert not hops[w]
            continue
        assert len(set(a)) == r and a in base_hops
        for k in range(r):
            bucket = classes[k][w[:k] + w[k+1:]]
            allowed = coarse[k][a[:k] + a[k+1:]]
            total = sum(sizes[b[k]] for b in allowed)
            assert len(bucket) == total
            for b in allowed:
                values = [z[k] for z in bucket if macro[z[k]] == b[k]]
                assert F(len(values), len(bucket)) == F(sizes[b[k]], total)
                # Basis of zero-sum functions on this fiber is killed by resampling.
                cell = fibers[b[k]]
                assert all(values.count(t) == values.count(cell[0]) == 1 for t in cell)
            # Every one-site defect at any other site is unchanged.
            assert all(z[:k] + z[k+1:] == w[:k] + w[k+1:] for z in bucket)
    assert internal == r * sizes.count(r)


def pa_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length()
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    return len(pivots)


def pa_replica(adj, cut, k):
    """GF(2) rank of the two oppositely oriented replica layers after sewing."""
    n = len(adj)
    rows = [0] * (k * n)
    for t in range(k):
        for i, targets in enumerate(adj):
            for j in targets:
                rows[t*n+i] ^= 1 << (t*n+j)
                a = ((t + (j in cut)) % k) * n + j
                b = ((t + (i in cut)) % k) * n + i
                rows[a] ^= 1 << b
    return pa_rank(rows)


def pa_lr(adj, order):
    """Contract the binary wave functions directly, using a mask for negative signs."""
    n = len(adj)
    rest = [i for i in range(n) if i not in order]
    s = len(order)
    dim, env = 4 ** s, 4 ** len(rest)
    edges = [(i, j) for i, row in enumerate(adj) for j in row]
    left, right = [], []
    for a in range(dim):
        lmask = rmask = 0
        for b in range(env):
            bits = a + (b << (2 * s))
            x, y = [0] * n, [0] * n
            for t, i in enumerate(order + rest):
                x[i], y[i] = (bits >> (2*t)) & 1, (bits >> (2*t+1)) & 1
            rmask |= (sum(x[i] * y[j] for i, j in edges) % 2) << b
            lmask |= (sum(x[j] * y[i] for i, j in edges) % 2) << b
        right.append(rmask)
        left.append(lmask)
    matrix = [[env - 2 * (r ^ l).bit_count() for l in left] for r in right]
    norm = sum(matrix[i][i] for i in range(dim))
    assert norm == 1 << (2*n - pa_replica(adj, set(order), 1))
    return matrix, norm


def pa_moments(adj, order):
    matrix, norm = pa_lr(adj, order)
    dim = len(matrix)
    power = matrix
    cut = set(order)
    rank = pa_replica(adj, cut, 1)
    for k in range(1, 6):
        trace = sum(power[i][i] for i in range(dim))
        assert trace * (1 << pa_replica(adj, cut, k)) == norm**k * (1 << (k * rank))
        if k < 5:
            power = [[sum(x * y for x, y in zip(row, col)) for col in zip(*matrix)]
                     for row in power]


def pa_nilpotent(m):
    """Check the full transition, its singular spectrum and rank-one square."""
    adj = [{(i + 1) % (3*m)} for i in range(3*m)]
    order = [i for i in range(3*m) if i % 3 != 2]
    matrix, norm = pa_lr(adj, order)
    h = 4 ** m
    c = 1 << (m - (1 if m % 2 else 2))
    labels = {}
    for a in range(h*h):
        u = tuple(((a >> (4*j)) & 1, (a >> (4*j+3)) & 1) for j in range(m))
        v = tuple(((a >> (4*j+2)) & 1, (a >> (4*j+1)) & 1) for j in range(m))
        labels[u, v] = a
    def pa_phase(u):
        return (-1) ** sum(x * y for x, y in u)
    def pa_shift(u):
        return tuple((u[(j+1) % m][0], u[(j-1) % m][1]) for j in range(m))
    shifted = {u: pa_shift(u) for u, _ in labels}
    signs = {u: pa_phase(u) for u in shifted}
    assert len(set(shifted.values())) == h
    for (u, v), a in labels.items():
        nz = [(b, x) for b, x in enumerate(matrix[a]) if x]
        assert len(nz) == h
        square = [0] * (h*h)
        for b, x in nz:
            for t, y in enumerate(matrix[b]):
                if y:
                    square[t] += x * y
        inv_v, = [z for z in shifted if shifted[z] == v]
        for (p, z), b in labels.items():
            # The h disjoint rank-one blocks each have singular value c.
            assert matrix[a][b] * h == norm * c * signs[u] * signs[z] * (v == shifted[p])
            assert square[b] * h*h == (norm*c)**2 * signs[u] * signs[inv_v] * signs[shifted[p]] * signs[z]


def check_parents():
    for q in range(2, 6):
        for d in range(1, 4):
            adj = pa_interval(q, d)
            classes, hops, count = pa_ring(adj, q + 1)
            assert len(hops) == len(adj) * comb(d + q - 1, q)
            assert count == (len(adj) if d == 1 else 1)
            if d == 2:
                pa_unfold(adj, classes, hops)
    pa_substitution(2, [3, 1, 2, 1, 2])
    pa_substitution(3, [4, 1, 2, 1, 1, 3, 1])
    for adj in [pa_interval(2, 2), [{1, 2}, {2}, {3, 4}, {4}, {0}]]:
        for order in [[0], [1, 2], [0, 3]]:
            pa_moments(adj, order)
    for m in (1, 2):
        pa_nilpotent(m)
    print("Walk parents, substitution, replica ranks and transition squares verified.")


def check_sweep_obstruction():
    for q in (2, 3, 4, 6, 9):
        g, n = q+1, 2*q+1
        adj = interval(n, 2)
        tables, hops, count = pa_ring(adj, g)
        assert count == 1
        initial = tuple([0]+list(range(1, n-1, 2)))
        values = {word: F(sum(int(x == 0)+q*(0 in adj[x]) for x in word), g)
                  for word in hops}
        assert sum(values.values()) == len(hops)
        for table in tables:
            for fiber in table.values():
                avg = sum(values[word] for word in fiber) / len(fiber)
                for word in fiber:
                    values[word] = avg
        assert (values[initial]-1)*g == F(q-1, 4)
        assert sum(x*x for x in values.values()) > len(hops)


def separation_graph(q, d, e, t, extra):
    n, h = (q+extra)*d+1, q*e+1
    inner, _, _ = substitute(interval(h, e), [[[] for _ in range(t)] for _ in range(h)])
    graph, cells, slot = substitute(interval(n, d), [inner]+[[[]] for _ in range(n-1)])
    size = len(graph)
    for x in cells[0]:
        graph[x].append(size+x)
        graph.append([cells[j][0] for j in range(1, d+2)])
    return graph, cells, slot


def check_family(q, d, e, t, extra):
    n, h = (q+extra)*d+1, q*e+1
    a, cells, slot = separation_graph(q, d, e, t, extra)
    m, total = len(slot), len(a)
    rev = bl_transpose(a)
    bl_prime_strong(a, rev)
    assert len(set(map(len, rev))) > 1 and len(set(map(len, a))) > 1
    assert len(a[m]) == d+1 and len(rev[m]) == 1
    powers = bl_powers(a, rev, q+1)
    for _ in range(q):
        pwr = next(powers)
        assert all(not row[i] for i, row in enumerate(pwr))
    returns = next(powers)
    assert all(returns[i][i] for i in cells[0])
    if extra:
        assert all(not returns[i][i] for i in range(h*t, total))
        assert all(cells[1][0] in a[x] for x in cells[0])
    # Check the cycle-hull path obstruction using actual induced path counts.
    reps = set(range(0, h*t, t))
    paths = {x: 1 for x in reps}
    for length in range(1, q+2):
        paths = {x: sum(paths.get(y, 0) for y in a[x]) for x in reps}
        assert sum(paths.values()) == h*e**length
        assert sum(paths.values())*(q+1)**length > h**(length+1)
    # Two conflicting cycle activities in the representative interval.
    short = [t*((i*e) % h) for i in range(q+1)]
    for walk in (short, sorted(reps)):
        assert all(y in a[x] for x, y in zip(walk, walk[1:]+walk[:1]))
    assert 1 - F(q, len(short)-1)**len(short) - F(q, h-1)**h < 0

    # Common row/column spans of the mask are precisely the slot constants.
    # Its polar factor on normalized indicators is the indicated shift.
    mask = [cells[(slot[x]+d) % n] for x in range(m)]
    assert all(set(mask[x]) <= set(a[x]) for x in range(m))
    assert {tuple(v) for v in mask} == {tuple(c) for c in cells}
    assert {tuple(v) for v in bl_transpose(mask)} == {tuple(c) for c in cells}
    assert gcd(n, d) == 1
    clock = [(j*d) % n for j in range(n)]
    assert len(set(clock)) == n
    p = [F(1, n*len(cells[slot[i]])) for i in range(m)]+[F(0)]*(total-m)
    assert sum(p) == 1
    # Construct the component directly and check every possible local update.
    words = [tuple(cells[j][0] if j else x for j in clock) for x in cells[0]]
    for w in words:
        for k, i in enumerate(w):
            choices = set(a[w[k-1]]) & set(rev[w[(k+1) % n]]) & set(range(m))
            assert choices == set(cells[slot[i]])
    for j in range(total):
        costs = [int(i == j)+q*int(j in a[i]) for i in range(m)]
        s = [F(sum(costs[x] for x in cell), len(cell)) for cell in cells]
        mu = sum(s)/n
        expected = (F(q, n*h*t) if j >= m else
                    (q*d+F(1+q*e*t, h*t))/n if j < h*t else F(q*d+1, n))
        assert mu == expected == p[j]+q*sum(p[x] for x in rev[j])
        assert mu <= 1 and (j < m or mu < 1)
        # Solve the additive potentials, then compare exponents exactly.
        H = {0: F(0)}
        for i, k in zip(clock, clock[1:]):
            H[k] = H[i] - s[k]+mu
        for i in clock:
            k = (i+d) % n
            assert H[k]+s[k]-1 == H[i]+mu-1 <= H[i]
        # Sweep over the actual word fibers, with no limit or eigensolver.
        samples = [F(sum(costs[x] for x in w), n) for w in words]
        assert sum(samples)/len(words) == mu
        if j < h and not extra and t == 1:
            assert sum(x*x for x in samples) > len(words)
        for k in range(n):
            groups = {}
            for index, w in enumerate(words):
                groups.setdefault(w[:k]+w[k+1:], []).append(index)
            for ids in groups.values():
                if len(ids) > 1:
                    mean = sum(samples[i] for i in ids)/len(ids)
                    for i in ids:
                        samples[i] = mean
        b = sum(x*x for x in samples)/len(words)
        assert b == mu*mu <= mu
    # Strictness follows from a strictly slack core column, or an exact saddle.
    if t == 1 and not extra:
        primal = [p[x]+q*sum(p[y] for y in a[x]) for x in range(total)]
        assert primal[:m] == [1]*m and min(primal[m:]) > 1
        assert sum(p[x] for x in cells[0]) == F(1, n)
        preceding = [cells[-i][0] for i in range(1, d+1)]
        assert all(set(cells[0]) <= set(a[i]) for i in preceding)
        assert q*sum(p[x] for x in preceding) == 1-F(1, n)
        assert all(set(a[x]) & set(cells[0]) and cells[1][0] in a[x] for x in cells[0])
        assert F(q, n) > F(1, n)
    else:
        assert p[0]+q*sum(p[x] for x in rev[0]) < 1
    if not extra:
        assert 1+q*len(rev[cells[1][0]])-total == (q-1)*(2*h*t-1)


def check_coherence():
    # Eliminate the square root in (8.1) by similarity with diag(b,1,1,1).
    c = F(11, 10)
    gap = 2*(c**6+c**(-6))-c-c**8-c**(-9)-1
    assert gap == F(1033590273836429, 235794769100000000) > F(1, 250)
    for q in (2, 3, 7, 11):
        k = 10000*q
        b2, corr = F(k*k-1, 2), F(-12, k+1)
        kernel = [[1, 1, 1, corr], [b2, 0, -1, 6], [b2, -1, 0, 6],
                  [corr*b2, 6, 6, 0]]
        for x in (13, 16, 23, 41, 48):
            # Five evaluations suffice for this polynomial of degree four.
            x_eye = [[x*t for t in row] for row in eye(4)]
            poly = plus(x_eye, kernel, -1)
            _, det = inverse_det(poly)
            assert det == (x-k)*(x-1)*(x*(x+k)-F(144*k, k+1))
            for ix, roots in (((0, 1, 2), (1, k, -k)), ((1, 2, 3), (1, 8, -9)),
                              ((1, 3), (6, -6)), ((2, 3), (6, -6))):
                sub = [[poly[i][j] for j in ix] for i in ix]
                _, det = inverse_det(sub)
                expected = 1
                for y in roots:
                    expected *= x-y
                assert det == expected
        assert F((q-1)*144, 10*(k+1)) < F(1, 600)
        threshold = q*(1 << (k+20))
        assert gap - F(1, 600) > F(16*(1 << k), q*threshold+1)
        # Count the marks in (8.4) symbolically as integer coefficients.
        for d in (2, 4, 7):
            a, cells, slot = separation_graph(q, d, 3, 1, 0)
            n, h = len(cells), len(cells[0])
            active = set(range(len(slot)))
            other = set(cells[0]) - {3, 6}
            def marks(s):
                return (int(other <= s) + 2*(3 in s)+4*(6 in s)+8*(cells[1][0] in s))
            coeff = [F(0)]*16
            for x in active:
                wt = F(1, len(cells[slot[x]]))
                coeff[marks(set(a[x]) & active)] += q*wt
                coeff[marks(active-{x})] -= wt
            target = [F(0)]*16
            target[7], target[15] = q-1, 1-q
            target[10] = target[12] = F(3*q, h)
            target[8] = q*(1-F(6, h))
            target[14], target[13], target[11] = F(2-h, h), -F(1, h), -F(1, h)
            assert coeff[1:] == target[1:] and n == q*d+1
    print("Four-coordinate comparison, rational characteristic polynomials and mark counts verified.")


def check_dissipation():
    for q in (2, 3, 6, 8):
        g = q+1
        for d in (1, 2):
            adj = interval(q*d+1, d)
            tables, hops, _ = pa_ring(adj, g)
            # Each restricted jump is a partial injection; enumerate its local
            # targets exactly and verify the population generator columnwise.
            population = {w: {} for w in hops}
            for table in tables:
                for fiber in table.values():
                    for w in fiber:
                        for v in fiber:
                            if v != w:
                                row = population[w]
                                row[v] = row.get(v, F(0)) + F(1, len(fiber))
            for w, row in population.items():
                assert set(row) == hops[w]
                if d == 1:
                    assert not row  # Only dephasing remains on the bare cycle.
                    for v in hops:
                        if v != w:
                            rate = sum((int(x == u)-int(y == u))**2
                                       for x, y in zip(w, v) for u in range(g))
                            assert F(rate, 2) == g
                else:
                    assert sorted(row.values()) == [F(1, 2)]*2
                    assert all(population[v][w] == r for v, r in row.items())
                    # Biased rates, read from the side of the unique token.
                    rates = [F(2, 3) if any((y-x) % len(adj) == 1 for x, y in zip(w, v))
                             else F(1, 3) for v in row]
                    assert sum(rates) == 1 and len(set(rates)) == 2
    print("Local dissipative switching, stationary balance and bare-cycle rates verified.")


def check_spatial_mpo():
    for q in (2, 3, 5, 7):
        n = 2*q+1
        a = matrix(interval(n, 2))
        m = plus(eye(n), a, q)
        for side in (set(range(q)), set(range(0, n, 2)), {0, 2}):
            s, t = sorted(side), sorted(set(range(n))-side)
            # A pair (output marker, input marker), -1 for the local vacuum.
            labels = [(-1, -1)]+[(i, -1) for i in s]+[(-1, i) for i in s]+list(product(s, s))
            env = [(-1, -1)]+[(i, -1) for i in t]+[(-1, i) for i in t]+list(product(t, t))
            left = [[0]*len(env) for _ in labels]
            right = [[0]*len(env) for _ in labels]
            for i, j in product(range(n), repeat=2):
                r = labels.index((i if i in side else -1, j if j in side else -1))
                c = env.index((i if i not in side else -1, j if j not in side else -1))
                right[r][c], left[r][c] = m[i][j], m[j][i]
            assert sum(v*v for row in right for v in row) == n+q*q*2*n
            rho = mul(right, trans(left))
            assert sum(rho[i][i] for i in range(len(labels))) == n
            block = [[sum(a[i][k]*a[k][j] for k in t) for j in s] for i in s]
            for i, (x, y) in enumerate(labels):
                for j, (u, v) in enumerate(labels):
                    expected = 0
                    if i == j == 0:
                        expected = len(t)
                    elif min(x, y, u, v) >= 0:
                        expected = m[x][y]*m[v][u]
                    elif min(x, u) >= 0 and y == v == -1:
                        expected = q*q*block[s.index(x)][s.index(u)]
                    elif min(y, v) >= 0 and x == u == -1:
                        expected = q*q*block[s.index(v)][s.index(y)]
                    assert rho[i][j] == expected
            power = rho
            for k in range(1, q//2+1):
                assert sum(power[i][i] for i in range(len(labels))) == len(s)**k+len(t)**k
                if k < q//2:
                    power = mul(power, rho)
    print("One-particle MPO transition blocks and short alternating traces verified.")

def check_polar_masks():
    """Enumerate masks inside the width-three interval with a step-two matching.

    For the proposed polar permutation P, R is the transposed mask. A positive
    P^T R must be symmetric. Its diagonal is fixed and its possible off-diagonals
    are precisely the two neighbors, so one bit per unoriented edge suffices.
    """
    for q in (2, 4):
        n = 3*q+1
        assert gcd(2, n) == 1
        shift = [(i+2) % n for i in range(n)]
        a = interval(n, 3)
        for bits in range(1 << n):
            rows = [{shift[i]} for i in range(n)]
            for i in range(n):
                if bits >> i & 1:
                    j = (i+1) % n
                    rows[i].add(shift[j])
                    rows[j].add(shift[i])
            assert all(row <= set(a[i]) for i, row in enumerate(rows))
            # Check each shifted pair independently from the constructed mask.
            pairs_pass = True
            for i in range(n):
                j = (i+1) % n
                off, opp = int(shift[i] in rows[j]), int(shift[j] in rows[i])
                assert off == opp
                diag = int(shift[i] in rows[i])*int(shift[j] in rows[j])
                if diag-off*opp <= 0:
                    pairs_pass = False
            assert pairs_pass == (bits == 0)
            if pairs_pass:
                assert all(row == {shift[i]} for i, row in enumerate(rows))
    print("Saturated polar mask obstruction verified on cyclic binary supports.")

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_walks()
    check_renormalization()
    check_spatial_mpo()
    check_dissipation()
    check_parents()
    check_sweep_obstruction()
    check_polar_masks()
    for q in (2, 3, 5, 7):
        for d, e, t in ((2, 2, 1), (3, 2, 2), (2, 3, 3)):
            for extra in (0, 1):
                check_family(q, d, e, t, extra)
    print("Both certificates, strict cases, primality and earlier-test obstructions verified.")
    check_coherence()
    check_blindness()
    print("Nonopposite collision, exact saddles, endpoint swaps and colored cuts verified.")
    print("DATG 67: all finite exact checks passed.")


if __name__ == "__main__":
    main()
