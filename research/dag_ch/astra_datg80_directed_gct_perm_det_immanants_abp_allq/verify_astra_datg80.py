#!/usr/bin/env python3
"""DATG 80. Exact finite audits. Run from the repository root with -B -W error."""
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path
import sys
from time import perf_counter_ns


# Character tables, tensor products and imprimitive wreath products.


@cache
def ch_parts(n, bound=None):
    if not n:
        return ((),)
    return tuple((k,) + p for k in range(min(n, bound or n), 0, -1)
                 for p in ch_parts(n - k, k))


@cache
def ch_z(mu):
    return prod(k ** m * factorial(m) for k, m in Counter(mu).items())


@cache
def ch_value(shape, mu):
    if not mu:
        return int(not shape)
    r = len(shape)
    beta = [x + r - i - 1 for i, x in enumerate(shape)]
    total = 0
    for i, b in enumerate(beta):
        v = b - mu[0]
        if v < 0 or v in beta:
            continue
        new = beta.copy()
        new[i] = v
        new.sort(reverse=True)
        smaller = tuple(x - r + j + 1 for j, x in enumerate(new) if x > r - j - 1)
        total += (-1) ** (new.index(v) - i) * ch_value(smaller, mu[1:])
    return total


def ch_one(shape, k):
    # k=0 evaluates the dimension, without a cycle-removal sum.
    r = len(shape)
    beta = [x + r - i - 1 for i, x in enumerate(shape)]
    result = Fraction(0)
    for i in range(r if k else 1):
        b = beta.copy()
        b[i] -= k
        if min(b) >= 0:
            result += Fraction(factorial(sum(shape) - k) *
                                  prod(x - y for x, y in combinations(b, 2)),
                                  prod(factorial(x) for x in b))
    return result


def ch_hook_rows(mu):
    n = sum(mu)
    hook, rows = [1] + [0] * n, [1] + [0] * n
    for k in mu:
        for j in range(n, k - 1, -1):
            hook[j] -= (-1) ** k * hook[j - k]
            rows[j] += rows[j - k]
    for j in range(1, n + 1):
        hook[j] -= hook[j - 1]
    assert hook[n] == 0
    for j in range(n):
        assert ch_value((n - j,) + (1,) * j, mu) == hook[j]
    for j in range(1, n // 2 + 1):
        assert ch_value((n - j, j), mu) == rows[j] - rows[j - 1]


def ch_wreath(a, b):
    # The outer shape has size a. Each outer cycle scales one inner type.
    shapes = ch_parts(a * b)
    for outer, inner in product(ch_parts(a), ch_parts(b)):
        weights = Counter()
        for nu in ch_parts(a):
            for choices in product(ch_parts(b), repeat=len(nu)):
                mu = tuple(sorted((k * t for k, alpha in zip(nu, choices) for t in alpha),
                                  reverse=True))
                weights[mu] += Fraction(ch_value(outer, nu), ch_z(nu)) * prod(
                    Fraction(ch_value(inner, p), ch_z(p)) for p in choices)
        dim = 0
        for target in shapes:
            mult = sum(c * ch_value(target, mu) for mu, c in weights.items())
            assert mult.denominator == 1 and mult >= 0
            dim += mult * ch_value(target, (1,) * (a * b))
        index = factorial(a * b) // (factorial(a) * factorial(b) ** a)
        assert dim == index * ch_value(outer, (1,) * a) * ch_value(inner, (1,) * b) ** a


def check_characters():
    for n in range(1, 11):
        shapes = ch_parts(n)
        size = factorial(n)
        classes = {mu: size // ch_z(mu) for mu in shapes}
        dims = {p: ch_value(p, (1,) * n) for p in shapes}
        for mu in shapes:
            ch_hook_rows(mu)
        for p in shapes:
            assert ch_one(p, 0) == dims[p] > 0
            for k in range(1, n + 1):
                assert ch_one(p, k) == ch_value(p, (k,) + (1,) * (n - k))
            height = p[0] + len(p) - 1
            assert ch_one(p, height) != 0
            for ell in range(3, n + 1):
                assert (abs(ch_one(p, ell)) == dims[p]) == (p in ((n,), (1,) * n))
            for g in range(3, n + 3):
                collapse = all(ch_value(p, mu) == 0 for mu in shapes
                               if mu[0] > 1 and all(k == 1 or k >= g for k in mu))
                assert collapse == (height < g)
            for r in shapes:
                terms = {mu: classes[mu] * ch_value(p, mu) * ch_value(r, mu)
                         for mu in shapes}
                assert sum(terms.values()) == size * (p == r)
                if n <= 7:
                    dim = 0
                    for t in shapes:
                        value = sum(w * ch_value(t, mu) for mu, w in terms.items())
                        assert value >= 0 and value % size == 0
                        dim += (value // size) * dims[t]
                    assert dim == dims[p] * dims[r]
    for a, b in product(range(1, 5), repeat=2):
        if a * b <= 9:
            ch_wreath(a, b)
    print("Character tables through n=10, Kronecker through n=7, wreath products for a,b<=4 and ab<=9 passed.")


# Pólya signings. Graphs in this section are tuples of adjacency tuples.


def sg_graph(n, edges):
    rows = [set() for _ in range(n)]
    for i, j in edges:
        assert i != j and 0 <= i < n and 0 <= j < n
        rows[i].add(j)
    return tuple(tuple(sorted(row)) for row in rows)


def sg_edges(graph):
    return [(i, j) for i, row in enumerate(graph) for j in row]


def sg_sub(graph, v, block):
    n = len(graph)
    copies = (v,) + tuple(range(n, n + len(block) - 1))
    new = [(copies[i], copies[j]) for i, j in sg_edges(block)]
    for i, j in sg_edges(graph):
        new.extend(product(copies if i == v else (i,), copies if j == v else (j,)))
    return sg_graph(n + len(block) - 1, new)


def sg_cycles(graph):
    def extend(path):
        for w in graph[path[-1]]:
            if w == path[0]:
                yield path
            elif w > path[0] and w not in path:
                yield from extend(path + (w,))
    for v in range(len(graph)):
        yield from extend((v,))


def sg_pairs_on(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def sg_count(graph, selected=None):
    # GF(2) elimination, bit zero holds the right-hand side.
    bits = {e: 1 << (k + 1) for k, e in enumerate(sg_edges(graph))}
    pivots = {}
    for cycle in sg_cycles(graph) if selected is None else selected:
        row = 1 + sum(bits[e] for e in sg_pairs_on(cycle))
        while row > 1:
            k = row.bit_length()
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
        if row == 1:
            return 0
    return 1 << (len(bits) - len(pivots))


def sg_direct(graph):
    # Evaluate all supported Leibniz terms under every normalized signing.
    n = len(graph)
    bits = {e: 1 << k for k, e in enumerate(sg_edges(graph))}
    terms = []
    for p in permutations(range(n)):
        if all(i == j or (i, j) in bits for i, j in enumerate(p)):
            mask = sum(bits.get((i, j), 0) for i, j in enumerate(p))
            inv = sum(x > y for x, y in combinations(p, 2))
            terms.append((mask, inv % 2))
    return sum(all((s & mask).bit_count() % 2 == parity for mask, parity in terms)
               for s in range(1 << len(bits)))


def sg_free_bits(graph):
    reach = [{i, *row} for i, row in enumerate(graph)]
    for i in range(len(graph)):
        for row in reach:
            if i in row:
                row.update(reach[i])
    count = sum(all(i not in reach[j] or j not in reach[i] for j in range(i))
                for i in range(len(graph)))
    cross = sum(i not in reach[j] for i, j in sg_edges(graph))
    return len(graph) - count + cross


def sg_predict(graph, block):  # Replace vertex zero.
    if not sg_count(graph):
        return False
    paths = [cycle[1:] for cycle in sg_cycles(graph) if cycle[0] == 0]
    if not paths:
        return bool(sg_count(block))
    if any(sg_cycles(block)):
        return False
    # Components of the line graph of the port graph, with paths as edges.
    groups = []
    for p in paths:
        linked = [g for g in groups if any(r[0] == p[0] or r[-1] == p[-1] for r in g)]
        groups = [g for g in groups if g not in linked] + [[p] + sum(linked, [])]
    if any(set(p).isdisjoint(r) for g in groups for p, r in combinations(g, 2)):
        return False
    return len(groups) == 1 or (len(groups) == 2 and block == ((), ()))


def sg_interval(n, d):
    return sg_graph(n, ((i, (i + s) % n) for i in range(n) for s in range(1, d + 1)))


def sg_winding(cycle, n):
    total = sum((j - i) % n for i, j in sg_pairs_on(cycle))
    assert total % n == 0
    return total // n


def sg_petals(k, g):
    edges = []
    for i in range(k):
        petal = (0,) + tuple(range(1 + i * (g - 1), 1 + (i + 1) * (g - 1)))
        edges.extend(sg_pairs_on(petal))
    return sg_graph(1 + k * (g - 1), edges)


def check_signings():
    pair = ((), ())
    arc = ((1,), ())
    triple = ((), (), ())
    triangle = sg_interval(3, 1)
    blocks = [pair, arc, triple, triangle, ((1, 2), (2,), ()), sg_interval(5, 2)]
    tests = 0
    for choices in product(range(3), repeat=6):
        graph = sg_graph(4, (e if tag == 1 else e[::-1]
                             for tag, e in zip(choices, combinations(range(4), 2)) if tag))
        count = sg_count(graph)
        assert count == sg_direct(graph)
        assert not count or count == 1 << sg_free_bits(graph)
        if all((i + 1) % 4 in row for i, row in enumerate(graph)):
            assert bool(count) == all(sg_winding(c, 4) % 2 for c in sg_cycles(graph))
        for block in blocks:
            assert bool(sg_count(sg_sub(graph, 0, block))) == sg_predict(graph, block)
            tests += 1
    assert tests == 4374

    for q in range(2, 15):
        g = q + 1
        for d in range(1, 7):
            n = q * d + 1
            graph = sg_interval(n, d)
            rim = tuple(range(n))
            if d == 1:
                assert sg_count(graph) == 1 << (n - 1)
                continue
            tour = (tuple((2 * i) % n for i in range(n)) if n % 2
                    else (0,) + tuple(range(1, n, 2)) + tuple(range(2, n, 2)))
            assert sorted(tour) == list(rim) and sg_winding(tour, n) == 2
            # Supply an inconsistent subsystem even when all cycles are too many.
            selected = [rim, tour]
            for i, j in sg_pairs_on(tour):
                step = (j - i) % n
                assert 1 <= step <= d
                if step > 1:
                    selected.append((i,) + tuple((i + h) % n for h in range(step, n)))
            assert sg_count(graph, selected) == 0
            if n <= 9:
                assert sg_count(graph) == 0

        for k, block, expected in ((2, pair, True), (2, arc, False),
                                   (2, triple, False), (3, pair, False)):
            graph = sg_petals(k, g)
            enlarged = sg_sub(graph, 0, block)
            assert sg_predict(graph, block) == expected
            assert bool(sg_count(enlarged)) == expected
            assert min(map(len, sg_cycles(enlarged))) == g
        ring = sg_interval(g, 1)
        assert sg_count(sg_sub(ring, 0, ring)) == 0
        if g <= 10:
            for i in range(g - 1):
                ring = sg_sub(ring, i, pair)
            assert sg_count(ring)
            assert not sg_count(sg_sub(ring, g - 1, pair))
    tower = triangle
    for i in range(3):
        tower = sg_sub(tower, i, triangle)
    assert not sg_count(tower)
    print("Signings passed on 729 oriented supports, 4374 replacements and 78 intervals.")


# The two pointed-cover tests and their prime witnesses.
def cr_perms(graph):
    """Enumerate moved sets of allowed permutations, retaining multiplicity."""
    n = len(graph)
    allowed = [sum(1 << j for j in row) | (1 << i) for i, row in enumerate(graph)]
    future = [0] * (n + 1)
    for i in reversed(range(n)):
        future[i] = future[i + 1] | allowed[i]

    def extend(i, remaining, moved):
        if i == n:
            yield moved
            return
        choices = allowed[i] & remaining
        while choices:
            bit = choices & -choices
            choices ^= bit
            if not (remaining ^ bit) & ~future[i + 1]:
                change = 0 if bit == (1 << i) else 1 << i
                yield from extend(i + 1, remaining ^ bit, moved | change)

    return list(extend(0, (1 << n) - 1, 0))


def cr_load(graph, q, b):
    total = sum(b)
    result = [x - total for x in b]
    for x, row in zip(b, graph):
        for j in row:
            result[j] += q * x
    return result


def cr_marginals(covers, n, hook=False):
    weights = [(n - mask.bit_count() - 1) ** 2 if hook else 1 for mask in covers]
    z = sum(weights)
    moved = [sum(w for mask, w in zip(covers, weights) if mask >> i & 1)
             for i in range(n)]
    fixed = [z - b for b in moved]
    if not hook:
        assert sum(fixed) == z + sum(n - mask.bit_count() - 1 for mask in covers)
    return z, fixed, moved


def cr_prime(graph):
    """Grow every pair by all vertices that distinguish its members."""
    n = len(graph)
    out = [sum(1 << j for j in row) for row in graph]
    inc = [0] * n
    for i, row in enumerate(graph):
        for j in row:
            inc[j] |= 1 << i
    all_bits = (1 << n) - 1
    # For each anchor i, vertices j != i force all k distinguishing i,j.
    # Every seed forces all others iff this auxiliary digraph is strong.
    for base in range(n):
        other = all_bits ^ (1 << base)
        force = [(out[base] ^ a) | (inc[base] ^ b) for a, b in zip(out, inc)]
        back = [((all_bits ^ a) if a >> base & 1 else a) |
                ((all_bits ^ b) if b >> base & 1 else b) for a, b in zip(out, inc)]
        for edges in (force, back):
            closure = todo = other & -other
            while todo and closure != other:
                bit = todo & -todo
                extra = edges[bit.bit_length() - 1] & other & ~closure
                todo = (todo ^ bit) | extra
                closure |= extra
            assert closure == other


def cr_interval_equality(q, d):
    n = q * d + 1
    graph = [{(i + t) % n for t in range(1, d + 1)} for i in range(n)]
    covers = cr_perms(graph)
    for hook in (False, True):
        z, fixed, moved = cr_marginals(covers, n, hook)
        for marginal in (fixed, moved):
            assert len(set(marginal)) == 1
            for s in (1, 2):
                assert not any(cr_load(graph, q, [z + s * a for a in marginal]))
    matrix = [[int(i == j) + q * int(j in row) for j in range(n)]
              for i, row in enumerate(graph)]

    def determinant(rows):
        mat = [row[:] for row in rows]
        last = 1
        for i in range(n - 1):
            pivot = mat[i][i]
            assert pivot % q == 1
            for a in range(i + 1, n):
                for b in range(i + 1, n):
                    value = pivot * mat[a][b] - mat[a][i] * mat[i][b]
                    assert value % last == 0
                    mat[a][b] = value // last
            last = pivot
        return mat[-1][-1]

    det = determinant(matrix)
    for j in range(n):
        replaced = [row[:j] + [1] + row[j + 1:] for row in matrix]
        assert n * determinant(replaced) == det


def cr_ports_and_paths(graph, q):
    g = q + 1
    size = q + 2
    core = [row & set(range(size)) for row in graph[:size]]
    masses = [2] * q + [1, 1]
    assert sum(masses) == 2 * g
    values = masses[:]
    walks = [1] * size
    for k in range(2, q + 4):
        values = [masses[i] * sum(values[j] for j in row) for i, row in enumerate(core)]
        walks = [sum(walks[j] for j in row) for row in core]
        assert sum(values) > g * 2 ** k and max(walks) > 1
        if k <= q:
            assert comb(size, k) * g ** (k - 1) > size ** k
    w = [Fraction(a, 2 * g) for a in masses]
    z = [q * a / (1 - a) for a in w]
    r = Fraction(q, 2 * q + 1)
    assert z == [1] * q + [r, r]
    det = 1 - 2 * r - r * r
    assert (det < 0) == (q > 2)
    for i, j in combinations(range(size), 2):
        ports = {i, j}

        def excursions(start, stop, seen=0):
            assert not (seen >> start & 1)
            return sum((int(u == stop) if u in ports else
                        z[u] * excursions(u, stop, seen | (1 << start)))
                       for u in core[start])

        a, b = w[i], w[j]
        s = a + b
        kii, kij = excursions(i, i), excursions(i, j)
        kji, kjj = excursions(j, i), excursions(j, j)
        ei, ej = 1 - s - q * s * kii, 1 - s - q * s * kjj
        minor = (1 + q * kii) * (1 + q * kjj) - q * q * kij * kji
        assert (1 - a) * (1 - b) * det == (a * ei + b * ej) / s + a * b * minor
        assert ei >= 0 and ej >= 0
        gap = -s * s * minor - ei - ej
        if q > 2:
            assert gap > 0 and gap * gap > 4 * ei * ej


def cr_family(q, m, early):
    n = q * m
    x = q + 2
    returns = [q, q + 1]
    returns += [2 * q + s if early else n - m + s - 1 for s in range(3, m)]
    returns.append(n - 1)
    assert len(set(returns)) == m and returns == sorted(returns)
    graph = [{i + 1} if i + 1 < n else set() for i in range(n)]
    for i in returns:
        graph[i].add(0)
    graph[q - 1].add(q + 1)
    graph[0].add(x)
    graph[1].add(x)
    assert all((i + 1) % n in row for i, row in enumerate(graph))
    assert all(j > i or j == 0 for i, row in enumerate(graph) for j in row)
    incoming = [sum(i in row for row in graph) for i in range(n)]
    assert incoming[0] == m > len(graph[0]) == 2 > len(graph[-1]) == 1
    assert max(incoming[1:]) == 3
    cr_prime(graph)
    covers = cr_perms(graph)
    cycles = [mask for mask in covers if mask]
    assert all(mask & 1 for mask in cycles)
    assert min(mask.bit_count() for mask in cycles) == q + 1
    assert covers.count((1 << n) - 1) == 1 and covers.count(0) == 1
    shortest = [mask for mask in cycles if mask.bit_count() == q + 1]
    assert len(shortest) == 2 and all(mask & 3 == 3 for mask in shortest)
    assert all(q * sum(x in graph[i] for i in range(n) if mask >> i & 1) > q + 1
               for mask in shortest)
    ret_mask = sum(1 << k for k in returns)
    for s, k in enumerate(returns[2:], 3):
        actual = [(c.bit_count(), (c & ret_mask).bit_count())
                  for c in cycles if c.bit_length() == k + 1]
        assert sorted(actual) == sorted([(k + 1, s), (k, s - 1),
                                         (k - q, s - 2), (k - q + 1, s - 2)])
    z, fixed, moved = cr_marginals(covers, n)
    assert z == 4 * (m - 1)
    uniform = cr_load(graph, q, [1] * n)
    assert max(uniform) == uniform[0] == 1
    delta = cr_load(graph, q, moved)[0]
    assert delta == q - 1 + sum(4 * (q * s - k) - 3 * q + 2
                                for s, k in enumerate(returns[2:], 3))
    if early:
        assert delta == ((m - 3) * (2 * m - 7) - 2) * (q - 1) + 3 - 9 * (m - 3)
        assert delta >= 1 + (m - 3) * (2 * m - 16) > 2 * z
    else:
        assert delta == (q - 1) * (1 - 2 * (m - 2) * (m - 3)) + (6 - 3 * q) * (m - 2)
        assert delta <= 1 - 2 * (m - 2) * (m - 3) < -z
    for marginal, passes in ((fixed, early), (moved, not early)):
        for s in (1, 2):
            loads = cr_load(graph, q, [z + s * a for a in marginal])
            assert max(loads[1:]) < 0
            assert (max(loads) < 0 if passes else loads[0] > 0)
    if m >= 32:
        costs = [int(c & 1) + q * (c & ret_mask).bit_count() - c.bit_count()
                 for c in covers]
        if early:
            lower = sum(min(t, 4 * t) for t in costs)
            assert lower >= (q - 1) * (2 * (m - 6) * (m - 7) - 112) > 8 * z
        else:
            upper = sum(max(t, 4 * t) for t in costs)
            assert upper <= (q - 1) * (20 - 2 * (m - 3) * (m - 4)) < -4 * z
        weights = [(2 * n - c.bit_count()) ** 2 for c in covers]
        z1 = sum(weights)
        moved1 = [sum(w for c, w in zip(covers, weights) if c >> i & 1) for i in range(n)]
        fixed1 = [z1 - t for t in moved1]
        for marginal, passes in ((fixed1, early), (moved1, not early)):
            for s in (1, 2):
                loads = cr_load(graph, q, [z1 + s * a for a in marginal])
                assert (max(loads) < 0 if passes else loads[0] > 0)
    cr_ports_and_paths(graph, q)


def check_criteria():
    for q in range(2, 9):
        for d in range(1, 4):
            if q * d <= 12:
                cr_interval_equality(q, d)
        for m in (16, 32):
            for early in (False, True):
                cr_family(q, m, early)
    print("C1-C2: marked immanants, equality, 28 prime instances and older thresholds passed")


# Independent reversals, full-game certificates and recovery degrees.


def bl_reverse(a):
    b = [set() for _ in a]
    for i, row in enumerate(a):
        for j in row:
            b[j].add(i)
    return b


def bl_graph(g, t, length, exceptional):
    h = g * (t + 1)
    f = [set() for _ in range(h)]
    for i in range(g):
        j = (i + 1) % g
        f[i].add(j)
        for s in range(1, t + 1):
            f[i].add(s * g + j)
            f[s * g + i].update((i, j))
    rev = bl_reverse(f)
    a = []
    for i in range(length):
        start = (i + 1) % length * h
        out = set(range(start, start + h))
        for row in (rev if i in exceptional else f):
            a.append(out | {i * h + j for j in row})
    return a


def bl_rank(rows):
    pivots = {}
    for row in rows:
        v = dict.fromkeys(row, 1)
        while v:
            j = min(v)
            if j not in pivots:
                pivots[j] = v
                break
            u = pivots[j]
            p, c = u[j], v[j]
            v = {i: p * v.get(i, 0) - c * u.get(i, 0) for i in v.keys() | u.keys()}
            v = {i: w for i, w in v.items() if w}
            if v:
                d = gcd(*v.values())
                v = {i: w // d for i, w in v.items()}
    return len(pivots)


def bl_cycle_ranks(a, g):
    mats = [{} for _ in range(g - 1)]
    def prefixes(k):
        if k == 1:
            yield from ((i,) for i in range(len(a)))
            return
        for w in prefixes(k - 1):
            for v in a[w[-1]]:
                yield w + (v,)

    rev = bl_reverse(a)
    for w in prefixes(g - 1):
        for v in a[w[-1]] & rev[w[0]]:
            cycle = w + (v,)
            assert len(set(cycle)) == g
            for j, mat in enumerate(mats, 1):
                mat.setdefault(cycle[:j], set()).add(cycle[j:])
    return tuple(bl_rank(m.values()) for m in mats)


def bl_inventory(a, labels):
    # Injective row choices with diagonal fixed points allowed.
    inv = Counter()
    domain = set(labels)
    perm = {}

    def descend():
        if len(perm) == len(labels):
            moved = frozenset(i for i in labels if perm[i] != i)
            seen, cycles = set(), []
            for i in moved:
                if i not in seen:
                    j, k = i, 0
                    while j not in seen:
                        seen.add(j)
                        k += 1
                        j = perm[j]
                    cycles.append(k)
            inv[moved, tuple(sorted(cycles))] += 1
            return
        i = labels[len(perm)]
        for j in ((a[i] & domain) | {i}) - set(perm.values()):
            perm[i] = j
            descend()
            del perm[i]

    descend()
    return inv


def bl_recurrence(a, q, step):
    slope, offset, n = Fraction(1), Fraction(0), len(a)
    for j in range(n):
        c = a[j * step % n]
        slope, offset = -c * slope / q, (1 - c * offset) / q
    v = [offset / (1 - slope)] + [None] * (n - 1)
    for j in range(n - 1):
        i = j * step % n
        v[(i + step) % n] = (1 - a[i] * v[i]) / q
    assert all(v[i] + q * v[(i + step) % n] + (a[i] - 1) * v[i] == 1
               and v[i] > 0 for i in range(n))
    return v


def bl_product(a, x):
    return [sum(x[j] for j in row) for row in a]


def bl_case(q, t, length, exceptional, check_rank):
    g, z = q + 1, Fraction(-1, q)
    h = g * (t + 1)
    a = bl_graph(g, t, length, exceptional)
    rev = bl_reverse(a)
    assert all(i not in row and not (row & rev[i]) for i, row in enumerate(a))
    assert len({len(row) for row in a}) > 1 and len({len(row) for row in rev}) > 1
    assert len(a[0]) != len(rev[0])
    if check_rank:
        assert bl_rank(a) == length * (2 * g - int(g % 2 == 0))
        for start in range(len(a)):
            seen, frontier = {start}, {start}
            for _ in range(q):
                frontier = set().union(*(a[i] for i in frontier))
                assert start not in frontier
                seen |= frontier
            while True:
                more = set().union(*(a[i] for i in seen)) - seen
                if not more:
                    break
                seen |= more
            assert len(seen) == len(a)
        assert all((i + 1) % g in a[i] for i in range(g)) or all(
            (i + 1) % g in rev[i] for i in range(g))

    coeff = [Fraction(q, g) if i in exceptional else Fraction(1) for i in range(length)]
    x, y = (bl_recurrence(coeff, q, step) for step in (1, -1))
    assert sum(x) == sum(y)
    val = 1 / sum(x)
    den = lcm(*(w.denominator for w in x + y))
    left = [0] * len(a)
    right = [0] * len(a)
    for i in range(length):
        for v in range(g):
            right[i * h + v] = int(den * x[i])
            left[i * h + v + (g if i in exceptional else 0)] = int(den * y[i])
    assert sum(left) == sum(right) and Fraction(g * den, sum(left)) == val
    assert min(u + q * v for u, v in zip(right, bl_product(a, right))) == g * den
    assert max(u + q * v for u, v in zip(left, bl_product(rev, left))) == g * den

    products = [Fraction(1)] * length
    windows = []
    for j in range(length):
        windows.append(sum(products))
        products = [u * coeff[(i + j) % length] for i, u in enumerate(products)]
    assert q * (1 - z ** length * prod(coeff)) / val == sum(
        u * z ** j for j, u in enumerate(windows))
    if len(exceptional) == 2:
        x1, x2 = sorted(exceptional)
        r = min(x2 - x1, length - x2 + x1)
        for j, u in enumerate(windows):
            assert u == length - Fraction(2 * j, g) + Fraction(
                max(0, j - r) + max(0, j - length + r), g * g)
    p = [len(row) ** 2 for row in a]
    forward = g * ((h + t + 1) ** 2 + t * (h + 2) ** 2)
    delta = g * t * (3 * t - 1)
    assert sum(p) == length * forward + len(exceptional) * delta
    v = p
    stars = []
    for _ in range(length // 2 - 1):
        v = bl_product(a, v)
        stars.append(sum(i * j for i, j in zip(p, v)))

    marks = [1 + ((i + 5) * (i + 1)) % 17 for i in range(len(a))]
    v = marks
    walks = []
    for _ in range(length + g + 2):
        walks.append(sum(v))
        v = [i * j for i, j in zip(marks, bl_product(a, v))]
    return val, stars, walks


def check_blindness():
    cases = 0
    for q in range(2, 10):
        g, z, t = q + 1, Fraction(-1, q), 2 + q % 2
        h = g * (t + 1)
        for length in sorted({g, max(5, g + 2)}):
            radius = length // 2
            previous, walks = None, None
            for k in range(length + 1):
                v, _, marks = bl_case(q, t, length, set(range(k)), q <= 5 and k <= 1)
                cases += 1
                if k == 0:
                    assert v == Fraction(g, length)
                    walks = marks
                else:
                    assert v < previous and marks == walks
                previous = v
            if length < 5:
                continue
            data = {}
            packed = set()
            for r in range(1, radius + 1):
                v, stars, marks = bl_case(q, t, length, {0, r}, False)
                cases += 1
                assert marks == walks
                data[r] = (v, stars)
                base = 1 + (length * h) ** (radius + 4)
                assert all(0 <= x < base for x in stars)
                packed.add(sum(x * base ** j for j, x in enumerate(stars)))
            assert len(packed) == radius
            for r, s in combinations(data, 2):
                vr, tr = data[r]
                vs, ts = data[s]
                assert vr != vs and tr[:r - 1] == ts[:r - 1]
                assert tr[r - 1] - ts[r - 1] == h ** (r - 1) * (g * t * (3 * t - 1)) ** 2
                assert q * (1 - z ** length * Fraction(q, g) ** 2) * (1 / vr - 1 / vs) == (
                    z ** (r + 1) * (1 - z ** (s - r)) * (1 - z ** (length - r - s))
                    / (g * (1 - z)) ** 2)
    for g, length in ((3, 3), (3, 5), (4, 5), (5, 6)):
        h = 3 * g
        labels = [h * i + j for i in range(length)
                  for j in ((0, 1, g) if i < 2 else (0, g))]
        ref = bl_graph(g, 2, length, set())
        skeleton = [x | y for x, y in zip(ref, bl_reverse(ref))]
        inv = bl_inventory(ref, labels)
        assert len(inv) > 1
        ranks = bl_cycle_ranks(ref, g)
        for e in ({0}, {0, 1}, {0, 2}):
            b = bl_graph(g, 2, length, e)
            assert [x | y for x, y in zip(b, bl_reverse(b))] == skeleton
            assert bl_inventory(b, labels) == inv
            assert bl_cycle_ranks(b, g) == ranks
    print("Independent reversals:", cases, "full game certificates and 12 inventory/rank pairs")


# Check the invariant-polynomial lower bound on all connected patterns
# through four arcs. Loops and digons have zero count on these targets.


def bl_connected_patterns(limit):
    patterns = {()}
    for _ in range(limit):
        nxt = set()
        for edges in patterns:
            n = 1 + max((max(e) for e in edges), default=0)
            for u in range(n):
                for v in range(u + 1, n + 1):
                    if (u, v) in edges or (v, u) in edges:
                        continue
                    for extra in ((u, v), (v, u)):
                        new = edges + (extra,)
                        nxt.add(min(tuple(sorted((p[i], p[j]) for i, j in new))
                                    for p in permutations(range(max(n, v + 1)))))
        patterns = nxt
        yield from sorted(patterns)


def bl_hom_count(edges, a, rev):
    n = max(max(e) for e in edges) + 1
    index = set(range(n))
    nbr = [{v for v in index if (u, v) in edges or (v, u) in edges} for u in index]
    order, active = [], []
    while index:
        u = max(index, key=lambda w: (len(nbr[w] & set(order)), len(nbr[w])))
        active.append([w for w in order if nbr[w] & index])
        order.append(u)
        index.remove(u)
    active.append([])

    @lru_cache(maxsize=None)
    def extend(depth, images):
        if depth == n:
            return 1
        past = dict(zip(active[depth], images))
        u = order[depth]
        possible = None
        for w in nbr[u] & past.keys():
            choices = (a if (w, u) in edges else rev)[past[w]]
            possible = choices if possible is None else possible & choices
        if possible is None:
            possible = range(len(a))
        nxt = active[depth + 1]
        if u not in nxt:
            return len(possible) * extend(depth + 1, tuple(past[w] for w in nxt))
        return sum(extend(depth + 1, tuple(v if w == u else past[w] for w in nxt))
                   for v in possible)

    value = extend(0, ())
    extend.cache_clear()
    return value


def check_hom():
    targets = [bl_graph(3, 2, 5, {0, r}) for r in (1, 2)]
    pairs = [(a, bl_reverse(a)) for a in targets]
    counts = [0] * 4
    for edges in bl_connected_patterns(4):
        counts[len(edges) - 1] += 1
        assert len({bl_hom_count(edges, a, b) for a, b in pairs}) == 1
    assert counts == [1, 3, 10, 39]
    stars = ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5))
    h1, h2 = (bl_hom_count(stars, a, b) for a, b in pairs)
    assert h1 - h2 == (3 * 2 * (3 * 2 - 1)) ** 2
    print("Connected homomorphism patterns by arc count:", counts)

# Independent exact arithmetic for sections 2-5 and C3.
def clean(p):
    return {k: v for k, v in p.items() if v}


def addp(*ps):
    out = Counter()
    for p in ps:
        out.update(p)
    return clean(out)


def timesp(p, t):
    return {m: t * a for m, a in p.items() if t * a}


def mulp(*ps):
    v = {0: 1}
    for w in ps:
        z = Counter()
        for i, x in v.items():
            for j, y in w.items():
                if not i & j:
                    z[i | j] += x * y
        v = clean(z)
    return v


def mat(a):
    return [[int(i in row) for i in range(len(a))] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def det(a):
    a = [list(r) for r in a]
    n, sign, last = len(a), 1, 1
    if not n:
        return 1
    for k in range(n - 1):
        if not a[k][k]:
            i = next((i for i in range(k + 1, n) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign *= -1
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                u = a[k][k] * a[i][j] - a[k][j] * a[i][k]
                assert u % last == 0
                a[i][j] = u // last
        last = a[k][k]
    return sign * a[-1][-1]


def rank(rows):
    pivots = {}
    for x in rows:
        v = dict(x) if isinstance(x, dict) else {i: y for i, y in enumerate(x) if y}
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = v
                break
            w = pivots[i]
            c, d = w[i], v[i]
            v = clean({j: c * v.get(j, 0) - d * w.get(j, 0) for j in v.keys() | w.keys()})
            if v:
                f = gcd(*v.values())
                v = {j: a // f for j, a in v.items()}
    return len(pivots)


def interval(q, d):
    return [set(row) for row in sg_interval(q * d + 1, d)]


def subgraph(base, children):
    blocks = []
    n = 0
    for child in children:
        blocks.append(list(range(n, n + len(child))))
        n += len(child)
    graph = []
    for i, child in enumerate(children):
        ext = {v for j in base[i] for v in blocks[j]}
        graph.extend(ext | {blocks[i][x] for x in row} for row in child)
    return graph, blocks


def walks(a, k, simple=False):
    layer = [(i,) for i in range(len(a))]
    for _ in range(k - 1):
        layer = [p + (j,) for p in layer for j in a[p[-1]] if not simple or j not in p]
    return layer


def path_poly(a, labels):
    out = Counter()
    for i in range(len(a)):
        todo = [(i, 1 << labels[i])]
        while todo:
            v, mask = todo.pop()
            out[mask] += 1
            for j in a[v]:
                bit = 1 << labels[j]
                if not mask & bit:
                    todo.append((j, mask | bit))
    return dict(out)


def cycle_poly(a, labels):
    return dict(Counter(sum(1 << labels[i] for i in c) for c in sg_cycles(a)))


def determinant_poly(a, labels):
    ans = {}
    for mask in range(1 << len(a)):
        ids = [i for i in range(len(a)) if mask >> i & 1]
        z = det([[-int(j in a[i]) for j in ids] for i in ids])
        if z:
            ans[sum(1 << labels[i] for i in ids)] = z
    return ans


def minus_log(d, n):
    h = addp({0: 1}, timesp(d, -1))
    ans, p = {}, {0: 1}
    for j in range(1, n + 1):
        p = mulp(p, h)
        if not p:
            break
        ans = addp(ans, timesp(p, Fraction(1, j)))
    assert all(x.denominator == 1 for x in ans.values())
    return {m: int(x) for m, x in ans.items()}


def exponential_inventory(cycles, n):
    # Products of ordered cycle lists, divided by the length factorial.
    layer = {(0, ()): 1}
    inventory = Counter()
    j = 0
    while layer:
        nxt = Counter()
        for (mask, parts), x in layer.items():
            assert x % factorial(j) == 0
            inventory[frozenset(i for i in range(n) if mask >> i & 1), parts] += x // factorial(j)
            for s, count in cycles.items():
                if not s & mask:
                    nxt[mask | s, tuple(sorted(parts + (s.bit_count(),)))] += x * count
        j += 1
        layer = nxt
    return inventory


def check_inventory(a, q):
    n = len(a)
    d = determinant_poly(a, list(range(n)))
    cycles = minus_log(d, n)
    assert cycles == cycle_poly(a, list(range(n)))
    assert all(m.bit_count() > q for m in cycles)
    inventory = exponential_inventory(cycles, n)
    assert inventory == bl_inventory(a, list(range(n)))
    # Evaluate all character rows with distinct diagonal marks.
    x = list(range(2, n + 2))
    shape_values = Counter()
    for (support, parts), count in inventory.items():
        mu = tuple(reversed(parts)) + (1,) * (n - len(support))
        value = count * q ** len(support) * prod(x[i] for i in range(n) if i not in support)
        for shape in ch_parts(n):
            shape_values[shape] += value * ch_value(shape, mu)
    score = [[x[i] * (i == j) + q * (j in a[i]) for j in range(n)] for i in range(n)]
    assert det(score) == shape_values[(1,) * n]
    assert shape_values[n,] == sum(q ** s.bit_count() * prod(
        x[i] for i in range(n) if not s >> i & 1) for s in cr_perms(a))
    assert sum(ch_value(p, (1,) * n) * v for p, v in shape_values.items()) == factorial(n) * prod(x)
    for support in {s for s, _ in inventory if s}:
        coeff = [sum(c * ch_value(p, tuple(reversed(parts)) + (1,) * (n - len(s)))
                     for (s, parts), c in inventory.items() if s == support) for p in ch_parts(n)]
        assert min(coeff) < 0 < max(coeff)
    return d, cycles


def check_sub(base, children, q):
    graph, blocks = subgraph(base, children)
    n = len(graph)
    direct, _ = check_inventory(graph, q)
    b = [path_poly(a, ids) for a, ids in zip(children, blocks)]
    d = [determinant_poly(a, ids) for a, ids in zip(children, blocks)]
    outer = determinant_poly(base, list(range(len(base))))
    substituted = addp(*(timesp(mulp(*(b[i] for i in range(len(b)) if mask >> i & 1)), c)
                         for mask, c in outer.items()))
    assert mulp(*d, substituted) == direct
    paths, layer = {}, b
    for _ in range(n):
        paths = addp(paths, *layer)
        layer = [mulp(b[i], addp(*(layer[j] for j in row))) for i, row in enumerate(base)]
    assert paths == path_poly(graph, list(range(n)))
    if all(row == {(i + 1) % len(base)} for i, row in enumerate(base)):
        assert mulp(*d, addp({0: 1}, timesp(mulp(*b), -1))) == direct
    return graph, blocks


def check_covers():
    count = 0
    for q in range(2, 10):
        for d in range(1, 5):
            n, g = q * d + 1, q + 1
            a = interval(q, d)
            if n <= 10:
                _, cycles = check_inventory(a, q)
                steps = Counter()
                for length in range(g, n + 1):
                    for word in product(range(1, d + 1), repeat=length):
                        if sum(word) % n:
                            continue
                        pos = [0]
                        for x in word[:-1]:
                            pos.append((pos[-1] + x) % n)
                        if len(set(pos)) == length:
                            for i in range(n):
                                steps[sum(1 << ((i + j) % n) for j in pos)] += 1
                assert all(val == mask.bit_count() * cycles.get(mask, 0)
                           for mask, val in steps.items()) and steps.keys() == cycles.keys()
                assert sum(mask.bit_count() == g and mask & 1 for mask in cycles) == comb(d + g - 2, g - 1)
                count += 1
    one, pair, arc = [set()], [set(), set()], [{1}, set()]
    families = []
    for q in range(2, 7):
        base = interval(q, 1)
        families.append((base, [pair, arc] + [one] * (q - 1), q))
        families.append((base, [arc] + [one] * q, q))
    families.extend([(interval(2, 1), [interval(2, 1)] * 3, 2),
                     (interval(2, 2), [one, arc, pair, one, one], 2),
                     (interval(2, 1), [interval(2, 1), pair, arc], 2)])
    for base, children, q in families:
        check_sub(base, children, q)
    print("Inventory, log, Schur signs and marked transfers:", count, "intervals and", len(families), "substitutions")


def divpoly(p, d):
    p = list(p)
    assert d[-1] == 1
    q = [0] * max(0, len(p) - len(d) + 1)
    for i in reversed(range(len(q))):
        q[i] = p[i + len(d) - 1]
        for j, x in enumerate(d):
            p[i + j] -= q[i] * x
    return q, p[:len(d) - 1]


@cache
def cyclotomic(n):
    p = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            p, rem = divpoly(p, cyclotomic(d))
            assert not any(rem)
    return p


def roots_product(n, factors):
    # Pairs (exponent, coefficient) in Q[z]/(z^n-1), then reduce at a primitive root.
    v = [1] + [0] * (n - 1)
    for factor in factors:
        w = [0] * n
        for i, x in enumerate(v):
            for j, y in factor:
                w[(i + j) % n] += x * y
        v = w
    _, rem = divpoly(v, cyclotomic(n))
    assert not any(rem[1:])
    return rem[0]


def spectral_det(a, x, t):
    return det([[x * (i == j) + t * (j in row) for j in range(len(a))]
                for i, row in enumerate(a)])


def minimal_degree(a):
    n = len(a)
    m, p = mat(a), eye(n)
    rows = []
    for j in range(n + 1):
        rows.append(sum(p, []))
        if rank(rows) < len(rows):
            return j
        p = mm(p, m)
    raise AssertionError("Missing power relation")


def comm_rank(a):
    rev, n = bl_reverse(a), len(a)
    rows = []
    for i in range(n):
        for j in range(n):
            p = Counter({n * i + k: 1 for k in a[j]})
            p.subtract({n * k + j: 1 for k in rev[i]})
            rows.append(clean(p))
    return rank(rows)


def rooted_pairs(a, g):
    n = len(a)
    counts = [0] * n
    def search(v, used):
        if len(used) == g:
            if 0 in a[v]:
                for x in used:
                    counts[x] += 1
            return
        for j in a[v] - used:
            search(j, used | {j})
    search(0, {0})
    return counts


def check_orbits():
    for q in range(2, 8):
        for d in range(1, 5):
            a, n = interval(q, d), q * d + 1
            x, t = 2, q
            factors = [[(0, x)] + [(i * j, t) for j in range(1, d + 1)] for i in range(n)]
            assert roots_product(n, factors) == spectral_det(a, x, t)
            if n <= 15:
                assert minimal_degree(a) == n - max(0, gcd(n, d + 1) - 2)
    for g in range(3, 7):
        q, d, n = g - 1, g + 1, g ** 2
        a, ring = interval(q, d), interval(q, 1)
        tower, _ = subgraph(ring, [ring] * g)
        chord = interval(n - 1, 1)
        chord[0].add(2)
        cr_prime(chord)
        assert det(mat(a)) and det(mat(chord))
        assert all((i + 1) % n in row for i, row in enumerate(chord))
        assert not any(rooted_pairs(chord, g))
        counts, tcounts = rooted_pairs(a, g), rooted_pairs(tower, g)
        assert counts[0] == comb(d + g - 2, g - 1)
        assert tcounts[0] == 1 + g ** (g - 1)
        for j in range(1, n):
            r, b = 1 + (j - 1) // d, 1 + (j - 1) % d
            assert counts[j] == comb(d - b + r - 1, r - 1) * comb(b + g - r - 2, g - r - 1)
            assert (counts[j] == 1) == (j in (1, n - 1))
            assert tcounts[j] == (1 if j < g else g ** (g - 2))
        assert n - max(0, gcd(n, d + 1) - 2) > 2 * g - 1
        if n <= 16:
            h = gcd(n, d + 1)
            assert minimal_degree(a) == n - max(0, h - 2)
            assert minimal_degree(tower) == 2 * g - 1
            assert minimal_degree(chord) == n
            assert comm_rank(a) == n * n - (n - h + 1 + (h - 1) ** 2)
            assert comm_rank(tower) == n * n - (1 + (g - 1) * (1 + g * g))
        # Check regular-support cancellation in (G2) with independent integer scalings.
        for graph in (a, tower):
            if g > 4:
                continue
            edges = {tuple(sorted(w)) for w in walks(graph, g) if w[0] in graph[w[-1]]}
            r = sum(0 in s for s in edges)
            scale = [i + 2 for i in range(n)]
            assert all(sum(j in s for s in edges) == r for j in range(n))
            assert prod(prod(scale[i] for i in s) for s in edges) == prod(scale) ** r
    for g, height in ((3, 1), (3, 2), (3, 3), (4, 2), (5, 2)):
        graph = [set()]
        ring = interval(g - 1, 1)
        for _ in range(height):
            graph, _ = subgraph(ring, [graph] * g)
        factors = [[(0, 2 + (g ** height - 1))]]
        for h in range(1, height + 1):
            for j in range(1, g):
                factors += [[(0, 2 + g ** (h - 1) - 1), (j, (g - 1) * g ** (h - 1))]] * g ** (height - h)
        assert roots_product(g, factors) == spectral_det(graph, 2, g - 1)
        assert rooted_pairs(graph, g)[0] == sum(g ** (i * (g - 1)) for i in range(height))
    print("Fourier products, pair incidence, conjugation multiplicities and tangent ranks passed.")


def flat(words, slots, coeff=None):
    rows = {}
    for word in words:
        left = tuple(word[i] for i in slots)
        right = tuple(word[i] for i in range(len(word)) if i not in slots)
        w = 1 if coeff is None else coeff[word]
        if w:
            rows.setdefault(left, {})[right] = w
    return rank(rows.values())


def perm_type(w):
    seen = set()
    parts = []
    for i in range(len(w)):
        if i not in seen:
            k = 0
            while i not in seen:
                seen.add(i)
                k += 1
                i = w[i]
            parts.append(k)
    return tuple(sorted(parts, reverse=True))


def check_cover_width(a):
    n = len(a)
    full = {p: perm_type(p) for p in permutations(range(n))
            if all(j == i or j in a[i] for i, j in enumerate(p))}
    for k in range(1, n):
        blocks = {}
        for p in full:
            left, right = blocks.setdefault(frozenset(p[:k]), (set(), set()))
            left.add(p[:k])
            right.add(p[k:])
        for shape in ch_parts(n):
            coeff = {p: ch_value(shape, mu) for p, mu in full.items()}
            widths = [rank([[coeff[x + y] for y in right] for x in left])
                      for left, right in blocks.values()]
            assert sum(widths) == flat(full, tuple(range(k)), coeff)
            assert max(widths) <= ch_value(shape, (1,) * n) ** 2
            if shape in ((n,), (1,) * n):
                assert all(w == 1 for w in widths)


def verify_derivatives(words, k):
    for a in range(k + 1):
        mats = {}
        for w in words:
            for ss in combinations(range(k), a):
                dx = tuple((i, w[i]) for i in ss)
                rest = tuple((i, w[i]) for i in range(k) if i not in ss)
                mats.setdefault(dx, {})[rest] = 1
        total = sum(flat(words, s) for s in combinations(range(k), a))
        assert rank(mats.values()) == total <= (1 << (k - 1)) * len(words)
    # Coefficient of a general degree-k monomial in the polarization identity.
    for e in product(range(k + 1), repeat=k):
        if sum(e) != k:
            continue
        weight = sum(prod(t ** (x + 1) for t, x in zip(signs, e[1:]))
                     for signs in product((-1, 1), repeat=k - 1))
        assert weight * factorial(k) // prod(factorial(x) for x in e) == (
            2 ** (k - 1) * factorial(k) if min(e) else 0)


def abp_cofactor(a, k):
    n = len(a)
    # Source, k-1 vertex layers, sink.
    size = 2 + (k - 1) * n
    b = eye(size)

    def val(s, j):
        return 2 + 3 * s + j

    for j in range(n):
        b[0][1 + j] -= val(0, j)
    for s in range(1, k):
        for i, row in enumerate(a):
            for j in row:
                v = size - 1 if s == k - 1 else 1 + s * n + j
                b[1 + (s - 1) * n + i][v] -= val(s, j)
    assert (-1) ** (size - 1) * det([row[1:] for row in b[:-1]]) == sum(
        prod(val(i, x) for i, x in enumerate(w)) for w in walks(a, k))


def check_widths():
    tests = 0
    for q in range(2, 7):
        g = q + 1
        ring = interval(q, 1)
        for a in (ring, interval(q, 2)):
            n = len(a)
            assert rank(mat(a)) == n
            assert bl_cycle_ranks(a, g)[0] <= n
            for k in range(2, min(g + 1, 6)):
                words = walks(a, k)
                assert all(len(set(w)) == k for w in words)
                closed = [w for w in words if w[0] in a[w[-1]]]
                assert bool(closed) == (k == g)
                abp_cofactor(a, k)
                if k <= 4 and n <= 7:
                    verify_derivatives(words, k)
                    if closed:
                        verify_derivatives(closed, k)
                for s in range(1, k):
                    assert flat(words, tuple(range(s))) == n
                    pairs = [sorted({(w[0], w[-1]) for w in walks(a, t)}) for t in (s, k - s)]
                    r = rank([[int(c in a[b] and i in a[j]) for c, j in pairs[1]]
                              for i, b in pairs[0]])
                    assert r == flat(closed, tuple(range(s)))
                    if n == g and k == g:
                        assert r == g
                    tests += 1
        if g <= 6:
            check_cover_width(ring)
    check_cover_width(interval(2, 2))
    for q in range(2, 5):
        base = interval(q, 1)
        children = [[{1}, set()], [set(), set()]] + [[set()]] * (q - 1)
        a, ids = subgraph(base, children)
        n, m = len(a), len(base)
        groups = [i for i in range(m) for _ in ids[i]]
        u = [[int(i == j) for j in range(m)] for i in groups]
        b = [[int(j in row and groups[i] == groups[j]) for j in range(n)]
             for i, row in enumerate(a)]
        aug = [row + ext for row, ext in zip(b, mm(u, mat(base)))]
        aug += [[-x for x in c] + r for c, r in zip(zip(*u), eye(m))]
        assert rank(aug) == rank(mat(a)) + m
        for k in range(2, q + 4):
            for simple in (False, True):
                pieces = set()
                def runs(w, prev):
                    if len(w) == k:
                        pieces.add(w)
                        return
                    for h in (range(m) if prev is None else base[prev]):
                        for ell in range(1, k + 1 - len(w)):
                            for p in walks(children[h], ell, simple):
                                new = tuple(ids[h][i] for i in p)
                                if not simple or set(new).isdisjoint(w):
                                    runs(w + new, h)
                runs((), None)
                assert pieces == set(walks(a, k, simple))
                for s in range(1, k):
                    left = {(p[-1], frozenset(p) if simple else None) for p in walks(a, s, simple)}
                    right = {(p[0], frozenset(p) if simple else None) for p in walks(a, k - s, simple)}
                    assert flat(pieces, tuple(range(s))) == rank(
                        [[int(j in a[i] and (not simple or v.isdisjoint(w))) for j, w in right]
                         for i, v in left])
        if n <= 7:
            check_cover_width(a)
    print("Ordered ABP and IMM cuts:", tests, "plus cover blocks, cofactor, run and derivative checks")


def exterior_example(q, m):
    # First m labels are the tournament. The next q labels are singleton slots.
    h = m + q
    r, n = 2 * q, h + 2 * q
    a = [set(range(i + 1, m + 1)) | {h} for i in range(m)]
    a.extend([{i + 1, h} for i in range(m, h - 1)] + [set(range(m)) | {h}])
    a.extend([{i + 1} for i in range(h, n - 1)] + [set(range(0, m, 2))])
    rev = bl_reverse(a)
    assert all((i + 1) % n in row for i, row in enumerate(a))
    assert len({len(x) for x in a}) > 1 and len({len(x) for x in rev}) > 1
    assert len(a[h]) != len(rev[h])
    cr_prime(a)
    assert det(mat(a))
    # Compute all diagonals of A^j by exact walk counts.
    p = eye(n)
    for j in range(1, q + 2):
        p = [[sum(row[w] for w in col) for col in rev] for row in p]
        if j <= q:
            assert all(p[i][i] == 0 for i in range(n))
        else:
            assert [row[i] for i, row in enumerate(p)] == [1] * m + [m] * q + [0] * r
    u = [i for i, row in enumerate(p) if not row[i]]
    b = [[int(j in row) for j in u] for row in a]
    assert rank(b) == r
    assert all(1 + q * rank([b[i] for i in inc]) <= r for inc in rev)
    assert cr_load(a, q, [1] * n)[h] > 0
    assert (q - 1) * h - 2 * (r - 1) > 0
    # All nonzero bases use one core row and each nonterminal path row.
    assert b[-1] == [0] * r and b[:h] == [eye(r)[0]] * h
    assert b[h:-1] == eye(r)[1:]
    assert all(det([b[i]] + b[h:-1]) == 1 for i in range(h))
    z = list(range(2, n + 2))
    weighted = [[v * z[i] for v in row] for i, row in enumerate(b)]
    assert det(mm(list(zip(*b)), weighted)) == sum(z[:h]) * prod(z[h:-1])
    loads = cr_load(a, q, [1] * h + [h] * (r - 1) + [0])
    assert max(loads) == h * (q + 1 - r) < 0


def vertex_value(a, q):
    n = len(a)
    eq = [1] * n + [0]
    constraints = [row + [0] for row in eye(n)]
    constraints += [[int(i == j) + q * int(j in row) for j in range(n)] + [-1]
                    for i, row in enumerate(a)]
    constraints += [[0] * n + [1], [0] * n + [-1]]
    bounds = [0] * (2 * n + 1) + [-q]
    best = Fraction(0)
    for active in combinations(range(len(bounds)), n):
        b = [eq] + [constraints[i] for i in active]
        rhs = [1] + [bounds[i] for i in active]
        denom = det(b)
        if not denom:
            continue
        v = [Fraction(det([r[:j] + [t] + r[j + 1:] for r, t in zip(b, rhs)]), denom)
             for j in range(n + 1)]
        if v[-1] > best and all(sum(x * y for x, y in zip(row, v)) >= c
                                for row, c in zip(constraints, bounds)):
            best = v[-1]
    return best


def check_exterior_recovery():
    for q in range(2, 10):
        for m in (6 * q, 6 * q + 1):
            exterior_example(q, m)
    for g in range(3, 8):
        for exceptional in (set(), {0}, {0, 1}):
            a = bl_graph(g, 2, g, exceptional)
            recovered = [set() for _ in a]
            for i, j in combinations(range(len(a)), 2):
                x, y = i + 1, j + 1
                assert not (i in a[j] and j in a[i])
                response = -det([[x, int(j in a[i]) + x], [int(i in a[j]) + y, y]])
                assert response in (0, x, y)
                if response == x:
                    recovered[j].add(i)
                if response == y:
                    recovered[i].add(j)
            assert a == recovered
    for q in range(2, 5):
        assert vertex_value(interval(q, 1), q) == 1
        if q < 4:
            assert vertex_value(interval(q + 1, 1), q) == Fraction(q + 1, q + 2)
    print("Exterior-power test on 16 prime graphs, rank-one probes and exact game vertices passed.")


def check_order_and_powers():
    for g in range(3, 10):
        cycle = interval(g - 1, 1)
        for k in range(2, g + 2):
            words = walks(cycle, k)
            cuts = [flat(words, s) for size in range(k)
                    for s in combinations(range(1, k), size)]
            assert cuts[0] == 1 and set(cuts[1:]) == {g}
            assert sum(cuts) + flat(words, (0,)) - 1 == len(words) * 2 ** (k - 1)
            if k == g:
                assert all(w[0] in cycle[w[-1]] for w in words)
        for m in range(1, 6):
            block = [set(range(i + 1, 2 * m)) for i in range(2 * m)]
            a, _ = subgraph(cycle, [block] + [[set()] for _ in range(g - 1)])
            n = len(a)
            covers = cr_perms(a)
            assert len(covers) == 2 ** (2 * m)
            assert sg_count(a)
            prefixes = [set() for _ in range(n)]
            odds = set()
            for mask in covers:
                support = [i for i in range(n) if mask >> i & 1]
                p = list(range(n))
                for i, j in sg_pairs_on(support):
                    assert j in a[i]
                    p[i] = j
                for j in range(1, n):
                    prefixes[j].add(frozenset(p[:j]))
                odds.add(frozenset(p[:2 * m:2]))
            assert all(len(s) <= 1 + j * (n - j) for j, s in enumerate(prefixes))
            assert len(odds) >= 2 ** m
    print("Apolar bound and exponential row-order comparison passed.")


def marked_rooks(a, labels, q):
    # DP over partial injections, with every internal edge weighted as in X+qA.
    layer = {0: 1}
    for i, row in enumerate(a):
        out = Counter(layer)
        for mask, count in layer.items():
            for j in row | {i}:
                if not mask >> j & 1:
                    out[mask | (1 << j)] += count * (labels[i] if i == j else q)
        layer = out
    ans = [0] * (len(a) + 1)
    for mask, count in layer.items():
        ans[len(a) - mask.bit_count()] += count
    return ans


def check_reversal_transfer():
    for g in range(3, 6):
        h, q = 3 * g, g - 1
        ref = bl_graph(g, 2, g, set())
        f = [row & set(range(h)) for row in ref[:h]]
        ft = bl_reverse(f)
        assert cycle_poly(f, range(h)) == cycle_poly(ft, range(h))
        assert path_poly(f, range(h)) == path_poly(ft, range(h))
        if g <= 4:
            assert bl_inventory(f, range(h)) == bl_inventory(ft, range(h))
        dets, perms = set(), set()
        x = [j + 2 for j in range(len(ref))]
        for e in (set(), {0}, {0, 1}):
            a = bl_graph(g, 2, g, e)
            dets.add(det([[x[i] * (i == j) + q * (j in row) for j in range(len(a))]
                          for i, row in enumerate(a)]))
            if g <= 4:
                rooks = [marked_rooks(ft if i in e else f, x[h * i:h * (i + 1)], q)
                         for i in range(g)]
                perms.add(sum(prod(factorial(k) * q ** k * r[k] for r in rooks)
                              for k in range(h + 1)))
        assert len(dets) == 1
        if g <= 4:
            assert len(perms) == 1
    print("Full marked child inventories and whole-graph evaluations under reversal passed.")



def main():
    start = perf_counter_ns()
    assert __debug__ and sys.dont_write_bytecode
    check_characters()
    check_covers()
    check_signings()
    check_widths()
    check_order_and_powers()
    check_reversal_transfer()
    check_orbits()
    check_criteria()
    check_exterior_recovery()
    check_blindness()
    check_hom()
    here = Path(__file__).resolve().parent
    assert not list(here.rglob("__pycache__")) and not list(here.rglob("*.pyc"))
    elapsed = perf_counter_ns() - start
    status = Path("/proc/self/status").read_text(encoding="ascii").splitlines()
    peak = next(int(line.split()[1]) for line in status if line.startswith("VmHWM:"))
    print("PASS | elapsed ns =", elapsed, "| peak RSS KiB =", peak, "| bytecode artifacts = 0")


if __name__ == "__main__":
    main()

