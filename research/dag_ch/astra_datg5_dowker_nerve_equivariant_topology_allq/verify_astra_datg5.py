#!/usr/bin/env python3
"""Exact finite checks for DATG 5. Python 3.10+, standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import sys

FIELDS = (0, 2, 3, 5)  # zero denotes Q
EMPTY = frozenset()
UNIT = {EMPTY}


def subsets(s, low=0):
    a = sorted(s)
    for k in range(low, len(a) + 1):
        yield from map(frozenset, combinations(a, k))


def complex_of(generators):
    result = UNIT.copy()
    for f in generators:
        result.update(subsets(f))
    return result


def graph(rows):
    return tuple(map(frozenset, rows))


def interval(n, d):
    return graph({(i + j) % n for j in range(1, d + 1)} for i in range(n))


def reverse(g):
    return graph({i for i, row in enumerate(g) if j in row} for j in range(len(g)))


def induce(g, s):
    v = sorted(s)
    return graph({j for j, w in enumerate(v) if w in g[u]} for u in v)


def balls(g, k, closed=False):
    rows = []
    for i in range(len(g)):
        seen = {i}
        for _ in range(k):
            seen |= set().union(*(g[j] for j in seen))
        rows.append(seen if closed else seen - {i})
    return graph(rows)


def qfree(g, q):
    reach = [{i} for i in range(len(g))]
    for _ in range(q):
        reach = [set().union(*(g[j] for j in a)) for a in reach]
        if any(i in a for i, a in enumerate(reach)):
            return False
    return True


def flags(g):
    def extend(prefix, choices):
        yield prefix
        for i in sorted(choices):
            yield from extend(prefix | {i}, choices & g[i])
    return set(extend(EMPTY, frozenset(range(len(g)))))


def rank(columns, p):
    """Eliminate sparse columns at their last nonzero row."""
    pivots = {}
    for raw in columns:
        v = {i: (a % p if p else F(a)) for i, a in raw.items() if (a % p if p else a)}
        while v:
            j = max(v)
            if j not in pivots:
                inv = pow(v[j], -1, p) if p else 1 / v[j]
                pivots[j] = {i: (a * inv % p if p else a * inv)
                             for i, a in v.items()}
                break
            t = v[j]
            for i, a in pivots[j].items():
                b = v.get(i, 0) - t * a
                if p:
                    b %= p
                if b:
                    v[i] = b
                else:
                    v.pop(i, None)
    return len(pivots)


def cellular(cells, dimension, boundary, fields=FIELDS):
    layers = {}
    for c in cells:
        layers.setdefault(dimension(c), []).append(c)
    top = max(layers, default=-1)
    count = [len(layers[j]) for j in range(top + 1)]
    ranks = {p: [0] for p in fields}
    prev = []
    for k in range(1, top + 1):
        lookup = {c: i for i, c in enumerate(layers[k - 1])}
        cols = []
        for c in layers[k]:
            v = {lookup[b]: a for b, a in boundary(c)}
            assert len(v) >= 2
            if k > 1:
                check = Counter()
                for i, a in v.items():
                    for j, b in prev[i].items():
                        check[j] += a * b
                assert not any(check.values())
            cols.append(v)
        for p in fields:
            ranks[p].append(rank(cols, p))
        prev = cols
    result = {}
    for p, r in ranks.items():
        r.append(0)
        result[p] = tuple(b - r[i] - r[i + 1] for i, b in enumerate(count))
        assert all(x >= 0 for x in result[p])
        assert sum((-1)**i * (a - b) for i, (a, b) in
                   enumerate(zip(count, result[p]))) == 0
    return count, result


def simplicial_boundary(c):
    for j, i in enumerate(sorted(c)):
        yield c - {i}, (-1)**j


def homology(k, fields=FIELDS):
    """Reduced polynomial. Exponent j+1 records reduced H_j, including j=-1."""
    assert EMPTY in k
    cells = sorted(k - UNIT, key=lambda c: (len(c), sorted(c)))
    _, betti = cellular(cells, lambda c: len(c) - 1, simplicial_boundary, fields)
    out = {}
    for p, b in betti.items():
        out[p] = Counter({j + 1: x for j, x in enumerate(b) if x})
        if b:
            out[p][1] -= 1
            out[p] = +out[p]
        else:
            out[p][0] = 1
    return out


def multiply(*factors, shift=0):
    out = Counter({shift: 1})
    for factor in factors:
        a = Counter()
        for i, x in out.items():
            for j, y in factor.items():
                a[i + j] += x * y
        out = a
    return out


def arc_prediction(n, s):
    if s == n - 1:
        return Counter()
    shift = 0
    while 2 * s >= n:
        n, s = s, 2 * s - n
        shift += 2
    return Counter({shift + 1: n - 1}) if not s else Counter({shift + 2: 1})


def check_tight():
    comparisons = 0
    examples = []
    for q in range(2, 11):
        for d in range(1, 10 // q + 1):
            n = q * d + 1
            g = interval(n, d)
            assert qfree(g, q) and not qfree(g, q + 1)
            fl = flags(g)
            assert fl == complex_of(balls(g, 1, True))
            assert all(b == {2: 1} for b in homology(fl).values())
            for k in range(1, q + 1):
                for closed in (False, True):
                    s = k * d - 1 + int(closed)
                    forward = complex_of(balls(g, k, closed))
                    backward = complex_of(balls(reverse(g), k, closed))
                    assert forward == backward == complex_of(
                        {(i + j) % n for j in range(s + 1)} for i in range(n))
                    want = arc_prediction(n, s)
                    assert all(b == want for b in homology(forward).values())
                    comparisons += 1
                    if (q, d, k, closed) in ((5, 2, 3, False), (5, 2, 5, False),
                                              (5, 2, 5, True), (5, 1, 3, True)):
                        examples.append((n, s, dict(want)))
                if k < q:
                    a, b = balls(g, k, True), balls(reverse(g), q - k)
                    assert all(not (x & y) for x, y in zip(a, b))
    print("Tight ball comparisons:", comparisons, "sample (n,s,reduced polynomial):", examples)


def hom_cells(g, m):
    """Generate all maps, then close under legal one-vertex extensions."""
    def walks(a):
        if len(a) == m:
            if a[0] in g[a[-1]]:
                yield tuple(frozenset({i}) for i in a)
            return
        for x in sorted(g[a[-1]]) if a else range(len(g)):
            yield from walks(a + (x,))

    cells = set(walks(()))
    todo = list(cells)
    while todo:
        a = todo.pop()
        for i in range(m):
            for x in range(len(g)):
                if (x not in a[i] and a[(i + 1) % m] <= g[x]
                        and all(x in g[y] for y in a[i - 1])):
                    b = a[:i] + (a[i] | {x},) + a[i + 1:]
                    if b not in cells:
                        cells.add(b)
                        todo.append(b)
    return cells


def hom_boundary(a):
    parity = 1
    for i, c in enumerate(a):
        if len(c) > 1:
            for b, s in simplicial_boundary(c):
                yield a[:i] + (b,) + a[i + 1:], parity * s
        parity *= (-1)**(len(c) - 1)


def hom_data(cells, m):
    ordered = sorted(cells, key=lambda a: tuple(tuple(sorted(s)) for s in a))
    return cellular(ordered, lambda a: sum(map(len, a)) - m, hom_boundary)


def check_hom():
    total = 0
    for q in range(2, 10):
        for d in range(1, 1 + min(5, 14 // q)):
            m, n = q + 1, q * d + 1
            g = interval(n, d)
            assert all(not hom_cells(g, j) for j in range(2, m))
            cells = hom_cells(g, m)
            for c in cells:
                assert sum(map(len, c)) == len(set().union(*c))
                assert all(c[i:] + c[:i] in cells and c[i:] + c[:i] != c
                           for i in range(1, m))
            f, b = hom_data(cells, m)
            assert f == [n * comb(d + m - 2, m - 1) * comb(d - 1, j) for j in range(d)]
            expect = (m,) if d == 1 else (1, 1) + (0,) * (d - 2)
            assert all(z == expect for z in b.values())
            total += len(cells)
    print("Directed Hom product cells checked:", total)


def substitute(g, fibers):
    starts = [sum(map(len, fibers[:i])) for i in range(len(g))]
    blocks = graph(range(a, a + len(h)) for a, h in zip(starts, fibers))
    return graph(set().union(*(blocks[j] for j in g[i])) |
                 {starts[i] + x for x in row}
                 for i, h in enumerate(fibers) for row in h)


def flag_prediction(base, fibers):
    k = flags(base)
    inner = [homology(flags(h)) for h in fibers]
    prediction = homology(k)
    for s in k - UNIT:
        link = {t - s for t in k if s <= t}
        b = homology(link)
        for p in FIELDS:
            prediction[p] += multiply(b[p], *(inner[i][p] for i in s))
    return prediction


def dowker_prediction(base, fibers, k, closed):
    r = balls(base, k)
    inner = [complex_of(balls(h, k, closed)) for h in fibers]
    active = {i for i, f in enumerate(inner) if f != UNIT}
    b = [homology(f) for f in inner]
    e = graph(x | ({i} & active) for i, x in enumerate(r))
    out = homology(complex_of(e))
    for s in subsets(active, 1):
        if any(not (s - {i}) <= r[i] for i in s):
            continue
        rows = {h for h in range(len(r)) if s <= r[h]}
        cols = set.intersection(*(set(r[i]) for i in s))
        if bool(rows) != bool(cols):
            continue
        residual = homology(complex_of(e[h] & cols for h in rows))
        for p in FIELDS:
            out[p] += multiply(residual[p], *(b[i][p] for i in s),
                               shift=len(s) - int(not rows))
    return out


def check_substitution():
    point, pair, edge = interval(1, 0), interval(2, 0), graph([{1}, set()])
    cycle = interval(3, 1)
    base_cases = [
        (2, cycle, [cycle] * 3),
        (2, cycle, [pair, point, cycle]),
        (2, interval(5, 2), [pair] * 5),
        (2, interval(5, 2), [edge, cycle, point, edge, point]),
        (2, graph([{1}, set(), set()]), [edge, edge, cycle]),
        (2, graph([{1, 2}, {2}, set(), {0, 1}]), [pair, edge, edge, point]),
        (5, interval(6, 1), [edge, pair, point, edge, point, point]),
        (6, interval(7, 1), [pair, edge, point, point, point, point, point]),
    ]
    checks = 0
    for q, g, fibers in base_cases:
        total = substitute(g, fibers)
        assert qfree(total, q)
        assert homology(flags(total)) == flag_prediction(g, fibers)
        m = q + 1
        _, b = hom_data(hom_cells(total, m), m)
        pieces = [hom_data(hom_cells(x, m), m)[1] for x in [g] + fibers]
        for p in FIELDS:
            assert all(v == sum(x[p][j] for x in pieces if j < len(x[p]))
                       for j, v in enumerate(b[p]))
            assert all(not any(x[p][len(b[p]):]) for x in pieces)
        for k in range(1, q + 1):
            for closed in (False, True):
                for base, hs, actual in ((g, fibers, total),
                                         (reverse(g), list(map(reverse, fibers)), reverse(total))):
                    b = homology(complex_of(balls(actual, k, closed)))
                    assert b == dowker_prediction(base, hs, k, closed)
                    checks += 1
    print("Substitutions:", len(base_cases), "flag/Hom and", checks, "ball tests")


def solve(rows, rhs):
    """Unique solution of a square system, or None for a singular basis."""
    n = len(rows)
    a = [[F(x) for x in row] + [F(t)] for row, t in zip(rows, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return tuple(row[-1] for row in a)


def matrix(g, q):
    return [[int(i == j) + q * int(j in row) for j in range(len(g))]
            for i, row in enumerate(g)]


def mv(a, x):
    return tuple(sum(c * w for c, w in zip(row, x)) for row in a)


def game(a, maximize=True):
    """Exact max min row score, or min max row score, over the column simplex."""
    n = len(a[0])
    best = None
    for support in subsets(range(n), 1):
        s = sorted(support)
        r = len(s)
        for tight in combinations(range(len(a)), r):
            rows = [[a[i][j] for j in s] + [-1] for i in tight]
            z = solve(rows + [[1] * r + [0]], [0] * r + [1])
            if z is None or min(z[:-1]) < 0:
                continue
            x = [F(0)] * n
            for j, value in zip(s, z[:-1]):
                x[j] = value
            val = (min if maximize else max)(mv(a, x))
            if val == z[-1] and (best is None or (val > best[0] if maximize else val < best[0])):
                best = val, tuple(x)
    assert best is not None
    return best


def arrangement(a):
    """Nerve of row caps together with the coordinate facets, using all vertices."""
    n = len(a)
    rows = a + [[int(i == j) for j in range(n)] for i in range(n)]
    rhs = [1] * n + [0] * n
    generators = set()
    for s in combinations(range(2 * n), n - 1):
        w = solve([[1] * n] + [rows[i] for i in s], [1] + [rhs[i] for i in s])
        if w is None or min(w) < 0:
            continue
        generators.add(frozenset(i for i, y in enumerate(mv(rows, w)) if y <= rhs[i]))
    return complex_of(generators)


def check_balance(g, q, y):
    """Lift rational dual weights to the incidence equations, including slack."""
    n = len(g)
    loads = Counter()
    for i, mass in enumerate(y):
        for h in range(q):
            loads[n, h] += mass
            loads[i, h] += mass
            for j in g[i]:
                for t in range(q):
                    loads[j, t] += mass
    for j in range(n):
        for h in range(q):
            slack = 1 - loads[j, h]
            assert slack >= 0
            loads[j, h] += slack
    assert len(loads) == q * (n + 1) and all(x == 1 for x in loads.values())


def check_geometry():
    samples = [(2, interval(5, 2)), (5, interval(6, 1)),
               (5, graph([{1, 2}, {2, 3}, {4}, {4}, set()]))]
    for q in range(2, 6):
        core = interval(q, 1)
        source = core + (frozenset(range(q)),)
        samples += [(q, g) for g in (core, source, reverse(source), core + (EMPTY,))]
    types = Counter()
    for q, g in samples:
        a = matrix(g, q)
        n = len(g)
        v, w = game(a)
        u, y = game(list(zip(*a)), False)
        assert v == u and min(mv(a, w)) == max(mv(list(zip(*a)), y))
        if v <= 1:
            check_balance(g, q, y)
        nerve = arrangement(a)
        full = frozenset(range(n)) in nerve
        assert full == (game(a, False)[0] <= 1)
        types[v <= 1, full] += 1
        want = {} if v <= 1 else {n - 1: 1}
        assert all(b == want for b in homology(nerve).values())
        kkm = all_intersect = True
        for s in subsets(range(n), 1):
            sub = matrix(induce(g, s), q)
            kkm &= game(sub)[0] <= 1
            complement = {n + i for i in range(n) if i not in s}
            all_intersect &= (s | complement) in nerve
        assert kkm == all_intersect == qfree(g, q)  # only for this sample list
    assert len(types) == 4
    print("Exact polytope cases (cover, full row nerve):", dict(types))


def grid(rows, w, q):
    """Integrate over all open shift intervals, using exact rational endpoints."""
    cumulative = [F(0)]
    for x in w:
        cumulative.append(cumulative[-1] + x)
    assert cumulative[-1] == 1
    cuts = sorted({q * x % 1 for x in cumulative} | {F(1)})
    missed = Counter()
    companion = {}
    for l, r in zip(cuts, cuts[1:]):
        shift = (l + r) / 2
        sampled = Counter(next(i for i, z in enumerate(cumulative[1:])
                               if (shift + k) / q < z) for k in range(q))
        missing = [i for i, row in enumerate(rows) if row.isdisjoint(sampled)]
        assert missing
        for i in missing:
            missed[i] += r - l
        if len(missing) == 1:
            companion[missing[0]] = sampled
    assert all(missed[i] == max(0, 1 - q * sum(w[j] for j in row))
               for i, row in enumerate(rows))
    assert sum(missed.values()) >= 1
    return companion


def check_rounding():
    checks = 0
    for q in range(2, 11):
        m = q + 1
        for d in range(1, 5):
            n = q * d + 1
            g = interval(n, d)
            dual = grid(g, [F(1, n)] * n, q)
            assert set(dual) == set(range(n))
            for i in range(n):
                for j in range(n):
                    assert sum(dual[j][k] for k in g[i]) == int(i != j)
                    assert sum(dual[k][i] for k in range(n) if j in g[k]) == int(i != j)
            for b in range(1, 5):
                z = [(j * j + 3 * j + b) % (2 * b + 3) for j in range(n)]
                grid(g, [F(x, sum(z)) for x in z], q)
                checks += 1
        # Tight nested example where the deficit bound is strictly stronger.
        g = substitute(interval(m, 1), [interval(m, 1)] + [interval(1, 0)] * q)
        w = [F(1, q * m)] * m + [F(1, m), F(1, q * m)] + [F(1, q)] * (q - 2)
        y = [F(1, m * m)] * m + [F(1, m)] * q
        assert sum(w) == sum(y) == 1
        assert set(mv(matrix(g, q), y)) == set(mv(matrix(reverse(g), q), y)) == {1}
        deficit = sum(max(0, 1 - q * sum(w[j] for j in row)) for row in g)
        assert deficit == F(q, m)
    print("Nonuniform shift integrations:", checks, "nested deficit controls: 9")


def check_topology():
    # The six-vertex triangulation of RP^2 as a directed bipartite relation.
    triples = ["123", "124", "135", "146", "156", "236", "245", "256", "345", "346"]
    relation = graph([{int(x) + 9 for x in t} for t in triples] + [set()] * 6)
    assert qfree(relation, 16)
    b = homology(complex_of(relation))
    assert b == homology(complex_of(reverse(relation)))
    assert b[2] == {2: 1, 3: 1} and not any(b[p] for p in (0, 3, 5))
    witnesses = []
    for q, g in [(q, interval(q * d + 1, d)) for q in range(2, 9)
                 for d in (1, 2) if q * d <= 8]:
        k = complex_of(reverse(g))
        found = False
        for s in subsets(range(len(g)), 1):
            induced = {f for f in k if f <= s}
            b = homology(induced, (2,))[2]
            if b and len(s) > q * min(b):
                found = True
                witnesses.append((q, len(g), len(s), min(b)))
                break
        assert found
    print("Field-sensitive Dowker control passed. First colorful obstructions:", witnesses)


def check_holes():
    # A directed q-cycle is induced-minimal bad at cutoff q, outside QFree(q).
    contacts = []
    for q in range(2, 12):
        a = matrix(interval(q, 1), q)
        c = [[x - 1 for x in row] for row in a]
        vertices = []
        for j in range(q):
            b = solve(c, [int(i == j) for i in range(q)])
            assert b is not None and min(b) >= 0
            assert all(b[i] > 0 for i in range(q) if i != j)
            assert sum(b) == 1  # y_j / (gamma - 1)
            assert mv(a, b) == tuple(1 + int(i == j) for i in range(q))
            if b[j] == 0:
                contacts.append((q, j))
            vertices.append(b)
        assert tuple(sum(row) for row in zip(*vertices)) == (1,) * q
    assert contacts == [(2, 0), (2, 1)]
    print("Minimal-hole controls: 10 cycles, coordinate contacts:", contacts)


def check_interval_orders():
    # Exhaust permissible permutations of the interval starts, pruning digons.
    counts = []
    for q in range(2, 9):
        for d in range(2, 8 // q + 1):
            n = q * d + 1
            rows = interval(n, d)
            solutions = set()

            def extend(prefix, remaining):
                i = len(prefix)
                if i == n:
                    if qfree(prefix, q):
                        solutions.add(prefix)
                    return
                for j in sorted(remaining):
                    if i in rows[j] or any(i in prefix[v] for v in rows[j] if v < i):
                        continue
                    extend(prefix + (rows[j],), remaining - {j})

            extend((), set(range(n)))
            assert solutions == {rows, reverse(rows)}
            counts.append((n, d, len(solutions)))
    print("Interval start permutations (n,d,solutions):", counts)


def borel_kernel(k, n, m, p, limit):
    """Test each base class by coboundary membership in the Borel total complex.

    Column a uses simplicial cochains in degree j-a. The cyclic resolution
    has horizontal arrows g-1 and norm. Vertical arrows have sign (-1)^a.
    """
    faces = sorted(k - UNIT, key=lambda c: (len(c), sorted(c)))
    idx = {s: j for j, s in enumerate(faces)}
    stride = len(faces)
    coboundary = [dict() for s in faces]
    action = []
    for j, s in enumerate(faces):
        if len(s) > 1:
            for b, sign in simplicial_boundary(s):
                coboundary[idx[b]][j] = sign
        rotated = [(x + n // m) % n for x in sorted(s)]
        inversions = sum(x > y for x, y in combinations(rotated, 2))
        action.append((idx[frozenset(rotated)], (-1)**inversions))
    norm = []
    for j in range(stride):
        z = Counter()
        t, sign = j, 1
        for _ in range(m):
            z[t] += sign
            t, epsilon = action[t]
            sign *= epsilon
        assert (t, sign) == (j, 1)
        norm.append(z)
    kernel = set()
    for degree in range(1, limit + 1):
        columns = []
        for j, s in enumerate(faces):
            a = degree - len(s)  # source total degree is degree - 1
            if a < 0:
                continue
            col = Counter({a * stride + i: (-1)**a * c
                           for i, c in coboundary[j].items()})
            offset = (a + 1) * stride
            if a % 2:
                for i, c in norm[j].items():
                    col[offset + i] += c
            else:
                t, sign = action[j]
                col[offset + j] -= 1
                col[offset + t] += sign
            columns.append(col)
        base = {degree * stride + j: 1 for j, s in enumerate(faces) if len(s) == 1}
        if rank(columns, p) == rank(columns + [base], p):
            kernel.add(degree)
    return kernel


def check_borel():
    checks = 0
    exceptional = []
    for n, m, p in [(3, 3, 3), (4, 4, 2), (6, 6, 2), (6, 6, 3),
                    (8, 4, 2), (8, 8, 2), (9, 9, 3)]:
        for s in range(n):
            k = complex_of(balls(interval(n, 1), s, True))
            limit = n + 2
            actual = borel_kernel(k, n, m, p, limit)
            threshold = n - n // p
            if s < threshold:
                expected = set(range(min(arc_prediction(n, s)), limit + 1))
            elif s == threshold and m % (p * p) == 0:
                expected = set(range(2 * p - 1, limit + 1, 2))
                exceptional.append((n, m, p, sorted(actual)))
            else:
                expected = set()
            assert actual == expected, (n, m, p, s, actual, expected)
            checks += limit
    print("Borel base classes:", checks, "odd-only thresholds (n,m,p,kernel):", exceptional)


def main():
    if not __debug__:
        raise RuntimeError("This verifier requires assertions enabled")
    assert sys.version_info >= (3, 10)
    check_tight()
    check_hom()
    check_substitution()
    check_topology()
    check_geometry()
    check_rounding()
    check_holes()
    check_interval_orders()
    check_borel()
    print("PASS: exact integer/Fraction checks over Q, F_2, F_3, F_5")


if __name__ == "__main__":
    main()
