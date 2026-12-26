#!/usr/bin/env python3
"""Exact certificate replay. No packages, subprocesses, file I/O or floating point."""
from collections import Counter
from fractions import Fraction as F


def choose2(x):
    return x * (x - 1) * F(1, 2)


class Poly:
    """Sparse multivariate polynomials over Q. A monomial is a sorted tuple."""

    def __init__(self, value):
        if isinstance(value, dict):
            self.data = {k: v for k, v in value.items() if v}
        elif isinstance(value, str):
            self.data = {(value,): F(1)}
        elif isinstance(value, Poly):
            self.data = value.data
        else:
            self.data = {(): F(value)} if value else {}

    def __add__(self, other):
        ans = Counter(self.data)
        ans.update(Poly(other).data)
        return Poly(ans)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.data.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) - self

    def __mul__(self, other):
        ans = Counter()
        for i, a in self.data.items():
            for j, b in Poly(other).data.items():
                ans[tuple(sorted(i + j))] += a * b
        return Poly(ans)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        ans = Poly(1)
        for _ in range(n):
            ans = ans * self
        return ans

    def __truediv__(self, value):
        return self * F(1, value)

    def zero(self):
        assert not self.data, self.data

    def positive(self):
        assert self.data.get((), 0) > 0 and min(self.data.values()) > 0, self.data


def algebra():
    t, b, d, k, g, h, j, x, u, y, a = map(Poly, "tbdkghjxuya")
    for q in (3, 4):
        s = d - a
        v = d - u
        yc = s - (q * u + 1)
        (s - v + q * a + 1 - v - ((q - 2) * (v - s) - yc)).zero()
        ((q - 2) * (s - v) + (q - 2) * (v - s) - y + y).zero()
    (d * x + (d - u) * (a - d + 1 - x + h)
     - (u * x + (d - u) * (1 + h) + (d - u) * (a - d))).zero()
    # Saturated four-case, the two bounds on the scalar maximum in (6).
    (d ** 2 / 4 - 4 * u * (d - 4 * u) - (4 * u - d / 2) ** 2).zero()
    p = 2 * d / 3
    ((4 * p / 3 + F(2, 3)) ** 2 - 4 * p * (8 * d / 27 + F(4, 9)) - F(4, 9)).zero()
    ((d / 3 + 1 - 8 * d / 27 - F(4, 9)) * d - F(1, 6)
     - (d ** 2 / 27 + 5 * d / 9 - F(1, 6))).zero()
    ((x + 1) ** 2 / 27 + 5 * (x + 1) / 9 - F(1, 6)).positive()
    s = x + 2
    (F(8, 3) * (3 * s - 2) * s - (12 * s / 5 - F(1, 3)) ** 2).positive()
    assert F(8, 3) * 2 > F(25, 9)
    # Two independent evaluations of the edge surplus and capacity.
    m = 4 * t + b
    r = m + t
    n = 5 * m
    edges = 5 * (m ** 2 + (4 * t + 1) * t + (4 * t + 1) * (b - 1)
                 + choose2(b - 1))
    (edges - choose2(n) + r * n - 5 * t * (b - 1)).zero()
    length = d - 3 * r - b
    size = n + length
    (size - d - r).zero()
    (edges + d * length - choose2(size) + r * size - choose2(d - 3 * r)
     - (b - 1) * (4 * r - d - b / 2)).zero()
    for value, double in [
        (2 * m - 1, b ** 2 + 12 * b * t + b + 72 * t ** 2 + 12 * t - 2),
        (4 * r, b ** 2 + 5 * b + 30 * t),
    ]:
        (2 * (value * n - edges - value * (value - r)) - double).zero()
    r0, d0 = 55 * k + 22, 200 * k + 80
    (40 * (d0 - r0) - 29 * d0).zero()
    (4 * r0 - d0 - 1 - (20 * k + 7)).zero()
    (25 * (11 * k + 1) ** 2 - choose2(70 * k + 7)
     - (575 * k ** 2 + 95 * k + 4)).zero()
    (575 * k ** 2 + 95 * k + 4).positive()
    # Ordered-core exclusion. Check both endpoint and normalized estimates.
    r = (F(1, 4) + g) * d
    def cap(v):
        return (d + r + F(1, 2)) * v - v ** 2 / 2 - d * (d - r)
    (cap(4 * r + 1) - (4 * r + 1 - d) * (d - r)).zero()
    z = F(3, 2) + g
    (cap(z * d) - (9 * g / 4 + g ** 2 / 2) * d ** 2 - z * d / 2).zero()
    for shift in (h, j):
        v = z + shift
        (v * (F(5, 4) + g - v / 2) - F(3, 4) - 5 * g / 4
         + shift / 4 + shift ** 2 / 2 - g ** 2 / 2).zero()
    (F(3, 2) * x + F(3, 16) - (F(1, 2) + x) * (x - F(3, 4))
     - F(85, 64) + (x - F(7, 8)) ** 2).zero()
    assert F(3, 2) - F(1, 16) - F(1, 32) == F(45, 32) > F(85, 64)
    print("Exact polynomial and sign certificates passed")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def mask_of(indices):
    ans = 0
    for i in indices:
        ans |= 1 << i
    return ans


def union(rows, mask):
    ans = 0
    for i in bits(mask):
        ans |= rows[i]
    return ans


def transpose(rows):
    rev = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            rev[j] |= 1 << i
    return rev


def closure(rows, source, allowed):
    seen = 1 << source
    active = seen
    while active:
        active = union(rows, active) & allowed & ~seen
        seen |= active
    return seen


class Graph:
    def __init__(self):
        self.o = []
        self.blocks = []
        self.a = []

    def block(self, size, degree=0):
        offset = len(self.o)
        vertices = list(range(offset, offset + size))
        self.blocks.append(vertices)
        self.a.extend([degree] * size)
        self.o.extend([0] * size)
        if degree:
            self.link(vertices, vertices, 1, degree)
        return vertices

    def put(self, vertex, targets):
        row = mask_of(targets)
        assert not self.o[vertex] & row
        self.o[vertex] |= row

    def join(self, left, right):
        row = mask_of(right)
        for v in left:
            assert not self.o[v] & row
            self.o[v] |= row

    def link(self, left, right, first, width):
        for i, v in enumerate(left):
            self.put(v, [right[(i + shift) % len(right)]
                         for shift in range(first, first + width)])

    def check(self, q, out=None, regular=False):
        self.i = transpose(self.o)
        self.n = len(self.o)
        self.h = [row | union(self.o, row) for row in self.o]
        self.rev = transpose(self.h)
        for v, row in enumerate(self.o):
            assert not (self.h[v] & (1 << v))
            assert not (self.h[v] & self.i[v])
            if q == 4:
                assert not (self.h[v] & self.rev[v])
            if out is not None:
                assert row.bit_count() == out
                if regular:
                    assert self.i[v].bit_count() == out

    def strong(self, allowed):
        root = next(bits(allowed))
        return all(closure(rows, root, allowed) == allowed for rows in (self.o, self.i))

    def scores(self, q, d):
        self.check(q, d)
        self.score = []
        self.twin = []
        for x, row in enumerate(self.o):
            second = self.h[x] & ~row
            mutual = (second & self.rev[x]).bit_count()
            raw = 2 * second.bit_count() - (2 * d if q == 4 else d + mutual)
            self.score.append(raw)
            common = union(self.i, row) | union(self.o, self.i[x])
            self.twin.append(common & ~(self.h[x] | self.rev[x] | (1 << x)))
        self.delta = sum(self.score) + sum(t.bit_count() for t in self.twin)
        omega = sum((self.twin[v] | self.h[v] | self.rev[v] | (1 << v)).bit_count()
                    for v in range(self.n))
        assert self.delta == omega - self.n * (q * d + 1)
        self.phi = [sum(self.score[x] + (self.twin[x] & pred).bit_count()
                        for x in bits(pred)) for pred in self.i]
        copies = sum((self.o[x] & self.o[y]).bit_count()
                     for x, row in enumerate(self.twin) for y in bits(row))
        assert sum(self.phi) == d * sum(self.score) + copies
        self.uniform = F(sum(self.phi), d)
        assert self.delta >= self.uniform
        if q == 4:
            for w, pred in enumerate(self.i):
                closed = pred | self.o[w] | (1 << w)
                k = pred.bit_count()
                outside = sum((self.h[x] & ~closed).bit_count() for x in bits(pred))
                assert self.phi[w] == k * (k + 1 - 2 * d) + 2 * outside


def check_sparse(graph, q, d):
    graph.scores(q, d)
    g = graph
    group = [mask_of(block) for block in g.blocks]
    owner = [i for i, block in enumerate(g.blocks) for _ in block]
    outer = [row & ~group[owner[x]] for x, row in enumerate(g.o)]
    ext_in = transpose(outer)
    b = [r.bit_count() for r in outer]
    c = [r.bit_count() for r in ext_in]
    quotient = Graph()
    quotient.block(len(group))
    for i, block in enumerate(g.blocks):
        a = g.a[block[0]]
        assert len(block) >= q * a + 1
        for j, x in enumerate(block):
            assert g.o[x] & group[i] == mask_of(
                block[(j + l) % len(block)] for l in range(1, a + 1))
        quotient.put(i, {owner[v] for v in bits(union(outer, group[i]))})
    quotient.check(3)
    assert all(not row & union(quotient.o, row) for row in quotient.o)
    total = F(0)
    price = F((q - 2) * d, q - 1)
    for x, row in enumerate(outer):
        if not row:
            continue
        for j in bits(quotient.o[owner[x]]):
            targets = row & group[j]
            if not targets:
                continue
            pset = g.h[x] & group[j]
            expansion = (pset & ~targets).bit_count()
            credit = F(0)
            debt = F(0)
            for w in bits(targets):
                cross = (g.i[w] & group[j] & ~pset)
                assert not cross & ~g.twin[x]
                t, s = b[x], b[w]
                credit += (F((q - 2) * d, t) * (s - t + expansion)
                           + (F(d, t) * expansion if q == 3 else 0)
                           + max(c[w] - q * g.a[x] - 1, 0) + 2 * cross.bit_count())
                debt += price * (1 - F(s, c[w]))
            assert credit >= debt
            total += credit
    rhs = price * sum(b[x] for x, val in enumerate(c) if not val)
    assert sum(g.phi) >= total >= rhs
    return rhs / d


def sparse_suite():
    # Split entry and irregular shrinking links, plus the positive source term.
    for c, sizes in [(5, [0, 2, 7, 11, 21]), (8, [0, 1, 3, 7, 16, 29, 33])]:
        g = Graph()
        d, m = 5 * c + 1, 4 * c + 1
        first = g.block(4 * c - 15, c - 4)
        second = g.block(4 * c + 5, c + 1)
        buffer = g.block(m, c)
        ring = [g.block(2 * m - j, c) for j in sizes]
        g.join(first, second)
        g.join(second, buffer[:-1])
        g.join(buffer, ring[0][:m])
        g.join(ring[-1], ring[0][m:])
        for left, right in zip(ring, ring[1:]):
            for i, x in enumerate(left):
                start = i * len(right) // len(left)
                g.put(x, [right[(start + j) % len(right)] for j in range(m)])
        floor = check_sparse(g, 4, d)
        assert floor >= F(2, 3) * len(first) * len(second)
        outside = mask_of(first + second + buffer)
        w = ring[0][c]
        assert not (g.i[w] & ~outside & ~union(g.h, g.i[w] & outside))
        print("Split entry", g.n, "vertices, U4", g.uniform, "source floor", floor)
    for q in (3, 4):
        d = 13
        # Heavy terminal target, including an exactly tight score row.
        g = Graph()
        root = g.block(1)
        terminal = g.block(q * d + 1, d)
        g.join(root, terminal[:d])
        check_sparse(g, q, d)
        assert g.score[0] >= 0 and g.uniform > 0
        # Two parents of one layer comparable by two steps, reciprocal for q=3.
        g = Graph()
        a, z, y, w = [g.block(d, 1) for _ in range(4)]
        sink = g.block(q * d + 1, d)
        g.link(a, z, 0, 6)
        g.link(a, sink, 2, 6)
        g.link(z, y, 0, 12)
        g.link(y, w, 0, 6)
        g.link(y, sink, 0, 6)
        g.link(w, a if q == 3 else g.block(q * d + 1, d), 0, 12)
        check_sparse(g, q, d)
        # Eulerian, variable internal degree, all links between layers complete.
        g = Graph()
        layers = [g.block(d - (1 if i % 2 else 2), 2 if i % 2 else 1)
                  for i in range(6)]
        for i, layer in enumerate(layers):
            g.join(layer, layers[(i + 1) % 6])
        check_sparse(g, q, d)
        assert all(r.bit_count() == d for r in g.i)
        if q == 4:
            assert min(g.score) < 0
    print("Both cutoff scores, capacities and grouped arc bounds passed")


def attachment():
    d, a = 17, 4
    g = Graph()
    layer = [g.block(d, a) if i % 2 == 0 else g.block(d - a)
             for i in range(6)]
    for j, left in enumerate(layer):
        g.join(left, layer[(j + 1) % 6])
    check_sparse(g, 4, d)
    baseline = g.uniform
    assert all(row.bit_count() == d for row in g.i)
    terminal = (1 << len(g.o)) - 1
    # These extra vertices do not have the regular internal block structure.
    roots = g.block(a + 1)
    for j, x in enumerate(roots):
        g.put(x, roots[:j] + layer[0][j:])
    g.scores(4, d)
    rhs = 0
    for j, x in enumerate(roots):
        delta = g.h[x].bit_count() - 2 * d
        assert delta == j - a
        new = g.o[x] & terminal
        t = new.bit_count()
        h = (g.h[x] & ~terminal).bit_count()
        assert t >= -delta
        rhs += (d - t) * delta + t * (1 + h)
        rhs += sum((g.i[w] & terminal).bit_count() - d for w in bits(new))
    assert F(d, 2) * (g.uniform - baseline) >= rhs >= sum(
        (g.o[x] & terminal).bit_count() for x in roots)
    print("Attachment gain", g.uniform - baseline, "lower bound", F(2 * rhs, d))


def third_configuration(r):
    c = 4 * r + 1
    m, z = 4 * c + 1, 3 * r + 1
    d = m + c
    g = Graph()
    roots = g.block(r + 1)
    a = g.block(4 * r + 1, r)
    b, aux, end = g.block(m, c), g.block(z), g.block(m, c)
    ring = [g.block(m, c) for _ in range(5)]
    for j, v in enumerate(roots):
        g.put(v, roots[:j] + b + a[j:])
    g.join(a, b + aux)
    g.join(aux, b + end[:r] + ring[0][:z])
    g.join(b, end)
    g.join(end, ring[0])
    for left, right in zip(ring, ring[1:]):
        g.join(left, right)
    g.join(ring[-1], ring[0][1:] + roots[-1:])
    g.scores(4, d)
    assert g.strong((1 << g.n) - 1) and g.i[0].bit_count() == r < d
    neg = [i for i, s in enumerate(g.score) if s < 0]
    assert neg == roots[:-1] and [g.score[v] for v in roots] == list(range(-2 * r, 1, 2))
    assert all(g.score[v] == 0 for v in a + b)
    minus = mask_of(neg)
    base = sum(g.score[v] + (g.twin[v] & minus).bit_count() for v in neg)
    def effective(block):
        return sum(max(0, g.score[x]) + (g.twin[x] & block &
                   (~minus if minus & (1 << x) else -1)).bit_count()
                   for x in bits(block))
    assert base == -r * (r + 1)
    assert all(effective(rows[v]) == 0 for rows in [g.o, g.i] for v in neg)
    w = end[0]
    assert g.i[w].bit_count() == d + z
    paid = effective(g.i[w])
    assert paid >= 2 * z * (4 * m - 2 * d) > -base
    print("Strong non-Eulerian example, deficit centers", base,
          "after one excess center", base + paid)


def matching(left, choices):
    """Unit matching saturating left. Return a map from left to right."""
    assigned = {}
    def augment(x, visited):
        for y in choices[x]:
            if y in visited:
                continue
            visited.add(y)
            if y not in assigned or augment(assigned[y], visited):
                assigned[y] = x
                return True
        return False
    for x in left:
        assert augment(x, set())
    return {x: y for y, x in assigned.items()}


def repaired_family(d, s):
    r = d - s
    assert r >= 3 and 3 * r < d and s >= 9
    g = Graph()
    x0 = g.block(d, r)
    x1, x2, x3 = [g.block(d, r - 1) for _ in range(3)]
    sep, y = g.block(s), g.block(4 * d, d - 2)
    g.link(x0, x1, 0, s)
    g.link(x1, x2, 0, s + 1)
    g.link(x2, x3, 0, s + 1)
    g.link(x3, x0, 0, 1)
    for j in range(d):
        for i, z in enumerate(sep):
            g.put(z, [x1[j] if i == j % s else x0[j]])
        omitted = {sep[(8 * j + l) % s] for l in range(8)}
        g.put(x3[j], [v for v in sep if v not in omitted])
        g.put(x3[j], [y[(4 * j + l) % (4 * d)] for l in range(8)])
        for k in range(4):
            g.put(y[4 * j + k], [sep[(8 * j + 2 * k + l) % s] for l in (0, 1)])
    g.check(3, d, True)
    xs, ys, sm = mask_of(x0 + x1 + x2 + x3), mask_of(y), mask_of(sep)
    assert not union(g.o, ys) & xs
    assert all(g.strong(side) for side in (xs, ys))
    assert sum((g.o[v] & sm).bit_count() for v in x3) == d * (s - 8)
    assert min((g.i[v] & ys).bit_count() for v in sep) >= 8
    assert min((g.o[v] & xs).bit_count() for v in sep) >= d - 2 > s
    assert all(4 * (h - 1) > h for h in range(2, s + 1))
    for j, v in enumerate(x0):
        candidates = g.i[v] & sm
        assert candidates.bit_count() == s - 1
        assert all(g.o[vv] & candidates for vv in y)  # F empty
        paths = [(x0[(j - i - 2 * r) % d], x0[(j - i - r) % d], x0[(j - i) % d])
                 for i in range(1, r + 1)]
        paths.append((x1[j], x2[j], x3[j]))
        assert len(paths) == (g.i[v] & xs).bit_count()
        # Match A labels to distinct Y rows, then rows to unused X3 starts.
        labels = list(bits(candidates))
        options = {z: [l for l in range(d)
                       if any(g.o[y[4 * l + k]] & (1 << z) for k in range(4))]
                   for z in labels}
        rows = matching(labels, options)
        starts = matching(rows.values(), {l: [u for u in [l, (l - 1) % d] if u != j]
                                          for l in rows.values()})
        for z, l in rows.items():
            middle = next(t for t in y[4 * l:4 * l + 4] if g.o[t] & (1 << z))
            paths.append((x3[starts[l]], middle, z))
        assert len(paths) == d
        assert len({u for path in paths for u in path} - {v}) == 3 * d
        for first, second, third in paths:
            assert all(g.o[i] & (1 << l) for i, l in
                       [(first, second), (second, third), (third, v)])
        # Exact dual equality, all final predecessors saturated.
        assert mask_of(path[-1] for path in paths) == g.i[v]
    if 4 * s == 3 * d:
        check_separator(g, sep, unique=True)
    print("Empty far set, s/d =", F(s, d), "integral value", d, "on all X0 roots")


def check_separator(g, sep, unique):
    """Via each surviving separator pivot, certify connectivity by unit flows."""
    n = g.n
    # in ports 0..n-1, out ports n..2n-1. Unit link capacities suffice.
    adj = [1 << (n + j) for j in range(n)] + g.o
    flags = [1 << j for j in range(2 * n)]
    need = len(sep) + int(unique)
    def paths(a, b):
        if g.o[a] & flags[b]:
            return  # direct arc between surviving endpoints
        source = n + a
        graph = adj.copy()
        parent = [-1] * (2 * n)
        # Augment along paths of the residual graph, excluding the endpoint gates.
        for _ in range(need):
            queue = [source]
            unseen = ((1 << (2 * n)) - 1) ^ flags[source] ^ flags[a] ^ flags[n + b]
            for u in queue:
                available = graph[u] & unseen
                if available & flags[b]:
                    parent[b] = u
                    break
                unseen ^= available
                while available:
                    bit = available & -available
                    j = bit.bit_length() - 1
                    parent[j] = u
                    queue.append(j)
                    available -= bit
            else:
                raise AssertionError((a, b, need))
            j = b
            while j != source:
                u = parent[j]
                graph[u] ^= flags[j]
                graph[j] |= flags[u]
                j = u
    for z in sep:
        for v in range(n):
            if v != z:
                paths(z, v)
                if v not in sep:
                    paths(v, z)


def embedding(switched):
    # Both the basic embedding and the single-back-arc modification.
    g = Graph()
    if switched:
        x = g.block(13, 4)
    else:
        x = g.block(12, 3)
        g.put(x[0], [x[4]])
        g.put(x[1], [x[5]])
    g.check(3)
    orig = list(g.o)
    inc = list(g.i)
    d = sum(row.bit_count() for row in orig)
    r, s = 3, d - 3
    sep = g.block(s)
    layers = [g.block(d, r) for _ in range(3 + int(switched))]
    first, last = layers[0], layers[-1]
    for left, right in zip(layers, layers[1:]):
        g.link(left, right, 0, s)
    g.join(last, sep)
    k, l = int(switched), 0
    for v in x:
        missing = inc[v].bit_count() - r
        reuse = switched and (v == 0 or bool(inc[0] & (1 << v)))
        missing -= int(reuse)
        g.join(sep[int(reuse):k] + sep[k + missing:], [v])
        k += missing
        skip = orig[v].bit_count()
        g.put(v, first[:l] + first[l + skip:])
        l += skip
    skip_cols = []
    cursor = 0
    for v in sep:
        count = g.o[v].bit_count()
        skip_cols.append({(cursor + j) % d for j in range(count)})
        cursor += count
    by_count = sorted(range(d), key=lambda col: sum(col in row for row in skip_cols))
    before = transpose(g.o)
    destinations = sorted(first, key=lambda u: before[u].bit_count())
    perm = dict(zip(by_count, destinations))
    for v, skipped in zip(sep, skip_cols):
        g.put(v, [perm[j] for j in range(d) if j not in skipped])
    if switched:
        y0 = next(bits(g.o[0] & mask_of(first)))
        g.o[0] ^= 1 << y0
        g.o[last[0]] ^= 1 << sep[0]
        g.put(0, [sep[0]])
        g.put(last[0], [y0])
    g.check(3, d, True)
    xm, ym = mask_of(x), mask_of(sum(layers, []))
    assert g.strong((1 << g.n) - 1) and g.strong(xm)
    assert not (union(g.o, ym) & xm)
    assert [g.o[v] & xm for v in x] == orig
    assert (union(g.i, xm) & ~xm) == mask_of(sep)
    assert sum((g.o[v] & mask_of(sep)).bit_count() for v in x) == int(switched)
    for u in range(1, xm):
        assert (union(g.i, u) & ~u).bit_count() > s
    if switched:
        assert g.strong(ym) and all(g.strong(xm ^ (1 << v)) for v in x)
    print("Induced side, strict proper boundaries, back-arcs", int(switched), "s/d", F(s, d))


def turan(t, b, degree, extend=True):
    m = 4 * t + b
    r = m + t
    core = 4 * t + 1
    length = max(0, degree - 3 * r - b) if extend else 0
    g = Graph()
    blocks = []
    for _ in range(5):
        first = g.block(core, t)
        tail = g.block(b - 1)
        g.join(first, tail)
        for j, v in enumerate(tail):
            g.put(v, tail[j + 1:])
        blocks.append(first + tail)
    for j, layer in enumerate(blocks):
        g.join(layer, blocks[(j + 1) % 5])
    if length:
        g.join(range(degree), g.block(length))
    g.check(4)
    assert min(v.bit_count() for v in g.i) == r
    assert max(v.bit_count() for v in g.o + g.i) <= degree
    if length or degree == 2 * m - 1:
        assert max(v.bit_count() for v in g.i) == degree
    actual = sum(row.bit_count() for row in g.o)
    proposed = choose2(g.n) - r * g.n + choose2(max(0, degree - 3 * r))
    assert actual > proposed
    if not length:
        assert g.strong((1 << g.n) - 1)
        assert actual - proposed == 5 * t * (b - 1) - choose2(max(0, degree - 3 * r))
    else:
        assert actual - proposed == (b - 1) * (4 * r - degree - F(b, 2))
    assert degree * g.n - actual > degree * (degree - r)
    print("Degree bound", (g.n, r, degree), "actual", actual,
          "proposed", proposed, "excess", actual - proposed)


def ordered_slots():
    # Exact paired-slot conflict on one nontrivial ordered instance.
    r, n = 5, 29
    g = Graph()
    block = g.block(n, r)
    for i in (0, 3, 9, 10):
        g.put(i, [i + r + 1])
    g.check(4)
    p = n - 1 - 4 * r
    for v in block:
        for j in range(1, p + 1):
            incoming = g.i[v] & (1 << ((v - r - j) % n))
            outgoing = g.o[v] & (1 << ((v + r + p + 1 - j) % n))
            assert not (incoming and outgoing)
        assert g.o[v].bit_count() + g.i[v].bit_count() <= n - 1 - 2 * r
    print("Ordered-core slot injection passed")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    algebra()
    sparse_suite()
    attachment()
    third_configuration(1)
    third_configuration(3)
    for d, s in [(25, 18), (16, 12), (23, 20)]:
        repaired_family(d, s)
    embedding(False)
    embedding(True)
    turan(1, 2, 11)
    turan(1, 2, 22)
    turan(1, 6, 40, extend=False)
    turan(4, 2, 80)
    turan(4, 2, 86)
    ordered_slots()
    print("All exact certificates and construction checks passed.")


if __name__ == "__main__":
    main()

