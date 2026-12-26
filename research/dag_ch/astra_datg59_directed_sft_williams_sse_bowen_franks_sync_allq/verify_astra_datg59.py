#!/usr/bin/env python3
"""Finite checks for DATG 59. Only the Python standard library is required."""

from collections import deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, prod


def matrix(rows):
    return tuple(tuple(row) for row in rows)


def eye(n):
    return matrix([int(i == j) for j in range(n)] for i in range(n))


def tr(a):
    return matrix(zip(*a))


def add(*terms):
    return matrix(map(sum, zip(*rows)) for rows in zip(*terms))


def scale(a, s):
    return matrix([s * x for x in row] for row in a)


def mul(a, b):
    out = []
    assert len(a[0]) == len(b)
    for row in a:
        v = [0] * len(b[0])
        for x, z in zip(row, b):
            if x:
                for j, y in enumerate(z):
                    v[j] += x * y
        out.append(v)
    return matrix(out)


def power(a, k):
    z = eye(len(a))
    while k:
        if k % 2:
            z = mul(z, a)
        k //= 2
        if k:
            a = mul(a, a)
    return z


def mv(a, w):
    assert len(w) == len(a[0])
    return tuple(sum(x * y for x, y in zip(row, w) if x) for row in a)


def block(a, b, c, d):
    return matrix(x + y for x, y in zip(a + c, b + d))


def det(a):
    """Bareiss elimination with row interchanges."""
    z = list(map(list, a))
    n, sign, old = len(z), 1, 1
    for k in range(n - 1):
        row = next((i for i in range(k, n) if z[i][k]), None)
        if row is None:
            return 0
        if row != k:
            z[k], z[row] = z[row], z[k]
            sign *= -1
        p = z[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                x = p * z[i][j] - z[i][k] * z[k][j]
                z[i][j], rem = divmod(x, old)
                assert not rem
        old = p
    return sign * z[-1][-1]


def smith(a):
    """Smith factors of a square matrix, omitting units and retaining zeros."""
    n = len(a)
    z = list(map(list, a))
    diag = []
    for k in range(n):
        pos = next(((i, j) for i in range(k, n) for j in range(k, n)
                    if z[i][j]), None)
        if pos is None:
            diag.extend([0] * (n - k))
            break
        i, j = pos
        z[k], z[i] = z[i], z[k]
        for row in z:
            row[k], row[j] = row[j], row[k]
        while True:
            p = z[k][k]
            i = next((i for i in range(k + 1, n) if z[i][k]), None)
            if i is not None:
                t = z[i][k] // p
                z[i] = [x - t * y for x, y in zip(z[i], z[k])]
                if z[i][k]:
                    z[i], z[k] = z[k], z[i]
                continue
            j = next((j for j in range(k + 1, n) if z[k][j]), None)
            if j is not None:
                t = z[k][j] // p
                for row in z:
                    row[j] -= t * row[k]
                if z[k][j]:
                    for row in z:
                        row[k], row[j] = row[j], row[k]
                continue
            bad = next((i for i in range(k + 1, n)
                        if any(x % p for x in z[i][k + 1:])), None)
            if bad is None:
                diag.append(abs(p))
                break
            z[k] = [x + y for x, y in zip(z[k], z[bad])]
    assert all(not y or (x and y % x == 0) for x, y in zip(diag, diag[1:]))
    assert prod(diag) == abs(det(a))
    return tuple(x for x in diag if x != 1)


def adj(rows):
    sets = [set(row) for row in rows]
    n = len(sets)
    assert all(0 <= x < n for row in sets for x in row)
    return matrix([int(j in row) for j in range(n)] for row in sets)


def exits(a):
    return [frozenset(j for j, x in enumerate(row) if x) for row in a]


def circle(n, d):
    return adj([(i + j) % n for j in range(1, d + 1)] for i in range(n))


def free(a, q, strong=True):
    """Shortest return by vertex, with optional strong-connectivity test."""
    rows = exits(a)
    for root in range(len(a)):
        layer, seen = {root}, {root}
        depth = 0
        while layer:
            depth += 1
            nxt = set().union(*(rows[i] for i in layer))
            assert depth > q or root not in nxt
            layer = nxt - seen
            seen.update(layer)
        assert not strong or len(seen) == len(a)


def prime(a):
    """Every pair generates the entire graph under exterior distinguishers."""
    n = len(a)
    bits = [[sum(1 << k for k in range(n) if a[i][k] != a[j][k]
                 or a[k][i] != a[k][j]) for j in range(n)] for i in range(n)]
    for i, j in combinations(range(n), 2):
        mask, todo = (1 << i) | (1 << j), 1 << j
        while todo:
            t = todo & -todo
            todo ^= t
            new = bits[i][t.bit_length() - 1] & ~mask
            mask |= new
            todo |= new
        assert mask == (1 << n) - 1


def game(a, q):
    return add(eye(len(a)), scale(a, q))


def uniform(n, subset=None):
    support = set(range(n) if subset is None else subset)
    return tuple(F(int(i in support), len(support)) for i in range(n))


def saddle(a, q, w, p, t):
    assert min(*w, *p) >= 0 and sum(w) == sum(p) == 1
    m = game(a, q)
    assert min(mv(m, w)) == max(mv(tr(m), p)) == t


def se(a, b, r, s, lag):
    assert mul(a, r) == mul(r, b) and mul(b, s) == mul(s, a)
    assert mul(r, s) == power(a, lag) and mul(s, r) == power(b, lag)


def split(a, states):
    """Out-split the selected vertices into individual exits."""
    parts = []
    for i, row in enumerate(exits(a)):
        for part in ([(j,) for j in sorted(row)] if i in states else [row]):
            parts.append((i, part))
    r = tr(adj_rect([(i,) for i, _ in parts], len(a)))
    s = adj_rect([part for _, part in parts], len(a))
    b = mul(s, r)
    se(a, b, r, s, 1)
    return b, r, s, [i for i, _ in parts]


def adj_rect(rows, width):
    return matrix([int(j in row) for j in range(width)] for row in rows)


def periods(a, k):
    b, values = eye(len(a)), [0]
    for i in range(1, k + 1):
        b = mul(b, a)
        t = sum(row[j] for j, row in enumerate(b))
        values.append(t - sum(values[j] for j in range(1, i) if i % j == 0))
        assert values[i] >= 0 and values[i] % i == 0
    return values


def coin(a, r=1):
    return smith(add(eye(len(a)), scale(power(tr(a), r), -1)))


def companion(d, r):
    poly = [0] * (d * r + 1)
    for term in product(range(1, d + 1), repeat=r):
        poly[sum(term)] += 1
    poly[0] -= 1
    return matrix([int(i == j + 1) if j < d * r - 1 else -poly[i]
                   for j in range(d * r)] for i in range(d * r))


def check_intervals(q):
    for d in (1, 2, 3, 4):
        n = q * d + 1
        a, one = circle(n, d), (1,) * n
        free(a, q)
        saddle(a, q, uniform(n), uniform(n), 1)
        assert abs(det(a)) == d and len(set(exits(a))) == n
        for r in (1, 2):
            t = power(tr(a), r)
            assert mv(t, one) == (d ** r,) * n
            assert smith(t) == ((d ** r,) if d > 1 else ())
            c = companion(d, r)
            factors = coin(a, r)
            assert factors == smith(add(power(c, n), scale(eye(len(c)), -1)))
            if d == 1:
                assert factors == (0,) * gcd(n, r)
            elif r == 1:
                assert 0 not in factors
                assert mv(add(eye(n), scale(tr(a), -1)), one) == (1 - d,) * n
        if d == 1:
            continue
        k = (n + d - 3) // (d - 1)
        assert min(map(min, power(a, k))) > 0
        assert min(map(min, power(a, k - 1))) == 0
        stop = 2 * k + 5
        counts = periods(a, stop)
        for j in range(1, stop + 1):
            assert (sum(counts[i] for i in range(1, j + 1) if j % i == 0) > 0) == (j > q)
        assert counts[stop] * 2 >= n * d ** (stop - k)
        # Out- and in-split tests, including the exact lower witnesses in (2).
        b, r, s, parent = split(a, {0})
        free(b, q)
        assert coin(a) == coin(b)
        assert periods(a, q + 4) == periods(b, q + 4)
        assert det(game(a, q)) % q == 1
        x = uniform(n)
        required = [max(0, 1 - q * w) for w in mv(s, x)]
        assert mv(r, required)[0] > x[0]
        assert sum(required) <= 1 + d - 1
        assert min(mv(game(b, q), required)) >= 1
        c, ri, si, parents = split(tr(a), {0})
        c = tr(c)
        se(a, c, tr(si), tr(ri), 1)
        sizes = tuple(parents.count(i) for i in range(n))
        divided = tuple(x[i] / sizes[i] for i in parents)
        assert min(mv(game(c, q), divided)) >= F(1, d)
        caps = [1 - q * v for v in mv(si, x)]
        assert min(caps) >= 0 and all(u >= v for u, v in zip(mv(ri, caps), x))
        assert max(mv(tr(game(c, q)), divided)) <= 1
        assert len(parent) == n + d - 1



def magic(a, labels):
    fibres = [frozenset(i for i, j in enumerate(labels) if j == b)
              for b in sorted(set(labels))]

    def distances(graph):
        rows = exits(graph)
        dist = dict.fromkeys(fibres, 0)
        queue = deque(dist)
        while queue:
            subset = queue.popleft()
            heads = frozenset().union(*(rows[x] for x in subset))
            for fibre in fibres:
                hit = heads & fibre
                if hit and hit not in dist:
                    dist[hit] = 1 + dist[subset]
                    queue.append(hit)
        return dist

    return min((len(s & t), i + j + 1) for s, i in distances(a).items()
               for t, j in distances(tr(a)).items() if s & t)


def check_codes(q):
    n = 2 * q + 1
    a = circle(n, 2)
    assert magic(a, range(n)) == (1, 1)
    # The last-vertex code of a path presentation has arbitrary magic delay.
    history, end = a, list(range(n))
    r, s = eye(n), eye(n)
    for depth in (1, 2):
        history, left, right, _ = split(history, set(range(len(history))))
        r, s = mul(r, left), mul(right, s)
        end = [end[row.index(1)] for row in right]
        se(a, history, r, s, depth)
        assert magic(history, end) == (1, depth + 1)
        x = uniform(len(history))
        saddle(history, q, x, x, F(1, 2 ** depth))
    for collapse in (False, True):
        labels = [i // 2 for i in range(2 * n)]
        rows = []
        for i, sheet in product(range(n), range(2)):
            first = 2 * ((i + 1) % n) + (sheet ^ (i == 0))
            second = 2 * ((i + 2) % n) + (0 if collapse and i == 0 else sheet)
            rows.append((first, second))
        b = adj(rows)
        free(b, q)
        assert all({labels[j] for j in row} == exits(a)[labels[i]]
                   for i, row in enumerate(rows))
        assert magic(b, labels) == ((1, 2) if collapse else (2, 1))
        # The first-edge permutation yields two periodic lifts of one point.
        assert sorted(row[0] for row in rows) == list(range(2 * n))
        if not collapse:
            x = uniform(2 * n)
            saddle(b, q, x, x, F(1, 2))
            r = tr(adj_rect([(i,) for i in labels], n))
            assert mul(a, r) == mul(r, b)
    cycle = circle(2 * (q + 1), 1)
    assert magic(cycle, [i % (q + 1) for i in range(len(cycle))]) == (2, 1)
    # Source L_1 and target L_2 in the finite embedding test.
    k = n - 1
    m = next(j for j in range(1, 4 * n) if 2 * (q + 1) * 2 ** k < n * 2 ** j)
    limit = max(m, 2 * k + 4)
    source = periods(circle(q + 1, 1), limit)
    assert all(x <= y for x, y in zip(source, periods(a, limit)))


def check_substitution(q):
    g = q + 1
    base = circle(g, 1)
    for sizes, independent in (([2] * g, True), ([g] + [1, 2] + [1] * (g - 3), False)):
        owners = [i for i, m in enumerate(sizes) for _ in range(m)]
        n = len(owners)
        u = adj_rect([(i,) for i in owners], g)
        w = mul(tr(u), u)
        assert w == matrix([s * int(i == j) for j in range(g)]
                           for i, s in enumerate(sizes))
        internal = adj([[(i + 1) % g] if not independent and i < g else []
                        for i in range(n)])
        a = matrix([internal[x][y] + base[i][j] for y, j in enumerate(owners)]
                   for x, i in enumerate(owners))
        free(a, q)
        d, k = tr(internal), tr(base)
        ku = mul(k, tr(u))
        cross = mul(u, ku)
        assert tr(a) == add(d, cross)
        t2 = add(mul(d, d), mul(d, cross), mul(cross, d), mul(mul(u, mul(k, w)), ku))
        assert t2 == power(tr(a), 2)
        assert smith(block(add(eye(n), scale(d, -1)), u, ku, eye(g))) == coin(a)
        assert smith(add(eye(n), scale(t2, -1))) == coin(a, 2)
        # Reference-section columns and zero-sum differences.
        refs = [owners.index(i) for i in range(g)]
        section = tr(adj_rect([(i,) for i in refs], n))
        degrees = [sum(internal[i]) for i in refs]
        quotient = add(mul(w, k), matrix([b * int(i == j) for j in range(g)]
                                         for i, b in enumerate(degrees)))
        assert mul(tr(u), tr(a)) == mul(quotient, tr(u))
        assert mul(tr(u), mul(t2, section)) == power(quotient, 2)
        if independent:
            se(tr(a), mul(k, w), u, ku, 1)
            assert abs(det(quotient)) == 2 ** g
            assert periods(a, g)[g] == g * 2 ** g
            assert coin(a) == (2 ** g - 1,)


def check_operad(q):
    maps, word = interval_coloring(q, 2)
    b, m = len(maps[0]), q + 1
    n = b * m
    for numbered in (True, False):
        lifts = [tuple(i * m + (s + 1) % m for i, s in product(range(b), range(m)))]
        for f, r in product(maps, range(m)):
            lifts.append(tuple(f[i] * m + (r if numbered else (s + r) % m)
                               for i, s in product(range(b), range(m))))
        for i in range(n):
            v, s = divmod(i, m)
            expected = {f[v] * m + r for f, r in product(maps, range(m))}
            expected.add(v * m + (s + 1) % m)
            assert sorted(expected) == sorted(f[i] for f in lifts)
        tests = [(), (0,), (1,), (1, 0, 2), tuple(1 + m * c for c in word)]
        tests.append((0,) + tests[-1] + (0,))
        for sequence in tests:
            cells = [set(range(m)) for _ in range(b)]
            image, projection = set(range(n)), set(range(b))
            for letter in sequence:
                image = {lifts[letter][i] for i in image}
                if not letter:
                    cells = [{(s + 1) % m for s in group} for group in cells]
                else:
                    c, r = divmod(letter - 1, m)
                    new = [set() for _ in range(b)]
                    for i, group in enumerate(cells):
                        new[maps[c][i]].update(r if numbered else (s + r) % m for s in group)
                    cells = new
                    projection = {maps[c][i] for i in projection}
                assert image == {i * m + s for i, group in enumerate(cells) for s in group}
                assert projection == {i // m for i in image}
            if numbered:
                assert (len(image) == 1) == (len(projection) == 1)
        assert len(image) == (1 if numbered else m)
    assert (b - 1) ** 2 + (m - 1) ** 2 <= (n - 1) ** 2


def check_rotations(q):
    base, u = interval_coloring(q, 2)
    child, v = interval_coloring(q, 3)
    b, m = len(base[0]), len(child[0])
    for rotate in (False, True):
        maps = [tuple(i * m + f[x] for i, x in product(range(b), range(m))) for f in child]
        for f, r in product(base, range(m)):
            maps.append(tuple(f[i] * m + ((x + r) % m if rotate else r)
                              for i, x in product(range(b), range(m))))
        assert all(len({f[i] for f in maps}) == len(maps) for i in range(b * m))
        image = set(range(b * m))
        word = tuple(3 + m * a for a in u)
        for a in word:
            image = {maps[a][i] for i in image}
        assert len(image) == (m if rotate else 1)
        if rotate:
            for a in v:
                image = {maps[a][i] for i in image}
            assert len(image) == 1 and 2 * (len(v) - 1) < m - 1 <= 2 * len(v)
            word += v
        # A second check using all subset images for the smaller products.
        if q <= 3:
            assert _reset_bfs(maps) == len(word)


def chain(g, h):
    rows = []
    for r, i in product(range(h + 1), range(g)):
        heads = [(i + 1) % g]
        if r:
            heads.append((i + 2) % g)
        if r < h:
            heads.append((r + 1) * g + i)
        elif h >= 3:
            heads.append((i + 4) % g)
        rows.append(heads)
    return adj(rows)


def reflection(c, g):
    """Recover the time reversal on the expanded channels by their endpoints."""
    rows = exits(c)
    channels = {}
    for i in range(g):
        for v in rows[i]:
            path = []
            while v >= g:
                path.append(v)
                assert len(rows[v]) == 1 and len(path) < len(c)
                v, = rows[v]
            key = i, v, len(path)
            assert key not in channels
            channels[key] = path
    perm = [(-i) % g for i in range(g)] + [None] * (len(c) - g)
    for (i, j, h), path in channels.items():
        other = channels[-j % g, -i % g, h]
        for x, y in zip(path, reversed(other)):
            perm[x] = y
    assert sorted(perm) == list(range(len(c)))
    p = adj([(i,) for i in perm])
    assert mul(c, p) == mul(p, tr(c))
    return p


def check_chain(q, h):
    g = q + 1
    a = chain(g, h)
    n = len(a)
    free(a, q)
    prime(a)
    assert min(map(sum, a)) > 1 and min(map(sum, tr(a))) == 1
    assert mul(a, tr(a)) != mul(tr(a), a)
    x = uniform(n, range(g))
    saddle(a, q, x, x, 1)
    c, owner = a, list(range(n))
    r, s = eye(n), eye(n)
    for level in range(h, 0, -1):
        chosen = {i for i, old in enumerate(owner) if old // g == level}
        c, left, right, parents = split(c, chosen)
        r, s = mul(r, left), mul(right, s)
        owner = [owner[i] for i in parents]
    se(a, c, r, s, h)
    p = reflection(c, g)
    forward = mul(mul(r, p), tr(r))
    reverse = mul(mul(tr(s), tr(p)), s)
    se(a, tr(a), forward, reverse, 2 * h)
    assert coin(a) == coin(tr(a)) == coin(c)
    assert periods(a, g + 3) == periods(c, g + 3) == periods(tr(a), g + 3)
    assert all(a[i][g + i] and a[g + i][(i + 2) % g] for i in range(g))
    if h == 1:
        saddle(tr(a), q, x, uniform(n, range(g, n)), F(q, g))
        z0 = mv(tr(forward), x)
        z1 = mv(tr(mul(a, forward)), x)
        assert z0 == x and sum(z1) == 3
        assert max(mv(game(a, q), z0)) == F(2 * q, g) > 1
        assert mv(game(a, q), z1) == (F(3 * q + 1, g),) * g + (F(2),) * g
        assert max(mv(game(a, q), z1)) < sum(z1)
        # The only bypass in A over the rim edge out of i is x_i.
        rows = exits(a)
        for i in range(g):
            middle = [j for j in rows[i] if (i + 1) % g in rows[j]]
            assert middle == [g + i] and g + i not in rows[(i - 1) % g]
    else:
        assert det(a) != 0
        # Both polynomials in (29) have degree at most n. Interpolate by
        # equality at n+1 distinct integer arguments, also checking BF at 1.
        final = {1 % g, 2 % g, 4 % g}
        for z in range(n + 1):
            coeff = [0] * g
            coeff[1] = z
            for j in (1, 2):
                coeff[j] += sum(z ** k for k in range(2, h + 1))
            for j in final:
                coeff[j] += z ** (h + 1)
            returns = matrix([coeff[(j - i) % g] for j in range(g)] for i in range(g))
            reduced = add(eye(g), scale(returns, -1))
            assert det(add(eye(n), scale(a, -z))) == det(reduced)
            if z == 1:
                assert smith(tr(reduced)) == coin(a)
        mass = [F(0)]
        for j in range(1, h + 1):
            mass.append((1 - mass[-1]) / q)
            assert mass[-1] == (1 - F(-1, q) ** j) / g
        value = 1 / (g * sum(mass))
        y = tuple(a_j * value for a_j in mass for _ in range(g))
        saddle(tr(a), q, tuple(reversed(y)), y, value)
        assert value < F(q, g)



def _reset_binary(n):
    """Minimize defect. A forced shrink asks for opposite bits at its endpoints."""
    for defect in range((n - 1) * ((n - 1) // 2) + 1):
        length = n - 1 + defect
        for expand in range(defect // 2 + 1):
            neutral = defect - 2 * expand
            for other in combinations(range(length), expand + neutral):
                for increases in combinations(other, expand):
                    for speeds in product((1, 2), repeat=neutral):
                        moves = [(2, 1)] * length
                        speed = iter(speeds)
                        for i in other:
                            if i in increases:
                                moves[i] = (1, 2)
                            else:
                                step = next(speed)
                                moves[i] = (step, step)
                        edges = [[] for _ in range(n)]
                        x, y = 0, n - 1
                        valid = True
                        for a, b in moves:
                            if x >= y:
                                valid = False
                                break
                            if a > b:
                                edges[x % n].append(y % n)
                                edges[y % n].append(x % n)
                            x, y = x + a, y + b
                        if not valid:
                            continue
                        assert x == y
                        bit = [-1] * n
                        possible = True
                        for start in range(n):
                            if bit[start] >= 0:
                                continue
                            bit[start] = 0
                            stack = [start]
                            while stack and possible:
                                v = stack.pop()
                                for u in edges[v]:
                                    if bit[u] < 0:
                                        bit[u] = 1 - bit[v]
                                        stack.append(u)
                                    elif bit[u] == bit[v]:
                                        possible = False
                                        break
                            if not possible:
                                break
                        if possible:
                            maps = tuple(tuple((i + 1 + (b == c)) % n
                                               for i, b in enumerate(bit)) for c in range(2))
                            word = []
                            x, y = 0, n - 1
                            for a, b in moves:
                                word.append(bit[x % n] if a == 2 else 1 - bit[y % n])
                                x, y = x + a, y + b
                            return maps, tuple(word)
    raise AssertionError("exceptional-state upper bound failed")


def _time_coloring(q, d, length, slack):
    """Greedy coloring in reverse order of low-degree deletions."""
    edges = [set() for _ in range(length)]
    for i in range(length):
        lo = i * d + 1 if i < q else (i - q) * d
        hi = lo + d - 1 - (slack if i == length - 1 else 0)
        for j in range(lo, min(length, hi)):
            assert j != i
            edges[i].add(j)
            edges[j].add(i)
    degree = list(map(len, edges))
    order = [i for i in range(length) if degree[i] < d]
    for i in order:
        for j in edges[i]:
            degree[j] -= 1
            if degree[j] == d - 1:
                order.append(j)
    assert len(order) == length
    colors = [-1] * length
    for i in reversed(order):
        forbidden = {colors[j] for j in edges[i]}
        colors[i] = next(c for c in range(d) if c not in forbidden)
    return tuple(colors)


def interval_coloring(q, d):
    """Return the letter maps and an optimal word of the tight interval."""
    assert q >= 2 and d >= 2
    n = q * d + 1
    if d == 2:
        return _reset_binary(n)
    h = (q + d - 2) // (d - 1)
    length, slack = q + h, h * (d - 1) - q
    word = _time_coloring(q, d, length, slack)
    maps = [[] for _ in range(d)]
    for v in range(n):
        low, high = [1] * d, [d] * d
        for i, letter in enumerate(word):
            x = v if v >= i * d else v + n
            if i * d <= x <= n - 1 + i:
                target = (i + 1) * d - (slack if i + 1 == length else 0)
                low[letter] = max(low[letter], target - x)
                high[letter] = min(high[letter], n + i - x)
        assert all(a <= b for a, b in zip(low, high))
        assert len({a for a in low if a > 1}) == sum(a > 1 for a in low)
        order = sorted(range(d), key=high.__getitem__)
        for c in sorted(range(d), key=low.__getitem__, reverse=True):
            if order.index(c) + 1 < low[c]:
                order.remove(c)
                order.insert(low[c] - 1, c)
        for step, c in enumerate(order, 1):
            assert low[c] <= step <= high[c]
            maps[c].append((v + step) % n)
    return tuple(map(tuple, maps)), word


def _reset_bfs(maps):
    """Shortest path from the full subset to any singleton."""
    start = frozenset(range(len(maps[0])))
    queue, seen = deque([(start, 0)]), {start}
    while queue:
        subset, length = queue.popleft()
        for transform in maps:
            nxt = frozenset(map(transform.__getitem__, subset))
            if len(nxt) == 1:
                return length + 1
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, length + 1))
    return None


def _even_doubling_cycles(n):
    seen = set()
    for i in range(1, n):
        x, length = i, 0
        while x not in seen:
            seen.add(x)
            length += 1
            x = (2 * x) % n
        if length % 2:
            return False
    return True


def check_reset():
    count, exhaustive, defects = 0, 0, set()
    for q in (*range(2, 25), 31, 45, 46, 63):
        for d in range(2, 10 if q <= 24 else 4):
            n = q * d + 1
            maps, word = interval_coloring(q, d)
            for v in range(n):
                assert sorted((f[v] - v) % n for f in maps) == list(range(1, d + 1))
            image = set(range(n))
            for c in word:
                image = {maps[c][v] for v in image}
            assert len(image) == 1
            bound = (n + d - 3) // (d - 1)
            assert len(word) >= max(q + 1, bound)
            if d >= 3:
                assert len(word) == bound
            else:
                assert (len(word) == bound) == _even_doubling_cycles(n)
                defects.add(len(word) - bound)
                if n == 91:
                    assert len(word) == 92
            if n <= 15:
                assert _reset_bfs(maps) == len(word)
            if d == 2 and n <= 11:
                # Simultaneous renaming fixes the first row without loss.
                best = (n - 1) ** 2 + 1
                for rows in product(tuple(permutations(range(1, d + 1))), repeat=n - 1):
                    steps = ((1, 2),) + rows
                    coloring = tuple(tuple((v + row[c]) % n for v, row in enumerate(steps))
                                     for c in range(d))
                    length = _reset_bfs(coloring)
                    exhaustive += 1
                    if length is not None:
                        best = min(best, length)
                assert best == len(word)
            count += 1
    assert count == 192 and exhaustive == 1360 and defects == {0, 1, 2}
    print("interval reset:", count, "optimal colorings, binary defects", sorted(defects),
          "and", exhaustive, "binary colorings checked by exhaustive BFS")


def check_split_equalities(q):
    g = q + 1
    rows = []
    for t, i in product(range(3), range(g)):
        j = (i + 1) % g
        rows.append(([j, g + j, 2 * g + j], [i, j, 2 * g + j], [i, j])[t])
    a = adj(rows)
    c, r, s, parents = split(tr(a), set(range(2 * g, 3 * g)))
    assert len(c) == 4 * g
    old = uniform(len(a), range(g))
    caps = tuple(1 - q * u for u in mv(s, old))
    assert min(caps) >= 0 and all(u >= v for u, v in zip(mv(r, caps), old))
    for b in (a, tr(c)):
        free(b, q)
        x = uniform(len(b), range(g))
        saddle(b, q, x, x, 1)
    assert parents[:g] == list(range(g))
    for copies in (1, 2):
        roots = list(range(2 * g))
        rows = [[i // g * g + (i + 1) % g] for i in roots]
        rows.extend([roots] if copies == 1 else [roots[:g], roots[g:]])
        b = adj(rows)
        free(b, q, strong=False)
        x = uniform(len(b), roots)
        saddle(b, q, x, x, F(1, 2))
        if copies == 1:
            first = b
    incidence = tr(adj_rect([(min(i, 2 * g),) for i in range(len(b))], len(first)))
    factors = adj_rect(rows, len(first))
    se(first, b, incidence, factors, 1)


def check_recovery(q, d):
    n = q * d + 1
    base = circle(n, d)
    k = n // (d + 1)
    window = (n - k) // d
    assert window >= 2
    for count in (d, d + 1):
        rows = list(map(set, exits(base)))
        rows[0].add(n)
        rows.append(set(range(2 * d - count + 1, 2 * d + 1)))
        b = adj(rows)
        free(b, q)
        assert 2 * d in rows[n]
        u = uniform(n + 1, range(n))
        loads = mv(tr(game(b, q)), u)
        assert loads[:n] == (1,) * n and loads[n] < 1
        assert (min(mv(game(b, q), u)) == 1) == (count == d + 1)
        if count == d + 1:
            saddle(b, q, u, u, 1)
        else:
            # All centre equations would bind, with unique solution u.
            assert det(game(base, q)) % q == 1
    tails = [i * n // (d + 1) for i in range(d + 1)]
    rows = list(map(set, exits(base))) + [set()]
    for i in tails:
        rows[i].add(n)
        last = n
        for _ in range(window - 1):
            rows[last].add(len(rows))
            last = len(rows)
            rows.append(set())
        rows[last].add((i + (window + 1) * d) % n)
    b = adj(rows)
    free(b, q)
    assert sum(tr(b)[n]) == d + 1
    assert F(q * (d + 1), n) > 1
    short, long = {n}, set()
    for i in range(1, window + 1):
        short = set().union(*(rows[j] for j in short))
        if i < window:
            assert not short.intersection(range(n))
        else:
            long = short
    assert long == {(i + (window + 1) * d) % n for i in tails}


def check_flow(q):
    g, n = q + 1, 2 * q + 2
    rows = list(map(set, exits(circle(n, 2))))
    rows[0] = {1, 3}
    a = adj(rows)
    free(a, q)
    prime(a)
    assert mul(a, tr(a)) != mul(tr(a), a)
    for i in range(n):
        reachable = {i}
        for _ in range(q):
            reachable.update(set().union(*(rows[j] for j in reachable)))
        assert all((i + j) % n in reachable for j in range(q + 2))
    m = tr(game(a, q))
    assert max(mv(m, uniform(n))) > 1
    # Every candidate centre rim must fail the bounded recovery condition.
    def rims(path):
        if len(path) == g:
            if path[0] in rows[path[-1]]:
                yield path
            return
        for nxt in rows[path[-1]]:
            if nxt > path[0] and nxt not in path:
                yield from rims(path + [nxt])

    count = 0
    for start in range(n):
        for rim in rims([start]):
            count += 1
            assert start in (0, 1)
            assert start + 1 not in rim
            states = {start + 1}
            for length in range(1, (g + 1) // 2 + 1):
                assert rim[length] not in states
                states = set().union(*(rows[i] for i in states))
    assert count > 0
    e = F(1, 2 ** (n - 2))
    alpha = (4 - e) / (4 + e)
    p = [F(0)] * n
    for i in range(2, n + 2):
        p[i % n] = 1 + F(-1, 2) ** (i - 2) * ((3 - alpha) / 4 - 1)
    assert p[0] == alpha and sum(p) == n - alpha / 3
    assert mv(tr(a), p) == tuple(2 * x for x in p)
    assert max(mv(m, p)) > sum(p)
    flow = [[0] * n for _ in range(n)]

    def cycle(states, multiplier):
        for i, j in zip(states, states[1:] + states[:1]):
            assert a[i][j]
            flow[i][j] += multiplier

    odds = list(range(1, n, 2))
    cycle(odds, 3 * q)
    cycle([1, 2, 4] + odds[2:], q)
    for j in range(2, g):
        cycle(odds[:j] + [2 * j] + odds[j:], q - 1)
    visits = list(map(sum, flow))
    total = g ** 3 + q * q - q + 1
    assert visits[1::2] == [g ** 2 - q * (j == 1) for j in range(g)]
    assert visits[::2] == [0, q, 2 * q - 1] + [q - 1] * (q - 2)
    assert sum(visits) == total and max(mv(m, visits)) == total - 1
    flow = [list(row) for row in scale(flow, 6 * q + 3)]
    cycle(list(range(n)), 1)
    cycle([0, 3] + list(range(4, n, 2)), 1)
    visits = list(map(sum, flow))
    assert visits == list(map(sum, tr(flow)))
    assert all(bool(x) == bool(y) for u, v in zip(flow, a) for x, y in zip(u, v))
    total = sum(visits)
    assert max(mv(m, visits)) < total
    kernel = matrix([F(x, visits[i]) for x in row] for i, row in enumerate(flow))
    assert mv(tr(kernel), visits) == tuple(visits)
    layer, reverse = {1}, []
    for _ in range(n - 1):
        reverse.append(tuple(min(row & layer or row) for row in rows))
        layer = {i for i, row in enumerate(rows) if row & layer}
    assert len(layer) == n
    image, probability = layer, F(1)
    for f in reversed(reverse):
        image = {f[i] for i in image}
        probability *= prod(kernel[i][j] for i, j in enumerate(f))
    assert image == {1} and probability > 0
    blocks = -((-q * total) // probability)
    assert q / (1 + blocks * probability) < F(1, total)


def persistent_pairs(maps, column):
    """Peel the pair graph backwards from distinguishable pairs."""
    n = len(column)
    pairs = list(combinations(range(n), 2))
    active = {(x, y) for x, y in pairs if column[x] != column[y]}
    for _ in range(len(pairs)):
        active = {(x, y) for x, y in pairs
                  if any(tuple(sorted((f[x], f[y]))) in active for f in maps)}
        if not active:
            return False
    return True


def check_random_images(q):
    """Compute the extrema in (24) by counting subset images exactly."""
    for extra in (0, 1):
        maps, word = interval_coloring(q + extra, 2)
        n = len(maps[0])
        rows = exits(tr(circle(n, 2)))
        c = F(1 + 2 * q, n)
        if not extra:
            assert any(persistent_pairs(maps, col) for col in tr(game(circle(n, 2), q)))
        counts = {frozenset(range(n)): 1}
        lower, upper = [0] * n, [q] * n
        for t in range(12 * n + 1):
            den = 2 ** t
            new_lower, new_upper = [0] * n, [0] * n
            for subset, count in counts.items():
                for j, pred in enumerate(rows):
                    new_upper[j] += count * (q if pred & subset else int(j in subset))
                    if subset <= pred:
                        new_lower[j] += count * q
                    elif subset <= pred | {j}:
                        new_lower[j] += count
            lo = [F(x, den) for x in new_lower]
            hi = [F(x, den) for x in new_upper]
            assert all(l <= x <= c <= y <= u for l, x, y, u in zip(lower, lo, hi, upper))
            err = q * (1 - F(1, 2 ** len(word))) ** (t // len(word))
            assert max(y - x for x, y in zip(lo, hi)) <= err
            lower, upper = lo, hi
            if not extra:
                assert max(hi) > 1
                if t == 2 * n:
                    break
            elif max(hi) <= 1:
                break
            nxt = {}
            for subset, count in counts.items():
                for f in maps:
                    target = frozenset(f[i] for i in subset)
                    nxt[target] = nxt.get(target, 0) + count
            counts = nxt
        assert (max(upper) <= 1) == bool(extra)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every assertion is active")
    qs = (2, 3, 4, 5, 7)
    check_reset()
    for q in qs:
        check_intervals(q)
        check_split_equalities(q)
        check_codes(q)
        check_substitution(q)
        check_operad(q)
        check_rotations(q)
        for h in (1, 3, 4):
            check_chain(q, h)
        for d in (1, 2, 3, 5):
            check_recovery(q, d)
        check_flow(q)
        if q <= 4:
            check_random_images(q)
        print("q =", q, "  splits, Smith forms, codes, substitutions, SSE and weighted checks passed")
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()
