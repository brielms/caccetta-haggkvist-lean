#!/usr/bin/env python3
"""Exact finite checks for DATG 64. Run with -B -W error."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, lcm


def mixed_rank(columns, p):
    """Sparse column elimination. The p=0 branch stays over Z by cross products."""
    pivots = {}
    for column in columns:
        v = {j: (x % p if p else x) for j, x in column.items()
             if (x % p if p else x)}
        while v:
            i = max(v)
            x = v[i]
            if i not in pivots:
                if p:
                    scale = pow(x, -1, p)
                    v = {j: a * scale % p for j, a in v.items()}
                elif abs(x) != 1:
                    common = gcd(*v.values())
                    v = {j: a // common for j, a in v.items()}
                pivots[i] = v
                break
            u = pivots[i]
            if not p and u[i] != 1:
                if u[i] == -1:
                    x = -x
                else:
                    v = {j: a * u[i] for j, a in v.items()}
            for j, a in u.items():
                value = v.get(j, 0) - x * a
                if p:
                    value %= p
                if value:
                    v[j] = value
                else:
                    v.pop(j, None)
    return len(pivots)


def mixed_cuts(total, m):
    if total == 0:
        yield ()
    else:
        for x in range(1, min(total + 1, m)):
            for tail in mixed_cuts(total - x, m):
                yield (x,) + tail


def mixed_bar(m, r, length):
    """Relative normalized chains of one necklace, indexed by actual path cuts."""
    basis = [(i, (x,) + tail) for x in range(min(m, length + 1))
             for tail in mixed_cuts(length - x, m) for i in range(r)]
    index = {word: j for j, word in enumerate(basis)}
    levels, b, B = defaultdict(list), [], []
    for serial, (i, cuts) in enumerate(basis):
        n = len(cuts) - 1
        levels[n].append(serial)
        faces, rotations = Counter(), Counter()
        for j in range(n):
            z = cuts[j] + cuts[j + 1]
            if z < m:
                merged = cuts[:j] + (z,) + cuts[j + 2:]
                faces[index[i, merged]] += (-1) ** j
        if n and cuts[-1] + cuts[0] < m:
            merged = (cuts[-1] + cuts[0],) + cuts[1:-1]
            faces[index[(i - cuts[-1]) % r, merged]] += (-1) ** n
        if cuts[0]:
            start = i
            for j, x in enumerate(cuts):
                rotated = (0,) + cuts[j:] + cuts[:j]
                rotations[index[start, rotated]] += (-1) ** (j * n)
                start = (start + x) % r
        b.append({k: v for k, v in faces.items() if v})
        B.append({k: v for k, v in rotations.items() if v})

    for j in range(len(basis)):
        for pairs in (((b, b),), ((B, B),), ((b, B), (B, b))):
            total = Counter()
            for left, right in pairs:
                for k, x in right[j].items():
                    for i, y in left[k].items():
                        total[i] += x * y
            assert not any(total.values())
    return levels, b, B


def mixed_formula(m, r, length, p):
    c, e = divmod(length, m)
    if e:
        return 2 * c, 1, int(not p or (length // r) % p != 0)
    g = gcd(m, r)
    assert c * g % r == 0
    h = g - 1 + int(bool(p) and (m // g) % p == 0)
    rank = g - 1 if not p or (c * g // r) % p else 0
    return 2 * c - 1, h, rank


def mixed_check_bar(m, r, length, primes):
    levels, b, B = mixed_bar(m, r, length)
    for p in primes:
        a, h, rank = mixed_formula(m, r, length, p)
        br = [mixed_rank((b[j] for j in levels[n]), p)
              for n in range(length + 3)]
        hh = [len(levels[n]) - br[n] - br[n + 1] for n in range(length + 1)]
        assert hh == [h if n in (a, a + 1) else 0 for n in range(length + 1)]
        # The lower block computes B on cycles modulo upper boundaries.
        block = [b[j] | B[j] for j in levels[a]] + [b[j] for j in levels[a + 2]]
        assert mixed_rank(block, p) - br[a] - br[a + 2] == rank
        if length <= 8:
            # Each weight has finitely many chain groups. In total degree n,
            # HN keeps levels i >= n while HP has no inequality on i.
            for negative in (False, True):
                sizes, ranks = {}, {}
                for n in range(-3, a + 4):
                    ids = [j for i in range(n % 2, length + 1, 2)
                           if not negative or i >= n for j in levels[i]]
                    sizes[n] = len(ids)
                    ranks[n] = mixed_rank((b[j] | B[j] for j in ids), p)
                for n in range(-3, a + 3):
                    expected = h - rank
                    if negative and n > a:
                        expected = h if n == a + 1 else 0
                    assert sizes[n] - ranks[n] - ranks[n + 1] == expected
        if m == r == length:
            # Dennis torus cycles at a fixed cut versus each other cut.
            words = [(i, (x,) + tail) for x in range(m)
                     for tail in mixed_cuts(length - x, m) for i in range(r)]
            serials = {word: j for j, word in enumerate(words)}
            d2 = []
            for j in range(1, m):
                pair = {serials[0, (0, j, m - j)]: 1,
                        serials[j, (0, m - j, j)]: -1}
                test = Counter()
                for slot, sign in pair.items():
                    for row, v in b[slot].items():
                        test[row] += sign * v
                assert not any(test.values())
                d2.append(pair)
            assert mixed_rank([b[j] for j in levels[3]] + d2, p) == br[3] + m - 1
        # Totalize ordinary cyclic chains directly through two S shifts.
        def differential(n, project=False):
            for j in levels[n]:
                yield b[j]
            for i in range(n - 2, -1, -2):
                for j in levels[i]:
                    # S drops the top slot. Its output has opposite parity
                    # from the boundary, so the two row sets are disjoint.
                    yield b[j] | B[j] | ({j: 1} if project else {})

        cr = [mixed_rank(differential(n), p) for n in range(a + 6)]
        for n in range(a + 5):
            size = sum(len(levels[i]) for i in range(n, -1, -2))
            expected = 0 if n < a else h if n == a else h - rank
            assert size - cr[n] - cr[n + 1] == expected
            if length <= 8 and n >= a:
                inc = [b[j] | {j: 1} for j in levels[n]] + list(differential(n + 1))
                irank = mixed_rank(inc, p) - br[n] - cr[n + 1]
                assert irank == (expected if n <= a + 1 else 0)
                if n >= 2:
                    proj = list(differential(n, True)) + list(differential(n - 1))
                    srank = mixed_rank(proj, p) - cr[n] - cr[n - 1]
                    assert srank == (expected if n >= a + 2 else 0)


def mixed_witt(m, r, s):
    """Count ordinary and block classes up to ms and check Verschiebung indices."""
    g = gcd(r, m)
    bound = m * s // r
    domain = g * s // r
    multiples = []
    for t in range(1, bound + 1):
        if (t * r) % m:
            continue
        # Rotation by a whole block acts on r starting positions.
        unseen = set(range(r))
        orbits = []
        while unseen:
            j = min(unseen)
            orbit = []
            while j in unseen:
                orbit.append(j)
                unseen.remove(j)
                j = (j + m) % r
            orbits.append(orbit)
        assert len(orbits) == g
        assert all(len(o) * g == r for o in orbits)
        multiples.append(t)
    assert multiples == [i * (m // g) for i in range(1, domain + 1)]
    assert bound - domain == sum(1 for t in range(1, bound + 1) if (t * r) % m)


def check_mixed():
    tests = [(3, 3, 3), (3, 4, 4), (3, 5, 5), (3, 3, 6), (3, 6, 6),
             (3, 4, 8), (4, 4, 4), (4, 5, 5), (4, 4, 8), (5, 5, 5),
             # A cutoff above the weight reproduces the untruncated bar.
             (7, 3, 6)]
    fields = (0, 2, 3, 5)
    for m, r, length in tests:
        mixed_check_bar(m, r, length, fields)
    # A resonant extra dimension in characteristic dividing m/g.
    mixed_check_bar(3, 4, 12, (3,))
    rotations = windows = 0
    for m in range(3, 10):
        for r in range(m, 2 * m + 3):
            for s in range(1, 10):
                mixed_witt(m, r, s)
                windows += 1
            for power in range(1, 7):
                length = power * lcm(r, m)
                norm, connecting = [], []
                for i in range(r):
                    norm.append(Counter((i + t) % r for t in range(m)))
                    d = Counter((i + t) % r for t in range(0, length, m))
                    d.subtract((i + t + 1) % r for t in range(0, length, m))
                    connecting.append(d)
                for p in fields:
                    _, h, rank = mixed_formula(m, r, length, p)
                    assert r - mixed_rank(norm, p) == h
                    assert mixed_rank(connecting, p) == rank
                    rotations += 1
    print(f"Mixed complexes: {len(tests) * len(fields) + 1} bar and SBI checks, "
          f"{rotations} rotation checks, {windows} Witt windows")

def cycle(size, d=1):
    return [{(i + j) % size for j in range(1, d + 1)} for i in range(size)]


def transpose(rows):
    rev = [set() for _ in rows]
    for i, row in enumerate(rows):
        for j in row:
            rev[j].add(i)
    return rev


def substitute(base, graphs):
    starts = [0]
    for block in graphs:
        starts.append(starts[-1] + len(block))
    result = []
    for i, block in enumerate(graphs):
        targets = {x for j in base[i] for x in range(starts[j], starts[j + 1])}
        result.extend(targets | {starts[i] + y for y in row} for row in block)
    return result


def check_girth(rows, q, strong=False):
    for start in range(len(rows)):
        dist = {start: 0}
        queue = deque([start])
        while queue:
            x = queue.popleft()
            for y in rows[x]:
                if y == start:
                    assert dist[x] + 1 > q
                if y not in dist:
                    dist[y] = dist[x] + 1
                    queue.append(y)
        if strong:
            assert len(dist) == len(rows)


def bit_rows(rows):
    return [sum(1 << j for j in row) for row in rows]


def check_prime(rows):
    # Any module containing a pair must contain each vertex distinguishing it.
    f, b = bit_rows(rows), bit_rows(transpose(rows))
    n = len(rows)
    full = (1 << n) - 1
    for i in range(n):
        force = [(f[i] ^ f[j]) | (b[i] ^ b[j]) for j in range(n)]
        for j in range(i):
            todo = 1 << j
            known = todo | (1 << i)
            while todo and known != full:
                new = todo & -todo
                todo ^= new
                extra = force[new.bit_length() - 1] & ~known
                todo |= extra
                known |= extra
            assert known == full, (n, i, j, known)


def scores(rows, q, w):
    return [w[i] + q * sum(w[j] for j in row) for i, row in enumerate(rows)]


def check_saddle(rows, q, w, p, value):
    assert len(rows) == len(w) == len(p) and min(w) >= 0 and min(p) >= 0
    assert sum(w) == sum(p) == 1
    sx, sp = scores(rows, q, w), scores(transpose(rows), q, p)
    assert min(sx) == max(sp) == value
    assert all((not p[i] or sx[i] == value) and
               (not w[i] or sp[i] == value) for i in range(len(rows)))
    return sx, sp


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def advance(rows, mat):
    # The i-th row of A times a matrix is a sum of its successor rows.
    return [[sum(col) for col in zip(*(mat[j] for j in targets))]
            if targets else [0] * len(mat[0]) for targets in rows]


def traces(rows, depth):
    mat = eye(len(rows))
    result = [len(rows)]
    for _ in range(depth):
        mat = advance(rows, mat)
        result.append(sum(row[i] for i, row in enumerate(mat)))
    return result


def det(mat):
    # Bareiss elimination, including singular specializations.
    a = [row.copy() for row in mat]
    last, sign = 1, 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            i = next((j for j in range(k + 1, len(a)) if a[j][k]), None)
            if i is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                z = a[i][j] * pivot - a[k][j] * a[i][k]
                a[i][j], rem = divmod(z, last)
                assert rem == 0
        last = pivot
    return sign * a[-1][-1]


def ruler(rows, t):
    return [[int(i == j) - t * (j in row) for j in range(len(rows))]
            for i, row in enumerate(rows)]


def determinant_pair(rows, t):
    a = ruler(rows, t)
    d = det(a)
    # The extra row and column compute D times the total resolvent.
    border = [row + [1] for row in a] + [[-1] * len(a) + [0]]
    return d, det(border)


def primitive_counts(ts):
    counts = {}
    for r in range(1, len(ts)):
        x = ts[r] - sum(d * c for d, c in counts.items() if r % d == 0)
        assert x >= 0 and x % r == 0
        counts[r] = x // r
    return counts


def interval_count(n, d, size):
    return n * sum((-1) ** i * comb(size, i) * comb(j * n - i * d - 1, size - 1)
                   for j in range(1, size * d // n + 1)
                   for i in range(size + 1) if j * n - i * d >= size)


def check_formulas():
    examples = marks = 0
    for q in range(2, 9):
        m = q + 1
        for d in range(1, 6):
            n = q * d + 1
            graph = cycle(n, d)
            seq = traces(graph, 2 * m + 4)
            for length in range(1, len(seq)):
                assert seq[length] == interval_count(n, d, length)
            assert primitive_counts(seq)[m] * m == n * comb(d + q - 1, q)
            delta, total = determinant_pair(graph, -q)
            assert delta % q == 1 and total == delta  # n = 1 + qd
            examples += 1
        # All binary cut classes, compared to the cochain run penalty.
        for mask in product((0, 1), repeat=m):
            t = sum(mask)
            run2 = sum((mask[i] - mask[i - 1]) ** 2 for i in range(m))
            assert run2 % 2 == 0
            if t >= 2:
                cost = (q - 1) * comb(t, 2) + 2 * comb(t, 3) + run2 // 2 - 1
                assert cost >= q * t - m
                adjacent = any(mask[i - 1] and mask[i] for i in range(m))
                assert (cost == q * t - m) == (t == 2 and adjacent)
            marks += 1

    substitutions = 0
    for q in range(2, 6):
        for width in (1, 2):
            base = cycle(q * width + 1, width)
            blocks = [cycle(q + 1), [{1}, set()], [set(), set()]]
            blocks += [[set()] for _ in range(len(base) - len(blocks))]
            graph = substitute(base, blocks)
            check_girth(graph, q, True)
            for t in (-q, -1, 0, 1, 2, 3):
                pairs = [determinant_pair(h, t) for h in blocks]
                # Multiply each small resolvent column by its denominator.
                small = [[int(i == j) * pairs[j][0] - t * (j in row) * pairs[j][1]
                          for j in range(len(base))] for i, row in enumerate(base)]
                border = [row + [1] for row in small] + [[-x for _, x in pairs] + [0]]
                assert (det(small), det(border)) == determinant_pair(graph, t)
                substitutions += 1
            m = q + 1
            # Count lifted shortest necklaces directly on the base.
            def lifts(path, factor):
                if len(path) == m:
                    return factor * (path[0] in base[path[-1]])
                return sum(lifts(path + [y], factor * len(blocks[y]))
                           for y in base[path[-1]] if y > path[0] and y not in path)
            cross = sum(lifts([i], len(blocks[i])) for i in range(len(base)))
            assert traces(graph, m)[m] == m * (1 + cross)
            top = [i + 1 for i in range(len(graph))]
            for _ in range(q):
                moved = scores(transpose(graph), 1, top)
                direct = [x - y for x, y in zip(moved, top)]
                parts, offset = [], 0
                for h in blocks:
                    parts.append(top[offset:offset + len(h)])
                    offset += len(h)
                assembled = []
                for i, h in enumerate(blocks):
                    outside = sum(sum(parts[j]) for j in range(len(base)) if i in base[j])
                    assembled.extend(outside + sum(parts[i][x] for x in row)
                                     for row in transpose(h))
                assert direct == assembled
                top = direct
    print(f"Intervals: {examples}, substitution evaluations: {substitutions}, "
          f"binary Connes marks: {marks}")


def volume_test(entries, bound, strict):
    n, total = len(entries), sum(entries)
    if n == 1:
        return total < bound if strict else total <= bound
    if total > n * bound:
        return False
    if total <= bound:
        return True
    delta = 1
    for a in entries:
        delta *= a
    lhs = delta * (n - 1) ** (n - 1)
    rhs = bound * (total - bound) ** (n - 1)
    return lhs > rhs if strict else lhs >= rhs


def cell_graph(q, d, width):
    h, s = q * width + 1, q * d + 1
    graph = substitute(cycle(h, width), [cycle(s, d)] * h) + [set() for _ in range(h)]
    for i in range(h):
        z = h * s + i
        graph[i * s].add(z)
        size = s - 1 if width == 2 or i < 2 else 1
        for a in range(size):
            graph[((i - width) % h) * s + a].add(z)
        graph[z].update(i * s + j for j in range(1, d + 2))
        for step in range(1, width + 1):
            graph[z].update(((i + step) % h) * s + j for j in range(s))
    return graph, h, s


def check_cells():
    volumes = 0
    for size in range(1, 6):
        for entries in product(range(1, 7), repeat=size):
            for strict in (True, False):
                if volume_test(entries, 4, strict):
                    assert max(entries) < 4 if strict else max(entries) <= 4
                volumes += 1
    # Large parameters in the theorem, without allocating their dense graphs.
    for q in range(2, 31):
        m = q + 1
        for d in ((4 * m) ** 4, (4 * m) ** 4 + 1):
            s = q * d + 1
            for k in (1, 2, 17):
                ext = [1 + q * k * s] * 2 + [1 + 2 * q * k] * (m - 2)
                assert not volume_test(ext, k * m * s + 1, True)
                assert 3 ** (m - 2) * (2 * m) ** (m - 1) < s ** (m - 2)
                volumes += 1
    checks = 0
    for q, d, width in [(2, 15, 1), (3, 6, 1), (4, 5, 1), (5, 4, 1),
                        (2, 3, 2), (3, 4, 2), (4, 5, 2), (5, 6, 2)]:
        rows, h, s = cell_graph(q, d, width)
        n = h * s
        law = [Fraction(1, n)] * n + [Fraction(0)] * h
        sx, sp = check_saddle(rows, q, law, law, 1)
        assert min(sx[n:]) > 1 and max(sp[n:]) < 1
        check_girth(rows, q, True)
        check_prime(rows)
        incoming = transpose(rows)
        assert len(set(map(len, rows))) > 1 and len(set(map(len, incoming))) > 1
        assert len(incoming[n]) < len(rows[n])
        assert all(any(rows[y] & row for y in row) for row in rows)
        a = scores(incoming, q, [1] * n + [0] * h)
        assert volume_test([x + 1 for x in a[:n]], 1 + n, False)
        passes = volume_test([x + 1 for x in a[n:]], 1 + n, True)
        assert passes == (width == 2)
        if width == 1:
            assert (Fraction(q * s + 1, h * s) ** 2 *
                    Fraction(2 * q + 1, h * s) ** (h - 2) <
                    Fraction((q - 1) * (s + 2 * q), q * h * s) ** (h - 1))
            colors = [j // s for j in range(n)] + [(i + 1) % h for i in range(h)]
            assert all(not any((colors[y] - colors[z]) % h == 1 for y in rows[z])
                       for z in range(n, n + h))
            # Independent count by the two possible marking cells for each target.
            for y in range(n + h):
                i = y // s if y < n else y - n
                choices = Counter()
                for x in range(((i - 1) % h) * s, ((i - 1) % h + 1) * s):
                    for w in range(i * s, (i + 1) * s):
                        if w != y:
                            choices[(y in rows[x]) + (y in rows[w])] += 1
                gap = h * choices[0] + choices[1] - (q - 1) * choices[2]
                assert gap >= 0 and (gap == 0) == (y < n)
        else:
            assert n % (q + 1) != 0
        checks += 1
    print(f"Prime cell graphs: {checks}, determinant tests: {volumes}")


def child(q, plus):
    m = q + 1
    U = list(range(m))
    V1 = list(range(m, 2 * m))
    V2 = list(range(2 * m, 3 * m))
    a = [V2[0]] + list(range(3 * m, 4 * m - 1))
    b = 4 * m - 1
    rows = [set() for _ in range(4 * m)]
    for ring in (U, V1, V2, a):
        for i, x in enumerate(ring):
            rows[x].add(ring[(i + 1) % m])
            if ring is not a:
                rows[x].add(a[1])
                if i:
                    rows[x].add(a[2])
    for v in V1:
        rows[v].update(V2)
    for u in U:
        rows[u].add(b)
    rows[b].update(range(m, b))
    delta = [[0] * m for _ in U]
    for sign, positions in [(1, [(0, 0), (1, 2), (2, 1)]),
                            (-1, [(0, 1), (1, 0), (2, 2)])]:
        target = V2 if (sign == 1) == plus else V1
        for i, j in positions:
            delta[i][j] = sign
            rows[U[i]].add(target[j])
    assert all(sum(row) == 0 for row in delta)
    assert all(sum(row) == 0 for row in zip(*delta))
    assert all(sum(delta[i][(i + j) % m] for i in U) == 0 for j in U)
    rho = Fraction(-1, q)
    t = (1 - rho ** m) / m
    w = [Fraction(0)] * len(rows)
    p = w.copy()
    if plus:
        for x in a:
            p[x] = w[x] = Fraction(1, m)
        value = Fraction(1)
    else:
        w[a[0]] = p[U[0]] = t
        for j in range(1, m):
            w[a[j]] = (1 - rho ** j) / m
            p[a[j]] = (1 - rho ** (m - j)) / m
        assert sum(w) == sum(p) == 1 + t / m
        value = 1 / sum(w)
        w, p = [v * value for v in w], [v * value for v in p]
    check_saddle(rows, q, w, p, value)
    return rows, w, p, value


def cartan(rows, q):
    power = eye(len(rows))
    result = eye(len(rows))
    for _ in range(q):
        power = advance(rows, power)
        result = [[x + y for x, y in zip(r, u)] for r, u in zip(result, power)]
    return result


def check_blind():
    pairs = 0
    for q in range(2, 10):
        m = q + 1
        data, blocks = [], []
        for plus in (True, False):
            local, w, p, value = child(q, plus)
            assert (value == 1) == plus
            check_girth(local, q)
            graph = substitute(cycle(m), [local] * m)
            assert len(graph) == 4 * m * m
            check_girth(graph, q, True)
            value = (value + q) / m
            check_saddle(graph, q, [t / m for t in w] * m, [t / m for t in p] * m, value)
            assert (value == 1) == plus
            assert sum(len(x) == 4 * m + 1 for x in graph) == m * (m - 1)
            assert sum(len(x) == 4 * m + 1 for x in transpose(graph)) >= m * m
            # Decode the trace using binary arithmetic, retaining all labels.
            binary = bit_rows(graph)
            assert all({j for j in range(len(graph)) if a >> j & 1} == graph[i]
                       for i, a in enumerate(binary))
            blocks.append(local)
            data.append(graph)
        x, y = blocks
        assert cartan(x, q) == cartan(y, q)
        assert traces(x, len(x)) == traces(y, len(y))
        # Check changed arcs factor through a common b in both directions.
        for i in range(len(x)):
            for j in x[i] ^ y[i]:
                assert i < m and len(x) - 1 in x[i] & y[i] and j in x[-1] & y[-1]
        assert bit_rows(x) != bit_rows(y)
        if q <= 5:
            x, y = data
            assert cartan(x, q) == cartan(y, q)
            assert traces(x, 2 * m + 1) == traces(y, 2 * m + 1)
            assert det(ruler(x, -q)) == det(ruler(y, -q)) != 0
        pairs += 1
    print(f"Blind pairs: {pairs} with rational saddle laws, "
          "including 4 direct full Cartan and determinant comparisons")


def check_trace_recovery():
    collisions = 0
    for n in range(2, 7):
        for i in range(n):
            subsets = [set(j for j in range(n) if bits >> j & 1)
                       for bits in range(1 << n) if not (bits >> i & 1)]
            assert len({sum(1 << j for j in s) for s in subsets}) == len(subsets)
            # Exhaust the equal-cardinality collisions of the unweighted mark.
            for u, w in combinations(subsets, 2):
                if len(u) != len(w):
                    continue
                z = min(u - w)
                rows = [set() if j == z else {z} for j in range(n)]
                rows[i] = u
                assert all(j == z or z in row for j, row in enumerate(rows))
                rows[i] = w
                assert not rows[z] and z not in rows[i]
                assert all(rows[j] == {z} for j in rows[i])
                collisions += 1
    print(f"Row-trace collisions checked: {collisions}")


def check_cylinders():
    tested = 0
    for q in range(2, 7):
        for c in (2, 3):
            a, height = 2 * q + 1, q + 1
            t, length = a - 1, a * c
            y = a + height * length
            voltage = [dict() for _ in range(y + 1)]

            def upper(row, j):
                return a + (row - 1) * length + j % length

            for i in range(a):
                voltage[i][(i + 1) % a] = 1
            for j in range(length):
                voltage[j % a][upper(1, j)] = 0
                for row in range(1, height + 1):
                    src = upper(row, j)
                    voltage[src][upper(row, j + 1)] = 1
                    if row < height:
                        voltage[src][upper(row + 1, j)] = 0
                    else:
                        voltage[src][y] = (t - j) % length
            voltage[y][0] = 1
            voltage[t][y] = 0
            for row in range(1, height + 1):
                voltage[t][upper(row, t)] = 0
            check_girth([set(v) for v in voltage], q, True)
            for start in range(y + 1):
                current = {(start, 0)}
                for step in range(1, q + 1):
                    current = {(head, (u + w) % length) for v, u in current
                               for head, w in voltage[v].items()}
                    if step == 2:
                        assert len(current) == len({v for v, _ in current})
                    for v, u in current:
                        if v in voltage[start]:
                            assert u == voltage[start][v]
            assert len({i * a % length for i in range(c)}) == c
            tested += 1
    print(f"Cylinders: {tested} girth and voltage checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the arithmetic checks are active")
    check_mixed()
    check_formulas()
    check_cells()
    check_blind()
    check_trace_recovery()
    check_cylinders()
    print("DATG 64 exact verification passed")

