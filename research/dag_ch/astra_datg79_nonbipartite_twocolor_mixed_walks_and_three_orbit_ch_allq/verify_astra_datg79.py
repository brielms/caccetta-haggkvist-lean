"""Exact regression tests for DATG 79. Run from the repository root with -B -W error."""

# Finite actions. All element sets are bit masks and index zero is the identity.
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product


def gr_bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def gr_table(items, multiply):
    ix = {a: i for i, a in enumerate(items)}
    return tuple(tuple(ix[multiply(a, b)] for b in items) for a in items)


def gr_cyclic(n):
    return gr_table(range(n), lambda a, b: (a + b) % n)


def gr_groups():
    def perm(a, b):
        return tuple(a[j] for j in b)

    def even(p):
        return sum(i > j for i, j in combinations(p, 2)) % 2 == 0

    # r^i s^u r^j s^v, s^2 = r^c, c=0 or 2.
    def binary(c):
        def mul(a, b):
            i, u = a
            j, v = b
            return ((i + (-1 if u else 1) * j + c * u * v) % 4, u ^ v)
        return gr_table(list(product(range(4), range(2))), mul)

    return {
        'S3': gr_table(list(permutations(range(3))), perm),
        'D8': binary(0), 'Q8': binary(2),
        'A4': gr_table([p for p in permutations(range(4)) if even(p)], perm),
        **{'C' + str(n): gr_cyclic(n) for n in range(2, 11)}
    }


class gr_Action:
    def __init__(self, table):
        self.t = table
        self.n = n = len(table)
        self.full = (1 << n) - 1
        assert all(sorted(row) == list(range(n)) for row in table)
        assert all(table[x][0] == table[0][x] == x for x in range(n))
        self.inv = [row.index(0) for row in table]
        self.abelian = all(table[i][j] == table[j][i]
                           for i, j in combinations(range(n), 2))
        if n <= 12:
            assert all(table[table[i][j]][k] == table[i][table[j][k]]
                       for i, j, k in product(range(n), repeat=3))
        self.images = {0: [0] * n}

    def translate(self, x):
        if x not in self.images:
            self.images[x] = [sum(1 << row[j] for j in gr_bits(x)) for row in self.t]
        return self.images[x]

    def mul(self, x, y):
        rows = self.translate(y)
        result = 0
        for i in gr_bits(x):
            result |= rows[i]
        return result

    def inverse(self, x):
        return sum(1 << self.inv[i] for i in gr_bits(x))

    def subs(self):
        return [x for x in range(1, self.full + 1, 2) if self.mul(x, x) == x]

    def atoms(self, u, v):
        return sorted({self.mul(u, x) for x in self.translate(v)})

    def limit(self, stab, s, q):
        # Lower the cutoff at the first positive word meeting a base stabilizer.
        for i in range(3):
            hits = [0, 0, 0]
            hits[i] = stab[i]
            for d in range(1, q + 1):
                new = [0, 0, 0]
                for a, row in zip(hits, s):
                    if a:
                        for j, mask in enumerate(row):
                            if mask:
                                new[j] |= self.mul(a, mask)
                if new[i] & stab[i]:
                    q = d - 1
                    break
                if not any(new):
                    break
                hits = new
        return q

    def graph_limit(self, stab, s, q):
        # Independent coset-graph implementation. Check every block row and column.
        parts = [sorted(set(self.translate(x))) for x in stab]
        cells = [(j, c) for j in range(3) for c in parts[j]]
        adj = []
        for i, c in cells:
            x = next(gr_bits(c))
            nbr = 0
            for j in range(3):
                a = self.translate(s[i][j])[x]
                assert all(self.translate(s[i][j])[y] == a for y in gr_bits(c))
                for z, (k, b) in enumerate(cells):
                    if k == j and b & a:
                        assert b & a == b
                        nbr |= 1 << z
            adj.append(nbr)
        for z, (i, _) in enumerate(cells):
            for j in range(3):
                out = sum((adj[z] >> y) & 1 for y, (k, _) in enumerate(cells) if j == k)
                inc = sum((adj[y] >> z) & 1 for y, (k, _) in enumerate(cells) if j == k)
                assert out * stab[j].bit_count() == s[i][j].bit_count()
                assert inc * stab[j].bit_count() == s[j][i].bit_count()
        # All roots in an orbit are translates.
        for i in range(3):
            root = cells.index((i, stab[i]))
            hits = 1 << root
            for d in range(1, q + 1):
                reach = 0
                for j in gr_bits(hits):
                    reach |= adj[j]
                if reach & (1 << root):
                    q = d - 1
                    break
                hits = reach
        return q


def gr_extraction(g):
    # Represent X up to left translate and Y up to right translate.
    # Inversion converts the first transversal into the second.
    reps = [(a, len(set(g.translate(a)))) for a in range(1, g.full + 1)
            if a == min(g.translate(a))]
    assert sum(n for _, n in reps) == g.full
    right = [(g.inverse(a), c) for a, c in reps]
    subs = g.subs()
    cosets = [(s.bit_count(), sorted(set(g.translate(s))),
               sorted({g.inverse(a) for a in g.translate(s)})) for s in subs]

    @lru_cache(None)
    def periods(mask):
        # Maximal union of cosets of each subgroup, on either side.
        return [(k, max(sum(a & mask == a for a in side) for side in (left, rhs)))
                for k, left, rhs in cosets]

    checks = full_count = nontriv = 0
    for a, c in reps:
        x = a.bit_count()
        for b, d in right:
            y = b.bit_count()
            if x + y > g.n:
                continue
            ab = g.mul(a, b)
            if ab == g.full:
                continue
            checks += 1
            full_count += c * d
            # The strongest floor requirement for 0 <= R < min(x,y).
            r = min(x, y) - 1
            if ab.bit_count() < x + y - 1:
                nontriv += c * d
            assert any((p + 1) * k >= x + y and p >= 2 * (r // k) + 1
                       for k, p in periods(ab))
            if g.abelian:
                l = sum(1 << j for j, t in enumerate(g.translate(ab)) if t == ab)
                assert l in subs
                assert ab.bit_count() + l.bit_count() >= (
                    g.mul(a, l).bit_count() + g.mul(b, l).bit_count())
    return checks, full_count, nontriv


def gr_value(h):
    # Intersect two simplex boundary or row-tie lines, in homogeneous coordinates.
    lines = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    lines.extend(tuple(x - y for x, y in zip(u, v)) for u, v in combinations(h, 2))
    best = None
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        x, y, z = b * f - c * e, c * d - a * f, a * e - b * d
        if x + y + z < 0:
            x, y, z = -x, -y, -z
        if min(x, y, z) < 0 or x + y + z == 0:
            continue
        value = Fraction(min(i*x + j*y + k*z for i, j, k in h), x + y + z)
        if best is None or value > best:
            best = value
    assert best is not None
    return best


@lru_cache(None)
def gr_quotient(h):
    # All entries scaled by the same positive group order.
    val = gr_value(h)
    assert val == -gr_value(tuple(tuple(-x for x in row) for row in zip(*h)))
    assert val <= 0
    triangle = star = complete = False
    for i, j, k in permutations(range(3)):
        d, e, f = -h[i][i], -h[j][j], -h[k][k]
        a, b, c = h[i][j], h[i][k], h[j][i]
        t, z, w = h[k][i], h[j][k], h[k][j]
        assert min(d, e, f) >= 0
        if min(a, c) > 0:
            assert 2 * min(d, e) >= a + c
            if d * e == a * c:
                assert a == c == d == e
        if min(a, z, t) > 0 and max(c, w) <= 0:
            triangle = True
            aa, bb = a*t + d*w, z*t + c*f
            cc, pp = d*f - b*t, c*w + e*t
            assert min(cc, pp) >= 0
            assert (val > 0) == (aa > 0 and bb > 0 and aa*bb > cc*pp)
            weak = (d == c == 0 or (pp == 0 and aa >= 0)
                    or (bb >= 0 and (cc == 0 or (aa > 0 and aa*bb >= cc*pp))))
            assert (val >= 0) == weak
            if val == 0 and min(d, e, f, cc) > 0:
                law = (f*aa - w*cc, t*cc, t*aa)
                assert min(law) > 0
                assert all(sum(row[u]*v for u, v in zip((i, j, k), law)) == 0
                           for row in h)
        if min(a, b, c, t) > 0:
            star = True
            complete |= min(z, w) > 0
            p, r, x, y = d*e - a*c, d*f - b*t, d*z + b*c, d*w + a*t
            assert min(p, r) >= 0
            assert (val > 0) == (min(x, y) > 0 and x*y > p*r)
            weak = ((p == 0 and y >= 0) or (r == 0 and x >= 0)
                    or (min(x, y) > 0 and x*y >= p*r))
            assert (val >= 0) == weak
            if val == 0 and min(p, r) > 0:
                law = (a*x + b*p, d*x, d*p)
                assert min(law) > 0
                assert all(sum(row[u]*v for u, v in zip((i, j, k), law)) == 0
                           for row in h)
    return val, triangle, star, complete


def gr_options(g, u, v, diagonal):
    atoms = g.atoms(u, v)
    assert sum(atoms) == g.full
    if diagonal:
        atoms = [a for a in atoms if a < g.inverse(a)]
    pairs = ((0, 0),)
    for a in atoms:
        b = g.inverse(a)
        pairs = tuple((x | z, y | w) for x, y in pairs
                      for z, w in ((0, 0), (a, 0), (0, b)))
    if diagonal:
        return tuple(x | y for x, y in pairs)
    return pairs


def gr_signed(n, st, counts, q):
    return tuple(tuple(q * el + (st[i] if i == j else 0) - n
                       for j, el in enumerate(row)) for i, row in enumerate(counts))


def gr_forced_null(h):
    # A strictly positive generator of a one-dimensional right nullspace.
    for (a, b, c), (d, e, f) in combinations(h, 2):
        law = b*f-c*e, c*d-a*f, a*e-b*d
        if any(law):
            return ((min(law) > 0 or max(law) < 0)
                    and all(sum(x*y for x, y in zip(law, row)) == 0 for row in h))
    return False


def gr_prime(n):
    return n > 1 and all(n % d for d in range(2, n) if d*d <= n)


def gr_prime_bound(q, t, ell, kind):
    # 0: triangle-only incidences here, 1: mutual leaf, 2: triangle
    # plus pair, 3: both pairs. Return None for the interval case.
    u = (t - 1 + (q % 2)*ell) // (q//2)
    v = (t - 1 + (q % 3)*ell) // (q//3)
    if (kind in (1, 2, 3) and u < 1) or (kind in (0, 2) and v < 1):
        return -1
    if kind == 2 and not ell:
        v = (t - 1 - (q % 3 == 2)) // (q//3)
        assert 1 <= v <= 2
    if kind == 3 and not ell and 3*t < 2*q + 1:
        assert t >= q//2 + 1 and u == 1
        assert (t - 1 - (q % 3 == 2)) // (q//3) <= 1
        return None
    if kind == 2 and ell:
        rho = 2*(q % 2) + 3*(q % 3)
        assert 4 + t - 1 - u - 2*v + (2*q-rho)*ell >= q
    if kind == 0:
        assert 4*t - 2 + 2*q*ell >= q*v   # only one pair contributes
    h = (2, 2, 3, 4)[kind]
    excess = (v - 1, u - 1, u + v - 2, 2*(u - 1))[kind]
    assert 2*(3*t - 1 + q*ell) >= q*(h + excess)
    return excess


def gr_prime_arithmetic():
    tested = [0] * 5
    for q in range(6, 61):
        for t in range(q):
            for ell in range(2*q + 1):
                for kind in range(4):
                    limit = gr_prime_bound(q, t, ell, kind)
                    if limit is None:
                        tested[4] += 1
                    elif limit >= 0:
                        tested[kind] += 1
    # On a common progression scale, 2P+P' = 2(P+F) would force
    # P' = 2F by erosion. Test translated intervals in the prime range.
    erosion = 0
    for m in range(9):
        for n in range(6*m + 4, 6*m + 23):
            if not gr_prime(n):
                continue
            g = gr_Action(gr_cyclic(n))
            f = (1 << (m+1)) - 1
            ff = g.mul(f, f)
            for start in range(n):
                p = sum(1 << ((start+j) % n) for j in range(2*m+1))
                pp, fp = g.mul(p, p), g.mul(f, p)
                target = g.mul(fp, fp)
                possible = sum(1 << j for j, shifted in enumerate(g.translate(pp))
                               if target & shifted == shifted)
                assert possible == ff and possible & 1
                erosion += 1
    print('Prime arithmetic (triangle, mutual leaf, triangle with pair, both pairs,',
          'interval exceptions), erosions:', tuple(tested), erosion)


def gr_prime_vertex(g, s, q, h, i, stats):
    m, t = divmod(g.n, q)
    ell = m - s[i][i].bit_count()
    assert ell >= 0 and -h[i][i] == t - 1 + q*ell
    j, k = (j for j in range(3) if j != i)
    incident = [(x, y) for x, y in ((i, j), (j, i), (i, k), (k, i)) if h[x][y] > 0]
    if len(incident) == 2:
        kind = int(incident[0] == incident[1][::-1])
    else:
        kind = len(incident) - 1
    limit = gr_prime_bound(q, t, ell, kind)
    extra = sum(s[x][y].bit_count() - m - 1 for x, y in incident)
    if limit is None:
        assert extra == 0
        assert g.mul(s[i][j], s[j][i]) == g.mul(s[i][k], s[k][i])
        assert min(s[j][k].bit_count(), s[k][j].bit_count()) <= m
        assert gr_quotient(h)[0] <= 0
        stats[20] += 1
    else:
        assert 0 <= extra <= limit
        assert -2*h[i][i] >= sum(max(0, h[x][y] + h[y][x]) for x, y in ((i,j), (i,k)))
        stats[16 + kind] += 1


def gr_cycle_bounds(g, stab, s, q, h, stats, multisets=False):
    if g.abelian:
        for i, j in combinations(range(3), 2):
            if min(h[i][j], h[j][i]) > 0:
                pair = g.mul(s[i][j], s[j][i])
                ell = sum(t == pair for t in g.translate(pair))
                r = (g.n // ell) % q
                assert min(-h[i][i], -h[j][j]) >= max(
                    h[i][j], h[j][i], (r - 1)*ell)
                stats[7] += 1
    # A strongly connected heavy triple has no empty row or column, and conversely.
    if q < 3 or not all(max(row) > 0 for row in (*h, *zip(*h))):
        return
    stats[0] += 1
    if gr_prime(g.n) and q >= 6:
        m, t = divmod(g.n, q)
        for i in range(3):
            gr_prime_vertex(g, s, q, h, i, stats)
            other = [j for j in range(3) if i != j]
            if not all(min(h[i][j], h[j][i]) > 0 for j in other):
                continue
            j, k = other
            complete = min(h[j][k], h[k][j]) > 0
            large = any(g.mul(s[i][u], s[u][i]).bit_count() >= 2*m + 2
                        for u in other)
            if complete or -h[i][i] >= 2*(q-t) or large:
                assert -2*h[i][i] >= sum(h[i][u] + h[u][i] for u in other)
                stats[13] += complete
                stats[14] += not complete
                stats[15] += large
    lower = []
    for i in range(3):
        a = s[i][i].bit_count()
        delta = -h[i][i]
        paths = list(s[i])
        closed = paths[i]
        gain = []
        for k in (2, 3):
            new = [0, 0, 0]
            for x, row in zip(paths, s):
                for j, mask in enumerate(row):
                    new[j] |= g.mul(x, mask)
            paths = new
            closed |= paths[i]
            assert not (closed & stab[i])
            gain.append(closed.bit_count() - k*a)
        assert min(gain) >= 0
        value = max(u*gain[0] + v*gain[1] for v in range(q//3 + 1)
                    for u in range((q - 3*v)//2 + 1))
        assert value <= delta
        stats[1] += 1
        bound = 2 * value
        for j in range(3):
            if j == i or h[i][j] <= 0:
                continue
            for k in (2, 3):
                route = (i, j, i) if k == 2 else (i, j, 3-i-j, i)
                if any(h[x][y] <= 0 for x, y in zip(route, route[1:])):
                    continue
                if k == 2:
                    bound = max(bound, h[i][j] + h[j][i])
                edges = [s[x][y] for x, y in zip(route, route[1:])]
                pset = edges[0]
                for edge in edges[1:]:
                    pset = g.mul(pset, edge)
                assert not (pset & stab[i])
                period = 1
                if g.abelian:
                    period = sum(z == pset for z in g.translate(pset))
                assert g.n % period == pset.bit_count() % period == 0
                n = g.n // period
                p = pset.bit_count() // period
                m = n // q
                if g.abelian:
                    assert p >= k*m + 1
                    assert max(x.bit_count() for x in edges) <= period * (p - (k-1)*m)
                    stats[k] += 1
                if q > k:
                    slope = (n - 1 - p) // (q - k)
                    slope_bound = (q // k) * period * (p - k * slope)
                    assert delta >= slope_bound
                    bound = max(bound, 2 * slope_bound)
                    stats[4] += 1
                    if p >= k*m + 1 and slope <= m:
                        assert delta >= (q // k) * period * (p - k*m)
                        stats[5] += 1
        assert 0 <= bound <= 2*delta
        lower.append(bound)
    upper = tuple(tuple(-lower[i] if i == j else 2*h[i][j] for j in range(3))
                  for i in range(3))
    upper_value = gr_value(upper)
    exact = gr_quotient(h)[0]
    assert 2*exact <= upper_value
    if upper_value <= 0:
        stats[8] += 1
        assert exact <= 0
    if upper_value == 0:
        stats[9] += 1
        stats[10] += exact == 0
        if gr_forced_null(upper) and gr_forced_null(tuple(zip(*upper))):
            stats[11] += 1
            changed = any(-2*h[i][i] > lower[i] for i in range(3))
            assert (exact < 0) == changed
            stats[12] += changed
    if multisets and g.abelian:
        gr_connected(g, s, q, stats)


def gr_connected(g, s, q, stats):
    # With three colors, a multiset of cycles is connected iff its
    # non-isolated union has no split. Cycle supports are masks of colors.
    cycles = []
    for route in ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2), (0, 2, 1)):
        edges = [s[i][j] for i, j in zip(route, route[1:] + route[:1])]
        if all(edges):
            cycles.append((sum(1 << i for i in route), edges))

    def visit(start, length, used, joined, current, factors):
        if length and (used.bit_count() == 1 or joined == used):
            assert not (current & 1)
            period = sum(1 << i for i, u in enumerate(g.translate(current)) if u == current)
            l = period.bit_count()
            assert current.bit_count() >= l + sum(g.mul(x, period).bit_count() - l
                                                   for x in factors)
            stats[6] += 1
        for j in range(start, len(cycles)):
            support, edges = cycles[j]
            if length + len(edges) > q:
                continue
            nxt = current
            for x in edges:
                nxt = g.mul(nxt, x)
            visit(j, length + len(edges), used | support,
                  joined | (support if len(edges) > 1 else 0), nxt, factors + edges)

    visit(0, 0, 0, 0, 1, [])


def gr_masks(g, stab, independent, stats):
    assert all(u in g.subs() for u in stab)
    st = tuple(u.bit_count() for u in stab)
    nvert = sum(g.n // x for x in st)
    diag = [(0,) if independent else gr_options(g, u, u, True) for u in stab]
    cross = [gr_options(g, x, y, False) for x, y in combinations(stab, 2)]
    models = direct = tests = tight = triangles = stars = complete = 0
    observed = set()
    for a, b, c, (d, e), (f, t), (u, v) in product(*diag, *cross):
        s = ((a, d, f), (e, b, u), (t, v, c))
        limit = g.limit(stab, s, nvert)
        assert limit >= 2
        if models % 97 == 0:
            assert limit == g.graph_limit(stab, s, nvert)
            direct += 1
        models += 1
        counts = tuple(tuple(x.bit_count() for x in row) for row in s)
        for q in range(2, limit + 1):
            h = gr_signed(g.n, st, counts, q)
            observed.add(h)
            gr_cycle_bounds(g, stab, s, q, h, stats, True)
            value, tri, star, comp = gr_quotient(h)
            tests += 1
            tight += value == 0
            triangles += tri
            stars += star
            complete += comp
    return models, direct, tests, len(observed), tight, triangles, stars, complete


def gr_interval(q, d, fibre, kind, direct, stats):
    # Split a free cyclic interval by residue mod 3. At residue i its
    # shift in C_m is (i + step)//3, with the fibre coordinate independent.
    m = (q*d + 3) // 3
    k = len(fibre)
    if k == 1:
        g = gr_Action(gr_cyclic(m))
    else:
        def mul(x, y):
            return ((x[0] + y[0]) % m, fibre[x[1]][y[1]])
        g = gr_Action(gr_table(list(product(range(m), range(k))), mul))
    full = (1 << k) - 1
    if kind == 'nonabelian':
        x, y = next((x, y) for x, y in combinations(range(k), 2)
                    if fibre[x][y] != fibre[y][x])
        l = next(l for l in gr_Action(fibre).subs() if 1 < l < full)
        stab = (1, 1, l)
    elif kind in ('unequal', 'loose'):
        assert k == q + 1
        stab = (full, full, 1)
    else:
        assert kind == 'cyclic' and k == 1
        stab = (1, 1, 1)
    s = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for step in range(1, d + 1):
            shift, j = divmod(i + step, 3)
            mask = full
            if kind == 'nonabelian' and i == j and i < 2:
                mask = 1 << (x if i == 0 else y)
            s[i][j] |= mask << (k * (shift % m))
    if kind == 'unequal':
        s[2][2] |= 2
    if kind == 'nonabelian':
        assert g.mul(s[0][0], s[1][1]) != g.mul(s[1][1], s[0][0])
    for i, j in product(range(3), repeat=2):
        assert g.mul(stab[i], g.mul(s[i][j], stab[j])) == s[i][j]
    assert g.limit(stab, s, q) == q
    if direct:
        assert g.graph_limit(stab, s, q) == q
    h = gr_signed(g.n, tuple(z.bit_count() for z in stab),
                  tuple(tuple(z.bit_count() for z in row) for row in s), q)
    gr_cycle_bounds(g, stab, s, q, h, stats)
    val, tri, star, comp = gr_quotient(h)
    if kind == 'loose':
        assert val < 0
    elif kind != 'nonabelian':
        assert val == Fraction(k * (q*d + 1 - 3*m), 3)
    if q * ((d + 2) // 3) > m:
        assert (tri and not star) if d % 3 == 1 else (star and comp)
    return val == 0, tri, star, comp


def gr_prime_cases(stats):
    # Complete and leaf-thinned interval actions, plus unequal heavy spokes
    # with a two-factor product of 2m+2 elements.
    total = direct = 0
    for q in range(6, 26):
        for m in range(4):
            d = 3*m + 2
            for n in range((q*d + 3)//3, q*(m + 1)):
                if not gr_prime(n):
                    continue
                g = gr_Action(gr_cyclic(n))
                s = [[0] * 3 for _ in range(3)]
                for i in range(3):
                    for step in range(1, d + 1):
                        z, j = divmod(i+step, 3)
                        s[i][j] |= 1 << z
                for thin in (False, True):
                    if thin:
                        s[1][2] &= s[1][2] - 1
                    assert g.limit((1, 1, 1), s, q) == q
                    if total % 13 == 0:
                        assert g.graph_limit((1, 1, 1), s, q) == q
                        direct += 1
                    h = gr_signed(n, (1, 1, 1),
                                  [[z.bit_count() for z in row] for row in s], q)
                    _, _, star, comp = gr_quotient(h)
                    assert star and comp != thin
                    gr_cycle_bounds(g, (1, 1, 1), s, q, h, stats)
                    total += 1
        if q % 2:
            for m in (1, 3):
                n = q*(m+1) - 1
                if not gr_prime(n):
                    continue
                g = gr_Action(gr_cyclic(n))
                x, y = (1 << (m+1)) - 1, (1 << (m+3)) - 2
                s = ((0, x, x), (y, 0, 0), (y, 0, 0))
                assert g.mul(x, y).bit_count() == 2*m + 2
                assert g.limit((1, 1, 1), s, q) == q
                assert g.graph_limit((1, 1, 1), s, q) == q
                direct += 1
                h = gr_signed(n, (1, 1, 1),
                              [[z.bit_count() for z in row] for row in s], q)
                assert gr_quotient(h)[2]
                gr_cycle_bounds(g, (1, 1, 1), s, q, h, stats)
                total += 1
    # Realize the residual prime star with the two leaf labels [1,m].
    for q in range(6, 26):
        for m in range(1, 4):
            for t in range(q//2 + 1, 2*q//3 + 1):
                n = q*m + t
                if not gr_prime(n):
                    continue
                g = gr_Action(gr_cyclic(n))
                x = (1 << (m+1)) - 1
                a, y = x - 1, x << 1
                s = ((a, x, x), (y, a, a), (y, a, a))
                assert g.limit((1, 1, 1), s, q) == q
                h = gr_signed(n, (1, 1, 1),
                              [[z.bit_count() for z in row] for row in s], q)
                assert gr_quotient(h)[2]
                gr_cycle_bounds(g, (1, 1, 1), s, q, h, stats)
                total += 1
    return total, direct


def gr_checks():
    groups = gr_groups()
    assert not any(gr_Action(groups[name]).abelian for name in ('S3', 'D8', 'Q8', 'A4'))
    pairs = []
    for name, table in groups.items():
        pairs.append(gr_extraction(gr_Action(table)))
    print('Products (representatives, ordered proper pairs, deficiency > 1):',
          dict(zip(groups, pairs)), 'total', tuple(map(sum, zip(*pairs))))

    # Subgroups chosen by the cycle or word descriptions in gr_groups.
    choices = {'S3': (1, 3, 5), 'D8': (1, 3, 85), 'Q8': (1, 51, 85),
               'A4': (9, 7, 81), 'C2': (1, 1, 1), 'C3': (1, 1, 1)}
    stats = [0] * 21
    cases = [gr_masks(gr_Action(groups[name]), stab, name == 'C3', stats)
             for name, stab in choices.items()]
    print('Actions (masks, explicit graphs, cutoff tests, distinct matrices within',
          'action, tight, triangle, star, six heavy):',
          dict(zip(choices, cases)), 'sums', tuple(map(sum, zip(*cases))))
    lifts = []
    direct = 0
    for q in range(2, 16):
        for d in (1, 2, 4, 5, 7, 8):
            explicit = q <= 8
            lifts.append(gr_interval(q, d, gr_cyclic(1), 'cyclic', explicit, stats))
            direct += explicit
            if q <= 10 and (q*d + 1) % 3 == 0:
                explicit = q <= 6
                lifts.append(gr_interval(q, d, gr_cyclic(q + 1), 'unequal', explicit, stats))
                direct += explicit
                lifts.append(gr_interval(q, d, gr_cyclic(q + 1), 'loose', explicit, stats))
                direct += explicit
        for d in (4, 5):
            for name in ('S3', 'D8', 'Q8', 'A4'):
                explicit = q <= 5
                lifts.append(gr_interval(q, d, groups[name], 'nonabelian', explicit, stats))
                direct += explicit
    print('Interval actions (models, explicit graphs, tight, triangle, star, six heavy):',
          (len(lifts), direct, *map(sum, zip(*lifts))))
    print('Additional prime actions (models, explicit graphs):', gr_prime_cases(stats))
    print('Prime centers (six heavy, other stars, enlarged product):', tuple(stats[13:16]))
    gr_prime_arithmetic()
    print('Prime vertices (same arithmetic order):', tuple(stats[16:]))
    print('Growth (strong heavy cases, rooted unions, Abelian pairs, Abelian triangles,',
          'slope bounds, eligible above-threshold bounds, connected multisets):',
          tuple(stats[:7]))
    print('All Abelian mutual heavy pairs:', stats[7])
    print('Upper tests (passing, tight, both tight, forced positive laws at bound,',
          'forced strict after tightening):', tuple(stats[8:13]))
    gr_quotient.cache_clear()
# Section 4.3. Nonnegative Euler multiplicities and exact Smith counts.
from fractions import Fraction as ar_F
from itertools import combinations as ar_choose, product as ar_product
from math import factorial as ar_fact, prod as ar_prod, gcd as ar_gcd


def ar_smith(rows):
    """Smith factors by elementary Euclidean row and column operations."""
    M = [list(r) for r in rows]
    factors = []
    while M and M[0]:
        z = next(((i, j) for i, r in enumerate(M) for j, a in enumerate(r) if a), None)
        if z is None:
            break
        i, j = z
        M[0], M[i] = M[i], M[0]
        for r in M:
            r[0], r[j] = r[j], r[0]
        while True:
            a = M[0][0]
            for i, r in enumerate(M[1:], 1):
                if r[0]:
                    d = r[0]//a
                    M[i] = [b-d*c for b, c in zip(r, M[0])]
                    if M[i][0]:
                        M[0], M[i] = M[i], M[0]
                    break
            else:
                for j, b in enumerate(M[0][1:], 1):
                    if b:
                        d = b//a
                        for r in M:
                            r[j] -= d*r[0]
                        if M[0][j]:
                            for r in M:
                                r[0], r[j] = r[j], r[0]
                        break
                else:
                    r = next((r for r in M[1:] if any(b % a for b in r)), None)
                    if r is None:
                        break
                    M[0] = [b+c for b, c in zip(M[0], r)]
        factors.append(abs(M[0][0]))
        M = [r[1:] for r in M[1:]]
    assert all(b % a == 0 for a, b in zip(factors, factors[1:]))
    return factors


def ar_rows(positions, q):
    p = len(positions)
    for i, j in ar_choose(range(p), 2):
        if positions[i] == positions[j]:
            yield tuple((t == i)-(t == j) for t in range(p))

    def short(prefix, remaining):
        if len(prefix) == p:
            if remaining < q:
                yield prefix
        else:
            for a in range(remaining+1):
                yield from short(prefix + (a,), remaining-a)

    for h in short((), q):
        delta = [0]*3
        edges = []
        for (x, y), a in zip(positions, h):
            if a:
                delta[x] += a
                delta[y] -= a
                edges.append({x, y})
        if any(delta):
            continue
        comp = set(edges[0])
        for _ in range(3):
            for e in edges:
                if comp & e:
                    comp.update(e)
        if all(e <= comp for e in edges):
            yield h


def ar_count(moduli, sizes, q, gauge=False):
    slots = [e for e, a in sizes.items() for _ in range(a)]
    rows = tuple(ar_rows(slots, q))
    p = len(slots)
    factor = 1
    if gauge:
        tree = {}
        for i, (x, y) in enumerate(slots):
            if x != y:
                tree.setdefault(tuple(sorted((x, y))), i)
        assert len(tree) >= 2
        drop = tuple(tree.values())[:2]
        rows = tuple(tuple(a for t, a in enumerate(r) if t not in drop) for r in rows)
        p -= 2
        factor = ar_prod(moduli)**2
    labelled = 0
    for b in range(len(rows)+1):
        for subset in ar_choose(rows, b):
            factors = ar_smith(subset)
            labelled += (-1)**b * ar_prod(
                m**(p-len(factors))*ar_prod(ar_gcd(m, a) for a in factors)
                for m in moduli)
    labelled *= factor
    den = ar_prod(ar_fact(a) for a in sizes.values())
    assert labelled >= 0 and labelled % den == 0
    return labelled//den


def ar_free(add, blocks, q):
    for i in range(3):
        frontier = {(i, 0)}
        for _ in range(q):
            frontier = {(j, add[x][z]) for h, x in frontier
                        for j, mask in blocks[h] for z in mask}
            if (i, 0) in frontier:
                return False
            if not frontier:
                break
    return True


def ar_direct(moduli, sizes, q):
    points = list(ar_product(*(range(n) for n in moduli)))
    ix = {x: i for i, x in enumerate(points)}
    add = [[ix[tuple((a+b) % m for a, b, m in zip(x, y, moduli))]
            for y in points] for x in points]
    good = seen = 0
    for assignment in ar_product(*(ar_choose(range(len(points)), a) for a in sizes.values())):
        blocks = [[], [], []]
        for (i, j), mask in zip(sizes, assignment):
            blocks[i].append((j, mask))
        good += ar_free(add, blocks, q)
        seen += 1
    return good, seen


def ar_lift(q):
    # G = C_(6c), c = q+1. All base masks project to step one mod c.
    c = q+1
    n = 6*c
    H = [set(range(0, n, d)) for d in (n, n//2, n//3)]
    base = set(range(1, n, c))
    for L in H:
        assert {(x+y) % n for x in base for y in L} == base
        assert all(j % c != 0 for j in range(1, q+1))
    cross = {c*x+y for x in base for y in range(c)}
    blocks = [[], [], []]
    for i, L in enumerate(H):
        for j in range(3):
            lifted = cross if i != j else cross | {c*x+1 for x in L}
            blocks[i].append((j, lifted))
            old = ar_F(q*len(base) + (i == j)*len(L), n)
            new = ar_F(q*len(lifted) + (i == j), n*c)
            assert old-new == ar_F((i == j)*(len(L)-1), n*c)
    add = [[((x//c + y//c) % n)*c + (x+y) % c for y in range(n*c)] for x in range(n*c)]
    assert ar_free(add, blocks, q)


def ar_checks():
    samples = seen = positive = 0
    types = [
        {(0, 0): 2},
        {(0, 0): 1, (1, 1): 1, (2, 2): 1},
        {(0, 0): 1, (0, 1): 1, (1, 0): 1},
        {(0, 1): 2, (1, 2): 1, (2, 0): 1},
        {(0, 1): 1, (1, 0): 1, (0, 2): 1, (2, 0): 1},
    ]
    tests = [(ds, spec, q) for ds in ((4,), (5,), (2, 2), (2, 3), (2, 4))
             for spec in types for q in range(2, 5)]
    tests += [((7,), {(0, 1): 2, (1, 2): 2, (2, 0): 2}, 5),
              ((5,), {(0, 1): 2, (1, 0): 2, (0, 2): 2, (2, 0): 2}, 3)]
    for ds, spec, q in tests:
        expected, total = ar_direct(ds, spec, q)
        assert ar_count(ds, spec, q) == expected
        if len({tuple(sorted(e)) for e in spec if e[0] != e[1]}) >= 2:
            assert ar_count(ds, spec, q, True) == expected
        samples += 1
        positive += expected
        seen += total
    for q in range(2, 8):
        ar_lift(q)
    print("Abelian residue:", samples, "Smith counts,", seen, "mask tuples,",
          positive, "free,", 6, "stabilizer lifts")
def os_checks():
    """Cyclic center. Direct enumeration of small spokes and family tests."""
    from itertools import combinations

    def subset_sum(u, v, n):
        return {(a + b) % n for a in u for b in v}

    def cost_free(n, q, f, p, c):
        # Reachable by positive sums of cost exactly j.
        levels = [{0}]
        for j in range(1, q+1):
            layer = set()
            for i, row in enumerate((f, p, c), 1):
                if i <= j:
                    layer.update(subset_sum(levels[j-i], row, n))
            if 0 in layer:
                return False
            levels.append(layer)
        return True

    candidates = legal = leaf = families = complete = tight = 0
    for q in range(2, 21):
        for m in range(1, 5):
            for t in range(1, q):
                n, d, x = q*m+t, t-1, q-t
                f, p = set(range(1, m+1)), set(range(1, 2*m+2))
                if q <= 10 and m <= 2:
                    # Normalize 0 in first spoke. Completion forces pair
                    # sums into the displayed interval before enumeration.
                    region = set(range(1, 2*m+t))
                    for y in combinations(sorted(region), m+1):
                        available = set.intersection(*({(z-a) % n for z in region}
                                                        for a in y)) - {0}
                        for v in combinations(sorted(available), m):
                            s = subset_sum((0, *v), y, n)
                            candidates += 1
                            if not cost_free(n, q, f, s, ()):
                                continue
                            legal += 1
                            assert s == p and d >= x
                            assert any({(a+j) % n for j in range(m+1)}
                                       == set(y) for a in y)
                if d < x:
                    continue
                if q <= 12:
                    for v in range(n):
                        c = {(1+v+j) % n for j in range(2*m+1)}
                        leaf += 1
                        if cost_free(n, q, f, p, c):
                            assert v <= m+t-2 and (3*t > 2*q or v <= m)
                # Genuine three-orbit actions. Every closed color word is
                # a sum of loops, pair cycles and triangles. Check even the
                # enlarged model allowing arbitrary concatenations of these.
                high = 3*t > 2*q
                for mode in range(1 + high):
                    a, b = set(range(m+1)), set(range(1, m+2))
                    w = set(range(1, m+1+mode))
                    pp = subset_sum(a, b, n) | subset_sum(a, w, n)
                    cc = subset_sum(subset_sum(a, a, n), b, n)
                    cc.update(subset_sum(subset_sum(a, w, n), b, n))
                    assert cost_free(n, q, f, pp, cc)
                    families += 1
                    complete += mode
                    h = ((-d, x, x), (x, -d, x), (x, q*len(w)-n, -d))
                    value = gr_value(h)
                    assert value <= 0 and (value == 0) == (d == (1+mode)*x)
                    tight += value == 0
    print('Cyclic center (normalized candidates, free, leaf probes, actions,',
          'six heavy, tight):', (candidates, legal, leaf, families, complete, tight))

# Section 8. All assertions concern integer graphs, with tail rows.
from itertools import product as bl_product
from collections import Counter as bl_counter


def bl_rotations(w):
    return [w[j:] + w[:j] for j in range(len(w))]


def bl_single(w, k, L, mate):
    q = len(w)
    m = q * L
    rows = [set() for unused in range(k*m)]
    for i in range(k):
        steps = [1, 2, *range(4, i+5), L-1]
        for a in range(m):
            rows[i*m+a].update(i*m+(a+s) % m for s in steps)
            rows[i*m+a].update(j*m+(a+L-2) % m for j in range(k) if j != i)
    for p, (i, j) in enumerate(zip(w, w[1:] + w[:1])):
        e = 1 if i == j else 2
        a = p*L + (3 if mate and i == j else 0)
        b = j*m + (a+L-e) % m
        c = j*m + (a+L) % m
        x, y = i*m+a, i*m+a+e
        rows[x].remove(b)
        rows[y].remove(c)
        rows[x].add(c)
        rows[y].add(b)
    return rows, m


def bl_heavy(u, v, C, mate):
    t = u+v+1
    m = t*C
    rows = [set() for unused in range(2*m)]

    def vertex(p, a):
        return (p % 2)*m + (p//2 % t)*C + a % C

    for p in range(2*t):
        length = (u, v)[p % 2]
        z = u+1 if p % 2 and mate else 0
        for a in range(C):
            r = rows[vertex(p, a)]
            r.update(vertex(p+1, b) for b in range(C) if b != (a+1) % C)
            r.add(vertex(p+2*((a-z) % C < length), a+1))
            if p % 2:
                r.add(vertex(p, a+2))
    return rows, m


def bl_prime(out, inc):
    # The least module containing x,y is closed by adjoining vertices
    # distinguishing x from any current member. First prove this for x=0.
    n = len(out)
    full = (1 << n)-1
    for x in range(n):
        for y in range(x+1, n):
            seen = (1 << x) | (1 << y)
            todo = 1 << y
            while todo and seen != full and (not x or not (seen & 1)):
                b = todo & -todo
                z = b.bit_length()-1
                new = ((out[x] ^ out[z]) | (inc[x] ^ inc[z])) & ~seen
                todo = (todo ^ b) | new
                seen |= new
            assert seen == full or (x and seen & 1)


def bl_audit(rows, m, B, w, count, direct):
    n = len(rows)
    k = len(B)
    assert n == k*m and len({sum(r) for r in B}) == k
    rev = [set() for unused in rows]
    for x, r in enumerate(rows):
        for y in r:
            rev[y].add(x)
    assert all(not (rows[x] & rev[x]) for x in range(n))
    for adj in (rows, rev):
        reached, todo = {0}, [0]
        while todo:
            new = adj[todo.pop()] - reached
            reached.update(new)
            todo.extend(new)
        assert len(reached) == n
        for x, r in enumerate(adj):
            c = bl_counter(y//m for y in r)
            assert [c[j] for j in range(k)] == B[x//m]
    assert all(B[i][j] == B[j][i] for i in range(k) for j in range(k))
    out, inc = [[sum(1 << y for y in r) for r in adj] for adj in (rows, rev)]
    assert any((out[x] & out[y]).bit_count() != (inc[x] & inc[y]).bit_count()
               for x in range(n) for y in range(x+1, n))
    if direct:
        bl_prime(out, inc)
    # Build all exact-length Boolean powers and count every *rooted* walk
    # that can close using the remaining steps, without assuming any pattern.
    reach = [[1 << x for x in range(n)], out]
    for _ in range(2, len(w)+1):
        prev = reach[-1]
        new = []
        for r in rows:
            mask = 0
            for y in r:
                mask |= prev[y]
            new.append(mask)
        reach.append(new)
    traces = bl_counter()
    for j in range(1, len(w)+1):
        for x, mask in enumerate(reach[j]):
            target = 1 << x
            if mask & target:
                stack = [(x, ())]
                while stack:
                    a, path = stack.pop()
                    if len(path) == j:
                        assert a == x
                        traces[path] += 1
                    else:
                        tail = reach[j-len(path)-1]
                        for b in rows[a]:
                            if tail[b] & target:
                                stack.append((b, path + (a//m,)))
    assert traces == bl_counter(bl_rotations(w)*count)


def bl_isomorphic(bad, good, m, shifts, C):
    def move(x):
        return x//C*C+(x % C + shifts[x//m]) % C
    for x, r in enumerate(bad):
        i = x//m
        assert {y for y in r if y//m != i} == {y for y in good[x] if y//m != i}
        assert {move(y) for y in r if y//m == i} == {y for y in good[move(x)] if y//m == i}


def bl_checks():
    total = heavy = pairs = 0
    for k in (2, 3):
        B = [[i+4 if i == j else 1 for j in range(k)] for i in range(k)]
        for q in range(2, 7):
            for w in bl_product(range(k), repeat=q):
                mask = {a == b for a, b in zip(w, w[1:]+w[:1])}
                if len(mask) < 2 or w != min(bl_rotations(w)):
                    continue
                L = 16
                bad, m = bl_single(w, k, L, False)
                good, _ = bl_single(w, k, L, True)
                direct = w == (0, 0, 1)
                bl_audit(bad, m, B, w, 1, direct)
                bl_audit(good, m, B, w, 0, direct)
                bl_isomorphic(bad, good, m, [3]*k, m)
                assert all(1+q*sum(row) < k*m for row in B)
                total += 1
                pairs += direct
    for q in range(2, 10):
        C = 2*q+1
        for u in range(1, q-2):
            v = q-2-u
            w = (0,)*(u+1)+(1,)*(v+1)
            bad, m = bl_heavy(u, v, C, False)
            good, _ = bl_heavy(u, v, C, True)
            B = [[1, C-1], [C-1, 2]]
            assert q*(C-1) > m and 1+q*(C+1) < 2*m
            direct = u == 1
            bl_audit(bad, m, B, w, q-1, direct)
            bl_audit(good, m, B, w, 0, direct)
            bl_isomorphic(bad, good, m, [0, u+1], C)
            heavy += 1
            pairs += direct
    print("Blindness:", total, "mixed rotation classes,", heavy,
          "heavy pairs,", 2*pairs, "direct prime checks")


# Sections 5–7. Relations in tail-row, bit-set form.
def mw_union(mask, rows):
    result = 0
    for j in gr_bits(mask):
        result |= rows[j]
    return result


def mw_transpose(rows, width):
    tr = [0]*width
    for i, r in enumerate(rows):
        for j in gr_bits(r):
            tr[j] |= 1 << i
    return tr


def mw_many(rows):
    return sum(x.bit_count() for x in rows)


def mw_blocks(a, b):
    for rows in product(range(1, 1 << b), repeat=a):
        if len({x.bit_count() for x in rows}) == 1:
            if len({x.bit_count() for x in mw_transpose(rows, b)}) == 1:
                yield rows


def mw_ning():
    tests = bind = 0
    blocks = {(a, b): list(mw_blocks(a, b)) for a in (2, 3) for b in (2, 3)}
    for m, l, k in product((2, 3), repeat=3):
        for a, c in product(blocks[m, l], blocks[k, l]):
            gap = min(a[0].bit_count(), c[0].bit_count())
            tr = mw_transpose(c, l)
            choices = [[z for z in range(1 << k) if not z & row] for row in tr]
            for b in product(*choices):
                bc = [mw_union(r, c) for r in b]
                left = sum((r | mw_union(r, bc)).bit_count() for r in a)
                diff = k*left - m*mw_many(b) - k*m*gap
                assert diff >= 0
                bind += diff == 0
                tests += 1
    print("Mixed Ning rectangles (tests, sharp):", tests, bind)


def mw_local():
    # Exhaust all equitable oriented blocks on two shores of size three.
    m = 3
    allrows = [(0,)*m] + list(mw_blocks(m, m))
    internals = [a for a in allrows if all(not row & ((1 << x) | rev)
                 for x, (row, rev) in enumerate(zip(a, mw_transpose(a, m))))]
    models = free = grams = checked = 0
    for f, g, p, t in product(internals, internals, allrows[1:], allrows[1:]):
        if any(u & v for u, v in zip(p, mw_transpose(t, m))):
            continue
        models += 1
        rows = [x | y << m for x, y in (*zip(f, p), *zip(t, g))]
        reach = [[0]*(2*m)]
        for depth in range(1, 2*m+1):
            prev = reach[-1]
            current = [rows[x] | mw_union(prev[x], rows) for x in range(2*m)]
            reach.append(current)
            if any(r & (1 << x) for x, r in enumerate(current)):
                girth = depth
                break
        assert girth >= 3
        density = [[o[0].bit_count() for o in pair] for pair in ((f, p), (t, g))]

        def size(d, i, j):
            return sum(((r >> (j*m)) & 7).bit_count() for r in reach[d][i*m:i*m+m])

        for q in range(2, girth):
            free += 1
            total = density[0][1] + density[1][0]
            for d in range(1, q):
                for i, j in product(range(2), repeat=2):
                    assert size(d, i, j)+size(q-d, j, i) <= m*m - (i == j)*m
                    for k in range(2):
                        lower = min(density[i][j], density[k][j])
                        if lower:
                            assert size(d+2, i, j) >= size(d, j, k) + m*lower
                gain = size(d, 0, 1) + size(d, 1, 0) - total*m
                assert ((q-1-d)//2+2)*total*m + gain <= 2*m*m
                checked += 1
            if q <= 2:
                continue
            for f0, g0, p0, t0 in ((f, g, p, t), (g, f, t, p)):
                v = [[((p0[x] >> y) & 1) for x, y in product(range(m), repeat=2)]]
                for u, w in ((f0, p0), (p0, g0)):
                    v.append([(u[x] & y).bit_count() for x in range(m)
                              for y in mw_transpose(w, m)])
                z = [sum(a) for a in zip(*v)]
                mass = m*p0[0].bit_count()*(1+f0[0].bit_count()+g0[0].bit_count())
                assert sum(z) == mass
                support = sum(a > 0 for a in z)
                assert mass*mass <= support*sum(a*a for a in z)
                assert support + mw_many(t0) <= m*m
                # Rational orthogonalization gives the same projection as Gram inversion.
                basis = []
                for y in v:
                    u = list(map(Fraction, y))
                    for w, norm in basis:
                        slope = sum(a*b for a, b in zip(u, w))/norm
                        u = [a-slope*b for a, b in zip(u, w)]
                    norm = sum(a*a for a in u)
                    if norm:
                        basis.append((u, norm))
                proj = sum(sum(w)**2/norm for w, norm in basis)
                assert Fraction(mass*mass, sum(a*a for a in z)) <= proj <= support
                grams += 1
    print("Equitable two-shore census (models, free cutoffs, budgets, projections):",
          models, free, checked, grams)


def mw_spectral():
    # In the actual symmetric nonnegative off-diagonal case compare the
    # cubic criterion to exact independent game maximization.
    models = tight = 0
    for d, e, f in product(range(1, 6), repeat=3):
        for a, b, c in product(range(1, 5), repeat=3):
            h = ((-d, a, b), (a, -e, c), (b, c, -f))
            gap = d*e*f - f*a*a - e*b*b - d*c*c - 2*a*b*c
            val = gr_value(h)
            assert (gap >= 0) == (val <= 0) and (gap == 0) == (val == 0)
            if not gap:
                z = (e*f-c*c, a*f+b*c, a*c+b*e)
                assert min(z) > 0 and all(sum(x*y for x, y in zip(z, row)) == 0
                                          for row in h)
                tight += 1
            models += 1
    print("Symmetric three-color spectral tests (models, tight):", models, tight)


def mw_formal():
    explicit = 0
    for q in range(3, 201):
        a = 2*q*q+q-2
        p, m = q-1, (q-1)*(a+1)
        r = 2*q*q-3*q
        s = r-4
        d, f = m-1-q*r, m-1-q*s
        assert s > 0 and min(d, f) > 0 and 2*p > q
        assert (q*a-m)**2-d*f == 1 and 2*m % q == 2 and q*a > m
        assert r >= 2*p and (q//2+1)*a < m
        if q > 10:
            continue
        # Translation symmetry. One internal row convolved with P and tested
        # against the reverse predecessors of the root gives trace/m.
        fp = [0]*m
        for x in range(1, r+1):
            for y in range(x % p, m, p):
                if x != y:
                    fp[y] += 1
        assert min(fp) > 0
        tr = m*sum(fp[y] for y in range(p-1, m, p) if y != m-1)
        assert tr >= m*((r+1)//p)*(a-1) > 0
        assert tr == m*((r+1)//p)*(a-1)  # the two forbidden labels are distinct
        # Cross walks advance one residue per pair, internals advance at most r.
        assert all((u % p) != 0 for u in range(1, q//2+1))
        assert q*r < m
        explicit += 1
    print("P71 (44) (arithmetic, explicit FP and mixed traces):", 198, explicit)


def mw_add_interval(rows, start, width, degree):
    for x in range(width):
        rows[start+x] |= sum(1 << (start+(x+d) % width) for d in range(1, degree+1))


def mw_family(q, L, split):
    h = q//2+1
    M, C = q+h, 4*q*L+1
    widths = [C, 4*C]*M
    n = 5*C*M
    starts = [0]
    for w in widths:
        starts.append(starts[-1]+w)
    masks = [((1 << w)-1) << a for a, w in zip(starts, widths)]
    shores = [sum(masks[j::2]) for j in range(2)]
    rows = [0]*n
    outlabels, inlabels = [], []
    for p, w in enumerate(widths):
        a = starts[p]
        if p % 2:
            mw_add_interval(rows, a, w, 16*L)
            labels = [divmod(x, 4) for x in range(w)]
            labels[0], labels[8*q*L] = labels[8*q*L], labels[0]
        else:
            if split:
                mw_add_interval(rows, a, q+1, 1)
                mw_add_interval(rows, a+q+1, C-q-1, 1)
            else:
                mw_add_interval(rows, a, C, 4*L)
            labels = [(x, 0) for x in range(C)]
        outlabels.append([x for x, t in labels])
        inlabels.append([(x+t) % C for x, t in labels])
    for p, w in enumerate(widths):
        for delta in (1, 2, 3):
            target = (p+delta) % (2*M)
            excluded = [0]*C
            if delta != 2:
                for index, y in enumerate(inlabels[target]):
                    excluded[y] |= 1 << (starts[target]+index)
            for index, x in enumerate(outlabels[p]):
                rows[starts[p]+index] |= masks[target] ^ excluded[x]
    rev = mw_transpose(rows, n)
    r = C+(1 if split else 4*L)
    s = 4*C+16*L
    block = ((r, 8*(C-1)), (2*(C-1), s))
    assert len(set(map(sum, block))) == 2
    for p, w in enumerate(widths):
        for z in range(starts[p], starts[p+1]):
            for adj in (rows, rev):
                assert tuple((adj[z] & a).bit_count() for a in shores) == block[p % 2]
            assert not ((rows[z] | (1 << z)) & rev[z]) and not (rows[z] >> z & 1)
        # Labels distinguish all vertices in a position. Check the projection
        # argument, including complete distance-two joins, on the actual rows.
        assert len(set(zip(outlabels[p], inlabels[p]))) == w
        for z in range(starts[p], starts[p+1]):
            outside = rows[z] & ~masks[p]
            j = (p+2) % (2*M)
            assert outside & masks[j] == masks[j]
            assert {d for d in range(2*M) if outside & masks[d]} == {
                (p+a) % (2*M) for a in (1, 2, 3)}
    outer = [sum(1 << ((p+d) % (2*M)) for d in (1, 2, 3)) for p in range(2*M)]
    bl_prime(outer, mw_transpose(outer, 2*M))
    # All roots up to rotation by a pair of positions.
    for i in range(2):
        target = shores[1-i]
        paired = sum(masks[(i+2*j) % (2*M)] for j in (1, 2, 3))
        for root in range(starts[i], starts[i+1]):
            assert mw_union(rows[root] & target, rows) & shores[i] == paired
            reached = 0
            frontier = 1 << root
            for _ in range(q):
                new = mw_union(frontier, rows)
                assert not (new & (1 << root))
                frontier = new & ~reached
                reached |= new
                if _ == q-2:
                    assert (reached & target).bit_count()*M == (M-2)*target.bit_count()
    full = (1 << n)-1
    for rel in (rows, rev):
        seen = frontier = 1
        while frontier:
            frontier = mw_union(frontier, rel) & ~seen
            seen |= frontier
        assert seen == full
    # Nontransitivity via induced arc counts at the first two U predecessors.
    counts = []
    for u in (0, 1):
        mask = rev[u] & shores[1]
        counts.append(sum((rows[x] & mask).bit_count() for x in gr_bits(mask)))
    assert counts[1] - counts[0] == 6
    x, y = C+4, C+5
    assert (rows[x] & rows[y]).bit_count() - (rev[x] & rev[y]).bit_count() == 2
    if split:
        assert (rows[0] & masks[0]) == 2
        a = 1
        for _ in range(q+1):
            a = mw_union(a, rows) & masks[0]
        assert a == 1
    else:
        # Independent cyclic rotations inside a position commute with its
        # internal adjacency. Two-step return rows were checked above.
        for i in (0, 1):
            w, off = widths[i], starts[i]
            base = (rows[off] & masks[i]) >> off
            for j in range(w):
                assert rows[off+j] & masks[i] == (
                    ((base << j) | (base >> (w-j))) & ((1 << w)-1)) << off
    d = Fraction(M*C-1-q*r, M*C)
    f = Fraction(4*M*C-1-q*s, 4*M*C)
    ex = Fraction(2*q*(C-1), M*C)-1
    assert 0 < ex < Fraction(2*q, M)-1
    assert ex < min(d, f) and Fraction(2*q, M)-1 <= min(d, f)
    assert d*f < Fraction(q-h, h)**2 and 4*ex > d
    assert 1+q*sum(block[0]) > n > 1+q*sum(block[1])
    return n


def mw_equalities():
    tests = 0
    for q in range(3, 80, 2):
        for j, k1, k2 in product(range(4), range(3), range(3)):
            const = q*j+(q+1)//2
            u = Fraction(q*(j+1), const)-1
            assert u > 0
            for k in (k1, k2):
                c = 1+q*k
                assert Fraction(1+q*(j*c+k), const*c)-1 == -u
                assert q*(2*j+1) < 2*const and q*k < c
            tests += 1
    print("Heavy equality data:", tests)




def mw_multi(q, k, scale=1):
    p = q-1
    C = 4*q*scale+1
    mult = (1, 4) if k == 2 else (1, 2, 4)
    lengths = [1]*(k-1)+[p-k+1]
    typ = [min(z % p, k-1) for z in range(p*p)]
    starts, ends, omit_in, omit_out = [], [], [], []
    size = 0
    for i in typ:
        b = mult[i]
        starts.append(size)
        labels = [divmod(x, b) for x in range(C*b)]
        if b == 4:
            labels[0], labels[8*q*scale] = labels[8*q*scale], labels[0]
        assert len({(x, (x+t) % C) for x, t in labels}) == C*b
        incoming = [0]*C
        outgoing = [0]*C
        for j, (x, t) in enumerate(labels):
            outgoing[x] |= 1 << (size+j)
            incoming[(x+t) % C] |= 1 << (size+j)
        assert all(z.bit_count() == b for z in incoming+outgoing)
        omit_in.append(incoming)
        omit_out.append(outgoing)
        size += C*b
        ends.append(size)
    pos = [(1 << y) - (1 << x) for x, y in zip(starts, ends)]
    cells = [sum(z for z, j in zip(pos, typ) if i == j) for i in range(k)]
    adj, rev = [0]*size, [0]*size
    m = list(map(int.bit_count, cells))
    assert m == [p*l*b*C for l, b in zip(lengths, mult)]
    block = [[(lengths[i]-1)*b*C+4*scale*b if i == j else lengths[j]*b*(C-1)
              for j, b in enumerate(mult)] for i in range(k)]
    outer = []
    for z, i in enumerate(typ):
        a, b = starts[z], mult[i]
        mw_add_interval(adj, a, C*b, 4*scale*b)
        for x in range(a, ends[z]):
            for y in gr_bits(adj[x]):
                rev[y] |= 1 << x
        successors = [(z+j) % (p*p) for j in range(1, p)]
        outer.append(sum(1 << j for j in successors))
        for y in successors:
            for label in range(C):
                out, inc = omit_out[z][label], omit_in[y][label]
                removed_in = inc if i != typ[y] else 0
                removed_out = out if i != typ[y] else 0
                for x in gr_bits(out):
                    adj[x] |= pos[y] ^ removed_in
                for x in gr_bits(inc):
                    rev[x] |= pos[z] ^ removed_out
    bl_prime(outer, mw_transpose(outer, p*p))
    assert len(set(map(sum, block))) == k
    for z, i in enumerate(typ):
        for x in range(starts[z], ends[z]):
            assert not adj[x] & rev[x]
            for rows in (adj, rev):
                assert [(rows[x] & cell).bit_count() for cell in cells] == block[i]
            for y in gr_bits(outer[z]):
                assert 2*(adj[x] & pos[y]).bit_count() > pos[y].bit_count()
            for y in range(1, p):
                source = (z-y) % (p*p)
                assert 2*(rev[x] & pos[source]).bit_count() > pos[source].bit_count()
            # Unit difference realized for every ordered pair through budget two.
            y = (z+1) % (p*p)
            assert (adj[x] | mw_union(adj[x] & pos[z], adj)) & pos[y] == pos[y]
        assert q*4*scale*mult[i] < ends[z]-starts[z]
    assert q*(p-1) < p*p
    # Position BFS plus dense composition checks all roots for the projection.
    for z in range(p*p):
        reached = frontier = 1 << z
        for _ in range(p):
            frontier = mw_union(frontier, outer)
            assert not frontier & (1 << z)
            reached |= frontier
        for j in range(k):
            if j != typ[z]:
                assert sum(typ[y] == j for y in gr_bits(reached)) == (p-1)*lengths[j]
    # Direct vertex searches for first root of each type, and both strong directions.
    for i in range(k):
        root = starts[i]
        seen = frontier = 1 << root
        for step in range(q):
            image = mw_union(frontier, adj)
            assert not image & (1 << root)
            frontier = image & ~seen
            seen |= frontier
            if step == q-2:
                for j in range(k):
                    if i != j:
                        assert p*(seen & cells[j]).bit_count() == (p-1)*m[j]
    for rows in (adj, rev):
        seen = frontier = 1
        while frontier:
            frontier = mw_union(frontier, rows) & ~seen
            seen |= frontier
        assert seen.bit_count() == size
    induced = []
    for x in (0, 1):
        z = rev[x] & cells[-1]
        induced.append(sum((adj[y] & z).bit_count() for y in gr_bits(z)))
    assert induced[1]-induced[0] == 3*lengths[-1]
    x = starts[k-1]+4
    assert (adj[x] & adj[x+1]).bit_count() - (rev[x] & rev[x+1]).bit_count() == sum(mult[:-1])
    h = [[Fraction(q*block[i][j]+(i == j), m[j])-1 for j in range(k)] for i in range(k)]
    assert h == list(map(list, zip(*h)))
    assert all(sum(lengths[i]*r[j] for i, r in enumerate(h)) < 0 for j in range(k))
    assert sum(r[-1] for r in h) > 0 and sum(w*r[0] for w, r in zip(m, h)) > 0
    for i, r in enumerate(h):
        for j, term in enumerate(r):
            assert term <= Fraction(1, p) - Fraction(i == j, lengths[i])
            if i != j:
                assert term == Fraction(C-q, p*C) > 0
    if k == 2:
        assert -h[1][1] < h[0][1]
        assert h[0][0]*h[1][1] < (Fraction(q, q//2+1)-1)**2
    else:
        assert gr_value(h) < 0
    return size


def mw_periods():
    residual = full = enlarged = triangle = two = 0
    for q in range(5, 100):
        r = q//2
        for t in range(q):
            for v in range(8):
                if q % 2 == 0 and (v or t < r+1):
                    continue
                total = q*(2+v)-2*t
                low = max(t-1, r*(1+v))
                if q % 2:
                    low = max(low, r*(q*(1+v)-2*t+2))
                assert q*(v+1)-t <= low
                if not v and r+1 <= t and 3*t < 2*q+1:
                    residual += 1
                else:
                    full += 1
                    assert low >= total
                enlarged += v > 0
            for w in range(1, 10):
                if 3*t >= 2*q + q % 3*w:
                    assert 3*(q//3)*w >= q*(w+2)-3*t
                    triangle += 1
        for j in range(1, 9):
            b = 2*j+1
            M = q*j+r+1
            possible = {0}
            reached = set()
            for _ in range(r if q % 2 else r-1):
                possible = {x+y for x in possible for y in range(1, b+1)}
                reached.update(possible)
            assert reached == set(range(1, M-(j if q % 2 else b)))
            if not q % 2:
                for x, y in product(range(j+1, b+1), repeat=2):
                    assert 1 <= M-x-b-y <= (r-2)*b
                    two += 1
    print("Period comparisons (residual, covered, enlarged, triangle, two shortcuts):",
          residual, full, enlarged, triangle, two)



# Appendix A. Adapted from the Pillar 71 regression suite.
def structural_arithmetic():
    # Exceptional terminal trios in DeVos, Theorem 2.3(3d).
    rows = [
        ((8, 12, 6), (4, 3, 2)),
        ((12, 20, 30), (4, 10, Fraction(3, 2))),
        ((20, 30, 12), (10, 6, Fraction(4, 3))),
        ((20, 12, 30), (4, 6, Fraction(5, 3))),
        ((12, 15, 10), (3, 5, 2)),
        ((6, 15, 10), (3, 5, 2)),
        ((20, 15, 6), (5, 3, 2)),
    ]
    for periods, sizes in rows:
        delta = sum(Fraction(1, u) for u in sizes) - 1
        assert 0 < delta <= min(Fraction(1, u) for u in periods)
        for i in range(3):
            for j in (i, (i + 1) % 3):
                assert Fraction(periods[j], sizes[i]).denominator == 1

    # Type 2. Labels 0,1,2 mean empty, partial, full. The two
    # partial triangles have common edge A[0][0].
    patterns = 0
    for a, b, c, d, e, f, g in product((0, 2), repeat=7):
        A, B, C = ((1, a), (b, c)), ((1, 1), (d, e)), ((1, f), (1, g))
        if a + b + c + d + e + f + g != 8:
            continue
        triangles = [(A[i][j], B[j][k], C[k][i])
                     for i, j, k in product(range(2), repeat=3)]
        if any(min(t) and max(t) == 2 for t in triangles):
            continue
        counts = [sum(z == 2 for row in side for z in row)
                  for side in (A, B, C)]
        assert sorted(counts) == [0, 2, 2]
        patterns += 1
    assert patterns == 3
    # Type 2A in units of |K|. Check the unequal full counts
    # modulo 2[H:K], including every possible pair of remainders.
    residues = 0
    for index in range(2, 65):
        for b1 in range(index):
            for b2 in range(1, index):
                c1, c2 = index - 1 - b1, index - b2
                b, c = b1 + b2, c1 + c2
                assert 0 < b < 2 * index and 0 < c < 2 * index
                assert b + c == 2 * index - 1 and b != c
                residues += 1
    return len(rows), patterns, residues


def main():
    assert __debug__
    print("DeVos cases (rows, patterns, residues):", structural_arithmetic())
    gr_checks()
    ar_checks()
    os_checks()
    mw_ning()
    mw_local()
    mw_spectral()
    mw_formal()
    mw_equalities()
    print("Strong prime examples (cutoff, scale, split, order):",
          [(q, L, split, mw_family(q, L, split))
           for q, L in ((7, 1), (8, 1), (9, 1), (10, 1), (7, 2)) for split in (0, 1)])
    mw_periods()
    print("Both uniform laws fail (cutoff, color count, order):",
          [(q, k, mw_multi(q, k)) for q in (7, 8) for k in (2, 3)])
    bl_checks()
    print("All exact assertions passed.")


if __name__ == "__main__":
    main()

