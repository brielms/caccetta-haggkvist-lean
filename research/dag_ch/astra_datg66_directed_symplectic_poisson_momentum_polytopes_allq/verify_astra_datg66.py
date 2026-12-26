"""Exact finite cross-checks for DATG 66. No file or network inputs."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, gcd


def subsets(n, k):
    return combinations(range(n), k)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def mask(ids):
    return sum(1 << i for i in set(ids))


def graph(n, edges):
    rows = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        rows[i] |= 1 << j
    return rows


def interval(n, d=1):
    return graph(n, ((i, (i + j) % n) for i in range(n)
                     for j in range(1, d + 1)))


def edges(a):
    return ((i, j) for i, row in enumerate(a) for j in bits(row))


def reverse(a):
    return graph(len(a), ((j, i) for i, j in edges(a)))


def matrix(a):
    return [[(row >> j) & 1 for j in range(len(a))] for row in a]


def skew(a):
    b = matrix(a)
    return [[x - b[j][i] for j, x in enumerate(row)] for i, row in enumerate(b)]


def substitute(base, children):
    assert len(base) == len(children)
    blocks, n = [], 0
    for a in children:
        blocks.append(list(range(n, n + len(a))))
        n += len(a)
    rows = []
    for i, a in enumerate(children):
        cross = mask(t for j in bits(base[i]) for t in blocks[j])
        rows.extend(cross | (row << blocks[i][0]) for row in a)
    return rows, blocks


def expand(a, reach):
    out = 0
    for i in bits(reach):
        out |= a[i]
    return out


def check_graph(a, q, prime=False):
    """Exact length reachability and all pair-generated modules."""
    b = reverse(a)
    full = (1 << len(a)) - 1
    for i, row in enumerate(a):
        assert not (row & b[i])
        r = 1 << i
        for _ in range(q):
            r = expand(a, r)
            assert not (r >> i) & 1
    if not prime:
        return
    for d in (a, b):
        seen = 1
        while True:
            nxt = seen | expand(d, seen)
            if seen == nxt:
                break
            seen = nxt
        assert seen == full
    for i in range(len(a)):
        diff = [(a[i] ^ x) | (b[i] ^ y) for x, y in zip(a, b)]
        for j in range(i + 1, len(a)):
            closed = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and closed != full:
                low = todo & -todo
                todo ^= low
                extra = diff[low.bit_length() - 1] & ~closed
                closed |= extra
                todo |= extra
            assert closed == full, (i, j, list(bits(closed)))


def dot(x, y):
    assert len(x) == len(y)
    return sum(a * b for a, b in zip(x, y))


def mv(a, x):
    return [dot(row, x) for row in a]


def tr(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    bt = tr(b)
    return [[dot(row, col) for col in bt] for row in a]


def minor(a, ids):
    return [[a[i][j] for j in ids] for i in ids]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det(a):
    """Bareiss elimination, integer input."""
    n = len(a)
    if not n:
        return 1
    b, sign, last = [list(row) for row in a], 1, 1
    for k in range(n - 1):
        h = next((i for i in range(k, n) if b[i][k]), None)
        if h is None:
            return 0
        if h != k:
            b[k], b[h] = b[h], b[k]
            sign = -sign
        p = b[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = p * b[i][j] - b[i][k] * b[k][j]
                assert num % last == 0
                b[i][j] = num // last
        last = p
    return sign * b[-1][-1]


def pf(a):
    """Alternating elimination with fraction-free two-axis pivots."""
    n = len(a)
    assert n % 2 == 0
    b, last, sign = [row[:] for row in a], 1, 1
    for k in range(0, n, 2):
        h = next((i for i in range(k + 1, n) if b[k][i]), None)
        if h is None:
            return 0
        if h != k + 1:
            j = k + 1
            b[j], b[h] = b[h], b[j]
            for row in b:
                row[j], row[h] = row[h], row[j]
            sign = -sign
        p = b[k][k + 1]
        for i in range(k + 2, n):
            for j in range(i + 1, n):
                num = (p * b[i][j] - b[k][i] * b[k + 1][j]
                       + b[k][j] * b[k + 1][i])
                assert num % last == 0
                b[i][j] = num // last
                b[j][i] = -b[i][j]
        last = p
    return sign * last


def eliminate(a, width):
    b = [list(map(F, row)) for row in a]
    pivots = []
    for j in range(width):
        k = len(pivots)
        t = next((i for i in range(k, len(b)) if b[i][j]), None)
        if t is None:
            continue
        b[k], b[t] = b[t], b[k]
        p = b[k][j]
        b[k] = [v / p for v in b[k]]
        for i, row in enumerate(b):
            if i != k and row[j]:
                b[i] = [v - row[j] * w for v, w in zip(row, b[k])]
        pivots.append(j)
    return b, pivots


def kernel(a):
    n = len(a)
    b, pivots = eliminate(a, n)
    out = []
    for j in range(n):
        if j not in pivots:
            x = [F(i == j) for i in range(n)]
            for k, h in enumerate(pivots):
                x[h] = -b[k][j]
            assert not any(mv(a, x))
            out.append(x)
    return out


def solve(a, y):
    b, piv = eliminate([row + [t] for row, t in zip(a, y)], len(a))
    if len(piv) == len(a):
        return [row[-1] for row in b]
    return None


def projective_law(a):
    basis = kernel(a)
    k = len(basis)
    assert k
    gram = mm(basis, tr(basis))
    return [dot(v, solve(gram, v)) / k for v in tr(basis)]


def loads(a, q, x):
    return [x[i] + q * sum(x[j] for j in bits(row)) for i, row in enumerate(a)]


def velocity_test(a, q, p):
    """Compute the transverse bound, including its inverse metric."""
    s = skew(a)
    n = len(p)
    assert not any(mv(s, p))
    l = [[p[i] * s[i][j] * p[j] for j in range(n)] for i in range(n)]
    h = loads(a, q, p)
    assert h == loads(reverse(a), q, p)
    v = mv(l, h)
    mat = [row + [1] for row in tr(l)] + [[1] * n + [0]]
    radii = []
    for i in range(n):
        sol = solve(mat, [int(j == i) - p[j] for j in range(n)] + [0])
        assert sol[-1] == 0 and sum(sol[:-1]) == 0
        u = sol[:-1]
        assert dot(u, v) == h[i] - dot(p, h)
        radii.append(dot(u, u))
    gap = 1 - dot(p, h)
    return gap >= 0 and gap * gap >= max(radii) * dot(v, v)


def moments_test(vals, strict=False):
    n = len(vals)
    a = F(sum(vals), n)
    e2 = F(sum(x * x for x in vals) + sum(vals) ** 2, n * (n + 1))
    b = e2 - a * a
    assert b >= 0
    assert (max(vals) - a) ** 2 <= (n * n - 1) * b
    gap = 1 - a
    t = gap * gap - (n * n - 1) * b
    return gap > 0 and t > 0 if strict else gap >= 0 and t >= 0


def check_intervals():
    count = minors = 0
    for q in range(2, 10):
        for d in range(1, 6):
            n = q * d + 1
            a = interval(n, d)
            check_graph(a, q)
            s = skew(a)
            k = gcd(n, d + 1)
            assert k == gcd(q - 1, d + 1)
            assert len(kernel(s)) == k
            for j in range(k):
                assert not any(mv(s, [int(i % k == j) for i in range(n)]))
            omit = subsets(n, k) if comb(n, k) <= 300 else [tuple(range(k)), tuple(range(1, k + 1))]
            for drop in omit:
                ids = [i for i in range(n) if i not in drop]
                w = pf(minor(s, ids))
                assert abs(w) == int(len({i % k for i in drop}) == k)
                minors += 1
            # Rotation packing and cover give both inequalities of (21).
            cyc = [(j * d) % n for j in range(q + 1)]
            assert len(set(cyc)) == q + 1
            assert all(a[i] >> j & 1 for i, j in zip(cyc, cyc[1:] + cyc[:1]))
            visits = [0] * n
            for t in range(n):
                for i in cyc:
                    visits[(i + t) % n] += 1
            assert visits == [q + 1] * n
            assert loads(a, q, [F(1, n)] * n) == [1] * n
            count += 1
    print("intervals", count, "complementary minors", minors)


def check_substitution():
    arrow = graph(2, [(0, 1)])
    path = graph(3, [(0, 1), (1, 2)])
    examples = [
        (interval(3), [arrow, interval(3), path]),
        (interval(4), [interval(4), arrow, [0], [0, 0]]),
        (path, [interval(3), [0], arrow]),
        (arrow, [interval(4), interval(4)]),
        (interval(3), [[0], [0], [0]]),
    ]
    cnt = 0
    for base, ch in examples:
        a, blocks = substitute(base, ch)
        check_graph(a, 2)
        s, sb, sc = skew(a), skew(base), list(map(skew, ch))
        ks = list(map(kernel, sc))
        u = [j for j, b in enumerate(ks) if any(sum(x) for x in b)]
        kb = kernel(minor(sb, u))
        k = kernel(s)
        assert len(k) == sum(map(len, ks)) - len(u) + len(kb)
        assert any(sum(x) for x in k) == any(sum(x) for x in kb)
        coeffs = [0] * (len(a) + 1)
        for size in range(0, len(a) + 1, 2):
            for ids in subsets(len(a), size):
                odds, expect = [], 1
                for i, block in enumerate(blocks):
                    t = [j for j, x in enumerate(block) if x in ids]
                    if len(t) % 2:
                        odds.append(i)
                        expect *= sum((-1) ** j * pf(minor(sc[i], t[:j] + t[j + 1:]))
                                      for j in range(len(t)))
                    else:
                        expect *= pf(minor(sc[i], t))
                expect *= pf(minor(sb, odds))
                actual = minor(s, ids)
                assert pf(actual) == expect and det(actual) == expect ** 2
                coeffs[len(a) - size] += expect ** 2
                cnt += 1
        for t in (-2, 1, 3):
            def shift(w):
                return [[t * int(i == j) - x for j, x in enumerate(row)]
                        for i, row in enumerate(w)]
            d = det(shift(s))
            assert d == sum(c * t ** j for j, c in enumerate(coeffs))
            fs = [det(shift(w)) for w in sc]
            cs = [sum(solve(shift(w), [1] * len(w))) for w in sc]
            small = [[F(i == j) - cs[i] * x for j, x in enumerate(row)]
                     for i, row in enumerate(sb)]
            numer = [[int(fs[i] * x) for x in row] for i, row in enumerate(small)]
            assert all(numer[i][j] == fs[i] * x for i, row in enumerate(small)
                       for j, x in enumerate(row))
            assert det(numer) == d
            assert sum(solve(small, cs)) == sum(solve(shift(s), [1] * len(a)))
    print("substitution Pfaffians", cnt, "resolvent evaluations", 3 * len(examples))


def prod(items):
    out = 1
    for x in items:
        out *= x
    return out


def complete(values, k):
    v = [1] + [0] * k
    for x in values:
        for j in range(1, k + 1):
            v[j] += x * v[j - 1]
    return v[k]


def check_localization():
    spectra = [(0,), (1, -1), (1, 0, -1), (1, 1, -1, -1),
               (1, 1, 0, -1, -1), (2, 1, 0, -1, -2), (2, 2, 0, 0, -2, -2)]
    for lam in spectra:
        m = len(lam)
        assert sum(lam) == 0
        n = sum(x > y for x in lam for y in lam)
        vol = F(prod(x - y for x in lam for y in lam if x > y),
                prod(factorial(i) for i in range(m)))
        for x in set(lam):
            vol *= prod(factorial(i) for i in range(lam.count(x)))
        for speeds in (list(range(m)), [i ** 2 + 1 for i in range(m)]):
            coeff = [F(0)] * (n + 3)
            for nu in set(permutations(lam)):
                h = dot(speeds, nu)
                den = prod(speeds[i] - speeds[j] for i in range(m)
                           for j in range(m) if nu[i] > nu[j])
                for j in range(n + 3):
                    coeff[j] += F(h ** j, factorial(j) * den)
            assert not any(coeff[:n]) and coeff[n] == vol and not coeff[n + 1]
            if m > 1:
                centered = dot(speeds, speeds) - F(sum(speeds) ** 2, m)
                assert 2 * coeff[n + 2] == vol * dot(lam, lam) * centered / (m * m - 1)
    num = 0
    for l in range(1, 9):
        speeds = [i * i - 3 for i in range(l)]
        for k in range(l + 7):
            x = sum(F(v ** k, prod(v - w for w in speeds if v != w)) for v in speeds)
            assert x == (0 if k < l - 1 else complete(speeds, k + 1 - l))
            num += 1
    print("orbit transforms", 2 * len(spectra), "projective coefficients", num)


def cycles(a, upto=None):
    """Simple circuits with one distinguished (least) starting label."""
    def visit(start, seq, used):
        for w in bits(a[seq[-1]]):
            if w == start:
                yield tuple(seq)
            elif w > start and not (used >> w & 1) and (upto is None or len(seq) < upto):
                yield from visit(start, seq + [w], used | (1 << w))

    for i in range(len(a)):
        yield from visit(i, [i], 1 << i)


def multiply(p, r):
    result = {}
    for a, x in p.items():
        for b, y in r.items():
            if not a & b:
                result[a | b] = result.get(a | b, 0) + x * y
    return {k: v for k, v in result.items() if v}


def det_polynomial(a, block):
    b = matrix(a)
    result = {}
    for m in range(1 << len(a)):
        ids = list(bits(m))
        t = (-1) ** len(ids) * det(minor(b, ids))
        if t:
            result[mask(block[i] for i in ids)] = t
    return result


def paths(a, block):
    """Coefficients of the marked coronal in the square-zero ring."""
    ans = {}

    def path(v, used):
        ans[used] = ans.get(used, 0) + 1
        for j in bits(a[v]):
            if not (used >> block[j] & 1):
                path(j, used | (1 << block[j]))
    for i, t in enumerate(block):
        path(i, 1 << t)
    return ans


def verify_cycles():
    counts = 0
    for q in range(2, 8):
        g = q + 1
        for d in range(1, 4):
            n = q * d + 1
            a = interval(n, d)
            cs = list(cycles(a, g))
            assert all(len(c) == g for c in cs)
            assert g * len(cs) == n * comb(d + g - 2, g - 1)
            z = [i ** 2 + 1 for i in range(n)]
            costs = [sum(z[i] for i in c) for c in cs]
            assert n * sum(costs) == sum(z) * g * len(cs)
            assert 2 * complete(costs, 2) == sum(costs) ** 2 + dot(costs, costs)
            b = reverse(a)
            for v in range(n):
                mu = sum(int(v in c) + q * (b[v] & mask(c)).bit_count() for c in cs)
                rev = sum(int(v in c) + q * (a[v] & mask(c)).bit_count() for c in cs)
                assert mu == rev == len(cs) * g
            counts += len(cs)
    for g in range(3, 6):
        base = interval(g)
        ch = [interval(g), [0, 0]] + [[0]] * (g - 2)
        a, blocks = substitute(base, ch)
        full = det_polynomial(a, range(len(a)))
        cs = list(cycles(a))
        # exp(-W) is a product since each squarefree monomial squares to zero.
        w = {0: 1}
        for c in cs:
            w = multiply(w, {0: 1, mask(c): -1})
        assert w == full
        assert sum(len(c) == g for c in cs) == 1 + prod(map(len, ch))
        rho = [paths(c, block) for c, block in zip(ch, blocks)]
        outer = {}
        for m, coeff in det_polynomial(base, range(g)).items():
            term = {0: coeff}
            for i in bits(m):
                term = multiply(term, rho[i])
            for j, value in term.items():
                outer[j] = outer.get(j, 0) + value
        for c, block in zip(ch, blocks):
            outer = multiply(outer, det_polynomial(c, block))
        assert outer == full
    print("shortest interval cycles", counts, "squarefree substitutions", 3)


def lp_max(columns, bounds):
    """Enumerate feasible bases, stopping at a proved elementary dual bound."""
    best = F(0)
    n, m = len(bounds), len(columns)
    if not columns:
        return best
    # Nonnegative rows with a common unit lower bound on every column
    # produce a dual cover. Also use a uniformly scaled all-rows cover.
    upper = F(sum(bounds), min(map(sum, columns)))
    for row, t in zip(tr(columns), bounds):
        if min(row) > 0:
            upper = min(upper, F(t, min(row)))
    if m >= 10 and n <= 7:
        for price in product(range(3), repeat=n):
            floor = min(dot(price, c) for c in columns)
            if floor:
                upper = min(upper, F(dot(price, bounds), floor))
    for k in range(1, min(n, m) + 1):
        for support in subsets(m, k):
            cols = [columns[j] for j in support]
            for active in subsets(n, k):
                sol = solve([[c[i] for c in cols] for i in active],
                            [bounds[i] for i in active])
                if sol is None or min(sol) <= 0 or sum(sol) <= best:
                    continue
                if all(dot(row, sol) <= t for row, t in zip(tr(cols), bounds)):
                    best = sum(sol)
                    assert best <= upper
                    if best == upper:
                        return best
    return best


def incidences(a):
    return [[int(i in c) for i in range(len(a))] for c in cycles(a)]


def check_flows():
    # A common return path with two alternative outgoing paths.
    for g in range(3, 10):
        a = interval(g) + [1 << 1]
        a[0] |= 1 << g
        check_graph(a, g - 1)
        arcs, cs = list(edges(a)), list(cycles(a))
        cs.sort(key=len)
        assert list(map(len, cs)) == [g, g + 1]
        L = [[1] * len(arcs)] + [[int(j == v) - int(i == v) for i, j in arcs]
                                 for v in range(len(a))]
        v, = kernel(L)
        basis = []
        for c in cs:
            walk = set(zip(c, c[1:] + c[:1]))
            basis.append([int(e in walk) for e in arcs])
        t = g * (g + 1)
        ends = [[t // len(c) * x for x in row] for c, row in zip(cs, basis)]
        for x in ends:
            assert mv(L, x) == [t] + [0] * len(a)
        step = [y - x for x, y in zip(*ends)]
        assert gcd(*step) == 1 and all(a0 * step[-1] == b0 * v[-1] for a0, b0 in zip(v, step))
        assert step[-1] and v[-1]
        assert min(step) < 0 < max(step)
        costs = [dot(row, list(range(len(arcs)))) for row in ends]
        for k in range(6):
            # Independent integration of (cost0 + u (cost1-cost0))^k on [0,1].
            val = sum(F(comb(k, j) * costs[0] ** (k-j) * (costs[1] - costs[0]) ** j, j + 1)
                      for j in range(k + 1))
            assert val == F(complete(costs, k), k + 1)
    cases = [
        (interval(3), [interval(3), [0], [0]]),
        (interval(3), [[0, 0], [0, 0], [0]]),
        (interval(4), [[0], [0, 0], [0], [0, 0]]),
        (interval(3), [graph(2, [(0, 1)]), [0], [0]]),
        (interval(3), [interval(3), [0, 0], [0]]),
    ]
    for base, ch in cases:
        a, blocks = substitute(base, ch)
        check_graph(a, len(base) - 1)
        n = len(a)
        direct = lp_max(incidences(a), [1] * n)
        costs = []
        for i, child in enumerate(ch):
            for col in incidences(child):
                v = [0] * (n + len(base))
                for j, t in enumerate(blocks[i]):
                    v[t] = col[j]
                v[n + i] = sum(col)
                costs.append(v)
        costs.extend([0] * n + col for col in incidences(base))
        reduced = lp_max(costs, [1] * n + list(map(len, ch)))
        assert direct == reduced and direct <= F(n, len(base))
    print("reduced flow segments", 7, "capacity basis comparisons", len(cases))


def family(q, b, ds, strict=False):
    h = q * b + 1
    assert len(ds) == h
    ch = [interval(q * d + 1, d) for d in ds]
    core, blocks = substitute(interval(h, b), ch)
    a = core[:]
    for i, block in enumerate(blocks):
        s = len(block)
        for t in (range(1, s) if strict else [0, 1]):
            index = len(a)
            for shift in range((3 + int(index == len(core))) if strict else 1):
                a[block[(t - shift) % s]] |= 1 << index
            take = ds[i] + 1 - int(strict and index == len(core))
            inside = mask(block[(t + j) % s] for j in range(1, take + 1))
            outside = mask(x for j in range(1, b + 1) for x in blocks[(i + j) % h])
            a.append(inside | outside)
    p = [F(1, h * len(block)) for block in blocks for _ in block]
    return core, blocks, a, p


def verify_family(q, b, ds, strict, want_pf, want_proj):
    core, blocks, a, p = family(q, b, ds, strict)
    n, m = len(core), len(a)
    check_graph(a, q, prime=True)
    rev = reverse(a)
    out = [row.bit_count() for row in a]
    inc = [row.bit_count() for row in rev]
    assert len(set(out)) > 1 and len(set(inc)) > 1 and inc != out
    assert all(a[i] & a[j] for i, j in edges(a))
    assert sum(p) == 1 and min(p) > 0
    # The numerical-range obstruction inside every open neighborhood.
    for row in a:
        i = next(j for j, block in enumerate(blocks) if row & mask(block) == mask(block))
        d, block = ds[i], blocks[i]
        cycle = [block[t * d] for t in range(q + 1)]
        assert all(a[u] >> v & 1 for u, v in zip(cycle, cycle[1:] + cycle[:1]))
        ids = [block[j * (d + 2) + t] for j in range(q // 2) for t in (0, 1)]
        assert all((row >> v) & 1 for v in ids)
        for j, v in enumerate(ids):
            assert a[v] & mask(ids) == (0 if j % 2 else 1 << ids[j + 1])
    s = skew(core)
    assert not any(mv(s, p))
    if want_pf:
        assert n % 2 == 1
        pf0 = pf(minor(s, list(range(1, n))))
        assert abs(pf0) == prod(len(t) for t in blocks[1:])
        # A nonzero cofactor plus the positive radical vector pins the line.
        assert loads(core, q, p) == [1] * n
        if n <= 30:
            cf = [(-1) ** i * pf(minor(s, [j for j in range(n) if i != j]))
                  for i in range(n)]
            assert [F(x, sum(cf)) for x in cf] == p
            assert velocity_test(core, q, p)
    if n <= 50:
        projection = projective_law(s)
        assert (projection == p) == want_proj
        if not want_proj:
            assert max(loads(reverse(core), q, projection)) > 1
    elif want_proj:
        assert len(set(ds)) == 1 and len(set(p)) == 1
        assert all(sum(row) == 0 for row in s)
    law = p + [F(0)] * (m - n)
    row_scores, col_loads = loads(a, q, law), loads(rev, q, law)
    assert col_loads[:n] == row_scores[:n] == [1] * n
    assert max(col_loads[n:]) < 1
    if want_proj:
        assert moments_test(col_loads[:n]) and moments_test(col_loads[n:], strict=True)
    if strict:
        assert col_loads[n:] == [F(4 * q, n)] + [F(3 * q, n)] * (m - n - 1)
        assert row_scores[n] == 1 - F(1, n)
        assert set(row_scores[n+1:]) == {1 + F(q - 1, n)}
        assert 1 + q * out[n] == n and min(1 + q * d for d in out[:n]) >= n + 2 * q
        assert F(q, (q - 1) * n) + F(n, n + 2 * q) < 1
    else:
        assert min(row_scores[n:]) > 1
    return m


def verify_certificates():
    sizes = []
    for q, b, d, e in [(2, 2, 2, 4), (3, 2, 2, 4), (4, 1, 3, 6)]:
        ds = [d] * (q * b) + [e]
        assert all(gcd(q - 1, t + 1) == 1 for t in [b, d, e])
        sizes.append(verify_family(q, b, ds, False, True, False))
    for q in range(2, 6):
        sizes.append(verify_family(q, 1, [2] * (q + 1), False, False, True))
    for q, b, d in [(2, 2, 4), (3, 2, 4), (4, 1, 4)]:
        assert gcd(q - 1, b + 1) == gcd(q - 1, d + 1) == 1
        sizes.append(verify_family(q, b, [d] * (q * b + 1), True, True, True))
    # Every possible support in even cycles in these small instances.
    for q in range(2, 8):
        n = q + 2 + q % 2
        a = interval(n)
        check_graph(a, q, prime=True)
        p = projective_law(skew(a))
        assert p == [F(1, n)] * n and moments_test(loads(a, q, p), strict=True)
        s = skew(a)
        for subset in range(1, 1 << n):
            ids = list(bits(subset))
            k = kernel(minor(s, ids))
            if len(k) == 1 and (min(k[0]) > 0 or max(k[0]) < 0):
                assert len(ids) == 1 and q > 1
    # Direct squared-minor computation for nontrivial coranks.
    cnt = 0
    for a in [interval(6), interval(9, 2), interval(10, 3),
              graph(5, [(0, 1), (1, 2), (2, 3), (3, 4)]),
              substitute(interval(3), [interval(3), [0], [0]])[0]]:
        s = skew(a)
        k = len(kernel(s))
        n = len(a)
        total, weights = 0, [0] * n
        for ids in subsets(n, n - k):
            mass = pf(minor(s, ids)) ** 2
            total += mass
            for i in range(n):
                weights[i] += mass * (i not in ids)
        assert [F(x, total * k) for x in weights] == projective_law(s)
        cnt += 1
    # Nonzero transverse velocity and nonconstant localized Hamiltonians.
    for length in (5, 7, 9):
        n = 2 * length - 1
        wedge = graph(n, list(edges(interval(length))) + [(0, length), (n - 1, 0)]
                      + [(i, i + 1) for i in range(length, n - 1)])
        check_graph(wedge, 2)
        law = [F(1, n)] * n
        h = loads(wedge, 2, law)
        assert any(mv(skew(wedge), h)) and velocity_test(wedge, 2, law)
        assert moments_test(h, strict=True)
    uneven = graph(7, list(edges(interval(7))) + [(0, 3), (3, 5), (5, 0)])
    check_graph(uneven, 2)
    assert not velocity_test(uneven, 2, [F(1, 7)] * 7)
    for m in range(2, 9):
        for top in (F(3, 4), F(1), F(5, 4)):
            vals = [F(1, 4)] * (m - 1) + [top]
            assert moments_test(vals) == (top <= 1)
            assert moments_test(vals, True) == (top < 1)
    print("prime certificate families", len(sizes), "largest order", max(sizes),
          "squared-minor comparisons", cnt, "even cycles", 6)


def blind(q, r):
    g = q + 1
    s = g + r
    arcs = list(edges(interval(g))) + [(1, g)]
    for x in range(g, s):
        arcs.extend([(x, 2), (x, 3 % g), (x, x + 1)])
    arcs.extend([(s, 0), (s, 1)])
    return (graph(s + 1, arcs),
            graph(s + 1, ((v, u) if s in (u, v) else (u, v) for u, v in arcs)))


def check_blind():
    count = 0
    for q in range(2, 15):
        g = q + 1
        for k in (2, 4):
            r = q + 2 * k
            a, b = blind(q, r)
            n = len(a)
            assert n % 2 == 0 and n == g + r + 1
            for d in (a, b):
                check_graph(d, q, prime=True)
            assert max(x.bit_count() for x in a) == 3 < reverse(b)[2].bit_count()
            x, y = skew(a), skew(b)
            assert all(y[i][j] == x[i][j] * (-1 if (i == n - 1) ^ (j == n - 1) else 1)
                       for i in range(n) for j in range(n))
            p = 1 + (r // 2 if r % 2 else 3 * (r // 2))
            assert abs(pf(x)) == p and pf(x) == -pf(y)
            assert det(x) == det(y) == p * p
            assert pf(x) == pf(minor(y, [1, 0] + list(range(2, n))))
            # A codimension-two unit minor suffices for all other divisors.
            drop = (0, 1) if r % 2 else (1, n - 1)
            assert abs(pf(minor(x, [i for i in range(n) if i not in drop]))) == 1
            for t in (1, 2):
                assert det([[t * int(i == j) - v for j, v in enumerate(row)]
                            for i, row in enumerate(x)]) == det(
                                [[t * int(i == j) - v for j, v in enumerate(row)]
                                 for i, row in enumerate(y)])
            law = [F(1, g)] * g + [F(0)] * (r + 1)
            assert min(loads(a, q, law)) == max(loads(reverse(a), q, law)) == 1
            eps = F(1, 2 * q * g)
            dual = [F(0)] + [(1 - eps) / g] * q + [F(0)] * r + [F(1, g) + eps]
            dual[1] -= eps / g
            assert min(dual) >= 0 and sum(dual) == 1
            val = loads(reverse(b), q, dual)
            assert max(val) < 1 and val[-1] == 1 - (q - 1) * eps / g
            count += 1
    print("one-ray blindness pairs", count)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_intervals()
    check_substitution()
    check_localization()
    verify_cycles()
    check_flows()
    verify_certificates()
    check_blind()
    print("DATG 66 exact checks passed")


if __name__ == "__main__":
    main()
