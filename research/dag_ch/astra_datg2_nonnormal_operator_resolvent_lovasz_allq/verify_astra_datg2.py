#!/usr/bin/env python3
"""Exact, deterministic checks for Directed girth through positive intertwiners.

Only integral and rational arithmetic is used. The universal proofs and
asymptotic arguments are in report.md. No parameter search is used.
"""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb
from resource import RUSAGE_SELF, getrusage

if not __debug__:
    raise RuntimeError("Run without -O to enable certificate checks.")


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mul(a, b):
    """Sparse-aware row products, including exact rational inputs."""
    def row_product(row):
        result = [0] * len(b[0])
        for x, terms in zip(row, b):
            if x:
                for j, y in enumerate(terms):
                    if y:
                        result[j] += x * y
        return result
    return [row_product(row) for row in a]


def affine(a, t, b):
    return [[x + t * y for x, y in zip(u, v)] for u, v in zip(a, b)]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def solve(a, b):
    """Gauss-Jordan solve with multiple columns. Each use here has full rank."""
    n = len(a)
    rows = [list(map(F, u + v)) for u, v in zip(a, b)]
    for j in range(n):
        i = next(i for i in range(j, n) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[j][j]
        rows[j] = [x / pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j])]
    result = [row[n:] for row in rows]
    assert mul(a, result) == b
    return result


def stationary_case(q, flat):
    # A cycle with one shortcut has girth q+1, nonconstant degrees
    # and both q+1 and q+2 returns. Also test a tight flat instance.
    n = 2 * q + 1 if flat else q + 2
    out = [{(i + 1) % n} for i in range(n)]
    for i, row in enumerate(out):
        if flat or i == 0:
            row.add((i + 2) % n)
    ids = eye(n)
    m = [[ids[i][j] + q * (j in row) for j in range(n)]
         for i, row in enumerate(out)]
    x = [1 if flat else 1 + i % 3 for i in range(n)]
    scores = [sum(a * b for a, b in zip(row, x)) for row in m]
    s = [F(y, min(scores)) for y in scores]
    w = [F(y, min(scores)) for y in x]
    u = [v / t for v, t in zip(w, s)]
    k = [[F(a * v, scores[i]) for a, v in zip(row, x)] for i, row in enumerate(m)]
    assert all(sum(row) == 1 for row in k)
    eq = [[k[j][i] - ids[j][i] for j in range(n)] for i in range(n - 1)]
    pi = [r[0] for r in solve(eq + [[1] * n], [[0]] * (n - 1) + [[1]])]
    assert min(pi) > 0 and mul([pi], k) == [pi]
    proj = [pi] * n
    t = affine(k, -1, proj)
    centered_id = affine(ids, -1, proj)
    assert mul(t, proj) == mul(proj, t) == [[0] * n for _ in range(n)]
    ratios = [[p / r for r in pi] for p in pi]

    def hs(a, b):
        return sum(x * y * z for v, w_row, h in zip(a, b, ratios)
                   for x, y, z in zip(v, w_row, h) if x and y)

    e = q * sum(ratios[i][j] * w[j] * k[i][j] * (1 - 1 / s[i])
                for i in range(n) for j in out[i] | {i})
    assert (e == 0) == flat and e >= 0
    moments = [sum(y**j for y in u) for j in range(q + 2)]
    assert hs(t, t) == q * sum(w) - 1 - (q - 1) * moments[2] - e
    powers = [ids]
    for j in range(1, q + 2):
        powers.append(mul(powers[-1], k))
        if j <= q:
            assert [powers[j][i][i] for i in range(n)] == [v**j for v in u]
        else:
            assert trace(powers[j]) > moments[j]
    adj = [[ratios[j][i] * t[j][i] for j in range(n)] for i in range(n)]
    comm = affine(mul(t, adj), -1, mul(adj, t))
    assert (hs(comm, comm) == 0) == flat
    basis = [affine(v, -1, proj) for v in powers[:q]]
    assert basis[0] == centered_id
    gram = [[hs(a, b) for b in basis] for a in basis]
    cross = [1 - moments[j + 1] for j in range(q)]
    assert cross == [-hs(a, adj) for a in basis]
    coef = [r[0] for r in solve(gram, [[x] for x in cross])]
    residual = adj
    for a, c in zip(basis, coef):
        residual = affine(residual, c, a)
    assert all(hs(residual, a) == 0 for a in basis)
    assert hs(residual, residual) + sum(c * y for c, y in zip(coef, cross)) == hs(t, t)

    # Evaluate the analytic filter twice, by a matrix solve and by the
    # all-holds correction plus the whole geometric mixed-return series.
    a, b = F(2, 5), F(q - 2, 3)
    inv = solve(affine(ids, -a, k), ids)
    filt = mul(powers[q], affine(ids, b, mul(affine(ids, -1, k), inv)))
    assert all(sum(row) == 1 for row in filt)
    diag_f = sum(v**q * (1 + b * (1 - v) / (1 - a * v)) for v in u)
    tail = b * (1 - a) * (trace(mul(powers[q + 1], inv))
                          - sum(v**(q + 1) / (1 - a * v) for v in u))
    assert trace(filt) == diag_f - tail and tail >= 0 and diag_f <= moments[2]
    assert (tail > 0) == (q > 2)
    # In (11) Schur departure plus sum |lambda|^2 equals the HS square.
    budget = e + (q - 1) * (moments[2] - diag_f + tail)
    assert q * (sum(w) - 1) == budget + hs(t, t) + (q - 1) * (trace(filt) - 1)


def verify_filters():
    # Exact rational evaluations of (17) on and inside the disk. The real and
    # imaginary parts are stored separately, including the polynomial value.
    points = [(F(0), F(0)), (F(1), F(0)), (F(-1), F(0)), (F(3, 5), F(4, 5)),
              (F(-5, 13), F(12, 13)), (F(1, 7), F(-2, 3)), (F(-2, 3), F(1, 4))]
    count = 0
    for q in range(2, 29):
        for b in ([1] * (q + 1), [1 + (j * j + 2 * j) % 7 for j in range(q + 1)]):
            c = [sum(a * y for a, y in zip(b, b[k:])) for k in range(q + 1)]
            for x, y in points:
                r = x*x + y*y
                assert r <= 1
                a, z = F(1), F(0)
                re = im = u = F(0)
                for j in range(q + 1):
                    re += b[j] * a
                    im += b[j] * z
                    if j >= 2:
                        u += c[j] * a
                    a, z = x*a - y*z, x*z + y*a
                assert (1-r) * u >= -r * (c[0] - c[1]*x)
                assert re*re + im*im <= c[0] + 2*c[1]*x + 2*u
                assert 2*u >= r * (re*re + im*im - 3*c[0])
                # Polynomial identity before integration, including the boundary.
                assert (r * (1-x) * (1-2*x+r) + (1-r) * (2*x*x-r*x-r)
                        == 2 * (x-r)**2)
                count += 1
    improved = False
    for q in (*range(3, 25), 48, 96, 192):
        # Lower dyadic rounding of (15) by integer comparisons.
        den = 1 << 16
        lo, hi = 0, den
        rhs = den**(q-2) * q**3
        while hi - lo > 1:
            trial = (hi + lo) // 2
            if trial**(q-2) * (3*(q+1))**3 <= rhs:
                lo = trial
            else:
                hi = trial
        assert lo > 0
        # b^T B_R b for constant b, clearing (q+1) lo^(q-2).
        rayleigh = 2 * sum((q+1-j) * den**(j-2) * lo**(q-j) for j in range(2, q+1))
        assert rayleigh >= 3 * (q-1) * (q+1) * lo**(q-2)
        improved |= (q-1) * lo**(q-2) > den**(q-2)
        for h in (0, q, q*q):
            d = (1 + q*(q+h)) * (q-1)**3
            assert (q-1)**q * (1 + q*(q+h))**(q-2) <= d**(q-2)
    assert improved
    print(f"Filters: {count} rational complex evaluations, 25 certified disk radii")


def verify_walk_bounds():
    # Projection onto the centered constant-on-allowed-shifts walk on the
    # interval circulant. Both products are represented in the group ring.
    for q in range(2, 13):
        for d in (1, 2, 5):
            n = q*d + 1
            width = n - d
            open_row = [int(1 <= k <= d) for k in range(n)]
            short = [int(k < width) for k in range(n)]
            product = cy_mul(open_row, short)
            assert product[0] == 0 and sum(product) == d * width
            hs_open = sum((n*x - d)**2 for x in open_row) * F(1, n*d*d)
            hs_short = sum((n*x - width)**2 for x in short) * F(1, n*width**2)
            assert hs_open * hs_short == 1 and hs_short == F(d, (q-1)*d + 1)
            shifts = [0] * n
            for k in range(1, n):
                length, extra = divmod(k, d)
                assert 1 <= length + bool(extra) <= q
                shifts[(length*d + extra) % n] += 1
            assert shifts == [0] + [1] * (n - 1)
            beta = F(1, n - 1)
            assert beta / (1 + beta) == F(1, n)
            assert F(1, n) * (q + F(1, d)) / F(1, d) == 1
    print("Walk operators: 33 sharp Hoffman and Hilbert-Schmidt certificates")


def verify_attachments():
    for q in range(2, 10):
        d = 2
        n, ell = q*d + 1, q + 1
        size = n + ell
        z = d + 1
        data = []
        for full in (False, True):
            a = [[0] * size for _ in range(size)]
            for i in range(ell):
                if i + 1 < ell:
                    a[i][i+1] = 1
                if full:
                    a[i][ell:] = [1] * n
            for i in range(n):
                for j in range(1, d + 1):
                    a[ell+i][ell+(i+j) % n] = 1
            assert min(map(sum, a)) == d * full
            pencil = affine([[z * x for x in row] for row in eye(size)], -1, a)
            inv = solve(pencil, eye(size))
            assert inv[0][ell-1] == F(1, z**ell)
            for i in range(ell):
                value = full * sum(F(1, z**j) for j in range(1, ell-i+1)) / (z-d)
                assert inv[i][ell:] == [value] * n
            data.append(cy_det(pencil))
        assert data[0] == data[1] != 0
    print("Attachments: 8 isospectral pairs with distinct resolvents")



def trf_base():
    """Disjoint union of the rook and Shrikhande graphs, with all roots checked."""
    steps = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}

    def adjacent(i, j):
        dx, dy = (i // 4 - j // 4) % 4, (i - j) % 4
        if i // 16 != j // 16 or i == j:
            return False
        return (dx == 0 or dy == 0) if i < 16 else (dx, dy) in steps

    v = set(range(32))
    x = [{j for j in v if adjacent(i, j)} for i in range(32)]
    quotient = ((0, 6, 0, 0), (1, 2, 3, 0), (0, 2, 4, 0), (0, 0, 0, 6))
    for i in range(32):
        comp = {j for j in v if i // 16 == j // 16}
        cells = [{i}, x[i], comp - x[i] - {i}, v - comp]
        assert list(map(len, cells)) == [1, 6, 9, 16]
        for a, cell in enumerate(cells):
            for j in cell:
                assert (i in x[j]) == (j in x[i])
                assert tuple(len(x[j] & c) for c in cells) == quotient[a]
                # X^2 = 4I + 2 blockdiag(J_16, J_16).
                assert len(x[i] & x[j]) == 4 * (i == j) + 2 * (j in comp)
        cliques = sum(b in x[a] and c in x[a] and c in x[b]
                      for a, b, c in combinations(sorted(x[i]), 3))
        assert cliques == (2 if i < 16 else 0)
    assert len(set(map(frozenset, x))) == 32
    return x


def trf_layers(x, h):
    """Check the group factor and the two types of blocks between layers."""
    group = list(permutations(range(3)))[:h]
    forbidden = {(1, 0, 2), (1, 2, 0)}

    def mul(i, j):
        return group.index(tuple(group[i][k] for k in group[j]))

    y = [{mul(i, j) for j in range(h) if group[j] not in forbidden} for i in range(h)]
    yt = [{j for j in range(h) if i in y[j]} for i in range(h)]
    r = len(y[0])
    assert r == {1: 1, 6: 4}[h]
    for g in range(h):
        assert g in y[g] and len(y[g]) == len(yt[g]) == r
        for j in range(h):
            assert y[mul(g, j)] == {mul(g, k) for k in y[j]}
            assert yt[mul(g, j)] == {mul(g, k) for k in yt[j]}
            assert y[g] & yt[j]  # Every prescribed group endpoint in two steps.
    # Root cell counts tensor with the group singletons, in both directions.
    # The +1 block is J_32 x Y, the +2 block is X x J_h.
    pairs = [(i, j) for i in range(h) for j in range(h)]
    rows = [len(y[i] & y[j]) for i, j in pairs]
    cols = [len(yt[i] & yt[j]) for i, j in pairs]
    assert (rows != cols) == (h > 1)
    assert 32 * min(rows) >= 32 * (2 * r - h) > 6 * r
    for q in range(2, 13):
        m = 2 * q + 1
        assert all(0 < k <= 2 * k < m for k in range(1, q + 1))
        assert 32 * h * m >= q * (32 * r + 6 * h) + 1
        # Count walks of +2 steps returning to a layer. Only X needs powering.
        power = [[int(j in row) for j in range(32)] for row in x]
        for _ in range(m - 1):
            power = [[sum(row[k] for k in x[j]) for j in range(32)] for row in power]
        base, rem = divmod(6**m - 6 * 4**q, 16)
        assert rem == 0 and base > 0
        for i, row in enumerate(power):
            for j, count in enumerate(row):
                assert count == base * (i // 16 == j // 16) + 4**q * (j in x[i])
                assert (h**(m - 1) * count > h**(m - 1) * base) == (j in x[i])


def trf_fragments(q):
    """Exhaust all root-Moser sets on a two-clone blowup of a (q+1)-cycle."""
    n = 2 * (q + 1)
    all_bits = (1 << n) - 1
    even = all_bits // 3
    # Fix root 0 and its twin. Average the two coordinates in every other cell.
    def levels(a):
        swapped = ((a & even) << 1) | ((a & (even << 1)) >> 1)
        swapped = (swapped & ~3) | (a & 3)
        return (a | swapped, a & swapped)

    def closed(a):
        starts = (a | (a >> 1)) & even
        full = 3 * starts
        return a | ((full << 2) & all_bits) | (full >> (n - 2))

    kernel = all_bits
    count = 1 << (n - 3)
    for free in range(count):
        s = 1 | (free << 1)  # The final two vertices are predecessors of 0.
        g = closed(s)
        cost = g.bit_count() - s.bit_count()
        assert cost >= 2
        if cost == 2:
            kernel &= s
        total = 0
        for u, v in zip(levels(s), levels(g)):
            assert u & 1 and u >> (n - 2) == 0 and closed(u) & ~v == 0
            total += v.bit_count() - u.bit_count()
        assert total == 2 * cost
    assert kernel == 1
    return count


def verify_transfer():
    x = trf_base()
    for h in (1, 6):
        trf_layers(x, h)
    count = sum(trf_fragments(q) for q in range(2, 9))
    print(f"Verified 22 layered examples and {count} rooted Moser sets.")


def cone_twin(out, q):
    """Twice the symmetrized twin mask, taking Boolean unions first."""
    n = len(out)
    inc = [{j for j in range(n) if i in out[j]} for i in range(n)]
    reach = [{i} for i in range(n)]
    for _ in range(q // 2):
        reach = [s.union(*(out[j] for j in s)) for s in reach]
    far = [s.union(*(out[j] for j in s)) for s in reach] if q % 2 else reach
    rows = [{j for j in range(n) if j in far[i] or i in reach[j]
             or out[i] & out[j] or inc[i] & inc[j]} for i in range(n)]
    return [[int(j in rows[i]) + int(i in rows[j]) for j in range(n)]
            for i in range(n)]


def cone_scores(out, q, w, transpose=False):
    y = w.copy()
    for i, row in enumerate(out):
        for j in row:
            if transpose:
                y[j] += q * w[i]
            else:
                y[i] += q * w[j]
    return y


def cone_game(out, q, w, p, v):
    assert min(w + p) >= 0 and sum(w) == sum(p) == 1
    assert min(cone_scores(out, q, w)) == v
    assert max(cone_scores(out, q, p, True)) == v
    return v


def cone_stars_and_cycles(q):
    r = q + 2
    star = [set(range(1, r + 1))] + [set() for _ in range(r)]
    rev = [set()] + [{0} for _ in range(r)]
    leaves = [0] + [F(1, r)] * r
    center = [1] + [0] * r
    vout = cone_game(star, q, leaves, leaves, F(1, r))
    vin = cone_game(rev, q, center, center, 1)
    assert vout < vin
    assert cone_twin(star, q) == cone_twin(rev, q) == [[2] * (r + 1)] * (r + 1)

    # Three tight directed cycles and one star. Cell 0 denotes the star.
    out, cells = star.copy(), [0] * (r + 1)
    z = leaves.copy()
    for cell in range(1, 4):
        base = len(out)
        out.extend([{base + (i + 1) % (q + 1)} for i in range(q + 1)])
        cells.extend([cell] * (q + 1))
        z.extend([F(1, q + 1)] * (q + 1))
    n = len(out)
    omega = cone_twin(out, q)
    p = [a * (r if not c else 1) / F(r + 3) for a, c in zip(z, cells)]
    v = cone_game(out, q, p, p, F(1, r + 3))
    w = [a * (1 if c else 3) for a, c in zip(z, cells)]
    numer = sum(w) * min(cone_scores(out, q, w))
    denom2 = sum(w[i] * w[j] * omega[i][j] for i in range(n) for j in range(n))
    t = F(3, 2 * r)
    assert denom2 == 24 and 2 * numer == t * denom2 and v < t

    # Constant Q on the leaves. Add a Gram matrix of three signed contrasts.
    b = cone_scores(out, q, leaves + [0] * (n - r - 1), True)
    gram = [[3 * (c == h) - (0 < i <= r) for h in range(1, 4)]
            for i, c in enumerate(cells)]
    for i in range(n):
        for j in range(n):
            assert omega[i][j] == 2 * (cells[i] == cells[j])
            dot = sum(x * y for x, y in zip(gram[i], gram[j]))
            twice_c = b[i] + b[j] + F(dot, 3 * r)
            assert 0 <= twice_c <= t * omega[i][j]
            if w[i] and w[j]:
                assert twice_c == t * omega[i][j]
    assert all(sum(w[i] * gram[i][h] for i in range(n)) == 0 for h in range(3))


def cone_hoffman(parts, size):
    # Equal complete multipartite graph, B=J. The least eigenvalue is -size.
    n, degree, tau = parts * size, (parts - 1) * size, -size
    t = F(-n * tau, degree - tau)
    s = F(n, degree - tau)
    assert 0 <= s <= t == size
    w = [int(i < size) for i in range(n)]
    den = 0
    for i in range(n):
        for j in range(n):
            edge = i // size != j // size
            den += w[i] * w[j] * (edge or i == j)
            # C-J is the direct sum of complete-graph Laplacians.
            assert t * (i == j) + s * edge - 1 == (not edge) * (size * (i == j) - 1)
    assert sum(w) ** 2 == t * den


def verify_cones():
    for q in range(2, 20):
        cone_stars_and_cycles(q)
        cone_hoffman(q, 2 + q % 5)
    print("Cones: 18 orientation pairs, 18 strict gaps with signed Gram duals, 18 Hoffman equalities")


def cy_mul(f, g):
    """Multiply in Z[X]/(X^n-1), using tail-row circulant coefficients."""
    n = len(f)
    h = [0] * n
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                h[(i + j) % n] += a * b
    return h


def cy_det(rows):
    """Bareiss elimination with row pivoting and checked exact divisions."""
    sign, prev, n = 1, 1, len(rows)
    for k in range(n - 1):
        if not rows[k][k]:
            pivot = next((i for i in range(k + 1, n) if rows[i][k]), None)
            if pivot is None:
                return 0
            rows[k], rows[pivot] = rows[pivot], rows[k]
            sign = -sign
        row = rows[k]
        for i in range(k + 1, n):
            cur = rows[i]
            a = cur[k]
            for j in range(k + 1, n):
                cur[j], rem = divmod(row[k] * cur[j] - a * row[j], prev)
                assert rem == 0
            cur[k] = 0
        prev = row[k]
    return sign * rows[-1][-1]


def cy_circ_det(f, reduced=False):
    """In the quotient by constants use the representative with last entry 0."""
    n = len(f)
    size = n - int(reduced)
    return cy_det([[f[(j - i) % n] - (f[j + 1] if reduced else 0)
                    for j in range(size)] for i in range(size)])


def cy_score_intervals(q, d):
    """Independently isolate |1 + q lambda_k|^2, one mode per conjugate pair.

    The leading minors of tI minus the path adjacency on n-1 vertices
    satisfy p_j=t p_{j-1}-p_{j-2}. Its zeros are 2 cos(j pi/n).
    Sturm variations count zeros strictly above t, with zeros skipped.
    """
    n = q*d + 1
    den = 1 << 40
    den2 = den * den

    def count_above(t):
        # p_j(t/den) multiplied by den^j.
        prev, cur, positive, changes = 0, 1, True, 0
        for _ in range(n - 1):
            prev, cur = cur, t*cur - den2*prev
            if cur:
                changes += (cur > 0) != positive
                positive = cur > 0
        return changes

    def mode(k):
        if 2*k == n:
            lo = hi = -2 * den
        else:
            lo, hi = -2 * den, 2 * den
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if count_above(mid) >= 2*k:
                    lo = mid
                else:
                    hi = mid
            assert count_above(lo) == 2*k and count_above(hi) == 2*k - 1
        # At t=2 cos(theta), L_j(t)=2 cos(j theta), |L'_j| <= j^2.
        t = F(lo, den)
        prev, cur = 2, t
        estimate, slope = 1 + q*q*d, 0
        for j in range(1, d + 1):
            coeff = q + q*q*(d-j)
            estimate += coeff * cur
            slope += coeff * j*j
            prev, cur = cur, t*cur - prev
        error = F(slope*(hi-lo), den)
        return estimate - error, estimate + error

    bounds = [(n*n, n*n)] + [mode(k) for k in range(1, n//2 + 1)]
    winner = n//2 if d == 1 else q
    assert bounds[winner][0] > 0
    assert all(bounds[winner][1] < low for k, (low, _) in enumerate(bounds)
               if k != winner)


def cy_tight(q, d):
    n = q * d + 1
    unit = [1] + [0] * (n - 1)
    a = [int(1 <= j <= d) for j in range(n)]
    s, h = [0] * n, [0] * n
    for j in range(q):
        s[j * d] = 1
        h[j * d] = q - 1 - j
    assert cy_mul(a, s) == [0] + [1] * (n - 1)
    assert cy_mul(a, [1 - d * v for v in s]) == [d] + [0] * (n - 1)
    assert cy_circ_det(s, True) == 1
    for z in (-q, 2):
        direct = cy_circ_det([e - z * v for e, v in zip(unit, a)])
        product = cy_circ_det([v + z * e for e, v in zip(unit, s)], True)
        assert direct == (1 - d * z) * product
        if z == -q:
            assert direct == (-1) ** (n - 1) * n**2 * cy_circ_det(h, True)
            assert direct % q == 1

    # B = sum_{j=0}^q b^(q-j) A^j is a scaled truncation at b = d+1.
    power, b, trunc = unit, d + 1, [0] * n
    for j in range(q + 1):
        assert power[0] == int(j == 0)
        assert sum(power) == d**j
        trunc = [b * x + y for x, y in zip(trunc, power)]
        power = cy_mul(a, power)
    assert power[0] == comb(d + q - 1, q)
    assert (n * power[0]) % (q + 1) == 0
    lhs = cy_mul([b * e - y for e, y in zip(unit, a)], trunc)
    assert lhs == [b**(q + 1) * e - y for e, y in zip(unit, power)]


def cy_fibres(q, d, m):
    """Test a strict positive subeigenvector at order/q and both game witnesses."""
    cells = q * d + 1
    order = m * cells
    z = F(order, q)
    v = [(1 + 1 / z) ** (m - 1 - i) for i in range(m)]
    assert d * (order + q) ** m > (d + 1) * order**m
    assert F(m - 1, 2 * m) >= F(1, q) + F(1, q * q * d)
    # Each block row is T_m on itself and J_m on d external cells.
    w = [0] * (m - 1) + [1]
    for i in range(m):
        assert sum(v[i + 1:]) + d * sum(v) > z * v[i]
        assert w[i] + q * (sum(w[i + 1:]) + d * sum(w)) >= cells
        assert w[i] + q * (sum(w[:i]) + d * sum(w)) <= cells
    assert min(m - 1 - i + d * m for i in range(m)) == d * m


def verify_cyclic():
    # The squared comparison for the off-arc bound is biquadratic in u,h.
    # Three distinct values per variable check the polynomial identity.
    for u in (0, F(1, 2), 1):
        for h in (0, F(1, 3), 1):
            c2 = 1 - F(u, 2) + h
            assert (4 * c2 - 1 + u)**2 - 8 * c2 == (1 - u)**2 + (16 - 8 * u) * h + 16 * h*h
    tight_count = fibre_count = 0
    for q in range(2, 13):
        for d in (1, 2, 4, 6):
            cy_tight(q, d)
            cy_score_intervals(q, d)
            tight_count += 1
            if q > 2:
                for m in (9, 13):
                    cy_fibres(q, d, m)
                    fibre_count += 1
    print(f"Verified {tight_count} cyclic determinants and singular minima and "
          f"{fibre_count} Perron obstructions with minimax witnesses.")


def verify_unequal_fibres():
    """Clear the square roots in (32) before testing stationary normality."""
    count = 0
    for q in range(2, 10):
        for e in (0, 1):
            m = 1 + q*e
            sizes = [m+q] + [m]*q
            vertices = [(i, j) for i, size in enumerate(sizes) for j in range(size)]
            n = len(vertices)
            scale = (q+1)*m*(m+q)
            w = [scale // ((q+1)*sizes[i]) for i, _ in vertices]
            assert sum(w) == scale

            def entry(i, j, k, l):
                if i != k:
                    return q * ((i+1) % (q+1) == k)
                return int(j == l) + q * (1 <= (l-j) % sizes[i] <= (sizes[i]-1)//q)

            score = [[entry(i, j, k, l) for k, l in vertices] for i, j in vertices]
            adjoint = list(map(list, zip(*score)))
            assert any(sum(a) != sum(b) for a, b in zip(score, adjoint))
            for matrix in (score, adjoint):
                assert mul(matrix, [[z] for z in w]) == [[scale]]*n
            weighted = [[z*v for z, v in zip(row, w)] for row in score]
            weighted_t = [[z*v for z, v in zip(row, w)] for row in adjoint]
            assert mul(weighted, adjoint) == mul(weighted_t, score)
            # On cell indicators, the score acts by M_G diag(m_i).
            incidence = [[int(k == i) for k in range(q+1)] for i, _ in vertices]
            base = [[int(k == i) + q*((i+1) % (q+1) == k)
                     for k in range(q+1)] for i in range(q+1)]
            quotient = [[x*size for x, size in zip(row, sizes)] for row in base]
            assert mul(score, incidence) == mul(incidence, quotient)
            expected = cy_det(base)
            for size in sizes:
                step = (size-1)//q
                expected *= cy_circ_det([1] + [q]*step + [0]*(size-step-1))
            assert cy_det(score) == expected
            count += 1
    print(f"Unequal fibres: {count} exact determinants and changes of normality")


def verify_two_laws():
    # A cyclic blowup with one duplicated vertex has unequal left and right
    # equalizers. Tight circulants give an independent check of equality.
    for q in range(2, 10):
        for tight in (False, True):
            n = 2*q+1 if tight else q+2
            labels = [*range(q+1), 0]

            def arc(i, j):
                if tight:
                    return 1 <= (j-i) % n <= 2
                return (labels[j] - labels[i]) % (q+1) == 1

            m = [[int(i == j) + q*arc(i, j) for j in range(n)] for i in range(n)]
            mt = list(map(list, zip(*m)))
            x, y = ([r[0] for r in solve(matrix, [[1]]*n)] for matrix in (m, mt))
            total = sum(x)
            assert min(x+y) > 0 and sum(y) == total and (x == y) == tight
            k = [[c*v for c, v in zip(row, x)] for row in m]
            rev = [[c*v for c, v in zip(row, y)] for row in mt]
            assert mul([y], k) == [x] and mul([x], rev) == [y]
            c0 = [[c-1/total for c in row] for row in m]
            norm = sum(y[i]*x[j]*v*v for i, row in enumerate(c0)
                       for j, v in enumerate(row))
            assert norm == trace(mul(k, rev))-1
            assert norm == q*total-1-(q-1)*sum(a*b for a, b in zip(x, y))
            if tight:
                r = [[1-F(c, q) for c in row] for row in mt]
            else:
                r = eye(n)
                for _ in range(q-1):
                    r = mul(r, k)
            assert all(not r[j][i] for i in range(n) for j in range(n) if arc(i, j))
            px = affine(eye(n), -1/total, [x]*n)
            py = affine(eye(n), -1/total, [y]*n)
            b0 = mul(mul(px, r), py)
            bnorm = sum(x[i]/y[j]*v*v for i, row in enumerate(b0)
                        for j, v in enumerate(row))
            cross = sum(x[i]*(r[i][i]-sum(r[i])/total) for i in range(n))
            assert cross == sum(x[i]*v*c0[j][i] for i, row in enumerate(b0)
                                for j, v in enumerate(row))
            assert cross**2 <= norm*bnorm
            if tight:
                assert cross**2 == norm*bnorm > 0
    print("Two laws: 8 unequal pairs and 8 sharp projections")


def main():
    verify_transfer()
    for q in range(2, 11):
        for flat in (True, False):
            stationary_case(q, flat)
    print("Stationary walks: 18 exact trace, projection, and resolvent checks")
    verify_filters()
    verify_walk_bounds()
    verify_cones()
    verify_cyclic()
    verify_attachments()
    verify_unequal_fibres()
    verify_two_laws()
    # Linux reports ru_maxrss in KiB. Use a strict decimal MB limit.
    if getrusage(RUSAGE_SELF).ru_maxrss * 1024 >= 600_000_000:
        raise MemoryError("Peak memory limit reached")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
