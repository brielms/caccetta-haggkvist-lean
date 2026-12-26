#!/usr/bin/env python3
"""Finite rational and integer checks for What a deviation reveals, DATG 73.

The analytic and all-parameter arguments are in report.md. Run with -B -W error.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm


# Section 2. Hamiltonian frequencies, exponential updates and conditioning.
def d_rank_det(matrix):
    """Fraction-free elimination. All inputs here are square integer matrices."""
    a = [list(row) for row in matrix]
    n = len(a)
    pivot, sign, r = 1, 1, 0
    for j in range(n):
        i = next((i for i in range(r, n) if a[i][j]), None)
        if i is None:
            continue
        if i != r:
            sign = -sign
            a[r], a[i] = a[i], a[r]
        u = a[r][j]
        for i in range(r + 1, n):
            v = a[i][j]
            for k in range(j + 1, n):
                a[i][k], rem = divmod(u * a[i][k] - v * a[r][k], pivot)
                assert rem == 0
            a[i][j] = 0
        r, pivot = r + 1, u
    return r, sign * pivot if r == n else 0


def d_scores(matrix, x):
    return [sum(a * b for a, b in zip(row, x)) for row in matrix]


def d_layers(q, word):
    m, n, c = len(word), 4 * len(word), 2 * q
    edges = [[4 * ((i // 4 + 1) % m) + b for b in range(4)
              if ((i ^ b) & word[i // 4]) == 0] for i in range(n)]
    mat = [[int(i == j) + q * (j in edges[i]) for j in range(n)] for i in range(n)]
    assert all(sum(row) == 1 + c for row in mat + list(zip(*mat)))
    assert d_rank_det(mat) == (n, 1 - (-c) ** m)
    for i in range(n):
        reach = {i}
        for t in range(1, m + 1):
            reach = {k for j in reach for k in edges[j]}
            if t < m:
                assert i not in reach
        assert reach == set(range(i // 4 * 4, i // 4 * 4 + 4))
    # An entire family of zero-sum modes. An uninterrupted run gives the
    # signed geometric inverse column of the corresponding shift block.
    for bit in (1, 2):
        for end in range(m):
            col = [0] * m
            col[end] = 1
            r = 0
            while word[(end - r - 1) % m] == bit:
                r += 1
                assert r < m
                col[(end - r) % m] = (-c) ** r
            signs = [1 - 2 * int(bool(i & bit)) for i in range(n)]
            vec = [col[i // 4] * signs[i] for i in range(n)]
            assert sum(vec) == 0
            assert d_scores(mat, vec) == [signs[i] * (i // 4 == end) for i in range(n)]
            if word == [1, 2] * (m // 2):
                assert r <= 1
            elif bit == 1 and end == m - 1:
                assert abs(col[0]) == c ** (m - 1)
    # Alternating layer mode has real M-eigenvalue 1-c on both sides.
    v = [(-1) ** (i // 4) for i in range(n)]
    assert d_scores(mat, v) == d_scores(zip(*mat), v) == [(1 - c) * t for t in v]
    a = F(c - 1, 2 * q * n)
    u, w = F(2), F(-3)
    pred_u, pred_w = u + a * w, w - a * u
    next_u, next_w = u + a * pred_w, w - a * pred_u
    assert pred_u**2 + pred_w**2 == (1 + a**2) * (u**2 + w**2)
    assert next_u**2 + next_w**2 == (1 - a**2 + a**4) * (u**2 + w**2)


def d_mwu(q, mat):
    # eta = (n+1) log(base). Integer scores in these units make the
    # exponential update rational. Clear all logarithms in (2.10).
    n = len(mat)
    den = n + 1
    base = F(4 * q * den + 1, 4 * q * den)
    p = [2] + [1] * (n - 1)
    w = p[1:] + p[:1]
    first = d_scores(mat, w) + [-u for u in d_scores(zip(*mat), p)]
    second = d_scores(mat, p) + [-u for u in d_scores(zip(*mat), w)]

    def update(x, scores):
        raw = [a * base ** (-b) for a, b in zip(x, scores)]
        return [a / sum(raw[:n]) for a in raw[:n]] + [a / sum(raw[n:]) for a in raw[n:]]

    x = [F(a, den) for a in p + w]
    y = update(x, first)
    assert update(y, second) == update(x, [a + b for a, b in zip(first, second)])
    left, right = F(1), F(1)
    for a, b, k in zip(x, y, p + w):
        left *= (a / b) ** den
        right *= (a / b) ** (k * n)
    assert left == right > 1


def d_clocks(q):
    # One tight internal cycle and one two-point independent cell on a cycle.
    g = q + 1
    sizes = [g, 2] + [1] * (g - 2)
    cells, n = [], 0
    for m in sizes:
        cells.append(range(n, n + m))
        n += m
    idx = [i for i, m in enumerate(sizes) for _ in range(m)]
    mat = [[int(x == y) + q * ((idx[y] - idx[x]) % g == 1
                                or (x < g and y < g and (y - x) % g == 1))
            for y in range(n)] for x in range(n)]
    p = [F(2 * i + 1, n**2) for i in range(n)]
    w = p[::-1]
    for law, opp, matrix, sign in ((p, w, mat, -1), (w, p, list(zip(*mat)), 1)):
        field = d_scores(matrix, opp)
        mean = sum(a * b for a, b in zip(law, field))
        velocity = [sign * a * (b - mean) for a, b in zip(law, field)]
        assert sum(velocity) == 0
        for i, cell in enumerate(cells):
            a = sum(law[x] for x in cell)
            b = sum(opp[x] for x in cell)
            da = sum(velocity[x] for x in cell)
            local = [sum(matrix[x][y] * opp[y] for y in cell) / b for x in cell]
            mu = sum(law[x] * z for x, z in zip(cell, local)) / a
            ext = q * sum(opp[y] for y in cells[(i - sign) % g])
            assert da == sign * a * (ext + b * mu - mean)
            for x, z in zip(cell, local):
                assert velocity[x] / a - law[x] * da / a**2 == sign * b * law[x] * (z - mu) / a
    # Exact integer experiment for the lower-bound adversary in Theorem 2.7.
    for k in range(1, q + 2):
        samples = [sum(bits) for bits in product((-1, 1), repeat=k)]
        assert sum(x*x for x in samples) == k * len(samples)
        assert sum(x**4 for x in samples) == (3*k*k - 2*k) * len(samples)
        assert 3 * sum(map(abs, samples))**2 >= k * len(samples)**2


def check_dynamics():
    for q in range(2, 8):
        d_clocks(q)
        for d in range(1, 5):
            n = q * d + 1
            a = [[int(1 <= (j - i) % n <= d) for j in range(n)] for i in range(n)]
            mat = [[int(i == j) + q * x for j, x in enumerate(row)]
                   for i, row in enumerate(a)]
            skew = [[x - a[j][i] for j, x in enumerate(row)] for i, row in enumerate(a)]
            reduced = [[mat[i][j] - mat[i][-1] - mat[-1][j] + mat[-1][-1]
                        for j in range(n - 1)] for i in range(n - 1)]
            rank, det = d_rank_det(mat)
            assert rank == n and det % q == 1
            assert d_rank_det(reduced) == (n - 1, det)
            assert n - d_rank_det(skew)[0] == gcd(q - 1, d + 1)
            if d == 1:
                d_mwu(q, mat)
            if d <= 2:
                # Cramer's rule for the first extremal direction of (2.19).
                u = [n * F(d_rank_det([[int(i == 0) if j == k else x
                                        for j, x in enumerate(row)]
                                       for i, row in enumerate(mat)])[1], det) - F(1, n)
                     for k in range(n)]
                assert sum(u) == 0
                g = F(1, n) / (1 + max(map(abs, u)))
                w = [F(1, n) + g * t for t in u]
                assert min(w) > 0 and 1 - min(d_scores(mat, w)) == g
        for word in ([1] * (2*q + 1) + [2], [1, 2] * (q + 1)):
            d_layers(q, word)
        n = q + 2
        cyc = [[int(i == j) + q * (j == (i + 1) % n) for j in range(n)] for i in range(n)]
        assert cyc[0][1] - cyc[0][3] - cyc[2][1] + cyc[2][3] == 2 * q
        star = [[int(i == j) + q * (i != n - 1 and j == n - 1)
                 for j in range(n)] for i in range(n)]
        assert d_rank_det(star) == (n, 1)
        p = [F(2 * i + 1, n * n) for i in range(n)]
        w = p[::-1]
        gap = max(d_scores(zip(*star), p)) - min(d_scores(star, w))
        assert gap == (q - 1) * (1 - p[-1]) + 1 - w[-1]


# Section 3. Correlation, substitution and welfare.

def w_regrets(law, pay):
    """One player's obedience, coarse regrets, and total swap regret in mass units."""
    n = len(law)
    coarse = [0] * n
    obey = swap = 0
    for x, row in enumerate(law):
        scores = [sum(a * b for a, b in zip(row, r)) for r in pay]
        obey += scores[x]
        swap += max(scores) - scores[x]
        for j, gain in enumerate(scores):
            coarse[j] += gain - scores[x]
    return obey, coarse, swap


def w_dimension(law, pay, ce):
    """Rank of normalization and every tight incentive, on the positive entries."""
    basis = {}

    def add(r):
        while r:
            first = min(r)
            if first not in basis:
                basis[first] = r
                return
            b = basis[first]
            c, d = r[first], b[first]
            r = {i: d * r.get(i, 0) - c * b.get(i, 0) for i in r.keys() | b.keys()}
            r = {i: v for i, v in r.items() if v}
            if r:
                common = gcd(*r.values())
                r = {i: v // common for i, v in r.items()}

    V = range(len(law))
    cells = [(x, y) for x in V for y in V if law[x][y]]
    add({i: 1 for i in range(len(cells))})
    for s in (0, 1):
        for x in (V if ce else [None]):
            entries = [(i, pair[s], pair[1-s]) for i, pair in enumerate(cells)
                       if x is None or pair[s] == x]
            for a in V:
                r = {i: pay[a][v] - pay[u][v] for i, u, v in entries if pay[a][v] != pay[u][v]}
                if sum(c * law[cells[i][0]][cells[i][1]] for i, c in r.items()) == 0:
                    add(r)
    return len(cells) - len(basis)


def w_interval(q, d):
    n = q * d + 1
    h = gcd(n, d + 1)
    L, t = n // h, (d + 1) // h - 1
    ell = gcd(L, t)
    V = range(n)
    A = [[int(1 <= (y - x) % n <= d) for y in V] for x in V]
    pay = [[A[x][y] - q * A[y][x] for y in V] for x in V]
    uniform = [[1] * n for _ in V]
    diagonal = [[int(x == y) for y in V] for x in V]
    best = [[int((x - y) % h == 0) * (1 + ((x // h) % ell == 0)
                                         + ((y // h) % ell == 0))
             for y in V] for x in V]
    nonadjacent = [[1 - A[x][y] - A[y][x] for y in V] for x in V]
    for law, target, is_ce in ((uniform, n - 2 * d, True),
                               (diagonal, n, False),
                               (nonadjacent, n, None),
                               (best, n - 2 * (d + 1 - h), True)):
        assert all(law[x][y] == law[y][x] for x in V for y in V)
        mass = sum(map(sum, law))
        reward, coarse, swap = w_regrets(law, pay)
        assert max(coarse) <= 0
        if is_ce is not None:
            assert (swap == 0) == is_ce
        if law is nonadjacent:
            assert max(coarse) < 0
        welfare = 1 + F(2 * reward, mass * (q - 1))
        assert welfare == F(target, n)
        assert mass * welfare == sum(law[x][y] * nonadjacent[x][y] for x in V for y in V)
    if n <= 9:
        assert w_dimension(uniform, pay, False) == (n - 1) ** 2 - 2
        assert w_dimension(uniform, pay, True) == 0
        assert w_dimension(nonadjacent, pay, False) == n * (n - 2 * d) - 1
    if n <= 9 or n == 16:
        optimal = [[int((x - y) % h == 0) for y in V] for x in V]
        assert w_dimension(optimal, pay, True) == h * ell ** 2 - 1
    if d == 1:
        # A nonproduct zero-sum CCE. The cyclic perturbation has zero sum
        # and zero payoff against I+qA in each row.
        M = [[int(x == y) + q * A[x][y] for y in V] for x in V]
        shift = [q, -1, 1 - q] + [0] * (n - 3)
        joint = [[q + shift[(y - x) % n] for y in V] for x in V]
        for law, payoff, sgn in ((joint, [[-a for a in r] for r in M], -1),
                                  (list(zip(*joint)), list(zip(*M)), 1)):
            score, coarse, swap = w_regrets(law, payoff)
            assert score == sgn * sum(map(sum, law)) and not any(coarse) and swap > 0


def w_closed(A, m):
    """Trace of A^m with explicit checks at every shorter positive length."""
    V = range(len(A))
    paths = [[int(i == j) for j in V] for i in V]
    edges = [(i, j) for i in V for j in V if A[i][j]]
    for k in range(1, m + 1):
        new = [[0] * len(A) for _ in V]
        for i, j in edges:
            for x in V:
                new[x][j] += paths[x][i]
        paths = new
        trace = sum(paths[i][i] for i in V)
        if k < m:
            assert trace == 0
    return trace


def w_composition(q):
    m = q + 1
    # Base C_m, one child C_m, one independent pair, remaining singletons.
    size = [m, 2] + [1] * (m - 2)
    block = [j for j, count in enumerate(size) for _ in range(count)]
    V = range(len(block))
    B = [[int((j - i) % m == 1) for j in range(m)] for i in range(m)]
    A = [[int(B[block[x]][block[y]] or (x < m and y < m and B[x][y]))
          for y in V] for x in V]
    assert w_closed(A, m) == m + m * m * 2
    if q > 5:
        return
    # Compare (3.6)-(3.7) with direct switches on a dependent three-player law.
    # The focal player's two interactions have different coefficients.
    def edge(t, graph, x, y):
        return (t + 1) * graph[x][y] - (q + t) * graph[y][x] + (2 * t - 1) * (x == y)

    local = [[0] * len(V) for _ in V]
    direct = [[0] * len(V) for _ in V]
    marg = [[[0] * len(V) for _ in range(2)] for _ in V]
    for x, y, z in product(V, repeat=3):
        mass = 1 + (x * y + y * z + z + x) % 7
        marg[x][0][y] += mass
        marg[x][1][z] += mass
        old = edge(0, A, x, y) + edge(1, A, x, z)
        for a in V:
            direct[x][a] += mass * (edge(0, A, a, y) + edge(1, A, a, z) - old)
    for x in V:
        for t, row in enumerate(marg[x]):
            coarse = [sum(row[y] for y in V if block[y] == j) for j in range(m)]
            for a in V:
                i = block[a]
                local[x][a] += sum(edge(t, B, i, j) * coarse[j] for j in range(m) if j != i)
                local[x][a] += sum(edge(t, A, a, y) * row[y] for y in V if block[y] == i)
        assert direct[x] == [u - local[x][x] for u in local[x]]


def check_welfare():
    for q in range(2, 10):
        for d in (1, 2, 3, 5, 9):
            w_interval(q, d)
        w_composition(q)
        m = q + 1
        for N in (2, 3, 5):
            n = m * N
            V = range(n)
            A = [[int((y - x) % n in (1, N)) for y in V] for x in V]
            assert w_closed(A, m) == n
            assert all(sum(r) == 2 for r in A) and all(sum(r) == 2 for r in zip(*A))
            assert all(A[i * N][((i + 1) % m) * N] for i in range(m))
            # The uniform Nash law and a perfect cycle witness (3.17).
            link = m * F(sum(map(sum, A)), n * n)
            assert F(m) / link == F(n, 2) and F(m) / (m - link) == F(n, n - 2)
    print("3. Interval CE and CCE, polymatrix switches, cyclic prices and substitution passed")


# Section 4. Directed incentives, service guarantees and auctions.
def m_horizon(q):
    # Exact-length cheapest deviations from type 0, excluding trivial reports.
    n = q + 1
    costs = [0] + [None] * q
    for length in range(1, n + 1):
        costs = [min((c + (-1 if (y - x) % n == 1 else q - 1)
                     for x, c in enumerate(costs) if x != y and c is not None),
                     default=None) for y in range(n)]
        if length < n:
            assert costs[0] is None or costs[0] >= 0
        else:
            assert costs[0] == -n


def m_service(q, steps):
    sizes = tuple(q * d + 1 for d in steps)
    vertices = list(product(*(range(n) for n in sizes)))
    levels = len(steps)

    def shift(y, j, a):
        return y[:j] + ((y[j] + a) % sizes[j],) + y[j + 1:]

    def value(x, y):
        for i, n in enumerate(sizes):
            if x[i] != y[i]:
                return q if (y[i] - x[i]) % n <= steps[i] else 0
        return 1

    score = {(x, y): value(x, y) for x in vertices for y in vertices}
    cap = F(q, q + levels * (q - 1))
    for y in vertices:
        targets = [shift(y, j, d) for j, d in enumerate(steps)]
        preds = [shift(y, j, -1) for j in range(levels)]
        # Every forwarding choice has at least levels-1 unit predecessors
        # valuing it at q. Only endpoints attain equality.
        for z in vertices:
            if score[y, z] == q:
                j = next(j for j in range(levels) if y[j] != z[j])
                endpoint = (z[j] - y[j]) % sizes[j] == steps[j]
                assert sum(score[x, z] for x in preds) == q * (levels - endpoint)
        forward = {x: sum(score[x, z] for z in targets) for x in vertices}
        for h in (F(0), cap / 2, cap, (1 + cap) / 2):
            truth = q - (q - 1) * h
            assert h + (1 - h) * forward[y] / levels == truth
            # Clear denominators for all unrestricted-report comparisons.
            a, b = h.numerator, h.denominator
            lhs = levels * (q * b - (q - 1) * a)
            slack = {x: lhs - levels * a * score[x, y] - (b - a) * forward[x]
                     for x in vertices}
            assert (min(slack.values()) >= 0) == (h <= cap)
            assert all(slack[x] == levels * b * (q * (1 - h) / levels - (q - 1) * h)
                       for x in preds)
            if h == cap:
                assert all(slack[x] == 0 for x in preds)


def m_gap(q):
    n = 2 * q + 1
    out = [{(y + 1) % n, (y + 2) % n} for y in range(n)]
    out[0].remove(2)
    chosen = [1] + [(y + 2) % n for y in range(1, n)]
    arcs = [(x, y) for x in range(n) for y in out[x]]
    overlaps = {(x, y) for x, y in arcs if chosen[y] in out[x]}
    assert overlaps == {(n - 1, 0)} and out[0] <= out[n - 1]
    reached = {0}
    for length in range(q + 1):
        assert n - 1 not in reached
        reached = reached.union(*(out[x] for x in reached))
    assert n - 1 in reached
    gamma = F(q + 1, q + 2)
    cap = q * gamma / (q - 1 + q * gamma)
    for h in (cap, (1 + cap) / 2):
        welfare = q - (q - 1) * h
        prices = [welfare] * n
        edges = [(x, y, welfare - q * h - q * (1 - h) * ((x, y) in overlaps))
                 for x, y in arcs]
        # Distances to the terminal give the greatest IR prices when feasible.
        for _ in range(n - 1):
            old = prices.copy()
            for x, y, cost in edges:
                prices[x] = min(prices[x], old[y] + cost)
        feasible = all(prices[x] - prices[y] <= c for x, y, c in edges)
        assert feasible == (h == cap)
        if feasible:
            assert min(prices) < welfare and max(prices) == welfare


def m_interval_optimum(bids, d):
    n = len(bids)

    def path(first, last):
        table = [0] * (d + 1)
        for j in range(first, last + 1):
            table.append(max(table[-1], bids[j % n] + table[-1 - d]))
        return table[-1]

    return max([path(d + 1, n - 1)] +
               [bids[i] + path(i + d + 1, i + n - d - 1) for i in range(d + 1)])


def m_auction(q, d):
    n = q * d + 1
    indices = range(n)
    subsets = range(1 << n)
    feasible = []
    for mask in subsets:
        winners = tuple(i for i in indices if mask >> i & 1)
        if all(d < j - i < n - d for i, j in combinations(winners, 2)):
            feasible.append(winners)

    def solve(bids):
        best, winners = max((sum(bids[i] for i in s), s) for s in feasible)
        assert best == m_interval_optimum(bids, d)
        return best, winners

    low, high = 2, 5
    profiles = [[high if mask >> i & 1 else low for i in indices] for mask in subsets]
    welfare = []
    pivot = []
    for bids in profiles:
        total, winners = solve(bids)
        welfare.append(total)
        excluded = [solve(bids[:i] + [0] + bids[i + 1:])[0] for i in indices]
        payments = [excluded[i] - total + bids[i] * (i in winners) for i in indices]
        assert all(0 <= payments[i] <= (i in winners) * bids[i] for i in indices)
        assert sum(payments) == sum(excluded) - (n - 1) * total
        pivot.append(sum(payments))
    assert pivot[0] == welfare[0] == low * (n // (d + 1))
    for a, b in ((1, 4), (2, 5), (1, 2)):
        # High probability a/b. Virtual values are scaled by b-a.
        virtual = []
        winners = []
        for bids in profiles:
            scores = [(b - a) * high if bid == high else b * low - a * high
                      for bid in bids]
            val, win = solve(scores)
            virtual.append(val)
            winners.append(win)
        rev = surplus = benchmark = vcg = 0
        for mask, bids in enumerate(profiles):
            k = mask.bit_count()
            weight = a ** k * (b - a) ** (n - k)
            payments = 0
            for i in indices:
                xl = int(i in winners[mask & ~(1 << i)])
                xh = int(i in winners[mask | (1 << i)])
                tl, th = low * xl, high * xh - (high - low) * xl
                assert low * xl - tl >= low * xh - th
                assert high * xh - th >= high * xl - tl >= 0
                payments += th if mask >> i & 1 else tl
            rev += weight * payments
            surplus += weight * virtual[mask]
            benchmark += weight * welfare[mask]
            vcg += weight * pivot[mask]
            if a * high > b * low:
                size = solve([(bid == high) for bid in bids])[0]
                assert payments == high * size == sum(bids[i] for i in winners[mask])
        assert F(rev, benchmark) == F(surplus, (b - a) * benchmark)
        assert 0 <= vcg <= rev <= benchmark


def check_mechanisms():
    for q in range(2, 12):
        m_horizon(q)
        m_gap(q)
        m_service(q, (3,))
        if q <= 5:
            m_service(q, (1, 2))
        if q <= 3:
            m_service(q, (1, 1, 1))
    for q, d in ((2, 2), (3, 2), (4, 2), (7, 1)):
        m_auction(q, d)
    print("4. Incentive horizons, interval service, VCG and virtual surplus passed")


# Sections 5-7. Rows are integer bit sets, with the tail indexing the row.
def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def mask_of(items):
    mask = 0
    for j in items:
        mask |= 1 << j
    return mask


def reverse(out):
    inc = [0] * len(out)
    for i, row in enumerate(out):
        for j in members(row):
            inc[j] |= 1 << i
    return inc


def graph_checks(q, out, inc):
    n = len(out)
    full = (1 << n) - 1
    assert len(set(map(int.bit_count, out))) > 1
    assert len(set(map(int.bit_count, inc))) > 1
    assert any(a.bit_count() != b.bit_count() for a, b in zip(out, inc))
    for adj in (out, inc):
        reached = active = 1
        while active:
            i = (active & -active).bit_length() - 1
            active ^= 1 << i
            active |= adj[i] & ~reached
            reached |= adj[i]
        assert reached == full
    # Exact length powers, Boolean arithmetic. Equal rows are evaluated once.
    paths = [1 << i for i in range(n)]
    for length in range(1, q + 2):
        cache = {}
        for row in set(out):
            reached = 0
            for j in members(row):
                reached |= paths[j]
            cache[row] = reached
        paths = [cache[row] for row in out]
        assert any((row >> i) & 1 for i, row in enumerate(paths)) == (length == q + 1)
    # Every module containing {0,i} must contain all their distinguishers,
    # and then all distinguishers of 0 and each newly forced vertex.
    diff = [(out[i] ^ out[0]) | (inc[i] ^ inc[0]) for i in range(n)]
    for i in range(1, n):
        forced, todo = 1 | (1 << i), 1 << i
        while todo and forced != full:
            bit = todo & -todo
            todo -= bit
            more = diff[bit.bit_length() - 1] & ~forced
            forced |= more
            todo |= more
        assert forced == full
    # Modules avoiding 0 survive refinement by every external splitter.
    parts = [full ^ 1]
    while parts:
        block = parts.pop()
        if block.bit_count() < 2:
            continue
        for i in members(full ^ block):
            a, b = block & out[i], block & inc[i]
            split = a if a and a != block else b
            if split and split != block:
                parts.extend((split, block ^ split))
                break
        else:
            raise AssertionError(("module", tuple(members(block))))


def rate_knots(q, b, m, d):
    """Pair the consecutive curvature atoms. Work in exact rational rates."""
    h = q * b + 1
    assert 3 <= m <= h and d >= h
    sizes = [q * (d + j) + 1 for j in range(m)]
    f = [F(1, n) for n in sizes]
    start = d + b * sizes[-1] + h + 1
    c = f[-2] - f[-1]
    last = start + m - 1 + f[-1] / c
    assert last == start + m - 1 + F(sizes[-2], q)
    assert last < start + 2 * (d + m) < d + (h + 2) * b * sizes[0]
    weights = [(last, c)]
    jumps = [f[j - 1] - 2 * f[j] + f[j + 1] for j in range(1, m - 1)]
    assert all(a > 0 for a in jumps)
    for i in range(0, len(jumps), 2):
        u, v = jumps[i], jumps[i + 1] if i + 1 < len(jumps) else F(0)
        weights.append((start + 1 + i + v / (u + v), u + v))
    assert len(weights) == (m + 1) // 2
    assert all(t < start + m - 1 for t, _ in weights[1:])
    values = [sum(w * max(0, t - start - j) for t, w in weights) for j in range(m)]
    assert values == f
    return sizes, start, weights


def local_swap(q, width):
    """Numerator of (5.10) and actual Gram matrix of the centered columns."""
    n = q * width + 1
    mat = [[int(i == j) + q * (1 <= (j - i) % n <= width)
            for j in range(n)] for i in range(n)]
    num = [[q - mat[j][i] for j in range(n)] for i in range(n)]
    gram = [[sum((row[i] - 1) * (row[j] - 1) for row in mat)
             for j in range(n)] for i in range(n)]
    assert all(sum(r) == n * (q - 1) for r in num)
    assert d_rank_det(gram)[0] == n - 1
    assert min(map(min, gram)) < 0
    for i, j in product(range(n), repeat=2):
        assert n * (q - 1) - sum(num[i][a] * mat[a][j] for a in range(n)) == gram[i][j]
    return num, gram


def composite_swap(q, b, d, cls, cells, core, inc):
    """Compare (5.11) as quadratic forms, including off-diagonal coefficients."""
    h, count = len(cells), len(core)
    base, gram = local_swap(q, b)
    local = {j: local_swap(q, d + j) for j in set(cls)}
    den = h * (q - 1)**2 * lcm(*map(len, cells))
    ids = [(i, a) for i, cell in enumerate(cells) for a in range(len(cell))]
    rows = []
    for y, (i, a) in enumerate(ids):
        row = []
        for x, (j, c) in enumerate(ids):
            scale = den // (h * (q - 1)**2 * len(cells[j]))
            factor = local[cls[j]][0][a][c] if i == j else q - 1
            val = base[i][j] * factor * scale
            assert val >= 0 and not (val and inc[y] >> x & 1)
            row.append(val)
        assert sum(row) == den and row[y] > 0
        rows.append(row)
    inputs = [list(members(v & ((1 << count) - 1))) for v in inc[:count]]
    costs = [[row[j] + q * sum(row[k] for k in inputs[j]) for j in range(count)]
             for row in rows]
    for x, (i, a) in enumerate(ids):
        for y, (j, c) in enumerate(ids):
            rhs = gram[i][j] * (den // (h * (q - 1)))
            if i == j:
                rhs += local[cls[i]][1][a][c] * (den // (h * (q - 1) * len(cells[i])))
            assert 2 * den - costs[x][y] - costs[y][x] == 2 * rhs
    return rows, costs, den


def separation(q, b, m, variant):
    h = q * b + 1
    d = h
    cls = [i % m for i in range(h)]
    sizes, start, knots = rate_knots(q, b, m, d)
    cells, groups, parent, tau = [], [], {}, {}
    n = 0
    for j in cls:
        cells.append(range(n, n + sizes[j]))
        n += sizes[j]
    core = range(n)
    core_mask = (1 << n) - 1
    for i, j in enumerate(cls):
        future = [(i + a) % h for a in range(1, b + 1)]
        multiplicity = h + 1 + b * sizes[-1] - sum(len(cells[k]) for k in future)
        if variant == "B":
            multiplicity += m - 1 - j
        first = n
        for x in cells[i]:
            for label in range(multiplicity):
                parent[n] = (x, label)
                tau[n] = cells[i][(x - cells[i].start + 1) % sizes[j]]
                n += 1
        groups.append(range(first, n))
    out, weights = [0] * n, [F(0)] * n
    for i, j in enumerate(cls):
        future = [(i + a) % h for a in range(1, b + 1)]
        core_next = mask_of(x for k in future for x in cells[k])
        ext_next = mask_of(z for k in future for z in groups[k])
        cell = cells[i]
        e = d + j
        for x in cell:
            out[x] = core_next | mask_of(cell[(x - cell.start + a) % len(cell)]
                                         for a in range(1, e + 1))
            weights[x] = F(1, h * len(cell))
        for z in groups[i]:
            x, label = parent[z]
            omitted = groups[(i + 1) % h][label]
            out[x] |= 1 << z
            out[z] = core_next | (ext_next ^ (1 << omitted))
            out[z] |= mask_of(cell[(x - cell.start + a) % len(cell)] for a in range(1, e + 2))
        assert all(out[x].bit_count() == start + (j if variant == "A" else m - 1)
                   for x in cell)
    inc = reverse(out)
    graph_checks(q, out, inc)
    assert sum(weights) == 1 and len(set(weights[:len(core)])) == m
    for x in range(n):
        score = weights[x] + q * sum(weights[y] for y in members(out[x] & core_mask))
        load = weights[x] + q * sum(weights[y] for y in members(inc[x] & core_mask))
        assert (score - weights[x]) * (q + 1) > q
        if x in core:
            assert score == load == 1
        else:
            p = parent[x][0]
            assert out[x].bit_count() > start + 2 * (d + m)
            assert score == 1 + (q - 1) * weights[p] and load == q * weights[p] < 1
    if variant == "A":
        # Recover each FTRL response by its simplex stationarity conditions.
        degree = list(map(int.bit_count, out))
        mixed = [F(0)] * n
        total = F(0)
        for t, c in knots:
            raw = [max(F(0), t - k) for k in degree]
            z = sum(raw)
            eta = F(n, q) / z
            level = (1 + q * t) / n - 1 / (n * eta)
            for x, val in enumerate(raw):
                grad = F(1 + q * degree[x], n) + (val / z - F(1, n)) / eta
                assert grad == level if val else grad >= level
                mixed[x] += c * val
            total += c * z
        assert total == h and [a / total for a in mixed] == weights
    else:
        assert len({out[x].bit_count() for x in core}) == 1
        assert len({weights[x] for x in core}) > 1
    rows, costs, den = composite_swap(q, b, d, cls, cells, core, inc)
    # Check the determinant bound on both strict exterior gaps.
    mat = [[int(i == j) + q * (out[i] >> j & 1) for j in core] for i in core]
    rank, det = d_rank_det(mat)
    assert rank == len(core) and det % q == 1
    for z, y in tau.items():
        delta = weights[parent[z][0]]
        assert abs(det) * (q - 1) * delta >= 1
        assert abs(det) * (1 - q * delta) >= 1
        # F is nonnegative entry by entry. The omitted diagonal of M supplies
        # a positive diagonal term of the entrywise nonnegative remainder.
        assert inc[z] & core_mask == 1 << parent[z][0]
        assert not (inc[z] & core_mask & ~inc[y])
        assert rows[y][parent[z][0]] == 0 and rows[y][y] > 0
        assert costs[y][y] - q * rows[y][parent[z][0]] >= rows[y][y]
    assert all(sum(weights[x] * rows[x][y] for x in core) == den * weights[y] for y in core)
    for i, cell in enumerate(cells):
        # Earlier tests: independent incoming reports, clique mass bound,
        # and an explicit cycle in every open out-neighborhood.
        e = d + cls[i]
        prev = mask_of(groups[i - 1])
        assert all(not (prev & out[z]) for z in groups[i - 1])
        assert all(inc[x] & prev == prev for x in cell)
        assert q * prev.bit_count() * e > h * len(cell)
        assert all(out[x] >> y & 1 for x, y in combinations(cell[:e + 1], 2))
        next_cell = cells[(i + 1) % h]
        step = d + cls[(i + 1) % h]
        cyc = [next_cell[j * step] for j in range(q + 1)]
        assert all(out[x] >> y & 1 for x, y in zip(cyc, cyc[1:] + cyc[:1]))
        longer = cyc[:1] + [next_cell[1]] + cyc[1:]
        assert all(out[x] >> y & 1 for x, y in zip(longer, longer[1:] + longer[:1]))
        sub = mask_of(cyc)
        assert all(out[x] & sub == sub for x in (*cell, *groups[i]))
    # On a perturbed law, check (5.9a) on all columns by squaring positive excess.
    beta = F(1, len(core) + 1)
    signal = next(iter(tau))
    j0 = tau[signal]
    w = [(1 - beta) * a for a in weights]
    w[signal] += beta
    image = [(1 - beta) * weights[x] + beta * F(rows[j0][x], den) for x in core]
    assert sum(image) == 1
    eps = 1 - min(w[x] + q * (sum(w[y] for y in members(out[x] & core_mask)) +
                               beta * (out[x] >> signal & 1)) for x in range(n))
    assert eps > 0
    for x in range(n):
        y = tau.get(x, x)
        diag = 1 - F(costs[y][y], den)
        excess = q * sum(image[j] for j in members(inc[x] & core_mask)) - 1 - eps
        if x in core:
            excess += image[x]
        assert diag >= 0 and max(0, excess)**2 <= 4 * diag * eps
    return n


def skew_payoffs(out, inc, w):
    return [sum(w[j] for j in members(a)) - sum(w[j] for j in members(b))
            for a, b in zip(out, inc)]


def blindness(q, r):
    g = q + 1
    d = r * g + 1
    n = q * d + 1
    k = gcd(n, 2 * g)
    C = (1 << n) - 1
    Z = C << n
    V = range(2 * n)
    values = {}
    signature = None
    base_edges = 0
    for bits in range(1 << r):
        omitted = {g * (j + 1) for j in range(r) if bits >> j & 1}
        out = [mask_of((i + j) % n for j in range(1, d + 1) if j not in omitted)
               | 1 << (n + (i + 1) % n) for i in range(n)]
        out += [mask_of((i + j) % n for j in range(d + 2)) for i in range(n)]
        inc = reverse(out)
        graph_checks(q, out, inc)
        edge_count = sum(map(int.bit_count, out))
        if not bits:
            base_edges = edge_count
        assert edge_count == base_edges - n * len(omitted)
        v = F(1 + q * (d - len(omitted)), n)
        assert v == 1 - F(q * len(omitted), n)
        assert (v == 1) == (bits == 0)
        for i in V:
            score = F(int(i < n) + q * (out[i] & C).bit_count(), n)
            load = F(int(i < n) + q * (inc[i] & C).bit_count(), n)
            if i < n:
                assert score == load == v
            else:
                assert score > v > load
        # All gains for deviations from any skew equilibrium are determined
        # by these columns; compress every invariant input on a basis.
        masks = [mask_of(range(off + a, off + n, k)) for off in (0, n) for a in range(k)]
        compressed = tuple(tuple((out[i] & mask).bit_count() - (inc[i] & mask).bit_count()
                                 for mask in masks) for i in V)
        sig = (tuple(i & Z for i in out), tuple(i & Z for i in inc), compressed)
        if signature is None:
            signature = sig
        assert sig == signature
        assert all(compressed[i] == compressed[(i // n) * n + (i % n) % k] for i in V)
        assert [sum(s) for s in compressed] == [-d - 1] * n + [d + 1] * n
        z_pay = skew_payoffs(out, inc, [0] * n + [1] * n)
        assert z_pay == [-d - 1] * n + [0] * n
        a = [1 + ((i * 7 + bits) % 11) for i in range(n)]
        test = skew_payoffs(out, inc, [0] * n + a)
        assert test == [a[(i + 1) % n] - sum(a[(i - j) % n] for j in range(d + 2))
                        for i in range(n)] + [0] * n
        probe = [int(0 < i <= r * g and i % g == 0) for i in V]
        pay = skew_payoffs(out, inc, probe)
        gain = F(pay[0] - pay[n], r)
        assert gain == -F(len(omitted), r)
        assert 1 + F(q * r, n) * gain == v
        assert values.setdefault(gain, v) == v
        if r == 1:
            # Recover all signs from a single labelled mixed experiment.
            ternary = [3**i for i in V]
            scores = skew_payoffs(out, inc, ternary)
            assert sum(a * b for a, b in zip(ternary, scores)) == 0
            for i, total in enumerate(scores):
                recovered = 0
                for j in V:
                    digit = (total + 1) % 3 - 1
                    total = (total - digit) // 3
                    if digit == 1:
                        recovered |= 1 << j
                assert recovered == out[i] and not total
    assert len(values) == len(set(values.values())) == r + 1
    # The single-deletion payoff difference has kernel exactly the k classes.
    if n <= 70:
        diff = [[int((i - j) % n == g) - int((j - i) % n == g) for j in range(n)]
                for i in range(n)]
        assert d_rank_det(diff)[0] == n - k


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_dynamics()
    print("2. Dynamics, determinant, extremal directions and regret examples passed")
    check_welfare()
    check_mechanisms()
    for q in range(2, 13):
        for b in range(1, 8):
            h = q * b + 1
            for m in {3, h, max(3, h - 1)}:
                rate_knots(q, b, m, h)
    orders = [separation(q, b, m, variant) for q, b, m in ((2, 1, 3), (3, 1, 4), (2, 2, 5))
              for variant in "AB"]
    print("5-6. Rate mixtures, swap matrices, prime separations passed at orders", orders)
    for q in range(2, 8):
        for r in (1, 2, 3):
            blindness(q, r)
    print("7. All 84 labelled learning and recovery instances passed")
    print("DATG 73: all finite exact checks passed")


if __name__ == "__main__":
    main()
