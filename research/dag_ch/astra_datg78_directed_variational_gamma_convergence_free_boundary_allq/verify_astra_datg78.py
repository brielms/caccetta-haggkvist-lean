"""Exact finite checks for Directed energies, contact forces and the weighted girth game.

Run with -B -W error. No input files, external modules, approximate arithmetic,
random choices, optimizers or generated tables are needed.
"""
from fractions import Fraction as F


def solve(matrix, rhs):
    """Gauss-Jordan solve with one or more right-hand sides."""
    n = len(matrix)
    a = [list(map(F, row + y)) for row, y in zip(matrix, rhs)]
    for j in range(n):
        k = next(i for i in range(j, n) if a[i][j])
        a[j], a[k] = a[k], a[j]
        pivot = a[j][j]
        a[j] = [v / pivot for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i] = [x - c * y for x, y in zip(a[i], a[j])]
    assert all(a[i][j] == int(i == j) for i in range(n) for j in range(n))
    return [row[n:] for row in a]


def matvec(matrix, v):
    return [sum(a * b for a, b in zip(row, v)) for row in matrix]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def inverse(matrix):
    return solve(matrix, [[int(i == j) for i in range(len(matrix))]
                          for j in range(len(matrix))])


def check_contacts():
    """A nonempty exterior on both sides, exact perturbation and regularizer data."""
    for q in range(2, 13):
        g = q + 1
        # Block contacts T,S from the defective interval.
        k = 2 * q + 1
        d = (4 * k + 2) * q
        n = q * d + 1
        S = [i * n // k for i in range(k)]
        T = [(i - 1) % n for i in S]
        def entry(i, j):
            return int(i == j) + q * int(0 < (j - i) % n <= (1 if i in T else d))
        C = [[entry(i, j) for j in S] for i in T]
        assert all(C[i][j] == q * int(i == j) for i in range(k) for j in range(k))
        def border(B):
            return [row + [-1] for row in B] + [[1] * k + [0]]
        inv = inverse(border(C))
        K = max(sum(map(abs, row)) for row in inv)
        x = [row[-1] for row in inv]
        v = F(q, k)
        assert x == [F(1, k)] * k + [v]
        eta = F(1, 100 * k ** 3 * q)
        mu, margin = F(1, k), F(q - 1, k)
        D = K * eta / (1 - K * k * eta)
        assert K * k * eta < 1 and D < mu and eta + (1 + k * q) * D < margin
        C[0][0] += eta
        y = solve(border(C), [[0]] * k + [[1]])
        w = [r[0] for r in y[:-1]]
        val = y[-1][0]
        assert sum(w) == 1 and val == 1 / (F(k - 1, q) + 1 / (q + eta))
        assert max(abs(u[0] - b) for u, b in zip(y, x)) <= D
        assert 0 < val - v <= eta
        diff = matvec(inv, [-x[0]] + [0] * k)
        assert diff[-1] == x[0] ** 2
        for i in range(n):
            s = sum(entry(i, j) * a for j, a in zip(S, w)) + eta * w[0] * (i == T[0])
            assert (s == val if i in T else s > val)
            # Every T row has only its diagonal and one head.
            l = w[T.index(i)] if i in T else (q + eta * (i == S[0])) * w[S.index(i)] if i in S else F(0)
            assert (l == val if i in S else l < val)
        # Finite step versions of the two loss-of-attainment examples.
        for depth in (2, 5, 9):
            lower = F(1, 3)
            heights = [lower + (1 - lower) * F(2 * j + 1, 2 * depth) for j in range(depth)]
            for chosen in (min(heights), max(heights)):
                assert lower < chosen < 1
                assert abs(chosen - (lower if chosen == min(heights) else 1)) == (1 - lower) / (2 * depth)
                assert sum([q * chosen / g] * g) == q * chosen
        # Fenchel certificates with powers cleared. For the exponential dual
        # E_i = exp(-beta*s_i) are positive rationals. Products verify log identities.
        for p in (1, 2, 3, 5, 8):
            scores = [F(i + q, g) for i in range(1, g + 1)]
            A = sum(t ** (-p) for t in scores)
            gradient = [t ** (-p - 1) for t in scores]
            assert sum(a * b for a, b in zip(gradient, scores)) == A
            assert all(a ** p == (s ** (-p)) ** (p + 1) for a, s in zip(gradient, scores))
            # Strict monotonicity after raising to p(p+1).
            assert A ** (p + 1) > sum(t ** (-p - 1) for t in scores) ** p
            assert F(1, g) ** (p + 1) < F(1, g) ** p
            for s in scores:
                assert s ** (-p - 1) / sum(gradient) <= (min(scores) / s) ** (p + 1)
            # Uniform primal and dual on C_g give v_p^p = 1/g.
            assert F(1, sum(F(1) ** (-p) for _ in range(g))) == F(1, g)
        weights = list(range(1, g + 1))
        total = sum(weights)
        from math import prod
        assert prod(F(t, total) ** t for t in weights) * total ** total == prod(t ** t for t in weights)
        assert all(F(t, total) <= F(t, max(weights)) for t in weights)
        # The directed evaluation norm on the cycle. Only a common additive
        # circulation is free, so the nonnegative least flow has minimum zero.
        z = [F(j, g) for j in range(g)]
        assert all(z[i - 1] - z[i] == int(i == 0) - F(1, g) for i in range(g))
        f = [F(0)] * g
        for j in range(g - 1, 0, -1):
            f[j] = f[(j + 1) % g] - z[j]
        assert [max(0, f[(i + 1) % g] - f[i]) for i in range(g)] == z
        assert f[0] - sum(f) / g == sum(t * t for t in z)
    print("contacts: 11 bordered perturbations, power and Gibbs identities, sharp flow traces")


def check_spectrum():
    """Sections 2–3. Explicit cuts, rises, fluxes, projections and towers."""
    from fractions import Fraction as Rat
    from itertools import product

    def edges(n, d):
        return [(i, (i + j) % n) for i in range(n) for j in range(1, d + 1)]

    def cost(E, x, p):
        return sum(max(0, x[j] - x[i]) ** p for i, j in E)

    def cut(k, n, d):
        return sum(min(j, k, n - k) for j in range(1, d + 1))

    def grid(E, n, p, H):
        values = range(H + 1)
        return min(Rat(cost(E, x, p), min(sum(abs(y - c) ** p for y in x)
                                           for c in values))
                   for x in product(values, repeat=n) if min(x) == 0 and max(x) == H)

    rectangles = profiles = sampled = 0
    for q in range(2, 10):
        # At d=1 the flux polynomial is the negative path determinant.
        for t in range(-q - 2, 2):
            x, flux = -1, 0
            last, det = 1, 1 - t
            for i in range(1, q + 2):
                flux -= t * x
                x += flux
                if i > 1:
                    last, det = det, (2 - (i == q + 1) - t) * det - last
            assert flux == -det
        for d in range(1, 4):
            n = q * d + 1
            E = edges(n, d)
            path = [(i, j) for i, j in E if i < j]
            C, r = d * (d + 1) // 2, n // 2
            h = Rat(C, r)
            assert min(Rat(cut(k, n, d), k) for k in range(1, r + 1)) == h
            assert abs(h / n - Rat(1, q * q)) <= Rat(2, n)
            # Directed distance and the two extremal extensions for boundary {0, n-1}.
            def dist(i, j):
                return ((j - i) % n + d - 1) // d

            assert max(dist(0, j) for j in range(n)) == q
            for u in ([dist(0, j) for j in range(n)],
                      [q - dist(j, n - 1) for j in range(n)]):
                assert (u[0], u[-1]) == (0, q)
                assert max(u[j] - u[i] for i, j in E) == 1
            silent = [int(i >= n - d) for i in range(n)]
            for z in (0, Rat(1, 2), 1):
                silent[0] = z
                assert all(silent[j] <= silent[i] for i, j in E if not i or not j)
                assert max([z] + silent[1:d + 1]) + min([z] + silent[-d:]) == 2 * z
            f = [(3 * i * i + 2 * i) % (n + 1) for i in range(n)]
            M_f = [1 + f[i] + q * sum(1 + f[j] for a, j in E if a == i)
                   for i in range(n)]
            y = sorted(f)
            for p in range(1, 6):
                ordered = sum((y[j] - y[i]) ** p for i, j in path)
                if p > 1:
                    med = y[r]
                    assert h ** p * sum(abs(z - med) ** p for z in f) <= (
                        p ** p * d ** (p - 1) * cost(E, f, p))
                if p == 2:
                    assert Rat(cut(r, n, d) * n, r * (n - r)) == h * (1 + Rat(r, n - r))
                assert ordered == cost(E, y, p) <= cost(E, f, p)
                assert ordered <= sum(abs(f[j] - f[i]) ** p for i, j in path)
                assert cost(E, f, p) + cost(E, [-v for v in f], p) == sum(
                    abs(f[j] - f[i]) ** p for i, j in E)
                div, energy = [0] * n, 0
                for i, j in E:
                    a = M_f[i] * M_f[j]
                    z = a * (f[j] - f[i]) ** (p - 1) if f[j] > f[i] else 0
                    div[i] -= z
                    div[j] += z
                    energy += a * max(0, f[j] - f[i]) ** p
                assert sum(div) == 0 and sum(a * b for a, b in zip(f, div)) == energy
            if n <= 9:
                for x in product(range(3), repeat=n):
                    a, g = x.count(0), x.count(1)
                    target = cut(a, n - g, max(0, d - g))
                    assert sum(x[i] == 0 and x[j] == 2 for i, j in E) >= target
                    assert sum(abs(x[i] - x[j]) == 2 for i, j in path) >= target
                    if g == 0:
                        assert cost(E, x, 1) >= cut(a, n, d)
                    rectangles += 1
            if n <= 5:
                for H in (1, 2, 4):
                    for p in (1, 2, 3):
                        A = grid(E, n, p, H)
                        assert A == grid(path + [(j, i) for i, j in path], n, p, H)
                        if p == 1:
                            assert A == h
            # Recursion against the geometric form, with all arithmetic rational.
            b, h_b = 1, Rat(0)
            for _ in range(5):
                h_b = (C * b * b + (n % 2) * (b // 2) * h_b) / (n * b // 2)
                b *= n
                limit = Rat(2 * C, n * n - n % 2)
                assert h_b == limit * (b + n % 2)
            for e in (1, 2):
                b = q * e + 1
                if (b + 1) ** n > 100000:
                    continue
                N = n * b
                internal = [cut(k, b, e) for k in range(b + 1)]
                formula = Rat(b * b * C + (n % 2) * internal[b // 2], N // 2)
                best = None
                for parts in product(range(b + 1), repeat=n):
                    k = sum(parts)
                    if not 0 < 2 * k <= N:
                        continue
                    ext = sum(parts[i] * (b - parts[j]) for i, j in E)
                    if n >= 3 * d + 1:
                        assert ext * r >= C * min(b * k, b * b * r)
                    total = ext + sum(internal[u] for u in parts)
                    if best is None or total < best * k:
                        best = Rat(total, k)
                    if k == N // 2 and all(parts[j] >= parts[j + 1] for j in range(n - 1)):
                        assert total >= formula * k
                    profiles += 1
                assert best == formula
                if b ** n > 10000:
                    continue
                blocks = [[(i * i + 2 * j + i * j) % (n + b) for j in range(b)]
                          for i in range(n)]
                means = [Rat(sum(row), b) for row in blocks]
                var = sum(sum((u - m) ** 2 for u in row) for row, m in zip(blocks, means)) / b
                var0 = sum(u * u for u in means) - sum(means) ** 2 / n
                ext = sum(max(0, v - u) ** 2 for i, j in E
                          for u in blocks[i] for v in blocks[j])
                energy = sqdev = 0
                for x in product(*blocks):
                    energy += cost(E, x, 2)
                    sqdev += n * sum(t * t for t in x) - sum(x) ** 2
                    sampled += 1
                assert energy * b * b == ext * b ** n
                assert sqdev == b ** n * (n * var0 + (n - 1) * var)
    print("spectrum: rectangles", rectangles, "tower profiles", profiles,
          "independent representative tuples", sampled)


def check_stationary():
    """Positive spectrum of an arc with isolated vertices, even when the gap is zero."""
    # Each graph is free for the entire range of cutoffs.
    for n in range(3, 15):
        for p in (2, 3, 4, 6):
            t = p - 1
            x = [-1, 1] + [0] * (n - 2)
            level = 2 ** t
            l = F(1, n * (n - 1) ** t)
            assert l <= level
            div = [-level, level] + [0] * (n - 2)
            assert div == [level * a * abs(a) ** (p - 2) for a in x]
            assert (x[1] - x[0]) ** p == level * sum(abs(a) ** p for a in x)
            assert sum(1 for a in x if a) == 2
            # Grid residual bound for a family of non-integral rounded coordinates.
            for H in (1, 2, 4, 8):
                for k in range(H + 1):
                    u, w = F(k, H), F(2 * k + 1, 2 * H + 1)
                    assert abs(u - w) <= F(1, H)
                    v, z = -u, -w
                    change = abs((u - v) ** t - (w - z) ** t)
                    variance = abs((u ** t - w ** t) * level)
                    assert (change + variance) * H <= (2 + level) * 2 ** (t + 1) * (1 + t) + 1
        # Rational exponents t=A/C. Compare both positive magnitudes in
        # the active equations after raising them to C, on a rescaled arc.
        for top, bottom in ((1, 2), (2, 3), (5, 3)):
            scale = n ** bottom
            assert (scale - (-scale)) ** top == 2 ** top * (n ** top) ** bottom
    print("stationary levels: 48 reducible graph/exponent checks")


def check_limits():
    """Sections 4 and 5. Exact cell integrals, Fourier identities and substitution."""
    from fractions import Fraction as F
    from itertools import product

    def circle_area(offset, width):
        # Integrate 0 < offset + v-u < width vertically on the unit square.
        cuts = sorted({F(0), F(1)} | {
            x for x in (F(offset), F(offset + 1), offset - width,
                        offset + 1 - width) if 0 <= x <= 1})
        def length(u):
            return max(0, min(1, width - offset + u) - max(0, u - offset))
        return sum((y - x) * (length(x) + length(y)) / 2
                   for x, y in zip(cuts, cuts[1:]))

    def power(z, step, p):
        return sum(max(0, z[(i + step) % len(z)] - x) ** p
                   for i, x in enumerate(z))

    for q, d in product(range(2, 13), range(1, 7)):
        a = F(1, q)
        n = q * d + 1
        area = [circle_area(s, d + a) for s in range(n)]
        assert area[0] == F(1, 2)
        assert area[d] == 1 - (1 - a) ** 2 / 2 and area[d + 1] == a ** 2 / 2
        assert sum(area) == n * a
        assert all(area[s] == int(s < d) for s in range(1, n) if s not in (d, d + 1))
        assert max(q * abs(1 - a - u) + q - 1 - (q - 2) * u
                   for u in (0, 1 - a, 1)) == 2 * (q - 1)
        assert d + 1 < n and area[d + 1] > 0
        z = [F((i * i + 3 * i + 1) % 11, 10) for i in range(n)]
        for p in (1, 2, 3, 5):
            err = sum((v - int(1 <= s <= d)) * power(z, s, p)
                      for s, v in enumerate(area) if v != int(1 <= s <= d))
            assert 2 * err == (a * a * power(z, d + 1, p)
                               - (1 - a) ** 2 * power(z, d, p))
            if q == 2:
                stair = [F(0)] * n
                for i in range(3 * (n // 3)):
                    stair[i * d % n] = F(i % 3, 2)
                assert power(stair, d + 1, p) - power(stair, d, p) == (
                    n // 3) * (1 - F(1, 2 ** (p - 1)))
                assert F(n, 4 * n * n) * F(1, 2) == F(1, 8 * n)
        if n <= 11:
            total = F(0)
            for bits in product((0, 1), repeat=n):
                total += ((area[d] - 1) * power(bits, d, 1)
                          + area[d + 1] * power(bits, d + 1, 1))
            assert total / (n * n * 2 ** n) == (2 * a - 1) / (8 * n)
        # J_q(X)*(1+q*sum X^(qs)) - (J_q(X)-q*X^(q-1))
        # equals q times the all-ones polynomial modulo X^n-1.
        coeff = [0] * n
        for j in range(q):
            for s in range(1, d + 1):
                coeff[(j + q * s) % n] += q
        coeff[q - 1] += q
        assert coeff == [q] * n
        assert 2 * (sum(range(q)) - q * (q - 1)) == -q * (q - 1)
        if d >= 2:
            assert 0 < 2 * (n // (2 * q)) * q < n

    def arc(i, j, n, d, depth):
        for r in reversed(range(depth)):
            gap = (j // n ** r - i // n ** r) % n
            if gap:
                return gap <= d
        return False

    # Clone rows and the projection identities on first-digit indicators.
    for q in range(2, 8):
        for d, m, b in ((1, 2, 2), (2, 2, 1), (2, 1, 3)):
            n = q * d + 1
            N = n ** m
            L = b * N
            tau = F(b - 1, L)
            h = L // n
            sums = [0] * L
            for i in range(L):
                row = [int(i == j) + q * int(arc(i // b, j // b, n, d, m))
                       for j in range(L)]
                assert sum(row) == L * (1 - tau)
                sums = [u + v for u, v in zip(sums, row)]
                for k in range(n):
                    got = F(sum(row[k * h:(k + 1) * h]), L)
                    diff = (k - i // h) % n
                    assert got == (F(1, n) - tau if diff == 0 else
                                   F(q * int(diff <= d), n))
            assert all(s == L * (1 - tau) for s in sums)
            assert F(N * sum(arc(i, 0, n, d, 1) for i in range(n)),
                     (N * n) ** 2) == F(d, N * n * n)
            if b == 1:
                assert F(q - 1, q) + 1 - F(1, q) == 2 * (1 - F(1, q))
        assert max(min(F(j, 2 * q), 1 - F(j, 2 * q))
                   for j in range(2 * q + 1)) == F(1, 2)

    def subst(q, tight):
        g = q + 1
        sizes = [1 if i % 3 == 0 else g if i % 3 == 1 or tight else 2
                 for i in range(g)]
        vertices = [(i, k) for i, size in enumerate(sizes) for k in range(size)]
        L = len(vertices)
        labels = [F(1, 2) if size == 2 else F(1) for size in sizes]
        alpha = [F(size, L) for size in sizes]
        def inner(i, k, l):
            return sizes[i] == g and (l - k) % g == 1
        edges = [(x, y) for x in vertices for y in vertices
                 if (y[0] - x[0]) % g == 1 or
                 (x[0] == y[0] and inner(x[0], x[1], y[1]))]
        u = {(i, k): ((2 * k + 5 * i) % 9) - 4 for i, k in vertices}
        def rise(x, y):
            return max(0, u[y] - u[x])
        top = max([0] + [rise(x, y) for x, y in edges])
        for p in (1, 2, 4):
            total, maximum = F(0), 0
            derivative = {x: F(0) for x in vertices}
            for i in range(g):
                for j in (i, (i + 1) % g):
                    values = []
                    for k in range(sizes[i]):
                        for l in range(sizes[j]):
                            if i == j and not inner(i, k, l):
                                continue
                            x, y = (i, k), (j, l)
                            gap = rise(x, y)
                            values.append(gap)
                            if p > 1:
                                derivative[x] -= alpha[j] * gap ** (p - 1) / sizes[j]
                                derivative[y] += alpha[i] * gap ** (p - 1) / sizes[i]
                    total += (alpha[i] * alpha[j] * sum(v ** p for v in values)
                              / (sizes[i] * sizes[j]))
                    if i == j:
                        maximum = max([maximum] + values)
                    else:
                        maximum = max(maximum, max(u[j, l] for l in range(sizes[j]))
                                      - min(u[i, k] for k in range(sizes[i])))
            assert total == F(sum(rise(x, y) ** p for x, y in edges), L * L)
            assert maximum == top
            if p > 1:
                direct = {x: 0 for x in vertices}
                for x, y in edges:
                    direct[x] -= rise(x, y) ** (p - 1)
                    direct[y] += rise(x, y) ** (p - 1)
                assert all(derivative[x] == F(direct[x], L) for x in vertices)

        for sign in (1, -1):
            for mode in range(3):
                if mode == 0:
                    law = {(i, k): F(1, g * sizes[i]) for i, k in vertices}
                elif mode == 1:
                    law = {(i, k): F(int(i == k == 0)) for i, k in vertices}
                else:
                    weights = {x: abs(u[x]) + 1 for x in vertices}
                    law = {x: F(t, sum(weights.values())) for x, t in weights.items()}
                scores = law.copy()
                for x, y in edges:
                    if sign == 1:
                        scores[x] += q * law[y]
                    else:
                        scores[y] += q * law[x]
                floor = min if sign == 1 else max
                t = floor(scores.values())
                mass = [sum(law[i, k] for k in range(s)) for i, s in enumerate(sizes)]
                penalty = F(0)
                for i, size in enumerate(sizes):
                    ext = q * mass[(i + sign) % g]
                    slack = sign * (ext + labels[i] * mass[i] - t)
                    observed = {k for k in range(size) if scores[i, k] == t}
                    if mass[i]:
                        local = [(law[i, k] + q * sum(law[i, j] for j in range(size)
                                  if (inner(i, k, j) if sign == 1 else inner(i, j, k))))
                                 / mass[i] for k in range(size)]
                        deficit = sign * (labels[i] - floor(local))
                        assert deficit >= 0 and slack >= mass[i] * deficit
                        level = labels[i] - sign * slack / mass[i]
                        assert observed == {k for k, v in enumerate(local) if v == level}
                    else:
                        local = [F(0)] * size
                        assert observed == (set(range(size)) if ext == t else set())
                    for k, v in enumerate(local):
                        assert scores[i, k] == ext + mass[i] * v
                        penalty += alpha[i] * max(0, 1 - ext - mass[i] * v) ** 2 / size
                assert penalty == F(sum(max(0, 1 - v) ** 2 for v in scores.values()), L)
                if tight and mode == 0:
                    assert set(scores.values()) == {F(1)}
    for q in range(2, 9):
        subst(q, False)
        subst(q, True)
    print("Limits: 66 circle grids, 18 cloned towers, 14 heterogeneous substitutions")


def check_mixed():
    """Two component game. Exponential values are tested before taking logarithms."""
    cases = 0
    for q in range(2, 16):
        for p in range(1, 7):
            c = q + 1
            m = c ** (p + 1)
            d = (m - 1) // q
            assert 1 + q * d == m
            u = F(c, 1 + c)
            # Cleared inverse value, aggregate gradient, and Renyi dual.
            assert m * u ** (-p) + (1 - u) ** (-p) == (1 + c) ** (p + 1)
            assert m * u ** (-p - 1) == (1 - u) ** (-p - 1)
            assert (F(1, 2 * m) * m) == F(1, 2)
            assert m ** p * c ** (p + 1) == m ** (p + 1)
            # exp(beta) = c, m, m^3. The first optimum is at the boundary.
            for exp_beta, odds in ((c, 1), (m, 1), (m ** 3, 2)):
                if odds == 1:
                    left, right = F(m, exp_beta), F(1)
                    assert left >= right and left + right == 1 + F(m, exp_beta)
                else:
                    left, right = F(m, m ** 2), F(1, m)
                    assert left == right and exp_beta * (left + right) ** 2 == 4 * m
                assert left * right == F(m, exp_beta)
            cases += 1
    print("two-component smooth optima:", cases, "exact parameter sets")


def check_families():
    """Exact support, torsion, contact, cover and skew-line certificates."""
    from math import gcd

    def ring(size, step):
        return [{(i + j) % size for j in range(1, step + 1)} for i in range(size)]

    def reverse(rows):
        rev = [set() for _ in rows]
        for i, row in enumerate(rows):
            for j in row:
                rev[j].add(i)
        return rev

    def bits(row):
        return sum(1 << j for j in row)

    def check_prime(out, inc, rotational=False):
        # The smallest module containing a pair is obtained by successively
        # adjoining every outside vertex distinguishing two current members.
        n = len(out)
        full = (1 << n) - 1
        left, right = list(map(bits, out)), list(map(bits, inc))
        for i in range(1 if rotational else n):
            split = [(left[i] ^ u) | (right[i] ^ v) for u, v in zip(left, right)]
            for j in range(i + 1, n):
                known, pending = (1 << i) | (1 << j), 1 << j
                while pending and known != full:
                    k = pending.bit_length() - 1
                    pending ^= 1 << k
                    pending |= split[k] & ~known
                    known |= split[k]
                assert known == full

    def skew_minor(out, inc):
        # A nonzero cofactor in a finite field proves the rational lower rank.
        p = 1009
        n = len(out) - 1
        a = [[(int(j in out[i]) - int(j in inc[i])) % p for j in range(n)] for i in range(n)]
        for j in range(n):
            k = next(i for i in range(j, n) if a[i][j])
            a[j], a[k] = a[k], a[j]
            z = pow(a[j][j], -1, p)
            for i in range(j + 1, n):
                if a[i][j]:
                    factor = a[i][j] * z % p
                    for t in range(j, n):
                        a[i][t] = (a[i][t] - factor * a[j][t]) % p

    def poiss(m, step, k):
        # The sorted private-interval solution is a path power with k pins
        # connected by conductance one to the zero potential.
        a = [[0] * m for _ in range(m)]
        for i in range(m):
            a[i][i] += int(i < k)
            for j in range(i + 1, min(m, i + step + 1)):
                a[i][i] += 1
                a[j][j] += 1
                a[i][j] -= 1
                a[j][i] -= 1
        u = [row[0] for row in solve(a, [[1]] * m)]
        assert u == sorted(u) and min(u) > 0 and sum(u[:k]) == m
        div = [u[i] * (i < k) for i in range(m)]
        for i, row in enumerate(ring(m, step)):
            for j in row:
                flux = max(0, u[j] - u[i])
                div[i] -= flux
                div[j] += flux
        assert div == [1] * m
        return u

    def explicit(q, sizes, ms, ks, mode):
        h, b = len(sizes), q - 1
        base = ring(h, b)
        cells, wings, ix, private = [], [], {}, {}
        loc = []
        for i, n in enumerate(sizes):
            cell = list(range(len(loc), len(loc) + n))
            cells.append(cell)
            for t, x in enumerate(cell):
                loc.append((i, t))
                ix[i, t] = x
        a = len(loc)
        size = a
        for i, t in loc:
            wings.append(list(range(size, size + ms[i])))
            size += ms[i]
        out = [set() for _ in range(size)]
        cover = [0] * size

        def insert(part):
            m = len(part)
            s = (m - 1) // q
            assert m == q * s + 1
            internal = ring(m, s)
            for i, row in enumerate(internal):
                out[part[i]].update(part[j] for j in row)
                cycle = [part[(i + l * s) % m] for l in range(q + 1)]
                assert len(set(cycle)) == q + 1
                for x, y in zip(cycle, cycle[1:] + cycle[:1]):
                    assert 1 <= (part.index(y) - part.index(x)) % m <= s
                    cover[x] += 1

        for part in cells + wings:
            insert(part)
        assert set(cover) == {q + 1}
        for m in {h, *sizes, *ms}:
            rows = ring(m, (m - 1) // q)
            check_prime(rows, reverse(rows), True)
        for x, (i, t) in enumerate(loc):
            n = sizes[i]
            step = (n - 1) // q
            following = {y for j in base[i] for y in cells[j]}
            out[x].update(following)
            out[x].update(wings[x][:ks[i]])
            for j, z in enumerate(wings[x]):
                out[z].update(following)
                out[z].update(ix[i, (t + s) % n] for s in range(1, step + 2 + int(j == 0)))
                private[z] = (x, j)
        inc = reverse(out)
        assert len({len(u) for u in inc}) > 1 and len({len(u) for u in out}) > 1
        assert all(len(out[z]) != len(inc[z]) for z in private)
        for rows in (out, inc):
            visited, stack = {0}, [0]
            while stack:
                new = rows[stack.pop()] - visited
                visited.update(new)
                stack.extend(new)
            assert len(visited) == size
        reached = list(map(bits, out))
        for _ in range(q):
            assert all(not (mask >> i) & 1 for i, mask in enumerate(reached))
            new = []
            for row in out:
                mask = 0
                for j in row:
                    mask |= reached[j]
                new.append(mask)
            reached = new
        assert any((mask >> i) & 1 for i, mask in enumerate(reached))
        if size <= 200:
            check_prime(out, inc)
        core = set(range(a))
        footprints = {}
        for z, (x, label) in private.items():
            i, t = loc[x]
            assert inc[z] & core == ({x} if label < ks[i] else set())
            fp = frozenset(out[z] & core)
            assert footprints.setdefault(fp, x) == x
            assert 0 < len(fp & set(cells[i])) < sizes[i]
            assert (ix[i, (t + (sizes[i] - 1) // q + 2) % sizes[i]] in fp) == (label == 0)
        for x, (i, _) in enumerate(loc):
            assert inc[wings[x][0]] & core == {x}
            assert len(inc[x] & core) >= sizes[(i - 1) % h] > 1
        # Integral multiples of the unique laws, including every exterior margin.
        scale = h * sizes[0] * sizes[1]
        law = [scale // (h * sizes[i]) for i, _ in loc] + [0] * (size - a)
        assert sum(law) == scale
        score = [law[i] + q * sum(law[j] for j in row) for i, row in enumerate(out)]
        load = [law[i] + q * sum(law[j] for j in row) for i, row in enumerate(inc)]
        assert score[:a] == load[:a] == [scale] * a
        assert min(score[a:]) > scale > max(load[a:])
        for z, (x, j) in private.items():
            assert score[z] == scale + (q - 1 + q * (j == 0)) * law[x]
            assert load[z] == q * law[x] * (j < ks[loc[x][0]])
        assert 1 + q * max(map(len, inc)) > size
        skew_minor([s & core for s in out[:a]], [s & core for s in inc[:a]])
        # DH diagonal law is the normalized square. Test its loads and moments.
        squared = [t * t for t in law]
        ls = [squared[i] + q * sum(squared[j] for j in inc[i]) for i in range(a)]
        mean = F(sum(ls), a)
        var = sum((l - mean) ** 2 for l in ls) / (a * (a + 1))
        assert max(ls) > sum(squared)
        assert (max(ls) - mean) ** 2 <= (a * a - 1) * var
        # A interior gradient and B reaction are evaluated independently.
        diff = [sum(max(0, law[i] - law[j]) for j in out[i]) -
                sum(max(0, law[j] - law[i]) for j in inc[i]) for i in range(a)]
        assert (len(set(diff)) == 1) == (mode == "A")
        cache = {}
        tau = []
        for x, (i, _) in enumerate(loc):
            key = ms[i], ks[i]
            if key not in cache:
                cache[key] = poiss(ms[i], (ms[i] - 1) // q, ks[i])
            tau.append(sum(cache[key][j] for j, z in enumerate(wings[x]) if z in out[x]))
        assert tau == [ms[i] for i, _ in loc]
        assert sum(tau) == size - a
        if mode == "A":
            assert len(set(tau)) == 1
        else:
            alpha = sizes[0] + sizes[1]
            assert [alpha - t for t in tau] == law[:a]
            for j in range(size):
                dj = int(j < a) + q * len(inc[j] & core) - a
                ej = (tau[j] if j < a else 0) + q * sum(tau[x] for x in inc[j] & core) - (size - a)
                assert alpha * dj - ej == load[j] - scale
        return size

    reduced, full = 0, []
    for q in range(2, 21):
        b = q - 1
        delta = q * b
        h = delta + 1
        for level in range(2, 7):
            n = 1 + level * delta
            N = n + delta
            K = N + b * delta
            sizes = [N] + [n] * (h - 1)
            assert all(gcd(1 + (s - 1) // q, q - 1) == 1 for s in (n, N, h))
            assert all(s % q == 1 for s in (n, N, K, h))
            assert min((s - 1) // q for s in (n, N)) >= 2
            for mode in ("A", "B"):
                ms = [K] * h if mode == "A" else sizes
                ks = [K] + [n] * (h - 1 - b) + [n - delta] * b if mode == "A" else [1] * h
                assert all(1 <= t <= m for t, m in zip(ks, ms))
                laws = [n * N // s for s in sizes]
                assert sum(t * s for t, s in zip(laws, sizes)) == h * n * N
                assert all(s * t == n * N for s, t in zip(sizes, laws))
                assert q * max(laws) < h * n * N
                reaction = [max(ms) + n - m for m in ms]
                assert (reaction == laws) == (mode == "B")
                assert (len(set(ms)) == 1) == (mode == "A")
                force = []
                for i, s in enumerate(sizes):
                    pos = sum(max(0, sizes[(i + j) % h] - s) for j in range(1, b + 1))
                    neg = sum(max(0, s - sizes[(i - j) % h]) for j in range(1, b + 1))
                    force.append(F(ks[i] + pos - neg, s))
                assert (set(force) == {1}) == (mode == "A")
                assert max(laws) > min(laws)
                reduced += 1
                if sum(s * (1 + m) for s, m in zip(sizes, ms)) <= 3500:
                    full.append(explicit(q, sizes, ms, ks, mode))
    print("separations:", reduced, "parameter sets,", len(full), "full graphs, orders", full)


def check_blindness():
    """Two defective intervals and the full interval at each tested cutoff."""
    from fractions import Fraction as BFrac
    from math import gcd as bgcd

    for q in range(2, 9):
        choices = (2 * q + 1, 3 * q + 1)
        d = (4 * choices[-1] + 2) * q
        n = q * d + 1
        ring = (1 << n) - 1
        full = (1 << (d + 1)) - 2
        values = {BFrac(1)}
        marks = {BFrac(1, n)}
        counts = {n * d}
        assert 1 + q * full.bit_count() == n
        # Coefficients of the subadditive translation bound for every offset.
        weights = [0] * (d + 1)
        for a in range(n):
            b, r = divmod(a, q)
            weights[b] += q - r
            if r:
                weights[b + 1] += r
        assert max(weights[1:]) <= q * q
        for k in choices:
            assert bgcd(q, k) == 1 and d >= (4 * k + 2) * q
            sites = [j * n // k for j in range(k)]
            S = sum(1 << s for s in sites)
            T = (S >> 1) | (1 << (n - 1))
            assert S & T == 0 and T.bit_count() == S.bit_count() == k
            assert all(2 <= b - a and 2 * (b - a) <= d
                       for a, b in zip(sites, sites[1:] + [n]))
            column = [0] * n
            arc_count = 0
            for i in range(n):
                defective = (T >> i) & 1
                window = ((full << i) & ring) | (full >> (n - i))
                succ = 1 << ((i + 1) % n)
                row = succ if defective else window
                assert row & succ and row & ~window == 0
                arc_count += row.bit_count()
                score = ((S >> i) & 1) + q * (row & S).bit_count()
                if defective:
                    assert score == q
                    column[i] += 1
                    column[(i + 1) % n] += q
                    for j in range(1, q):
                        assert not (T >> ((i + 1 + j * d) % n)) & 1
                else:
                    assert score >= 2 * q
                    assert not ((T >> ((i + d) % n)) & (T >> ((i + d - 1) % n)) & 1)
            assert arc_count == n * d - k * (d - 1)
            counts.add(arc_count)
            assert all(z == (q if (S >> j) & 1 else (T >> j) & 1)
                       for j, z in enumerate(column))
            value, mark = BFrac(max(column), k), BFrac(1, k)
            assert value == q * mark and mark > BFrac(1, n)
            values.add(value)
            marks.add(mark)
            assert 1 + (q - 1) * d < n - 1 and q * (d - 1) + d >= n - 1
            for side in range(1, n // 2 + 1):
                if 2 * side <= d + 1:
                    assert d - side + 1 >= side and d - k - side + 1 >= 1
                else:
                    assert side * (n - side) >= q * q * (side + k * d)
            # Exact energy loss for the sawtooth i/n, in units of n^(-p-2).
            for p in (1, 2, 3, 5):
                total = sum((n - a) * a ** p for a in range(1, d + 1))
                lost = sum(a ** p for s in sites for a in range(2, d + 1)
                           if (s - 1) % n + a < n)
                assert 0 < lost <= k * (d - 1) * n ** p and total > lost
            assert not T & 1 and d < n  # the edge 0 -> d retains the maximum
        assert len(values) == len(marks) == len(counts) == 3
        gap = BFrac(q * q, (2 * q + 1) * (3 * q + 1))
        assert gap == BFrac(q, choices[0]) - BFrac(q, choices[1]) > BFrac(1, 9)
        for exponent in (2, 3, 5):
            coeff = 2 * 2 ** exponent - 1 - 3 ** exponent
            assert coeff < 0
            for direction in (1, -1):
                mixed = sum((-1) ** (i + j) * max(0, direction * (2 + j - i)) ** exponent
                            for i in (0, 1) for j in (0, 1))
                assert mixed == coeff * (direction == 1)


def check_bonus():
    """Full finite one-energy blindness, including all lifted saddle inequalities."""
    from fractions import Fraction as BF
    from collections import deque as BQueue

    for q in range(2, 13):
        g = q + 1
        x, y = g, g + 1
        h = g + 2
        n = h + q
        cells = [list(range(h))] + [[h + i] for i in range(q)]
        joins = {(u, v) for i in range(g) for u in cells[i] for v in cells[(i + 1) % g]}
        a = [BF(0)]
        for i in range(q + 1):
            a.append((1 - a[-1]) / q)
        assert all(z == (1 - BF(-1, q) ** j) / g for j, z in enumerate(a))
        costs = (1 + sum(a), 1 + sum(a[1:q - 1]) + a[1] + a[2])
        assert costs[0] - costs[1] > BF(q - 2, q * q)
        values, data = [], []
        for sign, cost in zip((1, -1), costs):
            edges = joins | {(y, 1), (0, x)} | {(i, (i + sign) % g) for i in range(g)}
            out = [{j for u, j in edges if u == i} for i in range(n)]
            degree_defect = tuple(len(out[i]) - sum(i in row for row in out) for i in range(n))
            data.append(({tuple(sorted(e)) for e in edges}, degree_defect))
            if sign == 1:
                opp = [(1 - i) % g for i in range(g)] + [y, x] + list(range(n - 1, h - 1, -1))
                assert {(opp[j], opp[i]) for i, j in edges} == edges
            diameter = 0
            for start in range(n):
                distance, queue = {start: 0}, BQueue([start])
                while queue:
                    i = queue.popleft()
                    for j in out[i]:
                        if j == start:
                            assert distance[i] + 1 >= g
                        if j not in distance:
                            distance[j] = distance[i] + 1
                            queue.append(j)
                assert len(distance) == n
                diameter = max(diameter, max(distance.values()))
            assert diameter == g
            paths = ([[y, *range(1, g), 0]] if sign == 1 else
                     [list(range(q, 1, -1)), [y, 1, 0]])
            wc, rc = [BF(0)] * h, [BF(0)] * h
            wc[x] = rc[x] = BF(1)
            for path in paths:
                for j, vertex in enumerate(path):
                    wc[vertex] = a[j]
                    rc[vertex] = a[len(path) - 1 - j]
            assert sum(wc) == sum(rc) == cost
            assert (wc[q] > 0) == (sign == 1)
            t = [1 / cost] + [BF(1)] * q

            def bonus_equalize(direction):
                intercept, slope = BF(0), BF(1)
                for j in range(g):
                    multiplier = t[direction * j % g]
                    intercept = (1 - multiplier * intercept) / q
                    slope = -multiplier * slope / q
                z = [intercept / (1 - slope)] * g
                for j in range(g):
                    i = direction * j % g
                    following = (1 - t[i] * z[i]) / q
                    if j == g - 1:
                        assert following == z[0]
                    else:
                        z[(i + direction) % g] = following
                assert min(z) > 0
                return z

            z, r = bonus_equalize(1), bonus_equalize(-1)
            column = [v * z[0] / cost for v in wc] + z[1:]
            row = [v * r[0] / cost for v in rc] + r[1:]
            assert sum(column) == sum(row) == sum(z) == sum(r)
            assert min(column[i] + q * sum(column[j] for j in out[i]) for i in range(n)) == 1
            assert max(row[j] + q * sum(row[i] for i in range(n) if j in out[i])
                       for j in range(n)) == 1
            values.append(1 / sum(z))
        assert data[0] == data[1]
        assert values[0] < values[1] <= 1


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_spectrum()
    check_stationary()
    check_limits()
    check_contacts()
    check_mixed()
    check_families()
    check_blindness()
    check_bonus()
    print("blindness: 7 defective interval pairs and 11 finite endpoint pairs")
    print("PASS: all exact checks")


if __name__ == "__main__":
    main()
