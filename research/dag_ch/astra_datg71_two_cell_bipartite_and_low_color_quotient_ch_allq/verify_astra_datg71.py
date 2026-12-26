"""Exact regression checks for DATG 71. Run with Python -B -W error."""
from fractions import Fraction
from itertools import combinations, product
from math import lcm


def game_value(Q):
    """Solve a square game of order at most three by simplex vertex enumeration."""
    n = len(Q)
    assert 1 <= n <= 3 and all(len(row) == n for row in Q)
    scale = lcm(*(entry.denominator for row in Q for entry in row))
    a = [[entry.numerator * (scale // entry.denominator) for entry in row]
         for row in Q]
    # At an optimum vertex with k positive masses, k tying rows suffice.
    best_num = max(min(col) for col in zip(*a))
    best_den = 1
    for i, j in combinations(range(n), 2):
        for r, s in combinations(a, 2):
            x, y = s[j] - r[j], r[i] - s[i]
            if x * y <= 0:
                continue
            x, y = abs(x), abs(y)
            score = min(row[i] * x + row[j] * y for row in a)
            if score * best_den > best_num * (x + y):
                best_num, best_den = score, x + y
    if n == 3:
        r, s, t = a
        b, c, d = (s[i] - r[i] for i in range(3))
        e, f, g = (t[i] - r[i] for i in range(3))
        x, y, z = c*g - d*f, d*e - b*g, b*f - c*e
        if x * y > 0 and x * z > 0:
            x, y, z = abs(x), abs(y), abs(z)
            score = r[0]*x + r[1]*y + r[2]*z
            if score * best_den > best_num * (x + y + z):
                best_num, best_den = score, x + y + z
    return Fraction(best_num, scale * best_den)


def three_checks():
    """The signed grid represents H = 3(Q-J). No realizability is assumed."""
    assert game_value([[Fraction(5, 8)]]) == Fraction(5, 8)
    assert game_value([[1, 0], [0, 2]]) == Fraction(2, 3)
    assert game_value([[1, 0, 0], [0, 2, 0], [0, 0, 3]]) == Fraction(6, 11)

    def grid_value(H):
        return game_value([[3 + x for x in row] for row in H])

    def tally(counts, value):
        counts[(value > 3) - (value < 3) + 1] += 1

    def dual(H, p):
        assert min(p) >= 0 and sum(p) > 0
        assert all(sum(x*y for x, y in zip(p, col)) <= 0 for col in zip(*H))

    cycle, hub, path = [0, 0, 0], [0, 0, 0], [0, 0, 0]
    cycle_boundary = hub_boundary = path_single = path_pair = 0
    for D, E, F in product(range(3), repeat=3):
        for a, b, c in product((1, 2, 3), repeat=3):
            for u, v, h in product((0, 1, 3), (0, 1, 3), (-3, -1, 0, 1, 2)):
                C = D*F - h*c
                if C < 0:
                    continue
                H = ((-D, a, h), (-u, -E, b), (c, -v, -F))
                value = grid_value(H)
                A, B, P = a*c - D*v, b*c - u*F, u*v + E*c
                fail = A > 0 and B > 0 and A*B > C*P
                weak = (D == u == 0 or (P == 0 and A >= 0)
                        or (B >= 0 and (C == 0 or (A > 0 and A*B >= C*P))))
                assert (value > 3) == fail and (value >= 3) == weak, (H, value)
                if not fail:
                    dual(H, (c, 0, D) if A <= 0 else (0, c, u) if B <= 0
                         else (P*c, A*c, P*D + A*u))
                if D*E*F*C > 0:
                    tight = A > 0 and B > 0 and A*B == C*P
                    assert (value == 3) == tight, (H, value)
                    if tight:
                        # C/A is the mass of the second cell when the last has mass one.
                        z = (v*C + F*A, c*C, c*A)
                        assert min(z) > 0
                        assert all(sum(x*y for x, y in zip(row, z)) == 0 for row in H)
                        cycle_boundary += 1
                tally(cycle, value)

    for d, e, f in product((1, 2), repeat=3):
        for a, b, c, t in product((1, 2, 3), repeat=4):
            p, r = d*e - a*c, d*f - b*t
            if min(p, r) < 0:
                continue
            for h, k in product(range(-3, 4), repeat=2):
                H = ((-d, a, b), (c, -e, h), (t, k, -f))
                value = grid_value(H)
                x, y = d*h + b*c, d*k + a*t
                fail = x > 0 and y > 0 and x*y > p*r
                weak = ((p == 0 and y >= 0) or (r == 0 and x >= 0)
                        or (x > 0 and y > 0 and x*y >= p*r))
                assert (value > 3) == fail and (value >= 3) == weak, (H, value)
                if not fail:
                    dual(H, (c, d, 0) if x <= 0 else (t, 0, d) if y <= 0
                         else (y*c + p*t, y*d, p*d))
                if value == 3 and p*r > 0:
                    z = (a*x + b*p, d*x, d*p)
                    assert min(z) > 0
                    assert all(sum(u*v for u, v in zip(row, z)) == 0 for row in H)
                    hub_boundary += 1
                tally(hub, value)

    for d, e, f in product(range(3), repeat=3):
        for a, b, c, t in product((-3, -1, 0, 1, 2, 3), repeat=4):
            if ((min(a, c) > 0 and a*c > d*e)
                    or (min(b, t) > 0 and b*t > d*f)):
                continue
            H = ((-d, a, b), (c, -e, -3), (t, -3, -f))
            value = grid_value(H)
            single = d == 0 and min(c, t) >= 0
            left = d > 0 and a > 0 and c*a >= e*d and t*a >= 3*d
            right = d > 0 and b > 0 and t*b >= f*d and c*b >= 3*d
            assert value <= 3 and (value == 3) == (single or left or right), (H, value)
            path_single += int(single)
            path_pair += int(left or right)
            tally(path, value)
    assert min(cycle + hub + [path[0], path[1]]) > 0
    assert min(cycle_boundary, hub_boundary, path_single, path_pair) > 0
    print("Three-cell games (below, equal, above)", "cyclic", cycle, "hub", hub,
          "path", path, "interior boundary checks", cycle_boundary, hub_boundary,
          "path singleton/pair", path_single, path_pair)


def bip_checks():
    """Independent enumeration, capped stationarity, rigidity and integer obstructions."""
    from fractions import Fraction as Rat
    from itertools import product

    def mass(law, points):
        return sum(law[i] for i in points)

    def extend(out, points):
        return frozenset().union(*(out[i] for i in points))

    def first_return(out, m, limit):
        # Compare shortest paths with ordinary integer powers of the two-step block.
        def distance(root):
            seen, layer = {root}, {root}
            for k in range(1, limit + 1):
                layer = extend(out, layer)
                if root in layer:
                    return k
                layer = layer.difference(seen)
                if not layer:
                    break
                seen.update(layer)
            return limit + 1

        girth = min(distance(i) for i in range(len(out)))
        block = []
        for x in range(m):
            row = {}
            for y in out[x]:
                for z in out[y]:
                    row[z] = row.get(z, 0) + 1
            block.append(row)
        if all(len(out[x]) == len(out[0]) for x in range(m)) and all(
                len(out[y]) == len(out[m]) for y in range(m, len(out))):
            assert all(sum(row.values()) == len(out[0]) * len(out[m]) for row in block)
        power = [{i: 1} for i in range(m)]
        first = limit + 1
        for k in range(1, limit // 2 + 1):
            nxt = []
            for row in power:
                counts = {}
                for j, u in row.items():
                    for z, v in block[j].items():
                        counts[z] = counts.get(z, 0) + u * v
                nxt.append(counts)
            power = nxt
            if sum(row.get(i, 0) for i, row in enumerate(power)):
                first = min(first, 2 * k)
        assert first == girth
        assert (first > 2) == all(x not in out[y] for x in range(m) for y in out[x])
        return girth

    def stationary(out, m, b, rows):
        # On at most six oriented vertices two disjoint terminal cycles cannot fit.
        n = len(out)
        eq = [[Rat(int(i == j)) - Rat(b[i] if i in out[j] else 0, rows[j])
               for j in range(n)] + [Rat(0)] for i in range(n - 1)]
        eq.append([Rat(int(j < m)) for j in range(n)] + [Rat(1)])
        for j in range(n):
            r = next(i for i in range(j, n) if eq[i][j])
            eq[r], eq[j] = eq[j], eq[r]
            eq[j] = [v / eq[j][j] for v in eq[j]]
            for i in range(n):
                if i != j and eq[i][j]:
                    eq[i] = [x - eq[i][j] * y for x, y in zip(eq[i], eq[j])]
        return [row[-1] for row in eq]

    def capped(out, m, h, weights, mu=None):
        n = len(out)
        shores = (range(m), range(m, n))
        a, c = (min(mass(weights, out[i]) for i in side) for side in shores)
        d = a * c
        b = [v * (a if i < m else c) for i, v in enumerate(weights)]
        totals = [mass(b, side) for side in shores]
        rows = [mass(b, step) for step in out]
        assert min(rows) == d > 0
        if mu is None:
            mu = stationary(out, m, b, rows)
        assert min(mu) >= 0 and all(mass(mu, side) == 1 for side in shores)
        incoming = [Rat(0)] * n
        slack = Rat(0)
        for x, step in enumerate(out):
            for y in step:
                incoming[y] += mu[x] * Rat(b[y], rows[x])
                slack += mu[x] * mu[y] * (1 - Rat(d, rows[x]))
        assert incoming == mu
        beta = [d * sum(mu[i] ** 2 / b[i] for i in side) for side in shores]
        energy = sum((mu[i] - Rat(b[i], t)) ** 2 / b[i]
                     for side, t in zip(shores, totals) for i in side)
        assert sum(beta) == d * energy + sum(Rat(d, t) for t in totals)
        reach = out
        f0 = [sum(mu[i] * mass(mu, out[i]) for i in side) for side in shores]
        assert sum(f0) == sum(beta) + slack
        f = f0
        for radius in range(1, h):
            if radius == h - 1:
                assert all(f[s] + f0[1 - s] <= 1 for s in range(2))
            long = [extend(reach, step) for step in out]
            nxt = [out[x] | extend(out, long[x]) for x in range(n)]
            for side in shores:
                for x in side:
                    for z in side:
                        # Clear the three denominators in U6 (4).
                        active = sum(b[y] for y in out[x] if z in reach[y])
                        overlap = mass(b, out[x] & out[z])
                        right = mass(b, out[z] & nxt[x])
                        cap = max(rows[x], rows[z])
                        assert ((active * cap + overlap * rows[x]) * rows[z]
                                <= right * rows[x] * cap)
            fn = [sum(mu[i] * mass(mu, nxt[i]) for i in side) for side in shores]
            assert all(fn[s] >= f[1 - s] + beta[1 - s] for s in range(2))
            reach, f = nxt, fn
        assert all(fs <= 1 for fs in f)
        alpha, gamma = Rat(d, totals[1]), Rat(d, totals[0])
        gap = 2 - h * (alpha + gamma)
        assert gap >= h * d * energy + 2 * slack >= 0
        assert h * h * alpha * gamma <= 1
        if not gap:
            assert rows == [d] * n and min(mu) > 0
            if h == 2:
                assert sum(map(len, out)) == m * (n - m)
            else:
                assert alpha == gamma == Rat(1, h)
                classes = {}
                for i, step in enumerate(out):
                    classes.setdefault(step, set()).add(i)
                assert len(classes) == 2 * h
                assert set(classes) == {frozenset(part) for part in classes.values()}
                assert all(mass(b, part) == d for part in classes.values())
        return gap

    def multiplicity(out, m, h):
        n = len(out)
        shores = (range(m), range(m, n))
        incoming = [sum(i in step for step in out) for i in range(n)]
        if any(len({(len(out[i]), incoming[i]) for i in side}) > 1 for side in shores):
            return False
        deg = (len(out[0]), len(out[m]))
        assert all(sum(len(out[y]) for y in out[x]) == deg[0] * deg[1] for x in range(n))
        assert all(sum(incoming[y] for y in range(n) if x in out[y]) == deg[0] * deg[1]
                   for x in range(n))
        if h >= 3:
            cost = Rat(0)
            for side, k in zip(shores, deg):
                for x in side:
                    counts = {}
                    for y in out[x]:
                        counts[out[y]] = counts.get(out[y], 0) + 1
                    cost += Rat(k - max(counts.values()), k * len(side) ** 2)
            assert 2 - h * (Rat(deg[0], n - m) + Rat(deg[1], m)) >= cost
        return True

    def push(out, q, w):
        h = q // 2 + 1
        shifted = [q * u for u in w]
        for x, step in enumerate(out):
            shifted[min(step)] += w[x]
        score = [u + q * mass(w, out[x]) for x, u in enumerate(w)]
        assert all(mass(shifted, step) >= score[x] for x, step in enumerate(out))
        assert 2 * h * min(score) <= 2 * h * min(mass(shifted, step) for step in out)
        assert 2 * h * min(mass(shifted, step) for step in out) <= (q + 1) * sum(w)
        u = Fraction(min(score), q + 1)
        excess = sum(max(0, wi - u) for wi in w)
        assert 2 * h * u <= sum(w) - Fraction(q - 1, q) * excess
        if 2 * h * min(score) == (q + 1) * sum(w):
            assert len(out) == 2 * h and max(map(len, out)) == 1 and min(w) == max(w)

    graphs = laws = equitable = equalities = 0
    for m, ell, symbols in ((2, 2, 4), (2, 3, 3), (3, 3, 3)):
        n = m + ell
        for code in product(range(symbols), repeat=m * ell):
            graph = [set() for _ in range(n)]
            for i, v in enumerate(code):
                x, y = i // ell, m + i % ell
                if v & 1:
                    graph[x].add(y)
                if v & 2:
                    graph[y].add(x)
            out = list(map(frozenset, graph))
            girth = first_return(out, m, 6)
            graphs += 1
            if girth <= 2 or not all(out):
                continue
            for h in range(2, girth // 2 + 1):
                for w in ([1] * n, [1 + (3 * i + 5) % 7 for i in range(n)]):
                    gap = capped(out, m, h, w)
                    laws += 1
                    equalities += int(not gap)
                    for q in (2 * h - 2, 2 * h - 1):
                        push(out, q, w)
                equitable += int(multiplicity(out, m, h))

    models = 0
    for q in range(2, 19):
        h = q // 2 + 1
        for width, omit in (([1] * (2 * h), False), ([2, 3] * h, False),
                            ([4, 4] * h, True), ([1, 3, 2, 4] * h, False)):
            width = width[:2 * h]
            groups = [None] * (2 * h)
            loc = 0
            for parity in (0, 1):
                for i in range(parity, 2 * h, 2):
                    groups[i] = tuple(range(loc, loc + width[i]))
                    loc += width[i]
                if not parity:
                    m = loc
            out = [frozenset()] * loc
            mu = [Rat(0)] * loc
            for i, group in enumerate(groups):
                nxt = groups[(i + 1) % (2 * h)]
                for j, x in enumerate(group):
                    out[x] = frozenset(y for k, y in enumerate(nxt)
                                       if not (omit and not i % 2 and j == k))
                    mu[x] = Rat(1, h * len(group))
            assert first_return(out, m, 2 * h) == 2 * h
            gap = capped(out, m, h, [1] * loc, mu)
            regular = multiplicity(out, m, h)
            assert (gap == 0) == (regular and not omit)
            push(out, q, [1] * loc)
            push(out, q, [1 + i % 5 for i in range(loc)])
            models += 1

    tuples = 0
    for q in range(5, 202, 2):
        a = 3 * (q + 1) // 2
        b = a + 1
        g = (3 * q * q + 4 * q + 1) // 4
        m, ell = g, 3 * g
        assert g > a + b and 5 * g > 6 * q
        assert g * (3 * q * (a + b) - 4) == 3 * q * q * a * b - q - 1
        assert 0 < g - Rat(q * a * b, a + b) < Rat(1, 2)
        x, y = 3 * q * a - ell, q * b - m
        assert min(x, y) > 0 and x * y - (m - 1) * (ell - 1) == q
        assert (m + ell) % q == 1
        assert (q // 2 + 1) * (a + b) > 2 * g
        tuples += 1
    print(f"Bipartite: {graphs} graphs, {laws} stationary laws, {equalities} equalities,"
          f" {equitable} equitable cases, {models} cyclic models, {tuples} P9 rejections")


def group_checks():
    """Finite tests for products, the structural arithmetic and two-orbit growth."""
    from fractions import Fraction
    from itertools import product

    def dihedral(d):
        # (i,j) represents r^i s^j.  The identity has index zero.
        return [[(a % d + (1 - 2 * (a // d)) * (b % d)) % d
                 + d * ((a // d) ^ (b // d)) for b in range(2 * d)]
                for a in range(2 * d)]

    def exhaustive(d):
        mul = dihedral(d)
        n = 2 * d
        full = (1 << n) - 1
        elems = [[i for i in range(n) if mask >> i & 1]
                 for mask in range(full + 1)]
        left = [[sum(1 << row[i] for i in indices) for indices in elems]
                for row in mul]

        def times(a, b):
            out = 0
            for i in elems[a]:
                out |= left[i][b]
            return out

        subgroups = [h for h in range(1, full + 1, 2) if times(h, h) == h]
        # For each period and side, take every whole coset in the product.
        # This is maximal by inclusion, hence suffices for both lower bounds.
        witnesses = {}
        for c in range(1, full):
            options = set()
            for period in subgroups:
                h = period.bit_count()
                for right in (False, True):
                    core = 0
                    for i in elems[c]:
                        block = left[i][period] if right else times(period, 1 << i)
                        if not block & ~c:
                            core |= block
                    if core:
                        assert (times(core, period) if right else times(period, core)) == core
                        assert not core & ~c and core.bit_count() % h == 0
                        options.add((core.bit_count() // h, h))
            witnesses[c] = options
        proper = critical = 0
        for a in range(1, full + 1):
            for b in range(1, full + 1):
                c = times(a, b)
                if c == full:
                    continue
                x, y = a.bit_count(), b.bit_count()
                # R=min(x,y)-1 maximizes floor(R/h) for every allowed R.
                limit = min(x, y) - 1
                assert any((p + 1) * h >= x + y and p >= 2 * (limit // h) + 1
                           for p, h in witnesses[c])
                proper += 1
                critical += c.bit_count() < x + y - 1
        assert critical > 0
        return proper, critical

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

    def growth():
        # G = S3 x C_t x C_(q+1). Every crossing pair advances the
        # middle coordinate by one. Every internal step advances the last.
        mul = dihedral(3)
        s3 = set(range(6))
        tested = sharp = unpadded = bounds = 0
        for q in range(2, 12):
            r, odd = divmod(q, 2)
            t, s = r + 1, q + 1
            order = 6 * t * s
            unit = {(0, 0, 0)}

            def times(U, V):
                return {(mul[a][b], (i + j) % t, (k + l) % s)
                        for a, i, k in U for b, j, l in V}

            def fibre(P, i):
                return {(a, i, k) for a in P for k in range(s)}

            A = {(a, 0, 1) for a in s3}
            H = fibre(s3, 0)
            for stab, U, V in [({0}, s3 - {0}, s3 - {3}),
                               ({0, 3}, s3 - {0, 3}, s3 - {0, 3}),
                               (s3, s3, s3)]:
                if q * min(len(U), len(V)) <= 6 * t:
                    continue
                L = {(a, 0, 0) for a in stab}
                X, Y = fibre(U, 0), fibre(V, 1)
                assert times(L, L) == L and not L & A
                for mask in (X, Y, A):
                    assert times(L, mask) == times(mask, L) == mask
                if stab != s3:
                    # The commutator subgroup acts nontrivially on both masks.
                    for mask in (X, Y):
                        assert times({(1, 0, 0)}, mask) != mask
                B = times(X, Y)
                assert B == times(Y, X) == fibre(s3, 1)
                assert times(B, H) == B and not B & H
                # All positive return masks through the cutoff, from either cell.
                prev, cur = unit, unit | A
                for _ in range(2, q + 1):
                    pos = times(cur, A) | times(prev, B)
                    assert not pos & L
                    prev, cur = cur, unit | pos

                F = L | A
                a, ell, h = len(A), len(L), len(H)
                p, rem = divmod(len(B), h)
                m, tail = divmod(order // h, q)
                assert rem == 0 and p >= 2 * m + 1
                assert (p + 1) * h >= len(X) + len(Y)
                deficit = order - ell - q * a
                target2 = q * (len(X) + len(Y)) - 2 * order
                assert 2 * deficit >= 2 * r * h * (p - 2 * m)
                assert 2 * deficit >= target2 > 0
                if odd:
                    w = q * p - 2 * (order // h)
                    assert 2 * deficit >= 2 * r * h * max(1, w + 2) >= target2
                else:
                    assert tail >= r + 1 and 2 * deficit > target2
                sharp += 2 * deficit == target2
                tested += 1

                # Also exercise the growth lemma with a subset lacking
                # stabilizer invariance, before imposing the size conditions.
                for sub in (B, {(0, 1, 0)}):
                    unpadded += times(L, sub) != sub
                    T = (times(F, F) | sub) - L
                    assert order >= ell + r * len(T) + odd * a
                    J = set()
                    for _ in range(r):
                        J = sub | times(J, sub)
                    assert len(J) >= r * len(sub) and not J & L
                    checks = [(J, 2 * r)]
                    J = sub
                    for cost in range(2, q):
                        checks.append((J, cost))
                        J = times(F, J)
                    for J, cost in checks:
                        if cost == q:
                            continue
                        FJ = times(F, J)
                        gain = len(FJ) - len(J)
                        assert not FJ & L and len(A & FJ) <= gain
                        assert len(T) >= len(sub) + 2 * a - 2 * gain
                        bounds += 1
        assert 0 < sharp < tested and unpadded
        return tested, sharp, unpadded, bounds

    print("Proper products and strict small products (S3, D8)", exhaustive(3), exhaustive(4))
    print("Exceptional rows, type-2 patterns and residues", structural_arithmetic())
    print("Two-orbit tests, sharp, non-invariant subsets and growth bounds", growth())


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def as_mask(points):
    out = 0
    for i in points:
        out |= 1 << i
    return out


def reverse(rows):
    rev = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            rev[j] |= 1 << i
    return rev


def visit(rows, root, limit):
    seen = frontier = 1 << root
    cycle = None
    for step in range(1, limit + 1):
        nxt = 0
        for i in bits(frontier):
            nxt |= rows[i]
        if cycle is None and nxt >> root & 1:
            cycle = step
        frontier = nxt & ~seen
        seen |= frontier
        if not frontier:
            break
    return seen, cycle


def prime_check(rows, rev):
    # Close each pair under exterior distinguishers. A previously proved
    # pair inside the closure permits immediate termination.
    n = len(rows)
    full = (1 << n) - 1
    tested = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            group, todo = (1 << i) | (1 << j), 1 << j
            while todo and group != full:
                bit = todo & -todo
                todo -= bit
                u = bit.bit_length() - 1
                if tested[u] & group:
                    group = full
                    break
                more = ((rows[i] ^ rows[u]) | (rev[i] ^ rev[u])) & ~group
                group |= more
                todo |= more
            assert group == full, (n, i, j)
            tested[i] |= 1 << j
            tested[j] |= 1 << i


def inspect_graph(rows, cells, q, *, prime=True, free=True, samples=None, balanced=False):
    """Check strength and directed refinement, using exact bit-set adjacency."""
    n = len(rows)
    full = (1 << n) - 1
    rev = reverse(rows)
    assert all(not (row & (rev[i] | (1 << i))) for i, row in enumerate(rows))
    assert visit(rows, 0, n)[0] == visit(rev, 0, n)[0] == full
    if samples is None:
        samples = range(n)
    assert all(visit(rows, i, q)[1] is None for i in samples) == free
    if prime:
        prime_check(rows, rev)
    outdeg = [r.bit_count() for r in rows]
    indeg = [r.bit_count() for r in rev]
    assert len(set(outdeg)) > 1 and len(set(indeg)) > 1
    assert (outdeg == indeg) == balanced
    colors = [full]
    while True:
        new = {}
        for i in range(n):
            sig = tuple((block >> i & 1, (rows[i] & block).bit_count(),
                         (rev[i] & block).bit_count()) for block in colors)
            new[sig] = new.get(sig, 0) | (1 << i)
        if len(new) == len(colors):
            break
        colors = list(new.values())
    masks = [as_mask(c) for c in cells]
    assert set(colors) == set(masks) and len(colors) == len(masks)
    B = [[(rows[c[0]] & mask).bit_count() for mask in masks] for c in cells]
    for i, c in enumerate(cells):
        for j, block in enumerate(masks):
            assert all((rows[v] & block).bit_count() == B[i][j] for v in c)
            assert all((rev[v] & masks[i]).bit_count() * len(cells[j])
                       == B[i][j] * len(c) for v in cells[j])
    return quotient(q, list(map(len, cells)), B)


def quotient(q, sizes, B):
    return [[Fraction(q * val + int(i == j), sizes[j]) for j, val in enumerate(row)]
            for i, row in enumerate(B)]


def interval(n, d):
    return [as_mask((i + j) % n for j in range(1, d + 1)) for i in range(n)]


def satellites(q, d, types, deleted, control):
    n = q * d + 1
    rows = interval(n, d - int(deleted))
    for layer in range(1, types):
        for i in range(n):
            rows[i] |= 1 << (layer * n + i)
            width = d + 1 + layer
            if control and layer == 1:
                offsets = list(range(1, width)) + [-1]
            else:
                offsets = range(1, width + 1)
            rows.append(as_mask((i + j) % n for j in offsets))
    return inspect_graph(rows, [range(i*n, (i+1)*n) for i in range(types)], q,
                         free=not control)


def substitute(base, inner):
    n = len(inner)
    block = (1 << n) - 1
    rows = []
    for i, row in enumerate(base):
        external = sum(block << (j*n) for j in bits(row))
        rows.extend(external | (local << (i*n)) for local in inner)
    return rows


def reduction(q, types):
    cycle = interval(q + 1, 1)
    core = substitute(substitute(cycle, cycle), cycle)
    n = len(core)
    d = core[0].bit_count()
    assert n == (q + 1)**3 and q*d + 1 == n
    rows = [core[i] | ((1 << ((layer + 1)*n + i)) if layer + 1 < types else 0)
            for layer in range(types) for i in range(n)]
    Q = inspect_graph(rows, [range(i*n, (i+1)*n) for i in range(types)], q,
                      prime=(n <= 125), samples=[i*n for i in range(types)])
    assert game_value(Q) <= 1
    # Formal boundary controls for (41)-(42), not claims of free realization.
    for n0 in range(2, 22):
        for d0 in range(1, n0):
            n1, d1 = (q + 1)**2 * n0, (q + 1)*(n0 + d0) + 1
            assert q*d1 + 1 - n1 == (q + 1)*(1 + q*d0 - n0)
            B = [[d1, 1], [d1, 0]] if types == 2 else [
                [d1, 1, 0], [d1, 0, 1], [d1, 0, 0]]
            assert (game_value(quotient(q, [n1]*types, B)) > 1) == (q*d0 >= n0)


def phases(q, star):
    b = 2 if star else 3
    t = q // b + 1
    k = 16*b*t + 1
    # Each round has 8 A copies, B and C.
    def start(round_index, copy):
        return (10*(round_index % t) + copy)*k

    def block(round_index, copy):
        return ((1 << k) - 1) << start(round_index, copy)

    def chunk(round_index, copy, label, omitted):
        return block(round_index, copy) ^ as_mask(
            start(round_index, copy) + (label - j) % k for j in range(1, omitted + 1))

    rows = []
    cells = [[], [], []]
    for u in range(t):
        for copy in range(10):
            for i in range(k):
                assert len(rows) == start(u, copy) + i
                if copy < 8:
                    cells[0].append(len(rows))
                    row = block(u, 8) ^ (1 << (start(u, 8) + i))
                    row ^= 1 << (start(u, 8) + (i+copy+1) % k)
                    if star:
                        row |= chunk(u, 9, i, 1)
                elif copy == 8:
                    cells[1].append(len(rows))
                    row = 1 << (start(u, 8) + (i+1) % k)
                    row |= (sum(chunk(u+1, j, i, 2) for j in range(8))
                            if star else chunk(u, 9, i, 3))
                else:
                    cells[2].append(len(rows))
                    row = sum(chunk(u+1, j, i, 3 if star else 4) for j in range(8))
                rows.append(row)
    # An external predecessor confines a module to at most two phases.
    # Check the distinct successor patterns used in the within-phase proof.
    for u in range(t):
        groups = [range(start(u, 0), start(u, 8))]
        if star:
            groups.append(range(start(u, 8), start(u, 9) + k))
        else:
            groups.extend([range(start(u, j), start(u, j) + k) for j in (8, 9)])
        for group in groups:
            mask = as_mask(group)
            assert len({rows[i] & ~mask for i in group}) == len(group)
    Q = inspect_graph(rows, cells, q, prime=False,
                      samples=[start(0, j) for j in range(10)])
    expected = ([[0, k-2, k-1], [8*(k-2), 1, 0], [8*(k-3), 0, 0]]
                if star else [[0, k-2, 0], [0, 1, k-3], [8*(k-4), 0, 0]])
    assert Q == quotient(q, [8*k*t, k*t, k*t], expected)
    assert sum(len(cells[i])*Q[i][1] for i in range(3)) > len(rows)
    assert sum(x > 1 for row in Q for x in row) == (4 if star else 3)
    assert game_value(Q) < 1
    if not star:
        assert max(map(sum, zip(*Q))) <= Fraction(q, t)
        assert Fraction(q*(k-4), 2*k*t) > Fraction(q, 3*t)


def families():
    nsat = nred = nph = neq = 0
    for q in range(2, 12):
        for types in (2, 3):
            for deleted in (False, True):
                Q = satellites(q, 4, types, deleted, False)
                assert (game_value(Q) < 1 if deleted else game_value(Q) == 1)
                nsat += 1
                if q > 2:
                    assert Q == satellites(q, 4, types, deleted, True)
                    nsat += 1
            if q <= 6:
                reduction(q, types)
                nred += 1
        if q <= 8:
            phases(q, False)
            nph += 1
            if q > q//2 + 1:
                phases(q, True)
                nph += 1
    for q in range(3, 32, 2):
        for j, k1, k2 in product(range(4), repeat=3):
            c = [q*k1 + 1, q*k2 + 1]
            sizes = [(q*j + q//2 + 1)*x for x in c]
            B = [[j*c[0]+k1, (j+1)*c[1]], [(j+1)*c[0], j*c[1]+k2]]
            Q = quotient(q, sizes, B)
            assert Q[0][1] == Q[1][0] > 1
            assert all(sum(row) == 2 for row in Q) and game_value(Q) == 1
            if j == 0:
                h = q//2+1
                assert (1-Q[0][0])*(1-Q[1][1]) == (Fraction(q, h)-1)**2
            neq += 1
    print("Satellite graphs incl. controls, regular reductions, phase graphs,",
          "heavy equality quotients", nsat, nred, nph, neq)


def symmetric_reduction():
    """Check Theorem 7.4 with formal failures and smaller, free interval models."""
    trials = models = 0

    def data(q, k, b, c, degrees, sigma):
        p = q-1
        ell = [1]*(k-1) + [p-k+1]
        sizes = [p*l*c*x for l, x in zip(ell, b)]
        B = [[(ell[j] - (i == j))*(c-1)*b[j] + (degrees[i] if i == j else 0)
              for j in range(k)] for i in range(k)]
        assert len(set(map(sum, B))) == k
        Q = quotient(q, sizes, B)
        u = Fraction(c-q, p*c)
        lam = [1 + u - Q[i][i] for i in range(k)]
        for i in range(k):
            for j in range(k):
                assert Q[i][j] == 1 + u - (lam[i] if i == j else 0)
            extra = ((c*b[i]-1) % q if i < k-1 else -c*sigma)
            assert ell[i]*lam[i] == 1-Fraction(q, p*c)+Fraction(extra, p*c*b[i])
        assert min(lam) > 0 and u > 0
        mass = sum(1/x for x in lam)
        assert game_value(Q) == 1 + u - 1/mass
        if sigma > 0:
            assert u*mass > 1
            for size in range(1, k):
                for subset in combinations(range(k), size):
                    sub = [[Q[i][j] for j in subset] for i in subset]
                    assert game_value(sub) < 1
            if k == 3:
                H = [[x-1 for x in row] for row in Q]
                for i, j in combinations(range(k), 2):
                    assert H[i][i]*H[j][j] > H[i][j]*H[j][i]
                    r = 3-i-j
                    assert -H[r][r]*H[i][j] + H[i][r]*H[r][j] > 0
        return sizes, Q

    for q in range(3, 33):
        p = q-1
        for k in range(2, min(3, p)+1):
            for rho in range(q):
                # Hypothetical n=qd is used as arithmetic input only.
                d = 1 + rho % 5
                n = q*d
                a, sigma = (q+1)*n, 1+q*d-n
                b = [2*a] + [2*a+q+i for i in range(1, k-1)] + [a]
                b[0] += (p*(sum(b[:-1])+(p-k+1)*a)-rho) % q
                c = 1 + q*(p*p*a+2)
                assert c > max(b) and len(set(b)) == k
                degrees = [(c*x-1)//q for x in b[:-1]] + [c*(n+d)+(c-1)//q]
                sizes, Q = data(q, k, b, c, degrees, sigma)
                assert sum(sizes) % q == rho
                trials += 1
            if q > 7:
                continue

            # Free instance with an interval at every position. Equal labels
            # suppress arcs, with a different labeling in the two directions.
            b, c = list(range(2, k+1)) + [1], q+1
            degrees = [(c*x-1)//q for x in b]
            sizes, expected = data(q, k, b, c, degrees, 0)
            cells, starts, rows = [[] for _ in b], [], []
            for i in range(p*p):
                idx = min(i % p, k-1)
                starts.append(len(rows))
                cells[idx].extend(range(len(rows), len(rows)+c*b[idx]))
                rows.extend(row << starts[-1] for row in interval(c*b[idx], degrees[idx]))
            for i, outer in enumerate(interval(p*p, p-1)):
                idx = min(i % p, k-1)
                for x in range(c):
                    join = as_mask(starts[j]+t for j in bits(outer)
                                   for t in range(c*b[min(j % p, k-1)])
                                   if (t % c + t//c) % c != x)
                    for y in range(b[idx]):
                        rows[starts[i]+y*c+x] |= join
            assert sizes == list(map(len, cells))
            Q = inspect_graph(rows, cells, q, balanced=True)
            assert Q == expected and game_value(Q) < 1
            rev = reverse(rows)
            block = range(starts[p-1], starts[p-1]+c)
            for i in range(c*b[0]):
                delta = sum((rows[i] & rows[j]).bit_count() -
                            (rev[i] & rev[j]).bit_count() for j in block)
                assert delta == (c-1)*(degrees[-1]-degrees[0]) != 0
            models += 1
    print("Symmetric reductions, prescribed-residue calculations", models, trials)


def mixed_checks():
    trials = models = 0
    for q in range(3, 202):
        a = 2*q*q + q - 2
        r = 2*q*q - 3*q
        t = r - 4
        m = (q-1)*(a+1)
        x, d, f = q*a - m, m-1-q*r, m-1-q*t
        assert m % q == 1 and x*x - d*f == 1
        assert 0 < t < r < m//2 and (q//2+1)*a <= m
        assert min(q*d, q*f, q*x) > max(r, a)
        assert q*(a-t) - r - a == 4*q + 2
        assert q*(a-r) - t - a == 6
        L = m*(d+f+2*x)
        assert L == m*(8*q*q-2) > m*(r+t+2*a-2)
        det = (1+q*r)*(1+q*t) - (q*a)**2
        assert det == -1-L
        Q = quotient(q, [m, m], [[r, a], [a, t]])
        v = game_value(Q)
        assert v == 1+Fraction(1, L)
        weights = [Fraction(f+x, L), Fraction(d+x, L)]
        assert m*sum(weights) == 1
        b1 = lcm(*[(u/v).denominator for u in weights])
        b2 = lcm(*[(m*u/v).denominator for u in weights])
        assert (abs(det)*(1/v).denominator) % (b1*b2) == 0
        # Regularization from the symmetric quotient, on formal input.
        loss = min(min(weights), v-1)/2
        deg = [(u-loss)/q for u in weights]
        assert all(0 < q*di < wi for di, wi in zip(deg, weights))
        assert deg[0] + r*weights[0] + a*weights[1] == (v-loss)/q
        assert deg[1] + a*weights[0] + t*weights[1] == (v-loss)/q
        trials += 1
        if q > 8:
            continue
        # Direct counts. Translations are transitive on each of the two cells.
        cross = [as_mask(m+(i+step) % m for step in range(q-1, m, q-1))
                 for i in range(m)]
        cross += [as_mask((i+1+step) % m for step in range(q-1, m, q-1))
                  for i in range(m)]
        internal = interval(m, r) + [u << m for u in interval(m, t)]
        rows = [u | w for u, w in zip(cross, internal)]
        assert all(vv.bit_count() == a for vv in cross)
        for idx in (0, m):
            assert visit(internal, idx, q)[1] is None
            assert visit(cross, idx, 2*(q-1))[1] == 2*(q-1)
        assert visit(rows, 0, q)[1] == 3
        rev = reverse(rows)
        assert any((rows[0] & rows[i]).bit_count() != (rev[0] & rev[i]).bit_count()
                   for i in range(m, 2*m))
        if m < 300:
            prime_check(rows, rev)
        models += 1
    print("Formal mixed quotients, explicit nonfree controls", trials, models)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization to enable all exact checks")
    assert game_value([[Fraction(1, 5), Fraction(6, 5)],
                       [Fraction(9, 5), Fraction(1, 5)]]) == Fraction(53, 65)
    bip_checks()
    group_checks()
    three_checks()
    families()
    symmetric_reduction()
    mixed_checks()
