"""Finite exact checks for DATG 8. Run with python -B -W error, without -O.

Polynomials are coefficient lists in ascending order. All divisions are exact.
The determinants use integer trace powers and Newton's recursion. A separate
Bareiss path tests substitutions by polynomial interpolation. No dependencies.
"""

from fractions import Fraction as F
from math import comb, lcm, prod

if not __debug__:
    raise RuntimeError("The verifier needs assertions enabled.")


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p or [0]


def add(*ps):
    ans = [0] * max(map(len, ps))
    for p in ps:
        for j, c in enumerate(p):
            ans[j] += c
    return trim(ans)


def scale(p, a):
    return trim(a * c for c in p)


def mon(j, a=1):
    return [0] * j + [a]


def mul(*ps):
    ans = [1]
    for p in ps:
        tmp = [0] * (len(ans) + len(p) - 1)
        for i, a in enumerate(ans):
            if a:
                for j, b in enumerate(p):
                    if b:
                        tmp[i + j] += a * b
        ans = trim(tmp)
    return ans


def subst_scale(p, a):
    return trim(c * a**i for i, c in enumerate(p))


def der(p):
    return trim(i * p[i] for i in range(1, len(p)))


def at(p, x):
    r = 0
    for a in reversed(p):
        r = x * r + a
    return r


def div_series(p, d, length):
    assert d[0] == 1
    out = []
    for i in range(length):
        value = p[i] if i < len(p) else 0
        out.append(value - sum(d[j] * out[i - j] for j in range(1, min(len(d), i + 1))))
    return out


def mat(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def ident(n):
    return mat(n, lambda i, j: int(i == j))


def sparse(a):
    return [[(j, v) for j, v in enumerate(row) if v] for row in a]


def times(x, rows):
    ans = [[0] * len(rows) for _ in x]
    for i, row in enumerate(x):
        for k, c in enumerate(row):
            if c:
                for j, d in rows[k]:
                    ans[i][j] += c * d
    return ans


def powers(a, steps):
    b = ident(len(a))
    rows = sparse(a)
    for _ in range(steps):
        b = times(b, rows)
        yield b


def traces(a, steps):
    return [len(a)] + [sum(row[i] for i, row in enumerate(b)) for b in powers(a, steps)]


def detpoly(a):
    """det(I-uA). Clear all denominators before computing trace powers."""
    den = lcm(*(x.denominator for row in a for x in row))
    z = [[int(x * den) for x in row] for row in a]
    tr = traces(z, len(a))
    p = [1]
    for r in range(1, len(a) + 1):
        coeff, rem = divmod(-sum(p[r - j] * tr[j] for j in range(1, r + 1)), r)
        assert not rem
        p.append(coeff)
    return subst_scale(p, F(1, den)) if den > 1 else trim(p)


def bareiss(a):
    b = [row[:] for row in a]
    prev = sign = 1
    for k in range(len(b) - 1):
        pivot = next((i for i in range(k, len(b)) if b[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            b[k], b[pivot] = b[pivot], b[k]
            sign = -sign
        for i in range(k + 1, len(b)):
            for j in range(k + 1, len(b)):
                num = b[k][k] * b[i][j] - b[i][k] * b[k][j]
                b[i][j], rem = divmod(num, prev)
                assert not rem
        prev = b[k][k]
    return sign * b[-1][-1] if b else 1


def minor(a, x):
    return [[v for j, v in enumerate(row) if j != x] for i, row in enumerate(a) if i != x]


def interval(n, d):
    return mat(n, lambda i, j: int(1 <= (j - i) % n <= d))


def chain(n):
    return mat(n, lambda i, j: int(i < j))


def lex(g, cells):
    states = [(i, x) for i, a in enumerate(cells) for x in range(len(a))]
    return [[cells[i][x][y] if i == j else g[i][j] for j, y in states] for i, x in states]


def qfree(a, q):
    return not any(traces(a, q)[1:])


def fourier(n, d):
    """Multiply linear factors over Z[X]/(X^n-1), then average primitive evaluations.

    For each primitive root the value is identical by permutation of factors.
    Power sums over primitive roots are integers by divisor subtraction.
    """
    coeff = [[1] + [0] * (n - 1)]
    for r in range(n):
        coeff.append([0] * n)
        for k in range(r + 1, 0, -1):
            for a, c in enumerate(coeff[k - 1]):
                for j in range(1, d + 1):
                    coeff[k][(a + r * j) % n] -= c
    sums = {}
    for m in range(1, n + 1):
        if n % m == 0:
            sums[m] = [m * int(j % m == 0) - sum(v[j] for l, v in sums.items() if m % l == 0)
                       for j in range(n)]
    ans = []
    for row in coeff:
        c, rem = divmod(sum(a * b for a, b in zip(row, sums[n])), sums[n][0])
        assert not rem
        ans.append(c)
    return trim(ans)


def primes(a, depth):
    """Independent primitive-word count in small binary shifts."""
    rows = sparse(a)
    counts = [0] * (depth + 1)

    def extend(path):
        m = len(path)
        if a[path[-1]][path[0]] and all(path < path[k:] + path[:k] for k in range(1, m)):
            counts[m] += 1
        if m < depth:
            for y, _ in rows[path[-1]]:
                extend(path + (y,))

    for i in range(len(a)):
        extend((i,))
    tr = traces(a, depth)
    for m in range(1, depth + 1):
        assert tr[m] == sum(k * counts[k] for k in range(1, m + 1) if m % k == 0)


def check_families():
    for q in (2, 3, 5, 8, 11):
        for d in (1, 2, 3):
            n = q * d + 1
            a = interval(n, d)
            p = detpoly(a)
            assert p == fourier(n, d)
            assert p[1:q + 1] == [0] * q
            assert -(q + 1) * p[q + 1] == n * comb(q + d - 1, q)
            tr = traces(a, q + 4)
            sums = [1]
            for m in range(1, q + 5):
                sums = mul(sums, [0] + [1] * d)
                assert tr[m] == n * sum(sums[n::n])
            if q <= 5:
                primes(a, 7)
    for q, t in [(2, 1), (2, 2), (3, 1), (5, 1), (5, 2), (7, 1)]:
        s, m = q + 1, q * t + 1
        g = interval(m, t)
        a = lex(g, [interval(s, 1)] * m)
        d = s * t + 1
        assert len(a) == q * d + 1 and all(sum(row) == d for row in a)
        outer = add(*(mul(mon(k, c * s**k), *([[1, -1]] * (m - k)))
                      for k, c in enumerate(detpoly(g))))
        p = detpoly(a)
        assert p == mul(outer, *([[1] * s] * m))
        assert not any(p[1:s])
        rooted = 1 + s**q * comb(q + t - 1, q)
        assert -s * p[s] == m * s * rooted
        assert (rooted == comb(q + d - 1, q)) == (q == 2)
        assert p != detpoly(interval(m * s, d))
        if t == 1:
            primes(a, 4)
    print("OK  15 interval Fourier products, 6 cycle substitutions, primitive words")


def check_lex():
    for g, cells in [
        (interval(3, 1), [chain(2), interval(4, 1), [[0]]]),
        (interval(5, 2), [chain(3), [[0]], interval(3, 1), chain(2), interval(4, 1)]),
        ([[0, 2, 0], [0, 0, 3], [1, 0, 0]], [chain(4), [[0]], [[0, 1], [2, 0]]]),
    ]:
        a = lex(g, cells)
        p = detpoly(a)
        for z in range(len(a) + 1):
            def pencil(b):
                return mat(len(b), lambda i, j: int(i == j) - z * b[i][j])
            d, c = [], []
            for b in cells:
                r = pencil(b)
                d.append(bareiss(r))
                c.append(bareiss([[x + 1 for x in row] for row in r]) - d[-1])
            reduced = mat(len(g), lambda i, j: int(i == j) * d[i] - z * c[i] * g[i][j])
            assert at(p, z) == bareiss(pencil(a)) == bareiss(reduced)
    print("OK  3 heterogeneous substitution identities at full interpolation depth")


def rose(l1, l2):
    """Two directed circuits meeting only at vertex zero."""
    return [[0] + list(range(1, l1)) + [0], [0] + list(range(l1, l1 + l2 - 1)) + [0]]


def voltage_rose(l1, l2, special):
    edges = []
    for j, walk in enumerate(rose(l1, l2)):
        for r, (v, w) in enumerate(zip(walk, walk[1:])):
            for voltage in special.get((j, r), [0]):
                edges.append((v, w, voltage))
    return l1 + l2 - 1, edges


def quotient(data, table, subgroup):
    """Left H-orbits of the lift. A representative suffices for outgoing arcs."""
    m, edges = data
    k = len(table)
    orbit = [min(table[h][x] for h in subgroup) for x in range(k)]
    reps = sorted(set(orbit))
    r = len(reps)
    b = [[0] * (m * r) for _ in range(m * r)]
    for i, j, voltage in edges:
        for z, g in enumerate(reps):
            b[i * r + z][j * r + reps.index(orbit[table[g][voltage]])] += 1
    return b


def dihedral(m):
    # (i,b) represents r^i s^b, in this order.
    return mat(2 * m, lambda i, j: ((i + (-1)**(i // m) * (j % m)) % m)
               + m * ((i // m + j // m) % 2))


def closed_power(a, v):
    x = [1] + [0] * (len(a) - 1)
    r = sparse(a)
    for _ in range(v):
        x = times([x], r)[0]
    return x[0]


def check_covers():
    table = dihedral(3)
    for h in (2, 3, 5, 7):
        q = 2 * h - 1
        data = voltage_rose(h, h + 1, {(0, 0): [3], (1, 0): [1]})
        a = quotient(data, table, [0])
        b = quotient(data, table, range(6))
        x, y = mon(h), mon(h + 1)
        triv = add([1], scale(x, -1), scale(y, -1))
        sign = add([1], x, scale(y, -1))
        std = add([1], y, mul(y, y), scale(mul(x, x), -1))
        assert detpoly(b) == triv
        d = detpoly(a)
        assert d == mul(triv, sign, std, std)
        assert not any(d[1:q + 1]) and d[q + 1] == -3
        assert not qfree(b, q) and closed_power(a, 2 * h) == 1
        # Regular-representation diagonal of the inverse of the return matrix.
        den = mul(triv, sign, std)
        num6 = add(mul(sign, std), mul(triv, std), scale(mul(add([2], y), triv, sign), 2))
        minor_poly = detpoly(minor(a, 0))
        assert scale(mul(minor_poly, den), 6) == mul(d, num6)
        assert div_series(minor_poly, d, 2 * h + 1)[2 * h] == 1
        w = [1 + i % 7 for i in range(len(a))]
        totals = [sum(w[i:i + 6]) for i in range(0, len(w), 6)]
        for i, row in enumerate(b):
            scores = [w[j] + q * sum(v * y for v, y in zip(a[j], w))
                      for j in range(6 * i, 6 * i + 6)]
            assert sum(scores) == totals[i] + q * sum(v * y for v, y in zip(row, totals))
        assert 6 * h >= q + 1
    # Exhaust nonempty subsets omitting the identity in S3 and D8.
    cases = 0
    for m in (3, 4):
        table = dihedral(m)
        k = len(table)
        for mask in range(1, 1 << (k - 1)):
            s = [i + 1 for i in range(k - 1) if mask >> i & 1]
            a = quotient((1, [(0, 0, x) for x in s]), table, [0])
            p = detpoly(a)
            reach = {0}
            for t in range(1, k + 1):
                reach = {table[x][y] for x in reach for y in s}
                if 0 in reach:
                    assert p[t] != 0
                    break
                assert p[t] == 0 and 1 + t * len(s) <= k
            else:
                raise AssertionError("a finite group element has finite order")
            cases += 1
    print(f"OK  4 S3 Artin and rooted inverses, {cases} nonempty bouquet palettes")


def even_half(a):
    rows = sparse(a)
    current = [{i} for i in range(len(a))]
    for t in range(1, 2 * len(a) + 1):
        current = [{y for x in s for y, _ in rows[x]} for s in current]
        if t % 2 == 0 and any(i in s for i, s in enumerate(current)):
            return t // 2
    raise AssertionError("no even return")


def check_subgroups():
    table = dihedral(4)
    groups = [set(i for i in range(8) if mask >> i & 1) for mask in range(1, 256, 2)]
    groups = [s for s in groups if all(table[x][y] in s for x in s for y in s)]
    assert len(groups) == 10
    for a, q in [(1, 4), (2, 9), (3, 14)]:
        data = voltage_rose(2 * a, 2 * q + 1, {(0, 0): [1], (1, 0): [0, 4], (1, 1): [0, 5]})
        lift = quotient(data, table, [0])
        assert qfree(lift, q)
        budgets = []
        for s in groups:
            b = quotient(data, table, s)
            h = even_half(b)
            c = list(map(max, zip(*b)))
            assert len(s) * h < 1 + q * max(c)
            if s in ({0, 2, 4, 6}, {0, 2, 5, 7}):
                assert h == 2 * a
                budgets.append([F(1 + q * z, h * len(s)) for z in c])
        assert len(budgets) == 2
        assert max((x + y) / 2 for x, y in zip(*budgets)) == F(2 + 3 * q, 16 * a) <= 1
    print("OK  3 D8 mixed certificates against all 10 individual subgroup bounds")


def check_twins():
    """Compare the voltage test with actual two-sided neighborhoods."""
    table = dihedral(3)
    k = len(table)
    for q in (2, 5, 7):
        s = q + 1
        # Duplicate one base vertex, then change the gauge in each fiber.
        base = lex(interval(s, 1), [[[0, 0], [0, 0]]] + [[[0]]] * (s - 1))
        inv = [row.index(0) for row in table]
        edges = [(i, j, table[table[inv[i % k]][t]][j % k])
                 for i, row in enumerate(base) for j, b in enumerate(row) if b
                 for t in (0, 1, 3)]
        lift = quotient((len(base), edges), table, [0])
        assert qfree(lift, q)
        translated = []
        for i in range(len(base)):
            for g in range(k):
                out = {(j, table[g][t]) for u, j, t in edges if u == i}
                inc = {(u, table[g][inv[t]]) for u, j, t in edges if j == i}
                translated.append((out, inc))
        for x, (out, inc) in enumerate(translated):
            assert out == {divmod(j, k) for j, b in enumerate(lift[x]) if b}
            assert inc == {divmod(i, k) for i, row in enumerate(lift) if row[x]}
        assert all(sum(t == u for u in translated[k:2 * k]) == 1 for t in translated[:k])
    print("OK  3 non-tight S3 lifts with twin fibers after gauge changes")


def kernel(a, w):
    o = [sum(v * y for v, y in zip(row, w)) for row in a]
    return mat(len(a), lambda i, j: F(a[i][j] * w[j], o[i]))


def return_law(p, x, pi, q):
    d, c = detpoly(p), detpoly(minor(p, x))
    assert sum(d) == 0 and sum(c) > 0
    num = add(c, scale(d, -1))
    assert not any(num[:q + 1])
    mean = -F(sum(der(d)), sum(c))
    factorial = -F(sum(der(der(d))), sum(c)) - 2 * mean * F(sum(der(c)), sum(c))
    variance = factorial + mean - mean**2
    assert mean == 1 / pi[x] and variance >= 0
    # Tilt by exp(t) on all edges entering x. Differentiate the polynomial
    # det(I-exp(-p(t)) P_t) twice implicitly at t=0.
    tilted = mat(len(p), lambda i, j: p[i][j] * (1 + int(j == x)))
    assert detpoly(tilted) == add(scale(d, 2), scale(c, -1))
    mixed = sum(der(d)) - sum(der(c))
    dd = sum(der(der(d))) + sum(der(d))
    slope = -F(sum(c), sum(der(d)))
    curvature = F(dd * slope**2 - 2 * mixed * slope - sum(c), sum(der(d)))
    assert slope == pi[x] and curvature == pi[x]**3 * variance
    terms = div_series(num, c, 2 * q + 8)
    active = [int(i == x) for i in range(len(p))]
    rows = sparse(p)
    for f in terms[1:]:
        active = times([active], rows)[0]
        assert f == active[x] >= 0
        active[x] = 0
    return variance


def mass(w, subset):
    return sum((w[i] for i in subset), F(0))


def set_loss(p, pi, subset, m):
    """Unconditional short-return deficit by killed transitions."""
    v = [x if j in subset else 0 for j, x in enumerate(pi)]
    loss = 0
    for j in range(1, m):
        v = times([v], sparse(p))[0]
        loss += (m - j) * mass(v, subset)
        for x in subset:
            v[x] = 0
    return loss


def check_window(a, p, pi, w, q):
    n = len(a)
    left, right = q // 2, q - q // 2
    out = [{j for j, t in enumerate(row) if t} for row in a]
    inc = [{j for j, t in enumerate(row) if t} for row in zip(*a)]
    exact = sum(w[i] * (set_loss(p, pi, out[i], left) + set_loss(p, pi, inc[i], right))
                for i in range(n))
    acc = F(0)

    def visit(path, prob):
        nonlocal acc
        if len(path) < q - 1:
            for j in sorted(out[path[-1]]):
                visit(path + [j], prob * p[path[-1]][j])
            return
        mid = path[left - 1]
        layers = [inc[i] for i in path[:left]] + [out[i] for i in path[left - 1:]]
        back = set.union(*layers[:left])
        forward = set.union(*layers[left:])
        assert back.isdisjoint(forward) and mid not in back | forward
        total = sum(mass(w, s) for s in layers)
        loss = total - mass(w, back | forward)
        hole = mass(w, set(range(n)) - {mid} - back - forward)
        assert total + hole == sum(w) - w[mid] + loss
        # q-th power form of the pathwise AM-GM step, exact even at equality.
        assert prod(q * mass(w, s) for s in layers) <= total**q
        acc += prob * loss

    for x in range(n):
        visit([x], pi[x])
    assert acc == exact
    return acc


def pressure_witness(a, w, q):
    # Clear column denominators with diag(W-w).
    n, total = len(a), sum(w)
    b = mat(n, lambda i, j: int(i == j) * (total - w[j]) - q * a[i][j] * w[j])
    den = bareiss(b)
    assert den != 0
    nums = [bareiss(mat(n, lambda i, j: 1 if j == r else b[i][j])) for r in range(n)]
    assert all(y * den > 0 for y in nums)
    assert all(sum(x * y for x, y in zip(row, nums)) == den for row in b)


def check_entropy():
    """Check (27)-(28) by exponentiating after clearing rational probabilities."""
    for q, d in [(2, 3), (5, 2), (6, 3), (8, 2), (11, 1)]:
        n = q * d + 1
        a = interval(n, d)
        w = [1 + (i * i + i) % 4 for i in range(n)]
        p = kernel(a, w)
        channel = mat(n, lambda i, j: sum(p[(i + t * d) % n][j] for t in range(q)) / q)
        # Uniform input. The final output law need not be uniform.
        assert list(map(sum, zip(*p))) == list(map(sum, zip(*channel)))
        assert all(sum(row) == 1 and not row[i] for i, row in enumerate(channel))
        den = lcm(*(x.denominator for row in p + channel for x in row))

        def entropy_product(rows):
            # exp(-n * den * conditional entropy).
            return prod(x ** int(x * den) for row in rows for x in row if x)

        assert entropy_product(p) == q ** (n * den) * entropy_product(channel)
        assert min(w[i] + q * sum(y * z for y, z in zip(row, w))
                   for i, row in enumerate(a)) <= sum(w)
    print("OK  5 channel certificates with exact entropy gain log(q)")


def check_dynamics():
    for q in (2, 3, 5, 6, 9):
        # An irregular binary graph, branch probabilities 1/3 and 2/3.
        s = q + 1
        data = voltage_rose(s, s + 1, {})
        a = quotient(data, [[0]], [0])
        w = [1 + (7 * j) % 5 for j in range(len(a))]
        w[1], w[s] = 1, 2
        p = kernel(a, w)
        pi = [F(v, 3 * s + 2) for v in [3] + [1] * (s - 1) + [2] * s]
        assert times([pi], sparse(p))[0] == pi and sum(pi) == 1
        for i in range(len(a)):
            variance = return_law(p, i, pi, q)
            if i == 0:
                assert variance == F(2, 9)
        assert check_window(a, p, pi, w, q) == 0
        pressure_witness(a, w, q)
        c = interval(2 * q + 1, 2)
        pc = kernel(c, [1] * len(c))
        uniform = [F(1, len(c))] * len(c)
        loss = check_window(c, pc, uniform, list(range(1, len(c) + 1)), q)
        assert (loss > 0) == (q > 2)
        assert return_law(pc, 0, uniform, q) > 0
        for i in range(len(c)):
            shells = [{(i + 2 * j + step) % len(c) for step in (1, 2)} for j in range(q)]
            assert set.union(*shells) == set(range(len(c))) - {i}
    print("OK  Kac, pressure curvature, killed returns, split windows and positive witnesses")


def kron(a, b):
    return [[x * y for x in row for y in sub] for row in a for sub in b]


def check_obstructions():
    for q in (3, 5, 8, 12):
        s, n = q + 1, 2 * (q + 1)
        a = lex(interval(s, 1), [chain(2)] * s)
        p = detpoly(a)
        assert p == add([1], scale(mul(*([[0, 2, 1]] * s)), -1))
        assert at(p, F(q, n - 1)) < 0
        assert at(subst_scale(p, F(35, 36)), F(q, n - 1)) < 0
        common = add(p, scale(mul([0, 1], der(p)), -F(1, n)))
        # Rotation gives all other layers.
        assert common == detpoly(minor(a, 0)) == detpoly(minor(a, 1))
        assert all(int(j % 2 == 1) + q * sum(a[i][j] for i in range(1, n, 2)) <= s
                   for j in range(n))
    for q in (2, 5, 8):
        g = interval(2 * q + 1, 2)
        b = mat(4, lambda i, j: int(i % 2 == j // 2))
        a, f = kron(g, b), kron(g, [[F(1, 2)] * 4] * 4)
        assert a != f and all(sum(r) == 4 for r in a + f)
        a2 = times(a, sparse(a))
        assert a2 == times(f, sparse(f))
        assert times(a2, sparse(a)) == times(a2, sparse(f))
        assert qfree(a, q) and detpoly(a) == detpoly(f)
        assert detpoly(minor(a, 0)) == detpoly(minor(f, 0))
        assert sum(x > 0 for x in f[0]) == 2 * sum(a[0])
    print("OK  4 binary and bounded fractional violations, 3 indistinguishable return pairs")


def main():
    check_families()
    check_lex()
    check_covers()
    check_subgroups()
    check_twins()
    check_dynamics()
    check_entropy()
    check_obstructions()
    print("PASS  DATG 8 exact finite checks")


if __name__ == "__main__":
    main()
