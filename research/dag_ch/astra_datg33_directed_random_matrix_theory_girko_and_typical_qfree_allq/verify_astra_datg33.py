#!/usr/bin/env python3
"""Exact finite checks for DATG 33. Standard library only, no files written."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial
from resource import RUSAGE_SELF, getrusage
from time import monotonic_ns


def zeros(n):
    return [[0] * n for _ in range(n)]


def eye(n):
    a = zeros(n)
    for i in range(n):
        a[i][i] = 1
    return a


def transpose(a):
    return [list(col) for col in zip(*a)]


def mul(a, b):
    assert len(a[0]) == len(b)
    c = [[0] * len(b[0]) for _ in a]
    for row, out in zip(a, c):
        for k, x in enumerate(row):
            if x:
                for j, y in enumerate(b[k]):
                    if y:
                        out[j] += x * y
    return c


def mv(a, x):
    return [sum(v * y for v, y in zip(row, x) if v) for row in a]


def gram(a):
    return mul(a, transpose(a))


def shift(a, z, factor=-1):
    return [[z * int(i == j) + factor * x for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def score(a, q):
    return shift(a, 1, q)


def det(a):
    """Bareiss elimination with row pivoting. Input is integral."""
    n = len(a)
    b = [row[:] for row in a]
    sign = prev = 1
    for k in range(n - 1):
        if not b[k][k]:
            j = next((i for i in range(k + 1, n) if b[i][k]), None)
            if j is None:
                return 0
            b[j], b[k] = b[k], b[j]
            sign = -sign
        p = b[k][k]
        for i in range(k + 1, n):
            v = b[i][k]
            for j in range(k + 1, n):
                value = p * b[i][j] - v * b[k][j]
                b[i][j], rem = divmod(value, prev)
                assert rem == 0
            b[i][k] = 0
        prev = p
    return sign * b[-1][-1]


def solve(a, b):
    n = len(a)
    rows = [list(map(F, row)) + [F(y)] for row, y in zip(a, b)]
    for k in range(n):
        j = next(i for i in range(k, n) if rows[i][k])
        rows[j], rows[k] = rows[k], rows[j]
        piv = rows[k][k]
        rows[k] = [x / piv for x in rows[k]]
        for j in range(n):
            if j != k and rows[j][k]:
                t = rows[j][k]
                rows[j] = [x - t * y for x, y in zip(rows[j], rows[k])]
    ans = [r[-1] for r in rows]
    assert mv(a, ans) == list(b)
    return ans


def check_cover(a, q, x, y):
    check_payoff(score(a, q), x, y)


def check_payoff(m, x, y):
    assert len(x) == len(y) == len(m)
    assert min(x) >= 0 and min(y) >= 0 and sum(x) == sum(y) > 0
    assert min(mv(m, x)) >= 1
    assert max(mv(transpose(m), y)) <= 1


def game(a, q):
    return game_from_score(score(a, q))


def game_from_score(m):
    """Bland simplex for the packing, reading the cover from slack prices."""
    n = len(m)
    basis = list(range(n, 2 * n))
    tab = [list(map(F, row + ident + [1]))
           for row, ident in zip(transpose(m), eye(n))]
    tab.append(list(map(F, [-1] * n + [0] * (n + 1))))
    while True:
        j = next((j for j in range(2 * n) if tab[n][j] < 0), None)
        if j is None:
            break
        _, _, i = min((row[-1] / row[j], basis[i], i)
                      for i, row in enumerate(tab[:-1]) if row[j] > 0)
        basis[i] = j
        p = tab[i][j]
        tab[i] = [x / p for x in tab[i]]
        for k in range(n + 1):
            if k != i and tab[k][j]:
                coeff = tab[k][j]
                tab[k] = [x - coeff * y for x, y in zip(tab[k], tab[i])]
    y = [F(0)] * n
    for i, j in enumerate(basis):
        if j < n:
            y[j] = tab[i][-1]
    x = tab[n][n:2*n]
    check_payoff(m, x, y)
    assert sum(y) == tab[n][-1]
    return F(1) / sum(y)


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def characteristic(a):
    """Newton sums, monic coefficients in descending order."""
    n = len(a)
    powers, coeffs, b = [n], [1], eye(n)
    for k in range(1, n + 1):
        b = mul(a, b)
        powers.append(trace(b))
        t, rem = divmod(-sum(coeffs[i] * powers[k-i] for i in range(k)), k)
        assert rem == 0
        coeffs.append(t)
    assert coeffs[-1] == (-1)**n * det(a)
    return coeffs, powers


def evaluate(coeffs, z):
    val = 0
    for c in coeffs:
        val = val * z + c
    return val


def audit_spectrum(a, q, hermitize=True):
    n = len(a)
    coeffs, powers = characteristic(a)
    assert qfree(a, q) and not any(powers[1:q+1]) and not any(coeffs[1:q+1])
    for z in (-2, 1, n + 1):
        assert evaluate(coeffs, z) == det(shift(a, z))
    m = score(a, q)
    d = det(m)
    assert d % q == 1 and d == (-q)**n * evaluate(coeffs, F(-1, q))
    g = gram(m)
    assert det(g) == d*d
    if hermitize:
        block = [[0]*n + row for row in m] + [row + [0]*n for row in transpose(m)]
        gc, _ = characteristic(g)
        hc, _ = characteristic(block)
        assert hc[::2] == gc and not any(hc[1::2])
        assert det(block) == (-1)**n * d*d
    return coeffs


def interval(q, d):
    n = q*d + 1
    return [[int(1 <= (j-i) % n <= d) for j in range(n)] for i in range(n)]


def bit_rows(a):
    return [sum(1 << j for j, x in enumerate(row) if x) for row in a]


def union_neighbors(rows, bits):
    out = 0
    while bits:
        bit = bits & -bits
        out |= rows[bit.bit_length()-1]
        bits -= bit
    return out


def qfree(a, q):
    rows = bit_rows(a)
    for i, start in enumerate(rows):
        layer = start
        for _ in range(q):
            if layer & (1 << i):
                return False
            layer = union_neighbors(rows, layer)
    return True


def strong(a):
    for b in (a, transpose(a)):
        rows = bit_rows(b)
        reached = wave = 1
        while wave:
            wave = union_neighbors(rows, wave) & ~reached
            reached |= wave
        if reached.bit_count() != len(rows):
            return False
    return True


def check_prime(a):
    """Close every pair under all distinguishing outside vertices."""
    n = len(a)
    outs, ins = bit_rows(a), bit_rows(transpose(a))
    all_bits = (1 << n) - 1
    for i in range(n):
        distinguish = [(outs[i] ^ outs[j]) | (ins[i] ^ ins[j]) for j in range(n)]
        for j in range(i+1, n):
            marked = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and marked != all_bits:
                bit = todo & -todo
                add = distinguish[bit.bit_length()-1] & ~marked
                todo = (todo - bit) | add
                marked |= add
            assert marked == all_bits


def deterministic_draws(seed):
    """Integer stream for reproducible support points, never a probability test."""
    while True:
        seed = (1664525 * seed + 1013904223) % (1 << 32)
        yield seed


def assemble(base, m, blocks):
    a = zeros(len(base)*m)
    for (i, j), block in blocks.items():
        assert base[i][j] and len(block) == m
        for k, row in enumerate(block):
            a[i*m+k][j*m:(j+1)*m] = row
    return a


def arcs(base):
    return [(i, j) for i, row in enumerate(base) for j, x in enumerate(row) if x]


def cover_matrix(base, m, seed, voltage=None):
    stream = deterministic_draws(seed)
    blocks = {}
    for i, j in arcs(base):
        if voltage is None:
            perm = sorted(range(m), key=lambda _: next(stream))
        else:
            step = (j-i) % len(base)
            perm = [(x + voltage[step-1]) % m for x in range(m)]
        blocks[i, j] = [[int(y == perm[x]) for y in range(m)] for x in range(m)]
    a = assemble(base, m, blocks)
    u = [[int(i//m == j) for j in range(len(base))] for i in range(len(a))]
    assert mul(a, u) == mul(u, base)
    assert mul(transpose(a), u) == mul(u, transpose(base))
    return a


def check_lifts():
    checks = 0
    for q in range(2, 9):
        base = interval(q, 2)
        n = len(base)
        sums = characteristic(base)[1]
        assert sums[q+1] > 0 and sums[q+2] > 0
        audit_spectrum(base, q)
        for modified in (False, True):
            b = [row[:] for row in base]
            if modified:
                b[0][1] = 0
                b[-1][0] = 0
            v = game(b, q)
            a = cover_matrix(b, 2, q*97)
            assert strong(b) or modified
            assert qfree(a, q) and 2*game(a, q) == v
            # Split a two-sheet lift into quotient and signed new block.
            signed = [[a[2*i][2*j] - a[2*i][2*j+1] for j in range(n)] for i in range(n)]
            for z in (-2, 0, 2, 5):
                assert det(shift(a, z)) == det(shift(b, z)) * det(shift(signed, z))
                for t in (-1, 2):
                    def value(x):
                        return det(shift(gram(shift(x, z)), t))
                    assert value(a) == value(b) * value(signed)
            checks += 1
        voltage = cover_matrix(base, 3, 0, [1, 2])
        assert qfree(voltage, q) and gram(voltage) == gram(transpose(voltage))
        assert game(voltage, q) == F(1, 3)
        # A degree-two permutation cover is a legal conditioned regular sample.
        assert set(map(sum, voltage)) == set(map(sum, transpose(voltage))) == {2}
        cycle = interval(q, 1)
        collapsed = assemble(cycle, 3, {e: [[1, 0, 0] for _ in range(3)] for e in arcs(cycle)})
        assert qfree(collapsed, q) and game(collapsed, q) >= F(q, q+1)
    # Compare histogramming words with the multinomial radial moments.
    for d in range(2, 5):
        for j in range(1, 6):
            counts = Counter(tuple(word.count(i) for i in range(d))
                             for word in product(range(d), repeat=j))
            moment = sum(c*c for c in counts.values())
            formula = 0
            for ns in product(range(j+1), repeat=d):
                if sum(ns) == j:
                    c = factorial(j)
                    for v in ns:
                        c //= factorial(v)
                    formula += c*c
            assert moment == formula
    print(f"Permutation covers: {checks} regular and irregular splittings, 7 voltage covers")

def _free_word_count(signs, d):
    """Return words of the free group, grouped by the signs of the stack."""
    states = {(): 1}
    for sign in signs:
        nxt = Counter()
        for stack, count in states.items():
            cancel = int(bool(stack) and stack[-1] == -sign)
            if cancel:
                nxt[stack[:-1]] += count
            nxt[stack + (sign,)] += (d - cancel) * count
        states = nxt
    return states.get((), 0)


def _circular_pairings(word, memo):
    """Noncrossing pairs must have opposite signs and matching colors."""
    if word not in memo:
        memo[word] = sum(
            _circular_pairings(word[1:j], memo) * _circular_pairings(word[j+1:], memo)
            for j in range(1, len(word), 2) if word[j] == -word[0]
        )
    return memo[word]


def _haar_cumulant(word, d):
    """Alternating cumulants of a sum of d free Haar unitaries."""
    k = len(word) // 2
    if len(word) % 2 or any(x == y for x, y in zip(word, word[1:])):
        return 0
    return d * (-1)**(k-1) * (comb(2*k-2, k-1) // k)


def _free_nc_moment(word, d, shorter):
    # Choose the block containing 0. Each complementary interval has its
    # own independent noncrossing partition, already evaluated in shorter.
    value = 0
    for mask in range(1 << (len(word)-1)):
        if mask.bit_count() % 2 == 0:
            continue
        block = [0] + [j+1 for j in range(len(word)-1) if mask & (1 << j)]
        term = _haar_cumulant(tuple(word[j] for j in block), d)
        for a, b in zip(block, block[1:] + [len(word)]):
            term *= shorter[word[a+1:b]]
        value += term
    return value


def _free_mul(a, b):
    """Truncated formal power series, constant coefficient first."""
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(len(a))]


def _free_check_S(moments, inverse):
    # inverse(w) = w S(w)/(1+w). Test (M-1)(inverse(w)) = w.
    n = len(moments) - 1
    power = [1] + [0]*n
    out = [0]*(n+1)
    for coefficient in moments[1:]:
        power = _free_mul(power, inverse)
        out = [x + coefficient*y for x, y in zip(out, power)]
    assert out == [0, 1] + [0]*(n-1)


def check_free():
    words = edges = 0
    order = 9
    for d in range(1, 7):
        shorter = {(): 1}
        for size in range(1, 9):
            for word in product((-1, 1), repeat=size):
                count = _free_word_count(word, d)
                assert count == _free_nc_moment(word, d, shorter)
                shorter[word] = count
                words += 1
        moments = [_free_word_count((-1, 1)*j, d) for j in range(order+1)]
        # Inverse series w(d+w)/(d^2(1+w)^2).
        inverse = [0] + [F((-1)**(j-1)*(d*j-j+1), d*d)
                         for j in range(1, order+1)]
        _free_check_S(moments, inverse)
        if d == 1:
            assert moments == [1]*(order+1)
            continue
        for j in range(1, 13):
            # Brown radial CDF, reciprocal S-transform and derivative in squared radius.
            mass = F(j, 13)
            S = (d-1+mass) / (d*d*mass)
            r2 = 1/S
            assert 0 < r2 < d and (d-1)*r2/(d*d-r2) == mass
            assert F(d*d*(d-1), 1)/(d*d-r2)**2 == (d-1+mass)**2/(d*d*(d-1))
            # Exterior edge of the Hermitized free Haar sum. Here w=-b/t
            # and t is the cavity parameter. Check the cavity equation,
            # its stationary value and the vanishing logarithmic derivative.
            w = F(1, d+j)
            den = w*w*(2*d-1-d*w)
            R = (1+(d-2)*w)/den
            T = (1-d*w)/den
            edge2 = (1-d*w)**3/den
            assert R > d and 1/R < w < F(1, d) and 0 < T < R
            x = 1 - d*w
            scaled_den = (1-x)**2 * (2*d-2+x)
            assert R/d == (2*d-2-(d-2)*x)/scaled_den
            assert edge2/d == d*x**3/scaled_den
            a = 1/(1-x)
            assert (a-1)**3/(2*a) == x**3/(2*(1-x)**2)
            assert w*(R-(1-w)*T) == 1 and edge2 == T*(1-d*w)**2
            assert -2*d/(1-d*w) + R/(R*w-1) - 1/w + 1/(1-w) == 0
            edges += 1
    memo = {(): 1}
    for length in range(1, 12):
        colors = tuple(range(1, length+1))
        block = colors + tuple(-c for c in reversed(colors))
        moments = [_circular_pairings(block*k, memo) for k in range(order+1)]
        assert moments == [comb((length+1)*k, k)//(length*k+1)
                           for k in range(order+1)]
        # Circular product has S(w)=(1+w)^(-length).
        inverse = [0] + [(-1)**(j-1)*comb(length+j-1, j-1)
                         for j in range(1, order+1)]
        _free_check_S(moments, inverse)
        for j in range(1, 8):
            mass = F(j, 8)
            assert 1 / (1 + (mass-1))**(-length) == mass**length
    for j in range(1, 41):
        # Circular edge. Parameter a=r^2-y^2, R=r^2, T=y^2.
        a = 1 + F(j, 9)
        R, T = a*(a+1)/2, a*(a-1)/2
        assert R > 1 and 0 < T < R and R-T == a
        assert (T-R)**2 == T+R and T*(1+1/(T-R))**2 == (a-1)**3/(2*a)
        assert T == (2*R+1-(2*a+1))/2 and (2*a+1)**2 == 1+8*R
        edges += 1
    print(f"Free laws: {words} word moments, 17 inverse series, {edges} radial edges")

def cut_certificate(bits, q):
    """bits[i] retains i -> i+1. Return a cover, packing and reciprocal value."""
    n = len(bits)
    r = F(-1, q)
    x, y = [F(0)] * n, [F(0)] * n
    cost = F(n, q + 1)
    cuts = [i for i, keep in enumerate(bits) if not keep]
    if not cuts:
        return [F(1, q + 1)] * n, [F(1, q + 1)] * n, cost
    for a, b in zip(cuts, cuts[1:] + [cuts[0] + n]):
        h = b - a
        cost += (1 - r**h) / (1 - r)**2
        x[b % n] = y[b % n] = F(1)
        for i in range(a + 2, b):
            x[i % n] = (1 - x[(i - 1) % n]) / q
        for i in range(b - 2, a, -1):
            y[i % n] = (1 - y[(i + 1) % n]) / q
    return x, y, cost


def reversal_certificate(A, q):
    """Mixed orientations. Each arm lists the vertices after its source."""
    n = len(A)
    r = F(-1, q)
    out = [[j for j in range(n) if A[i][j]] for i in range(n)]
    x = [F(int(not row)) for row in out]
    y, cost = x.copy(), sum(x)

    def slope(arm):
        return (1 - r**(len(arm) - 1)) / (1 - r)

    for i, row in enumerate(out):
        if len(row) != 2:
            continue
        arms = []
        for j in row:
            arm = [j]
            while out[arm[-1]]:
                arm.append(out[arm[-1]][0])
            arms.append(arm)
        arms.sort(key=slope)
        y[i] = slope(arms[0]) / q
        cost += y[i]
        for k, arm in enumerate(arms):
            h = len(arm)
            cost += F(h, q + 1) + (1 - r**h) / (1 - r)**2 - 1
            if h == 1:
                continue
            x[arm[0]] = F(1 - k, q)
            for j in range(1, h - 1):
                x[arm[j]] = (1 - x[arm[j - 1]]) / q
            for j in range(h - 3, -1, -1):
                y[arm[j]] = (1 - y[arm[j + 1]]) / q
    return x, y, cost


def check_marked_permutations():
    """Count untouched labels and the unmarked gaps after each marked label."""
    cases = 0
    for m in range(1, 8):
        for k in range(m + 1):
            counts = Counter()
            for sigma in permutations(range(m)):
                gaps = []
                for i in range(k):
                    j, gap = sigma[i], 0
                    while j >= k:
                        j, gap = sigma[j], gap + 1
                    gaps.append(gap)
                counts[(m - k - sum(gaps), *gaps)] += 1
                cases += 1
            assert len(counts) == comb(m, k)
            assert set(counts.values()) == {factorial(k) * factorial(m - k)}
    return cases


def check_sparse_rows():
    """Check conditional row laws and simultaneous deletion against simple cycles."""
    cases = 0
    for q in range(2, 8):
        n = q + 1
        root = 0
        for seed in range(4):
            # The first two remainders are acyclic. Others may contain forbidden cycles.
            A = zeros(n)
            for i in range(1, n):
                for j in range(n):
                    if i != j and (j < i or seed >= 2):
                        A[i][j] = int((11*i + 7*j + i*j + seed) % 5 < 2)
            if seed == 0:
                A = zeros(n)
                for i in range(1, n):
                    A[i][i - 1] = 1
            admissible = qfree(A, q)
            reached = {root}
            for _ in range(q - 1):
                reached |= {i for i in range(n) if any(A[i][j] for j in reached)}
            allowed = set(range(n)) - reached
            # Relative Bernoulli weights at p=2/5, before and after conditioning.
            hist, altered = Counter(), Counter()
            for bits in product(range(2), repeat=n - 1):
                A[root] = [0, *bits]
                targets = {j for j in range(1, n) if A[root][j]}
                good = qfree(A, q)
                assert good == (admissible and targets <= allowed)
                w = 2**len(targets) * 3**(n - 1 - len(targets))
                if good:
                    hist[len(targets)] += w
                # Find every short simple cycle by its least vertex.
                B = [row[:] for row in A]

                def visit(path):
                    i = path[-1]
                    if A[i][path[0]]:
                        for a, b in zip(path, path[1:] + path[:1]):
                            B[a][b] = 0
                    if len(path) < q:
                        for j in range(path[0] + 1, n):
                            if A[i][j] and j not in path:
                                visit(path + [j])

                for start in range(n):
                    visit([start])
                assert qfree(B, q)
                kept = {j for j in range(n) if B[root][j]}
                assert kept == targets & allowed
                altered[len(kept)] += w
                cases += 1
            a = len(allowed)
            for h in range(a + 1):
                weight = comb(a, h) * 2**h * 3**(a - h)
                assert hist[h] == int(admissible) * weight * 3**(n - 1 - a)
                assert altered[h] == weight * 5**(n - 1 - a)
    return cases


def check_gaps():
    marked = check_marked_permutations()
    sparse = check_sparse_rows()
    patterns = 0
    for q in range(2, 9):
        r = F(-1, q)
        for p in (F(1, 7), F(2, 5), F(1, 2), F(5, 8)):
            t, u = 1 - p, p * (1 - p)
            # Geometric renewal reward and the extrema of two signed powers.
            assert F(1, q + 1) + t * (1 - t*r/(1-p*r)) / (1-r)**2 == (q-(q-1)*p)/(q+p)
            b = u * (1/(1-p*r) + 1/(1-t*r) - 1)
            big = (1-u + u*r*b) / (1-u**2*r**2)
            small = b + u*r*big
            assert big == 1-u + u*r*small
            mean_slope = (1-big)/(1-r)
            den = 1-r + u*r + u**2*r**3
            assert mean_slope == u*(1-u*r**2)/den
            arm_cost = sum(1/(s*(q+1)) + (1-s*r/(1-(1-s)*r))/(1-r)**2 - 1
                           for s in (p, t))
            rate = u*(1 + arm_cost + mean_slope/q)
            assert rate == (u**2*r**3 + u**2*r**2 + 2*u*r - r + u)/den
        for n in range(q + 1, 10, q + 1):
            p, t = F(2, 5), F(3, 5)
            expected = F(0)
            for bits in product(range(2), repeat=n):
                A = zeros(n)
                for i, keep in enumerate(bits):
                    A[i][(i + 1) % n] = keep
                x, y, cost = cut_certificate(bits, q)
                check_cover(A, q, x, y)
                assert sum(x) == cost
                expected += cost * p**sum(bits) * t**(n - sum(bits))
                if sum(bits) == n - 1 and not bits[0]:
                    assert game(A, q) * cost == 1
                if 0 < sum(bits) < n:
                    for i, forward in enumerate(bits):
                        if not forward:
                            A[(i + 1) % n][i] = 1
                    x, y, cost = reversal_certificate(A, q)
                    check_cover(A, q, x, y)
                    assert sum(x) == cost
                    if bits == tuple(i % 2 for i in range(n)):
                        assert game(A, q) * cost == 1
                patterns += 1
            reward = sum(t**2 * p**(h - 1) * (1 - r**h) for h in range(1, n))
            reward += t*p**(n-1)*(1-r**n)
            assert expected == F(n, q+1) + n*reward/(1-r)**2
    print(f"Cuts/reversals {patterns} patterns, {marked} marked permutations, {sparse} sparse rows")

def wall_child(q, r, switched):
    """Four source rows, a tight interval core and two identical incoming paths."""
    core = interval(q, 2)
    n = len(core)
    size = n + 4 + 2 * r
    a = zeros(size)
    for i in range(n):
        a[i][:n] = core[i]
    for i in range(4):
        a[n + i][1] = a[n + i][2] = 1
        for j, head in enumerate((0, 3, 4), 1):
            a[n + i][head] = int((i in (0, j)) != switched)
    for start in (n + 4, n + 4 + r):
        for k in range(r):
            a[start + k][:n] = [1] * n
            if k + 1 < r:
                a[start + k][start + k + 1] = 1
    x = [F(1, n)] * n + [F(0)] * (size - n)
    y = x[:]
    if switched:
        m = score(core, q)
        b = [q * int(i in (1, 2)) for i in range(n)]
        row = solve(transpose(m), b)
        h = max(row)
        assert h >= F(q, n)
        t = F(1, n) / h
        j = row.index(h)
        col = solve(m, [int(i == j) for i in range(n)])
        for i in range(n):
            x[i] += t * col[i]
            y[i] -= t * row[i]
        y[n] = t
        assert sum(x) == 1 + t / n
        assert q * (x[1] + x[2]) == 1
    check_cover(a, q, x, y)
    return a, x, y


def wall_join(q, children):
    """Lift both cyclic quotient solutions to exact full-graph certificates."""
    length = len(children)
    size = len(children[0][0])
    a = zeros(length * size)
    quotient = zeros(length)
    for i, (child, x, _) in enumerate(children):
        offset = i * size
        nxt = (i + 1) % length
        for j in range(size):
            a[offset + j][offset:offset + size] = child[j]
            a[offset + j][nxt * size:(nxt + 1) * size] = [1] * size
        quotient[i][i] = F(1) / sum(x)
        quotient[i][nxt] = q
    u = solve(quotient, [1] * length)
    v = solve(transpose(quotient), [1] * length)
    assert min(u + v) >= F(q - 1, q * q) and max(u + v) <= F(1, q)
    x_full, y_full = [], []
    for i, (_, x, y) in enumerate(children):
        x_full.extend(u[i] * quotient[i][i] * w for w in x)
        y_full.extend(v[i] * quotient[i][i] * w for w in y)
    check_cover(a, q, x_full, y_full)
    assert strong(a) and qfree(a, q)
    return a, F(1) / sum(x_full)


def check_walls():
    certificates = determinants = 0
    for q in range(2, 9):
        for switched in (False, True):
            child, x, _ = wall_child(q, 0, switched)
            assert (sum(x) > 1) == switched
            assert game(child, q) == F(1) / sum(x)
            certificates += 1
    for q, r in ((2, 2), (3, 3), (5, 2)):
        n, length = 2 * q + 1, q + 1
        original, changed = [wall_child(q, r, flag) for flag in (False, True)]
        size = len(original[0])
        flags = [i % 2 == 0 for i in range(length)]
        a, tight = wall_join(q, [original] * length)
        b, slack = wall_join(q, [changed if flag else original for flag in flags])
        assert slack < tight == 1
        certificates += 4
        # Twice the reflection has integral rows and intertwines the whole joins.
        w = zeros(len(a))
        for i in range(len(a)):
            w[i][i] = 2
        for slot, flag in enumerate(flags):
            if flag:
                start = slot * size + n
                for i in range(start, start + 4):
                    for j in range(start, start + 4):
                        w[i][j] = 1 - 2 * int(i == j)
        assert all(sum(row) == 2 for row in w)
        assert gram(w) == shift(zeros(len(a)), 4)
        assert mul(w, a) == mul(b, w)
        # Opposite path vectors cancel in every complete join.
        test = [0] * len(a)
        for j in range(r):
            test[n + 4 + j] = (-q) ** (r - j - 1)
            test[n + 4 + r + j] = -test[n + 4 + j]
        assert sum(t * t for t in test) == 2 * sum(q ** (2 * j) for j in range(r))
        assert sum(t * t for t in mv(score(b, q), test)) == 2
        # Product over all outer phases, evaluated without adjoining roots of unity.
        core = interval(q, 2)
        for num, den in ((-1, q), (1, 1), (3, 1)):
            z = F(num, den)
            base = det([[num * int(i == j) - den * core[i][j]
                         for j in range(n)] for i in range(n)])
            child_det = F(base, den ** n) * z ** (4 + 2 * r)
            response = n / (z - 2) + 4 / z + 14 / (z * (z - 2))
            response += 2 * (1 + n / (z - 2)) * sum(
                (r - j + 1) / z ** j for j in range(1, r + 1))
            actual = det([[num * int(i == j) - den * entry
                           for j, entry in enumerate(row)] for i, row in enumerate(b)])
            assert actual == den ** len(b) * child_det ** length * (1 - response ** length)
            determinants += 1
    print(f"Switching and paths: {certificates} certificates, {determinants} determinant checks")


def check_bernoulli():
    samples = 0
    for q in range(2, 8):
        for d in (1, 2):
            b = interval(q, d)
            m = 3
            stream = deterministic_draws(734*q+d)
            blocks = {e: [[next(stream) >> 31 for _ in range(m)] for _ in range(m)]
                      for e in arcs(b)}
            a = assemble(b, m, blocks)
            lo, hi = eye(len(b)), eye(len(b))
            for (i, j), block in blocks.items():
                lo[i][j] = q * min(map(sum, block))
                hi[i][j] = q * max(map(sum, transpose(block)))
            v = game(a, q)
            assert game_from_score(lo) <= m*v <= game_from_score(hi)
            assert m*v <= F(1 + q*d*m, len(b))
            assert qfree(a, q)
            coeff = audit_spectrum(a, q, hermitize=False)
            if d == 1:
                block_product = eye(m)
                for i in range(len(b)):
                    block_product = mul(block_product, blocks[i, (i+1) % len(b)])
                pc = characteristic(block_product)[0]
                assert coeff == [pc[j//len(b)] if j % len(b) == 0 else 0
                                 for j in range(len(a)+1)]
            # Independently specified acyclic perturbation of max semidegrees one.
            extra = [row[:] for row in a]
            for i in range(0, len(a), m):
                extra[i][i+1] = extra[i+1][i+2] = 1
            assert qfree(extra, q)
            assert v <= game(extra, q) <= (game_from_score(hi)+q)/m
            samples += 1
    # Exact contraction of the projected coefficient pairs. Scale P by m.
    for q in range(2, 6):
        m, d = 3, 2
        b = interval(q, d)
        size = m * len(b)
        p = [[m*int(i == j) - int(i//m == j//m) for j in range(size)]
             for i in range(size)]
        target = [[d*m*m*m*(m-1)*x for x in row] for row in p]
        left, right = zeros(size), zeros(size)
        for i, j in arcs(b):
            for u, v in product(range(i*m, i*m+m), range(j*m, j*m+m)):
                assert sum(x*y for x, y in zip(p[u], p[v])) == 0
                for label, other, out in ((u, v, left), (v, u, right)):
                    norm2 = sum(x*x for x in p[other])
                    for a, x in enumerate(p[label]):
                        if x:
                            for c, y in enumerate(p[label]):
                                out[a][c] += norm2*x*y
        assert left == right == target
    # Complementary probabilities, equal variances and equal geometric means.
    ps = (F(2, 3), F(2, 3), F(1, 5))
    assert ps[0]*ps[1]*ps[2] == (1-ps[0])*(1-ps[1])*(1-ps[2])
    assert sum(1/p for p in ps) == 8 and sum(1/(1-p) for p in ps) == F(29, 4)
    for length in (6, 12):
        m = 3
        draws = deterministic_draws(821+length)
        cycle = interval(length-1, 1)
        blocks = {}
        for i, j in arcs(cycle):
            p = ps[i % 3]
            blocks[i, j] = [[int(next(draws) % p.denominator < p.numerator)
                             for _ in range(m)] for _ in range(m)]
        a = assemble(cycle, m, blocks)
        comp = assemble(cycle, m, {e: [[1-x for x in row] for row in block]
                                   for e, block in blocks.items()})
        for i, j in arcs(a):
            assert (i//m - j//m) % 2 == 1
        for i, j in arcs(cycle):
            p = ps[i % 3]
            for u, v in product(range(i*m, i*m+m), range(j*m, j*m+m)):
                assert a[u][v] - p == -(comp[u][v] - (1-p))
        assert qfree(a, length-1) and qfree(comp, length-1)
    print(f"Bernoulli support: {samples} quotient brackets, 4 covariance sums, 2 complements")


def cyclic_conv(a, b):
    n = len(a)
    return [sum(a[j] * b[(i-j) % n] for j in range(n)) for i in range(n)]


def fourier_budget(mask, m, order):
    """Sum of 2*order powers of nonconstant Fourier moduli, via Parseval."""
    a = [int(j in mask) for j in range(m)]
    counts = [1] + [0]*(m-1)
    for _ in range(order):
        counts = cyclic_conv(a, counts)
    return m*sum(x*x for x in counts) - len(mask)**(2*order)


def check_irregular():
    total = 0
    for q in range(2, 8):
        d, m, k, h = 2, 7, 3, 5
        base = interval(q, d)
        b = len(base)
        n = 2*b*m
        a = zeros(n)
        walk = zeros(n)
        stream = deterministic_draws(q*43+19)
        for i, j in arcs(base):
            for source_type, target_type in product(range(2), repeat=2):
                degree = (k, h)[source_type]
                raw = (1, 2, 4) if source_type == 0 else (0, 1, 2, 3, 4)
                offset = next(stream) % m
                mask = {(x+offset) % m for x in raw}
                # Every nonzero Fourier ratio is strictly below 2/3.
                assert fourier_budget(mask, m, 5) < F(2*degree, 3)**10
                for label, inc in product(range(m), mask):
                    u = (2*i+source_type)*m + label
                    v = (2*j+target_type)*m + (label+inc) % m
                    a[u][v] = 1
                    walk[u][v] = k*h//degree
        assert qfree(a, q) and strong(a)
        check_prime(a)
        assert Counter(map(sum, a)) == {2*d*k: b*m, 2*d*h: b*m}
        assert set(map(sum, transpose(a))) == {d*(k+h)}
        assert set(map(sum, walk)) == set(map(sum, transpose(walk))) == {2*d*k*h}
        mass = [F(int(i//m % 2 == 0), 1+q*d*k) for i in range(n)]
        check_cover(a, q, mass, mass)
        assert 1/sum(mass) == F(1+q*d*k, b*m) < 1
        # Orthogonal reduction onto type constants, including the adjoint.
        u = [[int(i//m == j) for j in range(2*b)] for i in range(n)]
        z = [[base[i//2][j//2]*(k, h)[i % 2] for j in range(2*b)] for i in range(2*b)]
        assert mul(a, u) == mul(u, z)
        assert mul(transpose(a), u) == mul(u, transpose(z))
        assert game(z, q) == F(1+q*d*k, b)
        assert F(2*(k*k+h*h), (k+h)**2)*F(4, 9) < F(9, 16)
        total += 1
    # Check the two-dimensional Gram polynomial via determinant and trace.
    for k in range(1, 6):
        h = k + 3
        for z, c in product(range(-2, 4), range(-3, 4)):
            b = shift([[k, k], [h, h]], (k+h)*z, -c)
            g = gram(b)
            assert trace(g) == (2*z*z-2*z*c)*(k+h)**2 + 2*c*c*(k*k+h*h)
            assert det(g) == (k+h)**4 * z*z*(z-c)**2
    print(f"Prime irregular graphs: {total} exhaustive pair closures and Fourier bounds")


def check_inverse():
    for q in range(2, 9):
        sizes = [1]*(q+1)
        sizes[0] = q+2
        layers = [i for i, m in enumerate(sizes) for _ in range(m)]
        a = [[int((j-i) % len(sizes) == 1) for j in layers] for i in layers]
        assert qfree(a, q)
        n = len(a)
        m = score(a, q)
        x = solve(m, [1]*n)
        y = solve(transpose(m), [1]*n)
        check_cover(a, q, x, y)
        assert min(x+y) > 0 and sum(y) > 1
        assert 1+q*max(map(sum, transpose(a))) > n
        assert game(a, q) == 1/sum(y)
        for t in (-2, 1, 3):
            assert det([[c-t for c in row] for row in m]) == det(m)*(1-t*sum(x))
        # Certify a rational lower floor by a positive definite Gram shift.
        den = 1
        g = gram(m)
        while True:
            gram_shift = shift(g, -1, den*den)
            if all(det([row[:j] for row in gram_shift[:j]]) > 0 for j in range(1, n+1)):
                break
            den *= 2
        proposed = y[:]
        delta = min(min(y), (sum(y)-1)/n) / (2*den*n*q)
        proposed[0] += delta
        residual2 = sum((v-1)**2 for v in mv(transpose(m), proposed))
        assert residual2 > 0 and min(proposed)**2 >= den**2*residual2
        assert (sum(proposed)-1)**2 >= n*den**2*residual2
    print("Inverse certificates: 7 nonuniform games and rational singular floors")


def check_circulants():
    cases = admissible = bands = 0
    for q in range(2, 8):
        n = 17
        for steps in combinations(range(1, n), 2):
            a = [[int((j-i) % n in steps) for j in range(n)] for i in range(n)]
            forbidden = any((u*steps[0] + (h-u)*steps[1]) % n == 0
                            for h in range(1, q+1) for u in range(h+1))
            assert qfree(a, q) == (not forbidden)
            cases += 1
            if not forbidden:
                admissible += 1
                assert gram(a) == gram(transpose(a))
                x = [F(1, 1+2*q)]*n
                check_cover(a, q, x, x)
        d = 5
        n = q*d + 1
        hist = Counter()
        for bits in product((0, 1), repeat=d):
            row = [0, *bits] + [0]*(n-1-d)
            a = [row[-i:] + row[:-i] for i in range(n)]
            assert qfree(a, q)
            x = [F(1, 1+q*sum(bits))]*n
            check_cover(a, q, x, x)
            hist[sum(bits)] += 1
            bands += 1
        assert all(hist[k] == comb(d, k) for k in range(d+1))
    # Average over the finite phase grid by character orthogonality.
    for d in range(2, 5):
        n = 7
        for order in range(1, 5):
            counts = Counter(tuple(word.count(i) for i in range(d))
                             for word in product(range(d), repeat=order))
            # Average trace of (AA*)^order over all step vectors, allowing repeats.
            # Every nonconstant frequency has the same average.
            total = 0
            for steps in product(range(n), repeat=d):
                dist = [steps.count(i) for i in range(n)]
                sums = [1] + [0]*(n-1)
                for _ in range(order):
                    sums = cyclic_conv(sums, dist)
                total += n*sum(x*x for x in sums) - d**(2*order)
            assert total == n**d * (n-1) * sum(v*v for v in counts.values())
    print(f"Circulants: {admissible}/{cases} admissible, {bands} band masks, 12 phase averages")


def check_unitary_and_loss():
    trials = 0
    for q in range(2, 8):
        cycle = interval(q, 1)
        n = len(cycle)
        # 3 times a rational orthogonal reflection or permutation per block.
        signed = {}
        positive = {}
        z = eye(3)
        for i, j in arcs(cycle):
            b = [[2-3*int(x == y) for y in range(3)] for x in range(3)]
            if i % 2:
                b = [[3*int((x+i) % 3 == y) for y in range(3)] for x in range(3)]
            signed[i, j] = b
            z = mul(z, b)
            positive[i, j] = [[F(1, 2)*int((x+i) % 3 != y) for y in range(3)]
                              for x in range(3)]
        signed_lift = assemble(cycle, 3, signed)
        assert gram(signed_lift) == shift(zeros(3*n), 9)
        for t in (-3, -1, 0, 2, 3):
            assert det(shift(signed_lift, t)) == det(shift(z, t**n))
        assert game(assemble(cycle, 3, positive), q) == F(1, 3)
        # One deleted arc. Use 1/||M^{-1}||_F as a certified floor.
        a = interval(q, 2)
        m = score(a, q)
        size = len(a)
        inv = transpose([solve(m, row) for row in eye(size)])
        norm_sq = sum(x*x for row in inv for x in row)
        for step in (1, 2):
            b = [row[:] for row in a]
            b[0][step] = 0
            delta = 1-game(b, q)
            assert delta > 0
            # q <= n*delta*(n + q*sqrt(n(n-1))*||M^{-1}||_F).
            excess = max(F(0), F(q, size)/delta - size)
            assert excess**2 <= q*q*size*(size-1)*norm_sq
            trials += 1
    print(f"Unitary and stochastic blocks: 6 cyclic products, {trials} strict deletion losses")



def check_trees():
    """Enumerate labeled oriented tree components and certify the game series terms."""
    count = 0
    for n in range(1, 5):
        seen = set()
        for edges in combinations(combinations(range(n), 2), n-1):
            underlying = zeros(n)
            for i, j in edges:
                underlying[i][j] = underlying[j][i] = 1
            if not strong(underlying):
                continue
            for choices in product((0, 1), repeat=n-1):
                tree = zeros(n)
                for (i, j), bit in zip(edges, choices):
                    if bit:
                        i, j = j, i
                    tree[i][j] = 1
                key = tuple(bit_rows(tree))
                assert key not in seen and qfree(tree, n+1)
                seen.add(key)
                assert characteristic(tree)[0] == [1] + [0]*n
                count += 1
                for q in (2, 5, 9):
                    cost = 1/game(tree, q)
                    assert 0 < cost <= n
        assert len(seen) == (1 if n == 1 else 2**(n-1)*n**(n-2))
    print(f"Tree series: {count} labeled orientations with exact games")



def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    start = monotonic_ns()
    check_lifts()
    check_circulants()
    check_unitary_and_loss()
    check_free()
    check_bernoulli()
    check_gaps()
    check_trees()
    check_irregular()
    check_inverse()
    check_walls()
    elapsed_ms = (monotonic_ns()-start)//1_000_000
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    print(f"PASS | {elapsed_ms} ms | peak RSS {rss} KiB (Linux)")


if __name__ == "__main__":
    main()
