#!/usr/bin/env python3
"""Exact finite checks for DATG 11. No external libraries, randomness or floats.

Matrices use tail rows. Masses can be arbitrary positive integer multiplicities
or rational probabilities. These checks do not certify the continuum proofs.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
from collections import Counter


COUNTS = Counter()


def check(ok, label, *context):
    if not ok:
        raise AssertionError((label, *context))
    COUNTS[label] += 1


def uniform(n):
    return [Q(1, n)] * n


def normalize(values):
    total = sum(values)
    return [Q(x, total) for x in values]


def matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def degrees(c, p):
    return [sum(w * x for w, x in zip(row, p)) for row in c]


def transpose(c):
    return list(map(list, zip(*c)))


def support(c):
    return [[int(x > 0) for x in row] for row in c]


def oriented(c):
    return all(c[i][i] == 0 and all(x >= 0 and x + c[j][i] <= 1
               for j, x in enumerate(row)) for i, row in enumerate(c))


def circulant(q, d):
    n = q * d + 1
    return matrix(n, lambda i, j: int(1 <= (j - i) % n <= d))


def multiply(a, b):
    """Integer matrix product, also valid over fractions."""
    n = len(a)
    result = [[0] * n for _ in range(n)]
    for i, row in enumerate(a):
        out = result[i]
        for k, x in enumerate(row):
            if x:
                for j, y in enumerate(b[k]):
                    out[j] += x * y
    return result


def integral_matrix(c, p, both=False):
    n = len(c)
    if len(p) != n or sum(p) != 1 or min(p) <= 0:
        raise ValueError("expected positive probability masses")
    b = matrix(n, lambda i, j: c[i][j] * p[j] * (p[i] if both else 1))
    den = lcm(*(x.denominator for row in b for x in row))
    return [[x.numerator * (den // x.denominator) for x in row]
            for row in b], den


def traces(c, p, last):
    """tr((C diag p)^k) for 1..last. Entry zero is matrix order."""
    b, den = integral_matrix(c, p)
    power = b
    n = len(c)
    ans = [Q(n)]
    for k in range(1, last + 1):
        ans.append(Q(sum(power[i][i] for i in range(n)), den**k))
        if k < last:
            power = multiply(power, b)
    return ans


def explicit_density(c, p, length):
    total = Q(0)
    for path in product(range(len(c)), repeat=length):
        term = Q(1)
        for i, j in zip(path, path[1:] + path[:1]):
            term *= p[i] * c[i][j]
        total += term
    return total


def cut_extrema(c, p):
    """Exact max and min signed step cuts with witnesses, unnormalized sets.

    Enumerate source subsets in Gray order. For a fixed source the optimal
    target takes precisely the columns of the desired sign. A multilinear
    function on the product of the cell-fraction cubes optimizes at a vertex.
    """
    a, den = integral_matrix(c, p, both=True)
    n = len(c)
    col = [0] * n
    high = low = 0
    hi = lo = (0, 0)
    mask = 0
    for t in range(1, 1 << n):
        bit = t & -t
        mask ^= bit
        row = a[bit.bit_length() - 1]
        sign = 1 if mask & bit else -1
        pos = neg = 0
        for j, x in enumerate(row):
            col[j] += sign * x
            if col[j] > 0:
                pos += col[j]
            else:
                neg += col[j]
        if pos > high:
            high = pos
            hi = (mask, sum(1 << j for j, x in enumerate(col) if x > 0))
        if neg < low:
            low = neg
            lo = (mask, sum(1 << j for j, x in enumerate(col) if x < 0))
    for (s, t), value in ((hi, high), (lo, low)):
        witness = sum(a[i][j] for i in range(n) if s >> i & 1
                      for j in range(n) if t >> j & 1)
        check(witness == value, "cut witnesses", n, s, t)
    return Q(high, den), Q(low, den)


def cut(c, p):
    hi, lo = cut_extrema(c, p)
    return max(hi, -lo)


def brute_cut(c, p):
    a, den = integral_matrix(c, p, both=True)
    n = len(c)
    sets = [[i for i in range(n) if s >> i & 1] for s in range(1 << n)]
    return Q(max(abs(sum(a[i][j] for i in s for j in t))
                 for s in sets for t in sets), den)


def inner(u, v):
    return sum(x * y for x, y in zip(u, v))


def check_weighted():
    for q in range(2, 15):
        n = q + 1
        a = circulant(q, 1)
        w = [Q(i + 1, i + 2) for i in range(n)]
        c = matrix(n, lambda i, j: w[i] * a[i][j])
        p = normalize([1 / w[i - 1] for i in range(n)])
        dual = normalize([1 / x for x in w])
        optimum = 1 / sum(1 / x for x in w)
        check(oriented(c) and support(c) == a, "binary support", q)
        check(degrees(c, p) == [optimum] * n and
              degrees(transpose(c), dual) == [optimum] * n,
              "nonuniform primal and dual", q)
        score = matrix(n, lambda i, j: q * a[i][j] + int(i == j))
        check(degrees(score, uniform(n)) == degrees(transpose(score), uniform(n))
              == [1] * n, "game diagonal credit", q)
        tests = [uniform(n), p, dual, normalize(list(range(1, n + 1)))]
        for prob in tests:
            d = degrees(c, prob)
            f = degrees(a, prob)
            check(all(x <= y for x, y in zip(d, f)) and
                  min(d) <= optimum <= max(d) and inner(dual, d) == optimum,
                  "reweighting inequality", q)
            check(degrees(score, prob) == [q * y + x for x, y in zip(prob, f)]
                  and min(degrees(score, prob)) <= 1,
                  "substitution scores", q)
            tc = traces(c, prob, n)
            ta = traces(a, prob, n)
            check(all(x == y == 0 for x, y in zip(tc[1:n], ta[1:n]))
                  and 0 < tc[n] < ta[n], "support traces", q)
            if n <= 6:
                for k in range(2, min(n, 4) + 1):
                    check(explicit_density(c, prob, k) == tc[k],
                          "tuple versus trace", q, k)
                z = matrix(n, lambda i, j: c[i][j] - optimum)
                check(cut(z, prob) == brute_cut(z, prob), "weighted cut cross-check", q)
        # Every signed perturbation below has zero mass.
        for i in range(n):
            h = [int(j == i) - int(j == (i + 1) % n) for j in range(n)]
            dh = degrees(c, h)
            eps = min(p) / 2
            plus = [x + eps * y for x, y in zip(p, h)]
            check(inner(dual, dh) == 0 and min(dh) <= 0 <= max(dh) and
                  min(degrees(c, plus)) == optimum + eps * min(dh),
                  "directional derivative", q, i)
        # A missing arc closes the reversed path. The linear term is exact
        # at the shortest new return, as no two uses fit at that length.
        for j in range(2, n):
            k = n - j + 1
            amended = [row[:] for row in a]
            amended[0][j] = Q(2, 7)
            actual = traces(amended, p, k)
            path_mass = p[0]
            for x in range(j, n):
                path_mass *= p[x]
            check(not any(actual[1:k]) and actual[k] == k * Q(2, 7) * path_mass,
                  "mixed cycle variation", q, j)
        # Two additions can interact when both individual derivatives vanish.
        empty = matrix(n, lambda i, j: int(i == 0 and j == 1))
        reverse = transpose(empty)
        together = matrix(n, lambda i, j: empty[i][j] + reverse[i][j])
        check(not any(traces(empty, p, q)[1:]) and
              not any(traces(reverse, p, q)[1:]) and
              traces(together, p, 2)[2] == 2 * p[0] * p[1],
              "higher order addition", q)


def check_cut_trap():
    # H H^T = n I. Orient across two parts by the signs of H.
    # The two off-diagonal blocks of the difference are H/2 and -H^T/2.
    for n in (1, 2, 4, 8, 16):
        h = matrix(n, lambda i, j: (-1)**((i & j).bit_count()))
        check(multiply(h, transpose(h)) ==
              matrix(n, lambda i, j: n * int(i == j)), "Hadamard identity", n)
        u = matrix(2 * n, lambda i, j: Q(int((i < n) != (j < n)), 2))
        b = matrix(2 * n, lambda i, j: 0 if (i < n) == (j < n)
                   else int(h[i % n][j % n] == (1 if i < n else -1)))
        p = uniform(2 * n)
        tb, tu = traces(b, p, 4), traces(u, p, 4)
        check(oriented(b) and tb[2] == tb[3] == tu[3] == 0
              and tu[2] == Q(1, 8) and tu[4] == Q(1, 128),
              "reciprocity discontinuity", n)
        hi, lo = cut_extrema(h, uniform(n))
        exact = (hi - lo) / 8
        check(0 < exact and exact**2 <= Q(1, 16 * n),
              "Hadamard discrepancy", n)
        if n <= 8:
            err = matrix(2 * n, lambda i, j: b[i][j] - u[i][j])
            check(cut(err, p) == exact, "two-block cut", n)

    # Finite analogue of the phase lift. Opposite endpoint conventions
    # partition the residues without duplicating the zero phase.
    for size in range(2, 13):
        for r in range(1, size):
            s = size - r
            lifted = matrix(2 * size, lambda i, j:
                            int(i < size <= j and (j-i) % size < r)
                            + int(j < size <= i and 1 <= (j-i) % size <= s))
            p = uniform(2 * size)
            check(oriented(lifted) and
                  degrees(lifted, p) == [Q(r, 2*size)] * size + [Q(s, 2*size)] * size
                  and degrees(transpose(lifted), p) ==
                  [Q(s, 2*size)] * size + [Q(r, 2*size)] * size
                  and not any(traces(lifted, p, 3)[1:]),
                  "finite phase lift", size, r)


def triangular_cdf(x):
    """Distribution function of V-U for two independent unit uniforms."""
    if x <= -1:
        return Q(0)
    if x <= 0:
        return (1 + x)**2 / 2
    if x < 1:
        return 1 - (1 - x)**2 / 2
    return Q(1)


def circle_cell_means(q, n):
    width = Q(n, q)
    means = []
    for j in range(n):
        # Include the wrap at both ends. The boundary lines have zero area.
        means.append(sum(triangular_cdf(width + t * n - j) -
                         triangular_cdf(Q(t * n - j)) for t in (-1, 0, 1)))
    return means


def g_score(q, d, j):
    m = q * d + 1
    b = j % q
    numerator = (q - 1) * j * (m - j) + ((b - 1) * (q - b) if b else 0)
    return Q(numerator, q)


def check_intervals():
    for q in range(2, 16):
        a = Q(1, q)
        for d in range(1, 7):
            n = q * d + 1
            w = circle_cell_means(q, n)
            err = [x - int(1 <= j <= d) for j, x in enumerate(w)]
            check(sum(w) == n * a and sum(err) == a
                  and sum(map(abs, err)) == 1 - a + a*a
                  and sum(max(0, x) for x in err) == (1 + a*a) / 2,
                  "circle areas", q, d)
            if d <= 2:
                c = circulant(q, d)
                tc = traces(c, uniform(n), q + 1)
                check(not any(tc[1:q+1]) and
                      tc[q+1] == Q(comb(d-1+q, q), n**q),
                      "first circulant return", q, d)
            if n <= 16:
                z = matrix(n, lambda i, j: err[(j-i) % n])
                check(a / n <= cut(z, uniform(n)) <= (1 + a*a) / (2*n),
                      "projected circle cut", q, d)
            k = n // 2
            last = -1
            for size in range(k + 1):
                row = [q * sum((i+j) % n < size for j in range(1, d+1))
                       + int(i < size) - size for i in range(n)]
                value = g_score(q, d, size)
                check(sum(max(0, x) for x in row) == value > last,
                      "interval progression", q, d, size)
                last = value
            check(last / (q*n*n) != a*(1-a)/4, "distinct centered norms", q, d)
            if n <= 17:
                b = matrix(n, lambda i, j: q * int(1 <= (j-i) % n <= d)
                           + int(i == j) - 1)
                hi, lo = cut_extrema(b, uniform(n))
                check(hi == -lo == last / n**2, "Boolean digit optimum", q, d)
    # These grids contain both endpoints of the two optimizing semicircles.
    for q in range(2, 9):
        n = 2 * q
        w = circle_cell_means(q, n)
        a = Q(1, q)
        z = matrix(n, lambda i, j: w[(j - i) % n] - a)
        check(cut(z, uniform(n)) == a * (1-a) / 4,
              "aligned circle discrepancy", q)


def check_fractional_cuts():
    # Optimize (24) on a half-grid. For fixed s each t coordinate needs
    # only 0, s_i or 1, so this covers every real t against these s.
    for q in range(2, 10):
        for d in range(1, 6):
            n = q * d + 1
            if n > 10:
                continue
            best = 0
            for s in product(range(3), repeat=n):
                total = sum(s)
                value = 0
                for j in range(n):
                    coefficient = q * sum(s[j-u] for u in range(1, d+1)) + s[j] - total
                    value += max(0, 2 * coefficient,
                                 s[j] * coefficient + s[j] * (2 - s[j]))
                best = max(value, best)
            check(best == 4 * g_score(q, d, n//2), "fractional digit cuts", q, d)


def tree(q, d, depth, fill):
    m = q * d + 1
    n = m**depth

    def entry(i, j):
        if i == j:
            return fill
        while i // m != j // m:
            i //= m
            j //= m
        return int(1 <= (j-i) % m <= d)
    return matrix(n, entry)


def spectral_moments(q, d, depth, fill, last):
    """Character power sums without complex approximations.

    At digit r the sum over ALL m roots of a polynomial equals m times
    the constant coefficient after reduction modulo z^m-1. Remove z=1.
    """
    a = Q(1, q)
    m = q * d + 1

    def tail(level):
        return a + (fill - a) / m**level

    out = [tail(depth)**k for k in range(last + 1)]
    for r in range(1, depth + 1):
        c = tail(depth - r)
        poly = [Q(1)] + [Q(0)] * (m - 1)
        for k in range(last + 1):
            out[k] += Q(m**(r-1), m**(r*k)) * (m * poly[0] - (d+c)**k)
            poly = [c * poly[i] + sum(poly[i-j] for j in range(1, d+1))
                    for i in range(m)]
    return out


def check_trees():
    for q in range(2, 11):
        a = Q(1, q)
        for d in (1, 2, 3):
            m = q * d + 1
            for depth in (1, 2, 3):
                n = m**depth
                if n > 82:
                    continue
                p = uniform(n)
                c = tree(q, d, depth, Q(0))
                check(oriented(c) and
                      degrees(c, p) == degrees(transpose(c), p)
                      == [a * (1 - Q(1, n))] * n, "tower degree", q, d, depth)
                tc = traces(c, p, q + 2)
                check(not any(tc[1:q+1]) and tc[q+1] > 0,
                      "tower girth", q, d, depth)
                for fill in (Q(0), a):
                    actual = tc if not fill else traces(tree(q, d, depth, fill), p, q+2)
                    expected = spectral_moments(q, d, depth, fill, q + 2)
                    check(actual == expected, "character power sums", q, d, depth)
                if n <= 16:
                    z = matrix(n, lambda i, j: c[i][j] + a * int(i == j) - a)
                    check(cut(z, p) == g_score(q, d, m//2) / (q*m*m),
                          "conditional tower cut", q, d, depth)
                    prev = tree(q, d, depth - 1, Q(0))
                    tail = matrix(n, lambda i, j: c[i][j] - prev[i//m][j//m])
                    check(cut(tail, p) == Q(d, n), "tower tail cut", q, d, depth)
                    if depth > 1:
                        centered_tail = matrix(n, lambda i, j:
                            z[i][j] - prev[i//m][j//m] - a*int(i//m == j//m) + a)
                        check(cut(centered_tail, p) ==
                              g_score(q, d, m//2) / (q*m*m*m**(depth-1)),
                              "centered self-similarity", q, d, depth)


def check_finite_groups():
    # Exhaust small cyclic groups. Nonempty sums include repeated elements.
    for n in range(2, 13):
        for mask in range(1, 1 << (n - 1)):
            steps = {i + 1 for i in range(n - 1) if mask >> i & 1}
            reachable = {0}
            for length in range(1, n+1):
                exact = {(x + y) % n for x in reachable for y in steps}
                if 0 in exact:
                    break
                previous = len(reachable)
                reachable.update(exact)
                check(len(reachable) >= previous + len(steps)
                      and 1 + length * len(steps) <= n, "finite sumset growth",
                      n, mask, length)


def check_products_and_operators():
    # A restrictive factor suffices. The second one has positive mutual trace.
    h = [[0, Q(2, 5)], [Q(3, 5), 0]]
    u = [Q(2, 7), Q(5, 7)]
    for q in range(2, 13):
        m = q + 1
        c = circulant(q, 1)
        p = normalize(list(range(1, m + 1)))
        tensor = matrix(2*m, lambda i, j: c[i//2][j//2] * h[i%2][j%2])
        law = [x*y for x in p for y in u]
        actual = traces(tensor, law, 2*m)
        tc, th = traces(c, p, 2*m), traces(h, u, 2*m)
        check(oriented(tensor) and actual[-1] > 0 and
              actual == [x*y for x, y in zip(tc, th)] and
              min(degrees(tensor, law)) == min(degrees(c, p))*min(degrees(h, u)),
              "tensor traces and floors", q)
        # For the raw degree game, tensor products of optimal strategies on
        # the two factors give matching primal and dual values.
        primal = [x*y for x in uniform(m) for y in (Q(2, 5), Q(3, 5))]
        dual = [x*y for x in uniform(m) for y in (Q(3, 5), Q(2, 5))]
        check(degrees(tensor, primal) == degrees(transpose(tensor), dual)
              == [Q(6, 25*m)] * (2*m), "tensor game", q)

        # A triangular kernel on ordered cells is nilpotent. Insert it
        # into a cyclic substitution and compare with the tensor operation.
        size = 5
        v = matrix(size, lambda i, j: int(i < j))
        power = v
        for _ in range(size - 1):
            power = multiply(power, v)
        sub = matrix(m*size, lambda i, j:
                     v[i % size][j % size] if i//size == j//size
                     else c[i//size][j//size])
        pi = uniform(m*size)
        check(not any(map(any, power)) and min(degrees(v, uniform(size))) == 0
              and not any(traces(sub, pi, q)[1:]) and min(degrees(sub, pi)) == Q(1, m),
              "Volterra substitution", q)

        # Finite residue of the rank-gap recurrence, with circle floor a.
        # Every suffix is tested directly after filling its diagonal by a.
        a = Q(1, q)
        eps = a - min(degrees(c, p))
        removed = Q(0)
        for i, mass in enumerate(p):
            retained = normalize(p[i:])
            filled = matrix(m-i, lambda x, y: c[i+x][i+y] + a*int(x == y))
            floor = min(degrees(filled, retained))
            check((a-eps-removed + a*mass)/(1-removed) <= floor <= a
                  and a*(removed+mass) <= removed+eps, "suffix mass recurrence", q, i)
            removed += mass

    # Acyclically ordered parts give G as a sum of rank-one block masks.
    # Its matrix and all cycle traces are computed independently.
    for blocks in ((1, 2, 3), (2, 1, 4, 2), (3, 3, 2, 1, 2)):
        labels = [i for i, size in enumerate(blocks) for _ in range(size)]
        n = len(labels)
        c = matrix(n, lambda i, j: int(labels[i] < labels[j]))
        incidence = [[int(x == b) for b in range(len(blocks))] for x in labels]
        gap = matrix(n, lambda i, j: 1 - c[i][j] - c[j][i])
        check(gap == matrix(n, lambda i, j: inner(incidence[i], incidence[j]))
              and not any(traces(c, uniform(n), n)[1:]), "PSD gap Gram witness", blocks)


def main():
    check_weighted()
    check_cut_trap()
    check_intervals()
    check_fractional_cuts()
    check_trees()
    check_finite_groups()
    check_products_and_operators()
    for name, count in sorted(COUNTS.items()):
        print(f"{name:<32} {count:>6}")
    print(f"PASS | {sum(COUNTS.values())} exact finite checks in {len(COUNTS)} families")


if __name__ == "__main__":
    main()
