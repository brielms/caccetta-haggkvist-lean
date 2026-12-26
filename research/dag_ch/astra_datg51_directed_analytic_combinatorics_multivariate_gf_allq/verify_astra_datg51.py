#!/usr/bin/env python3
"""Exact finite checks for DATG 51, q = 2 through 6.

Run with python -B -W error and assertions enabled. All determinants, series
coefficients, Sturm sequences and game strategies use integers or Fraction.
The universal assertions and asymptotic remainder bounds are proved in report.md.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, prod


# Integer and rational identities


def det(matrix):
    """Bareiss determinant for integer matrices, with row pivoting."""
    a = [list(row) for row in matrix]
    sign = prev = 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            j = next((i for i in range(k + 1, len(a)) if a[i][k]), None)
            if j is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[k][k]
        for row in a[k + 1:]:
            for j in range(k + 1, len(a)):
                row[j], rem = divmod(row[j] * pivot - row[k] * a[k][j], prev)
                assert not rem
        prev = pivot
    return sign * a[-1][-1] if a else 1


def minor(a, i, j):
    return det([row[:j] + row[j+1:] for k, row in enumerate(a) if k != i])


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def pencil(a, z, base=1):
    return [[base * (i == j) - z * x for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def solve_inverse(a):
    n = len(a)
    rows = [[Fraction(x) for x in row + unit] for row, unit in zip(a, eye(n))]
    for i in range(n):
        r = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[r] = rows[r], rows[i]
        pivot = rows[i][i]
        rows[i] = [v / pivot for v in rows[i]]
        for j in range(n):
            if i != j and rows[j][i]:
                scale = rows[j][i]
                rows[j] = [x - scale*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def convolution(a, b, limit):
    c = [0] * (limit + 1)
    for i, x in enumerate(a[:limit+1]):
        if x:
            for j, y in enumerate(b[:limit+1-i]):
                c[i+j] += x*y
    return c


def evaluate(a, x):
    value = 0
    for c in reversed(a):
        value = x * value + c
    return value


def poly_power(a, k, limit):
    b = [1] + [0]*limit
    while k:
        if k % 2:
            b = convolution(a, b, limit)
        a = convolution(a, a, limit)
        k //= 2
    return b


def determinant_series(traces):
    coeff = [1]
    for j in range(1, len(traces)):
        x, r = divmod(-sum(traces[k]*coeff[j-k] for k in range(1, j+1)), j)
        assert not r
        coeff.append(x)
    return coeff


def resultant(a, b):
    """Sylvester determinant for polynomials supplied low degree first."""
    m, n = len(a)-1, len(b)-1
    return det([[0]*i + a[::-1] + [0]*(n-i-1) for i in range(n)] +
               [[0]*i + b[::-1] + [0]*(m-i-1) for i in range(m)])


# Walks, marked determinants and finite enumerators


def check_interval(q, d):
    n = q*d + 1
    limit = 2*n + 2
    a = [[int(1 <= (j-i) % n <= d) for j in range(n)] for i in range(n)]
    assert all(sum(row) == d for row in a + list(zip(*a)))
    assert 1 + q*d == n
    for u in (1, 2):
        weighted = [[v*u**((j-i) % n) for j, v in enumerate(row)]
                    for i, row in enumerate(a)]
        paths = [1]+[0]*(n-1)
        taboo = paths.copy()
        returns, first = [1], [0]
        for k in range(1, limit+1):
            paths, taboo = ([sum(v*w for v, w in zip(vec, col))
                              for col in zip(*weighted)] for vec in (paths, taboo))
            first.append(taboo[0])
            taboo[0] = 0
            returns.append(paths[0])
            direct = [0]*n
            for s in range(k, k*d+1):
                ways = sum((-1)**i * comb(k, i)*comb(s-d*i-1, k-1)
                           for i in range((s-k)//d+1))
                direct[s % n] += ways*u**s
            assert paths == direct
            assert sum(paths) == sum(u**i for i in range(1, d+1))**k
        assert not any(first[:q+1]) and first[q+1] > 0
        assert convolution(returns, first, limit) == [0]+returns[1:]
        h = determinant_series([n*t for t in returns])
        assert not any(h[n+1:])
        deletion = [c*(n-i)//n for i, c in enumerate(h)]
        assert convolution(h, returns, limit) == deletion
        assert convolution(deletion, [1]+[-v for v in first[1:]], limit) == h
        # Interpolation checks all z coefficients at the indicated step weights.
        for z in range(n+1):
            mat = pencil(weighted, z)
            assert det(mat) == evaluate(h, z)
            assert minor(mat, 0, 0) == evaluate(deletion, z)
            assert det(mat) == resultant([-1]+[0]*(n-1)+[1],
                                         [1]+[-z*u**i for i in range(1, d+1)])
        if u == 1:
            f = h[:n+1]
            for _ in range(max(0, gcd(n, d+1)-1)):
                assert evaluate(f, -1) == 0
                b = [f[0]]
                for c in f[1:-1]:
                    b.append(c-b[-1])
                assert b[-1] == f[-1]
                f = b
            assert evaluate(f, -1) and resultant(f, [i*x for i, x in enumerate(f) if i])
            assert evaluate(h, Fraction(1, d)) == 0
            assert evaluate(deletion, Fraction(1, d)) > 0
            if d > 1:
                for cycle in (list(range(1, n)), [1]+list(range(3, n))):
                    assert all(a[i][j] for i, j in zip(cycle, cycle[1:]+cycle[:1]))
                reduced = deletion[:]
                while not reduced[-1]:
                    reduced.pop()
                assert count_negative_roots([c*(-1)**i for i, c in enumerate(reduced)]) >= 1
            else:
                assert first[n] == 1 and sum(first) == 1
    if d >= 2:
        gram = mul(list(zip(*a)), a)
        lap = pencil(gram, 1, d*d)
        tree = minor(lap, 0, 0)
        assert tree > 0
        assert det([[1+x for x in row] for row in lap]) == n*n*tree
        # Product over nonconstant modes via resultant, reducing exponents mod n.
        assert resultant([1]*n, lap[0]) == n*tree
        assert resultant([1]*n, pencil(a, 1, d)[0]) == n*minor(pencil(a, 1, d), 0, 0)
        if d == 2:
            assert tree == n
            pinned = solve_inverse([row[:-1] for row in lap[:-1]])
            pinned = [row+[0] for row in pinned]+[[0]*n]
            dy = [[int(j == i)-int(j == (i+1) % n) for j in range(n)]
                  for i in range(n)]
            cov = mul(mul(dy, pinned), list(zip(*dy)))
            assert all(n*cov[i][j] == n*(i == j)-1 for i in range(n) for j in range(n))
            quartic = Fraction(1, 16*factorial(4))-Fraction(1, 2*8**2)
            e1 = sum(quartic*3*(4*n*row[i])**2 for i, row in enumerate(cov))/n
            assert e1 == -Fraction((n-1)**2, 4)
            for copies in (1, 2, 3):
                # Independently list cycles by their allowed omission sets (15b).
                count = 0
                for r in range(copies, n*copies//(q+1)+1):
                    for b in range(r+1):
                        states = [set(c) for c in combinations(range(b), r-copies)]
                        if states:
                            mat = [[int(not i & j) for j in states] for i in states]
                            count += comb(r, b)*trace_power(mat, n)
                assert count == sum(comb(copies, j)**n for j in range(copies+1))


def check_joint_series(q):
    """Keep the advance variable and length independent on the two-step interval."""
    n = 2*q+1
    top = 2*n+2
    # The coefficients of H are signed cycle counts. Every one-turn cycle
    # is a circular arrangement of unit and double steps, and only one
    # Hamiltonian cycle makes two turns.
    h = {(0, 0): 1, (n, 2*n): -1}
    for k in range(q+1, n+1):
        h[k, n] = -(n*comb(k, n-k)//k)
    deleted = {key: c*(n-key[0])//n for key, c in h.items()}
    paths, taboo = {0: 1}, {0: 1}
    w, first = {(0, 0): 1}, {}
    def advance(weights):
        out = {}
        for s, value in weights.items():
            for j in (1, 2):
                out[s+j] = out.get(s+j, 0)+value
        return out

    for k in range(1, top+1):
        paths, taboo = advance(paths), advance(taboo)
        assert paths == {k+j: comb(k, j) for j in range(k+1)}
        for s in range(n, 2*k+1, n):
            if s in paths:
                w[k, s] = paths[s]
            if s in taboo:
                first[k, s] = taboo.pop(s)
    # Polynomial multiplication through z^top, including every advance.
    def times(left, right):
        result = {}
        for (a, b), c in left.items():
            for (j, s), x in right.items():
                if a+j <= top:
                    key = (a+j, b+s)
                    result[key] = result.get(key, 0)+c*x
        return {key: x for key, x in result.items() if x}
    assert times(h, w) == {key: x for key, x in deleted.items() if x}
    assert times(deleted, first) == {key: deleted[key]-x for key, x in h.items()
                                     if deleted[key] != x}
    # Termwise logarithmic derivative H_z/H, using the rooted walk counts.
    assert times(h, {key: n*x for key, x in w.items() if key[0]}) == {
        key: -key[0]*x for key, x in h.items() if key[0]}
    for t in (1, 2, 3):
        pole = Fraction(1, t+t*t)
        H = sum(c*pole**k*t**s for (k, s), c in h.items())
        dh = sum(-k*c*pole**k*t**s for (k, s), c in h.items())
        assert H == 0 and dh > 0
        assert dh == n*sum(c*pole**k*t**s for (k, s), c in deleted.items())
        # On the full matrix the log-eigenvector derivative vanishes.
        mu = Fraction(t+2*t*t, t+t*t)
        variance = sum((step-mu)**2*t**step for step in (1, 2))/(t+t*t)
        assert variance == Fraction(t, (1+t)**2)


def check_selector(q):
    """Coefficient comparison (12) on two selectors on the directed g-cycle."""
    n = q+1
    x = [1+i % 3 for i in range(n)]
    a = [[x[i]*((i == j)+q*(j == (i+1) % n)) for j in range(n)]
         for i in range(n)]
    for z in range(n+1):
        assert det(pencil(a, z)) == prod(1-v*z for v in x)-(q*z)**n*prod(x)
    # Identity selector. Expand H^(-1) by the last term of the determinant.
    # At each site j, e_j of the a_j choices advance, the rest hold.
    for alpha in ([1]*n, [2]*n, [i % 3 for i in range(n)], [1+i % 2 for i in range(n)]):
        directed = 0
        for moves in product(*(range(j+1) for j in alpha)):
            if all(moves[j-1]+alpha[j]-moves[j] == alpha[j] for j in range(n)):
                directed += prod(comb(j, c)*q**c for j, c in zip(alpha, moves))
        reciprocal = sum(q**(n*r)*prod(comb(j, r) for j in alpha)
                         for r in range(min(alpha)+1))
        assert directed == reciprocal
        # Uniform selector gives the all-ones matrix. The normalized
        # coefficient is one, attained at each type.
        multinomial = factorial(sum(alpha))//prod(factorial(j) for j in alpha)
        left = sum(alpha)
        choices = 1
        for j in alpha:
            choices *= comb(left, j)
            left -= j
        assert choices == multinomial
        m = sum(alpha)
        assert multinomial * prod(j**j for j in alpha)*(m+1)**n >= m**m


def check_marked_boundary(q):
    # A cycle with one additional chord, and an asymmetric tilt of a tight interval.
    n = q + 2
    a = eye(n)
    a = [row[-1:] + row[:-1] for row in a]
    a[0][2] = 1
    x = [i+2 for i in range(n)]
    weights = [[x[i]*v for v in row] for i, row in enumerate(a)]
    long, short = prod(x), prod(x)//x[1]
    for z in range(n+1):
        assert det(pencil(weights, z)) == 1 - long*z**n - short*z**(n-1)
    # Multivariate logarithm by closed-walk enumeration.
    # With one chord each closed walk is a word in two possible excursions.
    top = 3*n
    counts = {}
    for i in range(n):
        def visit(j, path, length):
            if length and j == i:
                key = tuple(path)
                counts[key] = counts.get(key, 0) + Fraction(1, length)
            if length < top:
                path[j] += 1
                for k, v in enumerate(a[j]):
                    if v:
                        visit(k, path, length+1)
                path[j] -= 1
        visit(i, [0]*n, 0)
    for aa, coefficient in counts.items():
        total, full = aa[0], aa[1]
        assert list(aa) == [total, full] + [total]*(n-2)
        assert coefficient * total == comb(total, full)
    assert len(counts) == sum(1 for j in range(1, top//(n-1)+1)
                              for h in range(j+1) if j*(n-1)+h <= top)
    n = 2*q+1
    # diag(Ar)-diag(r)A is the scaled pencil at the pole y=r/(Ar).
    a = [[int((j-i) % n in (1, 2)) for j in range(n)] for i in range(n)]
    for r in ([1]*n, [1 + i % 4 for i in range(n)]):
        ar = [sum(v*w for v, w in zip(row, r)) for row in a]
        b = [[ar[i]*(i == j)-r[i]*v for j, v in enumerate(row)]
             for i, row in enumerate(a)]
        assert det(b) == 0
        col = [(-1)**i*minor(b, 0, i) for i in range(n)]
        assert all(c*r[0] == col[0]*v for c, v in zip(col, r)) and min(col) > 0
        normals = [minor(b, i, i)*ar[i] for i in range(n)]
        assert min(normals) > 0
        for j in range(n):
            assert sum(Fraction(normals[i]*a[i][j]*r[j], ar[i])
                       for i in range(n)) == normals[j]
        scores = [Fraction(v+q*w, sum(r)) for v, w in zip(r, ar)]
        assert min(scores) <= 1 and (min(scores) == 1) == (max(r) == min(r))
        assert all(Fraction(c, sum(col)) * (1+Fraction(q*t, v)) == sc
                   for c, v, t, sc in zip(col, r, ar, scores))
    # The constant optimal selector has Q_T = 1/(1-sum x_i).
    for marks in ([1]*n, list(range(n))):
        assert det(pencil([[v]*n for v in marks], 1)) == 1-sum(marks)


def check_sets(q):
    d, n = 2, 2*q+1
    all_bits = (1 << n) - 1
    out = [sum(1 << ((i+j) % n) for j in range(1, d+1)) for i in range(n)]
    ac, ind = [0]*(n+1), [0]*(n+1)
    valid = [[], []]
    for mask in range(1 << n):
        left = mask
        while left:
            sink = next((i for i in range(n) if left >> i & 1 and not out[i] & left), None)
            if sink is None:
                break
            left ^= 1 << sink
        independent = all(not (out[i] & mask) for i in range(n) if mask >> i & 1)
        for idx, ok in enumerate((not left, independent)):
            if ok:
                (ac, ind)[idx][mask.bit_count()] += 1
                valid[idx].append(mask)
    for s in range(1, n+1):
        missing = comb(s, n-s) if n >= s else 0
        assert (comb(n, s)-ac[s])*s == n*missing
        assert ind[s]*s == (n*comb(n-d*s-1, s-1) if (d+1)*s <= n else 0)
    # Two labeled colors, independently checked by choosing the first color.
    for index, allowed in enumerate(valid):
        allowed = set(allowed)
        assert all_bits not in allowed
        ways = sum(all_bits ^ mask in allowed for mask in allowed)
        direct = 0
        for mask in range(1 << n):
            # Acyclicity of a color class is a missing circular two-window.
            if index == 0:
                direct += (any(not mask & b for b in out) and
                           any(not (all_bits ^ mask) & b for b in out))
            else:
                direct += all((mask >> i ^ mask >> ((i+j) % n)) & 1
                              for i in range(n) for j in (1, 2))
        assert ways == direct and (ways > 0) == (index == 0)

    # Square-free path enumeration versus the partial-sum test.
    path_counts = {}
    def extend(i, mask):
        path_counts[mask] = path_counts.get(mask, 0)+1
        for j in ((i+1) % n, (i+2) % n):
            if not mask >> j & 1:
                extend(j, mask | (1 << j))
    for i in range(n):
        extend(i, 1 << i)
    for k in range(n):
        count = 0
        for steps in product((1, 2), repeat=k):
            seen, position = {0}, 0
            for step in steps:
                position = (position+step) % n
                seen.add(position)
            count += len(seen) == k+1
        assert n*count == sum(v for mask, v in path_counts.items() if mask.bit_count() == k+1)
    # On the directed g-cycle a cover by j paths cuts exactly j arcs.
    g = q+1
    full = (1 << g)-1
    paths = [sum(1 << ((i+t) % g) for t in range(k))
             for i in range(g) for k in range(1, g+1)]
    ways = {0: 1}
    for j in range(1, g+1):
        nxt = {}
        for mask, v in ways.items():
            for path in paths:
                if not mask & path:
                    nxt[mask | path] = nxt.get(mask | path, 0) + v
        ways = nxt
        assert ways[full] == comb(g, j)*factorial(j)
    # Subset convolution in (17) for proper and acyclic cycle colorings.
    for proper in (False, True):
        blocks = [s for s in range(1, full)
                  if not proper or not s & ((s << 1) | (s >> (g-1)))]
        ways = {0: 1}
        used = [0]
        for _ in range(g):
            nxt = {}
            for mask, v in ways.items():
                for b in blocks:
                    if not b & mask:
                        nxt[mask | b] = nxt.get(mask | b, 0)+v
            ways = nxt
            used.append(ways.get(full, 0))
        for colors in range(g+2):
            expected = ((colors-1)**g + (-1)**g*(colors-1)
                        if proper else colors**g-colors)
            assert sum(comb(colors, j)*v for j, v in enumerate(used)) == expected


# Substitution and the two weighted tests on periodic graphs


def check_substitution(q):
    g = q+1
    # Heterogeneous marked cells, including an internal cycle.
    size = [g, 2] + [1]*(g-2)
    cell = [i for i, count in enumerate(size) for _ in range(count)]
    n = len(cell)
    marks = [i % 3 + 1 for i in range(n)]
    raw = [[int((i < g and j == (i+1) % g) or (i, j) == (g, g+1))
            for j in range(n)] for i in range(n)]
    full = [[int(v or (cell[j]-cell[i]) % g == 1) for j, v in enumerate(row)]
            for i, row in enumerate(raw)]
    c = [[int((j-i) % g == 1) for j in range(g)] for i in range(g)]
    u = [[int(t == i) for i in range(g)] for t in cell]
    ut = list(zip(*u))
    xu = [[x*v for v in row] for x, row in zip(marks, u)]
    a, b = ([[x*v for x in row] for v, row in zip(marks, matrix)]
            for matrix in (full, raw))
    for z in range(n+1):
        # Rank-one joins, with exactly the same vertex variables in each child.
        h = det(pencil(b, z))
        d = det(pencil(a, z))
        # The product of child determinants clears the base identity at poles.
        sums = []
        for i in range(g):
            ids = [j for j, t in enumerate(cell) if t == i]
            block = [[b[j][k] for k in ids] for j in ids]
            mat = pencil(block, z)
            sums.append(sum((-1)**(j+k)*minor(mat, k, j)*marks[ids[k]]
                            for k in range(len(ids)) for j in range(len(ids))))
        assert d == h - z**g*prod(sums)
    for denom in (19, 29):
        z = Fraction(1, denom)
        r = solve_inverse(pencil(b, z))
        w = solve_inverse(pencil(a, z))
        rxu = mul(r, xu)
        ell = mul(ut, rxu)
        middle = solve_inverse(pencil(mul(ell, c), z))
        extra = mul(mul(mul(rxu, c), middle), mul(ut, r))
        assert w == [[x + z*y for x, y in zip(row, other)] for row, other in zip(r, extra)]
        assert mul(ut, mul(w, xu)) == mul(middle, ell)
        mat = pencil(a, 1, denom)
        for i in range(n):
            assert 1-1/w[i][i] == 1-Fraction(det(mat), denom*minor(mat, i, i))
    # Each selected set in a substitution is checked directly by sink deletion
    # and independently by its child and base subsets.
    edges = [sum(x << j for j, x in enumerate(row)) for row in full]
    blocks = [sum(1 << j for j, t in enumerate(cell) if t == i) for i in range(g)]
    for mask in range(1 << n):
        active = [bool(mask & v) for v in blocks]
        left = mask
        while left:
            sinks = sum(1 << i for i, targets in enumerate(edges)
                        if left >> i & 1 and not (left & targets))
            if not sinks:
                break
            left ^= sinks
        assert (not left) == (not all(active) and (mask & blocks[0]) != blocks[0])
        independent = all(not mask & targets for i, targets in enumerate(edges)
                          if mask >> i & 1)
        child_ok = ((mask & blocks[1]) != blocks[1] and
                    all(not ((mask >> j) & (mask >> ((j+1) % g)) & 1)
                        for j in range(g)))
        assert independent == (child_ok and not any(active[j-1] and active[j]
                                                     for j in range(g)))

    # Actual iterated tower of a tight cycle, and the open grammar.
    words = list(product(range(g), repeat=3))
    for word in words:
        degree = 0
        for other in words:
            if word != other:
                i = next(i for i in range(3) if word[i] != other[i])
                degree += (other[i]-word[i]) % g == 1
        assert q*degree == g**3-1
    for d in (1, 2, 3):
        arity = q*d+1
        top = 14
        coeff = [comb(arity*m, m)//((arity-1)*m+1) for m in range(top+1)]
        assert poly_power(coeff, arity, top-1) == coeff[1:]
        tau = Fraction(arity, arity-1)
        radius = Fraction((arity-1)**(arity-1), arity**arity)
        assert 1 + radius*tau**arity == tau
        assert arity*radius*tau**(arity-1) == 1
        assert Fraction(2*arity, (arity-1)**3)*arity*(arity-1) == 2*tau**2
        for bias in (1/tau/2, 1/tau, (1+1/tau)/2):
            # J = C + a C J, checked by direct coefficient recursion.
            series = []
            for i, v in enumerate(coeff):
                v += bias*sum(coeff[j]*series[i-j] for j in range(1, i+1))
                series.append(v/(1-bias))
            if bias*tau > 1:
                pole = (1/bias-1)*bias**arity
                assert 0 < pole < radius and 1+pole/bias**arity == 1/bias
            assert convolution([1-bias]+[-bias*x for x in coeff[1:]], series, top) == coeff
        powers = {arity**i for i in range(6)}
        assert powers == {1} | {arity*p for p in powers if p < arity**5}


def check_even_lengths(q):
    h = 2*(q//2+1)
    width = 4*h
    groups = [list(range(width)), list(range(width, 2*width))]
    groups.extend([[2*width+i] for i in range(h-2)])
    rows = []
    for i, group in enumerate(groups):
        for j in group:
            row = set(groups[(i+1) % h])
            if not i:
                row.remove(width+j)
            rows.append(row)
    n = len(rows)
    cols = [{i for i, row in enumerate(rows) if j in row} for j in range(n)]
    _check_prime(rows, cols)
    assert len(rows[0]) != len(cols[0])
    for i in range(n):
        seen = frontier = {i}
        for k in range(1, 2*h+1):
            frontier = set().union(*(rows[j] for j in frontier))
            if k < h:
                assert i not in frontier
            seen = seen | frontier
        assert len(seen) == n
    count = width*(width-1)
    results = []
    for graph in (cols, rows):
        v = [1]*n
        p = [0]*n
        totals = []
        for k in range(1, 2*h+1):
            totals.append(sum(v))
            if k <= h:
                p = [x+(-1)**k*q**(k-1)*y for x, y in zip(p, v)]
            v = [sum(v[j] for j in row) for row in graph]
            if k <= h and k % 2 == 0:
                assert min(p) > 0
                loads = [p[i]+q*sum(p[j] for j in row) for i, row in enumerate(graph)]
                assert loads == [q**k*x-1 for x in v]
                if graph is cols and k < h:
                    assert totals[-1] == (k-1)*count+2*width+h-k-1
                    assert v[2*width] == count and loads[2*width] > sum(p)
                if k == h:
                    assert v == [count]*n and max(loads) < sum(p)
        assert totals[h:] == [count*x for x in totals[:h]]
        results.append(sum(p))
    assert results[0] == results[1]


def check_edge_deletion(q):
    # A single lost head on a tight cycle, and a child with internal slack.
    g = q+1
    # Deleting the closing edge leaves a path. Mix its first and last sites.
    rows = [{i+1} if i < g-1 else set() for i in range(g)]
    p = [Fraction(1, 2*q)] + [0]*(g-2) + [1-Fraction(1, 2*q)]
    assert max(p[j]+q*sum(p[i] for i, row in enumerate(rows) if j in row)
               for j in range(g)) < 1
    # In (47) an extra source in each cell can pay for a lost positive head.
    rows, w = [], []
    for i in range(g):
        offset = (g+1)*i
        nxt = (g+1)*((i+1) % g)
        forward = set(range(nxt, nxt+g+1))
        for j in range(g):
            rows.append(forward | {offset+(j+1) % g})
            w.append(Fraction(1, g*g))
        rows.append(set(range(offset, offset+g)) | (forward-{nxt}))
        w.append(0)
    scores = [w[i]+q*sum(w[j] for j in r) for i, r in enumerate(rows)]
    loads = [w[j]+q*sum(w[i] for i, r in enumerate(rows) if j in r)
             for j in range(len(w))]
    assert min(scores) == max(loads) == 1
    for j in range(g, len(w), g+1):
        assert scores[j] == Fraction(2*q, g)-Fraction(q, g*g) > 1
        assert loads[j] == Fraction(q, g)


# Route transfer and the contact polynomial


def route_graph(q, marks):
    """Old hubs first, then disjoint directed routes of lengths 2 and q."""
    m = len(marks)
    graph = [[] for _ in marks]
    for i, marked in enumerate(marks):
        for step, length in ((1, 2), (-1, q)):
            route = [i, *range(len(graph), len(graph) + length - 1), (i + step) % m]
            graph.extend([] for _ in range(length - 1))
            for v, w in zip(route, route[1:]):
                graph[v].append(w)
            if marked:
                graph[i].append(route[2])
    return graph


def route_determinant(graph, z):
    """Evaluate det(I-zA) from traces on the full graph by Newton identities."""
    n = len(graph)
    traces = [0] * (n + 1)
    for v in range(n):
        paths = {v: 1}
        for k in range(1, n + 1):
            nxt = {}
            for i, count in paths.items():
                for j in graph[i]:
                    nxt[j] = nxt.get(j, 0) + count
            paths = nxt
            traces[k] += paths.get(v, 0)
    return evaluate(determinant_series(traces), z)


def trace_power(matrix, m):
    n = len(matrix)
    power = matrix
    for _ in range(m - 1):
        power = mul(power, matrix)
    return sum(row[i] for i, row in enumerate(power))


def check_route_transfer(q):
    bits = (0, 1)
    states = list(product(bits, repeat=2))
    for m in (q + 1, q + 2):
        n = m * (q + 1)
        # Signed coefficient packing. At most 2^m patterns times 5^m 2^(n-m)
        # choices of one determinant entry per row, plus the two circuit terms.
        z = 1 << (n + 3 * m + 4)
        counts, polys = [0] * (1 + m // 2), [0] * (1 + m // 2)
        orbit = {}
        for s in product(bits, repeat=m):
            graph = route_graph(q, s)
            short = False
            for i in range(m):
                reach = {i}
                for _ in range(q):
                    reach = {w for v in reach for w in graph[v]}
                    if i in reach:
                        short = True
                        break
                if short:
                    break
            assert short == any(s[i - 1] and s[i] for i in range(m))
            if short:
                continue
            # Dual puts equal mass on the mq internal vertices.
            loads = [int(i >= m) for i in range(n)]
            for row in graph[m:]:
                for j in row:
                    loads[j] += q
            assert max(loads) == 2 * q < m * q
            key = min(s[i:] + s[:i] for i in range(m))
            if key not in orbit:
                orbit[key] = route_determinant(graph, z)
            counts[sum(s)] += 1
            polys[sum(s)] += orbit[key]
        assert all(c * (m - k) == m * comb(m - k, k) for k, c in enumerate(counts))
        # Check y^m P_m(-1/y^2) = 2 T_m(y/2) by the Chebyshev recurrence.
        prev, curr = [2], [0, 1]
        for _ in range(2, m + 1):
            nxt = [0] + curr
            for j, val in enumerate(prev):
                nxt[j] -= val
            prev, curr = curr, nxt
        assert all(curr[m - 2 * k] == (-1)**k * c for k, c in enumerate(counts))
        assert not any(curr[(m + 1) % 2::2])
        for u in range(1 + m // 2):
            tmat = [[u**s * (-z**q)**b * (z + s)**(a + b)
                     if s + t <= 1 and a + b <= 1 else 0 for t, b in states]
                    for s, a in states]
            lmat = [[u**s * (z + s) if s + t <= 1 else 0 for t in bits] for s in bits]
            actual = sum(val * u**k for k, val in enumerate(polys))
            predicted = trace_power(tmat, m) - (z**m + z**((q - 1)*m)) * trace_power(lmat, m)
            assert actual == predicted
            assert sum(c * u**k for k, c in enumerate(counts)) == trace_power([[1, u], [1, 0]], m)


def count_negative_roots(coefficients):
    """Sturm variations at minus infinity and zero, coefficients low first."""
    def trim(row):
        while row and row[-1] == 0:
            row.pop()
        return row

    def variations(seq):
        nonzero = [x > 0 for x in seq if x]
        return sum(a != b for a, b in zip(nonzero, nonzero[1:]))

    first = [Fraction(x) for x in coefficients]
    second = [k * x for k, x in enumerate(first) if k]
    chain = [first, second]
    while len(chain[-1]) > 1:
        rem, div = chain[-2].copy(), chain[-1]
        while len(rem) >= len(div):
            c = rem[-1] / div[-1]
            for i, val in enumerate(div):
                rem[len(rem) - len(div) + i] -= c * val
            trim(rem)
        if not rem:
            break
        chain.append([-x for x in rem])
    return (variations(row[-1] * (-1)**(len(row) - 1) for row in chain)
            - variations(row[0] for row in chain))


def check_route_contact(q):
    m = q + 5
    degree = m // 2
    coeff = [[0] * (degree + 1) for _ in range(degree + 1)]
    for s in product((0, 1), repeat=m):
        if not any(s[i - 1] and s[i] for i in range(m)):
            h = sum(s[i - 2] * s[i] for i in range(m))
            coeff[sum(s)][h] += 1

    def polynomial(v):
        return [sum(a * v**j for j, a in enumerate(row)) for row in coeff]

    # Complete bivariate coefficient test by interpolation in each variable.
    for v in range(degree + 1):
        mid = -8*v**2 + 36*v - 27
        assert mid**2 - 64*v**3*(v - 1) == (9 - 8*v)**3
        for u in range(degree + 1):
            b, c, d = -1, -u*v, u*(v - 1)
            disc = b*b*c*c - 4*c**3 - 4*b**3*d - 27*d*d + 18*b*c*d
            assert disc == u * (4*v**3*u*u + mid*u + 4*(v - 1))
            matrix = [[1, u, 0], [0, 0, 1], [1, u*v, 0]]
            assert trace_power(matrix, m) == sum(a * u**j for j, a in enumerate(polynomial(v)))
    for v in (Fraction(1, 2), 1, Fraction(17, 16), Fraction(9, 8)):
        a = polynomial(v)
        assert count_negative_roots(a) == degree
        assert all(a[i]**2 > a[i - 1] * a[i + 1] for i in range(1, degree))
    nonreal = polynomial(3)
    assert resultant(nonreal, [i*c for i, c in enumerate(nonreal) if i])
    assert count_negative_roots(nonreal) < degree
    flow = polynomial(Fraction(9, 8))
    assert sum(a * Fraction(-8, 27)**i for i, a in enumerate(flow)) == Fraction(3, 3**m)
    valley = polynomial(2*m + 1)
    assert valley[0] * 2*m > valley[1] and 2*m * valley[1] < valley[2]


# First-return comparison and interval equalizers


def check_renewal_certificates(q):
    """Check cyclic families, their compressed transitions and first returns."""
    h = q + 1
    f = Fraction

    def check_graph(out, prime=False):
        n = len(out)
        rows = [sum(1 << j for j in row) for row in out]
        cols = [sum(1 << j for j, row in enumerate(out) if i in row)
                for i in range(n)]
        for start in range(n):
            seen, frontier = {start}, {start}
            for length in range(1, n + 1):
                heads = set().union(*(out[i] for i in frontier))
                if length <= q:
                    assert start not in heads
                frontier = heads - seen
                seen.update(frontier)
                if not frontier:
                    break
            assert len(seen) == n
        if prime:
            _check_prime(out, [{i for i, row in enumerate(out) if j in row}
                               for j in range(n)])
            assert rows[0].bit_count() == 9 and cols[0].bit_count() == 5
            assert cols[4].bit_count() == 9 and 1 + 9*q > n

    def returns(mat, length):
        a = [1] + [0] * (len(mat) - 1)
        for _ in range(length):
            b = [0] * len(a)
            for i, row in enumerate(mat):
                if a[i]:
                    for j, x in row.items():
                        b[j] += a[i] * x
            yield b[0]
            b[0] = 0
            a = b

    for width in (0, 1, 2):
        # Zero denotes the prime example. Other widths count cells per layer.
        m, r = (5, 1) if width == 0 else (h, width)
        count = r * h
        out = []
        for i in range(count):
            nxt = ((i // r + 1) % h) * r
            for k in range(m):
                if width == 0:
                    row = {m*i + a for a in range(k + 1, m)}
                    row.update(m*nxt + a for a in range(m) if a != k or k % 2 == 0)
                else:
                    row = {m*i + (k + 1) % m}
                    if width == 1 or k == 0:
                        row.update(range(m*nxt, m*(nxt + r)))
                out.append(row)
        check_graph(out, width == 0)
        p = [0, 0, 0, 0, 1] if not width else [f(1, m)] * m
        assert sum(p) == 1
        c = []
        for i in range(count):
            loads = [sum(p[k] for k in range(m) if j in out[m*i+k])
                     for j in range(m*count)]
            assert max(p[k] + q*loads[m*i+k] for k in range(m)) <= 1
            if width:
                assert all(out[m*i+k] & set(range(m*i, m*i+m)) for k in range(m))
            row = {j: max(loads[m*j:m*j+m]) for j in range(count) if i != j}
            c.append({j: v for j, v in row.items() if v})
            assert len(c[-1]) == r
            assert sum(row.values()) == (f(2, h) if width == 2 else 1)
        w = [f(x, count) for _ in range(count) for x in p]
        primal = [w[i] + q*sum(w[j] for j in row) for i, row in enumerate(out)]
        dual = [w[j] + q*sum(w[i] for i, row in enumerate(out) if j in row)
                for j in range(len(w))]
        if width == 2:
            assert max(dual) < 1
        else:
            assert min(primal) == max(dual) == 1
        for raw in ([1]*count, list(range(1, count+1))):
            tilt = [f(q*x, sum(raw)-x) for x in raw]
            tilted = [{j: v*tilt[j] for j, v in row.items()} for row in c]
            a = list(returns(c, 3*h))
            b = list(returns(tilted, 3*h))
            assert a[:q] == [0]*q and 0 < b[q] <= a[q]
            assert all(x <= y for x, y in zip(b, a))
            assert (a == b) == (width != 2 and len(set(raw)) == 1)
        if width == 0:
            for cutoff in range(2, q+1):
                lower = min(w[i] + cutoff*sum(w[j] for j in row)
                            for i, row in enumerate(out))
                upper = max(w[j] + cutoff*sum(w[i] for i, row in enumerate(out)
                                              if j in row) for j in range(len(w)))
                assert lower == upper == f(cutoff+1, h)
            counts = [0, 0, 0]
            vec = [1]*len(out)
            for length in range(3*h + 1):
                rhs = h*(5, 8, 4)[length] if length < 3 else 0
                assert sum(vec)-5*counts[-1]-8*counts[-2]-4*counts[-3] == rhs
                counts.append(sum(vec))
                vec = [sum(vec[j] for j in row) for row in out]
            for t, sign in ((f(19, 3), 1), (f(13, 2), -1)):
                x = [0] * 5
                for k in reversed(range(5)):
                    x[k] = (1 + sum(x[k+1:])) / (t + k % 2)
                assert sum(x) == prod(1 + 1/(t + k % 2) for k in range(5)) - 1
                assert sign*(sum(x)-1) > 0
                assert all(sum(x[j % m] for j in row)-t*x[i % m] == sum(x)-1
                           for i, row in enumerate(out))
            assert (f(len(out)-1, q) <= f(19, 3)) == (q > 2)

    # Two cycles of lengths h and h+1 meet only at 0.
    cells = 2*h
    successors = [[1, h]] + [[0 if i in (h-1, cells-1) else i+1]
                              for i in range(1, cells)]
    out = []
    for i in range(cells):
        for j in range(h):
            row = {i*h + (j+1) % h}
            for k in successors[i]:
                if i != 0 or j < (q if k == 1 else 2):
                    row.update(range(k*h, k*h+h))
            out.append(row)
    check_graph(out)
    c, scaled = [], []
    for i in range(cells):
        loads = [f(sum(v in out[i*h+a] for a in range(h)), h)
                 for v in range(cells*h)]
        assert all(q*loads[i*h+a] + f(1, h) == 1 for a in range(h))
        cap = {k: max(loads[k*h:(k+1)*h]) for k in range(cells) if k != i}
        c.append({k: x for k, x in cap.items() if x})
        assert list(c[-1]) == successors[i]
        scaled.append({k: x * (f(q, h) if max(i, k) >= h else 1)
                       for k, x in c[-1].items()})
    for mat, factor in ((c, 1), (scaled, f(q, h))):
        ret = list(returns(mat, 3*h))
        assert ret == [0]*q + [f(q, h), f(2, h)*factor**(h+1)] + [0]*(2*h-1)
        assert (sum(ret) > 1) if factor == 1 else (sum(ret) < 1)
        for raw in ([1]*cells, list(range(1, cells+1))):
            tilt = [f(q*x, sum(raw)-x) for x in raw]
            tilted = [{j: v*tilt[j] for j, v in row.items()} for row in c]
            assert all(x <= y for x, y in zip(returns(tilted, 3*h), ret))


def _jump_weights(q, d, den, direction):
    # Stationary laws for jumps d and d+1 with probabilities 1-a_i/q, a_i/q.
    n = len(den)
    counts = [[0] * n for _ in den]
    for i, b in enumerate(den):
        counts[i][i] = q * b
        counts[i][(i + direction * d) % n] -= q * b - 1
        counts[i][(i + direction * (d + 1)) % n] -= 1
    # Integer cofactors of diag(q*b_i)(I-P), via exact elimination.
    raw = [minor(counts, i, i)*den[i] for i in range(n)]
    assert min(raw) > 0
    t = [Fraction(x, sum(raw)) for x in raw]
    for j, v in enumerate(t):
        i = (j - direction * d) % n
        h = (i - direction) % n
        assert v == t[i] * (1 - Fraction(1, q * den[i])) + t[h] / (q * den[h])
    score = [v / den[i] + q * sum(t[(i + direction * j) % n] for j in range(1, d + 1))
             for i, v in enumerate(t)]
    value = 1 - sum(v - v / b for v, b in zip(t, den)) / n
    assert score == [value] * n
    return value


def check_interval_game(q):
    for d in (1, 2, 3):
        n = q * d + 1
        past = Fraction(2)
        for j in (0, 1, n // 2 + 1, n):
            den = [i + 2 if i < j else 1 for i in range(n)]
            v = _jump_weights(q, d, den, 1)
            assert v == _jump_weights(q, d, den, -1)
            assert (v == 1) == (j == 0)
            assert 0 < v < past
            past = v


# Reversal, orientation recovery and independent choices of children


def _two_circles(g, k):
    # The center c_(g-1) sends its second arc to leaf l_g, not l_0.
    rows = [{(i + 1) % g, g + i + 1} for i in range(g)]
    rows.extend({t % g, (t + 1) % g, g + (t + 1) % (g * k)}
                for t in range(g * k))
    return rows


def _check_prime(rows, cols):
    """Every module containing a pair must contain its distinguishers."""
    n = len(rows)
    full = (1 << n) - 1
    out = [sum(1 << j for j in r) for r in rows]
    inc = [sum(1 << j for j in r) for r in cols]
    for i in range(n):
        for j in range(i):
            members, queue = 1 << i, 1 << j
            while queue:
                bit = queue & -queue
                h = bit.bit_length() - 1
                members |= bit
                queue |= (out[i] ^ out[h]) | (inc[i] ^ inc[h])
                queue &= full ^ members
            assert members == full


def _closed_and_open(rows, x, g=None):
    # Diagonal of (XA)^m and sum of all entries of (XA)^m X.
    n = len(rows)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    if g is not None:
        # Coefficients of z h^j/(1-h^g), h=2z+z², indexed by the residue class j.
        coeff = [0] * g
        previous = [0] * g
    for degree in range(2 * n + 1):
        if g is not None:
            for t in range(n - g):
                for s in range(g):
                    assert power[g + t][s] == coeff[(s - t) % g] + coeff[(s - t - 1) % g]
            previous, coeff = coeff, [2 * coeff[j - 1] + previous[j - 1]
                                      + int(degree == 0 and j == 0) for j in range(g)]
        yield (tuple(power[i][i] for i in range(n)),
               sum(sum(a * b for a, b in zip(row, x)) for row in power))
        power = [[x[i] * sum(t) for t in zip(*(power[j] for j in row))]
                 for i, row in enumerate(rows)]


def _cycle_value(q, a):
    def solve(seq):
        slope, shift = 1, 0
        for c in seq:
            slope, shift = -c * slope / q, (Fraction(1) - c * shift) / q
        v = [shift / (1 - slope)]
        for c in seq[:-1]:
            v.append((1 - c * v[-1]) / q)
        return v

    t, p = solve(a), solve(a[::-1])[::-1]
    assert min(t + p) > 0 and sum(t) == sum(p)
    for i, c in enumerate(a):
        assert c * t[i] + q * t[(i + 1) % len(a)] == 1
        assert c * p[i] + q * p[i - 1] == 1
    return 1 / sum(t)


def _circle_formulas(g, k, samples):
    n = (k + 1) * g
    top = 2 * n
    # Powers of 2z + z^2, padded to the same precision.
    powers = [[1] + [0] * top]
    for _ in range(g):
        a = powers[-1]
        powers.append([0, 2 * a[0]] + [2 * a[m - 1] + a[m - 2]
                                        for m in range(2, top + 1)])
    delta0 = [1] + [-x for x in powers[g][1:]]
    trace = [sum(row) for row, _ in samples]
    total = [v for _, v in samples] + [0, 0]
    delta = [1]
    for m in range(1, top + 1):
        t = -sum(trace[s] * delta[m - s] for s in range(1, m + 1))
        assert t % m == 0
        delta.append(t // m)
        assert delta[m] == sum(delta0[m - b * g] for b in range(k) if b * g <= m)
        assert total[m] - 2 * total[m - 1] - total[m - 2] == (g * k if m == 1 else 0)
    for v in range(n):
        numerator = delta0.copy() if v >= g else [1] + [-a for a in powers[g - 1][:top]]
        if v >= g:
            t = v - g
            for s in range(g):
                offset = 2 + (t - s - 1) % (g * k)
                for e in ((s - t) % g, (s - t - 1) % g):
                    for m in range(offset, top + 1):
                        numerator[m] += powers[e][m - offset]
        result = []
        for m in range(top + 1):
            val = sum(delta0[j] * samples[m - j][0][v] for j in range(min(2 * g, m) + 1))
            result.append(val)
            if v >= g and m >= g * k:
                val -= result[m - g * k]
            assert val == numerator[m]


def check_blindness(q):
    g = q + 1
    for k in (2, 3, 5):
        rows = _two_circles(g, k)
        n = len(rows)
        cols = [{i for i, r in enumerate(rows) if j in r} for j in range(n)]
        _check_prime(rows, cols)
        assert len(rows[0]) != len(cols[0]) and len(rows[0]) != len(rows[g])
        for i in range(n):
            frontier = seen = {i}
            for length in range(1, n + 1):
                frontier = set().union(*(rows[j] for j in frontier))
                if length <= q:
                    assert i not in frontier
                seen = seen | frontier
                if len(seen) == n and length >= q:
                    break
            assert len(seen) == n
        assert all((i + 1) % g in rows[i] for i in range(g))
        for r, c, support in ((rows, cols, set(range(g))),
                              (cols, rows, set(range(g, n)))):
            assert min((i in support) + q * len(support & r[i])
                       for i in range(n)) == g
            assert max((i in support) + q * len(support & c[i])
                       for i in range(n)) == g
        for x in ([1] * n, [1 + i % 5 for i in range(n)]):
            samples = list(_closed_and_open(rows, x, g if max(x) == 1 else None))
            assert samples == list(_closed_and_open(cols, x))
            if max(x) == 1:
                _circle_formulas(g, k, samples)
        # One-step endpoint multiplicities in (51), using base-four exponents.
        marks = [4**j for j in range(n)]
        one = {marks[i]+2*marks[j] for i, row in enumerate(rows) for j in row}
        assert len(one) == sum(map(len, rows))
        assert [{j for j in range(n) if marks[i]+2*marks[j] in one}
                for i in range(n)] == rows
        values = [_cycle_value(q, [Fraction(1, k)] * t + [Fraction(1)] * (g - t))
                  for t in range(g + 1)]
        assert values[0] == 1 and values[-1] == Fraction(q * k + 1, g * k)
        assert all(a > b for a, b in zip(values, values[1:]))
    varied = {_cycle_value(q, [Fraction(1, i + 2) if mask >> i & 1 else Fraction(1)
                               for i in range(g)]) for mask in range(1 << g)}
    assert len(varied) == 1 << g


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    for q in range(2, 7):
        for d in (1, 2, 3):
            check_interval(q, d)
        check_joint_series(q)
        check_selector(q)
        check_marked_boundary(q)
        check_sets(q)
        check_substitution(q)
        check_route_transfer(q)
        check_route_contact(q)
        check_renewal_certificates(q)
        check_even_lengths(q)
        check_interval_game(q)
        check_edge_deletion(q)
        check_blindness(q)
        print(f"q={q}  all exact finite checks passed")
    print("DATG 51  verified finite identities and witnesses for q=2,...,6")


if __name__ == "__main__":
    main()
