#!/usr/bin/env python3
"""DATG 36. Deterministic finite tests with integer and rational arithmetic."""
import math
from fractions import Fraction
from itertools import combinations, product

# Basic matrix operations adapted from the Pillar 14 verifier.

def zeros(n, m=None):
    return [[0] * (n if m is None else m) for _ in range(n)]


def eye(n):
    a = zeros(n)
    for i in range(n):
        a[i][i] = 1
    return a


def tr(a):
    return [list(row) for row in zip(*a)]


def add(a, b, c=1):
    return [[x + c*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def mul(a, b):
    out = zeros(len(a), len(b[0]))
    for row, dst in zip(a, out):
        for x, src in zip(row, b):
            if x:
                for j, y in enumerate(src):
                    if y:
                        dst[j] += x*y
    return out


def mv(a, v):
    return [sum(x*y for x, y in zip(row, v) if x) for row in a]


def det(a):
    """Bareiss elimination with row pivoting, exact divisions checked."""
    a = [r[:] for r in a]
    n, last, sign = len(a), 1, 1
    if not n:
        return 1
    for k in range(n-1):
        p = next((i for i in range(k, n) if a[i][k]), None)
        if p is None:
            return 0
        if p != k:
            a[k], a[p] = a[p], a[k]
            sign *= -1
        row = a[k]
        for i in range(k+1, n):
            r = a[i]
            for j in range(k+1, n):
                r[j], rem = divmod(row[k]*r[j] - r[k]*row[j], last)
                assert rem == 0
            r[k] = 0
        last = row[k]
    return sign*a[-1][-1]


def inverse(a):
    n = len(a)
    b = [list(map(Fraction, u+v)) for u, v in zip(a, eye(n))]
    for k in range(n):
        i = next(i for i in range(k, n) if b[i][k])
        b[i], b[k] = b[k], b[i]
        b[k] = [x/b[k][k] for x in b[k]]
        for j in range(n):
            if j != k and b[j][k]:
                b[j] = [x-b[j][k]*y for x, y in zip(b[j], b[k])]
    return [row[n:] for row in b]


def rank(A):
    if not A:
        return 0
    A = [list(map(Fraction, r)) for r in A]
    h = 0
    for j in range(len(A[0])):
        p = next((i for i in range(h, len(A)) if A[i][j]), None)
        if p is None:
            continue
        A[h], A[p] = A[p], A[h]
        for i in range(h + 1, len(A)):
            if A[i][j]:
                v = A[i][j]/A[h][j]
                A[i] = [x-y*v for x,y in zip(A[i],A[h])]
        h += 1
    return h


def scale(s, A):
    return [[s * x for x in a] for a in A]


def interpolate(values):
    # Newton differences on 0,...,n. Return coefficients in descending order.
    out = [0] * len(values)
    basis = [1]
    k = 0
    while values:
        coeff = Fraction(values[0], math.factorial(k))
        for i, a in enumerate(basis):
            out[i] += a * coeff
        values = [b - a for a, b in zip(values, values[1:])]
        basis = [a - k * b for a, b in zip([0] + basis, basis + [0])]
        k += 1
    return out[::-1]


def charpoly(A):
    # Faddeev-LeVerrier over Q, independently of pencil interpolation.
    n = len(A)
    B = eye(n)
    out = [1]
    for i in range(1, n + 1):
        B = mul(A, B)
        c = -Fraction(sum(B[j][j] for j in range(n)), i)
        if c.denominator == 1:
            c = c.numerator
        out.append(c)
        B = add(B, eye(n), c)
    return out


def coxpoly(C):
    d = det(C)
    assert d
    return interpolate([Fraction(det(add(scale(t, C), tr(C))), d)
                        for t in range(len(C) + 1)])


def interval(q, d):
    n = q * d + 1
    return [[int(1 <= (j - i) % n <= d) for j in range(n)] for i in range(n)]


def substitute(B, children):
    labels = [(i, u) for i, H in enumerate(children) for u in range(len(H))]
    return [[children[i][u][v] if i == j else B[i][j]
             for j, v in labels] for i, u in labels]


def powers(A, q):
    P = eye(len(A))
    yield P
    for _ in range(q):
        P = mul(P, A)
        yield P


def qfree(A, q):
    return all(not any(P[i][i] for i in range(len(A)))
               for P in list(powers(A, q))[1:])


def cartan(A, q):
    C = eye(len(A))
    for _ in range(q):
        C = add(eye(len(A)), mul(C, A))
    return C


def is_prime_graph(A):
    # Generate the smallest module containing each pair by adjoining distinguishers.
    V = set(range(len(A)))
    for u, v in combinations(V, 2):
        S = {u, v}
        while S != V:
            T = {i for i in V - S if any((A[i][u], A[u][i]) !=
                                         (A[i][j], A[j][i]) for j in S)}
            if not T:
                return False
            S |= T
    return True


def check_game(A, q, w, p, v):
    assert len(w) == len(p) == len(A) and min(w) >= 0 and min(p) >= 0
    assert sum(w) == sum(p) == 1
    M = add(eye(len(A)), scale(q, A))
    assert min(mv(M, w)) == v == max(mv(tr(M), p))


def cross_cartan(B, children, q):
    # Split at the first crossing and retain all possible internal lengths.
    labels = [(i, u) for i, H in enumerate(children) for u in range(len(H))]
    L = [list(powers(H, q)) for H in children]
    internal = [[[L[i][r][u][v] if i == j else 0 for j, v in labels]
                 for i, u in labels] for r in range(q + 1)]
    joins = [[B[i][j] for j, _ in labels] for i, _ in labels]
    coeff = [internal[0]]
    C = internal[0]
    for r in range(1, q + 1):
        P = internal[r]
        for k in range(r):
            P = add(P, mul(internal[k], mul(joins, coeff[r - k - 1])))
        coeff.append(P)
        C = add(C, P)
    return C


def heights(A):
    n = len(A)
    h = [0] * n
    for _ in range(n):
        h = [max([0] + [1 + h[j] for j, a in enumerate(row) if a]) for row in A]
    return [v if v < n else None for v in h]


def dimensions(A, q):
    """Loewy length, global dimension (None for infinity), and right findim."""
    h, N = heights(A), q + 1
    loewy = 1 + max(q if x is None else min(q, x) for x in h)
    glob = None if None in h else max(2 * (x // N) + int(x % N > 0) for x in h)
    fin = 0
    for ell, P in enumerate(powers(A, q)):
        for j, x in enumerate(h):
            if ell and x is not None and any(row[j] for row in P):
                fin = max(fin, 1 + 2 * (x // N) + int(x % N >= N - ell))
    return loewy, glob, fin


def check_substitution():
    arrow = [[0, 1], [0, 0]]
    for q in range(2, 8):
        N = q + 1
        for length in (q, N, 2 * N + 1):
            A = [[int(j == i + 1) for j in range(length + 1)] for i in range(length + 1)]
            g = 2 * (length // N) + int(length % N > 0)
            assert dimensions(A, q) == (N, g, g)
            C = cartan(A, q)
            assert det(C) == 1
            ext = list(powers(A, length))
            E = zeros(len(A))
            for j in range(g + 1):
                E = add(E, ext[(j // 2) * N + j % 2], (-1) ** j)
            assert mul(C, E) == eye(len(A))
        for B, cells in [(interval(q, 1), [arrow] + [[[0]]] * q),
                         (arrow, [interval(q, 1), arrow]), (arrow, [arrow, [[0]]])]:
            A = substitute(B, cells)
            C = cartan(A, q)
            assert qfree(A, q) and C == cross_cartan(B, cells, q)
            assert all(C[i][i] == 1 for i in range(len(A)))
            if len(B) == N:
                assert dimensions(A, q) == (N, None, 0)
            elif len(cells[0]) == N:
                assert dimensions(A, q) == (N, None, 2)
            else:
                assert dimensions(A, q) == (3, 1, 1)
            if det(C):
                assert coxpoly(C) == charpoly(scale(-1, mul(tr(C), inverse(C))))
    print("Substitution, resolutions and dimensions passed")


def check_blindness():
    for q in range(2, 10):
        d = next(j for j in range(1, q) if math.gcd(j + 1, q - 1) == 1)
        B = interval(q, d)
        n = len(B)
        r = 2
        H = [[0, 0, 0], [1, 0, 0], [1, 0, 0]]
        A = substitute(B, [H] * n)
        c = [Fraction(1, n), 0, 0] * n
        l = [0, Fraction(1, r * n), Fraction(1, r * n)] * n
        check_game(A, q, c, c, 1)
        check_game(tr(A), q, l, l, Fraction(q * d * r + 1, n * r))
        assert qfree(A, q) and min(map(min, cartan(A, q + 1))) > 0
        C, D = cartan(A, q), cartan(tr(A), q)
        assert D == tr(C) and det(C) == det(D) != 0
        if len(A) <= 40:
            assert charpoly(C) == charpoly(D) and coxpoly(C) == coxpoly(D)
    print("Strong opposite pairs, equality versus strict slack passed")


def spectral_product(a, b):
    """Coefficient convolution. The two inputs use the same ordering."""
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def interval_norm(q, n):
    """Norm of H_q modulo N_n. Coefficients are in ascending order."""
    h = [1]
    for j in range(1, q + 1):
        h = spectral_product(h, [1] * q)
        h[0] += (-1) ** j
    # Fold modulo z^n - 1. Remove the final term by subtracting a
    # multiple of N_n, and repeat after each multiplication by z.
    folded = [sum(h[j::n]) for j in range(n)]
    col = [x - folded[-1] for x in folded[:-1]]
    columns = []
    for _ in range(n - 1):
        columns.append(col)
        col = [x - col[-1] for x in [0] + col[:-1]]
    return det(columns)


def cartan_nullity(C):
    """Eliminate with integer row operations and gcd normalization."""
    rows = [list(row) for row in C]
    n = len(rows)
    r = 0
    for j in range(n):
        k = next((i for i in range(r, n) if rows[i][j]), None)
        if k is None:
            continue
        rows[k], rows[r] = rows[r], rows[k]
        for i in range(r + 1, n):
            a, b = rows[r][j], rows[i][j]
            if b:
                g = math.gcd(a, b)
                rows[i] = [(a // g) * x - (b // g) * y
                           for x, y in zip(rows[i], rows[r])]
        r += 1
    return n - r


def layered_cut(q, B):
    m = len(B)
    n = m * (q + 1)
    A = [[0] * n for _ in range(n)]
    for i in range(n - m):
        A[i][i + m] = 1
    for a in range(m):
        A[n - m + a][:m] = B[a]
    return A


def check_coxeter():
    intervals = orthogonal = cuts = 0
    for q in range(2, 9):
        for d in range(1, min(6, 23 // q) + 1):
            A = interval(q, d)
            n = q * d + 1
            assert len(A) == n and qfree(A, q)
            C = cartan(A, q)
            expected = math.gcd(n, q + 1) - 1
            if q % 2:
                expected += math.gcd(n, q - 1) - 1 - (n % 2 == 0)
            assert cartan_nullity(C) == expected
            D = det(C)
            assert (D == 0) == (expected > 0)
            assert D == sum(d ** j for j in range(q + 1)) * interval_norm(q, n)
            intervals += 1
            if D and n <= 15:
                Phi = scale(-1, mul(tr(C), inverse(C)))
                assert mul(Phi, tr(Phi)) == eye(n)
                chi = coxpoly(C)
                assert chi == chi[::-1] and chi[0] == 1
                orthogonal += 1
    m = 4
    for q in range(2, 6):
        L = q + 1
        A = layered_cut(q, [[1] * m for _ in range(m)])
        assert qfree(A, q) and is_prime_graph(A)
        C = cartan(A, q)
        assert det(C) == (1 - m) ** q
        P = [1] + [m + 1] * q + [1]
        chi = P
        for _ in range(m - 1):
            chi = spectral_product(chi, [1] * (L + 1))
        assert coxpoly(C) == chi
        vals = [sum(c * x ** j for j, c in enumerate(P))
                for x in (1 - m, -1 - m)]
        assert vals[0] * vals[1] < 0
        s = Fraction(-1, q) ** q
        a0 = (q + s) / (L * (q * m + s))
        u = Fraction(1, L)
        a = [u + Fraction(-1, q) ** i * (a0 - u) for i in range(L)]
        v = 1 / (m * sum(a))
        w = [v * x for x in a for _ in range(m)]
        assert min(w) > 0 and v <= 1
        check_game(A, q, w, w[::-1], v)
        cuts += 1
        # The path on three vertices has cut eigenvalues 0, sqrt(2),
        # -sqrt(2). Pair the two irrational factors over the integers.
        B = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
        A = layered_cut(q, B)
        assert qfree(A, q) and is_prime_graph(A)
        C = cartan(A, q)
        assert det(C) == (-1) ** q
        P0 = [1] * (L + 1)
        R = [0] + [1] * q + [0]
        pair = [x - 2 * y for x, y in zip(spectral_product(P0, P0),
                                            spectral_product(R, R))]
        assert coxpoly(C) == spectral_product(P0, pair)
        cuts += 1
    print("Cartan and Coxeter checks passed for", intervals, "intervals,",
          orthogonal, "orthogonal transforms and", cuts, "strong prime cuts.")


def inertia(A):
    """Positive, negative and zero counts by rational symmetric elimination."""
    B = [[Fraction(x) for x in row] for row in A]
    assert B == tr(B)
    pos = neg = 0
    while B:
        r = range(len(B))
        k = next((i for i in r if B[i][i]), None)
        if k is None:
            edge = next(((i, j) for i in r for j in range(i) if B[i][j]), None)
            if edge is None:
                break
            k, j = edge  # Change the kth basis vector to e_k + e_j.
            for i in r:
                B[k][i] += B[j][i]
            for i in r:
                B[i][k] += B[i][j]
        d = B[k][k]
        pos += int(d > 0)
        neg += int(d < 0)
        rem = [i for i in r if i != k]
        B = [[B[i][j] - B[i][k] * B[k][j] / d if B[i][k] and B[k][j]
              else B[i][j] for j in rem] for i in rem]
    return pos, neg, len(B)


def _type_hom(dims, arrows):
    """Dimension of solutions H_t U = V H_s for two equal-size representations."""
    off, size, eqs = [], 0, []
    for d in dims:
        off.append(size)
        size += d*d
    for s, t, U, V in arrows:
        a, b = dims[s], dims[t]
        for i in range(b):
            for j in range(a):
                row = [0]*size
                for h in range(b):
                    row[off[t] + i*b + h] += U[h][j]
                for h in range(a):
                    row[off[s] + h*a + j] -= V[i][h]
                eqs.append(row)
    return size - rank(eqs)


def check_type():
    def digraph(n, edges):
        A = [[0]*n for _ in range(n)]
        for i, j in edges:
            A[i][j] = 1
        return A

    def tits(A, c=1):
        return add(scale(2, eye(len(A))), scale(-c, add(A, tr(A))))

    assert inertia([[0, 3, 0], [3, 0, 0], [0, 0, 0]]) == (1, 1, 1)
    for arms, neg, null in [((1, 1, 5), 0, 0), ((1, 2, 2), 0, 0), ((1, 2, 3), 0, 0),
                            ((1, 2, 4), 0, 0), ((1, 1, 1, 1), 0, 1), ((2, 2, 2), 0, 1),
                            ((1, 3, 3), 0, 1), ((1, 2, 5), 0, 1), ((1, 2, 6), 1, 0)]:
        edges = []
        for length in arms:
            i = 0
            for _ in range(length):
                j = len(edges) + 1
                edges.append((i, j))
                i = j
        n = len(edges) + 1
        assert inertia(tits(digraph(n, edges))) == (n-neg-null, neg, null)

    # Contract identity edges in the bypass. Solve for all entries of H on
    # the cycle and the leaf, including off-diagonal blocks of the cycle map.
    I, Z = eye(2), [[0, 0], [0, 0]]
    X, Y = [[0, 1], [0, 0]], [[0, 0], [1, 0]]
    D = [[(i//2 + 1)*int(i == j) for j in range(10)] for i in range(10)]

    def leaf(P, Q):
        return [a+b for R, S in ((I, Z), (Z, I), (I, I), (I, P), (I, Q))
                for a, b in zip(R, S)]

    for P, Q, R, S, expected in [(X, Y, X, Y, 1), (X, Y, Y, X, 1),
                                 (Z, Z, Z, Z, 4), (X, Y, I, I, 0)]:
        assert _type_hom([2], [(0, 0, P, R), (0, 0, Q, S)]) == expected
        assert _type_hom([10, 4], [(0, 0, D, D), (1, 0, leaf(P, Q), leaf(R, S))]) == expected

    for q in range(2, 10):
        N = q+1
        A = interval(q, 2)
        assert all(A[i][j] for i, j in [(0, 1), (1, 2), (0, 2), (2*q, 1)])
        assert inertia(tits(digraph(3, [(0, 1), (1, 2)]), q)) == (2, 1, 0)
        path = digraph(N, [(i, i+1) for i in range(q)])
        assert inertia(tits(path)) == (N, 0, 0)
        for n in [N, 2*q+1]:
            cyc = digraph(n, [(i, (i+1) % n) for i in range(n)])
            C = cartan(cyc, q)
            assert inertia(add(C, tr(C))) == ((1, 0, q) if n == N else (n, 0, 0))
            assert inertia(tits(cyc)) == (n-1, 0, 1)
            w = [Fraction(1, n)]*n
            check_game(cyc, q, w, w, Fraction(N, n))

        B = digraph(N+1, [(i, (i+1) % N) for i in range(N)] + [(N, 0), (N, 1)])
        C = cartan(B, q)
        assert max(map(max, add(C, tr(C)))) == 2 and inertia(add(C, tr(C))) == (2, 1, N-2)
        w = [Fraction(1, N)]*N + [0]
        check_game(B, q, w, w, 1)

        # The lifted length-q bypass starts here at its first interior vertex.
        L = 4*N + 1
        line = [(i+1, i) if i % N == q-1 else (i, i+1) for i in range(L-1)]
        edges = line + [(L+j, j*N) for j in range(5)]
        x = [2]*L + [1]*5
        y = x[:]
        for _ in range(N):
            z = [0]*len(x)
            for i, j in edges:
                z[i] += y[j]
            y = z
        assert not any(y)
        assert sum(a*a for a in x) - sum(x[i]*x[j] for i, j in edges) + sum(a*b for a, b in zip(x, y)) == -1


def hall_gaussian(h, r, p):
    if not 0 <= r <= h:
        return 0
    z = 1
    for j in range(1, r + 1):
        z = z * (p ** (h - r + j) - 1) // (p ** j - 1)
    return z


def hall_star(A, q, N, K, p):
    """Projection strata, with subspace-lattice inversion on the source."""
    n = len(A)
    M = [[int(i == j) + q * A[i][j] for j in range(n)] for i in range(n)]
    cols = list(zip(*M))
    h = [max(N + K, N * sum(col)) for col in cols]
    count = components = 0
    for b in product(range(N + 1), repeat=n):
        if sum(b) < N:
            continue
        c = [sum(x * y for x, y in zip(b, col)) for col in cols]
        if max(c) > K:
            continue
        components += 1
        source = 0
        for r in product(*(range(u + 1) for u in b)):
            term = hall_gaussian(sum(r), N, p)
            for u, v in zip(b, r):
                d = u - v
                term *= hall_gaussian(u, v, p) * (-1) ** d * p ** (d * (d - 1) // 2)
            source += term
        assert source > 0
        source *= math.prod(hall_gaussian(N, u, p) for u in b)
        count += source * math.prod(hall_gaussian(v - s, K - s, p) for v, s in zip(h, c))
    return count, components


def hall_planes(h, r):
    """Binary RREF bases encoded by integer rows."""
    for piv in combinations(range(h), r):
        free = [(i, j) for i, u in enumerate(piv) for j in range(u + 1, h) if j not in piv]
        for bits in product(range(2), repeat=len(free)):
            rows = [1 << u for u in piv]
            for bit, (i, j) in zip(bits, free):
                rows[i] |= bit << j
            yield rows


def hall_binary(A, q, N, K):
    """Test arrow images against actual target subspaces, independently of ranks."""
    targets = []
    for j in range(len(A)):
        copies = [j] + [i for i, row in enumerate(A) if row[j] for _ in range(q)]
        planes = []
        for basis in hall_planes(max(N + K, N * len(copies)), K):
            space = {0}
            for v in basis:
                space |= {s ^ v for s in space}
            planes.append(space)
        targets.append((copies, planes))
    total = 0
    for W in hall_planes(N * len(A), N):
        choices = 1
        for copies, planes in targets:
            images = {((w >> (N * i)) & ((1 << N) - 1)) << (N * a)
                      for w in W for a, i in enumerate(copies)}
            choices *= sum(images <= space for space in planes)
        total += choices
    return total


def thin_partition_count(A, p):
    """Möbius inversion over set partitions, with blocks ordered by first vertex."""
    n = len(A)

    def visit(j, blocks, edges):
        if j == n:
            k = len(blocks)
            return (-1)**(k - 1) * math.factorial(k - 1) * p**edges
        result = visit(j + 1, blocks + [[j]], edges)
        for block in blocks:
            internal = sum(A[i][j] + A[j][i] for i in block)
            block.append(j)
            result += visit(j + 1, blocks, edges + internal)
            block.pop()
        return result

    count, rem = divmod(visit(0, [], 0), (p - 1)**(n - 1))
    assert rem == 0
    return count


def check_serial():
    # For chains of length <= N every vertex occurs at most once. A nonzero
    # map is unique up to scalar when its image is the corresponding suffix.
    for N in range(3, 11):
        def hom(a, b):
            i, r = a
            j, s = b
            shift = (i - j) % N
            return int(shift < s and r >= s - shift)

        chains = list(product(range(N), range(1, N + 1)))
        for length in range(1, N):
            end, start = (0, length), (1, length)
            middle = [(0, length + 1), (1, length - 1)]
            for x in chains:
                # Right and left Hom exactness with the one-dimensional
                # simple functor at the corresponding end of an AR sequence.
                assert sum(hom(x, y) for y in middle) == hom(x, start) + hom(x, end) - int(x == end)
                assert sum(hom(y, x) for y in middle) == hom(start, x) + hom(end, x) - int(x == start)
        for length in range(1, N + 1):
            flags = [bits for bits in product(range(2), repeat=length)
                     if all(x <= y for x, y in zip(bits, bits[1:]))]
            assert sorted(map(sum, flags)) == list(range(length + 1))
    print("Serial Hall flags and almost split Hom identities passed")


def hall_thin(A, q, p):
    """Compare support sums against field assignments, gauge orbits and Hall flags."""
    n = len(A)
    arcs = [(i, j) for i, row in enumerate(A) for j, a in enumerate(row) if a]
    expected = [0] * 4  # ordinary points, absolute indecomposables, then bound analogues
    for bits in product(range(2), repeat=len(arcs)):
        E = [a for a, b in zip(arcs, bits) if b]
        reached = {0}
        ends = set(range(n))
        for _ in range(n):
            reached |= {v for i, j in E if i in reached or j in reached for v in (i, j)}
        for _ in range(q + 1):
            ends = {j for i, j in E if i in ends}
        for offset in ([0] if ends else [0, 2]):
            expected[offset] += (p - 1) ** len(E)
            if len(reached) == n:
                expected[offset + 1] += (p - 1) ** (len(E) - n + 1)
    # A nontrivial idempotent is exactly a nonconstant binary endomorphism.
    cuts = [[k for k, (i, j) in enumerate(arcs) if b[i] != b[j]]
            for b in product(range(2), repeat=n) if b[0] and not all(b)]
    gauge = set()
    for tail in product(range(1, p), repeat=n - 1):
        g = (1,) + tail
        gauge.add(tuple(g[j] * pow(g[i], -1, p) % p for i, j in arcs))
    actual, seen, flags, hall_sum = [0] * 4, set(), 0, 0
    for x in product(range(p), repeat=len(arcs)):
        if x in seen:
            continue
        orbit = {tuple(a * b % p for a, b in zip(x, g)) for g in gauge}
        seen.update(orbit)
        brick = all(any(x[k] for k in cut) for cut in cuts)
        # Evaluate all products of q+1 composable scalar maps.
        def survives(i, length):
            return length == 0 or any(a and u == i and survives(v, length - 1)
                                      for a, (u, v) in zip(x, arcs))
        bound = not any(survives(i, q + 1) for i in range(n))
        actual[0] += len(orbit)
        actual[1] += int(brick)
        if bound:
            actual[2] += len(orbit)
            actual[3] += int(brick)
            # Submodule on odd vertices and quotient on even vertices, both semisimple.
            if all(not a or (i % 2 == 0 and j % 2) for a, (i, j) in zip(x, arcs)):
                flags += len(orbit)
                hall_sum += 1
    assert actual == expected
    assert actual[1] == thin_partition_count(A, p)
    cross = [(i, j) for i, j in arcs if i % 2 == 0 and j % 2]
    assert flags == p ** len(cross)
    # Sum the unweighted Hall constants over isomorphism classes via cycle ranks.
    total = 0
    for bits in product(range(2), repeat=len(cross)):
        label = list(range(n))
        for (i, j), bit in zip(cross, bits):
            if bit:
                label = [label[i] if u == label[j] else u for u in label]
        total += (p - 1) ** (sum(bits) - n + len(set(label)))
    assert hall_sum == total


def check_hall():
    empty = [[0, 0], [0, 0]]
    edge = [[0, 1], [0, 0]]
    for A, q, N, K in [(empty, 2, 2, 2), (edge, 2, 2, 3), (edge, 3, 1, 2)]:
        assert hall_star(A, q, N, K, 2)[0] == hall_binary(A, q, N, K)
    tests = 0
    for q in range(2, 7):
        B = interval(q, 1)
        if (q + 2) ** (q + 1) <= 10000:
            assert hall_star(B, q, 1, q, 2)[0] == hall_binary(B, q, 1, q)
            for p in (2, 3):
                n = len(B)
                assert hall_star(B, q, n, n, p) == (hall_gaussian(n, 1, p) ** n, 1)
                assert hall_star(B, q, n - 1, n - 1, p) == (0, 0)
        D = substitute(B, [edge] + [[[0]]] * q)
        for A in (B, D, interval(q, 2)):
            for p in (2, 3, 5):
                if p ** sum(map(sum, A)) <= 7000:
                    hall_thin(A, q, p)
                    tests += 1
    print("Hall, thin orbit and partition counts passed on", tests, "instances")


def schofield(A, e, f):
    """Does e occur generically in e+f? Exact polynomial test for small inputs.

    Evaluate the Hom differential on a degree-bounding integer grid. Each
    maximal minor has degree at most the row count in each scalar parameter.
    """
    n = len(A)
    arrows = [(i, j) for i, row in enumerate(A) for j, a in enumerate(row) if a]
    cols = [(i, a, b) for i in range(n) for a in range(f[i]) for b in range(e[i])]
    rows = sum(e[i] * f[j] for i, j in arrows)
    if rows == 0 or rows > len(cols):
        return not rows
    size = sum(e[i] * e[j] + f[i] * f[j] for i, j in arrows if e[i] * f[j])
    for values in product(range(rows + 1), repeat=size):
        vals = iter(values)
        mat = []
        for i, j in arrows:
            if not e[i] * f[j]:
                continue
            X = [[next(vals) for _ in range(e[i])] for _ in range(e[j])]
            Y = [[next(vals) for _ in range(f[i])] for _ in range(f[j])]
            for a in range(f[j]):
                for b in range(e[i]):
                    mat.append([(X[v][b] if k == j and u == a else 0)
                                - (Y[a][u] if k == i and v == b else 0)
                                for k, u, v in cols])
        if rank(mat) == rows:
            return True
    return False


def king_matrix(M, b, r):
    """Integer flow in the determinant at the framed star with source blocks of size 1."""
    n = len(M)
    # Target copy k contains one slot for each (i,j,a).
    slots = [(j, k, i, a) for j, col in enumerate(tr(M)) for k in range(b[j])
             for i in range(n) for a in range(col[i])]
    dim = len(slots)
    H = zeros(dim)
    extra = n * r
    for i in range(n):
        usable = [s for s, item in enumerate(slots) if item[2] == i]
        if len(usable) < r:
            # Generated subrepresentation of one coordinate destabilizes.
            assert r - sum(M[i][j] * b[j] for j in range(n)) > 0
            return False
        for k, s in enumerate(usable):
            if k < r:
                H[s][n * k + i] = 1
            else:
                H[s][extra] = 1
                extra += 1
    assert extra == dim and abs(det(H)) == 1
    return True


def check_king():
    count = 0
    for q in range(2, 8):
        A = interval(q, 1)
        n = len(A)
        M = add(eye(n), scale(q, A))
        for b in [[1] * n, list(range(n)), [0] * q + [1]]:
            t = min(mv(M, b))
            for r in {0, t, t + 1}:
                stable = king_matrix(M, b, r)
                # All coordinate projections of subspaces. The direct sum
                # maximizes the dimension at fixed projected support.
                assert stable == all(sum((r - v) * h for h, v in zip(mask, mv(M, b))) <= 0
                                     for mask in product(range(2), repeat=n))
        flow = list(range(1, n + 1))
        theta = [flow[i] - flow[i - 1] for i in range(n)]
        for G in (A, [a[:] for a in A[:-1]] + [[0] * n]):
            for e in product(range(2), repeat=n):
                sub = schofield(G, e, [1 - a for a in e])
                closed = all(not e[i] or not x or e[j] for i, row in enumerate(G)
                             for j, x in enumerate(row))
                assert sub == closed
                if sub and G == A:
                    assert sum(x * y for x, y in zip(theta, e)) <= 0
                count += 1
        # Strict determinant failure beyond the value on a tight regular graph.
        law = [Fraction(1, n)] * n
        check_game(A, q, law, law, 1)
    arrow = [[0, 1], [0, 0]]
    for a, b in [(2, 2), (2, 1), (1, 2), (3, 2)]:
        for u, v in product(range(a + 1), range(b + 1)):
            assert schofield(arrow, [u, v], [a - u, b - v]) == (u <= v + max(a - b, 0))
            count += 1
    print("King determinants, flows and", count, "generic subdimension tests passed")


def layered_points(A, q, dims, p):
    """Unique radical filtrations and surjective adjacent maps."""
    def splits(d, k):
        if k == 1:
            yield (d,)
        else:
            for s in range(d + 1):
                for rest in splits(d - s, k - 1):
                    yield (s,) + rest
    total = 0
    for layers in product(*(splits(d, q + 1) for d in dims)):
        count = 1
        for j, seq in enumerate(layers):
            for l, size in enumerate(seq):
                count *= hall_gaussian(sum(seq[l:]), size, p)
                if l:
                    h = sum(a * L[l - 1] for a, L in zip(tr(A)[j], layers))
                    if size > h:
                        count = 0
                        break
                    count *= math.prod(p ** h - p ** i for i in range(size))
                    count *= p ** (h * sum(seq[l + 1:]))
            if not count:
                break
        total += count
    return total


def check_layers():
    for q in range(2, 7):
        for p in (2, 3):
            A = [[0, 1], [0, 0]]
            assert layered_points(A, q, [2, 3], p) == p ** 6
            # A block of dimension two on the N-cycle. Its two incident maps
            # compose in one rotation as an outer product. All scalar edges
            # and both maps nonzero is precisely the forbidden event.
            if (q + 1) ** q <= 1000:
                D = interval(q, 1)
                expected = p ** (q + 3) - (p - 1) ** (q - 1) * (p * p - 1) ** 2
                assert layered_points(D, q, [2] + [1] * q, p) == expected
    print("Radical-layer counts passed")


def check_cartan_bound():
    # Verify the completed-square bound and the exact walk identity.
    for q in range(2, 13):
        N = q + 1
        gap = Fraction(2 * (q - 1) ** 2, q * q * (3 * q - 2))
        for i in range(101):
            m = Fraction(i, 100)
            cost = (q - 1) * (1 - m) + Fraction(q, q - 1) * m*m + Fraction(q - 1, q*q)
            assert cost >= 1 + gap
        for d in (1, 2):
            A = interval(q, d)
            n = len(A)
            C = cartan(A, q)
            w = [Fraction(1, n)] * n
            check_game(A, q, w, w, 1)
            assert N * Fraction(sum(map(sum, C)), n*n) == (
                sum(d ** j for j in range(q)) + Fraction(q + d ** q, n))
            assert (max(map(max, add(C, tr(C)))) <= 2) == (d == 1)
            assert dimensions(A, q) == (N, None, 0)
    print("Cartan gap, equality and dimension checks passed")


def check_second_pair():
    patterns = ["012", "012", "034", "145", "256", "346", "356"]
    T = zeros(15)
    for i, pattern in enumerate(patterns):
        for j in pattern:
            T[i][7 + int(j)] = 1
    assert len(set(patterns)) < 7
    assert len({tuple(col) for col in tr(T)[7:14]}) == 7
    plus, minus = [row[:] for row in T], [row[:] for row in T]
    for i in range(14):
        plus[i][14] = minus[14][i] = 1
    for H in (plus, minus):
        assert [sum(map(sum, P)) for P in powers(H, 3)] == [15, 35, 21, 0]
    # Seven times the orthogonal projection onto the three constant spaces.
    P = [[int(i // 7 == j // 7) * (7 if i == 14 else 1)
          for j in range(15)] for i in range(15)]
    swap = list(range(7, 14)) + list(range(7)) + [14]
    alt = [[plus[j][i] for j in swap] for i in swap]
    assert mul(P, P) == scale(7, P)
    for H in (plus, minus, alt):
        assert mul(P, H) == mul(H, P)
    assert mul(P, alt) == mul(P, minus)
    assert mul(add(scale(7, eye(15)), P, -1), add(plus, minus, -1)) == zeros(15)
    for q in range(2, 9):
        d = next(j for j in range(1, q) if math.gcd(j + 1, q - 1) == 1)
        B = interval(q, d)
        n = len(B)
        assert B == [[B[-j % n][-i % n] for j in range(n)] for i in range(n)]
        A, D = (substitute(B, [H] * n) for H in (plus, minus))
        a = ([0] * 14 + [Fraction(1, n)]) * n
        b = ([0] * 7 + [Fraction(1, 7 * n)] * 7 + [0]) * n
        check_game(A, q, a, a, 1)
        check_game(D, q, b, b, Fraction(7*q*d + 1, 7*n))
        assert sorted(map(sum, A)) != sorted(map(sum, D))
        for G, duplicate in [(tr(A), False), (D, True)]:
            F = [tuple(row) for row in G if sum(row) == 15*d + 3]
            assert len(F) == 7*n and (len(set(F)) < len(F)) == duplicate
        if n <= 7:
            assert qfree(A, q) and qfree(D, q)
            C, E = cartan(A, q), cartan(D, q)
            assert det(C) == det(E) != 0
            if n <= 3:
                assert coxpoly(C) == coxpoly(E) and charpoly(C) == charpoly(E)
                assert charpoly(mul(C, tr(C))) == charpoly(mul(E, tr(E)))
    print("Non-opposite equality/slack pairs and reducing subspaces passed")


def check_canonical():
    # Gauge the tree maps to identity. The cotree endomorphism equations
    # distinguish multiplicity, distinct one-dimensional factors and bricks.
    for r in range(1, 5):
        X = [[(i + 1)*int(i == j) for j in range(r)] for i in range(r)]
        Y = add(eye(r), [[1]*r for _ in range(r)])
        assert det(X)*det(Y)
        assert _type_hom([r], []) == r*r
        assert _type_hom([r], [(0, 0, X, X)]) == r
        assert _type_hom([r], [(0, 0, X, X), (0, 0, Y, Y)]) == 1
    print("Generic constant-dimension centralizers passed")


def solve_game(A, q):
    """Packing LP by Bland pivots. Slack reduced costs give the dual solution."""
    n = len(A)
    M = add(eye(n), scale(q, A))
    rows = [list(map(Fraction, a + e + [1])) for a, e in zip(tr(M), eye(n))]
    obj = list(map(Fraction, [-1] * n + [0] * (n + 1)))
    basis = list(range(n, 2 * n))
    while True:
        j = next((j for j in range(2 * n) if obj[j] < 0), None)
        if j is None:
            break
        _, _, i = min((r[-1] / r[j], basis[i], i)
                      for i, r in enumerate(rows) if r[j] > 0)
        basis[i] = j
        pivot = [a / rows[i][j] for a in rows[i]]
        rows[i] = pivot
        for k, r in enumerate(rows + [obj]):
            if k != i and r[j]:
                r[:] = [x - r[j] * y for x, y in zip(r, pivot)]
    value = 1 / obj[-1]
    p = [0] * n
    for k, r in zip(basis, rows):
        if k < n:
            p[k] = value * r[-1]
    w = [value * z for z in obj[n:-1]]
    check_game(A, q, w, p, value)
    return value, w


def extra_leaf(A, q):
    pred = [{i for i, a in enumerate(row) if a} for row in tr(A)]
    succ = [{i for i, a in enumerate(row) if a} for row in A]

    def visit(path):
        if len(path) > 2 and path[-1] in succ[path[0]] and pred[path[1]].difference(path):
            return True
        return len(path) <= q and any(visit(path + [j]) for j in succ[path[-1]])

    return any(visit([i]) for i in range(len(A)))


def check_ch_classes():
    tested = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for signs in product(range(3), repeat=len(pairs)):
            A = zeros(n)
            for (i, j), sign in zip(pairs, signs):
                if sign:
                    A[i][j], A[j][i] = int(sign == 1), int(sign == 2)
            G = add(scale(2, eye(n)), add(A, tr(A)), -1)
            proper = all(inertia([[x for j, x in enumerate(row) if j != k]
                                  for i, row in enumerate(G) if i != k])[1] == 0
                         for k in range(n))
            for q in range(2, n + 2):
                if not qfree(A, q):
                    continue
                tested += 1
                C = cartan(A, q)
                excess = max(sum(max(0, z - 2) for z in row) for row in add(C, tr(C)))
                small = 2 * (q + 1) * excess <= q * (q - 1)
                no_leaf = not extra_leaf(A, q)
                v, w = solve_game(A, q)
                assert v <= 1
                if v == 1 and (proper or small or no_leaf):
                    S = [i for i, a in enumerate(w) if a]
                    assert all(w[i] * len(S) == 1 for i in S)
                    if len(S) == 1:
                        assert sum(tr(A)[S[0]]) == n - 1
                    else:
                        assert len(S) == q + 1
                        assert all(sum(A[i][j] for j in S) == 1 for i in S)
                        assert not no_leaf or n == len(S)
                        assert all(sum(A[i][j] for j in S) >= 2 for i in range(n) if i not in S)
    for q in range(2, 10):
        B = zeros(5)
        for i in range(1, 4):
            B[0][i] = B[i][4] = 1
        C = cartan(B, q)
        assert max(sum(max(0, z - 2) for z in row) for row in add(C, tr(C))) == 1
        assert solve_game(B, q)[0] <= 1 and not extra_leaf(B, q)
        assert extra_leaf(interval(q, 2), q)
        assert not extra_leaf(interval(q, 1), q)
    print("Exact LP and equality support checks passed on", tested, "oriented instances")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check_substitution()
    check_coxeter()
    check_type()
    print("Tits inertia, wild embedding, cover and cycle tests passed")
    check_king()
    check_hall()
    check_layers()
    check_serial()
    check_cartan_bound()
    check_ch_classes()
    check_canonical()
    check_blindness()
    check_second_pair()
    print("DATG 36 exact checks passed.")
