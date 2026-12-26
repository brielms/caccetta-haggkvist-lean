#!/usr/bin/env python3
"""Exact finite checks for DATG 14, Python standard library only.

Run with -u -B -W error. No tables, external data, network or randomness.
All algebra is over Z or Q. Analytic and universal proofs are in report.md.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod
import resource


def require(test, *where):
    if not test:
        raise AssertionError(where)


def zeros(n, m=None):
    return [[0] * (n if m is None else m) for _ in range(n)]


def eye(n):
    a = zeros(n)
    for i in range(n):
        a[i][i] = 1
    return a


def transpose(a):
    return [list(row) for row in zip(*a)]


def add(a, b, c=1):
    return [[x + c*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def pencil(a, z=1):
    return add(eye(len(a)), a, -z)


def mm(a, b):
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


def power(a, k):
    b = eye(len(a))
    while k:
        if k & 1:
            b = mm(b, a)
        k //= 2
        if k:
            a = mm(a, a)
    return b


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def determinant(a):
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
                require(rem == 0, "Bareiss")
            r[k] = 0
        last = row[k]
    return sign*a[-1][-1]


def inverse(a):
    n = len(a)
    b = [list(map(F, u+v)) for u, v in zip(a, eye(n))]
    for k in range(n):
        i = next(i for i in range(k, n) if b[i][k])
        b[i], b[k] = b[k], b[i]
        b[k] = [x/b[k][k] for x in b[k]]
        for j in range(n):
            if j != k and b[j][k]:
                b[j] = [x-b[j][k]*y for x, y in zip(b[j], b[k])]
    return [row[n:] for row in b]


def smith(a):
    """Full Smith diagonal, including units and zeros, for a rectangle.

    Euclidean row/column operations first diagonalize without imposing
    divisibility. Compare-exchange (gcd,lcm) sorts every prime valuation.
    For a nonsingular square input we may work modulo |det|, which
    annihilates the cokernel. Use centered representatives to limit growth.
    """
    a = [r[:] for r in a]
    n, m = len(a), len(a[0])
    mod = abs(determinant(a)) if n == m else 0

    def small(x):
        return (x + mod//2) % mod - mod//2 if mod else x

    diag = []
    for k in range(min(n, m)):
        if abs(a[k][k]) != 1:
            p = min(((abs(a[i][j]), i, j) for i in range(k, n)
                     for j in range(k, m) if a[i][j]), default=None)
            if p is None:
                break
            _, i, j = p
            a[k], a[i] = a[i], a[k]
            for r in a:
                r[k], r[j] = r[j], r[k]
        while True:
            for i in range(k+1, n):
                if a[i][k]:
                    t = a[i][k] // a[k][k]
                    a[i] = [small(x-t*y) for x, y in zip(a[i], a[k])]
                    if a[i][k]:
                        a[k], a[i] = a[i], a[k]
                        break
            else:
                for j in range(k+1, m):
                    if a[k][j]:
                        t = a[k][j] // a[k][k]
                        for r in a:
                            r[j] = small(r[j]-t*r[k])
                        if a[k][j]:
                            for r in a:
                                r[k], r[j] = r[j], r[k]
                            break
                else:
                    break
        diag.append(abs(a[k][k]))
    if mod:
        diag = [gcd(x, mod) for x in diag] + [mod]*(n-len(diag))
    for i in range(1, len(diag)):
        for j in range(i, 0, -1):
            x, y = diag[j-1:j+1]
            g = gcd(x, y)
            diag[j-1:j+1] = g, (x//g)*y
    return diag + [0]*(min(n, m)-len(diag))


def groups(a):
    """Nonunit torsion factors, K0 free rank, K1 rank."""
    diag = smith(a)
    rank = sum(x != 0 for x in diag)
    return [x for x in diag if x > 1], len(a)-rank, len(a[0])-rank


def test_smith():
    cases = [zeros(4, 0), zeros(3, 4), [[6, 0], [0, 10]],
             [[4, 6, 2], [8, 12, 4], [6, -6, 8], [2, 1, 1]]]
    for n in range(2, 6):
        for m in range(1, 6):
            cases.append([[((13*i*j+3*i-7*j+n) % 17)-8 for j in range(m)]
                          for i in range(n)])
    for a in cases:
        n, m = len(a), len(a[0])
        diag = smith(a)
        for k in range(1, min(m, n)+1):
            g = 0
            for u in combinations(range(n), k):
                for v in combinations(range(m), k):
                    g = gcd(g, determinant([[a[i][j] for j in v] for i in u]))
            require(g == prod(diag[:k]), "minors", a, k)
    print("Smith calibration:", len(cases), "matrices against every minor size")


def interval(n, d):
    return [[int(1 <= (j-i) % n <= d) for j in range(n)] for i in range(n)]


def substitute(b, cells):
    lab = [(i, x) for i, h in enumerate(cells) for x in range(len(h))]
    return [[cells[i][x][y] if i == j else b[i][j] for j, y in lab]
            for i, x in lab]


def companion(low):
    # Multiplication by X modulo X^k + sum low_i X^i.
    k = len(low)
    c = zeros(k)
    for i, v in enumerate(low):
        c[i][-1] = -v
        if i:
            c[i][i-1] = 1
    return c


def two_rank(n, k):
    return gcd(n, k) - int((n & -n) >= (k & -k))


def check_interval(n, d, q=None):
    a = interval(n, d)
    mat = transpose(pencil(a))
    diag = smith(mat)
    c = companion([-1]*d)
    require(diag == [1]*(n-d)+smith(pencil(power(c, n))), "companion", n, d)
    require(sum(x % 2 == 0 for x in diag) == two_rank(n, d+1), "2-rank", n, d)
    require(diag.count(0) == int(d == 1), "rank", n, d)
    require(determinant(mat) == -prod(diag), "det", n, d)
    if q is None:
        return
    z = companion([-2, 1]+[0]*(q-2))
    y = add([[2*x for x in r] for r in eye(q)], z, -1)
    f = eye(q)
    for _ in range(d):
        f = add(mm(y, f), eye(q), -1)
    require(diag == [1]*(n-q)+smith(f), "q presentation", q, d)
    r = companion([2]+[1]*(q-2))
    require((q+1)*prod(diag) == (d-1)*abs(determinant(pencil(power(r, n)))),
            "tight resultant", q, d)
    step = power(interval(n, 1), d)
    s, u = zeros(n), eye(n)
    for _ in range(q):
        s, u = add(s, u), mm(u, step)
    require(mm(a, s) == [[int(i != j) for j in range(n)] for i in range(n)],
            "bulk reciprocal", q, d)
    h, u = zeros(n), eye(n)
    for j in range(q-1):
        h, u = add(h, u, q-1-j), mm(u, step)
    require(abs(determinant(pencil(a, -q)))*comb(q, 2) == n*n*abs(determinant(h)),
            "score determinant", q, d)


def test_intervals():
    for n in range(2, 16):
        for d in range(1, n):
            check_interval(n, d)
    pairs = [(q, d) for q in range(2, 11) for d in (1, 2, 3, 5, 7)]
    for q, d in pairs:
        check_interval(q*d+1, d, q)
    print("Intervals: 105 general,", len(pairs), "tight; both reduced presentations")


def cycle_smith(q, t):
    s, m = q+1, q*t+1
    a = two_rank(m, t+1) if s % 4 == 2 else 0
    return [2]*a + [s*s//2]*a + [s*s]*(m-1-a) + [s*s*t]


def test_modules():
    pairs = [(q, t) for q in range(2, 9) for t in (1, 2, 3)] + [(5, 7), (9, 1)]
    for q, t in pairs:
        s, m = q+1, q*t+1
        b = interval(m, t)
        a = substitute(b, [interval(s, 1)]*m)
        expected = cycle_smith(q, t)
        diag = smith(transpose(pencil(a)))
        require(diag == [1]*(m*s-len(expected))+expected, "cycle Smith", q, t)
        require(prod(diag) == t*s**(2*m), "cycle order", q, t)
        if m*s <= 80:
            require(abs(determinant(pencil(a))) == prod(diag), "cycle det", q, t)
        y = add(eye(m), b, comb(s, 2))
        reduced = [[s*x for x in u]+[-x for x in v] for u, v in zip(eye(m), y)]
        reduced += [[0]*m+[s*x for x in row] for row in b]
        require(groups(reduced) == (expected, 0, 0), "cycle reduction", q, t)
        require(set(map(sum, a)) == set(map(sum, transpose(a))) == {1+s*t})
        require(s*m == 1+q*(1+s*t))
    print("Cycle modules:", len(pairs), "full Smith comparisons; largest size",
          max((q*t+1)*(q+1) for q, t in pairs))


def poly(a):
    """Ascending coefficients of det(I-zA), via Newton identities."""
    n = len(a)
    c, traces, p = [1], [], eye(n)
    for k in range(1, n+1):
        p = mm(p, a)
        traces.append(tr(p))
        x, r = divmod(-sum(x*y for x, y in zip(reversed(c), traces)), k)
        require(r == 0, "Newton")
        c.append(x)
    return c


def partition(a):
    # det(I-z(A+J))=D-zC, Z=C/D. No cancellation at poles required.
    d = poly(a)
    f = poly([[x+1 for x in r] for r in a])
    return d, [x-y for x, y in zip(d[1:], f[1:])]


def evaluate(p, z):
    v = 0
    for x in reversed(p):
        v = v*z+x
    return v


def graph_map(a):
    return [[v for v, row in zip(r, a) if any(row)] for r in transpose(pencil(a))]


def test_substitutions():
    cycle = interval(5, 1)
    path = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
    cases = [(path, [cycle, path, zeros(2)]),
             (interval(3, 1), [cycle, path, interval(4, 2)]),
             (zeros(3), [path, cycle, zeros(1)]),
             (interval(3, 2), [zeros(2), cycle, zeros(1)]),
             (interval(6, 1), [interval(2, 1)]*6),
             ([[0, 1], [0, 0]], [zeros(2), interval(5, 1)])]
    for b, cells in cases:
        a = substitute(b, cells)
        n, m = len(a), len(b)
        u = [eye(m)[i] for i, h in enumerate(cells) for _ in h]
        h = substitute(zeros(m), cells)
        reg = [j for j, r in enumerate(a) if any(r)]
        lhs = [[r[j] for j in reg] for r in transpose(pencil(h))]
        right = mm(u, transpose(b))
        border = [x+y for x, y in zip(lhs, right)]
        border += [[row[j] for j in reg]+v for row, v in zip(transpose(u), eye(m))]
        require(groups(graph_map(a)) == groups(border), "border")
        d, c = partition(a)
        local = [partition(cell) for cell in cells]
        # Degree <= n. Test both cleared polynomials, even at local poles.
        for z in range(n+1):
            ds, cs = zip(*[(evaluate(g, z), evaluate(f, z)) for g, f in local])
            t = [[ds[i]*int(i == j)-z*cs[i]*b[i][j] for j in range(m)]
                 for i in range(m)]
            dt = determinant(t)
            require(dt == evaluate(d, z) == determinant(pencil(a, z)), "D")
            require(determinant([[x+y for x in row] for row, y in zip(t, cs)])-dt
                    == evaluate(c, z), "C")
        for z in [F(1, n+1), F(2, 3*n+1)]:
            w = inverse(pencil(a, z))
            require(sum(map(sum, w)) == evaluate(c, z)/evaluate(d, z), "Z")
            r = [inverse(pencil(cell, z)) for cell in cells]
            l = [sum(map(sum, x)) for x in r]
            transfer = inverse(pencil([[l[i]*x for x in row]
                                       for i, row in enumerate(b)], z))
            for j, col in enumerate(transpose(w)):
                defect = eye(n)[j]
                mass = sum((mv(x, v) for x, v in zip(r, split(defect, cells))), [])
                totals = mv(transfer, mv(transpose(u), mass))
                force = mv(b, totals)
                lifted = sum((mv(x, [v+z*y for v in vs]) for x, vs, y
                              in zip(r, split(defect, cells), force)), [])
                require(lifted == col and min(col) >= 0, "KMS column")
                law = [v/sum(col) for v in col]
                require(mv(pencil(a, z), law) == [v/sum(col) for v in defect])
    require(groups(graph_map(zeros(4))) == ([], 4, 0), "sinks")
    print("Substitution:", len(cases), "bordered groups, polynomial D,C and all KMS rays")


def split(v, cells):
    k = 0
    for h in cells:
        yield v[k:k+len(h)]
        k += len(h)


def game(a, q, p, w, value):
    require(sum(p) == sum(w) == 1 and min(p+w) >= 0)
    m = pencil(a, -q)
    require(max(mv(transpose(m), p)) == min(mv(m, w)) == value, "saddle")


def qfree(a, q):
    b = eye(len(a))
    for _ in range(q):
        b = mm(b, a)
        if tr(b):
            return False
    return True


def test_kms():
    # Critical/reducible example. An extra edge into a critical cycle
    # makes the latter contribute to the upstream transient coordinates.
    a = substitute([[0, 1, 1], [0, 0, 0], [0, 0, 0]],
                   [zeros(1), interval(6, 1), zeros(1)])
    for col, delta in [([6]+[1]*6+[0], [0]*8), ([1]+[0]*6+[1], [0]*7+[1])]:
        require(mv(pencil(a), col) == delta, "critical KMS")
    for q in range(2, 10):
        for a in [interval(2*q+1, 2),
                  substitute(interval(q+1, 1), [interval(q+1, 1)]*(q+1))]:
            n, d = len(a), sum(a[0])
            u = [F(1, n)]*n
            require(mv(pencil(a, F(1, d)), u) == [0]*n)
            game(a, q, u, u, 1)
            require(qfree(a, q) and not qfree(a, q+1))
            z = F(1, d+2)
            m = [x/(1-z*d) for x in u]
            require(mv(pencil(a, z), m) == u and sum(m)*n == F(n, 1-z*d))
            require(mv(pencil(a, -q), u) == [1]*n)
        # Non-symmetric, unequal row and column sums. Encode a probability
        # by normalized Toeplitz defects on the opposite graph.
        b = substitute(interval(q+1, 1), [zeros(2)]+[zeros(1)]*q)
        p = [F(i, comb(len(b)+1, 2)) for i in range(1, len(b)+1)]
        z = F(1, 5)
        r = inverse(pencil(transpose(b), z))
        m = mv(r, p)
        m = [x/sum(m) for x in m]
        eps = mv(pencil(transpose(b), z), m)
        require([x/sum(eps) for x in eps] == p)
        require(mv(pencil(transpose(b), -q), eps) ==
                [sum(eps)*x for x in mv(pencil(transpose(b), -q), p)])
    print("KMS: critical and finite defects, opposite graph, 16 regular saddles")


def test_layers():
    for h in range(2, 9):
        q, m = 2*h-1, h+2
        # Internal fibre shifts 0 or 1, with a mandatory extra shift on wrap.
        labels = [(i, j) for i in range(h) for j in range(m) for _ in
                  range(1+int(j == 0 and i % 2 == 0))]
        a = [[int(k == (i+1) % h and (l-j-int(i == h-1)) % m in (0, 1))
              for k, l in labels] for i, j in labels]
        n = len(a)
        require(qfree(a, q) and not qfree(a, q+1))
        require(n >= 2*h*min(map(sum, a)))
        for f in (lambda i: 1, lambda i: 1+i*i, lambda i: 1+(i*31) % 13):
            w = list(map(f, range(n)))
            layers = [[t for t, (j, _) in enumerate(labels) if j == i] for i in range(h)]
            mass = [sum(w[t] for t in layer) for layer in layers]
            top = [max(w[t] for t in layer) for layer in layers]
            o = mv(a, w)
            c = min(mv(pencil(a, -q), w))
            alpha = [F(min(o[t] for t in layer), mass[(i+1) % h])
                     for i, layer in enumerate(layers)]
            for i in range(h):
                require(alpha[i]+alpha[i-1] <= 1)
                require(c <= top[i-1]+q*(mass[i]-top[i]))
            require(c < sum(w))
        # A primitive graph with a shortcut has a 2h-cycle retraction.
        b = [row+[int(i == 0)] for i, row in enumerate(interval(2*h, 1))]
        b.append([int(i in (1, 2)) for i in range(2*h+1)])
        require(qfree(b, q))
        p = [F(1, 2*h)]*(2*h)+[0]
        game(b, q, p, p, 1)
    print("Cyclic projections: 7 unequal layer families and 7 sharp retractions")


def test_blindness():
    for q in range(2, 11):
        for k, fan in [(q, [2, 2, 2]), (q+1, [3, 2]), (q+2, [4])]:
            a = [r+[0]*len(fan) for r in interval(k, 1)]
            a += [[int(j < t) for j in range(q+3)] for t in fan]
            d, c = partition(a)
            require(d == [1]+[0]*(k-1)+[-1]+[0]*len(fan))
            require(c == [q+3]+[q+6]*(k-1)+[3]+[0]*(len(fan)-1))
            require(groups(graph_map(a)) == ([], 1, 1))
            p = [F(1, k)]*k+[0]*len(fan)
            game(a, q, p, p, F(q+1, k))
            require(qfree(a, q) == (k > q))
        data = []
        for sizes in [[1, 5, 8]+[2]*(q-2), [2, 2, 10]+[2]*(q-2)]:
            a = substitute(interval(q+1, 1), [zeros(k) for k in sizes])
            n, b = len(a), prod(sizes)
            require(groups(graph_map(a)) == ([b-1], 0, 0))
            # Killing the unit leaves the zero group.
            require(groups([row+[1] for row in graph_map(a)]) == ([], 0, 1))
            require(poly(a) == [1]+[0]*q+[-b]+[0]*(n-q-1))
            g = add([[F(x, s) for x in r] for r, s in zip(eye(q+1), sizes)],
                    interval(q+1, 1), q)
            r = inverse(g)
            x, y = list(map(sum, r)), list(map(sum, transpose(r)))
            h = sum(x)
            w, p = [[v/(s*h) for v, s in zip(vec, sizes) for _ in range(s)]
                    for vec in (x, y)]
            game(a, q, p, w, 1/h)
            data.append((n, b, min(map(sum, a)), sum(map(sum, a)), h))
        u, v = data
        require(u[:2] == v[:2] and (u[2], v[2]) == (1, 2) and u[4] < v[4])
        require(u[3]-v[3] == (9 if q == 2 else 15), "edges", u, v)
    print("Blindness: 9 algebra/partition triples and 9 strong cospectral pairs")


def word_trace(a, word):
    b, c = eye(len(a)), transpose(a)
    for star in word:
        b = mm(b, c if star else a)
    return tr(b)


def test_words():
    # T = sqrt(W) A sqrt(W) traces can be evaluated with integer vertex
    # weights on the right of each factor, then divided by total mass^m.
    q = 7
    a = substitute(interval(q+1, 1), [zeros(2), zeros(3)]+[zeros(1)]*(q-1))
    n = len(a)
    w = [1+(i*7) % 11 for i in range(n)]
    ops = [[[v*t for v, t in zip(row, w)] for row in b] for b in (a, transpose(a))]
    require(qfree(a, q))
    count = 0
    for m in range(2, q+1):
        ext = {}
        for order in permutations(range(m)):
            word = tuple(int(order[i] > order[(i+1) % m]) for i in range(m))
            ext[word] = ext.get(word, 0)+1
        for word in product(range(2), repeat=m):
            val = eye(n)
            for letter in word:
                val = mm(val, ops[letter])
            x = F(tr(val), sum(w)**m)
            bound = F(ext.get(word, 0), factorial(m))
            require(0 <= x <= bound, "word", word)
            require(F(word_trace(a, word), n**m) <= bound)
            if m % 2 == 0 and word == (1,)*(m//2)+(0,)*(m//2):
                require(ext[word] == comb(m-2, m//2-1))
            count += 1
    # A nilpotent shift: balanced-word trace equals n minus the range.
    j = interval(17, 1)
    j[-1][0] = 0
    for word in product(range(2), repeat=8):
        levels = [0]
        for star in word:
            levels.append(levels[-1]+1-2*star)
        expected = 0 if levels[-1] else 17-max(levels)+min(levels)
        require(word_trace(j, word) == expected)
    print("Mixed moments:", count, "weighted/uniform words and 256 path words")


def test_determinants():
    for q in range(2, 10):
        l = q+1
        for d in (1, 2, 3):
            n = q*d+1
            a = interval(n, d)
            # A/d is a contraction. Clear both fractional powers exactly.
            for r in (F(1, 3), F(2, 3), F(-1, 2)):
                z = r/d
                den, num = z.denominator, z.numerator
                mat = add([[den*v for v in row] for row in eye(n)], a, -num)
                mid = F(abs(determinant(mat)), den**n)**l
                lo, hi = (1-abs(r)**l)**n, (1+abs(r)**l)**n
                require(lo <= mid <= hi)
                if d == 1:
                    require(mid == (1-r**l)**n)
        # Determinantal root splitting, with noncommuting integral blocks.
        blocks = [[[i+1, 1], [i % 2, 2]] for i in range(l)]
        x, p = zeros(2*l), eye(2)
        for i, b in enumerate(blocks):
            p = mm(p, b)
            for u, v in product(range(2), repeat=2):
                x[2*i+u][2*((i+1) % l)+v] = b[u][v]
        require(qfree(x, q))
        for z in range(-l, l+1):
            require(determinant(add(x, eye(2*l), -z)) ==
                    determinant(add(p, eye(2), -z**l)))
    print("Determinants: 72 sharp-range tests and 8 cyclic block polynomials")


def test_circle():
    """Formal log derivative of (27) in Q[X]/(X^q-1) vs simplex volumes."""
    checks = 0
    for q in range(2, 11):
        # F=1-sum c_j t^j, c_j=X(1-X)^(j-1)/j!, H=-tF'/F.
        # The trace on the cyclic ring, q times coefficient 0, sums over
        # all q-th roots including X=1 (the factor 1-t).
        c, h = [None], [None]
        for m in range(1, 2*q+4):
            coeff = [F(0)]*q
            for i in range(m):
                coeff[(i+1) % q] += F((-1)**i*comb(m-1, i), factorial(m))
            c.append(coeff)
            a = [m*x for x in coeff]
            for j in range(1, m):
                for i, x in enumerate(c[j]):
                    for k, y in enumerate(h[m-j]):
                        if x and y:
                            a[(i+k) % q] += x*y
            h.append(a)
            value = q*a[0]
            volume = sum((-1)**i*comb(m, i)*(point-i)**(m-1)
                         for point in range(q, m, q) for i in range(point))
            require(value == F(q*volume, factorial(m-1)), "circle", q, m)
            if m <= q:
                require(value == 0)
            if m == q+1:
                require(value == F(q, factorial(q)))
            checks += 1
    print("Continuum determinant:", checks, "exact logarithmic coefficients")


def test_free():
    # Exact returns in free words versus the tree excursion recurrence.
    for d in range(2, 6):
        kmax = 6
        branch, moment, paths = [1], [1], {(): 1}
        for step in range(2*kmax):
            new = {}
            for stack, count in paths.items():
                if len(stack) > 2*kmax-step:
                    continue
                for j in range(1, d+1):
                    s = j*(-1)**step
                    key = stack[:-1] if stack and stack[-1] == -s else stack+(s,)
                    new[key] = new.get(key, 0)+count
            paths = new
            if step % 2:
                k = (step+1)//2
                branch.append((d-1)*sum(branch[i]*branch[k-1-i] for i in range(k)))
                moment.append(d*sum(branch[i]*moment[k-1-i] for i in range(k)))
                require(paths[()] == moment[k], "tree", d, k)
        for q in range(2, 9):
            a = interval(q*d+1, d)
            n = len(a)
            powers = [eye(n)]
            for _ in range(q):
                powers.append(mm(powers[-1], a))
            j = q//2
            u = [zeros(n), zeros(n)]
            for i, k in enumerate((j, q-j)):
                for p in powers[1:k+1]:
                    u[i] = add(u[i], p)
            v = add(u[0], transpose(u[1]))
            b = sum(d**i for k in (j, q-j) for i in range(1, k+1))
            e = sum(F(sum(x*x for row in r for x in row), n) for r in u)-b
            require(e >= 0 and tr(v) == 0 and sum(map(sum, v)) == n*b)
            require(sum(x*x for row in v for x in row) == n*(b+e))
            require(max(b*b/(b+e), b-e/2) <= n-1)
    print("Free lift: 24 alternating moments and 28 endpoint collision bounds")


def test_stationary():
    for q in range(2, 9):
        a = substitute(interval(q+1, 1), [zeros(2)]+[zeros(1)]*q)
        n = len(a)
        w = [F(i+1, q) for i in range(n)]
        m = pencil(a, -q)
        s = mv(m, w)
        require(min(s) >= 1)
        k = [[v*t/z for v, t in zip(row, w)] for row, z in zip(m, s)]
        u = [x/y for x, y in zip(w, s)]
        system = pencil(transpose(k))
        system[-1] = [1]*n
        pi = [row[-1] for row in inverse(system)]
        require(min(pi) > 0 and mv(transpose(k), pi) == pi and sum(pi) == 1)
        hs = err = 0
        for i, j in product(range(n), repeat=2):
            hs += pi[i]/pi[j]*k[i][j]**2
            err += q*pi[i]/pi[j]*w[j]*k[i][j]*(1-1/s[i])
        require(hs == q*sum(w)-(q-1)*sum(x*x for x in u)-err and err >= 0)
        p = eye(n)
        for j in range(1, q+1):
            p = mm(p, k)
            require(tr(p) == sum(x**j for x in u))
    print("Stationary traces and Hilbert-Schmidt defects: 7 nonregular examples")


def main():
    test_smith()
    test_intervals()
    test_modules()
    test_substitutions()
    test_kms()
    test_layers()
    test_blindness()
    test_words()
    test_determinants()
    test_circle()
    test_free()
    test_stationary()
    # Linux ru_maxrss is in KiB. Keep the success transcript deterministic.
    require(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024 < 600_000_000,
            "RSS budget")
    print("PASS: exact integer/Fraction checks; Linux peak RSS below 600 MB")


if __name__ == "__main__":
    main()
