#!/usr/bin/env python3
"""DATG 23. Pure Python 3, integer and rational certificates only."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def transpose(a):
    return [list(col) for col in zip(*a, strict=True)]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True) if a and b), F(0))


def mv(a, v):
    return [dot(row, v) for row in a]


def mul(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def inverse(a):
    n = len(a)
    tab = [list(map(F, row))+[F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        j = next(j for j in range(i, n) if tab[j][i])
        tab[i], tab[j] = tab[j], tab[i]
        pivot = tab[i][i]
        tab[i] = [v/pivot for v in tab[i]]
        for k in range(n):
            if k != i and tab[k][i]:
                t = tab[k][i]
                tab[k] = [v-t*w for v, w in zip(tab[k], tab[i], strict=True)]
    return [row[n:] for row in tab]


def cycle(n, d=1):
    return [{(i+k) % n for k in range(1, d+1)} for i in range(n)]


def reverse(g):
    return [{i for i, row in enumerate(g) if j in row} for j in range(len(g))]


def score(g, q, discounts=None):
    n = len(g)
    a = discounts or [0]*n
    return [[q*int(j in row)+(1-a[i])*(i == j) for j in range(n)]
            for i, row in enumerate(g)]


def substitute(g, children):
    blocks, offset = [], 0
    for child in children:
        blocks.append(list(range(offset, offset+len(child))))
        offset += len(child)
    graph = []
    for i, child in enumerate(children):
        for row in child:
            graph.append({blocks[i][j] for j in row} |
                         {v for j in g[i] for v in blocks[j]})
    return graph, blocks


def chain(m, depth):
    g, x = [set()], [F(1)]
    for _ in range(depth):
        g, _ = substitute(cycle(m), [g]+[[set()] for _ in range(m-1)])
        x = [t/m for t in x]+[F(1, m)]*(m-1)
    return g, x


def structure(g, q, expected_girth, generating):
    n = len(g)
    idx = range(n)
    rev = reverse(g)
    for rows in (g, rev):
        assert len(set(map(len, rows))) > 1
        assert all(not rows[i] <= rows[j] for i in idx for j in idx if i != j)
    distances = []
    for i in idx:
        dist = [n]*n
        dist[i] = 0
        todo = [i]
        for j in todo:
            for k in g[j]:
                if dist[k] == n:
                    dist[k] = dist[j]+1
                    todo.append(k)
        assert max(dist) < n
        distances.append(dist)
    assert min(1+distances[j][i] for i in idx for j in g[i]) == expected_girth
    full = (1 << n)-1
    clauses = [[sum(1 << k for k in idx if distances[i][k]+distances[k][j] <= q
                    or distances[j][k]+distances[k][i] <= q)
                for j in idx] for i in idx] if generating else None
    masks = [[sum(1 << j for j in row) for row in a] for a in (g, rev)]
    for i, j in combinations(idx, 2):
        seen, todo = (1 << i) | (1 << j), 1 << j
        while todo and seen != full:
            bit = todo & -todo
            k = bit.bit_length()-1
            new = ((masks[0][i] ^ masks[0][k]) | (masks[1][i] ^ masks[1][k])) & ~seen
            seen |= new
            todo = (todo ^ bit) | new
        assert seen == full
        if generating:
            seen, todo = (1 << i) | (1 << j), 1 << j
            while todo and seen != full:
                bit = todo & -todo
                k, todo = bit.bit_length()-1, todo ^ bit
                active = seen & ~bit
                new = 0
                while active and (seen | new) != full:
                    h = active & -active
                    active ^= h
                    new |= clauses[k][h.bit_length()-1]
                todo |= new & ~seen
                seen |= new
            assert seen == full
    return n*(n-1)//2


def packing(a, capacities):
    """Bland pivots. Return independently checked packing and covering witnesses."""
    n, m = len(a), len(capacities)
    tab = [list(map(F, row))+[F(i == j) for j in range(m)]+[F(capacities[i])]
           for i, row in enumerate(transpose(a))]
    tab.append([F(-1)]*n+[F(0)]*(m+1))
    basis = list(range(n, n+m))
    while True:
        entering = next((j for j, c in enumerate(tab[-1][:-1]) if c < 0), None)
        if entering is None:
            break
        ratios = [(row[-1]/row[entering], basis[i], i)
                  for i, row in enumerate(tab[:-1]) if row[entering] > 0]
        if not ratios:
            return None
        _, _, k = min(ratios)
        r = tab[k]
        tab[k] = [v/r[entering] for v in r]
        basis[k] = entering
        for i, row in enumerate(tab):
            if i != k and row[entering]:
                t = row[entering]
                tab[i] = [v-t*w for v, w in zip(row, tab[k], strict=True)]
    u = [F(0)]*n
    for i, j in enumerate(basis):
        if j < n:
            u[j] = tab[i][-1]
    w = tab[-1][n:n+m]
    assert min(u+w) >= 0 and min(mv(a, w)) >= 1
    assert all(s <= b for s, b in zip(mv(transpose(a), u), capacities, strict=True))
    assert sum(u) == dot(w, capacities) == tab[-1][-1]
    return sum(u), u, w


def passes(g, q, r, e):
    n = len(g)
    sol = packing(score(g, q, [e]*n), [1-e*(j == r) for j in range(n)])
    return sol is None or sol[0] >= 1



# Univariate signs for the determinant theorem on every labelled order-three graph.
# Each basis and each augmented minor has degree <= 2: rank(1 e_r^T - I) = 2.
def add_poly(a, b):
    return tuple((a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b))))


def product_poly(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, s in enumerate(a):
        for j, t in enumerate(b):
            out[i+j] += s*t
    return tuple(out)


def sign_surd(a, b, d):
    """Sign of a + b sqrt(d), d >= 0."""
    if not b or not d:
        return (a > 0)-(a < 0)
    if b < 0:
        return -sign_surd(-a, -b, d)
    if a >= 0:
        return 1
    return (b*b*d > a*a)-(b*b*d < a*a)


def polynomial_sign(poly, root):
    a, b, d = root
    c, l, t = (poly+(0, 0))[:3]
    assert not any(poly[3:])
    return sign_surd(c+l*a+t*(a*a+b*b*d), l*b+2*t*a*b, d)


def quadratic_roots(poly):
    c, l, t = (poly+(0, 0))[:3]
    assert not any(poly[3:])
    if t:
        d = l*l-4*t*c
        if d >= 0:
            for s in (-1, 1):
                yield F(-l, 2*t), F(s, 2*t), d
    elif l:
        yield F(-c, l), F(0), 0


def small_basis(g, q, r):
    mat = score(g, q)
    rows = [[(int(i == j),) for j in range(3)] for i in range(3)]
    rows += [[(1-mat[i][j], (i == j)-(j == r)) for i in range(3)] for j in range(3)]
    bases = []
    for a, b in combinations(rows, 2):
        z = [add_poly(product_poly(a[i], b[j]),
                      tuple(-t for t in product_poly(a[j], b[i])))
             for i, j in ((1, 2), (2, 0), (0, 1))]
        det = add_poly(z[0], add_poly(z[1], z[2]))
        if not any(det):
            continue
        col = []
        for row in rows:
            p = (0,)
            for t, w in zip(row, z, strict=True):
                p = add_poly(p, product_poly(t, w))
            col.append(p)
        bases.append((det, col))
    return bases


def check_determinants():
    labels = list(permutations(range(3), 2))
    total = nonempty = isolation = 0
    for q in (2, 5, 8):
        for mask in range(1 << len(labels)):
            g = [set() for _ in range(3)]
            for bit, (i, j) in enumerate(labels):
                if mask & (1 << bit):
                    g[i].add(j)
            for r in range(3):
                bases = small_basis(g, q, r)

                def test(sgn):
                    return any(sgn(d) and all(sgn(d)*sgn(t) >= 0 for t in col)
                               for d, col in bases)

                candidates = {(F(1), F(0), 0)}
                for d, col in bases:
                    for p in [d]+col:
                        candidates.update(t for t in quadratic_roots(p)
                                          if polynomial_sign((0, 1), t) > 0
                                          and polynomial_sign((1, -1), t) >= 0)
                positive = any(test(lambda p: polynomial_sign(p, a)) for a in candidates)
                local = test(lambda p: next((k for k in p if k), 0))
                assert not local or positive
                for e in (F(0), F(1, 3), F(1, 2), F(1)):
                    result = test(lambda p: polynomial_sign(p, (e, F(0), 0)))
                    assert result == passes(g, q, r, e)
                    assert not (e and result) or positive
                # Check the germ below every possible positive root via Cauchy's bound.
                height = max(sum(abs(t) for t in p) for d, col in bases for p in [d]+col)
                assert local == passes(g, q, r, F(1, height+2))
                nonempty += positive
                isolation += positive and not local
                total += 1
    print(f"Determinants: {total} rooted games, {5*total} LP comparisons, "
          f"{nonempty} positive thresholds, {isolation} with no initial interval.")


def check_faces():
    count = 0
    for q in (2, 3, 5, 7, 9):
        m = q+1
        for depth in (2, 3):
            graph, x = chain(m, depth)
            n = len(graph)
            mat = score(graph, q)
            assert sum(x) == 1 and mv(mat, x) == mv(transpose(mat), x) == [1]*n
            root = n-q if depth == 2 else n-2*q
            derivative = x[root]-dot(x, x)
            assert x[root] > min(x) and (derivative > 0) == (depth == 2)
            # Differentiate (M+eR) w(e)=v(e)1 with 1^T w(e)=1 directly.
            delta = mv(inverse(mat), [derivative-x[root]+t for t in x])
            assert sum(delta) == 0 and mv(mat, delta) == [derivative-x[root]+t for t in x]
            eps = F(1, n*n)
            assert passes(graph, q, root, eps) == (derivative < 0)
            if depth == 2:
                assert not passes(graph, q, root, F(1, n))
                assert not passes(graph, q, root, F(1, 2))
                assert passes(graph, q, root, F(1))
                u = [F(i >= m, q) for i in range(n)]
                assert mv(transpose(score(graph, q, [1]*n)), u) == [int(i != root) for i in range(n)]
                # The entire interval e<1 is excluded by the binding root equation.
                assert not any(root in graph[i] for i in range(m, n)) and q > 1
            count += 1
    print(f"Faces: {count} derivative and positive-parameter checks, 5 isolated unit passes.")


def check_reversals():
    pairs = cases = 0
    for q, t in ((2, 1), (2, 2), (2, 4), (3, 1), (5, 1), (7, 1), (5, 2)):
        m, s = 3*q+1, q*t+1
        old, blocks = substitute(cycle(m, 3), [cycle(s, t)]*(m-1)+[[set()]])
        g = [set(row) for row in old]
        for i in range(m-1):
            a, b = blocks[i][0], blocks[(i+2) % (m-1)][0]
            g[a].remove(b)
            g[b].add(a)
        pairs += structure(g, q, 3, True)
        n = len(g)
        x = [F(1, m*s)]*(n-1)+[F(1, m)]
        assert sum(x) == 1 and x.count(max(x)) == 1 and x.index(max(x)) == n-1
        for intact, changed in ((old, g), (reverse(old), reverse(g))):
            assert mv(score(intact, q), x) == mv(score(changed, q), x) == [1]*n
            assert m*max(sum(x[j] for j in row-new) for row, new
                         in zip(intact, changed, strict=True)) == F(1, s)
            assert changed[-1] and q > 1   # forced point mass cannot pass
            if n <= 32:
                assert not passes(changed, q, n-1, F(1, n))
        cases += 1
    print(f"Balanced reversals: {cases} girth-three examples, {pairs} pairs, "
          "every module closure and short-walk closure checked.")



def near_solve(rows, q, e, root=None):
    """Fraction-free forward elimination for (M-eI)w=1-e*indicator(root)."""
    n = len(rows)
    d, k = e.denominator, e.numerator
    a = [[(d-k)*(i == j) + d*q*(j in row) for j in range(n)]
         + [d-k*(i == root)] for i, row in enumerate(rows)]
    # Use integer row cancellation and remove content. Sparse pivots keep the
    # scaled systems small even at roots with large rational denominators.
    from math import gcd
    for i in range(n-1):
        r = min((j for j in range(i, n) if a[j][i]),
                key=lambda j: (sum(map(bool, a[j])), abs(a[j][i]).bit_length()))
        a[i], a[r] = a[r], a[i]
        top = a[i]
        for j in range(i+1, n):
            row = a[j]
            if not row[i]:
                continue
            g = gcd(top[i], row[i])
            u, v = top[i]//g, row[i]//g
            values = [u*x-v*y for x, y in zip(row[i+1:], top[i+1:], strict=True)]
            common = gcd(*values)
            row[i] = 0
            row[i+1:] = [x//common for x in values]
    z = [F(0)]*n
    for i in reversed(range(n)):
        z[i] = (F(a[i][-1])-sum(a[i][j]*z[j] for j in range(i+1, n)))/a[i][i]
    assert all((1-e)*z[i]+q*sum(z[j] for j in row) == 1-e*(i == root)
               for i, row in enumerate(rows))
    return z


def near_case(q, h):
    m = q+1
    paths = [(b,)+(0,)*h for b in (0, 1)]
    paths += [(b,)+(0,)*k+(j,) for b in (0, 1) for k in range(h)
              for j in range(1, m)] + [(j,) for j in range(2, m)]
    n = len(paths)
    assert n == m+2*h*q
    V = range(n)
    high = {i for i in V if len(paths[i]) == 1}
    low = set(V)-high
    sq = F(1, m**(2*h))+q*sum(F(1, m**(2*j)) for j in range(1, h+1))
    assert sum(F(1, m**(2*len(path))) for path in paths) == (q-1+2*sq)/m**2
    limit = F(q, m*m-1)
    assert sq-limit == (1-limit)/m**(2*h)
    assert F(1, m)-(q-1+2*limit)/m**2 == F(2, m*(q+2))
    a, t = F(-1, q), F(1, m**(h+1))
    c = 1/(1-a**m)
    eta = 1-c/m**(2*h)
    W, B = 1+q*t*t/eta, F(4*q*q, m**(2*h+1))
    assert 0 < (W-1)/W < 3*m*q*(W-1) < B < F(1, n)
    R = [c*a**((j-1) % m)/q for j in range(m)]
    assert all(R[j]+q*R[(j+1) % m] == (j == 0) for j in range(m))
    corr = [(R[0]-1)*sum(F(1, m**(2*k)) for k in range(1, l+1))
            for l in range(h+1)]
    rows = [set() for _ in V]
    z = [[] for _ in V]
    for i, u in enumerate(paths):
        for j, v in enumerate(paths):
            k = next((l for l, (b, d) in enumerate(zip(u, v)) if b != d), len(u)-1)
            b = (u[k]-v[k]) % m
            if b == m-1:
                rows[i].add(j)
            z[i].append((R[b]+corr[k])/m**(len(u)+len(v)-2*k-2))
    # Check all columns of the closed-form inverse against the intact graph.
    d = lcm(*(x.denominator for row in z for x in row))
    Z = [[x.numerator*(d//x.denominator) for x in row] for row in z]
    assert all(-6*d <= 7*q*x <= 8*d for row in Z for x in row)
    assert all(Z[i][j]+q*sum(Z[k][j] for k in rows[i]) == d*(i == j)
               for i in V for j in V)
    assert d-q*Z[1][0] == d*eta
    rows[0].remove(1)
    rev = [{i for i in V if j in rows[i]} for j in V]
    rho = [paths.index((1-p[0],)+tuple(-k % m for k in p[1:]))
           if p[0] < 2 else paths.index(((1-p[0]) % m,)) for p in paths]
    assert all({rho[j] for j in rows[i]} == rev[rho[i]] for i in V)
    H = [[(d-q*Z[1][0])*Z[i][j]+q*Z[i][0]*Z[1][j] for j in V] for i in V]
    D = d*(d-q*Z[1][0])
    assert all(abs(q*x) < 3*D for row in H for x in row)
    assert all(H[i][j]+q*sum(H[k][j] for k in rows[i]) == D*(i == j)
               for i in V for j in V)
    x = [F(sum(row), D) for row in H]
    y = [F(sum(col), D) for col in zip(*H)]
    assert sum(x) == sum(y) == W and x == [y[i] for i in rho]
    assert all(x[i] == F(1, m**len(paths[i]))+q*t*z[i][0]/eta for i in V)
    # A module containing i and j must include each outside distinguisher.
    out, inc = [[sum(1 << j for j in row) for row in A] for A in (rows, rev)]
    full = (1 << n)-1
    for i in V:
        diff = [(out[i] ^ out[j]) | (inc[i] ^ inc[j]) for j in V]
        for j in range(i):
            seen = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and seen != full:
                v = todo & -todo
                new = diff[v.bit_length()-1] & ~seen
                seen |= new
                todo = (todo ^ v) | new
            assert seen == full
    for A, T, right, left in ((rows, rev, x, y), (rev, rows, y, x)):
        assert min(map(len, A)) > 0 and len(set(map(len, A))) > 1
        assert all(not A[i] <= A[j] for i in V for j in V if i != j)
        for i in V:
            reached, level = {i}, {i}
            for _ in range(q):
                level = set().union(*(A[j] for j in level))
                assert i not in level
                reached.update(level)
            while len(reached) < n:
                nxt = set().union(*(A[j] for j in reached))-reached
                assert nxt
                reached.update(nxt)
        # All walks that have left this child must stay outside through time q.
        child = {i for i in V if paths[i][0] == 0}
        escaped = set()
        for _ in range(q):
            escaped = (set().union(*(A[j] for j in child))-child) | set().union(
                *(A[j] for j in escaped))
            assert not (escaped & child)
        assert 1 < len(child) < n
        root = right.index(max(right))
        assert root in high and right.count(right[root]) == 1 and min(right) > t/8
        assert min(right[i] for i in high)-max(right[i] for i in low) > F(1, 2*m)
        assert right[root]-min(right[i] for i in high) <= 4*t/m**h
        p = [v/W for v in left]
        e = (W-1)/W
        assert sum(p) == 1 and all((1-e)*p[i]+q*sum(p[j] for j in T[i]) <= 1-e
                                   for i in V)
        # One explicit separating price covers every high root and their hull.
        for e in (B, F(1, n), F(1)):
            price = right[:]
            for i in high:
                price[min(A[i])] += e/(2*m*q)
            score = min((1-e)*price[i]+q*sum(price[j] for j in A[i]) for i in V)
            assert score > sum(price)-e*min(price[i] for i in high)
        # Check the exact isolation certificate in the weighted infinity norm.
        scale = [m**(h+1-len(path)) for path in paths]   # s_i / min s
        assert all(t*k/5 < v < 21*t*k/10 for v, k in zip(right, scale, strict=True))
        for mat, den, factor in ((Z, d, F(3)), (H, D, F(25, 4))):
            for row, k in zip(mat if A is rows else transpose(mat), scale, strict=True):
                assert q*sum(abs(v)*j for v, j in zip(row, scale, strict=True)) <= (
                    factor*(h+1)*k*den)
        b1 = 2*m*q*(W-1)
        theta = b1*25*(h+1)/(4*q)
        assert q*theta < F(1, 10) and m*theta < F(3, 20)
        assert F(21, 10)*theta/(1-theta) < F(1, 4*q)
        assert m*theta/(1-theta) < F(1, 5)
        # Direct primal and dual equality solves, independent of the tree inverse.
        e = b1
        w = near_solve(A, q, e)
        p = near_solve(T, q, e, root)
        assert min(w+p) > 0 and sum(p) == sum(w)-e*w[root]
        assert sum(p) < 1
        assert all(abs(w[i]-right[i]) < t*scale[i]/(4*q) for i in V)
        assert all(abs(p[i]-left[i]) < t*scale[i]/5 for i in V)
    return n*(n-1)//2


def near_checks():
    cases = [(q, h) for q in (2, 3, 5, 7, 11) for h in (3, 4)]
    cases += [(q, 7) for q in (2, 3, 5)]
    pairs = sum(near_case(q, h) for q, h in cases)
    print(f"OPM: {len(cases)} prime examples, {pairs} pair closures, "
          f"{2*len(cases)} orientations, {2*len(cases)} algebraic threshold brackets")


def check_interval_perturbation():
    """Exact Laurent residual witness, cyclic recurrence and pair closures."""
    from fractions import Fraction as R
    nums = (-1, 1, 1, -2, 2, -1, -2, 5, -5, 1, 7, -13, 12, 0, -18, 31, -24,
            -7, 50, -74, 49, 32, -131, 173, -91, -114, 336, -394, 150, 359, 156,
            -121, -185, -53, 82, 92, 12, -51, -43, 2, 29, 19, -5, -16, -8, 5,
            8, 3, -3, -4, -1)
    coeff = dict(enumerate(nums, -25))
    steps = (1, 3, 4, 5)
    residual = sum(abs(1000*(i == 0)-sum(coeff.get(i+k, 0) for k in steps))
                   for i in range(-30, 26))
    assert residual == 26 and sum(map(abs, nums)) == 2984
    assert max(nums) == 359 and min(nums) == coeff[2] == -394
    assert min(v for i, v in coeff.items() if i != 2) == -185
    assert R(26, 1000)+R(2984, 18000) < R(1, 5)
    assert R(394, 4000) < R(1, 10) and R(753, 1000)+R(1, 5) < 1

    def column(q, n):
        # Affine forms in z[0],...,z[4], followed by their constant coefficients.
        rows = [[R(i == j) for j in range(6)] for i in range(5)]
        for i in range(n):
            rows.append([R(i == 0 and j == 5)-rows[i][j]/q-rows[i+1][j]
                         -rows[i+3][j]-rows[i+4][j] for j in range(6)])
        mat = [[row[j]-(i == j) for j in range(6)] for i, row in enumerate(rows[n:])]
        for k in range(5):
            p = next(i for i in range(k, 5) if mat[i][k])
            mat[k], mat[p] = mat[p], mat[k]
            mat[k] = [c/mat[k][k] for c in mat[k]]
            for i in range(5):
                if i != k:
                    mat[i] = [a-mat[i][k]*b for a, b in zip(mat[i], mat[k], strict=True)]
        init = [-row[5] for row in mat]+[R(1)]
        return [sum(a*b for a, b in zip(row, init, strict=True)) for row in rows[:n]]

    count = 0
    for q in (*range(2, 18), 18, 20, 31):
        n = 5*q+1
        z = column(q, n)
        assert all(z[i]/q+sum(z[(i+k) % n] for k in steps) == (i == 0)
                   for i in range(n))
        assert max(z)-z[2] < 1 and 1+z[2] > 0
        assert min(z[:2]+z[3:]) > z[2]
        if q < 18:
            assert 8*(max(z)-z[2]) < 7
        else:
            trial = {i % n: R(a, 1000) for i, a in coeff.items()}
            assert max(abs(v-trial.get(i, 0)) for i, v in enumerate(z)) < R(1, 10)
        x = [(1-t/(1+z[2]))/(1+4*q) for t in z]
        y = [x[(2-i) % n] for i in range(n)]
        rows = [{(i+k) % n for k in steps} for i in range(n)]
        rows[0].add(2)
        rev = [{i for i in range(n) if j in rows[i]} for j in range(n)]
        assert sum(x) == sum(y) > 1 and min(x+y) > 0
        for graph, law in ((rows, x), (rev, y)):
            assert all(law[i]+q*sum(law[j] for j in row) == 1
                       for i, row in enumerate(graph))
            assert all(not a <= b for i, a in enumerate(graph)
                       for j, b in enumerate(graph) if i != j)
            for root in range(n):
                direction = 1 if graph is rows else -1
                covered = [j for k in range(q) for j in graph[(root+direction*5*k) % n]]
                assert root not in covered and len(set(covered)) == len(covered)
        # Translation invariance of the common subgraph lets us fix one endpoint.
        dist = [n]*n
        dist[0], frontier = 0, {0}
        for length in range(1, n):
            frontier = {(i+k) % n for i in frontier for k in steps if dist[(i+k) % n] == n}
            for i in frontier:
                dist[i] = length
            if not frontier:
                break
        assert max(dist) < n and min(1+dist[-i] for i in steps) > q
        force = [sum(1 << i for i in range(n) if dist[i]+dist[(j-i) % n] <= q
                     or dist[(i-j) % n]+dist[-i] <= q) for j in range(n)]
        for b in range(1, n):
            # Each translated pair forces a consecutive pair or one at gap four.
            mask = force[b]
            assert (mask & (mask >> 1) or mask >> (n-1) or
                    any((mask >> i) & 1 and (mask >> ((i+4) % n)) & 1
                        for i in range(n)))
        assert force[4] & 2 and force[1] & (1 << 6) and force[5] & 2
        count += n*(n-1)//2
    print(f"Interval perturbation: Laurent witness, 16 finite-prefix and 3 tail checks, "
          f"{count} pairs by translation.")


def check_bilateral():
    """Both stationary metrics, (19), two-sided minors, and inverse traces."""
    from fractions import Fraction as R
    from math import prod

    def transpose(a):
        return list(map(list, zip(*a)))

    def mul(a, *rest):
        for b in rest:
            bt = transpose(b)
            a = [[sum(u*v for u, v in zip(row, col, strict=True) if u and v)
                  for col in bt] for row in a]
        return a

    def add(a, b, s=1):
        return [[t+s*u for t, u in zip(v, w, strict=True)]
                for v, w in zip(a, b, strict=True)]

    def eye(m):
        return [[R(i == j) for j in range(m)] for i in range(m)]

    def scale(a, z):
        return [[c*t for t in row] for row, c in zip(a, z, strict=True)]

    def trace(a):
        return sum(row[i] for i, row in enumerate(a))

    def solve(a):
        m = len(a)
        rows = [list(map(R, row))+e for row, e in zip(a, eye(m), strict=True)]
        value = R(1)
        for k in range(m):
            p = next((j for j in range(k, m) if rows[j][k]), None)
            if p is None:
                return None, R(0)
            if k != p:
                rows[k], rows[p] = rows[p], rows[k]
                value = -value
            t = rows[k][k]
            value *= t
            rows[k] = [u/t for u in rows[k]]
            for i, row in enumerate(rows):
                if i != k and row[k]:
                    rows[i] = [u-row[k]*v for u, v in zip(row, rows[k], strict=True)]
        return [row[m:] for row in rows], value

    def osc(a):
        return max(sum(abs(u-v) for u, v in zip(r, s, strict=True))/2
                   for r in a for s in a)

    def metric(z, w):
        return mul(transpose(w), scale(w, z))

    def project(z, w):
        return mul(w, solve(metric(z, w))[0], transpose(scale(w, z)))

    def corrected_sign(bound, order, power, floor):
        # Sign of bound - h(r-g^2/r), r^h = power. Test r <= positive quadratic root.
        a = bound / order
        if a < 0:
            return -1
        u, v = R(0), R(1)
        for _ in range(order):
            u, v = a*u+v, floor**2*u
        t = 2*(power-v)-a*u
        if t < 0:
            return 1
        diff = u*u*(a*a+4*floor**2)-t*t
        return (diff > 0)-(diff < 0)

    def per_mille(test):
        lo, hi = 0, 1001
        assert test(lo) and not test(hi)
        while hi-lo > 1:
            mid = (hi+lo)//2
            if test(mid):
                lo = mid
            else:
                hi = mid
        return lo

    def run(q, kind):
        # Controls C_q, sharp cycles C_{q+1}, and unequal independent layers.
        m = q if kind == 'control' else q+1
        sizes = [2, 3]+[1]*(m-2) if kind == 'unequal' else [1]*m
        layers = [i for i, size in enumerate(sizes) for _ in range(size)]
        n, d = len(layers), len(layers)-1
        ident = eye(n)
        adj = [{j for j, b in enumerate(layers) if b == (a+1) % m} for a in layers]
        reach = [{i} for i in range(n)]
        for length in range(1, q+1):
            reach = [set().union(*(adj[j] for j in s)) for s in reach]
            assert any(i in s for i, s in enumerate(reach)) == (length % m == 0)
        matrix = [[ident[i][j]+q*(j in adj[i]) for j in range(n)] for i in range(n)]
        inv, det_m = solve(matrix)
        x, y = list(map(sum, inv)), list(map(sum, transpose(inv)))
        w = sum(x)
        assert min(x+y) > 0 and w == sum(y)
        assert (w < 1) == (kind == 'control') and (w == 1) == (kind == 'sharp')
        assert (x != y) == (kind == 'unequal')
        plus = transpose(scale(transpose(matrix), x))
        minus = transpose(scale(matrix, y))
        b, c = mul(plus, minus), mul(minus, plus)
        bi, p = solve(b)
        assert p == det_m**2*prod(x)*prod(y) > 0
        g = 1/min(osc(bi), osc(solve(c)[0]))
        energy = trace(b)-1
        xy = sum(t*u for t, u in zip(x, y, strict=True))
        assert energy == q*w-1-(q-1)*xy and 0 < g <= 1
        assert energy-(q-1)*(1-xy) == q*(w-1)
        hs, products = [], []
        for walk, z in ((plus, x), (minus, y)):
            # (I-K^T+J) pi = 1.
            pi = list(map(sum, solve(add([[t+1 for t in row] for row in ident],
                                        transpose(walk), -1))[0]))
            assert sum(pi) == 1 and min(pi) > 0 and mul([pi], walk)[0] == pi
            val = sum(pi[i]*a*a/pi[j] for i, row in enumerate(walk)
                      for j, a in enumerate(row) if a)-1
            pd = solve(walk)[1]**2
            assert pd == det_m**2*prod(z)**2 and val**d >= d**d*pd
            assert val == q*w-1-(q-1)*sum(t*t for t in z)
            products.append(pd)
            hs.append(val)
            power = ident
            for j in range(1, q+1):
                if j >= 2:
                    prev = sum(pi[i]*a*a/pi[k] for i, row in enumerate(power)
                               for k, a in enumerate(row) if a)-1
                power = mul(power, walk)
                if kind != 'control':
                    assert trace(power) == sum(t**j for t in z)
                if j >= 2:
                    assert (trace(power)-1)**2 <= val*prev
        drift = (q-1)*sum((u-v)**2 for u, v in zip(x, y, strict=True))
        assert prod(products) == p*p and 2*energy == sum(hs)+drift
        assert (energy-drift/2)**d >= d**d*p
        old = R(0)
        if kind == 'control':
            delta = 1-w
            hinv, det_n = solve([[u-1 for u in row] for row in matrix])
            assert det_n == delta*det_m
            coupling = scale(hinv, [delta]*n)
            ell = [[max(R(i != j)/abs(det_m), delta*(i in adj[j])/q)
                    for j in range(n)] for i in range(n)]
            for i in range(n):
                for j in range(n):
                    assert coupling[i][j] == delta*inv[i][j]+x[i]*y[j] >= ell[i][j]
            alpha = w*min(sum(ell[i][j]*ell[k][j]/y[j] for j in range(n))/(x[i]*x[k])
                          for i in range(n) for k in range(n))
            z = scale(coupling, [1/t for t in x])
            star = scale(transpose(coupling), [1/t for t in y])
            assert mul(star, z) == [[delta**2*bi[i][j]+(1-delta**2)*y[j]/w
                                     for j in range(n)] for i in range(n)]
            old = delta**2/(1-alpha)
            assert 0 <= alpha < 1 and 0 < old <= g
        if kind != 'unequal':
            assert energy == R(n*(1+q*q), (q+1)**2)-1
            assert p == R((1-(-q)**n)**2, (q+1)**(2*n))
        if d == 1:
            assert old == g == energy == p
            return None
        t, h = x[0], y[0]
        cap = t+sum(x[i] for i in adj[0])
        low = (t*h*h+(h-t*h)**2/(cap-t)-h*h/w)/(h*(1-h/w))
        assert 0 < low <= 1 and energy >= max(old, low)+(d-1)*old
        if kind != 'unequal':
            assert low*d == energy
        lead, fact, count = (low, p/low, d-1) if low**d > p else (R(0), p, d)
        assert energy >= lead and ((energy-lead)/count)**count >= fact

        def basis(law, sets):
            return transpose([[R(i in s)-sum(law[j] for j in s)/w for i in range(n)]
                              for s in sets])

        def compress(e, f):
            k = len(e[0])
            left = d-k
            py, px = project(y, e), project(x, f)
            ey, ex = add(ident, py, -1), add(ident, px, -1)
            ry, rx = metric(y, e), metric(x, f)
            image = mul(minus, e)
            s = metric(x, image)
            t0 = trace(mul(solve(ry)[0], s))
            p0 = solve(s)[1]/solve(ry)[1]
            assert t0 == trace(mul(py, b)) and p0 > 0
            # Independent contrasts on the opposite shores. Check the residual
            # determinant directly, filling discarded directions by identity.
            corner = mul(ey, plus, ex, minus, ey)
            residual = trace(corner)-1
            overlap = trace(mul(py, plus, px, minus))
            assert residual == energy-t0-trace(mul(px, c))+overlap
            dual = mul(solve(minus)[0], f)
            mixed = mul(transpose(scale(e, y)), dual)
            jacobi = p*solve(mixed)[1]**2/(solve(ry)[1]*solve(rx)[1])
            assert solve(add(corner, py))[1] == jacobi
            assert residual >= g*(d-2*k+trace(mul(py, project(y, dual))))
            assert (residual/left)**left >= jacobi
            # Propagate the first contrasts into the second shore.
            tau = trace(mul(solve(s)[0], metric(y, mul(b, e))))
            zi = trace(mul(ey, bi))-1
            v = add(ident, project(x, image), -1)
            schur = mul(ey, plus, v, minus, ey)
            assert tau >= t0 and trace(schur)-1 == energy-tau
            scinv, scdet = solve(add(schur, py))
            assert trace(scinv)-k-1 == zi and scdet == p/p0
            assert energy-tau >= left*g and ((energy-tau)/left)**left >= scdet
            assert (zi/left)**left*scdet >= 1
            assert scdet >= g**left
            assert corrected_sign(energy-tau-g*g*zi, left, scdet, g) >= 0
            if k == 1:
                assert t0 == low
                if kind != 'unequal':
                    assert tau-t0 == 2*q*q*n*(n-3)/((q+1)**4*d*d*low)
            return (t0, tau, left, scdet, zi, residual, jacobi)

        k = min(2, d-1)
        for j in range(1, k+1):
            e = basis(y, [{0}, {0} | adj[0]][:j])
            f = basis(x, [{n-1}, {n-1} | {i for i in range(n) if n-1 in adj[i]}][:j])
            t0, tau, left, scdet, zi, residual, jacobi = compress(e, f)
        if d <= 2:
            return None
        result = (
            1000*low//energy,
            per_mille(lambda a: lead >= a*energy/1000 or
                      ((a*energy/1000-lead)/count)**count <= fact),
            1000*(max(low, old)+(d-1)*old)//energy if old else None,
            1000*t0//energy,
            per_mille(lambda a: t0 >= a*energy/1000 or
                      ((a*energy/1000-t0)/left)**left <= scdet),
            per_mille(lambda a: corrected_sign(a*energy/1000-tau-g*g*zi,
                                              left, scdet, g) <= 0),
            per_mille(lambda a: energy-residual >= a*energy/1000 or
                      ((a*energy/1000-energy+residual)/left)**left <= jacobi))
        return result

    table = {
        (5, 'control'): (250, 971, 281, 517, 977, 998, 900),
        (5, 'sharp'): (200, 968, None, 412, 973, 994, 779),
        (5, 'unequal'): (106, 276, None, 312, 414, 554, 665),
        (7, 'control'): (166, 983, 184, 339, 985, 997, 660),
        (7, 'sharp'): (142, 982, None, 290, 984, 996, 576),
        (7, 'unequal'): (75, 274, None, 224, 364, 455, 499),
        (9, 'control'): (125, 989, 135, 253, 990, 997, 503),
        (9, 'sharp'): (111, 989, None, 224, 990, 997, 450),
        (9, 'unequal'): (58, 290, None, 174, 352, 419, 393),
    }
    for q in (2, 5, 6, 7, 8, 9):
        for kind in ('control', 'sharp', 'unequal'):
            row = run(q, kind)
            if (q, kind) in table:
                assert row == table[q, kind]
    print("Bilateral: 18 pairs, 36 stationary laws, two-sided minors and inverse floors passed.")


def log_identity(terms):
    """Verify sum coeff*log(base)=0. Refine integer factors by gcd, no huge powers."""
    from math import gcd
    factors = {}

    def add(n, w):
        if n > 1 and w:
            factors[n] = factors.get(n, 0)+w
            if not factors[n]:
                del factors[n]

    for w, value in terms:
        assert value > 0
        add(value.numerator, w)
        add(value.denominator, -w)
    while factors:
        pair = next(((i, j, gcd(i, j)) for i, j in combinations(factors, 2)
                     if gcd(i, j) > 1), None)
        assert pair, factors
        i, j, d = pair
        wi, wj = factors.pop(i), factors.pop(j)
        add(d, wi+wj)
        add(i//d, wi)
        add(j//d, wj)


def entropy(g, q, p, deterministic):
    n = len(g)
    rev = reverse(g)
    r = [[F(int(j in row), len(row)) if not deterministic else F(j == min(row))
          for j in range(n)] for row in g]
    masses = [sum(p[i] for i in row) for row in rev]
    slack = [1-p[j]-q*masses[j] for j in range(n)]
    assert min(slack) >= 0 and max(p) < 1
    k = [[p[i]*r[i][j]/(1-p[j]) for i in range(n)] for j in range(n)]
    assert max(map(sum, k)) <= F(1, q)
    z = mv(inverse([[v+(i == j) for j, v in enumerate(row)] for i, row in enumerate(k)]),
           list(map(sum, k)))
    assert sum(z) == 1 and min(z) >= 0 and q*max(z) <= 1
    norm = 1-dot(p, z)
    mu = [u*(1-v)/norm for u, v in zip(p, z, strict=True)]
    nu = [(1-u)*v/norm for u, v in zip(p, z, strict=True)]
    response = [[z[j]*(i != j)/(1-z[i]) for j in range(n)] for i in range(n)]
    assert sum(mu) == sum(nu) == 1 and min(mu+nu) >= 0
    assert all(sum(row) == 1 and not row[i] for i, row in enumerate(response))
    assert mv(transpose(r), mu) == mv(transpose(response), mu) == nu
    logs = [(-1, F(q))]
    for j, v in enumerate(nu):
        if v:
            assert masses[j] > 0
            logs.append((-v, 1+slack[j]/(q*masses[j])))
        for i in range(n):
            a, b = r[i][j], response[i][j]
            if b:
                logs.append((-mu[i]*b, b))
            if mu[i]*a:
                assert b and p[i] and i in rev[j] and v
                logs += [(mu[i]*a, a), (-mu[i]*a, (mu[i]*a/v)/(p[i]/masses[j]))]
    log_identity(logs)


def selector(g, q):
    mat, n = score(g, q), len(g)
    inv = inverse(mat)
    x, y = list(map(sum, inv)), list(map(sum, transpose(inv)))
    W = sum(x)
    assert min(x+y) > 0 and W == sum(y)
    p = [v/W for v in y]
    norm = max(sum(abs(t) for t in row) for row in inv)
    rho = min(F(1, 2), min(p)/(8*norm))
    assert rho >= F(1, 8*n**3*(n*q)**(3*n))
    a = [rho*min(x)/v for v in x]
    assert len(set(t*v for t, v in zip(a, x, strict=True))) == 1
    target = [[1/W-(i == j)*a[i] for j in range(n)] for i in range(n)]
    P = mul(target, inverse(score(g, q, a)))
    assert min(map(min, P)) > 0 and all(sum(row) == 1 for row in P)
    assert mv(transpose(P), p) == p and mul(P, score(g, q, a)) == target
    half = [[2*(i == j)-v for j, v in enumerate(row)] for i, row in enumerate(P)]
    Ps = mul(inverse(half), P)
    assert all(sum(row) == 1 for row in Ps) and min(map(min, Ps)) > 0
    ha = [v/2 for v in a]
    assert mul(Ps, score(g, q, ha)) == [[1/W-(i == j)*ha[i] for j in range(n)]
                                         for i in range(n)]
    # An independent kernel with stationary law p, retaining a diagonal atom.
    B = [[(F(i == j)+p[j])/2 for j in range(n)] for i in range(n)]
    mixture = mul(B, P)
    assert mv(transpose(B), p) == mv(transpose(mixture), p) == p
    assert mul(mixture, score(g, q, a)) == [[1/W-B[i][j]*a[j] for j in range(n)]
                                             for i in range(n)]
    if W >= 1:
        for mode in (False, True):
            entropy(g, q, p, mode)
    return P, a, W, p


def profile(g, q, a, t, c):
    """Both strategies for the minimax profile from a rational packing LP."""
    n = len(g)
    if t == 0:
        return max(c), [F(0)]*n
    cost = [[t*k+v for k, v in zip(row, c, strict=True)] for row in score(g, q, a)]
    mass, u, w = packing(cost, [1]*n)
    assert sum(w) == mass > 0
    return 1/mass, [t*v/mass for v in u]


def check_selectors():
    count = profiles = strict = 0
    for q in (2, 3, 5, 7):
        m = q+1
        g, x = chain(m, 2)
        P, a, W, p = selector(g, q)
        assert W == 1 and x == p and len(set(a)) > 1
        count += 1
        control = selector(cycle(q), q)
        assert control[2] < 1
        count += 1
        base = cycle(m)
        children = [cycle(m), cycle(m)]+[[set()] for _ in range(m-2)]
        old, blocks = substitute(base, children)
        old_P, old_a, W, old_p = selector(old, q)
        assert W == 1
        n = len(old)
        graph = [set(row) for row in old]
        graph[0].remove(m)
        P, a, W, p = selector(graph, q)
        assert W > 1
        count += 2
        loads = mul(old_P, score(graph, q, old_a))
        assert all(loads[i][j]+(i == j)*old_a[j] == 1-q*old_P[i][0]*(j == m)
                   for i in range(n) for j in range(n))
        # The intact selector retains a valid entropy certificate after deletion.
        entropy(graph, q, old_p, False)
        for trial in (0, 1, 2):
            a = [F(1+i % 4, 7) for i in range(n)]
            c = [F((i+trial) % 5, 19) for i in range(n)] if trial == 0 else [
                a[i]*(i == trial) for i in range(n)]
            t = F(trial+2, 3)
            full, u = profile(old, q, a, t, c)
            masses = [sum(u[j] for j in block) for block in blocks]
            local, lifted = [], []
            for b, h, mass in zip(blocks, children, masses, strict=True):
                value, law = profile(h, q, [a[j] for j in b], mass, [c[j] for j in b])
                local.append(value)
                lifted += law
            ext = mv(transpose(score(base, q, [1]*m)), masses)
            assert full == max(i+j for i, j in zip(local, ext, strict=True))
            assert sum(lifted) == t
            assert full == max(i+j for i, j in zip(mv(transpose(score(old, q, a)), lifted),
                                                   c, strict=True))
            assert profile(graph, q, a, t, c)[0] <= full
            profiles += 1
        # Several deleted marks, each expanded slot incident with a deletion.
        children = [cycle(m)]*m
        joint, cells = substitute(cycle(m), children)
        for i in range(m):
            joint[cells[i][0]].remove(cells[(i+1) % m][0])
        structure(joint, q, m, False)
        intact_x = [F(1, m*m)]*(m*m)
        losses = [1-v for v in mv(score(joint, q), intact_x)]
        assert min(losses) == 0 and max(losses) == F(q, m*m)
        if q <= 5:
            assert packing(score(joint, q), [1]*(m*m))[0] > 1
        strict += 1
    print(f"Diagonals: {count} selectors, {profiles} profile compositions, "
          f"{strict} multi-deletion families, 28 exact entropy identities.")



def check_rectangles():
    cases = pairs = 0
    for q in (2, 3, 5, 7):
        m = q+1
        for d in (1, 2):
            s = q*d+1
            for k in range(max(1, q-2), q):
                intact, blocks = substitute(cycle(m), [cycle(s, d)]*2+[[set()]]*(m-2))
                g = [set(row) for row in intact]
                for i in range(s):
                    for j in range(s):
                        if (i+d-1)//d+((-j) % s+d-1)//d <= k:
                            g[i].remove(s+j)
                g[s].add(0)
                pairs += structure(g, q, m, True)
                assert max(len(a-b) for a, b in zip(intact, g, strict=True)) == k*d+1
                c = F(1, m*s)
                old = [c]*(2*s)+[F(1, m)]*(m-2)
                u = old[:]
                u[s], u[2*s-1] = F(0), 2*c
                n = len(g)
                assert mv(transpose(score(intact, q)), old) == [1]*n
                assert mv(transpose(score(g, q)), old)[0] == 1+q*c
                val = mv(transpose(score(g, q)), u)
                assert sum(u) == 1 and max(val) <= 1
                assert all(val[s+(-j) % s] < 1 for j in range(d+1))
                assert set(g[2*s-d]) == {s+(-j) % s for j in range(d)} | {2*s}
                assert packing(score(g, q), [1]*n)[0] > 1
                cases += 1
    print(f"Reversed joins: {cases} strict primal-dual LPs, {pairs} pair closures.")



def check_nonuniform():
    count = 0
    for q in (2, 3, 5, 7, 11, 19):
        m = q+1
        for h in (24, 32, 48):
            n, ell = m+2*h*q, h//2
            t = F(1, m**(h+1))
            eta = 1-F(1, m**(2*h))/(1-F(-1, q)**m)
            delta = q*t*t/eta
            slack = 8*delta/t
            lo = F(1, 2*q)
            assert 1+F(q*q, q-1) <= 2*m and F(q, q-1) <= 2
            for _ in range(ell):
                lo = (lo-2*slack)/(2*m)
            bound = F(1, 2*q*(2*m)**ell)-2*slack/(2*m-1)
            assert lo >= bound > 0
            assert 2*m*(F(1, m**(ell+2))+2*t+delta/bound) < F(1, n)
            count += 1
    print(f"Non-uniform obstruction: {count} exact mass bounds stricter than 1/n.")


if __name__ == "__main__":
    check_determinants()
    check_faces()
    near_checks()
    check_reversals()
    check_interval_perturbation()
    check_nonuniform()
    check_rectangles()
    check_selectors()
    check_bilateral()
    print("PASS — exact arithmetic throughout.")

