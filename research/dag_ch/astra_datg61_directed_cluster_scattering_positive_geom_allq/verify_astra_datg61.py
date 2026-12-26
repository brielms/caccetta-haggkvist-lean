#!/usr/bin/env python3
"""Pillar 61. Finite arithmetic checks, independent of all local project libraries."""


def check_cluster():
    """Direct extended-matrix mutation against the formulas in Sections 2 and 3."""
    from math import comb, prod

    def eye(n):
        return [tuple(int(i == j) for i in range(n)) for j in range(n)]

    def neg(v):
        return tuple(-x for x in v)

    def interval(m, d=1):
        return [tuple(int(0 < (j-i) % m <= d) - int(0 < (i-j) % m <= d)
                      for j in range(m)) for i in range(m)]

    def mutate(b, word, y=None):
        n = len(b)
        t = b + eye(n)
        g = eye(n)
        den = list(map(neg, g))
        f = [1] * n
        if y is None:
            y = [1] * n
        for k in word:
            pivot = tuple(row[k] for row in t[n:])
            sign = 1 if max(pivot) > 0 else -1
            assert min(sign * x for x in pivot) >= 0 and any(pivot)
            plus = [(j, x) for j, x in enumerate(t[k]) if x > 0]
            minus = [(j, -x) for j, x in enumerate(t[k]) if x < 0]
            terms = plus if sign == 1 else minus
            g[k] = tuple(-g[k][i] + sum(a * g[j][i] for j, a in terms)
                         for i in range(n))
            den[k] = tuple(-den[k][i] + max(sum(a * den[j][i] for j, a in side)
                                            for side in (plus, minus))
                           for i in range(n))
            # Exchange at x=1, evaluated before the pivot using the full column.
            vals = f + y
            numerator = sum(prod(v ** (s * row[k]) for row, v in zip(t, vals)
                                 if s * row[k] > 0) for s in (1, -1))
            f[k], rem = divmod(numerator, f[k])
            assert rem == 0
            t = [tuple(-a if i == k or j == k else
                       a + max(row[k], 0) * max(t[k][j], 0)
                       - max(-row[k], 0) * max(-t[k][j], 0)
                       for j, a in enumerate(row)) for i, row in enumerate(t)]
            c = list(zip(*t[n:]))
            yield k, pivot, c, g[:], den[:], f[:]

    # Exhaust every variable on each tested cycle by rotating the prefix.
    for m in range(3, 11):
        b = interval(m)
        unit = eye(m)
        y = list(range(2, m + 2))
        for a in range(m):
            word = [(a + i) % m for i in range(m-1)]
            fq = total = 1
            for r, (k, pivot, _, g, den, f) in enumerate(mutate(b, word, y), 1):
                fq *= y[k]
                total += fq
                assert f[k] == total
                assert den[k] == pivot == tuple(int((i-a) % m < r) for i in range(m))
                expected = tuple(-int(i == a) + int(r < m-1 and i == (a+r) % m)
                                 for i in range(m))
                assert g[k] == expected
        green = list(range(m)) + list(range(m-3, -1, -1))
        rword = [0] + list(range(m-1, 2, -1))
        single = rword + [2] + rword[::-1] + [1] + rword
        assert (len(green), len(single)) == (2*m-2, 3*m-4)
        for word in (green, single):
            for k, pivot, c, g, _, _ in mutate(b, word):
                if word is single:
                    assert pivot in (unit[k], neg(unit[k]))
                else:
                    assert min(pivot) >= 0
            assert g == c and set(c) == set(map(neg, unit))
            if word is single:
                assert c == list(map(neg, unit))

    # Path trees and their tropical lift on long acyclic interval segments.
    for q, d in ((2, 2), (5, 2), (3, 3), (2, 4)):
        n = q*d + 1
        b = interval(n, d)
        size = n-d
        y = [i % 3 + 1 for i in range(n)]
        counts, values, heights = [], [], []
        for j, pivot, c, g, den, f in mutate(b, range(size), y):
            prev = range(max(0, j-d), j)
            p = tuple(int(i == j) + sum(counts[k][i] for k in prev) for i in range(n))
            counts.append(p)
            assert pivot == den[j] == p
            values.append(prod(v ** a for v, a in zip(y, p)) + prod(values[k] for k in prev))
            assert values[-1] == f[j]
            heights.append([max(sum(p[i] * b[i][x] for i in range(size)),
                                sum(heights[k][x] for k in prev)) for x in range(n)])
            assert g[j] == tuple((-p[x] + sum(p[max(0, x-d):x])) if x < size
                                 else heights[j][x] for x in range(n))
        for j in range(size):
            assert c[j] == tuple(-counts[j][i] + sum(counts[k][i]
                                   for k in range(j+1, min(j+d+1, size))) for i in range(n))
        for x in range(size, n):
            assert c[x] == tuple(int(i == x) - sum(c[j][i] * heights[j][x]
                                  for j in range(size)) for i in range(n))

    # Equal-cycle substitutions. Verify nontrivial cross-module columns directly.
    def substitute(base, child):
        m, t = len(base), len(child)
        return [tuple(base[i//t][j//t] if i//t != j//t else child[i % t][j % t]
                      for j in range(m*t)) for i in range(m*t)]

    for m in (3, 4, 5):
        child = interval(m)
        pair = substitute([(0, 1), (-1, 0)], child)
        w = list(range(m)) + list(range(m-3, -1, -1))
        v = [m + i for i in w]
        for word in (v+w, w+v):
            # Only the correct order has to be green. Stop a wrong order at
            # its first red pivot or at the endpoint to avoid large degrees.
            all_green = True
            for k, pivot, c, g, _, _ in mutate(pair, word):
                all_green &= min(pivot) >= 0
                if not all_green:
                    break
            assert (all_green and all(max(col) <= 0 for col in c)) == (word == v+w)
        tower = substitute(child, child)
        for k, pivot, c, g, den, f in mutate(tower, range(m-1)):
            assert g[k][m:] == tuple((k+1) * int(x < 2*m) for x in range(m, m*m))
        for x in range(m, m*m):
            assert c[x] == tuple(int(i == x) - int(x < 2*m) *
                                  sum((j+1) * c[j][i] for j in range(m-1))
                                  for i in range(m*m))

    # Test the infinite ray on both intervals and two-level towers.
    for b, labels in [(interval(11, 2), [0, 1, 2]), (interval(13, 3), [0, 1, 2]),
                      (substitute(interval(4), interval(4)), [0, 1, 4])]:
        n = len(b)
        y = [2 + (i % 4) for i in range(n)]
        a = y[labels[0]] * (1 + y[labels[1]])
        r = prod(y[i] for i in labels)
        word = [labels[1]] + [labels[0], labels[2]] * 6
        for t, (j, pivot, c, g, den, f) in enumerate(mutate(b, word, y)):
            if not t:
                continue
            assert tuple(pivot[i] for i in labels) == (t, t-1, t-1)
            assert tuple(den[j][i] for i in labels) == (t, t, t-1)
            assert tuple(g[j][i] for i in labels) == (-t, 0, t+1)
            assert c[j] == neg(pivot)
            assert f[j] == 1 + sum(comb(t-l, k) * comb(k+l-1, l) * a**k * r**l
                                    for k in range(1, t+1) for l in range(t-k+1))
            for x in set(range(n)) - set(labels):
                u = [b[i][x] for i in labels]
                alpha = u[0] + max(0, u[1])
                assert g[j][x] == max(0, t*alpha, alpha+(t-1)*sum(u))
                assert den[j][x] == pivot[x] == 0
    # Independent BFS using only C and the cycle form, with singleton pivots.
    for m in range(3, 7):
        start = tuple(eye(m))
        goal = tuple(map(neg, start))
        queue = [start]
        dist = {start: 0}
        for state in queue:
            if state == goal:
                break
            for k, v in enumerate(state):
                if sum(map(abs, v)) != 1:
                    continue
                assert abs(v[k]) == 1
                out = []
                for j, w in enumerate(state):
                    mult = max(0, w[(k+1) % m] - w[(k-1) % m])
                    out.append(neg(v) if j == k else tuple(a+mult*b for a,b in zip(w,v)))
                nxt = tuple(out)
                if nxt not in dist:
                    dist[nxt] = dist[state] + 1
                    queue.append(nxt)
        assert dist[goal] == 3*m-4

    # Signed binomial expansion for mixed words, checked at integer y.
    def binomial(n, k):
        return comb(n, k) if n >= 0 else (-1)**k * comb(k-1-n, k)

    def check_expansion(b, word):
        n = len(b)
        y = [2 + i % 3 for i in range(n)]
        coeff, powers, degrees, weights = [], [], [0]*n, []
        points = []
        c = eye(n)
        for k, v, new_c, _, _, f in mutate(b, word, y):
            sign = 1 if max(v) > 0 else -1
            p = [sign*x for x in v]
            weights.append(sum(p))
            points.append(prod(z**a for z, a in zip(y, p)))
            row = [sum(p[i]*b[i][h]*w[h] for i in range(n) for h in range(n))
                   for w in c]
            coeff.append([-sum(x*z for x,z in zip(row, t)) for t in powers])
            for t in powers:
                t[k] = sum(max(x, 0)*z for x,z in zip(row, t))-t[k]
            powers.append(list(eye(n)[k]))
            degrees[k] = max(sum(max(x, 0)*z for x,z in zip(row, degrees)),
                             sum(p)+sum(max(-x, 0)*z for x,z in zip(row, degrees))) - degrees[k]
            c = new_c

        def expand(exponents, bound):
            if not exponents:
                return 1
            i = len(exponents)-1
            value = 0
            for u in range(bound//weights[i]+1):
                factor = binomial(exponents[i], u)
                if factor:
                    prev = [x + u*a for x,a in zip(exponents[:-1], coeff[i])]
                    value += factor * points[i]**u * expand(prev, bound-u*weights[i])
            return value

        for j in range(n):
            assert expand([t[j] for t in powers], degrees[j]) == f[j]

    mixed = substitute(interval(3), interval(3))
    for word in ([0, 3, 0, 1], [0, 1, 3, 1], [0, 3, 3, 1], [1, 3, 6, 0]):
        check_expansion(mixed, word)
    print("cluster words, acyclic sweeps, tropical lifts and tower rays passed")


def check_scattering():
    """Exact probes for §§4–5. The variable t is specialized in the rationals."""
    from fractions import Fraction
    from itertools import combinations, product
    from math import prod

    def pairs(n):
        return tuple((i, (i + 1) % n) for i in range(n))

    def dot(a, b):
        return sum(i * j for i, j in zip(a, b))

    def skew(edges, a, b):
        return sum(a[i] * b[j] - b[i] * a[j] for i, j in edges)

    def c(t, k):
        return t**k / prod(t**(2 * j) - 1 for j in range(1, k + 1))

    def hall(t, edges, a):
        return t**sum(a[i] * a[j] for i, j in edges) * prod(c(t, k) for k in a)

    def choose(t, h, k):
        if h < k:
            return Fraction(0)
        return sum((t**sum(h - 1 - 2*j for j in subset)
                    for subset in combinations(range(h), k)), Fraction(0))

    def theta(t, edges, m, degrees, cycle=False):
        # Solve P * theta = Z_(m,0) * P in increasing total degree.
        all_one = (1,) * len(m)
        data = {b: hall(t, edges, b) for b in degrees}
        if cycle:
            data[all_one] -= t**2 / (t**2 - 1)
        ans = {}
        for d in sorted(data, key=sum):
            val = t**dot(m, d) * data[d]
            for a in product(*(range(j+1) for j in d)):
                if not any(a):
                    continue
                b = tuple(i-j for i, j in zip(d, a))
                val -= data[a] * ans[b] * t**(-skew(edges, a, b) - dot(a, m))
            ans[d] = val
            upper = [m[i] + sum(d[v] for u, v in edges if u == i)
                     for i in range(len(m))]
            want = prod(choose(t, h, k) for h, k in zip(upper, d))
            if cycle and d == all_one:
                want -= choose(t, 1 + sum(m), 1)
            assert val == want

    def middle(t, edges, weight, correct=False):
        # On the squarefree box only the full set has zero weight.
        small = {}
        n = len(weight)
        for size in range(1, n+1):
            for inds in combinations(range(n), size):
                d = tuple(int(i in inds) for i in range(n))
                val = hall(t, edges, d)
                if correct and size == n:
                    val -= t**2 / (t**2 - 1)
                for k in range(1, size):
                    for sub in combinations(inds, k):
                        a = tuple(int(i in sub) for i in range(n))
                        b = tuple(i-j for i, j in zip(d, a))
                        if dot(weight, a) < 0 < dot(weight, b):
                            val -= small[a] * small[b] * t**(-skew(edges, a, b))
                if size < n:
                    assert dot(weight, d) != 0
                small[d] = val
        return small[(1,)*n]

    def tree_flow(n, f, weight):
        # Endpoint divergences give a second, independent thin-wall count.
        flow = list(weight)
        left = set(f)
        while left:
            for vertex in range(n):
                incident = [edge for edge in left if vertex in edge]
                if len(incident) == 1:
                    u, v = incident[0]
                    if (flow[vertex] if vertex == v else -flow[vertex]) <= 0:
                        return False
                    flow[u+v-vertex] += flow[vertex]
                    flow[vertex] = 0
                    left.remove((u, v))
                    break
            else:
                return False
        return not any(flow)

    def walls(t, edges, weight):
        n = len(weight)
        bad = [set(s) for k in range(1, n) for s in combinations(range(n), k)
               if sum(weight[i] for i in s) < 0]
        count, trees, vertices = 0, 0, 0
        for k in range(len(edges) + 1):
            for f in combinations(edges, k):
                accepted = all(any(i in s and j not in s for i, j in f)
                               for s in bad)
                if accepted:
                    count += (t**2-1)**k
                    trees += int(k == n-1)
                vertices += int(k == n-1 and tree_flow(n, f, weight))
        assert vertices == trees
        assert middle(t, edges, weight) == t**(n-len(edges)) * count / (t**2-1)**n
        return trees

    def connected(s, edges):
        seen = {s[0]}
        for _ in range(len(s)):
            for i, j in edges:
                if i in s and j in s and (i in seen or j in seen):
                    seen.update((i, j))
        return len(seen) == len(s)

    for t in (Fraction(2), Fraction(3, 2)):
        for k in range(1, 10):
            assert k*c(t, k) == sum((-1)**(j-1) * c(t, k-j) / (t**j-t**(-j))
                                    for j in range(1, k+1))
        assert walls(t, ((0, 1),), (-1, 1)) == 1
        assert walls(t, ((0, 1),), (1, -1)) == 0
        dense = tuple(combinations(range(4), 2))
        assert walls(t, dense, (-7, 1, 2, 4)) > 1
        assert walls(t, dense, (7, -1, -2, -4)) == 0
        join = ((0, 2), (0, 3), (1, 2), (1, 3))
        assert walls(t, join, (-1, -4, 2, 3)) == 2
        theta(t, dense, (1, 0, 2, 1),
              [a for a in product(range(6), repeat=4) if sum(a) <= 5])
        for q in range(2, 7):
            n = q+1
            weight = tuple(1 << i for i in range(q)) + (1-(1 << q),)
            cyc = pairs(n)
            assert middle(t, cyc, weight) == t**2 / (t**2-1)
            assert middle(t, cyc, weight, True) == 0
            theta(t, cyc, tuple(i % 3 for i in range(n)),
                  list(product((0, 1), repeat=n)), True)
        # An internal child edge, a two-by-two join and a mixed shortest cycle.
        base = pairs(3)
        children = ((0, 1), (2, 3), (4,))
        total = ((0, 1),) + tuple((u, v) for i, j in base
                                  for u in children[i] for v in children[j])
        for a in product(range(3), repeat=5):
            if sum(a) > 3:
                continue
            b = a[::-1]
            bar = lambda v: tuple(sum(v[k] for k in group) for group in children)
            assert skew(total, a, b) == skew(base, bar(a), bar(b)) + skew(((0,1),), a, b)
            assert hall(t, total, a) == (hall(t, ((0,1),), a) *
                                         t**sum(bar(a)[i]*bar(a)[j] for i,j in base))
    for q in range(2, 7):
        for d in (1, 2):
            n = q*d+1
            edges = tuple((i, (i+h) % n) for i in range(n) for h in range(1, d+1))
            for r in range(1, q+1):
                assert sum(connected(s, edges) for s in combinations(range(n), r)) == n*d**(r-1)
    print("Scattering: exact Hall and theta products, cycle subtraction, flow vertices and thin walls passed.")


def check_geometry():
    """H to V conversion, two triangulations, residues, joins and clipping."""
    from fractions import Fraction as F
    from itertools import combinations, product
    from math import factorial, prod
    from functools import lru_cache

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    def elimination(rows, rhs=None):
        # Determinant and solution in the square case, rank in every case.
        a = [list(map(F, row)) for row in rows]
        m, n = len(a), len(a[0])
        if rhs is not None:
            for r, b in zip(a, rhs):
                r.append(F(b))
        det, rank = F(1), 0
        for col in range(n):
            pivot = next((i for i in range(rank, m) if a[i][col]), None)
            if pivot is None:
                det = F(0)
                continue
            if rank != pivot:
                a[pivot], a[rank] = a[rank], a[pivot]
                det = -det
            v = a[rank][col]
            det *= v
            a[rank] = [x/v for x in a[rank]]
            for i in range(m):
                if i != rank and a[i][col]:
                    v = a[i][col]
                    a[i] = [x-v*y for x, y in zip(a[i], a[rank])]
            rank += 1
        return rank, det, tuple(r[-1] for r in a)

    def unit(n, i, sign=1):
        return tuple(sign*int(j == i) for j in range(n))

    def triangulate(ineq, reverse=False):
        n = len(ineq[0][0])
        points = set()
        for subset in combinations(ineq, n):
            a, b = zip(*subset)
            rank, _, u = elimination(a, b)
            if rank == n and all(dot(row, u) <= c for row, c in ineq):
                points.add(u)
        points = sorted(points, reverse=reverse)
        walls = {frozenset(i for i, p in enumerate(points) if dot(row, p) == c)
                 for row, c in ineq}

        @lru_cache(None)
        def dim(face):
            if not face:
                return -1
            return elimination([(1,)+points[i] for i in face])[0]-1

        @lru_cache(None)
        def pull(face):
            d = dim(face)
            if d == 0:
                return (tuple(face),)
            i = min(face)
            sides = {w & face for w in walls if i not in w and dim(w & face) == d-1}
            return tuple((i,)+rest for side in sides for rest in pull(side))

        all_ids = frozenset(range(len(points)))
        assert dim(all_ids) == n
        data = []
        for simplex in pull(all_ids):
            vs = tuple(points[i] for i in simplex)
            size = abs(elimination([(1,)+v for v in vs])[1])
            assert size > 0 and len(vs) == n+1
            data.append((vs, size))
        return points, data

    def canonical(mesh, z):
        return sum(d / prod(1-dot(x, z) for x in vs) for vs, d in mesh)

    def columns(rows, q):
        return [tuple(int(i == j)+q*(j in row) for i, row in enumerate(rows))
                for j in range(len(rows))]

    def ort(n):
        return [(unit(n, i, -1), 0) for i in range(n)]

    def score_test(rows, q, regular=False):
        n = len(rows)
        cols = columns(rows, q)
        ineq = ort(n) + [(col, 1) for col in cols]
        pts, mesh = triangulate(ineq)
        _, other = triangulate(ineq, True)
        beta = max(map(sum, pts))
        assert beta > 0
        v = 1/beta
        face = [u for u in pts if sum(u) == beta]
        order = elimination([(1,)+u for u in face])[0]
        for cells in (mesh, other):
            assert max(sum(sum(u) == beta for u in vs) for vs, _ in cells) == order
        for z in ([F(0)]*n, [F(i-2, 4*n*n) for i in range(n)], [v/2]*n):
            value = canonical(mesh, z)
            assert value == canonical(other, z) > 0
            # Common denominator and adjoint, independently clearing facets.
            den = {u: 1-dot(u, z) for u in pts}
            adj = sum(d*prod(den[u] for u in pts if u not in vs) for vs, d in mesh)
            assert value * prod(den.values()) == adj
        if regular:
            assert v == order == 1
            det = elimination(cols)[1]
            limit = sum(d/prod(1-sum(u) for u in vs if sum(u) != beta)
                        for vs, d in mesh if face[0] in vs)
            assert limit == n**n/abs(det)
            if all(len(row) == 1 for row in rows):
                assert len(pts) == 2**n and len(mesh) == factorial(n)
                assert det == 1-(-q)**n
        return v

    for q, d in [(2, 1), (3, 1), (4, 1), (2, 2)]:
        n = q*d+1
        rows = [{(i+j) % n for j in range(1, d+1)} for i in range(n)]
        score_test(rows, q, True)
    assert score_test([{1}, {2}, set()], 2) == F(2, 3)
    assert score_test([{2}, {2}, {3}, {0, 1}], 2) < 1
    # Join of a three-cycle, a two-vertex chain and a singleton over C_3.
    parts = [[{1}, {2}, {0}], [{1}, set()], [set()]]
    ids = [[0, 1, 2], [3, 4], [5]]
    rows = [{ids[i][x] for x in row} | set(ids[(i+1) % 3])
            for i, child in enumerate(parts) for row in child]
    q = 2
    cols = columns(rows, q)
    child_cols = [columns(child, q) for child in parts]
    sols = [elimination(c, [1]*len(c)) for c in child_cols]
    a = [sum(s[2]) for s in sols]
    assert elimination(cols)[1] == prod(s[1] for s in sols)*(1+q**3*prod(a))
    for p in product(range(3), repeat=6):
        mass = [sum(p[i] for i in group) for group in ids]
        heights = [max(dot(col, [p[i] for i in group]) for col in cc)
                   for cc, group in zip(child_cols, ids)]
        assert max(dot(col, p) for col in cols) == max(
            heights[i]+q*mass[i-1] for i in range(3))
    # Exact box volumes from vertices independently of inclusion-exclusion.
    for q, n, t in [(2, 3, F(3, 2)), (3, 3, F(5, 2)), (3, 4, F(3))]:
        box = ort(n) + [(unit(n, i), 1) for i in range(n)]
        rows = [{(i+1) % n} for i in range(n)]
        caps = [(c, t) for c in columns(rows, q)]
        def volume(ineq):
            return sum(d for _, d in triangulate(box+ineq)[1])/factorial(n)
        assert volume([((1,)*n, t)]) == cube(n, t)
        assert volume([((1,)+(q,)*(n-1), t)]) == single(n-1, t, q)
        assert volume(caps) >= single(1, t, q)**n

    # Barycentric dlog coordinates from the star network.
    for n in range(1, 8):
        w = [F(i+1, (n+1)**2) for i in range(n)]
        free = 1-sum(w)
        jac = [[F(i == j)/w[i]+1/free for j in range(n)] for i in range(n)]
        assert elimination(jac)[1]*free*prod(w) == 1
    print("Geometry: triangulations, adjoints, poles, determinant, network and clipped volumes passed.")


def cube(n, t):
    """Volume of [0,1]^n cut by sum <= t."""
    from fractions import Fraction as F
    from math import comb, factorial
    return sum((-1)**i*comb(n, i)*max(F(t)-i, 0)**n
               for i in range(min(n, int(t))+1))/factorial(n)


def single(k, t, q):
    """Volume for one column, including the diagonal."""
    from fractions import Fraction as F
    from math import comb, factorial
    return sum((-1)**i*comb(k, i)*(max(F(t)-q*i, 0)**(k+1)
                                   - max(F(t)-q*i-1, 0)**(k+1))
               for i in range(min(k, int(t)//q)+1))/(q**k*factorial(k+1))


def check_certificates():
    from fractions import Fraction as F
    from math import factorial
    from itertools import combinations, product

    def incoming(rows):
        ret = [set() for _ in rows]
        for i, row in enumerate(rows):
            for j in row:
                ret[j].add(i)
        return ret

    def step(prev, inc, q):
        return [max(F(0), F(1+q*len(col)-len(inc), q-1) +
                    F(q, q-1)*sum(prev[i] for i in col)) for col in inc]

    def tropical(rows, q):
        inc = incoming(rows)
        n = len(inc)
        v = [F(0)]*n
        for _ in range(n):
            new = step(v, inc, q)
            if new == v:
                break
            v = new
        if step(v, inc, q) != v:
            return None
        debit = [sum((v[j]/len(inc[j]) for j in row), F(0)) for row in rows]
        if max(debit) >= 1:
            return None
        h = [1+x-y for x, y in zip(v, debit)]
        load = [h[j]+q*sum(h[i] for i in col) for j, col in enumerate(inc)]
        assert sum(h) == n and min(h) > 0 and max(load) <= n
        assert all(load[j] <= n-debit[j] for j in range(n))
        if max(v) > 0:
            assert min(load) < n
        return v, h, load

    # Independently enumerate the exponent vectors of the reversed sweep
    # polynomial on small incoming walk trees, including repeated labels.
    def direct_tree(inc, root, s, q):
        nodes = [(root, -1, 0)]
        for k, (j, _, dep) in enumerate(nodes):
            if dep+1 < s:
                nodes.extend((i, k, dep+1) for i in inc[j])
        w = [F(q, q-1)**dep*F(1+q*len(inc[i])-len(inc), q-1)
             for i, _, dep in nodes]
        return max(sum((wt*x for wt, x in zip(w, b)), F(0))
                   for b in product((0, 1), repeat=len(nodes))
                   if all(not b[k] or b[p] for k, (_, p, _) in enumerate(nodes) if k))

    for q in range(2, 9):
        n = q+1
        cycle = [{(i+1) % n} for i in range(n)]
        v, h, cap = tropical(cycle, q)
        assert not any(v) and h == [1]*n and cap == [n]*n
        assert single(1, n, q)**n == cube(n, n) == 1
        # Add a duplicated predecessor to one rim column as an extra source.
        rows = cycle+[{0, 1}]
        inc = incoming(rows)
        a = [F(0)]*len(rows)
        for s in range(1, 4):
            a = step(a, inc, q)
            assert a == [direct_tree(inc, j, s, q) for j in range(len(rows))]
        assert tropical(rows, q) is None

    # Tropical stabilization can take arbitrarily many rounds even on
    # successful examples. Check the actual stopping time, not just a bound.
    for q, b in [(2, 1), (2, 6), (5, 4), (7, 3)]:
        k = (b+2)*(2**b)
        n = q*k
        rows = [{(i+1) % n} for i in range(n)]
        for i in range(n-k+1, n):
            rows[i].update(range(b))
        rows[n-k].add(0)
        inc = incoming(rows)
        state = [F(0)]*n
        ratio = F(q, q-1)
        for s in range(1, b+1):
            state = step(state, inc, q)
            assert state[b-1] == ratio**s - 1
        assert state == [ratio**(j+1)-1 for j in range(b)] + [0]*(n-b)
        assert step(state, inc, q) == state == tropical(rows, q)[0]

    def masks(rows):
        return [sum(1 << j for j in row) for row in rows]

    def bits(x):
        while x:
            u = x & -x
            yield u.bit_length()-1
            x ^= u

    def check_graph(rows, q):
        n = len(rows)
        inc = incoming(rows)
        assert len(set(map(len, rows))) > 1
        assert any(len(a) != len(b) for a, b in zip(rows, inc))
        assert 1+q*max(map(len, inc)) > n
        assert all(i not in row and not row & inc[i] for i, row in enumerate(rows))
        out, back = masks(rows), masks(inc)
        full = (1 << n)-1
        # Forward and reverse reachability from 0, then girth by BFS.
        for direction in (out, back):
            seen = todo = 1
            while todo:
                nxt = 0
                for j in bits(todo):
                    nxt |= direction[j]
                todo = nxt & ~seen
                seen |= todo
            assert seen == full
        for i in range(n):
            seen = todo = 1 << i
            for _ in range(q):
                nxt = 0
                for j in bits(todo):
                    nxt |= out[j]
                assert not (nxt >> i) & 1
                todo = nxt & ~seen
                seen |= todo

        # Every proper module of a strong graph has an entering edge.
        # For each exterior vertex x, refine its outgoing neighborhood by
        # all outside distinguishers. Every module inside stays in one part.
        for row in out:
            stack = [row]
            while stack:
                block = stack.pop()
                if block.bit_count() < 2:
                    continue
                for k in bits(full ^ block):
                    part = block & out[k]
                    if part == 0 or part == block:
                        part = block & back[k]
                    if part and part != block:
                        stack.extend([part, block ^ part])
                        break
                else:
                    raise AssertionError(("proper module", tuple(bits(block))))
        return inc

    def obstructions(rows, q, rims, h, triple, bypass):
        g = q+1
        inc = incoming(rows)
        assert len(inc[h]) >= 5
        assert not set(rims[0]) & set(rims[1])
        assert 2*(g-2) > q-1
        # XOR all transitive triangle signing equations and the rim.
        def boundary(c):
            return {tuple(sorted((x, y))) for x, y in zip(c, c[1:]+c[:1])}
        for rim in rims:
            assert len(rim) == g and len(set(rim)) == g
            assert all(rows[x] & set(rim) == {rim[(i+1) % g]} for i, x in enumerate(rim))
        rim = rims[0]
        parity = boundary(rim)
        for x, y in zip(rim, rim[1:]+rim[:1]):
            assert {x, y} <= inc[h]
            parity ^= boundary([x, y, h])
        assert not parity  # prescribed parity sum on these same cycles is odd
        u, v, other = bypass
        assert len({u, v, h, other}) == 4 and {u, v} <= inc[h] and {u, other} <= inc[v]
        # Incoming path totals give the excess at the hub in Pillar 36.
        term = [int(i == h) for i in range(len(rows))]
        total = term[:]
        for _ in range(q):
            term = [sum(term[j] for j in row) for row in rows]
            total = [x+y for x, y in zip(total, term)]
        assert sum(max(0, x-2) for x in total)*2*(q+1) > q*(q-1)
        ids = list(triple)+[h]
        b = [[int(j in rows[i])-int(i in rows[j]) for j in ids] for i in ids]
        for k in (2, 1):
            b = [[-x if i == k or j == k else x + max(0, b[i][k])*max(0, b[k][j])
                  - max(0, -b[i][k])*max(0, -b[k][j])
                  for j, x in enumerate(row)] for i, row in enumerate(b)]
        assert b[0][3] >= 3 and b[3][1] == 2 and b[1][0] == 1
        a, b1, c = 1, 2, b[0][3]
        for _ in range(9):
            d = b1*c-a
            assert d > c
            a, b1, c = b1, c, d

    def dense(q, d):
        m, l = q+1, q*d+1
        sizes = [l+2]+[l]*q
        block = [list(range(sum(sizes[:i]), sum(sizes[:i+1]))) for i in range(m)]
        rows = [set() for _ in range(sum(sizes))]
        h = block[1][0]
        for i, tails in enumerate(block):
            s = len(tails)
            for a, x in enumerate(tails):
                rows[x].update(tails[(a+k) % s] for k in range(1, d+1))
                for b, y in enumerate(block[(i+1) % m]):
                    if y == h or (a-b) % s >= 5:
                        rows[x].add(y)
        inc = check_graph(rows, q)
        assert len(inc[h]) == l+d+2
        rims = [[block[i][j*d] for j in range(m)] for i in (0, 1)]
        obstructions(rows, q, rims, h, (1, 2, 3), (1, 2, 0))
        for i, tails in enumerate(block):
            assert all(rows[x] & rows[y] for x, y in combinations(tails, 2))
            assert all(rows[x] & rows[y] for x in tails for y in block[(i+1) % m])
        v, _, _ = tropical(rows, q)
        assert v[h] == sum(v) == 2
        return len(rows)

    def grouped(q, l):
        n, k, g = (2*q+1)*l, 3*l, q+1
        a = n-k
        rows = [{(i+1) % n} for i in range(n)]
        for x in range(a, n):
            rows[x].update({0, 1})
        rims = [list(range(b, b+g)) for b in (a, a+g+1)]
        for rim in rims:
            rows[rim[-1]].add(rim[0])
        inc = check_graph(rows, q)
        obstructions(rows, q, rims, 0, (n-4, n-3, n-2), (a+g-1, a, a-1))
        assert (len(inc[0]), len(inc[1])) == (k, k+1)
        v = step(step([F(0)]*n, inc, q), inc, q)
        assert v[0]/k+v[1]/(k+1) > 1  # all subsequent iterates dominate this one
        u = len(inc[0] | inc[1] | {0, 1})
        assert u == 3*l+2
        exact = cube(u, 1)
        for pred in inc[2:]:
            exact *= single(len(pred), q, q)
        assert exact >= F(3, 4)**(n-4)/(64*factorial(u)) > F(q**n, factorial(n))
        assert F(q**n, factorial(n)) >= cube(n, q)
        return n

    sizes_one = [dense(q, 12) for q in (2, 3, 5)]
    sizes_two = [grouped(q, 6*q) for q in (2, 3, 5, 7)]
    print("Prime family orders", sizes_one, sizes_two)
    print("Freeness, strength, primality, obstructions, tropical and volume certificates passed.")


def check_derivatives():
    """Compare higher canonical derivatives with translated simplex integrals."""
    from math import prod, factorial as fac, comb
    from itertools import product
    from fractions import Fraction as F

    def moment(alpha, weights, t):
        n = len(alpha)
        ans = F(0)
        for flags in product((0, 1), repeat=n):
            available = F(t)-sum(w*f for w, f in zip(weights, flags))
            if available <= 0:
                continue
            ranges = [range(a+1) if f else [a] for a, f in zip(alpha, flags)]
            for exps in product(*ranges):
                coeff = prod(comb(a, j)*b**(a-j) for a, j, b in zip(alpha, exps, weights))
                order = n+sum(exps)
                ans += ((-1)**sum(flags)*coeff*prod(fac(x) for x in exps)
                        * available**order/fac(order))
        return ans*prod(F(a+1, b**(a+1)) for a, b in zip(alpha, weights))

    for n in range(1, 5):
        for t in [F(1, 2), F(3, 2), F(7, 2), F(20)]:
            assert moment([0]*n, [1]*n, t) == cube(n, t)
            assert moment([0]*n, [1]+[3]*(n-1), t) == single(n-1, t, 3)
        assert moment(list(range(n)), list(range(1, n+1)), n*n) == 1
    # At 1 < t < 2, integrate first with respect to y in x+y <= t.
    for a, b in product(range(4), repeat=2):
        t = F(5, 3)
        val = (t-1)**(a+1)
        for j in range(b+2):
            val += ((a+1)*comb(b+1, j)*(-1)**j*t**(b+1-j)
                    *(1-(t-1)**(a+j+1))/(a+j+1))
        assert moment([a, b], [1, 1], t) == val

    for q in range(2, 13):
        n, t = 16*q, F(9, 32)
        assert single(1, t, q)**n < cube(n, t)
        m = 3
        prob = moment([m-1]*2, [1, q], t)
        assert prob == t**(2*m)*F(fac(m)**2, q**m*fac(2*m))
        assert prob**n > t**(n*m)*F(fac(m)**n, fac(n*m))
    print("Higher canonical derivatives and fixed-cut strict improvements passed.")


def check_blind():
    """Directed cards, determinant pencil, first separating moment and erasures."""
    from collections import Counter
    from fractions import Fraction as Rat
    from itertools import combinations, permutations
    from math import comb

    def series(word, order):
        p = {(): 1}
        for a in word:
            ans = p.copy()
            for mon, b in p.items():
                for i in range(1, min(a, order - sum(mon)) + 1):
                    t = mon + (i,)
                    ans[t] = ans.get(t, 0) + b * comb(a, i)
            p = ans
        return p

    def build(word, m):
        # Labels (slot, size, occurrence of size, vertex in layer) are shared.
        occ = Counter()
        level = {}
        for i, a in enumerate(word):
            for j in range(a):
                level[(a, occ[a], j)] = i
            occ[a] += 1
        vertices = [(h, x) for h in range(m) for x in sorted(level)]
        rows = [{j for j, (b, y) in enumerate(vertices)
                 if b == (h + 1) % m or (b == h and level[x] < level[y])}
                for h, x in vertices]
        last = {i for i, (_, x) in enumerate(vertices) if level[x] == len(word) - 1}
        return rows, last

    def check_paths(rows, q):
        for i in range(len(rows)):
            seen = {i}
            here = {i}
            for j in range(q + 1):
                here = set().union(*(rows[x] for x in here))
                if j < q:
                    assert i not in here
                seen.update(here)
            assert len(seen) == len(rows)

    def cards(rows, k):
        def key(indices):
            return min(tuple(j in rows[i] for i in perm for j in perm if i != j)
                       for perm in permutations(indices))
        return Counter(key(ids) for ids in combinations(range(len(rows)), k))

    def pencil(rows, u, v, w):
        a = [[(2*i+19 if i == j else 0) + u*(j in row) +
              v*(i in rows[j]) + w for j in range(len(rows))]
             for i, row in enumerate(rows)]
        n = len(a)
        sign = prev = 1
        for k in range(n - 1):
            if not a[k][k]:
                j = next((j for j in range(k + 1, n) if a[j][k]), None)
                if j is None:
                    return 0
                a[k], a[j] = a[j], a[k]
                sign = -sign
            p = a[k][k]
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    a[i][j], rem = divmod(p*a[i][j] - a[i][k]*a[k][j], prev)
                    assert not rem
            prev = p
        return sign*a[-1][-1]

    def cycles(rows, ids):
        ans = Counter()
        for perm in permutations(ids):
            if all(i == j or j in rows[i] for i, j in zip(ids, perm)):
                d = dict(zip(ids, perm))
                lengths = []
                for i in ids:
                    if i in d:
                        j = i
                        size = 0
                        while j in d:
                            j = d.pop(j)
                            size += 1
                        if size > 1:
                            lengths.append(size)
                ans[tuple(sorted(lengths))] += 1
        return ans

    u, v = (1, 2), (2, 1)
    for k in range(2, 9):
        r = k - 1
        left, right = (3,) + u, (3,) + v
        p, t = series(left, k + 1), series(right, k + 1)
        c = 3**(r - 1) * 2**((r - 1)*(r - 2)//2)
        expected = {(1,)*i+(2,)+(1,)*(r-i): (-1)**(i+1)*c*comb(r, i)
                    for i in range(r + 1)}
        assert {a: p.get(a, 0)-t.get(a, 0) for a in p.keys() | t.keys()
                if p.get(a, 0) != t.get(a, 0)} == expected
        u, v = u+v, v+u
        if k > 6:
            continue
        q = k
        m, s = q + 1, sum(left)
        graphs = []
        for word in (left, right):
            rows, last = build(word, m)
            n = len(rows)
            assert n == m*(3 + 3*2**(k - 2))
            if k <= 4:
                check_paths(rows, q)
            val = Rat(q*word[-1]+1, m*word[-1])
            scores = [(i in last)+q*len(row & last) for i, row in enumerate(rows)]
            loads = [(i in last)+q*sum(i in rows[j] for j in last) for i in range(n)]
            assert min(scores) == max(loads) == val*len(last)
            indeg = [sum(i in row for row in rows) for i in range(n)]
            assert min(indeg) == s and indeg.count(s) == 3*m
            assert sum(len(row) == s for row in rows) == m*word[-1]
            graphs.append(rows)
        a, b = graphs
        assert all((j in a[i] or i in a[j]) == (j in b[i] or i in b[j])
                   for i in range(n) for j in range(i))
        # All shortest cycles are transversals using the common crossing edges.
        assert all((j in a[i]) == (j in b[i]) == (j//s == (i//s+1) % m)
                   for i in range(n) for j in range(n) if j//s != i//s)
        if n <= 40:
            for size in range(2, k+1):
                assert cards(a, size) == cards(b, size)
        assert sum(comb(len(x), k)-comb(len(y), k) for x, y in zip(a, b)) == m*c
        if k <= 4:
            for pars in [(2, -3, 5), (1, -1, 0)]:
                assert pencil(a, *pars) == pencil(b, *pars)
            ids = [h*s for h in range(m)] + [s//2, s-1]
            assert cycles(a, ids) == cycles(b, ids)

    for q in range(2, 10):
        # In slot zero use labels 0, 1, 2.  All later slots are singletons.
        slots = [[0, 1, 2]] + [[i] for i in range(3, q+3)]
        base = [set(slots[(i+1) % len(slots)]) for i, block in enumerate(slots)
                for _ in block]
        base[0].add(1)
        base[1].add(2)
        rev, add = [[row.copy() for row in base] for _ in range(2)]
        rev[1].remove(2)
        rev[2].add(1)
        add[0].add(2)
        for g in (base, rev, add):
            check_paths(g, q)
        assert all((j in base[i] or i in base[j]) == (j in rev[i] or i in rev[j])
                   for i in range(len(base)) for j in range(i))
        assert [i for i, row in enumerate(rev) if row != base[i]] == [1, 2]
        assert [i for i, row in enumerate(add) if row != base[i]] == [0]
        for g, col, row, value in [(base, (0, 1, q), (1, 0, q), Rat(q, q+1)),
                                   (rev, (0, 1, 0), (0, 1, 0), 1),
                                   (add, (0, 0, 1), (0, 0, 1), 1)]:
            assert min(col[i]+q*sum(col[j] for j in range(3) if j in g[i])
                       for i in range(3)) == value*sum(col)
            assert max(row[j]+q*sum(row[i] for i in range(3) if j in g[i])
                       for j in range(3)) == value*sum(row)
    print("Blindness: card series k=2..8, strong pairs k=q=2..6, erasures q=2..9")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions for this verifier.")
    check_cluster()
    check_scattering()
    check_geometry()
    check_certificates()
    check_derivatives()
    check_blind()
    print("All Pillar 61 exact finite checks passed.")
