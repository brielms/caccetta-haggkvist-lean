#!/usr/bin/env python3
"""Finite exact checks for DATG 52. No numerical optimization or log arithmetic."""

from fractions import Fraction


def ldl(matrix):
    """Exact symmetric LDL^T by Schur complements, including singular pivots."""
    a = [list(map(Fraction, row)) for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    assert all(a[i][j] == a[j][i] for i in range(n) for j in range(i))
    rank = 0
    for k, row in enumerate(a):
        pivot = row[k]
        assert pivot >= 0
        if not pivot:
            assert not any(row[k:])
            continue
        rank += 1
        active = [j for j in range(k+1, n) if row[j]]
        for pos, i in enumerate(active):
            factor = row[i]/pivot
            for j in active[pos:]:
                a[i][j] -= factor*row[j]
    return rank


def reverse(out):
    incoming = [set() for _ in out]
    for i, row in enumerate(out):
        for j in row:
            incoming[j].add(i)
    return incoming


def check_graph(out, q, prime=False):
    """Positive walk test, two searches, and forced module closure from pairs."""
    vertices = set(range(len(out)))
    back = reverse(out)
    for graph in (out, back):
        todo, seen = [0], {0}
        while todo:
            fresh = graph[todo.pop()] - seen
            todo.extend(fresh)
            seen.update(fresh)
        assert seen == vertices
    for i in vertices:
        front = {i}
        for _ in range(q):
            front = {v for j in front for v in out[j]}
            assert i not in front
    if prime:
        # Any proper module in a strong graph has an external predecessor.
        for row in out:
            for i in row:
                for j in row:
                    if j >= i or not out[i] & out[j]:
                        continue
                    block, todo = {i, j}, [j]
                    while todo and len(block) < len(vertices):
                        k = todo.pop()
                        fresh = ((out[k] ^ out[i]) | (back[k] ^ back[i])) - block
                        block.update(fresh)
                        todo.extend(fresh)
                    assert block == vertices


def interval(n, d):
    return [{(i+s) % n for s in range(1, d+1)} for i in range(n)]


def substitute(base, cells):
    slots = []
    start = 0
    for cell in cells:
        slots.append(list(range(start, start+len(cell))))
        start += len(cell)
    graph = []
    for i, cell in enumerate(cells):
        external = {z for j in base[i] for z in slots[j]}
        graph.extend(external | {slots[i][j] for j in row} for row in cell)
    return graph


def scores(out, q, w):
    return [w[i]+q*sum(w[j] for j in row) for i, row in enumerate(out)]


def saddle(out, q, w, p, value):
    assert min(w+p) >= 0 and sum(w) == sum(p) == 1
    row = scores(out, q, w)
    col = scores(reverse(out), q, p)
    assert min(row) == max(col) == value
    # The diagonal shared sample and the product question law in (3),(5).
    assert min(row[i]+row[j] for i in range(len(out)) for j in range(len(out))) == 2*value
    assert all(value-s >= 0 for s in col)
    assert sum(p[i]*v for i, v in enumerate(row)) == value
    assert sum(w[i]*v for i, v in enumerate(col)) == value


def check_rigidity(out, q):
    """The active-answer equations Mz=1 and the forced event identifications."""
    n = len(out)
    mat = [[Fraction((i == j)+q*(j in row)) for j in range(n)]+[Fraction(1)]
           for i, row in enumerate(out)]
    for k in range(n):
        pivot = mat[k][k]
        assert pivot
        mat[k] = [z/pivot for z in mat[k]]
        for i in range(n):
            if i != k and mat[i][k]:
                mat[i] = [x-mat[i][k]*y for x, y in zip(mat[i], mat[k])]
    assert all(row[-1] == Fraction(1, n) for row in mat)
    for a in range(n):
        # Two copies of the questions. A saturated active test links a pair.
        active = {i for i, row in enumerate(out) if a == i or a in row}
        assert a in active
        linked = {a}
        for _ in range(2):
            linked |= {j+n for j in range(n) for i in linked if i < n
                       and (i in active or j in active)}
            linked |= {i for i in range(n) for j in linked if j >= n
                       and (i in active or j-n in active)}
        assert len(linked) == 2*n


def cyclic_law(h, q, direction):
    order = [(direction*i) % len(h) for i in range(len(h))]
    a, b = Fraction(1), Fraction(0)
    for i in order:
        a, b = -h[i]*a/q, (1-h[i]*b)/q
    z = [None]*len(h)
    x = b/(1-a)
    for i in order:
        z[i] = x
        x = (1-h[i]*x)/q
    assert min(z) > 0 and x == z[0]
    return z


def check_scores(qs):
    for q in qs:
        g = q+1
        for d in range(1, 5):
            n = q*d+1
            out = interval(n, d)
            check_graph(out, q)
            w = [Fraction(1, n)]*n
            saddle(out, q, w, w, 1)
            check_rigidity(out, q)
            # Moment vectors 1 and all distinct events of the shared sample.
            gram = [[1]+w] + [[w[i]]+[w[i]*(i == j) for j in range(n)] for i in range(n)]
            assert ldl(gram) == n
            # Products of distinct events vanish, so the same Gram extends to AB.
            assert all(sum(v[1:]) == v[0] for v in gram)
        for case in range(3):
            cells, h = [], []
            for i in range(g):
                if case == 0 or (case == 2 and i % 2):
                    b = 2 if case == 0 else 1+i % 3
                    cells.append([set() for _ in range(b)])
                    h.append(Fraction(1, b))
                else:
                    cells.append(interval(g, 1))
                    h.append(Fraction(1))
            out = substitute(interval(g, 1), cells)
            check_graph(out, q)
            z, y = (cyclic_law(h, q, sign) for sign in (1, -1))
            assert sum(z) == sum(y)
            v = 1/sum(z)
            if case < 2:
                assert v == (q+h[0])/g
            else:
                assert v < 1
            w, p = [[v*x[i]/len(cell) for i, cell in enumerate(cells) for _ in cell]
                    for x in (z, y)]
            saddle(out, q, w, p, v)
        # Compare both sides of (5) in the basis obtained by eliminating
        # each last outcome. This checks coefficients, not sampled strategies.
        test = interval(g+1, 1)
        p = [Fraction(i+1, sum(range(1, g+2))) for i in range(g+1)]
        m = [[int(i == j)+q*int(j in row) for j in range(g+1)]
             for i, row in enumerate(test)]
        col = scores(reverse(test), q, p)
        bound = max(col)
        def term(table, i, j, amount):
            if amount:
                table[i, j] = table.get((i, j), 0)+amount

        def event(i, a):
            if a < g:
                return [((i, a), 1)]
            return [(None, 1)]+[((i, z), -1) for z in range(g)]

        lhs, rhs = {(None, None): 2*bound}, {}
        for i, row in enumerate(m):
            for a in range(g+1):
                coef = p[i]*(bound-col[a])
                assert coef >= 0
                for key, sign in event(i, a):
                    term(rhs, key, None, sign*coef)
                    term(rhs, None, key, sign*coef)
            for j, other in enumerate(m):
                for a in range(g+1):
                    for b in range(g+1):
                        cost = p[i]*p[j]*(row[b]+other[a])
                        assert cost >= 0
                        for x, sx in event(i, a):
                            for y, sy in event(j, b):
                                term(lhs if a == b else rhs, x, y,
                                     sx*sy*(-cost if a == b else cost))
        assert all(lhs.get(k, 0) == rhs.get(k, 0) for k in lhs.keys() | rhs.keys())
        # Tensor payoffs with two different sizes and nonunit factors.
        factors = [(q+1, g+1), (2*q+1, 2*q+2)]
        (r, n), (s, k) = factors
        a, b = interval(n, 1), interval(k, 2)
        for f, h2 in ((a, b), (reverse(a), reverse(b))):
            assert all(sum((int(i == u)+q*int(u in row))*(int(j == t)+q*int(t in line))
                           for u in range(n) for t in range(k)) == r*s
                       for i, row in enumerate(f) for j, line in enumerate(h2))



def check_cut(qs):
    """Directed cuts. Laurent identities hold before specializing z to exp(2πi/n)."""
    from itertools import product

    def test_interval(q, d):
        n = q*d + 1
        ell = n//2
        # Sparse integer Laurent polynomials modulo z^n-1, with * taking z to z^-1.
        def poly(terms):
            p = {}
            for k, x in terms:
                k %= n
                p[k] = p.get(k, 0) + x
            return {k: x for k, x in p.items() if x}

        def combine(terms):
            return poly((k, w*x) for w, a in terms for k, x in a.items())

        def multiply(a, b):
            return poly((i+j, x*y) for i, x in a.items() for j, y in b.items())

        def star(a):
            return poly((-i, x) for i, x in a.items())

        one = {0: 1}
        powers = [{(ell*i) % n: 1} for i in range(n)]
        c = [combine([(1, a), (1, star(a))]) for a in powers]
        s = [combine([(1, a), (-1, star(a))]) for a in powers]
        # 4 times the optimal Gram is CC* + SS*.  The two-level Hermitian
        # involution with off-diagonal entries z^(ell i), z^(-ell i) realizes it.
        for i, a in enumerate(powers):
            assert multiply(a, star(a)) == one
            for j, b in enumerate(powers):
                trace = combine([(1, multiply(a, star(b))), (1, multiply(b, star(a)))])
                assert trace == c[i-j]
                assert combine([(1, multiply(c[i], star(c[j]))),
                                (1, multiply(s[i], star(s[j])))]) == combine([(2, trace)])
        assert (2*ell % n == 0) == (n % 2 == 0)
        if n % 2:
            assert (4*ell) % n != 0  # the minimizing cosine is neither 0 nor -1
        else:
            assert all(not v for v in s)
        scale = 2*sum(k*k for k in range(1, d+1))
        weights = [(k, scale if k == 1 else 1) for k in range(1, d+1)]
        total = n*sum(w for k, w in weights)
        # The Chebyshev derivative bound and the defect-count bound.
        assert sum(k*k*w for k, w in weights[1:]) < scale
        assert sum(2*k*w for k, w in weights[1:]) < scale
        eigen = combine((w, c[k]) for k, w in weights)
        for i, a in enumerate(powers):
            assert combine((w, powers[(i+e*k) % n]) for k, w in weights
                           for e in (-1, 1)) == multiply(eigen, a)
        # Sum eight times P(+,-) on the arcs using the trace products.
        assert combine((w, combine([(2, one), (-1, c[k])])) for k, w in weights
                       for _ in range(n)) == combine([(2*total, one), (-n, eigen)])
        k0 = n % 2
        expected = sum(w*(-1)**k*(n-2*k*k0) for k, w in weights)
        full = (1 << n)-1

        def statistics(x):
            energy = accepted = defects = 0
            for k, w in weights:
                y = (x >> k) | ((x << (n-k)) & full)
                changes = (x ^ y).bit_count()
                if k == 1:
                    defects = n-changes
                    assert defects % 2 == k0
                assert (n-changes if k % 2 else changes) <= k*defects
                energy += w*(n-2*changes)
                accepted += w*(x & ~y).bit_count()
            assert 4*accepted == total-energy
            if defects > k0:
                assert 2*(defects-k0) > defects and energy > expected
            return energy

        assert statistics(sum(1 << i for i in range(0, n, 2))) == expected
        if n <= 15:
            assert min(statistics(x) for x in range(1 << n)) == expected

    def test_substitution(q):
        g = q+1
        h = g + g % 2
        # Heterogeneous independent cells and nonuniform product laws.
        cells = [[(2*i, 1), (2*i+1, 2)] if i % 2 == 0 else [(2*i, 3)]
                 for i in range(g)]
        arcs = [(a, b, u*v) for i in range(g) for a, u in cells[i-1] for b, v in cells[i]]
        ids = [a for cell in cells for a, _ in cell]
        assert all(sum(w for a, b, w in arcs if a == j) ==
                   sum(w for a, b, w in arcs if b == j) for j in ids)
        if len(ids) <= 13:
            best = 9*g
            for signs in product((-1, 1), repeat=len(ids)):
                x = dict(zip(ids, signs))
                z = [sum(x[a]*u for a, u in cell) for cell in cells]
                value = sum(w*x[a]*x[b] for a, b, w in arcs)
                assert value == sum(z[i]*z[i-1] for i in range(g))
                best = min(best, value)
            assert best == 9*(-g + 2*(g % 2))

        # C_g[C_h], even h.  Store h times the mean, avoiding fractions.
        means = range(-h, h+1, 2)
        profile = {t: 2*abs(t)-h for t in means}
        if h <= 14:
            observed = {t: h for t in means}
            for x in product((-1, 1), repeat=h):
                t = sum(x)
                observed[t] = min(observed[t], sum(x[j]*x[j-1] for j in range(h)))
            assert observed == profile
        # Interior vector profile: a common coordinate and an alternating one.
        for a, b, c in ((0, 1, 1), (3, 4, 5), (1, 0, 1)):
            gram = [[Fraction(a*a + (-1)**(i+j)*b*b, c*c) for j in range(h)]
                    for i in range(h)]
            assert sum(map(sum, gram)) == Fraction(h*h*a*a, c*c)
            assert sum(gram[i][i-1] for i in range(h)) == h*(2*Fraction(a*a, c*c)-1)
            assert ldl(gram) == 1 + int(a*b != 0)
        for beta in (1, 5*h):
            # Minimize the sign profile around the cycle, in units of 1/h^2.
            def closed(start):
                costs = {start: h*h*profile[start]}
                for _ in range(1, g):
                    costs = {t: h*h*profile[t] + min(v+beta*t*s for s, v in costs.items())
                             for t in means}
                return min(v+beta*start*s for s, v in costs.items())

            answer = min(-g*h, (g-2)*(h-beta) if g % 2 else g*(h-beta))
            assert min(map(closed, means)) == h*h*answer
            # The vector optimum switches between mean zero and mean one.
            # -1 <= lambda_g <= -1/2 puts the two choices on opposite sides.
            assert 2*h-beta > 0 if beta == 1 else 4*h-beta < 0
            if g*h <= 16:
                def direct(x):
                    cell = [x[i*h:(i+1)*h] for i in range(g)]
                    inside = sum(row[j]*row[j-1] for row in cell for j in range(h))
                    cross = sum(sum(row)*sum(cell[i-1]) for i, row in enumerate(cell))
                    return h*h*inside+beta*cross
                assert min(map(direct, product((-1, 1), repeat=g*h))) == h*h*answer

    for q in qs:
        for d in (1, 2, 3):
            test_interval(q, d)
        test_substitution(q)


def check_magic(qs):
    """Real projective four-colouring, compressed 1+AB moments and phase lifts."""
    from itertools import product

    def mul(a, b):
        return tuple(sum(a[4*i+t] * b[4*t+j] for t in range(4))
                     for i in range(4) for j in range(4))

    def tensor(a, b):
        return tuple(a[2*(i//2)+j//2] * b[2*(i%2)+j%2]
                     for i in range(4) for j in range(4))

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    def scale(s, a):
        return tuple(s*x for x in a)

    def add(vectors):
        return tuple(map(sum, zip(*vectors)))

    eye, x, z, xz = (1, 0, 0, 1), (0, 1, 1, 0), (1, 0, 0, -1), (0, -1, 1, 0)
    unit = tensor(eye, eye)
    zero = scale(0, unit)
    obs = (tensor(x, eye), tensor(eye, x), tensor(x, x),
           tensor(eye, z), tensor(z, eye), tensor(z, z),
           tensor(x, z), tensor(z, x), scale(-1, tensor(xz, xz)))
    contexts = [tuple(range(3*i, 3*i+3)) for i in range(3)]
    contexts += [tuple(range(j, 9, 3)) for j in range(3)]
    signs = [1]*5 + [-1]
    assert not any(all(t[a]*t[b]*t[c] == s
                       for (a, b, c), s in zip(contexts, signs))
                   for t in product((-1, 1), repeat=9))
    vertices, proj = [], {}
    for r, (a, b, c) in enumerate(contexts):
        assert mul(mul(obs[a], obs[b]), obs[c]) == scale(signs[r], unit)
        for i in contexts[r]:
            assert mul(obs[i], obs[i]) == unit
            for j in contexts[r]:
                assert mul(obs[i], obs[j]) == mul(obs[j], obs[i])
        for s, t in product((-1, 1), repeat=2):
            u = (s, t, signs[r]*s*t)
            vertices.append((r, u))
            # Store 4E, where E is a joint spectral projection.
            p = mul(add([unit, scale(s, obs[a])]), add([unit, scale(t, obs[b])]))
            assert p == tuple(p[4*j+i] for i in range(4) for j in range(4))
            assert mul(p, p) == scale(4, p) and sum(p[::5]) == 4
            assert all(mul(obs[i], p) == scale(v, p) for i, v in zip(contexts[r], u))
            proj[r, u] = p

    def shift(r, u, colour):
        s, t = colour
        return tuple(v*(s, t, s*t)[(e//3 + e%3) % 3]
                     for e, v in zip(contexts[r], u))

    colours = list(product((-1, 1), repeat=2))
    measurements = [[proj[r, shift(r, u, h)] for h in colours] for r, u in vertices]
    maps = [dict(zip(contexts[r], u)) for r, u in vertices]
    graph = [{j for j, b in enumerate(maps) if any(a[e] != b[e] for e in a.keys() & b.keys())}
             for a in maps]
    assert all(len(neighbours) == 9 for neighbours in graph)
    for i, row in enumerate(measurements):
        assert add(row) == scale(4, unit)
        assert all(mul(a, b) == zero for a in row for b in row if a != b)
        for j in graph[i]:
            assert all(mul(a, b) == zero for a, b in zip(row, measurements[j]))
    assert all(add(column) == scale(24, unit) for column in zip(*measurements))
    # Conflict cuts use K4 contexts and 2-regular links across incident contexts.
    for i, row in enumerate(graph):
        assert {j % 4 for j in row if j//4 == i//4} == set(range(4)) - {i % 4}
        for h in range(6):
            if (h < 3) != (i < 12):
                assert sum(j//4 == h for j in row) == 2
    # The minimum local loss when the two ends of every chain differ.
    assert min(sum(3 - max(a.count(c) for c in range(4) if c != a[i]) for i in range(4))
               for a in product(range(4), repeat=4)) == 4
    classical = []
    for r, u in vertices:
        base = (1, 1, signs[r])
        classical.append(next(c for c, h in enumerate(colours) if shift(r, base, h) == u))
    assert sum(classical[i] == classical[j] for i in range(24) for j in graph[i]) == 8
    # Equality on the bipartite double cover forces a single colour.
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in graph[i % 24]:
            v = j + (24 if i < 24 else 0)
            if v not in seen:
                seen.add(v)
                todo.append(v)
    assert len(seen) == 48

    # Vectors for 1,A,B,AB are I,E,F,EF in normalized Hilbert-Schmidt space.
    # Independent cross-products of the first two bases span all 4 by 4 matrices.
    projections = list(proj.values())
    basis = [mul(a, b) for a in projections[:4] for b in projections[4:8]]
    assert all(dot(a, b) == 64*(i == j)
               for i, a in enumerate(basis) for j, b in enumerate(basis))
    one = [scale(16, unit)] + [scale(4, a) for a in projections]
    gram = [[Fraction(dot(a, b), 1024) for b in one + basis] for a in one + basis]
    assert ldl([row[:25] for row in gram[:25]]) == 10
    assert ldl(gram) == 16
    for a, b in product(projections, repeat=2):
        v = mul(a, b)
        assert dot(v, v) == 16*dot(a, b) >= 0
        assert add(scale(dot(v, h), h) for h in basis) == scale(64, v)

    def phased(g, m):
        k = len(g)
        return [{k+y for y in g[i]} if i < k else {(i+k) % (m*k)}
                for i in range(m*k)]

    for q in qs:
        m = (3*q+4)//4
        assert 2 <= m <= q < 2*m
        target = phased([set(range(4)) - {i} for i in range(4)], m)
        check_graph(target, q, prime=True)
        weights = [Fraction((1, 3)[i//4] if i < 8 else 2, 8*m) for i in range(4*m)]
        upper = Fraction(3+3*q, 8*m)
        assert sum(weights) == 1 and upper < 1
        loads = weights.copy()
        for i, row in enumerate(target):
            for j in row:
                loads[j] += q*weights[i]
        assert max(loads) == upper
        source = phased(graph, m)
        labels = [divmod(i, 24) for i in range(24*m)]
        for extra in (0, 31):
            if extra:
                y, *others = sorted(graph[0])
                for mask in range(extra):
                    source[24*(m-1)].add(len(source))
                    source.append({24+y} | {24+v for t, v in enumerate(others) if mask >> t & 1})
                    labels.append((0, 0))
                assert sum(24+y in row for row in source) == 40
                assert len(source[24+y]) == 1 and 1+40*q > len(source)
            check_graph(source, q, prime=True)
            # A common coefficient on the four possible answers at a vertex.
            factors = [Fraction(1, 6*(1+extra) if label == (0, 0) else 6)
                       for label in labels]
            lifted = []
            for i, (r, a) in enumerate(labels):
                lifted.append(factors[i] * sum(weights[4*r:4*r+4]) / 4)
                for j in source[i]:
                    s, b = labels[j]
                    assert all(4*s+d in target[4*r+c] or mul(p, t) == zero
                               for c, p in enumerate(measurements[a])
                               for d, t in enumerate(measurements[b]))
            for h in range(4*m):
                r, c = divmod(h, 4)
                assert add(scale(factors[i], measurements[a][c])
                           for i, (s, a) in enumerate(labels) if r == s) == scale(4, unit)
            assert sum(lifted) == 1 and min(lifted) > 0
            received = lifted.copy()
            for i, row in enumerate(source):
                for j in row:
                    received[j] += q*lifted[i]
            assert max(received) <= upper

            # A deterministic map attaining loss 8 with heavy tests of weight 9.
            f = [4*r + classical[a] for r, a in labels]
            total = 9*len(source)+sum((1 if r == 0 else 9)*len(row)
                                      for (r, _), row in zip(labels, source))
            assert total == 432*m + (664 if extra else 0)
            assert Fraction(total-8, total) == 1-Fraction(8, total)
            assert sum(1 if labels[i][0] == 0 else 9
                       for i, row in enumerate(source) for j in row if f[j] not in target[f[i]]) == 8
            # Unbalanced columns: opposite perturbations within the first context.
            eps = Fraction(1, 96*m)
            changes = [eps*(int(i == 1) - int(i == 2)) for i in range(len(source))]
            updated = [y+e for y, e in zip(lifted, changes)]
            assert min(updated) > 0 and sum(updated) == 1
            residuals = [zero for _ in target]
            for c in range(4):
                residuals[c] = add(scale(changes[i], measurements[i][c]) for i in (1, 2))
            deviations = residuals.copy()
            for i, row in enumerate(target):
                for j in row:
                    deviations[j] = add([deviations[j], scale(q, residuals[i])])
            assert add(deviations) == zero and all(sum(v[::5]) == 0 for v in deviations)
            delta2 = sum(dot(v, v) for v in deviations) / Fraction(64)
            assert delta2 == 2*(1+q*q)*eps**2
            s = 1 / (1-upper)
            assert s*s*delta2 + sum(max(0, 1-s*(1-a))**2 for a in loads) < 1
            received = updated.copy()
            for i, row in enumerate(source):
                for j in row:
                    received[j] += q*updated[i]
            assert max(received) < 1


def check_frames(qs):
    """Root projectors, closed predecessor tests and the deterministic obstruction."""
    from itertools import combinations
    from math import comb

    for q in qs:
        d = 2*q + 1
        h = (d+1)//2
        eps = Fraction(1, 4*d*d)
        roots = list(combinations(range(d+1), 2))
        index = {e: i for i, e in enumerate(roots)}
        triples = list(combinations(range(d+1), 3))
        m = len(roots)
        n = m + 3*q*len(triples)
        root_weight = (1-eps)*2/(d+1)
        chain_weight = 2*eps/((d+1)*q*(d-1))
        out = [[] for _ in roots]
        rays = roots.copy()
        tests = roots.copy()
        weights = [root_weight]*m
        links = [set() for _ in roots]
        for tri in triples:
            edges = list(combinations(tri, 2))
            for e in edges:
                target = index[e]
                start = len(out)
                for f in edges:
                    out[index[f]].append(start)
                    links[index[f]].add(target)
                extra = n if start == m else 0
                for k in range(q+extra):
                    i = len(out)
                    out.append(([i+1] if k+1 < q+extra else []) +
                               ([target] if k+1 >= q else []))
                    rays.append(e)
                    tests.append(tri if k == 0 else e)
                    weights.append(chain_weight/(extra+1) if k+1 >= q else chain_weight)
        # The line graph gives reachability. Each private chain has minimum
        # root-to-root length q+1. A module would need two members of one
        # out-row with a common external successor.
        assert len(out) == 2*n
        for i, e in enumerate(roots):
            assert links[i] == {j for j, f in enumerate(roots) if set(e) & set(f)}
            assert len(out[i]) == 3*(d-1)
        dist = [0]*m + [2*n]*(2*n-m)
        mass = [Fraction(0)]*m
        loads = weights.copy()
        indeg = [0]*(2*n)
        for i, row in enumerate(out):
            assert row and dist[i] < 2*n and set(rays[i]) <= set(tests[i])
            mass[index[rays[i]]] += weights[i]
            if len(row) > 1:
                children = [v for j in row for v in out[j]]
                assert len(children) == len(set(children))
            for j in row:
                if j < m:
                    assert dist[i]+1 >= q+1
                else:
                    assert i < j
                    dist[j] = min(dist[j], dist[i]+1)
                assert set(rays[i]) <= set(tests[j])
                indeg[j] += 1
                loads[j] += q*weights[i]
        assert max(indeg) == n+d-1 > n
        assert 1 + q*max(indeg) > 2*n and max(indeg) > max(map(len, out))
        assert min(weights) > 0 and sum(mass) == d
        assert max(loads) <= 2*q-(q-1)*min(weights) < d

        # 2P_ab=(e_a-e_b)(e_a-e_b)^T. The frame sum is the identity on 1^perp.
        frame = [[Fraction(0)]*(d+1) for _ in range(d+1)]
        for (a, b), c in zip(roots, mass):
            assert c == Fraction(2, d+1)
            for x in (a, b):
                for y in (a, b):
                    frame[x][y] += c/2 if x == y else -c/2
        assert frame == [[(x == y)-Fraction(1, d+1) for y in range(d+1)]
                         for x in range(d+1)]
        assert ldl(frame) == d
        # 4d times the normalized trace Gram on the root letters.
        # The identity is the frame sum, and a triangle test is 2/3 of
        # the sum of its three root projections. No other basis is needed.
        gram = [[len(set(e) & set(f))**2 for f in roots] for e in roots]
        assert ldl(gram) == m
        for tri in triples:
            # Three times the triangle projection on its three coordinates.
            k = [[3*(a == b)-1 for b in tri] for a in tri]
            assert all(sum(k[a][j]*k[j][b] for j in range(3)) == 3*k[a][b]
                       for a in range(3) for b in range(3))
            assert sum(k[a][a] for a in range(3)) == 6
            for a, x in enumerate(tri):
                for b, y in enumerate(tri):
                    assert k[a][b] == sum(((x == u)-(x == v))*((y == u)-(y == v))
                                           for u, v in combinations(tri, 2))
        # All binary outcomes, by intersection size of the two supports.
        for a in (2, 3):
            for b in (2, 3):
                for r in range(min(a, b)+1):
                    tr = Fraction(r*(a*b-a-b+r), a*b)
                    assert 0 <= tr <= min(a-1, b-1)
                    assert d-(a-1)-(b-1)+tr >= 0
                    if a == r == 2:
                        assert tr == 1
        # A classical sample must select h roots, forcing too many yes tests.
        assert (h-1)*root_weight + d*eps < 1 < (h+1)*root_weight
        touched = h*(d-1)-comb(h, 2)
        assert d*touched > 2*len(triples)
        star = set(roots[:h])
        assert sum(bool(star.intersection(combinations(t, 2))) for t in triples) == touched


def check_blind(qs):
    """Prime reversals, exact minimax witnesses and conjugate edge ensembles."""
    def times(z, w):
        a, b = z
        c, d = w
        return a*c-b*d, a*d+b*c

    def overlap(e, f):
        # Twice the overlap of (|tail> + i|head>)/sqrt(2) edge states.
        a, b = e
        c, d = f
        return (a == c)+(b == d), (a == d)-(b == c)

    def triple(e, f, h):
        return times(times(overlap(e, f), overlap(f, h)), overlap(h, e))

    for q in qs:
        g = q+1
        out = []
        for i in range(g):
            c, t = 3*i, 3*((i+1) % g)
            out.extend(({t, t+1}, {c, t, t+2}, {c, t}))
        rev = [set() for _ in out]
        for i, row in enumerate(out):
            for j in row:
                rev[j].add(i)
        for graph in (out, rev):
            check_graph(graph, q, prime=True)
        assert sum(len(row)**2 for row in out) == 17*g
        assert sum(len(row)**2 for row in rev) == 27*g
        # Numerators of equal-mass primal and dual witnesses.
        for graph, w, p, value in ((out, [1, 0, 0], [1, 0, 0], Fraction(1)),
                                   (rev, [q-1, q, 0], [0, q, q-1],
                                    Fraction(q*q, (2*q-1)*g))):
            w, p = w*g, p*g
            loads = p.copy()
            for i, row in enumerate(graph):
                for j in row:
                    loads[j] += q*p[i]
            score = min(w[i]+q*sum(w[j] for j in row) for i, row in enumerate(graph))
            assert Fraction(score, sum(w)) == value == Fraction(max(loads), sum(p))
            assert (value < 1) == (graph is rev)
        edges = [(i, j) for i, row in enumerate(out) for j in row]
        assert {e[::-1] for e in edges} == {(i, j) for i, row in enumerate(rev) for j in row}
        for e in edges:
            for f in edges:
                real, imag = overlap(e, f)
                assert overlap(e[::-1], f[::-1]) == (real, -imag)
        for i in range(g):
            c, t = 3*i, 3*((i+1) % g)
            tri = [(c+1, c), (c, t), (c+1, t)]
            assert all(e in edges for e in tri)
            assert triple(*tri) == (0, -1)
            assert triple(*(e[::-1] for e in tri)) == (0, 1)


def check_e7(qs):
    """The E7 lines, a symplectic spread, the flag channel and cyclic delays."""
    def canon(mask):
        return min(mask, mask ^ 255)

    def pairing(a, b):
        return (a & b).bit_count() % 2

    def line(a):
        if a.bit_count() == 4:
            return [2 * ((a >> i) & 1) - 1 for i in range(8)]
        pair = a if a.bit_count() == 2 else a ^ 255
        i, j = (t for t in range(8) if pair >> t & 1)
        return [2 * ((t == i) - (t == j)) for t in range(8)]

    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 11  # s^3 + s + 1
        return c

    def trace(a):
        b = mul(a, a)
        return a ^ b ^ mul(b, b)

    points = [a for a in range(1, 128) if a.bit_count() % 2 == 0]
    assert len(points) == 63
    vectors = {a: line(a) for a in points}
    neighborhoods, pivots = {}, {}
    for a, u in vectors.items():
        assert sum(u) == 0 and sum(x*x for x in u) == 8
        row, neighbors = 0, set()
        for j, b in enumerate(points):
            dot = sum(x*y for x, y in zip(u, vectors[b]))
            if a != b:
                assert abs(dot) == 4 * pairing(a, b)
            if not pairing(a, b):
                row |= 1 << j
                neighbors.add(b)
        assert len(neighbors) == 31 and a in neighbors
        neighborhoods[a] = neighbors
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    assert len(pivots) == 7
    independent = [canon(1 | (1 << j)) for j in range(1, 8)]
    assert all(neighborhoods[a].intersection(independent) == {a} for a in independent)

    first, second = (3, 24, 71), (6, 48, 135)
    assert all(trace(x) in (0, 1) for x in range(8)) and trace(1) == 1
    assert all(pairing(a, b) == (i == j) for i, a in enumerate(first)
               for j, b in enumerate(second))
    spread = []
    for slope in range(9):
        basis = set()
        for x in range(1, 8):
            a = 0
            for i in range(3):
                if slope == 8:
                    if x >> i & 1:
                        a ^= second[i]
                else:
                    if x >> i & 1:
                        a ^= first[i]
                    if trace(mul(mul(slope, x), 1 << i)):
                        a ^= second[i]
            basis.add(canon(a))
        assert len(basis) == 7
        total = [[0] * 8 for _ in range(8)]
        for a in basis:
            u = vectors[a]
            outer = [[x*y for y in u] for x in u]
            assert ldl(outer) == 1
            for i in range(8):
                for j in range(8):
                    total[i][j] += outer[i][j]
        assert total == [[8 * (i == j) - 1 for j in range(8)] for i in range(8)]
        assert ldl(total) == 7
        spread.append(frozenset(basis))
    assert set().union(*spread) == set(points)

    # In canonical representatives bit 7 is zero, so addition is XOR.
    spaces = set()
    for a in points:
        for b in neighborhoods[a]:
            if b <= a:
                continue
            for c in neighborhoods[a] & neighborhoods[b]:
                if c > b and c != a ^ b:
                    spaces.add(frozenset((a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c)))
    assert len(spaces) == 135 and set(spread) <= spaces
    assert all(len(C) == 7 and all(C <= neighborhoods[a] for a in C) for C in spaces)
    flags = [(a, C) for C in spaces for a in C]
    assert len(flags) == 945
    rows = {a: {j for j, (_, C) in enumerate(flags) if a in C} for a in points}
    assert all(len(r) == 105 for r in rows.values())
    mult = {a: sum(x == a for x, _ in flags) for a in points}
    assert set(mult.values()) == {15}
    for a in points:
        assert {flags[j][0] for j in rows[a]} == neighborhoods[a]
        assert set().union(*(neighborhoods[b] for b in neighborhoods[a])) == set(points)
        for b in points:
            assert bool(rows[a] & rows[b]) == (b in neighborhoods[a])
    # Every output is uniform under the uniform input. Its possible lines
    # are pairwise orthogonal, each assigned to a unique message.
    for _, C in flags:
        colsum = sum(mult[a] for a in C)
        assert Fraction(colsum, 945 * 105) == Fraction(1, 945)
        assert sum(len(B & C) for B in spread) == 7
        assert all(a == b or pairing(a, b) == 0 for a in C for b in C)

    for q in qs:
        m = 2 * q
        degrees = [105 if i % q == q - 1 else 1 for i in range(m)]
        positions, counts = list(range(m)), [0] * m
        for k in range(1, 2*q + 1):
            for i, pos in enumerate(positions):
                counts[i] += degrees[pos] == 105
                positions[i] = (pos + 1) % m
            assert len(set(positions)) == m
            assert all(counts[i] == (i+k)//q - i//q for i in range(m))
            if k <= q:
                assert all(i != pos for i, pos in enumerate(positions))
            if k == q:
                assert set(counts) == {1}
                assert Fraction(m * len(flags), len(rows[points[0]])) == 9 * m
                assert len(independent) * m == 7 * m < len(spread) * m == 9 * m
            if k == 2*q:
                assert set(counts) == {2}


def check_channels(qs):
    """Walk channels, lifted register, root packings, lazy thresholds, substitutions."""
    for q in qs:
        g = q+1
        for d in range(1, 5):
            n = q*d+1
            vertices = set(range(n))
            out = interval(n, d)
            seen = [{i} for i in range(n)]
            for k in range(1, 2*q+1):
                seen = [{y for z in row for y in out[z]} for row in seen]
                b = min(n, 1+k*(d-1))
                assert seen == [{(i+k+j) % n for j in range(b)} for i in range(n)]
                assert all(len(row) == b for row in reverse(seen))
                starts = list(range(0, n-b+1, b))
                code = set().union(*(seen[i] for i in starts))
                assert len(code) == len(starts)*b and len(starts) == n//b
                # Output-clique cover with weight 1/b per output.
                assert min(Fraction(len(r), b) for r in seen) == 1
                partner = min(seen, key=lambda row: len(seen[0] & row))
                overlap = len(seen[0] & partner)
                eta = 1-Fraction(overlap, b)
                assert eta == min(1, Fraction(n-b, b))
                # Relative-entropy Hessian on the two extreme letters.
                u, v = seen[0], partner
                average = [Fraction(2*(j in u)+(j in v), 3*b) for j in vertices]
                tangent = [Fraction((j in u)-(j in v), b) for j in vertices]
                energy = sum(x*x/y for x, y in zip(tangent, average) if y)
                assert energy == eta*(Fraction(3, 2)+3)
                if k == q:
                    assert (len(code) == n and b == 1) if d == 1 else overlap > 0
                # Exact exponentiated log radii for flat outputs, orders 2, 3 and 5.
                for a in (1, 3):
                    # At order 1/2 square the trace to remove the radical.
                    assert b*b*Fraction(1, b)*Fraction(1, a*n) == Fraction(b, a*n)
                    for alpha in (2, 3, 5):
                        moment = b * Fraction(1, b)**alpha * (a*n)**(alpha-1)
                        assert moment == Fraction(a*n, b)**(alpha-1)
            # Each avoided channel has a q-code. Rows give (26) at equality.
            usage = [0]*n
            separated = set()
            for h in range(n):
                chosen = [(h+s*d) % n for s in range(q)]
                for i in chosen:
                    usage[i] += 1
                assert set().union(*(out[i] for i in chosen)) == vertices-{h}
                assert sum(len(out[i]) for i in chosen) == n-1
                assert Fraction(n-1, len(out[h])) == q
                separated.update((x, y) for i in chosen for x in out[i]
                                 for y in vertices-out[i]-{h})
            assert usage == [q]*n
            assert len(separated) == n*(n-1)
            size = q*(d+1)
            lazy = interval(size, d)
            supports = [row | {i} for i, row in enumerate(lazy)]
            assert len(set().union(*supports[::d+1])) == size
            assert len(supports[::d+1]) == q == Fraction(size, d+1)
            law = [Fraction(1, size)]*size
            val = Fraction(1+q*d, size)
            saddle(lazy, q, law, law, val)
            assert val+(q-1)*min(law) == 1

        # Equation (32) computed both on vertices and on the base.
        base = interval(g, 1)
        for kinds in (0, 1, 2):
            cells = []
            for i in range(g):
                if kinds == 0:
                    cells.append([set() for _ in range(1+i % 3)])
                elif kinds == 1:
                    cells.append(interval(g, 1))
                else:
                    cells.append(interval(g, 1) if i % 2 else [set(), set()])
            out = substitute(base, cells)
            sizes = list(map(len, cells))
            inner = [len(cell[0]) for cell in cells]
            s = [inner[i]+sizes[(i+1) % g] for i in range(g)]
            t = [Fraction(2*(i+1), g*(g+1)) for i in range(g)]
            mu = [t[i]/b for i, b in enumerate(sizes) for _ in range(b)]
            nu = [sum(mu[j]/len(out[j]) for j in row) for row in reverse(out)]
            profile = [t[i]*inner[i]/s[i]+t[i-1]*b/s[i-1] for i, b in enumerate(sizes)]
            assert sum(profile) == 1
            assert nu == [profile[i]/b for i, b in enumerate(sizes) for _ in range(b)]
            if kinds == 1:
                assert set(s) == {g+1} == set(map(len, reverse(out)))
                assert Fraction(len(out), g+1) == Fraction(g*g, g+1)
            if kinds == 0:
                assert profile == t[-1:]+t[:-1]
                assert len({frozenset(r) for r in out}) == g
                for a in (1, 2):
                    # For H=s times the constant ray per cell, s=log(z^L).
                    # Its exponential trace is an exact polynomial in z.
                    power = 6
                    for b in sizes:
                        length = a*b
                        h = [[Fraction(1, length)]*length for _ in range(length)]
                        assert ldl(h) == 1
                        assert sum(h[i][i] for i in range(a, length)) == Fraction(b-1, b)
                        assert power*(b-1) % b == 0
                        assert power*(b-1)//b < power
                    for i in range(g):
                        assert sum(j != i for j in range(g)) == g-1
                        assert sum((j+1) % g != i for j in range(g)) == q
        # Equal independent cells of size two, scalar/coherent separation.
        b = 2
        assert Fraction(g*b-1, b) == g-Fraction(1, b) > g-1


def check_posteriors(qs):
    """Rational fixed points and noncommuting states in (34)-(35)."""
    def mul(r, t):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*t)] for row in r]

    def tr(r):
        return r[0][0]+r[1][1]

    rays = [[[Fraction(x*y, 25) for y in (3, z)] for x in (3, z)] for z in (4, -4)]
    assert all(ldl(r) == 1 and mul(r, r) == r and tr(r) == 1 for r in rays)
    assert mul(*rays) != mul(*reversed(rays))
    tau = [[(r+s)/2 for r, s in zip(a, b)] for a, b in zip(*rays)]
    invroot = [[Fraction(5, 3), 0], [0, Fraction(5, 4)]]
    root = [[Fraction(3, 5), 0], [0, Fraction(4, 5)]]
    assert mul(root, root) == tau and ldl(root) == 2
    inv = mul(invroot, invroot)
    assert mul(tau, inv) == [[1, 0], [0, 1]] and ldl(tau) == 2
    for q in qs:
        n = 2*q+1
        out = interval(n, 2)
        p = x = Fraction(1, n)
        norm = 1-n*p*x
        mu = p*(1-x)/norm
        assert mu == p and n*mu == 1
        for j, incoming in enumerate(reverse(out)):
            assert len(incoming) == 2 and j not in incoming
            assert sum(p*(1-x)/2 for _ in incoming)/(1-p) == x
            nu = (1-p)*x/norm
            assert nu == mu == sum(mu*x/(1-x) for i in range(n) if i != j)
            assert all(sum(mu*r[a][b]/2 for r in rays) == nu*tau[a][b]
                       for a in range(2) for b in range(2))
            u = mu/2/nu
            v = mu*x/(1-x)/nu
            w = p/(2*p)
            assert u == w == q*v and (1-p)/(2*p) == q
            # At order one half the two blocks have the same trace factor.
            # In the sandwiched case each block has rank one.
            for r in rays:
                petz_factor = tr(mul(r, root))**2
                sand_factor = tr(mul(mul(root, r), root))
                assert petz_factor == Fraction(91, 125)**2
                assert sand_factor == Fraction(337, 625)
                for factor in (petz_factor, sand_factor):
                    assert 4*u*v*factor*q == 4*u*w*factor < 1
            for sandwiched in (False, True):
                def moment(reference):
                    ans = 0
                    for r in rays:
                        if sandwiched:
                            y = mul(r, invroot)
                            term = tr(mul(y, y))
                        else:
                            term = tr(mul(mul(r, r), inv))
                        ans += u*u/reference*term
                    return ans
                assert moment(v) == q*moment(w) > q
                assert moment(w) == (Fraction(49, 25) if sandwiched else 2)
                assert 2*u*u/v == q  # identical ancillary states give equality


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run this verification.")
    qs = (2, 3, 4, 5, 6, 7, 9)
    print("Exact finite checks. Cutoffs", qs)
    check_scores(qs)
    check_cut(qs)
    print("1-2  score and homomorphism games, tensor and substitution laws")
    check_magic(qs)
    print("3-4  transport, nonzero error, magic square, Gram ranks 10 and 16")
    check_frames((2, 3, 5, 7))
    print("5    binary tests and local obstruction at cutoffs 2, 3, 5, 7")
    check_e7(qs)
    print("6    63 lines, 135 spaces, 945 flags, timed classical and assisted codes")
    check_channels(qs)
    check_posteriors(qs)
    print("6-8  intervals, lazy codes, compression, channel and posterior identities")
    check_blind(qs)
    print("9    prime reversals, exact values and conjugate three-event traces")
    print("PASS")


if __name__ == "__main__":
    main()

