"""Finite exact checks for Pillar 69. The universal arguments are in report.md."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, prod


def det(matrix):
    n = len(matrix)
    total = 0
    for perm in permutations(range(n)):
        parity = sum(perm[j] < perm[i] for i, j in combinations(range(n), 2))
        total += (-1) ** parity * prod(matrix[i][j] for i, j in enumerate(perm))
    return total


def characteristic(matrix, indices, x):
    return det([[x * (i == j) - matrix[i][j] for j in indices] for i in indices])


def polynomial_check(matrix, sites, expression):
    # Equality at d+1 distinct arguments suffices at degree at most d.
    for x in range(len(sites) + 1):
        assert characteristic(matrix, sites, x) == expression(x)


def spectral_checks():
    c = F(11, 10)
    defect = 2 * (c**6 + c**-6) - (c + c**8 + c**-9) - 1
    assert defect == F(1033590273836429, 235794769100000000)
    assert defect > F(1, 250)
    assert c**8 > 2
    assert F(1, 250) - F(1, 600) > F(9, 2**20)
    for k in (10000, 20000, 50000, 110000):
        # Diagonal similarity by diag(b,1,1,1) avoids the square root.
        b2 = F(k*k - 1, 2)
        z = F(-12, k+1)
        mat = [[1, 1, 1, z], [b2, 0, -1, 6], [b2, -1, 0, 6],
               [b2*z, 6, 6, 0]]
        for pair in ((1, 3), (2, 3)):
            polynomial_check(mat, pair, lambda x: x*x - 36)
        polynomial_check(mat, (1, 2, 3), lambda x: (x-1)*(x-8)*(x+9))
        polynomial_check(mat, (0, 1, 2), lambda x: (x-1)*(x*x-k*k))
        coupling = F(144*k, k+1)
        assert 72 + b2*z*z == coupling
        polynomial_check(mat, range(4),
                         lambda x: (x-1)*(x-k)*(x*(x+k)-coupling))
        assert F(144, 10*(k+1)) < defect
    k = 16
    mat = [[0, 1, k, -1], [1, 0, -1, k], [k, -1, 0, 1], [-1, k, 1, 0]]
    for sites in combinations(range(4), 3):
        polynomial_check(mat, sites, lambda x: (x-k)*(x*(x+k)-2))
    polynomial_check(mat, range(4), lambda x: (x-k)**2*((x+k)**2-4))
    assert 2*(1 + F(2, k)) < F(5, 2)
    assert 2**k - F(1, 2**k) - 1 - F(2, k) > F(5, 2)
    # The two Hankel determinants controlling trace and operator compression.
    assert det([[F(1, factorial(i+j+1)) for j in range(2)]
                for i in range(2)]) == -F(1, 12)
    assert det([[F(1, factorial(i+j+2)) for j in range(2)]
                for i in range(2)]) == -F(1, 144)
    for p in (F(-5, 2), F(-1), F(-1, 3), F(3, 2), F(2), F(7, 3)):
        a, b, d = [prod(p-i for i in range(j)) for j in (2, 3, 4)]
        assert 2*a*d - 3*b*b == p*(2-p)*a*a
        assert 3*a*d - 4*b*b == -(p-2)*(p+1)*a*a
    # Trace squares and elementary three-site Taylor coefficients.
    for a in (F(-1, 2), F(0), F(2, 3)):
        for t in range(9):
            h = [[0, a*t*t, t], [a*t*t, 0, t], [t, t, 0]]
            def power_diff(k):
                return sum(prod(h[path[i-1]][path[i]] for i in range(k))
                           for path in product(range(3), repeat=k)
                           if 0 in path and 1 in path)
            assert power_diff(2) == 2*a*a*t**4
            assert power_diff(3) == 6*a*t**4
            assert power_diff(4) == 4*t**4 + 8*a*a*t**6 + 2*a**4*t**8
    print("Exact characteristic polynomials, compression defects and derivatives passed.")


def recurrence_checks():
    for q in range(2, 65):
        g = q+1
        rho = F(-1, q)**q
        coefficients = [1-rho + F(g, q)*F(-1, q)**(q-i)
                        for i in range(1, g)]
        assert 0 <= min(coefficients) < max(coefficients) == coefficients[-1]
        assert (q+rho)/max(coefficients) > F(q-1, 2)
        assert 2*(q+rho)-(q-1)*max(coefficients) == g*(F(1, q)+rho)
        for d, t, values in ((1, 1, [1]*(q-1)),
                             (q+3, 2, [i*i+7 for i in range(2, g)])):
            z = [t] + values + [d]
            total = sum(z)
            residuals = [q*z[i+1]+z[i]-total for i in range(q)]
            assert sum(residuals) == sum(values)-(q-1)*t
            assert sum(a*b for a, b in zip(coefficients, residuals)) == (q+rho)*(d-t)
        # Reconstruct one strictly feasible exterior recurrence.
        t, d = 1, 2
        scale = (q+rho) / sum(coefficients)
        total = d+q*t+q*scale
        row = [t]
        for _ in range(q):
            row.append((total+scale-row[-1])/q)
        assert row[-1] == d and sum(row) == total and min(row) > 0
        # Error accounting from the large-order construction.
        assert F(144*(q-1), 10*(10000*q+1)) < F(1, 600)
        assert F(16+2*g*g, q*q) < 9
        for n in (q+1, q*q+1):
            h = q - F(q-1, n)
            delta = 1-h/q
            m = 1 + (2*q)//delta
            a = (1-delta/(2*q))/q
            assert q*a+delta/(2*q) == 1
            assert h*a+delta/2 < 1 and q*a+F(1, m) < 1
    # Integer lengths for the interlacing interval comparison in (2.2).
    # Each example is scaled so the right side of (2.1) is one.
    count = 0
    for length in range(2, 5):
        for coords in combinations(range(1, 14), 2*length-1):
            a = coords[::2]
            b = (0,) + coords[1::2]
            mass = sum(a)-sum(b)
            unit = max(F(sum(a), 2), mass)
            above = sum(max(0, hi-max(lo, unit)) for lo, hi in zip(b, a))
            assert unit-mass+above >= max(0, a[-1]-unit)
            count += 1
    print("Exterior recurrences passed for 2 through 64 and", count, "interlacing lists.")


def distances(graph):
    result = []
    for start in range(len(graph)):
        dist = {start: 0}
        todo = deque([start])
        while todo:
            i = todo.popleft()
            for j in graph[i]:
                if j not in dist:
                    dist[j] = dist[i]+1
                    todo.append(j)
        assert len(dist) == len(graph)
        result.append(dist)
    return result


def check_graph(graph, q, prime=False):
    size = len(graph)
    dist = distances(graph)
    assert all(dist[j][i] >= q for i, row in enumerate(graph) for j in row)
    if prime:
        # The least module containing each pair is obtained by repeatedly
        # adjoining every outside point distinguishing two known members.
        out = [sum(1 << j for j in row) for row in graph]
        inc = [sum(1 << i for i, row in enumerate(graph) if j in row)
               for j in range(size)]
        assert any(x.bit_count() != y.bit_count() for x, y in zip(out, inc))
        assert all(len({x.bit_count() for x in side}) > 1 for side in (out, inc))
        for a, b in combinations(range(size), 2):
            known = 1 << a
            pending = 1 << b
            while pending:
                bit = pending & -pending
                pending ^= bit
                u = bit.bit_length()-1
                known |= bit
                pending |= ((out[u] ^ out[a]) | (inc[u] ^ inc[a])) & ~known
            assert known.bit_count() == size
    return dist


def family(q, width, split, extra):
    n = q*width+1
    sibling = n if split else None
    interior = set(range(n+int(split)))
    outer = list(range(len(interior), len(interior)+q))
    z = len(interior)+q if extra else None
    graph = [set() for _ in range(len(interior)+q+int(extra))]
    for i in interior:
        graph[i] = {(i+j) % n for j in range(1, width+1)} | {outer[0]}
        if split and 0 in graph[i]:
            graph[i].add(sibling)
    for i, j in zip(outer, outer[1:]):
        graph[i].add(j)
    graph[outer[-1]] = set(interior)
    if extra:
        graph[0].add(z)
        graph[z].update(outer[:2])
    dist = check_graph(graph, q, prime=extra)
    vset = set(range(len(graph)))
    mass = [2]*len(interior) + [2*n]*q + [0]*int(extra)
    if split:
        mass[0] = mass[sibling] = 1
    total = 2*(q+1)*n
    assert sum(mass) == total
    for j in vset:
        incoming = sum(mass[i] for i in vset if j in graph[i])
        cost = mass[j] + q*incoming
        assert cost <= total
        assert (cost < total) == (j == z or (split and j in (0, sibling)))
        eligible = sum(mass[i] for i in vset if i != j and j not in graph[i]
                       and dist[i][j]+dist[j][i] == q+1)
        assert eligible >= (q-1)*incoming
        if not split:
            score = mass[j] + q*sum(mass[i] for i in graph[j])
            assert score == (4*q*n if j == z else total)
    # Reconstruct the certificate as literal moves on a multiset.
    multiplicity = [int(i < n) for i in interior] + [n]*q + [0]*int(extra)
    bag = Counter()
    goal = Counter()
    for i in vset:
        bag[frozenset(graph[i])] += q*multiplicity[i]
        goal[frozenset(vset-{i})] += multiplicity[i]

    def take(x):
        assert bag[x] > 0
        bag[x] -= 1

    def merge(x, y):
        take(x)
        take(y)
        bag[x|y] += 1
        if x & y:
            bag[x&y] += 1
        return x|y

    def finish(x, i):
        take(x)
        assert x <= vset-{i}
        bag[frozenset(vset-{i})] += 1

    usage = Counter()
    for h in range(n):
        tails = [(h+j*width) % n for j in range(q)]
        usage.update(tails)
        tiles = [frozenset(graph[i]) for i in tails]
        assert all(h not in x for x in tiles)
        assert all(x & y == {outer[0]} for x, y in combinations(tiles, 2))
        x = tiles[0]
        for y in tiles[1:]:
            x = merge(x, y)
        assert x & interior == {v for v in interior if v % n != h}
        for y in outer[1:]:
            x = merge(x, frozenset([y]))
        finish(x, h)
    assert usage == Counter({i: q for i in range(n)})
    for i in outer:
        for _ in range(n):
            x = frozenset(interior)
            for j in outer:
                if j != i:
                    x = merge(x, frozenset([j]))
            finish(x, i)
    assert +bag == +goal
    # At equality, a lifted sibling or new vertex is not covered in every row.
    if extra or split:
        assert any(any(all(j not in graph[(h+l*width) % n] for l in range(q))
                       for j in vset-{h}-set(outer)) for h in range(n))


def check_graphs():
    count = 0
    for q in range(2, 12):
        for width in (1, 2, 5):
            for split in (False, True):
                for extra in (False, True):
                    family(q, width, split, extra)
                    count += 1
        size = 2*(q+1)+3
        cycle = [{(i+1) % size} for i in range(size)]
        cycle[0].add(2)
        dist = check_graph(cycle, q, prime=True)
        assert all(dist[j][i] > q for i, row in enumerate(cycle) for j in row)
        for pattern in (({7, 9}, {7, 11}, {9, 11, 13}),
                        ({7, 11}, {7, 9}, {9, 13})):
            size = 16*q+1
            graph = [{(i+1) % size} for i in range(size)]
            for i, required in zip((0, 2, 4), pattern):
                graph[i].update(required)
                assert graph[i] & {7, 9, 11, 13} == required
            # No repeated two-step paths implies primeness in a strong graph.
            check_graph(graph, q)
            assert all(len({k for j in row for k in graph[j]}) ==
                       sum(len(graph[j]) for j in row) for row in graph)
            assert all(j > i for i, row in enumerate(graph[:-1]) for j in row)
    print(count, "interval constructions and 30 additional graphs passed.")


def check_private_extensions():
    count = 0
    for q in range(2, 8):
        g = q+1
        for m in (1, g+1):
            cells = [set(range(g))]
            for i in range(q):
                cells.append(set(range(g+i*m, g+(i+1)*m)))
            n = g+q*m
            graph = [set() for _ in range(2*n)]
            for i, cell in enumerate(cells):
                for x in cell:
                    graph[x] = cells[(i+1) % g] | {x+n}
                    graph[x+n] = cells[(i+1) % g] | cells[(i+2) % g]
                    if i == 0:
                        graph[x].add((x+1) % g)
            check_graph(graph, q, prime=True)
            # For these test inputs the inner graph is itself a tight cycle.
            weights = [F(1, g*g)]*g + [F(1, g*m)]*(q*m) + [F(0)]*n
            assert sum(weights) == 1
            for j in range(2*n):
                cost = weights[j]+q*sum(weights[i] for i in range(2*n) if j in graph[i])
                assert cost <= 1
                if m == 1:
                    score = weights[j]+q*sum(weights[i] for i in graph[j])
                    assert score == (1 if j < n else F(2*q, g))
            count += 1
    print(count, "private-vertex extensions passed.")


def check_comparisons():
    # Test the constructive proof of (6.6) on the whole pair and triple
    # incidence space, on a small grid of fractional-packing data.
    all_sites = frozenset(range(4))
    sets = [frozenset(i for i in all_sites if mask >> i & 1) for mask in range(16)]
    pairs = [x for x in sets if len(x) == 2]
    triples = [all_sites-{i} for i in range(4)]
    orders = list(permutations(range(4)))
    test_squares = [(a, b, a|b, a&b) for a in sets for b in sets
                    if len(a-b) == len(b-a) == 1]
    patterns = []
    for mask in range(1 << 10):
        required = {e for i, e in enumerate(pairs+triples) if mask >> i & 1}
        if any(frozenset((i,j)) in required and frozenset((i,k)) in required
               and (triples[i] in required or frozenset((j,l)) in required)
               for i,j,k,l in orders):
            continue
        patterns.append(required)
    count = 0
    for weights in ((1,1,1,1,1,1), (2,3,1,3,2,1), (4,1,2,0,3,1),
                    (0,0,0,2,0,0), (0,1,0,1,0,1), (2,2,2,2,2,2)):
        # A maximum fractional packing on four points using weighted pairs
        # uses a matching or a half-weight triangle, in half units below.
        # Validate the needed inequalities independently of this description.
        f = {x: 0 for x in sets}
        for e, w in zip(pairs, weights):
            f[e] = 2*w
        for t in triples:
            ev = [f[e] for e in pairs if e <= t]
            f[t] = max(max(ev), sum(ev)//2)
        f[all_sites] = max(max(f[t] for t in triples),
                           max(f[e]+f[all_sites-e] for e in pairs))
        a = f[all_sites]
        assert sum(f[t] for t in triples) <= 3*a
        for i, j, k, l in orders:
            assert f[triples[i]] + f[triples[j]] + f[frozenset((i,j))] <= 2*a
        for required in patterns:
            edges = [x for x in pairs if x in required]
            degree = [sum(i in x for x in edges) for i in range(4)]
            h = {x: 0 for x in sets}
            h[all_sites] = a
            if sorted(degree) == [0,2,2,2]:
                tri = triples[degree.index(0)]
                for x in sets[:-1]:
                    v = x & tri
                    if len(v) == 1:
                        h[x] = max(0, sum(f[e] for e in edges if v <= e)-f[tri])
                    else:
                        h[x] = f[v]
            else:
                b = [f[t] for t in triples]
                if max(degree) > 1:
                    b[degree.index(max(degree))] = 0
                for i, t in enumerate(triples):
                    h[t] = b[i]
                d = {}
                for e in pairs:
                    k, l = all_sites-e
                    d[e] = max(f[e] if e in required else 0, b[k]+b[l]-a)
                for i,j,k,l in orders:
                    key = frozenset([i])
                    h[key] = max(h[key], d[frozenset((i,j))]+d[frozenset((i,k))]-b[l])
                for e in pairs:
                    h[e] = max(d[e], sum(h[frozenset([i])] for i in e))
            assert all(h[x] >= f[x] for x in required)
            assert all(h[x] <= f[x] for x in triples+[all_sites])
            assert all(h[x]+h[y] <= h[union]+h[common]
                       for x,y,union,common in test_squares)
            count += 1
    print(count, "four-site comparison constructions passed on",
          len(patterns), "admissible incidence patterns.")


def check_cycle_completion():
    count = 0
    for q in range(2, 8):
        g = q+1
        n = g+1
        graph = [{(x+1) % n} for x in range(n)]
        originals = set(range(n))

        def path(x, y, length):
            assert length >= 2
            for _ in range(length-1):
                head = len(graph)
                graph[x].add(head)
                graph.append(set())
                x = head
            graph[x].add(y)

        for x, y in combinations(range(n), 2):
            ds = distances(graph)
            assert ds[x][y]+ds[y][x] >= g
            if ds[x][y]+ds[y][x] == g:
                continue
            if y in graph[x]:
                path(y, x, q)
            elif x in graph[y]:
                path(x, y, q)
            elif g >= 4:
                length = max(2, g-ds[y][x])
                assert length <= min(g-2, ds[x][y])
                path(x, y, length)
                path(y, x, g-length)
        for x in range(n):
            graph[x].add(len(graph))
            graph.append(set())
        outer = list(range(len(graph), len(graph)+q))
        for x, row in enumerate(graph):
            row.update(outer[:1] if x < n else outer[:2])
        graph.extend([{i+1} for i in outer[:-1]])
        graph.append(originals)
        ds = check_graph(graph, q, prime=True)
        mass = [1]*n+[0]*(len(graph)-n-q)+[n]*q
        assert sum(mass) == n*g
        for j in range(len(graph)):
            incoming = sum(mass[i] for i in range(len(graph)) if j in graph[i])
            payment = sum(mass[i] for i in range(len(graph)) if i != j
                          and j not in graph[i] and ds[i][j]+ds[j][i] == g)
            assert payment >= (q-1)*incoming
        count += 1
    print(count, "common-cycle completions passed, including all target payments.")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    spectral_checks()
    recurrence_checks()
    check_graphs()
    check_private_extensions()
    check_comparisons()
    check_cycle_completion()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()

