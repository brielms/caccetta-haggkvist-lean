#!/usr/bin/env python3
"""Pillar 87. Standalone integer/rational regressions for report.md."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, lcm, prod
from pathlib import Path
import ast
import sys


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), F(0))


def simplex(A, b, c):
    """Max c x subject to A x <= b, x >= 0, b >= 0. Return both witnesses."""
    m, n = len(b), len(c)
    assert m == len(A) and all(len(row) == n for row in A) and min(b) >= 0
    tab = [[F(z) for z in row] + [F(i == j) for j in range(m)] + [F(b[i])]
           for i, row in enumerate(A)]
    tab.append([-F(x) for x in c] + [F(0)]*(m+1))
    basis, seen = list(range(n, n+m)), set()
    while True:
        assert tuple(basis) not in seen
        seen.add(tuple(basis))
        j = next((j for j in range(n+m) if tab[m][j] < 0), None)
        if j is None:
            break
        possible = [(tab[i][-1]/tab[i][j], basis[i], i) for i in range(m) if tab[i][j] > 0]
        if not possible:
            # A nonnegative ray with positive objective certifies unboundedness.
            ray = [F(0)]*(n+m)
            ray[j] = F(1)
            for i in range(m):
                ray[basis[i]] = -tab[i][j]
            assert min(ray) >= 0 and all(dot(row, ray) <= 0 for row in A)
            assert dot(c, ray) > 0
            return None
        _, _, i = min(possible)
        pivot = tab[i][j]
        tab[i] = [v/pivot for v in tab[i]]
        for k in range(m+1):
            if k != i and tab[k][j]:
                scale = tab[k][j]
                tab[k] = [v-scale*w for v, w in zip(tab[k], tab[i])]
        basis[i] = j
    x = [F(0)]*(n+m)
    for i in range(m):
        x[basis[i]] = tab[i][-1]
    x, y = x[:n], tab[m][n:n+m]
    assert min(x+y) >= 0
    assert all(dot(row, x) <= z for row, z in zip(A, b))
    assert all(dot(col, y) >= z for col, z in zip(zip(*A), c))
    assert dot(c, x) == dot(b, y) == tab[m][-1]
    return dot(c, x), x, y


def interval(n, d):
    return [{(x+j) % n for j in range(1, d+1)} for x in range(n)]


def transpose(out):
    rev = [set() for _ in out]
    for x, row in enumerate(out):
        for y in row:
            rev[y].add(x)
    return rev


def bfs(out, origin):
    dist = {origin: 0}
    todo = deque([origin])
    while todo:
        u = todo.popleft()
        for v in out[u]:
            if v not in dist:
                dist[v] = dist[u]+1
                todo.append(v)
    return dist


def flat_lp(out, chain, degree, exact=False):
    """Paired flat or filling certificates over the real flag complex."""
    flags = sorted(_tw_flags(out, degree+1))
    n = len(flags)
    assert chain.keys() <= set(flags)
    cols, costs = [], []
    if not exact:
        for f in flags:
            atom = [int(f == v) for v in flags]
            cols.extend([atom, [-v for v in atom]])
            costs.extend([1, 2 if degree else 1])
    for sigma in sorted(_tw_flags(out, degree+2)):
        bd = _tw_boundary({sigma: 1})
        atom = [bd.get(v, 0) for v in flags]
        cols.extend([atom, [-v for v in atom]])
        costs.extend([1, 2])
    if not cols:
        return None if any(chain.values()) else F(0)
    A = [a+[-t for t in a] for a in cols]
    z = [chain.get(f, 0) for f in flags]
    opt = simplex(A, costs, z+[-v for v in z])
    if opt is None:
        return None
    value, test, coeff = opt
    assert all(dot(row, coeff) == v for row, v in zip(zip(*cols), z))
    phi = [test[i]-test[i+n] for i in range(n)]
    assert dot(z, phi) == value
    return value


def cycle_counts(out):
    # Trace in the square-zero ring, checked by independent canonical DFS.
    hist, direct = Counter(), Counter()
    for a in range(len(out)):
        states = Counter({(a, 0): 1})
        for size in range(1, len(out)+1):
            new = Counter()
            for (x, mask), count in states.items():
                for y in out[x]:
                    if not mask >> y & 1:
                        new[y, mask | (1 << y)] += count
                        if y == a:
                            hist[size] += count
            states = new
        def visit(x, seen):
            for y in out[x]:
                if y == a:
                    direct[len(seen)] += 1
                if y > a and y not in seen:
                    visit(y, seen | {y})
        visit(a, {a})
    assert hist == Counter({k: k*v for k, v in direct.items()})
    return direct


def check_intervals():
    tested = profiles = 0
    for q in range(2, 11):
        for d in range(1, 7):
            n = q*d+1
            out = interval(n, d)
            assert all(len(row) == d for row in transpose(out))
            assert bfs(out, 0) == {i: (i+d-1)//d for i in range(n)}
            edges = _tw_flags(out, 2)
            triangles = _tw_flags(out, 3)
            assert len(edges) == n*d and len(triangles) == n*comb(d, 2)
            assert all((j-i) % n + (k-j) % n == (k-i) % n for i, j, k in triangles)
            # Winding projection, fan lifts, and arbitrary signed coefficients.
            T, fan = {}, {}
            for i, j in edges:
                r = (j-i) % n
                c = (3*i+5*j) % 9-4
                _tw_add(T, (i, j), c)
                H = {(i, (i+s) % n, (i+s+1) % n): 1 for s in range(1, r)}
                assert H.keys() <= triangles
                b = _tw_boundary(H)
                assert sum(b.values()) == len(H) == r-1 and not _tw_boundary(b)
                target = {((i+s) % n, (i+s+1) % n): 1 for s in range(r)}
                _tw_add(target, (i, j), -1)
                assert b == target
                for f in H:
                    _tw_add(fan, f, c)
            expanded = T.copy()
            for f, c in _tw_boundary(fan).items():
                _tw_add(expanded, f, c)
            assert all((j-i) % n == 1 for i, j in expanded)
            assert _tw_boundary(expanded) == _tw_boundary(T)
            assert sum(expanded.values()) == sum(c*((j-i) % n) for (i, j), c in T.items())
            for b in range(1, 5):
                length = (n*b+d-1)//d
                path = [j*d % n for j in range(length)]+[0]
                walk = Counter(zip(path, path[1:]))
                assert walk.keys() <= edges and not _tw_boundary(walk)
                assert sum(c*((j-i) % n) for (i, j), c in walk.items()) == n*b
                assert _tw_mass(walk) == length and _tw_mass({e: -c for e, c in walk.items()}) == 2*length
            if n <= 14:
                edge, vertex = _tw_direct(out)
                for s in range(1, n+1):
                    assert edge[s] == sum(min(j, s, n-s) for j in range(1, d+1))
                    assert vertex[s] == min(d, n-s)
                profiles += 1
            if n <= 10:
                hist = cycle_counts(out)
                assert min(hist) == q+1 and hist[n] >= 1
            # Continuum grid transfer (14)-(17), including all triangle marginals.
            eta = F(1, 2*q)
            assert 0 < 1-eta and d+eta < F(n, q)
            assert F(1, q)-F(len(edges), n*n) == F(1, q*n)
            assert F(len(triangles), n**3) == F(d*(d-1), 2*n*n)
            all_bd = _tw_boundary(dict.fromkeys(triangles, 1))
            assert all(all_bd.get((i, j), 0) == 2*d+1-3*((j-i) % n) for i, j in edges)
            assert sum(all_bd.values()) == len(triangles)
            assert not _tw_boundary(all_bd)
            # An affine measurable test integrated exactly over the jitter intervals.
            # phi(x,y) = 1/4 + (x+2y)/8, delta phi = 1/4 + 3y/8.
            mid = [(i+eta/2)/n for i in range(n)]
            avg = {(i, j): F(1, 4)+(mid[i]+2*mid[j])/8 for i, j in edges}
            cob = {f: _tw_pair(avg, _tw_boundary({f: 1})) for f in triangles}
            assert all(-2 <= z <= 1 for z in avg.values())
            assert all(z == F(1, 4)+3*mid[f[1]]/8 <= 1 for f, z in cob.items())
            assert _tw_pair(avg, all_bd) == sum(cob.values())
            # In each cell, eta^(-k-1) times the relative product volume equals one.
            assert all((eta/n)**k * (1/eta)**k == F(1, n**k) for k in range(1, 5))
            for s in range(n+1):
                z = min(F(s, n), F(n-s, n), F(1, q))
                continuum = z*F(1, q)-z*z/2
                discrete = F(sum(min(j, s, n-s) for j in range(1, d+1)), n*n)
                assert abs(discrete-continuum) <= F(2, n)
            tested += 1
    # Signed primal-dual LPs, with a ray on an essential cycle.
    for n, d in ((5, 2), (7, 2), (7, 3)):
        out = interval(n, d)
        L = {(i, (i+1) % n): 1 for i in range(n)}
        assert flat_lp(out, L, 1) == n and flat_lp(out, L, 1, True) is None
        for sign in (1, -1):
            bd = _tw_boundary({(0, j, j+1): sign for j in range(1, d)})
            for exact in (False, True):
                assert flat_lp(out, bd, 1, exact) == (d-1)*(1 if sign > 0 else 2)
        for j in range(1, n):
            p = {(0,): -1, (j,): 1}
            assert flat_lp(out, p, 0) == 2-(j in out[0])
            assert flat_lp(out, p, 0, True) == min((j+d-1)//d, 2*((n-j+d-1)//d))
    print("Intervals:", tested, "grids,", profiles, "enumerated profile pairs, signed LPs OK")


# Section 4. Directed flag concatenation, cones, signed calibrations and cut profiles.
def _tw_cycle(g):
    return [{(i + 1) % g} for i in range(g)]


def _tw_join(base, children):
    vertex, owner = [], []
    for i, child in enumerate(children):
        vertex.append(list(range(len(owner), len(owner) + len(child))))
        owner.extend([i] * len(child))
    out = [set() for _ in owner]
    for i, child in enumerate(children):
        external = {v for j in base[i] for v in vertex[j]}
        for a, row in enumerate(child):
            out[vertex[i][a]] = external | {vertex[i][b] for b in row}
    return out, owner, vertex


def _tw_flags(out, size):
    def extend(path, candidates):
        if len(path) == size:
            yield path
        else:
            for x in candidates:
                yield from extend(path + (x,), candidates & out[x])
    return set(extend((), set(range(len(out)))))


def _tw_add(result, flag, c):
    result[flag] = result.get(flag, 0) + c
    if not result[flag]:
        del result[flag]


def _tw_boundary(chain):
    answer = {}
    for flag, c in chain.items():
        if len(flag) > 1:
            for k in range(len(flag)):
                _tw_add(answer, flag[:k] + flag[k + 1:], c * (-1)**k)
    return answer


def _tw_project(chain, owner):
    answer = {}
    for flag, c in chain.items():
        image = tuple(owner[x] for x in flag)
        if len(set(image)) == len(image):
            _tw_add(answer, image, c)
    return answer


def _tw_mass(chain):
    return sum(max(c, -2*c) for c in chain.values())


def _tw_pair(cochain, chain):
    return sum(c * cochain.get(e, 0) for e, c in chain.items())


def _tw_direct(out):
    n = len(out)
    edge, vertex = [n*n + 1] * (n+1), [n + 1] * (n+1)
    bits = [sum(1 << j for j in row) for row in out]
    for mask in range(1 << n):
        count = mask.bit_count()
        remaining, cut, heads = mask, 0, 0
        while remaining:
            bit = remaining & -remaining
            leave = bits[bit.bit_length()-1] & ~mask
            cut += leave.bit_count()
            heads |= leave
            remaining -= bit
        edge[count] = min(edge[count], cut)
        vertex[count] = min(vertex[count], heads.bit_count())
    return edge, vertex


def _tw_heterogeneous():
    from itertools import product
    # A base triangle and a fourth block, with a mixture of internal dimensions.
    base = [{1, 2}, {2}, {3}, set()]
    children = [[{1, 2}, {2}, set()], [{1}, set()], [set()], _tw_cycle(3)]
    out, owner, vertices = _tw_join(base, children)
    src = [_tw_direct(child) for child in children]
    n, sizes = len(out), list(map(len, children))
    edge, vertex = [n*n + 1] * (n+1), [n + 1] * (n+1)
    for counts in product(*(range(k+1) for k in sizes)):
        s = sum(counts)
        hit = {j for i, row in enumerate(base) if counts[i] for j in row}
        internal = sum(src[i][0][c] for i, c in enumerate(counts))
        cross = sum(counts[i]*(sizes[j]-counts[j])
                    for i, row in enumerate(base) for j in row)
        shadow = sum(sizes[i]-c if i in hit else src[i][1][c]
                     for i, c in enumerate(counts))
        edge[s] = min(edge[s], internal + cross)
        vertex[s] = min(vertex[s], shadow)
    assert (edge, vertex) == _tw_direct(out)
    assembled = set()
    for h in range(1, 5):
        for blocks in _tw_flags(base, h):
            choices = []
            for i in blocks:
                choices.append([tuple(vertices[i][v] for v in face)
                                for d in range(1, 5)
                                for face in _tw_flags(children[i], d)])
            for factors in product(*choices):
                flag = sum(factors, ())
                if len(flag) > 4:
                    continue
                assert flag not in assembled
                assembled.add(flag)
                faces = {}
                if len(flag) > 1:
                    offset = 0
                    for j, factor in enumerate(factors):
                        for k in range(len(factor)):
                            local = factor[:k] + factor[k+1:]
                            face = sum(factors[:j]+(local,)+factors[j+1:], ())
                            _tw_add(faces, face, (-1)**(offset+k))
                        offset += len(factor)
                assert faces == _tw_boundary({flag: 1})
                assert not _tw_boundary(faces)
                assert _tw_project(faces, owner) == _tw_boundary(
                    _tw_project({flag: 1}, owner))
    assert assembled == set().union(*(_tw_flags(out, k) for k in range(1, 5)))
    # Compare the global flat objective with its split for signed arrays.
    for degree in (0, 1, 2):
        target = {f: (sum(f) % 5)-2 for f in assembled if len(f) == degree+1}
        extension = {f: (sum(f) % 3)-1 for f in assembled if len(f) == degree+2}
        def block(f):
            groups = {owner[v] for v in f}
            return owner[f[0]] if len(groups) == 1 else -1
        residual = target.copy()
        for f, c in _tw_boundary(extension).items():
            _tw_add(residual, f, -c)
        def mass(chain):
            return _tw_mass(chain) if degree else sum(abs(c) for c in chain.values())
        total = mass(residual) + _tw_mass(extension)
        shifted = target.copy()
        mixed = {f: c for f, c in extension.items() if block(f) == -1}
        for f, c in _tw_boundary(mixed).items():
            _tw_add(shifted, f, -c)
        split = _tw_mass(mixed) + mass({f: c for f, c in shifted.items() if block(f) == -1})
        for i in range(len(children)):
            local = {f: c for f, c in extension.items() if block(f) == i}
            error = {f: c for f, c in shifted.items() if block(f) == i}
            for f, c in _tw_boundary(local).items():
                _tw_add(error, f, -c)
            split += _tw_mass(local) + mass(error)
        assert total == split


def _tw_formula(g, old):
    edge, vertex = old
    size = len(edge)-1
    n = size*g
    perimeter, shadow = [0]*(n+1), [0]*(n+1)
    for s in range(1, n+1):
        t, d = divmod(s-1, size)
        r = d+1
        shadow[s] = size-r if t == g-1 else size+vertex[r]
        k = min(s, n-s)
        if g == 3:
            assert k*(n-k) % 2 == 0
            perimeter[s] = k*(n-k)//2
        elif k <= 2*size:
            perimeter[s] = min(size*k - a*(k-a) + edge[a] + edge[k-a]
                               for a in range(max(0, k-size), min(k, size)+1))
        else:
            perimeter[s] = size*size + edge[k % size]
        if g >= 4 and 2*size <= s <= n-2*size:
            assert perimeter[s] == size*size + edge[s % size]
    assert all(perimeter[(a+b) % n] <= perimeter[a]+perimeter[b]
               for a in range(n) for b in range(n))
    return perimeter, shadow


def _tw_uncompressed(g, old):
    from itertools import product
    edge, vertex = old
    size = len(edge)-1
    n = size*g
    perimeter, shadow = [n*n+1]*(n+1), [n+1]*(n+1)
    for counts in product(range(size+1), repeat=g):
        s = sum(counts)
        cost = sum(edge[c]+counts[i-1]*(size-c) for i, c in enumerate(counts))
        heads = sum(size-c if counts[i-1] else vertex[c]
                    for i, c in enumerate(counts))
        perimeter[s] = min(perimeter[s], cost)
        shadow[s] = min(shadow[s], heads)
    return perimeter, shadow


def _tw_circuit(g, size, length):
    remaining = length-g
    path = []
    for i in range(g):
        added = min(remaining, size-1)
        path.extend(range(i*size, i*size+added+1))
        remaining -= added
    assert not remaining and len(path) == len(set(path)) == length
    return dict.fromkeys(zip(path, path[1:]+path[:1]), 1)


def _tw_rectangles(out, size):
    from fractions import Fraction
    a, b, u, v = 0, 1, size, size+1
    faces = _tw_flags(out, 3)
    cells = _tw_flags(out, 4)
    sigma = (a, b, u, v)
    assert sigma in cells
    witness = {(a, b, v): 1, (a, b, u): -1}
    rectangle = {(a, u): 1, (b, v): 1, (a, v): -1, (b, u): -1}
    phi = {(a, u): 1, (b, v): 1, (a, v): -1, (a, b): -1, (u, v): -1}
    assert _tw_boundary(witness) == rectangle and not _tw_boundary(rectangle)
    assert _tw_mass(rectangle) == 6 and _tw_mass(witness) == _tw_pair(phi, rectangle) == 3
    assert all(-2 <= _tw_pair(phi, _tw_boundary({f: 1})) <= 1 for f in faces)
    for sign in (1, -1):
        boundary = _tw_boundary({sigma: sign})
        cost = _tw_mass({sigma: sign})
        psi = {f: Fraction(cost*c, 4) for f, c in boundary.items()}
        assert _tw_mass(boundary) == 6 and _tw_pair(psi, boundary) == cost
        assert all(-2 <= c <= 1 for c in psi.values())
        assert all(-2 <= _tw_pair(psi, _tw_boundary({t: 1})) <= 1 for t in cells)


def _tw_reduction(out, owner, size, g):
    # Fill each individual discrepancy from the chain homotopy in (T4).
    triangles = _tw_flags(out, 3)
    paths = [list(zip(range(i*size, x), range(i*size+1, x+1)))
             for x, i in enumerate(owner)]
    for x, row in enumerate(out):
        for y in row:
            i, j = owner[x], owner[y]
            diff = {(x, y): 1}
            for u in paths[x]:
                _tw_add(diff, u, 1)
            for u in paths[y]:
                _tw_add(diff, u, -1)
            if i == j:
                w = ((i+1) % g)*size
                fill = {e+(w,): c for e, c in diff.items()}
            else:
                _tw_add(diff, (i*size, j*size), -1)
                fill = {e+(y,): 1 for e in paths[x]}
                for e in paths[y]:
                    _tw_add(fill, (i*size,)+e, -1)
            assert fill.keys() <= triangles and _tw_boundary(fill) == diff
    for t in triangles:
        assert not _tw_project(_tw_boundary({t: 1}), owner)


def check_towers():
    _tw_heterogeneous()
    for g in range(3, 10):
        old, out = ([0, 0], [0, 0]), [set()]
        for m in range(1, 1 + (4 if g == 3 else 3 if g <= 6 else 2)):
            size = len(out)
            out, owner, _ = _tw_join(_tw_cycle(g), [out]*g)
            n = len(out)
            now = _tw_formula(g, old)
            assert all(now[0][(a+b) % n] <= now[0][a]+now[0][b]
                       for a in range(n) for b in range(n))
            if (size+1)**g <= 150000:
                assert now == _tw_uncompressed(g, old)
            if n <= 16:
                assert now == _tw_direct(out)
            if g >= 4 and m == 2:
                assert now[0][g] == g*g - (g*g)//4 + 2 < size**2
            old = now
            assert all(len(row)*(g-1) == n-1 for row in out)
            assert F(1+(g-1)*len(out[0]), n) == 1
            # Exact 1,2 path costs from the zero word and first differing digit.
            rev = transpose(out)
            distances = [2*n]*n
            distances[0] = 0
            for _ in range(n):
                change = False
                for i in range(n):
                    for group, cost in ((out[i], 1), (rev[i], 2)):
                        for j in group:
                            if distances[j] > distances[i]+cost:
                                distances[j] = distances[i]+cost
                                change = True
                if not change:
                    break
            for j in range(1, n):
                digit = j
                while digit >= g:
                    digit //= g
                expected = min(digit, 2*(g-digit))
                assert distances[j] == (expected if j >= size else min(3, expected))
            assert all(sum(v in row for row in out)*(g-1) == n-1 for v in range(n))
            # Exact return through g steps and both ranges of simple circuits.
            if n <= 81:
                for x in range(n):
                    reach = {x}
                    for k in range(1, g+1):
                        reach = {v for u in reach for v in out[u]}
                        assert (x in reach) == (k == g)
            turn = {(i, (i+1) % g): 1 for i in range(g)}
            for length in range(g, n+1):
                circuit = _tw_circuit(g, size, length)
                assert all(v in out[u] for u, v in circuit)
                assert not _tw_boundary(circuit)
                assert _tw_project(circuit, owner) == turn
                assert _tw_mass(circuit) == length
                if length <= size:
                    inner = _tw_circuit(g, size//g, length)
                    assert all(v in out[u] and size in out[u] for u, v in inner)
                    assert not _tw_project(inner, owner)
                    for sign in (1, -1):
                        cone = {e+(size,): sign for e in inner}
                        z = dict.fromkeys(inner, sign)
                        assert _tw_boundary(cone) == z
                        assert _tw_mass(z) == _tw_mass(cone) == length*(1 if sign > 0 else 2)
            if n <= 36:
                _tw_reduction(out, owner, size, g)
                if m > 1:
                    _tw_rectangles(out, size)
    print("Towers: substitution, homology, signed flat costs and both cut profiles OK")


def check_blind():
    """Geometric blindness, matched games and the extra current measurement."""
    from collections import Counter, deque
    from fractions import Fraction as F
    from heapq import heappop, heappush
    from itertools import product

    def transpose(graph):
        rev = [set() for _ in graph]
        for x, row in enumerate(graph):
            for y in row:
                rev[y].add(x)
        return rev

    def saddle(graph, q, x, y, total):
        assert sum(x) == sum(y) == total and min(x + y) >= 0
        for i, row in enumerate(graph):
            assert x[i] + q * sum(x[j] for j in row) >= 1
        for i, row in enumerate(transpose(graph)):
            assert y[i] + q * sum(y[j] for j in row) <= 1

    def distances(graph):
        rev = transpose(graph)
        weighted = [[(v, 1) for v in row] + [(v, 2) for v in rev[i]]
                    for i, row in enumerate(graph)]
        result, girth = [], len(graph) + 1
        for i in range(len(graph)):
            walk = {i: 0}
            todo = deque([i])
            while todo:
                x = todo.popleft()
                for y in graph[x]:
                    if y not in walk:
                        walk[y] = walk[x] + 1
                        todo.append(y)
            assert len(walk) == len(graph)
            girth = min(girth, 1 + min(walk[j] for j in rev[i]))
            dist = [2 * len(graph)] * len(graph)
            dist[i] = 0
            heap = [(0, i)]
            while heap:
                d, x = heappop(heap)
                if d == dist[x]:
                    for y, cost in weighted[x]:
                        if d + cost < dist[y]:
                            dist[y] = d + cost
                            heappush(heap, (d + cost, y))
            result.append(dist)
        return result, girth

    def cuts(graph):
        h = len(graph)
        values = []
        for mask in range(1 << h):
            outside = [y for x, row in enumerate(graph) if mask >> x & 1
                       for y in row if not (mask >> y & 1)]
            values.append((mask.bit_count(), len(outside), len(set(outside))))
        for t in range(h + 1):
            for measure in (1, 2):
                assert min(z[measure] for z in values if z[0] == t) == int(0 < t < h)
        return [z[1] for z in values]

    def paths(graph):
        # Direct path DFS, then pack ordered lists by disjoint masks.
        masks, cycles = Counter(), []
        def extend(vertices, mask):
            masks[mask] += 1
            for y in graph[vertices[-1]]:
                if y == vertices[0] == min(vertices):
                    cycles.append(vertices)
                if not (mask >> y & 1):
                    extend(vertices + [y], mask | (1 << y))
        for x in range(len(graph)):
            extend([x], 1 << x)
        packed = []
        if len(graph) <= 9:
            old = Counter({0: 1})
            for _ in graph:
                new = Counter()
                for a, f in old.items():
                    for b, e in masks.items():
                        if not (a & b):
                            new[a | b] += f * e
                poly = Counter()
                for a, f in new.items():
                    poly[a.bit_count()] += f
                packed.append(poly)
                old = new
        return cycles, packed

    def cycle_histogram(order, packed):
        hist = Counter()
        for a in range(len(packed[0])):
            poly = Counter({0: 1})
            for mark in order:
                new = Counter()
                for i, b in poly.items():
                    for j, c in packed[mark][a].items():
                        new[i + j] += b * c
                poly = new
            for degree, coeff in poly.items():
                assert coeff % (a + 1) == 0
                hist[degree] += coeff // (a + 1)
        return hist

    def reduced(vals, q, direction):
        m = len(vals)
        order = [(direction * i) % m for i in range(m)]
        slope, intercept = F(1), F(0)
        for i in order:
            slope = -vals[i] * slope / q
            intercept = (1 - vals[i] * intercept) / q
        x = [F(0)] * m
        x[0] = intercept / (1 - slope)
        for i in order:
            t = (1 - vals[i] * x[i]) / q
            j = (i + direction) % m
            if j == 0:
                assert t == x[0]
            x[j] = t
        return x

    checked = 0
    params = [(q, q + 2, 2*q + 1, q + q % 2) for q in range(2, 8)]
    params += [(2, 5, 7, 4), (5, 9, 15, 8)]
    for q, m, h, k in params:
        s, g = F(-1, q), q + 1
        B = F(h - 1, g) + (1 - s**(h - 1)) / (g*g)
        c = (s**(h - 1) - s**(h - k - 2)) / (g * (q + s**(h - 1) - s**(h - k - 2)))
        a, b = 1 / B, 1 / (B + c * (1 - s**h) / (1 - s))
        assert 0 < b < a < 1
        cells, laws, inside, cycles, packed = [], [], [], [], []
        for mark, (step, val, first) in enumerate(((1, a, F(0)), (-1, b, c))):
            graph = [{(x + step) % h} for x in range(h)]
            graph[0].add(k)
            cells.append(graph)
            x, y = [F(0)] * h, [F(0)] * h
            x[step] = first
            for i in range(1, h):
                x[(step*(i + 1)) % h] = (1 - x[(step*i) % h]) / q
            if mark:
                y = [x[(k - i) % h] for i in range(h)]
            else:
                for i in range(h - 1, 0, -1):
                    y[i] = (1 - y[(i + 1) % h]) / q
            saddle(graph, q, x, y, 1 / val)
            laws.append(([z * val for z in x], [z * val for z in y]))
            d, girth = distances(graph)
            inside.append(d)
            cy, pk = paths(graph)
            assert sorted(map(len, cy)) == [girth, h] and girth == (k + 1 if mark else h - k + 1)
            cycles.append(cy)
            packed.append(pk)
        if h <= 9:
            assert cuts(cells[0]) == cuts(cells[1])
            assert cuts(transpose(cells[0])) == cuts(transpose(cells[1]))
        z, u = -a / q, b / a - 1
        D = 1 - z**m * (1 + u)**2
        common, sums = None, {}
        for r in range(1, m // 2 + 1):
            order = [int(i in (0, r)) for i in range(m)]
            vals = [b if mark else a for mark in order]
            graph = []
            for i, mark in enumerate(order):
                start = h * ((i + 1) % m)
                for row in cells[mark]:
                    graph.append({i*h + x for x in row} | set(range(start, start + h)))
            x, y = reduced(vals, q, 1), reduced(vals, q, -1)
            X = [x[i]*t for i, mark in enumerate(order) for t in laws[mark][0]]
            Y = [y[i]*t for i, mark in enumerate(order) for t in laws[mark][1]]
            S = sum(x)
            saddle(graph, q, X, Y, S)
            assert q * D * S == sum(
                z**l * (m + 2*l*u + u*u*(max(0, l-r) + max(0, l-m+r))) for l in range(m))
            for p in sums:
                assert sums[p] - S == (u*u*z**(p+1)*(1-z**(r-p))*(1-z**(m-p-r))
                                       / (q*D*(1-z)**2))
            sums[r] = S
            def opposite(x):
                return h * ((r - x // h) % m) + (k - x % h) % h

            finite = Counter()
            for i, mark in enumerate(order):
                apex = ((i + 1) % m) * h
                for cycle in cycles[mark]:
                    boundary = Counter()
                    lifted = [h*i + j for j in cycle]
                    edges = list(zip(lifted, lifted[1:] + lifted[:1]))
                    for src, dst in edges:
                        assert dst in graph[src] and apex in graph[src] & graph[dst]
                        boundary[src, dst] += 1
                        boundary[src, apex] -= 1
                        boundary[dst, apex] += 1
                    assert {e: v for e, v in boundary.items() if v} == dict(Counter(edges))
                    finite[len(edges)] += 1
            assert finite == Counter({h: m, h-k+1: m-2, k+1: 2})
            for x0, row in enumerate(graph):
                for y0 in row:
                    assert opposite(x0) in graph[opposite(y0)]
                    for w in graph[y0] & row:
                        # Coboundary of the join indicator on every triangle.
                        i, j, l = x0 // h, y0 // h, w // h
                        assert (i != j) + (j != l) == (i != l)
            d, girth = distances(graph)
            assert girth == min(m, h-k+1, k+1) > q
            hist = Counter()
            for x0, row in enumerate(graph):
                i = x0 // h
                for y0, distance in enumerate(d[x0]):
                    offset = (y0 // h - i) % m
                    assert (len(row & graph[y0]) >= h) == (offset == 0)
                    expected = (min(offset, 2*(m-offset)) if offset else
                                min(3, inside[order[i]][x0 % h][y0 % h]))
                    assert distance == expected
                    if x0 != y0:
                        hist[distance] += 1
                        assert (min(distance, 2) == 1) == (y0 in row)
                        assert (min(2*distance, 3) == 2) == (y0 in row)
                        assert min(distance, 1) == 1
            assert min(min(d[x0][y0], d[y0][x0])
                       for x0 in range(h) for y0 in range(r*h, (r+1)*h)) == r
            # Cut equality at all shores follows from skeleton and outdegrees.
            data = (hist, finite, cycle_histogram(order, packed),
                    [len(row) for row in graph],
                    {tuple(sorted((i, j))) for i, row in enumerate(graph) for j in row})
            if common is not None:
                assert common == data
            common = data
            if m == 4 and h == 5:
                # Independent cycle enumeration through length 2m, including two turns.
                actual = Counter()
                def visit(vertices, joins):
                    last = vertices[-1]
                    for nxt in graph[last]:
                        count = joins + (nxt // h != last // h)
                        if nxt == vertices[0] and count:
                            actual[len(vertices)] += 1
                        if len(vertices) < 2*m and nxt > vertices[0] and nxt not in vertices:
                            visit(vertices + [nxt], count)
                for root in range(h):
                    visit([root], 0)
                assert actual == {i: v for i, v in data[2].items() if i <= 2*m}
                for counts in product(range(h + 1), repeat=m):
                    chosen = {(i*h + j) for i, count in enumerate(counts)
                              for j in range(1, count+1) if j < h}
                    chosen.update(i*h for i, count in enumerate(counts) if count == h)
                    exits = [j for i in chosen for j in graph[i] if j not in chosen]
                    assert len(exits) == sum(
                        (0 < t < h) + t*(h-counts[(i+1) % m]) for i, t in enumerate(counts))
                    assert len(set(exits)) == sum(
                        h-t if counts[i-1] else int(0 < t < h) for i, t in enumerate(counts))
            checked += 1
        assert len(set(sums.values())) == m // 2 and sums[1] > sums[2]
        K = m//2
        for twice_price in (F(K-1), F(2*K-1, 2), F(K), F(1, 2)):
            distinguish = len({min(r, twice_price) for r in sums}) == K
            assert distinguish == (twice_price > K-1)
    print("Blindness: verified", checked, "graphs in", len(params), "spacing families")

def masks(n):
    return [{i for i in range(n) if m >> i & 1} for m in range(1 << n)]


def criterion_constant(out):
    edge, _ = _tw_direct(out)
    n = len(out)
    return max(F(n-k, n*edge[k]) for k in range(1, n))


def coarea(out, f):
    C = criterion_constant(out)
    n = len(f)
    per = _tw_direct(out)[0]
    tv = sum(max(0, f[i]-f[j]) for i, row in enumerate(out) for j in row)
    levels = sorted(set(f))
    loss, summed = F(0), 0
    for a, b in zip(levels, levels[1:]):
        U = {i for i in range(n) if f[i] > a}
        P = sum(len(out[i]-U) for i in U)
        k = len(U)
        shape, size = C*(P-per[k]), C*per[k]-F(n-k, n)
        assert min(shape, size) >= 0
        summed += (b-a)*P
        loss += (b-a)*(shape+size)
    assert summed == tv and loss == F(sum(f), n)+C*tv-max(f)
    return C


def step_excess(out, q, mass):
    # Independent-cell weighted minimizers in (32).
    n, rev = len(out), transpose(out)
    shores = masks(n)
    def mu(U):
        return sum(mass[i] for i in U)
    def neigh(U):
        return set().union(*(out[i] for i in U))
    least, cost, bd = [], [], []
    for i in range(n):
        candidates = [(mu((out[i] | neigh(U))-U), U) for U in shores if not U & rev[i]]
        v = min(a for a, U in candidates)
        K = set.intersection(*(U for a, U in candidates if a == v))
        B = (out[i] | neigh(K))-K
        assert mu(B) == v and K.isdisjoint(rev[i])
        least.append(K)
        cost.append(v)
        bd.append(B)
    marked = {(i, j) for i in range(n) for j in out[i] & least[i]}
    desc = {(i, j) for i, j in marked if i not in neigh(least[j])}
    assert all(least[j] < least[i] for i, j in desc)
    loss = tail = density = 0
    for i in range(n):
        paid = {x for x, y in marked-desc if y == i}
        assert paid <= bd[i] and paid.isdisjoint(out[i])
        loss += mass[i]*mu(bd[i]-paid-out[i])
        gap = sum(mass)-mu(out[i])-(q-1)*cost[i]
        assert gap >= 0
        tail += mass[i]*gap
        density += mass[i]*mu(out[i])
    charge = sum(mass[i]*mass[j] for i, j in desc)
    assert q*density-sum(mass)**2 == (q-1)*(charge-loss)-tail
    return desc


def score_distance(out, q, mass, threshold):
    # Direct spoke currents, paths, cycles and a closed separating potential.
    n = len(out)
    rev = transpose(out)
    load = [mass[j]+q*sum(mass[i] for i in rev[j]) for j in range(n)]
    T, Z = {}, {}
    high = {j for j in range(n) if load[j] > threshold}
    for j in range(n):
        path = [j]+[n+1+j*(q-1)+k for k in range(q-1)]+[n]
        for e in zip(path, path[1:]):
            T[e] = Z[e] = threshold
        T[n, j] = max(load[j], threshold)
        Z[n, j] = threshold
    assert not _tw_boundary(Z)
    R = {e: T[e]-Z[e] for e in T}
    assert _tw_mass(R) == sum(max(0, v-threshold) for v in load)
    def test(e):
        return int(e[1] in high)-int(e[0] in high)
    assert sum(c*test(e) for e, c in T.items()) == _tw_mass(R)
    assert sum(c*test(e) for e, c in Z.items()) == 0
    # The transposed input test uses slack on return paths, with reversed residual.
    score = [mass[i]+q*sum(mass[j] for j in row) for i, row in enumerate(out)]
    low = {i for i in range(n) if score[i] < threshold}
    input_T, input_Z = {}, {}
    for i in range(n):
        route = [i]+[n+1+i*(q-1)+k for k in range(q-1)]+[n]
        input_T[n, i] = score[i]
        level = max(threshold, score[i])
        input_Z[n, i] = level
        for e in zip(route, route[1:]):
            input_T[e] = input_Z[e] = level
    assert not _tw_boundary(input_Z)
    discrepancy = {e: input_Z[e]-input_T[e] for e in input_T}
    bound = sum(threshold-score[i] for i in low)
    assert _tw_mass(discrepancy) == bound
    assert -sum(c*(int(v in low)-int(u in low)) for (u, v), c in input_T.items()) == bound
    for U in masks(n):
        D = sum(mass[i]*len(out[i]) for i in U)
        leave = sum(mass[i]*len(out[i]-U) for i in U)
        enter = sum(mass[i]*len(out[i] & U) for i in range(n) if i not in U)
        cost = sum(mass[i] for i in U)+q*(D-leave+enter)-threshold*len(U)
        assert cost == sum(load[i]-threshold for i in U)
        assert cost <= _tw_mass(R)
        if U == high:
            assert cost == _tw_mass(R)


def check_scores():
    cases = strong = priced = 0
    n, pairs = 4, list(combinations(range(4), 2))
    for code, signs in enumerate(product((-1, 0, 1), repeat=len(pairs))):
        out = [set() for _ in range(n)]
        for sign, (i, j) in zip(signs, pairs):
            if sign:
                x, y = (i, j) if sign > 0 else (j, i)
                out[x].add(y)
        rev = transpose(out)
        distances = [bfs(out, i) for i in range(n)]
        girth = min((distances[i][j]+1 for i in range(n) for j in rev[i]
                     if j in distances[i]), default=100)
        if all(len(d) == n for d in distances):
            strong += 1
            C = coarea(out, [3, -1, 3, 5])
            sites = [-3, 1, 2, -1]
            cover = min(sum(abs(sites[i]) for i in U) for U in masks(n) if
                        all(i in U or j in U for i, row in enumerate(out) for j in row
                            if sites[i] < 0 < sites[j]))
            assert flat_lp(out, {(i,): v for i, v in enumerate(sites)}, 0) == sum(map(abs, sites))-cover
            assert C == max(F(n-len(U), n*sum(len(out[i]-U) for i in U))
                            for U in masks(n)[1:-1])
            # Enumerate unit-box flows to calibrate every terminal minimum.
            E = [(i, j) for i in range(n) for j in out[i]]
            flows = Counter()
            for bits in product((0, 1), repeat=len(E)):
                bd = _tw_boundary(dict(zip(E, bits)))
                if len(bd) == 2:
                    s, t = sorted(bd, key=bd.get)
                    flows[s[0], t[0]] = max(flows[s[0], t[0]], bd[t])
            for i in range(n):
                for j in range(n):
                    if i != j:
                        assert flows[i, j] == min(sum(len(out[v]-U) for v in U)
                                                 for U in masks(n) if i in U and j not in U)
        for q in range(2, min(6, girth-1)+1):
            cases += 1
            mass = [1, 4, 2, 3]
            step_excess(out, q, mass)
            score_distance(out, q, mass, sum(mass))
            if code % 19 and girth == 100:
                continue
            priced += 1
            M = [[int(i == j)+q*int(j in row) for j in range(n)]
                 for i, row in enumerate(out)]
            mt = list(map(list, zip(*M)))
            cap, r, w = simplex(mt, [1]*n, [1]*n)
            assert cap >= 1 and sum(r) == sum(w) == cap
            assert max(dot(row, r) for row in mt) == min(dot(row, w) for row in M) == 1
            p = [z/cap for z in r]
            # Closed cochain on the graph with hub. Check all triangle tests.
            cone = out+[set(range(n))]
            weights = p+[F(0)]
            phi = {(i, j): weights[j]-weights[i] for i, row in enumerate(cone) for j in row}
            assert all(-2 <= v <= 1 for v in phi.values())
            assert all(not _tw_pair(phi, _tw_boundary({abc: 1})) for abc in _tw_flags(cone, 3))
            for lam in (F(1), F(1, 2)/cap):
                # Maximize h - lam * sum(z) with h <= M z, 0 <= z <= 1.
                mat = [[-v for v in row]+[1] for row in M]
                mat += [[int(i == j) for j in range(n)]+[0] for i in range(n)]
                val, z, dual = simplex(mat, [0]*n+[1]*n, [-lam]*n+[1])
                law = [v/sum(dual[:n]) for v in dual[:n]]
                assert sum(max(0, dot(row, law)-lam) for row in mt) == val
                assert min(dot(row, z) for row in M)-lam*sum(z[:-1]) == val
                assert (val > 0) == (lam*cap < 1)
    print("Scores:", cases, "free graph/cutoff tests,", priced, "paired LP suites,",
          strong, "strong cut calibrations")


def interval_cut_witness(n, s):
    # The outgoing cut bound s is certified by flows to every target.
    # Here verify by an independent unit residual network on moderate links.
    out = interval(n, s)
    rev = transpose(out)
    for v in range(1, n):
        res = [row.copy() for row in out]
        value = 0
        while True:
            parents = {0: None}
            todo = deque([0])
            while todo and v not in parents:
                u = todo.popleft()
                for w in res[u]:
                    if w not in parents:
                        parents[w] = u
                        todo.append(w)
            if v not in parents:
                break
            w = v
            while w:
                u = parents[w]
                res[u].remove(w)
                res[w].add(u)
                w = u
            value += 1
        assert value == s and sum(len(out[i]-parents.keys()) for i in parents) == value
    assert min(bfs(out, 0)[j]+1 for j in rev[0]) == (n+s-1)//s


def bit_graph(out):
    return [sum(1 << j for j in row) for row in out]


def bit_reach(bits, active):
    result = 0
    while active:
        bit = active & -active
        result |= bits[bit.bit_length()-1]
        active -= bit
    return result


def test_prime(out, cyclic=False):
    # A module containing i,j must contain each vertex distinguishing its members.
    f, r = bit_graph(out), bit_graph(transpose(out))
    n = len(f)
    full = (1 << n)-1
    for i in range(1 if cyclic else n):
        for j in range(i+1, n):
            work = 1 << j
            known = work | (1 << i)
            while work and known != full:
                bit = work & -work
                v = bit.bit_length()-1
                work -= bit
                new = ((f[i] ^ f[v]) | (r[i] ^ r[v])) & ~known
                known |= new
                work |= new
            assert known == full


def direct_separation(q, t, L, mode):
    g, h = q+1, q*t+1
    sizes = [q*(L+i)+1 for i in range(h)]
    base = interval(h, t)
    cells = [interval(n, L+i) for i, n in enumerate(sizes)]
    core, owner, vertices = _tw_join(base, cells)
    test_prime(base, True)
    for cell in cells:
        test_prime(cell, True)
    out = [row.copy() for row in core]
    H = h*lcm(*sizes)
    law = [H//(h*sizes[i]) for i in owner]
    private, signatures, template = [], {}, {}
    for i, n in enumerate(sizes):
        s = n if mode == "A" else g
        template[i] = interval(g*n, s)
        test_prime(template[i], True)
        interval_cut_witness(g*n, s)
        length = min(bfs(template[i], 0)[y]+1 for y in transpose(template[i])[0])
        assert length == (g if mode == "A" else n)
        assert min(map(len, template[i])) == s
        for j, x in enumerate(vertices[i]):
            offset = len(out)
            labels = set(range(offset, offset+g*n))
            out[x].update(labels)
            private.append((x, i, j, offset, labels))
            common = set().union(*(vertices[b] for b in base[i]))
            common |= {vertices[i][(j+k) % n] for k in range(1, L+i+2)}
            for u, row in enumerate(template[i]):
                external = common.copy()
                if u == 0:
                    external.add(vertices[i][(j+L+i+2) % n])
                key = frozenset(external)
                assert signatures.setdefault(key, x) == x
                assert [b for b in range(h) if 0 < len(external.intersection(vertices[b])) < sizes[b]] == [i]
                out.append(external | {offset+v for v in row})
                law.append(0)
            # Minimal positive cycle in each link and its calibrated cone.
            cycle = [offset+k*s for k in range(length)]
            edges = dict.fromkeys(zip(cycle, cycle[1:]+cycle[:1]), 1)
            cone = {(x, u, v): 1 for u, v in edges}
            assert all(v in out[u] and {u, v} <= out[x] for u, v in edges)
            assert _tw_boundary(cone) == edges and _tw_mass(cone) == length
    assert sum(law) == H and lcm(*(F(v, H).denominator for v in law)) == H
    n, core_n = len(out), len(core)
    assert n == sum(a*(1+g*a) for a in sizes)
    # Per-vertex predecessor-list supplies force more than the unique dual allows.
    largest = vertices[-1][0]
    support = set(range(core_n))
    forced = [0]*core_n
    for u, row in enumerate(transpose(out)):
        eligible = row & support
        if len(eligible) == 1:
            forced[next(iter(eligible))] += 1
    assert forced[largest] >= g*sizes[-1] and forced[largest]*H > n*law[largest]
    rev = transpose(out)
    bits = bit_graph(out)
    assert len(bfs(out, 0)) == len(bfs(rev, 0)) == n
    assert len(set(map(len, out))) > 1 and len(set(map(len, rev))) > 1
    assert any(len(row) != len(rev[i]) for i, row in enumerate(out))
    for i in range(n):
        reach = 1 << i
        for _ in range(q):
            reach = bit_reach(bits, reach)
            assert not (reach >> i) & 1
    scores = [law[i]+q*sum(law[j] for j in row) for i, row in enumerate(out)]
    loads = [law[i]+q*sum(law[j] for j in row) for i, row in enumerate(rev)]
    assert set(scores[:core_n]) == set(loads[:core_n]) == {H}
    assert max(loads[core_n:]) < H < min(scores[core_n:])
    assert len(set(law[:core_n])) > 1
    # Uniform on X actually overloads a core column.
    assert max(1+q*len(row) for row in transpose(core)) > core_n
    for x, i, j, z, labels in private:
        assert out[x]-set(range(core_n)) == labels
        assert all(rev[u]-labels == {x} for u in labels)
        assert all(scores[u] == H+law[x]*(q-1+q*(u == z)) and loads[u] == q*law[x]
                   for u in labels)
        y = vertices[i][(j+1) % sizes[i]]
        assert y in out[z] and bfs(out, y)[z] == q+1
        # The mean reverse-distance lower bound on the displayed circuit.
        walk = [z]+[vertices[i][(j+1+k*(L+i)) % sizes[i]] for k in range(q+1)]
        assert len(set(walk)) == q+2 and walk[-1] == x
        assert all(b in out[a] for a, b in zip(walk, walk[1:]+[z]))
    if n <= 500:
        test_prime(out)
    return n, core_n, H


def check_separations():
    orders = []
    for q, t, L in [(2, 1, 2), (2, 2, 2), (3, 1, 2)]:
        order = [direct_separation(q, t, L, mode) for mode in ("A", "B")]
        assert order[0] == order[1]
        orders.append(order[0])
    assert orders == [(486, 21, 945), (1380, 45, 225225), (2342, 46, 29120)]
    parameter_pairs = 0
    for q, t, L in product(range(2, 13), range(1, 5), (2, 7, 31, 125)):
        h, g = q*t+1, q+1
        d = [L+i for i in range(h)]
        sizes = [q*x+1 for x in d]
        grade = h*lcm(*sizes)
        bound = prod(j-i for i, j in combinations(range(h), 2))
        assert all((j-i) % gcd(sizes[i], sizes[j]) == 0 for i, j in combinations(range(h), 2))
        assert grade*bound >= h*prod(sizes) >= h*(q*L+1)**h
        order = sum(a*(1+g*a) for a in sizes)
        assert g*h*sizes[-1]**2 > order
        assert g*sum(sizes[-1]**2-a*a for a in sizes) >= g*sizes[-1]*q*h*(h-1)//2 > sum(sizes)
        assert lcm(*(h*n for n in sizes)) == grade
        for mode in ("A", "B"):
            step = sizes if mode == "A" else [g]*h
            area = [(g*n+s-1)//s for n, s in zip(sizes, step)]
            assert all(2*s < g*n and v*s == g*n for n, s, v in zip(sizes, step, area))
            assert all(d[i]+2 <= 2*d[i] < sizes[i] for i in range(h))
            assert all(1+q*d[i] == sizes[i] for i in range(h))
            for prices, expected in [(step, mode == "A"), (area, mode == "B")]:
                theta = 1/sum(F(n, cost) for n, cost in zip(sizes, prices))
                weights = [theta/p for p in prices]
                totals = [v*n for v, n in zip(weights, sizes)]
                assert sum(totals) == 1
                inside = [totals[i]+q*sum(totals[(i-j) % h] for j in range(1, t+1))
                          for i in range(h)]
                assert (max(inside) <= 1) == expected
                if expected:
                    assert set(inside) == {1}
                    assert all(v == F(1, h*n) for v, n in zip(weights, sizes))
                    assert q*max(weights) < 1
                    for i, v in enumerate(weights):
                        for extra in (0, 1):
                            assert q*(F(t, h)+(d[i]+1+extra)*v) == 1+(q-1+q*extra)*v > 1
            parameter_pairs += 1
        eps = F(1, 16*q)
        x = (1-eps)/2
        assert eps < x and ((q+2)*x*x > 1) == (q > 2)
        # Bare step marks at the endpoints of an arrow with heavy endpoint cells.
        small = interval(h, t)
        if h <= 9 and L == 2:
            mass = [x, x]+[eps/(h-2)]*(h-2)
            assert (0, 1) in step_excess(small, q, mass)
    print("Separations: paired (order, core order, grade)", orders,
          "and", parameter_pairs, "parameter cases OK")


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization to enable the certificate checks")
    # -B is requested for the audited run. The file never writes helper modules.
    sys.dont_write_bytecode = True
    root = Path(__file__).resolve().parent
    assert not list(root.rglob("__pycache__"))
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    assert not any(isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
                   for node in ast.walk(tree))
    check_intervals()
    check_towers()
    check_scores()
    check_separations()
    check_blind()
    assert not list(root.rglob("__pycache__"))
    print("PASS: exact finite identities and certificates, no bytecode cache")


if __name__ == "__main__":
    main()

