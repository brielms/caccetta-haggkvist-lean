#!/usr/bin/env python3
"""Pillar 75. Deterministic integer, prime-field and rational checks only.

Run from the repository root with the project Python, -u -B -W error and
OMP_NUM_THREADS=1. No data files, external dependencies or subprocesses.
The accompanying report proves the all-parameter assertions.
"""

import heapq
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("The verifier requires assertions enabled.")


# Sparse graded reverse lexicographic division over Q or F_p.


def jac_key(m):
    return sum(m), tuple(-t for t in reversed(m))


def jac_divides(a, b):
    return all(i <= j for i, j in zip(a, b))


def jac_leads(generators, p):
    """Buchberger completion. A zero dictionary represents the zero polynomial."""
    def normal(a):
        return a % p if p else Fr(a)

    def subtract(f, g, shift, scale):
        for m, value in g.items():
            key = tuple(i+j for i, j in zip(m, shift))
            v = normal(f.get(key, 0) - value*scale)
            if v:
                f[key] = v
            else:
                f.pop(key, None)

    basis, leading, queue = [], [], []

    def add(f):
        while f:
            m = max(f, key=jac_key)
            i = next((i for i, a in enumerate(leading) if jac_divides(a, m)), None)
            if i is None:
                break
            subtract(f, basis[i], tuple(x-y for x, y in zip(m, leading[i])), f[m])
        if not f:
            return
        inv = pow(f[m], -1, p) if p else Fr(1, f[m])
        g = {b: normal(a*inv) for b, a in f.items()}
        for i, a in enumerate(leading):
            if not any(x*y for x, y in zip(a, m)):
                continue
            lcm = tuple(map(max, zip(a, m)))
            heapq.heappush(queue, (jac_key(lcm), i, len(basis), lcm))
        leading.append(m)
        basis.append(g)

    for f in generators:
        add({m: normal(a) for m, a in f.items() if normal(a)})
    while queue:
        _, i, j, m = heapq.heappop(queue)
        f = {}
        for l, sign in ((i, -1), (j, 1)):
            subtract(f, basis[l], tuple(x-y for x, y in zip(m, leading[l])), sign)
        add(f)
    return [a for a in leading if not any(a != b and jac_divides(b, a) for b in leading)]


def jac_interval(n, d, p):
    # Step-ratio coordinates. The product relation already inverts every y.
    one = (0,)*n
    eq = [{(1,)*n: 1, one: -1}]
    for i in range(1, n):
        f = {}
        for j, sign in ((i, 1), (0, -1)):
            for a in range(d):
                for b in range(d-a):
                    m = tuple(int((h-j+a) % n <= a+b) for h in range(n))
                    f[m] = f.get(m, 0)+sign
        eq.append(f)
    leads = jac_leads(eq, p)
    if one in leads:
        return ()
    seen, stack, grades = {one}, [one], Counter()
    if any(not any(m[i] == sum(m) for m in leads) for i in range(n)):
        return None
    while stack:
        m = stack.pop()
        grades[sum(m)] += 1
        for i in range(n):
            b = m[:i]+(m[i]+1,)+m[i+1:]
            if b not in seen and not any(jac_divides(a, b) for a in leads):
                seen.add(b)
                stack.append(b)
    caps = [min(a[i] for a in leads if a[i] == sum(a)) for i in range(n)]
    length = 0
    for k in range(1+len(leads)):
        for subset in combinations(leads, k):
            length += (-1)**k * prod(max(0, cap - max((a[i] for a in subset), default=0))
                                     for i, cap in enumerate(caps))
    assert length == len(seen)
    return tuple(grades[k] for k in range(1+max(grades)))


# Newton polytopes, Ehrhart and Frobenius (section 3).


def poly_interval(n, d):
    return [(i, (i+j) % n) for i in range(n) for j in range(1, d+1)]


def poly_substitute(outer, blocks):
    starts = [0]
    arcs = []
    for h, edges in blocks:
        arcs.extend((starts[-1]+u, starts[-1]+v) for u, v in edges)
        starts.append(starts[-1]+h)
    for i, j in outer:
        arcs.extend(product(range(starts[i], starts[i+1]), range(starts[j], starts[j+1])))
    return starts[-1], arcs


def poly_trees(n, arcs):
    # Reverse arc order in the rank assignment, with a common dyadic denominator.
    scale = 1 << len(arcs)
    weighted = [(i, j, scale+(1 << a)) for a, (i, j) in enumerate(arcs)]
    for tree in combinations(weighted, n-1):
        adj = [[] for _ in range(n)]
        for i, j, w in tree:
            adj[i].append((j, w))
            adj[j].append((i, -w))
        potential = [None]*n
        potential[0] = 0
        todo, strict = [0], set()
        for u in todo:
            for v, delta in adj[u]:
                if potential[v] is None:
                    potential[v] = potential[u]+delta
                    todo.append(v)
                    if delta < 0:
                        strict.add((v, u))
        if len(todo) == n and all(potential[j]-potential[i] <= w for i, j, w in weighted):
            yield tuple((i, j) for i, j, _ in tree), strict


def poly_h(n, arcs):
    h = [0]*n
    for _, strict in poly_trees(n, arcs):
        h[len(strict)] += 1
    return h


def poly_gap(n, d):
    # Mark a chosen zero, then count ordered compositions of the intervening gaps.
    path = []
    for a in range(n):
        edges = [(i, j) for i in range(a) for j in range(i+1, min(a, i+d)+1)]
        h = poly_h(a+1, edges)
        if d in (1, 2):
            assert h == [comb(a-j, j) if d == 2 or j == 0 else 0 for j in range(a+1)]
        path.append(h)
    ans = [0]*n
    for mask in range(1 << (n-1)):
        stops = [0] + [i for i in range(1, n) if mask >> (i-1) & 1] + [n]
        power = len(stops)-2
        term = [comb(power, j)*(-1)**(power+j) for j in range(power+1)]
        for u, v in zip(stops, stops[1:]):
            h = path[v-u-1]
            tmp = [0]*(len(term)+len(h)-1)
            for i, x in enumerate(term):
                for j, y in enumerate(h):
                    tmp[i+j] += x*y
            term = tmp
        for i, value in enumerate(term):
            ans[i] += Fr(n*value, power+1)
    assert all(c.denominator == 1 for c in ans) and sum(ans) == n*sum(path[-1])
    return list(map(int, ans))


def poly_cyclic_h(sizes):
    result = [0]*sum(sizes)
    for j in product(*(range(h) for h in sizes)):
        coeff = prod(comb(h-1, a)*comb(h-1-a+b, b)
                          for h, a, b in zip(sizes, j, j[1:]+j[:1]))
        for x in range(len(sizes)):
            result[sum(j)+x] += coeff
    return result


def poly_costs(n, arcs, bound):
    zero = (0,)*n
    cost, frontier = {zero: 0}, [zero]
    for k in range(1, bound+1):
        nxt = []
        for y in frontier:
            for i, j in arcs:
                v = list(y)
                v[i] -= 1
                v[j] += 1
                t = tuple(v)
                if t not in cost:
                    cost[t] = k
                    nxt.append(t)
        frontier = nxt
    return cost


def poly_ehrhart(n, arcs, h, bound):
    assert h == h[::-1] and h[1] == len(arcs)-n+1
    counts = Counter(poly_costs(n, arcs, bound).values())
    for k in range(bound+1):
        assert sum(counts[t] for t in range(k+1)) == sum(
            x*comb(k+n-1-j, n-1) for j, x in enumerate(h) if j <= k)


def poly_mixed(n, arcs):
    # Independently lift each actual derivative support, with no common hull.
    lists = []
    for k in range(1, n):
        points = []
        for i, j in arcs:
            if k in (i, j):
                b = tuple(int(v == j)-int(v == i) for v in range(1, n))
                points.append(b)
        lists.append(points)
    ranks = iter(range(sum(map(len, lists))))
    lifted = [[(b, 1024**next(ranks)) for b in row] for row in lists]
    volume = 0
    for selected in product(*(combinations(row, 2) for row in lifted)):
        matrix = [[Fr(x-y) for x, y in zip(a, b)]+[Fr(ha-hb)]
                  for (a, ha), (b, hb) in selected]
        det = Fr(1)
        for c in range(n-1):
            pivot = next((k for k in range(c, n-1) if matrix[k][c]), None)
            if pivot is None:
                break
            matrix[c], matrix[pivot] = matrix[pivot], matrix[c]
            p = matrix[c][c]
            det *= abs(p)
            matrix[c] = [Fr(v, p) for v in matrix[c]]
            for i in range(n-1):
                if i != c and matrix[i][c]:
                    mult = matrix[i][c]
                    matrix[i] = [x-mult*y for x, y in zip(matrix[i], matrix[c])]
        else:
            u = tuple(row[-1] for row in matrix)
            for row, pair in zip(lifted, selected):
                vals = {item: sum(x*y for x, y in zip(item[0], u))-item[1] for item in row}
                assert vals[pair[0]] == vals[pair[1]]
                if max(vals.values()) != vals[pair[0]]:
                    break
                assert sum(x == vals[pair[0]] for x in vals.values()) == 2
            else:
                volume += det
    return volume


def poly_frobenius(n, arcs, prime, bound):
    actual, predicted = Counter(), Counter()
    for y, g in poly_costs(n, arcs, bound).items():
        for k in range(g, bound+1):
            actual[k, tuple(u % prime for u in y)] += 1
    for tree, strict in poly_trees(n, arcs):
        intervals = [range(prime)] + [range(1, prime+1) if e in strict else range(prime)
                                       for e in tree]
        for coeff in product(*intervals):
            y = [0]*n
            for x, (i, j) in zip(coeff[1:], tree):
                y[i] -= x
                y[j] += x
            for q, k in enumerate(range(sum(coeff), bound+1, prime)):
                predicted[k, tuple(u % prime for u in y)] += comb(q+n-1, n-1)
    assert actual == predicted


def poly_block_costs(outer, blocks, bound):
    n, arcs = poly_substitute(outer, blocks)
    direct = poly_costs(n, arcs, bound)
    vertices = list(range(n))
    candidates = set()
    for k in range(bound+1):
        for pos in combinations_with_replacement(vertices, k):
            for neg in combinations_with_replacement(vertices, k):
                candidates.add(tuple(pos.count(u)-neg.count(u) for u in vertices))
    distances = []
    for h, child in blocks:
        costs = poly_costs(h, child, max(h-1, 0))
        distances.append({(i, j): costs.get(tuple(int(v == j)-int(v == i) for v in range(h)),
                                            bound+1)
                          for i in range(h) for j in range(h)})
    by_net = {}
    for k in range(bound+1):
        for chosen in combinations_with_replacement(outer, k):
            out = tuple(sum(a == i for a, _ in chosen) for i in range(len(blocks)))
            net = tuple(sum(b == i for _, b in chosen)-out[i] for i in range(len(blocks)))
            by_net.setdefault(net, []).append((k, out))
    for y in candidates:
        start, net, negs, costs = 0, [], [], []
        for (h, _), dist in zip(blocks, distances):
            v = y[start:start+h]
            start += h
            net.append(sum(v))
            pos = [i for i, a in enumerate(v) for _ in range(a)]
            neg = [i for i, a in enumerate(v) for _ in range(-a)]
            negs.append(len(neg))
            costs.append([min((sum(dist[i, j] for i, j in zip(u, w))
                               for u in combinations(neg, k) for w in permutations(pos, k)),
                              default=bound+1) for k in range(len(neg)+1)])
        best = bound+1
        for k, out in by_net.get(tuple(net), ()):
            best = min(best, k+sum(c[max(0, a-v)] for c, a, v in zip(costs, negs, out)))
        assert best == direct.get(y, bound+1)


def poly_checks():
    for n, d in [(3, 1), (5, 2), (7, 3), (7, 2), (8, 1)]:
        arcs = poly_interval(n, d)
        h = poly_h(n, arcs)
        assert h == poly_gap(n, d)
        poly_ehrhart(n, arcs, h, 3)
        if d == 2:
            a, b = 0, 1
            for _ in range(n):
                a, b = b, a+b
            assert sum(h) == n*a
        if (n, d) == (5, 2):
            assert h == [1, 6, 11, 6, 1] and sum(h) == 25
        if (n, d) == (7, 3):
            assert h == [1, 15, 71, 120, 71, 15, 1] and sum(h) == 294
        if n <= 5:
            assert poly_mixed(n, arcs) == sum(h)
    for sizes in [(2, 2, 1), (2, 1, 2, 1), (3, 1, 1, 1, 1), (2, 2, 2), (2, 3, 1)]:
        outer = poly_interval(len(sizes), 1)
        n, arcs = poly_substitute(outer, [(h, []) for h in sizes])
        h = poly_h(n, arcs)
        assert h == poly_cyclic_h(sizes)
        poly_ehrhart(n, arcs, h, 3)
        if sizes == (2, 2, 1):
            assert h == [1, 4, 5, 4, 1] and sum(h) == poly_mixed(n, arcs) == 15
            for p in (2, 3):
                poly_frobenius(n, arcs, p, 5)
        if sizes.count(1) == len(sizes)-1:
            assert sum(h) == len(sizes)*2**(max(sizes)-1)
    poly_block_costs(poly_interval(3, 1), [(2, [(0, 1)]), (1, []),
                                         (3, poly_interval(3, 1))], 3)
    poly_block_costs(poly_interval(5, 2), [(2, [(0, 1)])]+[(1, [])]*4, 3)
    print("Newton and mixed volumes, interval gaps, cyclic transfer, Frobenius and block costs passed")


# The independent cyclic Jacobian dimension formula (J.1)-(J.4).


def jcy_nonzero(a, p):
    return (a % p if p else a) != 0


def jcy_size(h, p):
    return sum(comb(h-1, i) for i in range(h) if jcy_nonzero(h-2*i, p))


def jcy_words(sizes, p):
    allowed = {1: {(1, 1)}, 2: {(0, 0), (1, 1)}}
    for t in product((0, 1), repeat=len(sizes)):
        if any(x and t[j-1] for j, x in enumerate(t)):
            continue
        for j, h in enumerate(sizes):
            if t[j-1]:
                if jcy_size(h, p) == 1 << (h-1):
                    break
            elif h <= 2 and (t[j], t[j-2]) not in allowed[h]:
                break
        else:
            yield t


def jcy_rank(h, p):
    # Stable image of multiplication by the sum in the normalized sign algebra.
    m = 1 << (h-1)
    rows = []
    for i in range(m):
        u = [int(i == j) for j in range(m)]
        for _ in range(m):
            u = [u[j]+sum(u[j ^ (1 << b)] for b in range(h-1)) for j in range(m)]
            if p:
                u = [x % p for x in u]
        rows.append(u if p else list(map(Fr, u)))
    rank = 0
    for j in range(m):
        pivot = next((i for i in range(rank, m) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        for i in range(rank+1, m):
            if rows[i][j]:
                a, b = rows[rank][j], rows[i][j]
                rows[i] = [a*x-b*y for x, y in zip(rows[i], rows[rank])]
                if p:
                    rows[i] = [x % p for x in rows[i]]
        rank += 1
    return rank


def jcy_checks():
    for p in (0, 2, 3, 5, 7):
        for h in range(1, 6):
            assert jcy_rank(h, p) == jcy_size(h, p)
    seen = 0
    for sizes in ((1, 1, 1), (2, 1, 1), (3, 1, 1), (2, 2, 1), (2, 2, 2),
                  (1, 2, 1, 2), (2, 1, 1, 1, 1)):
        for p in (2, 3, 5, 7):
            words = set(jcy_words(sizes, p))
            actual, zero_words = set(), set()
            for rest in product(range(1, p), repeat=sum(sizes)-1):
                x, k, blocks = (1,)+rest, 0, []
                for h in sizes:
                    blocks.append(x[k:k+h])
                    k += h
                a = [sum(pow(x, -1, p) for x in b) % p for b in blocks]
                b = [sum(v) % p for v in blocks]
                if all((x*x*a[i-1]-b[(i+1) % len(sizes)]) % p == 0
                       for i, block in enumerate(blocks) for x in block):
                    seen += 1
                    flux = a[0]*b[1] % p
                    if not flux:
                        zero_words.add(tuple(int(x != 0) for x in a))
                        assert zero_words <= words
                    else:
                        actual.add((1,)+rest)
            predicted = set()
            signs = [list(product(sorted({1, p-1}), repeat=h-1)) for h in sizes]
            for seq in product(*signs):
                sigma = [(1+sum(u)) % p for u in seq]
                if 0 in sigma:
                    continue
                for flux in range(1, p):
                    r, x = 1, []
                    for i, u in enumerate(seq):
                        x.extend(r*v % p for v in (1,)+u)
                        r = r*flux*pow(sigma[i]*sigma[(i+1) % len(sizes)], -1, p) % p
                    if r == 1:
                        predicted.add(tuple(x))
            assert predicted == actual
            if p == 7:
                assert zero_words == words
    assert seen > 0
    print("Cyclic Jacobian sign algebras and critical torus points passed", seen)


# Section 5. Weighted Fourier coefficients, path conversion, wall and period data.


def per_powers(n, edges, order):
    """All Laurent coefficients of W^k (ordinary powers)."""
    powers = [{(0,) * n: 1}]
    for _ in range(order):
        new = {}
        for key, value in powers[-1].items():
            for i, j, c in edges:
                a = list(key)
                a[i] -= 1
                a[j] += 1
                u = tuple(a)
                new[u] = new.get(u, 0) + c * value
        powers.append(new)
    return powers


def per_walk_conversion(n, edges, order):
    """Tree-weighted flows in (5.3) against ordinary matrix powers."""
    powers = per_powers(n, edges, order)
    walks = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(order + 1):
        recon = [[0] * n for _ in range(n)]
        coeff = {}
        for multi in combinations_with_replacement(range(len(edges)), k):
            deg = [0] * n
            copies = [[] for _ in range(n)]
            support = set()
            weight = Fr(1)
            for idx, (i, j, c) in enumerate(edges):
                r = multi.count(idx)
                if r:
                    support.update((i, j))
                    deg[j] += r
                    deg[i] -= r
                    copies[i].extend([j] * r)
                    weight *= Fr(c ** r, factorial(r))
            a = tuple(deg)
            coeff[a] = coeff.get(a, 0) + weight * factorial(k)
            if not any(deg):
                endpoints = [(i, i) for i in range(n)]
            elif sum(map(abs, deg)) == 2:
                endpoints = [(deg.index(-1), deg.index(1))]
            else:
                endpoints = []
            for i, j in endpoints:
                other = sorted((support | {i}) - {j})
                trees = 0
                for ends in product(*(copies[v] for v in other)):
                    succ = dict(zip(other, ends))
                    for v in other:
                        for _ in other:
                            if v == j:
                                break
                            v = succ[v]
                        if v != j:
                            break
                    else:
                        trees += 1
                if trees:
                    lists = factorial(len(copies[j]))
                    lists *= prod(factorial(len(copies[v]) - 1) for v in other)
                    recon[i][j] += weight * trees * lists
        assert coeff == powers[k]
        assert recon == walks
        next_walks = [[0] * n for _ in range(n)]
        for i, j, c in edges:
            for a in range(n):
                next_walks[a][j] += walks[a][i] * c
        walks = next_walks


def per_winding(q, d, order):
    n = q * d + 1
    edges = [(i, (i + s) % n, 1 + (i + s) % 3)
             for i in range(n) for s in range(1, d + 1)]
    powers = per_powers(n, edges, order)
    long_edges = [(i, s) for i in range(n) for s in range(2, d + 1)]
    summands = [0] * (order + 1)
    for r in range(1 + d * order // n):
        for u in product(range(r + 1), repeat=len(long_edges)):
            h = [0] * n
            for (i, s), count in zip(long_edges, u):
                for b in range(s):
                    h[(i + b) % n] += count
            k = n * r - sum(h) + sum(u)
            if max(h) > r or k > order:
                continue
            val = Fr(1)
            for (i, s), count in zip(long_edges, u):
                val *= Fr((1 + (i + s) % 3) ** count, factorial(count))
            for i, count in enumerate(h):
                val *= Fr((1 + (i + 1) % 3) ** (r - count), factorial(r - count))
            summands[k] += val * factorial(k)
    assert summands == [p.get((0,) * n, 0) for p in powers]
    for p in (2, 3, 5, 7):
        for k, value in enumerate(summands):
            j, b = divmod(k, p)
            assert (value - summands[j] ** p * summands[b]) % p == 0


def per_gluing():
    # Heterogeneous children, including an internal edge. Compare the series
    # using direct powers, convolution of the marks, and the cyclic block sum.
    blocks = [[0, 1], [2], [3, 4]]
    inside = [(0, 1, 2)]
    weights = [2, 1, 3]
    order = 7
    for marked in (True, False):
        cross = [(i, j, weights[b] + int(marked) * (i + j))
                 for b, block in enumerate(blocks) for i in block
                 for j in blocks[(b + 1) % len(blocks)]]
        direct = per_powers(5, inside + cross, order)
        ext = per_powers(5, cross, order)
        child = per_powers(5, inside, order)
        for k in range(order + 1):
            convolution = {}
            for i in range(k + 1):
                for a, x in ext[i].items():
                    for b, y in child[k - i].items():
                        key = tuple(s + t for s, t in zip(a, b))
                        convolution[key] = convolution.get(key, 0) + comb(k, i) * x * y
            assert convolution == direct[k]
            if marked:
                continue
            value = 0
            for r in range(k // 3 + 1):
                t = k - 3 * r
                if t <= r:
                    # [x^0](U V)^r (x_1/x_0)^t = binomial(2r,r-t).
                    value += (Fr(factorial(k), factorial(t) * factorial(r) ** 3)
                              * prod(weights) ** r * 2 ** t
                              * comb(2 * r, r - t) * comb(2 * r, r))
            assert value == direct[k].get((0,) * 5, 0)


def per_det(rows):
    mat = [[Fr(x) for x in row] for row in rows]
    value = Fr(1)
    for i in range(len(mat)):
        pivot = next((j for j in range(i, len(mat)) if mat[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            mat[i], mat[pivot] = mat[pivot], mat[i]
            value = -value
        value *= mat[i][i]
        for j in range(i + 1, len(mat)):
            if mat[j][i]:
                r = Fr(mat[j][i], mat[i][i])
                for k in range(i + 1, len(mat)):
                    mat[j][k] -= r * mat[i][k]
    return value


def per_laplacian(n, edges):
    rows = [[0] * n for _ in range(n)]
    for i, j, c in edges:
        rows[i][i] += c
        rows[j][j] += c
        rows[i][j] -= c
        rows[j][i] -= c
    return rows


def per_hessians(L):
    # (5.17) without cosines. Multiply by the Laurent eigenvalue
    # polynomial modulo 1+X+...+X^(n-1) and take the determinant.
    for d in (1, 2):
        n = (L - 1) * d + 1
        edges = [(i, (i + s) % n, 1) for i in range(n) for s in range(1, d + 1)]
        lap = per_laplacian(n, edges)
        mul = []
        for i in range(n - 1):
            v = [0] * n
            v[i] = 2 * d
            for s in range(1, d + 1):
                v[(i + s) % n] -= 1
                v[(i - s) % n] -= 1
            mul.append([x - v[-1] for x in v[:-1]])
        assert per_det(mul) == n * per_det([row[:-1] for row in lap[:-1]])
    # (5.18) heterogeneous sizes, and an Eulerian but nontrivial child.
    examples = [([1, 4] + [2] * (L - 2), 4, False)]
    if L <= 6:
        examples.append(([L] * L, L * L, True))
    for sizes, kappa, internal in examples:
        assert kappa ** L == prod(sizes) ** 2
        n = sum(sizes)
        offsets = [sum(sizes[:i]) for i in range(L)]
        edges = []
        value = Fr(L * kappa ** (L - 1), prod(sizes))
        for i, size in enumerate(sizes):
            j = (i + 1) % L
            c = Fr(kappa, size * sizes[j])
            edges.extend((offsets[i] + a, offsets[j] + b, c)
                         for a in range(size) for b in range(sizes[j]))
            inside = [(a, (a + 1) % size, 1) for a in range(size)] if internal and i == 0 else []
            edges.extend((offsets[i] + a, offsets[i] + b, w) for a, b, w in inside)
            shift = Fr(2 * kappa, size)
            block = per_laplacian(size, inside)
            for a in range(size):
                block[a][a] += shift
            value *= Fr(per_det(block), shift)
        lap = per_laplacian(n, edges)
        assert value == per_det([row[:-1] for row in lap[:-1]])
        balance = [0] * n
        for i, j, c in edges:
            balance[i] -= c
            balance[j] += c
        assert not any(balance)


def per_series_mul(a, b, k):
    out = [0] * (k + 1)
    for j, v in enumerate(a[:k + 1]):
        for i, u in enumerate(b[:k + 1 - j]):
            out[i + j] += v * u
    return out


def per_series_power(a, j, k):
    val = [1]
    for _ in range(j):
        val = per_series_mul(val, a, k)
    return val


def per_radial():
    # Asymmetric normalized slice F=(exp(-r)-1)/3+(exp(2r)-1)/6.
    # Invert 2F(r)=s^2 recursively without using the density formula.
    order = 7
    coeff = [Fr(2 * (-1) ** j + 2 ** j, 3 * factorial(j))
             for j in range(2, order + 3)]
    inv = [0, 1]
    assert coeff[0] == 1
    for k in range(1, order + 1):
        residual = sum(c * per_series_power(inv, j, k + 2)[k + 2]
                       for j, c in enumerate(coeff[:k + 1], 2))
        inv.append(Fr(-residual, 2))
    for m in range(2, 10):
        lhs = per_series_power(inv, m, m + order)
        for k in range(order + 1):
            p = -Fr(m + k, 2)
            choose = Fr(1)
            rhs = int(k == 0)
            for j in range(1, k + 1):
                choose *= Fr(p - j + 1, j)
                rhs += choose * per_series_power([0] + coeff[1:], j, k)[k]
            assert Fr(m + k, m) * lhs[m + k] == rhs
        # Cycle Gram matrix equals I-J/L. Check the first averaged coefficient.
        L = m + 1
        gram = [[int(i == j) - Fr(1, L) for i in range(L)] for j in range(L)]
        e4 = Fr(sum(3 * gram[i][i] ** 2 for i in range(L)), m * (m + 2))
        e6 = Fr(sum(9 * gram[i][i] * gram[j][j] * gram[i][j] + 6 * gram[i][j] ** 3
                 for i in range(L) for j in range(L)), m * (m + 2) * (m + 4))
        alpha = Fr(m, 2) + 1
        B1 = Fr(-alpha * e4, 12) + Fr(alpha * (alpha + 1) * e6, 18)
        assert B1 == -Fr(L + 1, 24 * L)


def per_companion(poly, v, inverse):
    # Columns are the shifts modulo the monic input polynomial.
    assert poly[-1] == 1 and abs(poly[0]) == 1
    if inverse:
        t = -v[0] * poly[0]
        return [v[i] + t * poly[i] for i in range(1, len(v))] + [t]
    return [x - v[-1] * p for x, p in zip([0] + v[:-1], poly)]


def per_stokes(L, b):
    n = L + b
    m = n - 1
    a = [Fr(j, L) for j in range(1, L)] + [Fr(1, 2)] * b
    digit = [0] * (10 * L + 1)
    for r in range(11):
        k = L * r
        digit[k] = factorial(k) // (factorial(r) ** L) * comb(2 * r, r) ** b
        if r:
            assert (digit[k] * r ** m ==
                    digit[k - L] * L ** L * 4 ** b * prod(r - 1 + t for t in a))
    for p in (2, 3, 5, 7, 11, 13):
        for k, x in enumerate(digit):
            j, t = divmod(k, p)
            assert (x - digit[j] * digit[t]) % p == 0
            if 0 < k and p <= L:
                assert x % p == 0
    # Two companion operators P,Q for the characteristic polynomials in
    # (5.24). T=Q^{-1}P differs from I in its last column only.
    plus = [comb(b, j) for j in range(b + 1)]
    poly = per_series_mul([1] * L, plus, m)
    uni = [(-1) ** (m - j) * comb(m, j) for j in range(m + 1)]
    v = per_companion(uni, [x - y for x, y in zip(uni[:-1], poly[:-1])], True)
    assert 1 + v[-1] == (-1) ** m
    den = per_series_mul([1] + [0] * (L - 1) + [-1], plus, n)
    coeff = [1]
    fwd = rev = v
    for k in range(1, 2 * L + 1):
        fwd = per_companion(poly, fwd, False)
        rev = per_companion(poly, rev, True)
        coeff.append((-1) ** k * comb(n, k)
                     - sum(den[j] * coeff[k - j] for j in range(1, min(k, n) + 1)))
        assert fwd[-1] == (-1) ** m * coeff[k]
        assert rev[-1] == -coeff[k]
        if not b and k < L:
            assert fwd[-1] == (-1) ** (L - 1 + k) * comb(L, k)
        if not b and k == L:
            assert fwd == rev == v


def per_checks():
    per_walk_conversion(5, [(i, (i + s) % 5, i + s)
                            for i in range(5) for s in (1, 2)], 5)
    per_walk_conversion(4, [(0, 1, 1), (0, 2, 3), (1, 3, 4), (2, 3, 2)], 5)
    per_winding(2, 2, 6)
    per_winding(5, 1, 7)
    per_gluing()
    per_radial()
    for L in range(3, 12):
        per_hessians(L)
        for d in range(1, 7):
            n = (L - 1) * d + 1
            if d >= 2:
                # Symmetry, half-plane range, and Dirichlet kernel identity
                # in Z[T,T^{-1}] with T = exp(pi i/n), no numerical phases.
                angles = [2 * j - d - 1 for j in range(1, d + 1)]
                assert angles == [-x for x in reversed(angles)]
                assert 2 * max(angles) < n and max(angles) < d + 1 < n
                for a in range(1, n):
                    terms = {}
                    for x in angles:
                        for sign in (-1, 1):
                            e = a * (x + sign)
                            terms[e] = terms.get(e, 0) + sign
                    assert {e: t for e, t in terms.items() if t} == {-a*d: -1, a*d: 1}
            walks = [1] + [0] * (n - 1)
            for k in range(1, L + 1):
                walks = [sum(walks[(i - s) % n] for s in range(1, d + 1))
                         for i in range(n)]
                expect = comb(L + d - 2, d - 1) if k == L else 0
                assert walks[0] == expect
                assert n * walks[0] % L == 0
        for b in range(L + 1):
            per_stokes(L, b)
    print("Periods: flows, paths, gluing, Frobenius, Hessians, radial inversion,"
          " hypergeometric recurrences and Stokes coefficients passed.")


# Section 6. The two-polynomial identities are checked on full interpolation grids.
def mf_compose2(x, y):
    return tuple(tuple(sum(x[i][k] * y[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def mf_exterior_op(rank, row, sign):
    """Columns of 2 iota_row + sign * sum_j (I + J)[row,j] epsilon_j."""
    columns = []
    for mask in range(1 << rank):
        entries = []
        for j in range(rank):
            bit = 1 << j
            orientation = (-1) ** ((mask & (bit - 1)).bit_count())
            if mask & bit:
                if j == row:
                    entries.append((mask ^ bit, 2 * orientation))
            else:
                entries.append((mask | bit, sign * (1 + (row == j)) * orientation))
        columns.append(entries)
    return columns


def mf_apply(op, x):
    y = {}
    for mask, value in x.items():
        for dest, coeff in op[mask]:
            y[dest] = y.get(dest, 0) + coeff * value
    return {k: v for k, v in y.items() if v}


def mf_trace_cycle(rank):
    # Check (6.12) on the actual exterior matrices. All operators are doubled.
    plus = [mf_exterior_op(rank, i, 1) for i in range(rank)]
    minus = [mf_exterior_op(rank, i, -1) for i in range(rank)]
    answer = 0
    for mask in range(1 << rank):
        x = {mask: 1}
        for op in reversed(minus + plus):
            x = mf_apply(op, x)
        answer += (-1) ** mask.bit_count() * x.get(mask, 0)
    assert answer == (-1) ** (rank * (rank - 1) // 2) * (rank + 1) * 4 ** rank
    # Polarized square identities for each matrix entry on the smaller ranks.
    if rank <= 5:
        for i, a in enumerate(plus):
            for j, b in enumerate(plus):
                for c, factor in ((b, 4 * (1 + (i == j))), (minus[j], 0)):
                    for mask in range(1 << rank):
                        x = mf_apply(a, mf_apply(c, {mask: 1}))
                        y = mf_apply(c, mf_apply(a, {mask: 1}))
                        for key in x.keys() | y.keys() | {mask}:
                            assert x.get(key, 0) + y.get(key, 0) == factor * (key == mask)


def mf_checks():

    grid = (-1, 0, 1)
    for p, t, u, v, a, b in product(grid, repeat=6):
        y, z = p - a, t - b
        assert p*t + u*y + v*z == a*b + y*(u + b + z) + z*(v + a)
    for a, b, u, v in product(grid, repeat=4):
        x = ((a, u), (-v, b))
        y = ((b, -u), (v, a))
        f = a*b + u*v
        assert mf_compose2(x, y) == mf_compose2(y, x) == ((f, 0), (0, f))
    for b, c, d in product(map(Fr, (-2, -1, 1, 2)), repeat=3):
        u, v = 1 + Fr(1, b), c + d
        assert u*v == c + d + Fr(c, b) + Fr(d, b)
        assert Fr(1, u - 1) == b and v - c == d
        assert (Fr(-(c+d), b) == 0 and c*u == d*u == 0) == (b == -1 and d == -c)
    for q in range(2, 9):
        length = q + 1
        # In C[z]/(z^L-1) the derivative L z^(L-1) has inverse z/L.
        derivative = [0] * (length - 1) + [length]
        inverse = [0, Fr(1, length)] + [0] * (length - 2)
        unit = [sum(derivative[i] * inverse[(j-i) % length]
                    for i in range(length)) for j in range(length)]
        assert unit == [1] + [0] * (length - 1)
        # Evaluate the geometric Bezout identity modulo z^L-1 at off-fiber lambda.
        lam = length + 1
        co = [length**j * lam**(length - j - 1) for j in range(length)]
        diff = [lam*co[j] - length*co[j-1] for j in range(length)]
        assert diff == [lam**length - length**length] + [0] * (length - 1)
        mf_trace_cycle(q)
        mf_cyclic_profiles(length)
    print("MF gluing, acyclic critical curve, cycle Clifford traces through rank 8, signed cyclic Hessians: PASS")


def mf_determinant(rows):
    """Bareiss elimination on an integer minor with exact pivot checks."""
    a = [list(row) for row in rows]
    n, sign, last = len(a), 1, 1
    for k in range(n - 1):
        r = next(i for i in range(k, n) if a[i][k])
        if r != k:
            a[k], a[r] = a[r], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                value = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(value, last)
                assert rem == 0
        last = pivot
    return sign * a[-1][-1]


def mf_cyclic_profiles(length):
    """Build the signed critical Laplacian edge by edge, without (6.14)."""

    for pattern in ((3, 2), (3, 3), (4,), (2, 2), (5, 1, 2)):
        sizes = pattern + (1,) * (length - len(pattern))
        n = sum(sizes)
        offsets = [sum(sizes[:i]) for i in range(length)]
        expected, actual = Counter(), Counter()
        for a in product(*(range(h) for h in sizes)):
            key = prod((h - 2*i)**2 for h, i in zip(sizes, a))
            if key:
                expected[key] += prod(comb(h-1, i) for h, i in zip(sizes, a))
        choices = [[(1,) + s for s in product((-1, 1), repeat=h-1)] for h in sizes]
        for signs in product(*choices):
            sigma = list(map(sum, signs))
            scale = prod(sigma)**2
            if not scale:
                continue
            actual[scale] += 1
            mat = [[0]*n for _ in range(n)]
            for i in range(length):
                j = (i+1) % length
                factor, rem = divmod(scale, sigma[i]*sigma[j])
                assert rem == 0
                for v, sv in enumerate(signs[i], offsets[i]):
                    for w, sw in enumerate(signs[j], offsets[j]):
                        weight = factor * sv * sw
                        mat[v][v] += weight
                        mat[w][w] += weight
                        mat[v][w] -= weight
                        mat[w][v] -= weight
            assert all(sum(row) == 0 for row in mat)
            det = mf_determinant([row[1:] for row in mat[1:]])
            lhs = det * prod(s**h for s, h in zip(sigma, sizes))
            rhs = length * scale**(n-1) * 2**(n-length) * prod(map(prod, signs))
            assert lhs == rhs
        assert actual == expected


# Directed graph operations. Integer bitsets keep the large prime checks small.
def vertices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


def mask(it):
    bits = 0
    for i in it:
        bits |= 1 << i
    return bits


def transpose(rows):
    result = [0]*len(rows)
    for i, row in enumerate(rows):
        for j in vertices(row):
            result[j] |= 1 << i
    return result


def interval(q, d):
    n = q*d+1
    return [mask((i+j) % n for j in range(1, d+1)) for i in range(n)]


def substitute(base, children):
    blocks = []
    rows = []
    for child in children:
        a = len(rows)
        blocks.append(((1 << len(child))-1) << a)
        rows.extend(row << a for row in child)
    for i, block in enumerate(blocks):
        ext = sum(blocks[j] for j in vertices(base[i]))
        for j in vertices(block):
            rows[j] |= ext
    return rows, blocks


def graph_check(rows, q, prime=False):
    n = len(rows)
    whole = (1 << n)-1
    reach = rows[:]
    for i, row in enumerate(rows):
        assert row & ~whole == 0 and not row >> i & 1
    # Reachability by positive paths up to q.
    for _ in range(q-1):
        nxt = []
        for i, row in enumerate(rows):
            t = row
            for j in vertices(row):
                t |= reach[j]
            assert not t >> i & 1
            nxt.append(t)
        reach = nxt
    cols = transpose(rows)
    for adj in (rows, cols):
        visited = todo = 1
        while todo:
            b = todo & -todo
            todo ^= b
            new = adj[b.bit_length()-1] & ~visited
            visited |= new
            todo |= new
        assert visited == whole
    if prime:
        assert len({r.bit_count() for r in rows}) > 1
        assert len({r.bit_count() for r in cols}) > 1
        assert any(a.bit_count() != b.bit_count() for a, b in zip(rows, cols))
        # Given a pair, add all outside distinguishers. Once a pair with
        # full closure occurs, its supersets must also close to the graph.
        full = [0]*n
        for i in range(n):
            for j in range(i+1, n):
                known = (1 << i) | (1 << j)
                todo = 1 << j
                while todo and known != whole:
                    v = todo & -todo
                    todo ^= v
                    b = v.bit_length()-1
                    if full[b] & known:
                        known = whole
                        break
                    add = ((rows[i] ^ rows[b]) | (cols[i] ^ cols[b])) & ~known
                    known |= add
                    todo |= add
                assert known == whole, (i, j, tuple(vertices(known)))
                full[i] |= 1 << j
                full[j] |= 1 << i
    return cols


def score(rows, q, w):
    return [w[i] + q*sum(w[j] for j in vertices(row)) for i, row in enumerate(rows)]


def make_family(q, d, kind):
    s, h = q*d+1, 2*q+1
    if kind == 'H':
        rows = interval(q, d)
        weights = [1]*s
        inc = [mask(i % s for i in range(a-d+2, a+1)) for a in (0, 1)] + [4]
        out = [mask(i % s for i in range(a+1, a+d+2)) for a in range(3)]
    else:
        rows, blocks = substitute(interval(q, 2), [interval(q, d)]+[[0]]*(h-1))
        weights = [1]*s+[s]*(h-1)
        inc = [(blocks[0] ^ (1 << a)) | blocks[1] for a in (0, 1)] + [4]
        out = [sum(blocks[2:5])]*2 + [sum(blocks[1:4])]
    for pre, post in zip(inc, out):
        for i in vertices(pre):
            rows[i] |= 1 << len(rows)
        rows.append(post)
    return rows, weights+[0]*3


def cycle_stat(q, d, marks):
    # Dynamic programming over step deficits counts every starting point.
    # Marks are rational multipliers at the tail.
    L, n = q+1, q*d+1
    assert len(marks) == n
    total = 0
    for start in range(n):
        values = [1]+[0]*(d-1)
        for step in range(L):
            run = 0
            nxt = []
            for deficit, v in enumerate(values):
                run += v*marks[(start+step*d-deficit) % n]
                nxt.append(run)
            values = nxt
        total += values[-1]
    return Fr(total, n*comb(L+d-2, d-1))


def separation_checks():
    pairs = 0
    for q in range(2, 41):
        L, h = q+1, 2*q+1
        for d in (16*L, 19*L):
            s = q*d+1
            assert s > 6*L*L and s % L == 1 and h*s % L == L-1
            assert Fr(L*(d-1), s) == 1+Fr(1, q)-Fr(L*L, q*s)
            assert (2*Fr(L*(d-1), s))**q > 2**L
            assert Fr(4*L, h)**q < 2**L
            assert Fr(q*(d-1), s) >= Fr(3, 4)
            assert Fr(q*(2*s-1), h*s) >= Fr(3, 4)
            assert Fr(q+1, s) < Fr(1, 16)
            for kind in ('H', 'P'):
                budget = s if kind == 'H' else h*s
                high, low = (q*(d-1), q) if kind == 'H' else (q*(2*s-1), q)
                for m in (1, 2, 11):
                    a, b = (Fr(1+m*u, 1+m*budget) for u in (high, low))
                    assert a*a*b < (Fr(2*a+b-1, 2))**2
                if q > 6 or d != 16*L:
                    continue
                rows, u = make_family(q, d, kind)
                n = len(rows)
                full_prime = q in (2, 5)
                cols = graph_check(rows, q, prime=full_prime)
                if full_prime:
                    pairs += comb(n, 2)
                assert sum(u) == budget and u[0] == 1 and n % budget
                assert score(rows, q, u)[:-3] == [budget]*(n-3)
                assert score(cols, q, u)[:-3] == [budget]*(n-3)
                assert score(cols, q, u)[-3:] == [high, high, low]
                assert min(score(rows, q, u)[-3:]) > budget
                assert max(score(cols, q, [1]*n)) > n
                if kind == 'H':
                    # Unnormalized Hessian at the unit saddle.
                    core = (1 << s)-1
                    total = d*s
                    for j, pre in enumerate(cols):
                        cutset = pre & core
                        cut_out = sum((rows[v] & core & ~cutset).bit_count()
                                      for v in vertices(cutset))
                        count = cutset.bit_count()
                        assert cut_out + comb(count, 2) == d*count
                        bound = (d if j < s else 0) + q*(cut_out+comb(count, 2))
                        assert bound == total if j < s else bound < total
                    marks = [1+int(i < d-1) for i in range(s)]
                    assert cycle_stat(q, d, marks)**q > 2**L
                    marks[d-1] = 2
                    assert cycle_stat(q, d, marks) == Fr(2*d*L, s)
                else:
                    assert n < budget
                    assert (cols[s] & ((1 << s)-1)).bit_count() == s
                    assert (rows[s] & ((1 << (n-3))-1)).bit_count() == 2
                    for a, b in [(Fr(s-1, s), 1), (Fr(1, s), 0), (1, 1)]:
                        obs = cycle_stat(q, 2, [1+a, 1+b] + [1]*(h-2))
                        assert obs**q < 2**L
                        if a == b == 1:
                            assert obs == Fr(4*L, h)
    print("Hessian and period separations, exact saddles and exclusions passed.",
          pairs, "unordered pair closures checked.")


def star(k, outward):
    return [((1 << (k+1))-2) if outward else 0] + [0 if outward else 1]*k


def outer_law(a, q, sign):
    L = len(a)
    b = [-Fr(x, q) for x in a]
    return [Fr(sum(prod(b[(i-sign*j) % L] for j in range(1, t+1))
                for t in range(L)), q*(1-prod(b))) for i in range(L)]


def blindness_checks():
    count = 0
    for q in range(2, 9):
        L = q+1
        for k in (2, 4):
            for flag in range(1 << (L-1)):
                switched = [(flag >> i) & 1 for i in range(L)]
                children = [star(k, f) for f in switched]
                rows, blocks = substitute(interval(q, 1), children)
                cols = graph_check(rows, q)
                assert sum(row.bit_count() == 2*k+1 for row in rows) == sum(switched)
                n = len(rows)
                a = [Fr(1, k) if f else Fr(1) for f in switched]
                x, y = [outer_law(a, q, sign) for sign in (1, -1)]
                assert sum(x) == sum(y) and min(x+y) > 0
                for i in range(L):
                    assert a[i]*x[i]+q*x[(i+1) % L] == a[i]*y[i]+q*y[i-1] == 1
                val = Fr(1, sum(x))
                assert val == Fr(L, L+(1-Fr(1, k))*sum(u*f for u, f in zip(x, switched)))
                assert (val == 1) == (flag == 0)
                laws = [[v*w for v, f in zip(law, switched)
                         for w in ([0]+[Fr(1, k)]*k if f else [1]+[0]*k)]
                        for law in (x, y)]
                assert min(score(rows, q, laws[0])) == 1
                assert max(score(cols, q, laws[1])) == 1
                # Degree-one endpoint bits and bidegree-(1,1) scalar decoding.
                mark = sum(1 << (n*i+j) for i, row in enumerate(rows) for j in vertices(row))
                assert [(mark >> (i*n)) & ((1 << n)-1) for i in range(n)] == rows
                assert [rows[i*(k+1)] >> (i*(k+1)+1) & 1 for i in range(L)] == switched
                count += 1
    # Direct child moments for the entire range of terms entering a
    # prescribed truncation of (5.6). Compare both orientations before gluing.
    for k in (2, 3, 4):
        for r in range(5):
            for j in range(6):
                def child_term(outward):
                    result = 0
                    for a in product(range(r+1), repeat=k):
                        if sum(a) > r:
                            continue
                        for b in product(range(j+1), repeat=k):
                            if sum(b) != j:
                                continue
                            c = tuple(u + (v if outward else -v) for u, v in zip(a, b))
                            if min(c) < 0 or sum(c) > r:
                                continue
                            denom = prod(factorial(v) for v in (*a, *b, *c,
                                          r-sum(a), r-sum(c)))
                            result += factorial(r)**2*factorial(j)//denom
                    return result
                assert child_term(True) == child_term(False)
        point = [Fr(i*i+1, i+1) for i in range(1, k+2)]
        def flip(x):
            return [Fr(sum(x), t*sum(Fr(1, u) for u in x)) for t in x]
        new = flip(point)
        assert flip(new) == point and sum(new) == sum(point)
        assert sum(Fr(1, u) for u in point) == sum(Fr(1, u) for u in new)
        assert sum(Fr(point[i], point[0]) for i in range(1, k+1)) == sum(
            Fr(new[0], new[i]) for i in range(1, k+1))
        for y in product(range(-2, 3), repeat=k+1):
            image = tuple(max(y)+min(y)-a for a in y)
            assert (min(image), max(image)) == (min(y), max(y))
            assert all(image[0]-image[i] == y[i]-y[0] for i in range(1, k+1))
    # Direct full moments by splitting W^j into two halves, retaining endpoint
    # insertions on the other two blocks. No weight permutation is used.
    known = None
    for f in (0, 1):
        rows, _ = substitute(interval(2, 1), [star(2, f), star(2, 0), star(2, 0)])
        arcs = [(i, j, 1) for i, row in enumerate(rows) for j in vertices(row)]
        powers = per_powers(9, arcs, 3)
        obs = []
        for j in range(7):
            left, right = powers[j//2], powers[j-j//2]
            for a, b in ((0, 0), (3, 4), (7, 5)):
                obs.append(sum(v*right.get(tuple(int(i == b)-int(i == a)-u
                                                   for i, u in enumerate(key)), 0)
                               for key, v in left.items()))
        if known is not None:
            assert known == obs
        known = obs
    print("Blindness and recovery passed on", count, "fully expanded switched graphs.")


def algebra_checks():
    # Staircases, cycle nilpotents, and the width-two critical curve.
    for n in range(3, 11):
        for p in (0, 2, 3, 5, 7):
            assert jac_interval(n, 1, p) == (1,)*n
            if p:
                # Frobenius on k[t]/(t^n-1). Verify every basis product.
                for i, j in product(range(n), repeat=2):
                    assert p*((i+j) % n) % n == ((p*i) % n+(p*j) % n) % n
                m, a = n, 1
                while m % p == 0:
                    m //= p
                    a *= p
                assert len({a*i % n for i in range(n)}) == m
                assert all(comb(a, t) % p == 0 for t in range(1, a))
    for p in (0, 2, 5):
        assert jac_interval(5, 2, p) is None
    # Clearing the common denominator U-1 in (4.5) gives polynomial
    # identities of degree <= 10 in each variable. This full grid suffices.
    for a, b in product(range(1, 12), repeat=2):
        u = (a+1)*(b+1)
        v = u-1
        y = (a*v, b*v, -b*(a+1), -u*v, -a*(b+1))
        assert prod(y) == -(a*b*u)**2*v**3
        for i in range(5):
            assert y[i]*(v+y[i-1]+y[(i+1) % 5]) == a*b*u*v
    # Evaluate both curves on actual prime-field tori.
    for p in (5, 13, 17):
        solutions = 0
        for a, b in product(range(1, p), repeat=2):
            u = (a+1)*(b+1)
            if u % p in (0, 1):
                continue
            inv = pow(u-1, -1, p)
            t = a*b*u*inv % p
            if (t*t+1) % p:
                continue
            y = (a, b, -b*(a+1)*inv, -u, -a*(b+1)*inv)
            assert prod(y) % p == 1
            assert all(z*(1+y[i-1]+y[(i+1) % 5]) % p == t for i, z in enumerate(y))
            solutions += 1
        if p >= 13:
            assert solutions
    for q in range(5, 26, 4):
        for d in range(3, 12, 4):
            n = q*d+1
            assert n % 4 == 0
            x = [1, -1, 7, -7]*(n//4)
            for i in range(n):
                assert sum(Fr(x[(i+j) % n], x[i]) for j in range(1, d+1)) == -1
                assert sum(Fr(x[i], x[i-j]) for j in range(1, d+1)) == -1
    # Arbitrary weighted interval. The local current differences recover
    # the vertex derivatives, and the recurrence propagates a variable window.
    for q in range(2, 10):
        for d in range(1, 7):
            n = q*d+1
            x = [Fr(1+i*i, 2+i) for i in range(n)]
            y = [Fr(x[(i+1) % n], x[i]) for i in range(n)]
            c = {(i, j): 1+(5*i+3*j) % 11 for i in range(n) for j in range(1, d+1)}
            div = [0]*n
            for (i, j), w in c.items():
                v = (i+j) % n
                z = Fr(w*x[v], x[i])
                div[i] -= z
                div[v] += z
            currents = [sum(c[(i-a) % n, a+b+1]*prod(y[(i+l) % n]
                             for l in range(-a, b+1))
                            for a in range(d) for b in range(d-a)) for i in range(n)]
            assert [currents[i-1]-currents[i] for i in range(n)] == div
            if d >= 2:
                win = {i: y[i] for i in range(1-d, d-1)}
                for i in range(n):
                    rest = sum(c[(i-a) % n, a+b+1]*prod(win[i+l] for l in range(-a, b+1))
                               for a in range(d) for b in range(d-a) if b < d-1)
                    z = Fr(currents[i]-rest, c[i, d]*prod(win[i+j] for j in range(d-1)))
                    win[i+d-1] = z
                    assert z == y[(i+d-1) % n]
    print("Interval Jacobian staircases, critical curves, Frobenius and recurrence passed.")


def tropical_checks():
    # Two L-cycles meeting at one vertex. Their two heights give a
    # nontrivial threshold contraction, with a freely chosen potential.
    for q in range(2, 7):
        L, n = q+1, 2*q+1
        cycles = [[0]+list(range(1, L)), [0]+list(range(L, n))]
        u = [(i*i+3*i) % 7 for i in range(n)]
        x = [Fr(i+2, i+1) for i in range(n)]
        flows, heights, cost = {}, {}, {}
        for r, word in enumerate(cycles):
            for i, j in zip(word, word[1:]+word[:1]):
                heights[i, j] = 5-3*r+u[i]-u[j]
                cost[i, j] = Fr((r+1)*x[i], x[j])
                flows[i, j] = Fr(cost[i, j]*x[j], x[i])
        assert [sum(heights[i, j] for i, j in zip(w, w[1:]+w[:1]))
                for w in cycles] == [5*L, 2*L]
        p = [sum(f for (i, j), f in flows.items() if i == v) for v in range(n)]
        assert p == [sum(f for (i, j), f in flows.items() if j == v) for v in range(n)]
        assert sum(p) == 3*L
        for cut in range(1, 2**n-1):
            incoming, outgoing = [], []
            for (i, j), a in heights.items():
                s, t = (cut >> i) & 1, (cut >> j) & 1
                if s != t:
                    (outgoing if s else incoming).append((a+u[j]-u[i], flows[i, j]))
            assert max(t for t, f in incoming) == max(t for t, f in outgoing)
            assert sum(f for t, f in incoming) == sum(f for t, f in outgoing)
            # In fact the two formal Laurent series coincide coefficientwise.
            assert sorted(incoming) == sorted(outgoing)
            heads = {j for i, j in heights if cut >> i & 1}
            assert sum(p[i]-Fr(sum(1 for a, b in flows if a == i), 2)
                       for i in vertices(cut)) <= sum(
                       p[j]-Fr(sum(1 for a, b in flows if b == j), 2) for j in heads)
    # Compare heterogeneous gluing, tropical support, divergences,
    # and the q-step regularization against explicit weighted path expansion.
    for q in range(2, 9):
        rows, blocks = substitute(interval(q, 1), [[2, 0], [2, 0, 0]]+[[0]]*(q-1))
        graph_check(rows, q)
        n = len(rows)
        block = {i: a for a, cell in enumerate(blocks) for i in vertices(cell)}
        roots = [next(vertices(cell)) for cell in blocks]
        x = [Fr(i*i+1, i+1) for i in range(n)]
        y = [Fr(x[i], x[roots[block[i]]]) for i in range(n)]
        u = [(i*i+5) % 11 for i in range(n)]
        w = [u[i]-u[roots[block[i]]] for i in range(n)]
        c = {(i, j): 1+(i+2*j) % 5 for i, row in enumerate(rows) for j in vertices(row)}
        terms, maxima = {}, {}
        for (i, j), coeff in c.items():
            r = (block[i], block[j])
            terms[r] = terms.get(r, 0)+Fr(coeff*y[j], y[i])
            maxima[r] = max(maxima.get(r, -100), coeff+w[j]-w[i])
        assert sum(Fr(coeff*x[j], x[i]) for (i, j), coeff in c.items()) == sum(
            Fr(value*x[roots[b]], x[roots[a]]) for (a, b), value in terms.items())
        assert max(v+u[j]-u[i] for (i, j), v in c.items()) == max(
            v+u[roots[b]]-u[roots[a]] for (a, b), v in maxima.items())
        table = {(i, i): 1 for i in range(n)}
        start_marks = [Fr(i+1, n*(n+1)//2) for i in range(n)]
        assert [start_marks[j]+q*sum(start_marks[i] for i in range(n) if (i, j) in c)
                for j in range(n)] == score(transpose(rows), q, start_marks)
        for length in range(1, q+1):
            nxt = {}
            for (i, v), weight in table.items():
                for j in vertices(rows[v]):
                    nxt[i, j] = nxt.get((i, j), 0)+weight*c[v, j]
            table = nxt
            assert all(i != j for i, j in table)
            # Push rational masses from their starting points one step at
            # a time to compute the same marked potential without endpoint pairs.
            if length == 1:
                mass = [Fr(start_marks[i], x[i]) for i in range(n)]
            mass = [sum(mass[i]*c[i, j] for i in range(n) if (i, j) in c) for j in range(n)]
            assert sum(mass[j]*(j+2)*x[j] for j in range(n)) == sum(
                Fr(start_marks[i]*(j+2)*v*x[j], x[i]) for (i, j), v in table.items())
    print("Positive saddle, all cuts, tropical gluing and weighted path marks passed.")


def port_checks():
    # Insertion of a single arrow, comparing (4.7) to rational solutions
    # of all pinned log derivatives without solving any eliminated equation.
    for L in range(3, 15):
        for p in (2, 3, 5, 7):
            coeff = [(-1)**(L-j+1)*comb(L, j) for j in range(L+1)]
            coeff += [(-1)**L*comb(L-2, j) for j in range(L-1)]
            coeff = [x % p for x in coeff]
            for root in set((0, 1, p-1)):
                while not sum(c*pow(root, j, p) for j, c in enumerate(coeff)) % p:
                    quotient = [coeff[-1]]
                    for a in reversed(coeff[1:-1]):
                        quotient.append((a+root*quotient[-1]) % p)
                    assert (coeff[0]+root*quotient[-1]) % p == 0
                    coeff = quotient[::-1]
            assert len(coeff)-1 == (L+1 if p == 2 else 2*L-1)
            if (p-1)**L > 10000:
                continue
            predicted = {y for y in range(1, p)
                         if sum(c*pow(y, j, p) for j, c in enumerate(coeff)) % p == 0}
            rows, _ = substitute(interval(L-1, 1), [[2, 0]] + [[0]]*(L-1))
            result = []
            for values in product(range(1, p), repeat=L):
                x = (1,)+values
                div = [0]*(L+1)
                for i, row in enumerate(rows):
                    for j in vertices(row):
                        v = x[j]*pow(x[i], -1, p)
                        div[j] += v
                        div[i] -= v
                if all(z % p == 0 for z in div):
                    result.append(x[1])
            assert len(result) == len(predicted) and set(result) == predicted
    # Taylor transport on the D-jet of (5.23) about s=2. Compute by the
    # rational series (5.27) and check by clearing the denominators first.
    for L in range(3, 9):
        for b in range(L+1):
            a = [Fr(j, L) for j in range(1, L)]+[Fr(1, 2)]*b
            m = len(a)
            pol = [1]
            for v in a:
                pol = [v*x+y for x, y in zip(pol+[0], [0]+pol)]
            values = [[Fr(int(i == 0)) for i in range(m)]]
            for k in range(9):
                out = [sum(Fr((-1)**j, 2**(j+1))*values[k-j][i+1]
                           for j in range(k+1)) for i in range(m-1)]
                out.append(sum((-1)**(j+1)*sum(w*y for w, y in zip(pol, values[k-j]))
                               for j in range(k+1)))
                nxt = [Fr(x, k+1) for x in out]
                for i in range(m-1):
                    assert 2*(k+1)*nxt[i]+k*values[k][i] == values[k][i+1]
                assert -(k+1)*nxt[-1]-k*values[k][-1] == sum(
                    w*y for w, y in zip(pol, values[k]))
                values.append(nxt)
    print("Single-arrow cyclic length and rational Taylor transport passed.")


if __name__ == "__main__":
    tropical_checks()
    algebra_checks()
    poly_checks()
    jcy_checks()
    port_checks()
    per_checks()
    mf_checks()
    separation_checks()
    blindness_checks()
    print("PASS  Directed LG models and weighted CH (Pillar 75)")
