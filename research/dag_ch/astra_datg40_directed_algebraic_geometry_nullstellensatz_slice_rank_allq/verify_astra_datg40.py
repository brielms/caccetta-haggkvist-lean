#!/usr/bin/env python3
"""Pillar 40. Deterministic finite checks using only exact scalar arithmetic."""
import resource
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def interval(q, d):
    n = q*d + 1
    return [tuple((i+j) % n for j in range(1, d+1)) for i in range(n)]


def adjacency(G):
    return [[int(j in row) for j in range(len(G))] for row in G]


def qfree(G, q):
    reach = [sum(1 << j for j in set(row)) for row in G]
    for _ in range(q):
        if any(row >> i & 1 for i, row in enumerate(reach)):
            return False
        nxt = []
        for row in G:
            mask = 0
            for j in row:
                mask |= reach[j]
            nxt.append(mask)
        reach = nxt
    return True


def rank(A, p=0):
    if not A:
        return 0
    R = [[x % p if p else Q(x) for x in row] for row in A]
    r = 0
    for j in range(len(R[0])):
        pivot = next((i for i in range(r, len(R)) if R[i][j]), None)
        if pivot is None:
            continue
        R[r], R[pivot] = R[pivot], R[r]
        z = R[r][j]
        for i in range(r+1, len(R)):
            if R[i][j]:
                a = R[i][j]*pow(z, -1, p) % p if p else R[i][j]/z
                row = [x-a*y for x, y in zip(R[i], R[r])]
                R[i] = [x % p for x in row] if p else row
        r += 1
    return r


def scores(G, q):
    return [[int(i == j) + q*t for j, t in enumerate(row)]
            for i, row in enumerate(adjacency(G))]


def mul(A, w):
    return [sum(x*y for x, y in zip(row, w)) for row in A]


def saddle(G, q, w, p, value):
    assert len(G) == len(w) == len(p)
    assert all(isinstance(x, (int, Q)) for x in [*p, *w, value])
    assert min(w) >= 0 and min(p) >= 0 and sum(w) == sum(p) == 1
    M = scores(G, q)
    assert min(mul(M, w)) == max(mul(zip(*M), p)) == value


def powers(n, t):
    if n == 1:
        yield (t,)
        return
    for a in range(t+1):
        for rest in powers(n-1, t-a):
            yield (a,)+rest


def inc(key, i, amount=1):
    return key[:i]+(key[i]+amount,)+key[i+1:]


def falling(a, b):
    return prod(range(a-b+1, a+1))


def multinomial(a):
    return factorial(sum(a)) // prod(factorial(i) for i in a)



def geom_cycles(n, q, edges):
    """Simple cycles as arc masks. The least label fixes the rotation."""
    ans = {}
    for k in range(2, min(q, n) + 1):
        for vertices in combinations(range(n), k):
            for tail in permutations(vertices[1:]):
                tour = vertices[:1] + tail
                mask = sum(edges[u, v] for u, v in zip(tour, tour[1:] + tour[:1]))
                ans[mask] = sum(1 << v for v in tour)
    return ans


def geom_det(A):
    """Bareiss elimination, with exact divisions."""
    B = [row[:] for row in A]
    sign = last = 1
    for k in range(len(B) - 1):
        if not B[k][k]:
            j = next((i for i in range(k+1, len(B)) if B[i][k]), None)
            if j is None:
                return 0
            B[k], B[j] = B[j], B[k]
            sign = -sign
        for i in range(k+1, len(B)):
            for j in range(k+1, len(B)):
                num = B[i][j]*B[k][k] - B[i][k]*B[k][j]
                B[i][j], rem = divmod(num, last)
                assert not rem
        last = B[k][k]
    return sign * B[-1][-1]


def geom_small(n):
    """Compare signed permutation expansion with independent cycle packings."""
    E = {uv: 1 << i for i, uv in enumerate(permutations(range(n), 2))}
    cycles = geom_cycles(n, n, E)
    det = {}
    for f in permutations(range(n)):
        moved = sum(1 << i for i, j in enumerate(f) if i != j)
        mask = sum(E[i, j] for i, j in enumerate(f) if i != j)
        inv = sum(f[i] > f[j] for i, j in combinations(range(n), 2))
        det[mask] = moved, (-1)**inv
    pack = {0: (0, 1)}
    for c, verts in cycles.items():
        pack.update({m | c: (u | verts, a*(-1)**(verts.bit_count()-1))
                     for m, (u, a) in pack.items() if not (u & verts)})
    assert det == pack and len(det) == factorial(n)
    for q in range(2, n+2):
        short = [c for c in cycles if c.bit_count() <= q]
        surviving = {m.bit_count() for m in det
                     if m and not any(m & c == c for c in short)}
        assert surviving == set(range(q+1, n+1))
    if n > 4:
        return 0
    from itertools import combinations_with_replacement
    from operator import or_
    from functools import reduce
    # Row marking combines monomials having the same moved vertex set.
    by_girth = []
    for m in range(1 << len(E)):
        principal = Counter()
        for a, (u, sign) in det.items():
            if a and a & m == a:
                principal[u] += sign
        g = min((u.bit_count() for u, val in principal.items() if val), default=n+2)
        assert g == min((c.bit_count() for c in cycles if c & m == c), default=n+2)
        if g <= n:
            assert all(abs(v) == 1 for u, v in principal.items() if u.bit_count() == g)
        by_girth.append(g)
    total = 0
    for q in range(2, n+2):
        short = [c for c in cycles if c.bit_count() <= q]
        faces = {m for m, g in enumerate(by_girth) if g > q}
        facets = {m for m in faces if all(m | a not in faces for a in E.values() if not m & a)}
        dim = comb(n, 2)
        assert max(map(int.bit_count, facets)) == dim
        assert sum(m.bit_count() == dim for m in facets) == (2**dim if q == 2 else factorial(n))
        fvec = Counter(m.bit_count() for m in faces)
        for degree in range(1, 6):
            actual = sum(reduce(or_, mon) in faces
                         for mon in combinations_with_replacement(E.values(), degree))
            assert actual == sum(fvec[j]*comb(degree-1, j-1) for j in range(1, degree+1))
        for m in faces:
            # Local equations after inverting the support. Reconstruct every
            # link from its minimal nonfaces and independently from facets.
            residual = {c & ~m for c in short}
            minimal = {a for a in residual if not any(b != a and b & a == b for b in residual)}
            link = {f ^ m for f in facets if f & m == m}
            assert link
            tangent = sum(a for a in E.values() if not m & a and a not in minimal)
            union = 0
            for f in link:
                union |= f
            assert union == tangent
            assert (len(link) == 1) == (max(map(int.bit_count, link)) == tangent.bit_count())
            part = tangent
            while True:
                assert (not any(a & part == a for a in minimal)) == any(f & part == part for f in link)
                if not part:
                    break
                part = (part-1) & tangent
        total += len(faces)
    return total


def geom_named(G, q, d, expected):
    """Short returns, trace Jacobian and the first surviving determinant term."""
    n = len(G)
    assert qfree(G, q) and sum(map(len, G)) == expected
    A = adjacency(G)
    power = A
    rows = []
    for k in range(1, q+2):
        trace = sum(power[i][i] for i in range(n))
        if k <= q:
            assert trace == 0
        if k < q:
            assert power[0][k*d] and not any(power[0][j*d] for j in range(k+1, q))
            rows.append([power[i][j] for i in range(n) for j in range(n) if i != j])
        if k <= q:
            nxt = [[0]*n for _ in G]
            for i, row in enumerate(power):
                for j, count in enumerate(row):
                    if count:
                        for v in G[j]:
                            nxt[i][v] += count
            power = nxt
    assert rank(rows) == q-1
    returns = [any(col) for col in zip(*rows)]
    assert returns == [not A[j][i] for i in range(n) for j in range(n) if i != j]
    assert trace > 0 and trace % (q+1) == 0
    first = (-1)**q * (trace // (q+1))
    M = [[int(i == j) + q*A[i][j] for j in range(n)] for i in range(n)]
    assert (geom_det(M) - 1 - first*q**(q+1)) % q**(q+2) == 0


def geom_fields():
    # A signed star with two digons has X^3=0; a disjoint union of p
    # binary digons instead cancels in every trace in characteristic p.
    X = [[0, 1, 1], [1, 0, 0], [-1, 0, 0]]
    Y = X
    assert X[0][1]*X[1][0] and geom_det([[int(i == j)+X[i][j] for j in range(3)]
                                         for i in range(3)]) == 1
    for _ in range(2):
        assert sum(Y[i][i] for i in range(3)) == 0
        Y = [[sum(x*y for x, y in zip(row, col)) for col in zip(*X)] for row in Y]
    assert not any(map(any, Y))
    tests = 0
    for p in (2, 3, 5):
        swap = [i ^ 1 for i in range(2*p)]
        f = list(range(2*p))
        for _ in range(10):
            f = [swap[i] for i in f]
            assert sum(i == j for i, j in enumerate(f)) % p == 0
        # Evaluate all monomial equations on the six core coordinates.
        E = {uv: 1 << i for i, uv in enumerate(permutations(range(3), 2))}
        masks = Counter(sum(1 << i for i, a in enumerate(x) if a)
                        for x in product(range(p), repeat=6))
        for q in range(2, 9):
            cycles = geom_cycles(3, q, E)
            core = sum(v for m, v in masks.items() if all(m & c != c for c in cycles))
            assert core == (2*p-1)**3 - int(q >= 3)*2*(p-1)**3
            degrees = [c.bit_count() for c in cycles]
            # Enumerate all supports on the two disjoint cycle coordinates.
            full = (1 << q)-1
            disjoint = sum((p-1)**m.bit_count() for m in range(1 << (2*q))
                           if m & full != full and m >> q != full)
            assert disjoint == (p**q-(p-1)**q)**2
            # The free arcs are a path directed away from the core.
            for b, count, nvars, deg in (
                    (sum(degrees)-6+2*q+1, core, 6, degrees),
                    (q+1, disjoint, 2*q, [q, q])):
                zeros = p**b * count
                gap = nvars + b - sum(deg)
                exponent = (gap + max(deg)-1) // max(deg)
                assert gap > 0 and zeros % p == 0 and zeros % (p**exponent) == 0
                assert zeros % (p**(b+1)) != 0
                tests += 1
    return tests


def check_geom():
    faces = sum(geom_small(n) for n in range(2, 7))
    named = 0
    for q in range(2, 9):
        for d in range(1, 4):
            geom_named(interval(q, d), q, d, (q*d+1)*d)
            G = [tuple(range(i+1, (i//d+1)*d)) +
                 tuple(((i//d+1) % (q+1))*d+j for j in range(d))
                 for i in range((q+1)*d)]
            geom_named(G, q, d, (q+1)*(d*d + comb(d, 2)))
            named += 2
    print(f"Geometry: {faces} links, determinant expansions through order 6, "
          f"{named} tangent checks, {geom_fields()} finite-field counts.")

# Graph coefficients.  The first pass chooses endpoints of individual arcs.
# The second joins complete rectangles by their binary margin tables.
def at_linear(poly, terms):
    ans = Counter()
    for e, c in poly.items():
        for i, w in terms:
            f = e[:i] + (e[i] + 1,) + e[i + 1:]
            ans[f] += c * w
    return {e: c for e, c in ans.items() if c}


def at_blocks(base, kids):
    starts = [0]
    for child in kids:
        starts.append(starts[-1] + len(child))
    blocks = [tuple(range(i, j)) for i, j in zip(starts, starts[1:])]
    rectangles = []
    for i, child in enumerate(kids):
        X = blocks[i]
        rectangles.extend(((X[u],), (X[v],)) for u, row in enumerate(child)
                          for v in row)
        rectangles.extend((X, blocks[j]) for j in base[i])
    rows = [[] for _ in range(starts[-1])]
    for X, Y in rectangles:
        for u in X:
            rows[u].extend(Y)
    return [tuple(row) for row in rows], rectangles


def at_kernel(n, rectangles):
    zero = (0,) * n
    state = {(zero, 0): 1}
    for X, Y in rectangles:
        # [y^c] product_u e_{r_u}(y), separately for each row margin.
        local = Counter()
        for r in product(range(len(Y) + 1), repeat=len(X)):
            heads = {(0,) * len(Y): 1}
            for s in r:
                tmp = Counter()
                for cols in combinations(range(len(Y)), s):
                    for counts, b in heads.items():
                        tmp[tuple(t + (j in cols) for j, t in enumerate(counts))] += b
                heads = tmp
            for c, b in heads.items():
                delta = [0] * n
                for i, t in zip(X, r):
                    delta[i] = -t
                for i, t in zip(Y, c):
                    delta[i] = t
                local[tuple(delta), sum(r)] += b
        nxt = Counter()
        for (e, size), b in state.items():
            for (f, k), c in local.items():
                nxt[tuple(x + y for x, y in zip(e, f)), size + k] += b * c
        state = nxt
    return state


def at_euler(G):
    # Balance on a vertex is final as soon as its last incident arc passes.
    n = len(G)
    arcs = [(i, j) for i, row in enumerate(G) for j in row]
    last = {v: t for t, e in enumerate(arcs) for v in e}
    state = {((0,) * n, 0): 1}
    for t, (i, j) in enumerate(arcs):
        new = Counter()
        for (e, k), c in state.items():
            for s in (0, 1):
                if ((last[i] == t and e[i] != s) or
                        (last[j] == t and e[j] != -s)):
                    continue
                f = list(e)
                f[i] -= s
                f[j] += s
                new[tuple(f), k + s] += c
        state = new
    assert all(not any(e) for e, _ in state)
    return {k: c for (_, k), c in state.items()}


def at_test_graph(G, rects, expected):
    n = len(G)
    deg = tuple(map(len, G))
    direct = {(0,) * n: 1}
    for u, row in enumerate(G):
        for v in row:
            direct = at_linear(direct, ((u, 1), (v, -1)))
    euler = at_euler(G)
    kernel = at_kernel(n, rects)
    assert sum(kernel.values()) == 2 ** sum(deg)
    assert euler == {k: c for (e, k), c in kernel.items() if not any(e)}
    assert direct.get(deg, 0) == sum(c * (-1)**k for k, c in euler.items())
    got = Counter()
    for (e, k), c in kernel.items():
        got[tuple(x + y for x, y in zip(e, deg))] += c * (-1)**k
    assert {e: c for e, c in got.items() if c} == direct
    assert min(map(max, direct)) + 1 == expected
    leading = tuple(sum(v > u for v in row) +
                    sum(u in G[v] for v in range(u + 1, n))
                    for u, row in enumerate(G))
    assert max(direct) == leading
    assert direct[leading] == (-1)**sum(v < u for u, row in enumerate(G) for v in row)


def at_score_cycle(alpha, q):
    # Matrix trace sums the labelled, injective weighted choices.
    a, b, c, d = 1, 0, 0, 1
    for h in alpha:
        a, b, c, d = (a*h + b*h*(h-1), q*(a + b*h),
                      c*h + d*h*(h-1), q*(c + d*h))
    return a + d


def at_permanent_checks():
    for q in range(2, 24):
        n = q + 2
        upper = comb(n, 2) + n - 1
        # For every alpha the no-collision probability is at most one.
        falling = 1
        for j in range(n):
            falling *= upper - j
        assert ((n - 1)*upper)**n < n**n * falling
        h = n//2 - 3
        if h >= 2:
            falling = 1
            for j in range(n):
                falling *= h*n - j
            assert at_score_cycle((h,)*n, q) > falling
        if n <= 5:
            # Direct coefficient expansion in every grade up to the bound.
            poly = {(0,)*n: 1}
            for i in range(n):
                poly = at_linear(poly, ((i, 1), ((i + 1) % n, q)))
            passed = False
            for N in range(n, upper + 1):
                if N > n:
                    poly = at_linear(poly, tuple((i, 1) for i in range(n)))
                largest = 0
                for alpha, coeff in poly.items():
                    perm = coeff
                    for x in alpha:
                        perm *= factorial(x)
                    assert perm == factorial(N-n) * at_score_cycle(alpha, q)
                    largest = max(largest, perm)
                assert not passed or largest < factorial(N)
                passed = largest < factorial(N)
            assert passed
        for k in (25, 28):
            order = q*k
            G = [((i+1) % order,) + ((k,) if i < k-1 else ())
                 for i in range(order)]
            assert qfree(G, q)
            loads = [0] * order
            for i, row in enumerate(G):
                scale = 1 if i < k else k  # k times the scaled row
                loads[i] += scale
                for j in row:
                    loads[j] += q * scale
            assert max(loads) == k*(q+1)
            assert 1 + q * sum(k in row for row in G) == order + 1
            assert k**k * (q+1)**order * 10**order <= (3*order)**order
            assert (3*order)**order < 10**order * factorial(order)


def check_at():
    def transitive(m):
        return [tuple(range(i+1, m)) for i in range(m)]

    direct_count = balanced_count = embeddings = 0
    for q in range(2, 12):
        for d in range(1, 6):
            base = interval(q, d)
            n = len(base)
            a = n//(d+1)
            for m in range(1, 5):
                k = (n*m + a-1)//a
                G, rects = at_blocks(base, [transitive(m)]*n)
                if a == 1:
                    assert sum(map(len, G)) == comb(n*m, 2) and k == n*m
                else:
                    pos = [i*(a*k)//n + j for i in range(n) for j in range(m)]
                    assert len(set(pos)) == n*m and max(pos) < a*k
                    assert all(0 < (pos[v] - pos[u]) % (a*k) < k
                               for u, row in enumerate(G) for v in row)
                embeddings += 1
                if sum(map(len, G)) <= 15:
                    at_test_graph(G, rects, k)
                    direct_count += 1
                if ((m == 1 and d <= 2) or (m == 2 and d == 1) or
                        (m == 1 and d == 3 and n <= 10)):
                    assert qfree(G, q)
                    euler = at_euler(G)
                    predicted = (factorial(m*(d+1)) // factorial(m)**(d+1)
                                 if n % (d+1) == 0 else 0)
                    assert sum(c * (-1)**s for s, c in euler.items()) == predicted
                    assert euler[0] == 1 and min(s for s in euler if s) == q+1
                    balanced_count += 1
    for q in range(2, 9):
        base = interval(q, 1)
        for child in ([(), ()], transitive(2)):
            G, rects = at_blocks(base, [child] + [[()]]*q)
            assert qfree(G, q)
            # With one independent doubleton the graph is 2-degenerate.
            # With a transitive pair, removing singletons leaves an edge.
            at_test_graph(G, rects, 3 if len(base) > 3 or child == [(), ()] else 4)
            direct_count += 1
    at_permanent_checks()
    print("AT and permanents:", direct_count, "coefficient tables,",
          balanced_count, "Eulerian polynomials,", embeddings, "embeddings")


def path_prefix(A, p, diagonal=0):
    """Compare cut costs and support inversion with actual finite-field prefixes."""
    n = len(A)
    full = (1 << n) - 1
    masks = range(full + 1)
    sets = [[i for i in range(n) if s >> i & 1] for s in masks]
    cost = [[rank([[A[i][j] for j in sets[full ^ t]] for i in sets[s]], p)
             if s and t != full else 0 for t in masks] for s in masks]
    ways = [[p ** (n - c) for c in row] for row in cost]
    for row in ways:  # Invert counts for support contained in t.
        for i in range(n):
            for t in masks:
                if t >> i & 1:
                    row[t] -= row[t ^ (1 << i)]
        assert min(row) >= 0 and sum(row) == p ** n

    # No support compression in the independent computation.
    vectors = list(product(range(p), repeat=n))
    images = {x: tuple(sum(a*b for a, b in zip(x, col)) % p for col in zip(*A))
              for x in vectors}
    hist = Counter({(1,) * n: 1})
    counts = [int(t == full) for t in masks]
    cuts = [0 if t == full else n + 1 for t in masks]
    for k in range(2, 6):
        nxt = Counter()
        for w, multiplicity in hist.items():
            for x in vectors:
                nxt[images[tuple(a*b % p for a, b in zip(w, x))]] += multiplicity
        hist = nxt
        actual = Counter()
        for w, multiplicity in hist.items():
            actual[sum(1 << i for i, a in enumerate(w) if a)] += multiplicity
        counts = [sum(counts[s]*ways[s][t] for s in masks) for t in masks]
        cuts = [min(cuts[s] + cost[s][t] for s in masks) for t in masks]
        assert counts == [actual[t] for t in masks]
        if k == 3:
            assert cuts[0] == min(cost[full][s] + cost[s][0] for s in masks)
        if min(cost[full][s] + cost[s][0] for s in masks) == rank(A, p):
            assert cuts[0] == rank(A, p)
        if diagonal:
            assert cuts[0] == diagonal
            assert Q(counts[0], p**(n*(k-1))) == (1-Q(p-1, p)**(k-1))**diagonal
        scaled = counts[0]*p**cuts[0]
        total = p**(n*(k-1))
        assert total <= scaled <= total * 2**(n*(k-2))


def path_cycle(sizes):
    cells, G = [], []
    for m in sizes:
        cells.append(tuple(range(len(G), len(G)+m)))
        G.extend([()] * m)
    for i, C in enumerate(cells):
        for u in C:
            G[u] = cells[(i+1) % len(cells)]
    return G, cells


def path_eulerian(G, cells):
    """Enumerate balanced edge subsets, pruning at each last incident edge."""
    edges = [(u, v) for u, row in enumerate(G) for v in row]
    last = {v: j for j, e in enumerate(edges) for v in e}
    defect = {u: (a, b) for a, C in enumerate(C for C in cells if len(C) == 2)
              for b, u in enumerate(C)}
    ordinary = iter(range(len(cells)-4))
    labels = [(0, next(ordinary)) if u not in defect and v not in defect else
              (1, *defect[u]) if u in defect else (2, *defect[v]) for u, v in edges]
    assert len(set(labels)) == len(edges)
    flow = [0]*len(G)
    terms = set()

    def visit(j, mon):
        if j == len(edges):
            assert not any(flow)
            terms.add(frozenset(mon))
            return
        u, v = edges[j]
        for bit in (0, 1):
            flow[u] += bit
            flow[v] -= bit
            if (last[u] > j or flow[u] == 0) and (last[v] > j or flow[v] == 0):
                visit(j+1, mon + [labels[j]] if bit else mon)
            flow[u] -= bit
            flow[v] += bit

    visit(0, [])
    assert Counter(map(len, terms)) == {0: 1, len(cells): 4}
    assert sum((-1)**len(m) for m in terms) == 5
    assert max(map(len, G)) == 2 and len(edges) > len(G)  # AT = 3
    return terms


def path_blind(q, r):
    L = 2*q + 4
    sizes = [1 + int(i in (0, r)) for i in range(L)]
    G, cells = path_cycle(sizes)
    assert qfree(G, q) and len(G) == L+2
    assert rank(adjacency(G)) == rank(adjacency(G), 2) == L
    for i, C in enumerate(cells):
        reach = {C[0]}
        for h in range(1, L+1):
            reach = {v for u in reach for v in G[u]}
            assert reach == set(cells[(i+h) % L])
    terms = path_eulerian(G, cells)
    z = Q(-1, q)
    coeff = 1 - z**L/4

    def solve(step):
        x = [Q(0)]*L
        for j in range(L):
            i = (step*j) % L
            x[(i+step) % L] = (1 - x[i]/sizes[i])/q
        x[0] /= coeff
        for j in range(L-1):
            i = (step*j) % L
            x[(i+step) % L] = (1 - x[i]/sizes[i])/q
        return [x[i]/m for i, m in enumerate(sizes) for _ in range(m)]

    w, p = solve(1), solve(-1)
    v = 1/sum(w)
    saddle(G, q, [a*v for a in w], [a*v for a in p], v)
    assert v <= Q(q+1, L)
    moments = [L-j + Q(max(j-r, 0) + max(j-L+r, 0), 4) for j in range(L)]
    assert q*coeff/v == sum(z**j*b for j, b in enumerate(moments))
    return terms, v


def check_paths():
    for p in (2, 3):
        path_prefix(adjacency([(1, 2), (2, 3), (3,), ()]), p)
        path_prefix(adjacency(interval(2, 2)), p)
        path_prefix(adjacency(path_cycle([1, 2, 1])[0]), p, 3)
    for q in (2, 5, 8, 11):
        for d in (1, 2, 3):
            A = adjacency(interval(q, d))
            n = q*d+1
            assert len(A) == n and rank(A) == n
            for p in (2, 3, 5):
                assert rank(A, p) == n - int(d % p == 0)
                if d % p == 0:
                    # The two kernels are spanned by constants.
                    assert all(sum(row) % p == 0 for row in A)
                    assert all(sum(col) % p == 0 for col in zip(*A))
        G, cells = path_cycle([2]*(q+1))
        A = adjacency(G)
        assert qfree(G, q) and rank(A) == rank(A, 2) == q+1
        for k in range(2, q+2):
            # Consecutive representative words give a permutation diagonal.
            words = [tuple(cells[(i+j) % (q+1)][0] for j in range(k)) for i in range(q+1)]
            assert all(len(set(col)) == q+1 for col in zip(*words))
            assert all(all(A[u][v] for u, v in zip(w, w[1:])) for w in words)
        # Full-rank sparse and dense graphs of the very same order.
        n = 3*q+1
        dense, parts = path_cycle([n-q]+[1]*q)
        for i in range(n-q):
            dense[i] += tuple(range(i+1, n-q))
        ring = path_cycle([1]*n)[0]
        for graph in (dense, ring):
            B = adjacency(graph)
            assert qfree(graph, q) and rank(B) == rank(B, 2) == n
        assert sum(map(len, dense)) == (n-q)*(n-q-1)//2 + 2*(n-q) + q-1
        x = [Q(int(i in {C[-1] for C in parts}), q+1) for i in range(n)]
        y = [Q(1, n)]*n
        saddle(dense, q, x, x, Q(1))
        saddle(ring, q, y, y, Q(q+1, n))
        t, a = path_blind(q, 2)
        u, b = path_blind(q, 3)
        z, L = Q(-1, q), 2*q+4
        assert t == u and a > b
        assert q*(1-z**L/4)*(1/a-1/b) == z**3*(1-z**(L-5))/(4*(1-z))

    # On a cyclic I,J,I word each 3-edge window has a single rank-one cut.
    for d in (2, 5, 9):
        I = [[int(i == j) for j in range(d)] for i in range(d)]
        J = [[1]*d for _ in range(d)]
        assert rank(I) == d and rank(J) == 1
        blocks = [I, J, I]*6
        slice_total = 0
        for i in range(len(blocks)):
            X, Y, Z = (blocks[(i+j) % len(blocks)] for j in range(3))
            assert sum(M is J for M in (X, Y, Z)) == 1
            for a, b, c, e in product(range(d), repeat=4):
                expected = ((a == b and c == e) if Y is J else
                            (b == c == e) if X is J else (a == b == c))
                assert X[a][b]*Y[b][c]*Z[c][e] == expected
            slice_total += d if Y is J else 1
        assert slice_total == 6*(d+2) > len(blocks)


def linear_product(rows):
    result = {(0,)*len(rows[0]): 1}
    for row in rows:
        result = at_linear(result, [(i, c) for i, c in enumerate(row) if c])
    return result


def coefficient_test(G, q, a, N):
    M = scores(G, q)
    n = len(G)
    m = sum(a)
    rows = [row for row, r in zip(M, a) for _ in range(r)]
    F = linear_product(rows)
    elevated = linear_product(rows+[[1]*n]*(N-m))
    best = Q(0)
    for b in powers(n, N):
        u = sum(c*prod(falling(x, y) for x, y in zip(b, t)) for t, c in F.items())
        val = Q(elevated.get(b, 0), multinomial(b))
        assert val == Q(u, falling(N, m))
        if N <= 6:
            col = [j for j, r in enumerate(b) for _ in range(r)]
            per = sum(prod(rows[i][s[i]] for i in range(m)) for s in permutations(col))
            assert val == Q(per, factorial(N))
        best = max(best, val)
    return best


def check_permanents():
    for q in range(2, 7):
        G = interval(q, 1)
        n = len(G)
        M = scores(G, q)
        F = linear_product(M)
        assert F[(1,)*n] == 1+q**n
        assert geom_det(M) == 1-(-q)**n
        h = 100*n
        N = h*n
        numerator = sum(c*prod(falling(h, t) for t in a) for a, c in F.items())
        correction = N*(Q(numerator, falling(N, n))-1)
        predicted = Q((q-1)*(n-1), 2)
        assert abs(correction-predicted) < predicted/10
    for q in range(2, 5):
        G = interval(q, 1)
        n = len(G)
        upper = [coefficient_test(G, q, [1]*n, n+j) for j in range(3)]
        assert upper[0] >= upper[1] >= upper[2] > 1
    for q in range(2, 4):
        n = q+2
        G = [((i+1) % n,) for i in range(n)]
        assert qfree(G, q)
        w = [Q(1, n)]*n
        saddle(G, q, w, w, Q(n-1, n))
        assert coefficient_test(G, q, [1]*n, n*(n-1)//2+n-1) < 1
    print("Permanents, signed determinants and coefficient elevation passed")


def score_power(M, b, cap, p=0):
    """Direct multiplication modulo (x_j^(cap+1)), optionally modulo p."""
    F = {(0,)*len(M): 1}
    for _ in range(b):
        nxt = Counter()
        for row in M:
            for ex, c in F.items():
                t = tuple(x+y for x, y in zip(row, ex))
                if max(t) <= cap:
                    nxt[t] += c
        F = {t: c % p if p else c for t, c in nxt.items() if not p or c % p}
    return F


def zero_count_load(M, p):
    return sum(sum(prod(pow(x, e, p) for x, e in zip(pt, row))
                   for row in M) % p == 0 for pt in product(range(p), repeat=len(M)))


def trace_hilbert():
    """Independent homogeneous row spaces for Newton and trace generators."""
    def pivots(generators, degree, nvars, p):
        pivot = {}
        for k, poly in generators:
            if k > degree:
                continue
            for mon in powers(nvars, degree-k):
                row = {tuple(u+v for u, v in zip(a, mon)): c for a, c in poly.items()}
                while row:
                    head = max(row)
                    z = row[head]
                    if head not in pivot:
                        inv = pow(z, -1, p) if p else Q(1, z)
                        pivot[head] = {a: (x*inv % p if p else x*inv)
                                       for a, x in row.items()}
                        break
                    for a, c in pivot[head].items():
                        b = row.get(a, 0)-z*c
                        if p:
                            b %= p
                        if b:
                            row[a] = b
                        else:
                            row.pop(a, None)
        return pivot

    for n, limit in ((3, 6), (4, 4)):
        idx = {e: i for i, e in enumerate(permutations(range(n), 2))}
        N = len(idx)
        traces, char = {}, {}
        for s in range(2, n+1):
            tr, ck = Counter(), Counter()
            for x in product(range(n), repeat=s):
                edges = tuple(zip(x, x[1:]+x[:1]))
                if any(i == j for i, j in edges):
                    continue
                ex = [0]*N
                for e in edges:
                    ex[idx[e]] += 1
                tr[tuple(ex)] += 1
            for subset in combinations(range(n), s):
                for perm in permutations(subset):
                    if any(i == j for i, j in zip(subset, perm)):
                        continue
                    ex = [0]*N
                    for e in zip(subset, perm):
                        ex[idx[e]] += 1
                    ck[tuple(ex)] += (-1)**sum(x > y for x, y in combinations(perm, 2))
            traces[s], char[s] = tr, ck
            for deg in range(2, limit+1):
                expected = 0
                for mask in range(1 << (s-1)):
                    k = sum(i for i in range(2, s+1) if mask >> (i-2) & 1)
                    if deg >= k:
                        expected += (-1)**mask.bit_count()*comb(N-1+deg-k, deg-k)
                for p in (0, 101):
                    rows = pivots(traces.items(), deg, N, p)
                    assert comb(N-1+deg, deg)-len(rows) == expected
                    assert rows.keys() == pivots(char.items(), deg, N, p).keys()
                    # Equal leading spaces alone need not mean equal ideals.
                    pairs = list(traces.items())+list(char.items())
                    assert len(pivots(pairs, deg, N, p)) == len(rows)
    print("Homogeneous trace and determinant row spaces and Hilbert series passed")


def check_frobenius():
    for q in range(2, 6):
        n = q+1
        M = scores(interval(q, 1), q)
        for b in range(1, 2*n+1):
            expected = {(b,)*n: multinomial([b//n]*n)} if b % n == 0 else {}
            assert score_power(M, b, b) == expected
            for p in (2, 3, 5, 7, 11):
                fp = score_power(M, b, b, p)
                assert fp == {t: c % p for t, c in expected.items() if c % p}
                if fp:
                    assert p > n
        for p in (2, 3, 5, 7):
            if p**n <= 20000:
                Z = zero_count_load(M, p)
                c = score_power(M, p-1, p-1, p).get((p-1,)*n, 0)
                assert (Z-(-1)**(n+1)*c) % p == 0
                assert (Z % p != 0) == ((p-1) % n == 0)
            if p*p <= 25 and n <= 4:
                assert bool(score_power(M, p*p-1, p*p-1, p)) == ((p-1) % n == 0)
    for q in range(2, 5):
        n = q+2
        G = [((i+1) % n,) for i in range(n)]
        M = scores(G, q)
        for p in (2, 3, 5):
            if p**n <= 10000:
                assert zero_count_load(M, p) % p == 0
        for b in range(1, n+3):
            feasible = {}
            for a in powers(n, b):
                t = tuple(mul(zip(*M), a))
                if max(t) <= b:
                    feasible[t] = multinomial(a)
            assert score_power(M, b, b) == feasible
    print("Truncated powers, digit tests and affine zero counts passed")


def grid(A, cap):
    """Enumerate the downset A x <= cap by branching with remaining capacities."""
    columns = list(zip(*A))
    def rec(i, remaining, prefix):
        if i == len(columns):
            yield prefix
            return
        col = columns[i]
        bound = min(b//a for a, b in zip(col, remaining) if a)
        for t in range(bound+1):
            yield from rec(i+1, [b-t*a for a, b in zip(col, remaining)], prefix+(t,))
    return set(rec(0, [cap]*len(A), ()))


def falling_poly(a):
    terms = Counter({(0,)*len(a): 1})
    for i, k in enumerate(a):
        for t in range(k):
            nxt = Counter()
            for e, c in terms.items():
                nxt[inc(e, i)] += c
                if t:
                    nxt[e] -= c*t
            terms = nxt
    return {e: c for e, c in terms.items() if c}


def normal_form(f, basis, p):
    """Multivariate division in graded lex order with a degree audit."""
    f = Counter(f)
    out = {}
    while f:
        a = max(f, key=lambda k: (sum(k), k))
        c = f.pop(a)
        if p:
            c %= p
        if not c:
            continue
        for lead, g in basis.items():
            diff = tuple(x-y for x, y in zip(a, lead))
            if min(diff) >= 0:
                for e, t in g.items():
                    if e != lead:
                        j = tuple(x+y for x, y in zip(e, diff))
                        assert sum(j) < sum(a)
                        f[j] -= c*t
                break
        else:
            out[a] = c
    return out


def check_grid(Y, T):
    """Build the universal reduced basis and reduce the full NS identity."""
    n = len(next(iter(Y)))
    zero = (0,)*n
    alpha = max(map(sum, Y))
    assert T > alpha
    border = {inc(a, i) for a in Y for i in range(n)} - Y
    mins = {a for a in border if all(not x or inc(a, i, -1) in Y for i, x in enumerate(a))}
    basis = {a: falling_poly(a) for a in sorted(mins)}
    for lead, g in basis.items():
        assert g[lead] == 1 and set(g)-{lead} <= Y
        assert all(any(t < u for t, u in zip(pt, lead)) for pt in Y)
    for p in (0, 101):
        assert not p or p > T
        inverse = Counter()
        for a in Y:
            den = falling(T, sum(a)+1)
            coeff = multinomial(a)
            c = coeff*pow(den, -1, p) % p if p else Q(coeff, den)
            for e, t in falling_poly(a).items():
                inverse[e] += c*t
        assert max(sum(e) for e, c in inverse.items() if (c % p if p else c)) == alpha
        f = Counter()
        for e, c in inverse.items():
            f[e] += T*c
            for i in range(n):
                f[inc(e, i)] -= c
        assert normal_form(f, basis, p) == {zero: 1}
        for a in border:
            assert not normal_form(falling_poly(a), basis, p)
    return alpha


def check_basis_degree(G, q, B):
    A = list(zip(*scores(G, q)))
    Y = grid(A, B)
    # Find minimal excluded vectors by testing immediate predecessors.
    n = len(G)
    border = {inc(a, i) for a in Y for i in range(n)} - Y
    minimal = {a for a in border if all(not t or inc(a, i, -1) in Y
                                        for i, t in enumerate(a))}
    b = B//q
    predicted = {b+1} | {u+(B+1-u)//q for u in range(1, b+1)
                          if (B+1-u) % q == 0}
    assert {sum(a) for a in minimal} == predicted
    assert all(max(mul(A, a)) > B for a in minimal)


def transfer_histogram(q, d, B, dual):
    """Trace of the cyclic window operator, retaining total size in the state."""
    n = q*d+1
    answer = Counter()
    words = list(product(range(B+1), repeat=d))
    # A strict system on a tight interval has total below B. The dual
    # recurrence counts all sizes at once, with no total-size cut.
    for target in ([None] if dual else range(B)):
        nexts = {}
        for word in words:
            nexts[word] = []
            for t in range(B+1):
                allowed = (t+q*sum(word) <= B if dual else
                           word[0]+q*(sum(word[1:])+t) >= q*target-(q-1)*B+1)
                if allowed:
                    nexts[word].append(word[1:]+(t,))
        for start in words:
            dp = {(start, 0): 1}
            for _ in range(n):
                nxt = Counter()
                for (word, k), count in dp.items():
                    if target is not None and k+word[0] > target:
                        continue
                    for end in nexts[word]:
                        nxt[end, k+word[0]] += count
                dp = nxt
            for (end, k), count in dp.items():
                if end == start and (target is None or k == target):
                    answer[k] += count
    return answer


def check_windows():
    for q, d in ((2, 1), (2, 2), (3, 1), (4, 1), (5, 1)):
        G = interval(q, d)
        M = scores(G, q)
        for B in (2, 3, 5, 6):
            for dual in (False, True):
                if dual:
                    Y = grid(list(zip(*M)), B)
                else:
                    Y = grid([[q-t for t in row] for row in M], (q-1)*B-1)
                assert transfer_histogram(q, d, B, dual) == Counter(map(sum, Y))
        for B in range(1, 2*q+4):
            check_basis_degree(G, q, B)
    for q in range(2, 5):
        G, _ = prime_family(q, 2)
        for B in (q, 2*q, 2*q+1):
            check_basis_degree(G, q, B)
    for q in range(2, 9):
        for d in range(1, 5):
            G = interval(q, d)
            H = [tuple(v for v in row if v != len(G)-1) for row in G[:-1]]
            assert qfree(H, q) and sum(map(len, H)) == len(H)*d-d
    print("Cyclic transfer series, dual basis degrees and critical-size hosts passed")


def check_ideals():
    for q in range(2, 5):
        for d in range(1, 3):
            n = q*d+1
            M = scores(interval(q, d), q)
            H = [[q-x for x in row] for row in M]
            B = n+1
            Y = grid(H, (q-1)*B-1)
            assert max(map(sum, Y)) == n and (1,)*n in Y
            if n <= 5:
                assert check_grid(Y, B) == B-1
                assert check_grid(grid(list(zip(*M)), n-1), n-1) < n-1
    # Literal host with all arcs, outdegree cap one and no cycle through order.
    for n in range(2, 5):
        edges = [(i, j) for i in range(n) for j in range(n) if i != j]
        Y = set()
        for a in product(range(n), repeat=n):
            G = [() if i == j else (j,) for i, j in enumerate(a)]
            if qfree(G, n):
                Y.add(tuple(int(a[i] == j) for i, j in edges))
        assert check_grid(Y, n) == n-1
    print("Reduced bases, staircase dimensions and NS identities over Q and F_101 passed")



def prime_graph(G):
    # The smallest module containing a pair must contain every outside splitter.
    n = len(G)
    rows = [sum(1 << v for v in row) for row in G]
    cols = [sum(1 << u for u, row in enumerate(G) if v in row) for v in range(n)]
    for u, v in combinations(range(n), 2):
        seen = (1 << u) | (1 << v)
        todo = 1 << v
        while todo:
            bit = todo & -todo
            todo ^= bit
            w = bit.bit_length()-1
            new = ((rows[u] ^ rows[w]) | (cols[u] ^ cols[w])) & ~seen
            seen |= new
            todo |= new
        if seen.bit_count() < n:
            return False
    return True


def prime_family(q, h):
    G, w = [()], [Q(1)]
    m = q+1
    for _ in range(h):
        k = len(G)
        G = [row+(k,) for row in G] + [(j+1,) for j in range(k, k+q-1)] + [tuple(range(k))]
        w = [x/m for x in w]+[Q(1, m)]*q
    G[0] += (len(G),)
    G.append((k, k+1))
    return G, w+[Q(0)]


def check_examples():
    for q, h in product(range(2, 8), (2, 3, 4)):
        m = q+1
        G, w = prime_family(q, h)
        assert qfree(G, q) and prime_graph(G)
        assert len(set(map(len, G))) > 1 and min(map(len, G)) > 0
        saddle(G, q, w, w, Q(1))
        M = scores(G, q)
        assert mul(M, w) == [1]*(len(G)-1)+[Q(2*q, m)]
        assert mul(zip(*M), w) == [1]*(len(G)-1)+[Q(q, m**h)]
        assert lcm(*(x.denominator for x in w)) == m**h
        assert geom_det([r[:-1] for r in M[:-1]]) % q == 1
        # A maximal point of the complementary grid in degree B-1.
        t = m**h
        H = [[q-x for x in row] for row in M]
        assert max(mul(H, [t*x for x in w])) <= (q-1)*(t+1)-1
        if t <= 9:
            assert check_grid(grid(H, (q-1)*(t+1)-1), t+1) == t
            assert check_grid(grid(list(zip(*M)), t-1), t-1) < t-1
            assert score_power(M, t, t) == {tuple(map(int, mul(zip(*M), [t*x for x in w]))):
                                             multinomial([int(x*t) for x in w])}
    for q in range(2, 6):
        m = q+1
        kids = [interval(q, 1)]+[interval(q, q+2)]*q
        G, _ = at_blocks(interval(q, 1), kids)
        w = [Q(1, m*len(K)) for K in kids for _ in K]
        assert qfree(G, q) and len(G) == m+q*m*m
        saddle(G, q, w, w, Q(1))
        assert lcm(*(x.denominator for x in w)) == m**3
        assert mul(scores(G, q), w) == [1]*len(G)
        assert set(i for i, v in enumerate(w) if v == max(w)) == set(range(m))
        assert all(m in G[i] for i in range(m))
        assert all(set(G[i]).intersection(G[j]) for i, row in enumerate(G) for j in row)
        assert min(map(len, G)) > 2
    print("Prime irregular graphs, least grids and rooted-test separations passed")


def check_sos():
    # Coefficientwise expansion of the elementary symmetric SOS identity.
    for m in range(2, 9):
        for k in range(1, m):
            lhs, rhs = Counter(), Counter()
            for I in combinations(range(m), k):
                a = tuple(int(i in I) for i in range(m))
                for j in range(m):
                    lhs[inc(a, j)] += m-k
            for I in combinations(range(m), k+1):
                lhs[tuple(int(i in I) for i in range(m))] -= m*(k+1)
            for i, j in combinations(range(m), 2):
                for I in combinations([r for r in range(m) if r not in (i, j)], k-1):
                    a = tuple(int(r in I) for r in range(m))
                    rhs[inc(a, i, 2)] += 1
                    rhs[inc(a, j, 2)] += 1
                    rhs[inc(inc(a, i), j)] -= 2
            assert lhs == rhs
    print("Homogeneous preordering identities passed")


if __name__ == "__main__":
    check_geom()
    trace_hilbert()
    check_at()
    check_permanents()
    check_frobenius()
    check_ideals()
    check_examples()
    check_windows()
    check_sos()
    check_paths()
    print("Path ranks, bias counts, density and multivariate blindness passed")
    if sys.platform.startswith("linux"):
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        print("Peak RSS (KiB)", rss)
        assert rss*1024 < 600_000_000
    print("Pillar 40 exact checks passed")

