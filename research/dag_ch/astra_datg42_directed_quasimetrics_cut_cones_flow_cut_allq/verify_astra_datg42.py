#!/usr/bin/env python3
"""Pillar 42. Exact primal/dual regression checks, no external data or solver."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def interval(n, d):
    return {(i, (i+j) % n) for i in range(n) for j in range(1, d+1)}


def cycle(n):
    return interval(n, 1)


def substitute(m, base_edges, sizes, children):
    assert len(sizes) == len(children) == m and min(sizes) > 0
    n, E, blocks = 0, set(), []
    for k, edges in zip(sizes, children):
        blocks.append(list(range(n, n+k)))
        E.update((n+i, n+j) for i, j in edges)
        n += k
    for i, j in base_edges:
        E.update(product(blocks[i], blocks[j]))
    return n, E, blocks


def distances(n, E, toll=None):
    # 0/1 shortest paths with optional entrance charges. n denotes infinity.
    out = [[] for _ in range(n)]
    for u, v in E:
        assert u != v and 0 <= u < n and 0 <= v < n
        out[u].append(v)
    D = []
    for s in range(n):
        row = [n]*n
        row[s] = 0
        todo = deque([s])
        while todo:
            x = todo.popleft()
            for y in out[x]:
                c = 1 if toll is None else toll[y]
                assert c in (0, 1)
                if row[x]+c < row[y]:
                    row[y] = row[x]+c
                    (todo.append if c else todo.appendleft)(y)
        D.append(row)
    return D


def prime(n, E):
    V = set(range(n))
    for x, y in combinations(V, 2):
        M = {x, y}
        while True:
            extra = {z for z in V-M if any(
                ((z, x) in E) != ((z, i) in E) or ((x, z) in E) != ((i, z) in E)
                for i in M)}
            if not extra:
                break
            M.update(extra)
        if M != V:
            return False
    return True


def saddle(n, E, q, w, p, v):
    assert len(w) == len(p) == n and sum(w) == sum(p) == 1 and min(w+p) >= 0
    row, col = w[:], p[:]
    for i, j in E:
        row[i] += q*w[j]
        col[j] += q*p[i]
    assert min(row) == max(col) == v
    assert all((row[i]-v)*p[i] == (col[i]-v)*w[i] == 0 for i in range(n))


def subsets(n):
    for mask in range(1, (1 << n)-1):
        yield {i for i in range(n) if mask >> i & 1}


def sparsity(n, E, R):
    def ratios():
        for S in subsets(n):
            den = sum(k for (i, j), k in R.items() if i in S and j not in S)
            if den:
                yield F(sum(i in S and j not in S for i, j in E), den)
    return min(ratios())


def check_embedding(D, K, terms):
    n = len(D)
    H = [[0]*n for _ in range(n)]
    for S, w in terms:
        assert 0 < len(S) < n and w >= 0
        for i, j in product(S, set(range(n))-S):
            H[i][j] += w
    assert all(D[i][j] <= H[i][j] <= K*D[i][j] for i in range(n) for j in range(n))
    return H


def simplex(A, b, c):
    """Max c*x, A*x <= b, x >= 0, b >= 0. Bland pivots, exact dual from slacks."""
    m, n = len(b), len(c)
    assert min(b) >= 0 and len(A) == m and all(len(r) == n for r in A)
    basis = list(range(n, n+m))
    tab = [[F(x) for x in row] + [F(i == j) for j in range(m)] + [F(b[i])]
           for i, row in enumerate(A)]
    obj = [-F(x) for x in c] + [F(0)]*(m+1)
    while True:
        j = next((j for j, v in enumerate(obj[:-1]) if v < 0), None)
        if j is None:
            break
        _, _, i = min((r[-1]/r[j], basis[i], i) for i, r in enumerate(tab) if r[j] > 0)
        pivot = tab[i][j]
        tab[i] = [v/pivot for v in tab[i]]
        basis[i] = j
        for k, r in enumerate(tab+[obj]):
            if k != i and r[j]:
                a = r[j]
                r[:] = [v-a*w for v, w in zip(r, tab[i])]
    x = [F(0)]*(n+m)
    for j, r in zip(basis, tab):
        x[j] = r[-1]
    x, y = x[:n], obj[n:-1]
    assert min(x+y) >= 0
    assert all(sum(t*v for t, v in zip(row, x)) <= h for row, h in zip(A, b))
    assert all(sum(t*v for t, v in zip(col, y)) >= h for col, h in zip(zip(*A), c))
    assert sum(t*v for t, v in zip(x, c)) == obj[-1] == sum(t*v for t, v in zip(y, b))
    return obj[-1], x, y


def game_lp(n, E, q):
    # Maximize the total packing mass with M^T p <= 1.
    A = [[int(x == y)+q*((x, y) in E) for x in range(n)] for y in range(n)]
    mass, p, w = simplex(A, [1]*n, [1]*n)
    assert sum(w) == sum(p) == mass > 0
    saddle(n, E, q, [z/mass for z in w], [z/mass for z in p], 1/mass)
    return 1/mass


def cut_lp(D, blocks=None):
    """Optimize t with t D <= H <= D. Optional independent permutation orbits."""
    n = len(D)
    if blocks is None:
        blocks = [[i] for i in range(n)]
    pairs = [(i, j) for i in range(len(blocks)) for j in range(len(blocks))
             if i != j or len(blocks[i]) > 1]
    sizes = list(map(len, blocks))
    configs = [k for k in product(*(range(r+1) for r in sizes)) if 0 < sum(k) < n]
    A, b = [], []
    for i, j in pairs:
        vals = {D[u][v] for u, v in product(blocks[i], blocks[j]) if u != v}
        assert len(vals) == 1
        d = vals.pop()
        row = [F(k[i]*(sizes[j]-k[j]), sizes[i]*(sizes[j]-(i == j))) for k in configs]
        A.extend((row+[0], [-v for v in row]+[d]))
        b.extend((d, 0))
    t, x, y = simplex(A, b, [0]*len(configs)+[1])
    assert 0 < t <= 1
    terms = []
    for k, coeff in zip(configs, x[:-1]):
        if not coeff:
            continue
        count = 1
        for r, s in zip(sizes, k):
            count *= comb(r, s)
        for parts in product(*(combinations(B, s) for B, s in zip(blocks, k))):
            terms.append((set().union(*parts), coeff/(t*count)))
    check_embedding(D, 1/t, terms)
    # Price every oriented cut, including noncanonical representatives.
    dual = {}
    for (i, j), a, b0 in zip(pairs, y[::2], y[1::2]):
        denom = sizes[i]*(sizes[j]-(i == j))
        for u, v in product(blocks[i], blocks[j]):
            if u != v:
                dual[u, v] = (a-b0)/denom
    assert all(sum(w for (u, v), w in dual.items() if u in S and v not in S) >= 0
               for S in subsets(n))
    assert sum(w*D[i][j] for (i, j), w in dual.items()) == t-1
    return 1/t


def path_lp(n, E, R):
    """Enumerate simple paths for small unrestricted demand instances."""
    def paths(s, t, seen):
        if s == t:
            yield ()
        else:
            for z in range(n):
                if (s, z) in E and z not in seen:
                    for tail in paths(z, t, seen | {z}):
                        yield ((s, z),) + tail
    columns = [(st, path) for st in R for path in paths(*st, {st[0]})]
    arcs = sorted(E)
    A = [[int(e in path) for _, path in columns]+[0] for e in arcs]
    A += [[-int(st == pair) for st, _ in columns]+[r] for pair, r in R.items()]
    value, _, dual = simplex(A, [1]*len(E)+[0]*len(R), [0]*len(columns)+[1])
    prices = dict(zip(arcs, dual))
    D = [[F(0) if i == j else prices.get((i, j), sum(prices.values())+1)
          for j in range(n)] for i in range(n)]
    for k, i, j in product(range(n), repeat=3):
        D[i][j] = min(D[i][j], D[i][k]+D[k][j])
    assert sum(D[u][v] for u, v in E) == value*sum(r*D[i][j] for (i, j), r in R.items())
    return value


def check_small_lp():
    for q in range(2, 5):
        n = q+1
        E = cycle(n)
        D = distances(n, E)
        assert cut_lp(D) == q
        assert game_lp(n, E, q) == 1
        assert cut_lp([[min(v, F(3, 2)) for v in row] for row in D]) == F(3, 2)
        assert cut_lp([[min(v, 1) for v in row] for row in D]) == 1
        for R, expected in [({(j, i): 1 for i, j in E}, F(1, q)),
                            ({(i, j): 1 for i in range(n) for j in range(n) if i != j},
                             F(2, n*(n-1)))]:
            assert path_lp(n, E, R) == expected
        R = {(0, q): 2, (q, 1): 3, (1, 0): 1}
        assert path_lp(n, E, R) == F(1, 5)
    n, E, B = substitute(3, cycle(3), [2, 1, 1], [set()]*3)
    D = distances(n, E)
    assert cut_lp(D) == cut_lp(D, B)
    assert path_lp(n, E, {(j, i): 1 for i, j in E}) == F(1, 4)
    assert path_lp(n, E, {(i, j): 1 for i in range(n) for j in range(n) if i != j}) == F(1, 7)
    n, E, B = substitute(3, cycle(3), [2]*3, [set()]*3)
    assert cut_lp(distances(n, E), B) == 2
    for m in (3, 4):
        sizes = [m]+[1]*(m-1)
        n, E, B = substitute(m, cycle(m), sizes, [cycle(m)]+[set()]*(m-1))
        C = sum(sizes[i-1]*sizes[i] for i in range(m))
        W = sum(a*b for a, b in combinations(sizes, 2))
        rev = {(j, i): 1 for i, j in E}
        all_pairs = {(i, j): 1 for i in range(n) for j in range(n) if i != j}
        assert path_lp(n, E, rev) == F(1, C-1)
        assert game_lp(n, E, m-1) == 1
        assert path_lp(n, E, all_pairs) == F(1, W)
        assert sparsity(n, E, rev) == F(1, m)
        assert sparsity(n, E, all_pairs) == F(1, (m-2)*(m+1))
        D = distances(n, E)
        assert all(D[x][y] == (y-x) % m for x, y in product(B[0], repeat=2))
    print("Rational simplex, primal and polar cut witnesses, path flows and metric duals OK")


def _cyclic_paths(n, d, blocks, marked=False):
    """Translation orbits of paths. One common random split suffices."""
    counts = Counter()
    total = 0
    mass = Counter()
    for k in blocks:
        for t in range(1, d + 1):
            if marked and t != 1:
                continue
            s = k * d + t
            total += s
            if marked:
                # Only the returns to arcs of step d, with unbounded packing
                # amount per commodity, enter this multicut dual.
                assert s == n - d and k >= 1
                pieces = (([a, d + 1 - a] + [j, d - j] * (k - 1),
                           F(1, d * (d + 1)))
                          for a in range(1, d + 1) for j in range(d + 1))
            else:
                pieces = (([t] + [j, d - j] * k, F(1, d + 1))
                          for j in range(d + 1))
            for steps, amount in pieces:
                path = [b for b in steps if b]
                assert all(1 <= b <= d for b in path) and sum(path) == s < n
                mass[s] += amount
                for b, times in Counter(path).items():
                    counts[b] += times * amount
    B = d * (d + 1) // 2
    assert all(x == 1 for x in mass.values())
    assert all(counts[b] == F(total, B) for b in range(1, d + 1))
    # With all rotations present this is the exact load on each arc of type b.
    return F(B, total), set(mass)


def _interval_flow(q, d):
    n = q * d + 1
    B, H = d * (d + 1) // 2, n * n // 4
    E = interval(n, d)
    assert len(E) == n * d
    assert F(n*d-B, B)-q == F((q-1)*(d-1), d+1)
    wrap = {(u, v) for u, v in E if v < u}
    assert len(wrap) == B
    assert all(u < v for u, v in E - wrap)
    seam = {((u + d) % n, (v + d) % n) for u, v in wrap}
    assert seam <= E and not seam & wrap
    for blocks, reversal in ((range(q), False), ([q - 1], True)):
        flow, offsets = _cyclic_paths(n, d, blocks)
        assert offsets == set(range(n - d if reversal else 1, n))
        # The least nonnegative cyclic offset is a directed metric.
        # On a path the sum of positive steps is at least its offset.
        assert sum((v - u) % n for u, v in E) == n * B
        assert flow * n * sum(offsets) == n * B
        if reversal:
            assert flow == F(B, n * d - B)
            assert n * d * flow / (1 + flow) == B  # closed path packing
            cut = F(1)
        else:
            assert flow == F(2 * B, n * (n - 1))
            cut = F(B, H)
        if n <= 12:
            R = {(u, (u + s) % n): 1 for u in range(n) for s in offsets}
            assert sparsity(n, E, R) == cut
    rate, offsets = _cyclic_paths(n, d, [q - 1], marked=True)
    assert offsets == {n - d}
    # The least possible return offset is n-d. The lengths t/(n-d)
    # cover every forbidden path, at cost equal to this packing.
    assert min((u - v) % n for u, v in E) == n - d
    assert n * rate == F(n * B, n - d)
    if d == 1:
        assert n * rate == F(n, n - 1) and len(wrap | seam) == 2


def _chord_flow(q, n):
    L, H = n - 2, n * n // 4
    base = cycle(n)
    E = base | {(0, 2)}
    D = distances(n, E)
    assert min(1 + D[v][u] for u, v in E) == n - 1 >= q + 1
    assert sum(u == 0 for u, v in E) != sum(v == 0 for u, v in E)
    assert all(u < v for u, v in E if (u, v) != (n - 1, 0))
    if n <= 12:
        assert prime(n, E)
    K = L + F(2, n)
    assert sum(D[v][u] for u, v in base) == n * K
    a = [F(0)] + [F(n - i, n) for i in range(1, n)]
    V = set(range(n))
    terms = [({i}, a[i]) for i in range(1, n)]
    terms += [(V - {i}, K - a[i - 1]) for i in range(n)]
    check_embedding(D, K, terms)
    x = [(1 - F(-1, q) ** i) / (q + 1) for i in range(1, n)]
    S = sum(x)
    assert S == F(n - 1, q + 1) + (1 - F(-1, q) ** (n - 1)) / (q + 1)**2
    assert S > 1
    w = [F(0)] * n
    for i, z in enumerate(x, 1):
        w[(i + 1) % n] = z / S
    p = [F(0)] + [z / S for z in reversed(x)]
    saddle(n, E, q, w, p, 1 / S)
    if n <= 12:
        assert game_lp(n, E, q) == 1 / S
    # Remove the sole wrap arc. The remaining arcs are strictly increasing.
    # Every ordinary cyclic path uses it exactly when u > v.
    for reversal in (False, True):
        R = ({(v, u): 1 for u, v in E} if reversal else
             {(u, v): 1 for u in V for v in V if u != v})
        load = Counter()
        for u, v in R:
            for i in range((v - u) % n):
                load[(u + i) % n, (u + i + 1) % n] += 1
        price = sum(u > v for u, v in R)
        assert set(load) <= E and max(load.values()) == load[n - 1, 0] == price
        assert price == (n if reversal else n * (n - 1) // 2)
        cut = F(1, 2) if reversal else F(1, H)
        A = {2} if reversal else set(range(1, n // 2 + 1))
        assert sum(u in A and v not in A for u, v in E) == 1
        assert cut * sum(u in A and v not in A for u, v in R) == 1
        if n <= 12:
            assert sparsity(n, E, R) == cut


def check_interval_flow():
    for q in (2, 3, 5, 7, 11, 17):
        for d in (1, 2, 3, 4, 6):
            _interval_flow(q, d)
        for n in (q + 2, q + 3, q + 6):
            _chord_flow(q, n)
    print("interval and chorded-cycle flows, cuts, embeddings, games and cycle covers OK")


def check_ultra():
    """Min-max path recursion, random rotations and exact directional stretch."""
    def balanced(m):
        if m == 0:
            return []
        return balanced((m - 1) // 2) + [m] + balanced(m // 2)

    dp = [0]
    for m in range(1, 65):
        dp.append(m + min(dp[i] + dp[m-1-i] for i in range(m)))
        assert dp[m] == sum(j.bit_length() for j in range(1, m+1))
        assert sum(balanced(m)) == dp[m]

    for q, d in product((2, 3, 5, 8, 13), (1, 2, 4)):
        n = q*d + 1
        D = distances(n, interval(n, d))
        base = [q] + balanced(q)
        weights = [1]*n
        for j, weight in enumerate(base):
            weights[j*d] = weight if d == 1 else 1+weight
        U = [[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(1, n):
                U[i][(i+j) % n] = max(U[i][(i+j-1) % n], weights[(i+j-1) % n])
        for i in range(n):
            assert sum(U[(i+s*d) % n][(i+(s+1)*d) % n] for s in range(q)) >= dp[q]
        for i in range(n):
            for j in range(n):
                assert D[i][j] <= U[i][j]
                assert all(U[i][k] <= max(U[i][j], U[j][k]) for k in range(n))
        stretch = max(F(sum(U[i][(i+j) % n] for i in range(n)), n*D[0][j])
                      for j in range(1, n))
        assert F(q+dp[q], q+1) <= stretch <= 1 + F(d*(q+dp[q]), n)
        if d == 1:
            assert stretch == F(q+dp[q], n)
    print("  Max-triangle embeddings: 64 path optima, 15 cyclic rotations tests")


def check_prime_expansion():
    """Rational additive gap certificates on finite prime nonnormal line graphs."""
    def positive_definite(B):
        # Bareiss elimination: successive pivots are the leading principal minors.
        prior = 1
        for i in range(len(B)):
            pivot = B[i][i]
            if pivot <= 0:
                return False
            for j in range(i+1, len(B)):
                for k in range(i+1, len(B)):
                    val = B[j][k]*pivot - B[j][i]*B[i][k]
                    B[j][k], rem = divmod(val, prior)
                    assert not rem
            prior = pivot
        return True

    for q in (2, 3, 5, 8, 11):
        m = 2*q+1
        arcs = sorted(interval(m, 2))
        n = len(arcs)
        assert n == 2*m
        V = range(n)
        E = {(i, j) for i in V for j in V if arcs[i][1] == arcs[j][0]}
        D = distances(n, E)
        out = [{j for j in V if (i, j) in E} for i in V]
        inc = [{j for j in V if (j, i) in E} for i in V]
        assert all(len(s) == 2 for s in out + inc)
        assert all(D[y][x] >= q for x, y in E)
        assert any(len(out[x] & out[y]) != len(inc[x] & inc[y]) for x, y in combinations(V, 2))
        # Every pair generates the full module by adjoining outside distinguishers.
        for x, y in combinations(V, 2):
            mod, todo = {x, y}, [y]
            while todo:
                z = todo.pop()
                add = ((out[x] ^ out[z]) | (inc[x] ^ inc[z])) - mod
                mod.update(add)
                todo.extend(add)
            assert len(mod) == n
        # Verify I - (A+A^T)/4 + J/n > I/t with t a power of two.
        t = 2
        while not positive_definite([[4*n*(t-1)*(i == j) + 4*t
                                      - n*t*((i, j) in E or (j, i) in E)
                                      for j in V] for i in V]):
            t *= 2
            assert t <= 16*n*n
        r = n.bit_length()-3
        ball = 2**r-1
        assert 4*ball <= n
        total = sum(map(sum, D))
        diam = max(map(max, D))
        assert total >= n*r*(n-ball)
        assert F(total, n*n*t) <= diam
        steps, growth = 0, F(1)
        while 2*growth <= n:
            steps += 1
            growth *= 1 + F(1, 2*t)
        assert diam <= 2*steps
        for x in V:
            for j in range(diam):
                S = {y for y in V if D[x][y] <= j}
                assert t*n*sum(len(out[y]-S) for y in S) >= 2*len(S)*(n-len(S))
    print("  Prime nonnormal line graphs: 5 exact additive-gap and growth certificates")


def check_full_separation():
    """Full shortest-path examples with unequal optimal cut and SDP stretches."""
    for q in (2, 3, 5, 8):
        h, a, b = 4*q+3, 6*q+5, 3*q+2
        labels = [0]*a + [1]*b + list(range(2, h))
        n = len(labels)
        E = {(x, y) for x, i in enumerate(labels) for y, j in enumerate(labels)
             if (j-i) % h == 1}
        D = distances(n, E)
        assert a-2*b == 1
        # Same-color distance h-1, different-color h. Any single B
        # point can have distance <h to at most one point of A.
        same = F(1, a)
        ultra = same*(h-1)+(1-same)*h
        assert ultra == h-same and a*ultra == (a-1)*h+h-1
        eps = F(1, 2*a*(h+1))
        c, M = h-1+2*eps, h-1+eps
        xbar = F(h*(a*(a-1)+4*b*(b-1)), 4*a*b)
        assert h-1 < c < ultra
        assert xbar == h-1+(h+1)*eps == ((h+1)*c-(h-1)**2)/2
        # Uniform cut orbits, computed from membership and pair inclusion.
        radius = [F(h, 2)+F(h, 2*a), F(h, 2)] + [F(h+1, 2)]*(h-2)
        radius[2], radius[-1] = M-radius[1], M-radius[0]
        assert radius[0] == F(b*h, 2)*F(2, a)+F(h, a)
        assert radius[1] == F(b*h, 2)*F(1, b)
        overlap = {(0, 0): F(b*h, 2)*F(2, a*(a-1)), (0, 1): F(b*h, 2)*F(2, a*b)}
        pot = [-(h-1)*eps, F(0)] + [-(i-1)*eps for i in range(2, h)]
        free = [F(h, a), F(0)] + radius[2:]
        for i in range(2, h-1):
            z = (radius[i]+radius[i+1]-M)/2
            assert 0 <= z <= 1
            free[i] -= z
            free[i+1] -= z
            overlap[i, i+1] = z
        assert all(w >= abs(p) for w, p in zip(free, pot))
        # Squared Euclidean simplex radii and the only nonorthogonal pair.
        r, t = F(h*(a-1), 2*a), F(h*(b-1), 2*b)
        u, s = h-1-r, h-1-r-t
        assert s == F(q+1, 2*a*b) and s > 0
        norm = [r, t+s] + [r if i % 2 == 0 else u for i in range(2, h)]
        norm[-1] = u
        inner = u-F(h-1, 2)
        assert abs(inner) < u
        for x, i in enumerate(labels):
            for y, j in enumerate(labels):
                if x == y:
                    continue
                ij = min(i, j), max(i, j)
                cut = radius[i]+radius[j]-2*overlap.get(ij, 0)+pot[i]-pot[j]
                sdp = h if i == j else norm[i]+norm[j]-2*inner*(ij == (h-2, h-1))
                assert D[x][y] == ((j-i) % h or h)
                assert D[x][y] <= cut <= c*D[x][y]
                assert D[x][y] <= sdp <= (h-1)*D[x][y] and h-2 <= sdp <= h
                if (x, y) in E:
                    assert cut == c and sdp == h-1
                if ij == (0, 1):
                    assert cut-pot[i]+pot[j] == xbar
    print("  Full SDP versus cut separation: 4 exact primal and hypermetric optima")


def _blind_cyclic_inverse(diag, q, step):
    # Solve M x = 1 (step +1) or M^T x = 1 (step -1).
    m = len(diag)
    a, b = F(1), F(0)
    for j in range(m):
        c = -diag[(step * j) % m] / q
        a, b = c * a, F(1, q) + c * b
    assert abs(a) < 1
    x = [F(0)] * m
    x[0] = b / (1 - a)
    for j in range(m - 1):
        i = (step * j) % m
        x[(i + step) % m] = (1 - diag[i] * x[i]) / q
    assert all(diag[i] * x[i] + q * x[(i + step) % m] == 1 for i in range(m))
    assert min(x) > 0
    return x


def _blind_quotient(q, L, pattern):
    m = 12 * L
    special = {L * i for i in pattern}
    size = [m if i in special else 1 for i in range(m)]
    children = [cycle(a) if a > 1 else set() for a in size]
    n, E, blocks = substitute(m, cycle(m), size, children)
    assert n == 5 * m - 4 and q + 1 < m
    D = distances(n, E)
    assert all(D[x][y] + D[y][x] == m and 1 <= D[x][y] <= m - 1
               for x in range(n) for y in range(x))
    # A constant (m-1) on distinct pairs is a singleton-cut upper bound.
    reps = [B[0] for B in blocks]
    assert all(D[reps[i - 1]][reps[i]] == 1 and D[reps[i]][reps[i - 1]] == m - 1
               for i in range(m))
    hist = Counter(d for row in D for d in row)
    t = F(q + 1, m)
    diag = [t if i in special else F(1) for i in range(m)]
    x, y = (_blind_cyclic_inverse(diag, q, step) for step in (1, -1))
    S = sum(x)
    assert S == sum(y) and S > 1
    w, p = [F(0)] * n, [F(0)] * n
    for i, B in enumerate(blocks):
        for u in B:
            w[u], p[u] = x[i] / (S * size[i]), y[i] / (S * size[i])
    saddle(n, E, q, w, p, 1 / S)
    # Two actual cuts. The lower certificates use the common unweighted
    # cyclic boundary and the capacity range, or the maximal product n^2/4.
    cap = [size[i] * size[(i + 1) % m] for i in range(m)]
    C, W = sum(cap), sum(a * b for a, b in combinations(size, 2))
    assert set(cap) == {1, m} and C == 9 * m - 8
    e = cap.index(1)
    entering = cap.index(m)
    assert e != entering
    for first, length, ratio, rev in (
            (entering + 1, (e - entering) % m, F(1, m), True),
            (2 * L, 6 * L, F(4, n * n), False)):
        U = {u for k in range(length) for u in blocks[(first + k) % m]}
        out = sum(u in U and v not in U for u, v in E)
        inn = sum(u not in U and v in U for u, v in E)
        assert out == 1 and (inn == m if rev else 2 * len(U) == n)
        assert F(out, inn if rev else len(U) * (n - len(U))) == ratio

    # External commodities split independently and uniformly at every
    # intermediate block. Each bundle load divides equally among its arcs.
    for rev, bottleneck in ((True, C - 1), (False, W)):
        load = [0] * m
        for i, j in product(range(m), repeat=2):
            if i == j or (rev and i != (j + 1) % m):
                continue
            for k in range((j - i) % m):
                load[(i + k) % m] += size[i] * size[j]
        assert load == ([C - c for c in cap] if rev else [W] * m)
        assert all(F(b, c) <= bottleneck for b, c in zip(load, cap))
        assert (m - 1 if rev else m * (m - 1) // 2) <= bottleneck
        # Dual length 1 on the single arc of bundle e, 0 elsewhere.
        assert load[e] == bottleneck and cap[e] == 1

    # Five edge-disjoint cycles and an explicit topological order after
    # removing one arc from each.
    rings = [reps] + [blocks[i] for i in sorted(special)]
    used, removed = set(), {(reps[e], reps[(e + 1) % m])}
    for R in rings:
        edges = {(R[j - 1], R[j]) for j in range(m)}
        assert len(edges) == m and edges <= E and not (edges & used)
        used.update(edges)
    removed.update((R[-1], R[0]) for R in rings[1:])
    order = [u for k in range(m) for u in blocks[(e + 1 + k) % m]]
    pos = {u: i for i, u in enumerate(order)}
    assert len(removed) == len(rings) == 5 and removed <= used
    assert all(pos[u] < pos[v] for u, v in E - removed)
    return S, hist, C, W


def check_blindness():
    A, B = (0, 1, 4, 6), (0, 1, 3, 7)
    for T in (A, B):
        assert sorted(min(j - i, 12 - j + i) for i, j in combinations(T, 2)) == list(range(1, 7))
    for q in (2, 5, 11, 23, 31):
        L = max(2, (q + 1) // 12 + 1)
        m = 12 * L
        sa, *ia = _blind_quotient(q, L, A)
        sb, *ib = _blind_quotient(q, L, B)
        assert ia == ib
        s, t = F(-1, q), F(q + 1, m)
        z = s ** L
        diff = ((t - 1) ** 3 * s * z ** 3 * (1 - z) * (1 - z ** 2) * (t * z ** 3 - 1)
                / (q * (1 - s) ** 2 * (1 - s ** m * t ** 4)))
        assert sa - sb == diff != 0


def check_substitution():
    for q in (2, 3, 5, 8):
        g = q+1
        for r in (1, 2, g, g+1, g+3):
            n, E, blocks = substitute(g, cycle(g), [r]*g, [set()]*g)
            D = distances(n, E)
            w = [F(1, n)]*n
            saddle(n, E, q, w, w, F(1+q*r, n))
            for i, j in product(range(g), repeat=2):
                for u, v in product(blocks[i], blocks[j]):
                    assert D[u][v] == (0 if u == v else ((j-i) % g or g))
            for R in (F(1), F(3, 2), F(q), F(g)):
                b = min(R, g)
                lower = F(r-1, r)*b
                K = max(min(R, q), lower)
                assert b*r*F(1, r)*(1-F(1, r)) == lower
                # Negative type on two uniform layer laws and a cycle price.
                assert lower + (K-lower) == K and K >= min(R, q)
                assert all(min(R, d) <= (b if d == g else K) <= K*min(R, d)
                           for d in range(1, g+1))
            if r > 2:
                assert F(g, 2) < F(g*(r-1), r)
            if n <= 10:
                R = {(j, i): 1 for i, j in E}
                assert sparsity(n, E, R) == 1
                R = {(i, j): 1 for i in range(n) for j in range(n) if i != j}
                opt = min(F(sum(k[i]*(r-k[(i+1) % g]) for i in range(g)),
                            sum(k)*(n-sum(k)))
                          for k in product(range(r+1), repeat=g) if 0 < sum(k) < n)
                assert sparsity(n, E, R) == opt
        # Nontransitive child with a reachable path longer than the outside shortcut.
        sizes = [g+3] + [1]*q
        path = {(i, i+1) for i in range(g+2)}
        n, E, _ = substitute(g, cycle(g), sizes, [path] + [set()]*q)
        D = distances(n, E)
        assert all(D[i][j] == (min(g, j-i) if i <= j else g)
                   for i, j in product(range(g+3), repeat=2))
    print("Substitution, capped child distances, orbit prices and integral cuts OK")


def check_return(n, E, q, a, p, routing, tight):
    """One source at a time. Certify the cut potential and the paid path loads."""
    D = distances(n, E, a)
    assert sum(p) == 1 and min(p) >= 0
    assert all(D[i][j]+D[j][i] >= q+1 for i, j in combinations(range(n), 2))
    # Superpose the root routings at a nonuniform positive input.
    w = [F(2*(z+1), n*(n+1)) for z in range(n)]
    shared = [F(0)]*n
    for y in range(n):
        incoming = {x for x in range(n) if (x, y) in E}
        target = sum(p[i] for i in incoming)
        length = min(D[y][i] for i in incoming)
        assert length+a[y] >= q+1
        # Split-network distances to entrances and exits. Threshold cuts
        # S_j = {u : f(u) < j} realize (f(v)-f(u))_+.
        out = [min(length, d) for d in D[y]]
        ent = [out[z]-a[z] if z != y and D[y][z] <= length else out[z] for z in range(n)]
        assert min(ent) >= 0 and all(0 <= out[z]-ent[z] <= a[z] for z in range(n))
        assert all(ent[v] <= out[u] for u, v in E if v != y)
        assert all(out[x] == length for x in incoming) and out[y] == 0
        assert all(sum(u < j <= v for j in range(1, length+1)) == max(0, v-u)
                   for u, v in product(set(out+ent), repeat=2))
        if n <= 10 and target:
            # Eliminate the infinite transit arcs. A removed gate set is
            # charged against all demands made inaccessible by its removal.
            ratios = []
            paid = [z for z in range(n) if a[z] and z != y]
            for bits in range(1, 1 << len(paid)):
                removed = {z for j, z in enumerate(paid) if bits >> j & 1}
                reach = {y}
                while True:
                    more = {v for u, v in E if u in reach} - removed - reach
                    if not more:
                        break
                    reach.update(more)
                missed = sum(p[x] for x in incoming-reach)
                if missed:
                    ratios.append(sum(p[x] for x in removed)/missed)
            assert min(ratios) == 1
        loads, delivery = Counter(), Counter()
        excess = 0
        for P, f in routing(y):
            assert f > 0 and P[0] == y and P[-1] in incoming and len(P) == len(set(P))
            assert all(e in E for e in zip(P, P[1:]))
            delivery[P[-1]] += f
            cost = sum(a[z] for z in P[1:])
            assert cost >= length
            excess += f*(cost-length)
            for z in P[1:]:
                loads[z] += f
                shared[z] += w[y]*f
        assert all(delivery[x] == p[x] for x in incoming)
        assert all(a[z]*loads[z] <= p[z] for z in range(n))
        unused = sum(p[z]-a[z]*loads[z] for z in range(n) if z != y)
        slack = 1-p[y]-q*target
        assert slack == unused+excess+(length-q)*target >= 0
        if tight:
            assert slack == 0 and length == q and min(a) == 1
            assert all(D[y][z]+D[z][y] == q+1 for z in range(n) if z != y)
            assert all(sum(p[z] for z in range(n) if D[y][z] == j) == target
                       for j in range(1, q+1))
    assert all(a[z]*shared[z] <= p[z]*(1-w[z]) for z in range(n))
    score = sum(x*y for x, y in zip(p, w)) + q*sum(p[x]*w[y] for x, y in E)
    assert score <= 1
    if tight:
        assert score == 1
        saddle(n, E, q, p, p, F(1))


def check_ch():
    for q in (2, 3, 5, 7, 11):
        for d in (1, 2, 5):
            n = q*d+1
            E = interval(n, d)
            D = distances(n, E)
            assert all(D[0][j] == (j+d-1)//d for j in range(n))
            assert all(D[0][j]+D[j][0] == q+1 for j in range(1, n))
            assert all(D[u][v] == D[0][(v-u) % n] for u, v in product(range(n), repeat=2))
            assert all(D[0][(i+j) % n] <= D[0][i]+D[0][j] for i, j in product(range(n), repeat=2))
            check_embedding(D, q, [({i}, q) for i in range(n)])

            def paths(y):
                for t in range(1, d+1):
                    yield [y]+[(y+t+j*d) % n for j in range(q)], F(1, n)
            check_return(n, E, q, [1]*n, [F(1, n)]*n, paths, True)
        # A proper weighted discount and a common law on the B side.
        m = 2*q+1
        n = 2*m
        E = {(i, m+i) for i in range(m)} | {(i, m+(i+1) % m) for i in range(m)}
        E.update((m+i, (i+1) % m) for i in range(m))
        assert len({frozenset(v for u, v in E if i == u) for i in range(n)}) == n
        if q <= 5:
            assert prime(n, E)

        def rim(y):
            if y < m:
                path = [x for j in range(m) for x in ((y+j) % m, m+(y+j) % m)]
                yield path, F(1, m)
        check_return(n, E, q, [0]*m+[1]*m, [F(0)]*m+[F(1, m)]*m, rim, False)
        w = [F(k, (3*q-2)*m) for k in (2*q-1, q-1) for _ in range(m)]
        saddle(n, E, q, w, w[::-1], F(2*q*q-1, m*(3*q-2)))
        if q <= 5:
            assert game_lp(n, E, q) == F(2*q*q-1, m*(3*q-2))
        # Unit charges would force 2*p(A) <= p(A) by the outgoing gate cuts.
        assert all(sum(x == i and y >= m for x, y in E) == 2 and
                   sum(y == i and x >= m for x, y in E) == 1 for i in range(m))
        # FAS suffix test on the chorded graph, where uniform averaging fails.
        n = q+2
        E = cycle(n) | {(0, 2)}
        assert 1+2*q > n
        D = distances(n, E)
        selected = {0}
        for i in range(1, q+1):
            z = next(x for x in range(n) if D[x][0] >= i and
                     all(D[v][0] < i for u, v in E if u == x))
            assert D[z][0] == i
            selected.add(z)
        assert len(selected) == q+1
        assert all(sum(u in selected and v == j for u, v in E) <= 1 for j in range(n))
    print("Rooted cut prices, reversal routings, equality layers and prime CH witnesses OK")


def check_feedback():
    for q, t in product((2, 5, 9), (3, 4, 7)):
        n = 2*t
        private = {(2*i, 2*i+1) for i in range(t)}
        E = set(private)
        link = {}
        for i, j in product(range(t), repeat=2):
            if i != j:
                path = [2*i+1]+list(range(n, n+q))+[2*j]
                n += q
                link[i, j] = list(zip(path, path[1:]))
                E.update(link[i, j])
        D = distances(n, E)
        assert min(D[v][u]+1 for u, v in E) == 2*(q+2)
        load = Counter()
        for i, j in combinations(range(t), 2):
            edges = link[i, j]+link[j, i]+[(2*i, 2*i+1), (2*j, 2*j+1)]
            assert len(set(edges)) == 2*(q+2)
            for e in edges:
                load[e] += F(1, t-1)
        assert max(load.values()) == 1 and min(load[e] for e in private) == 1
        assert F(comb(t, 2), t-1) == F(t, 2)
        assert min(t-k+comb(k, 2) for k in range(t+1)) == t-1
        assert len({v for _, v in link[0, 1]}) == q+1
        assert all(sum(x == u for x, _ in E) == 1 for u, v in link[0, 1][1:])
        # The first tail is a branching y_i. Select only forced singleton rows.
        rows = {u for u, v in link[0, 1][1:]} | {0}
        assert len(rows) == q+1 and len({v for u, v in E if u in rows}) == q+1
    for q in (2, 3, 5):
        n = q+1
        E = cycle(n)
        for raw in product((1, 2), repeat=n):
            w = [F(v, sum(raw)) for v in raw]
            score = min(w[i]+q*w[j] for i, j in E)
            tau = min(w[i]*w[j] for i, j in E)
            assert score**2 <= sum(x*x for x in w)+2*q*q*tau
        # A one-way ramp on a DAG realizes the exact global membership test.
        H = check_embedding([[n*max(i-j, 0) for j in range(n)] for i in range(n)],
                            1, [(set(range(j, n)), n) for j in range(1, n)])
        assert all(H[i][j] == 0 and H[j][i] >= n for i, j in combinations(range(n), 2))
    print("Feedback integrality, weighted order inequality and acyclic cut test OK")


def check_hypermetric_facet():
    # Augment cut coordinates to (s_i, s_i*s_j). The full-set row spans
    # the one-dimensional kernel of projection to (s_i-s_i*s_j)_{i != j}.
    for b, zeros in ((2, 0), (3, 2), (8, 9)):
        a = 2*b+1
        n = a+b+zeros
        V, A, B, Z = range(n), range(a), range(a, a+b), range(a+b, n)
        beta = [1]*a+[-2]*b+[0]*zeros
        pairs = {xy: j+n for j, xy in enumerate(combinations(V, 2))}

        def tight_rows():
            for i in (*A, *Z):
                yield (i,)
            for z in Z:
                for i in range(z):
                    if i not in B:
                        yield (i, z)
                for k in B:
                    yield (0, 1, k, z)
            for k in B:
                for i, j in combinations(A, 2):
                    yield (i, j, k)
                for l in A:
                    # Compare several pairs for each l, enough to identify
                    # all other entries in the column. The rank checks this.
                    others = [i for i in A if i != l]
                    for j in others[1:]:
                        yield (others[0], j, l, k)
                    yield (others[1], others[2], l, k)
            for i, j in combinations(B, 2):
                yield (0, 1, 2, 3, i, j)
            yield tuple(V)

        # Sparse elimination over F_101 certifies a nonzero integer minor.
        # The integer hypermetric bounds the rational rank from above.
        pivots = {}
        for S in tight_rows():
            assert sum(beta[i] for i in S) in (0, 1)
            row = {i: 1 for i in S}
            row.update({pairs[e]: 1 for e in combinations(sorted(S), 2)})
            while row:
                j = min(row)
                if j not in pivots:
                    inv = pow(row[j], -1, 101)
                    pivots[j] = {i: u*inv % 101 for i, u in row.items()}
                    break
                t = row[j]
                for i, u in pivots[j].items():
                    v = (row.get(i, 0)-t*u) % 101
                    if v:
                        row[i] = v
                    else:
                        row.pop(i, None)
        assert len(pivots) == n+len(pairs)-1
        assert all(v*(1-v) <= 0 for v in range(-2*b, a+1))
    print("Supporting hypermetric: exact facet ranks on 7, 12 and 34 vertices OK")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_small_lp()
    check_substitution()
    check_interval_flow()
    check_feedback()
    check_ultra()
    check_prime_expansion()
    check_full_separation()
    check_hypermetric_facet()
    check_ch()
    check_blindness()
    print("Simultaneous blindness: 5 exact pairs of lifted rational saddles OK")
    print("DATG 42: all exact checks passed")


if __name__ == "__main__":
    main()
