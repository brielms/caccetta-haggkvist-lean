#!/usr/bin/env python3
"""Exact finite checks for DATG 56. Run without -O."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def interval(q, d=1):
    n = q*d + 1
    return [{(i+s) % n for s in range(1, d+1)} for i in range(n)]


def distance(a):
    n = len(a)
    D = []
    for i in range(n):
        r = [10*n]*n
        r[i] = 0
        queue = [i]
        for x in queue:
            for y in a[x]:
                if r[y] > r[x]+1:
                    r[y] = r[x]+1
                    queue.append(y)
        D.append(r)
    return D


def girth(a, D):
    return min(1+D[j][i] for i, row in enumerate(a) for j in row)


def round_trip(D):
    return [[x+y for x, y in zip(row, col)] for row, col in zip(D, zip(*D))]


def products(D, w):
    return [[row[w]+D[w][j]-x for j, x in enumerate(row)] for row in D]


def defect(T):
    return max(min(t, u)-v for row in T for j, t in enumerate(row)
               for u, v in zip(T[j], row))


def delta2(D):
    return max(defect(products(D, w)) for w in range(len(D)))


def sym_check(D):
    R = round_trip(D)
    best = 0
    for a, b, c, d in combinations(range(len(D)), 4):
        _, y, z = sorted((R[a][b]+R[c][d], R[a][c]+R[b][d], R[a][d]+R[b][c]))
        best = max(best, z-y)
    assert best == delta2(R)
    return best


def join(base, cells):
    off = [0]
    for block in cells:
        off.append(off[-1]+len(block))
    blocks = [list(range(i, j)) for i, j in zip(off, off[1:])]
    a = []
    for i, block in enumerate(cells):
        outside = {v for j in base[i] for v in blocks[j]}
        a.extend({off[i]+v for v in row} | outside for row in block)
    return a, blocks


def compressed(B, C):
    ans = 0
    diam = [max(map(max, c)) for c in C]
    for h, local in enumerate(C):
        outer = [j for j in range(len(B)) if j != h]
        P = products(B, h)
        for w in range(len(local)):
            T = [row + [local[u][w]]*len(outer)
                 for u, row in enumerate(products(local, w))]
            T.extend(local[w] + [P[i][j] for j in outer] for i in outer)
            ans = max(ans, defect(T))
            for u, i in enumerate(outer, len(local)):
                ans = max(ans, max(min(T[u][v], T[v][u])-P[i][i]+diam[i]
                                   for v in range(len(T)) if v != u))
    for c in C:
        ans = max(ans, max(r[k]-max(x, y) for r in c for j, x in enumerate(r)
                           for k, y in enumerate(c[j])))
    return ans


def bits(row):
    return sum(1 << i for i in row)


def ball_sets(D, radii):
    return {bits(j for j, x in enumerate(row) if x <= r)
            for r in radii for M in (D, list(zip(*D))) for row in M}


def walls(family, n):
    full = (1 << n)-1
    return sorted({min(b, full ^ b) for b in family} - {0})


def crossings(W, n):
    full = (1 << n)-1
    return [{j for j, b in enumerate(W)
             if (a & b) and (a & ~b) and (b & ~a) and (full ^ (a | b))}
            for a in W]


def clique_hist(G):
    hist = Counter()

    def grow(P, k):
        hist[k] += 1
        while P:
            v = P.pop()
            grow(P & G[v], k+1)

    grow(set(range(len(G))), 0)
    return hist


def dual_cubes(W, n):
    # Enumerate consistent orientations, then simultaneous flips.
    full = (1 << n)-1
    U = set()

    def extend(sides, mask):
        i = len(sides)
        if i == len(W):
            U.add(mask)
            return
        for k, b in enumerate((W[i], full ^ W[i])):
            if all(b & c for c in sides):
                extend(sides + [b], mask | (k << i))

    extend([], 0)
    dim = 0
    for u in U:
        flips = [i for i in range(len(W)) if u ^ (1 << i) in U]
        for k in range(dim+1, len(flips)+1):
            if not any(all(u ^ bits(sub) in U for s in range(2, k+1)
                           for sub in combinations(t, s)) for t in combinations(flips, k)):
                break
            dim = k
        if len(U) <= 80:
            for v, w in combinations(U, 2):
                assert ((u & v) | (v & w) | (w & u)) in U
    assert dim == max(clique_hist(crossings(W, n)))
    return dim


def helly(F, n):
    # Grow irredundant complement covers, tracking all private points.
    full = (1 << n)-1
    covers = sorted({full ^ b for b in F} - {0})
    if all(1 << i in covers for i in range(n)):
        return n  # sharp via the co-singletons and distinct private points
    buckets = [[c for c in covers if c & (1 << i)] for i in range(n)]
    seen = set()
    ans = 0

    def visit(active, private, rest):
        nonlocal ans
        if not rest:
            ans = max(ans, len(active))
            return
        point = (rest & -rest).bit_length()-1
        for c in buckets[point]:
            key = active | {c}
            if key in seen:
                continue
            seen.add(key)
            old = [p & ~c for p in private]
            if all(old):
                visit(key, old + [rest & c], rest & ~c)

    visit(frozenset(), [], full)
    return ans


def helly_coeff(F, n):
    # Inclusion-exclusion polynomial indexed by private witnesses.
    full = (1 << n)-1
    coeff = Counter()
    for P in range(1, full+1):
        C = [full ^ x for x in F if (P & ~x).bit_count() == 1]
        Z = full ^ P
        while True:
            counts = Counter(P & b for b in C if not b & Z)
            if len(counts) == P.bit_count():
                val = (-1)**Z.bit_count()
                for count in counts.values():
                    val *= count
                coeff[P.bit_count()] += val
            if not Z:
                break
            Z = (Z-1) & ~P
    assert min(coeff.values()) >= 0
    return max(k for k, v in coeff.items() if v)


def check_underlying(a, q, d):
    n = len(a)
    G = [u | v for u, v in zip(a, converse(a))]
    D = distance(G)
    V = range(n)
    cycle = [i*d for i in range(q+1)]
    assert all(D[x][y] == min(abs(i-j), q+1-abs(i-j))
               for i, x in enumerate(cycle) for j, y in enumerate(cycle))
    I = [[{z for z in V if D[x][z]+D[z][y] == D[x][y]} for y in V] for x in V]
    counts = {len(I[x][y] & I[x][z] & I[y][z]) for x, y, z in combinations(V, 3)}
    assert (0 not in counts) == (counts == {1}) == (d == 1 and n == 4)
    weak = True
    for x in V:
        for u, v in combinations(V, 2):
            r = D[x][u]
            common = G[u] & G[v]
            if r != D[x][v] or any(D[x][z] == r-1 for z in common):
                continue
            if v in G[u] or (D[u][v] == 2 and any(D[x][z] == r+1 for z in common)):
                weak = False
    assert weak == (n <= 3*d+1)
    if n <= 10:
        assert (helly(ball_sets(D, range(n)), n) <= 2) == (n == 2*d+1)


def check_intervals():
    count = 0
    for q, d in product(range(2, 9), range(1, 5)):
        a = interval(q, d)
        n = len(a)
        D = distance(a)
        assert girth(a, D) == q+1
        assert all(D[i][j] == ((j-i) % n+d-1)//d for i, j in product(range(n), repeat=2))
        assert all(len(row) == d for row in a+converse(a))
        assert defect(products(D, 0)) == int(d > 1)
        if n <= 16:
            assert delta2(D) == int(d > 1) and sym_check(D) == 0
        for i, j in product(range(1, n), repeat=2):
            x, y = (i-1) % d, (j-1) % d
            assert D[i][0]+D[0][j]-D[i][j] == (q+1-(y > x) if i <= j else int(y < x))
        check_underlying(a, q, d)
        C = list(range(0, n, d))
        for x, y, z in combinations(C, 3):
            assert not any(D[x][t]+D[t][y] == D[x][y] and D[y][t]+D[t][z] == D[y][z]
                           and D[z][t]+D[t][x] == D[z][x] for t in range(n))
        for r in range(q):
            short = min(r*d+1, n-r*d-1)
            H = crossings(walls(ball_sets(D, [r]), n), n)
            assert len(H) == (short if 2*short == n else n)
            assert all(len(row) == (short-1 if 2*short == n else 2*(short-1)) for row in H)
            if n <= 15:
                assert max(clique_hist(H)) == short
        assert max(clique_hist(crossings(walls(map(bits, a), n), n))) == d
        W = walls(ball_sets(D, [1]), n)
        r = min(d, n-d-2)
        H = crossings(W, n)
        degree = r if n == 2*(r+1) else 2*r
        assert len(W) == (n//2 if n == 2*(r+1) else n) and all(len(row) == degree for row in H)
        assert max(clique_hist(H)) == r+1
        if n <= 10:
            assert dual_cubes(W, n) == r+1
        if (q+1) % 2 == 0:
            half = (q+1)//2
            vertices = [bits(range(i)) for i in range(half)]
            vertices += [v ^ ((1 << half)-1) for v in vertices]
            assert all((x ^ y).bit_count() == min(abs(i-j), q+1-abs(i-j))
                       for i, x in enumerate(vertices) for j, y in enumerate(vertices))
            patterns = [bits(i for i, x in enumerate(vertices) if (x >> j) & 1)
                        for j in range(half)]
            assert max(clique_hist(crossings(patterns, q+1))) == half
        for R in range(1, q):
            t = (q-R)*d
            k = 2*n//(t+1)
            starts = [i*n//k for i in range(k)]
            cover = [bits((s+j) % n for j in range(t)) for s in starts]
            assert helly({((1 << n)-1) ^ c for c in cover}, n) == k
            if n <= 10:
                assert helly(ball_sets(D, [R]), n) == k
                assert helly(ball_sets(D, range(R+1)), n) == k
        if n <= 10:
            tagged = [(b, r) for r in range(1, q) for b in ball_sets(D, [r])]
            pair_max = 0
            for (b, r), (c, s), (e, t) in combinations(tagged, 3):
                if b & c and b & e and c & e and not b & c & e:
                    assert r+s+t > q
                    if max(r+s, s+t, t+r) <= q:
                        pair_max = 3
            assert pair_max == 3
        count += 1
    print("Intervals, four-point defects, underlying graphs, walls and Helly numbers", count)


def blind_pair(q):
    """The first g vertices are the cycle, followed by a and b."""
    g = q + 1
    graph = [{(i + 1) % g} for i in range(g)] + [{0, 1, g + 1}, {0, 1}]
    graph[g - 1].add(g)
    return graph


def converse(graph):
    rev = [set() for _ in graph]
    for tail, row in enumerate(graph):
        for head in row:
            rev[head].add(tail)
    return rev


def strong_distance(graph, q):
    dist = distance(graph)
    assert max(map(max, dist)) < len(graph) and girth(graph, dist) == q + 1
    return dist


def check_prime(graph):
    """Close every seed pair under outside distinguishers of the two arc bits."""
    out = [sum(1 << j for j in row) for row in graph]
    inc = [sum(1 << j for j in row) for row in converse(graph)]
    full = (1 << len(graph)) - 1
    for i in range(len(graph)):
        diff = [(out[i] ^ x) | (inc[i] ^ y) for x, y in zip(out, inc)]
        for j in range(i):
            seen = (1 << i) | (1 << j)
            need = diff[j] & ~seen
            while need:
                seen |= need
                if seen == full:
                    break
                extra = 0
                while need:
                    bit = need & -need
                    need ^= bit
                    extra |= diff[bit.bit_length() - 1]
                need = extra & ~seen
            assert seen == full


def scores(graph, q, mass):
    return [mass[i] + q * sum(mass[j] for j in row) for i, row in enumerate(graph)]


def check_saddles(q):
    graph = blind_pair(q)
    rev = converse(graph)
    g = q + 1
    d = strong_distance(graph, q)
    assert strong_distance(rev, q) == [list(col) for col in zip(*d)]
    check_prime(graph)
    assert 2 in set(map(len, graph)) and set(map(len, rev)) == {1, 3}
    centers = [1] * g + [0] * 2
    assert min(scores(graph, q, centers)) == max(scores(rev, q, centers)) == g
    r = [Fraction(0)]
    for j in range(1, g + 1):
        r.append((1 - r[-1]) / q)
        assert r[j] == (1 - Fraction(-1, q) ** j) / g
    total = sum(r)
    assert total == 1 + (1 - Fraction(-1, q) ** g) / (g * g) > 1
    x = [0, *reversed(r[2:]), r[1], 0]
    p = [0, *r[:g - 1], r[g - 1], r[g]]
    assert sum(x) == sum(p) == total
    rows, loads = scores(rev, q, x), scores(graph, q, p)
    assert min(rows) == max(loads) == 1
    assert rows[2:] == [1] * g
    assert loads == [0] + [1] * g + [r[g]]


def check_smaller(q):
    """All possible attachments to a shortest g-cycle at order g+1."""
    g = q + 1
    choices = [set(t) for k in (1, 2) for t in combinations(range(g), k)]
    for incoming in choices:
        for outgoing in choices:
            if any((j - i) % g not in (1, 2) for i in incoming for j in outgoing):
                continue
            graph = [{(i + 1) % g} for i in range(g)] + [outgoing]
            for i in incoming:
                graph[i].add(g)
            if len(incoming) == len(outgoing) == 1:
                perm = [(sum(incoming) + sum(outgoing) - i) % g for i in range(g)] + [g]
            else:
                assert min(len(incoming), len(outgoing)) == 1
                h = (sum(incoming) + 1 if len(incoming) == 1 else sum(outgoing) - 1) % g
                perm = [(2 * h - i) % g for i in range(g)] + [g]
                perm[h], perm[g] = g, h
            assert sorted(perm) == list(range(g + 1))
            assert all(perm[i] in graph[perm[j]] for i, row in enumerate(graph) for j in row)


def contact_strips(graph, q, f, h):
    """The second potential is constant q. Check contacts and their strips."""
    dist = strong_distance(graph, q)
    contacts = []
    for i, row in enumerate(dist):
        assert max(row) == f[i] + q
        contacts.append({j for j, d in enumerate(row) if d == f[i] + q})
    assert set.union(*contacts) == set(range(len(graph)))
    strips = []
    for i in range(h):
        strip = {z for z, row in enumerate(dist) if z != i and
                 all(row[y] >= dist[i][y] - 1 for y in contacts[i])}
        assert graph[i] <= strip
        strips.append(strip)
    return dist, strips


def check_clone(q, d):
    n = q * d + 1
    old = [{(i + j) % n for j in range(1, d + 1)} for i in range(n)]
    dist, strips = contact_strips(old, q, [0] * n, n)
    assert strips == old
    assert scores(old, q, [1] * n) == [n] * n
    assert scores(converse(old), q, [1] * n) == [n] * n
    graph = [row | ({n} if 0 in row else set()) for row in old] + [old[0] - {2}]
    check_prime(graph)
    extended, strips = contact_strips(graph, q, [1] + [0] * (n - 1) + [1], n)
    for i in range(n):
        assert extended[i][:n] == dist[i]
        assert extended[i][n] == (dist[i][0] if i else q + 1)
        assert extended[n][i] == (q + 1 if i == 0 else 2 if i == 2 else dist[0][i])
    assert strips == graph[:n]
    assert [sum(j in strip for strip in strips) for j in range(n + 1)] == [d] * (n + 1)
    assert (q + 1) * d - 1 > n + 1
    assert sorted(map(len, graph))[:2] == [d - 1, d]
    rev = converse(graph)
    assert max(scores(rev, q, [1] * (n + 1))) > n + 1
    supported = [1] * n + [0]
    assert scores(rev, q, supported) == [n] * n + [n - 1]
    # At equality the old n rows must bind. Their matrix is I modulo q,
    # so its determinant is 1 modulo q and the displayed equalizer is unique.
    assert all((int(i == j) + q * int(j in row)) % q == int(i == j)
               for i, row in enumerate(old) for j in range(n))
    assert scores(graph, q, supported) == [n] * n + [q * (d - 1)]
    assert q * (d - 1) < n


def check_nested(q, ell):
    g, m = q + 1, 2 * ell + 1
    n = g * m
    graph = []
    for i in range(g):
        base = ((i + 1) % g) * m
        graph.extend(set(range(base, base + min(m, j + ell))) for j in range(1, m + 1))
    strong_distance(graph, q)
    check_prime(graph)
    assert not core(crossings(list(map(bits, graph)), n))
    heads = set(range(0, n, m))
    assert all(len(row & heads) == 1 and len(row) == max(row) - min(row) + 1
               for row in graph)
    assert sum(len(graph[i]) for i in heads) == len(set.union(*(graph[i] for i in heads)))
    rev = converse(graph)
    assert max(scores(rev, q, [1] * n)) == 1 + q * m < n
    for edges in (graph, rev):
        masks = [sum(1 << j for j in row) for row in edges]
        for removed in combinations(range(n), ell - 1):
            live = ((1 << n) - 1) ^ sum(1 << i for i in removed)
            seen = todo = live & -live
            while todo:
                bit = todo & -todo
                todo ^= bit
                fresh = masks[bit.bit_length() - 1] & live & ~seen
                seen |= fresh
                todo |= fresh
            assert seen == live


def check_blind():
    for q in (2, 3, 4, 5, 7, 9):
        check_saddles(q)
        check_smaller(q)
        for d in (4, 5, 7):
            check_clone(q, d)
    for q, ell in ((2, 2), (4, 2), (7, 2), (2, 3), (5, 3), (2, 4)):
        check_nested(q, ell)
    print("Blindness: 6 prime reversal pairs, 18 Isbell separations, 6 nested families")


def check_faces():
    """Compute the original Isbell face complexes, including all pins."""

    def complex_of(dist):
        n = len(dist)
        cols = tuple(zip(*dist))
        bits = [[1 << (n*i+j) for j in range(n)] for i in range(n)]
        pins = [1 << (n*n+i) for i in range(2*n)]
        incidence = [sum(row) for row in bits] + [sum(col) for col in zip(*bits)]
        cover = [a | b for a, b in zip(incidence, pins)]
        pred = [[j for j in range(i) if dist[j][i] == 1] for i in range(n)]
        succ = [[j for j in range(i) if dist[i][j] == 1] for i in range(n)]
        bounds = [max(r) for r in dist]
        f = [0]*n
        seeds = set()
        is_interval = all(sum(x == 1 for x in row) == sum(x == 1 for x in dist[0])
                          for row in dist) and all(row == dist[0][-i:] + dist[0][:-i]
                                                    for i, row in enumerate(dist))

        def visit(i):
            if i < n:
                lo = max([0] + [f[j]-1 for j in pred[i]])
                hi = min([bounds[i]] + [f[j]+1 for j in succ[i]])
                for f[i] in range(lo, hi+1):
                    visit(i+1)
                return
            g = [max(0, max(a-x for a, x in zip(col, f))) for col in cols]
            if is_interval:
                d = dist[0].count(1)
                q = max(dist[0])
                windows = [[(j+u) % n for u in range(1, d+1)] for j in range(n)]
                recovered = [max(0, max(a-y for a, y in zip(r, g))) for r in dist]
                run_profile = [max(min(f[u] for u in win) for win in windows if i in win)
                               for i in range(n)]
                assert (recovered == f) == (run_profile == f)
                if recovered == f:
                    assert g == [q-min(f[u] for u in win) for win in windows]
            mask = 0
            for u, row in enumerate(dist):
                active = sum(bits[u][v] for v, a in enumerate(row) if f[u]+g[v] == a)
                if f[u] and not active:
                    return
                mask |= active
            seeds.add(mask | sum(p for p, x in zip(pins, f+g) if x == 0))

        visit(0)
        def dimension(mask):
            # Ground all zero coordinates. Each remaining component shifts freely.
            labels = list(range(2*n+1))
            while mask:
                bit = mask & -mask
                mask ^= bit
                k = bit.bit_length()-1
                a, b = (k//n, n+k%n) if k < n*n else (k-n*n, 2*n)
                x, y = labels[a], labels[b]
                if x != y:
                    labels = [x if z == y else z for z in labels]
            return len(set(labels))-1

        seeds = {t for t in seeds if dimension(t) == 0}
        faces = set()
        for t in seeds:
            common = {s & t for s in faces}
            faces.update(u for u in common if all(u & m for m in cover))
            faces.add(t)

        dims = {t: dimension(t) for t in faces}
        assert all(t in seeds for t, k in dims.items() if k == 0)
        hist = Counter(dims.values())
        assert sum((-1)**k*c for k, c in hist.items()) == 1
        maximal = []
        for t in sorted(faces, key=int.bit_count):
            if not any(t & s == s for s in maximal):
                maximal.append(t)
        return dims, maximal, tuple(hist[k] for k in range(max(hist)+1))

    def interval(q, d):
        n = q*d+1
        return [[((j-i) % n+d-1)//d for j in range(n)] for i in range(n)]

    profiles = {}
    for q, d in [(2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (2, 3)]:
        n = q*d+1
        dims, tops, vector = complex_of(interval(q, d))
        profiles[q, d] = vector
        expected = {n: 1} if d == 1 else {
            n-r*(d-1): n*comb(n-r*(d+1)+2*r-1, 2*r-1)//r
            for r in range(1, n//(d+1)+1)}
        assert Counter(dims[t] for t in tops) == expected
        windows = [tuple((j+a) % n for a in range(1, d+1)) for j in range(n)]
        if d == 1:
            assert tops == [sum(1 << (n*w[0]+j) for j, w in enumerate(windows))]
            continue
        patterns = set()
        for r in range(1, n//(d+1)+1):
            for valleys in combinations(range(n), r):
                ends = valleys[1:] + (valleys[0]+n,)
                choices = [range(v+1, u-d+1) for v, u in zip(valleys, ends)]
                for starts in product(*choices):
                    # Strict slopes, a common high plateau and low valleys.
                    rank = [0]*n
                    for v, h, u in zip(valleys, starts, ends):
                        for i in range(v+1, u):
                            rank[i % n] = i-v if i < h else (u-i if i >= h+d else n)
                    mask = 0
                    for j, w in enumerate(windows):
                        low = min(rank[i] for i in w)
                        mask |= sum(1 << (n*i+j) for i in w if rank[i] == low)
                    patterns.add(mask)
        assert set(tops) == patterns
    assert profiles[2, 2] == (37, 126, 155, 80, 15)
    assert profiles[3, 2] == (191, 946, 1876, 1911, 1057, 301, 35)

    joins = {}
    for sizes in [(2, 2, 1), (2, 1, 1, 1), (2, 2, 2), (3, 1, 1),
                  (3, 1, 1, 1), (2, 1, 2, 1), (3, 2, 2), (2, 2, 2, 2)]:
        m = len(sizes)
        phase = [i for i, s in enumerate(sizes) for _ in range(s)]
        n = len(phase)
        cells = [tuple(i for i in range(n) if phase[i] == a) for a in range(m)]
        dist = [[0 if i == j else ((b-a) % m or m) for j, b in enumerate(phase)]
                for i, a in enumerate(phase)]
        dims, tops, vector = complex_of(dist)
        joins[sizes] = vector
        dim = m + sum(sizes[i-1] > 1 and sizes[i] > 1 for i in range(m))
        assert {dims[t] for t in tops} == {dim}
        patterns = set()
        for labels in product(*cells):
            edges = {(x, y) for a, cell in enumerate(cells) for x in cell for y in cell
                     if x != y and labels[a] in (x, y)}
            for row in (False, True):
                mixed = [i for i in range(m) if min(sizes[i], sizes[i-1]) == 1
                         and sizes[i] != sizes[i-1] and (sizes[i] == 1) == row]
                for choice in range(1 << len(mixed)):
                    pinned = {i for k, i in enumerate(mixed) if choice >> k & 1}
                    long = {(labels[i], labels[i-1]) for i in range(m)
                            if min(sizes[i-1], sizes[i]) == 1 and i not in pinned}
                    mask = sum(1 << (n*x+y) for x, y in edges | long)
                    patterns.add(mask | sum(1 << (n*n+(labels[i] if row else n+labels[i-1]))
                                            for i in pinned))
        assert set(tops) == patterns

    def opposite(t, n):
        u = 0
        while t:
            bit = t & -t
            t ^= bit
            k = bit.bit_length()-1
            j = (k % n)*n + k//n if k < n*n else n*n+(k-n*n+n) % (2*n)
            u |= 1 << j
        return u

    swaps = {}
    for q in (2, 3):
        g = q+1
        a, b, n = g, g+1, g+2
        arcs = {(i, (i+1) % g) for i in range(g)} | {
            (a, b), (a, 0), (a, 1), (b, 0), (b, 1), (g-1, a)}
        dist = [[0 if i == j else (1 if (i, j) in arcs else n)
                 for j in range(n)] for i in range(n)]
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    dist[i][j] = min(dist[i][j], dist[i][k]+dist[k][j])
        dims, tops, vector = complex_of(dist)
        dual, dual_tops, dual_vector = complex_of(list(zip(*dist)))
        assert vector == dual_vector
        assert {opposite(t, n): k for t, k in dims.items()} == dual
        assert {opposite(t, n) for t in tops} == set(dual_tops)
        swaps[q] = vector
    print('Isbell interval f-vectors', profiles)
    print('Isbell cyclic join f-vectors', joins)
    print('Isbell converse face bijections', swaps)


def check_joins():
    count = 0
    for q, d in product(range(2, 7), (1, 2)):
        base = interval(q, d)
        B = distance(base)
        for child in ([set(), set()], [{1}, {2}, set()], interval(q), interval(q+2)):
            cells = [child, [set(), set()]] + [[set()] for _ in base[2:]]
            a, blocks = join(base, cells)
            D = distance(a)
            n = len(a)
            assert girth(a, D) == q+1
            C = []
            for i, c in enumerate(cells):
                rho = min(1+B[j][i] for j in base[i])
                C.append([[min(rho, x) for x in row] for row in distance(c)])
            for i, block in enumerate(blocks):
                for u, x in enumerate(block):
                    assert D[x] == [C[i][u][v] if i == j else B[i][j]
                                    for j, other in enumerate(blocks) for v in range(len(other))]
            assert compressed(B, C) == delta2(D)
            assert compressed(round_trip(B), list(map(round_trip, C))) == sym_check(D)
            for rad in ([1], range(q+2)):
                F = set()
                for i, block in enumerate(blocks):
                    for r in rad:
                        for rev in (False, True):
                            outer = sum(bits(b) for j, b in enumerate(blocks) if i != j
                                        and (B[j][i] if rev else B[i][j]) <= r)
                            for row in (zip(*C[i]) if rev else C[i]):
                                F.add(outer | bits(x for x, v in zip(block, row) if v <= r))
                assert F == ball_sets(D, rad)
                if n <= 9:
                    assert helly(F, n) == helly_coeff(F, n)
                if rad == [1]:
                    W = walls(F, n)
                    blocks_as_bits = [bits(block) for block in blocks]
                    G = [{j for j, v in enumerate(W) if
                          all(any(b & x & y for b in blocks_as_bits)
                              for x, y in product((u, ~u), (v, ~v)))} for u in W]
                    assert G == crossings(W, n)
                    if n <= 8:
                        dual_cubes(W, n)
                        assert clique_hist(G) == Counter(
                            k for k in range(len(G)+1) for C0 in combinations(range(len(G)), k)
                            if all(i in G[j] for i, j in combinations(C0, 2)))
            count += 1
    print("Substitutions with both defects and both ball directions", count)


def check_reversals():
    data = []
    for q in range(2, 10):
        a = blind_pair(q)
        D, E = distance(a), distance(converse(a))
        n = len(D)
        assert delta2(D) == delta2(E) == sym_check(D) == sym_check(E) == 1
        height = list(range(q+1))+[q+1, q+1]
        for i, j in product(range(n), repeat=2):
            if i != j:
                assert D[i][j]+height[i]-height[j] == ((q+1)*(i > j)
                                                       + (j == n-1) + (i > q and j == 0))
        F = ball_sets(D, range(n))
        assert F == ball_sets(E, range(n))
        assert all((1 << n)-1-(1 << i) in F for i in range(n))
        assert helly(F, n) == n
        W = walls(ball_sets(D, [1]), n)
        assert W == walls(ball_sets(E, [1]), n)
        k = max(clique_hist(crossings(W, n)))
        assert k == 3
        if n <= 8:
            assert k == dual_cubes(W, n)
        data.append((q, delta2(D), sym_check(D), k, n))
    print("Reversals (q, twice directed and round-trip defects, wall dimension, Helly)", data)


def check_budgets():
    for q in range(2, 9):
        for k in (q, q+3):
            # Forward incidence and a path back from a common collector.
            a = [set(range(k, 2*k)) - {k+i} for i in range(k)]
            a += [{2*k} for _ in range(k)]
            a += [{2*k+j+1} for j in range(q-1)] + [set(range(k))]
            D = distance(a)
            assert max(map(max, D)) < len(a) and girth(a, D) > q
            for M in (D, list(zip(*D))):
                start = 0 if M is D else k
                f = {bits(j for j, x in enumerate(M[i]) if x <= 1)
                     for i in range(start, start+k)}
                assert helly(f, len(a)) == k


def core(G):
    live = set(range(len(G)))
    while True:
        new = {i for i in live if len(G[i] & live) >= 2}
        if new == live:
            return live
        live = new


def check_skeleton(a, q):
    # For a two-sided antichain, the last and first vertices of marked
    # chains must survive the corresponding crossing cores.
    n = len(a)
    b = converse(a)
    if any(x <= y or y <= x for G in (a, b) for x, y in combinations(G, 2)):
        return False
    assert all((len(a[i]) == 1) == (len(b[j]) == 1) for i, r in enumerate(a) for j in r)
    if all(len(r) == 1 for r in a):
        return False
    marked = [i for i, r in enumerate(a) if len(r) == 1]
    unmarked = [i for i in range(n) if i not in marked]
    assert all(not (a[i] & a[j]) for i in marked for j in range(n) if j != i)
    for G in (a, b):
        assert {i for i, r in enumerate(G) if len(r) > 1} <= core(crossings(list(map(bits, G)), n))
    if len(marked) >= q:
        return True
    paths = {}
    for i in range(n):
        if len(b[i]) == 1:
            continue
        path = [i]
        while path[-1] in marked:
            path.append(next(iter(a[path[-1]])))
        paths[i] = path
    assert len(paths) == len(unmarked) and sum(map(len, paths.values())) == n
    K = {i: a[path[-1]] for i, path in paths.items()}
    assert all(i not in row and row <= K.keys() and len(row) >= 2 for i, row in K.items())
    assert sum(len(K[i] | {j for j in K if i in K[j]}) <= 2 for i in K) <= 1
    return True


def check_zero(a, D, q):
    g, n = girth(a, D), len(a)
    for w in range(n):
        # Distances avoiding w cannot bypass any tight interval through w.
        E = distance([row - {w} for row in a])
        P = products(D, w)
        assert all(E[i][j] >= n for i in range(n) for j in range(n)
                   if w not in (i, j) and P[i][j] == 0)
    live = set(range(n))
    while True:
        graph = [row & live if i in live else set() for i, row in enumerate(a)]
        R = distance(graph)
        assert all(R[i][j] == D[i][j] for i in live for j in live)
        length, x, y = min((1+R[j][i], i, j) for i in live for j in graph[i])
        cycle = [x]
        while y != x:
            cycle.append(y)
            y = next(v for v in graph[y] if R[v][x]+1 == R[y][x])
        assert len(cycle) == length >= g
        double = [v for v in live - set(cycle) if sum(v in a[i] for i in cycle) >= 2]
        if not double:
            break
        y = double[0]
        v = min(cycle, key=lambda j: D[y][j])
        assert y in a[v]
        E = distance([row - {v} for row in graph])
        live = {i for i in live if E[y][i] < n} | {v}
        assert live.intersection(cycle) == {v}
    p = [int(i in cycle) for i in range(n)]
    assert max(scores(converse(a), q, p)) == q+1
    if len(cycle) < n:
        assert min(scores(a, q, p)) <= q


def check_weighted_geometry():
    total = zero = cores = 0
    for n in range(3, 6):
        pairs = list(combinations(range(n), 2))
        for word in product(range(3), repeat=len(pairs)):
            a = [set() for _ in range(n)]
            for (i, j), e in zip(pairs, word):
                if e == 1:
                    a[i].add(j)
                if e == 2:
                    a[j].add(i)
            if not all(a):
                continue
            D = distance(a)
            if max(map(max, D)) >= n:
                continue
            total += 1
            q = girth(a, D)-1
            cores += check_skeleton(a, q)
            if delta2(D) == 0:
                zero += 1
                check_zero(a, D, q)
    for q in range(2, 9):
        for d in (2, 3):
            assert check_skeleton(interval(q, d), q)
        for k in (1, 3, 6):
            a = interval(q) + [set() for _ in range(k)]
            order = [0] + list(range(q+1, q+1+k)) + [1]
            for j, u in enumerate(order[:-1]):
                a[u].update(order[j+1:])
            D = distance(a)
            assert delta2(D) == 0
            check_zero(a, D, q)
        # Two cycles with a shared vertex and one extra arc force a double hit.
        a = interval(q) + [set() for _ in range(q)]
        a[0].add(q+1)
        a[q].add(q+1)
        for i in range(q+1, 2*q+1):
            a[i].add((i+1) % (2*q+1))
        D = distance(a)
        assert delta2(D) == 0
        check_zero(a, D, q)
    print("Strong orientations through order five, zero defect, noncycle antichains",
          total, zero, cores)


def check_dimension_probes():
    # Compute optimum and multiplicity by assigning columns one row at a time.
    def optimum(matrix):
        states = {0: (0, 1)}
        for row in matrix:
            new = {}
            for used, (old, count) in states.items():
                for j, cost in enumerate(row):
                    key = used | (1 << j)
                    if key == used:
                        continue
                    value = old+cost
                    best, ways = new.get(key, (-1, 0))
                    if value >= best:
                        new[key] = (value, count + (ways if value == best else 0))
            states = new
        return next(iter(states.values()))

    counts = Counter()
    for q in range(2, 7):
        m = q+1
        cells = [[set(), set(), set()]] + [[set()] for _ in range(q)]
        a, blocks = join(interval(q), cells)
        for graph, C in [(blind_pair(q), list(range(m))),
                         (a, [block[0] for block in blocks]),
                         (interval(q, 2), list(range(0, 2*m, 2)))]:
            D = distance(graph)
            outer = set(range(len(graph))) - set(C)
            for y, z in product(outer, repeat=2):
                vals = [D[y][z]]+[D[x][z]+D[y][C[i-1]]-q for i, x in enumerate(C)]
                mat = [[D[u][v] for v in C+[z]] for u in C+[y]]
                value, ways = optimum(mat)
                assert value == m*q + max(vals)
                assert (ways == 1) == (vals.count(max(vals)) == 1)
                counts[ways == 1] += 1
            if graph is a:
                # Dimension m from the mixed-phase formula.
                p = [int(i in C) for i in range(len(a))]
                assert max(scores(converse(a), q, p)) == m
    assert len(counts) == 2
    print("Two-probe assignments (unique, tied)", counts[True], counts[False])


def check_order_geometry():
    for q in range(2, 9):
        for d in (1, 2, 3):
            # Include a longer forbidden-return scale when the cutoff is small.
            a = interval(max(q, 4), d)
            D = distance(a)
            n = len(a)
            g = girth(a, D)
            assert g > 4 and g > q and max(map(max, D)) == g-1 and delta2(D) <= 1
            for graph, dist in ((a, D), (converse(a), list(zip(*D)))):
                first = []
                for x, row in enumerate(graph):
                    roots = [u for u in row if row-{u} <= graph[u]]
                    assert len(roots) == 1
                    first.append(roots[0])
                    for y, z in product(row, repeat=2):
                        if y == z:
                            continue
                        assert y in graph[z] or z in graph[y]
                        p = next(i for i in range(n) if x in graph[i] and dist[z][i] == g-2)
                        T = products(dist, z)
                        assert T[x][p] == 0 and T[x][y] == dist[z][y]
                        assert T[y][p] >= dist[y][z]-1
                last = []
                for x, row in enumerate(graph):
                    v, tour = x, []
                    for _ in range(n):
                        v = first[v]
                        tour.append(v)
                    assert v == x and len(set(tour)) == n and set(tour[:len(row)]) == row
                    last.append(tour[len(row)-1])
                for x in range(n):
                    v, seen = x, {x}
                    for _ in range(q):
                        assert not seen & graph[v]
                        seen |= graph[v]
                        v = last[v]
                    assert len(seen) == q*d+1
                assert max(scores(graph, q, [1]*n)) == 1+q*d <= n
                if n <= 13:
                    for mask in range(1, 1 << n):
                        S = {i for i in range(n) if mask >> i & 1}
                        if all(int(i in S)+q*len(row & S) >= len(S)
                               for i, row in enumerate(graph)):
                            assert S == set(range(n)) and n == q*d+1


def check_width_reduction(a):
    # Model vertices store disjoint sets and a hub. Each surviving arc
    # must lift with one crossing and internal walks on the two sides.
    K = {i: set(row) for i, row in enumerate(a)}
    blocks = {i: {i} for i in K}
    steps = 0

    def reachable(graph, allowed, root):
        seen = {root}
        todo = [root]
        for x in todo:
            for y in graph[x] & allowed - seen:
                seen.add(y)
                todo.append(y)
        return seen

    while True:
        V = set(K)
        assert len(V) >= 3 and all(reachable(K, V, x) == V for x in V)
        bad = {i for i in V if len(K[i]) < 2 or sum(i in r for r in K.values()) < 2}
        assert len(bad) <= 1
        for i in V:
            tails = reachable(a, blocks[i], i)
            for j in K[i]:
                heads = reachable(converse(a), blocks[j], j)
                assert any(a[t] & heads for t in tails)
        for v in V:
            U = V-{v}
            reach = {i: reachable(K, U, i) for i in U}
            if all(r == U for r in reach.values()):
                continue
            components = [{j for j in reach[i] if i in reach[j]} for i in U]
            S = next(s for s in components if not s & bad and
                     (not any(K[i] & (U-s) for i in s) or not any(K[i] & s for i in U-s)))
            merge = V-S
            name = {i: (i if i in S else v) for i in V}
            new = {i: set() for i in S | {v}}
            for i, row in K.items():
                new[name[i]].update(name[j] for j in row if name[i] != name[j])
            blocks[v] = set.union(*(blocks[i] for i in merge))
            K = new
            steps += 1
            break
        else:
            return steps


def check_wall_examples():
    for q in range(2, 8):
        m = q+1
        a, blocks = join(interval(q), [[set(), set(), set()] for _ in range(m)])
        D = distance(a)
        family = {bits(j for j, v in enumerate(D[i]) if v < m)
                  for block in blocks for i in block[:2]}
        assert helly(family, len(a)) == 2*m
        assert all(sum(any((P >> x) & 1 for x in b) for b in blocks) == m for P in family)
        for d in (2, 3):
            K = interval(q, d)
            assert check_width_reduction(K) == 0
            a = [set(r) for r in K] + [set() for _ in K[1:]]
            f = [0] + list(range(len(K), len(a)))
            for i, r in enumerate(K):
                a[f[i]].update(f[j] for j in r)
            assert girth(a, distance(a)) == m
            assert check_width_reduction(a) == 1
            # Subdivide one vertex by moving the exits to a fresh last vertex.
            split = [set(r) for r in K] + [set(K[0])]
            split[0] = {len(K)}
            assert check_skeleton(split, q)
    print("Width reductions, marked paths, independent joins and ordered exits verified")



def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_intervals()
    check_joins()
    check_budgets()
    check_faces()
    check_weighted_geometry()
    check_dimension_probes()
    check_order_geometry()
    check_wall_examples()
    check_blind()
    check_reversals()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
