#!/usr/bin/env python3
"""Finite exact checks for DATG 55. Python 3, assertions enabled."""

from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def interval(n, d):
    return tuple(frozenset((i + j) % n for j in range(1, d + 1)) for i in range(n))


def cycle(n):
    return interval(n, 1)


def fibres(H):
    off = 0
    for h in H:
        yield frozenset(range(off, off + len(h)))
        off += len(h)


def subst(B, H):
    blocks = list(fibres(H))
    return tuple(frozenset().union(*(blocks[j] for j in B[i])) |
                 {min(blocks[i]) + y for y in row}
                 for i, h in enumerate(H) for row in h)


def induced(G, W):
    W = sorted(W)
    return tuple(frozenset(i for i, v in enumerate(W) if v in G[u]) for u in W)


@lru_cache(48)
def dist(G):
    n = len(G)
    result = []
    for root in range(n):
        row = [10**9] * n
        row[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in G[u]:
                if row[v] > row[u] + 1:
                    row[v] = row[u] + 1
                    queue.append(v)
        result.append(tuple(row))
    return tuple(result)


def strong(G):
    return max(map(max, dist(G))) < len(G)


def girth(G):
    D = dist(G)
    return min((1 + D[y][x] for x, row in enumerate(G) for y in row), default=len(G) + 2)


def quasi(G, S, k, r=2):
    D = dist(G)
    return (all(D[i][j] >= r for i in S for j in S if i != j) and
            all(any(d[j] <= k for j in S) for d in D))


def family(G, k, r=2):
    """Branch only on sets with mutually legal distances."""
    n, D = len(G), dist(G)

    def collect(S, candidates):
        if all(any(d[j] <= k for j in S) for d in D):
            yield S
        for i, v in enumerate(candidates):
            rest = [u for u in candidates[i + 1:] if min(D[u][v], D[v][u]) >= r]
            yield from collect(S | {v}, rest)
    return list(collect(frozenset(), list(range(n))))


def subsets(U):
    return (frozenset(S) for k in range(len(U) + 1) for S in combinations(U, k))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def lp(A, b, c):
    """Max c.x with A.x <= b, x >= 0. Two phases and Bland pivots."""
    n, m = len(c), len(b)
    art = n + m
    tab = [list(map(F, row)) + [F(i == j) for j in range(m)] + [F(-1), F(b[i])]
           for i, row in enumerate(A)]
    base = list(range(n, art))

    def pivot(i, j):
        p = tab[i][j]
        row = [u / p for u in tab[i]]
        for h, r in enumerate(tab):
            if h != i and r[j]:
                a = r[j]
                tab[h] = [u - a * v for u, v in zip(r, row)]
        tab[i], base[i] = row, j

    def optimize(cost):
        tab.append([-F(z) for z in cost] + [F(0)])
        for i, j in enumerate(base):
            a = tab[-1][j]
            if a:
                tab[-1] = [u - a * v for u, v in zip(tab[-1], tab[i])]
        while True:
            j = next((j for j in range(art) if tab[-1][j] < 0), None)
            if j is None:
                return tab.pop()
            i = min((tab[h][-1] / row[j], base[h], h)
                    for h, row in enumerate(tab[:-1]) if row[j] > 0)[2]
            pivot(i, j)

    if min(b) < 0:
        pivot(b.index(min(b)), art)
        phase = optimize([0] * art + [-1])
        if phase[-1] < 0:
            y = phase[n:art]
            assert min(y) >= 0 and dot(y, b) < 0
            assert all(dot(y, col) >= 0 for col in zip(*A))
            return None
        if art in base:
            i = base.index(art)
            pivot(i, next(j for j in range(art) if tab[i][j]))
    obj = optimize(list(c) + [0] * (m + 1))
    x = [F(0)] * n
    for j, row in zip(base, tab):
        if j < n:
            x[j] = row[-1]
    y = obj[n:art]
    assert min(x) >= 0 and min(y) >= 0
    assert all(dot(row, x) <= z for row, z in zip(A, b))
    assert all(dot(y, col) >= z for col, z in zip(zip(*A), c))
    assert dot(c, x) == obj[-1] == dot(b, y)
    return obj[-1], x, y


def game(G, q, diagonal=None):
    n = len(G)
    if diagonal is None:
        diagonal = [1] * n
    M = [[diagonal[j] if i == j else q * (j in row) for j in range(n)]
         for i, row in enumerate(G)]
    mass, _, _ = lp(list(zip(*M)), [1] * n, [1] * n)
    return 1 / mass


def threshold(sets, n):
    A = [[-int(i in S) for i in range(n)] + [1] for S in sets]
    return lp(A + [[1] * n + [0]], [0] * len(A) + [1], [0] * n + [1])[0]


def cliques(G, edges=False):
    """Maximal undirected cliques or all one- and two-vertex constraints."""
    V = set(range(len(G)))
    N = [row | {j for j in V if i in G[j]} for i, row in enumerate(G)]

    def visit(C, P, X):
        if not P and not X:
            yield C
        else:
            u = max(P | X, key=lambda x: len(N[x] & P))
            for v in sorted(P - N[u]):
                yield from visit(C | {v}, P & N[v], X & N[v])
                P.remove(v)
                X.add(v)
    if edges:
        return [{i} for i in V] + [{i, j} for i in V for j in G[i]]
    return list(visit(set(), V, set()))


def frac_rows(G, edges=False):
    return [(S, 1) for S in cliques(G, edges)] + [
        (row | {i}, -1) for i, row in enumerate(G)]


def frac_value(G, edges=False, rows=None, costs=None):
    n = len(G)
    rows = frac_rows(G, edges) if rows is None else rows
    A = [[s * (i in S) for i in range(n)] for S, s in rows]
    opt = lp(A, [s for _, s in rows], [-c for c in (costs or [1] * n)])
    return None if opt is None else -opt[0]


def prime(G):
    """Close every pair under outside distinguishers, using bit sets."""
    n = len(G)
    out = [sum(1 << j for j in row) for row in G]
    inc = [sum(1 << j for j in range(n) if i in G[j]) for i in range(n)]
    full = (1 << n) - 1
    for i in range(n):
        diff = [(out[i] ^ out[j]) | (inc[i] ^ inc[j]) for j in range(n)]
        for j in range(i):
            S = (1 << i) | (1 << j)
            pending = 1 << j
            while pending and S != full:
                u = pending & -pending
                pending ^= u
                add = diff[u.bit_length() - 1] & ~S
                pending |= add
                S |= add
            if S != full:
                return False
    return True


def kp(G):
    return all(family(induced(G, S), 1) for S in subsets(range(len(G))))


def gap_histogram(n, a, b):
    poly = {0: 1}
    result = Counter()
    for m in range(1, n // a + 1):
        nxt = Counter()
        for j, v in poly.items():
            for h in range(a, min(b, n - j) + 1):
                nxt[j + h] += v
        poly = nxt
        if poly[n]:
            assert n * poly[n] % m == 0
            result[m] = n * poly[n] // m
    if b >= n:
        result[1] = n
    return result


def gap_min(w, a, b):
    n = len(w)
    best = min(w) if n <= b else None
    for j in range(n):
        dp = {0: w[j]}
        for u in range(1, n + 1):
            vals = [dp[v] for v in range(max(0, u - b), u - a + 1) if v in dp]
            if vals:
                dp[u] = min(vals) + (w[(j + u) % n] if u < n else 0)
        if n in dp and (best is None or dp[n] < best):
            best = dp[n]
    return best


def check_intervals():
    total = 0
    for q in range(2, 8):
        for d in range(1, 4):
            n = q * d + 1
            G = interval(n, d)
            D = dist(G)
            assert girth(G) == q + 1 and game(G, q) == 1
            assert all(D[i][j] == ((j - i) % n + d - 1) // d
                       for i in range(n) for j in range(n))
            assert smith(G) == [frozenset()] * n
            w = [F((i*i + q*i + d) % 13, 7) for i in range(n)]
            for r in range(2, q + 2):
                a = (r - 1) * d + 1
                for k in range(1, q + 1):
                    b = k * d + 1
                    fam = family(G, k, r)
                    hist = gap_histogram(n, a, b)
                    assert Counter(map(len, fam)) == hist
                    assert min((sum(w[i] for i in S) for S in fam), default=None) == gap_min(w, a, b)
                    if r == 2 and k >= 2:
                        assert min(hist) == (n + b - 1) // b
                        if d == 1 or n <= 11:
                            assert threshold(fam, n) == F(min(hist), n)
                    if k == 1 and r == 2:
                        assert len(fam) == (d + 1 if n % (d + 1) == 0 else 0)
                    total += 1
            h = gcd(n, d + 1)
            costs = [1 + (i * i + 3 * i) % 9 for i in range(n)]
            target = F(h, d + 1) * min(sum(costs[j::h]) for j in range(h))
            assert frac_value(G, True) == F(n, d + 1)
            assert frac_value(G) == (None if n == 2*d + 1 else F(n, d + 1))
            if n > 3*d:
                assert frac_value(G, costs=costs) == target
            if n <= 10:
                perfect = d == 1 and n % 2 == 0
                critical = (d == 1 and n % 2 == 1) or (d > 1 and n == 2*d + 3 and q % 2)
                assert kp(G) == perfect
                assert (not family(G, 1) and kp(induced(G, range(1, n)))) == bool(critical)
    print("Interval distance, spectrum, weights and fractional checks:", total)


def smith(G):
    """Solve the Nim-heap tests by retrograde analysis. A frozenset denotes infinity(K)."""
    V = set(range(len(G)))
    finite, rank, drawn = {}, {}, set()
    for t in range(len(G) + 1):
        # Earlier P gives a winning heap move. Earlier D precludes losing.
        P, N, step = set(), set(finite), 0
        while True:
            add = {x for x in V - drawn - N - P if G[x] <= N}
            if not add:
                break
            P.update(add)
            rank.update(dict.fromkeys(add, step))
            N.update(x for x in V if G[x] & add)
            step += 1
        assert P.isdisjoint(N)
        drawn.update(V - P - N)
        finite.update(dict.fromkeys(P, t))
        if not P:
            break
    options = [frozenset(finite[y] for y in row if y in finite) for row in G]
    for x, row in enumerate(G):
        m = next(j for j in range(len(row) + 1) if j not in options[x])
        if x in finite:
            assert finite[x] == m
            for y in row:
                if y not in finite or finite[y] > m:
                    assert any(finite.get(z) == m and rank[z] < rank[x] for z in G[y])
        else:
            assert any(y not in finite and m not in options[y] for y in row)
    return [finite.get(x, options[x]) for x in range(len(G))]


def _smith_product(B, H):
    """Evaluate the substitution using just the base and the intrinsic labels."""
    labels = [smith(h) for h in H]
    clocks = [{} for _ in H]
    classes = [len({r for r in lab if isinstance(r, int)}) for lab in labels]
    alive = set(range(len(B)))
    live = alive.copy()
    t = 0
    while alive:
        opened, won = set(), set()
        while True:
            add = {i for i in (alive & live) - opened
                   if len(clocks[i]) < classes[i] and B[i] & alive <= won}
            if not add:
                break
            opened.update(add)
            won.update(i for i in alive if B[i] & add)
        assert opened.isdisjoint(won)
        if not opened:
            break
        live.intersection_update(opened | won)
        for i in opened:
            clocks[i][len(clocks[i])] = t
            if all(x in clocks[i] for x in labels[i]):
                alive.remove(i)
        t += 1
    result = []
    for i, lab in enumerate(labels):
        outer = {v for j in B[i] for v in clocks[j].values()}
        for x in lab:
            if x in clocks[i]:
                result.append(clocks[i][x])
            else:
                inner = {v for r, v in clocks[i].items() if isinstance(x, int) or r in x}
                result.append(frozenset(outer | inner))
    return result


def _cop_rows(G, diagonal):
    """Row i contains exactly the winning robber indices, with supplied diagonal data."""
    closed = [row | {i} for i, row in enumerate(G)]
    win = [set(row) | ({i} if diagonal[i] else set()) for i, row in enumerate(G)]
    while True:
        ready = [{j for j, replies in enumerate(closed) if replies <= w} for w in win]
        nxt = [w.union(*(ready[a] for a in G[i])) for i, w in enumerate(win)]
        if nxt == win:
            return win
        win = nxt


def copwin(G):
    return any(len(row) == len(G) for row in _cop_rows(G, [True] * len(G)))


def _two_cops(G):
    """Full ordered two-cop attractor with waiting allowed."""
    V = range(len(G))
    closed = [row | {i} for i, row in enumerate(G)]
    win = {(a, b): closed[a] | closed[b] for a in V for b in V}
    while True:
        if any(len(w) == len(G) for w in win.values()):
            return True
        ready = {p: {j for j in V if closed[j] <= w} for p, w in win.items()}
        nxt = {(a, b): w.union(*(ready[c, d] for c in closed[a] for d in closed[b]))
               for (a, b), w in win.items()}
        if nxt == win:
            return False
        win = nxt


def _check_game_product(B, H):
    G = subst(B, H)
    assert smith(G) == _smith_product(B, H)
    actual = _cop_rows(G, [True] * len(G))
    predicted = _cop_rows(B, [copwin(h) for h in H])
    fibres, first = [], 0
    for h in H:
        fibres.append(set(range(first, first + len(h))))
        first += len(h)
    for i, X in enumerate(fibres):
        for j, Y in enumerate(fibres):
            assert (j in predicted[i]) == any(Y <= actual[x] for x in X)
            if i != j:
                assert all(actual[x] & Y == (Y if j in predicted[i] else set()) for x in X)


def _check_draw_kernels(G):
    labels = smith(G)
    P = {x for x, r in enumerate(labels) if r == 0}
    D = {x for x, r in enumerate(labels) if isinstance(r, frozenset) and 0 not in r}
    assert all(G[x] & D for x in D)

    def all_kernels(U):
        vertices = sorted(U)
        for mask in range(1 << len(vertices)):
            K = frozenset(x for j, x in enumerate(vertices) if (mask >> j) & 1)
            if all((x in K) == (not G[x] & K) for x in vertices):
                yield K

    assert set(all_kernels(set(range(len(G))))) == {K | P for K in all_kernels(D)}


def check_games():
    one = (frozenset(),)
    pair = one * 2
    chain = (frozenset({1}), frozenset({2}), frozenset())
    order = (frozenset({1, 2}), frozenset({2}), frozenset())
    assert smith(order) == [2, 1, 0] and smith(chain) == [0, 1, 0]
    for q in range(2, 8):
        C = cycle(q + 1)
        cone = tuple(row | {len(C)} for row in C) + one
        tip = (C[0] | {len(C)},) + C[1:] + one
        assert smith(cone) == [frozenset({0})] * len(C) + [0]
        assert smith(tip) == [int((len(C) - x) % 2 == 0) if x else 1 + len(C) % 2
                              for x in range(len(C))] + [0]
        for G in (tip, cone, C + one, chain, subst(chain, [one, pair, C])):
            _check_draw_kernels(G)
        for d in (1, 2):
            I = interval(q * d + 1, d)
            assert smith(I) == [frozenset()] * len(I)
            assert not copwin(I) and _two_cops(I)
        for B, H in [(chain, [C, order, cone]), (order, [cone, pair, order]),
                     (tip, [order, cone, order] + [pair] * (len(tip) - 3)),
                     (tip, [order, pair, C] + [one] * (len(tip) - 3)),
                     (C, [pair, chain] + [one] * (len(C) - 2))]:
            _check_game_product(B, H)
        expanded = subst(C, [pair, chain] + [one] * (len(C) - 2))
        assert not copwin(expanded) and _two_cops(expanded)


def extremal_graph(g, k, s, t):
    """Return cycle, transitive clique and t private k-vertex arms per head."""
    heads = tuple(range(g, g + s))
    adj = [{(i + 1) % g} for i in range(g)]
    adj.extend({0, *heads[i + 1:]} for i in range(s))
    arms = []
    for b in heads:
        for _ in range(t):
            p = tuple(range(len(adj), len(adj) + k))
            arms.append((b, p))
            adj[g - 1].add(p[0])
            adj.extend([{v} for v in (*p[1:], b)])
    return tuple(map(frozenset, adj)), heads, arms


def check_extremal():
    """Check the forcing sets, matching optima, and induced kernels."""
    for q in range(2, 8):
        for k in range(1, q + 1):
            # The first length permits small exhaustive examples. The second
            # also permits k disjoint k-quasi-kernels by rotation.
            g0 = k + 1
            while g0 <= q or g0 % 2:
                g0 += k + 1
            step = 2 * k * (k + 1)
            cases = [(g0, max(k, 2), 1), (step * (q // step + 1), k + 2, 2)]
            if k > 2:
                cases.append((g0, k - 1, 1))
            for g, s, t in cases:
                G, heads, arms = extremal_graph(g, k, s, t)
                n = len(G)
                assert strong(G) and girth(G) == g > q
                assert max(loads(G, q, [F(1, g)] * g + [0]*(n-g))) == F(q+1, g)
                if n <= 16:
                    assert game(G, q) < F(q+1, g)
                D = dist(G)
                assert all(a in G[b] or b in G[a]
                           for a in heads for b in heads if a != b)
                for b, p in arms:
                    assert {v for v in range(n) if D[p[0]][v] <= k} == {*p, b}
                for i in range(g - k):
                    assert {v for v in range(n) if D[i][v] <= k} == set(range(i, i+k+1))

                if k == 1:
                    opt = g // 2 + s * t
                    witness = set(range(0, g, 2)) | {p[0] for _, p in arms}
                else:
                    opt = (s - 1) * t + 1 + g // (k + 1)
                    capacity = max(sum(D[i][v] <= k for i in range(g - k))
                                   for v in range(g))
                    assert (g - k + capacity - 1) // capacity == g // (k + 1)
                    witness = {heads[-1]} | {p[-1] for b, p in arms if b != heads[-1]}
                    witness.update(range(k, g, k + 1))
                assert len(witness) == opt and quasi(G, witness, k)
                assert F(opt, n) <= F(1, k) or g % k != 0

                # All cycles use the whole rim. On its presence fix the even
                # vertices, then solve the acyclic interior in reverse order.
                order = [*range(g), *(v for _, p in arms for v in p), *heads]
                for mask in range(6):
                    W = {v for v in range(n) if (v + 3) % 7 != mask}
                    if mask % 2:
                        W.update(range(g))
                    if set(range(g)) <= W:
                        K = set(range(0, g, 2))
                        todo = order[g:]
                    else:
                        cut = next(i for i in range(g) if i not in W)
                        K = set()
                        todo = order[cut+1:] + order[:cut]
                    for v in reversed(todo):
                        if v in W and not G[v] & K:
                            K.add(v)
                    assert all((v in K) == (not G[v] & K) for v in W)

                if k >= 2 and g % k == 0:
                    phase = list(range(g)) + [k - 1] * s + [0] * (n - g - s)
                    for _, p in arms:
                        for j, u in enumerate(p):
                            phase[u] = (j - 1) % k
                    for r in range(k):
                        W = {v for v in range(n) if phase[v] % k == r}
                        cut = next(i for i in range(g) if i not in W)
                        K = set()
                        for v in reversed(order[cut+1:] + order[:cut]):
                            if v in W and not G[v] & K:
                                K.add(v)
                        assert all((v in K) == (not G[v] & K) for v in W)
                        assert quasi(G, K, k)

                if k >= 2:
                    # The first cycle ball and the s disjoint arm blocks give
                    # lower bounds. The final block can also escape via a.
                    x = max(F(1, k + 1), F(s - 1, s * k - 1))
                    blocks = set()
                    for h, b in enumerate(heads):
                        p = arms[h * t][1]
                        block = set(p[1:] if h == s - 1 else p)
                        exceptions = {0, b} if h == s - 1 else {b}
                        assert not blocks & block
                        blocks.update(block)
                        u = p[1] if h == s - 1 else p[0]
                        assert {v for v in range(n) if D[u][v] <= k} == block | exceptions
                    assert len(blocks) == s * k - 1

                    # A state specifies the residue, chosen head (one-based,
                    # zero for none), and common one-based arm index, or 0
                    # for distinct arm indices in the last partition class.
                    if s <= k:
                        law = [(r, r if r < s else 0, r + 1, x) for r in range(k)]
                        law.append((k, s, 0, x))
                    else:
                        z = F(k - 1, s * k - 1)
                        law = [(0, 0, 1, x)]
                        law.extend((r if i < s else k, i, r + 1, z / (k - 1))
                                   for i in range(1, s + 1) for r in range(1, k))
                    marg = [F(0)] * n
                    for r, i, j, prob in law:
                        Q = set(range(r, g, k + 1))
                        if i:
                            Q.add(heads[i - 1])
                        for b, p in arms:
                            if b not in Q:
                                Q.add(p[j - 1 if j else heads.index(b) + 1])
                        assert quasi(G, Q, k)
                        assert Q & set(range(k + 1)) and len(Q & blocks) >= s - 1
                        for v in Q:
                            marg[v] += prob
                    assert sum(row[-1] for row in law) == 1 and max(marg) == x
                    if s <= k:
                        assert min(marg) == x

                if n <= 16:
                    all_sets = family(G, k)
                    assert min(map(len, all_sets)) == opt
                    if n <= 12:
                        assert threshold(all_sets, n) == (1 if k == 1 else x)
                    if k == 1:
                        assert len(all_sets) == 1
                    else:
                        assert min(len(set(S) & set(range(k + 1))) for S in all_sets) == 1
                        assert min(len(set(S) & blocks) for S in all_sets) == s - 1


def product_sets(B, H, k, r):
    blocks = list(fibres(H))
    active = [family(h, k, r) for h in H]
    passive = [[S for S in subsets(range(len(h))) if S and
                all(dist(h)[u][v] >= r for u in S for v in S if u != v)] for h in H]
    feasible = []
    result = set()
    for S in family(B, k, r):
        A = {i for i in S if all(i == j or dist(B)[i][j] > k for j in S)}
        if any(not active[i] for i in A):
            continue
        feasible.append((S, A))
        choices = [active[i] if i in A else passive[i] for i in sorted(S)]
        for row in product(*choices):
            result.add(frozenset(min(blocks[i]) + v
                                 for i, local in zip(sorted(S), row) for v in local))
    return result, feasible, active


def product_threshold(H, feasible, active):
    # Unnormalized mass, capacity one at each vertex.
    cols = [(i, Q) for i, fam in enumerate(active) for Q in fam]
    m = len(feasible)
    A, b = [], []
    for i, h in enumerate(H):
        balance = [int(i in T) for S, T in feasible] + [-int(j == i) for j, _ in cols]
        A.extend([balance, [-v for v in balance]])
        b.extend([0, 0])
        for u in range(len(h)):
            A.append([0] * m + [int(i == j and u in Q) for j, Q in cols])
            b.append(1)
        A.append([int(i in S - T) for S, T in feasible] +
                 [len(Q) * (i == j) for j, Q in cols])
        b.append(len(h))
    return 1 / lp(A, b, [1] * m + [0] * len(cols))[0]


def product_fractional(B, H):
    blocks = list(fibres(H))
    rows = []
    for C in cliques(B):
        for pieces in product(*(cliques(H[i]) for i in sorted(C))):
            rows.append(({min(blocks[i]) + v for i, S in zip(sorted(C), pieces) for v in S}, 1))
    for i, h in enumerate(H):
        other = set().union(*(blocks[j] for j in B[i]))
        for u, row in enumerate(h):
            rows.append((other | {min(blocks[i]) + v for v in row | {u}}, -1))
    return rows


def check_fractional_profiles(B, H, G):
    blocks = list(fibres(H))
    w = [F(1 + (7*i + i*i) % 13, 17) for i in range(len(G))]
    cg, cb = cliques(G), cliques(B)
    mass = [max(sum(w[min(X)+j] for j in S) for S in cliques(h))
            for X, h in zip(blocks, H)]
    local = [max(w[u] for u in X) for X in blocks]
    internal = [max(sum(w[min(X)+j] for j in S) for S in cliques(h, True))
                for X, h in zip(blocks, H)]
    external = [local[i] + local[j] for i, row in enumerate(B) for j in row]
    assert max(internal+external) == max(sum(w[u] for u in S) for S in cliques(G, True))
    for i, h in enumerate(H):
        outer = max(sum(mass[j] for j in S & B[i]) for S in cb)
        for x, row in enumerate(h):
            v = min(blocks[i]) + x
            own = max(sum(w[min(blocks[i])+y] for y in C & (row | {x})) for C in cliques(h))
            assert own + outer == max(sum(w[y] for y in C & (G[v] | {v})) for C in cg)


def check_products():
    one = (frozenset(),)
    arrow = (frozenset({1}), frozenset())
    path = (frozenset({1}), frozenset({2}), frozenset())
    count = 0
    for q in range(2, 7):
        B = cycle(q + 1)
        for H in ([one * 2, path] + [one] * (q - 1), [B, arrow] + [one] * (q - 1)):
            G = subst(B, H)
            assert girth(G) == q + 1 and strong(G)
            assert game(G, q) == game(B, q, [game(h, q) for h in H])
            check_fractional_profiles(B, H, G)
            rows = product_fractional(B, H)
            assert {(frozenset(s), t) for s, t in rows} == {
                (frozenset(s), t) for s, t in frac_rows(G)}
            assert frac_value(G) == frac_value(G, rows=rows)
            if len(G) <= 9:
                assert kp(G) == (kp(B) and all(map(kp, H)))
            for k in range(1, q + 1):
                for r in (2, q + 1):
                    pred, feas, act = product_sets(B, H, k, r)
                    assert pred == set(family(G, k, r))
                    if pred and r == 2 and len(G) <= 10:
                        assert threshold(pred, len(G)) == product_threshold(H, feas, act)
                    count += 1
    print("Set substitutions:", count, "with fractional, game and marginal comparisons")


def loads(G, q, p):
    return [p[j] + q * sum(p[i] for i, row in enumerate(G) if j in row)
            for j in range(len(G))]


def scores(G, q, w):
    return [w[i] + q * sum(w[j] for j in row) for i, row in enumerate(G)]


def detour(n, t, fan):
    rows = [set(row) for row in cycle(n)]
    rows[0].add(n)
    if fan:
        rows[1].update(range(n, n+t))
    rows.extend([{1 + int(fan)} for _ in range(t)])
    for i in range(n, n+t-1):
        rows[i].add(i+1)
    return tuple(map(frozenset, rows))


def check_certificates():
    for q in range(2, 9):
        n = 2*q
        G = detour(n, 4, True)
        K = set(range(0, n, 2))
        assert prime(G) and strong(G) and girth(G) == n and quasi(G, K, 1)
        assert max(loads(G, q, [F(1, len(G))] * len(G))) > 1
        assert sum(1 in row for row in G) != len(G[1])
        assert max(loads(G, q, [F(1, n)] * n + [0]*4)) == 1
        D = dist(G)
        R = {b: {a for a in K if a != b and D[a][b] <= 3} for b in K}
        assert all(len(T) == 1 for T in R.values())
        balls = [set(j for j in range(len(G)) if D[a][j] <= 1) for a in K]
        sinks = [next(u for u in B if not G[u] & B) for B in balls]
        assert max(loads(G, q, [F(int(i in K or i in sinks), n) for i in range(len(G))])) <= F(q+1, n)
        assert all(len(set(i for i in range(n) if y in G[i])) <= 2
                   and min(D[y][:n]) == 1 for y in range(n, len(G)))
        assert game(G, q) < 1
        # A shortest cycle with every outside column saturated.
        rows = [set(row) for row in cycle(n)] + [{(i+2) % n} for i in range(n)]
        for i in range(n):
            rows[i].update((i+n, (i-1) % n + n))
        W = tuple(map(frozenset, rows))
        assert girth(W) == n and game(W, q) < 1
        assert loads(W, q, [F(1, n)] * n + [0]*n)[n:] == [1]*n

        m = 2 * (q // 2 + 1)
        G = detour(m, 4, False)
        assert strong(G) and prime(G) and girth(G) == m
        K, L = set(range(1, m, 2)), set(range(0, m, 2))
        assert quasi(G, K, 1) and quasi(G, L, 2)
        outside = sorted(set(range(len(G))) - K)
        labels = smith(induced(G, outside))
        assert all(labels[outside.index(i)] == 0 for i in L)
        assert all(len([x for x in L if y in G[x]]) == 1 for y in K)
        assert all(len([x for x in K if y in G[x]]) == 1 for y in L)
        assert max(loads(G, q, [F(1, len(G))] * len(G))) > 1
        assert max(loads(G, q, [F(1, m)] * m + [0]*4)) == F(q+1, m)
        assert game(G, q) < 1
        # A genuine nonintegral clique kernel and its strict dual.
        R = cycle(2*q + 1)
        f = [F(1, 2)] * len(R)
        assert all(s * sum(f[i] for i in S) <= s for S, s in frac_rows(R))
        assert max(loads(R, q, [v / sum(f) for v in f])) == game(R, q) < 1
    print("Fractional, return, two independent classes and pursuit certificates passed")


def expansion(H, s):
    n = len(H)
    return tuple(row | {x + n*i for i in range(1, s+1)} for x, row in enumerate(H)) + tuple(
        frozenset(y + n*j for y in row for j in range(s+1) if j != i)
        for i in range(1, s+1) for row in H)


def check_expansion():
    for q in range(2, 7):
        D = cycle(q+1)
        R = interval(2*q+1, 2)
        H = subst(D, [R] * len(D))
        n = len(H)
        weights = [F(i+1, sum(range(1, q+2))) for i in range(q+1)]
        w = [z / len(R) for z in weights for _ in R]
        for s in (2, 3):
            G = expansion(H, s)
            assert strong(G) and girth(G) == q+1
            assert all(quasi(G, set(range(i*n, (i+1)*n)), 1) for i in range(1, s+1))
            val = scores(G, q, w + [F(0)] * (n*s))
            old = scores(D, q, weights)
            assert val[:n] == [z for z in old for _ in R]
            assert val[n:] == [v-z for v, z in zip(val, w)] * s
            small = expansion(D, s)
            assert prime(small) and game(small, q) <= 1
            if q <= 3 and s == 2:
                assert prime(G)
    print("Disjoint-kernel lift, score loss and module closures passed")


def shadows(q, L, deleted):
    d = L * (q-1) - 1
    n = q*d + 1
    C = interval(n, d)
    return tuple(row | {j+n for j in row} for row in C) + tuple(
        row if i in deleted else row | {i} for i, row in enumerate(C))


def solve_row(C, q, at):
    """Solve u (I + q A) = e_at exactly."""
    n = len(C)
    rows = [[F(i == j) + q * (i in row) for j, row in enumerate(C)] + [F(i == at)]
            for i in range(n)]
    for j, row in enumerate(rows):
        assert row[j]
        v = [r / row[j] for r in row]
        rows[j] = v
        for i, other in enumerate(rows):
            if i != j and other[j]:
                a = other[j]
                rows[i] = [x - a*y for x, y in zip(other, v)]
    return [row[-1] for row in rows]


def check_blindness():
    for q in range(2, 7):
        L = 3
        d = L * (q-1) - 1
        n = q*d + 1
        C = interval(n, d)
        u = solve_row(C, q, 1)
        eps = 1 / (n * (4 + max(map(abs, u))))
        a = 1 - eps/n
        strict = [a/n + eps * (v - (i == 1)) for i, v in enumerate(u)]
        strict += [eps * (i == 1) for i in range(n)]
        w = [F(1, n)] * n + [F(0)] * n
        assert sum(strict) == 1 and min(strict) >= 0 and sum(u) == F(1, n)
        for minus in (False, True):
            G = shadows(q, L, {1} if minus else set())
            assert strong(G) and girth(G) == q+1 and prime(G)
            assert len(G[n]) != sum(n in row for row in G)
            assert smith(G) == [frozenset()] * (2*n)
            assert max(loads(G, q, w)) == 1
            assert min(scores(G, q, w)) == 1 - F(int(minus), n)
            if minus:
                assert loads(G, q, strict)[:n] == [a]*n
                assert max(loads(G, q, strict)) == a < 1
            K = frozenset(range(n, 2*n))
            assert quasi(G, K, 1)
            for i in range(n):
                # Consequences of selecting a core vertex in a kernel.
                b = (i+1) % n
                assert G[b+n] - G[i] == {(i+d+1) % n}
                assert (i + gcd(n, d+1)) % n in G[i]
            D = dist(G)
            for k in range(2, q+1):
                m = (n + k*d) // (k*d+1)
                S = {(2 + i*(k*d+1)) % n for i in range(m)}
                # Balance the cyclic gaps if the final gap is too short.
                if not quasi(G, S, k):
                    S = {(i*n)//m for i in range(m)}
                assert len(S) == m and quasi(G, S, k)
                assert max(sum(D[i][y] <= k for i in range(n)) for y in range(2*n)) <= k*d+1
                if n <= 16:
                    assert not any(quasi(G, S, k) for S in combinations(range(2*n), m-1))
            if n == 2*d+1:
                f = [0]*n + [1]*n
                for j in range(n):
                    assert any(j not in G[n+i] and i != 1 for i in range(n))
            else:
                f = [F(int(i % (q-1) == 0), L) for i in range(n)] + [0]*n
                assert sum(f) == F(n, d+1)
                assert all(sum(y in G[i] or i == y for i in range(n)) <= d+1
                           for y in range(2*n))
            assert all(s * sum(f[i] for i in S) <= s for S, s in frac_rows(G))
            if n <= 16:
                assert frac_value(G) == sum(f)
                assert (game(G, q) < 1) == minus
                assert family(G, 1) == [K]
        # Deleting arbitrary arrows into the shadow set leaves equality.
        cut = tuple(row - K for row in shadows(q, L, set()))
        assert min(scores(cut, q, w)) == max(loads(cut, q, w)) == 1
    print("Prime blindness pairs and exact strict duals passed for q = 2 through 6")


def check_small_graphs():
    """All labelled oriented graphs of order four. Evaluate (3) by cancellation."""
    V = frozenset(range(4))
    pairs = list(combinations(V, 2))
    sets = list(subsets(V))
    count = 0
    for choices in product((-1, 0, 1), repeat=len(pairs)):
        rows = [set() for _ in V]
        for (x, y), direction in zip(pairs, choices):
            if direction:
                u, v = (x, y) if direction == 1 else (y, x)
                rows[u].add(v)
        G = tuple(map(frozenset, rows))
        D = dist(G)
        _check_draw_kernels(G)
        if all(any(i in row for row in G) for i in V):
            assert not copwin(G)
        kernels = family(G, 1)
        if not kernels and all(family(induced(G, V - {i}), 1) for i in V):
            # Test the full hereditary condition, not only one-vertex deletions.
            if all(family(induced(G, U), 1) for U in sets if U != V):
                assert strong(G) and prime(G)
        for q in range(2, 5):
            if girth(G) <= q:
                continue
            k, r = q - 1, q
            balls = [{j for j in V if D[i][j] <= k} for i in V]
            independent = [S for S in sets if all(D[i][j] >= r for i in S for j in S if i != j)]
            coefficients = Counter()
            for U in sets:
                avail = V.difference(*(balls[i] for i in U))
                for S in independent:
                    if S <= avail:
                        coefficients[S] += (-1) ** len(U)
            assert {S: m for S, m in coefficients.items() if m} == dict.fromkeys(family(G, k, r), 1)
            assert family(G, q)
            if q > 2:
                assert all(not G[i] for S in family(G, 1, q) for i in S)
            if all(G) and q >= 3:
                Q = family(G, q)
                assert any(not X & Y for X in Q for Y in Q)
            count += 1
    print("Oriented graphs of order four: 729, admissible graph/cutoff tests:", count)


def check_rotations():
    for q in range(2, 8):
        for k in range(1, q + 1):
            for h in range(0, min(2, k) + 1):
                b = k - h + 1
                j = (q + b) // b
                peak = max(F(j, q + 1), F(j + 1, j*b + 1))
                assert peak == max(F((n + b - 1) // b, n) for n in range(q+1, 4*q + 4))
                for n in (q+1, j*b + 1):
                    G = cycle(n)
                    m = (n + b - 1) // b
                    S = frozenset(i*n//m for i in range(m))
                    if h == 0:
                        if k == 1 and n % 2:
                            continue
                        assert quasi(G, S, k)
                    elif h == 1 and n % 2:
                        continue
                    else:
                        R = sorted(S)
                        Q = family(induced(G, S), h)[0]
                        assert quasi(G, {R[i] for i in Q}, k)
                    assert all(sum((v-r) % n in S for r in range(n)) == m for v in range(n))
            # Separation h, absorption h-1. Expand one sink at each distance.
            h = k + 1
            n = h * (q + 1)
            G = cycle(n)
            K = set(range(0, n, h))
            D = dist(G)
            assert quasi(G, K, k, h)
            assert all(sum(0 < D[a][b] <= h+k for a in K) == 1 for b in K)
            assert max(loads(G, q, [F(1, n)] * n)) == F(q+1, h * len(K))
    print("Extremal rotation ratios and multistep returns passed")


def check_transfer():
    for q in range(2, 8):
        g = 2 * (q // 2 + 1)
        C = cycle(g)
        one = (frozenset(),)
        clone = subst(C, [one * 2] + [one] * (g-1))
        sharp = (C[0] | {g},) + C[1:] + (frozenset({1, 2}),)
        for G, equality in ((C, True), (clone, False), (sharp, True)):
            assert strong(G) and girth(G) == g
            assert game(G, 1, [0]*len(G)) <= F(1, g)
            val = game(G, q)
            assert val <= F(q+1, g) and (val == F(q+1, g)) == equality
            if equality:
                # Two alternating independent classes, E = F = 1.
                p = [F(1, g)] * g + [0]*(len(G)-g)
                assert min(scores(G, q, p)) == max(loads(G, q, p)) == val
        for s in (2, 3):
            g = q * (s+1)
            rows = list(map(set, cycle(g)))
            for i in range(s+1):
                rows[i].add(g)
            rows.extend([{j+1} for j in range(g, g+s-1)] + [{s+1}])
            G = tuple(map(frozenset, rows))
            assert girth(G) == g and min(dist(G)[g][:g]) == s
            assert max(loads(G, q, [F(1, g)] * g + [0]*s)) == 1
            assert game(G, q) < 1
    print("Open-neighborhood transfer, cycle equality and longer returns passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check_small_graphs()
    check_rotations()
    check_intervals()
    check_products()
    check_games()
    print("Smith labels, draw kernels and pursuit attractors passed")
    check_extremal()
    print("Sharp family, cardinality and minimax strategies passed")
    check_certificates()
    check_transfer()
    check_expansion()
    check_blindness()
    print("All exact checks passed")
