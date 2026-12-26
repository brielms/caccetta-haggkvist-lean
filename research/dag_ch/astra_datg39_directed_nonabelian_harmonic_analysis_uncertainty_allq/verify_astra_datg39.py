#!/usr/bin/env python3
"""Finite regression certificates for DATG 39. Run with Python 3 and -B -W error."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, gcd, lcm
from pathlib import Path
from resource import RUSAGE_SELF, getrusage


def _value2(a, b, c, d):
    """Column maximin and row minimax by the two affine envelopes."""
    den = a-b-c+d

    def points(num):
        yield Fraction(0)
        yield Fraction(1)
        if den and 0 < Fraction(num, den) < 1:
            yield Fraction(num, den)

    lo = max(min(a*t+b*(1-t), c*t+d*(1-t)) for t in points(d-b))
    hi = min(max(a*t+c*(1-t), b*t+d*(1-t)) for t in points(d-c))
    assert lo == hi
    return lo


def check_orbits():
    """Exhaust heavy two-way cyclic masks and test periodic lifts."""
    count = binding = 0
    for n in range(3, 9):
        all_masks = range(1, 1 << n)

        @lru_cache(None)
        def add(x, y):
            ans = 0
            for i in range(n):
                if x >> i & 1:
                    ans |= (y << i | y >> (n-i)) & ((1 << n)-1)
            return ans

        @lru_cache(None)
        def free(p, a, q):
            # All words of cost at most q on internal steps (1) and returns (2).
            prev, cur = 0, 1
            for _ in range(q):
                z = add(cur, a) | add(prev, p)
                if z & 1:
                    return False
                prev, cur = cur, z | 1
            return True

        for q in range(2, 2*n):
            heavy = [u for u in all_masks if q*u.bit_count() > n]
            interiors = [a for a in range(0, 1 << n, 2)
                         if q*a.bit_count() < n and free(0, a, q)]
            seen = {}
            for X in heavy:
                for Y in heavy:
                    p = add(X, Y)
                    if p & 1 or not free(p, 0, q):
                        continue
                    if p not in seen:
                        seen[p] = max(a.bit_count() for a in interiors if free(p, a, q))
                    a = seen[p]
                    b, c = q*X.bit_count(), q*Y.bit_count()
                    gap = n-1-q*a
                    assert 2*gap >= b+c-2*n
                    count += 1
                    binding += 2*gap == b+c-2*n
        add.cache_clear()
        free.cache_clear()
    assert count and binding
    for q in range(2, 16):
        r, h = q//2+1, q+1
        # C_r x C_h. Internal increment (0,1), cross full cosets 0 and 1.
        n = r*h
        Q = (1+q, q*h, q*h, 1+q)
        assert _value2(*Q)/n == Fraction(q+1, 2*r) <= 1
        for start in range(2):
            reached = {(start, 0, 0)}
            for _ in range(q):
                new = {(i, x, (y+1) % h) for i, x, y in reached}
                new.update((1-i, (x+i) % r, z) for i, x, _ in reached for z in range(h))
                assert (start, 0, 0) not in new
                reached = new
    print("Two-orbit cyclic heavy masks, binding inequalities", count, binding)


def _rank(mat):
    rows = [list(map(Fraction, row)) for row in mat]
    k = 0
    for j in range(len(rows[0])):
        p = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if p is None:
            continue
        rows[k], rows[p] = rows[p], rows[k]
        for i in range(k+1, len(rows)):
            if rows[i][j]:
                t = rows[i][j]/rows[k][j]
                rows[i] = [x-t*y for x, y in zip(rows[i], rows[k])]
        k += 1
    return k


def check_uncertainty():
    """Weighted, generally nonnormal, convolution on C_(q+1) x S3."""
    g = _inv_semidirect(3, 2, 2)
    for q in range(2, 10):
        m, n = q+1, 6*(q+1)
        for f in ([1]*6, [1, 2, 0, 4, 0, 0], [3, 0, 0, 0, 0, 0]):
            mass = sum(f)
            L = [[0]*6 for _ in range(6)]
            for i, row in enumerate(g):
                for j in range(6):
                    L[i][row[j]] = f[j]
            rank = m*_rank(L)
            s = sum(x > 0 for x in f)
            assert rank >= m and rank*s >= n
            assert (rank == m) == (min(f) == max(f))
            gram = [[sum(a*b for a, b in zip(u, v)) for v in L] for u in L]
            z = [[int(i == j) for j in range(6)] for i in range(6)]
            e2 = Fraction(n*sum(t*t for t in f), mass**2)
            assert rank >= e2 >= Fraction(n, s) > q
            for k in range(1, q//2+2):
                z = [[sum(z[i][t]*gram[t][j] for t in range(6))
                      for j in range(6)] for i in range(6)]
                moment = Fraction(m*sum(z[i][i] for i in range(6)), mass**(2*k))
                assert moment >= 1 + (e2-1)**k / (rank-1)**(k-1)
                if 2*k <= q:
                    assert moment >= 2
                if rank == m:
                    assert moment == rank
    print("Weighted uncertainty, even Schatten powers and equality cases passed")



def _inv_rank_check(mul, S, q, delta):
    """Exact trace, fourth Schatten moment, normality and tight full rank."""
    n, d = len(mul), len(S)
    # Left translations act transitively, so one row suffices for each identity.
    invS = {mul[s].index(0) for s in S}
    gram = [len(S.intersection(row[s] for s in S)) for row in mul]
    rev = [len(invS.intersection(row[s] for s in invS)) for row in mul]
    assert gram == rev and gram[0] == d and sum(gram) == d * d
    walks = [1] + [0] * (n - 1)
    for j in range(1, q + 1):
        nxt = [0] * n
        for v, count in enumerate(walks):
            if count:
                for s in S:
                    nxt[mul[v][s]] += count
        walks = nxt
        assert not walks[0] and sum(walks) == d ** j
        if j == 2:
            schatten4 = n * sum(x * x for x in gram)
            assert schatten4 == n * sum(x * x for x in walks)
            assert schatten4 >= d ** 4 and schatten4 <= n * d ** 3
    if delta:
        return
    # Bareiss elimination. A nonzero final pivot certifies full rational rank.
    rows = [[int(j in neighbors) for j in range(n)]
            for neighbors in ({row[s] for s in S} for row in mul)]
    prev = 1
    for k in range(n):
        pivot = next((i for i in range(k, n) if rows[i][k]), None)
        assert pivot is not None, (n, q, S)
        rows[k], rows[pivot] = rows[pivot], rows[k]
        top = rows[k]
        for i in range(k + 1, n):
            row = rows[i]
            for j in range(k + 1, n):
                row[j] = (top[k] * row[j] - row[k] * top[j]) // prev
            row[k] = 0
        prev = top[k]
    assert prev and prev % d == 0


def _inv_semidirect(a, b=1, u=1):
    """C_a semidirect C_b, the second generator acting by u."""
    assert pow(u, b, a) == 1 % a
    return tuple(tuple((i + pow(u, j, a) * k) % a + a * ((j + l) % b)
                       for l in range(b) for k in range(a))
                 for j in range(b) for i in range(a))


def _inv_subgroups(mul):
    """All subgroups by adjoining one generator, including nonnormal ones."""
    one = frozenset([0])
    seen, queue = {one}, [one]
    for H in queue:
        for x in set(range(len(mul))) - H:
            generators = H | {x}
            K, work = {0}, [0]
            for y in work:
                for z in generators:
                    t = mul[y][z]
                    if t not in K:
                        K.add(t)
                        work.append(t)
            K = frozenset(K)
            if K not in seen:
                seen.add(K)
                queue.append(K)
    return queue


def _inv_towers(mul):
    """Precompute cyclic quotients of each subgroup, then form all prefixes."""
    groups = _inv_subgroups(mul)

    @lru_cache(None)
    def quotients(H):
        result = set()
        for K in groups:
            if not K < H or len(H) < 4 * len(K):
                continue
            if any({mul[x][y] for y in K} != {mul[y][x] for y in K} for x in H):
                continue
            for x in H - K:
                power, cosets = x, []
                while power not in K:
                    cosets.append(frozenset(mul[power][y] for y in K))
                    power = mul[power][x]
                if len(K) * (1 + len(cosets)) == len(H):
                    result.add((K, tuple(cosets)))
        return result

    @lru_cache(None)
    def towers(H, q):
        result = {frozenset()}  # independent terminal block
        for K, cosets in quotients(H):
            m = 1 + len(cosets)
            prefix = frozenset()
            for r in range(1, (m - 1) // q + 1):
                prefix |= cosets[r - 1]
                result.add(prefix)
                if m == q * r + 1:
                    result.update(prefix | inner for inner in towers(K, q))
        return result

    return towers


def _inv_balls(mul, S, q):
    ball, sizes = {0}, []
    for _ in range(q):
        reached = {mul[x][s] for x in ball for s in S}
        if 0 in reached:
            return None
        ball = reached | {0}
        sizes.append(len(ball))
    return sizes


def _inv_census(mul):
    n = len(mul)
    G = frozenset(range(n))
    assert all(mul[0][x] == mul[x][0] == x and set(mul[x]) == G for x in G)
    assert all(mul[mul[x][y]][z] == mul[x][mul[y][z]] for x in G for y in G for z in G)
    inv = [row.index(0) for row in mul]
    orders = []
    for x in G:
        v, t = x, 1
        while v:
            v, t = mul[v][x], t + 1
        orders.append(t)
    towers = _inv_towers(mul)
    pairs = [(s, inv[s]) for s in G if s < inv[s]]
    counts = [0, 0, 0]  # q=2 tight, q>2 tight, positive subthreshold defect
    for q in range(2, n):
        ds = [d for d in range(1, (n - 1) // q + 1)
              if n - 1 - q * d <= max(0, q - 3)]
        if not ds:
            continue
        if q == 2:
            assert n % 2 and 2 * len(pairs) == n - 1
            candidates = product(*pairs)
        else:
            choices = tuple(x for x in range(n) if orders[x] > q)
            candidates = (S for d in ds for S in combinations(choices, d))
        actual = set()
        for candidate in candidates:
            S = frozenset(candidate)
            if any(inv[s] in S for s in S):
                continue
            balls = _inv_balls(mul, S, q)
            if balls is None:
                continue
            d, delta = len(S), n - 1 - q * len(S)
            _inv_rank_check(mul, S, q, delta)
            assert all(v >= 1 + j * d for j, v in enumerate(balls, 1))
            if not delta:
                assert balls == [1 + j * d for j in range(1, q + 1)]
            actual.add(S)
            counts[0 if q == 2 else 1 + int(delta > 0)] += 1
        if q == 2:
            assert len(actual) == 2 ** ((n - 1) // 2)
        else:
            expected = {S for S in towers(G, q) if len(S) in ds}
            assert expected == actual, (n, q, actual ^ expected)
    return tuple(counts)


def check_inverse():
    # Counts refer to labelled connection sets, before dividing by automorphisms.
    categories = [
        [(n, 1, 1) for n in range(2, 22)],
        [(2, 2, 1), (2, 4, 1), (3, 3, 1), (2, 6, 1),
         (2, 8, 1), (4, 4, 1), (3, 6, 1), (2, 10, 1)],
        [(3, 2, 2), (4, 2, 3), (5, 2, 4), (3, 4, 2),
         (4, 4, 3), (3, 6, 2), (5, 4, 2), (7, 3, 2)]]
    totals = []
    for family in categories:
        counts = [_inv_census(_inv_semidirect(*spec)) for spec in family]
        totals.append(tuple(map(sum, zip(*counts))))
    assert totals == [(2046, 348, 938), (16, 28, 54), (1024, 8, 2)]
    for q in range(3, 14):
        for d in range(2, 8):
            n = q * (d + 1) - 1
            S = set(range(1, d)) | {d + 1}
            sizes = _inv_balls(_inv_semidirect(n), S, q)
            assert sizes is not None and sizes[1] == 2 * d + 2
            assert n - 1 - q * len(S) == q - 2
    print('Cayley census (tournaments, other tight, positive small defect)', totals)



def check_energy_law():
    """Exact additive-energy defect, via coset counts and explicit tournament scores."""
    def interval(d):
        return (2*d**3+d)//3

    def energy(A, n):
        corr = [0]*n
        for a in A:
            for b in A:
                corr[(a-b) % n] += 1
        return sum(x*x for x in corr)

    for q in range(2, 13):
        for s in range(1, 7):
            b = q*s+1
            child = set(range(1, s+1))
            assert energy(child, b) == interval(s)
            for r in range(1, 6):
                m, d = q*r+1, b*r+s
                A = {m*x for x in child} | {x+m*y for x in range(1, r+1)
                                            for y in range(b)}
                assert m*b == q*d+1 and len(A) == d
                delta = energy(A, m*b)-interval(d)
                assert 3*delta == r*b*s*((q*q-6*q+6)*s+2*(q-3))
                assert (delta > 0 if q >= 5 else delta <= 0)
    for d in range(1, 9):
        n = 2*d+1
        for bits in range(1 << d):
            S = {n-x if (bits >> (x-1)) & 1 else x for x in range(1, d+1)}
            scores = [sum((y-x) % n in S for y in S) for x in S]
            inbound = {n-x for x in S}
            reverse = [sum((x-y) % n in S for y in inbound) for x in inbound]
            E = energy(S, n)
            assert E == d*d+sum(z*z for z in scores+reverse) <= interval(d)
            assert (E == interval(d)) == (sorted(scores) == sorted(reverse) == list(range(d)))
    print("Energy defect: 330 two-layer towers and 510 tournament masks")




def check_blindness():
    """Audit the free Heisenberg switches over the rational group ring."""
    def child(q):
        n = 2*q + 1
        c = n + 4
        rows = [{(i+1) % n, (i+2) % n} for i in range(n)]
        heads = (0, 3, 4)
        children = []
        for switched in (False, True):
            graph = rows + [
                {1, 2} | {j for i, j in enumerate(heads, 1)
                          if (a in (0, i)) != switched} for a in range(4)]
            assert all(i not in graph[i] for i in range(c))
            reach = {0}
            for _ in range(q):
                reach = {j for i in reach for j in graph[i]}
                assert 0 not in reach and max(reach) < n
            children.append(graph)

        # R is circulant. Solve r M = e_0^T with r_j = A_j r_0 + B_j r_1.
        aa, bb = [1, 0], [0, 1]
        for seq in (aa, bb):
            for _ in range(2, n):
                seq.append(-q*(seq[-1] + seq[-2]))
        u, v = 1 + q*(aa[-1]+aa[-2]), q*(bb[-1]+bb[-2])
        w, z = q*(1+aa[-1]), 1 + q*bb[-1]
        det = u*z - v*w
        r = [Fraction(z*a-w*b, det) for a, b in zip(aa, bb)]
        assert all(r[i]+q*(r[i-1]+r[i-2]) == (i == 0) for i in range(n))
        a = [int(i == 0)-r[i] for i in range(n)]
        assert all(a[i]+q*(a[i-1]+a[i-2]) == q*int(i in (1, 2))
                   for i in range(n))
        j = a.index(max(a))
        t = 1 / (n*a[j])
        assert 0 < t <= Fraction(1, q)
        b = Fraction(1, n)
        beta = 1 / (1 + t*b)
        assert 0 < beta < 1
        strategies = [
            ([b]*n + [0]*4, [b]*n + [0]*4, Fraction(1)),
            ([b+t*r[(j-i) % n] for i in range(n)] + [0]*4,
             [b-t*s for s in a] + [t, 0, 0, 0], beta)]
        certs = []
        for graph, (cover, packing, alpha) in zip(children, strategies):
            assert min(cover+packing) >= 0
            assert sum(cover)*alpha == sum(packing)*alpha == 1
            x, y = ([alpha*s for s in vec] for vec in (cover, packing))
            forward = [x[i]+q*sum(x[j] for j in row)
                       for i, row in enumerate(graph)]
            backward = [y[j]+q*sum(y[i] for i, row in enumerate(graph) if j in row)
                        for j in range(c)]
            assert min(forward) == max(backward) == alpha
            certs.append((alpha, x, y, forward, backward))
        # W=2U. Check W^2=4I, WJ=JW=2J and WH_-=H_+W.
        W = [[2*int(i == j) if min(i, j) < n else 1-2*int(i == j)
              for j in range(c)] for i in range(c)]
        h0, h1 = children
        assert h0 != h1
        for i in range(c):
            assert sum(W[i]) == 2
            for j in range(c):
                assert W[i][j] == W[j][i]
                assert sum(W[i][s]*W[s][j] for s in range(c)) == 4*int(i == j)
                assert sum(W[i][s] for s in range(c) if j in h0[s]) == sum(
                    W[s][j] for s in h1[i])
        return children, certs

    def base(q):
        m = q+1
        group = [(x, y, z) for x in range(m) for y in range(m) for z in range(m)]
        e = (0, 0, 0)

        def mul(g, h):
            x, y, z = g
            a, b, c = h
            return ((x+a) % m, (y+b) % m, (z+c+x*b) % m)

        def inv(g):
            x, y, z = g
            return ((-x) % m, (-y) % m, (x*y-z) % m)

        def coords(g):
            x, y, z = g
            return x, (z-x*y) % m, y

        S = {g for g in group if next((s for s in (g[0], g[2], g[1]) if s), 0) == 1}
        d = len(S)
        assert d == m*m + m + 1 and q*d + 1 == len(group)
        assert all(mul(g, inv(g)) == mul(inv(g), g) == e for g in group)
        u, v = (2, 0, 0), (0, 1, 0)
        assert v in S and mul(mul(u, v), inv(u)) == (0, 1, 2) not in S
        assert len(set(map(coords, group))) == len(group)
        # Coefficients of S^j and SS* in Z[G].
        power = {e: 1}
        seen = {e}
        for j in range(1, m+1):
            new = {}
            for g, a in power.items():
                for s in S:
                    h = mul(g, s)
                    new[h] = new.get(h, 0) + a
            power = new
            assert sum(power.values()) == d**j
            assert (e in power) == (j == m)
            seen.update(power)
        assert len(seen) == len(group)
        overlap = Counter(mul(s, inv(t)) for s in S for t in S)
        assert overlap[e] == d and sum(overlap.values()) == d*d
        hist = Counter((int(g == e), int(g in S), int(inv(g) in S), overlap[g])
                       for g in group)
        assert all(not (f and b) for _, f, b, _ in hist)
        adj = None
        if m <= 5:
            adj = []
            for g in group:
                row = {i for i, h in enumerate(group) if mul(inv(g), h) in S}
                cg = coords(g)
                assert row == {i for i, h in enumerate(group)
                               if next(((b-a) % m for a, b in zip(cg, coords(h))
                                        if b != a), 0) == 1}
                assert len(row) == d
                adj.append(row)
            assert all(len(adj[0] & row) == overlap[group[i]] for i, row in enumerate(adj))
        return d, hist, adj

    def c4(graph, n, d, hist):
        # A=I_n (x) H + K (x) J_c. Group differences suffice for row Grams.
        c = len(graph)
        N = n*c
        degrees = [d*c+len(row) for row in graph]
        density = Fraction(n*sum(degrees), N*N)
        a, b = density.numerator, density.denominator
        total = 0
        for (same, f, rev, common), mult in hist.items():
            for i, row in enumerate(graph):
                for j, other in enumerate(graph):
                    gram = (same*len(row & other) + rev*len(row) +
                            f*len(other) + c*common)
                    gram_num = b*b*gram-a*b*(degrees[i]+degrees[j])+N*a*a
                    total += mult*gram_num**2
        return density, Fraction(n*total, (N*b)**4)

    def physical(graph, adj, q, x, y, value, density, expected):
        c, n = len(graph), len(adj)
        N = c*n
        rows = []
        for g in range(n):
            outer = sum(((1 << c)-1) << (h*c) for h in adj[g])
            rows.extend(outer | sum(1 << (g*c+j) for j in row) for row in graph)
        cols = [0]*N
        for i, row in enumerate(rows):
            while row:
                bit = row & -row
                cols[bit.bit_length()-1] |= 1 << i
                row -= bit
        for edges in (rows, cols):
            seen, todo = 1, 1
            while todo:
                bit = todo & -todo
                nxt = edges[bit.bit_length()-1] & ~seen
                seen |= nxt
                todo = (todo ^ bit) | nxt
            assert seen.bit_count() == N
        for i, row in enumerate(rows):
            reach = row
            for step in range(1, q+1):
                assert not reach & (1 << i)
                if step < q:
                    nxt = 0
                    while reach:
                        bit = reach & -reach
                        nxt |= rows[bit.bit_length()-1]
                        reach -= bit
                    reach = nxt
        def scores(edges, weights):
            law = [t/n for t in weights]*n
            assert sum(law) == 1
            scale = lcm(*(t.denominator for t in law))
            law = [int(t*scale) for t in law]
            for i, row in enumerate(edges):
                score = law[i]
                while row:
                    bit = row & -row
                    score += q*law[bit.bit_length()-1]
                    row -= bit
                yield Fraction(score, scale)
        assert min(scores(rows, x)) == max(scores(cols, y)) == value
        deg = [r.bit_count() for r in rows]
        assert Fraction(sum(deg), N*N) == density
        a, b = density.numerator, density.denominator
        total = sum((b*b*(r & s).bit_count()-a*b*(deg[i]+deg[j])+N*a*a)**2
                    for i, r in enumerate(rows) for j, s in enumerate(rows))
        assert Fraction(total, (N*b)**4) == expected

    for q in (2, 3, 4, 5, 6, 8, 10):
        n = (q+1)**3
        d, hist, adj = base(q)
        children, certs = child(q)
        moments, values = [], []
        for graph, (alpha, x, y, forward, backward) in zip(children, certs):
            value = (q*d+alpha)/n
            assert min((z+q*d)/n for z in forward) == value
            assert max((z+q*d)/n for z in backward) == value
            values.append(value)
            density, moment = c4(graph, n, d, hist)
            moments.append((density, moment))
            if n*len(graph) <= 750:
                physical(graph, adj, q, x, y, value, density, moment)
        assert values[0] == 1 > values[1] > 0
        assert moments[0] == moments[1] and moments[0][1] > 0
    print("Heisenberg switch: 7 group rings, exact games and centered C4, 2 expanded pairs audited")




def check_fourier():
    """Cyclic S3 layers, nonconstant stabilizers, integral Peter-Weyl bases."""
    G = list(permutations(range(3)))
    e = G[0]

    def mul(g, h):
        return tuple(g[i] for i in h)

    def det(A):
        # Bareiss with exact divisions, including a possible row exchange.
        a = [row[:] for row in A]
        n, prev, sign = len(a), 1, 1
        for k in range(n-1):
            t = next((t for t in range(k, n) if a[t][k]), None)
            if t is None:
                return 0
            if t != k:
                a[t], a[k] = a[k], a[t]
                sign = -sign
            pivot = a[k][k]
            for i in range(k+1, n):
                for j in range(k+1, n):
                    a[i][j], rem = divmod(a[i][j]*pivot-a[i][k]*a[k][j], prev)
                    assert rem == 0
            prev = pivot
        return sign*a[-1][-1]

    def shifted(A, z):
        return det([[int(i == j) + z*x for j, x in enumerate(row)]
                    for i, row in enumerate(A)])

    def traces(A, length):
        n = len(A)
        nz = [[(j, a) for j, a in enumerate(row) if a] for row in A]
        P, out = A, []
        for _ in range(length):
            out.append(sum(P[i][i] for i in range(n)))
            P = [[sum(a*P[j][k] for j, a in row) for k in range(n)] for row in nz]
        return out

    def equalizer(Q):
        # Diagonal plus one directed cycle. Propagate z_i = a_i*z_0 + b_i.
        n, seq = len(Q), [(Fraction(1), Fraction(0))]
        i = 0
        for _ in range(n):
            j, = [k for k, s in enumerate(Q[i]) if k != i and s]
            a, b = seq[-1]
            seq.append((-Q[i][i]*a/Q[i][j], (1-Q[i][i]*b)/Q[i][j]))
            i = j
        assert i == 0
        a, b = seq.pop()
        z0 = b/(1-a)
        z = [0]*n
        for a, b in seq:
            z[i] = a*z0 + b
            i, = [k for k, s in enumerate(Q[i]) if k != i and s]
        assert min(z) > 0 and all(sum(t*s for t, s in zip(row, z)) == 1 for row in Q)
        return z

    # Coordinates in the standard module are relative to e0-e2, e1-e2.
    def act(rho, g, v):
        if rho == 0:
            return v
        if rho == 1:
            parity = sum(g[i] > g[j] for i in range(3) for j in range(i+1, 3))
            return ((-1)**parity*v[0],)
        x = (*v, -sum(v))
        return tuple(x[g.index(i)] for i in range(2))

    for q in (2, 3, 5, 7, 10):
        L = q+1
        k = [0, 0]+[i % 3 for i in range(2, L)]
        H = [[e] if i < 2 else [g for g in G if g[t] == t] for i, t in enumerate(k)]
        reps = [[g for g in G if g == min(mul(g, h) for h in hs)] for hs in H]
        sizes = list(map(len, reps))
        verts = [(i, g) for i, gs in enumerate(reps) for g in gs]
        N = len(verts)
        masks = [{e, (0, 2, 1), (1, 2, 0)}] + [
            {s for s in G if s[k[(i+1) % L]] != k[i]} for i in range(1, L)]
        for i, mask in enumerate(masks):
            assert {mul(mul(h, s), t) for h in H[i] for s in mask
                    for t in H[(i+1) % L]} == mask
        A = [[int(j == (i+1) % L and (h in {mul(g, s) for s in masks[0]}
                  if i == 0 else g[k[i]] != h[k[j]])) for j, h in verts] for i, g in verts]
        for T in (A, list(zip(*A))):
            seen, queue = {0}, [0]
            for i in queue:
                for j, flag in enumerate(T[i]):
                    if flag and j not in seen:
                        seen.add(j)
                        queue.append(j)
            assert len(seen) == N
        # Intertwine each repetition of each block by its matrix coefficients.
        columns, blocks = [], []
        for rho, d in enumerate((1, 1, 2)):
            bases = []
            for i in range(L):
                if rho == 0 or (rho == 1 and i < 2):
                    basis = [(1,)]
                elif rho == 1:
                    basis = []
                elif i < 2:
                    basis = [(1, 0), (0, 1)]
                else:
                    basis = [tuple(3*int(t == k[i])-1 for t in range(2))]
                assert all(act(rho, h, b) == b for h in H[i] for b in basis)
                bases.append(basis)
            labels = [(i, b) for i, bs in enumerate(bases) for b in bs]
            B = [[0]*len(labels) for _ in labels]
            for col, (j, b) in enumerate(labels):
                i = (j-1) % L
                raw = [sum(act(rho, s, b)[a] for s in masks[i]) for a in range(d)]
                # Unnormalized block, similar by orbit scaling to the unitary block.
                coeffs = [x // len(H[j]) for x in raw]
                if len(bases[i]) == 1 and d == 2:
                    coeffs = [coeffs[0] // bases[i][0][0]]
                assert all(raw[a] == len(H[j])*sum(c*u[a] for c, u in zip(coeffs, bases[i]))
                           for a in range(d))
                for c, u in zip(coeffs, bases[i]):
                    B[labels.index((i, u))][col] = c
            for a in range(d):
                F = [[act(rho, g, b)[a] if i == j else 0 for j, b in labels] for i, g in verts]
                columns.extend(zip(*F))
                for v, row in enumerate(A):
                    for t in range(len(labels)):
                        assert sum(F[w][t] for w in range(N) if row[w]) == sum(
                            x*B[w][t] for w, x in enumerate(F[v]))
            blocks.append((d, B))
        assert len(columns) == N and det([list(col) for col in columns]) != 0
        moments = traces(A, 2*L)
        assert not any(moments[:q]) and moments[q] > 0
        parts = [traces(B, 2*L) for _, B in blocks]
        assert parts[2][q] != 0
        assert moments == [sum(d*r[t] for (d, _), r in zip(blocks, parts)) for t in range(2*L)]
        for z in (-2, 1, q):
            expected = 1
            for d, B in blocks:
                expected *= shifted(B, z)**d
            assert shifted(A, z) == expected
        Q = [[Fraction(int(i == j)+q*t, sizes[j]) for j, t in enumerate(row)]
             for i, row in enumerate(blocks[0][1])]
        assert all(Q[i][(i+1) % L] == (Fraction(q, 2) if i == 0 else Fraction(2*q, 3))
                   for i in range(L))
        x, y = equalizer(Q), equalizer(list(zip(*Q)))
        assert sum(x) == sum(y) > 1
        for T, z in ((A, x), (list(zip(*A)), y)):
            law = [z[i]/sizes[i] for i, _ in verts]
            assert sum(law) == sum(z)
            assert all(law[i]+q*sum(t for t, flag in zip(law, row) if flag) == 1
                       for i, row in enumerate(T))
    print("S3 cosets: integral intertwiners, traces, shifted determinants and equalizers")


def check_cubes():
    """Full-cube counts and centered powers by direct intersection."""
    def sample(n, add, S, k):
        s = len(S)
        raw = centered = 0
        for shifts in product(range(n), repeat=k-1):
            hits = []
            for x in range(n):
                sites = [x]
                for h in shifts:
                    sites += [add(y, h) for y in sites]
                hits.append(sum(y in S for y in sites))
            b = 1 << (k-1)
            raw += hits.count(b)**2
            centered += sum((n-s)**j*(-s)**(b-j) for j in hits)**2
        assert centered >= 0
        if k == 2:
            assert centered == n**4*raw-n**3*s**4
        return raw, Fraction(centered, n**(k+1+2**k))

    for q in range(2, 9):
        for d in range(1, 6):
            n = q*d+1
            for k in range(2, 5 if n < 14 else 4):
                raw, centered = sample(n, lambda x, y: (x+y) % n, set(range(1, d+1)), k)
                assert raw == sum(comb(k, j)*2**j*comb(d, j+1) for j in range(k+1))
                assert centered > 0
    for q in range(2, 7):
        p = 3
        n = (q+1)*p*p

        def add(x, y):
            return ((x//9+y//9) % (q+1))*9 + ((x//3+y//3) % p)*p + (x+y) % p

        S = {9+t*p+(t*t % p) for t in range(p)}
        for k in (2, 3):
            raw, centered = sample(n, add, S, k)
            assert raw == p*(1+k*(p-1)) and centered > 0
    print("Ordinary and centered interval and quadratic cube powers passed")


def check_rigidity():
    """Test the cutoff, the sharp singular floor and the prime mode count."""
    def posdef(rows):
        # Leading minors of q^2 AA* - I by fraction-free elimination.
        v = [[q*q*len(x & y)-int(i == j) for j, y in enumerate(rows)]
             for i, x in enumerate(rows)]
        prev = 1
        for k in range(len(v)):
            pivot = v[k][k]
            assert pivot > 0
            for i in range(k+1, len(v)):
                for j in range(k+1, i+1):
                    z, rem = divmod(pivot*v[i][j]-v[i][k]*v[j][k], prev)
                    assert not rem
                    v[i][j] = v[j][i] = z
            prev = pivot

    def prime(p):
        return p > 1 and all(p % i for i in range(2, p) if i*i <= p)

    for q in range(2, 11):
        for d in range(1, 6):
            n = q*d+1
            posdef([{(i+j) % n for j in range(1, d+1)} for i in range(n)])
        b = q+1
        p = next(p for p in range(b+1, 2000, b) if prime(p))
        # The centered norm test from the quadratic family, with c_q=q-1+i
        # for q>2. The even extension exponent makes the upper bound rational.
        root = p**(q+1)
        den = 1+q*root**2
        num = 1+q*p**(q-1)*root
        assert ((q-1)**2+int(q > 2))*num**(2*(q-2)) <= den**(2*(q-2))
        if q > 2:
            d = next(i for i in range(2, 2*p+3)
                     if (q*(i+1)-1) % p == 0 and (q*(i+1)-1) % (p*p))
            n = q*(d+1)-1
            # A splitting prime p supports a nontrivial automorphism of order b.
            u = next(i for i in range(1, n, n//p)
                     if pow(i, b, n) == 1 and all(pow(i, k, n) != 1 for k in range(1, b)))
            # Check the inner balls in Z/n and count complete outer fibers.
            S = set(range(1, d)) | {d+1}
            ball = {0}
            for j in range(1, q+1):
                reached = {(x+y) % n for x in ball for y in S}
                assert 0 not in reached
                ball = reached | {0}
                if j == 2:
                    assert 2*n+len(ball) == 2*(n+d)+2
            assert u != 1 and b*n-q*(n+d)-1 == q-2
        for c, t in ((1, 1), (1, 2), (2, 1), (2, 2)):
            if c*t-1 >= q-2:
                continue
            for r in range(1, 4):
                m = q*r+c
                rows = [[int(1 <= (j-i) % m <= r) for j in range(m)] for i in range(m)]
                assert m*t-_rank(rows) == m*(t-1)+gcd(m, r)-1

    # Represent Z[zeta_p] by cyclic coefficient lists, with the constant
    # list spanning the kernel. A phase shift is an exact permutation.
    cases = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for s in range(1, (p-1)//2+1):
            k = (s-1)//2
            indices = list(range((p-1)//2, (p-1)//2-k, -1))
            assert all(p < 4*j < 2*p for j in indices)
            roots = [i for j in indices for i in (j, -j)]
            # Evaluate the factored mask at each mode without real approximations.
            zeros = []
            for a in range(p):
                v = [int(i == a) for i in range(p)]
                for e in roots:
                    v = [v[(i-a) % p]-v[(i-e) % p] for i in range(p)]
                if not s % 2:
                    v = [v[i]+v[(i-a) % p] for i in range(p)]
                if len(set(v)) == 1:
                    zeros.append(a)
            assert set(zeros) == {e % p for e in roots}
            assert p-len(zeros) == p+1-s+int(s % 2 == 0)
            cases += 1
    print("Singular floors, terminal ranks, first defects and prime cyclotomic cases", cases)


def check_compressions():
    """One-cell losses, non-Abelian examples and the short-cycle norm test."""
    for q in range(2, 12):
        for m in (1, q+1):
            # m sources have singleton open neighborhood, the sink.
            avg = Fraction(m+1+q*m, (m+1)**2)
            assert _value2(Fraction(1, m), q, 0, 1) == 1
            assert (avg < 1) == (m > 1)
            assert (avg > 1) == (m == 1 and q > 2)
        assert _value2(1, q, 0, 1) == 1  # a one-way join of two tight cycles
        # Periodic joins over C_r, independent non-Abelian factor S3.
        # Internal step (0,1,g) on C_r x C_(q+1) x S3 need not factor.
        r = q//2+1
        g = _inv_semidirect(3, 2, 2)
        assert g[1][3] != g[3][1]
        h = 6*(q+1)
        n = r*h
        # Trivial stabilizer and the full S3 stabilizer respectively.
        # Enumerate the row orbits from their basepoints.
        sizes = [n, n//6]
        for i in (0, 1):
            masks = [{(0, 1, 3)}, {(0, 1, z) for z in range(6)}]
            reached = {(0, 0, 0)}
            for _ in range(q):
                reached = {((u+x) % r, (v+y) % (q+1), g[w][z])
                           for u, v, w in reached for x, y, z in masks[i]}
                assert all(v for _, v, _ in reached)
            # For either source the mixed clock advances by one per two joins.
            assert all(k % r for k in range(1, q//2+1))
            assert len(masks[i])*sizes[i] == n
        a, d = 1+q, 6*(1+q)
        assert _value2(a, q*h, q*h, d) <= n
        assert min(n-a, n-d) >= q*h-n
        # On clock-constant fibers the cross-block product is the shift / r^2.
        # Its centered trace cancels the constant trace for all short repetitions.
        clock = [[int(j == (i+1) % r) for j in range(r)] for i in range(r)]
        C = [[r*x-1 for x in row] for row in clock]
        Z = [[int(i == j) for j in range(r)] for i in range(r)]
        for k in range(1, q//2+1):
            Z = [[sum(Z[i][t]*C[t][j] for t in range(r)) for j in range(r)]
                 for i in range(r)]
            assert sum(Z[i][i] for i in range(r)) == -r**k
            assert sum(x*x for row in Z for x in row) == (r-1)*r**(2*k)
    print("Compression losses, non-Abelian quotient bounds and clock traces passed")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_fourier()
    check_orbits()
    check_compressions()
    check_uncertainty()
    check_inverse()
    check_rigidity()
    check_energy_law()
    check_cubes()
    check_blindness()
    assert not list(Path(__file__).parent.rglob('__pycache__'))
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    assert rss < 600000  # Linux reports KiB
    print("All checks passed. Peak RSS (KiB)", rss)


if __name__ == '__main__':
    main()
