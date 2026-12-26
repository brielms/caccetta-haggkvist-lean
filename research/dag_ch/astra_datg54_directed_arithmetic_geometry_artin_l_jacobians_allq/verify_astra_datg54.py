#!/usr/bin/env python3
"""Exact finite checks for DATG 54. No third-party dependencies."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, prod


def zeros(n):
    return [[0] * n for _ in range(n)]


def eye(n, scalar=1):
    return [[scalar * (i == j) for j in range(n)] for i in range(n)]


def matrix(n, edges):
    a = zeros(n)
    for i, j in edges:
        a[i][j] += 1
    return a


def tr(a):
    return [list(r) for r in zip(*a)]


def mv(a, x):
    return [sum(u * v for u, v in zip(r, x)) for r in a]


def mm(a, b):
    out = [[0] * len(b[0]) for _ in a]
    for i, row in enumerate(a):
        target = out[i]
        for j, x in enumerate(row):
            if x:
                for k, y in enumerate(b[j]):
                    target[k] += x * y
    return out


def add(a, b, factor=1):
    return [[x + factor * y for x, y in zip(r, s)] for r, s in zip(a, b)]


def score(a, q):
    return add(eye(len(a)), a, q)


def lap(a):
    return [[sum(row) * (i == j) - x for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def minor(a, i):
    return [row[:i] + row[i+1:] for j, row in enumerate(a) if i != j]


def det(a):
    """Bareiss elimination with checked divisions."""
    b = [list(row) for row in a]
    n, prev, sign = len(b), 1, 1
    if not n:
        return 1
    for i in range(n-1):
        if not b[i][i]:
            j = next((j for j in range(i+1, n) if b[j][i]), n)
            if j == n:
                return 0
            b[j], b[i] = b[i], b[j]
            sign = -sign
        pivot, row = b[i][i], b[i]
        for r in b[i+1:]:
            z = r[i]
            for k in range(i+1, n):
                v, rem = divmod(pivot * r[k] - z * row[k], prev)
                assert rem == 0
                r[k] = v
            r[i] = 0
        prev = pivot
    return sign * b[-1][-1]


def smith(a):
    """Positive nonunit Smith factors via integral row and column operations."""
    b = [list(r) for r in a]
    ans = []
    m, n = len(b), len(b[0]) if b else 0
    for k in range(min(m, n)):
        loc = next(((i, j) for i in range(k, m) for j in range(k, n) if b[i][j]), None)
        if loc is None:
            break
        i, j = loc
        b[k], b[i] = b[i], b[k]
        for row in b:
            row[k], row[j] = row[j], row[k]
        while True:
            i = next((i for i in range(k+1, m) if b[i][k]), None)
            if i is not None:
                d = b[i][k] // b[k][k]
                b[i] = [x - d * y for x, y in zip(b[i], b[k])]
                if b[i][k]:
                    b[k], b[i] = b[i], b[k]
                continue
            j = next((j for j in range(k+1, n) if b[k][j]), None)
            if j is not None:
                d = b[k][j] // b[k][k]
                for row in b:
                    row[j] -= d * row[k]
                if b[k][j]:
                    for row in b:
                        row[k], row[j] = row[j], row[k]
                continue
            i = next((i for i in range(k+1, m)
                      if any(t % b[k][k] for t in b[i][k+1:])), None)
            if i is None:
                break
            b[k] = [x + y for x, y in zip(b[k], b[i])]
        if abs(b[k][k]) > 1:
            ans.append(abs(b[k][k]))
    assert all(v % u == 0 for u, v in zip(ans, ans[1:]))
    return ans


def poly(a):
    """det(I-uA) in increasing powers, padded through the matrix order."""
    n = len(a)
    powers, traces, coeff = eye(n), [0], [1]
    for k in range(1, n+1):
        powers = mm(a, powers)
        traces.append(sum(powers[i][i] for i in range(n)))
        c, rem = divmod(-sum(coeff[k-j] * traces[j] for j in range(1, k+1)), k)
        assert not rem
        coeff.append(c)
    return tuple(coeff)


def mul(f, g):
    r = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            r[i+j] += x*y
    return tuple(r)


def value(f, t):
    v = 0
    for x in reversed(f):
        v = v * t + x
    return v


def evaluate_matrix(coeff, a):
    r = zeros(len(a))
    for x in reversed(coeff):
        r = mm(a, r)
        for i in range(len(a)):
            r[i][i] += x
    return r


def companion(f):
    assert f[-1] == 1
    n = len(f) - 1
    c = zeros(n)
    for i in range(n):
        if i:
            c[i][i-1] = 1
        c[i][-1] = -f[i]
    return c


def strong(a):
    for b in (a, tr(a)):
        queue = [0]
        seen = {0}
        for i in queue:
            for j, e in enumerate(b[i]):
                if e and j not in seen:
                    seen.add(j)
                    queue.append(j)
        if len(seen) != len(a):
            return False
    return True


def free(a, q):
    out = [{j for j, x in enumerate(r) if x} for r in a]
    for root in range(len(a)):
        layer = {root}
        for _ in range(q):
            layer = {j for i in layer for j in out[i]}
            if root in layer:
                return False
    return True


def prime_graph(a):
    """Close each pair under exterior vertices distinguishing its members."""
    n = len(a)
    out, inc = [[sum((x != 0) << j for j, x in enumerate(row)) for row in b]
                for b in (a, tr(a))]
    connected = strong(a)
    for i, j in combinations(range(n), 2):
        if connected and (not out[i] & out[j] or not inc[i] & inc[j]):
            continue
        s, todo = 1 << i, 1 << j
        while todo:
            bit = todo & -todo
            v = bit.bit_length() - 1
            s |= bit
            todo = (todo | (out[v] ^ out[i]) | (inc[v] ^ inc[i])) & ~s
        if s.bit_count() < n:
            return False
    return True


def smat(g):
    return [[int(g[j] == i) - int(g[2] == i) for j in range(2)] for i in range(2)]


def interval(n, d):
    return matrix(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))


def valuation(a, p):
    assert a
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v


def twisted(n, edges, rep, edge_space=False):
    size = len(rep(edges[0][2]))
    a = zeros((len(edges) if edge_space else n)*size)
    for e, (x, y, g) in enumerate(edges):
        i = e if edge_space else x
        cols = [k for k, (z, _, _) in enumerate(edges) if y == z] if edge_space else [y]
        for j in cols:
            for s, row in enumerate(rep(g)):
                for t, u in enumerate(row):
                    a[i*size+s][j*size+t] += u
    return a


def compose(g, h):
    return tuple(g[i] for i in h)


def sign(g):
    return (-1)**sum(g[i] > g[j] for i, j in combinations(range(3), 2))


def check_artin():
    group = list(permutations(range(3)))
    one, swap, turn = group[0], (1, 0, 2), (1, 2, 0)
    for a, b in product(group, repeat=2):
        assert mm(smat(a), smat(b)) == smat(compose(a, b))
    subgroup = {one, swap}
    reps = [one, turn, compose(turn, turn)]

    def induced(g, alternating):
        b = zeros(3)
        for i, x in enumerate(reps):
            for j, y in enumerate(reps):
                for h in subgroup:
                    if compose(x, g) == compose(h, y):
                        b[i][j] = sign(h) if alternating else 1
        return b

    def regular(g):
        return matrix(6, ((i, group.index(compose(x, g))) for i, x in enumerate(group)))

    for q in (2, 3, 5):
        n = 2*q+1
        edges = [(i, (i+j) % n, (swap if j == 1 else turn) if (i+j) % n == 0 else one)
                 for i in range(n) for j in (1, 2)]
        reps3 = [lambda g: [[1]], lambda g: [[sign(g)]], smat]
        blocks = [twisted(n, edges, rep) for rep in reps3]
        f, s, h = (poly(b) for b in blocks)
        assert blocks[0] == interval(n, 2)
        for b, rep in zip(blocks, reps3):
            assert poly(twisted(n, edges, rep, True)) == poly(b) + (0,)*len(b)
        lift = twisted(n, edges, regular)
        assert strong(lift) and free(lift, q)
        z = mul(mul(f, s), mul(h, h))
        assert poly(lift) == z
        assert value(z, -q) == det(score(lift, q)) != 0
        for cover, sheets in ((lift, 6), (twisted(n, edges, lambda g: induced(g, 0)), 3)):
            lifted_score = score(cover, q)
            assert set(map(sum, lifted_score)) == set(map(sum, tr(lifted_score))) == {n}
            totals = list(range(1, n+1))
            w = [0]*(n*sheets)
            for i, mass in enumerate(totals):
                w[i*sheets+(i % sheets)] = mass
            y = mv(lifted_score, w)
            assert [sum(y[i*sheets:(i+1)*sheets]) for i in range(n)] == mv(
                score(blocks[0], q), totals)
        for alt, lin in enumerate((f, s)):
            mid = twisted(n, edges, lambda g: induced(g, alt))
            assert poly(mid) == mul(lin, h)
            if not alt:
                assert strong(mid) and free(mid, q)
        tree = det(minor(lap(blocks[0]), 0))
        norm = det(add(eye(n, 2), blocks[1], -1))
        norm *= det(add(eye(2*n, 2), blocks[2], -1))**2
        assert 6 * det(minor(lap(lift), 0)) == tree * norm
        assert value(z, Fraction(1, 2)) == 0
        deriv = value([i*c for i, c in enumerate(z)][1:], Fraction(1, 2))
        assert -deriv * 2**(6*n-2) == n*tree*norm
        check_primes(n, edges, blocks, q)


def check_primes(n, edges, blocks, q):
    """Direct primitive necklaces against character inversion with powers removed."""
    out = [[] for _ in range(n)]
    for e, (x, y, g) in enumerate(edges):
        out[x].append((e, y, g))
    direct = Counter()
    powers = [eye(len(a)) for a in blocks]
    for length in range(1, q+6):
        for start in range(n):
            todo = [(start, (0, 1, 2), ())]
            while todo:
                v, g, word = todo.pop()
                if len(word) == length:
                    if v == start and all(word < word[j:]+word[:j] for j in range(1, length)):
                        direct[length, sum(i == j for i, j in enumerate(g))] += 1
                    continue
                for e, y, label in out[v]:
                    todo.append((y, compose(g, label), word+(e,)))
        powers = [mm(a, x) for a, x in zip(blocks, powers)]
        traces = [sum(x[i][i] for i in range(len(x))) for x in powers]
        for c, size, chars in ((3, 1, (1, 1, 2)), (1, 3, (1, -1, 0)), (0, 2, (1, 1, -1))):
            total, rem = divmod(size * sum(a*b for a, b in zip(traces, chars)), 6)
            assert not rem
            for (j, cls), count in direct.items():
                if length % j:
                    continue
                order = {3: 1, 1: 2, 0: 3}[cls]
                if (3 if (length // j) % order == 0 else cls) == c:
                    total -= j * count
            assert total == 0


def check_pencil():
    """Check the rank-one linear systems, including the returning cubic fibers."""
    for q in (2, 3, 5, 8):
        layers, h = q + 1, 3 * q + 1
        old = layers * h
        r = 2 * (old + 3)
        pairs = [(a, (a + 1) % r) for a in range(r)]
        pairs += [(a, a + r // 2) for a in range(r // 2)]
        H = len(pairs)
        assert len({frozenset(p) for p in pairs}) == H == 3 * r // 2
        c, u, x = 0, old - h, old
        selectors = range(x + 1, x + 1 + r)
        edges = range(selectors.stop, selectors.stop + H)
        chain = range(edges.stop, edges.stop + q - 2)
        n = chain.stop
        first = chain.start if chain else x
        out = [set() for _ in range(n)]
        for v in range(old):
            i, j = divmod(v, h)
            out[v].add(i * h + (j + 1) % h)
            out[v].update((i + 1) % layers * h + (j + a) % h for a in range(3))
        base = [row.copy() for row in out[:old]]
        out[u].remove(c)
        out[u].add(x)
        out[x].update(selectors)
        for y, (a, b) in zip(edges, pairs):
            out[selectors[a]].add(y)
            out[selectors[b]].add(y)
            out[y].add(c if y == edges.start else first)
        for w in chain:
            out[w].add(w + 1 if w + 1 < n else x)
        inc = [set() for _ in out]
        for v, row in enumerate(out):
            for w in row:
                inc[w].add(v)

        for adj in (out, inc):
            seen, stack = {c}, [c]
            while stack:
                for w in adj[stack.pop()] - seen:
                    stack.append(w)
                    seen.add(w)
            assert len(seen) == n
        # Bit v of reach[v] records a closed walk of the current length.
        reach = [1 << v for v in range(n)]
        for length in range(1, q + 2):
            nxt = []
            for row in out:
                mask = 0
                for w in row:
                    mask |= reach[w]
                nxt.append(mask)
            reach = nxt
            assert any(mask >> v & 1 for v, mask in enumerate(reach)) == (length == q + 1)

        # A proper module in a strong graph has a common exterior predecessor
        # and successor. Close every candidate pair under distinguishing vertices.
        for row in out:
            for a, b in combinations(row, 2):
                if out[a].isdisjoint(out[b]):
                    continue
                pred, succ = inc[a].copy(), out[a].copy()
                forced, stack = {a, b}, [a, b]
                while stack:
                    w = stack.pop()
                    pred &= inc[w]
                    succ &= out[w]
                    extra = ((inc[w] ^ inc[a]) | (out[w] ^ out[a])) - forced
                    forced.update(extra)
                    stack.extend(extra)
                    if pred <= forced or succ <= forced:
                        break
                else:
                    raise AssertionError("proper module")

        # Collapse the fiber. Each old firing maps to its original row, and
        # the sum of the old firings before projection is e_c - e_x.
        image = list(range(old)) + [c] * (n - old)
        oldsum = [0] * n
        for v, row in enumerate(out):
            f = [0] * old
            f[image[v]] = len(row)
            for w in row:
                f[image[w]] -= 1
            if v < old:
                oldsum[v] += len(row)
                f[v] -= len(base[v])
                for w in row:
                    oldsum[w] -= 1
                for w in base[v]:
                    f[w] += 1
            assert not any(f)
        assert oldsum == [int(i == c) - int(i == x) for i in range(n)]
        killed = {c, x}
        for v in (*reversed(chain), *edges):
            assert len(out[v]) == 1 and out[v] <= killed
            killed.add(v)
        assert all(len(out[v]) == 3 and out[v] <= killed for v in selectors)
        assert out[x] == set(selectors)
        # Residual presentation after unit pivots. The sum relation allows
        # dropping the last diagonal row since 3 e_r follows from the rest.
        if r <= 96:
            base_lap = lap(matrix(old, ((i, j) for i in range(old) for j in base[i])))
            full_lap = lap(matrix(n, ((i, j) for i in range(n) for j in out[i])))
            old_order = det(minor(base_lap, c))
            assert det(minor(full_lap, x)) == old_order * 3**r
            diagonal = [[3 * int(i == j) for j in range(r)] for i in range(r)]
            assert list(smith([row[:] for row in diagonal])) == [3] * r
            diagonal[-1] = [1] * r
            assert list(smith(diagonal)) == [3] * (r - 1)

        # Firing a layer moves its three chips per vertex forward. All
        # internal cycles are strong and each layer has vertical flux three.
        for i in range(layers):
            F = [3 * int(v // h == i) for v in range(old)]
            for v in range(i * h, (i + 1) * h):
                assert v // h * h + (v + 1) % h in base[v]
                assert len(base[v]) == 4
                F[v] -= 4
                for w in base[v]:
                    F[w] += 1
            assert F == [3 * int(v // h == (i + 1) % layers) for v in range(old)]
        # The three chips over c have a common selector residue modulo 3.
        # Count all representatives by residue and check support and rank.
        assert len(killed) == H + q and len(selectors) > 3
        counts = []
        for residue in range(3):
            ways = [1, 0, 0, 0]
            for v in (*killed, *selectors):
                allowed = range(residue, 4, 3) if v in selectors else range(4)
                ways = [sum(ways[t - k] for k in allowed if k <= t) for t in range(4)]
            counts.append(ways[3])
        N = len(killed)
        assert counts == [N * (N + 1) * (N + 2) // 6 + r, 0, 0]
        # Three chips at any one site lift the collapsed coefficient there.
        assert killed | set(selectors) == {v for v in range(n) if image[v] == c}
        assert {image[v] // h for v in range(n)} == set(range(layers))
        assert all(not (image[c] // h == i == image[u] // h) for i in range(layers))

        # Maximize each load separately over the complete linear system.
        # The maximum over the exceptional fiber is achieved by a triple.
        peak = 0
        for v in range(n):
            load = [0] * layers
            fiber = 0
            for w in (*inc[v], v):
                coefficient = 1 if w == v else q
                if image[w] == c:
                    fiber = max(fiber, coefficient)
                else:
                    load[image[w] // h] += 3 * coefficient
            load[c // h] += 3 * fiber
            peak = max(peak, max(load))
        assert peak == 9 * q < 3 * h
        pi = [2] * old + [3] + [1] * r + [2] * H + [2 * (H - 1)] * len(chain)
        assert all(pi[v] * len(out[v]) == sum(pi[w] for w in inc[v]) for v in range(n))
        assert 1 + q*(H-1) - n == 3*(q-2)*old + 7*q-13 >= 1
        assert 1 + q * len(inc[first]) > n
        assert (1 + q * len(out[x])) * pi[x] - sum(pi) == 2 * (r + q - 2 - old) > 0


def check_bundles():
    """Check the product-set argument, then the game on actual covers."""
    elements = list(permutations(range(3)))
    symmetric = [[elements.index(tuple(g[i] for i in h)) for h in elements]
                 for g in elements]
    pairs = admissible = 0
    two_games = set()
    for table in [symmetric] + [[[(i + j) % k for j in range(k)]
                                for i in range(k)] for k in range(2, 7)]:
        k = len(table)
        masks = range(1, 1 << k)
        members = [tuple(i for i in range(k) if m >> i & 1)
                   for m in range(1 << k)]
        size = [len(row) for row in members]
        times = zeros(1 << k)
        best = [None] * (1 << k)
        for x, y in product(masks, repeat=2):
            z = 0
            for i in members[x]:
                for j in members[y]:
                    z |= 1 << table[i][j]
            times[x][y] = z
            key = (size[x] + size[y], size[x], x, y)
            if best[z] is None or key > best[z]:
                best[z] = key

        # Maximize lexicographically over all products contained in z.
        spans = {}
        for z in masks:
            _, _, x, y = max(best[c] for c in masks if c & z == c)
            h = sum(1 << i for i in range(k)
                    if times[x][1 << i] == x and times[1 << i][y] == y)
            shifts = sum(1 << i for i in range(k)
                         if times[x][1 << i] & x and times[1 << i][y] & y)
            assert shifts == h and times[h][h] == h and k % size[h] == 0
            s, u = size[x] // size[h], size[y] // size[h]
            assert (size[x], size[y]) == (s * size[h], u * size[h])
            assert size[times[x][y]] == s * u * size[h]
            spans[z] = s, u, size[h]

        for x, y in product(masks, repeat=2):
            pairs += 1
            z = times[x][y]
            a, b = size[x], size[y]
            s, u, h = spans[z]
            assert a + b <= (s + u) * h
            if x & y & 1 and sum(table[i][j] == 0 for i in members[x]
                                 for j in members[y]) == 1:
                assert size[z] >= a + b - 1
            power, ball = 1, 1
            for t in range(1, k + 1):
                power = times[power][z]
                if power & 1:
                    break
                admissible += 1
                ball |= power
                assert size[ball] >= 1 + t * size[z]
                assert (t * s * u + 1) * h <= k
                assert (a + b) * (t + 1) <= 2 * k
                for q in (2 * t, 2 * t + 1):
                    two_games.add((k, q, a, b))
            else:
                raise AssertionError("power of a nonempty set never returns")

    for k, q, a, b in sorted(two_games):
        assert q * q * a * b <= (2 * k - 1) ** 2
        sharp_product = (q*a > k and q*b > k and (q*a-k)*(q*b-k) == (k-1)**2)
        p = Fraction(q * b - 1, q * (a + b) - 2)
        x = 1 - p
        value = p + (1 - p) * q * b
        assert value == q * a * p + 1 - p == x + q * a * (1 - x)
        assert value == q * b * x + 1 - x <= k
        assert (value == k) == sharp_product == (a == b == 1 and 2 * k == q + 1)

    def cyclic_base(q, k, counts):
        r = len(counts)
        base = zeros(r)
        for i, a in enumerate(counts):
            base[i][(i + 1) % r] = a
        special = det(score(base, q))
        assert special == 1 - (-q) ** r * prod(counts)
        assert abs(1 - special) <= (r * k - 1) ** r
        assert q * sum(counts) <= r * (r * k - 1)
        assert (abs(1 - special) == (r * k - 1) ** r) == (
            all(a == 1 for a in counts) and r * k == q + 1)

    sharp = 0
    for q in (2, 3, 5, 8, 11):
        r, k = q // 2 + 1, 6
        counts = [k - 1] + [1] * (r - 1)
        cyclic_base(q, k, counts)
        edges = [(i * k + g, ((i + 1) % r) * k + symmetric[g][a])
                 for i in range(r) for g in range(k)
                 for a in (range(1, k) if i == 0 else (0,))]
        lift = matrix(r * k, edges)
        assert strong(lift) and free(lift, q) and prime_graph(lift)
        factor = (1,) + (0,)*(r-1) + (1,)
        z = (1,) + (0,)*(r-1) + (-5,)
        for _ in range(5):
            z = mul(z, factor)
        assert poly(lift) == z and not any(z[1:q+1])
        lifted_lap = lap(lift)
        for i in range(r):
            assert det(minor(lifted_lap, i*k)) == 6**4 * 5 // counts[i]
        m = score(lift, q)
        assert (max(map(sum, tr(m))) > r * k) == (q > r)
        masses = [Fraction(1, a) for a in counts]
        dual = [p / (k * sum(masses)) for p in masses for _ in range(k)]
        assert sum(dual) == 1 and max(mv(tr(m), dual)) < 1

        for r in range(2, q + 2):
            if (q + 1) % r:
                continue
            k = (q + 1) // r
            cyclic_base(q, k, [1] * r)
            edges = [(i * k + g, ((i + 1) % r) * k + (g + (i == 0)) % k)
                     for i in range(r) for g in range(k)]
            cycle = matrix(r * k, edges)
            assert strong(cycle) and free(cycle, q)
            m = score(cycle, q)
            assert set(map(sum, m)) == set(map(sum, tr(m))) == {r * k}
            sharp += 1
    print("Cyclic bundles:", pairs, "mask pairs,", admissible, "return cutoffs,",
          len(two_games), "two-cell games, 5 prime S3 lifts,", sharp, "tight lifts")


def check_blind():
    """Rooted class numbers, the two prime graphs and their marked return."""
    def effective_sets(chi, bound):
        sets = [{0}]
        for _ in range(bound):
            sets.append({(r + s) % 6 for r in sets[-1] for s in set(chi)})
        return sets

    def rank(sets, d, r):
        if d < 0:
            return -1
        for k in range(d + 1):
            if any((r - s) % 6 not in sets[d - k] for s in sets[k]):
                return k - 1
        return d

    def twists(n, edges, labels, A):
        B = zeros(2 * n)
        for (i, j), g in zip(edges, labels, strict=True):
            mat = smat(g)
            for r, s in product(range(2), repeat=2):
                B[2 * i + r][2 * j + s] += mat[r][s]
        T = [[(sum(A[i // 2]) if i == j else 0) - z
              for j, z in enumerate(row)] for i, row in enumerate(B)]
        return poly(B), poly(T)

    for q in (2, 3, 5, 8, 11):
        # A prime graph with minimum rooted class number exactly three.
        N = q + 4
        cycle = [(i, (i + 1) % N) for i in range(N)]
        C = matrix(N, cycle + [(0, 2), (1, 4), (2, 4), (3, 5)])
        assert strong(C) and free(C, q + 1) and prime_graph(C)
        assert not free(C, q + 2)
        L = lap(C)
        counts = [det(minor(L, i)) for i in range(N)]
        assert counts == [8, 4, 6, 3, 13] + [16] * (N - 5)
        assert smith(minor(L, 3)) == [3]
        S = {0, 2, *range(4, N)}
        assert len(S) == q + 2
        assert all(sum(C[i][j] for i in S) == 1 for j in range(N))
        M = score(C, q)
        assert max(map(sum, tr(M))) > N
        assert max(mv(tr(M), [int(i in S) for i in range(N)])) < len(S)

        h, n = q + 1, q + 6
        u, a, b, x, y = range(h, n)
        core = [(i, (i + 1) % h) for i in range(h)]
        common = core + [(0, u), (u, 1), (u, 2), (x, 2), (x, 3 % h),
                         (y, 1), (y, 2), (u, a), (u, b)]
        # Integer words in two generators. The last two tree labels are trivial.
        identity, swap, rot = (0, 1, 2), (1, 0, 2), (1, 2, 0)
        seed, labels = q, []
        for _ in range(len(common) + 6):
            g = identity
            for _ in range(7):
                seed = (173 * seed + 59) % 65521
                s = (identity, swap, rot)[seed % 3]
                g = tuple(g[j] for j in s)
            labels.append(g)
        labels[len(common) - 2:len(common)] = [identity, identity]
        # Force two closed walks at 0 to generate S3.
        labels[:h + 2] = [identity] * h + [identity, rot]
        labels[h - 1] = swap
        forms = ([[6, 24], [210], [270]] + [[6, 48]] * (h - 3)
                 + [[6, 6], [2, 6], [2, 6], [6], [6]])
        results, sets = [], []
        for side in (0, 1):
            edges = common + [(a, 1), (b, 1), (b if side else a, 2),
                              (b, 3 % h), (a, x), (a if side else b, y)]
            A = matrix(n, edges)
            assert strong(A) and free(A, q) and prime_graph(A)
            L = lap(A)
            for i, factors in enumerate(forms):
                R = minor(L, i)
                assert smith(R) == factors and det(R) == prod(factors)
            assert gcd(*(prod(t) for t in forms)) == 6
            chi = [0] * h + [0, 1 + side, 5 - side, 3, 3]
            assert all(z % 6 == 0 for z in mv(L, chi))
            assert gcd(6, *chi) == 1
            sets.append(effective_sets(chi, h + 2))
            cover = matrix(2*n, ((2*i+t, 2*j+(t ^ (sign(g) < 0)))
                                 for (i, j), g in zip(edges, labels, strict=True)
                                 for t in range(2)))
            assert strong(cover) and free(cover, q)
            signed = twisted(n, [(i, j, g) for (i, j), g in zip(edges, labels, strict=True)],
                             lambda g: [[sign(g)]])
            twisted_lap = add(add(L, A), signed, -1)
            norm = det(twisted_lap)
            lifted_lap = lap(cover)
            for i in range(2*n):
                assert 2*det(minor(lifted_lap, i)) == prod(forms[i//2])*norm
            results.append((poly(A), poly(L), twists(n, edges, labels, A), poly(signed), norm))

            z = [int(i == b) for i in range(n)]
            for length in range(1, h + 2):
                z = mv(A, z)
                assert z[b] == int(length == h) + side * int(length == h + 1)
            M = score(A, q)
            if side:
                f = [(1 - Fraction(-1, q) ** j) / h for j in range(h + 1)]
                w = [f[h]] + f[1:h] + [0] * 5
                r = [0] + f[h - 1:0:-1] + [0, f[h], 0, 0, 0]
                assert sum(w) == 1 + f[h] / h > 1
            else:
                w = r = [Fraction(1, h)] * h + [0] * 5
                assert sum(w) == 1
            assert min(w + r) >= 0 and sum(w) == sum(r)
            assert min(mv(M, w)) == max(mv(tr(M), r)) == 1
            assert max(mv(tr(M), r)[h:]) < 1
        assert results[0] == results[1]
        for d in range(h + 3):
            assert sets[1][d] == {(s + 3 * d) % 6 for s in sets[0][d]}
            for s in range(6):
                assert rank(sets[0], d, s) == rank(sets[1], d, (s + 3 * d) % 6)
        for sums in sets:
            assert sums[2] == set(range(6))
            assert [s for s in range(6) if rank(sums, 2, s) >= 1] == [0]
            for d, s in product(range(-h, h + 3), range(6)):
                left = rank(sums, d, s)
                assert left - rank(sums, 2 - d, -s % 6) == d - 1
                if d >= 3:
                    assert left == d - 2


def nullity_mod(a, p):
    b = [r[:] for r in a]
    k = 0
    for j in range(len(a)):
        i = next((i for i in range(k, len(b)) if b[i][j] % p), None)
        if i is None:
            continue
        b[i], b[k] = b[k], b[i]
        inv = pow(b[k][j], -1, p)
        for i in range(k+1, len(b)):
            t = inv * b[i][j]
            b[i] = [(x - t*y) % p for x, y in zip(b[i], b[k])]
        k += 1
    return len(a) - k


def check_second_radius(n, d):
    """Isolate 2 cos(2 pi/n) and compare all squared moduli by rational intervals."""
    lower, upper = Fraction(-2), Fraction(2)
    for _ in range(56):
        t = (lower+upper)/2
        seq = [Fraction(1), t]
        for _ in range(2, n):
            seq.append(t*seq[-1]-seq[-2])
        signs = [x > 0 for x in seq if x]
        # At t=2 cos(alpha), signs are those of sin(j alpha), 1 <= j <= n.
        if sum(x != y for x, y in zip(signs, signs[1:])) >= 2:
            lower = t
        else:
            upper = t
    bounds = [(Fraction(2), Fraction(2)), (lower, upper)]
    for _ in range(2, n//2+1):
        terms = [x*y for x in bounds[1] for y in bounds[-1]]
        bounds.append((min(terms)-bounds[-2][1], max(terms)-bounds[-2][0]))
    squares = []
    for j in range(1, n//2+1):
        row = [d, d]
        for s in range(1, d):
            m = j*s % n
            for i in (0, 1):
                row[i] += (d-s)*bounds[min(m, n-m)][i]
        squares.append(row)
    assert squares[0][0] > d and squares[0][1] < d*d
    assert all(hi < squares[0][0] for _, hi in squares[1:])


def winding_checks(n, d, c, tree):
    """Recover the winding symbol from the carry and the small companion."""
    cn = evaluate_matrix([0]*n+[1], c)
    f = mul((-1, 1), poly(cn)[::-1])
    if (n*(d+1)+d) % 2:
        f = tuple(-x for x in f)
    assert f[0] == d**n and value(f, 1) == 0
    # At most d rows can carry, so d+1 evaluations give a polynomial check.
    for z in range(-1, d):
        shift = interval(n, 1)
        shift[-1][0] = z
        twisted_a = evaluate_matrix([0]+[1]*d, shift)
        assert value(f, z) == det(add(eye(n, d), twisted_a, -1))
        if z == -1:
            assert mul(poly(interval(n, d)), poly(twisted_a)) == poly(interval(2*n, d))
    shifted = [sum(x*comb(i, j) for i, x in enumerate(f) if i >= j) for j in range(d+1)]
    nil = add(cn, eye(d-1), -1)
    kernel_test = eye(d-1)
    for _ in range(d-1):
        kernel_test = mm(kernel_test, nil)
    for p in (2, 3, 5):
        mu = min(valuation(x, p) for x in shifted if x)
        s = next(i for i, x in enumerate(shifted) if x and valuation(x, p) == mu)
        assert mu == 0 and s-1 == nullity_mod(kernel_test, p)
        v, level, conductor = valuation(tree, p), 0, 1
        while conductor*(p-1) <= s:
            level += 1
            conductor *= p
        for j in range(1, level+3):
            # Compute the absolute norm by reducing Phi modulo the monic symbol.
            md = p**(j-1)
            phi = [int(i % md == 0) for i in range(md*(p-1)+1)]
            norm = det(evaluate_matrix(phi, companion([f[-1]*x for x in f])))
            inc = valuation(norm, p)-1
            if j > level:
                assert inc == s-1
            v += inc
            assert v == valuation(det(evaluate_matrix([1]*(n*p**j), c)), p)


def check_ranks():
    for q in (2, 3, 5, 7):
        n = 2*q+1
        order = (2**n+1)//3
        marks = [((-2)**j-1)//3 % order for j in range(n)]
        assert len(set(marks)) == n
        assert all(a % order == 0 for a in mv(lap(interval(n, 2)), marks))
        pairs = {}
        for i, j in product(range(n), repeat=2):
            pairs.setdefault((marks[i]+marks[j]) % order, set()).update((i, j))
        assert max(map(len, pairs.values())) <= 3
        assert len({(2*marks[i]+marks[(i+1) % n]) % order for i in range(n)}) == 1
        for b, m in ((2, 4), (3, 3)):
            a = petal_graph(q+1, m, b, False)
            basis = [(0,)*(m-1)] + [tuple(r) for r in eye(m-1)]
            labels = basis + [basis[(i+1) % m] for i in range(m) for _ in range(q*b)]
            for col in tr(labels):
                assert all(z % b == 0 for z in mv(lap(a), col))
            assert prod(smith(minor(lap(a), 0))) == b**(m-1)

            def plus(x, y):
                return tuple((s+t) % b for s, t in zip(x, y))

            lengths = distance_map(basis, plus)
            assert all(lengths[x] == sum(x) for x in lengths)
            genus = (m-1)*(b-1)
            peak = (b-1,)*(m-1)
            assert [z for z in lengths if all(lengths[plus(z, x)] <= lengths[z]
                                              for x in basis)] == [peak]
            gonal = 1 + min(max(lengths[plus(z, tuple(-a for a in x))]
                                for x in basis) for z in lengths)
            assert gonal == min(b, m)

            def rank(d, z):
                return min(max(v, d+1-lengths[plus(z, tuple(-t for t in x))])
                           for x, v in lengths.items())-1

            for d, z in product(range(-1, 2*genus+1), lengths):
                dual = plus(plus(peak, peak), tuple(-x for x in z))
                assert rank(d, z)-rank(2*genus-2-d, dual) == d+1-genus
    print("Ranks: 4 intervals of gonality three and 8 one-sided covers")


def interval_checks():
    slopes, cases = set(), 0
    for q, d in product((2, 3, 5, 7), range(1, 6)):
        n = q*d+1
        a = interval(n, d)
        assert strong(a) and free(a, q) and not free(a, q+1)
        z = poly(a)
        # Evaluate the cyclotomic product by its companion resultant.
        shift = companion([-1] + [0]*(n-1) + [1])
        op = evaluate_matrix([0] + [1]*d, shift)
        assert poly(op) == z
        assert value(z, -q) == det(score(a, q))
        assert abs(value(z, -q)) == n*n*det(minor(lap(interval(n, q-1)), 0))
        assert value(z, Fraction(1, d)) == 0
        jac = minor(lap(a), 0)
        tree = det(jac)
        dz = value([i*c for i, c in enumerate(z)][1:], Fraction(1, d))
        assert -dz*d**(n-2) == n*tree
        if d == 1:
            assert tree == 1 and smith(jac) == []
            continue
        check_second_radius(n, d)
        # Squared singular values away from constants are eigenvalues on
        # the zero-sum lattice. Test a positive eigenvalue after subtracting d.
        b = mm(a, tr(a))
        reduced = [[b[i][j]-b[i][-1] for j in range(n-1)] for i in range(n-1)]
        assert any(x < 0 for x in poly(add(reduced, eye(n-1, d), -1)))
        f = list(range(d, 0, -1))
        c = companion(f)
        winding_checks(n, d, c, tree)
        small = evaluate_matrix([1]*n, c)
        assert smith(small) == smith(jac)
        assert abs(det(small)) == tree
        if d == 2:
            assert smith(jac) == [(2**n-(-1)**n)//3]
        for p in (2, 3, 5):
            ell, e = 0, 1
            while e < d-1:
                ell += 1
                e *= p
            start = ell + int(p == 2)
            zmod = evaluate_matrix([-1] + [0]*(n*e-1) + [1], c)
            r = nullity_mod(zmod, p)
            slopes.add(r)
            base = None
            for k in range(start+3):
                m = n*p**k
                mat = evaluate_matrix([1]*m, c)
                factors = smith(mat)
                assert prod(factors) == abs(det(mat))
                if m <= 45:
                    assert factors == smith(minor(lap(interval(m, d)), 0))
                exps = [valuation(v, p) for v in factors if v % p == 0]
                if k == start:
                    assert len(exps) <= r
                    base = [0]*(r-len(exps)) + exps
                if k > start:
                    assert exps == [b+k-start for b in base]
                    assert valuation(det(mat), p) == r*k + sum(base) - r*start
                cases += 1
    assert {0, 1, 2} <= slopes
    print("Intervals: 20 base spectra and Smith forms,", cases,
          "tower levels, stable slopes", sorted(slopes))


def petal_graph(h, m, b, reflected):
    edges = []
    size = m
    for i, direction, _ in product(range(m), ((1, -1) if reflected else (1,)), range(b)):
        path = [i] + list(range(size, size+h-1)) + [(i+direction) % m]
        size += h-1
        edges.extend(zip(path, path[1:]))
    return matrix(size, edges)


def check_towers():
    for q, p, reverse in product((2, 5, 7), (2, 3), (False, True)):
        h, b = q+1, p
        # X times the two-sided Laplacian symbol, or the one-sided symbol.
        polynomial = [-b, 2*b, -b] if reverse else [b, -b]
        for k in range(5):
            m = p**k
            v = m-1 + int(reverse)*k
            order = b**(m-1) * (m if reverse else 1)
            if m > 1:
                norm = det(evaluate_matrix(polynomial, companion([1]*m)))
                assert abs(norm) == m*order and valuation(norm, p)-k == v
            if k <= 1 or (p == 2 and k == 2):
                a = petal_graph(h, m, b, reverse)
                assert strong(a) and free(a, q)
                jac = minor(lap(a), 0)
                factors = [b]*(m-1)
                if reverse and m > 1:
                    factors[-1] *= m
                assert smith(jac) == factors and det(jac) == order
    # Periodic cover of an aperiodic interval, with every voltage +1.
    for q in (2, 5, 7):
        n, m = 2*q+1, 3
        a = interval(n, 2)
        b = matrix(n*m, ((i*m+j, (i+t) % n*m+(j+1) % m)
                         for i, j, t in product(range(n), range(m), (1, 2))))
        assert strong(b)
        x, y = eye(n), eye(n*m)
        for length in range(1, 2*n+1):
            x, y = mm(a, x), mm(b, y)
            for i, j in product(range(n), range(m)):
                assert y[i*m][i*m+j] == x[i][i] * (j == length % m)
    print("Petal towers: 60 levels, one- and two-sided, and 3 periodic covers")


def inverse(a):
    n = len(a)
    rows = [list(map(Fraction, r+s)) for r, s in zip(a, eye(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j:
                c = rows[j][i]
                rows[j] = [x-c*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def residue_group(relations):
    """Marks from a full-rank sublattice, then quotient by the last firing."""
    n = len(relations)
    inv = inverse(minor(relations, 0))
    # Coordinates of the nonsink vertex generators in the row quotient.
    marks = [(Fraction(0),)*(n-1)] + [tuple(a % 1 for a in row) for row in inv]
    extra = tuple(a % 1 for a in mv(tr(marks), relations[0]))

    def plus(a, b):
        return tuple((x+y) % 1 for x, y in zip(a, b))

    subgroup = {marks[0]}
    x = extra
    while x not in subgroup:
        subgroup.add(x)
        x = plus(x, extra)

    def normal(a):
        return min(plus(a, z) for z in subgroup)

    return [normal(x) for x in marks], lambda a, b: normal(plus(a, b))


def distance_map(marks, plus):
    zero = marks[0]
    lengths = {zero: 0}
    queue = [zero]
    for x in queue:
        for y in marks:
            z = plus(x, y)
            if z not in lengths:
                lengths[z] = lengths[x]+1
                queue.append(z)
    return lengths


def check_substitution():
    for q in (2, 3, 5):
        l = q+1
        sizes = [2, 2, 2] + [1]*(l-3)
        cells = [matrix(2, [(0, 1)]), zeros(2), zeros(2)] + [zeros(1) for _ in range(l-3)]
        parts = [range(sum(sizes[:i]), sum(sizes[:i+1])) for i in range(l)]
        n = sum(sizes)
        p, s, t = (0, 1, 2), (1, 0, 2), (1, 2, 0)
        outer = [(i, (i+1) % l, t if i == 0 else s if i == 1 else p) for i in range(l)]
        edges = [(0, 1, s)] + [(u, v, g) for i, j, g in outer for u in parts[i] for v in parts[j]]
        a = matrix(n, ((i, j) for i, j, _ in edges))
        assert free(a, q) and strong(a)
        b = twisted(n, edges, smat)
        g = twisted(l, outer, smat)
        local = twisted(2, [(0, 1, s)], smat)
        # The only internal edge squares to zero, so det(T_i)=1.
        for u in range(-n, n+1):
            r = eye(2*l)
            for i in range(l):
                for j in range(2):
                    r[2*i+j][2*i+j] = sizes[i]
            for i, j in product(range(2), repeat=2):
                r[i][j] += u*local[i][2+j]
            assert det(score(b, -u)) == det(score(mm(r, g), -u))
        degrees = sizes[1:] + sizes[:1]
        blocks = [add(lap(h), eye(len(h), b0)) for h, b0 in zip(cells, degrees)]
        K = lap(matrix(l, ((i, j) for i, j, _ in outer for _ in parts[j])))
        common = prod(Fraction(det(h), d) for h, d in zip(blocks, degrees))
        direct = lap(a)
        for i, block in enumerate(blocks):
            dual = mv(tr(inverse(block)), [1]*sizes[i])
            for j, v in enumerate(parts[i]):
                formula = common*det(minor(K, i))*degrees[i]*dual[j]/sizes[i]
                assert formula == det(minor(direct, v))
        # Independent bordered presentation with the l cell-sum generators.
        border = zeros(n+l)
        for i, part in enumerate(parts):
            for j, v in enumerate(part):
                for z, w in enumerate(part):
                    border[v][w] = blocks[i][j][z]
                border[v][n+(i+1) % l] = -1
                border[n+i][v] = -1
            border[n+i][n+i] = 1
        assert smith(border) == smith(direct)
        marks, plus = residue_group(direct)
        lengths = distance_map(marks, plus)
        assert len(lengths) == prod(smith(direct))
        zero = marks[0]
        local_cost = {zero: 0}
        for part in parts:
            cost = distance_map([zero]+[marks[v] for v in part], plus)
            merged = {}
            for x, i in local_cost.items():
                for y, j in cost.items():
                    z = plus(x, y)
                    merged[z] = min(merged.get(z, i+j), i+j)
            local_cost = merged
        assert local_cost == lengths
        bound = max(lengths.values())+3
        eff = [{zero}]
        for _ in range(bound):
            eff.append({plus(x, y) for x in eff[-1] for y in marks})
        for d, a0 in product(range(-1, bound+1), lengths):
            rank = min(max(lengths[x], d+1-lengths[y])
                       for x, y in product(lengths, repeat=2) if plus(x, y) == a0)-1
            brute = next(j for j in range(d+2) if j > d or
                         any(all(plus(x, y) != a0 for y in eff[d-j]) for x in eff[j]))-1
            assert rank == brute
        assert len(lengths) >= 4
    print("Substitution: 3 twisted polynomial identities, every cofactor, Picard ranks")


def check_special():
    group = list(permutations(range(3)))
    for q in (2, 3, 5, 7):
        k = 6*(q+1)
        n = q*k
        # Number the sheets by C_(q+1) times S3.
        base = interval(q, 1)
        base[1][1] = 1
        base[0][1] = k-1
        edges = []
        for i, x in product(range(q), range(k)):
            for y in (range(1, k) if i == 0 else (0,)):
                target = ((x//6 + y//6) % (q+1))*6
                target += group.index(compose(group[x % 6], group[y % 6]))
                edges.append((i*k+x, (i+1) % q*k+target))
            if i == 1:
                edges.append((k+x, k+(x+6) % k))
        lift = matrix(n, edges)
        assert strong(lift) and free(lift, q) and prime_graph(lift)
        assert not free(base, q)
        m = score(lift, q)
        assert max(map(sum, tr(m))) == n+1
        # A direct dual halves layer zero's unnormalized weight.
        y = [1]*k + [2]*(n-k)
        assert max(mv(tr(m), y)) < sum(y)
        # Inflate the standard S3 representation to the product group.
        projected = [(i, (i+1) % q, group[y % 6]) for i in range(q)
                     for y in (range(1, k) if i == 0 else (0,))]
        projected.append((1, 1, group[0]))
        linear = (1, -1) + (0,)*(q-2) + (1,)
        assert poly(twisted(q, projected, smat)) == mul(linear, linear)
        special = det(score(base, q))
        assert abs(q+1-special) == q**q*(k-1) < ((q-1)*k)**q
        assert all(sum(m[i*k+x][j*k:(j+1)*k]) == score(base, q)[i][j]
                   for i, j, x in product(range(q), range(q), range(k)))
        # Equality with loops, on a cyclic product of two clocks.
        r = q+1
        a = add(eye(r), interval(r, 1), r)
        assert det(score(a, q)) == (q+1)**r - (-q*r)**r
        assert (r-1)*r == q*r
        tight = matrix(r*r, [(i*r+x, i*r+(x+1) % r) for i, x in product(range(r), repeat=2)]
                       + [(i*r+x, (i+1) % r*r+y) for i, x, y in product(range(r), repeat=3)])
        assert free(tight, q) and strong(tight)
        assert set(map(sum, score(tight, q))) == set(map(sum, tr(score(tight, q)))) == {r*r}
    print("Special values: 4 irregular nonabelian lifts with loops downstairs")


def check_small_trees():
    # A sharp tree-count example and its one-exterior-row strict version.
    for q in (2, 3, 5, 8, 11):
        h = q+1
        for sharp in (False, True):
            arcs = [(i, (i+1) % h) for i in range(h)] + [(0, h), (h, 1)]
            if sharp:
                arcs.append((h, 2))
            a = matrix(h+1, arcs)
            assert strong(a) and free(a, q)
            counts = [det(minor(lap(a), i)) for i in range(h+1)]
            assert min(counts) <= 3
            assert all(sum(a[i][j] for i in range(h)) <= 1 for j in range(h+1))
            m = score(a, q)
            if sharp:
                w = r = [1]*h + [0]
                assert min(mv(m, w)) == max(mv(tr(m), r)) == h
            else:
                f = [(1-Fraction(-1, q)**j)/h for j in range(h+1)]
                w = [f[h]]+f[1:h]+[0]
                r = [0]+f[h-1:0:-1]+[f[h]]
                assert sum(w) == sum(r) == 1+f[h]/h
                assert min(mv(m, w)) == max(mv(tr(m), r)) == 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_artin()
    print("S3: vertex and edge Artin identities, induction, primes and class numbers")
    interval_checks()
    check_towers()
    check_ranks()
    check_substitution()
    check_pencil()
    print("Picard pencils: 4 prime families with both comparison laws failing")
    check_small_trees()
    check_special()
    check_bundles()
    check_blind()
    print("Blind pairs: 5 cutoffs, all roots, both games, twists and divisor ranks")
    print("All finite exact checks passed.")


if __name__ == "__main__":
    main()
