#!/usr/bin/env python3
"""Exact finite checks for DATG 30. No imports from the research workspace."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm, prod
from resource import RUSAGE_SELF, getrusage


def interval(n, d):
    return tuple((i, (i + j) % n) for i in range(n) for j in range(1, d + 1))


def cycle(n):
    return interval(n, 1)


def lex(base, fibers):
    blocks, edges, pos = [], [], 0
    for n, inner in fibers:
        blocks.append(range(pos, pos + n))
        edges.extend((pos + i, pos + j) for i, j in inner)
        pos += n
    edges.extend((u, v) for i, j in base for u in blocks[i] for v in blocks[j])
    return tuple(edges)


def free(n, edges, q):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
    for r in range(n):
        frontier = {r}
        for _ in range(q):
            frontier = {y for x in frontier for y in adj[x]}
            if r in frontier:
                return False
    return True


def subsets(edges):
    for k in range(len(edges) + 1):
        yield from combinations(edges, k)


def reach(edges, r, limit):
    seen = {r}
    for _ in range(limit):
        nxt = seen | {j for i, j in edges if i in seen}
        if seen == nxt:
            break
        seen = nxt
    return seen


def greedoid(n, edges, r, limit=None):
    limit = n - 1 if limit is None else limit
    top = len(reach(edges, r, limit))
    ans = Counter()
    for sub in subsets(edges):
        a = len(reach(sub, r, limit))
        ans[top - a, len(sub) + 1 - a] += 1
    return ans


def tree(n, edges, r, limit):
    return len(edges) == n - 1 and len(reach(edges, r, limit)) == n


def branchings(n, edges, r, limit):
    incoming = [[e for e in edges if e[1] == i] for i in range(n) if i != r]
    return [frozenset(es) for es in product(*incoming) if tree(n, es, r, limit)]


def can_pack(trees, k, used=frozenset()):
    if not k:
        return True
    return any(not (t & used) and can_pack(trees[j+1:], k-1, used | t)
               for j, t in enumerate(trees))


def det(a):
    """Fraction-free elimination with row pivots."""
    a = [list(row) for row in a]
    if not a:
        return 1
    den = sign = 1
    for i in range(len(a) - 1):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[i][i]
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                z = pivot*a[j][k] - a[j][i]*a[i][k]
                assert z % den == 0
                a[j][k] = z // den
        den = pivot
    return sign * a[-1][-1]


def minor(a, r):
    return det([row[:r]+row[r+1:] for i, row in enumerate(a) if i != r])


def lap(n, edges, weights=None, shift=0):
    a = [[shift * (i == j) for j in range(n)] for i in range(n)]
    for i, j in edges:
        w = weights[i] if weights else 1
        a[j][j] += w
        a[j][i] -= w
    return a


def tree_lex(base, fibers, k, r):
    sizes = [n for n, _ in fibers]
    num = F(minor(lap(len(sizes), base, sizes), k))
    for i, (n, edges) in enumerate(fibers):
        c = sum(sizes[j] for j, b in base if b == i)
        a = lap(n, edges, shift=c)
        if i == k:
            a[r] = [1]*n
            num *= F(det(a), n)
        elif c:
            assert det(a) % c == 0
            num *= det(a) // c
        else:
            num *= sum(minor(a, j) for j in range(n))
    return num


def color_table(n, edges, palette, allowed, weight):
    table = Counter()
    for word in product(*(allowed(i) for i in range(n))):
        hist = tuple(word.count(c) for c in palette)
        table[hist, sum(weight(word[u], word[v]) for u, v in edges)] += 1
    return table


def combine(base, parts, palette, weight):
    total = Counter()
    for keys in product(*parts):
        rows = [tuple((c, a) for c, a in zip(palette, h) if a) for h, _ in keys]
        exponent = sum(e for _, e in keys) + sum(
            x*y*weight(c, d) for i, j in base for c, x in rows[i] for d, y in rows[j])
        total[tuple(map(sum, zip(*(h for h, _ in keys)))), exponent] += prod(
            t[key] for t, key in zip(parts, keys))
    return total


def level_rule(h):
    # 0 is root, h+1 infinity, a negative level forbids all previous parents.
    colors = tuple(range(-h, h+2))

    def weight(a, b):
        return int(abs(a) >= h or abs(b) <= abs(a) + 1 and b != -abs(a) - 1)
    return colors, weight


def level_decode(table, h, top):
    colors, _ = level_rule(h)
    answer = Counter()
    for (hist, exponent), count in table.items():
        k = sum(x for a, x in zip(colors, hist) if 1 <= abs(a) <= h)
        sign = (-1) ** sum(hist[:h])
        for j in range(exponent+1):
            answer[top-k, j-k] += count*sign*comb(exponent, j)
    assert all(i >= 0 and j >= 0 and a >= 0 for (i, j), a in answer.items() if a)
    return +answer


def level_lex(base, fibers, r, h):
    colors, rule = level_rule(h)

    def allowed(i):
        return (0,) if i == r else tuple(c for c in colors if c)
    pos, tabs = 0, []
    for n, edges in fibers:
        tabs.append(color_table(n, edges, colors, lambda i: allowed(pos+i), rule))
        pos += n
    t = combine(base, tabs, colors, rule)
    return level_decode(t, h, len(reach(lex(base, fibers), r, h))-1)


def circular_transfer(n, d, h):
    """Trace a shift on d letters, expanding powers of (1+z) at the end."""
    colors, rule = level_rule(h)
    letters = tuple(c for c in colors if c)
    total = Counter()
    for init in product(letters, repeat=d):
        cur = Counter({(init, 0, 0, 0): 1})
        for i in range(n):
            nxt = Counter()
            allowed = (0,) if i == 0 else (init[i-(n-d)],) if i >= n-d else letters
            for (word, finite, parity, exponent), count in cur.items():
                for b in allowed:
                    nxt[word[1:] + (b,), finite + int(0 < abs(b) <= h),
                        parity ^ int(b < 0), exponent + sum(rule(a, b) for a in word)] += count
            cur = nxt
        for (word, finite, parity, exponent), count in cur.items():
            assert word == init
            for j in range(exponent+1):
                total[n-1-finite, j-finite] += (-1)**parity * count * comb(exponent, j)
    assert min(total.values()) >= 0
    return +total


def check_levels():
    for q, d in ((2, 1), (5, 1), (2, 2), (3, 2)):
        n = q*d + 1
        edges = interval(n, d)
        for h in {q, n-1}:
            ans = circular_transfer(n, d, h)
            assert ans == greedoid(n, edges, 0, h)
            assert ans[0, 0] == len(branchings(n, edges, 0, h))
    for q in range(2, 14):
        small = tuple((j, j+1) for j in range(q))
        big = ((0, q),) + tuple((q, i) for i in range(q+1, 2*q+1))
        extra = tuple((i, 2*q+1) for i in range(q+1, 2*q+1))
        extra += tuple((i, (i+1) % (3*q+1)) for i in range(2*q+1, 3*q+1))
        assert free(3*q+1, small+big+extra, q)
        feasible = lambda es: len(reach(es, 0, q)) == len(es)+1
        assert feasible(small) and feasible(big) and all(not feasible(small+(e,)) for e in big)
    print("Depth ranks, circular transfer, spanning coefficients and exchange obstruction passed.")


def fan(q, d, r):
    n = q*d + 1
    return {(x, (x+s) % n) for x in ((r+j*d) % n for j in range(q))
            for s in range(1, d+1)}


def cut(n, edges, r):
    return min(sum(x not in s and y in s for x, y in edges)
               for s in subsets([i for i in range(n) if i != r]) if s)


def check_intervals():
    for q, d in product(range(2, 10), range(1, 7)):
        n = q*d + 1
        edges = interval(n, d)
        assert free(n, edges, q) and not free(n, edges, q+1)
        used = set()
        for a in range(1, d+1):
            es = {(0, a)}
            for y in range(1, n):
                if y != a:
                    x = max((v for v in range(a, n, d) if v < y), default=a+(q-1)*d)
                    es.add((x, y))
            assert tree(n, es, 0, q+1) and not used & es
            used |= es
        assert used == {(x, y) for x, y in edges if y}
        trees = [fan(q, d, i) for i in range(n)]
        assert all(tree(n, t, r, q) for r, t in enumerate(trees))
        assert Counter(e for t in trees for e in t) == Counter({e: q for e in edges})
        assert len(set.union(*trees[:d])) == d*(n-1)
        if n <= 13:
            assert cut(n, edges, 0) == d
            optimal = {frozenset(c) for c in combinations(range(n), d)
                       if len(set.union(*(trees[i] for i in c))) == d*(n-1)}
            assert optimal == {frozenset((i+j) % n for j in range(d)) for i in range(n)}
        if d**(n-1) <= 20000:
            short = branchings(n, edges, 0, q)
            forced = {(j*d, (j+1)*d) for j in range(q)}
            assert short and all(forced <= t for t in short)
            assert minor(lap(n, edges), 0) == len(branchings(n, edges, 0, n-1))
        # Companion matrix of X^(d-1)+2X^(d-2)+...+d, DATG 12.
        a = [[int(i == j+1) if j < d-2 else i-d for j in range(d-1)]
             for i in range(d-1)]
        identity = [[int(i == j) for j in range(d-1)] for i in range(d-1)]
        b = identity
        for _ in range(n-1):
            b = [[sum(x*y for x, y in zip(row, col)) + int(i == j)
                  for j, col in enumerate(zip(*a))] for i, row in enumerate(b)]
        assert abs(det(b)) == minor(lap(n, edges), 0)
    print("48 intervals, simultaneous depth-q and fixed-root depth-(q+1) trees passed.")


def check_lift():
    for q, e, d in product(range(2, 6), range(1, 4), range(1, 4)):
        L, N = q*e+1, q*d+1
        edges = lex(interval(L, e), [(N, interval(N, d))]*L)
        a = [(i*i+2*i) % N for i in range(L)]
        marks = {i*N+(a[i]+j*d) % N for i in range(L) for j in range(q)}
        used = set()
        for r in range(L):
            es = {(r*N+x, r*N+y) for x, y in fan(q, d, a[r])}
            for j in range(q):
                i = (r+j*e) % L
                x = i*N+(a[i]+j*d) % N
                es.update((x, ((i+s) % L)*N+k) for s in range(1, e+1) for k in range(N))
            assert tree(N*L, es, r*N+a[r], q) and not es & used
            used |= es
        assert used == {(x, y) for x, y in edges if x in marks}
    print("36 nonconstant transversals, disjoint minimum-depth spanning lifts passed.")


def split_rank(base, fibers, edges, r, limit):
    """Propagate between blocks, closing each visit by internal distances."""
    n = sum(m for m, _ in fibers)
    block = [j for j, (m, _) in enumerate(fibers) for _ in range(m)]
    inf = n+1
    dist = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    for x, y in edges:
        if block[x] == block[y]:
            dist[x][y] = 1
        else:
            assert (block[x], block[y]) in base
    for k, i, j in product(range(n), repeat=3):
        dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
    a = dist[r][:]
    for _ in range(limit):
        b = a[:]
        for x, y in edges:
            if block[x] != block[y]:
                for j in range(n):
                    b[j] = min(b[j], a[x]+1+dist[y][j])
        a = b
    return {i for i in range(n) if a[i] <= limit}


def cut_lex(base, fibers, r):
    parts, offset = [], 0
    for n, edges in fibers:
        data = {}
        for s in subsets(range(n)):
            if r-offset not in s:
                c = sum(x not in s and y in s for x, y in edges)
                data[len(s)] = min(data.get(len(s), c), c)
        parts.append(data)
        offset += n
    return min(sum(a[b] for a, b in zip(parts, sizes))
               + sum((fibers[i][0]-sizes[i])*sizes[j] for i, j in base)
               for sizes in product(*parts) if any(sizes))


def dicuts(n, edges):
    fam = set()
    for s in subsets(range(n)):
        if all(x not in s or y in s for x, y in edges):
            h = frozenset((x, y) for x, y in edges if x not in s and y in s)
            if h:
                fam.add(h)
    return sorted(fam, key=len)


def check_dijoins(n, edges):
    fam = dicuts(n, edges)
    hits = Counter(len(f) for f in subsets(edges) if all(c.intersection(f) for c in fam))
    ie = Counter()
    for chosen in subsets(fam):
        m = len(edges) - len(set().union(*chosen))
        for j in range(m+1):
            ie[j] += (-1)**len(chosen)*comb(m, j)
    assert ie == hits
    assert min(hits) == max(k for k in range(len(fam)+1) if can_pack(fam, k))
    if fam:
        k = len(fam[0])
        for b in range(1, min(k, 3)+1):
            joins = [frozenset(f) for f in subsets(edges) if all(c.intersection(f) for c in fam)]
            count = sum(all({colors[edges.index(e)] for e in h} >= set(range(1, b+1)) for h in fam)
                        for colors in product(range(b+1), repeat=len(edges)))
            terms = list(product(fam, range(1, b+1)))
            ie_count = sum((-1)**len(chosen)*prod(
                b+1-len({j for h, j in chosen if edge in h}) for edge in edges)
                for chosen in subsets(terms))
            assert count == ie_count and bool(count) == can_pack(joins, b)


def components(n, edges):
    blocks = [{i} for i in range(n)]
    for u, v in edges:
        a, b = blocks[u], blocks[v]
        if a != b:
            union = a | b
            for j in union:
                blocks[j] = union
    return sum(min(blocks[i]) == i for i in range(n))


def check_flows(n, edges, k):
    """Compare residue assignments, exact supports, and two subset formulas."""
    m = len(edges)
    c = components(n, edges)
    tensions = {tuple((x[j]-x[i]) % k for i, j in edges) for x in product(range(k), repeat=n)}
    flows = set()
    for f in product(range(k), repeat=m):
        a = [0]*n
        for w, (i, j) in zip(f, edges):
            a[i] += w
            a[j] -= w
        if all(x % k == 0 for x in a):
            flows.add(f)
    assert len(flows) == k**(m-n+c) and len(tensions) == k**(n-c)
    assert all(sum(x*y for x, y in zip(f, t)) % k == 0 for f in flows for t in tensions)
    for family, primal in ((flows, True), (tensions, False)):
        enumerator = Counter(sum(x != 0 for x in v) for v in family)
        formula = Counter()
        for s in subsets(edges):
            a = len(s)
            h = components(n, s)
            if primal:
                power = a-n+h
                for j in range(m-a+1):
                    formula[a+j] += k**power * (-1)**j * comb(m-a, j)
            else:
                for j in range(a+1):
                    formula[m-a+j] += k**(h-c) * (-1)**j * comb(a, j)
        assert enumerator == formula


def check_substitution():
    one, pair, loose, tri = (1, ()), (2, ((0, 1),)), (2, ()), (3, cycle(3))
    cases = [(cycle(3), [pair, one, one]), (cycle(3), [loose, pair, one]),
             (((0, 1),), [pair, loose]), ((), [tri, one]),
             (((0, 1), (0, 2)), [one, pair, one]), (((0, 1),), [tri, one])]
    for base, fibers in cases:
        n = sum(m for m, _ in fibers)
        edges = lex(base, fibers)
        assert free(n, edges, 2)
        check_dijoins(n, edges)
        if len(edges) <= 6:
            for k in range(2, 5):
                check_flows(n, edges, k)
        for colors, rule in [((0, 1), lambda a, b: int(a < b) + (len(edges)+1)*int(a > b)),
                             ((0, 1, 2), lambda a, b: int(a < b)),
                             ((0, 1, 2, 3), lambda a, b: (len(edges)+1)**((b-a) % 4))]:
            parts = [color_table(m, es, colors, lambda i: colors, rule) for m, es in fibers]
            assert combine(base, parts, colors, rule) == color_table(
                n, edges, colors, lambda i: colors, rule)
        offset = 0
        for k, (m, inner) in enumerate(fibers):
            for a in range(m):
                r = offset+a
                lam = cut_lex(base, fibers, r)
                assert lam == cut(n, edges, r)
                trees = branchings(n, edges, r, n-1)
                assert can_pack(trees, lam) and not can_pack(trees, lam+1)
                assert len(trees) == tree_lex(base, fibers, k, a) == minor(lap(n, edges), r)
                for h in {2, n-1}:
                    ans = greedoid(n, edges, r, h)
                    assert ans == level_lex(base, fibers, r, h)
                    for sub in subsets(edges):
                        assert split_rank(base, fibers, sub, r, h) == reach(sub, r, h)
            offset += m
    # Check both associations, including a cyclic outer base.
    outer = cycle(3)
    middle = [pair, one, one]
    leaves = [one, pair, loose, one]
    flat = lex(lex(outer, middle), leaves)
    nested = [(3, lex(pair[1], leaves[:2])), loose, one]
    assert flat == lex(outer, nested)
    colors, rule = (0, 1, 2), lambda a, b: (len(flat)+1)**((b-a) % 3)
    t = [color_table(m, es, colors, lambda i: colors, rule) for m, es in leaves]
    assert combine(lex(outer, middle), t, colors, rule) == combine(
        outer, [combine(pair[1], t[:2], colors, rule), *t[2:]], colors, rule)
    print("Substitution, cuts, dijoins, trees and modular flow/tension identities passed.")


def bt_charges(edges, marks, roots):
    """Compute the total charge at every vertex, diagonal included."""
    load = [int(v in roots) for v in range(len(marks))]
    for u, v in edges:
        load[v] += marks[u]
    return load


def bt_paths(q, base, L, jump, d):
    """Transversals move by q disjoint layers of a permutation."""
    N = q * d + 1
    n = L * N
    graph = lex(base, [(N, interval(N, d))] * L)
    arcs = set(graph)
    for a in range(N):
        roots = set(range(a, n, N))
        marks = [0] * n
        for i in range(L):
            path = [((i + j * jump) % L) * N + (a + j * d) % N
                    for j in range(q)]
            assert path[0] in roots and all(e in arcs for e in zip(path, path[1:]))
            for v in path:
                marks[v] += 1
        assert max(marks) == 1 and sum(marks) == L * q
        assert {i for i, z in enumerate(marks) if z} == {
            i * N + (a + j * d) % N for i in range(L) for j in range(q)}
        assert bt_charges(graph, marks, roots) == [L] * n


def bt_lower(q, e, d):
    """Exhaust all integral block totals up to the order of the outer interval."""
    L, N = q * e + 1, q * d + 1
    for t in range(1, L + 1):
        survivors = []
        for S in product(range(t + 1), repeat=L):
            if sum(S) != q * t:
                continue
            U = [t - sum(S[(i - j) % L] for j in range(1, e + 1))
                 for i in range(L)]
            b = [N * u - d * s for u, s in zip(U, S)]
            if min(b) >= 0 and max(b) <= N:
                assert sum(b) == t and sum(U) == t
                survivors.append((S, U, b))
        expected = [((q,) * L, [1] * L, [1] * L)] if t == L else []
        assert survivors == expected


def bt_tower(q):
    """Three equal cycle factors. Project every surviving top-level total."""
    m = q + 1
    N, d = m * m, m + 1
    upper = lex(cycle(m), [(m, cycle(m))] * m)
    bt_paths(q, upper, N, m, 1)
    for t in range(1, N):
        for S in product(range(t + 1), repeat=m):
            if sum(S) != q * t:
                continue
            b = [N * (t - S[i-1]) - d * S[i] for i in range(m)]
            if min(b) >= 0 and max(b) <= N:
                assert all(m * z == t for z in b)
                assert S == tuple(q * z for z in b)
                assert 0 < b[0] < m  # excluded by the square computation


def bt_square_solution(m, roots):
    """The unique solution of the saturated vertex equations on a cycle square."""
    t = len(roots)
    b = [sum(r // m == i for r in roots) for i in range(m)]
    U = [F(sum((-1)**j * m**(m-1-j) * (t + b[(i+j) % m])
                  for j in range(m)), m**m - (-1)**m) for i in range(m)]
    assert all(m * U[i] + U[(i+1) % m] == t + b[i] for i in range(m))
    marks = [U[i] - int(i*m + (k+1) % m in roots)
             for i in range(m) for k in range(m)]
    assert sum(marks) == t * (m-1)
    return marks


def bt_balls(m, graph):
    balls = []
    for r in range(m*m):
        reached = {r}
        for _ in range(m-2):
            reached |= {v for u, v in graph if u in reached}
        balls.append(reached)
    return balls


def bt_hall(roots, balls, marks, q):
    """Exhaust the Hall inequalities for the fractional allocations."""
    for size in range(1, len(roots) + 1):
        for part in combinations(roots, size):
            covered = set().union(*(balls[r] for r in part))
            if sum(marks[v] for v in covered) < q * size:
                return False
    return True


def bt_fractional(m):
    q = m - 1
    graph = lex(cycle(m), [(m, cycle(m))] * m)
    balls = bt_balls(m, graph)
    t = (2 * (m + 1) + 2) // 3
    assert min(bt_square_solution(m, {0})) < 0
    if m <= 5:
        for size in range(1, t):
            for R in combinations(range(m*m), size):
                marks = bt_square_solution(m, R)
                assert min(marks) < 0 or not bt_hall(R, balls, marks, q)
    if t == m:
        return
    # A representative for every cyclic spacing. Inner coordinates can vary.
    for distance in range(2, m-1):
        R = set(range(t//2)) | {m*distance + k for k in range(t-t//2)}
        marks = bt_square_solution(m, R)
        assert min(marks) >= 0 and any(z.denominator > 1 for z in marks)
        assert bt_charges(graph, marks, R) == [t] * (m*m)
        assert bt_hall(R, balls, marks, q)
        S = [sum(marks[i*m:(i+1)*m]) for i in range(m)]
        assert min(S) > 0 and sum(S) == q*t
        # Coupling to the next two nonconsecutive blocks, by all weighted cuts.
        for mask in range(1, 1 << m):
            X = {i for i in range(m) if mask >> i & 1}
            Y = {(i+j) % m for i in X for j in range(2, m-1)}
            assert sum(S[i] for i in X) <= sum(S[j] for j in Y)
        for i in range(m):
            marg = [t*z / (2*S[i]) for z in marks[i*m:(i+1)*m]]
            assert min(marg) >= 0 and max(marg) <= 1
            assert sum(marg) == F(t, 2)
            assert [2*S[i]*x / (q*t) for x in marg] == [
                z/q for z in marks[i*m:(i+1)*m]]


def bt_edmonds():
    """Check every prescribed-root cut for all 27 minimal integral batches."""
    graph = lex(cycle(3), [(3, cycle(3))] * 3)
    for offsets in product(range(3), repeat=3):
        R = {3*i + a for i, a in enumerate(offsets)}
        marks = bt_square_solution(3, R)
        assert set(marks) == {0, 1}
        selected = [(u, v) for u, v in graph if marks[u]]
        assert len(selected) == 3*8
        for mask in range(1, 1 << 9):
            X = {v for v in range(9) if mask >> v & 1}
            assert len(X & R) + sum(u not in X and v in X for u, v in selected) >= 3


def check_batch():
    for q in range(2, 8):
        for e, d in ((1, 1), (2, 1), (1, 2), (2, 2), (1, q+1)):
            L = q * e + 1
            bt_paths(q, interval(L, e), L, 1, d)
        bt_fractional(q + 1)
    for q, e, d in ((2, 1, 1), (3, 1, 1), (2, 2, 1), (2, 1, 3)):
        bt_lower(q, e, d)
    for q in (2, 3):
        bt_tower(q)
    bt_edmonds()
    print("Pooled paths, integral and fractional thresholds, prescribed roots passed.")


def om_orthogonal(x, y):
    signs = {a * b for a, b in zip(x, y)} - {0}
    return len(signs) != 1


def om_axioms(vectors):
    """Check the sign-vector axioms, then ordinary and strong circuit elimination."""
    m = len(next(iter(vectors)))
    zero = (0,) * m
    assert zero in vectors
    for x in vectors:
        assert tuple(-a for a in x) in vectors
        for y in vectors:
            comp = tuple(a or b for a, b in zip(x, y))
            assert comp in vectors
            sep = {j for j in range(m) if x[j] * y[j] == -1}
            for e in sep:
                assert any(z[e] == 0 and all(j in sep or z[j] == comp[j]
                           for j in range(m)) for z in vectors)
    supports = {x: {i for i, a in enumerate(x) if a} for x in vectors if x != zero}
    circuits = {x for x, s in supports.items() if not any(t < s for t in supports.values())}
    assert zero not in circuits
    for x in circuits:
        opposite = tuple(-a for a in x)
        assert opposite in circuits
        for y in circuits:
            if supports[x] <= supports[y]:
                assert y in (x, opposite)
            if y == opposite:
                continue
            sep = {j for j in range(m) if x[j] * y[j] == -1}
            for e in sep:
                zs = [z for z in circuits if not z[e] and
                      all(c in (0, a, b) for c, a, b in zip(z, x, y))]
                assert zs
                for f in (supports[x] | supports[y]) - sep:
                    assert any(z[f] for z in zs)
    return circuits


def om_graphic(n, arcs):
    """Recover signs from potentials and orthogonality independently of elimination."""
    m = len(arcs)
    labels = list(product((-1, 0, 1), repeat=m))
    covectors = {tuple((h[u] > h[v]) - (h[u] < h[v]) for u, v in arcs)
                 for h in product(range(n), repeat=n)}
    cocircuits = om_axioms(covectors)
    vectors = {x for x in labels if all(om_orthogonal(x, y) for y in cocircuits)}
    circuits = om_axioms(vectors)
    assert covectors == {y for y in labels if all(om_orthogonal(x, y) for x in circuits)}
    assert all(om_orthogonal(x, y) for x in vectors for y in covectors)
    # Minimal flow supports have unit coefficients in a graphic representation.
    flows = {x for x in labels if all(sum(a * ((u == k) - (v == k))
             for a, (u, v) in zip(x, arcs)) == 0 for k in range(n))}
    assert circuits <= flows <= vectors
    # Minty's four colors outside the pivot: + only, - only, zero, unrestricted.
    for pivot in range(m):
        def palettes(family):
            return {c for x in family if x[pivot] == 1
                    for c in product(*[(0, 1, 2, 3) if not a else
                                          ((0, 3) if a > 0 else (1, 3))
                                          for j, a in enumerate(x) if j != pivot])}
        primal = palettes(circuits)
        dual = {tuple((0, 1, 3, 2)[a] for a in c) for c in palettes(cocircuits)}
        assert primal.isdisjoint(dual)
        assert len(primal) + len(dual) == 4 ** (m - 1)


def om_star(n, records):
    """Each record gives projected tail/head and dual tail/head, in element order."""
    assert len({(x, y) for x, y, a, b in records}) == len(records)
    assert len({(a, b) for x, y, a, b in records}) == len(records)
    for v in range(n):
        star = [(k, (x == v) - (y == v), a, b)
                for k, (x, y, a, b) in enumerate(records, 1) if v in (x, y)]
        nbr, balance = {}, {}
        for k, s, a, b in star:
            nbr.setdefault(a, set()).add(b)
            nbr.setdefault(b, set()).add(a)
            balance[a] = balance.get(a, 0) + s
            balance[b] = balance.get(b, 0) - s
        assert all(len(ns) == 2 for ns in nbr.values()) and not any(balance.values())
        seen, todo = set(), [next(iter(nbr))]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(nbr[u] - seen)
        assert seen == set(nbr)
        yield [(k, s) for k, s, a, b in star]


def om_bipartite(q, ell):
    d = 2 * ell
    assert ell % 2 and d >= q + 1 and d >= 3
    records = []
    for x, y in product(range(d), repeat=2):
        i, u = divmod(x, ell)
        j, v = divmod(y, ell)
        a = (2 * i + j) * ell + (u + v) % ell
        b = 2 * ((u - v) % ell) + (i + j) % 2
        records.extend([(x, d + y, a, 2 * d + b), (d + y, x, a, 2 * d + (b + 1) % d)])
    assert {(a, b) for x, y, a, b in records} == set(product(range(2*d), range(2*d, 3*d)))
    assert min(s * (d - t) + (2*d - s) * t
               for s in range(2*d + 1) for t in range(d + 1) if 0 < s+t < 3*d) == d
    for star in om_star(2*d, records):
        assert len(star) == 2*d and sum(s for k, s in star) == 0
        # On the same ordered ground set the dual alternating marks are
        # Vandermonde dependencies. Clear denominators in the barycentric weights.
        ts = [k for k, s in star]
        den = [prod(k - j for j in ts if j != k) for k in ts]
        common = lcm(*den)
        coeff = [common // a for a in den]
        assert len({s * (1 if c > 0 else -1) for (k, s), c in zip(star, coeff)}) == 1
        for power in range(2*d - 1):
            assert sum(c * k**power for k, c in zip(ts, coeff)) == 0
    size = 2*d*d
    positive = [prod(t - j for j in range(1, 2*d - 1)) for t in range(1, size + 1)]
    assert min(positive) == 0 and sum(a > 0 for a in positive) == size - 2*d + 2 >= q+1
    assert F(1 + q*d, 2*d) > 1


def om_tournament(q, p):
    assert p >= max(5, q+2) and all(p % k for k in range(2, p))
    c = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p - 1)}) == p-1)
    inv = pow(1+c, -1, p)
    records = []
    for x in range(p):
        for y in range(x):
            a, b = (x + c*y)*inv % p, (c*x + y)*inv % p
            records.append((x, y, a, b) if a < b else (y, x, b, a))
    assert {(a, b) for x, y, a, b in records} == {(a, b) for a in range(p) for b in range(a+1, p)}
    for star in om_star(p, records):
        assert len(star) == p-1 and sum(s for k, s in star) == 0
    assert min(s * (p-s) for s in range(1, p)) == p-1
    assert F(1 + q*((p-1)//2), p) - 1 == F((q-2)*(p-1), 2*p)


def check_om():
    om_graphic(4, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 2)])
    om_graphic(4, [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)])
    for q in range(2, 12):
        om_rank_gap(q)
        om_bipartite(q, next(k for k in range(3, 10, 2) if 2*k >= q+1))
        om_tournament(q, next(p for p in (5, 7, 11, 13) if p >= q+2))


def om_lift_rank(rows):
    """Integer row elimination (the matrix has very few rows)."""
    basis = {}
    for row in rows:
        row = list(row)
        for j, a in enumerate(row):
            if not a:
                continue
            if j not in basis:
                basis[j] = row
                break
            pivot = basis[j]
            row[:] = [pivot[j]*x - a*y for x, y in zip(row, pivot)]
    return len(basis)


def om_rank_gap(q):
    n = q+2
    arcs = [(x, y) for x in range(n) for y in range(n) if x != y]
    cycle = {(x, (x+1) % n) for x in range(n)}
    cols = {e: [(e[0] == k) - (e[1] == k) for k in range(n)] +
            [-1 if e in cycle else n] for e in arcs}
    assert om_lift_rank(cols.values()) == n and len(arcs) > n*(n+1)//2
    for k in range(n):
        assert om_lift_rank(cols[e] for e in arcs if k not in e) == n-1
    assert om_lift_rank(cols[e] for e in cycle) == n
    for x, y in set(arcs) - cycle:
        length = (x-y) % n
        path = {((y+i) % n, (y+i+1) % n) for i in range(length)}
        assert path <= cycle
        coeff = {e: (n-length) + n*(e in path) for e in cycle}
        coeff[x, y] = n
        assert min(coeff.values()) > 0 and len(coeff) == n+1
        assert all(sum(a*cols[e][i] for e, a in coeff.items()) == 0 for i in range(n+1))
    assert min(cols[e][-1]+cols[e[::-1]][-1] for e in arcs) > 0
    assert F(1+q*(n-1), n) > 1


def bl_degrees(n, edges, q):
    """Check simplicity, strong connectivity and girth, then return outdegrees."""
    assert len(edges) == len(set(edges)) and free(n, edges, q)
    for arcs in (edges, tuple((j, i) for i, j in edges)):
        reached = {0}
        while True:
            new = reached | {j for i, j in arcs if i in reached}
            if new == reached:
                break
            reached = new
        assert len(reached) == n
    return tuple(sum(i == v for i, j in edges) for v in range(n))


def bl_saddle(q, edges, x, y, cost):
    """Unnormalized covering and packing witnesses, with matching objectives."""
    assert min(x + y) >= 0 and sum(x) == sum(y) == cost
    n = len(x)
    assert n == len(y)
    u, v = x[:], y[:]
    for i, j in edges:
        u[i] += q * x[j]
        v[j] += q * y[i]
    assert min(u) >= 1 and max(v) <= 1
    assert all((a - 1) * b == 0 for a, b in zip(u, y))
    assert all((a - 1) * b == 0 for a, b in zip(v, x))


def bl_same_root(n, left, right, r):
    # Arcs into the designated root never enter a feasible tree.
    assert len(left) == len(right)
    assert {e for e in left if e[1] != r} == {e for e in right if e[1] != r}
    if len(left) <= 14:
        assert greedoid(n, left, r) == greedoid(n, right, r)


def bl_triple(q):
    h = q + 1
    a, b, c = h, h + 1, h + 2
    n = h + 3
    common = cycle(h) + ((0, a), (0, b), (a, c), (a, 1), (b, 1), (b, 2),
                         (c, 1), (c, 3 % h))
    graph = common + ((a, 2),)
    mate = common + ((c, 2),)
    rev = tuple((j, i) for i, j in graph)
    for edges in (graph, mate, rev):
        bl_degrees(n, edges, q)
    bl_same_root(n, graph, mate, 2)
    # On fixed edge labels, reversal negates every incidence column.
    assert all((j, i) == rev[k] for k, (i, j) in enumerate(graph))
    uniform = [F(1, h)] * h + [F(0)] * 3
    bl_saddle(q, graph, uniform, uniform, 1)

    def step(t):
        return (1 - t) / q

    loss = 1 - F(-q) ** (-h)
    x, y = [F(0)] * n, [F(0)] * n
    x[1] = y[h - 1] = F(1, q)
    for i in range(2, h + 1):
        x[i % h] = step(x[i - 1])
    for i in range(h - 2, 0, -1):
        y[i] = step(y[i + 1])
    y[a] = step(y[1])
    beta = 1 + loss / h**2
    bl_saddle(q, mate, x, y, beta)

    x, y = [F(0)] * n, [F(0)] * n
    y[2] = y[c] = F(1, 2 * q)
    for i in range(3, h + 1):
        y[i % h] = step(y[i - 1])
    y[b] = step(y[0])
    x[0] = F(1, q)
    for i in range(h - 1, 2, -1):
        x[i] = step(x[(i + 1) % h])
    x[2] = x[c] = step(x[3 % h]) / 2
    x[a] = step(x[c])
    beta_rev = 1 + F(1, 2 * q) - (q - 1) * loss / (2 * h**2)
    bl_saddle(q, rev, x, y, beta_rev)
    assert beta_rev > beta > 1
    assert beta_rev - beta == (1 + q * F(-q) ** (-h)) / (2 * q * h)


def bl_root_signature(n, edges, r):
    """Delete arcs whose heads dominate their tails, then rotate r to zero."""
    adjacency = [[] for _ in range(n)]
    for i, j in edges:
        adjacency[i].append(j)
    reachable = []
    for omit in range(n):
        seen = set() if omit == r else {r}
        stack = list(seen)
        while stack:
            for j in adjacency[stack.pop()]:
                if j != omit and j not in seen:
                    seen.add(j)
                    stack.append(j)
        reachable.append(seen)
    useful = tuple(sorted(((i - r) % n, (j - r) % n)
                          for i, j in edges if i in reachable[j]))
    return (sum(i == r for i, j in edges), sum(j == r for i, j in edges),
            len(edges) - len(useful), useful)


def bl_spacing(q):
    s = 2 * q - 1
    n = 2 * s + 6
    h, R, K = F(1, q + 1), q**n - 1, q**(s + 1)
    det = (R + K)**2 - K**2 * q**n
    assert det > 0

    def U(i, j):
        return F(-(-q)**((j - i) % n), R)

    records = []
    for d in (s + 3, s + 5):
        heads, tails = (0, d), (s, d + s)
        edges = cycle(n) + tuple(zip(tails, heads))
        bl_degrees(n, edges, q)
        # Put the two intervals first, then all other cycle edges, then chords.
        # The deleted last cycle edge and the chords are private coordinates
        # of the three circulations. The remaining cycle edges form a tree.
        order = list(range(s)) + list(range(d, d + s))
        order += sorted(set(range(n)) - set(order)) + [n, n + 1]
        assert sorted(order) == list(range(n + 2))
        basis = []
        for support in (set(range(n)), set(range(s)) | {n},
                        set(range(d, d + s)) | {n + 1}):
            divergence = [0] * n
            for k in support:
                i, j = edges[k]
                divergence[i] += 1
                divergence[j] -= 1
            assert not any(divergence)
            basis.append(tuple(int(k in support) for k in order))
        assert [row[-3:] for row in basis] == [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        signatures = sorted(bl_root_signature(n, edges, r) for r in range(n))
        b = [F(R * (R + K - K * q**k), det) for k in (d, n - d)]
        c = b[::-1]
        assert 0 < min(b) <= max(b) < 1
        x = [h * (1 - q * sum(U(i, j) * z for j, z in zip(tails, b)))
             for i in range(n)]
        y = [h * (1 - q * sum(U(j, i) * z for j, z in zip(heads, c)))
             for i in range(n)]
        assert min(x + y) > 0
        beta = n * h - q * h**2 * F(R * (2 * (R + K) - K * (q**d + q**(n - d))), det)
        bl_saddle(q, edges, x, y, beta)
        records.append((basis, signatures, beta, edges))
    first, second = records
    assert first[:2] == second[:2] and 1 < first[2] < second[2]
    if n + 2 <= 14:
        for r in (0, 1):
            assert greedoid(n, first[3], r) == greedoid(n, second[3], r)


def check_blind():
    for q in range(2, 11):
        bl_triple(q)
        bl_spacing(q)
        for d in range(3, 6):
            n = q * d + 1
            base = interval(n, d)
            left, right = (tuple(e for e in base if e not in {(n - 2, 1), (v, 0)})
                           for v in (n - 2, n - 3))
            bl_same_root(n, left, right, 0)
            assert min(bl_degrees(n, left, q)) == d - 2
            assert min(bl_degrees(n, right, q)) == d - 1
            graph = tuple(e for e in base if e[1] != 0 or e[0] == n - 1)
            rev = tuple((j, i) for i, j in graph)
            assert min(bl_degrees(n, graph, q)) == d - 1
            assert min(bl_degrees(n, rev, q)) == 1
    print("9 sharp triples, 9 spacing pairs and 54 degree pairs passed.")


def check_prices(n, edges, r, h):
    """Independent layered minimum and parent enumeration, with nonuniform costs."""
    costs = {e: F((i*i+2*i+1) % 11, 1+i % 4) for i, e in enumerate(edges)}
    trees = branchings(n, edges, r, h)
    expected = min((sum(costs[e] for e in t) for t in trees), default=None)
    count, best = 0, None
    for a in product(range(1, h+1), repeat=n-1):
        levels = a[:r]+(0,)+a[r:]
        eligible = [[costs[u, v] for u, v in edges if v == x and levels[u]+1 == levels[v]]
                    for x in range(n) if x != r]
        if all(eligible):
            value = sum(min(options) for options in eligible)
            best = value if best is None else min(value, best)
            count += prod(map(len, eligible))
    assert best == expected and count == len(trees)


def flow_register(n, d, b):
    """Retain the whole residue histogram, including zero entries."""
    words = list(product(range(b), repeat=d))
    total = Counter()
    for start in words:
        current = Counter({(start, (0,)*b): 1})
        for _ in range(n):
            out = Counter()
            for (pending, hist), multiplicity in current.items():
                for word in words:
                    if sum(word) % b == pending[0]:
                        nxt = tuple((x+y) % b for x, y in zip(pending[1:]+(0,), word))
                        out[nxt, tuple(hist[i]+word.count(i) for i in range(b))] += multiplicity
            current = out
        for (end, hist), count in current.items():
            if end == start:
                total[hist] += count
    # Assign arbitrary cotree values and solve the step-one path from its first leaf.
    cotree = [e for e in interval(n, d) if e[1] != e[0]+1]
    direct = Counter()
    for values in product(range(b), repeat=len(cotree)):
        balance = [0]*n
        hist = [values.count(i) for i in range(b)]
        for (x, y), k in zip(cotree, values):
            balance[x] += k
            balance[y] -= k
        for j in range(n-1):
            t = -balance[j] % b
            hist[t] += 1
            balance[j+1] -= t
        assert balance[-1] % b == 0
        direct[tuple(hist)] += 1
    assert total == direct


def check_extensions():
    for q in range(2, 9):
        m = q+1
        n = 2*m
        graphs = [cycle(n), lex(cycle(m), [(2, ())]*m)]
        for degree, edges in enumerate(graphs, 1):
            bl_degrees(n, edges, q)
            assert all(len(reach(edges, i, q)) < n for i in range(n))
            x = [F(1, 1+q*degree)]*n
            bl_saddle(q, edges, x, x, F(n, 1+q*degree))
        for e, d in ((1, 1), (2, 1), (1, 2)):
            L, N = q*e+1, q*d+1
            n = L*N
            core = lex(interval(L, e), [(N, interval(N, d))]*L)
            heads = {y for x, y in core if x == 0} | {2*e*N}
            assert len(heads) == N*e+d+1
            ext = tuple(range(n, n+m))
            edges = (core + tuple((0, x) for x in ext)
                     + tuple((x, y) for x in ext for y in heads)
                     + tuple((n+x, n+y) for x, y in cycle(m)))
            bl_degrees(n+m, edges, q)
            p = [F(1, n)]*n + [F(0)]*m
            bl_saddle(q, edges, p, p, 1)
            assert q*len(heads) > n and 1+q*(N*e+d+m) > n+m
            for r in range(n):
                assert reach(core, r, q-1) == reach(edges, r, q-1).difference(ext)
            for a in range(N):
                roots = set(range(a, n, N))
                marks = [int(i < n and (i-a) % N in range(0, q*d, d)) for i in range(n+m)]
                assert max(bt_charges(edges, marks, roots)) == L
    print("Equal zero packing profiles and 21 irregular extensions passed.")


def check_transfers():
    for n, d, b in ((5, 2, 2), (5, 2, 3), (7, 2, 2), (7, 1, 4), (7, 3, 2)):
        flow_register(n, d, b)
    for q, d in ((2, 2), (3, 2), (4, 1)):
        n = q*d+1
        for h in (q-1, q, q+1):
            check_prices(n, interval(n, d), 0, h)
    print("Complete modular flow transfers, tree counts and minimum tree prices passed.")


def lift_family(q, base_trees, d, offsets):
    """Assign base occurrences to marked tails, reserving the actual root first."""
    N, L = q*d+1, len(base_trees)
    trees = [{(i*N+x, i*N+y) for x, y in fan(q, d, offsets[i])} for i in range(L)]
    owners = {}
    for root, t in enumerate(base_trees):
        for x, y in t:
            owners.setdefault((x, y), []).append(root)
    for (i, k), clients in owners.items():
        assert len(clients) == q and len(set(clients)) == q
        clients.sort(key=lambda j: j != i)
        for j, root in enumerate(clients):
            x = i*N+(offsets[i]+j*d) % N
            trees[root].update((x, k*N+v) for v in range(N))
    assert all(tree(N*L, t, i*N+offsets[i], q) for i, t in enumerate(trees))
    assert len(set.union(*trees)) == L*(L*N-1)
    return trees


def check_towers():
    for q, ds in ((2, (2, 1, 2)), (3, (1, 2, 1)), (4, (1, 1, 1))):
        base, trees = (), [set()]
        for d in ds:
            N, L = q*d+1, len(trees)
            edges = lex(base, [(N, interval(N, d))]*L)
            full = [set() for _ in range(N*L)]
            for a in range(N):
                for i, t in enumerate(lift_family(q, trees, d, [a]*L)):
                    full[i*N+a] = t
            assert Counter(x for t in full for x in t) == Counter({x: q for x in edges})
            used = set()
            for f in range(d):
                positions = [(i*i+i+f) % N for i in range(L)]
                group = lift_family(q, trees, d, positions)
                arcs = set.union(*group)
                assert not used & arcs
                used |= arcs
            assert len(used) == L*d*(N*L-1)
            base, trees = edges, full
    print("Three-factor packing, complete fractional arc loads and consecutive starts passed.")


def check_balanced_capacities():
    for q in range(2, 7):
        L = q+1
        sizes = [q*(i % 3+1)+1 for i in range(L)]
        fibers = [(n, interval(n, (n-1)//q)) for n in sizes]
        offsets = [sum(sizes[:i]) for i in range(L)]
        graph = lex(cycle(L), fibers)
        n = sum(sizes)
        # Multiple roots, with unequal demands and equal total tail capacity.
        work, capacities = [], [0]*n
        for i, (size, start) in enumerate(zip(sizes, offsets)):
            d = (size-1)//q
            wishes = [(i*i+k*k) % size for k in range(1+i % 4)]
            for root in wishes:
                t = {(start+a, start+b) for a, b in fan(q, d, root)}
                for a in {a for a, b in t}:
                    capacities[a] += 1
                work.append((i, start+root, fan(q, 1, i), t))
            capacities[start] += (4-len(wishes))*q
            assert sum(capacities[start:start+size]) == 4*q
        for i, j in cycle(L):
            remaining = capacities[:]
            for owner, root, skeleton, t in sorted(work, key=lambda item: item[0] != i):
                if (i, j) not in skeleton:
                    continue
                x = root if owner == i else next(x for x in range(offsets[i], offsets[i]+sizes[i])
                                               if remaining[x])
                remaining[x] -= 1
                assert remaining[x] >= 0
                t.update((x, offsets[j]+v) for v in range(sizes[j]))
        assert all(tree(n, t, root, q) for _, root, _, t in work)
        loads = Counter(e for _, _, _, t in work for e in t)
        assert loads.keys() <= set(graph)
        assert all(z <= capacities[x] for (x, y), z in loads.items())
    print("Unequal last fibers and nonuniform integer demands passed.")


def check_pooled_failure():
    """Stationary necessary conditions for a square substituted at just one vertex."""
    for q in range(2, 10):
        m = q+1
        H = lex(cycle(m), [(m, cycle(m))]*m)
        N = m*m
        edges = lex(cycle(m), [(N, H)]+[(1, ())]*(m-1))
        n = N+m-1
        bl_degrees(n, edges, q)
        p = [F(1, N*m)]*N+[F(1, m)]*(m-1)
        bl_saddle(q, edges, p, p, 1)
        assert min(bt_square_solution(m, {0})) < 0
        assert all(n-1 not in reach(edges, x, q-1) for x in range(N))
        for t in range(1, m+1):
            survivors = set()
            for b, c in product(range(t+1), (0, 1)):
                if not 0 <= t-b-c <= m-2 or (t == m and b != 1):
                    continue
                U = F((m+1)*(t-c)+b, N)
                if (b and U < 1) or (b == t and U != t):
                    continue
                if b == 1 and U == 1 and t-c == q:
                    continue  # impossible unrestricted singleton on H
                survivors.add((b, c))
            # E b = t/m. Bound it by grouping states by c, whose mean is t/m.
            bound = sum(F(prob, m)*max((a for a, u in survivors if u == c), default=0)
                        for c, prob in [(0, m-t), (1, t)])
            assert bound < F(t, m)
    print("Sharp unequal substitutions failing every distinct-root size passed.")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_levels()
    check_intervals()
    check_substitution()
    check_transfers()
    check_extensions()
    check_batch()
    check_pooled_failure()
    check_lift()
    check_towers()
    check_balanced_capacities()
    check_om()
    print("Signed vector axioms, Minty paintings, cocircuit markings and rank gap passed.")
    check_blind()
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    assert rss < 580000  # KiB on Linux
    print("PASS, peak RSS", rss, "KiB")


if __name__ == "__main__":
    main()
