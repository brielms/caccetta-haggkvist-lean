#!/usr/bin/env python3
"""Pillar 74. Exact stand-alone checks of the finite models and calculations."""

if not __debug__:
    raise RuntimeError("Enable assertions for verification")

# Section 2. Labeled perturbations, exact equalizers and two-weight examples.
from itertools import combinations as tight_choices
from fractions import Fraction as TightRatio


def tight_union(table, mask):
    result = 0
    while mask:
        low = mask & -mask
        result |= table[low.bit_length() - 1]
        mask -= low
    return result


def tight_paths(rows, cutoff):
    """Masks of positive-length paths of length at most cutoff."""
    reach = list(rows)
    for _ in range(1, cutoff):
        reach = [r | tight_union(reach, r) for r in rows]
    return reach


def tight_free(rows, q):
    return all(not (r >> i & 1) for i, r in enumerate(tight_paths(rows, q)))


def tight_extended(original, rem, q):
    n = len(original)
    rows = list(original)
    for i, j in rem:
        rows[i] ^= 1 << j
    reach = tight_paths(rows, q - 1)
    pool = [(i, j) for i in range(n) for j in range(n)
            if i != j and not (original[i] >> j & 1) and not (reach[j] >> i & 1)]
    for count in (1, 2):
        for adds in tight_choices(pool, count):
            tmp = rows.copy()
            for i, j in adds:
                tmp[i] |= 1 << j
            if tight_free(tmp, q):
                yield tmp


def tight_solve(rows, q):
    """Fraction-free Gauss-Jordan, followed by an original-equation check."""
    n = len(rows)
    m = [[(i == j) + q * (rows[i] >> j & 1) for j in range(n)] + [1]
         for i in range(n)]
    den = 1
    for k in range(n):
        a = m[k][k]
        assert a % q == 1
        for i in range(n):
            if i != k:
                b = m[i][k]
                for j in range(k + 1, n + 1):
                    m[i][j] = (a * m[i][j] - b * m[k][j]) // den
        den = a
    nums = [r[-1] for r in m]
    assert all(nums[i] + q * sum(x for j, x in enumerate(nums) if r >> j & 1) == den
               for i, r in enumerate(rows))
    return [TightRatio(x, den) for x in nums]


def tight_interval(q, d):
    n = q * d + 1
    return [sum(1 << ((i + j) % n) for j in range(1, d + 1)) for i in range(n)]


def tight_substitution(q, outer, steps):
    n = sum(1 + q * d for d in steps)
    size = q * outer + 1
    assert len(steps) == size
    blocks = []
    start = 0
    for d in steps:
        blocks.append(((1 << (1 + q * d)) - 1) << start)
        start += 1 + q * d
    rows, weights = [], []
    a = max(steps) * q + 1
    for i, d in enumerate(steps):
        exits = sum(blocks[(i + j) % size] for j in range(1, outer + 1))
        start = len(rows)
        rows.extend(exits | (r << start) for r in tight_interval(q, d))
        weights.extend([a // (1 + q * d)] * (1 + q * d))
    incoming = [sum(1 << i for i, row in enumerate(rows) if row >> j & 1)
                for j in range(n)]
    assert len(rows) == n and tight_free(rows, q)
    for data in (rows, incoming):
        for i, row in enumerate(data):
            assert weights[i] + q * sum(w for j, w in enumerate(weights)
                                        if row >> j & 1) == sum(weights)
    tight_lift(q, steps, rows, incoming, weights)
    return rows, incoming, weights


def tight_models():
    count = 0
    for q in range(3, 9):
        m = q - 1
        for c in range(1, m):
            other = m - c
            for t in (1, 2):
                a = q * t + 1
                rows, incoming, w = tight_substitution(q, m - 1,
                                                        ([0] * other + [t] * c) * m)
                n = len(w)
                h, l = w.count(a), w.count(1)
                assert (h, l) == (m * other, m * c * a)
                assert (n - 1) % q == 0
                k = h * c
                assert k * a == l * other and k > max(c * c, other * other)
                assert (k + c * other) % q == 0
                for data in (rows, incoming):
                    for i, row in enumerate(data):
                        s = c if w[i] == a else -other
                        heavy = sum(1 for j, x in enumerate(w) if x == a and row >> j & 1)
                        assert row.bit_count() == (n - 1) // q + t * s
                        assert s == h - (w[i] == a) - q * heavy
                        assert a * s == q * (row.bit_count() - heavy) - l + (w[i] == 1)
                count += 1
        for d in (1, 2, 3):
            l = q * d + 1
            for k in (1, 2, 3):
                rows, incoming, w = tight_substitution(q, k, [d] + [0] * (q * k))
                mask = (1 << l) - 1
                assert w == [1] * l + [l] * (q * k)
                for data in (rows, incoming):
                    assert all((r & ~mask).bit_count() == k for r in data[:l])
                    assert sum((r & ~mask).bit_count() for r in data[l:]) == q * k * k - k
                    for row in data[l:]:
                        x, f = (row & mask).bit_count(), (row & ~mask).bit_count()
                        assert x in (0, l) and q * x - l == l * (q * k - 1 - q * f)
                    assert max(map(int.bit_count, data)) - min(map(int.bit_count, data)) >= l - 1
                assert sum(bool((r | s) & mask) for r, s in zip(rows[l:], incoming[l:])) == 2 * k
                assert all(not (r & mask) or not (s & mask) for r, s in zip(rows[l:], incoming[l:]))
                count += 1
            for length in range(2, (q - 1) * d):
                if d == 1:
                    continue
                b, r = divmod(length, d)
                if length <= d:
                    paths = [[length], [1, length - 1]]
                elif r:
                    paths = [[d] * b + [r], [r] + [d] * b]
                else:
                    paths = [[d] * b, [1] + [d] * (b - 1) + [d - 1]]
                edges = set()
                for path in paths:
                    assert sum(path) == length and len(path) < q
                    x = 0
                    for step in path:
                        assert 1 <= step <= d and (x, x + step) not in edges
                        edges.add((x, x + step))
                        x += step
    return count


def check_tight():
    totals = []
    for q in (3, 4, 5):
        for d in (2, 3, 4):
            n = q * d + 1
            rows = tight_interval(q, d)
            assert tight_free(rows, q) and tight_solve(rows, q) == [TightRatio(1, n)] * n
            arcs = [(i, (i + j) % n) for i in range(n) for j in range(1, d + 1)]
            count = 0
            for i in range(d):
                for rem in [[arcs[i]]] + [[arcs[i], x] for x in arcs[i + 1:]]:
                    for adj in tight_extended(rows, rem, q):
                        count += 1
                        a = tight_solve(adj, q)
                        assert min(a) <= 0 or sum(a) != 1
            totals.append(count)
    assert totals == [185, 320, 519, 429, 722, 1185, 819, 1400, 2305]
    assert sum(totals) == 7884
    print("§2 free perturbations", totals, "positive column laws 0, models", tight_models())


def tight_lift(q, steps, rows, incoming, w):
    """Check each maximizing deletion by full-dimensional sparse load differences."""
    # In the substituted models all nonsingleton slots have the same size.
    # Work in primitive mass units and multiply by the orbit size.
    start = 0
    for t in steps:
        size = q*t+1
        group = range(start, start+size)
        if t:
            assert all(w[i] == 1 for i in group)
            mask = ((1 << size)-1) << start
            for data, step in ((rows, 1), (incoming, -1)):
                external = data[start] & ~mask
                assert all(data[i] & ~mask == external for i in group)
                assert all(data[i].bit_count() == data[start].bit_count() for i in group)
                for root in group:
                    path = []
                    v = start+(root-start+step) % size
                    while v not in path:
                        path.append(v)
                        heads = [start+(v-start+step*h) % size for h in range(1, t+1)]
                        assert sum(1 << x for x in heads) == data[v] & mask
                        allowed = [j for j in heads if j != root]
                        if not allowed:
                            break
                        v = allowed[-1]
                    orbit = path[path.index(v):]
                    delta = [size*int(i in orbit)-len(orbit) for i in group]
                    assert root not in orbit and sum(delta) == 0
                    # Exterior loads are unchanged by the common exit mask.
                    change = [delta[j-start]+q*sum(delta[i-start] for i in group
                                                   if data[i] >> j & 1) for j in group]
                    assert all(change[i-start] <= 0 for i in group if i != root)
                    assert sum(change) == 0 and change[root-start] > 0
        start += size
    assert start == len(w)



def check_signed():
    """The two-target projection, cycle equality and comparison laws."""
    from fractions import Fraction as Q
    from collections import deque

    def cycle(n):
        return [{(i+1) % n} for i in range(n)]

    def residual(G, q, x):
        total = sum(x)
        y = [v-total for v in x]
        for i, row in enumerate(G):
            for j in row:
                y[j] += q*x[i]
        return y

    def project(G, q, roots, rows, seed):
        i, j = roots
        r, s = (residual(G, q, x) for x in rows)
        assert r[i] > 0 and s[j] > 0
        assert all(c <= 0 for h, c in enumerate(r) if h != i)
        assert all(c <= 0 for h, c in enumerate(s) if h != j)
        assert not rows[0][i] and not rows[1][j] and all(sum(x) == 1 for x in rows)
        D = r[i]*s[j]-s[i]*r[j]
        assert D > 0
        y = residual(G, q, seed)
        alpha = Q(y[i]*s[j]-s[i]*y[j], D)
        beta = Q(r[i]*y[j]-r[j]*y[i], D)
        x = [a-alpha*b-beta*c for a, b, c in zip(seed, *rows, strict=True)]
        z = residual(G, q, x)
        assert z[i] == z[j] == 0 and min(x) > 0 and max(z) == 0
        return x, z, alpha, beta

    def dist(G, i):
        d = [-1]*len(G)
        d[i] = 0
        queue = deque([i])
        while queue:
            v = queue.popleft()
            for u in G[v]:
                if d[u] < 0:
                    d[u] = d[v]+1
                    queue.append(u)
        assert min(d) == 0
        return d

    def fan(q, k):
        n = q*(2*k+1)
        a, b = 3*k+1, 3*k+3
        G = cycle(n)
        for i in range(k*2):
            G[i].add(b)
            G[i+k].add(a)
        V = range(n)
        incoming = [set() for _ in V]
        for i in V:
            for j in G[i]:
                incoming[j].add(i)
        assert set(map(len, G)) == {1, 2, 3}
        assert set(map(len, incoming)) == {1, 2*k+1}
        assert {j for j in V if len(incoming[j]) > 1} == {a, b}
        assert len(incoming[a]) != len(G[a])
        # A proper module is contained in an exterior predecessor row.
        for row in G:
            for h in range(2, len(row)+1):
                for S in tight_choices(row, h):
                    X = set(S)
                    assert any(0 < len(incoming[j] & X) < h for j in set().union(
                        *(G[i] for i in X))-X)
        # Counts distinguishing equitable cells, followed by one-step propagation.
        assert sum(len(G[i] & {a,b}) for i in G[a]) == 1
        assert sum(len(G[i] & {a,b}) for i in G[b]) == 0
        marked = {a, b}
        for h in range(n):
            i = (h+b) % n
            assert i in marked
            assert G[i]-{a,b} == {(i+1) % n}-{a,b}
            marked.update(G[i])
        assert len(marked) == n
        # Breadth-first distances independently certify strength, the pin
        # obstruction and all positive reverse-rank demands of Theorem C.
        support = {0} | set(range(b, n))
        for j in V:
            rev = dist(incoming, j)
            assert min(rev[u] for u in G[j]) > q
            d = dist(G, j)
            assert min(d[i]+rev[i] for i in V if i != j) > q+1
            demand = incoming[j] & support
            assert len(demand) == int(j in support or j == 1)
            if demand:
                for h in range(2, q+1):
                    layer = {i for i in support if rev[i] == h}
                    assert layer
                    if h == 2:
                        assert any(G[u] & demand for u in layer)
        if q > 2:
            # The positive linear combination 2 nu_i <= nu_(i+2)
            # is used twice at each of the targets.
            for j in (a, b):
                for h in (1, 3):
                    assert G[j+h] == {j+h+1} and j+h-1 in incoming[j+h]
            assert all((i+1) % n in G[i] and G[i] <= {(i+1) % n,a,b} for i in V)
        else:
            # The general skew minimax argument applies to oriented graphs.
            assert all(i not in G[j] for i in V for j in G[i])
        seed = [1]*n
        y = residual(G, q, seed)
        assert y[a] == y[b] == 1 and max(y) == 1
        rows = []
        for target, private in ((a, 2*k), (b, 0)):
            x = [Q(0)]*n
            for i in range(k):
                x[k+i] = Q(1, 2*q*k)
                x[private+i] = Q(2*q-1, 2*q*k)
            r = residual(G, q, x)
            assert r[target] == q-1 and r[a+b-target] == -Q(1, 2)
            assert r[a]+r[b] > 0
            assert all(r[i]+1 <= Q(q+1, k) for i in V if i not in (a,b))
            rows.append(x)
        x, z, u, v = project(G, q, (a,b), rows, seed)
        assert u == v == Q(2, 2*q-3) and min(x) >= 1-Q(4,k)
        assert max(z[i] for i in V if i not in (a,b)) <= q+5-n < 0
        # Different overloaded singleton menu, cross-slacks one.
        tails = [b+2*h for h in range(q+1)]
        assert all(G[i] == {i+1} and i+1 not in tails for i in tails)
        first, second = tails[:2]
        other = []
        for i, j in ((first,second), (second,first)):
            x = [Q(0)]*n
            x[i] = Q(3, 2*q)
            for h in tails[2:]:
                x[h] = (1-x[i])/(q-1)
            assert sum(x) == 1 and x[i+1] == 0
            r = residual(G, q, x)
            assert r[i+1] == Q(1, 2) and r[j+1] == -1
            assert max(r[h] for h in V if h != i+1) < 0
            other.append(r)
        assert max(a+b for a,b in zip(*other, strict=True)) < 0
        return n

    for q in range(2, 11):
        n = q+1
        G = cycle(n)
        rows = [[int(i == j) for j in range(n)] for i in (n-1,0)]
        x, z, a, b = project(G, q, (0,1), rows,
                             [1+u+v for u,v in zip(*rows, strict=True)])
        assert x == [1]*n and not any(z) and a == b == 1
    orders = [fan(q, 4*q+k) for q in range(2, 10) for k in (8,11)]
    print("Signed certificate: cycles q=2..10, fan orders", orders)



def check_shores():
    """Check the split test, all its row alternatives, and the phase comparisons."""
    from fractions import Fraction as Q

    def bits(indices):
        return sum(1 << i for i in indices)

    def check_cycle(q):
        g = q + 1
        loads = [[int(j == i) + q * int(j == (i + 1) % g)
                  for j in range(g)] for i in range(g)]
        assert all(sum(line) == g for line in loads)
        assert all(sum(line) == g for line in zip(*loads, strict=True))
        slack = [[max(1 - y, 0) for y in row] for row in loads]
        for b in range(g):
            j = (b + 1) % g
            assert loads[b][j] - 1 == q - 1
            assert sum(Q(row[j], q - 1) for row in slack) == 1
            assert sum(slack[b]) == q - 1

    def check_phase(q, L):
        m = 4 * L
        groups, group_masks, phases, rows, leaders = [], [], [], [], []
        for i in range(L):
            G = []
            for a in range(m):
                omit = [None] + (list(range(m)) if i == 0 else [a])
                G.append(list(range(len(rows), len(rows) + len(omit))))
                rows.extend((i, j) for j in omit)
            groups.append(G)
            leaders.append(bits(gp[0] for gp in G))
            group_masks.append([bits(gp) for gp in G])
            phases.append(sum(group_masks[-1]))
        n = len(rows)
        assert n == m * (m + 2 * L - 1)
        assert sum(phases) == (1 << n) - 1
        # A bit set represents the actual exits of one vertex.
        out = []
        for i, j in rows:
            k = (i + 1) % L
            out.append(phases[k] ^ (group_masks[k][j] if j is not None else 0))
        assert len(set(s.bit_count() for s in out)) > 1
        assert all((s.bit_count() > 2*m) == (i == L-1)
                   for (i, _), s in zip(rows, out, strict=True))
        indegrees = set()
        for i, G in enumerate(groups):
            k = (i + 1) % L
            assert all((h % L) != 0 for h in range(1, q+2))
            # Strength follows from the full leaders and access to them.
            assert all(out[gp[0]] == phases[k] for gp in G)
            for gp in G:
                assert len(gp) >= 2
                assert len({out[u] for u in gp}) == len(gp)
                for u in gp:
                    assert not out[u] & ~phases[k]
                    assert out[u] & leaders[k]
                    assert m * out[u].bit_count() >= (m-1) * phases[k].bit_count()
            # Compute every incoming set from the exit masks. Whole-group
            # incidence checks twins; distinct incoming sets separate groups.
            pred = []
            prev = [u for gp in groups[i-1] for u in gp]
            for T in group_masks[i]:
                assert all((out[u] & T) in (0, T) for u in prev)
                inc = bits(u for u in prev if out[u] & T)
                d = inc.bit_count()
                indegrees.add(d)
                assert d == (m*m if i == 1 else 2*m-1)
                pred.append(inc)
                if i == 1:
                    assert 1 + q*d > n
                    assert d != out[G[0][0]].bit_count()
            assert len(set(pred)) == m
            # All alternatives of the phase-indicator pin obstruction.
            for j in range(1, q):
                plus = {(i+h) % L for h in range(1, j+2)}
                minus = {(i-h) % L for h in range(1, q-j+1)}
                assert plus.isdisjoint(minus)
            if q > 2:
                assert max(Q(s.bit_count(), phases[i-1].bit_count()) for s in pred) < (
                    (q-1)*min(Q(out[u].bit_count(), phases[k].bit_count())
                              for gp in G for u in gp))
            # Reverse chains against one chosen leader per phase. Every
            # target in this phase has the same incoming leader.
            assert Q(q+1, L) < 1
            for h in range(1, q+1):
                u = groups[(i-h) % L][0][0]
                assert out[u] == phases[(i-h+1) % L]
                assert all((i-h+d) % L != i for d in range(h))
        assert len(indegrees) == 2
        tails = groups[0][0][1:]
        fillers = [groups[2*k][0][0] for k in range(1, q+1)]

        def check_law(weights, expected, check_private=False):
            tail_mass = sum(weights)
            U = {u: w for u, w in zip(tails, weights, strict=True) if w}
            U.update({u: (1-tail_mass)/q for u in fillers})
            assert sum(U.values()) == 1 and min(U.values()) > 0
            assert not bits(U) & phases[1]
            if check_private:
                assert len(set(U) & set(tails)) == 1
            # Accumulate original graph loads at every vertex, using
            # a common integer denominator to limit Fraction operations.
            from math import lcm
            den = lcm(*(w.denominator for w in U.values()))
            num = [0] * n
            for u, w in U.items():
                share = w.numerator * (den // w.denominator)
                num[u] += share
                S = out[u]
                while S:
                    low = S & -S
                    num[low.bit_length()-1] += q * share
                    S ^= low
            assert all(h < den for h, (i, _) in zip(num, rows, strict=True) if i != 1)
            for j, gp in enumerate(groups[1]):
                assert all(Q(num[u] - den, den) == expected[j] for u in gp)

        c = [Q(1, 4*m)] + [Q(2*m-1, 2*m*(m-1))] * (m-1)
        assert sum(c) == 1 - Q(1, 4*m)
        t = [v / (1-v) for v in c]
        assert 0 < min(t) <= max(t) < 1
        x = [1-v for v in c]
        U = []
        for a in range(m):
            U.append([-1 if j == a else t[a] for j in range(m)])
            check_law([(1+t[a])/q if j == a else 0 for j in range(m)], U[a], True)
        assert sum(r[0] for r in U) > 0
        for j in range(m):
            # Every proper subfamily omits some j and fails in that group.
            assert all(U[b][j] > 0 for b in range(m) if b != j)
            assert sum(x[a]*U[a][j] for a in range(m)) == sum(c) - 1 < 0
            S = sum(c) - c[j]
            f = [c[b]/S if b != j else 0 for b in range(m)]
            assert sum(f) == -U[j][j] == 1
            # All policy alternatives are tested row by row. A group
            # choice duplicates its row for each of its twin columns.
            for b in range(m):
                if b != j:
                    gain = x[j] * f[b] / (U[b][j] * x[b])
                    assert gain == (1-c[j])/S > 1
        # Additional four-law Helly menu, checked on the actual graph.
        h = Q(m, q*(m-1))
        laws = []
        for j in range(4):
            a = [h/m] * m
            a[j] -= h/(2*m)
            a[(j+2) % 4] += h/(2*m)
            z = [Q(0)] * m
            z[j] = q*h/(2*m)
            z[(j+2) % 4] = -z[j]
            check_law(a, z)
            laws.append(a)
        assert all(laws[0][j]+laws[2][j] == laws[1][j]+laws[3][j] for j in range(m))
        return n

    for q in range(2, 10):
        check_cycle(q)
    orders = [check_phase(q, 2*q + d) for q in range(2, 6) for d in (3, 4)]
    print("Split shore test: cycles q=2..9, phase graph orders", orders)



def check_phantoms():
    """Independent finite checks for (F1)-(F6), including all sign-cell vertices."""
    from fractions import Fraction as Q
    from itertools import combinations

    def transpose(a):
        return [list(c) for c in zip(*a, strict=True)]

    def dot(x, y):
        return sum((a*b for a, b in zip(x, y, strict=True) if a and b), Q(0))

    def mm(a, b):
        cols = transpose(b)
        return [[dot(row, c) for c in cols] for row in a]

    def eye(n):
        return [[Q(i == j) for j in range(n)] for i in range(n)]

    def solve(a, rhs):
        n = len(a)
        aug = [[Q(x) for x in row+v] for row, v in zip(a, rhs, strict=True)]
        for j in range(n):
            k = next((i for i in range(j, n) if aug[i][j]), None)
            if k is None:
                return None
            aug[j], aug[k] = aug[k], aug[j]
            aug[j] = [x/aug[j][j] for x in aug[j]]
            for i in range(n):
                c = aug[i][j]
                if i != j and c:
                    aug[i] = [x-c*y for x, y in zip(aug[i], aug[j], strict=True)]
        return [row[n:] for row in aug]

    def inv(a):
        ident = eye(len(a))
        out = solve(a, ident)
        assert out is not None and mm(a, out) == mm(out, a) == ident
        return out

    def vertices(N):
        # Every support of size k and every choice of k-1 binding columns.
        n = len(N)
        V = range(n)
        out = set()
        for k in range(1, n):
            for S in combinations(V, k):
                for C in combinations(V, k-1):
                    a = [[1]*k] + [[N[i][j] for i in S] for j in C]
                    x = solve(a, [[1]] + [[0]]*(k-1))
                    if not x or any(row[0] <= 0 for row in x):
                        continue
                    u = [Q(0)]*n
                    for i, (v,) in zip(S, x, strict=True):
                        u[i] = v
                    h, = mm([u], N)
                    if any(h[i] > 0 for i in S):
                        continue
                    assert sum(u) == 1 and max(h) > 0 and all(h[i] == 0 for i in C)
                    out.add((tuple(u), tuple(max(v, Q(0)) for v in h),
                             tuple(max(-v, Q(0)) for v in h)))
        return out

    def singleton_menu(records, n):
        menu = [[] for _ in range(n)]
        for u, b, z in records:
            loc = [i for i in range(n) if b[i]]
            if len(loc) == 1:
                i, = loc
                menu[i].append(([x/b[i] for x in u], [x/b[i] for x in z]))
        assert all(menu)
        return menu

    def bellman(menu, H):
        cols = transpose(H)
        return [[max(a[j]+dot(z, c) for a, z in actions)
                 for j, c in enumerate(cols)] for actions in menu]

    def woodbury(N, T, q, D):
        # Independent inversion against the full deletion update,
        # constant reduced diagonal and a negative entry post-deletion.
        V = range(q)
        U = [[q*int(i == d) for d in D] for i in V]
        W = [[int((d+1) % q == j) for j in V] for d in D]
        left, right = mm(T, U), mm(W, T)
        K = mm(W, left)
        assert all(row[i] > 1 for i, row in enumerate(K))
        B = inv([[int(i == j)-x for j, x in enumerate(row)] for i, row in enumerate(K)])
        bump = mm(mm(left, B), right)
        E = mm(U, W)
        post = inv([[N[i][j]-E[i][j] for j in V] for i in V])
        assert min(map(min, post)) < 0
        assert post == [[T[i][j]+bump[i][j] for j in V] for i in V]

    def signed_and_schur(q, N, T):
        # The q-cycle is intentionally nonfree. Remove exits of 0,1 and
        # give 0 a new exit. Tail 1 supplies a dual in the signed cone.
        n = len(N)
        V = range(n)
        for j in range(2, n):
            U = [[int(i == k) for k in (0, 1)] for i in V]
            W = [[int(k == 1)-int(k == j) for k in V],
                 [int(k == 2) for k in V]]
            H = mm(W, T)
            K = [[q*x for x in row] for row in mm(H, U)]
            s = [int(i != 1) for i in V]
            sT, = mm([s], T)
            assert [K[1][k]-int(k == 1) for k in range(2)] == sT[:2]
            assert [q*H[1][k]-sT[k] for k in V] == [int(k == 1) for k in V]
            E = mm(U, W)
            post = [[N[i][k]-q*E[i][k] for k in V] for i in V]
            assert all(post[1][k] == -s[k] for k in V)
            C = [[int(i == k)-K[i][k] for k in range(2)] for i in range(2)]
            D = solve(C, eye(2))
            fresh = solve(post, eye(n))
            if D is None:
                assert fresh is None
            else:
                bump = mm(mm(mm(T, U), D), H)
                assert fresh == [[T[i][k]+q*bump[i][k] for k in V] for i in V]
                assert min(map(min, fresh)) < 0
        # Delete vertex 0. The row q-1 is a sink. Its omitted load is
        # unrestricted, in particular the row itself verifies (5.9).
        part = [row[1:] for row in N[1:]]
        assert all(v <= 0 for v in part[-1]) and N[-1][0] == q-1
        assert mm([N[-1]], T) == [eye(n)[-1]]
        fresh = solve(part, eye(n-1))
        if T[0][0]:
            assert fresh == [[T[i][j]-T[i][0]*T[0][j]/T[0][0]
                              for j in range(1,n)] for i in range(1,n)]
            assert min(map(min, fresh)) < 0
        else:
            assert fresh is None

    def arithmetic(q):
        # A free tight graph with a zero inverse diagonal and the wrong
        # inverse signs. Check the congruences locally at its extra vertex.
        from math import gcd
        g, n = q+1, q+2
        V = range(n)
        adj = [{(i+1) % g} for i in range(g)] + [{1, 2}]
        adj[0].add(g)
        assert tight_free([sum(1 << j for j in row) for row in adj], q)
        A = [[int(j in adj[i]) for j in V] for i in V]
        M = [[int(i == j)+q*A[i][j] for j in V] for i in V]
        N = [[v-1 for v in row] for row in M]
        T, H = inv(N), inv(M)
        assert T[-1] == [-1]*g+[0]
        assert transpose(T)[-1] == [Q(1,q-1)]*g+[0]
        x, y = list(map(sum, H)), list(map(sum, transpose(H)))
        W = sum(x)
        assert sum(y) == W and x[g]*y[g] == (W-1)*H[g][g]
        mod = q**(q+1)
        def residue(x):
            return x.numerator*pow(x.denominator, -1, mod) % mod
        assert all(residue(H[i][i]) == 1 for i in V)
        assert residue(x[g]*y[g]+1-W) == 0
        powers = eye(n)
        xx = yy = total = 0
        for k in range(q+1):
            xx += (-q)**k*sum(powers[g])
            yy += (-q)**k*sum(row[g] for row in powers)
            total += (-q)**k*sum(map(sum, powers))
            powers = mm(powers, A)
        assert (xx*yy-total+1) % mod == 0
        # Rank of the skew adjacency on the original cycle.
        mat = [[Q(A[i][j]-A[j][i]) for j in range(g)] for i in range(g)]
        r = 0
        for j in range(g):
            pivot = next((i for i in range(r,g) if mat[i][j]), None)
            if pivot is None:
                continue
            mat[r], mat[pivot] = mat[pivot], mat[r]
            for i in range(r+1,g):
                f = mat[i][j]/mat[r][j]
                mat[i] = [a-f*b for a,b in zip(mat[i],mat[r],strict=True)]
            r += 1
        assert r == g-gcd(g,2)

    def threshold_chords():
        cases = 0
        for q in range(2, 9):
            for d in (2, 3):
                n = d*q+1
                for h in range(d+1, n):
                    M = [[int(i == j)+q*int(1 <= (j-i) % n <= d or (i == 0 and j == h))
                          for j in range(n)] for i in range(n)]
                    N = [[v-1 for v in row] for row in M]
                    # Separable check using the inverse of the original
                    # interval is unnecessary: solve the actual new matrix.
                    T = solve(N, eye(n))
                    assert T is not None and min(map(min,T)) < 0
                    assert all(q*row[0] == 1 for row in T)
                    # Verify a negative entry by a complete inverse column.
                    j = next(j for row in T for j,t in enumerate(row) if t < 0)
                    assert mm(N, [[row[j]] for row in T]) == [[int(i == j)] for i in range(n)]
                    assert (n-h+d-1)//d <= q-1
                    cases += 1
        assert cases == 140
        print("Threshold chords:", cases, "with negative inverse entry.")


    threshold_chords()
    count = deletions = 0
    for q in range(2, 13):
        V = range(q)
        P = [[int(j == (i+1) % q) for j in V] for i in V]
        N = [[int(i == j)+q*P[i][j]-1 for j in V] for i in V]
        T = inv(N)
        signed_and_schur(q, N, T)
        arithmetic(q)
        x = Q(-1, q)**(q-1)
        mass = (q+1)*(1-x)/(2*q+1+x)
        r = 1-mass
        assert 0 <= r < 1 and (r == 0) == (q == 2)
        assert all(sum(row) == 1 for row in T+transpose(T)+N+transpose(N))
        assert all(T[i][j] > 0 or (q == 2 and i == j) for i in V for j in V)
        assert all(T[i][i] == 2*r/(q+r) and T[(i+1) % q][i] == 2/(q+r)
                   and T[i][i]+q*T[(i+1) % q][i]-1 == 1 for i in V)
        a = [Q(0), (1+mass)/q]
        for m in range(2, q):
            a.append((mass-a[-1])/q)
        assert sum(a) == mass and min(a) >= 0
        B = [[a[(i-j) % q] for j in V] for i in V]
        assert mm(B, N) == [[int(i == j)-r*P[i][j] for j in V] for i in V]
        if q <= 6:
            records = vertices(N)
            count += len(records)
            assert all(sum(bool(c) for c in b) == 1 for _, b, _ in records)
            menu = singleton_menu(records, q)
            for i, actions in enumerate(menu):
                assert all(all(row[j] <= B[i][j] for j in V) for row, _ in actions)
                assert (B[i], [r*c for c in P[i]]) in actions
            for k in range(1, q+1):
                for D in combinations(V, k):
                    woodbury(N, T, q, D)
                    deletions += 1
        H = [[Q(0)]*q for _ in V]
        for h in range(1, 5):
            L = [[B[i][j]+r*H[(i+1) % q][j] for j in V] for i in V]
            if q <= 6:
                assert L == bellman(menu, H)
                # Dual upper bound for every sign-cell vertex of every shore.
                for u, b, z in records:
                    assert all(dot(b, c) >= u[j]+dot(z, d)
                               for j, (c, d) in enumerate(zip(transpose(L), transpose(H), strict=True)))
            assert L == [[T[i][j]-r**h*T[(i+h) % q][j] for j in V] for i in V]
            assert sum(map(sum, L)) == q*(1-r**h)
            if h == 2:
                assert all(q*L[(i+1) % q][i] > 1 for i in V)
                assert sum(L[i][i]+q*L[(i+1) % q][i]-1 for i in V) == q*(1-r*r)
            H = L

    T = [[0, 2, 2, 3], [1, 1, 1, 1], [2, 1, 1, 3], [1, 2, 1, 1]]
    N = inv(T)
    assert [[5*x for x in row] for row in N] == [
        [-2, 3, 1, 0], [0, -5, 0, 5], [1, 11, -3, -5], [1, -4, 2, 0]]
    V = range(4)
    caps = []
    for rev, (M, S) in enumerate(((N, T), (transpose(N), transpose(T)))):
        menu = singleton_menu(vertices(M), 4)
        H = bellman(menu, [[0]*4 for _ in V])
        L = bellman(menu, H)
        assert all(0 <= H[i][j] <= L[i][j] <= S[i][j] for i in V for j in V)
        caps.append(L[1][1])
        if rev:
            assert H[2][1] == Q(2, 3)
            continue
        assert H[3][1] == Q(5, 3) and all(L[i] == T[i] for i in (0, 2, 3))
        u = [3, 0, 0, 1]
        assert mm([u], N) == [[-1, 1, 1, 0]]
        # Add demand e0 and e3 to the two-hole demand e1+e2.
        a = [[Q(x) for x in T[0]], u, [T[3][j]-Q(T[0][j], 3) for j in V]]
        assert min(map(min, a)) == 0
        loads = mm(a, N)
        assert all(sum(max(row[j], 0) for row in loads) == 1 for j in V)
        assert all(row[j] <= 0 for law, row in zip(a, loads, strict=True) for j in V if law[j])
        for j, c in enumerate(transpose(H)):
            reward = sum(law[j]+dot([max(-x, 0) for x in row], c)
                         for law, row in zip(a, loads, strict=True))
            assert reward == sum(T[i][j] for i in V)
        assert sum(map(sum, T)) == 23
    assert caps == [Q(11, 12), Q(2, 3)]
    print('Inverse controls: cycle q=2..12, depths 1..4,', count,
          'shore vertices and', deletions, 'Woodbury updates through q=6; formal gain 1/12.')


if __name__ == "__main__":
    check_tight()
    check_signed()
    check_shores()
    check_phantoms()
    print("All exact checks passed.")
