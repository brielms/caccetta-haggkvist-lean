"""Exact finite checks accompanying Pillar 27. Run with Python 3.11+ and -B."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from time import monotonic_ns


def bits(u):
    while u:
        i = u & -u
        yield i.bit_length() - 1
        u ^= i


def subsets(u):
    a = u
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & u


def cycle(n, d=1):
    return tuple(sum(1 << ((i + h) % n) for h in range(1, d + 1)) for i in range(n))


def union(A, s):
    u = 0
    for i in bits(s):
        u |= A[i]
    return u


def free(A, q):
    for i in range(len(A)):
        t = 1 << i
        for _ in range(q):
            t = union(A, t)
            if t >> i & 1:
                return False
    return True


def strong(A):
    for i in range(len(A)):
        u = 1 << i
        while (t := u | union(A, u)) != u:
            u = t
        if u.bit_count() < len(A):
            return False
    return True


def partitions(H):
    masks, offsets, start = [], [], 0
    for h in H:
        offsets.append(start)
        masks.append(((1 << len(h)) - 1) << start)
        start += len(h)
    return masks, offsets


def lex(B, H):
    masks, offsets = partitions(H)
    return tuple((row << offsets[i]) | union(masks, B[i])
                 for i, h in enumerate(H) for row in h)


def minimal(E):
    result = []
    for u in sorted(set(E), key=int.bit_count):
        if not any(u & w == w for w in result):
            result.append(u)
    return tuple(sorted(result))


def rows(A, closed=False):
    return minimal(a | (int(closed) << i) for i, a in enumerate(A))


def walks(A, k):
    def extend(i, j, w):
        if not j:
            yield w
        else:
            for v in bits(A[i]):
                yield from extend(v, j - 1, w + (v,))
    for i in range(len(A)):
        yield from extend(i, k, (i,))


def paths(A, k):
    return tuple(sorted({sum(1 << i for i in w) for w in walks(A, k)}))


def faces(n, E):
    return {s for s in range(1 << n) if not any(s & e == e for e in E)}


def dual(n, E):
    return minimal(u for u in range(1 << n) if all(u & e for e in E))


def add_scaled(v, w, a, p):
    for i, z in w.items():
        b = v.get(i, 0) + a * z
        if p:
            b %= p
        if b:
            v[i] = b
        else:
            v.pop(i, None)


def inv(x, p):
    return pow(x, -1, p) if p else F(1, x)


def boundary(s, allowed):
    return {s ^ (1 << i): (-1)**j for j, i in enumerate(bits(s))
            if s ^ (1 << i) in allowed}


def pairs(fam, p=0, level=None):
    """Persistence reduction of the augmented chains, with actual face labels."""
    if level is None:
        level = dict.fromkeys(fam, 0)
    order = sorted(fam, key=lambda s: (level[s], s.bit_count(), s))
    index = {s: i for i, s in enumerate(order)}
    piv = {}
    for s in order:
        v = boundary(s, index)
        while v:
            b = max(v, key=index.get)
            if b not in piv:
                piv[b] = (s, v)
                break
            w = piv[b][1]
            add_scaled(v, w, -v[b] * inv(w[b], p), p)
    return {b: w[0] for b, w in piv.items()}


def hom(faceset, p=0):
    paired = pairs(faceset, p)
    return Counter(s.bit_count() for s in set(faceset) - paired.keys() - set(paired.values()))


def hoch(n, edges, p=0):
    c = Counter()
    fam = faces(n, edges)
    for u in range(1 << n):
        for d, m in hom({s for s in subsets(u) if s in fam}, p).items():
            c[u.bit_count() - d, u] += m
    return c


def taylor(edges, p):
    """Cancel units, retaining scalar entries. Monomials follow from the shifts."""
    indices = range(1 << len(edges))
    lcm = {s: union(edges, s) for s in indices}
    diff = {s: boundary(s, lcm) for s in indices}
    while True:
        pivot = next(((a, b) for a, v in diff.items() for b in v if lcm[b] == lcm[a]), None)
        if pivot is None:
            break
        a, b = pivot
        col = diff.pop(a)
        del diff[b]
        for w in diff.values():
            if b in w:
                add_scaled(w, col, -w[b] * inv(col[b], p), p)
            w.pop(a, None)
    for s, v in diff.items():
        square = {}
        for b, x in v.items():
            assert lcm[b] != lcm[s] and lcm[b] & lcm[s] == lcm[b]
            add_scaled(square, diff[b], x, p)
        assert not square
    return Counter((s.bit_count(), lcm[s]) for s in diff)


def hilbert(n, family, table):
    # Numerator with denominator (1-t)^n from faces vs minimal shifts.
    h = [0] * (n + 1)
    b = h.copy()
    for s in family:
        j = s.bit_count()
        for r in range(n - j + 1):
            h[j + r] += comb(n - j, r) * (-1)**r
    for (i, s), count in table.items():
        b[s.bit_count()] += (-1)**i * count
    assert h == b
    return tuple(h)


def invariants(n, E, p=0):
    tab = hoch(n, E, p)
    fam = faces(n, E)
    hilbert(n, fam, tab)
    return (max(i for i, s in tab), max(s.bit_count() - i for i, s in tab),
            max(s.bit_count() for s in fam))


def comp_linear(n, E, p=0):
    for d in range(1, n + 1):
        K = tuple(s for s in range(1 << n) if s.bit_count() == d
                  and any(s & e == e for e in E))
        if K and invariants(n, K, p)[1] + 1 != d:
            return False
    return True


def minimal_checks():
    tests = 0
    for n in range(3, 8):
        for t in range(1, n):
            E = cyclic_windows(n, t)
            J = dual(n, E)
            for p in (0, 2, 5):
                for K in (E, J):
                    B = hoch(n, K, p)
                    if len(K) <= 8:
                        assert B == taylor(K, p)
                        tests += 1
                    hilbert(n, faces(n, K), B)
            a, r, dim = invariants(n, E)
            b, z, h = invariants(n, J)
            assert (b, z, h) == (r + 1, a - 1, n - t)
            assert n - a == r and dim == n - (n + t - 1) // t
            assert comp_linear(n, J) == (n - a == dim) == (t == 1 or n in (t+1, 2*t+1))
            assert comp_linear(n, E) == (n - b == h) == (t == 1 or n <= t+2)
    for q, d in ((2, 2), (3, 2), (5, 1)):
        A = cycle(q*d + 1, d)
        n = len(A)
        flags = {0}
        for s in range(1, 1 << n):
            if any((s ^ (1 << i)) in flags and (s ^ (1 << i)) & ~A[i] == 0 for i in bits(s)):
                flags.add(s)
        assert flags == faces(n, dual(n, cyclic_windows(n, n-d-1)))
    print("Minimal Taylor complexes vs Hochster, with Hilbert and duality checks:", tests)


def mat(n, E):
    return [tuple((e >> i) & 1 for i in range(n)) for e in E]


def marked(A, q):
    return [[int(i == j) + q * (a >> j & 1) for j in range(len(A))]
            for i, a in enumerate(A)]


def lp(C, costs=None):
    """min costs*x for Cx>=1, x>=0. Bland pivots on the packing dual."""
    if not C:
        return F(0)
    if any(not any(row) for row in C):
        return None
    m, n = len(C), len(C[0])
    c = [1]*n if costs is None else costs
    T = [[F(x) for x in col] + [F(i == j) for j in range(n)] + [F(c[i])]
         for i, col in enumerate(zip(*C))]
    T.append([F(-1)]*m + [F(0)]*(n+1))
    basis = list(range(m, m+n))
    while any(x < 0 for x in T[-1][:-1]):
        j = next(i for i, a in enumerate(T[-1]) if a < 0)
        r = min((T[i][-1] / T[i][j], basis[i], i) for i in range(n) if T[i][j] > 0)[2]
        basis[r] = j
        T[r] = [v / T[r][j] for v in T[r]]
        for i in range(n+1):
            if i != r and T[i][j]:
                T[i] = [a - T[i][j]*b for a, b in zip(T[i], T[r])]
    x = T[-1][m:-1]
    y = [F(0)] * (m+n)
    for i, v in enumerate(basis):
        y[v] = T[i][-1]
    assert min(x + y) >= 0 and all(sum(a*b for a, b in zip(row, x)) >= 1 for row in C)
    assert all(sum(a*b for a, b in zip(col, y)) <= h for col, h in zip(zip(*C), c))
    assert sum(y[:m]) == T[-1][-1] == sum(a*b for a, b in zip(c, x))
    return T[-1][-1]


def integer_cover(C, m):
    """Exact unbounded integer cover by memoized residual demands."""
    if not C:
        return 0
    if any(not any(row) for row in C):
        return None
    cols = list(zip(*C))
    choices = [[c for c in cols if c[i]] for i in range(len(C))]

    @lru_cache(None)
    def visit(b):
        if not any(b):
            return 0
        i = min((j for j, r in enumerate(b) if r), key=lambda j: (len(choices[j]), -b[j]))
        return 1 + min(visit(tuple(max(0, s-t) for s, t in zip(b, c))) for c in choices[i])

    ans = visit((m,)*len(C))
    visit.cache_clear()
    return ans


def sym_alpha(n, E, m):
    return integer_cover(mat(n, E), m)


def ordinary_order(E, cap):
    @lru_cache(None)
    def rec(a):
        return max([0]+[1 + rec(tuple(x-(e >> i & 1) for i, x in enumerate(a)))
                        for e in E if all(a[i] for i in bits(e))])
    return rec(tuple(cap))


def cyclic_windows(n, t):
    return tuple(sorted({sum(1 << ((i + h) % n) for h in range(t))
                         for i in range(n)}))


def cycle_betti(n, t):
    """Hochster table for the quotient by all cyclic t-windows."""
    tab = Counter({(0, 0): 1})
    for u in range(1, (1 << n) - 1):
        i = 0
        for a in bits(u):
            if u >> ((a - 1) % n) & 1:
                continue
            length = 1
            while u >> ((a + length) % n) & 1:
                length += 1
            b, r = divmod(length, t + 1)
            if r not in (0, t):
                break
            i += 2 * b + (r == t)
        else:
            tab[i, u] = 1
    p, r = divmod(n, t + 1)
    tab[2 * p + (r > 0), (1 << n) - 1] = 1 if r else t
    return tab


def folded_betti(n, size):
    """Restrict the interval facets, fold dominated labels, apply the sphere formula."""
    tab = Counter()
    intervals = cyclic_windows(n, size)
    for u in range(1 << n):
        w = u
        while True:
            masks = {w & a for a in intervals}
            facets = [a for a in masks if not any(a != b and a & b == a for b in masks)]
            m = w.bit_count()
            if m == 0:
                tab[u.bit_count(), u] = 1
                break
            if w in facets:
                break
            for i in bits(w):
                common = w ^ (1 << i)
                for a in facets:
                    if a >> i & 1:
                        common &= a
                if common:
                    w ^= 1 << i
                    break
            else:
                s = facets[0].bit_count() - 1
                assert len(facets) == m and all(a.bit_count() == s + 1 for a in facets)
                ell, r = divmod(s, m - s)
                tab[u.bit_count() - 1 - 2 * ell - (r > 0), u] = 1 if r else m - s - 1
                break
    return tab


def cyclic_gaps(n, u):
    v = list(bits(u))
    return [b - a for a, b in zip(v, v[1:] + [v[0] + n])]


def path_counts(n, d, k):
    """Coefficient extraction in a polynomial in circumference and occupied sites."""
    cluster = Counter()
    short = Counter({0: 1})
    for size in range(1, k + 1):
        nxt = Counter()
        for span, mult in short.items():
            for gap in range(d + 1, n - span + 1):
                cluster[span + gap, size] += mult
            for gap in range(1, d + 1):
                nxt[span + gap] += mult
        short = nxt
    answer = Counter({0: 1})
    power = Counter({(0, 0): 1})
    for c in range(1, n // (d + 1) + 1):
        nxt = Counter()
        for (a, b), m in power.items():
            for (l, s), r in cluster.items():
                if a + l <= n:
                    nxt[a + l, b + s] += m * r
        power = nxt
        for (a, b), m in power.items():
            if a == n:
                assert (n * m) % c == 0
                answer[b] += (n * m) // c
    return answer


def cut_path_checks(n, d, k, generators):
    """Star quotient recurrence on every support admitting a long gap."""
    a = cycle(n, d)
    adj = [a[i] | sum(1 << j for j in range(n) if a[j] >> i & 1) for i in range(n)]
    family = faces(n, generators)
    memo = {0: Counter({0: 1})}
    expected = Counter({(0, 0): 1})
    for u in range(1, 1 << n):
        labels = list(bits(u))
        gaps = cyclic_gaps(n, u)
        if max(gaps) <= d:
            # Independent relative boundary on uncut supports. A face survives
            # precisely when adjoining the chosen vertex produces a nonface.
            w = u & (u-1)
            v = u ^ w
            listed = {s for s in subsets(w) if s in family and s | v not in family}
            for j, mult in hom(listed).items():
                expected[u.bit_count() - j, u] = mult
            continue
        v = labels[(gaps.index(max(gaps)) + 1) % len(labels)]
        result = Counter()
        for subset in combinations(bits(u ^ (1 << v)), k):
            t = sum(1 << i for i in subset)
            if not t & adj[v] or sum(g > d for g in cyclic_gaps(n, t)) > 1:
                continue
            rest = u & ~t
            for i in subset:
                rest &= ~adj[i]
            for degree, mult in memo[rest].items():
                result[degree + k] += mult
        memo[u] = result
        for j, count in result.items():
            expected[u.bit_count() - j, u] = count
    actual = hoch(n, generators)
    assert expected == actual


def window_rho(n, t):
    return max([F(1)] + [F(r * ((s + r - 1) // r), s)
                         for s in range(3, n + 1) for r in range(2, s)
                         if gcd(r, s) == 1 and r * n <= s * t and s * (t + 1) <= (r + 1) * n])


def window_rho_checks(n, t, edges, covers):
    # Enumerate all possible fractional vertex supports independently of the gap inequalities.
    values = [F(1)]
    for u in range(1, 1 << n):
        s = u.bit_count()
        tight = {e & u for e in edges}
        r = min(e.bit_count() for e in tight)
        tight = {e for e in tight if e.bit_count() == r}
        if 1 < r < s and len(tight) == s and gcd(r, s) == 1:
            integral = min(e.bit_count() for e in covers if e & u == e)
            assert integral == (s + r - 1) // r
            values.append(F(integral * r, s))
    assert max(values) == window_rho(n, t)


def windows_checks():
    instances = ((2, 2), (2, 3), (3, 2), (4, 2), (6, 1))
    count = 0
    for q, d in instances:
        n = q * d + 1
        a = cycle(n, d)
        for t in (d, d + 1):
            edges = cyclic_windows(n, t)
            assert set(edges) == set(rows(a, t == d + 1))
            covers = dual(n, edges)
            assert hoch(n, edges) == cycle_betti(n, t)
            assert hoch(n, covers) == folded_betti(n, n - t)
            window_rho_checks(n, t, edges, covers)
            # N(n,t-1) is dual to the ideal of (n-t)-windows.
            dowker = dual(n, cyclic_windows(n, n - t))
            table = Counter({(0, 0): 1})
            for u in range(1, 1 << n):
                breaks = sum(g >= t for g in cyclic_gaps(n, u))
                if breaks != 1:
                    table[u.bit_count() - (1 if breaks else 2), u] = breaks - 1 if breaks else 1
            assert hoch(n, dowker) == table
        for k in range(1, q + 1):
            gens = paths(a, k)
            counts = path_counts(n, d, k)
            assert counts == Counter(u.bit_count() for u in faces(n, gens))
            assert max(counts) == max(min(k * c, n - d * c) for c in range(1, n // (d + 1) + 1))
            cut_path_checks(n, d, k, gens)
            count += 1
    print("Window, dual and Dowker tables:", 2 * len(instances), "triples. Path checks:", count)

def pin_data(q, step):
    """Return the fiber, a primal and a dual of its score covering LP."""
    n = 2 * q + 5
    u, w, v, z = range(n, n + 4)
    graph = tuple(1 << ((i + step) % n) for i in range(n)) + (
        1, 1 << v, 1 << z, 2)
    def T(t):
        return (F(1) - t) / q
    a = T(0)
    b = T(a)
    c = T(b)
    x = [F(0)] * (n + 4)
    y = x.copy()
    x[0], x[1], x[v], x[z] = a, c, a, b
    for pin in (0, 1):
        i = pin
        while (j := (i + step) % n) not in (0, 1):
            x[j] = T(x[i])
            i = j
        while i != pin:
            j = (i - step) % n
            y[j] = T(y[i])
            i = j
    for i, j in ((u, 0), (z, 1), (v, z), (w, v)):
        y[i] = T(y[j])
    return graph, x, y


def check_lift(q, graph, x, y):
    """Check both probability strategies after the full cycle substitution."""
    assert min(x + y) >= 0 and sum(x) == sum(y) > 0
    blocks = q + 1
    D = lex(cycle(blocks), (graph,) * blocks)
    assert free(D, q) and strong(D)
    value = (q + F(1) / sum(x)) / blocks
    X = [w / (blocks * sum(x)) for w in x] * blocks
    Y = [w / (blocks * sum(y)) for w in y] * blocks
    assert sum(X) == sum(Y) == 1
    load = Y.copy()
    for i, row in enumerate(D):
        assert X[i] + q * sum(X[j] for j in bits(row)) >= value
        for j in bits(row):
            load[j] += q * Y[i]
    assert max(load) == value
    return D, value


def pin_path_counts(graph, k):
    # Squarefree elements of the k-path ideal through two degrees above alpha.
    full = (1 << len(graph)) - 1
    gens = paths(graph, k)
    one, two = set(), set()
    for mask in gens:
        rest = full ^ mask
        for i in bits(rest):
            bigger = mask | (1 << i)
            one.add(bigger)
            for j in bits(rest >> (i + 1)):
                two.add(bigger | (1 << (i + 1 + j)))
    return len(gens), len(one), len(two)


def odd_checks(q):
    n = 2 * q + 1
    cycle_graph = cycle(n)
    chord = (cycle_graph[0] | 4,) + cycle_graph[1:]
    assert all(free(G, q) and strong(G) for G in (cycle_graph, chord))
    odd, line = (rows(G, True) for G in (cycle_graph, chord))
    assert set(line) == set(odd) - {3}
    if n <= 7:
        for m in (1, 2, 3):
            assert sym_alpha(n, odd, m) == (m * n + 1) // 2
            assert sym_alpha(n, line, m) == m * q
    # Uniform capacity h.  For the odd cycle, use balanced translates
    # in step-two order to attain the degree upper bound on ordinary order.
    covers = [sum(1 << ((2 * (i + j)) % n) for j in range(q + 1))
              for i in range(n)]
    assert all(C & edge for C in covers for edge in odd)
    for h in range(1, 2 * n + 1):
        r = h * n // (q + 1)
        counts = [((i + 1) * r) // n - (i * r) // n for i in range(n)]
        assert sum(counts) == r
        assert max(sum(c for C, c in zip(covers, counts) if C >> j & 1)
                   for j in range(n)) <= h
        assert (r + 1) * (q + 1) > h * n
        assert F(2 * h, r + 1) < F(2 * q + 2, n)
    # The alternate classes along 1,2,...,n-1,0 give two disjoint covers.
    smaller = sum(1 << j for j in range(2, n, 2))
    larger = ((1 << n) - 1) ^ smaller
    assert smaller.bit_count() == q
    assert all(E & smaller and E & larger for E in line)
    return F(2 * (q + 1), n), F(1)


def blind_checks():
    checked = 0
    for q in range(2, 8):
        assert odd_checks(q) == (F(2 * q + 2, 2 * q + 1), 1)
        P, x, y = pin_data(q, 1)
        R, a, b = pin_data(q, -1)
        D, vd = check_lift(q, P, x, y)
        E, ve = check_lift(q, R, a, b)
        assert vd < ve < 1
        assert rows(D) == rows(E) and rows(D, True) == rows(E, True)
        assert paths(D, 1) == paths(E, 1)
        for k in range(2, q + 1):
            i, j, s = pin_path_counts(P, k)
            assert pin_path_counts(R, k) == (i, j, s + 1)
            checked += 1

        r = q + 1
        inward = (0,) + (1,) * r
        outward = ((1 << (r + 1)) - 2,) + (0,) * r
        center = [F(1)] + [F(0)] * r
        leaves = [F(0)] + [F(1)] * r
        U, vu = check_lift(q, inward, center, center)
        V, vv = check_lift(q, outward, leaves, leaves)
        assert vu == 1 and vv == (q + F(1, r)) / (q + 1)
        # Reverse the base order to get the literal opposite on the same labels.
        rev = tuple(sum(1 << i for i in range(len(U)) if U[i] >> j & 1)
                    for j in range(len(U)))
        perm = [(-i % (q + 1)) * (r + 1) + j
                for i in range(q + 1) for j in range(r + 1)]
        assert all(rev[perm[i]] == sum(1 << perm[j] for j in bits(V[i]))
                   for i in range(len(V)))
        assert rows(U) == rows(rev)
        assert (len(rows(U, True)), len(rows(rev, True))) == (q + 1, r * (q + 1))
        assert paths(U, 1) == paths(rev, 1)
        if len(U) <= 16:
            assert all(paths(U, k) == paths(rev, k) for k in range(2, q + 1))

        n, target = 4 * q + 3, 2 * q + 1
        A = list(cycle(n))
        B = [1 << ((i - 1) % n) for i in range(n)]
        A[0] |= 1 << target
        B[1] |= 1 << target
        H, K = tuple(A) + (1,), tuple(B) + (1,)
        W, Z = (lex(cycle(q + 1), (G,) * (q + 1)) for G in (H, K))
        assert all(free(G, q) and strong(G) for G in (W, Z))
        assert rows(W, True) == rows(Z, True)
        assert len(rows(W)) == (q + 1) * (n - 1) and len(rows(Z)) == (q + 1) * n
        assert all(M.bit_count() == n + 2 for M in rows(W) + rows(Z))
        for k in range(1, q + 1):
            witness = (1 << target) | sum(1 << (-i % n) for i in range(k))
            assert witness in paths(H, k) and witness not in paths(K, k)
    print("Blindness and containment: 6 cutoffs, 3 strong pairs each,",
          checked, "fiber path Hilbert comparisons, odd-cycle and path orders")

def local_levels(G, kind):
    """Stages on all subsets, including those of a partial block."""
    n = len(G)
    full = (1 << n) - 1
    stages = {}
    if kind in ('closed', 'open'):
        edges = rows(G, kind == 'closed')
        for s in range(full+1):
            stages[s] = 2 if s == full else int(any(s & e == e for e in edges))
    elif kind in ('flag', 'nerve'):
        stages[0] = 0
        for s in range(1, full+1):
            if kind == 'flag':
                good = any((s ^ (1 << i)) & ~G[i] == 0 and stages[s ^ (1 << i)] <= 1
                           for i in bits(s))
            else:
                good = any(all(((G[i] | (1 << i)) >> j) & 1 for i in bits(s))
                           for j in range(n))
            stages[s] = 1 if good else 2
    else:
        lengths = [paths(G, k) for k in range(kind+1)]
        for s in range(full+1):
            stages[s] = max([0] + [k+1 for k, E in enumerate(lengths)
                                   if any(s & e == e for e in E)])
    return stages


def base_rule(B, kind):
    if kind in ('open', 'closed'):
        return lambda a: all(a[i] == 0 or any(a[j] != 2 for j in bits(row))
                             for i, row in enumerate(B))
    if kind == 'nerve':
        return lambda a: any(a[j] <= 1 and all(i == j or B[i] >> j & 1
                                                 for i, t in enumerate(a) if t)
                             for j in range(len(B)))
    if kind == 'flag':
        flag = local_levels(B, 'flag')
        return lambda a: max(a) <= 1 and flag[sum(1 << i for i, t in enumerate(a) if t)] <= 1
    words = [w for k in range(kind+1) for w in walks(B, k)]
    return lambda a: all(min(a[i] for i in w) == 0 or sum(a[i] for i in w) <= kind
                         for w in words)


def barcode_table(H, stages, rule, p):
    """Tensor one finite interval per nonempty block and test switched deaths."""
    masks, offsets = partitions(H)
    local = []
    for g, f in zip(H, stages):
        ls = {0: [(0, f[0], None)]}
        for u in range(1, 1 << len(g)):
            P = pairs(list(subsets(u)), p, f)
            assert len(P)*2 == (1 << u.bit_count())
            ls[u] = [(a.bit_count(), f[a], f[b]) for a, b in P.items() if f[a] != f[b]]
        local.append(ls)
    out = Counter()
    for u in range(1 << sum(map(len, H))):
        pieces = [L[(u & m) >> o] for L, m, o in zip(local, masks, offsets)]
        for choice in product(*pieces):
            shift = sum(d for d, _, _ in choice)
            active = sum(1 << i for i, (_, _, y) in enumerate(choice) if y is not None)
            link = {s for s in subsets(active)
                    if rule(tuple(c[2] if s >> i & 1 else c[1] for i, c in enumerate(choice)))}
            for j, count in hom(link, p).items():
                out[u.bit_count() - shift - j, u] += count
    return out


def mass_matrix(B, H, kind, q):
    def efficiency(g):
        v = lp(marked(g, q) if kind == 'mark' else mat(len(g), rows(g, kind == 'closed')))
        return F(0) if v is None else 1/v
    return [[efficiency(H[i]) if i == j else (q if kind == 'mark' else 1)*(r >> j & 1)
             for j in range(len(B))] for i, r in enumerate(B)]


def profile_counts(stages, rule):
    levels = [Counter((v, s.bit_count()) for s, v in L.items()) for L in stages]
    out = Counter()
    for term in product(*levels):
        if rule(tuple(v for v, d in term)):
            c = 1
            for L, z in zip(levels, term):
                c *= L[z]
            out[sum(d for v, d in term)] += c
    return out


def substitution_checks():
    count = 0
    for q, B, H in ((2, cycle(3), ((2, 0), cycle(3), (0,))),
                    (3, cycle(4), ((0,), (2, 0), (0, 0), (0,))),
                    (4, (6, 4, 0), ((0,), (2, 4, 0), (0, 0)))):
        G = lex(B, H)
        n = len(G)
        assert free(G, q)
        for kind in ('open', 'closed', 'mark'):
            C = marked(G, q) if kind == 'mark' else mat(n, rows(G, kind == 'closed'))
            assert lp(C) == lp(mass_matrix(B, H, kind, q))
            for m in (1, 2, 3):
                assert integer_cover(C, m) == integral_blocks(B, H, kind, q, m)
        for kind in ['open', 'closed', 'flag', 'nerve'] + list(range(1, q+1)):
            stages = [local_levels(g, kind) for g in H]
            rule = base_rule(B, kind)
            if kind in ('open', 'closed'):
                E = rows(G, kind == 'closed')
            elif isinstance(kind, int):
                E = paths(G, kind)
                assert E == segments(B, H, kind)
            else:
                E = minimal(s for s, v in local_levels(G, kind).items() if v == 2)
            # Test both downsets. The dual profile uses complementation in each full block.
            for twist in (False, True):
                if twist:
                    E = dual(n, E)
                    top = kind + 1 if isinstance(kind, int) else 2
                    stages = [{u: top-L[(len(L)-1) ^ u] for u in L} for L in stages]
                    rule = lambda a, f=rule: not f(tuple(top-x for x in a))
                family = faces(n, E)
                assert profile_counts(stages, rule) == Counter(u.bit_count() for u in family)
                masks, offsets = partitions(H)
                profiles = {u for u in range(1 << n)
                            if rule(tuple(L[(u & m) >> o] for L, m, o in zip(stages, masks, offsets)))}
                assert profiles == family
                complement = minimal(((1 << n)-1) ^ u for u in profiles)
                assert lp(mat(n, complement)) == lp(mat(n, dual(n, E)))
                for p in (0, 2):
                    direct = hoch(n, E, p)
                    assert direct == barcode_table(H, stages, rule, p)
                    if len(E) <= 8:
                        assert taylor(E, p) == direct
                    hilbert(n, family, direct)
                    count += 1
    print("Substitution, primal/dual profiles and induced barcode tables:", count)


def excess_degrees(A, q, r, bound):
    """Use row excesses and the actual inverse to tabulate the least defects."""
    C = marked(A, q)
    n = len(C)
    T = [[F(z) for z in row] + [F(i == j) for j in range(n)] for i, row in enumerate(C)]
    for j in range(n):
        k = next(i for i in range(j, n) if T[i][j])
        T[j], T[k] = T[k], T[j]
        T[j] = [x/T[j][j] for x in T[j]]
        for i in range(n):
            if i != j:
                T[i] = [x-T[i][j]*y for x, y in zip(T[i], T[j])]
    out = [n-r] * (bound+1)
    for c in range(1, n-r):
        for bars in combinations(range(n*c+n-1), n-1):
            z = (-1,) + bars + (n*c+n-1,)
            w = [r + b-a-1 for a, b in zip(z, z[1:])]
            v = [sum(x*y for x, y in zip(row[n:], w)) for row in T]
            if all(x.denominator == 1 for x in v):
                for h in range(max(0, int(-min(v))), bound+1):
                    out[h] = min(out[h], c)
        if out[0] == c:
            break
    return out


def symbolic_checks():
    count = 0
    for q, d in ((2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (5, 1), (7, 1)):
        n = q*d+1
        G = cycle(n, d)
        C = marked(G, q)
        assert lp(C) == 1
        separated = [row + tuple(int(i == j) for j in range(n))
                     for i, row in enumerate(mat(n, G))]
        assert lp(separated, [1]*n+[F(1, d)]*n) == q + F(1, d)
        assert all(sum(col) == d for col in zip(*mat(n, G)))
        if n*q <= 25:
            L = lex(G, ((0,)*q,)*n)
            E = rows(L, True)
            assert lp(mat(len(L), E)) == q
            assert sym_alpha(len(L), E, 1) == q+1
            if d == 2:
                assert sym_alpha(len(L), E, 2) == 2*q+1
        for t in (d, d+1):
            E = cyclic_windows(n, t)
            J = dual(n, E)
            assert lp(mat(n, E)) == F(n, t)
            assert lp(mat(n, J)) == F(n, (n+t-1)//t)
            for m in range(1, 5):
                assert sym_alpha(n, E, m) == (n*m+t-1)//t
            if t == d:
                assert window_rho(n, d) == F((q+1)*d, n)
        for k in range(1, q+1):
            E = paths(G, k)
            assert lp(mat(n, E)) == F(n, k+1)
            J = dual(n, E)
            assert lp(mat(n, J)) == F(n, min(s.bit_count() for s in J))
        for m in range(1, n+2):
            a = integer_cover(C, m)
            assert a >= m and (a == m) == (m % n == 0)
            count += 1
        if n <= 5:
            for r in range(1, n):
                for h, c in enumerate(excess_degrees(G, q, r, 2)):
                    assert integer_cover(C, h*n+r) == h*n+r+c
    for q in range(2, 5):
        A = cycle(q+1)
        L = lex(A, ((0,)*q,)*len(A))
        for m in (1, 2):
            C = rows(L, True)
            a = sym_alpha(len(L), C, m)
            candidates = (sum(x) for x in product(range(q*m+1), repeat=len(A))
                          if all(x[i]//q + x[(i+1) % len(A)] >= m for i in range(len(A))))
            assert a == min(candidates)
    print("Marked degrees:", count, "plus inverse-excess, clone and exact fractional checks")


def containment_checks():
    count = 0
    for n in range(3, 8):
        E = cyclic_windows(n, 2)
        J = dual(n, E)
        for a in product(range(3), repeat=n):
            m = min(a[i]+a[i-1] for i in range(n))
            expected = min(m, sum(a)//((n+1)//2))
            # In a bipartite cycle the second bound is automatic.
            assert ordinary_order(J, a) == expected
            for q in range(2, n):
                score = min(a[i-1]+q*a[i] for i in range(n))
                assert expected >= score//q
            count += 1
    for n in range(3, 7):
        for t in range(1, n):
            E = cyclic_windows(n, t)
            J = dual(n, E)
            for a in product(range(2), repeat=n):
                x = lp(mat(n, E), a)
                m = min(sum(a[i] for i in bits(u)) for u in J)
                assert ordinary_order(E, a) == x.numerator // x.denominator
                assert m <= window_rho(n, t)*x
    print("Exact cover orders on cycle capacities:", count, "and edge packing roundings")


def residue_rho(n, E, generators):
    """Ordinary target I(E), source specified by its positive-grade generators.
    Compute periods by scaled integral packing and enumerate the finite box.
    """
    slopes, periods = [], []
    for a, m in generators:
        f = lp(mat(n, E), a)
        assert f > 0
        slopes.append(m/f)
        h = f.denominator
        while ordinary_order(E, [h*x for x in a]) != h*f:
            h += f.denominator
        periods.append(h)
    rho = max(slopes)
    for r in product(*(range(h) for h in periods)):
        m = sum(b*j for b, (_, j) in zip(r, generators))
        if not m:
            continue
        a = [sum(b*v[i] for b, (v, _) in zip(r, generators)) for i in range(n)]
        rho = max(rho, F(m, ordinary_order(E, a)+1))
    return rho


def cycle_rees_checks():
    for n in range(3, 9):
        C = cyclic_windows(n, 2)
        for E in (C, C[1:]):
            J = dual(n, E)
            # Every indecomposable higher cover is the all-ones 2-cover
            # on an odd cycle, as shown by the palette proof.
            g = [(a, 1) for a in mat(n, J)]
            odd = (len(E) == n and n % 2)
            if odd:
                g.append(((1,)*n, 2))
            assert residue_rho(n, J, g) == (F(n+1, n) if odd else 1)
    print("Finite ordinary resurgence box: cycles and paths, orders 3 through 8")


def triangle_fibers(q):
    n = 2*q+1
    # Replace 0 by three tails, add three private leaves to block 1.
    core = [7] + [1 << (i+2) for i in range(1, n)]
    leaves = 7 << (n+2)
    A = [(core[1] | core[2] | leaves) ^ (1 << (n+2+i)) for i in range(3)]
    A += [core[(i+1) % n] | core[(i+2) % n] for i in range(1, n)]
    A += [core[2] | core[3]]*3
    return tuple(A), core, leaves


def rooted_checks():
    roots = 0
    for q in range(2, 7):
        A, core, leaves = triangle_fibers(q)
        n = len(A)
        assert strong(A) and free(A, q)
        assert lp(mat(n, A)) == F(2*q+1, 2)
        assert lp(marked(A, q)) >= 1
        for r in range(n):
            R = 1 << r
            for _ in range(q-1):
                R |= union(A, R)
            E = minimal(A[i] for i in bits(R))
            assert all(e & (1 << r) == 0 for e in E)
            assert lp(mat(n, E)) >= q
            roots += 1
            if r == n-4:
                # All three special rows are present. The remaining support
                # supplies all other rows twice without using either core 1,2.
                a = [1 if leaves >> j & 1 else 0 if j in (3, 4) else 2 for j in range(n)]
                assert R & 7 == 7
                assert all(sum(a[j] for j in bits(e)) >= 2 for e in E)
                assert all((e & leaves).bit_count() == 2 for e in A[:3])
                if q <= 3:
                    covers = dual(n, E)
                    assert ordinary_order(covers, a) == 1
    print("Rooted symbolic certificates and indecomposable double covers:", roots, "roots")


def lifted_path_histogram(A, q):
    """Capacity distribution by subset size, computed directly on the child.
    The child is functional and has no directed cycle on <= q+3 labels.
    """
    n = len(A)
    heads = [next(bits(row)) for row in A]
    local = Counter()
    for d in range(q+4):
        for labels in combinations(range(n), d):
            s = sum(1 << j for j in labels)
            longest = 0
            for j in labels:
                h = 0
                while (s >> j) & 1:
                    h += 1
                    j = heads[j]
                longest = max(h, longest)
            local[d, longest] += 1
    # Aggregate by total size, first and last run sums, maximum run,
    # and whether all blocks so far were occupied.
    state = Counter({(0, 0, 0, 0, True): 1})
    for _ in range(q+1):
        nxt = Counter()
        for (d, start, last, top, full), count in state.items():
            for (size, score), mul in local.items():
                if d + size > q+3:
                    continue
                prefix = start + score if full else start
                suffix = last + score if size else 0
                nxt[d+size, prefix, suffix, max(top, suffix), full and size > 0] += count*mul
        state = nxt
    out = Counter()
    for (d, start, last, top, full), count in state.items():
        capacity = top if full else max(top, start + last)
        for k in range(1, q+1):
            if capacity > k:
                out[k, d] += count
    return out


def lifted_checks():
    tests = 0
    for q in range(2, 6):
        plus, minus = (lifted_path_histogram(pin_data(q, step)[0], q) for step in (1, -1))
        for k in range(2, q+1):
            assert all(plus[k, d] == minus[k, d] for d in range(k+3))
            expected = (q + 1) * sum((h+1)*comb(k-2, h)*(2*q+9)**h for h in range(k-1))
            assert minus[k, k+3] - plus[k, k+3] == expected
            tests += 1
    print("First Hilbert discrepancies on full cycle substitutions:", tests)


def segments(B, H, k):
    """Path supports via (22), independently of walks on the full graph."""
    _, shifts = partitions(H)
    result = set()
    for h in range(1, k+2):
        for indices in walks(B, h-1):
            for cuts in combinations(range(1, k+1), h-1):
                ends = (0,) + cuts + (k+1,)
                local = [paths(H[i], ends[j+1]-ends[j]-1) for j, i in enumerate(indices)]
                for choices in product(*local):
                    result.add(sum(mask << shifts[i] for mask, i in zip(choices, indices)))
    return tuple(sorted(result))


def integral_blocks(B, H, kind, q, m):
    matrices = [marked(g, q) if kind == 'mark' else mat(len(g), rows(g, kind == 'closed'))
                for g in H]
    c = q if kind == 'mark' else 1
    # Only local scores through the target grade are needed.
    choices = []
    for M in matrices:
        choices.append([(s, z) for s in range(m+1) if (z := integer_cover(M, s)) is not None]
                       if all(any(row) for row in M) else [(0, 0)])
    # Extra block mass may be needed by preceding rows even after a local optimum.
    answers = []
    for b in product(*(range(len(g)*m+1) for g in H)):
        if all(max(s for s, z in choices[i] if z <= b[i]) + c*sum(b[j] for j in bits(B[i])) >= m
               for i in range(len(B))):
            answers.append(sum(b))
    return min(answers, default=None)


def clone_checks():
    for q in range(2, 6):
        for A in (cycle(q+2), (2, 4, 0), (6, 4, 0), (0, 0)):
            L = lex(A, ((0,)*q,)*len(A))
            E = rows(L, True)
            assert lp(mat(len(L), E)) == q*lp(marked(A, q))
            for a in product(range(3), repeat=len(A)):
                grade = min(a[i]+q*sum(a[j] for j in bits(r)) for i, r in enumerate(A))
                assert grade == min(sum(a[j//q] for j in bits(e)) for e in E)
    print("Diagonal pullbacks and fractional costs on cycles, DAGs and sinks: 16 inputs")


def main():
    start = monotonic_ns()
    assert __debug__ and not list(Path(__file__).parent.rglob('__pycache__'))
    for check in (minimal_checks, windows_checks, substitution_checks, symbolic_checks,
                  containment_checks, cycle_rees_checks, rooted_checks, blind_checks,
                  lifted_checks, clone_checks):
        check()
    assert not list(Path(__file__).parent.rglob('__pycache__'))
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    ms = (monotonic_ns() - start) // 1000000
    assert rss < 585937 and ms < 60000
    print("PASS | elapsed ms", ms, "| peak RSS KiB", rss, "| cache directories 0")


if __name__ == '__main__':
    main()
