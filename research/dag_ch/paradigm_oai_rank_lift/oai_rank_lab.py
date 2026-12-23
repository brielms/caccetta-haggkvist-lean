"""Exact, self-contained checks for oai_rank_report.md. No network or file I/O."""
from collections import deque
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random

PRIME = 1_000_000_007
SEEDS = (310431, 730091)
ROWS12 = ("000000110010", "001100001001", "100000001010", "001011001001",
          "100001010010", "101000010010", "010100000100", "010000100100",
          "100010000010", "010100000001", "000000110100", "101011001000")


def square(n):
    return set(product(range(n), repeat=2))


def diag(n):
    return {(i, i) for i in range(n)}


def tr(a):
    return {(j, i) for i, j in a}


def mul(a, b):
    f = {}
    for i, j in b:
        f.setdefault(i, set()).add(j)
    return {(i, k) for i, j in a for k in f.get(j, ())}


def lf(a, p):
    return mul(tr(a), p)


def rt(a, q):
    return mul(q, a)


def cyc(n, steps):
    return {(i, (i + d) % n) for i in range(n) for d in steps}


def sub(arcs, blocks):
    v = [(i, j) for i, (m, _) in enumerate(blocks) for j in range(m)]
    return {(x, y) for x, (i, j) in enumerate(v) for y, (k, t) in enumerate(v)
            if (i, k) in arcs or (i == k and (j, t) in blocks[i][1])}


def fixtures():
    sat = [(1, set()), (4, cyc(4, [1])), (1, set()), (8, cyc(8, [1, 3]))]
    small = {(i, j) for i, row in enumerate(ROWS12)
             for j, char in enumerate(row) if char == "1"}
    for k in (1, 2, 3):
        n = 3*k + 1
        yield f"C{n}", n, cyc(n, range(1, k+1)), Q(1)
    yield "prime12", 12, small, Q(1)
    yield "Sat14", 14, sub(cyc(4, [1]), sat), Q(1)
    yield "D15", 15, cyc(15, [1, 2, 4, 8]), Q(1)
    yield "disc6", 6, {(0, 2), (1, 0), (1, 4), (1, 5), (2, 3), (3, 1),
                       (3, 4), (4, 0), (5, 0), (5, 2), (5, 4)}, Q(1)
    yield "C3", 3, cyc(3, [1]), Q(1)
    yield "T5", 5, cyc(5, [1, 2]), Q(1)
    yield "5/6*T5", 5, cyc(5, [1, 2]), Q(5, 6)
    yield "4/3*C4", 4, cyc(4, [1]), Q(4, 3)


def generic(a, rng, mod, scale=Q(1)):
    unit = scale if not mod else scale.numerator * pow(scale.denominator, -1, mod) % mod
    return {e: (unit*rng.randrange(1, mod) % mod if mod else unit*rng.randint(1, 10007))
            for e in sorted(a)}


# Matrices are lists of sparse rows. All column indices are zero based.
def mat(rows, cols, entry):
    return [{k: x for k, c in enumerate(cols) if (x := entry(r, c))} for r in rows]


def transpose(a, cols):
    t = [{} for _ in range(cols)]
    for i, row in enumerate(a):
        for j, x in row.items():
            t[j][i] = x
    return t


def mm(a, b, mod):
    rows = []
    for r in a:
        s = {}
        for j, x in r.items():
            for i, y in b[j].items():
                s[i] = s.get(i, 0) + x*y
        if mod:
            s = {i: v % mod for i, v in s.items()}
        rows.append({i: v for i, v in s.items() if v})
    return rows


def rank(a, mod):
    basis = {}
    for row in sorted(a, key=len):
        r = row.copy()
        while r:
            j = min(r)
            x = r[j]
            if j not in basis:
                inv = pow(x, -1, mod) if mod else Q(1)/x
                basis[j] = {k: (v*inv % mod if mod else v*inv) for k, v in r.items()}
                break
            for k, v in basis[j].items():
                w = r.get(k, 0) - x*v
                if mod:
                    w %= mod
                if w:
                    r[k] = w
                else:
                    r.pop(k, None)
    return len(basis)


def kernel_columns(a, width, mod):
    """Column elimination, with an explicit lift at every nonbasis coordinate."""
    basis = {}
    free, vectors = [], []
    for i, col in enumerate(transpose(a, width)):
        coeff = {i: 1}
        while col:
            j = min(col)
            x = col[j]
            if j not in basis:
                inv = pow(x, -1, mod) if mod else Q(1)/x
                basis[j] = [{k: (v*inv % mod if mod else v*inv) for k, v in vec.items()}
                            for vec in (col, coeff)]
                break
            for vec, bvec in zip((col, coeff), basis[j]):
                for k, v in bvec.items():
                    w = vec.get(k, 0)-x*v
                    if mod:
                        w %= mod
                    if w:
                        vec[k] = w
                    else:
                        vec.pop(k, None)
        if not col:
            free.append(i)
            vectors.append(coeff)
    U = transpose(vectors, width)
    assert all(U[j] == {k: 1} for k, j in enumerate(free))
    assert not any(mm(a, U, mod))
    return U


def lift_audit(L, N, B, F, gamma, nr, nz, mod, rng, expected):
    """Explicitly test normalized lifts and the exact residual conflict rank."""
    U = kernel_columns(L, nr, mod)
    W = kernel_columns(transpose(N, nz), len(N), mod)
    BU = mm(B, U, mod)
    assert not any(mm(F, BU, mod))
    weighted = [{j: (rng.randrange(1, mod) if mod else Q(rng.randint(1, 997)))
                 for j in row} for row in gamma]
    null_w = len(W)-rank(N, mod)
    K = mm(transpose(W, null_w), mm(weighted, U, mod), mod)
    assert rank(K, mod) == expected
    active = set().union(*(row for row, w in zip(gamma, W) if w))
    proj = rank([U[i] for i in active], mod)
    assert expected <= proj <= rank(BU, mod)


def matching(a):
    """Structural rank of a support via augmenting paths."""
    mate = {}

    def augment(i, seen):
        for j in a[i]:
            if j not in seen:
                seen.add(j)
                if j not in mate or augment(mate[j], seen):
                    mate[j] = i
                    return True
        return False

    return sum(augment(i, set()) for i in range(len(a)))


def flow(sizes, links, starts, ends):
    """Unit vertex capacities, infinite link capacities. Return flow and minimum cut."""
    edges = {}

    def add(i, j, c):
        edges.setdefault(i, {})[j] = c
        edges.setdefault(j, {})[i] = 0

    inf = sum(sizes.values()) + 1
    edges[-1], edges[-2] = {}, {}
    for name, size in sizes.items():
        for i in range(size):
            x = (name, i)
            add((x, 0), (x, 1), 1)
            if name in starts:
                add(-1, (x, 0), inf)
            if name in ends:
                add((x, 1), -2, inf)
    for s, t, m in links:
        for i, row in enumerate(m):
            for j in row:
                add(((s, j), 1), ((t, i), 0), inf)
    value = 0
    while True:
        prev, todo = {-1: None}, deque([-1])
        while todo and -2 not in prev:
            i = todo.popleft()
            for j, c in edges[i].items():
                if c and j not in prev:
                    prev[j] = i
                    todo.append(j)
        if -2 not in prev:
            break
        value += 1
        j = -2
        while j != -1:
            i = prev[j]
            edges[i][j] -= 1
            edges[j][i] += 1
            j = i
    cut = {s: {i for i in range(m) if ((s, i), 0) in prev and ((s, i), 1) not in prev}
           for s, m in sizes.items()}
    assert sum(map(len, cut.values())) == value
    return value, cut


def xmap(dest, src, w):
    return mat(dest, src, lambda z, r: w.get((r[0], z[0]), 0) if z[1] == r[1] else 0)


def ymap(dest, src, w):
    return mat(dest, src, lambda c, z: w.get((c[1], z[1]), 0) if c[0] == z[0] else 0)


def corners(r, c, x, y):
    z = lf(x, r) & rt(y, c)
    h = rt(tr(y), r) & lf(tr(x), c)
    return sorted(z), sorted(h)


def network(r, c, z, l, n, gamma, middle=None):
    sizes = dict(r=len(r), c=len(c), u=len(z), v=len(z))
    links = [('v', 'c', n), ('r', 'c', gamma)]
    if middle is None:
        links.append(('r', 'u', l))
    else:
        one, two = middle
        sizes['w'] = len(one)
        links.extend([('r', 'w', one), ('w', 'u', two)])
    val, cut = flow(sizes, links, 'rv', 'cu')
    rs = set(range(len(r))) - cut['r']
    cs = set(range(len(c))) - cut['c']
    assert all(rs.isdisjoint(gamma[i]) for i in cs)
    assert set(cut['r']) <= set().union(*gamma)
    assert all(gamma[i] for i in cut['c'])
    if middle is None:
        top = {i for i, row in enumerate(l) if not rs.isdisjoint(row)}
    else:
        ws = {i for i, row in enumerate(one) if not rs.isdisjoint(row)} - cut['w']
        top = {i for i, row in enumerate(two) if not ws.isdisjoint(row)}
    bot = set().union(*(n[i] for i in cs))
    assert top.isdisjoint(bot) and top <= cut['u'] and bot <= cut['v']
    cost = len(cut['r']) + len(cut['c']) + len(cut.get('w', ()))
    assert cost + len(top | bot) == val
    return val, {r[i] for i in rs}, {c[i] for i in cs}


def binary(r, c, x, y, mod, rng):
    r, c = sorted(r), sorted(c)
    z, h = corners(r, c, x, y)
    a, b = generic(x, rng, mod), generic(y, rng, mod)
    L, N = xmap(z, r, a), ymap(c, z, b)
    B, F = ymap(h, r, b), xmap(c, h, a)
    T = mm(N, L, mod)
    assert T == mm(F, B, mod)
    gamma = mat(c, r, lambda i, j: (j[0], i[0]) in x and (i[1], j[1]) in y)
    assert all(row.keys() == sup.keys() for row, sup in zip(T, gamma))
    l, n, f, b0 = (rank(M, mod) for M in (L, N, F, B))
    assert (l, n, f, b0) == tuple(map(matching, (L, N, F, B)))
    t = rank(T, mod)
    slack = t + len(z) - l - n
    k1 = rank(L+B, mod) - l
    k2 = rank(transpose(N, len(z))+transpose(F, len(h)), mod) - n
    val, rs, cs = network(r, c, z, L, N, gamma)
    assert 0 <= val-l-n <= min(k1, k2) <= min(b0, f) - t and slack >= 0
    lift_audit(L, N, B, F, gamma, len(r), len(z), mod, rng, val-l-n)
    bound = l+n+min(k1, k2)
    assert val <= bound <= len(z)+min(b0, f)-slack <= len(z)+len(h)
    assert not (lf(x, rs) & rt(y, cs))
    return (len(z), len(h), l, n, t, val, bound, slack), rs, cs


def three(r, c, a, mod, rng, scale):
    r, c = sorted(r), sorted(c)
    x = mul(a, a)
    z, h = corners(r, c, x, a)
    w = sorted(lf(a, r) & lf(tr(a), z))
    g = sorted(lf(a, h) & lf(tr(a), c))
    # The two adjacent squares must use precisely the same witness paths.
    assert set(g) == rt(tr(a), w) & lf(tr(a), c)
    aa, bb, cc = [generic(a, rng, mod, scale) for _ in range(3)]
    L1, L2, N = xmap(w, r, aa), xmap(z, w, bb), ymap(c, z, cc)
    B, F1, F2, M = ymap(h, r, cc), xmap(g, h, aa), xmap(c, g, bb), ymap(g, w, cc)
    L = mm(L2, L1, mod)
    D = mm(M, L1, mod)
    T = mm(N, L, mod)
    assert D == mm(F1, B, mod) and mm(N, L2, mod) == mm(F2, M, mod)
    assert T == mm(F2, D, mod) == mm(mm(F2, F1, mod), B, mod)
    gamma = mat(c, r, lambda i, j: (j[0], i[0]) in x and (i[1], j[1]) in a)
    assert all(row.keys() == sup.keys() for row, sup in zip(T, gamma))
    l1, l2, n, l, t, d, b = [rank(mat0, mod) for mat0 in (L1, L2, N, L, T, D, B)]
    assert l1+l2+n <= len(w)+len(z)+t and t <= min(len(g), len(h))
    assert (l1, l2, n, b) == tuple(map(matching, (L1, L2, N, B)))
    path = flow(dict(r=len(r), w=len(w), u=len(z)),
                [('r', 'w', L1), ('w', 'u', L2)], 'r', 'u')[0]
    assert path == l <= matching(L)
    val = network(r, c, z, L, N, gamma, (L1, L2))[0]
    ordinary = network(r, c, z, L, N, gamma)[0]
    lift_audit(L, N, B, mm(F2, F1, mod), gamma, len(r), len(z), mod, rng, val-l-n)
    slack = len(z)+t-l-n
    epsilon = rank(L+B, mod)-rank(L+D, mod)
    bound = n+rank(L+B, mod)
    assert 0 <= epsilon and 0 <= slack and l+n <= val <= ordinary
    assert val <= bound <= len(z)+d+epsilon-slack <= len(z)+b-slack
    assert b <= len(h) and d <= len(g)
    # The same ordinary conflict graph, charged through the middle square.
    mid = binary(w, c, a, a, mod, rng)[0]
    assert mid[:2] == (len(z), len(g))
    # Repair a minimum middle cover to cover actual endpoints without blockers.
    gm = mat(c, w, lambda i, j: (j[0], i[0]) in a and (i[1], j[1]) in a)
    vm, cut = flow(dict(w=len(w), c=len(c), u=len(z), v=len(z)),
                   [('v', 'c', N), ('w', 'c', gm), ('w', 'u', L2)], 'wv', 'cu')
    assert vm == mid[5]
    Y = [row for i, row in enumerate(gamma) if i not in cut['c']]
    Y.extend(row for i, row in enumerate(L) if i not in cut['u'])
    fixed = vm-len(cut['w'])+matching(Y)
    assert ordinary <= fixed
    if (len(w), len(z), len(h), len(g), len(r), len(c)) == (1, 2, 6, 2, 3, 4):
        assert fixed == ordinary == 5
    return (len(w), len(z), len(h), len(g), l1, l2, n, l, t, d, epsilon,
            val, bound, ordinary, mid[5])


def gap_tests(n, a, rng, mod, scale):
    v = range(n)
    gaps = square(n)-diag(n)-a-tr(a)
    weights = [generic(rel, rng, mod, scale if rel != gaps else Q(1))
               for rel in (a, tr(a), gaps)]
    mats = [mat(v, v, lambda i, j: w.get((j, i), 0)) for w in weights]
    ranks = [rank(m, mod) for m in mats]
    assert ranks == list(map(matching, mats))
    t = rank(mm(mats[2], mm(mats[1], mats[0], mod), mod), mod)
    assert sum(ranks) <= 2*n+t
    y = generic(a, rng, mod, scale)
    # Projection of X B + B Y to the ordered gap coordinates.
    arc, gap = sorted(a), sorted(gaps)
    J = mat(gap, arc, lambda g, e:
            (weights[0].get((g[0], e[0]), 0) if g[1] == e[1] else 0)
            + (y.get((e[1], g[1]), 0) if e[0] == g[0] else 0))
    j = rank(J, mod)
    assert j <= matching(J) <= min(len(gap), len(arc))
    return (*ranks, t, j, matching(J))


def trial(name, n, a, scale, mod, seed):
    rng = Random(seed)
    u, delta = square(n), diag(n)
    two = mul(a, a)
    cube = mul(two, a)
    tf = not (cube & delta)
    assert not a & tr(a) and tf == (not (two & tr(a)))
    assert tf == (not (lf(a, delta | tr(a)) & rt(a, delta)))
    assert tf == (not (lf(two, delta) & rt(a, delta)))
    # Include a nonempty mixed path experiment even when the cubic masks collapse.
    r, c = u-cube, u-tr(cube)
    one = binary(r, c, two, a, mod, rng)
    chain = three(r, c, a, mod, rng, scale)
    assert chain[13] == one[0][5]
    arc_run = three(tr(a) | delta, a | delta, a, mod, rng, scale)
    empty = three(delta, delta, a, mod, rng, scale)
    assert (empty[8] == 0) == tf
    if tf:
        assert delta <= one[1] & one[2]
        old_u = u-lf(a, delta)-rt(two, delta)
        assert set(corners(r, c, two, a)[1]) <= old_u
        p, q = delta | tr(a), delta
        r0, c0 = u-rt(two, q), u-lf(two, p)
        br, rs, cs = binary(r0, c0, a, a, mod, rng)
        assert p <= rs and q <= cs
        assert all((i, s) not in lf(a, p) | rt(a, q)
                   for i, s in corners(r0, c0, a, a)[1])
    else:
        br = ()
    mix = gap_tests(n, a, rng, mod, scale)
    return one[0], chain, arc_run, empty[8], br, mix


def clone_prune(a, mod, rng):
    # Keep label 0 for the source s, labels 1,2 for an arc's second endpoint j.
    y = {(3*s, 3*j+k) for s, j in a for k in (1, 2)}
    r = {(p, 3*j+k) for j, p in a for k in (1, 2)}
    c = {(i, 3*s) for i, s in a}
    stats, r1, c1 = binary(r, c, a, y, mod, rng)
    x1, y1 = {(j//3, p) for p, j in r1}, {(i, s//3) for i, s in c1}
    # Check the projected conflict condition and recover the exact weighted
    # optimum by an ordinary all-twins cover (a full expansion of each vertex).
    assert not (lf(a, tr(x1)) & rt(a, y1))
    r0, c0 = sorted(tr(a)), sorted(a)
    z, _ = corners(r0, c0, a, a)
    rr = [e for e in r0 for _ in range(2)]
    zz = [e for e in z for _ in range(2)]
    L = xmap(zz, rr, {e: 1 for e in a})
    N = ymap(c0, zz, {e: 1 for e in a})
    gamma = mat(c0, rr, lambda i, j: (j[0], i[0]) in a and (i[1], j[1]) in a)
    value, sx, sy = network(rr, c0, zz, L, N, gamma)
    covered = (lf(a, sx) | rt(a, sy)) & set(z)
    assert 2*(len(r0)-len(sx))+len(c0)-len(sy)+2*len(covered) == value == stats[5]
    return stats


def arc_test(n, a, mod, rng):
    g = square(n)-diag(n)-a-tr(a)
    g2 = mul(a, a) - a
    assert g2 == g  # saturated fixtures
    info, xs, ys = binary(tr(a), a, a, a, mod, rng)
    z, h, l, nn, _, val, bound, _ = info
    assert z == h == len(g) and nn == l
    # Certify the ordinary arc budgets by independent support bounds on the stacks.
    tops, low = corners(tr(a), a, a, a)
    cols = sorted(tr(a))
    unit = {e: 1 for e in a}
    stack_term = matching(xmap(tops, cols, unit) + ymap(low, cols, unit))
    assert bound == l + stack_term
    ex, ey = mul(tr(xs), a) & g, mul(ys, a) & g
    assert not tr(ex) & ey
    assert len(xs)+len(ys)-len(ex)-len(ey) == 2*len(a)-val
    assert bound <= 2*len(g)
    weights = clone_prune(a, mod, rng)
    assert weights[:2] == (2*z, h) and weights[5] <= 3*h
    return info, weights[5:7]


def prime_graph(n, a):
    # Least module containing each pair by adjoining every outside distinguisher.
    for i, j in combinations(range(n), 2):
        s = {i, j}
        while len(s) < n:
            add = {k for k in range(n) if k not in s and
                   len({((k, t) in a, (t, k) in a) for t in s}) > 1}
            if not add:
                return False
            s |= add
    return True


def flat(n, a):
    d = diag(n)
    u = square(n)
    aa = mul(a, a)
    assert not (a & tr(a)) and aa == u-d-tr(a) and mul(aa, a) == u-d
    p = d | tr(a)
    assert u-rt(aa, d) == p and u-lf(aa, p) == d
    assert lf(a, p) | rt(a, d) == u-d and not (lf(a, p) & rt(a, d))
    # Singleton additions suffice to check uniqueness by downward closure.
    image = lf(a, p)
    assert not ((u-p) - aa)
    assert all((s, i) in aa or any((s, j) in a and (i, j) in image
                                  for j in range(n)) for i, s in u-d)


def recurrence():
    # A heterogeneous saturated quotient example with nonzero conflict ranks.
    sizes = (7, 10, 7, 7)
    n = sum(sizes)
    a = sub(cyc(4, [1]), [(h, cyc(h, range(1, (h-1)//3+1))) for h in sizes])
    d, u, aa = diag(n), square(n), mul(a, a)
    cube = mul(aa, a)
    succ = {}
    offset = 0
    for h in sizes:
        for i in range(h):
            succ[offset+i] = offset+(i+1) % h
        offset += h
    s = set(succ.items())
    assert aa == u-d-tr(a)-s and cube == u-d-s-mul(s, s)
    inv = {v: k for k, v in succ.items()}
    rng = Random(45)
    for mode in ('arc', 'power'):
        for i in range(16):
            p = d.copy()
            q = d | a if mode == 'arc' else d.copy()
            b = a if mode == 'arc' else aa
            opts = [(t, j, k) for t in (0, 1) for j in range(n)
                    for k in range(1, 2 if mode == 'arc' else 3)]
            rng.shuffle(opts)
            for side, j, k in opts:
                if i == 0 or not rng.randrange(3):
                    continue
                v = inv[j] if k == 1 else inv[inv[j]]
                if side == 0 and not (lf(a, {(v, j)}) & rt(b, q)):
                    p.add((v, j))
                if side == 1 and not (lf(a, p) & rt(b, {(j, v)})):
                    q.add((j, v))
            old = u-lf(a, p)-rt(b, q)
            relation = aa if mode == 'arc' else cube
            r, c = u-rt(relation, q), u-lf(relation, p)
            info, rs, cs = binary(r, c, b, a, PRIME, rng)
            new = u-lf(b, rs)-rt(a, cs)
            target = 3*n+len(a) if mode == 'arc' else 4*n
            assert len(r)+len(c) == target+len(old)
            assert len(rs)+len(cs)+len(new) == target
            assert info[1] == len(old) and info[5] == info[6] == info[0]+info[1]
            assert d <= rs & cs
            if mode == 'arc':
                assert a <= cs and len(p)+len(q)+len(old) == target
            else:
                holes = sum((inv[inv[j]], j) in p and (inv[j], j) not in p for j in range(n))
                holes += sum((j, inv[inv[j]]) in q and (j, inv[j]) not in q for j in range(n))
                assert len(p)+len(q)+len(old)+holes == target


def obstacles():
    # Three-family predecessor plane obstruction on C4.
    v = range(4)
    pts = list(product(v, repeat=3))
    planes = [[{x for x in pts if (2*x[i]-sum(x)-1) % 4 == c}
               for c in v] for i in range(3)]
    for i, j in combinations(range(3), 2):
        for a, b in product(v, repeat=2):
            assert bool(planes[i][a] & planes[j][b]) == ((a+b) % 2 == 0)
    assert all(any(planes[i][c[i]] & planes[j][c[j]] for i, j in combinations(range(3), 2))
               for c in pts)
    # Three pair conflicts with one common lower corner and six distinct endpoints.
    e = [tuple(int(i == j) for i in range(3)) for j in range(3)]
    colors = [set(e)-{x} for x in e]
    def shift(x, j):
        return tuple((t+(i == j)) % 4 for i, t in enumerate(x))
    images = [{shift(x, i) for x in row} for i, row in enumerate(colors)]
    for i, j in combinations(range(3), 2):
        assert images[i] & images[j] == {shift(e[j], i)} == {shift(e[i], j)}
    # Matching of isolated triple conflicts with compressed opposite faces.
    for k in (1, 2, 4, 7):
        steps = {3**i for i in range(k)}
        assert all(a == b == c for a, b, c in product(steps, repeat=3) if a+b == 2*c)
    # Counterexample to the uncorrected middle-corner budget.
    a = {(p, 3) for p in range(3)} | {(3, 4), (3, 5), (6, 8), (7, 8)}
    r = {(i, 8) for i in range(3)}
    c = set(product((4, 5), (6, 7)))
    for mod in (0, PRIME):
        result = three(r, c, a, mod, Random(51), Q(1))
        assert result == (1, 2, 6, 2, 1, 1, 2, 1, 1, 1, 2, 5, 5, 5, 3)
    print("BARRIER 9-vertex (W,Z,H0,H1,l1,l2,n,l,t,d,epsilon,flow,bound,ordinary,mid)", result)
    # A rectangular kernel despite a matching of all columns.
    for sizes in ((7, 10, 4, 6), (22, 31, 13, 19)):
        edge = [sizes[i]*sizes[(i+1) % 4] for i in range(4)]
        opp = [sizes[i]*sizes[(i+2) % 4] for i in range(4)]
        for mask in range(1, 16):
            idx = {i for i in range(4) if (mask >> i) & 1}
            assert sum(edge[i] for i in idx) <= sum(opp[i] for i in idx | {(j-1) % 4 for j in idx})
        assert sum(edge) == sum(opp)
        a0, b0, c0, d0 = sizes
        assert (b0-c0)*(d0-c0) == (12 if a0 == 7 else 108)
        print("BARRIER rectangular counts", sizes, edge, opp,
              "cokernel at least", (b0-c0)*(d0-c0),
              "kernel at least", (sizes[0]-sizes[3])*(sizes[1]-sizes[2]))
    a = sub(cyc(4, [1]), [(h, set()) for h in (7, 10, 4, 6)])
    for mod in (0, PRIME):
        assert gap_tests(27, a, Random(8), mod, Q(1))[-2:] == (164, 176)
    # Saturated and with a four-cycle through every arc, yet even Hall fails.
    a = sub(cyc(4, [1]), [(h, cyc(h, range(1, (h-1)//3+1))) for h in (10, 10, 4, 4)])
    assert square(28)-diag(28)-a-tr(a) <= mul(a, a)
    assert tr(a) <= mul(mul(a, a), a)
    assert 10*10 > 10*4+4*10
    # Interval expansion, tested independently on all subsets for k=1..4.
    for k in range(1, 5):
        m = 3*k+1
        for mask in range(1, 1 << m):
            t = 0
            for d in range(1, k+1):
                t |= ((mask << d) | (mask >> (m-d))) & ((1 << m)-1)
            assert t.bit_count() >= min(m, mask.bit_count()+k-1)
            assert 3*t.bit_count() >= m+2*mask.bit_count()-3
    flat(15, cyc(15, [1, 2, 4, 8]))
    flat(60, sub(cyc(4, [1]), [(15, cyc(15, [1, 2, 4, 8]))]*4))
    recurrence()


def main():
    assert __debug__, "Run without -O"
    assert all(PRIME % i for i in range(2, 31623))
    print("PROVED exact specializations Q and F_p", PRIME, "finite-field seeds", SEEDS)
    print("binary=(Z,H,l,n,t,nu,bound,slack), chain=(W,Z,H0,H1,l1,l2,n,l,t,d,eps,flow,bound,ordinary,mid)")
    print("gap=(rA,rAT,rG,rProduct,rJ,termJ). Arc weights give (weighted nu, bound).")
    saved = {}
    for name, n, a, scale in fixtures():
        if name == "prime12":
            assert len(a) == 43 and prime_graph(n, a)
        if name == "Sat14":
            assert len(a) == 44 and not prime_graph(n, a)
        tf = not mul(a, a) & tr(a)
        deg = scale*min(sum(i == x for x, y in a) for i in range(n))
        ans = []
        for mod, seed in ((0, 132), (PRIME, SEEDS[0]), (PRIME, SEEDS[1])):
            row = trial(name, n, a, scale, mod, seed)
            extra = arc_test(n, a, mod, Random(seed)) if tf else ()
            ans.append(row + (extra,))
        assert ans[0] == ans[1] == ans[2]
        saved[name] = ans[0]
        one, chain, arc_run, test, br, mix, extra = ans[0]
        print(name, "n,m,min,TF,diagRank", n, len(a), deg, tf, test,
              "\n mixed", one, "chain", chain, "\n arcMasks", arc_run,
              "\n seed", br, "gap", mix, "arcPrune", extra, flush=True)
    assert saved['4/3*C4'] == saved['C4'] and saved['T5'] == saved['5/6*T5']
    assert saved['disc6'][0] == (12, 12, 11, 11, 11, 22, 22, 1)
    obstacles()
    print("PROVED all exact checks passed")


if __name__ == '__main__':
    main()
