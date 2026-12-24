#!/usr/bin/env python3
"""Exact replay for the CH(3)/CH(4) report. Standard library, no input files."""
from fractions import Fraction as Q
from math import factorial, gcd, lcm

N = 16
STEPS = ((2, 3, 4), (2, 3, 4)) + ((1, 2, 3, 4),) * 6 + (
    (1, 2, 3),) * 4 + ((1, 2), (1, 2), (1, 2, 3, 4), (1, 2, 3, 4))
LOW = "ppmmmppmmppmmppm"
HIGH = "mmpmmppmmmppmmmm"
X = (1686302, 33660, 1348208, 2242470, 2033266, 1011156, 843151, 1764754,
     546480, 1790453, 1348729, 1023970, 1083922, 3078174, 1442342, 3404194)
Y = (986729, 506807, 1395196, 2040166, 1041660, 1191705, 1475306, 1693363,
     578760, 1395196, 2094833, 1640103, 1086357, 2845102, 2208133, 2501815)
PB_DUAL = (13, 7, 16, 22, 10, 16, 18, 21, 2, 16, 27, 18, 9, 36, 25, 27)
D1 = (116, 137, 22, 74, 162, 224, 35, 0, 105, 262, 87, 28, 236, 181, 185, 145)
D2 = (34, 21, 1, 30, 50, 42, 3, 0, 44, 57, 26, 5, 56, 44, 43, 42)
W = (312, 138, 0, 436, 473, 318, 69, 5, 509, 462, 330, 74, 501, 465, 418, 489)
U0 = (1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1)


def mat(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def tr(a):
    return list(map(list, zip(*a)))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def mv(a, x):
    return [dot(row, x) for row in a]


def mm(a, b):
    return tr([mv(a, v) for v in tr(b)])


def delete(a, t):
    return [r[:t] + r[t + 1:] for i, r in enumerate(a) if i != t]


def graph(n, steps):
    return mat(n, lambda i, j: int((j - i) % n in steps(i)))


def reach(a, rounds):
    """Boolean powers. Reject any closed walk up to the specified length."""
    n = len(a)
    edges = [{j for j in range(n) if row[j]} for row in a]
    layer = edges
    for t in range(1, rounds + 1):
        if t > 1:
            layer = [set().union(*(edges[v] for v in r)) for r in layer]
        assert all(i not in r for i, r in enumerate(layer))
        if t == 2:
            h = mat(n, lambda i, j: int(j in edges[i] or j in layer[i]))
    return h


def games(a, q=2):
    n = len(a)
    h = reach(a, q)
    u = mat(n, lambda i, j: a[i][j] - a[j][i])
    p = mat(n, lambda i, j: 4 * a[i][j] - 2 * h[j][i])

    def m(t):  # 2 M(t/2)
        return mat(n, lambda i, j: 4 * a[i][j] + (t - 2) * u[i][j]
                   - h[i][j] - h[j][i])
    return h, u, p, m


def hybrid(p, m, mask):
    return mat(len(p), lambda i, j: (p if mask[j] == "p" else m)[i][j])


def det(a):
    """Bareiss elimination with row pivoting and exact division."""
    b = [row[:] for row in a]
    n, sign, prev = len(a), 1, 1
    for k in range(n - 1):
        if b[k][k] == 0:
            r = next((i for i in range(k + 1, n) if b[i][k]), None)
            if r is None:
                return 0
            b[r], b[k] = b[k], b[r]
            sign *= -1
        pivot = b[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                b[i][j], rem = divmod(pivot*b[i][j] - b[i][k]*b[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign * b[-1][-1]


def cramer(a, j, rhs):
    b = [row[:] for row in a]
    for i, value in enumerate(rhs):
        b[i][j] = value
    return det(b)


def monomials(values):
    """Convert f(0),...,f(d) to ordinary coefficients using falling factorials."""
    out, basis = [Q(0)] * len(values), [1]
    for k in range(len(values)):
        for i, t in enumerate(basis):
            out[i] += Q(t * values[0], factorial(k))
        values = [y - x for x, y in zip(values, values[1:])]
        basis = [x - k * y for x, y in zip([0] + basis, basis + [0])]
    assert all(c.denominator == 1 for c in out)
    return [int(c) for c in out]


def parametric(p, u, m, mask):
    # Multiply each m-column by 1+z on the first interval, including a
    # replaced one. The other columns have scale 1 throughout.
    low = mask == LOW
    d = mask.count("m")
    tables = []
    for z in range(d + 1):
        scale, skew = (1 + z, 2*z - 1) if low else (1, 2 + 2*z)
        base = m(2)
        b = mat(N, lambda i, j: scale * base[i][j] + skew * u[i][j])
        k = hybrid(p, b, mask)
        vals = [det(k)]
        for j, choice in enumerate(mask):
            rhs = [scale if choice == "m" else 1] * N
            vals.append(cramer(k, j, rhs))
        tables.append(vals)
    polynomials = [monomials(col) for col in tr(tables)]
    assert all(v[0] < 0 and max(v) <= 0 for v in polynomials)
    coeffs = sum(polynomials, [])
    counts = (sum(x < 0 for x in coeffs), coeffs.count(0))
    assert counts == ((153, 0) if low else (193, 11))
    print("  mask", mask, "negative/zero coefficients", counts,
          "det constant", polynomials[0][0])


def separate_games(u, p, m):
    assert all(min(v) >= 0 and sum(v) > 0 for v in (PB_DUAL, D1, D2, W, U0))
    assert max(mv(tr(p), PB_DUAL)) == -2
    assert [max(mv(tr(m(t)), y)) for y, t in
            ((D1, 1), (D1, 3), (D2, 3), (D2, 6), (W, 6))] == [-7, -5, -1, -1, -10]
    assert sum(W) == 4999 and sum(U0) == 11
    assert max(mv(tr(u), U0)) == 0
    tail = [sum(W)*x + 6*sum(U0)*y
            for x, y in zip(mv(tr(m(0)), U0), mv(tr(u), W))]
    assert max(tail) == -83
    print("  individual strict duals verified on the entire parameter range")


def deletion_dual(a):
    """Find a common dual exactly, then verify it independently.

    Maximize sum y under (6J+[2P,2M(1)])^T y <= 1, y>=0.
    Start with slack basis. Bland's rule fixes all ties.
    """
    _, _, p, m = games(a)
    rows = [x + y for x, y in zip(p, m(2))]
    k, n = len(a), 2*len(a)
    b = [[Q(t + 6) for t in r] + [Q(1)] for r in tr(rows)]
    b.append([Q(-1)]*k + [Q(0)])
    basic, free = list(range(k, k + n)), list(range(k))
    while True:
        j = min((s for s in range(k) if b[n][s] < 0),
                key=lambda s: free[s], default=None)
        if j is None:
            break
        r = min((i for i in range(n) if b[i][j] > 0),
                key=lambda i: (b[i][-1] / b[i][j], basic[i]))
        v, b[r][j] = b[r][j], Q(1)
        b[r] = [x / v for x in b[r]]
        for i in range(n + 1):
            if i != r:
                t, b[i][j] = b[i][j], Q(0)
                b[i] = [x - t*y for x, y in zip(b[i], b[r])]
        basic[r], free[j] = free[j], basic[r]
    y = [Q(0)] * k
    for i, j in enumerate(basic):
        if j < k:
            y[j] = b[i][-1]
    scale = lcm(*(t.denominator for t in y))
    w = [int(t * scale) for t in y]
    assert min(w) >= 0 and sum(w) > 0 and max(mv(tr(rows), w)) <= 0
    g = gcd(*w)
    return [t // g for t in w]


def obstruction():
    assert len(STEPS) == len(LOW) == len(HIGH) == N
    a = graph(N, STEPS.__getitem__)
    h, u, p, m = games(a, 4)
    assert (sum(map(sum, a)), sum(map(sum, h))) == (54, 109)
    a2 = mm(a, a)
    a5 = mm(mm(a2, a2), a)
    assert any(a5[i][i] for i in range(N))
    k = hybrid(p, m(2), LOW)
    assert sum(X) == sum(Y) == 24681231 and min(X + Y) > 0
    assert mv(k, X) == mv(tr(k), Y) == [7480] * N
    assert max(mv(tr(p), Y) + mv(tr(m(2)), Y)) == 7480
    small = [352, 7, 281, 468, 424, 211, 176, 368, 114, 374, 281, 214, 226, 642, 301, 710]
    assert mv(k, small) == [1, 2, 2, 1, 1, 3, 1, 3, 3, 1, 1, 1, 1, 1, 1, 3]
    print("16 vertices, 54 arcs, 109 ball pairs, girth 5. Joint midpoint value",
          Q(7480, 2*sum(X)))
    for mask in (LOW, HIGH):
        parametric(p, u, m, mask)
    separate_games(u, p, m)
    # Also check the 27-vertex parent in the discovery construction.
    parent = graph(27, lambda i: range(2 if i < 3 else 1, 7))
    idx = (0, 1, 2, 5, 6, 7, 8, 11, 12, 13, 14, 17, 19, 20, 23, 26)
    assert a == [[parent[i][j] for j in idx] for i in idx]
    _, _, pp, mp = games(parent, 4)
    pa = [745, 37, 354, 0, 0, 0, 0, 332, 279, 0, 0, 0, 0, 615, 509, 0,
          0, 0, 75, 0, 1105, 0, 0, 0, 0, 0, 0]
    ma = [0, 0, 0, 0, 0, 801, 924, 0, 93, 0, 17, 658, 358, 0, 0, 89, 0, 585,
          70, 354, 0, 145, 22, 439, 73, 89, 1228]
    assert min(x + y for x, y in zip(mv(pp, pa), mv(mp(2), ma))) == 5
    for repeats in (2, 3, 5):
        g = graph(N * repeats, lambda i: STEPS[i % N])
        big = reach(g, 4 * repeats - 1)
        for matrix, base in ((g, a), (big, h), (tr(big), tr(h)), (tr(g), tr(a))):
            for i, r in enumerate(matrix):
                assert [sum(r[j::N]) for j in range(N)] == base[i % N]
    print("  27-vertex parent and periodic projections verified")

    # Exact inverse check and simultaneous deletion rows.
    denom = det(k)
    assert denom != 0 and all(det(b) for b in (p, m(2), m(3)))
    entries = [Q(cramer(k, j, [int(i == t) for i in range(N)]), denom)
               for t in range(N) for j in range(N)]
    assert min(entries) == 0 and entries.count(0) == 7
    restored = []
    for i in range(N):
        v = deletion_dual(delete(a, i))
        v.insert(i, 0)
        restored.append(v)
    for b in (p, m(2), k):
        product = mm(restored, b)
        assert all(r[i] > 0 and max(r[:i] + r[i+1:]) <= 0
                   for i, r in enumerate(product))
        if b == k:
            assert min(mv(product, X)) > 0
    print("  16 common deletion duals. Hybrid inverse nonnegative with 7 zeros")


def target(a, q):
    # K_3 = M(3/2), K_4 = 2M(1).
    _, _, _, m = games(a, q)
    k = m(2) if q == 4 else [[Q(x, 2) for x in r] for r in m(3)]
    assert all(k[i][j] >= int(i == j) + q*x - 1
               for i, r in enumerate(a) for j, x in enumerate(r))
    return k


def rays(b):
    """Extreme rays of y>=0, y^T b<=0 for the two tiny path controls."""
    from itertools import combinations
    n = len(b)
    rows = tr(b) + mat(n, lambda i, j: -int(i == j))
    found = set()
    for part in combinations(rows, n - 1):
        v = [(-1)**j * det([r[:j] + r[j+1:] for r in part]) for j in range(n)]
        g = gcd(*v)
        if g:
            for sign in (1, -1):
                x = tuple(sign*t//g for t in v)
                if max(mv(rows, x)) <= 0:
                    found.add(x)
    assert found
    return sorted(found)


def spectral(q):
    n = 2*q + 1
    a = graph(n, lambda i: (1, 2) if i else (2,))
    k = target(a, q)
    assert k == mat(n, lambda i, j: int(i == j) + q*a[i][j] - 1
                    + int({i, j} == {0, 1}))
    s = mv(k, [1]*n)
    u = [0, q - 1] + [q*int(i >= 4 and i % 2 == 0) for i in range(2, n)]
    assert s == [1-q, 1] + [0]*(n-2) and sum(u) == q*q-1
    assert min(x + (q*q-q+1)*y for x, y in zip(mv(k, u)[1:], s[1:])) == 1
    assert max(mv(tr(k), [1-i % 2 for i in range(n)])) == 0

    n = q + 1
    cycle = graph(n, lambda _: (1,))
    k = target(cycle, q)
    assert k == mat(n, lambda i, j: int(i == j) + q*cycle[i][j] - 1)
    assert mv(k, [1]*n) == mv(tr(k), [1]*n) == [0]*n
    path = delete(cycle, 0)
    b = target(path, q)
    # Clear a possible half entry before taking determinants.
    left = [[0] + list(v) for v in rays([[int(2*x) for x in r] for r in b])]
    right = [v[:0:-1] + [0] for v in left]
    assert all(max(mv(target(delete(cycle, n-1), q), x[:-1])) <= 0 for x in right)
    assert min(Q(y[-1], sum(y)) for y in left) == (Q(8, 13) if q == 3 else Q(1, 2))
    for y in left:
        scores = mv(tr(k), y)
        assert scores[0] > 0 > scores[1] and max(scores[1:]) <= 0
    bound = min(Q(dot(y, mv(k, x)), sum(y)*sum(x)) for y in left for x in right)
    assert bound > 0
    print("  q =", q, "deleted path rays", len(left), "minimum bilateral score", bound)

    # Dual of a further edge deletion need not be valid upon restoration.
    if q == 4:
        smaller = [r[:] for r in path]
        smaller[1][2] = 0
        assert max(target(smaller, q)[1]) <= 0 < b[1][2]

    # Greedy TT-free reduction. Recompute all ball losses, including those
    # caused by multiple missing shortcuts, before testing the identity.
    a = graph(3*q + 1, lambda _: (1, 2, 3))
    core = [r[:] for r in a]
    while True:
        f = next(((i, j) for i, r in enumerate(core) for j, v in enumerate(r)
                  if v and any(core[i][t] and core[t][j] for t in range(len(a)))), None)
        if f is None:
            break
        core[f[0]][f[1]] = 0
    size = 3*q + 1
    assert core == graph(size, lambda i: (1, 3) if i == size-1 else (1,))
    assert target(a, q) == mat(size, lambda i, j: int(i == j) + q*a[i][j]-1)
    assert det(mat(size, lambda i, j: int(i == j) + q*a[i][j])) % q == 1
    y = ([2, 1, 3, 3, 3, 3, 3, 3, 4, 2] if q == 3
         else [2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2])
    kc = target(core, q)
    assert max(mv(tr(kc), y)) <= 0 and max(mv(tr(target(a, q)), y)) > 0
    assert sum(tr(kc)[2]) == (Q(3, 2) if q == 3 else 2)
    print("  greedy TT-free core separates at order", size)
    h, _, _, m = games(a, q)
    h0, _, _, m0 = games(core, q)
    missing = mat(len(a), lambda i, j: a[i][j]-core[i][j])
    diff = mat(len(a), lambda i, j: h[i][j]-h0[i][j])
    assert min(map(min, diff)) >= 0 and max(map(max, diff)) > 0
    for t in (2, 3):
        loss = mat(len(a), lambda i, j: (t+2)*missing[i][j] - (t-2)*missing[j][i]
                   - diff[i][j] - diff[j][i])
        assert m(t) == [[x+y for x, y in zip(r, s)] for r, s in zip(m0(t), loss)]


def rank_control():
    w = (3, 1, 7, 1, 6, 6, 3)
    adj = ("136", "236", "36", "4", "5", "6", "")
    a = mat(7, lambda i, j: int(str(j) in adj[i]))
    h, _, _, m = games(a, 3)
    d, l = mv(a, w), mv(tr(a), w)
    cut_control(a, w)
    energy = dot(w, mv(m(0), w)) // 2
    arcs = dot(w, d)
    bill = dot(w, list(map(abs, mv(m(3), w))))
    assert (arcs, dot(w, mv(h, w)), energy, bill) == (114, 225, 3, 266)
    assert mv(m(3), w) == [7, 32, 5, -4, 8, -1, -40]
    best = {(0, 0): 0}
    for i in range(max(d)+1):
        for j in range(max(l)+1):
            if i or j:
                gain = sum(x for x, a1, a2 in zip(w, d, l) if a1 >= i and a2 >= j)
                best[i, j] = gain + max(best.get((i-1, j), -1), best.get((i, j-1), -1))
    bound = best[max(d), max(l)]
    assert bound == 138 and 3*energy < bill < 3*(2*arcs-bound)
    print("  rank path maximum", bound, "actual ball count", 2*arcs-energy)


def root_control(q):
    # The identities for a small substitution hold without a counterexample.
    n, s = q + 1, 3*q + 1
    s += 1 - s % 2
    outer = graph(n, lambda _: (1,))
    block = graph(s, lambda _: (1, 3))
    labels = [(i, j) for i in range(n) for j in range(1 if i == 0 else s)]
    def arc(i, j):
        x, a = labels[i]
        y, b = labels[j]
        return outer[x][y] if x != y else int(x != 0 and block[a][b])
    big = mat(len(labels), arc)
    for t in (2, 3):
        small = games(outer, q)[3](t)
        inner = games(block, q)[3](t)
        full = games(big, q)[3](t)
        assert det(inner) and set(map(sum, inner)) == set(map(sum, tr(inner))) == {-2}
        for i, (a, _) in enumerate(labels):
            for b in range(n):
                subtotal = sum(x for x, (c, _) in zip(full[i], labels) if c == b)
                assert subtotal == (1 if b == 0 else s)*small[a][b] - 2*int(a == b != 0)
        assert det(full) and det(delete(full, 0))
    print("  q =", q, "root substitution with block size", s, "verified")


def transfer_control():
    # No game counterexample is assumed. The row changes and ball preservation
    # hold also when the internal graph has score zero rather than 2k.
    k, h, b = 2, 19, 5
    n = h * b
    assert h > 4*k and h-1 > (b+3)*k

    def edge(i, j):
        a, x = divmod(i, b)
        d, y = divmod(j, b)
        if a == d:
            return int((y - x) % b == 1)
        return int(1 <= (d-a) % h <= k and x != y)

    a = mat(n, edge)
    u, r, t = 0, b, 2*b
    changed = [row[:] for row in a]
    for i in (0, 1):
        for j in (t, t+1):
            changed[i][j] ^= 1
    assert changed[u][t] and not changed[u][r] and not changed[r][t]
    switched = [row[:] for row in changed]
    switched[u][t], switched[u][r], switched[r][t] = 0, 1, 1
    added = [row[:] for row in a]
    added[r][t] = 1
    restored = [row[:] for row in a]
    for i in range(n):
        restored[i][(i+b) % n] = 1
    ball, _, _, m = games(a, 4)
    for graph0, change in ((a, [0]*n), (changed, [0]*n),
                           (switched, [4*int(i == r) for i in range(n)]),
                           (restored, [4]*n), (added, [4*int(i == r) for i in range(n)])):
        ball0, _, _, game = games(graph0, 4)
        assert ball0 == ball
        for param in ((2,) if graph0 is added else (2, 3)):
            assert list(map(sum, game(param))) == [v-4*k for v in change]

    # A separate algebraic control for the rank argument: substitute the
    # formal internal matrix C=2k times a cyclic permutation for M_B.
    # Its inverse is nonnegative irreducible, but it is not a digraph game.
    block = m(2)
    for i in range(n):
        for j in range(n):
            if i//b == j//b:
                block[i][j] = 4*k*int((j-i) % b == 1)
    assert set(map(sum, block)) == set(map(sum, tr(block))) == {0}
    cofactor = det(delete(block, r))
    assert cofactor != 0 and det(block) == 0
    block[r][t] += 4
    assert det(block) == 4*cofactor
    print("  switching and insertion preserve balls. Formal cofactor check passed")


def cut_control(a, w):
    # Independent checks of the two one-dimensional optimizations in (2).
    _, u, _, m = games(a)
    aa = [2*x*y for x, y in zip(w, mv(u, w))]
    bb = [x*y for x, y in zip(w, mv(m(0), w))]
    assert sum(aa) == 0 and sum(bb) > 0
    roots = [Q(-x, y) for x, y in zip(aa, bb) if y]
    left = min(sum(abs(x + t*y) for x, y in zip(aa, bb)) for t in roots)
    # On b.z=0, all but at most one box coordinate can be taken at a bound.
    best = 0
    for i, y in enumerate(bb):
        if not y:
            continue
        for mask in range(1 << (len(w)-1)):
            z = [1 if (mask >> j) & 1 else -1 for j in range(len(w)-1)]
            z.insert(i, 0)
            z[i] = Q(-dot(bb, z), y)
            if abs(z[i]) <= 1:
                best = max(best, dot(aa, z))
    assert best == left and best >= sum(bb)
    print("  signed cut and parameter minima agree at", best / 2)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active")
    obstruction()
    for q in (3, 4):
        spectral(q)
        root_control(q)
    transfer_control()
    rank_control()
    print("PASS. Exact certificates and finite controls only. No unrestricted CH claim.")


if __name__ == "__main__":
    main()
