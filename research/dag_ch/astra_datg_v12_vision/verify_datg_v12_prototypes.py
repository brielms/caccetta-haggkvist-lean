"""Deterministic checks for report.md. Run with python3 -B -W error.
All arithmetic is integral or rational. No file I/O or third-party packages.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt


def table(n, m, entry):
    return [[entry(i, j) for j in range(m)] for i in range(n)]


def eye(n):
    return table(n, n, lambda i, j: int(i == j))


def tr(a):
    return list(zip(*a))


def mul(a, b):
    cols = tr(b)
    return [[sum(x*y for x, y in zip(row, col) if x and y)
             for col in cols] for row in a]


def add(a, b, scale=1):
    return [[x + scale*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def times(a, scale):
    return [[x*scale for x in r] for r in a]


def diag(v):
    return table(len(v), len(v), lambda i, j: v[i] if i == j else 0)


def reduce_rows(a, width):
    """Gauss-Jordan elimination with pivots restricted to the first width columns."""
    b = [list(map(F, row)) for row in a]
    rank = 0
    for j in range(width):
        k = next((i for i in range(rank, len(b)) if b[i][j]), None)
        if k is None:
            continue
        b[k], b[rank] = b[rank], b[k]
        d = b[rank][j]
        u = b[rank] = [v/d for v in b[rank]]
        for i, row in enumerate(b):
            if i != rank and row[j]:
                b[i] = [x - row[j]*y if y else x for x, y in zip(row, u)]
        rank += 1
    return rank, b


def rank(a):
    return reduce_rows(a, len(a[0]))[0] if a else 0


def inv(a):
    n = len(a)
    count, b = reduce_rows([list(r)+s for r, s in zip(a, eye(n))], n)
    assert count == n
    return [r[n:] for r in b]


def cycle(n):
    return {(i, (i+1) % n) for i in range(n)}


def distances(n, arcs, horizon):
    """Positive-length distances, including returns. Omit distances above horizon."""
    out = [set() for _ in range(n)]
    for i, j in arcs:
        out[i].add(j)
    dist = {}
    for i in range(n):
        front, seen = {i}, set()
        for k in range(1, horizon+1):
            front = {v for u in front for v in out[u]} - seen
            if not front:
                break
            dist.update({(i, j): k for j in front})
            seen.update(front)
    return dist


def bridge_checks():
    # Period three, nonnormal, with a square in the bipartite support.
    p = [[0, 0, F(1, 4), F(3, 4), 0], [0, 0, F(1, 2), F(1, 2), 0],
         [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [F(1, 3), F(2, 3), 0, 0, 0]]
    pi = [F(i, 36) for i in (4, 8, 5, 7, 12)]
    assert mul([pi], p) == [pi]
    n, ids = 5, range(5)
    unit, proj = eye(n), [pi]*n
    s = add(inv(add(add(unit, p, -1), proj)), proj, -1)

    def hs(a):
        return sum(pi[i]*a[i][j]**2/pi[j] for i in ids for j in ids)

    for drift, coeffs in [(F(3, 2), (1, 2)), (0, (1, -1))]:
        b = table(n, n, lambda i, j: 0)
        for i, c in enumerate(coeffs):
            b[i][2], b[i][3] = c/pi[i], -c/pi[i]
        v = sum(pi[i]*b[i][j]**2/p[i][j] for i in ids for j in ids if p[i][j])
        a = add(b, p, drift)
        a2 = table(n, n, lambda i, j: a[i][j]**2/p[i][j] if p[i][j] else 0)
        limit = drift**2*hs(s) + sum(x*x/y for x, y in zip(mul(mul([pi], b), s)[0], pi))
        if not drift:
            assert limit == 0
            limit = hs(mul(mul(s, b), s))
        assert limit > 0
        for eps in [F(2, 3), F(1, 19), F(1, 10**6)]:
            t = 1-eps
            r = inv(add(unit, p, -t))
            k = times(r, eps)
            # Differentiate the tilted Green function twice.
            first = times(mul(mul(k, a), r), t)
            second = add(times(mul(mul(k, a2), r), t), mul(mul(first, a), r), 2*t)
            cov = sum(pi[i]*(second[i][j]-first[i][j]**2/k[i][j])
                      for i in ids for j in ids)
            st = add(r, proj, -1/eps)
            u = add(times(mul(mul(proj, b), st), t), st, -drift*t)
            u = add(u, mul(mul(st, a), st), eps*t)
            assert u == add(first, k, -drift*t/eps)
            loss = sum(pi[i]*u[i][j]**2/k[i][j] for i in ids for j in ids)
            assert cov == drift**2*t/eps**2 + t*v/eps - loss > 0
            if eps == F(1, 10**6):
                observed = loss if drift else loss/eps**2
                assert abs(observed/limit-1) < F(1, 10000)

    edges = sorted((i, j) for i in ids for j in ids if p[i][j])
    zero = (0,)*len(edges)
    ref = {(i, i): zero for i in ids}
    walks = [(i, i, zero) for i in ids]
    differences, ranks = [], []
    for _ in ids:
        walks = [(i, k, tuple(x+y for x, y in zip(v, e)))
                 for i, j, v in walks for (u, k), e in zip(edges, eye(len(edges))) if u == j]
        for i, j, v in walks:
            w = ref.setdefault((i, j), v)
            differences.append([x-y for x, y in zip(v, w)])
        ranks.append(rank(differences))
    assert ranks == [0, 3, 4, 4, 4]
    # Independent spectral test. Newton identities give the sums of all
    # principal minors, so no floating-point eigensolver is needed.
    def spectral_sums(t):
        r = inv(add(unit, p, -t))
        k = times(r, 1-t)

        def quadratic(indicator):
            # The selected arc features are binary, hence f^2 = f.
            b = table(n, n, lambda i, j: p[i][j] if (i, j) in indicator else 0)
            d = times(mul(mul(k, b), r), t)
            dd = add(d, mul(mul(d, b), r), 2*t)
            return sum(pi[i]*(dd[i][j]-d[i][j]**2/k[i][j]) for i in ids for j in ids)

        gram = diag([quadratic({e}) for e in edges])
        for i, j in combinations(range(len(edges)), 2):
            cross = quadratic({edges[i], edges[j]})-gram[i][i]-gram[j][j]
            gram[i][j] = gram[j][i] = cross/2
        assert rank(gram) == ranks[-1]
        power, sums, traces = eye(len(edges)), [1], []
        for j in range(1, ranks[-1]+1):
            power = mul(power, gram)
            traces.append(sum(power[i][i] for i in range(len(edges))))
            sums.append(sum((-1)**i*sums[j-1-i]*v for i, v in enumerate(traces))/j)
        return sums[1:]

    t = F(1, 100000)
    for x, y, exponent in zip(spectral_sums(t), spectral_sums(t/2), [2, 4, 6, 9]):
        assert y > 0 and abs(x/y/2**exponent-1) < F(1, 1000)
    print("I   stopped bridges, two asymptotic scales and ranks", ranks)


def channel_checks():
    arcs = {(0, 2), (1, 2), (2, 3), (3, 4), (4, 0), (4, 1)}
    n = 5
    a = table(n, n, lambda i, j: int((i, j) in arcs))
    b = add(eye(n), a, 3)
    delta = F(-5, 166)
    rho = delta/(1+delta)
    joint = times(inv(add(b, [[1]*n]*n, -1)), delta)
    x, y = [list(map(sum, mat)) for mat in (joint, tr(joint))]
    assert sum(x) == 1 and min(map(min, joint)) == 0 and x != y
    p = times(mul(b, diag(x)), 1/(1+delta))
    q = mul(diag([1/v for v in x]), joint)

    def reset(z, r):
        return add(times(eye(n), r), [z]*n, 1-r)

    def adj(mat, u, v):
        return mul(mul(diag([1/w for w in u]), tr(mat)), diag(v))

    assert mul(p, q) == reset(y, rho) and mul(q, p) == reset(x, rho)
    pt, qt = adj(p, x, y), adj(q, y, x)
    c, d = mul(pt, p), mul(q, qt)
    assert mul(c, d) == mul(d, c) == reset(x, rho**2)

    # Complementary compression in the original weighted coordinates.
    size = 2*n*n
    cols = []
    for e in eye(size):
        h = table(n, n, lambda i, j: e[i*n+j])
        l = table(n, n, lambda i, j: e[n*n+i*n+j])
        v = add(mul(pt, h), mul(l, pt), -1)
        w = add(mul(h, p), mul(p, l))
        cols.append([aij for row in v+w for aij in row])
    transform = list(map(list, tr(cols)))
    back = inv(transform)
    mid, outer = [], []
    for k in range(size):
        i, j = divmod(k % (n*n), n)
        if i != j and not a[i][j] and not a[j][i]:
            mid.append(k)
        if (a[i][j] if k < n*n else a[j][i]):
            outer.append(k)
    left = len(mid)-rank([[transform[i][j] for j in mid] for i in outer])
    right = size-len(outer)-rank([[back[i][j] for j in range(size) if j not in outer]
                                  for i in range(size) if i not in mid])
    assert left == right == 4
    for q0 in range(2, 9):
        f = [0, q0*q0+q0, q0*q0-1] + [q0*q0]*(q0-1)
        assert sum(f)-max(u+q0*v for u, v in zip(f, f[1:]+f[:1])) == q0-1
    print("II  reciprocal channels, complementary nullities", left, right)


def matching_size(a):
    """Maximum matching in the nonzero pattern by augmenting paths."""
    owner = {}

    def visit(i, seen):
        for j, x in enumerate(a[i]):
            if x and j not in seen:
                seen.add(j)
                if j not in owner or visit(owner[j], seen):
                    owner[j] = i
                    return True
        return False

    return sum(visit(i, set()) for i in range(len(a)))


def sylvester(arcs, x, y):
    rows = sorted(set(arcs) | {(i, k) for i, j in arcs for u, k in arcs if u == j})
    m = len(arcs)
    a, b = (table(len(rows), 2*m, lambda i, j: 0) for _ in range(2))
    for c, (i, j) in enumerate(arcs):
        a[rows.index((i, j))][c] = a[rows.index((i, j))][m+c] = 1
        for k, (u, v) in enumerate(arcs):
            if u == j:
                b[rows.index((i, v))][c] = y[k]
            if v == i:
                a[rows.index((u, j))][m+c] = x[k]
    return a, b


def check_layer_scores(arcs, x, y, transfer):
    """Enumerate walks, including single moves, independently of matrix products."""
    m = len(arcs)
    fibers = {}
    for i, (u, v) in enumerate(arcs):
        fibers.setdefault((u, v), []).extend([(x[i], {i: F(1, x[i])}),
                                               (y[i], {m+i: F(1, y[i])})])
        for j, (a, b) in enumerate(arcs):
            if v == a:
                scores = {i: F(1, x[i]), m+j: F(1, y[j])}
                fibers.setdefault((u, b), []).append((x[i]*y[j], scores))
    gram = table(2*m, 2*m, lambda i, j: 0)
    cov = table(2*m, 2*m, lambda i, j: 0)
    for row, (_, paths) in zip(transfer, sorted(fibers.items()), strict=True):
        z = sum(mass for mass, _ in paths)
        moment = [sum(w*f.get(i, 0) for w, f in paths) for i in range(2*m)]
        assert moment == row
        for w, f in paths:
            for i, a in f.items():
                for j, b in f.items():
                    gram[i][j] += w*a*b
        # Pairwise differences compute the conditional covariance directly.
        for (w, f), (v, g) in combinations(paths, 2):
            diff = {i: f.get(i, 0)-g.get(i, 0) for i in f.keys() | g.keys()}
            for i, a in diff.items():
                for j, b in diff.items():
                    cov[i][j] += F(w*v, z)*a*b
    weights = [F(1, sum(w for w, _ in paths)) for _, paths in sorted(fibers.items())]
    observed = mul(mul(tr(transfer), diag(weights)), transfer)
    assert gram == add(observed, cov) and rank(gram) == 2*m
    assert rank(observed) == rank(transfer)


def jet_checks():
    arcs = [(1, 0), (0, 2), (3, 0), (0, 4), (3, 1), (2, 3), (4, 2), (4, 3)]
    x, y = [2, 3, 5, 7, 11, 13, 17, 19], [23, 29, 31, 37, 41, 43, 47, 53]
    a, b = sylvester(arcs, x, y)
    check_layer_scores(arcs, x, [2*v for v in y], add(a, b, 2))
    p = 2*len(arcs)
    pairs = []
    for h in range(1, 6):
        jet = table(h*len(a), h*p, lambda i, j:
                    (a if i//len(a) == j//p else b)[i % len(a)][j % p]
                    if i//len(a)-j//p in (0, 1) else 0)
        pairs.append((h*p-matching_size(jet), h*p-rank(jet)))
    assert pairs == [(3, 3), (4, 4), (4, 5), (4, 6), (4, 7)]
    assert matching_size(add(a, b)) == p and rank(add(a, b)) == p-1
    # At t=1 every shared cycle blowup has the centralizer of its monodromy.
    for r in (1, 2, 3):
        edges = sorted((i*r+u, j*r+v) for i, j in cycle(3)
                       for u in range(r) for v in range(r))
        # Use independent-looking integer entries, then certify ranks exactly.
        vals = [1 + (k**3+17*k+9) % 101 for k in range(len(edges))]
        a, b = sylvester(edges, vals, vals)
        assert 2*len(edges)-rank(add(a, b)) == r
        assert rank(add(a, b, 2)) == 2*len(edges)
    print("III structural and linear jet nullities", pairs)


def four_vertex_checks():
    ids = range(4)
    pairs = list(combinations(ids, 2))
    all_pairs = list(permutations(ids, 2))
    tournaments = [{edge if bit else edge[::-1] for edge, bit in zip(pairs, bits)}
                   for bits in product(range(2), repeat=len(pairs))]
    single, free = 0, 0
    for labels in product(range(3), repeat=len(pairs)):
        arcs = {e if c == 1 else e[::-1] for c, e in zip(labels, pairs) if c}
        gaps = set(all_pairs)-arcs-{e[::-1] for e in arcs}
        norm = 0
        for i, j in arcs:
            # d0 on one basis arc, followed by d1.
            z1 = {(r, j) for r in ids if (r, i) in arcs and (r, j) in gaps}
            z2 = {(i, s) for s in ids if (j, s) in arcs and (i, s) in gaps}
            for s, r in arcs:
                omega = sum(((r, k) in z1 and (k, s) in arcs)
                            - ((r, k) in arcs and (k, s) in z2) for k in ids)
                norm += omega**2
        squares = sum({(0, i), (i, j), (j, k), (k, 0)} <= arcs and len(arcs) == 5
                      for i, j, k in permutations((1, 2, 3)))
        assert norm == 4*squares
        single += squares
        d = distances(4, arcs, 4)
        h2 = {e for e, k in d.items() if k <= 2}
        good = all(i != j for i, j in d)
        completions = sum(h2 <= t for t in tournaments)
        assert good == (completions > 0)
        if good:
            free += 1
            assert completions == 2**(6-len(h2))
        for q in (3, 4, 5):
            count = 1
            for i, j in pairs:
                a = min(q, d.get((i, j), q))
                b = min(q, d.get((j, i), q))
                ways = sum(z <= a and q+1-z <= b for z in range(1, q+1))
                assert ways == max(0, a+b-q)
                count *= ways
            assert bool(count) == all(d.get((i, i), q+1) > q for i in ids)
    print("II/IV 729 oriented graphs,", single, "single-chord squares,", free, "QFree(4)")


def balance(n, arcs, q):
    """Attach long paths through q new layers, leaving old short distances intact."""
    diff = [0]*n
    for i, j in arcs:
        diff[i] += 1
        diff[j] -= 1
    total = sum(max(0, z) for z in diff)
    if not total:
        return n
    width = max(max(map(abs, diff)), isqrt(total-1)+1)
    full, rem = divmod(total, width)
    for sign in (-1, 1):
        k = 0
        for i, z in enumerate(diff):
            for _ in range(sign*z):
                j = n+k % width
                arcs.add((i, j) if sign < 0 else (j+(q-1)*width, i))
                k += 1
        assert k == total
    for layer in range(q-1):
        start = n+layer*width
        for i in range(width):
            for s in range(1, full+1):
                arcs.add((start+i, start+width+(i+s) % width))
            if i < rem:
                arcs.add((start+i, start+width+i))
    return n+q*width


def realise(m, d, k, q):
    blocks = [range(i*k, (i+1)*k) for i in range(m)]
    n, arcs = m*k, set()
    for (i, j), length in sorted(d.items()):
        if length == 1:
            arcs.update(product(blocks[i], blocks[j]))
        else:
            arcs.update((v, n) for v in blocks[i])
            for _ in range(length-2):
                arcs.add((n, n+1))
                n += 1
            arcs.update((n, v) for v in blocks[j])
            n += 1
    before = distances(n, arcs, q)
    size = balance(n, arcs, q)
    after = distances(size, arcs, q)
    assert all(i != j for i, j in after)
    assert {e: v for e, v in after.items() if max(e) < n} == before
    assert {e: v for e, v in after.items() if max(e) < m*k} == {
        (u, v): z for (i, j), z in d.items() for u in blocks[i] for v in blocks[j]}
    degrees = [0]*size
    for i, j in arcs:
        degrees[i] += 1
        degrees[j] -= 1
    assert not any(degrees)
    return size


def dense_checks():
    q = 6
    # Shortcuts 0 -> 2 and 1 -> 3 each have a hidden private witness.
    # Compute the truncated closure with repeated relaxation.
    d = {(0, 1): 1, (1, 2): 2, (2, 3): 1, (3, 0): 4, (0, 2): 2, (1, 3): 2}
    for k, i, j in product(range(4), repeat=3):
        length = d.get((i, k), 99)+d.get((k, j), 99)
        if length <= q and length < d.get((i, j), 99):
            d[i, j] = length
    sizes = [realise(4, d, k, q) for k in (1, 3, 7)]
    sizes.append(realise(5, {(i, j): 2 for i, j in combinations(range(5), 2)}, 4, q))
    print("IV  short-distance realizations after exact balancing, orders", sizes)


def transport_checks():
    arcs = {(i, (i+s) % 6) for i in range(6) for s in (1, 2)}
    arcs.update({(1, 4), (2, 5), (0, 6), (6, 3)})
    assert len(distances(7, arcs, 4)) == 49
    g = []
    for i in range(7):
        out = sum(u == i for u, v in arcs)
        inc = sum(v == i for u, v in arcs)
        g.append((out-inc, F(4*(out+inc)-14, 6)))
    assert g == [(1, 1)]*3 + [(-1, 1)]*3 + [(0, -1)]
    h = sum(b for a, b in g)
    knots = sorted({F(-2), F(2)} | {F(a, b) for a, b in g if b and abs(a) <= 2*abs(b)})
    mass = [(knots[min(i+1, len(knots)-1)]-knots[max(i-1, 0)])/8
            for i in range(len(knots))]
    assert sum(mass) == 1
    cols = []
    for z, prob in zip(knots, mass):
        assert sum(abs(a-z*b) for a, b in g) >= h*(1+z*z/4)
        assert sum(w*abs(y-z) for y, w in zip(knots, mass)) == 1+z*z/4
        u, v, w = {2: (F(15, 16), F(-5, 16), 0), 1: (F(5, 4), 0, 0),
                   0: (F(1, 8), F(1, 8), -1)}[abs(z)]
        if z < 0:
            u, v = v, u
        col = [F(u, 3)]*3 + [F(v, 3)]*3 + [w]
        assert mul([col], g) == [[h*prob*z, h*prob]]
        cols.append(col)
    assert max(sum(map(abs, row)) for row in tr(cols)) <= 1
    assert sum(max(abs(a), b) for a, b in g) < h*sum(
        p*max(abs(z), 1) for z, p in zip(knots, mass))
    # Consecutive comparisons give a maximum matching on each total order.
    for n in range(2, 42, 2):
        slack = sum(abs(n-1-2*i) for i in range(n))-F(n*(n-1), 2)
        assert slack == F(n, 2) > F(n-1, 2)
    print("V   signed transport, positive obstruction and chain slack")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    bridge_checks()
    channel_checks()
    jet_checks()
    four_vertex_checks()
    dense_checks()
    transport_checks()
    print("All checks passed.")

