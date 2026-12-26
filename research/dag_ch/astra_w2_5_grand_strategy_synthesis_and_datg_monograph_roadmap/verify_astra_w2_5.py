"""Deterministic finite audits for the accompanying mathematical report.

Run with /home/brielms/.venvs/dag_ch/bin/python -u -B -W error.
No data inputs, external programs, random numbers, numerical solvers or disk writes.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
if not sys.dont_write_bytecode:
    raise RuntimeError("Run with -B")


def graph(n, edges):
    a = [set() for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j and i not in a[j]
        a[i].add(j)
    return a


def edges(a):
    return ((i, j) for i, row in enumerate(a) for j in sorted(row))


def reverse(a):
    return graph(len(a), ((j, i) for i, j in edges(a)))


def circle(n, d=1):
    return graph(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))


def path(n):
    return graph(n, ((i, i+1) for i in range(n-1)))


def step(a, vertices):
    return set().union(*(a[i] for i in vertices))


def reach(a, k):
    # Positive lengths. Deliberately retain diagonal returns.
    b = [set() for _ in a]
    for _ in range(k):
        b = [a[i] | step(a, row) for i, row in enumerate(b)]
    return b


def free(a, q):
    return all(i not in row for i, row in enumerate(reach(a, q)))


def strong(a, deleted=()):
    left = set(range(len(a))) - set(deleted)
    for g in (a, reverse(a)):
        s = {min(left)}
        while True:
            t = s | (step(g, s) & left)
            if t == s:
                break
            s = t
        if s != left:
            return False
    return True


def raw_mask(a, p, twin=True):
    hi, lo, rev = reach(a, (p+1)//2), reach(a, p//2), reverse(a)
    raw = [[int(i == j or j in hi[i] or i in lo[j] or bool(u & v)
                or (twin and bool(rev[i] & rev[j])))
            for j, v in enumerate(a)] for i, u in enumerate(a)]
    return raw


def mask(a, p, twin=True):
    raw = raw_mask(a, p, twin)
    return [[raw[i][j]+raw[j][i] for j in range(len(a))] for i in range(len(a))]


def solve(rows, rhs):
    n = len(rhs)
    b = [list(map(F, row))+[F(r)] for row, r in zip(rows, rhs)]
    for j in range(n):
        k = next(i for i in range(j, n) if b[i][j])
        b[k], b[j] = b[j], b[k]
        b[j] = [v/b[j][j] for v in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                b[i] = [v-b[i][j]*w for v, w in zip(b[i], b[j])]
    return [row[-1] for row in b]


def sharp(a, q):
    n = len(a)
    assert {len(row) for row in a} == {(n-1)//q} and (n-1) % q == 0
    p = solve([[int(i == j)+q*int(i in a[j]) for j in range(n)]
               for i in range(n)], [1]*n)
    assert sum(p) == 1 and all(p)
    assert all(p[i]+q*sum(p[j] for j in row) == 1 for i, row in enumerate(reverse(a)))
    return p


def corridors(base, q, j, length, extra=None):
    """Theorem A. extra overrides the tight-order count in the girth control."""
    m, d = len(base), len(base[0])
    assert strong(base) and all(len(row) == d for row in base)
    t = q*j+1
    degree = t*d+j
    r = q*degree+1-m*t if extra is None else extra
    b = t//8
    small, rem = divmod(r-2*b, 2*(length-1))
    assert 1 <= small and small+int(rem > 0) <= t//4 and length >= q
    blocks = [set(range(i*t, (i+1)*t)) for i in range(m)]
    old = set(range(m*t))
    g = [set() for _ in range(m*t+r)]
    for i in sorted(old):
        g[i] = step(blocks, base[i//t]) | {i//t*t+(i+h) % t for h in range(1, j+1)}
    u, v = next(edges(base))
    lanes = []
    s = m*t
    for h in range(2):
        lane = []
        for l in range(length):
            size = b if l == length-1 else small+int(h*(length-1)+l < rem)
            lane.append(set(range(s, s+size)))
            s += size
        lanes.append(lane)
    assert s == len(g) and 2*degree <= m*t
    for h, lane in enumerate(lanes):
        parents = set(sorted(blocks[u])[h*(t//4):(h+1)*(t//4)])
        for x in parents:
            g[x] -= set(sorted(blocks[v])[:len(lane[0])])
            g[x] |= lane[0]
        pool = sorted(step(blocks, base[v]) | blocks[v])
        for z, nxt in zip(lane, lane[1:]):
            for x in z:
                g[x] = nxt | set(pool[:degree-len(nxt)])
        for x in lane[-1]:
            g[x] = set(range(h*degree, (h+1)*degree))
    assert {len(row) for row in g} == {degree}
    rev = reverse(g)
    assert all(i not in row and not row & rev[i] for i, row in enumerate(g))
    k = min(b, small)
    for lane in lanes:
        for z, nxt in zip(lane, lane[1:]):
            assert all(rev[x] == z for x in nxt)
            assert all(len(g[x] & old) >= k for x in z)
        assert all(len(rev[x]) == t//4 for x in lane[0])
    assert strong(g)
    for removed in (set(range(k-1)), set(sorted(lanes[0][0])[:k-1])):
        assert strong(g, removed)
    if k == 2 and len(g) < 100:
        assert all(strong(g, [i]) for i in range(len(g)))
    x, y = (lane[-1] for lane in lanes)
    if extra is not None and q in (3, 4):
        score_core_bound(g, q, x, y)
    assert not step(g, x) & step(g, y) and not step(rev, x) & step(rev, y)
    for z, other in ((x, y), (y, x)):
        s = z
        for _ in range(length):
            s = step(g, s)
            assert not s & other
    if len(g) <= 250:
        w2 = mask(g, 2*length)
        assert all(w2[i][l] == 0 for i in x for l in y)
        assert sum(map(sum, w2)) <= 2*len(g)**2-4*b*b
    if extra is None:
        assert len(g) == q*degree+1
        assert F(len(g)**2-2*b*b, len(g)**2) < 1
        if len(g) <= 100:
            assert min(sharp(g, q)) < 0
    else:
        assert len(g) > q*degree+1
    return g


def duplicate_lift(base, q, slack=False):
    """A-prime. On the girth control use one extra vertex above the old order."""
    m, d = len(base), len(base[0])
    assert strong(base) and all(len(row) == d for row in base)
    a = max(0, q*d-m)
    t, r = a+3, (a+3)*a+1
    assert 1 <= r <= (t-1)**2
    block = [set(range(i*t, (i+1)*t)) for i in range(m)]
    g = [step(block, base[i//t]) for i in range(m*t)]
    u, v = next(edges(base))
    for e in range(r):
        i, j = divmod(e, t-1)
        row = g[u*t+i+1]
        row.remove(v*t+j+1)
        row.add(len(g))
        g.append(step(block, base[v]))
    proj = [i//t for i in range(m*t)]+[v]*r
    assert all(proj[j] in base[proj[i]] for i, j in edges(g))
    assert strong(g) and all(len(row) == t*d for row in g)
    assert (len(g) > q*t*d+1) if slack else (len(g) == q*t*d+1)
    rev = reverse(g)
    for i in set(range(m))-{u, v}:
        assert all(g[x] == g[i*t] and rev[x] == rev[i*t] for x in block[i])
    assert free(base, q) == free(g, q)


def audit_support():
    # Proper support can leave strictly positive residual outside the support.
    # For one arc 0 -> 1, put w=(0,1) and let both Q rows select the sink.
    a = path(2)
    for q in (3, 4, 9):
        w = [0, 1]
        M = [[int(i == j)+q*int(j in a[i]) for j in range(2)] for i in range(2)]
        Q = [[0, 1], [0, 1]]
        hit = [[sum(Q[i][k]*M[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        cap = mask(a, q)
        rem = [[cap[i][j]-hit[i][j]-hit[j][i] for j in range(2)] for i in range(2)]
        assert min(map(min, rem)) >= 0
        assert [sum(u*v for u, v in zip(row, w)) for row in rem] == [1, 0]
        assert min(sum(u*v for u, v in zip(row, w)) for row in M) == 1
        # On an exact-order cycle the identical-row witness saturates all entries.
        a0 = circle(q+1)
        pi = sharp(a0, q)
        loads = [pi[j]+q*sum(pi[i] for i in row) for j, row in enumerate(reverse(a0))]
        assert all(x == 1 for x in loads)
        assert mask(a0, 2*q-3) == [[x+y for x in loads] for y in loads]
        # For an insufficient radius the same law does not fill missing pairs.
        assert min(map(min, mask(a0, 1))) == 0
    print("PASS  proper support residual, tight feasibility and visibility boundary")


def audit_corridors():
    for q in (3, 4, 5, 6, 7):
        for d in (1, 2, 3):
            n = q*d+1
            a = circle(n, d)
            assert free(a, q) and sharp(a, q) == [F(1, n)]*n
            assert len({frozenset(row) for row in reverse(a)}) == n
            duplicate_lift(a, q, slack=True)
            duplicate_lift(circle(q*d, d), q)
            if d > 1:
                duplicate_lift(circle(2*d+1, d), q)
            assert all(x == 2 for row in mask(a, 2*q-3) for x in row)
            assert all(x == 2 for row in mask(a, 2*q-3, False) for x in row)
        # Arithmetic and connectivity on exact-order inputs deliberately having a q-cycle.
        j = 6 if q == 3 else 5
        for length in (q, q+2):
            bad = corridors(circle(q), q, j, length)
            assert not free(bad, q) and free(bad, q-1)
            # Girth on a true q-free base with additional room, hence off the tight boundary.
            good = corridors(circle(q+1), q, j, length, q*j)
            assert free(good, q) and not free(good, q+1)
    # Positive excess qd-m, and the layer-size calculation in both growth regimes.
    assert not free(corridors(circle(5, 2), 3, 8, 6), 3)
    for q, m, d in ((3, 5, 2), (4, 8, 2), (10, 31, 5)):
        for j in (10000, 1000000):
            t = q*j+1
            n = q*(t*d+j)+1
            for length in (4*(q*d-m+1)+q, 1+isqrt(n)):
                b, rem = divmod(n-m*t-2*(t//8), 2*(length-1))
                assert 2 <= b <= b+int(rem > 0) <= t//4 and t//8 >= t//9
                assert 2*(t//8)**2 * (9*(q*d+1))**2 >= 2*n*n
    print("PASS  tight order, twin lift, two corridors, mask loss and girth controls")


def gain(x, s, z):
    y = max(-s*x, min(z, x))
    return z*y-F(y*y, 2)


def data(a, w, s, comp=False):
    # Ordinary F is division-free at s=1. Complementary mode uses the reach pencil.
    out = [sum(w[j] for j in row) for row in a]
    inc = [sum(w[j] for j in row) for row in reverse(a)]
    if comp:
        q = s+1
        assert isinstance(q, int) and q >= 3 and free(a, q)
        gaps = [[F(0) for _ in a] for _ in a]
        for h in (q//2, (q+1)//2):
            for i, row in enumerate(reach(a, h)):
                for j in row-a[i]:
                    gaps[i][j] += F(1, 2)
                    gaps[j][i] += F(1, 2)
        z = [sum(v*y for v, y in zip(row, w)) for row in gaps]
    else:
        second = [step(a, row)-row-{i} for i, row in enumerate(a)]
        z = [F(s-1, 2)*sum((int(j in row)+int(i in second[j]))*w[j]
                            for j in range(len(w))) for i, row in enumerate(second)]
    D = [s*x-y-t for x, y, t in zip(out, inc, z)]
    if comp:
        C = F(s, s-1)*sum(x*y for x, y in zip(w, D))
    else:
        C = s*sum(w[i]*(out[i]-sum(w[j] for j in second[i])) for i in range(len(w)))
    return (w, s, D, C)


def E(d, r):
    w, s, D, C = d
    return C+gain(sum(w), s, r)-sum(gain(x, s, r+v) for x, v in zip(w, D))


def knots(d):
    w, s, D, _ = d
    return {-s*sum(w), sum(w)} | {z-v for x, v in zip(w, D) for z in (-s*x, x)}


def sign_all(ds, expr, equal=False):
    """Exact piecewise quadratic, including both constant tails and all extrema."""
    z = sorted(set.union(*(knots(d) for d in ds)))
    vals = [expr(x) for x in z]
    assert expr(z[0]-1) == vals[0] and expr(z[-1]+1) == vals[-1]
    for a, b in zip(z, z[1:]):
        u, v, w = expr(a), expr(F(a+b, 2)), expr(b)
        A = 2*(u+w-2*v)
        B = w-u-A
        vals.append(v)
        if A and 0 < (t := F(-B, 2*A)) < 1:
            vals.append(u+t*(B+A*t))
    assert max(vals) <= 0
    if equal:
        assert min(vals) == 0


def prof(d):
    sign_all([d], lambda r: E(d, r))


def wedge(a, b, i=0, j=0):
    f = [i if h == j else len(a)+h-int(h > j) for h in range(len(b))]
    return graph(len(a)+len(b)-1, list(edges(a))+[(f[u], f[v]) for u, v in edges(b)])


def audit_gluing():
    pos = graph(5, [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (4, 2), (4, 3)])
    examples = [(path(5), pos, [4, 1, 13, 3, 2], [4, 7, 1, 3, 1]),
                (reverse(path(5)), reverse(path(4)), [3, 4, 7, 1, 5], [3, 1, 4, 2]),
                (path(3), path(4), [0, 1, 25], [0, 8, 2, 1])]
    drop = aligned = 0
    for a, b, x, y in examples:
        c = wedge(a, b)
        for s, comp in ([(s, False) for s in (1, F(3, 2), 2, 5, 17)]
                        + [(2, True)]):
            d1, d2, d = data(a, x, s, comp), data(b, y, s, comp), data(c, x+y[1:], s, comp)
            assert d[2][0] == d1[2][0]+d2[2][0] and d[3] == d1[3]+d2[3]
            for part in (d1, d2, d):
                prof(part)
            if d1[2][0]*d2[2][0] >= 0:
                aligned += 1
                sign_all([d1, d2, d], lambda r: E(d, r)-E(d1, r)-E(d2, r))
            else:
                drop += 1
                assert d1[2][0] < 0 and not reverse(a)[0]
                rest = graph(len(a)-1, ((i-1, j-1) for i, j in edges(a) if i*j))
                dr = data(rest, x[1:], s, comp)
                sign_all([d, dr, d2], lambda r: E(d, r)-E(dr, r)-E(d2, r))
    assert aligned and drop
    # Every orientation of the five-edge path, at nonuniform weights.
    for signs in product((0, 1), repeat=5):
        a = graph(6, ((i+z, i+1-z) for i, z in enumerate(signs)))
        for s in (1, 2, 7):
            prof(data(a, [2, 1, 6, 3, 7, 4], s))
    # Arbitrary-cutoff complementary stars glued along pure vertices.
    fork = graph(7, [(0, 1), (0, 2), (3, 2), (3, 4), (5, 4), (5, 6)])
    for q in range(3, 12):
        prof(data(fork, [1, 4, 2, 1, 3, 7, 5], q-1, True))
    # A mixed articulation with aligned incident scores, with new cross reach.
    a = graph(5, [(1, 0), (0, 2), (3, 0), (0, 4)])
    for s in (1, 2, 6):
        d = data(a, [3, 1, 2, 1, 2], s)
        p = data(path(3), [1, 3, 2], s)
        assert d[3] < 2*p[3]
        sign_all([d, p], lambda r: E(d, r)-2*E(p, r))
    # Opposing signs at a mixed cut. Single arcs give exact equality at s=1
    # in the cross allocation, and test both choices of lambda in (6).
    for s, comp in [(1, False), (F(3, 2), False), (3, False), (8, False),
                    (2, True), (3, True), (4, True), (6, True)]:
        for l, x, o in ((1, 7, 2), (4, 1, 5), (3, 0, 1)):
            first = data(path(2), [l, x], s, comp)
            second = data(path(2), [x, o], s, comp)
            union = data(path(3), [l, x, o], s, comp)
            d1, d2 = first[2][1], second[2][0]
            assert d1 == -l and d2 == s*o
            credit = F((1 if s == 2 else 2)*l*o, s-1) if comp else l*o
            def defect(r):
                slack = (gain(x+l, s, r)+gain(x+o, s, r)
                         -gain(x+l+o, s, r)-gain(x, s, r))
                assert slack >= 0
                return E(union, r)-E(first, r)-E(second, r)+slack+d1*d2+credit
            sign_all([first, second, union, ([x], s, [0], 0)], defect)
            if s == 1:
                prof(union)
    # A nontrivial mixed tree for which W2 #4 excludes the single direction LP.
    tree = graph(7, [(0, 1), (1, 2), (2, 3), (3, 4), (5, 3), (5, 6)])
    prof(data(tree, [3, 5, 8, 2, 1, 9, 4], 1))
    print("PASS  all-shift gluing, same-sign and source-deletion branches", aligned, drop)


def substitute(a, blocks, masses):
    pi = [(i, u) for i, b in enumerate(blocks) for u in range(len(b))]
    g = graph(len(pi), ((x, y) for x, (i, u) in enumerate(pi)
                        for y, (j, v) in enumerate(pi)
                        if (i == j and v in blocks[i][u]) or j in a[i]))
    return g, [masses[i][u] for i, u in pi]


def cap_check(a, w, q):
    d = data(a, w, q-1, True)
    W = sum(w)
    f = [set(range(len(a)))-{i}-row-inc for i, (row, inc) in enumerate(zip(a, reverse(a)))]
    z2 = [[2*int(i != j) for j in range(len(a))] for i in range(len(a))]
    for h in (q//2, (q+1)//2):
        for i, row in enumerate(reach(a, h)):
            for j in row:
                z2[i][j] -= 1
                z2[j][i] -= 1
    assert all(0 <= v <= 2*int(j in f[i]) for i, row in enumerate(z2) for j, v in enumerate(row))
    zw = [F(sum(v*y for v, y in zip(row, w)), 2) for row in z2]
    fw = [sum(w[j] for j in row) for row in f]
    aa = [sum(w[j] for j in row)+z/q for row, z in zip(a, zw)]
    assert d[2] == [q*x+y-W for x, y in zip(aa, w)]
    for b in (0, F(W, 3), F(W, q), W):
        rhs = sum(max(0, b-x)**2-max(0, b-x-y)**2 for x, y in zip(aa, w))-b*b
        rhs += sum(y*(u-2*z/q) for y, u, z in zip(w, fw, zw))/(q*(q-2))
        assert -2*E(d, W-q*b) == q*q*rhs


def audit_profiles():
    for comp, s in ((False, 1), (False, F(7, 3)), (True, 2), (True, 3), (True, 6)):
        a = circle(9)
        blocks = [path(3), circle(8), graph(2, [])]+[path(1)]*6
        weights = [[2, 1, 0], [1, 3, 1, 4, 2, 2, 3, 1], [2, 4]]+[[i] for i in range(6)]
        g, w = substitute(a, blocks, weights)
        outer = data(a, list(map(sum, weights)), s, comp)
        inner = [data(b, x, s, comp) for b, x in zip(blocks, weights)]
        d = data(g, w, s, comp)
        shifts = outer[2]
        translated = [(x, t, [v+h for v in D], C) for (x, t, D, C), h in zip(inner, shifts)]
        # Include all translated aggregate knots as well, even when they cancel.
        for (x, t, _, _), h in zip(inner, shifts):
            translated.append(([sum(x)], t, [h], 0))
        sign_all([outer, d]+translated,
                 lambda r: E(d, r)-E(outer, r)-sum(E(v, r+h) for v, h in zip(inner, shifts)),
                 True)
        if comp:
            cap_check(g, w, s+1)
        else:
            prof(d)
    ex = [79,100,60,69,81,87,86,87,90,93,94,94,95,96,96,96,95,
          94,93,92,90,88,86,83,79,75,71,66,60,53,46,38,30,13]
    a = path(len(ex))
    d = data(a, ex, 6, True)
    assert E(d, 0) == F(5759, 40) and min(d[2]) < 0 < max(d[2])
    cap_check(a, ex, 7)
    prof(data(a, ex, 6))
    # The universal clipping failure after chain refinement, checked by arithmetic progressions.
    pos = neg = 0
    for x, v in zip(ex, d[2]):
        n = 56*x
        high = 56*v+6*(n-1)
        assert high.denominator == 1
        count = max(0, min(n, (int(high)+6)//7))
        val = count*high-7*count*(count-1)//2
        pos += val
        neg += val-(n*high-7*n*(n-1)//2)
    assert pos > 36*neg > 0
    assert data(path(2), [1, 1], 1)[3] == 1
    print("PASS  translations and two-cap identity, W2 #4 mixed-score q=7", pos-36*neg)


def audit_d83():
    # U1 §2. Only root rows need positive floors. Still test all columns.
    g = 4
    R = 7*g+1
    c = lambda i, j: R+7*i+j % 7
    t = lambda i, j: 8*R+i*(R-1)+(j-i-1) % R
    e = lambda i: 8*R+R*(R-1)+i
    z = lambda i: e(i)+R
    u = [z(R)+l for l in range(4)]
    roots = set(range(R))
    a = [set() for _ in range(u[-1]+1)]
    for i in range(R):
        for j in roots-{i}:
            p = ((j-i-1) % R)//g
            a[i].add(t(i, j))
            a[t(i, j)] = {c(i, p)} | (roots-{i, j})
        for p in range(7):
            h = {(i+p*g+1+k) % R for k in range(g)}
            a[i].add(c(i, p))
            a[c(i, p)] = {c(i, p+1), c(i, p+2)} | (roots-h-{i}) | {e(l) for l in h}
        a[c(i, 0)].add(z(i))
        a[e(i)].add(u[0])
        a[z(i)] = (roots-{i}) | {c(i, 1), c(i, 2), c((i+1) % R, 0)}
    for i in range(4):
        a[u[i]].add(u[(i+1) % 4])
    a[u[2]].add(c(0, 0))
    assert len(a) == 1106 and strong(a) and free(a, 3) and not free(a, 4)
    fwd, incoming = reach(a, 2), reverse(a)
    total = 0
    for i in range(R):
        x = [19 if j < R else 0 for j in range(len(a))]
        x[i] = 153
        for p in range(7):
            x[c(i, p)] = 77
        for j in {e(i), u[0], u[1], u[3]} | {t(k, i) for k in roots-{i}}:
            x[j] = 1770
        assert min(x[j]+3*sum(x[k] for k in row) for j, row in enumerate(a)) == 1770
        vis = {j for j in range(len(a)) if i == j or j in fwd[i] or i in fwd[j]
               or a[i] & a[j] or incoming[i] & incoming[j]}
        assert all(j in vis and t(j, i) not in vis for j in roots-{i})
        assert {z(i)} | a[z(i)] <= vis
        total += sum(x[j]*(1 if j in roots else 2) for j in vis)
    assert (total, 1770*R) == (51127, 51330) and F(total, 1770*R) == F(1763, 1770)
    assert max(int(j in u)+3*sum(j in a[i] for i in u) for j in range(len(a))) == 4
    print("PASS  D83 twin mask and all 1106 columns, ratio 1763/1770")


def signed_cycle(a, q, omega):
    # U2 Theorem 1 for H_q. The Gram rows are repeated twice in the Lean convention.
    N, h = q+1, (q+1)//2
    tau = [0]+[2 if 2*j <= q else 1 for j in range(1, h+1)]
    w = [F(0)]*(h+1)
    for i in range(h, 1, -1):
        w[i-1] = (tau[i]-w[i])/q
    D, A = 1-F(2, q*q), 2+F(2, q*q)-w[1]
    core = [(q*D-A)/(q*q-1), (q*A-D)/(q*q-1)]+w[1:h]
    assert sum(core) == 1 and min(core) > 0
    targets = [2-F(2, q)]+tau[1:]
    u = [F(0)]*(h+2)
    for i in range(h, -1, -1):
        u[i] = (targets[i]-u[i+1])/q
    total = sum(u)
    assert total > 1 and min(u[:-1]) > 0
    rows = [{(i-1+j) % N: v for j, v in enumerate(core)} for i in range(N)]
    rows += [dict(enumerate(v/total for v in u[:-1])) for _ in range(2)]
    den = lcm(q*q, *(v.denominator for row in rows for v in row.values()))
    hit = [[0]*len(a) for _ in a]
    gram = [[0]*len(a) for _ in a]
    for i, row in enumerate(rows):
        assert sum(row.values()) == 1
        for j, v in row.items():
            c = (den//v.denominator)*v.numerator
            hit[i][j] += c
            for k in a[j]:
                hit[i][k] += q*c
    for j in range(N):
        f = {(j-1) % N: 1, (j-2) % N: -1}
        if j == 2:
            f.update({N: q, N+1: q})
        for i, x in f.items():
            for k, y in f.items():
                gram[i][k] += 2*(den//(q*q))*x*y
    # Lemma 1 with uniform w, using den-scaled hits and doubled P.
    n = len(a)
    low = min(1+q*len(row) for row in a)
    loss = den*sum(map(sum, omega))-2*den*n*low
    positive = sum(map(sum, gram))
    residual = den*sum(map(sum, omega))-2*sum(map(sum, hit))-positive
    excess = 2*sum(map(sum, hit))-2*den*n*low
    assert 0 <= min(positive, residual, excess) and loss == positive+residual+excess
    for i in range(n):
        assert sum(gram[i])**2 <= gram[i][i]*positive and gram[i][i] <= 2*den
        diff = sum(row[i] for row in hit)-den*sum(omega[i])+den*low
        assert diff <= 0 or diff**2 <= 2*den*loss
    assert all(hit[i][j]+hit[j][i]+gram[i][j] <= den*cap
               for i, row in enumerate(omega) for j, cap in enumerate(row))


def audit_d84():
    for q in (3, 4, 5, 6, 46, 47, 126, 127):
        N, r, h, odd = q+1, q//2, (q+1)//2, q % 2
        a = circle(N)+[{2, N+1}, {2, 3}]
        assert free(a, q) and not free(a, q+1)
        om = mask(a, q)
        assert om == mask(a, q, False)
        signed_cycle(a, q, om)
        if q < 46:
            continue
        L, z = [0]+list(range(h+3, q+1)), h+2
        m = len(L)
        assert m == r-1 and all(om[i] == om[0] for i in L)
        assert {j for j, x in enumerate(om[N]) if x == 0} == set(L+[z])
        assert {j for j, x in enumerate(om[N+1]) if x == 0} == set(L)
        assert all(x == 2 for row in om[:N] for x in row[:N])
        v = [F(1), F(0)]
        for _ in range(q-1):
            v.append((1-v[-1])/q)
        for cont in ([False, True] if q >= 126 else [False]):
            u = F(13, 2) if cont else F(10, 3)
            B = (1+u*(1+F(q-1, m)))/q
            b = F(1, q*q)
            aa = B*B-b if cont else 2*u*b
            x = [F(1, q)]+[(1-u*t)/q for t in v[1:]]
            sv = [u*t for t in v]
            X = [[F(1)]*N+[sv[i], x[i]] for i in range(N)]+[sv+[aa, 0], x+[0, b]]
            y = [N]*N+[u, (N-u)/q]
            den = lcm(*(t.denominator for row in X for t in row), *(t.denominator for t in y))
            cost2 = 0
            for i, row in enumerate(X):
                zrow = [t.numerator*(den//t.denominator) for t in row]
                assert min(zrow) >= 0
                assert min(zrow[j]+q*sum(zrow[k] for k in targets)
                           for j, targets in enumerate(a)) >= den*y[i]
                cost2 += sum(t*o for t, o in zip(zrow, om[i]))
            gap = sum(y)-F(cost2, 2*den)
            delta = 1-2*sum(v[2:r+2])-odd*v[r+2]
            assert delta == (q-1+(2-odd*(1+F(1, q)))*F(-1, q)**r)/(q+1)**2
            assert gap == u*(1-F(1, q))*delta+u*((2-odd)*v[r+2]+odd*v[r+3])/q-F(3, q)-aa-b
            assert gap > 0 and aa-2*u/q < 0
            rect = [([N], L), ([N+1], L), ([N, N+1], L), ([N], [z]), ([N], L+[z])]
            for U, V in rect:
                xx = sum(X[i][i] for i in U)
                xy = sum(X[i][j] for i in U for j in V)
                yy = len(V)**2
                if cont:
                    assert xy**2 <= xx*yy
                else:
                    assert all(2*xy <= rho*xx+yy/rho for rho in (F(q), F(1), F(1, q)))
    print("PASS  D84 both parities, three and continuous scales, signed Gram inequalities")


def audit_stationary():
    for a in (circle(5), circle(6), circle(10, 3), circle(11, 2)):
        if len(a) == 11:
            a[0].remove(2)
            a[0].add(3)
        n = len(a)
        d = len(a[0])
        rev = reverse(a)
        assert strong(a)
        rows = [[d*int(i == j)-int(j in rev[i]) for j in range(n)] for i in range(n-1)]
        mu = solve(rows+[[1]*n], [0]*(n-1)+[1])
        assert min(mu) > 0 and all(sum(mu[j] for j in row) == d*mu[i] for i, row in enumerate(rev))
        if n == 11:
            assert len(set(mu)) > 1
        kap = {}
        for z, y in edges(a):
            layer = {y}
            for j in range(1, n+1):
                layer = step(a, layer)
                if z in layer:
                    kap[z, y] = j
                    break
                layer = step(a, layer)
        assert len(kap) == n*d
        s, R = F(0), [set(row) for row in a]
        for h in range(1, n+2):
            term = sum(mu[z]*mu[y]*min(h, k) for (z, y), k in kap.items())
            fh = sum(mu[x]*mu[z] for x, row in enumerate(R) for z in row)
            assert term+s+1-fh == 1
            loads = [sum(max(0, h-k) for e, k in kap.items() if i in e) for i in range(n)]
            assert 2*n >= 2*h*d-max(loads)
            nr = [row | step(a, step(a, row)) for row in R]
            for z in range(n):
                U = {y for y in range(n) if z in R[y]}
                for x in range(n):
                    b = a[x] & U
                    slack = len(a[x]-(U | a[z])) if b else len((a[z] & nr[x])-a[x])
                    assert len(a[z] & nr[x]) == len(b)+len((a[x] & a[z])-U)+slack
                    s += mu[x]*mu[z]*slack/d
            R = nr
    print("PASS  U6 exact stationary identity and both incidence directions")


def score_core_bound(g, q, left=(), right=()):
    """Theorem C on q-free data, retaining the order slack on actual examples."""
    n, d = len(g), len(g[0])
    assert q in (3, 4) and free(g, q) and d and all(len(row) == d for row in g)
    rev, H = reverse(g), reach(g, 2)
    X, Y = set(left), set(right)
    b = len(X)+len(Y)
    assert X.isdisjoint(Y) and b < n
    if b:
        assert X and Y
        for Z in (X, Y):
            i = min(Z)
            assert all(rev[x] == rev[i] and g[x] == g[i] for x in Z)
            assert b+2*d+len(rev[i]) <= n
        assert not step(g, X) & step(g, Y) and not step(rev, X) & step(rev, Y)
        assert all(y not in H[x] and x not in H[y] for x in X for y in Y)
    V = sum((len(row)-d)**2 for row in rev)
    assert (n-b)*V >= b*n*max(0, 3*d+b-n)**2
    N = [row-g[x] for x, row in enumerate(H)]
    neg = pos = ell = score = holes = common = 0
    for x, row in enumerate(g):
        Q = {z for z in N[x] if x in N[z]}
        score += d*((q-2)*(len(N[x])-d)+(q == 3)*len(N[x]-Q))
        for z in range(n):
            if x != z and x not in H[z] and z not in H[x]:
                score += len(g[x] & g[z])
                holes += int(not g[x] & g[z] and not rev[x] & rev[z])
        twice_gaps = d*(d-1)-2*sum(len(row & g[w]) for w in row)
        assert twice_gaps % (q-2) == 0
        B = twice_gaps//(q-2)
        seconds = 0
        for w in row:
            C = row & g[w]
            a = len(C)-len(N[x]-{w}-g[w]-rev[w])
            inside = len((step(g, C) & row)-C-{w})
            degree = min((len(C & g[u]) for u in C), default=0)
            assert a-inside <= degree
            common += degree
            B -= a
            seconds += inside
            ell += (q == 3)*len(N[x]-Q-rev[w])
        assert (q-2)*seconds <= twice_gaps
        neg += max(0, -B)
        pos += max(0, B)
    assert holes >= 2*len(X)*len(Y)
    assert score == V+(q-2)*(pos-neg)+ell
    assert score <= d*(n*(n-q*d-1)-holes)
    assert neg <= common
    assert (q-2)*(neg-pos)+d*n*(n-q*d-1) >= V+ell+2*d*len(X)*len(Y)


def audit_packing():
    raw = raw_mask(circle(5), 3)
    assert (raw[0][2], raw[2][0]) == (1, 0)
    for q in (3, 4):
        for d in range(1, 6):
            # Sharp powers, a new unentered row, and nonuniform thinned cyclic joins.
            tight = circle(q*d+1, d)
            source = tight+[set(range(d))]
            size = d+1
            a = graph((q+1)*size, ((i, (i//size+1) % (q+1)*size+j)
                      for i in range((q+1)*size) for j in range(d)))
            for g in (tight, source, a):
                n = len(g)
                score_core_bound(g, q)
                assert free(g, q) and all(len(row) == d for row in g)
                rev, H = reverse(g), reach(g, 2)
                near = [row-g[i] for i, row in enumerate(H)]
                reciprocal = [{j for j in row if i in near[j]} for i, row in enumerate(near)]
                if q == 4:
                    assert not any(reciprocal)
                twins = [(i, j) for i in range(n) for j in range(n) if i != j
                         and j not in H[i] and i not in H[j] and (g[i] & g[j] or rev[i] & rev[j])]
                S = [(q-2)*(len(row)-d)+(q == 3)*len(row-reciprocal[i])
                     for i, row in enumerate(near)]
                score = d*sum(S)+sum(len(g[i] & g[j]) for i, j in twins)
                pair_count = sum(map(sum, raw_mask(g, 4)))
                assert pair_count == n*(q*d+1)+sum(S)+len(twins)
                assert score <= d*(pair_count-n*(q*d+1))
                # Independently sum the local decomposition of Wave 2 #4 (6).
                alloc = sum((len(row)-d)**2 for row in rev)
                for i, row in enumerate(g):
                    missing2 = d*(d-1)-2*sum(len(g[w] & row) for w in row)
                    alloc += missing2
                    for w in row:
                        alloc -= (q-2)*(len(g[w] & row)-len(near[i]-{w}-g[w]-rev[w]))
                        alloc += (q == 3)*len(near[i]-reciprocal[i]-rev[w])
                assert score == alloc and score >= 0
                if g is tight:
                    assert score == 0
                if g is a:
                    # Independent layers are expanding blocks with internal degree zero.
                    assert (q-1)*score >= (q-2)*d*d*sum(not row for row in rev)
        # A tight cyclic substitution has dense internal common-successor sets.
        # This prevents replacing Theorem C's negative scores by density alone.
        seed = circle(q+1)
        tower, _ = substitute(seed, [seed]*(q+1), [[1]*(q+1)]*(q+1))
        assert len(tower) == q*len(tower[0])+1 and free(tower, q)
        assert min(len(tower[x] & tower[0] & tower[1]) for x in tower[0] & tower[1]) == 1
        score_core_bound(tower, q)
        # Disjoint twin layers, zero rectangles, and positive order slack.
        g, _ = substitute(circle(6), [graph(4, [])]*6, [[1]*4]*6)
        score_core_bound(g, q, range(4), range(12, 16))
    print("PASS  raw odd mask, variance, core bound, dense tight controls and off-order pairs")


def audit_selected():
    # Two-copy time shift on a graph with cycles of lengths m and m+1.
    for q, period in ((2, 4), (5, 4), (9, 4), (12, 5)):
        m = (1+q//period)*period
        Q = m-1
        g = graph(3*m, ((3*i+j, 3*((i+1) % m)+k)
                  for i in range(m) for j in range(3) for k in range(3)))
        for i in range(m):
            for j in range(3):
                g[3*i+j].update(range(3*i, 3*i+j))
        layer = lambda x: x//3 % period
        assert Q >= q and free(g, Q) and not free(g, m)
        assert any(layer(x) == layer(y) for x, y in edges(g))
        w = [1+(i*5+1) % 7 for i in range(len(g))]
        bound = min(w[i]+Q*sum(w[j] for j in row) for i, row in enumerate(g))
        assert bound <= sum(w)
        mass = [c*x for x in w for c in (Q, 1)]
        for x, row in enumerate(g):
            assert any(y % 3 == 0 and (layer(y)-layer(x)) % period == 1 for y in row)
            if x % 3 == 0:
                assert all((layer(y)-layer(x)) % period == 1 for y in row)
            for i in (0, 1):
                lift = set()
                for j in (0, 1):
                    targets = {x}
                    for _ in range(1+i-j):
                        targets = step(g, targets)
                    lift.update(2*y+j for y in targets)
                if i == 0:
                    assert 2*x+1 in lift
                assert sum(mass[y] for y in lift) >= bound
    print("PASS  aperiodic selected successors, cutoff rounding and zero-step lift")


def audit_boundaries():
    # U1 two distinct terminal incidence estimates. The repeated radius counts twice.
    def incidence(q, rad, ratio, v, gap, first):
        rho = F(q-1, q)
        return sum(rho**(n-h)*ratio/q*sum(rho**(q-h-i)*min(v, (rho**(-i)-1)*gap)
                    for i in range(1, q+1-h)) for n in rad for h in range(first, n+1))
    assert incidence(5, (3, 3), F(5, 8), F(5, 32), F(7, 50), 1)-F(39, 500) == F(227331, 5000000)
    w, u = F(11, 36), F(441, 1000)
    b = F(1217, 1296)*(1-6*(u-w))+F(275, 216)*(u-w)/(6*w)-w
    assert b+incidence(6, (3, 4), F(843, 1375), F(1, 10), F(109, 1800), 2) == F(9774305413, 4811400000000)
    # U3 local parity and global finite threshold, and averaged versus pointwise.
    for a in range(3, 20):
        for h in range(9):
            t, r = a-3, h+2*a-1
            avg = F(a, a-1)*(F(a, 4)+F(a-3, 2)-F((a-3)**2, 4*(r-1)))
            assert (F(5*r+1, 16)-avg)*16*(a-1)*(r-1) == (
                (5*t+10)*h*h+(8*t*t+38*t+56)*h+24*t+64)
            if r % 16 == 0:
                assert 16*avg < 5*r
    assert F(5, 16)-F(1, 10**6) == F(312499, 10**6)
    assert 16*62500 == 10**6 and (76-3*3-3)**2 == 64*(3+1)**3
    T = circle(7, 3)
    marked = {(0, 2), (2, 4), (4, 0)}
    assert all(sum(i == x for i, _ in marked) == sum(j == x for _, j in marked) for x in range(7))
    assert all(j in T[i] for i, j in marked)
    for i, j in edges(T):
        ret = [k for k in T[j] if i in T[k]]
        assert sum(sum(e in marked for e in [(i, j), (j, k), (k, i)]) for k in ret) <= 2*len(ret)
    assert F(len(marked), 2) > 1
    # D85 both regimes, actual degree cap, and D86 at k=14.
    for t, extra, cap, excess in ((1, 0, 11, 5), (4, 12, 80, 7)):
        m = 4*t+2
        base = circle(4*t+1, t)+[set()]
        for row in base[:-1]:
            row.add(m-1)
        a, _ = substitute(circle(5), [base]*5, [[1]*m]*5)
        for i in range(cap if extra else 0):
            a[i].update(range(5*m, 5*m+extra))
        a.extend(set() for _ in range(extra))
        x, r = len(a), m+t
        assert free(a, 4) and min(map(len, reverse(a))) == r
        assert max(map(len, a+reverse(a))) == cap
        assert r*x-max(0, cap-3*r)*max(0, cap-3*r-1)//2-x*(x-1)//2+sum(map(len, a)) == excess
    k = 14
    a = graph(k+3, [(0, 1), (1, 2)]+[(2, i) for i in range(3, k+3)])
    x = [F(1), F(2, 5)]+[F(3, 5*k)]*(k+1)
    inc = reverse(a)
    mass = lambda row: sum(x[j] for j in row)
    ratio = [(mass(row)-mass(inc[i]))/max(x[i], mass(row)+mass(inc[i])) for i, row in enumerate(a)]
    B2 = sum(x[i]*x[j]*(1-ratio[i])*(1+ratio[j]) for i, j in edges(a))
    B2 -= sum(x[i]*x[j]*(1-ratio[i]*ratio[j]) for i, row in enumerate(a) for j in step(a, row)-row)
    assert B2 == F(3, 127750)
    print("PASS  U1 strict margins, U3 thresholds and LP domains, D85 and D86")


if __name__ == "__main__":
    audit_support()
    audit_corridors()
    audit_gluing()
    audit_profiles()
    audit_d83()
    audit_d84()
    audit_stationary()
    audit_packing()
    audit_selected()
    audit_boundaries()
    print("PASS  exact arithmetic only")
