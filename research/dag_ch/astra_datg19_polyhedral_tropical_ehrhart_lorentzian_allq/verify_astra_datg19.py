#!/usr/bin/env python3
"""Pillar 19. Finite exact checks of the formulas in report.md.

Run under Python 3.10+ with assertions enabled. All geometric and combinatorial
comparisons use integers or fractions. No external data or packages required.
"""
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Score polytopes. Integer augmented rows throughout, with the degree last.
from fractions import Fraction as po_F
from itertools import product as po_prod, combinations as po_combs, permutations as po_perms
from math import comb as po_choose, gcd as po_gcd, lcm as po_lcm, prod as po_mul
from functools import lru_cache as po_memo


def po_interval(n, d):
    return [set((i + j) % n for j in range(1, d + 1)) for i in range(n)]


def po_matrix(D, q):
    return [tuple(1 if i == j else q if j in row else 0 for j in range(len(D)))
            for i, row in enumerate(D)]


def po_det(A):
    a = [list(row) for row in A]
    n = len(a)
    sign = old = 1
    for i in range(n - 1):
        if not a[i][i]:
            j = next((j for j in range(i + 1, n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        p = a[i][i]
        for j in range(i + 1, n):
            u = a[j][i]
            for k in range(i + 1, n):
                a[j][k] = (p * a[j][k] - u * a[i][k]) // old
        old = p
    return sign * a[-1][-1] if n else 1


def po_solve(A):
    # Every selected non-bound row has RHS 1, including a simplex equation.
    a = [list(row) + [1] for row in A]
    n = len(a)
    old = 1
    for i in range(n):
        if not a[i][i]:
            j = next((j for j in range(i + 1, n) if a[j][i]), None)
            if j is None:
                return None
            a[i], a[j] = a[j], a[i]
        p = a[i][i]
        for j, b in enumerate(a):
            if j != i:
                u = b[i]
                for k in range(i + 1, n + 1):
                    b[k] = (b[k] * p - u * a[i][k]) // old
        old = p
    den = abs(old)
    return [b[-1] if old > 0 else -b[-1] for b in a], den


def po_dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def po_vertices(M, kind):
    n = len(M)
    A = list(zip(*M)) if kind == 'Q' else M
    box = kind == 'R'
    ans = set()
    for status in po_prod((-1, 0, 1) if box else (-1, 0), repeat=n):
        F = [j for j, u in enumerate(status) if u < 0]
        U = [j for j, u in enumerate(status) if u > 0]
        if not F and not box:
            continue
        rows = [tuple(row[j] for j in F) for row in A if not any(row[j] for j in U)]
        if box and any(sum(row) <= 1 for row in rows):
            continue
        for C in po_combs(rows, len(F) - int(not box)):
            sol = po_solve(C if box else ((1,) * len(F),) + C)
            if sol is None:
                continue
            y, t = sol
            if any(v <= 0 or (box and v >= t) for v in y):
                continue
            if any((po_dot(a, y) - t) * (-1 if kind == 'Q' else 1) < 0 for a in rows):
                continue
            x = [0] * n + [t]
            for j in U:
                x[j] = t
            for j, v in zip(F, y):
                x[j] = v
            g = po_gcd(*x)
            ans.add(tuple(v // g for v in x))
    return sorted(ans)


def po_faces(M, kind, verts):
    # Intersect all boundary incidence sets, keeping each face once.
    n = len(M)
    A = list(zip(*M)) if kind == 'Q' else M
    cuts = {}
    for k, v in enumerate(verts):
        for i in range(n):
            for label, active in (('z', not v[i]), ('u', kind == 'R' and v[i] == v[-1]),
                                  ('a', po_dot(A[i], v) == v[-1])):
                if active:
                    cuts[label, i] = cuts.get((label, i), 0) | (1 << k)
    full = (1 << len(verts)) - 1
    masks = set(cuts.values()) - {full}
    children = {}
    rank = {}
    def rec(f):
        if f in rank:
            return rank[f]
        below = {f & h for h in masks} - {0, f}
        r = 1 + max((rec(g) for g in below), default=-1)
        children[f] = sorted(g for g in below if rank[g] == r - 1)
        rank[f] = r
        assert (r == 0) == (f.bit_count() == 1)
        return r
    dim = rec(full)
    fv = tuple(sum(r == k for r in rank.values()) for k in range(dim + 1))
    assert sum((-1) ** i * z for i, z in enumerate(fv)) == 1
    labels = {h for h, mask in cuts.items() if mask in children[full]}
    def triang(reverse=False):
        @po_memo(None)
        def tri(f):
            pivot = f.bit_length() - 1 if reverse else (f & -f).bit_length() - 1
            if not children[f]:
                return [(pivot,)]
            return [(pivot,) + sub for g in children[f] if not (g >> pivot) & 1
                    for sub in tri(g)]
        return tri(full)
    return fv, labels, triang


def po_box_facets(D):
    S = {i for i, row in enumerate(D) if not row}
    U = set(range(len(D))) - S
    J = {i for i in U if not D[i] & S}
    return ({('u', i) for i in U}
            | {('z', i) for i in U if all(D[j] != {i} for j in J)}
            | {('a', i) for i in J if not any(D[j] <= D[i] for j in J & D[i])})


def po_vol(V, tri):
    return sum(po_F(abs(po_det([V[i] for i in c])), po_mul(V[i][-1] for i in c))
               for c in tri)


def po_cycle_vertices(q, n):
    out = {}
    for mask in range(1 << n):
        x = [po_F(1, q + 1)] * n
        if mask:
            i = mask.bit_length() - 1
            for j in range(i, i + n):
                x[j % n] = po_F(1) if mask >> (j % n) & 1 else (1 - x[(j - 1) % n]) / q
        t = po_lcm(*(y.denominator for y in x))
        out[mask] = tuple(int(y * t) for y in x) + (t,)
    return out


def po_chain_volume(verts, n):
    tri = []
    for pi in po_perms(range(n)):
        chain = [0]
        for j in pi:
            chain.append(chain[-1] | (1 << j))
        tri.append(chain)
    return po_vol(verts, tri)


def po_ehrhart(D, q, t, kind):
    n = len(D)
    rows = ([{i for i in range(n) if j in D[i]} for j in range(n)] if kind == 'Q' else D)
    def condition(x):
        return all((x[i] + q * sum(x[j] for j in a) - t) *
                   (-1 if kind == 'Q' else 1) >= 0 for i, a in enumerate(rows))
    return sum(condition(x) for x in po_prod(range(t + 1), repeat=n)
               if kind == 'R' or sum(x) == t)


def po_transfer(n, d, q, t):
    if d == 1:
        ans = 0
        for i in range(t + 1):
            vec = [int(j == i) for j in range(t + 1)]
            for _ in range(n):
                for j in range(t - 1, -1, -1):
                    vec[j] += vec[j + 1]
                vec = [vec[max(0, t - q * j)] for j in range(t + 1)]
            ans += vec[i]
        return ans
    words = list(po_prod(range(t + 1), repeat=d))
    succ = {w: [w[1:] + (j,) for j in range(t + 1)
                if w[0] + q * (sum(w[1:]) + j) >= t] for w in words}
    total = 0
    for w in words:
        paths = {w: 1}
        for _ in range(n):
            nxt = {}
            for a, count in paths.items():
                for b in succ[a]:
                    nxt[b] = nxt.get(b, 0) + count
            paths = nxt
        total += paths.get(w, 0)
    return total


def po_half_open(V, tri, stop):
    # Cone chart coordinates include the dilation grade last. Enumerate
    # Z^n / row_lattice(R) by residues of Z^n adj(R) modulo |det R|.
    data = []
    for c in tri:
        R = [V[i] for i in c]
        n = len(R)
        d = po_det(R)
        assert d
        B = [[(-1) ** (i + j) * (1 if d > 0 else -1) *
              po_det([a[:i] + a[i + 1:] for k, a in enumerate(R) if j != k])
              for j in range(n)] for i in range(n)]
        data.append((R, abs(d), B))
    s = 1
    while True:
        center = [sum(s ** i * x for i, x in enumerate(col))
                  for col in zip(*data[0][0])]
        if all(po_dot(center, col) for R, d, B in data for col in zip(*B)):
            break
        s += 1
    series = [0] * (stop + 1)
    candidates = set(V)
    for R, d, B in data:
        open_faces = [po_dot(center, col) < 0 for col in zip(*B)]
        queue = [(0,) * n]
        seen = set(queue)
        for h in queue:
            for b in B:
                w = tuple((x + y) % d for x, y in zip(h, b))
                if w not in seen:
                    seen.add(w)
                    queue.append(w)
        assert len(queue) == d
        a = [0] * (stop + 1)
        for h in queue:
            nums = [po_dot(h, col) for col in zip(*R)]
            assert all(x % d == 0 for x in nums)
            if nums[-1]:
                candidates.add(tuple(x // d for x in nums))
            degree = nums[-1] // d + sum(r[-1] for r, x, opened in zip(R, h, open_faces)
                                          if not x and opened)
            if degree <= stop:
                a[degree] += 1
        for r in R:
            for i in range(r[-1], stop + 1):
                a[i] += a[i - r[-1]]
        series = [x + y for x, y in zip(series, a)]
    return candidates, series


def po_hilbert(M, kind, V, tri, stop, reverse):
    # Remove decomposable candidates, then independently scan entire low grades.
    Q = kind == 'Q'
    A = list(zip(*M)) if Q else M
    def feasible(u):
        t = u[-1]
        x = u[:-1] + ((t - sum(u[:-1]),) if Q else ())
        return (t > 0 and all(0 <= v <= t for v in x)
                and all((po_dot(a, x) - t) * (-1 if Q else 1) >= 0 for a in A))
    def decomposes(x, basis):
        return any(y[-1] < x[-1] and feasible(tuple(a - b for a, b in zip(x, y)))
                   for y in basis)
    candidates, series = po_half_open(V, tri, stop)
    basis = []
    for x in sorted(candidates, key=lambda u: (u[-1], u)):
        assert feasible(x)
        if not decomposes(x, basis):
            basis.append(x)
    # Compare the full minimal lists using the opposite pulling order,
    # including grades beyond the independent direct lattice scan.
    other, series2 = po_half_open(V, reverse, stop)
    reduced = []
    for x in sorted(other, key=lambda u: (u[-1], u)):
        assert feasible(x)
        if not decomposes(x, reduced):
            reduced.append(x)
    assert basis == reduced and series == series2
    assert set(V) <= set(basis) and series[0] == 1
    direct = []
    for t in range(1, stop + 1):
        count = 0
        for a in po_prod(range(t + 1), repeat=len(V[0]) - 1):
            x = a + (t,)
            if feasible(x):
                count += 1
                if not decomposes(x, direct):
                    direct.append(x)
        assert count == series[t]
    assert direct == [x for x in basis if x[-1] <= stop]
    return len(basis), max(x[-1] for x in basis)


def po_subst(G, H):
    fibers = []
    k = 0
    for B in H:
        fibers.append(list(range(k, k + len(B))))
        k += len(B)
    return [{fibers[i][a] for a in row} | {b for j in G[i] for b in fibers[j]}
            for i, B in enumerate(H) for row in B]


def po_count_box(h, s, lo, hi):
    if lo > hi:
        return 0
    r = s - h * lo
    return sum((-1) ** j * po_choose(h, j) * po_choose(k + h - 1, h - 1)
               for j in range(h + 1) if (k := r - j * (hi - lo + 1)) >= 0)


def po_fibers(G, H, q, k, kind, clipped=False):
    A = [{i for i in range(len(G)) if j in G[i]} for j in range(len(G))] if kind == 'Q' else G
    @po_memo(None)
    def count(i, s, b):
        if clipped:
            if kind == 'Q':
                return po_count_box(len(H[i]), s, 0, b)
            return po_count_box(len(H[i]), s, max(0, b), k)
        L = po_matrix(H[i], q)
        if kind == 'Q':
            L = list(zip(*L))
        return sum(sum(x) == s and all((po_dot(a, x) - b) *
                                       (-1 if kind == 'Q' else 1) >= 0 for a in L)
                   for x in po_prod(range(k + 1), repeat=len(H[i])))
    return sum(po_mul(count(i, s[i], k - q * sum(s[j] for j in row))
                      for i, row in enumerate(A))
               for s in po_prod(*(range((len(B) if kind == 'R' else 1) * k + 1) for B in H))
               if kind == 'R' or sum(s) == k)


def po_enlarged(q, h):
    # One independent class of size h over a directed cycle.
    m, r = q + 1, q + h - 1
    B = [sum((-q) ** k for k in range(i + 1)) for i in range(m)]
    c = [po_F(B[q - j], B[q]) for j in range(1, m)]
    vol = sum(po_F((-1) ** (h - l) * po_choose(h, l) * (l - 1) ** r,
                   m ** r * abs(B[-1])) / po_mul(l - (l - 1) * a for a in c)
              for l in range(2, h + 1))
    V = []
    for y in po_prod((0, 1), repeat=h):
        u = sum(y)
        if u == 0:
            continue
        for j in range(1 if u == 1 else q):
            b = 1 / (m * (1 + (1 - c[j]) * (u - 1)))
            p = [v * b for v in y]
            t = u * b
            for i in range(q):
                t = 1 - q * t - (i == j) * (u - 1) * b
                p.append(t)
            assert min(p) >= 0 and sum(p) == 1
            d = po_lcm(*(x.denominator for x in p))
            V.append(tuple(int(x * d) for x in p) + (d,))
    return sorted(V), vol


def po_value(M):
    # Clearing denominators replaces x by x/L in the covering program.
    L = po_lcm(*(a.denominator for row in M for a in row))
    A = [[int(a * L) for a in row] for row in M]
    return 1 / min(po_F(L * sum(v[:-1]), v[-1]) for v in po_vertices(A, 'R'))


def check_poly():
    volume_log = []
    hilbert = []
    terms = boxes = 0
    for q, d in ((2, 1), (3, 1), (4, 1), (2, 2), (3, 2)):
        n = q * d + 1
        D = po_interval(n, d)
        M = po_matrix(D, q)
        assert po_det(M) % q == 1
        for kind in ('Q', 'K'):
            assert po_vertices(M, kind) == [(1,) * n + (n,)]
            for t in range(min(n, 4) + 1):
                assert po_ehrhart(D, q, t, kind) == int(t % n == 0)
                terms += 1
        V = po_vertices(M, 'R')
        fv, labels, tri = po_faces(M, 'R', V)
        assert labels == po_box_facets(D) and fv[-2] == n * (2 if d == 1 else 3)
        boxes += 1
        volume = po_vol(V, tri())
        assert volume == po_vol(V, tri(True))
        volume_log.append((q, d, fv, str(volume)))
        for t in range(4):
            assert po_ehrhart(D, q, t, 'R') == po_transfer(n, d, q, t)
            terms += 1
        if d == 1:
            W = po_cycle_vertices(q, n)
            assert V == sorted(W.values()) and volume == po_chain_volume(W, n)
            assert fv == tuple(2 ** (n - i) * po_choose(n, i) for i in range(n + 1))
            L = po_lcm(*(x[-1] for x in V))
            assert L == (q + 1) * q ** (n - 2)
            if q <= 3:
                diff = sum((-1) ** (n - i) * po_choose(n, i) *
                           po_transfer(n, d, q, L * i) for i in range(n + 1))
                assert po_F(diff, L ** n) == volume
        if (q, d) in ((2, 1), (3, 1), (2, 2)):
            hilbert.append(('R', q, d, *po_hilbert(M, 'R', V, tri(), 10 - n, tri(True))))
    for q, h in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)):
        G = po_interval(q + 1, 1)
        H = [[set()] * h] + [[set()]] * q
        D = po_subst(G, H)
        M = po_matrix(D, q)
        assert not po_vertices(M, 'K')
        V = po_vertices(M, 'Q')
        W, vol = po_enlarged(q, h)
        fv, labels, tri = po_faces(M, 'Q', V)
        assert V == W and len(V) == h + q * (2 ** h - h - 1)
        assert fv[-2] == h + q + (h if h > 2 else 0)
        # Compare the full face polynomial on enough arguments to identify it.
        for z in range(q + h + 1):
            assert sum(f * z ** (i + 1) for i, f in enumerate(fv)) == (
                (1 + z) ** h - 1 + ((1 + z) ** q - 1) *
                ((2 + z) ** h - 1 - h * (1 + z)))
        assert labels == ({('a', i) for i in range(q + h)}
                          | {('z', i) for i in range(h) if h > 2})
        chart = [v[:-2] + (v[-1],) for v in V]
        assert vol == po_vol(chart, tri()) == po_vol(chart, tri(True))
        if q + h <= 5 or (q, h) == (2, 4):
            hilbert.append(('Q', q, h, *po_hilbert(M, 'Q', chart, tri(), 12 - q - h, tri(True))))
        R = po_vertices(M, 'R')
        rf, labels, rtri = po_faces(M, 'R', R)
        assert labels == po_box_facets(D)
        boxes += 1
        if q + h <= 5:
            assert po_vol(R, rtri()) == po_vol(R, rtri(True))
        if (q, h) == (2, 2):
            hilbert.append(('Rb', q, h, *po_hilbert(M, 'R', R, rtri(), 5, rtri(True))))
        for kind in ('R', 'Q', 'K'):
            for k in range(5):
                if not k and kind == 'K':
                    continue  # Empty polytope, degree zero convention excluded.
                assert po_ehrhart(D, q, k, kind) == po_fibers(G, H, q, k, kind, True)
                terms += 1
    substitutions = 0
    for q in (2, 3):
        m = q + 1
        for G, H in ((po_interval(m, 1), [po_interval(m, 1)] + [[set()]] * q),
                     (po_interval(m, 1), [[{1}, set()], [set(), set()]] + [[set()]] * (q - 1)),
                     (po_interval(m + 1, 1), [[{1}, set()]] + [[set()]] * m)):
            D = po_subst(G, H)
            M = po_matrix(D, q)
            inner = [po_value(po_matrix(B, q)) for B in H]
            outer = po_matrix(G, q)
            B = [[inner[i] if i == j else a for j, a in enumerate(row)]
                 for i, row in enumerate(outer)]
            assert po_value(M) == po_value(B)
            if len(H[0]) == m:
                expected = [(1,) * m + (m,) * q + (m * m,)]
                assert po_vertices(M, 'Q') == po_vertices(M, 'K') == expected
            for kind in ('R', 'Q', 'K'):
                for k in range(1, 4):
                    assert po_ehrhart(D, q, k, kind) == po_fibers(G, H, q, k, kind)
                    terms += 1
            substitutions += 1
    # Include nonsingleton sink sets, discarded rows and strict row domination.
    for q in (2, 3, 5):
        for D in ([set(), set(), {0, 1}], [{1, 2}, {2}, {3}, set()],
                  [{1, 2}, {2}, {3}, {4}, {5}, {6}, {0}],
                  [{1}, {2}, set(), {0, 1}, {2, 3}]):
            M = po_matrix(D, q)
            V = po_vertices(M, 'R')
            fv, labels, tri = po_faces(M, 'R', V)
            assert len(fv) == 1 + sum(bool(row) for row in D)
            assert labels == po_box_facets(D)
            boxes += 1
    print('Score geometry | interval (q,d,f incl. body,normalized volume)', volume_log)
    print('Score geometry | Hilbert (family,q,d or h,size,max grade)', hilbert)
    print('Score geometry | box facet tests', boxes, '| one-class Q formulas', 6,
          '| further substitutions', substitutions, '| Ehrhart comparisons', terms)

# Exact covering and packing checks.  All helpers in this section are local to it.
from fractions import Fraction as bl_F
from itertools import combinations as bl_choose, permutations as bl_perms, product as bl_product
from math import gcd as bl_gcd, lcm as bl_lcm


def bl_det(A):
    """Integer elimination with exact divisions, including the empty minor."""
    n = len(A)
    if n < 2:
        return A[0][0] if n else 1
    if n == 2:
        return A[0][0]*A[1][1] - A[0][1]*A[1][0]
    a = [list(row) for row in A]
    sign = pivot = 1
    for k in range(n - 1):
        if not a[k][k]:
            r = next((j for j in range(k+1, n) if a[j][k]), None)
            if r is None:
                return 0
            a[k], a[r] = a[r], a[k]
            sign *= -1
        for i in range(k+1, n):
            for j in range(k+1, n):
                a[i][j], rem = divmod(a[i][j]*a[k][k]-a[i][k]*a[k][j], pivot)
                assert not rem
        pivot = a[k][k]
    return sign*a[-1][-1]


def bl_sub(A, R, S):
    return tuple(tuple(A[i][j] for j in S) for i in R)


def bl_t(A):
    return tuple(zip(*A))


def bl_mv(A, x):
    return tuple(sum(a*b for a, b in zip(row, x)) for row in A)


def bl_vertices(A, b, covering):
    """All vertices by positive support R and a square independent tight basis T."""
    m, n = len(A), len(A[0])
    ans = set()
    for k in range(min(m, n)+1):
        for T in bl_choose(range(m), k):
            for R in bl_choose(range(n), k):
                H = bl_sub(A, T, R)
                det = bl_det(H)
                if not det:
                    continue
                nums = [0]*n
                for s, j in enumerate(R):
                    B = tuple(row[:s]+(b[i],)+row[s+1:] for i, row in zip(T, H))
                    nums[j] = bl_det(B)
                    if nums[j]*det <= 0:
                        break
                else:
                    sign = 1 if det > 0 else -1
                    if not covering:
                        sign *= -1
                    if all(sign*(u-det*v) >= 0 for u, v in zip(bl_mv(A, nums), b)):
                        x = tuple(bl_F(t, det) for t in nums)
                        assert bl_lcm(*(v.denominator for v in x)) == (
                            abs(det)//bl_gcd(det, *nums))
                        ans.add(x)
    return ans


def bl_girth(A):
    n = len(A)
    best = n+1
    for i in range(n):
        seen, front = {i}, {i}
        for r in range(1, n+1):
            reach = {k for j in front for k in range(n) if A[j][k]}
            if i in reach:
                best = min(best, r)
                break
            front = reach-seen
            if not front:
                break
            seen.update(front)
    return best if best <= n else None


def bl_matrix(A, q):
    return tuple(tuple(q*x+int(i == j) for j, x in enumerate(row))
                 for i, row in enumerate(A))


def bl_interval(n, d):
    return tuple(tuple(int(1 <= (j-i) % n <= d) for j in range(n)) for i in range(n))


def bl_transversal(A):
    n = len(A[0])
    masks = tuple(sum((1 << j) for j, x in enumerate(row) if x) for row in A)
    for k in range(n+1):
        for R in bl_choose(range(n), k):
            bits = sum(1 << j for j in R)
            if all(bits & row for row in masks):
                return k
    raise AssertionError("empty row")


def bl_tu(A):
    count = 0
    for k in range(1, min(len(A), len(A[0]))+1):
        for I in bl_choose(range(len(A)), k):
            for J in bl_choose(range(len(A[0])), k):
                assert abs(bl_det(bl_sub(A, I, J))) <= 1
                count += 1
    return count


def bl_small():
    """Represent each isomorphism class of oriented graphs on four vertices."""
    n = 4
    V = range(n)
    seen = set()
    for dirs in bl_product((-1, 0, 1), repeat=6):
        a = [[0]*n for _ in V]
        for (i, j), s in zip(bl_choose(V, 2), dirs):
            if s:
                a[i if s > 0 else j][j if s > 0 else i] = 1
        A = tuple(map(tuple, a))
        if A in seen:
            continue
        seen.update(bl_sub(A, p, p) for p in bl_perms(V))
        yield A
    assert len(seen) == 3**6


def bl_classification(A, q):
    n, V = len(A), range(len(A))
    one = (1,)*n
    S = {i for i in V if not any(A[i])}
    condition = all(i in S or any(A[i][j] for j in S) for i in V)
    M = bl_matrix(A, q)
    P = bl_vertices(M, one, True)
    Y = bl_vertices(bl_t(M), one, False)
    opt = min(map(sum, P))
    assert opt == max(map(sum, Y)) and opt >= 1
    assert all(bl_det(bl_sub(M, I, I)) % q == 1
               for k in range(n+1) for I in bl_choose(V, k))
    integral = lambda v: all(x.denominator == 1 for x in v)
    assert condition == all(map(integral, P))
    assert condition == any(integral(x) and sum(x) == opt for x in P)
    assert (len(S) == n) == all(map(integral, Y))
    assert all(tuple(bl_F(int(i == j), q) for j in V) in Y for i in V if i not in S)
    if condition:
        assert P == {tuple(int(j in S) for j in V)}
    else:
        E = [frozenset(j for j in V if row[j]) for row in M]
        i = min((i for i in V if E[i].isdisjoint(S)), key=lambda i: len(E[i]))
        j = next(iter(E[i]-{i}))
        # Deleting outside E[i] removes the other rows. Contract down to j.
        R = [r for r in V if E[r] <= E[i]]
        assert bl_sub(M, R, (j,)) == ((q,),)
        assert min(sum(x[t] for t in E[i]) for x in P) == bl_F(1, q)
    # Independently determine which low-denominator positive-support
    # optima are vertices, using tight-row rank on a bounded lattice.
    for h in (1, q, q+1):
        if (opt*h).denominator != 1:
            assert not any(sum(x) == opt and all((t*h).denominator == 1 for t in x)
                           for x in P)
            continue
        size = int(opt*h)
        target = {sum(t > 0 for t in x) for x in P if sum(x) == opt
                  and all((t*h).denominator == 1 for t in x)}
        found = set()
        for cuts in bl_choose(range(size+n-1), n-1):
            marks = (-1,)+cuts+(size+n-1,)
            a = tuple(r-l-1 for l, r in zip(marks, marks[1:]))
            if max(a) > h:
                continue
            b = bl_mv(M, a)
            if min(b) < h:
                continue
            R = tuple(i for i in V if a[i])
            tight = tuple(i for i in V if b[i] == h)
            if any(bl_det(bl_sub(M, T, R)) for T in bl_choose(tight, len(R))):
                found.add(len(R))
        assert found == target
    # Check two more capacity vectors, including zero entries.
    for c in ((1, 2, 1, 3), (0, 2, 0, 1)):
        best = min(bl_mv((c,), x)[0] for x in P)
        Yc = bl_vertices(bl_t(M), c, False)
        assert max(map(sum, Yc)) == best
        if condition:
            assert any(integral(y) and sum(y) == best for y in Yc)
    if not S:
        H = bl_matrix(A, 1)
        for tails in bl_choose(V, q):
            y = tuple(int(i in tails) for i in V)
            assert (max(bl_mv(bl_t(M), y)) <= q) == (max(bl_mv(bl_t(H), y)) <= 1)
        for rows in (A, H):
            U = bl_vertices(rows, one, True)
            Z = bl_vertices(bl_t(rows), one, False)
            tau_star = min(map(sum, U))
            tau = bl_transversal(rows)
            assert tau_star == max(map(sum, Z)) <= tau
            if rows == A:
                assert tau >= q+1
                for y in Z:
                    if sum(y) >= q+1:
                        assert max(bl_mv(bl_t(M), y)) <= sum(y)
            else:
                assert q*opt >= tau_star
    return len(P), len(Y)


def bl_pair(q):
    n = 2*q+1
    A = bl_interval(n, 1)
    B = list(map(list, A))
    B[0][2] = 1
    assert (bl_girth(A), bl_girth(B)) == (n, n-1)
    for G in (A, B):
        assert all(G[i][(i+1) % n] for i in range(n))
        assert max(bl_mv(bl_t(bl_matrix(G, q)), (1,)*n)) <= n
    H = bl_matrix(A, 1)
    H2 = bl_matrix(B, 1)
    assert abs(bl_det(H)) == 2 and bl_mv(H, (1,)*n) == (2,)*n
    assert bl_transversal(H) == q+1 and bl_transversal(H2) == q
    assert all(x >= y for x, y in zip(H2[0], H2[1])) and H2[1:] == H[1:]
    # Odd-cycle clutter. Deleting a vertex removes incident rows, contraction
    # removes its column. All vertices are rotation equivalent. A path remains
    # after erasing row zero from the chorded clutter.
    if q <= 3:
        J = range(1, n)
        return (bl_tu(bl_sub(H, range(1, n-1), J)) +
                bl_tu(bl_sub(H, range(n), J)) + bl_tu(H2[1:]))
    return 0


def bl_inverse_control(n, q):
    """Directed cycles n<=q violate freeness. The 2-cycle is only matrix data."""
    A, V = bl_interval(n, 1), range(n)
    assert bl_girth(A) == n <= q
    M = bl_matrix(A, q)
    C = tuple(tuple(t-1 for t in row) for row in M)
    D = bl_det(C)
    delete = [tuple(j for j in V if j != i) for i in V]
    B = tuple(tuple(bl_F((-1)**(i+j)*bl_det(bl_sub(C, delete[j], delete[i])), D)
                    for j in V) for i in V)
    one = (1,)*n
    assert bl_mv(M, one) == bl_mv(bl_t(M), one) == (q+1,)*n
    assert D != 0 and all(x >= 0 for row in B for x in row)
    # Every proper induced subgraph has a sink, checking actual minimality.
    for s in range(1, n):
        for I in bl_choose(V, s):
            assert any(not any(row) for row in bl_sub(A, I, I))
    tested = 0
    for i in V:
        ei = tuple(int(i == j) for j in V)
        assert bl_mv(C, bl_t(B)[i]) == bl_mv(bl_t(C), B[i]) == ei
        assert all(B[i][j] > 0 and (D*B[i][j]-1) % q == 0 for j in delete[i])
        assert (D*B[i][i]-(2-n)) % q == 0
        # Check the certificate after deleting i in either direction.
        for N, W, sink in ((C, B, (i-1) % n), (bl_t(C), bl_t(B), (i+1) % n)):
            p = tuple(int(j == sink) for j in V)
            g = bl_mv(bl_t(N), p)
            t, z = g[i], tuple(-g[j] if j != i else 0 for j in V)
            assert t > 0 and min(z) >= 0 and bl_mv(bl_t(W), g) == p
            if W[i][i] == 0:
                assert not any(z) and tuple(t*x for x in W[i]) == p
                continue
            J = delete[i]
            alpha = {j: z[j]*W[j][i]/(t*W[i][i]) for j in J}
            assert min(alpha.values()) >= 0 and sum(alpha.values()) == 1
            for k in J:
                minors = {}
                for j in J:
                    minors[j] = W[i][k]*W[j][i]-W[i][i]*W[j][k]
                    R, S = (tuple(u for u in J if u != a) for a in (k, j))
                    sign = (-1)**(j+k+(j<i)+(k<i))
                    assert D*minors[j] == -sign*bl_det(bl_sub(N, R, S))
                    tested += 1
                assert sum(alpha[j]*minors[j]/W[j][i] for j in J) == bl_F(p[k], t)
    return tested


def bl_numeric_minors(A, q, seen):
    """All ordered delete/contract/retain partitions of the numerical columns."""
    M = bl_matrix(A, q)
    V = range(len(A))
    for action in bl_product(range(3), repeat=len(A)):
        R = [i for i in V if not any(M[i][j] and action[j] == 0 for j in V)]
        T = [j for j in V if action[j] == 2]
        H = bl_sub(M, R, T)
        if not H or H in seen or not all(map(any, H)):
            continue  # Unconstrained or infeasible systems have no fractional vertex.
        seen.add(H)
        E = [frozenset(j for j, a in enumerate(row) if a) for row in H]
        pins = {i for i in range(len(T)) if any(e == {i} and row[i] == 1
                                                for row, e in zip(H, E))}
        left = [e for e in E if pins.isdisjoint(e)]
        P = bl_vertices(H, (1,)*len(H), True)
        assert bool(left) == any(any(t.denominator > 1 for t in x) for x in P)
        if left:
            S = min(left, key=len)
            rows = [i for i, e in enumerate(E) if e <= S]
            assert sum(1 in H[i] for i in rows) <= 1
            j = next(j for j in S if all(H[i][j] == q for i in rows))
            assert set(bl_sub(H, rows, (j,))) == {(q,)}
            assert min(sum(x[k] for k in S) for x in P) == bl_F(1, q)
        else:
            assert P == {tuple(int(i in pins) for i in range(len(T)))}


def check_blocking():
    graphs = tuple(bl_small())
    assert len(graphs) == 42
    cases = primal = dual = 0
    numerical = set()
    for A in graphs:
        g = bl_girth(A)
        for q in (2, 3, 5, 7):
            if g is None or g > q:
                u, v = bl_classification(A, q)
                bl_numeric_minors(A, q, numerical)
                cases += 1
                primal += u
                dual += v
    print(f"Blocking: {cases} free class/cutoff cases, {primal} covering and {dual} packing vertices")
    print(f"Numerical minors: {len(numerical)} distinct nonempty feasible row systems")
    minors = 0
    for q in range(2, 8):
        minors += bl_pair(q)
        for d in (1, 2):
            n = q*d+1
            A = bl_interval(n, d)
            assert bl_girth(A) == q+1 and bl_transversal(A) == q+1
            assert bl_mv(A, (1,)*n) == bl_mv(bl_t(A), (1,)*n) == (d,)*n
            M = bl_matrix(A, q)
            assert bl_det(M) % q == 1
            assert bl_mv(M, (1,)*n) == bl_mv(bl_t(M), (1,)*n) == (n,)*n
    print(f"Clutters: 6 odd-cycle/chord pairs, {minors} TU minors, 12 tight windows")
    controls = [(q, q) for q in range(3, 9)] + [(2, 2), (2, 5)]
    tested = sum(bl_inverse_control(n, q) for n, q in controls)
    print(f"Outside QFree: {len(controls)} algebraic inverse controls, {tested} signed complementary minors")

# Pinned directed potentials, alcoves and tropical ranks.
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod
from functools import lru_cache


def tr_interval(n, d=1):
    return tuple((i, (i + s) % n) for i in range(n) for s in range(1, d + 1))


def tr_lex(base, blocks):
    fibers, edges = [], []
    start = 0
    for a, graph in blocks:
        fibers.append(tuple(range(start, start + a)))
        edges.extend((start + u, start + v) for u, v in graph)
        start += a
    for i, j in base:
        edges.extend(product(fibers[i], fibers[j]))
    return start, tuple(edges), fibers


def tr_dist(n, edges):
    d = [[0 if i == j else n * 2 for j in range(n)] for i in range(n)]
    for i, j in edges:
        d[i][j] = 1
    for k, row in enumerate(d):
        for x in d:
            a = x[k]
            for j, b in enumerate(row):
                if a + b < x[j]:
                    x[j] = a + b
    return d


def tr_points(d, t):
    # Enumerate pinned integral potentials by extending their restrictions.
    x = [0]
    def visit(k):
        if k == len(d):
            yield tuple(x)
            return
        lo = max(a - t * d[k][j] for j, a in enumerate(x))
        hi = min(a + t * d[j][k] for j, a in enumerate(x))
        for v in range(lo, hi + 1):
            x.append(v)
            yield from visit(k + 1)
            x.pop()
    yield from visit(1)


def tr_mask(x, edges):
    return sum(1 << k for k, (u, v) in enumerate(edges) if x[v] == x[u] + 1)


def tr_dim(n, edges, mask):
    parts = list(range(n))
    for k, (a, b) in enumerate(edges):
        if mask >> k & 1:
            p, r = parts[a], parts[b]
            if p != r:
                parts = [r if i == p else i for i in parts]
    return len(set(parts)) - 1


def tr_faces(n, edges, d):
    masks, vertices = set(), []
    for x in tr_points(d, 1):
        mask = tr_mask(x, edges)
        masks.add(mask)
        if tr_dim(n, edges, mask) == 0:
            vertices.append((x, mask))
        # Tropical row types versus reachability in the tight graph.
        tight = [e for k, e in enumerate(edges) if mask >> k & 1]
        paths = tr_dist(n, tight)
        for i in range(n):
            assert max(x[j] - d[i][j] for j in range(n)) == x[i]
            assert all((x[j] - d[i][j] == x[i]) == (paths[i][j] < n)
                       for j in range(n))
    closed = set()
    for a in masks:
        closed.update([a & b for b in closed])
        closed.add(a)
    # Walk the face lattice by restrictions of vertex sets. Heights in the
    # component lattice give the normalized volumes of pulling pyramids.
    indices = [sum(1 << i for i, (_, m) in enumerate(vertices) if m >> k & 1)
               for k in range(len(edges))]
    assert len(set(indices)) == len(edges) and all(indices)
    encountered = set()
    @lru_cache(None)
    def pull(s):
        mask = sum(1 << k for k, a in enumerate(indices) if s & a == s)
        encountered.add(mask)
        if not s & (s - 1):
            return 1
        apex = vertices[(s & -s).bit_length() - 1][0]
        cuts = {s & a: k for k, a in enumerate(indices) if s & a and s & a != s}
        total = 0
        for face, k in cuts.items():
            if any(face != f and face & f == face for f in cuts):
                continue
            u, v = edges[k]
            total += (1 + apex[u] - apex[v]) * pull(face)
        return total
    volume = pull((1 << len(vertices)) - 1)
    pull.cache_clear()
    assert encountered == closed
    f = [0] * n
    for m in closed:
        f[tr_dim(n, edges, m)] += 1
    assert f[0] == len(vertices) and f[-2] == len(edges)
    assert sum((-1)**i * a for i, a in enumerate(f)) == 1
    return f, volume, closed


def tr_alcoves(n, edges, d):
    # A floor point and a weak order of fractional parts specify one
    # relatively open alcove face, counting shared boundary faces once.
    counts, ordinary = [0] * n, set()
    allbits = (1 << n) - 1
    for x in tr_points(d, 1):
        mask = tr_mask(x, edges)
        tight = [(1 << i, 1 << j, 1 << k) for k, (i, j) in enumerate(edges)
                 if mask >> k & 1]
        @lru_cache(None)
        def splits(rest):
            data = []
            level = rest
            while level:
                if rest != allbits or level & 1:
                    left = rest ^ level
                    shed = 0
                    for tail, head, bit in tight:
                        if level & tail and left & head:
                            break
                        if left & tail and level & head:
                            shed |= bit
                    else:
                        data.append((left, shed))
                level = (level - 1) & rest
            return data
        def visit(rest, level, active):
            for left, shed in splits(rest):
                if left:
                    visit(left, level + 1, active ^ shed)
                else:
                    counts[level] += 1
                    ordinary.add(active)
        visit(allbits, 0, mask)
        splits.cache_clear()
    return counts, ordinary


def tr_transfer(n, d, t):
    # Closed walks of length n in a window automaton, marking total sum.
    if d == 1:
        return comb(n * t + n - 1, n - 1)
    limit = n * t
    result = 0
    for start in product(range(limit + 1), repeat=d-1):
        if sum(start) > limit:
            continue
        ways = {(start, 0): 1}
        for i in range(n):
            new = {}
            for (state, total), value in ways.items():
                lo = max(j * t - sum(state[d-1-j:]) for j in range(d))
                options = (start[i - n + d - 1],) if i > n - d else range(lo, limit - total + 1)
                for b in options:
                    if lo <= b <= limit - total:
                        key = (state[1:] + (b,), total + b)
                        new[key] = new.get(key, 0) + value
            ways = new
        result += ways.get((start, limit), 0)
    return result


def tr_lex_count(base, blocks, t):
    @lru_cache(None)
    def shapes(i, h):
        a, edges = blocks[i]
        return sum(min(z) == 0 and all(z[v] - z[u] <= t for u, v in edges)
                   for z in product(range(h + 1), repeat=a))
    m = len(blocks)
    return sum(prod(shapes(i, min(t + x[u] - x[i] for u, v in base if v == i))
                    for i in range(m)) for x in tr_points(tr_dist(m, base), t))


def tr_eulerian(sizes, t):
    descents = [0]
    for a in sizes:
        descents = [r + sum(x > y for x, y in zip(p, p[1:]))
                    for r in descents for p in permutations(range(a))]
    s, n = t * len(sizes), sum(sizes)
    return sum(comb(s - r + n - 1, n - 1) for r in descents if r <= s)


def tr_blowup_faces(sizes, f):
    # Evaluate the codimension polynomial at enough distinct integers
    # to identify the degree-n formula, using the two-state cyclic trace.
    n = sum(sizes)
    for z in range(1, n + 2):
        value = 0
        for active in product((0, 1), repeat=len(sizes)):
            term = 1
            for i, a in enumerate(sizes):
                k = active[i - 1] + active[i]
                term *= (1, (1 + z)**a - 1,
                         z**(a + 1) + (1 + 2*z)**a - 2*(1 + z)**a + 1)[k]
            divisor = z**sum(active)
            assert not term % divisor
            value += term // divisor
        assert value - z**n == sum(c * z**(n - 1 - i) for i, c in enumerate(f))


def tr_rank_masks(n, edges):
    rows = [sum(1 << v for u, v in edges if u == i) for i in range(n)]
    # A uniquely matched square support admits recursive singleton peeling.
    good = {0}
    for s in range(1, 1 << n):
        if any((s & r).bit_count() == 1 and s ^ (s & r) in good for r in rows):
            good.add(s)
    return max(s.bit_count() for s in good)


def tr_rectangles(n, edges):
    # Exact set cover by maximal all-finite rectangles.
    row = [sum(1 << v for u, v in edges if u == i) for i in range(n)]
    universe = sum(r << (i * n) for i, r in enumerate(row))
    rectangles = set()
    for s in range(1, 1 << n):
        common = (1 << n) - 1
        for i, r in enumerate(row):
            if s >> i & 1:
                common &= r
        if common:
            rectangles.add(sum(common << (i * n) for i, r in enumerate(row)
                               if r & common == common))
    @lru_cache(None)
    def cover(left):
        if not left:
            return 0
        first = left & -left
        return 1 + min(cover(left & ~r) for r in rectangles if r & first)
    return cover(universe)


def tr_lift_rank(n, edges):
    a = [[prod(j - k for k in range(n) if (i, k) not in edges)
          for j in range(n)] for i in range(n)]
    assert all(bool(a[i][j]) == ((i, j) in edges) for i in range(n) for j in range(n))
    r = 0
    for j in range(n):
        i = next((k for k in range(r, n) if a[k][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        for k in range(r + 1, n):
            a[k] = [a[r][j] * x - a[k][j] * y for x, y in zip(a[k], a[r])]
        r += 1
    return r


def tr_metric_rank(d):
    # Min assignment cost and multiplicity over the entire square.
    stage = {0: (0, 1)}
    for row in d:
        new = {}
        for taken, (cost, count) in stage.items():
            for j, dx in enumerate(row):
                bit = 1 << j
                if taken & bit:
                    continue
                s, y = taken | bit, cost + dx
                if s not in new or y < new[s][0]:
                    new[s] = (y, count)
                elif y == new[s][0]:
                    new[s] = (y, count + new[s][1])
        stage = new
    assert list(stage.values()) == [(0, 1)]


def tr_eigen(n, edges):
    # Signed integer costs, rational eigenvalue and potential. Compare
    # simple cycles with min-plus powers and normalized Kleene closure.
    a = {(i, j): ((7 * i + 5 * j + i * j + 3) % 13) - 5 for i, j in edges}
    means = []
    def extend(i, u, seen, cost):
        for v in range(i, n):
            if (u, v) in a:
                val = cost + a[u, v]
                if v == i:
                    means.append((Fraction(val, len(seen)), i))
                elif v not in seen:
                    extend(i, v, seen | {v}, val)
    for i in range(n):
        extend(i, i, {i}, 0)
    lam, root = min(means)
    closed = []
    for start in range(n):
        x = {start: 0}
        for length in range(1, n + 1):
            y = {}
            for (u, v), b in a.items():
                if u in x and (v not in y or x[u] + b < y[v]):
                    y[v] = x[u] + b
            x = y
            if start in x:
                closed.append(Fraction(x[start], length))
    assert min(closed) == lam
    h = {root: Fraction(0)}
    for _ in range(n - 1):
        for (u, v), b in a.items():
            if v in h and (u not in h or h[v] + b - lam < h[u]):
                h[u] = h[v] + b - lam
    assert all(lam + h[i] == min(b + h[v] for (u, v), b in a.items() if u == i)
               for i in range(n))


def tr_equal_rank():
    cases, equal = 0, 0
    def test(g, n, arcs):
        nonlocal cases, equal
        d = tr_dist(n, arcs)
        if max(map(max, d)) >= n or min(1 + d[j][i] for i, j in arcs) != g:
            return
        cases += 1
        rank = tr_rank_masks(n, arcs)
        assert rank >= g
        layer = [x % g for x in d[0]]
        complete = set(arcs) == {(u, v) for u in range(n) for v in range(n)
                                 if (layer[v] - layer[u]) % g == 1}
        assert (rank == g) == complete
        if complete:
            equal += 1
            assert tr_rectangles(n, arcs) == tr_lift_rank(n, arcs) == g
            reps = {layer.index(i) for i in range(g)}
            assert all((v in reps) + (g - 1) * sum((u, v) in arcs for u in reps) <= g
                       for v in range(n))
    for g in range(3, 8):
        for choices in product(range(3), repeat=g):
            arcs = tr_interval(g) + tuple((i, g) if v == 1 else (g, i)
                                         for i, v in enumerate(choices) if v)
            test(g, g + 1, arcs)
        n, arcs, _ = tr_lex(tr_interval(g), [(2, ()), (2, ())] + [(1, ())] * (g - 2))
        test(g, n, arcs)
        for a in arcs:
            test(g, n, tuple(b for b in arcs if a != b))
    return cases, equal


def check_tropical():
    checks = 0
    for q, a in ((2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (2, 3)):
        n = q * a + 1
        arcs = tr_interval(n, a)
        d = tr_dist(n, arcs)
        assert all(d[i][j] == (((j - i) % n) + a - 1) // a
                   for i in range(n) for j in range(n))
        f, volume, closed = tr_faces(n, arcs, d)
        cells, ordinary = tr_alcoves(n, arcs, d)
        assert ordinary == closed and cells[-1] == volume
        for t in range(1, 4 if n <= 5 else 3):
            count = sum(1 for _ in tr_points(d, t))
            assert count == sum(c * comb(t - 1, j) for j, c in enumerate(cells))
            assert count == tr_transfer(n, a, t)
            checks += 1
        if a == 1:
            assert f == [comb(n, j) for j in range(1, n + 1)]
            assert volume == n**(n - 1)
        for loop in (0, 1):
            support = arcs + (tuple((i, i) for i in range(n)) if loop else ())
            assert tr_rank_masks(n, support) == tr_lift_rank(n, support) == n - a + 1 - loop
            assert tr_rectangles(n, support) == n
        tr_metric_rank(d)
        tr_eigen(n, arcs)
        print('  metric interval', (q, a), 'f', f, 'alcoves', cells, 'volume', volume)
    for base, blocks in [
        (tr_interval(3), [(2, ()), (2, ()), (1, ())]),
        (tr_interval(3), [(3, ()), (2, ()), (1, ())]),
        (tr_interval(4), [(2, ()), (2, ()), (1, ()), (1, ())]),
        (tr_interval(4), [(2, ()), (1, ()), (1, ()), (1, ())]),
        (tr_interval(3), [(2, ((0, 1),)), (1, ()), (2, ())]),
        (tr_interval(5, 2), [(2, ((0, 1),))] + [(1, ())] * 4),
    ]:
        n, arcs, fibers = tr_lex(base, blocks)
        d, db = tr_dist(n, arcs), tr_dist(len(blocks), base)
        for i, fi in enumerate(fibers):
            a, graph = blocks[i]
            dh = tr_dist(a, graph)
            ret = min(1 + db[v][i] for u, v in base if u == i)
            for j, fj in enumerate(fibers):
                for u, x in enumerate(fi):
                    for v, y in enumerate(fj):
                        expected = db[i][j] if i != j else min(
                            dh[u][v] if dh[u][v] < a else ret, ret)
                        assert d[x][y] == expected
        f, volume, closed = tr_faces(n, arcs, d)
        cells, ordinary = tr_alcoves(n, arcs, d)
        assert ordinary == closed and cells[-1] == volume
        for t in (1, 2, 3):
            count = sum(1 for _ in tr_points(d, t))
            assert count == sum(c * comb(t - 1, j) for j, c in enumerate(cells))
            assert count == tr_lex_count(base, blocks, t)
            if not any(graph for _, graph in blocks):
                sizes = [a for a, _ in blocks]
                if t == 1:
                    tr_blowup_faces(sizes, f)
                assert count == tr_eulerian(sizes, t)
                assert volume == len(sizes)**(n - 1) * prod(map(factorial, sizes))
            checks += 1
        tr_metric_rank(d)
        tr_eigen(n, arcs)
        print('  metric lex', (n, len(arcs)), 'f', f, 'alcoves', cells, 'volume', volume)
    for q in range(2, 6):
        n = q * 3 + 1
        arcs = tuple((u, v) for u, v in tr_interval(n, 3) if v or u == n - 1)
        rev = tuple((v, u) for u, v in arcs)
        assert [min(sum(u == i for u, _ in graph) for i in range(n))
                for graph in (arcs, rev)] == [2, 1]
        d, dr = tr_dist(n, arcs), tr_dist(n, rev)
        assert max(map(max, d)) < n and tuple(zip(*d)) == tuple(map(tuple, dr))
        if n <= 10:
            assert {tuple(-i for i in p) for p in tr_points(d, 1)} == set(tr_points(dr, 1))
        k = 2 * q + 1
        vals = []
        for a in (1, 2):
            graph = tr_interval(k, a)
            tr_metric_rank(tr_dist(k, graph))
            rows = [sum(u == i for u, _ in graph) for i in range(k)]
            cols = [sum(v == i for _, v in graph) for i in range(k)]
            assert set(rows + cols) == {a}
            vals.append(Fraction(1 + q * a, k))
        assert vals[0] < vals[1] == 1
    cases, equal = tr_equal_rank()
    print('Tropical: 12 metric polytopes,', checks, 'dilations,', cases,
          'shortest-cycle rank tests,', equal, 'at equality, 8 obstruction pairs')

# Coordinate simplices. Compare support formulas with direct pulling volumes.
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def mx_comps(s, n):
    if n == 1:
        yield (s,)
    else:
        for i in range(s+1):
            for tail in mx_comps(s-i, n-1):
                yield (i,) + tail


def mx_ball(D, r):
    out = []
    for i in range(len(D)):
        b = {i}
        for _ in range(r):
            b |= set().union(*(D[j] for j in b))
        out.append(frozenset(b))
    return out


def mx_volume(sets, weights):
    """Expose vertices by strict orders and pull using subset bounds."""
    n = len(sets)
    pieces = [(s,w) for s,w in zip(sets,weights) if w]
    seen = {0}
    for _ in range(n):
        for s,_ in pieces:
            if seen & s:
                seen.update(s)
    if len(seen) != n:
        return 0
    verts = set()
    for perm in permutations(range(n)):
        v = [0]*n
        for s,w in pieces:
            v[next(i for i in perm if i in s)] += w
        verts.add(tuple(v))
    verts = sorted(verts)
    bounds = set()
    for size in range(1,n):
        for I in combinations(range(n),size):
            b = sum(w for s,w in pieces if s.intersection(I))
            face = frozenset(j for j,v in enumerate(verts)
                             if sum(v[i] for i in I) == b)
            if face:
                bounds.add(face)

    @lru_cache(None)
    def pull(face, dim):
        v = min(face)
        if not dim:
            assert len(face) == 1
            return [(v,)]
        subs = {face & f for f in bounds if v not in f and len(face & f) >= dim}
        facets = [s for s in subs if not any(s < t for t in subs)]
        assert facets
        return [(v,) + tail for s in facets for tail in pull(s,dim-1)]

    total = 0
    for simplex in pull(frozenset(range(len(verts))),n-1):
        base = verts[simplex[0]]
        det = bl_det([[verts[k][i]-base[i] for i in range(n-1)]
                      for k in simplex[1:]])
        assert det
        total += abs(det)
    return total


def mx_family(sets):
    n = len(sets)
    conditions = [(I,len(set().union(*(sets[i] for i in I)))-1)
                  for k in range(1,n+1) for I in combinations(range(n),k)]
    return {a for a in mx_comps(n-1,n)
            if all(sum(a[i] for i in I) <= cap for I,cap in conditions)}


def mx_form(family, n, directions):
    """Contract the polar form with arbitrary integer vectors."""
    eye = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    @lru_cache(None)
    def value(a):
        k = sum(a)-2
        if k == len(directions):
            return int(a in family)
        return sum(w*value(a[:i]+(a[i]+1,)+a[i+1:])
                   for i,w in enumerate(directions[k]) if w)
    return [[value(tuple(a+b for a,b in zip(e,f))) for e in eye] for f in eye]


def mx_signatures(family, n):
    count = 0
    for c in mx_comps(n-3,n):
        dirs = [tuple(int(i == j) for i in range(n)) for j in range(n)
                for _ in range(c[j])]
        H = mx_form(family,n,dirs)
        active = [i for i,r in enumerate(H) if any(r)]
        assert all(H[i][j] or (not H[i][i] and H[i] == H[j])
                   for i in active for j in active)
        count += 1
    u = list(range(1,n+1))
    v = list(reversed(u))
    def inner(x,H,y):
        return sum(a*b*H[i][j] for i,a in enumerate(x) for j,b in enumerate(y))
    spectrum = []
    for k in range(n-2):
        H = mx_form(family,n,[u]*k + [v]*(n-3-k))
        b = [sum(row) for row in H]
        P = [[b[i]*b[j]-sum(b)*H[i][j] for i in range(n)] for j in range(n)]
        for l in range(1,n+1):
            for I in combinations(range(n),l):
                assert bl_det([[P[i][j] for j in I] for i in I]) >= 0
        xx,xy,yy = inner(u,H,u),inner(u,H,v),inner(v,H,v)
        assert xy*xy >= xx*yy
        if spectrum:
            assert spectrum[-2:] == [yy,xy]
        spectrum = [yy,xy,xx] if not spectrum else spectrum+[xx]
    def vol(w):
        return sum(factorial(n-1)*prod(x**a for x,a in zip(w,m)) //
                   prod(factorial(a) for a in m) for m in family)
    assert spectrum[0] == vol(v) and spectrum[-1] == vol(u)
    assert sum(comb(n-1,k)*x for k,x in enumerate(spectrum)) == vol(
        [x+y for x,y in zip(u,v)])
    # Exact termwise certificate for Brunn--Minkowski. The k-th mixed
    # coefficient dominates the geometric interpolation of the endpoints.
    degree = n-1
    assert all(a**degree >= spectrum[0]**(degree-k)*spectrum[-1]**k
               for k,a in enumerate(spectrum))
    return count


def mx_polarize(sets, family):
    n = len(sets)
    @lru_cache(None)
    def geometric(a):
        return mx_volume(sets,a)
    count = 0
    for a in mx_comps(n-1,n):
        mixed = sum((-1)**(n-1-sum(b))*prod(comb(x,y) for x,y in zip(a,b))
                    *geometric(b) for b in product(*(range(x+1) for x in a)))
        assert mixed == factorial(n-1)*int(a in family)
        count += 1
    for weights in (tuple(range(1,n+1)), (1,)*n):
        assert geometric(weights) == sum(
            factorial(n-1)*prod(x**a for x,a in zip(weights,m)) //
            prod(factorial(a) for a in m) for m in family)
    return count, geometric.cache_info().currsize


def mx_interval(q, d):
    n = q*d+1
    return [{(i+j)%n for j in range(1,d+1)} for i in range(n)]


def mx_chords(q):
    n = 4*q+3
    k = 2*q+1
    forward = [{(i+1)%n} for i in range(n)]
    backward = [{(i-1)%n} for i in range(n)]
    forward[0].add(k)
    backward[1].add(k)
    assert mx_ball(forward,1) == mx_ball(backward,1)[1:]+mx_ball(backward,1)[:1]
    totals = []
    for D,tail,step in ((forward,0,1),(backward,1,-1)):
        assert all(i not in set().union(*(D[j] for j in b))
                   for i,b in enumerate(mx_ball(D,q-1)))
        r = (step*(k-tail)) % n
        assert r >= q+1 and n-r+1 >= q+1
        def U(i,j):
            return F((-q)**((step*(j-i))%n),1-(-q)**n)
        h = F(1,q+1)
        factor = q*h/(1+q*U(k,tail))
        x = [h-factor*U(i,tail) for i in range(n)]
        y = [h-factor*U(k,i) for i in range(n)]
        assert min(x+y) > 0
        assert all(x[i]+q*sum(x[j] for j in D[i]) == 1 for i in range(n))
        assert all(y[j]+q*sum(y[i] for i in range(n) if j in D[i]) == 1
                   for j in range(n))
        assert sum(x) == sum(y) == n*h-factor*h > 1
        totals.append(sum(x))
    assert totals[0] != totals[1]


def mx_order(q):
    D = mx_interval(q,2)
    n = len(D)
    count = 0
    for z in product(range(3),repeat=n):
        last = [0]*n
        for _ in range(q+1):
            last = [z[j]+max([0]+[last[i] for i in range(n) if j in D[i]])
                    for j in range(n)]
        legal = all(sum(z[(i+sum(word[:l]))%n] for l in range(q+1)) <= 2
                    for i in range(n) for word in product((1,2),repeat=q))
        assert legal == (max(last) <= 2)
        count += legal
    return count


def check_mixed():
    stats = Counter()
    for q,d in ((2,1),(3,1),(4,1),(2,2),(3,2),(2,3)):
        D = mx_interval(q,d)
        n = len(D)
        for r in sorted({1,2,q}):
            sets = mx_ball(D,r)
            family = mx_family(sets)
            stats["Hessians"] += mx_signatures(family,n)
            if n <= 5:
                terms,volumes = mx_polarize(sets,family)
                stats["polarizations"] += terms
                stats["hulls"] += volumes
            if r == q:
                assert len(family) == comb(2*n-2,n-1)
            if r == 1:
                assert all(max(a[i] for a in family) == d for i in range(n))
                for root in range(n):
                    S = {(root+j*d)%n for j in range(q)}
                    assert tuple(d*int(i in S) for i in range(n)) in family
                    assert set().union(*(D[i] for i in S)) == set(range(n))-{root}
                if d == 1:
                    assert len(family) == n
            stats["polynomials"] += 1
    for q in (2,3):
        D = [{(i+1)%(q+2)} for i in range(q+2)]
        D[0].add(2)
        for r in (1,2):
            sets = mx_ball(D,r)
            fam = mx_family(sets)
            terms,volumes = mx_polarize(sets,fam)
            stats["polarizations"] += terms
            stats["hulls"] += volumes
            stats["Hessians"] += mx_signatures(fam,len(D))
            stats["polynomials"] += 1
    for q in range(2,10):
        mx_chords(q)
        g = q+1
        D = [{(i//g)*g+(i+1)%g} | set(range(((i//g+1)%g)*g, ((i//g+1)%g+1)*g))
             for i in range(g*g)]
        assert all(len(s) == g+1 for s in D)
        assert all(D[i] & D[j] for i in range(g*g) for j in D[i])
        assert all(sum(j in row for row in D) == g+1 for j in range(g*g))
        assert 1+q*(g+1) == g*g
        stats["barrier_pairs"] += 1
    stats["path_points"] = sum(mx_order(q) for q in (2,3))
    print("Mixed volumes and path tests",dict(stats))



# Additional independent cross-checks of reduced affine charts and obstructions.
def ex_charts(G, H, q, kind):
    """Enumerate child vertex maps and intersect their total-mass domains.
    Coordinates of each row are coefficients of s followed by the constant."""
    m = len(G)
    zero = (0,)*(m+1)
    unit = [tuple(int(i == j) for j in range(m+1)) for i in range(m+1)]
    indices = range(m)
    candidates = []
    for i, graph in enumerate(H):
        k = len(graph)
        mat = po_matrix(graph, q)
        neighbors = G[i]
        if kind == 'Q':
            mat = list(zip(*mat))
            neighbors = {j for j in indices if i in G[j]}
        threshold = tuple(-q*int(j in neighbors) for j in indices)+(1,)
        # All equations in the form a.u >= b(s).
        sign = -1 if kind == 'Q' else 1
        constraints = [(tuple(sign*x for x in row), tuple(sign*x for x in threshold))
                       for row in mat]
        for j in range(k):
            e = tuple(int(j == l) for l in range(k))
            constraints.append((e,zero))
            if kind == 'R':
                constraints.append((tuple(-a for a in e),tuple(-a for a in unit[-1])))
        maps = set()
        for basis in combinations(constraints,k-1):
            A = [(1,)*k]+[a for a,_ in basis]
            B = [unit[i]]+[b for _,b in basis]
            d = bl_det(A)
            if not d:
                continue
            numer = tuple(tuple(bl_det([r[:j]+(b[l],)+r[j+1:] for r,b in zip(A,B)])
                                for l in range(m+1)) for j in range(k))
            signs = 1 if d > 0 else -1
            cuts = set()
            for row,b in constraints:
                linear = tuple(signs*(po_dot(row,col)-d*y)
                               for col,y in zip(zip(*numer),b))
                if any(linear):
                    cuts.add(linear)
            maps.add((numer,d,tuple(sorted(cuts))))
        candidates.append(maps)
    solutions = set()
    forced = [] if kind == 'R' else [(1,)*m+(-1,)]
    for chart in product(*candidates):
        cuts = sorted(set().union(*(set(c) for _,_,c in chart)))
        for active in combinations(cuts,m-len(forced)):
            A = [r[:-1] for r in forced+list(active)]
            d = bl_det(A)
            if not d:
                continue
            b = [-r[-1] for r in forced+list(active)]
            s = tuple(bl_det([row[:i]+(a,)+row[i+1:] for row,a in zip(A,b)])
                      for i in indices)+(d,)
            if any(d*po_dot(s,c) < 0 for c in cuts):
                continue
            point = tuple(F(po_dot(s,row),d*den) for num,den,_ in chart for row in num)
            solutions.add(point)
    return solutions


def ex_mixed_forest(D):
    n = len(D)
    fam = mx_family(mx_ball(D,1))
    assert fam
    for mask in range(1 << n):
        U = [i for i in range(n) if mask >> i & 1]
        parts = list(range(n))
        forest = True
        for i in U:
            for j in D[i]:
                a,b = parts[i],parts[j]
                if a == b:
                    forest = False
                parts = [a if x == b else x for x in parts]
        assert forest == any(all(alpha[i] == len(D[i]) for i in U) for alpha in fam)
    return 1 << n


def ex_inverse(n, q):
    """Nonfree controls only. Compare the simplex with active score vertices."""
    M = po_matrix(po_interval(n,1),q)
    C = [tuple(w-1 for w in row) for row in M]
    det = bl_det(C)
    B = [[F((-1)**(i+j)*bl_det([row[:i]+row[i+1:]
                                 for k,row in enumerate(C) if k != j]),det)
          for j in range(n)] for i in range(n)]
    sums = list(map(sum,zip(*B)))
    Z = [tuple(b/s for b in col) for col,s in zip(zip(*B),sums)]
    V = po_vertices(M,'K')
    assert {tuple(F(z,x[-1]) for z in x[:-1]) for x in V} == set(Z)
    assert not po_vertices(M,'Q')
    for i,x in enumerate(Z):
        assert bl_mv(M,x) == tuple(1+int(j == i)/sums[i] for j in range(n))
    assert po_F(abs(bl_det([x[:-1] for x in V])),prod(x[-1] for x in V)) == (
        F(1,abs(det))/prod(sums))
    assert sum(sums) == F(n,q+1-n)
    cover = tuple(F(sum(row),1+sum(sums)) for row in B)
    den = bl_lcm(*(x.denominator for x in cover))
    assert bl_mv(M,cover) == (1,)*n and sum(cover) < 1
    assert bl_gcd(den,q) == 1 and den > n*(den % q)
    assert all(int(x*den) % q == den % q for x in cover)


def check_extra():
    tests = forest = 0
    for q,d in ((2,1),(3,1),(2,2)):
        G = mx_interval(q,d)
        for child in ([set(),set()],[{1},set()]):
            H = [child]+[[set()]]*(len(G)-1)
            M = po_matrix(po_subst(G,H),q)
            for kind in ('Q','K','R'):
                actual = po_vertices(M,kind)
                direct = {tuple(F(z,x[-1]) for z in x[:-1]) for x in actual}
                assert direct == ex_charts(G,H,q,kind)
                tests += 1
            # For every block law, the column mixture decomposes by blocks.
            blocks = [(0,1)]+[(j+1,) for j in range(1,len(G))]
            x = tuple(range(1,len(M)+1))
            scores = bl_mv(M,x)
            s = [sum(x[j] for j in block) for block in blocks]
            for i,block in enumerate(blocks):
                inside = bl_mv(po_matrix(H[i],q),[x[j] for j in block])
                assert [scores[j] for j in block] == [
                    a+q*sum(s[j] for j in G[i]) for a in inside]
    for q,d in ((2,1),(3,1),(4,1),(2,2),(3,2),(2,3)):
        D = mx_interval(q,d)
        forest += ex_mixed_forest(D)
        n = len(D)
        T = [{(r+j*d)%n for j in range(q)} for r in range(n)]
        for A,B in ((T,D),(D,T)):
            assert all(Counter(v for u in A[i] for v in B[u]) ==
                       Counter(set(range(n))-{i}) for i in range(n))
        for i in range(n):
            assert T[i] <= mx_ball(D,q-1)[i]
    for q in range(2,7):
        ex_inverse(q,q)
        # A half at each vertex is legal for every directed flag of a cycle.
        D = mx_interval(q,1)
        assert all(not (D[i] & D[j]) for i in range(q+1) for j in D[i])
        assert sum(1 for _ in D) > 2
    print("Cross-checks | total-mass charts", tests, "| star subsets", forest,
          "| nonfree simplex controls",5)



def check_scales():
    # Componentwise shifts, incoming simplices
    # and both sides of the blocking identity with rational capacities.
    for q in range(2, 7):
        D = mx_interval(q,2)
        n = len(D)
        x = tuple(1 + (i*i+3*i) % 7 for i in range(n))
        f = tuple((7*i+3) % 11 - 4 for i in range(n))
        for r in (1,q):
            forward = mx_ball(D,r)
            incoming = [{i for i in range(n) if j in forward[i]} for j in range(n)]
            support = sum(x[j]*(max(f[i] for i in incoming[j])-f[j]) for j in range(n))
            coarea = 0
            for t in range(min(f)+1,max(f)+1):
                S = {i for i in range(n) if f[i] >= t}
                boundary = set().union(*(forward[i] for i in S))-S
                coarea += sum(x[i] for i in boundary)
            assert coarea == support
        M = po_matrix(D,q)
        # A positive row mixture gives the lower bound, and a scaled uniform
        # cover and the same packing certify equality in both formulas.
        c = tuple(F(t,n) for t in bl_mv(bl_t(M),x))
        p = tuple(F(t,sum(x)) for t in x)
        beta = sum(c)/n
        assert beta == F(sum(x),n)
        assert all(y*beta == a for y,a in zip(bl_mv(bl_t(M),p),c))
        assert beta * max(y/a for y,a in zip(bl_mv(bl_t(M),p),c)) == 1
        # The cyclic path section, checked by all tight subsystems.
        m = q+2
        A = tuple(tuple(int(i != j) for j in range(m)) for i in range(m))
        vertices = bl_vertices(A,(1,)*m,False)
        expected = {tuple(int(i == j) for i in range(m)) for j in range(m)}
        expected.update({(0,)*m,(F(1,m-1),)*m})
        assert vertices == expected
        def count(t):
            return sum(comb(s-m*max(s-t,0)+m-1,m-1)
                       for s in range(m*t//(m-1)+1))
        for t in range(4):
            assert count(t) == sum(sum(x)-min(x) <= t
                                   for x in product(range(t+1),repeat=m))
        volume = F(sum((-1)**(m-j)*comb(m,j)*count(j*(m-1))
                       for j in range(m+1)),(m-1)**m)
        assert volume == F(m,m-1)
    print("Boundary and width-length | 5 laws, 10 ball systems, 5 path sections")


if __name__ == "__main__":
    check_poly()
    check_blocking()
    check_tropical()
    check_mixed()
    check_extra()
    check_scales()
    print("PASS: exact finite checks only")
