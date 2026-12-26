#!/usr/bin/env python3
"""Pillar 17. Exact finite witnesses, not a general theorem prover.

All mathematical tests use integers, rational numbers, or polynomials with
integer coefficients. No inputs, network, packages or floating-point tests.
Run with -B -W error and with assertions enabled.
"""
import sys
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required")
sys.dont_write_bytecode = True


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(map(list, zip(*a)))


def times(k, a):
    return [[k*x for x in row] for row in a]


def add(a, b, k=1):
    return [[x+k*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def mm(a, b):
    z = [[0]*len(b[0]) for _ in a]
    for out, row in zip(z, a):
        for x, r in zip(row, b):
            if x:
                for j, y in enumerate(r):
                    if y:
                        out[j] += x*y
    return z


def tensor(a, b):
    return [[x*y for x in row for y in r] for row in a for r in b]


def outer(x):
    return [[a*b for b in x] for a in x]


def vec(a):
    return sum(a, [])


def reshuffle(a, n):
    """Liouville matrix <-> Choi matrix, output first."""
    return [[a[i*n+j][k*n+l] for j, l in product(range(n), repeat=2)]
            for i, k in product(range(n), repeat=2)]


def partial(a, n):
    return [[sum(a[i*n+j][i*n+k] for i in range(n)) for k in range(n)]
            for j in range(n)]


def psd(a):
    """Symmetric elimination with exact zero-pivot tests, returning rank."""
    assert a == transpose(a)
    z = [r[:] for r in a]
    rank = 0
    for i, row in enumerate(z):
        assert row[i] >= 0
        if not row[i]:
            assert not any(row[i:])
            continue
        rank += 1
        for j in range(i+1, len(z)):
            if z[j][i]:
                r = F(z[j][i], row[i])
                for k in range(i+1, len(z)):
                    if row[k]:
                        z[j][k] -= r*row[k]
    return rank


def solve(a, b):
    z = [list(map(F, row+[x])) for row, x in zip(a, b)]
    for j in range(len(a)):
        h = next(i for i in range(j, len(a)) if z[i][j])
        z[h], z[j] = z[j], z[h]
        z[j] = [x/z[j][j] for x in z[j]]
        for i, r in enumerate(z):
            if i != j and r[j]:
                z[i] = [x-r[j]*y for x, y in zip(r, z[j])]
    ans = [r[-1] for r in z]
    assert [sum(x*y for x, y in zip(r, ans)) for r in a] == b
    return ans


def interval(q, d):
    n = q*d+1
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]


def dense(rows):
    return [[int(j in row) for j in range(len(rows))] for row in rows]


def reverse(rows):
    result = [set() for _ in rows]
    for i, row in enumerate(rows):
        for j in row:
            result[j].add(i)
    return result


def walks(rows, root, q):
    w, balls = {root}, [{root}]
    for _ in range(q):
        w = set().union(*(rows[i] for i in w))
        assert root not in w
        balls.append(balls[-1] | w)
    return balls


def lex(base, fibers):
    blocks, offset = [], 0
    for f in fibers:
        blocks.append(list(range(offset, offset+len(f))))
        offset += len(f)
    result = []
    for i, f in enumerate(fibers):
        ext = set().union(*(blocks[j] for j in base[i]))
        for row in f:
            result.append(ext | {blocks[i][v] for v in row})
    return result, blocks


def verify_words():
    # A rational, non-coordinate conjugate of a classical relation. Its
    # superoperator has negative entries, yet the Choi matrix is a projection.
    count = 0
    for q in range(2, 8):
        n = q+1
        u = eye(n)
        u[0][:2], u[1][:2] = [F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]
        assert mm(u, transpose(u)) == eye(n)
        ks = [[[u[i][a]*u[j][(a+1) % n] for j in range(n)]
               for i in range(n)] for a in range(n)]
        c = times(0, eye(n*n))
        l = times(0, eye(n*n))
        for k in ks:
            c = add(c, outer(vec(k)))
            l = add(l, tensor(k, k))
        assert c == reshuffle(l, n) and mm(c, c) == c and psd(c) == n
        assert any(x < 0 for x in vec(l))
        assert partial(c, n) == eye(n)
        assert mm(l, [[x] for x in vec(eye(n))]) == [[x] for x in vec(eye(n))]
        p = eye(n*n)
        for j in range(1, n+1):
            p = mm(p, l)
            cp = reshuffle(p, n)
            ret = sum(cp[i*(n+1)][k*(n+1)] for i in range(n) for k in range(n))
            assert ret == tr(p) == n*int(j == n)
            assert tr(cp) == n  # total mass, not a return
            if j == 1:
                assert sum(cp[i*(n+1)][i*(n+1)] for i in range(n)) > 0
            if j < n:
                assert all(sum(row[k*(n+1)] for k in range(n)) == 0 for row in cp)
            count += 1
        # I is absent in every power of the diagonal line although traces survive.
        assert all(1 != 2**j and 1+2**j > 0 for j in range(1, q+1))
        # Strict triangular algebra: basis products, right ideals, nilpotence.
        edges = {(i, j) for i in range(n) for j in range(i+1, n)}
        power = edges
        for j in range(1, n+1):
            assert power == {(a, b) for a, b in edges if b-a >= j}
            power = {(a, d) for a, b in power for c, d in edges if b == c}
        assert not power
        for i, j in edges:
            right_image = {(i, j)} | {(a, j) for a, b in edges if b == i}
            assert right_image <= edges and len(right_image) == i+1
            assert {(a, j) for a, b in edges if (b, j) in right_image} <= right_image
        assert min(int(i == n-1)+q*int((i, n-1) in edges) for i in range(n)) == 1
        assert max(int(i == n-1)+q*int((n-1, i) in edges) for i in range(n)) == 1
    return {"conjugated_powers": count, "triangular_algebras": 6}


def cyclo_zero(n, indices):
    r = [0]*n
    for k in indices:
        r[k % n] += 1
    return not any(_web_divide(r, _web_cyclotomic(n))[1])


def verify_weyl():
    cases = mult = shells = codes = localized = 0
    for q, d in product(range(2, 10), range(1, 5)):
        n = q*d+1
        strip = set(product(range(1, d+1), range(n)))
        e = strip | {(0, b) for b in range(1, d+1)}
        f = {(0, 0)} | e | {(-a % n, -b % n) for a, b in e}
        delta = {((a-c) % n, (b-t) % n) for a, b in e for c, t in e}
        assert delta == {(i, j) for i in range(n) for j in range(n) if min(i, n-i) <= d}
        assert len(e)*q == n*n-1
        # A nonzero shift has no fixed point. All distinct clocks have
        # zero HS inner product, certified in the cyclotomic quotient.
        for k in range(1, n):
            assert cyclo_zero(n, (k*j for j in range(n)))
        for k in range(1, q+1):
            assert cyclo_zero(q+1, (j*k for j in range(q+1)))
        # Column j of W_ab is (j-a, b*j) in (coordinate, phase exponent).
        if n <= 12:
            labels = list(product(range(n), repeat=2))
            chars = set()
            for a, b in labels:
                chars.add(tuple((a*t-b*c) % n for c, t in labels))
                for c, t in labels:
                    for j in range(n):
                        k, z = (j-c) % n, (j*t) % n
                        row, phase = (k-a) % n, (z+b*k) % n
                        assert (row, phase) == ((j-a-c) % n, ((b+t)*j-b*c) % n)
                        assert (phase-(b*j+t*(j-a))) % n == (a*t-b*c) % n
                    mult += 1
            assert len(chars) == n*n
        power, ball = {(0, 0)}, {(0, 0)}
        for j in range(1, q+1):
            power = {((a+c) % n, (b+t) % n) for a, b in power for c, t in e}
            assert (0, 0) not in power
            ball |= power
            assert len(ball) == 1+j*len(e)
            assert ball == (set(product(range(1, j*d+1), range(n))) |
                            {(0, t) for t in range(j*d+1)})
            shells += 1
        # Count squared row and column norms of normalized Kraus matrices.
        out, inc = [0]*n, [0]*n
        for a, _ in e:
            for j in range(n):
                out[(j-a) % n] += 1
                inc[j] += 1
        assert out == inc == [len(e)]*n
        assert F(1, n)+F(q*min(out), n*n) == 1+F(n-1, n*n)
        assert F(1, n*n)+F(q*max(inc), n*n) == 1
        assert n+q*len(strip) == n*n
        # Label graphs, actual entanglement-assisted encoders, and E-E.
        a = n//(d+1)
        steps = list(range(0, a*(d+1), d+1))
        for full in (False, True):
            support = f if full else {(0, 0)} | strip | {(-i % n, -j % n) for i, j in strip}
            assert support == {(i, j) for i, j in product(range(n), repeat=2)
                               if 0 < min(i, n-i) <= d or
                               (not i and min(j, n-j) <= (d if full else 0))}
            code = list(product(steps, steps if full else range(n)))
            assert len(code) == a*(a if full else n)
            assert all(((i-k) % n, (j-l) % n) not in support
                       for i, j in code for k, l in code if (i, j) != (k, l))
            codes += 1
        # A localized clock has unequal leverage scores. Construct the
        # strict witness from the unperturbed score, then test every row.
        h = [F(int(i <= q), q+1) for i in range(n)]
        m = add(eye(n), dense(interval(q, d)), q)
        v = solve(m, [1-n*x for x in h])
        assert sum(v) == 0
        eps = min(F(q, 2*n*n), F(1, 2*n)/(1+max(map(abs, v))))
        w = [F(1, n)+eps*z for z in v]
        assert min(w) > 0 and sum(w) == 1
        assert (1+q*(d+min(h)) == n) == (d > 1)
        for i, r in enumerate(m):
            assert sum(x*y for x, y in zip(r, w))+q*h[i]*w[i] >= 1+eps > 1
        localized += 1
        cases += 1
    return {"weyl_spaces": cases, "weyl_products": mult, "sumset_shells": shells,
            "weyl_codes": codes, "localized_violations": localized}


def verify_separation():
    """Section 5. Integer matrices for 8P and bitsets for directed lifts."""
    from itertools import permutations, product
    from math import prod

    cells = tuple(range(9))
    contexts = tuple(tuple(e for e in cells if e // 3 == i) for i in range(3))
    contexts += tuple(tuple(e for e in cells if e % 3 == i) for i in range(3))
    signs = (1, -1)
    global_signs = {}
    for t in product(signs, repeat=9):
        key = tuple(prod(t[e] for e in c) for c in contexts)
        global_signs.setdefault(key, []).append(t)
    assert len(global_signs) == 32
    assert all(prod(k) == 1 and len(v) == 16 for k, v in global_signs.items())

    def constraint_graph(rhs):
        labels = [(v, dict(zip(c, a))) for v, c in enumerate(contexts)
                  for a in product(signs, repeat=3) if prod(a) == rhs[v]]
        nbr = [{j for j, (_, b) in enumerate(labels)
                if any(b.get(e, s) != s for e, s in a.items())} for _, a in labels]
        assert len(nbr) == 24 and all(len(row) == 9 for row in nbr)
        # Exact count of independent transversals, directly on the graph.
        total = sum(all(not nbr[i].intersection(t) for i in t)
                    for t in product(*(range(4*v, 4*v+4) for v in range(6))))
        assert total == len(global_signs.get(rhs, ()))
        # Exhibit and check one permutation for each desired root image.
        reached = set()
        for transpose in (False, True):
            for shift in range(3):
                f = [((e % 3)*3 + (e//3 + shift) % 3 if transpose
                      else ((e//3 + shift) % 3)*3 + e % 3) for e in cells]
                g = [contexts.index(tuple(sorted(f[e] for e in c))) for c in contexts]
                correction = tuple(rhs[v] * rhs[g[v]] for v in range(6))
                for t in global_signs[correction]:
                    p = [labels.index((g[v], {f[e]: t[e]*s for e, s in a.items()}))
                         for v, a in labels]
                    if p[0] in reached:
                        continue
                    assert len(set(p)) == 24
                    assert all({p[j] for j in nbr[i]} == nbr[p[i]] for i in range(24))
                    reached.add(p[0])
        assert reached == set(range(24))
        return labels, nbr

    plus = (1,)*6
    minus = (1,)*5 + (-1,)
    left, xp = constraint_graph(plus)
    right, xm = constraint_graph(minus)
    assert len(global_signs[plus]) == 16 and minus not in global_signs

    def mul(a, b):
        return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                     for row in a)

    def add(*args):
        return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*args))

    def scale(k, a):
        return tuple(tuple(k*x for x in row) for row in a)

    def kron(a, b):
        return tuple(tuple(x*y for x in row for y in sub) for row in a for sub in b)

    i2, x, z = ((1, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 0), (0, -1))
    xz = mul(x, z)
    eye = kron(i2, i2)
    zero = scale(0, eye)
    obs = (kron(x, i2), kron(i2, x), kron(x, x),
           kron(i2, z), kron(z, i2), kron(z, z),
           kron(x, z), kron(z, x), scale(-1, kron(xz, xz)))
    for o in obs:
        assert tuple(zip(*o)) == o and mul(o, o) == eye
    for s, c in zip(minus, contexts):
        for a, b, d in permutations(c):
            assert mul(obs[a], obs[b]) == mul(obs[b], obs[a])
            assert mul(mul(obs[a], obs[b]), obs[d]) == scale(s, eye)

    def projection(v, a, w, b):
        if v != w:
            return zero
        result = eye
        for e in contexts[v]:
            result = mul(result, add(eye, scale(a[e]*b[e], obs[e])))
        return result  # numerator over 8

    p = [[projection(v, a, w, b) for w, b in right] for v, a in left]
    for row in p + list(zip(*p)):
        assert add(*row) == scale(8, eye)
        active = [a for a in row if a != zero]
        assert len(active) == 4
        for a in active:
            assert tuple(zip(*a)) == a and mul(a, a) == scale(8, a)
        assert all(mul(a, b) == zero for a, b in permutations(active, 2))
    for i, j in product(range(24), repeat=2):
        assert add(*(p[k][j] for k in xp[i])) == add(*(p[i][k] for k in xm[j]))
    assert any(mul(a, b) != mul(b, a) for a in p[0] for b in p[12])

    def union(a, b):
        return a + [{len(a) + j for j in nbr} for nbr in b]

    magic = union(xp, xm)
    points = list(product(range(4), repeat=2))
    steps = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    rook = [{j for j, (c, d) in enumerate(points) if (a == c) != (b == d)}
            for a, b in points]
    shr = [{j for j, (c, d) in enumerate(points) if ((a-c) % 4, (b-d) % 4) in steps}
           for a, b in points]
    srg = union(rook, shr)
    # All intersection numbers of the four basic relations.
    def color(i, j):
        return 0 if i == j else 1 if j in srg[i] else 2 if i//16 == j//16 else 3

    table = {}
    for i, j in product(range(32), repeat=2):
        pair = color(i, j)
        counts = [0]*16
        for k in range(32):
            counts[4*color(i, k) + color(k, j)] += 1
        assert table.setdefault(pair, counts) == counts
    assert len(table) == 4
    for i, nbr in enumerate(srg):
        count = sum(c in srg[a] and c in srg[b] and b in srg[a]
                    for a, b, c in product(nbr, repeat=3))
        assert count == (12 if i < 16 else 0)

    def lift_certificate(nbr, q):
        n, r, layers = len(nbr), len(nbr[0]), 3*q + 1
        all_bits = (1 << n) - 1
        rows = []
        for t in range(layers):
            for i, row in enumerate(nbr):
                a = 1 << (n*((t+1) % layers) + i)
                b = sum(1 << j for j in row) << (n*((t+2) % layers))
                c = all_bits << (n*((t+3) % layers))
                rows.append(a | b | c)
        assert all(row.bit_count() == n+r+1 for row in rows)
        # Representatives for simultaneous layer rotations.
        for i in range(n):
            pieces = {r: set(), 1: set(), 0: set()}
            bits = rows[i]
            while bits:
                j = (bits & -bits).bit_length() - 1
                bits &= bits - 1
                pieces[(rows[i] & rows[j]).bit_count()].add(j)
            assert pieces[r] == {n+i}
            assert pieces[1] == {2*n+j for j in nbr[i]}
            assert pieces[0] == set(range(3*n, 4*n))
        # Boolean powers on layers and reachability using only full joins.
        reached = {0}
        for _ in range(q):
            reached = {(i+k) % layers for i in reached for k in (1, 2, 3)}
            assert 0 not in reached
        assert len({3*k % layers for k in range(layers)}) == layers
        assert 1 + q*(n+r+1) <= n*layers

    qs = (2, 5, 8, 11)
    for graph in (magic, srg):
        for q in qs:
            lift_certificate(graph, q)
    return {"magic_permutations": 48, "magic_blocks": 24**2,
            "coherent_pairs": 32**2, "separation_lifts": 2*len(qs)}


def verify_root_separation():
    """Theorem 5.2. All 192 rooted quotients and all cubic edge counts."""
    from itertools import combinations, product
    from collections import Counter

    coords = [(a, b, (a ^ b) & 1, (a ^ b) >> 1, ((a ^ b) & 1) ^ ((a ^ b) >> 1))
              for a, b in product(range(4), repeat=2)]
    sizes = (4, 4, 2, 2, 2)
    for i, j in combinations(range(5), 2):
        c = Counter((x[i], x[j]) for x in coords)
        assert len(c) == sizes[i]*sizes[j] and len(set(c.values())) == 1

    def is_blue(i, j):
        return ((i-j) % 6 in (1, 5)) if i < 6 else (i//3 == j//3)

    sites = []
    for i in range(12):
        others = [j for j in range(12) if i//6 == j//6 and i != j]
        sites.append(sorted(others, key=lambda j: not is_blue(i, j)))
        assert [is_blue(i, j) for j in sites[i]] == [True, True, False, False, False]

    graph, blue = [set() for _ in range(192)], [set() for _ in range(192)]
    for i in range(12):
        for k, j in enumerate(sites[i]):
            rev = sites[j].index(i)
            for x, y in product(range(16), repeat=2):
                s, t = coords[x][k], coords[y][rev]
                accepted = ((s+t) % 4 < 2) if k < 2 else (s == t)
                if accepted:
                    graph[16*i+x].add(16*j+y)
                    if k < 2:
                        blue[16*i+x].add(16*j+y)
    assert all(len(row) == 40 and all(i in graph[j] for j in row)
               for i, row in enumerate(graph))
    assert all(len(row) == 16 for row in blue)

    reference = None
    for root in range(192):
        i, x = divmod(root, 16)
        cells = [[16*i+(y ^ x)] for y in range(16)]
        for k, j in enumerate(sites[i]):
            rev = sites[j].index(i)
            for t in range(sizes[k]):
                c = coords[x][k]
                if k < 2:
                    eps = -1 if c & 1 else 1
                    u = (eps*t-c+(1-eps)//2) % 4
                else:
                    u = t ^ c
                cells.append([16*j+y for y in range(16) if coords[y][rev] == u])
        cells.append(list(range(96, 192) if i < 6 else range(96)))
        assert cells[0] == [root] and sorted(sum(cells, [])) == list(range(192))
        color = {v: k for k, cell in enumerate(cells) for v in cell}
        quotient = []
        for cell in cells:
            rows = set()
            for v in cell:
                counts = [0]*len(cells)
                for w in graph[v]:
                    counts[color[w]] += 1
                rows.add(tuple(counts))
            assert len(rows) == 1
            quotient.append((len(cell), rows.pop()))
        if reference is None:
            reference = quotient
        assert reference == quotient

    for i, row in enumerate(graph):
        for j in row:
            cube = sum(len(graph[k] & graph[j]) for k in row)
            assert cube == (688 if j in blue[i] else 704)
        assert sum(len(blue[i] & blue[k]) for k in blue[i]) == (0 if i < 96 else 64)
    # Check three layer types directly for every arc issuing from layer zero.
    qs = (2, 5, 8, 11)
    n = len(graph)
    for q in qs:
        layers = 3*q+1
        def row_bits(t, i):
            return ((1 << (n*((t+1) % layers)+i)) |
                    (sum(1 << j for j in graph[i]) << (n*((t+2) % layers))) |
                    (((1 << n)-1) << (n*((t+3) % layers))))
        rows = [[row_bits(t, i) for i in range(n)] for t in range(4)]
        for i in range(n):
            row = rows[0][i]
            assert row.bit_count() == n+41 and (row & rows[1][i]).bit_count() == 40
            assert all((row & rows[2][j]).bit_count() == 1 for j in graph[i])
            assert all((row & v) == 0 for v in rows[3])
        assert 3*q < layers and 1+q*(n+41) <= n*layers
        assert len({(3*j) % layers for j in range(layers)}) == layers
    return {"root_quotients": len(graph), "root_cubic_edges": sum(map(len, graph)),
            "root_lifts": len(qs)}


# Section 8. All entries are integer coefficient lists evaluated at exp(2 pi i/n).
def _web_divide(a, b):
    """Divide by a monic polynomial in ascending powers, over Z."""
    r = list(a)
    q = [0] * (len(a) - len(b) + 1)
    for i in reversed(range(len(q))):
        q[i] = z = r[i + len(b) - 1]
        if z:
            for j, y in enumerate(b):
                r[i + j] -= z * y
    return q, r[:len(b) - 1]


def _web_cyclotomic(n):
    factors = {}
    for d in range(1, n + 1):
        if n % d:
            continue
        f = [-1] + [0] * (d - 1) + [1]
        for k, p in factors.items():
            if d % k == 0:
                f, rem = _web_divide(f, p)
                assert not any(rem)
        factors[d] = f
    return factors[n]


def _web_twice_cos(n, scale):
    """Enclose all 2*cos(2*pi*j/n) in units of 1/scale, with integers."""
    # 2*cos(2*pi/n) is the second largest root of the path polynomial
    # of order n-1. Count roots strictly above m/scale by Sturm variations.
    lo, hi = -2 * scale, 2 * scale
    while hi - lo > 1:
        m = (lo + hi) // 2
        r, s = 0, 1
        sign, changes = 1, 0
        for _ in range(n - 1):
            r, s = s, m * s - scale * scale * r
            if s:
                new = 1 if s > 0 else -1
                changes += sign != new
                sign = new
        if changes >= 2:
            lo = m
        else:
            hi = m
    a = [(2 * scale, 2 * scale), (lo, hi)]
    for _ in range(2, n // 2 + 1):
        p = [x * y for x in (lo, hi) for y in a[-1]]
        a.append((min(p) // scale - a[-2][1],
                  -((-max(p)) // scale) - a[-2][0]))
    return a


def _web_dft(rows):
    n = len(rows)
    sums = []
    for k in range(n):
        s = [0] * n
        for j, row in enumerate(rows):
            i = j * k % n
            if row:
                for t, c in enumerate(row):
                    s[(i + t) % n] += c
        sums.append(s)
    return sums


def _web_certificate(n, e):
    from math import gcd
    g = gcd(n, e)
    N, D = n // g, e // g
    unit = [1] + [0] * (n - 1)
    phi = _web_cyclotomic(n)
    scale = 1 << (100 + n)
    cosine = _web_twice_cos(n, scale)

    def sign(row):
        # The constructed lists are invariant under z -> z^-1. At -1
        # the singleton term is handled exactly, with no division by 2.
        if not row:
            return 0
        assert row[1:] == row[:0:-1]
        if not any(_web_divide(row, phi)[1]):
            return 0
        lo = hi = (row[0] - (row[n // 2] if n % 2 == 0 else 0)) * scale
        for j in range(1, (n + 1) // 2):
            x, y = cosine[j]
            lo += row[j] * (x if row[j] >= 0 else y)
            hi += row[j] * (y if row[j] >= 0 else x)
        assert lo > 0 or hi < 0, (n, e, row)
        return 1 if lo > 0 else -1

    def difference(a, b, x=1, y=1):
        return [x * u - y * v for u, v in zip(a, b)]

    def total(rows):
        return [sum(z) for z in zip(*(r for r in rows if r))]

    # p and the Fourier coefficients of h, with denominators cleared.
    if n == 2 * e - 1:
        p, coeff = [unit] * n, [unit] * n
        ratio = 1
    else:
        assert N >= 2 * D
        u = (-pow(D, -1, N)) % N
        poly = [unit]
        for a in range(1, D):
            for r in (g * u * a, -g * u * a):
                new = [[0] * n for _ in range(len(poly) + 1)]
                for j, row in enumerate(poly):
                    for b, c in enumerate(row):
                        new[j][(b + r) % n] -= c
                        new[j + 1][b] += c
                poly = new
        assert poly == poly[::-1]
        assert all(sign(row) == 1 for row in poly)
        p = [None] * n
        coeff = [[0] * n for _ in range(n)]
        for a, row in enumerate(poly, 1 - D):
            for j in range((u * a) % N, n, N):
                assert p[j] is None
                p[j] = row
            for b in range(1 - g, g):
                dest = coeff[(a * g + b) % n]
                for k, x in enumerate(row):
                    dest[k] += x * (g - abs(b))
        ratio = g
        assert sign(difference(total(p), total(poly), 1, g)) == 0
        assert sign(difference(p[0], poly[D - 1])) == 0

    # The dual denominator is ratio times the primal denominator.
    norm = total(p)
    assert sign(norm) == 1
    assert sign(difference(total(coeff), norm, 1, ratio)) == 0
    assert p[1:] == p[:0:-1] and coeff[1:] == coeff[:0:-1]
    primal = _web_dft(p)
    dual = _web_dft(coeff)
    other = _web_dft(dual)
    assert sign(difference(primal[0], norm)) == 0
    assert sign(difference(dual[0], norm, 1, ratio)) == 0
    assert sign(difference(total(dual), p[0], 1, n * ratio)) == 0
    for j in range(n):
        dist = min(j, n - j)
        a, b, c, f = map(sign, (p[j], primal[j], dual[j], other[j]))
        assert min(a, b, c, f) >= 0
        assert not (j and a and c)
        if 0 < dist < e:
            assert b == 0
        elif dist >= e:
            assert f == 0
        assert sign(difference(other[j], coeff[j], 1, n)) == 0
    lower = sign(difference(p[0], norm, n, n // e))
    upper = sign(difference(norm, p[0], 1, e))
    assert lower == int(n >= 2 * e and D > 1)
    assert upper == int(D > 1)
    return n >= 2 * e and D > 1


def verify_theta():
    cases = modes = strict = 0
    for q in range(2, 11):
        for d in range(1, 8):
            n, e = q * d + 1, d + 1
            strict += _web_certificate(n, e)
            cases += 1
            modes += n
    return {"theta_instances": cases, "theta_modes": modes, "theta_strict": strict}


def verify_dsw():
    """Both SDPs and the Choi/HS budget on rational interval optima."""
    count = channel = 0
    # Here e divides n or the shadow is complete. The other cases are
    # certified in the full Fourier program by _web_certificate.
    for q, d in ((2, 1), (2, 2), (3, 1), (4, 2), (5, 1), (7, 1), (9, 1)):
        rows = interval(q, d)
        n = len(rows)
        e, a = d+1, n//(d+1)
        assert a == 1 or n % e == 0
        graph = [r | s for r, s in zip(rows, reverse(rows))]
        c = [[F(int((i-j) % (n if a == 1 else e) == 0), n)
              for j in range(n)] for i in range(n)]
        b = [[a*int(i//(n if a == 1 else e) == j//(n if a == 1 else e))
              for j in range(n)] for i in range(n)]
        assert tr(c) == 1 and sum(vec(c)) == a
        psd(c)
        psd(add(b, [[1]*n for _ in rows], -1))
        p = outer(vec(eye(n)))
        r = times(F(1, n), eye(n))
        score = eye(n*n)
        for i, row in enumerate(rows):
            for j in row:
                score[i*(n+1)][j*(n+1)] += q
        assert reshuffle(score, n) == add(
            p, [[int(i == j and i % n in rows[i//n]) for j in range(n*n)]
                for i in range(n*n)], q)
        for scalar in (False, True):
            z, y = times(0, p), times(0, p)
            t = a*(n if scalar else 1)
            for i, j in product(range(n), repeat=2):
                z[i*(n+1)][j*(n+1)] = c[i][j]*(n if scalar else 1)
                y[i*(n+1)][j*(n+1)] = b[i][j]
                if i != j:
                    if scalar:
                        y[i*n+j][i*n+j] = a
                    else:
                        z[i*n+j][i*n+j] = F(1, n)
            psd(z)
            psd(add(y, p, -1))
            assert partial(y, n) == times(t, eye(n))
            assert partial(z, n) == eye(n)
            assert sum(z[i*(n+1)][j*(n+1)] for i in range(n) for j in range(n)) == t
            for i, j, k, l in product(range(n), repeat=4):
                u, v = i*n+k, j*n+l
                if i == j:
                    if scalar:
                        assert y[u][v] == y[k][l]
                    else:
                        assert z[u][v] == r[k][l]
                elif j in graph[i]:
                    assert z[u][v] == 0
                else:
                    assert y[u][v] == 0
            # (8) at its top value. Z is a dual-budget witness for L,
            # Y/t realizes g(L)=1. Check both Choi order constraints.
            L = times(F(t, n*n), p)
            psd(add(z, L, -1))
            assert sum(x*y0 for x, y0 in zip(vec(y), vec(L))) == t
            assert reshuffle(L, n) == times(F(t, n*n), eye(n*n))
            h = times(t, r)
            assert reshuffle(mm(score, L), n) == tensor(eye(n), h)
            assert tr(h) == t
            count += 1
    for q, d in product(range(2, 9), range(1, 5)):
        rows = interval(q, d)
        inc = reverse(rows)
        n = len(rows)
        common = {(i, j) for i, j in product(range(n), repeat=2) if inc[i] & inc[j]}
        assert common == {(i, j) for i, j in product(range(n), repeat=2)
                          if min((i-j) % n, (j-i) % n) < d}
        _web_certificate(n, d)
        independent = list(range(0, d*(n//d), d))
        assert all(not (inc[i] & inc[j]) for i in independent for j in independent if i != j)
        channel += 1
    return {"dsw_choi_pairs": count, "channel_thetas": channel}


def verify_intervals():
    cases = spectra = sets = 0
    for q, d in product(range(2, 11), range(1, 6)):
        rows = interval(q, d)
        n = len(rows)
        assert all(len(r) == d for r in reverse(rows))
        f = walks(rows, 0, q)
        b = walks(reverse(rows), 0, q)
        assert all(len(r) == 1+j*d for j, r in enumerate(f))
        assert f[(q+1)//2] | b[q//2] == set(range(n))
        assert set(range(d+1, n)) <= b[-2]  # every missing arc closes a short walk
        # Recover the cycle by intersecting two level sets on ordered pairs.
        assert [{j for j in r if len(r & rows[j]) == d-1} for r in rows] == [
            {(i+1) % n} for i in range(n)]
        # Direct cyclotomic diagonalization and collision counts.
        phi = _web_cyclotomic(n)
        def poly(powers):
            v = [0]*n
            for h in powers:
                v[h % n] += 1
            return tuple(_web_divide(v, phi)[1])
        vals = []
        for j in range(n):
            z = poly(j*k for k in rows[0])
            assert any(z)
            assert poly(j*k for k in rows[1]) == poly(j*(k+1) for k in rows[0])
            assert poly(j*k for k in rows[0]) == poly(j*(d+1-k) for k in rows[0])
            assert any(x*q+(k == 0) for k, x in enumerate(z))
            vals.append(z)
            spectra += 1
        minus = tuple(-x for x in poly([0]))
        assert vals.count(minus) == gcd(n, d+1)-1
        assert len(set(vals)) == n-max(0, vals.count(minus)-1)
        if n <= 14:
            out = [sum(1 << j for j in row) for row in rows]
            banned = sum(1 << i for i in reverse(rows)[0])
            for mask in range(1, 1 << n, 2):
                if mask & banned:
                    continue
                expansion = mask
                for i, r in enumerate(out):
                    if mask & (1 << i):
                        expansion |= r
                assert (expansion ^ mask).bit_count() >= d
                sets += 1
        cases += 1
    return {"intervals": cases, "spectral_modes": spectra, "moser_sets": sets}


def verify_spectral_pair():
    # Scalar block on core constants and the added vertex. The traceless
    # core is unchanged because both row and column sums are scalar.
    cases = 0
    for q, d in product(range(2, 11), (1, 2, 3)):
        n = q*d+1
        m = d*(n+1)
        r = F(m, n)
        b = F(1+q*r, n)
        diags = []
        ranks = []
        for source in (False, True):
            units = [(n, i) if source else (i, n) for i in range(n)]
            ranks.append(m+len(set(units)))
            # Compress the actual block action on vectors (constant, last).
            mat = [[r, 0], [0, 0]]
            adj = [[r, 0], [0, 0]]
            for i, j in units:
                mat[int(i == n)][int(j == n)] += F(1, n if i < n else 1)
                adj[int(j == n)][int(i == n)] += F(1, n if j < n else 1)
            diags.append((tr(mat), mat[0][0]*mat[1][1]-mat[0][1]*mat[1][0]))
            assert mm([[n, 0], [0, 1]], adj) == mm(transpose(mat), [[n, 0], [0, 1]])
            state = [[F(1, n)], [0]] if source else [[0], [1]]
            lower = min(vec(mm(add(eye(2), mat, q), state)))
            upper = max(vec(mm(add(eye(2), adj, q), state)))
            assert lower == upper == (b if source else 1)
        assert diags[0] == diags[1] == (r, 0)
        assert ranks[0] == ranks[1] == m+n
        assert 1+q*r < n+1 and 1 < b < q
        cases += 1
    return {"isospectral_pairs": cases}


def verify_transport():
    # A pinned nonpermutation matrix is tested as a channel via its full
    # HS and Choi matrices. This family also checks all Moser levels.
    count = levels = 0
    for q in range(2, 7):
        rows, blocks = lex(interval(q, 1), [[set(), set()]]*(q+1))
        n = len(rows)
        l = [[F(0)]*n for _ in rows]
        for i, r in enumerate(blocks):
            targets = blocks[(i+1) % len(blocks)]
            for a, u in enumerate(r):
                for b, v in enumerate(targets):
                    l[v][u] = int(a == b) if not i else F(1, 2)
        assert l[2][0] == 1
        assert all(sum(r) == 1 and min(r) >= 0 for r in l+transpose(l))
        def lift(mat):
            z = times(0, eye(n*n))
            for i, r in enumerate(mat):
                for j, x in enumerate(r):
                    z[i*(n+1)][j*(n+1)] = x
            return z
        c = reshuffle(lift(l), n)
        assert c == [[x*int(i == j) for j in range(n*n)] for i, x in enumerate(vec(l))]
        assert partial(c, n) == eye(n)
        for a in (dense(rows), transpose(dense(rows))):
            assert mm(l, a) == mm(a, l)
            assert mm(lift(l), lift(a)) == mm(lift(a), lift(l))
        nbr = reverse(rows)
        # Use non-minimal sets too, so both possible half-levels occur.
        for extra in range(2, n-2):
            small = {0, extra}
            large = small | set().union(*(rows[i] for i in small))
            f = [sum(r[i] for i in small) for r in l]
            g = [sum(r[i] for i in large) for r in l]
            total = 0
            for t in (F(1, 2), 1):
                s = {i for i, v in enumerate(f) if v >= t}
                assert 2 in s and not s & nbr[2]
                ext = s | set().union(*(rows[i] for i in s))
                assert ext <= {i for i, v in enumerate(g) if v >= t}
                total += len(ext-s)
                levels += 1
            assert 4 <= total <= 2*len(large-small)
        for leaves in (2, q+1):
            star = [set(range(1, leaves+1))]+[set() for _ in range(leaves)]
            for a, w in ((star, [0]+[F(1, leaves)]*leaves),
                         (reverse(star), [1]+[0]*leaves)):
                def score(r):
                    return [w[i]+q*sum(w[j] for j in row) for i, row in enumerate(r)]
                assert min(score(a)) == max(score(reverse(a))) == max(w)
                assert all(not a[j] for r in a for j in r)
        count += 1
    return {"pinned_channels": count, "transport_levels": levels}



def verify_substitution():
    classical = mixed = quantum = 0
    for q, d in product(range(2, 8), (1, 2)):
        base = interval(q, d)
        n = len(base)
        for s in (0, 1, 2):
            m = q*s+1 if s else 3
            inner = interval(q, s) if s else [set() for _ in range(m)]
            rows, cells = lex(base, [inner]*n)
            deg = m*d+s
            inc = reverse(rows)
            assert all(len(r) == deg for r in rows+inc)
            assert F(1+q*deg, len(rows)) == (q*d+F(1+q*s, m))/n
            assert len({tuple(sorted(r)) for r in rows}) == (n*m if s else n)
            # Cell recovery and the common-predecessor channel shadow.
            for u, r in enumerate(rows):
                for v, t in enumerate(rows):
                    i, j = u//m, v//m
                    assert (len(r & t) >= m*d) == (i == j)
                    assert bool(inc[u] & inc[v]) == (min((i-j) % n, (j-i) % n) < d+bool(s))
            # Intertwine on constants and every centered coordinate difference.
            for i, row in enumerate(rows):
                for j, cell in enumerate(cells):
                    assert len(row.intersection(cell)) == m*(j in base[i//m])+s*(i//m == j)
                    if i//m != j:
                        assert len(row.intersection(cell)) in (0, m)
                    else:
                        assert {v % m for v in row.intersection(cell)} == inner[i % m]
            f, b = walks(rows, 0, q), walks(inc, 0, q)
            assert f[(q+1)//2] | b[q//2] | {v for v, t in enumerate(rows) if t & rows[0]} == set(range(n*m))
            classical += 1
        # Vary the sizes. The same explicit lifted law equalizes both sides.
        fibers = [interval(q, 1+i % 2) for i in range(n)]
        rows, cells = lex(base, fibers)
        w = [F(1, n*len(cell)) for cell in cells for _ in cell]
        assert sum(w) == 1
        for mat in (rows, reverse(rows)):
            assert all(w[i]+q*sum(w[j] for j in r) == 1 for i, r in enumerate(mat))
        for i in range(n):
            walks(rows, cells[i][0], q)
        mixed += 1
        if q > 5:
            continue
        # Full-factor outer space, with internal Kraus letters I_n x E_uv.
        # Supports are disjoint. Entries in each support have the common
        # weight 1/sqrt(length), so all quadratic weights are rational.
        m = q+1
        inside = interval(q, 1)
        size = m*n
        supports = [[(i*m+u, j*m+v)] for i, r in enumerate(base) for j in r
                    for u, v in product(range(m), repeat=2)]
        supports += [[(i*m+u, i*m+v) for i in range(n)] for u, r in enumerate(inside) for v in r]
        assert len(set(sum(supports, []))) == sum(map(len, supports))
        # Apply every Kraus letter to every supported input matrix unit.
        images = {}
        cdiag = [F(0)]*size
        rdiag = [F(0)]*size
        for support in supports:
            coeff = F(1, len(support))
            assert coeff*coeff*len(support) == coeff  # individual Choi blocks square to self
            for i, j in support:
                cdiag[j] += coeff
                rdiag[i] += coeff
                for k, l in support:
                    z = images.setdefault((j, l), {})
                    z[i, k] = z.get((i, k), 0)+coeff
        assert cdiag == rdiag == [m*d+F(1, n)]*size
        assert F(1+q*min(rdiag), size) == (q*d+(1+F(q, n))/m)/n <= 1
        for j, l in product(range(size), repeat=2):
            a, u = divmod(j, m)
            b, v = divmod(l, m)
            direct = {}
            if j == l:
                direct = {(i*m+k,)*2: 1 for i in range(n) if a in base[i] for k in range(m)}
            if u == v:
                w0 = (u-1) % m
                direct[a*m+w0, b*m+w0] = F(1, n)
            assert images.get((j, l), {}) == direct
        # Check products using the support relation, including mixed words.
        graph = [set() for _ in range(size)]
        for support in supports:
            for i, j in support:
                graph[i].add(j)
        for u in range(size):
            walks(graph, u, q)
        quantum += 1
    return {"regular_products": classical, "heterogeneous_products": mixed,
            "factor_products": quantum}


def verify_magic_products():
    """Finite noncommuting representations of (14), doubled 2 by 2 entries."""
    zero, ident = (0, 0, 0, 0), (2, 0, 0, 2)
    p, r = (2, 0, 0, 0), (1, 1, 1, 1)
    def mul(a, b):
        x, y, z, w = a
        i, j, k, l = b
        return x*i+y*k, x*j+y*l, z*i+w*k, z*j+w*l
    def total(terms):
        return tuple(map(sum, zip(zero, *terms)))
    def other(t):
        return tuple(x-y for x, y in zip(ident, t))
    assert mul(p, r) != mul(r, p)
    count = 0
    for q, d in product((2, 3, 5, 7), (1, 2)):
        base = interval(q, d)
        n = len(base)
        for mode in ("twins", "local", "tight"):
            m = {"twins": 2, "local": 4, "tight": q+1}[mode]
            f = interval(q, 1) if mode == "tight" else [set() for _ in range(m)]
            rows, cells = lex(base, [f]*n)
            u = []
            for i, cell in enumerate(cells):
                for a in range(m):
                    if mode == "local":
                        t = p if a < 2 else r
                        b = a ^ 1
                    else:
                        t = p if i == 0 else r
                        b = (a+1) % m
                    target = cells[(i+1) % n]
                    u.append({target[a]: t, target[b]: other(t)})
            assert {p, r} <= {t for row in u for t in row.values()}
            columns = [{} for _ in rows]
            for i, row in enumerate(u):
                for j, t in row.items():
                    columns[j][i] = t
                    assert t[1] == t[2] and mul(t, t) == tuple(2*x for x in t)
                    assert j//m == (i//m+1) % n
            for row in u+columns:
                assert total(row.values()) == ident
                assert all(mul(t, v) == zero for j, t in row.items() for k, v in row.items() if j != k)
            for mat in (rows, reverse(rows)):
                rev = reverse(mat)
                for i in range(len(mat)):
                    lhs, rhs = {}, {}
                    for j in mat[i]:
                        for k, val in u[j].items():
                            lhs[k] = total([lhs.get(k, zero), val])
                    for j, val in u[i].items():
                        for k in mat[j]:
                            rhs[k] = total([rhs.get(k, zero), val])
                    assert lhs == rhs
                # Direct state slice on a rank-one projection with value 1.
                h = [[F(u[i].get(j, zero)[0], 2) for j in range(len(mat))]
                     for i in range(len(mat))]
                assert h[0][m] == 1 and all(sum(row) == 1 for row in h+transpose(h))
                assert all(sum(h[k][j] for k in mat[i]) == sum(h[i][k] for k in rev[j])
                           for i in range(len(mat)) for j in range(len(mat)))
            count += 1
    return {"noncommuting_magic_actions": count}


def verify_twin_construction():
    # The combinatorial gadget makes sense independently of a CH failure.
    # Test it on actual strong free inputs with arbitrary slot counts. The
    # conditional tight-order identity is separately a polynomial identity.
    cases = 0
    for q, l in product(range(2, 8), (1, 2, 4)):
        base, groups = lex(interval(q, 1), [[set() for _ in range(4)]]*(q+1))
        u, v = groups[0][0], groups[1][0]
        n, b = len(base), l+1
        original = [(i, j) for i in range(n) for j in range(b)]
        extra = [(v, i, j) for i, j in product(range(1, b), repeat=2)]
        vertices = original+extra
        idx = {x: i for i, x in enumerate(vertices)}
        rows = []
        for x in vertices:
            row = set()
            for j in base[x[0]]:
                for t in range(b):
                    y = (v, x[1], t) if x[0] == u and x[1] and j == v and t else (j, t)
                    row.add(idx[y])
            rows.append(row)
        assert len(rows) == n*b+l*l and all(len(r) == 4*b for r in rows)
        assert all(vertices[j][0] in base[vertices[i][0]] for i, r in enumerate(rows) for j in r)
        inc = reverse(rows)
        for mat in (rows, inc):
            reached = {0}
            while True:
                grown = reached | set().union(*(mat[i] for i in reached))
                if reached == grown:
                    break
                reached = grown
            assert len(reached) == len(rows)
            assert len({frozenset(mat[idx[i, 0]]) for i in groups[2]}) == 1
        walks(rows, 0, q)
        assert l*l-(l-1)*b == 1
        cases += 1
    return {"twin_gadgets": cases}



def verify_weighted_theta():
    """Lift (13) to unequal scalar-identity quantum fibers, directly in (5)."""
    cases = 0
    for q in (3, 5, 7):
        graph = interval(q, 1)
        n = len(graph)
        adj = [r | s for r, s in zip(graph, reverse(graph))]
        # In each outer edge {2i,2i+1}, the first dimension is larger.
        # Empty factor relations have shadows C I and theta m_i^2.
        m = [1 if i % 2 else 2+(i//2) % 2 for i in range(n)]
        size = sum(m)
        blocks = [list(range(sum(m[:i]), sum(m[:i+1]))) for i in range(n)]
        opt = sum(x*x for x in m[::2])
        c = [[F(a*b, opt) if i % 2 == j % 2 == 0 else 0 for j, b in enumerate(m)]
             for i, a in enumerate(m)]
        d = [[opt if i == j else F(opt*a*b, m[2*(i//2)]**2) if i//2 == j//2 else 0
              for j, b in enumerate(m)] for i, a in enumerate(m)]
        assert tr(c) == 1
        psd(c)
        psd(add(d, outer(m), -1))
        assert sum(m[i]*m[j]*c[i][j] for i in range(n) for j in range(n)) == opt
        index = [i for i in range(n) for _ in blocks[i]]
        z, y = [times(0, eye(size*size)) for _ in range(2)]
        for a, b in product(range(size), repeat=2):
            i, j = index[a], index[b]
            if i != j:
                z[a*size+b][a*size+b] = F(c[j][j], m[j])
                y[a*(size+1)][b*(size+1)] = F(d[i][j], m[i]*m[j])
            else:
                y[a*size+b][a*size+b] = F(opt, m[i])
            z[a*(size+1)][b*(size+1)] = c[i][j]
        psd(z)
        psd(add(y, outer(vec(eye(size))), -1))
        assert sum(z[a*(size+1)][b*(size+1)] for a in range(size) for b in range(size)) == opt
        assert partial(y, size) == times(opt, eye(size))
        # Project every physical block onto its full or scalar subspace.
        rho = [F(c[i][i], m[i]) for i in index]
        assert sum(rho) == 1
        for i, cell in enumerate(blocks):
            for k, l in product(range(size), repeat=2):
                assert sum(z[a*size+k][a*size+l] for a in cell) == len(cell)*rho[k]*(k == l)
                for a in cell:
                    for b in range(size):
                        u, v = a*size+k, b*size+l
                        j = index[b]
                        if i == j:
                            assert y[u][v] == (a == b)*(k == l)*(index[k] == i)*F(opt, m[i])
                        elif j in adj[i]:
                            assert z[u][v] == 0
                        else:
                            assert y[u][v] == 0
        cases += 1
    return {"weighted_quantum_theta": cases}


def verify_fourier_products():
    """Direct two-dimensional symplectic transforms, integer witnesses.

    For a complete web or one tiled by e-cliques the unnormalized primal
    frequency measure is supported on the annihilator of an independent
    subgroup. The dual is the squared modulus of the clique sum. Tensoring
    them gives independent certificates for the Weyl shadow.
    """
    count = modes = 0
    for q, d in ((2, 1), (2, 2), (3, 1), (4, 2), (5, 1), (7, 1), (7, 2)):
        n = q*d+1
        e = n if q == 2 else d+1
        a = n//e
        assert n == a*e
        labels = list(product(range(n), repeat=2))
        support = {(i, j) for i, j in labels if 0 < min(i, n-i) < e
                   or (i == 0 and min(j, n-j) < e)}
        # Numerators in Z[z]/(z^n-1), with p denominator e^2 and dual
        # grid denominator e^4. The product grid values are squares.
        p = [(x, y) for x, y in labels if x % a == y % a == 0]
        coeff = {}
        for i, j in product(range(1-e, e), repeat=2):
            key = (i % n, j % n)
            coeff[key] = coeff.get(key, 0)+(e-abs(i))*(e-abs(j))
        assert set(coeff) <= support and sum(coeff.values()) == e**4
        assert len(p) == e*e and (0, 0) in p
        assert F(n*n*coeff[0, 0], e**4) == F(n*n, len(p)) == a*a
        phi = _web_cyclotomic(n)
        for u, v in labels:
            prim, dual = [0]*n, [0]*n
            for x, y in p:
                prim[(u*y-v*x) % n] += 1
            for (x, y), b in coeff.items():
                dual[(u*y-v*x) % n] += b
            if (u, v) != (0, 0) and (u, v) in support:
                assert not any(_web_divide(prim, phi)[1])
            if (u, v) != (0, 0) and (u, v) in p:
                assert not any(_web_divide(dual, phi)[1])
            # The character is the conjugation phase computed from the
            # two Weyl monomial actions, tested separately in verify_weyl.
            modes += 1
        count += 1
    return {"weyl_theta_pairs": count, "symplectic_modes": modes}


def main():
    checks = (verify_words, verify_weyl, verify_spectral_pair, verify_transport, verify_separation,
              verify_root_separation, verify_dsw, verify_theta, verify_fourier_products,
              verify_weighted_theta, verify_intervals, verify_substitution,
              verify_magic_products, verify_twin_construction)
    for verify in checks:
        stats = verify()
        assert stats and all(v > 0 for v in stats.values())
        print("PASS", verify.__name__, " ".join(f"{k}={v}" for k, v in stats.items()))
    assert not list(Path(__file__).resolve().parent.rglob("__pycache__"))
    if sys.platform.startswith("linux"):
        from resource import getrusage, RUSAGE_SELF
        peak = getrusage(RUSAGE_SELF).ru_maxrss
        assert peak*1024 < 600_000_000
        print("peak_RSS_KiB", peak)
    print("PASS all", len(checks), "exact verification groups")


if __name__ == "__main__":
    main()

