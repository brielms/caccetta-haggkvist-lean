#!/usr/bin/env python3
"""Exact finite audit for DATG 85. Run with -u -B -W error."""
import ast
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def tr(A):
    return list(map(list, zip(*A)))


def mm(A, B):
    cols = tr(B)
    out = []
    for row in A:
        terms = [(i, x) for i, x in enumerate(row) if x]
        out.append([sum(x * y[i] for i, x in terms) for y in cols])
    return out


def mv(A, v):
    return [sum(a * x for a, x in zip(row, v) if a) for row in A]


def lin(A, B, t=1):
    return [[a+t*b for a, b in zip(r, s)] for r, s in zip(A, B)]


def scale(A, t):
    return [[x*t for x in row] for row in A]


def mpow(A, k):
    R = eye(len(A))
    while k:
        if k & 1:
            R = mm(R, A)
        k //= 2
        if k:
            A = mm(A, A)
    return R


def det(A):
    # Fraction-free elimination for integer matrices.
    B = [list(row) for row in A]
    n, previous, sign = len(B), 1, 1
    for j in range(n - 1):
        if not B[j][j]:
            i = next((i for i in range(j+1, n) if B[i][j]), None)
            if i is None:
                return 0
            B[j], B[i] = B[i], B[j]
            sign = -sign
        pivot = B[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                B[i][k], rem = divmod(B[i][k]*pivot-B[j][k]*B[i][j], previous)
                assert rem == 0
        previous = pivot
    return sign*B[-1][-1] if n else 1


def inverse(A):
    n = len(A)
    B = [list(map(F, row+unit)) for row, unit in zip(A, eye(n))]
    for j in range(n):
        i = next(i for i in range(j, n) if B[i][j])
        B[j], B[i] = B[i], B[j]
        pivot = B[j][j]
        B[j] = [F(x, pivot) for x in B[j]]
        for i in range(n):
            if i != j and B[i][j]:
                t = B[i][j]
                B[i] = [x-t*y for x, y in zip(B[i], B[j])]
    assert [row[:n] for row in B] == eye(n)
    return [row[n:] for row in B]


def smith(A):
    n = len(A)
    old, factors = 1, []
    for size in range(1, n+1):
        parts = list(combinations(range(n), size))
        cur = 0
        for rows in parts:
            for cols in parts:
                cur = gcd(cur, det([[A[i][j] for j in cols] for i in rows]))
        v, rem = divmod(cur, old)
        assert not rem and v and (not factors or v % factors[-1] == 0)
        factors.append(v)
        old = cur
    assert prod(factors) == abs(det(A))
    return factors


def score(A, q):
    return lin(eye(len(A)), A, q)


def lift(A, q):
    return lin(scale(eye(len(A)), q*len(A)+2), A, q)


def graph(n, edges):
    A = [[0]*n for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j and not A[i][j]
        A[i][j] = 1
    return A


def interval(n, d):
    return graph(n, [(i, (i+j) % n) for i in range(n) for j in range(1, d+1)])


def join(G, children):
    ports = [(i, k) for i, H in enumerate(children) for k in range(len(H))]
    return [[children[i][a][b] if i == j else G[i][j] for j, b in ports]
            for i, a in ports]


def masks(A):
    return [sum(1 << i for i, x in enumerate(row) if x) for row in A]


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def check_graph(A, q, prime=True):
    n = len(A)
    full = (1 << n)-1
    out, inc = masks(A), masks(tr(A))
    for i in range(n):
        seen, active = 1 << i, 1 << i
        depth = 0
        while active:
            new = 0
            for j in bits(active):
                new |= out[j]
            depth += 1
            if depth <= q:
                assert not (new >> i & 1)
            active = new & ~seen
            seen |= active
        assert seen == full
    if prime:
        # Close each pair under distinguishers, using the first member as reference.
        for i in range(n):
            diff = [(out[i] ^ x) | (inc[i] ^ y) for x, y in zip(out, inc)]
            for j in range(i+1, n):
                included = (1 << i) | (1 << j)
                pending = 1 << j
                while pending and included != full:
                    b = pending & -pending
                    new = diff[b.bit_length()-1] & ~included
                    pending = (pending ^ b) | new
                    included |= new
                assert included == full, (i, j, list(bits(included)))


def sep_graph(q, r, d, s, S):
    h = q*r+1
    X = join(interval(h, r), [interval(s, d)] + [[[0]]]*(h-1))
    n = len(X)
    edges = [(i, j) for i, row in enumerate(X) for j, x in enumerate(row) if x]
    edges.extend((i, n+r-2) for i in S)
    edges.extend((s+j-1, n) for j in range(1, r))
    edges.extend((z, s+j-1) for z in range(n, n+r-1) for j in range(r, 2*r+1))
    return graph(n+r-1, edges)


def pressure_witness(q, r):
    # Integer exponent sums (unit 1/g), all closed words up to order h.
    g, h = q+1, q*r+1
    A = interval(h, r)
    marks = [0]*h
    if r == 2:
        marks[0] = 1
    for j in range(1, r):
        marks[j] = g
    ex = [q*x-g for x in marks]
    best = {}
    for i in range(h):
        state = {i: 0}
        for depth in range(1, h+1):
            nxt = {}
            for j, total in state.items():
                for k in range(1, r+1):
                    v = (j+k) % h
                    nxt[v] = max(nxt.get(v, -g*h-1), total+ex[j])
            state = nxt
            if i in state:
                best[depth] = max(best.get(depth, -g*h-1), state[i])
    assert min(best) == g
    if r == 2:
        assert max(best.values()) < 0 and q*(g+1) == g*g-1
    else:
        walk = [1] + [(2+j*r) % h for j in range(q)] + [1]
        assert len(set(walk[:-1])) == g
        assert all(A[i][j] for i, j in zip(walk, walk[1:]))
        assert sum(ex[i] for i in walk[:-1]) == g*(q-1) <= best[g]
        assert (h+1)**(q-1) > r
    assert all(all(row) for row in mpow(A, h))
    P = lin(scale(eye(h), r), A, -1)
    assert det(P) == 0
    minors = [det([row[:j]+row[j+1:] for i, row in enumerate(P) if i != j])
              for j in range(h)]
    assert len(set(minors)) == 1 and minors[0] > 0
    assert 1+q*r == h and h*sum(F(v, sum(minors))**2 for v in minors) == 1


def check_root_choices(A, s):
    # For each root exhibit four distinct trees from the binary family in §9.
    n = len(A)
    incoming = masks(tr(A))
    for root in range(n):
        parent = [-1]*n
        parent[root] = root
        queue = [root]
        for j in queue:
            for i in bits(incoming[j]):
                if parent[i] == -1:
                    queue.append(i)
                    parent[i] = j
        anchor = next(i for i in queue if i < s)
        choices = set()
        for mask in range(4):
            for distance in range(1, s):
                step = 1 + int(distance in (2, 3) and mask & (1 << (distance-2)) != 0)
                parent[(anchor-distance) % s] = (anchor-distance+step) % s
            assert all(i == root or A[i][j] for i, j in enumerate(parent))
            done = {root}
            for start in range(n):
                i, path = start, set()
                while i not in done:
                    assert i not in path
                    path.add(i)
                    i = parent[i]
                done.update(path)
            choices.add(tuple(parent))
        assert len(choices) == 4


def check_circular_subsets(q, r):
    # All induced subsets of the enlarged outer base (for direct instances).
    h = q*r+1
    order = list(range(r)) + [h] + list(range(r, h))
    base = interval(h, r)
    A = [row+[int(i < r)] for i, row in enumerate(base)]
    A.append([int(r <= i <= 2*r) for i in range(h)]+[0])
    for subset in range(1, 1 << (h+1)):
        labels = [i for i in order if subset >> i & 1]
        end = {}
        for j, v in enumerate(labels):
            circular = labels[j+1:]+labels[:j]
            exits = [w for w in circular if A[v][w]]
            assert exits == circular[:len(exits)]
            end[v] = exits[-1] if exits else v
        path, v = [], labels[0]
        while v not in path:
            path.append(v)
            v = end[v]
        selected = path[path.index(v):]
        loads = [int(j in selected)+q*sum(A[i][j] for i in selected) for j in labels]
        assert max(loads) <= len(selected)


def check_separations():
    direct = param = 0
    for q in range(2, 13):
        g = q+1
        for r in (2, 3):
            h = q*r+1
            pressure_witness(q, r)
            for K in range(1, 7):
                T = q**(2*K)
                d, s = (g+1)*T, q*(g+1)*T+1
                c, rem = divmod(s, g)
                R, n = h*s, s+h+r-2
                assert not rem and 6 < c < d and R > n
                assert 1+q*d == s and 1+q*r == h
                assert q*(g*(r-1)+1) < g*h < q*g*(r+1)
                E = s*d+r*h+2*r*(s-1)+c+r-1+(r-1)*(r+1)
                genus = E-n+1
                assert genus == s*(d+2*r-1)+c+r*(r-1)*g
                assert 0 < genus % s == c+r*(r-1)*g < s and genus % R
                if r == 2:
                    assert F(q*q*(c+1), h*h)*(1+F(c, s*s)) > 1
                else:
                    assert 4*q*q < h*h and q*q < (g*h)**2
                param += 1
                if n > 150:
                    continue
                S = set(range(0, s, g))
                w = [F(1, R)]*s + [F(1, h)]*(h-1) + [F(0)]*(r-1)
                assert sum(w) == 1 and lcm(*(x.denominator for x in w)) == R
                m = s+h-1
                for width in (d, T):
                    A = sep_graph(q, r, width, s, S)
                    check_graph(A, q)
                    check_graph(interval(s, width), q)
                    check_graph(interval(h, r), q)
                    outs, ins = list(map(sum, A)), list(map(sum, tr(A)))
                    assert len(set(outs)) > 1 and len(set(ins)) > 1
                    assert outs[m] != ins[m]
                    M = score(A, q)
                    rows, loads = mv(M, w), mv(tr(M), w)
                    assert min(rows[m:]) > 1 > max(loads[m:])
                    assert all(x == 1 for x in loads[s:m]+rows[s:m])
                    if width == d:
                        assert sum(outs) == E
                        assert rows[:m] == loads[:m] == [1]*m
                        assert Counter(zip(ins, outs))[(ins[m], outs[m])] == 1
                        assert 1+q*max(ins) > n
                        bounds = []
                        for j in range(m, n):
                            incoming = [w[i] for i in range(m) if A[i][j]]
                            bounds.append(q*q*len(incoming)*sum(x*x for x in incoming))
                        assert (max(bounds) < 1) == (r == 3)
                        assert 2**(s-2) > 3
                        check_root_choices(A, s)
                        check_circular_subsets(q, r)
                        grid = [int(p*R) for p in w]
                        assert sum(grid) == R and min(x for x in grid if x) == 1
                        assert max(mv(tr(M), grid)) == R
                        assert all(sum(1-A[i][j] for i in range(m)) >= 2 for j in range(n))
                        sep = A
                    else:
                        assert max(rows[:s]+loads[:s]) < 1
                        assert all(A[i][j] == sep[i][j] for i in range(m)
                                   for j in range(s, m))
                    direct += 1
    print("separations", param, "parameter sets,", direct, "direct graphs, all pressure bounds OK")

# Fixed-precision twins, retaining every singleton outside the big circle.
def res_quotient(q, r, s, width):
    g, h = q + 1, q * r + 1
    size, rem = divmod(s, g)
    assert not rem
    z = g + h - 1
    extra = h + int(r == 3)
    weights = [size] * g + [1] * extra
    a, b = divmod(width, g)
    inner = [[a + int(0 < (j - i) % g <= b) for j in range(g)]
             for i in range(g)]
    quotient = [row + [0] * extra for row in inner] + [[0] * len(weights) for _ in range(extra)]
    for i in range(g):
        for j in range(1, r + 1):
            quotient[i][g + j - 1] = 1
    quotient[0][-1] = 1
    for i in range(1, h):
        row = quotient[g + i - 1]
        for k in range(1, r + 1):
            j = (i + k) % h
            if j:
                row[g + j - 1] = 1
            else:
                row[:g] = [size] * g
        row[z] = int(i < r)
    for row in quotient[z:]:
        for j in range(r, 2 * r + 1):
            row[g + j - 1] = 1
    return weights, quotient, inner


def res_product(a, b):
    cols = list(zip(*b))
    product = []
    for row in a:
        pairs = [(i, t) for i, t in enumerate(row) if t]
        product.append([sum(t * col[i] for i, t in pairs) for col in cols])
    return product


def res_profile(q, r, s, width, precision):
    weights, quotient, inner = res_quotient(q, r, s, width)
    g, n = q + 1, len(quotient)
    power, internal = eye(n), eye(g)
    x, y, diag = [1] * n, [1] * n, [1] * n
    traces, coeffs, moments = [sum(weights)], [1], []
    for j in range(1, precision + 1):
        power = res_product(quotient, power)
        internal = res_product(inner, internal)
        closed = 0
        for turns in range(1, 1 + j * width // s):
            for a in range(1 + (turns * s - j) // width):
                closed += (-1) ** a * comb(j, a) * comb(turns * s - a * width - 1, j - 1)
        rooted = []
        for i in range(n):
            if i < g:
                corr, rest = divmod(power[i][i] - internal[i][i], weights[i])
                assert rest == 0 and corr >= 0
                rooted.append(closed + corr)
            else:
                rooted.append(power[i][i])
        outgoing = list(map(sum, power))
        incoming = []
        for c, col in zip(weights, zip(*power)):
            val, rest = divmod(sum(w * t for w, t in zip(weights, col)), c)
            assert rest == 0
            incoming.append(val)
        moments.append((outgoing, incoming, rooted))
        traces.append(sum(w * t for w, t in zip(weights, rooted)))
        val, rest = divmod(-sum(coeffs[j - k] * traces[k] for k in range(1, j + 1)), j)
        assert rest == 0
        coeffs.append(val)
        if j < precision:
            for v, add in zip((x, y, diag), (outgoing, incoming, rooted)):
                for i, t in enumerate(add):
                    v[i] += (-q) ** j * t
    modulus = q ** precision
    entries = [a % modulus for v in (x, y, diag) for a in v]
    partition = sum(a * w for a, w in zip(x, weights)) % modulus
    determinant = sum(t * (-q) ** k for k, t in enumerate(coeffs)) % modulus
    return moments, coeffs, (entries, partition, determinant)


def res_direct(q, r, s, width, precision):
    g = q + 1
    a = sep_graph(q, r, width, s, set(range(0, s, g)))
    n = len(a)
    labels = [i % g for i in range(s)] + list(range(g, g + n - s))
    moments, _, (entries, partition, determinant) = res_profile(q, r, s, width, precision)
    power = a
    for k, (outgoing, incoming, rooted) in enumerate(moments, 1):
        if k > 1:
            power = res_product(a, power)
        assert list(map(sum, power)) == [outgoing[i] for i in labels]
        assert list(map(sum, zip(*power))) == [incoming[i] for i in labels]
        assert [power[i][i] for i in range(n)] == [rooted[i] for i in labels]
    # Independent modular elimination. All leading minors are 1 modulo q.
    modulus = q ** precision
    rows = [[v % modulus for v in u] + list(e) for u, e in zip(score(a, q), eye(n))]
    determinant_direct = 1
    for i in range(n):
        pivot = rows[i][i]
        determinant_direct = determinant_direct * pivot % modulus
        inverse = pow(pivot, -1, modulus)
        base = rows[i] = [(x * inverse) % modulus for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[i]:
                mult = row[i]
                rows[j] = [(x - mult * y) % modulus for x, y in zip(row, base)]
    assert determinant_direct == determinant
    inv = [row[n:] for row in rows]
    direct = [list(map(sum, inv)), list(map(sum, zip(*inv))), [inv[i][i] for i in range(n)]]
    for k, vector in enumerate(direct):
        assert [x % modulus for x in vector] == [entries[k * (g + n - s) + i] for i in labels]
    assert sum(direct[0]) % modulus == partition


def check_residues():
    pairs, full = 0, 0
    for q in range(2, 13):
        for r in (2, 3):
            for k in range(1, 7):
                g, modulus = q + 1, q ** k
                t = modulus ** 2
                d = (g + 1) * t
                s = q * d + 1
                assert s % g == 0 and d % g == t % g == 1
                left = res_profile(q, r, s, d, k)
                right = res_profile(q, r, s, t, k)
                for j, (u, v) in enumerate(zip(left[0], right[0]), 1):
                    for knd in (0, 1, 2):
                        loss = factorial(j - 1) if knd == 2 else 1
                        for a, b in zip(u[knd], v[knd]):
                            assert (a - b) * loss % t == (a - b) % modulus == 0
                    diff = left[1][j] - right[1][j]
                    assert diff * factorial(j) % t == diff % modulus == 0
                assert left[2] == right[2]
                pairs += 1
                if s + q * r + 1 + int(r == 3) <= 150:
                    for width in (d, t):
                        res_direct(q, r, s, width, q + 3 if s <= 50 else k)
                        full += 1
    print("P24 fixed-precision comparisons", pairs, "pairs and", full, "direct matrices")


def blind_graph(q, k, mask):
    h = q + 1
    u, x, y, c, d, e = range(h, h + 6)
    pairs = [(h + 6 + 2*r, h + 7 + 2*r) for r in range(k)]
    edges = [(i, (i + 1) % h) for i in range(h)] + [(0, u)]
    rows = {u: [1, 2, c, d], x: [2, 3 % h], y: [1, 2],
            c: [1, 3 % h, x, y], d: [1, 2, 3 % h, x], e: [1, 2, 3 % h]}
    for r, (a, b) in enumerate(pairs):
        rows[u].extend((a, b))
        if mask >> r & 1:
            rows[a], rows[b] = [1, x, y, e], [1, 2, 3 % h, e]
        else:
            rows[a], rows[b] = [1, 2, x, e], [1, 3 % h, y, e]
    edges.extend((i, j) for i, row in rows.items() for j in row)
    return graph(h + 6 + 2*k, edges), pairs, (u, x, y, c, d, e)


def blind_saddle(A, q, mask, pairs, x, y, e):
    n, h = len(A), q + 1
    M = score(A, q)
    w = [F(0)] * n
    p = [F(0)] * n
    if not mask:
        for i in range(h):
            w[i] = p[i] = F(1, h)
        total = F(1)
    else:
        f = [F(1 - F(-1, q)**j, h) for j in range(h + 1)]
        assert f[0] == 0 and all(f[i] + q*f[i+1] == 1 for i in range(h))
        assert all(f[i] > f[2] for i in range(1, h+1) if i != 2)
        assert 2*f[2] >= F(1, q)
        w[0] = f[h]
        for i in range(1, h):
            w[i], p[i] = f[i], f[h-i]
        a = next(a for r, (a, _) in enumerate(pairs) if mask >> r & 1)
        p[a] = f[h]
        total = 1 + F(f[h], h)
        assert total > 1
    rows, cols = mv(M, w), mv(tr(M), p)
    assert sum(w) == sum(p) == total and min(w + p) == 0
    assert min(rows) == max(cols) == 1
    assert all(cols[j] == 1 for j in range(h))
    assert all(cols[j] < 1 for j in range(h, n))
    if mask:
        assert rows[0] == 1 + f[h] and cols[a] == f[h]
        assert cols[x] == cols[y] == cols[e] == q*f[h]
        assert all(rows[i] == 1 for i in range(1, h))
        assert all(rows[i] == 1 if mask >> r & 1 else rows[i] > 1
                   for r, (i, _) in enumerate(pairs))
        assert all(rows[i] > 1 for i in range(h, n)
                   if i not in {a0 for a0, _ in pairs})
    else:
        assert all(rows[i] == 1 for i in range(h))
        assert all(rows[i] > 1 for i in range(h, n))
    return F(1, total)


def blind_eval(B, z, p):
    out = []
    for row in B:
        t = 1
        for e, b in zip(row, z):
            t = t * pow(b, e % (p - 1), p) % p
        out.append(t)
    return out


def blind_portraits(P, Q, T, U, probes):
    # The two inverse linear changes on exponents work modulo p-1
    # even for composite p-1. Evaluate the torus maps without discrete logs.
    n = len(T)
    L = {r: mm(Q[r], T) for r in probes}
    R = {r: mm(T, P[r]) for r in probes}
    for p in (2, 3, 5, 7, 11, 13):
        m = p - 1
        z = [1 + (j*j + j + 1) % m for j in range(n)]
        image = blind_eval(T, z, p)
        assert blind_eval(U, image, p) == z
        for r in probes:
            left = [[a % m for a in row] for row in L[r]]
            right = [[a % m for a in row] for row in R[r]]
            assert left == right
            new = blind_eval(P[r], z, p)
            assert blind_eval(Q[r], image, p) == blind_eval(T, new, p)


def blind_mark(A, B, q):
    # Evaluate the single character by its valuation, including carries.
    n = len(A)
    s = q*n + 2
    observed = sum(b << (n*i+j) for i, row in enumerate(B)
                   for j, b in enumerate(row))
    offset = s * sum(1 << (n*i+i) for i in range(n))
    code, rem = divmod(observed - offset, q)
    assert rem == 0 and 0 <= code < (1 << (n*n))
    assert [[(code >> (n*i+j)) & 1 for j in range(n)] for i in range(n)] == A
    totals = list(map(sum, tr(B)))
    for omitted in range(n):
        assert [totals[j] - sum(B[i][j] for i in range(n) if i != omitted)
                for j in range(n)] == B[omitted]


def blind_laplacian(A):
    return [[(sum(row) if i == j else 0) - a for j, a in enumerate(row)]
            for i, row in enumerate(A)]


def blind_covers(A, D, T, u):
    # A single voltage-one arc 0 -> u, with sheet-major indexing.
    n = len(T)
    assert tr(T)[0] == eye(n)[0] and T[u] == eye(n)[u]
    for m in (2, 3):
        def cover(B):
            return graph(n*m, [(n*r+i, n*((r + int(i == 0 and j == u)) % m)+j)
                               for r in range(m) for i in range(n)
                               for j in range(n) if B[i][j]])
        H = [[T[i % n][j % n] if i//n == j//n else 0
              for j in range(m*n)] for i in range(m*n)]
        X, Y = cover(A), cover(D)
        assert mm(H, X) == mm(Y, H)
        assert mm(H, blind_laplacian(X)) == mm(blind_laplacian(Y), H)


def blind_perron(D, q, pairs, u, x, y, c, d, e):
    # Evaluate rational identities in the candidate Perron root L.
    for L in map(F, (1, 2, 3, 4, 5)):
        v = [F(0)] * len(D)
        v[1], v[2], v[3 % (q+1)] = 1, L, L**2
        for j in [x, y, e, c, d] + [i for ab in pairs for i in ab] + [u]:
            v[j] = F(sum(w for w, bit in zip(v, D[j]) if bit), L)
        assert v[x] == 1+L and v[y] == 1+F(1, L) and v[e] == 1+L+F(1, L)
        bound = L+2+F(4, L)+F(2, L**2)
        for a, b in pairs:
            assert v[a]+v[b] == L+4+F(6, L)+F(3, L**2)
            assert max(v[a], v[b]) <= bound
        assert v[u] == 4+F(8, L)+F(11, L**2)+F(4, L**3) + F((len(pairs)-1)*(v[a]+v[b]), L)
        assert bound < (v[u] if L <= 3 else L**2)


def check_blind():
    count = 0
    probes = (1, 2, 5)
    for q in range(2, 11):
        for k in (1, 2, 3):
            A, pairs, (u, x, y, c, d, e) = blind_graph(q, k, 0)
            n, I = len(A), eye(len(A))
            base, s = lift(A, q), q*len(A) + 2
            P = {r: mpow(base, r) for r in probes}
            z = [int(j == c) - int(j == d) for j in range(n)]
            assert mv(tr(A), z) == [int(j == y) - int(j == 2) for j in range(n)]
            for mask in range(1 << k):
                D = blind_graph(q, k, mask)[0]
                check_graph(D, q, prime=(k == 1))
                assert max(map(sum, D)) == 2*k + 4 and sum(tr(D)[1]) == 2*k + 6
                assert min(map(sum, D)) == min(map(sum, tr(D))) == 1
                assert mm(D, tr(D)) != mm(tr(D), D)
                value = blind_saddle(D, q, mask, pairs, x, y, e)
                assert (value == 1) == (mask == 0)
                t = [0] * n
                for j, (a, b) in enumerate(pairs):
                    assert tr(A)[a] == tr(A)[b] == tr(D)[a] == tr(D)[b]
                    if mask >> j & 1:
                        t[a], t[b] = 1, -1
                    assert sum(D[a]) == sum(D[b]) == sum(D[c]) == sum(D[d]) == 4
                assert mv(A, t) == mv(D, t) == [0]*n
                T = [[I[i][j] + t[i]*z[j] for j in range(n)] for i in range(n)]
                U = [[I[i][j] - t[i]*z[j] for j in range(n)] for i in range(n)]
                assert mm(T, U) == mm(U, T) == I
                assert list(map(sum, T)) == list(map(sum, tr(T))) == [1]*n
                assert mm(T, A) == mm(D, T)
                assert list(map(sum, A)) == list(map(sum, D))
                assert mm(T, blind_laplacian(A)) == mm(blind_laplacian(D), T)
                blind_perron(D, q, pairs, u, x, y, c, d, e)
                if k == 1 and mask:
                    blind_covers(A, D, T, u)
                assert mm(T, score(A, q)) == mm(score(D, q), T)
                B = lift(D, q)
                assert list(map(sum, tr(B))) == list(map(sum, tr(base)))
                Q = {r: mpow(B, r) for r in probes}
                for r in probes:
                    correction = [w - s**r*v for w, v in zip(mv(tr(P[r]), z), z)]
                    assert Q[r] == [[P[r][i][j] + t[i]*correction[j]
                                     for j in range(n)] for i in range(n)]
                assert {i for i in range(n) if B[i] != base[i]} == {
                    i for i in range(n) if t[i]}
                assert sum((B[a][2] == 0) << r for r, (a, _) in enumerate(pairs)) == mask
                blind_mark(D, B, q)
                blind_portraits(P, Q, T, U, probes)
                count += 1
    assert count == 126
    print("blindness: 126 graphs, 6 primes, 3 iterate depths, saddles, recovery and cyclic covers OK")



def char_coeff(A):
    # det(I-tA), also the descending coefficients of det(zI-A).
    trace = [0]
    coef, power = [1], eye(len(A))
    for j in range(1, len(A)+1):
        power = mm(power, A)
        trace.append(sum(row[i] for i, row in enumerate(power)))
        term, rem = divmod(-sum(coef[j-k]*trace[k] for k in range(1, j+1)), j)
        assert not rem
        coef.append(term)
    return coef


def exterior(A, r):
    parts = list(combinations(range(len(A)), r))
    return [[det([[A[i][j] for j in cols] for i in rows]) for cols in parts]
            for rows in parts]


def poly_prod(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def orbit_table(B, p):
    # Direct iteration on the multiplicative torus, with no choice of generators.
    states = list(product(range(1, p), repeat=len(B)))
    nxt = {v: tuple(blind_eval(B, v, p)) for v in states}
    hist = Counter()
    for v in states:
        seen = {}
        while v not in seen:
            seen[v] = len(seen)
            v = nxt[v]
        hist[seen[v], len(seen)-seen[v]] += 1
    return hist


def resultant_count(P, k):
    # Multiplication by P in Z[X]/(X^k-1), norm up to sign.
    C = [[0]*k for _ in range(k)]
    for j, x in enumerate(reversed(P)):
        for i in range(k):
            C[(i+j) % k][i] += x
    return abs(det(C))


def check_portraits():
    count = points = 0
    for q in range(2, 6):
        cases = [interval(q+1, 1), [[0]], graph(3, [(0, 1), (1, 2)])]
        if 2*q+1 <= 6:
            cases.append(interval(2*q+1, 2))
        for A in cases:
            n = len(A)
            B = lift(A, q)
            I, delta = eye(n), det(B)
            P = char_coeff(B)
            num, den = [1], [1]
            for i in range(n+1):
                f = char_coeff(exterior(B, i))
                if (n-i) % 2:
                    num = poly_prod(num, f)
                else:
                    den = poly_prod(den, f)
            zeta = [1]
            fixed = [0]
            for k in range(1, 7):
                N = det(lin(mpow(B, k), I, -1))
                assert N == resultant_count(P, k)
                M = score(A, q)
                assert resultant_count(char_coeff(M), k) == abs(det(lin(mpow(M, k), I, -1)))
                fixed.append(N)
                c, rem = divmod(sum(zeta[k-i]*fixed[i] for i in range(1, k+1)), k)
                assert not rem
                zeta.append(c)
            assert poly_prod(den, zeta)[:7] == (num+[0]*7)[:7]
            fields = [2, 3, 5, 7] if n <= 4 else [2, 3, 5]
            hist = {p: orbit_table(B, p) for p in fields}
            for p, tab in hist.items():
                assert sum(tab.values()) == (p-1)**n
                points += sum(tab.values())
            for a in range(4):
                for k in range(1, 7):
                    E = mm(mpow(B, a), lin(mpow(B, k), I, -1))
                    factors = smith(E)
                    assert prod(factors) == delta**a*fixed[k]
                    for p in fields:
                        actual = sum(c for (t, l), c in hist[p].items() if t <= a and k % l == 0)
                        assert actual == prod(gcd(u, p-1) for u in factors)
                        count += 1
            signs = {tuple(prod(x**e for x, e in zip(v, row)) for row in B)
                     for v in product((-1, 1), repeat=n)}
            assert all(all(abs(x) == 1 for x in w) for w in signs)
            # The top resolvent coefficient for the length-three nilpotent chain.
            if n == 3 and sum(map(sum, A)) == 2:
                b = q*n+2
                for k in range(2, 8):
                    assert mpow(B, k)[0][2] == k*(k-1)//2 * q*q*b**(k-2)
    print("portrait comparisons", count, "over", points, "enumerated torus points; zetas OK")


def kron(A, B):
    return [[a*b for a in row for b in part] for row in A for part in B]


def mean_matrix(n):
    return [[F(1, n)]*n for _ in range(n)]


def tower_inverse(q, m, k):
    g, n = q+1, (q+1)**m
    b = q*n+2
    total = scale(mean_matrix(n), F(1, (b+q*((n-1)//q))**k))
    for j in range(m):
        w = g**j
        L = lin(scale(eye(g), b+w-1), interval(g, 1), q*w)
        part = mm(inverse(mpow(L, k)), lin(eye(g), mean_matrix(g), -1))
        total = lin(total, kron(eye(g**(m-1-j)), kron(part, mean_matrix(w))))
    return total


def tower_polynomial(q, m):
    g, n = q+1, (q+1)**m
    b = q*n+2
    P = [1, -(b+n-1)]
    for j in range(m):
        w = g**j
        L = lin(scale(eye(g), b+w-1), interval(g, 1), q*w)
        # Divide off the constant eigenvalue.
        v = b+w-1+q*w
        coef = char_coeff(L)
        poly = [1]
        for x in coef[1:-1]:
            poly.append(x+v*poly[-1])
        assert poly_prod(poly, [1, -v]) == coef
        for _ in range(g**(m-1-j)):
            P = poly_prod(P, poly)
    return P


def valuation(n, p):
    assert n > 0
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def factorial_order(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def small_factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def check_tree_order(delta, k, exponent):
    # Store the full tree index by factorial valuations, never materialize delta!.
    assert delta**k % exponent == 0
    primes = list(small_factors(delta))
    phi = exponent
    for p in primes:
        if exponent % p == 0:
            phi = phi//p*(p-1)
    nodes = (delta**k-1)//(delta-1)
    assert nodes == sum(delta**j for j in range(k))
    for p in set(primes + [t for l in primes for t in small_factors(l-1)]):
        index_order = nodes*factorial_order(delta, p)-valuation(phi, p)
        assert index_order >= k*valuation(delta, p)
    if delta <= 50:
        assert factorial(delta)**nodes % (phi*delta**k) == 0


def check_profiles():
    count = 0
    for q in range(2, 7):
        g = q+1
        cases = [(interval(q*d+1, d), 0) for d in range(1, 4)]
        A = [[0]]
        for m in range(1, 4):
            if g**m > 28:
                break
            A = join(interval(g, 1), [A]*g)
            cases.append((A, m))
        for A, m in cases:
            n = len(A)
            B, M = lift(A, q), score(A, q)
            d = (n-1)//q
            lam = q*n+2+q*d
            check_graph(A, q, prime=(m <= 1))
            assert set(map(sum, B)) == set(map(sum, tr(B))) == {lam}
            assert set(map(sum, M)) == set(map(sum, tr(M))) == {n}
            assert det(M) % q == 1
            assert det(B) == abs(char_coeff(B)[-1])
            if m:
                assert char_coeff(B) == tower_polynomial(q, m)
            for k in (1, 2, 3):
                P = mpow(B, k)
                delta = det(B)
                assert det(P) == delta**k
                inv = inverse(P)
                if m:
                    assert inv == tower_inverse(q, m, k)
                else:
                    f = inv[0]
                    assert all(row == [f[(j-i) % n] for j in range(n)]
                               for i, row in enumerate(inv))
                    assert [sum(P[0][j]*f[(i-j) % n] for j in range(n))
                            for i in range(n)] == eye(n)[0]
                exponent = lcm(*(x.denominator for row in inv for x in row))
                if n <= 6:
                    assert exponent == smith(P)[-1]
                if delta < 10**8:
                    check_tree_order(delta, k, exponent)
                assert set(map(sum, P)) == {lam**k}
                assert mm(P, mean_matrix(n)) == scale(mean_matrix(n), lam**k)
                count += 1
    # Direct trace forms of finite Laurent algebras of manageable rank.
    for orders in ((2,), (4,), (2, 3), (3, 3), (2, 2, 3)):
        basis = list(product(*(range(u) for u in orders)))
        def trace_pair(a, b):
            return sum(all((x+y+z) % d == z for x, y, z, d in zip(a, b, w, orders))
                       for w in basis)
        gram = [[trace_pair(a, b) for b in basis] for a in basis]
        assert abs(det(gram)) == len(basis)**len(basis)
    print("interval/tower levels", count, "inverse denominators, tree orders, trace forms OK")



def compose_blocks(blocks):
    sizes = [len(B) for B in blocks]
    labels = [(i, j) for i, n in enumerate(sizes) for j in range(n)]
    return [[blocks[i][j][b] if i == a else 0 for a, b in labels] for i, j in labels]


def rational_det(A):
    scale_by = lcm(*(F(x).denominator for row in A for x in row))
    return F(det([[int(x*scale_by) for x in row] for row in A]), scale_by**len(A))


def check_operad():
    cases = 0
    for q in range(2, 7):
        g = q+1
        G = interval(g, 1)
        children = [interval(g, 1), [[0, 1], [0, 0]]] + [[[0]]]*(g-2)
        A = join(G, children)
        check_graph(A, q, prime=False)
        n = len(A)
        U = [row[:] for i, row in enumerate(eye(g)) for _ in children[i]]
        C = scale(G, q)
        J = mm(mm(U, C), tr(U))
        for b in (1, q*n+2):
            D = compose_blocks([lin(scale(eye(len(H)), b), H, q) for H in children])
            B = lin(scale(eye(n), b), A, q)
            assert B == lin(D, J)
            for z in (0, 2*b+2*q*n+1):
                W = lin(scale(eye(n), z), B, -1)
                W0 = lin(scale(eye(n), z), D, -1)
                R = inverse(W0)
                H = mm(mm(tr(U), R), U)
                K = lin(eye(g), mm(C, H), -1)
                assert det(W) == det(W0)*rational_det(K)
                corr = mm(mm(mm(mm(mm(R, U), inverse(K)), C), tr(U)), R)
                assert lin(R, corr) == inverse(W)
            V = [eye(n)]
            logs = [(-1)**i*(i+1) for i in range(n)]
            for k in range(1, 6):
                P = mpow(D, k)
                for j in range(k):
                    P = lin(P, mm(mpow(D, k-1-j), mm(J, V[j])))
                V.append(P)
                assert P == mpow(B, k)
                assert det(P) == det(B)**k
                assert mv(P, logs) == mv(B, mv(V[-2], logs))
            if b > 1:
                assert lin(V[5], V[2], -1) == mm(V[2], lin(V[3], eye(n), -1))
            else:
                u = list(range(n))
                assert mv(B, u) == [i+j for i, j in zip(mv(D, u), mv(U, mv(C, mv(tr(U), u))))]
            cases += 1
        # Compare the first marked return coefficient by explicit enumeration.
        phases = simple_cycles(A)
        expected = Counter({g: 1})
        for a in range(g):
            expected[g+a] += 2*g
            expected[g+a+1] += g
        assert phases == expected
        assert sum(mpow(A, g)[i][i] for i in range(n)) == g*phases[g]
        for k in range(1, 2*g+1):
            phase_fixed = sum(l*c for l, c in phases.items() if k % l == 0)
            rotations = sum(c*sum((i+k) % l == i for i in range(l))
                            for l, c in phases.items())
            assert phase_fixed == rotations and (phase_fixed > 0) == (k >= g)
    print("heterogeneous block recursions", cases, "both shifts, poles and phase counts OK")


def simple_cycles(A):
    # Only walk from the least vertex of a simple cycle.
    counts = Counter()
    moves = masks(A)
    def extend(start, i, seen):
        if moves[i] >> start & 1:
            counts[seen.bit_count()] += 1
        for j in bits(moves[i] & ~seen & ~((1 << (start+1))-1)):
            extend(start, j, seen | (1 << j))
    for v in range(len(A)):
        extend(v, v, 1 << v)
    return counts


def check_marking():
    cases = 0
    for q in range(2, 11):
        for k in (1, 2, 3):
            A, pairs, data = blind_graph(q, k, 0)
            n = len(A)
            counts = simple_cycles(A)
            assert min(counts) == q+1
            assert char_coeff(A) == [1]+[-counts[l] for l in range(1, n+1)]
            reference = score(A, q)
            for mask in range(1 << k):
                D = blind_graph(q, k, mask)[0]
                assert simple_cycles(D) == counts
                for step in (1, 2, 3):
                    a, b = mpow(reference, step), mpow(score(D, q), step)
                    assert gcd(*(x for row in a for x in row)) == gcd(*(x for row in b for x in row))
                    assert det(a) == det(b)
                cases += 1
            if k != 1:
                continue
            u, x, y, c, d, e = data
            a, b = pairs[0]
            for pad in (1, 3, 6):
                def padded(E):
                    edges = [(i, j) for i in range(n) for j in range(n) if E[i][j]]
                    for i in range(n, n+pad):
                        edges.append((u, i))
                        edges.extend((i, j) for j in range(n) if E[c][j])
                    return graph(n+pad, edges)
                H, J = padded(A), padded(D)
                check_graph(H, q, prime=False)
                check_graph(J, q, prime=False)
                for E, mask in ((H, 0), (J, 1)):
                    blind_saddle(E, q, mask, pairs, x, y, e)
                T = eye(n+pad)
                T[a][c], T[a][d], T[b][c], T[b][d] = 1, -1, -1, 1
                assert mm(T, H) == mm(J, T)
                assert simple_cycles(H) == simple_cycles(J)
                for step in (1, 2, 5):
                    L, R = mpow(lift(H, q), step), mpow(lift(J, q), step)
                    assert all(L[i] == R[i] for i in range(n+pad) if i not in pairs[0])
                    assert list(map(sum, tr(L))) == list(map(sum, tr(R)))
    print("phase and primitive reduction comparisons", cases, "and 27 padded pairs OK")


def check_heights():
    marks = 0
    for q in range(2, 10):
        g = q+1
        for A in (interval(g, 1), interval(2*q+1, 2)):
            n, M = len(A), score(A, q)
            law = [F(1, n)]*n
            assert mv(M, law) == mv(tr(M), law) == [1]*n
            assert mv(inverse(M), [1]*n) == law
            # Tropical recurrence versus all length-k endpoints.
            start = [(i*i-3*i) % (n+2) for i in range(n)]
            w = start[:]
            X = [F(i+1, n*(n+1)//2) for i in range(n)]
            init = X[:]
            for k in range(1, g+3):
                w = [q*max(x for x, hit in zip(w, row) if hit) for row in A]
                w = [x-max(w) for x in w]
                R = mpow(A, k)
                raw = [q**k * max(x for x, hit in zip(start, row) if hit) for row in R]
                assert w == [x-max(raw) for x in raw]
                X = mv(M, X)
                X = [F(x, sum(X)) for x in X]
                Y = mv(mpow(M, k), init)
                assert X == [F(x, sum(Y)) for x in Y]
            for u in ([1]*n, start, [i % 3 for i in range(n)], [int(i == 0) for i in range(n)]):
                budget = sum(u)
                scores = mv(M, u)
                assert min(scores) <= budget
                assert (min(scores) == budget) == (len(set(u)) == 1)
                assert sum(scores) == n*budget
                assert any(set(range(budget+1)).intersection({s}) for s in scores)
                for t in (1, 2, 5):
                    assert min(mv(M, [t*x for x in u])) == t*min(scores)
                marks += len(scores)
        for p in (2, 3, 5, 7):
            for a in range(-g, g+1):
                # z -> p^a z^2, all local log calculations in units of log p.
                coeff = F(p)**a
                for order in (-2, 0, 3):
                    point = F(p)**order
                    image = point
                    for k in range(1, 5):
                        N = 2**k
                        image = coeff*image*image
                        assert image == coeff**(N-1)*point**N
                        raw = coeff**(N-1)
                        assert ((raw.numerator*raw.denominator) % p == 0) == (a != 0)
                        assert raw**N == coeff**(N*(N-1))
                        ht = max(image.numerator, image.denominator)
                        assert ht == p**abs(N*(a+order)-a)
                        assert abs(abs(N*(a+order)-a)-N*abs(a+order)) <= abs(a)
                        for sign in (1, -1):
                            local = max(0, sign*(N*(a+order)-a))
                            target = max(0, sign*(a+order))
                            assert abs(local-N*target) <= abs(a)
                    assert max((coeff*point).numerator, (coeff*point).denominator) == p**abs(a+order)
    print("score marks", marks, "local heights, reduction, capacities, tropical/projective iteration OK")


def audit_source():
    path = Path(__file__).resolve()
    tree = ast.parse(path.read_text(encoding="utf-8"))
    assert __debug__ and sys.dont_write_bytecode
    assert not any(isinstance(node, ast.Div) for node in ast.walk(tree))
    assert not any(isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex")
                   for node in ast.walk(tree))
    assert not any(isinstance(node, ast.Name) and node.id in ("float", "complex")
                   for node in ast.walk(tree))
    assert not list(path.parent.rglob("__pycache__"))


if __name__ == "__main__":
    audit_source()
    check_heights()
    check_portraits()
    check_profiles()
    check_operad()
    check_separations()
    check_residues()
    check_blind()
    check_marking()
    audit_source()
    print("PASS DATG 85 | integer and Fraction arithmetic | no bytecode caches")

