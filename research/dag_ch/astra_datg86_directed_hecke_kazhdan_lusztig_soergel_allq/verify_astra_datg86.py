#!/usr/bin/env python3
"""Pillar 86. Exact finite tests to accompany report.md. No data files."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial
from pathlib import Path
import sys


def graph(n, arcs):
    a = [set() for _ in range(n)]
    for i, j in arcs:
        a[i].add(j)
    return tuple(map(frozenset, a))


def circle(n, d=1):
    return graph(n, ((i, (i+j) % n) for i in range(n) for j in range(1, d+1)))


def rows_from(a, root, horizon):
    layer = [int(i == root) for i in range(len(a))]
    for _ in range(horizon+1):
        yield layer
        nxt = [0]*len(a)
        for i, count in enumerate(layer):
            if count:
                for j in a[i]:
                    nxt[j] += count
        layer = nxt


def exact_cut(a, s):
    u = set(s)
    while u:
        reduced = {i for i in u if a[i] & u}
        if reduced == u:
            return False
        u = reduced
    return True


def subsets(n):
    return (s for k in range(n+1) for s in combinations(range(n), k))


def maxcuts(a):
    v = set(range(len(a)))
    return {frozenset(s) for s in subsets(len(a)) if exact_cut(a, s)
            and all(not exact_cut(a, (*s, i)) for i in v.difference(s))}


def flag_profile(a):
    counts = [0]*(len(a)+1)
    for s in subsets(len(a)):
        if sorted(len(a[x].intersection(s)) for x in s) == list(range(len(s))):
            counts[len(s)] += 1
    return counts


def verify_clocks():
    for q in range(2, 10):
        g = q+1
        for d in range(1, 7):
            n = q*d+1
            a = circle(n, d)
            f = [1]
            for k, row in enumerate(rows_from(a, 0, g)):
                expected = [0]*n
                for j, c in enumerate(f):
                    expected[j % n] += c
                assert row == expected and sum(row) == d**k
                if k:
                    assert row[0] == (comb(q+d-1, q) if k == g else 0)
                    assert sum(x > 0 for x in row) == min(n, k*(d-1)+1)
                    if k <= q:
                        assert {v for v, x in enumerate(row) if x} == set(range(k, k*d+1))
                f = _k_mul(f, [0]+[1]*d)
            if n <= 12:
                assert maxcuts(a) == {frozenset((b+j) % n for j in range(n-d))
                                      for b in range(n)}
                assert flag_profile(a) == [1]+[n*comb(d, k-1) for k in range(1, n+1)]
            if q*d <= 25:
                for law in 'AB':
                    assert all(not any(row) for row in sep_bernstein(a, q, law))
        a = (frozenset(),)
        flag = (0, 1)
        for m in range(1, 4):
            r = len(a)
            a = tuple(frozenset({b*r+y for y in row} |
                                {((b+1) % g)*r+y for y in range(r)})
                      for b in range(g) for row in a)
            sq = _k_mul(flag, flag)
            flag = tuple(g*(x+(flag[j] if j < len(flag) else 0)) for j, x in enumerate(sq))
            n = g**m
            assert all(len(rw) == (n-1)//q for rw in a)
            for k, row in enumerate(rows_from(a, 0, g)):
                assert sum(row) == ((n-1)//q)**k
                if k == g:
                    assert row[0] == sum(g**(h*q) for h in range(m))
                    continue
                assert row[0] == int(k == 0)
                for j in range(1, n):
                    h = max(h for h in range(m) if g**h <= j)
                    b, delta = g**h, j//(g**h)
                    want = comb(k, delta)*b**(delta-1)*((b-1)//q)**(k-delta) if k >= delta else 0
                    assert row[j] == want
            if n <= 12:
                assert flag_profile(a) == [1]+list(flag[1:])+[0]*(n+1-len(flag))
                cuts = maxcuts(a)
                assert len(cuts) == g**sum(q**h for h in range(m))
                assert all(len(c) == q**m for c in cuts)
            if n <= 36:
                for law in 'AB':
                    assert all(not any(row) for row in sep_bernstein(a, q, law))
    print("Clock kernels: intervals, towers, first returns, cuts, flags and tight equality passed.")

# Parallel Boolean resolutions, their flag indices, and the local polarization.


def _k_acc(dst, p, q):
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                dst[i + j] += a * b


def _k_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    _k_acc(out, p, q)
    return tuple(out)


def _k_R(n):
    return tuple((-1)**(n-j) * comb(n, j) for j in range(n+1))


def _k_solve(rhs):
    n = len(rhs)-1
    p = tuple(-x if 2*j < n else 0 for j, x in enumerate(rhs))
    assert tuple(rhs) == tuple(a-b for a, b in zip(p[::-1], p))
    return p


def _k_closed(n, r):
    if r == 1:
        return (1,)+(0,)*n, tuple(comb(n, j) for j in range(n+1))
    assert n % 2 and n >= 3
    p = [1]+[0]*n
    z = []
    for j in range(n+1):
        if 0 < 2*j < n:
            p[j] = (r-1)*(-1)**(j+1)*comb(n, j)
        z.append(comb(n, j)*(2*r-1 if min(j, n-j) % 2 else 1))
    return tuple(p), tuple(z)


def _k_rank_checks():
    for n in range(2, 16):
        for r in range(1, 9):
            # Sum the proper Boolean subintervals by rank.
            ranks = [1]+[r*comb(n, j) for j in range(1, n)]+[1]
            alternating = sum((-1)**i * v for i, v in enumerate(ranks))
            assert alternating == (0 if n % 2 else 2*(1-r))
            if alternating:
                continue
            rhs = [0]*(n+1)
            for i in range(1, n+1):
                _k_acc(rhs, _k_R(i), (ranks[i],))
            p = _k_solve(rhs)
            z = tuple(p[i]+p[n-i]+(ranks[i] if 0 < i < n else 0)
                      for i in range(n+1))
            assert (p, z) == _k_closed(n, r)
            assert (min(p) >= 0) == (r == 1 or n <= 3)
            unimodal = all(z[i-1] <= z[i] for i in range(1, 1+n//2))
            assert unimodal == (r == 1 or n <= 3 or (n, r) == (7, 2))
            if n == 3:
                b = 2+6*(r-1)
                assert z == _k_mul((1, 1), (1, b, 1))
                assert (b*b-4 > 0) == (r > 1)
            if r > 1 and n >= 5:
                c = [Fraction(z[i], comb(n, i)) for i in range(4)]
                assert c[2]*c[2] < c[1]*c[3]


def _k_expand(src, table):
    result = {}
    for word, a in src.items():
        for choices in product(*(table[t] for t in word)):
            v = a
            for _, w in choices:
                v *= w
            target = ''.join(u for u, _ in choices)
            result[target] = result.get(target, 0)+v
    return {w: a for w, a in result.items() if a}


def _k_cd(flags, n):
    # Two independent expansions of the same flag data.
    words = {''.join('b' if i in s else 'e' for i in range(1, n)): f
             for s, f in flags.items()}
    ab = _k_expand(words, {'b': [('b', 1)], 'e': [('a', 1), ('b', -1)]})
    ce = _k_expand(words, {'b': [('c', Fraction(1, 2)), ('e', Fraction(-1, 2))],
                           'e': [('e', 1)]})
    assert all('e' not in w.replace('ee', '') for w in ce)
    cd = _k_expand({w.replace('ee', 'E'): a for w, a in ce.items()},
                   {'c': [('c', 1)], 'E': [('cc', 1), ('d', -2)]})
    assert all(a.denominator == 1 for a in cd.values())
    assert ab == _k_expand(cd, {'c': [('a', 1), ('b', 1)],
                                'd': [('ab', 1), ('ba', 1)]})
    return cd


def _k_split_flag(factors, s):
    # Independent rank allocations along each coordinate.
    def visit(i, left):
        if i == len(factors):
            return int(not any(left))
        n, r = factors[i]
        out = 0
        for a in combinations_with_replacement(range(n+1), len(s)):
            rem = tuple(x-y for x, y in zip(left, a))
            if any(x < 0 for x in rem) or tuple(sorted(rem)) != rem:
                continue
            mult = r if any(0 < x < n for x in a) else 1
            cur = 0
            for t in a:
                mult *= comb(n-cur, t-cur)
                cur = t
            out += mult * visit(i+1, rem)
        return out
    return visit(0, s)


def _k_incidence(factors):
    def points(n, r):
        top = (1 << n)-1
        return [(-1, 0)]+[(i, b) for i in range(r) for b in range(1, top)]+[(-1, top)]

    def le(u, v):
        return all((b & c) == b and (i == j or i == -1 or j == -1)
                   for (i, b), (j, c) in zip(u, v))

    verts = list(product(*(points(n, r) for n, r in factors)))
    rank = [sum(b.bit_count() for _, b in v) for v in verts]
    up = [{j for j, v in enumerate(verts) if le(u, v)} for u in verts]
    down = [set() for _ in verts]
    for i, row in enumerate(up):
        for j in row:
            down[j].add(i)
    pairs = sorted((rank[j]-rank[i], i, j) for i, row in enumerate(up) for j in row)
    f, g = {}, {}
    for n, i, j in pairs:
        if i == j:
            f[i, j] = g[i, j] = (1,)
            continue
        mid = up[i] & down[j]
        rhs, lhs, unit = ([0]*(n+1) for _ in range(3))
        for k in mid:
            a, b = rank[k]-rank[i], rank[j]-rank[k]
            _k_acc(unit, _k_R(a), _k_R(b)[::-1])
            if k != i:
                _k_acc(rhs, _k_R(a), f[k, j])
            if k != j:
                _k_acc(lhs, g[i, k], _k_R(b))
        assert not any(unit)
        f[i, j], g[i, j] = _k_solve(rhs), _k_solve(lhs)
        z = [0]*(n+1)
        for k in mid:
            _k_acc(z, g[i, k][::-1], f[k, j])
        p0 = z0 = (1,)
        for (_, b), (_, c), (m, r) in zip(verts[i], verts[j], factors):
            d = c.bit_count()-b.bit_count()
            p1, z1 = _k_closed(d, r if d == m else 1)
            p0, z0 = _k_mul(p0, p1), _k_mul(z0, z1)
        assert f[i, j] == g[i, j] == p0 and tuple(z) == z0 == tuple(reversed(z))

    flags = [{(): 1}]+[{} for _ in verts[1:]]
    for j in sorted(range(1, len(verts)), key=rank.__getitem__):
        for i in down[j]-{j}:
            for s, count in flags[i].items():
                t = s+((rank[i],) if i else ())
                flags[j][t] = flags[j].get(t, 0)+count
    n = rank[-1]
    assert len(flags[-1]) == 1 << (n-1)
    for s, count in flags[-1].items():
        assert count == _k_split_flag(factors, s)
    cd = _k_cd(flags[-1], n)
    if len(factors) == 1 and n == 3:
        assert cd == {'cc': 1, 'd': 3*factors[0][1]-2}
    return len(pairs), cd


def _k_signature(a):
    # Symmetric elimination over Q, including isotropic coordinate bases.
    a = [list(map(Fraction, row)) for row in a]
    s = 0
    while a:
        if not a[0][0]:
            j = next(k for k, v in enumerate(a[0]) if v)
            sign = 1 if a[j][j]+2*a[0][j] else -1
            for k in range(len(a)):
                a[0][k] += sign*a[j][k]
            for row in a:
                row[0] += sign*row[j]
        pivot = a[0][0]
        s += 1 if pivot > 0 else -1
        a = [[x-row[0]*y/pivot for x, y in zip(row[1:], a[0][1:])] for row in a[1:]]
    return s


def _k_boolean_hr(m, j):
    levels = [[a for a in range(1 << m) if a.bit_count() == h] for h in range(m+1)]
    base = levels[j]
    rows = {a: {b: int(a == b) for b in base} for a in base}
    for h in range(j+1, m-j+1):
        rows = {u: {a: sum(rows[v][a] for v in levels[h-1] if v & u == v)
                    for a in base} for u in levels[h]}
    # Pair L^(m-2j) with complements. Primitive test vectors are products of
    # disjoint differences, with distinct largest monomials (ballot subsets).
    Q = [[rows[((1 << m)-1) ^ b][a] for a in base] for b in base]
    assert Q == [list(x) for x in zip(*Q)]
    count = 0
    for b in combinations(range(m), j):
        if any(x < 2*i+1 for i, x in enumerate(b)):
            continue
        low = [x for x in range(m) if x not in b][:j]
        assert all(x < y for x, y in zip(low, b))
        p = {0: 1}
        for x, y in zip(low, b):
            p = {a | bit: s*v for a, v in p.items() for bit, s in ((1 << x, -1), (1 << y, 1))}
        assert max(p) == sum(1 << x for x in b)
        if j:
            assert all(sum(v for a, v in p.items() if a & u == u) == 0 for u in levels[j-1])
        v = [p.get(x, 0) for x in base]
        assert [sum(x*y for x, y in zip(row, v)) for row in Q] == [
            (-1)**j * factorial(m-2*j)*x for x in v]
        count += 1
    assert count == len(base)-(len(levels[j-1]) if j else 0)
    return _k_signature(Q)


def _k_mix_check(cd):
    # A central series variable is implicit. Its exponent is the excess
    # word degree, with c of degree one and d of degree two.
    def mul(*args):
        out = {}
        for choices in product(*(p.items() for p in args)):
            word, val = '', 1
            for u, x in choices:
                word, val = word+u, val*x
            out[word] = out.get(word, 0)+val
        return out

    def add(*args):
        return {w: sum(p.get(w, 0) for p in args)
                for w in set().union(*args)}

    def cut(p, k):
        return {w: a for w, a in p.items() if len(w) <= k}

    a, b, one = {'a': 1}, {'b': 1}, {'': 1}
    c = add(a, b)
    d = add(mul(a, b), mul(b, a))
    h = Fraction(1, 2)
    W = add(one, mul({'': h}, add(c, d)))
    A, B, change = add(one, mul(W, b)), add(one, mul(a, W)), mul(a, W, b)
    phi_a, phi_b = add(a, change), add(b, change)
    V = add(one, c, mul({'': h}, add(mul(c, c), d, mul(c, d), mul(d, c))))
    assert cut(mul(A, B), 3) == V
    assert cut(mul(A, add(phi_a, phi_b)), 4) == cut(mul(add(c, mul(W, d)), A), 4)
    assert cut(mul(A, add(mul(phi_a, phi_b), mul(phi_b, phi_a))), 5) == cut(mul(V, d, A), 5)

    # Reproduce the two-factor cd index by insertion alone.
    v = {'': 1, 'c': 1, 'cc': h, 'd': h, 'cd': h, 'dc': h}
    table = {'c': {'c': 1, 'd': 1, 'cd': h, 'dd': h},
             'd': mul(v, {'d': 1})}

    def insert(p, k):
        def deg(w):
            return len(w)+w.count('d')
        target = deg(next(iter(p)))+k
        out = {}
        for word, coeff in p.items():
            expanded = mul(*(table[t] for t in word), v)
            for u, val in expanded.items():
                if deg(u) == target:
                    out[u] = out.get(u, 0)+coeff*val*(2 if k == 3 else 1)
        return out

    first = {'cc': 1, 'd': 4}
    assert add(insert(insert(insert(first, 1), 1), 1),
               mul({'': 6}, insert(first, 3))) == cd


def verify_kls():
    _k_rank_checks()
    total = 0
    for r in range(1, 7):
        total += _k_incidence([(3, r)])[0]
    for factors in ([(5, 2)], [(3, 2), (1, 1)], [(3, 2), (3, 3)]):
        size, cd = _k_incidence(factors)
        total += size
        assert min(cd.values()) > 0
    assert cd == {'ccccc': 1, 'cccd': 13, 'dccc': 13, 'cdcc': 54,
                  'ccdc': 54, 'cdd': 93, 'ddc': 93, 'dcd': 82}
    _k_mix_check(cd)
    sig = {(m, j): _k_boolean_hr(m, j) for m in range(8) for j in range(1+m//2)}
    for b, slots in ((7, ()), (0, (0,)), (1, (5,)), (0, (1, 2)), (1, (2, 4))):
        n = b+3*len(slots)
        z = tuple(comb(b, i) for i in range(b+1))
        gam = (1,)
        for s in slots:
            z = _k_mul(z, _k_closed(3, 1+s)[1])
            gam = _k_mul(gam, (1, 6*s))
        assert z == z[::-1]
        observed = []
        for k in range(n//2+1):
            assert z[k] == sum(c*comb(n-2*h, k-h) for h, c in enumerate(gam) if h <= k)
            measured = sum((-1)**h*c*sig[n-2*h, k-h] for h, c in enumerate(gam) if h <= k)
            observed.append(measured)
            assert measured == sum((-1)**i*(z[i]-(z[i-1] if i else 0)) for i in range(k+1))
        if slots == (1, 2):
            assert z == (1, 24, 159, 272, 159, 24, 1)
            assert observed == [1, -22, 113, 0]
    print("KLS, flags and forms:", total, "intervals,", len(sig), "Boolean signatures")

# Symbolic Hecke and cell checks. A sparse vector key is (basis index, v-exponent).


def _h86_add(a, b, mult=1, shift=0):
    for (x, e), c in b.items():
        key = (x, e+shift)
        d = a.get(key, 0)+mult*c
        if d:
            a[key] = d
        else:
            a.pop(key, None)
    return a


def _h86_mv(op, i, a):
    # Compute T first. h=-T/v and U=h+v are derived, not independent inputs.
    b = {}
    for (x, e), c in a.items():
        if x == i:
            _h86_add(b, {(i+1, e): c})
        elif x == i+1:
            _h86_add(b, {(i, e+2): c, (i+1, e+2): c, (i+1, e): -c})
        else:
            _h86_add(b, {(x, e+2): c})
    if op == 'T':
        return b
    if op == 'pi':
        return {(x, e): -c for (x, e), c in b.items() if e == 0}
    assert op in ('h', 'U')
    h = _h86_add({}, b, -1, -1)
    return _h86_add(h, a, 1, 1) if op == 'U' else h


def _h86_act(op, word, a):
    for i in reversed(word):
        a = _h86_mv(op, i, a)
    return a


def _h86_m(i):
    return {(i, -i): (-1)**i}


def _h86_r(i):
    return _h86_add(_h86_m(i+1), _h86_m(i), 1, 1)


def _h86_trace(op, word, n):
    out = {}
    for j in range(n):
        col = _h86_act(op, word, {(j, 0): 1})
        _h86_add(out, {(0, e): c for (x, e), c in col.items() if x == j})
    return out


def _h86_loop(word, n):
    if not word:
        return {(0, 0): n}
    gaps = [abs(x-y) for x, y in zip(word, word[1:]+word[:1])]
    if max(gaps) > 1:
        return {}
    k = gaps.count(0)
    return {(0, k-2*i): comb(k, i) for i in range(k+1)}


def _h86_relations(n):
    indices = range(n-1)
    for i in indices:
        for x in range(n):
            f = {(x, 0): 1}
            t = _h86_mv('T', i, f)
            rhs = _h86_add(_h86_add(dict(t), t, -1, 2), f, -1, 2)
            assert _h86_add(rhs, _h86_mv('T', i, t)) == {}
            p = _h86_mv('pi', i, f)
            assert _h86_mv('pi', i, p) == p
            u = _h86_mv('U', i, f)
            assert u == _h86_add({}, _h86_mv('U', i, {(i, 0): 1}),
                                  (x == i)-(x == i+1))
            assert _h86_mv('U', i, u) == _h86_add(_h86_add({}, u, 1, 1), u, 1, -1)
            for j in indices:
                if abs(i-j) == 1:
                    assert _h86_act('U', (i, j, i), f) == u
                    for op in ('T', 'pi', 'h'):
                        assert _h86_act(op, (i, j, i), f) == _h86_act(op, (j, i, j), f)
                if abs(i-j) > 1:
                    for op in ('T', 'pi', 'h', 'U'):
                        assert _h86_act(op, (i, j), f) == _h86_act(op, (j, i), f)
        assert _h86_mv('U', i, _h86_m(0)) == (_h86_r(0) if i == 0 else {})
        for j in indices:
            r = _h86_r(i)
            if i == j:
                expected = _h86_add(_h86_add({}, r, 1, 1), r, 1, -1)
            else:
                expected = r if abs(i-j) == 1 else {}
            assert _h86_mv('U', i, _h86_r(j)) == expected
    for length in range(5):
        for word in product(indices, repeat=length):
            assert _h86_trace('U', word, n) == _h86_loop(word, n)
            expected = {}
            for mask in range(1 << length):
                sub = tuple(i for j, i in enumerate(word) if mask & (1 << j))
                _h86_add(expected, _h86_loop(sub, n), (-1)**len(sub), 2*length-len(sub))
            assert _h86_trace('T', word, n) == expected
            zero_trace = n if not word else int(len(set(word)) == 1)
            assert _h86_trace('pi', word, n).get((0, 0), 0) == zero_trace
            assert expected.get((0, 0), 0) == (-1)**length*zero_trace


def _h86_left(i, w):
    return tuple(i+1 if j == i else i if j == i+1 else j for j in w)


def _h86_standard(i, a, bar=False):
    # Left action of C_s, or of bar(h_s), in the standard basis.
    out = {}
    for (w, e), c in a.items():
        ascent = w.index(i) < w.index(i+1)
        _h86_add(out, {(_h86_left(i, w), e): c})
        if bar:
            if ascent:
                _h86_add(out, {(w, e+1): c, (w, e-1): -c})
        else:
            _h86_add(out, {(w, e+(1 if ascent else -1)): c})
    return out


def _h86_cells(n):
    one = tuple(range(n))
    indices = range(n-1)
    length = {w: sum(a > b for i, a in enumerate(w) for b in w[i+1:])
              for w in permutations(one)}
    order = sorted(length, key=length.get)
    basis, bars, words, interval, images = {}, {}, {}, {}, {}
    chain = [one]
    for i in indices:
        chain.append(_h86_left(i, chain[-1]))
    for w in order:
        if w == one:
            words[w], interval[w] = (), {one}
            bars[w] = {(w, 0): 1}
            a = {(w, 0): 1}
        else:
            i = next(i for i in indices if w.index(i) > w.index(i+1))
            u = _h86_left(i, w)
            words[w] = (i,)+words[u]
            interval[w] = interval[u] | {_h86_left(i, x) for x in interval[u]}
            bars[w] = _h86_standard(i, bars[u], bar=True)
            a = _h86_standard(i, basis[u])
            # Clear each nonpositive coefficient with a bar-symmetric multiple.
            for y in reversed(basis):
                bad = [(e, c) for (x, e), c in a.items() if x == y and e <= 0]
                for e, c in bad:
                    _h86_add(a, basis[y], -c, e)
                    if e:
                        _h86_add(a, basis[y], -c, -e)
        assert len(words[w]) == length[w] and a[w, 0] == 1
        bar, image = {}, {}
        for (x, e), c in a.items():
            assert (x == w and e == 0) or (x in interval[w]-{w} and e > 0)
            _h86_add(bar, bars[x], c, -e)
            _h86_add(image, _h86_act('h', words[x], _h86_m(0)), c, e)
        assert bar == a
        assert image == (_h86_m(0) if w == one else
                         _h86_r(chain.index(w)-1) if w in chain else {})
        images[w], basis[w] = image, a
    edges = {w: set() for w in order}
    for w in order:
        for i in indices:
            a = _h86_standard(i, basis[w])
            action = {}
            for y in reversed(order):
                coeff = [(e, c) for (x, e), c in a.items() if x == y]
                if coeff:
                    edges[w].add(y)
                for e, c in coeff:
                    _h86_add(a, basis[y], -c, e)
                    _h86_add(action, images[y], c, e)
            assert not a and action == _h86_mv('U', i, images[w])
    reach = {}
    for w in order:
        seen, todo = {w}, [w]
        while todo:
            new = edges[todo.pop()]-seen
            seen.update(new)
            todo.extend(new)
        reach[w] = seen
    cells = {frozenset(y for y in reach[w] if w in reach[y]) for w in order}
    assert frozenset({one}) in cells and frozenset(chain[1:]) in cells
    assert sorted(map(len, cells)) == {2: [1, 1], 3: [1, 1, 2, 2],
                                       4: [1, 1, 2, 2]+[3]*6}[n]


def verify_hecke():
    for n in range(2, 7):
        _h86_relations(n)
    for n in range(2, 5):
        _h86_cells(n)

# Independent run and partial-cover transfers for heterogeneous substitution.


def _sub_powers(a, limit):
    n = len(a)
    w = [[[int(i == j) for j in range(n)] for i in range(n)]]
    for _ in range(limit):
        w.append([[sum(w[-1][h][j] for h in a[i]) for j in range(n)]
                  for i in range(n)])
    return w


def _sub_walks(base, children, blocks, a):
    n = len(a)
    limit = 2*n + 1
    powers = [_sub_powers(h, limit) for h in children]
    direct = _sub_powers(a, limit)
    runs = []
    for k in range(limit + 1):
        # A single run, or a shorter walk, one join, and the final run.
        out = [[0]*n for _ in a]
        for b, block in enumerate(blocks):
            for i, u in enumerate(block):
                for j, v in enumerate(block):
                    out[u][v] = powers[b][k][i][j]
            exits = [v for c, other in enumerate(blocks) if b in base[c] for v in other]
            for s in range(k):
                ends = list(map(sum, zip(*powers[b][k-1-s])))
                for u in range(n):
                    count = sum(runs[s][u][v] for v in exits)
                    for v, multiplicity in zip(block, ends):
                        out[u][v] += count * multiplicity
        assert out == direct[k]
        runs.append(out)


def _sub_orbits(p, masks):
    # Record vertex supports, refining the cycle lengths obtained by adding
    # the sizes of successive disjoint blocks in a permutation orbit.
    remaining = set(range(len(p)))
    cycles = []
    while remaining:
        i = min(remaining)
        size = support = 0
        while i in remaining:
            remaining.remove(i)
            support |= masks[i]
            size += masks[i].bit_count()
            i = p[i]
        assert support.bit_count() == size
        cycles.append(support)
    return tuple(sorted(cycles))


def _sub_direct(a):
    counts = Counter()
    n = len(a)
    for p in permutations(range(n)):
        if all(i == j or j in a[i] for i, j in enumerate(p)):
            supports = _sub_orbits(p, [1 << i for i in range(n)])
            counts[tuple(s for s in supports if s.bit_count() > 1)] += 1
    return counts


def _sub_states(h, labels):
    # Pick every internal partial injection. A vertex on no chosen arc
    # may be unused or exposed as a singleton. Other components are forced.
    for p in product(*[(-1, *row) for row in h]):
        heads = [j for j in p if j >= 0]
        if len(heads) != len(set(heads)):
            continue
        paths, cycles, isolated = [], [], []
        remaining = set(range(len(h)))
        for i in sorted(remaining - set(heads)):
            mask = 0
            while i >= 0:
                remaining.remove(i)
                mask |= 1 << labels[i]
                i = p[i]
            (isolated if mask.bit_count() == 1 else paths).append(mask)
        while remaining:
            i = min(remaining)
            mask = 0
            while i in remaining:
                remaining.remove(i)
                mask |= 1 << labels[i]
                i = p[i]
            cycles.append(mask)
        for mask in range(1 << len(isolated)):
            yield cycles, paths + [s for i, s in enumerate(isolated) if mask >> i & 1]


def _sub_transfer(base, children, blocks):
    counts = Counter()
    states = [_sub_states(h, labels) for h, labels in zip(children, blocks)]
    for state in product(*states):
        internal = [s for cycles, _ in state for s in cycles]
        owners = [b for b, (_, paths) in enumerate(state) for _ in paths]
        masks = [s for _, paths in state for s in paths]
        targets = [{j for j, c in enumerate(owners) if c in base[b]} for b in owners]

        def join(p, used):
            if len(p) == len(masks):
                crosses = _sub_orbits(p, masks)
                counts[tuple(sorted((*internal, *crosses)))] += 1
                return
            for j in targets[len(p)] - used:
                join(p + (j,), used | {j})

        join((), set())
    return counts


def verify_substitution():
    unit, edge, twins = ((),), ((1,), ()), ((), ())
    triangle = ((1,), (2,), (0,))
    square = ((1,), (2,), (3,), (0,))
    diamond = ((1, 2), (3,), (3,), ())
    returning = ((1, 2), (3,), (3,), (0,))
    cases = ((triangle, (triangle, diamond, unit)),
             (square, (edge, unit, square, unit)),
             (triangle, (edge, twins, triangle)),
             (returning, (twins, edge, unit, triangle)),
             (diamond, (unit, edge, twins, triangle)))
    for base, children in cases:
        blocks = []
        n = 0
        for h in children:
            blocks.append(tuple(range(n, n + len(h))))
            n += len(h)
        a = tuple(frozenset([blocks[b][j] for j in row] +
                            [v for c in base[b] for v in blocks[c]])
                  for b, h in enumerate(children) for row in h)
        _sub_walks(base, children, blocks, a)
        direct = _sub_direct(a)
        assert direct[()] == 1 and direct == _sub_transfer(base, children, blocks)
        if base == triangle and children[1] == twins:
            assert any(len(t) == 2 for t in direct)
            assert any(len(t) == 1 and t[0].bit_count() == 6 for t in direct)
    print("Substitution:", len(cases), "heterogeneous endpoint and cycle-cover transfers")
# Local trace laws and strict comparisons on the two prime families.


def sep_polys(A, q, law):
    """Return rows w_i in ascending powers of u, including the common baseline."""
    assert law in ('A', 'B') and q >= 2 and A
    d = tuple(map(len, A))
    degree = max(1, 2*max(d)-1)
    rows = []
    for i, row in enumerate(A):
        w = [1] + [0]*degree
        if law == 'A':
            multiplicity = {}
            for j in row:
                for k in A[j]:
                    multiplicity[k] = multiplicity.get(k, 0)+1
            for j in row:
                e = d[i]+d[j]-2
                gain = 8*q*sum(1+3*(multiplicity[k]-1) for k in A[j])
                w[e] += gain
                w[e+1] -= gain
        elif row:
            e = d[i]-1
            gain = 8*q*sum(comb(d[j], 2) for j in row)
            w[e] += gain
            w[e+1] -= gain
        rows.append(tuple(w))
    return tuple(rows)


def _sep_incoming(A):
    incoming = [set() for _ in A]
    for i, row in enumerate(A):
        for j in row:
            incoming[j].add(i)
    return tuple(map(frozenset, incoming))


def sep_bernstein(A, q, law):
    """Column-indexed Bernstein coefficients of unnormalized slacks on [0,1/(512q)]."""
    rows = sep_polys(A, q, law)
    degree = len(rows[0])-1
    total = tuple(map(sum, zip(*rows)))
    transform = tuple(tuple(Fraction(comb(i, j),
                                        comb(degree, j)*(512*q)**j)
                            for j in range(i+1)) for i in range(degree+1))
    cache = {}
    columns = []
    for j, tails in enumerate(_sep_incoming(A)):
        a = tuple(total[e]-rows[j][e]-q*sum(rows[i][e] for i in tails)
                  for e in range(degree+1))
        if a not in cache:
            b = tuple(sum(c*x for c, x in zip(coefficients, a))
                      for coefficients in transform)
            # Invert the Bernstein expansion coefficientwise in the original u.
            assert all(a[k] == comb(degree, k)*(512*q)**k*sum(
                (-1)**(k-t)*comb(k, t)*b[t] for t in range(k+1))
                       for k in range(degree+1))
            cache[a] = b
        columns.append(cache[a])
    return tuple(columns)


def _sep_example(q, m, split):
    assert m % 4 == 0 and m >= 128*q
    L, p = m//4, q+1
    n = m+L+1
    z = n-(q+2)
    S = set(range(1, L+1))
    if split:
        S = set(range(1, p+1)) | {p+2*t for t in range(1, L-p+1)}
    K = set(range(1, n))-S
    A = [{i+1} for i in range(n-1)]+[{z}]
    for i in K:
        A[i].add(0)
    A = tuple(map(frozenset, A))
    I = _sep_incoming(A)
    assert len(S) == L and len(K) == m and set(range(z-1, n)) <= K
    assert I[0] == K and all((i+1) % n in A[i] for i in range(n))
    assert {len(row) for row in A} == {1, 2}
    assert {len(col) for col in I} == {1, 2, m}
    assert len(A[0]) != len(I[0])
    # All nonincreasing edges hit 0 or z. Test returns there through q+2.
    assert all(i < j or j in (0, z) for i, row in enumerate(A) for j in row)
    for start in (0, z):
        layer = {start}
        for length in range(1, q+3):
            layer = {y for x in layer for y in A[x]}
            if length <= q+1:
                assert start not in layer
        if start == z:
            assert start in layer
    # With 0 outside, the predecessor of the least member splits every pair.
    assert all(A[x-1]-{0} == {x} for x in range(1, n))
    # With 0 inside, each next vertex is forced, even at the exceptional z.
    assert all(I[x] == {x-1} for x in range(1, n) if x != z)
    assert I[z] == {z-1, n-1} and 0 not in I[z] and z > 1
    # Pillar 34. A stranded reverse predecessor and a cycle inside I(0).
    assert n-1 in K and I[n-1] <= K
    assert all(x in I[0] and (x+1 if x+1 < n else z) in A[x]
               for x in range(z, n))
    # Uniform, both Pillar 80 pointings, and all factor-two laws.
    assert 1+q*m > n and (q-1)*len(K) > 2*len(S)
    # No g-cycle, so B=A. The chosen row restriction contains I_{m-1}.
    pivots = {x+1 for x in K if x != n-1}
    assert len(pivots) == m-1 and 1+q*len(pivots) > n
    assert all(A[x] & pivots == {x+1} for x in K if x != n-1)
    # Pillar 50 incidence action keeps the projected row fixed at every probe.
    assert all(q > 1 and any(i in I[y] for y in A[i]) for i in range(n))
    # Every probe of the graph's own incidence quandle fixes the row name.
    # Apply the translations to all initial colors modulo g for one charged exit.
    for x, row in enumerate(A):
        y = min(row)
        for c in range(q+1):
            for step in (0, 1):
                point = (x, (c+step) % (q+1))
                assert int(point[0] == y)+q*int(y in A[point[0]]) == q > 1
    # Positive control with omissions. Use C_{q+1} labeled by the first p vertices
    # after 0. Check every centered short sum against the centered diagonal.
    labels = set(range(1, p+1))
    assert labels <= S
    for y, tailset in enumerate(I):
        tails = tailset & labels
        if tails:
            assert len(tails) == 1
            x, = tails
            center = x % p
            target = {0} | ({(y-1-center) % p} if y in labels else set())
            assert y not in labels or center == y-1
            assert all((r*(x-1-center)) % p not in target for r in range(1, q+1))
    runs = sum(i+1 not in S for i in S)
    assert runs == (1+L-p if split else 1)
    for law in ('A', 'B'):
        rows = sep_polys(A, q, law)
        hits = {i for i in S if (i+1 in S) == (law == 'A')}
        assert len(hits) == (L-runs if law == 'A' else runs)
        assert all(w[0] == 1+8*q*(i in hits or (i == 0 and law == 'A')) for i, w in enumerate(rows))
        b = sep_bernstein(A, q, law)
        assert b[0][0] == L-(q-1)*m+8*q*len(hits)
        if (law == 'B') == split:
            assert all(min(column) > 0 for column in b)
        else:
            assert b[0][0] < 0


def verify_separation():
    for q in range(2, 11):
        for m in (128*q, 160*q):
            for split in (False, True):
                _sep_example(q, m, split)

# Blindness and endpoint recovery.


def _blind_reverse(a):
    return tuple(frozenset(i for i, row in enumerate(a) if j in row)
                 for j in range(len(a)))


def _blind_graph(q, opposite):
    x = ((0, 1, 2), (0, 3, 4), (1, 5), (3, 6), (2,), (4,), (5,), (6,))
    y = ((0, 1, 4), (0, 2, 3), (1, 5), (4, 6), (2,), (3,), (5,), (6,))
    h = [set() for _ in range(23)]
    for i in range(8):
        h[i].update(8 + e for e in x[i])
        for e in y[i]:
            h[8 + e].add(15 + i)
    h = tuple(map(frozenset, h))
    if opposite:
        h = _blind_reverse(h)
    phases = [tuple(range(23)), (23,), (24, 25)]
    phases.extend((i + 23,) for i in range(3, q + 5))
    a = tuple(frozenset(phases[(k + 1) % len(phases)]) |
              (h[i] if not k else frozenset())
              for k, phase in enumerate(phases) for i in phase)
    return h, phases, a


def _blind_modules(a, phases):
    # Intersection of all modules containing a pair, by adjoining distinguishers.
    n = len(a)
    at = _blind_reverse(a)
    block = [set(phase) for phase in phases for _ in phase]
    for u in range(n):
        for v in range(u):
            hull, todo = {u, v}, [v]
            while todo:
                z = todo.pop()
                extra = ((a[u] ^ a[z]) | (at[u] ^ at[z])) - hull
                hull.update(extra)
                todo.extend(extra)
            if v in block[u]:
                assert hull <= block[u]
            else:
                assert len(hull) == n
    sizes = tuple(map(len, phases))
    assert sizes != (sizes[0],) + sizes[:0:-1]


def _blind_colours(a, phases):
    # Sufficient finite data for every length, before any sums over full laps.
    phase = [k for k, b in enumerate(phases) for _ in b]
    b = tuple(frozenset(j for j in row if phase[i] == phase[j])
              for i, row in enumerate(a))
    bt = _blind_reverse(b)
    colours = [(phase[i], len(b[i]), len(bt[i])) for i in range(len(a))]
    def paths(i, j):
        return (int(i == j), int(j in b[i]), len(b[i] & bt[j]))
    assert not any(b[z] for row in b for y in row for z in b[y])
    return [(c, sorted((d, paths(i, j), paths(j, i))
                       for j, d in enumerate(colours))) for i, c in enumerate(colours)]


def _blind_powers(a, q):
    n = len(a)
    at = _blind_reverse(a)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    series = [[[] for _ in a] for _ in a]
    degrees = [[] for _ in a]
    for k in range(2 * n + 1):
        for i, row in enumerate(power):
            degrees[i].append((sum(row), sum(r[i] for r in power)))
            for j, value in enumerate(row):
                series[i][j].append(value)
            if 0 < k <= q:
                assert row[i] == 0
        power = [[sum(row[r] for r in pred) for pred in at] for row in power]
    assert all(any(s) for row in series for s in row)
    rooted = [(degrees[i], sorted((series[i][j], series[j][i]) for j in range(n)))
              for i in range(n)]
    return rooted


def _blind_paths(h):
    # Vertex-disjoint path partitions by singleton, edge and triple counts.
    # Partial matchings to middle vertices are independent on the two sides.
    def masks(side):
        counts = Counter()
        def visit(i, used, mask):
            if i == 15:
                counts[mask] += 1
                return
            visit(i + 1, used, mask)
            for x in side[i] - used:
                visit(i + 1, used | {x}, mask | (1 << (i - 8)))
        visit(8, set(), 0)
        return counts

    left, right = masks(_blind_reverse(h)), masks(h)
    counts = Counter()
    for x, u in left.items():
        for y, v in right.items():
            edges, triples = (x ^ y).bit_count(), (x & y).bit_count()
            counts[(23 - 2 * edges - 3 * triples, edges, triples)] += u * v
    assert counts[23, 0, 0] == 1 and counts[21, 1, 0] == 28
    assert counts[20, 0, 1] == 28
    return counts


def _blind_cycles(a, phases):
    # Every cycle traverses the singleton phase 1, so this includes every
    # nonempty partial cycle cover and counts each once.
    anchor, = phases[1]
    counts = Counter()
    stack = [(anchor, frozenset((anchor,)))]
    while stack:
        u, support = stack.pop()
        for v in a[u]:
            if v == anchor:
                counts[support] += 1
            elif v not in support:
                stack.append((v, support | {v}))
    length = len(phases)
    assert Counter(map(len, counts.elements())) == {
        length: 46, length + 1: 56, length + 2: 56}
    return counts


def _blind_cycle_law(q, diag, direction):
    # Compose the affine recurrences around the cycle, then close.
    n = len(diag)
    intercept, slope = Fraction(0), Fraction(1)
    for k in range(n):
        t = diag[(direction * k) % n]
        intercept, slope = (1 - t * intercept) / q, -t * slope / q
    x = [Fraction(0)] * n
    x[0] = intercept / (1 - slope)
    for k in range(n - 1):
        i = (direction * k) % n
        x[(i + direction) % n] = (1 - diag[i] * x[i]) / q
    assert min(x) > 0
    assert all(diag[i] * x[i] + q * x[(i + direction) % n] == 1
               for i in range(n))
    return x


def _blind_game(a, phases, q, opposite):
    cover = (1, 2, 3, 5, 6) if opposite else (2, 4, 5, 6)
    independent = (0, 4, 5, 6, 7) if opposite else (4, 5, 6, 7)
    source, sink = (15, 0) if opposite else (0, 15)
    assert all(a[source + i] & {8 + j for j in cover} for i in range(8))
    assert all(sum(8 + j in a[source + i] for i in independent) <= 1 for j in range(7))
    t = Fraction(q, 8 * q + len(cover))
    diag = [t] + [Fraction(1, len(b)) for b in phases[1:]]
    w, p = _blind_cycle_law(q, diag, 1), _blind_cycle_law(q, diag, -1)
    assert sum(w) == sum(p)
    x = [Fraction(0)] * len(a)
    y = x.copy()
    for i in range(8):
        x[sink + i], y[sink + i] = w[0] * t, p[0] * t
    for j in cover:
        x[8 + j] = w[0] * t / q
    for i in independent:
        y[source + i] = p[0] * t / q
    for k, phase in enumerate(phases[1:], 1):
        for i in phase:
            x[i], y[i] = w[k] / len(phase), p[k] / len(phase)
    assert min(x + y) >= 0 and sum(x) == sum(y) == sum(w)
    assert min(x[i] + q * sum(x[j] for j in row)
               for i, row in enumerate(a)) == 1
    assert max(y[i] + q * sum(y[j] for j in row)
               for i, row in enumerate(_blind_reverse(a))) == 1
    return 1 / sum(x)


def _blind_marker(h):
    leaves = {next(iter(row)) for row in h if len(row) == 1}
    return any(len(row) == 3 and len(row & leaves) >= 2 for row in h)


def verify_blindness():
    h, _, _ = _blind_graph(2, False)
    assert _blind_paths(h) == _blind_paths(_blind_reverse(h))
    # Both internal DAGs have the same underlying edges and no flag triple.
    undirected = [row | rev for row, rev in zip(h, _blind_reverse(h))]
    assert sum(map(len, undirected)) == 56
    assert all(not (undirected[x] & undirected[y]) for x, row in enumerate(h) for y in row)
    assert not _blind_marker(h) and _blind_marker(_blind_reverse(h))
    for q in range(2, 10):
        _, phases, a = _blind_graph(q, False)
        _, _, b = _blind_graph(q, True)
        for graph in (a, b):
            _blind_modules(graph, phases)
        assert _blind_cycles(a, phases) == _blind_cycles(b, phases)
        match = [*range(15, 23), *range(8, 15), *range(8), *range(23, len(a))]
        match[11], match[12] = match[12], match[11]
        assert sorted(match) == list(range(len(a)))
        for left, right in ((_blind_colours(a, phases), _blind_colours(b, phases)),
                            (_blind_powers(a, q), _blind_powers(b, q))):
            assert all(left[i] == right[j] for i, j in enumerate(match))
        assert (10 in a[0]) and (match[10] not in b[match[0]])
        assert 1 > _blind_game(a, phases, q, False) > _blind_game(b, phases, q, True)
    print("Blindness: paired endpoint series, modules, paths, cycles and exact saddle laws passed.")

# Local bimodule forms and their directed compressions.
def poly_sum(*terms):
    ret = Counter()
    for f in terms:
        ret.update(f)
    return {m: c for m, c in ret.items() if c}


def poly_mul(*terms):
    a = {(0, 0, 0): 1}
    for b in terms:
        p = Counter()
        for x, c in a.items():
            for y, d in b.items():
                p[tuple(r+s for r, s in zip(x, y))] += c*d
        a = {m: c for m, c in p.items() if c}
    return a


def divdiff(i, a):
    # (f-s_i f)/(x_i-x_{i+1}) by the finite geometric sum.
    out = Counter()
    for m, c in a.items():
        x, y = m[i:i+2]
        for r in range(min(x, y), max(x, y)):
            t = m[:i]+(r, x+y-1-r)+m[i+2:]
            out[t] += c if x > y else -c
    return {m: c for m, c in out.items() if c}


def verify_forms():
    one = {(0, 0, 0): 1}
    x, y, z = ({e: 1} for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
    negz = {(0, 0, 1): -1}
    assert divdiff(0, poly_sum(y, negz)) == {(0, 0, 0): -1}
    terms = [one, x, y, z, poly_mul(x, x), poly_mul(y, z)]
    for b, c, d, h in product(terms, repeat=4):
        # The adjoint identity on tensor monomials, outer left factors omitted.
        inner = divdiff(0, poly_mul(d, h))
        left = divdiff(0, poly_sum(
            poly_mul(b, y, divdiff(1, poly_mul(c, inner))),
            poly_mul(b, divdiff(1, poly_mul(negz, c, inner)))))
        assert left == poly_mul(divdiff(0, poly_mul(b, c)), inner)
    for m in range(8):
        for u, v in product(range(1 << m), repeat=2):
            # Rank-one middle coefficient, reduced modulo all positive invariants.
            trace = 1
            for j in range(m):
                power = ((u >> j) & 1)+((v >> j) & 1)
                trace *= power % 2
            assert trace == int(v == (1 << m)-1-u)
    for m in range(1, 11):
        # Adjacent-path differences form a basis of the sum-zero space.
        gram = [[-sum(((u == i)-(u == i+1))*((u == j)-(u == j+1))
                      for u in range(m)) for i in range(m-1)] for j in range(m-1)]
        assert _k_signature(gram) == 1-m
        assert 1-3*_k_signature(gram) == sum(_k_closed(3, m)[0])
        # Independently eliminate the sign-reversed tridiagonal matrix.
        tri = [[Fraction(-v) for v in row] for row in gram]
        det = 1
        for i, row in enumerate(tri):
            det *= row[i]
            if i+1 < len(tri):
                tri[i+1][i+1] -= tri[i+1][i]*row[i+1]/row[i]
        assert det == m
    print('Local forms: divided differences, gap pairings and exchange ranks passed.')


def check_marked(a, q):
    # Reconstruct the score matrix from the excess first primitive dimensions.
    n = len(a)
    score = [[0]*n for _ in a]
    for i, row in enumerate(a):
        for j in range(n):
            z = _k_closed(3, 1+int(j in row))[1]
            excess = z[1]-z[0]-2
            assert excess % 6 == 0
            score[i][j] = int(i == j)+q*(excess//6)
        assert score[i] == [int(i == j)+q*int(j in row) for j in range(n)]
    return score


def verify_recovery():
    # Independently compare the augmented clock multiplicities in each rooted deck.
    for q in range(2, 9):
        _, phases, a = _blind_graph(q, False)
        _, _, b = _blind_graph(q, True)
        pi = [*range(15, 23), *range(8, 15), *range(8), *range(23, len(a))]
        pi[11], pi[12] = pi[12], pi[11]
        assert check_marked(a, q)[0][10] == q
        assert check_marked(b, q)[pi[0]][pi[10]] == 0
        for cut in [(), *phases]:
            def decks(g):
                rows = [row.difference(cut) if i not in cut else frozenset()
                        for i, row in enumerate(g)]
                d = list(map(len, rows))
                result = []
                for i, row in enumerate(rows):
                    counts = Counter(k for j in row for k in rows[j])
                    result.append((sorted((d[j], counts[k]) for j in row for k in rows[j]),
                                   sorted(d[j] for j in row)))
                return result
            left, right = decks(a), decks(b)
            assert all(left[i] == right[j] for i, j in enumerate(pi))
        for law in 'AB':
            left, right = sep_polys(a, q, law), sep_polys(b, q, law)
            assert all(left[i] == right[j] for i, j in enumerate(pi))
        # Multiplexed versions. A group's direction is repeated 2^j times.
        for r in range(1, 7):
            last = 1
            for mask in range(1 << r):
                mass = sum((1 << j)*(8+Fraction(4+((mask >> j) & 1), q))
                           for j in range(r))
                assert mass == ((1 << r)-1)*(8+Fraction(4, q))+Fraction(mask, q)
                diag = [1/mass]+[Fraction(1, len(phase)) for phase in phases[1:]]
                w = _blind_cycle_law(q, diag, 1)
                p = _blind_cycle_law(q, diag, -1)
                value = 1/sum(w)
                assert sum(w) == sum(p) and last > value > 0
                last = value
        # Local sensitivity to path collisions and branching.
        merged = graph(5, ((0, 1), (0, 2), (1, 3), (2, 3)))
        split = graph(5, ((0, 1), (0, 2), (1, 3), (2, 4)))
        fork = graph(5, ((0, 1), (0, 2), (1, 3), (1, 4)))
        for g in (merged, split, fork):
            assert list(map(sum, rows_from(g, 0, 3))) == [1, 2, 2, 0]
        assert [sep_polys(g, q, 'A')[0][1] for g in (merged, split)] == [64*q, 16*q]
        assert [sep_polys(g, q, 'B')[0][1] for g in (split, fork)] == [0, 8*q]
    print("Recovery: paired primitive pins, maximal cuts and 1-6 independent switches passed.")

# Structural contributions of the pointed KLS coefficient and the sign projection.
def verify_projections():
    for q in range(2, 11):
        h = 16*(q-1)
        d = (q+1)*h-1
        m = 16*(11*q+4)
        k = h+2+3*d
        r = k+m
        n = r+2

        def hub(i):
            return h+2+3*(i-1)

        a = [set() for _ in range(n)]
        for i in range(h+2):
            a[i].add(i+1)
        for j in range(1, d+1):
            t = hub(j)
            a[t].update([t+1, t+2])
            a[t+1].add(t+3)
            a[t+2].add(t+3)
        for i in range(k, r):
            a[i].update([0, i+1])
        a[r].update([r+1, hub(2)])
        a[r+1].update([hub(1), hub(3)])
        a = tuple(map(frozenset, a))
        assert k == hub(d+1) and set(range(k, r)) == _sep_incoming(a)[0]
        assert max(map(len, _sep_incoming(a)[1:])) == 3
        assert (q-1)*m == (11*q+4)*h == 3*d+3+(8*q+1)*h
        assert all(len(row) == 2 for row in a[k:])
        # Compute F from its two-step definition before taking the Bernstein transform.
        f = [[0]*3 for _ in a]
        flat = [[0]*3 for _ in a]
        for x, row in enumerate(a):
            mult = Counter(w for y in row for w in a[y])
            for y in row:
                for w in a[y]:
                    i = len(row)+len(a[y])-2
                    f[x][i] += 3*mult[w]-2
                    flat[x][i] += 1
        for poly, count in ((f, 12), (flat, 6)):
            assert all(p == [0, 1, 2] for p in poly[k:r])
            assert list(map(sum, zip(*(poly[1:k]+poly[r:])))) == [h, count*d+2, 8]
        assert 6*d+2-(q-1)*m-h < 0
        b = sep_bernstein(a, q, 'A')
        assert b[0][0] == 0 and min(b[0][1:]) > 0
        assert all(min(col) > 0 for col in b[1:])
        assert all(all(y > x or y in (0, hub(1), hub(2), hub(3)) for y in row)
                   for x, row in enumerate(a))
        for anchor in (0, hub(1), hub(2), hub(3)):
            assert all(not layer[anchor] for layer in list(rows_from(a, anchor, q))[1:])
        # The second family uses one private return per old returning tail.
        m = 640*q
        length = m//10
        p, n = q+1, m+length+1
        s = set(range(1, p+1)) | {p+2*j for j in range(1, length-p+1)}
        tails = sorted(set(range(1, n))-s)
        z = n-(q+2)
        a = [{i+1} for i in range(n-1)]+[{z}]+[{0} for _ in tails]
        for j, x in enumerate(tails):
            a[x].update([0, n+j])
        a = tuple(map(frozenset, a))
        assert len(tails) == m and set(range(z, n)) <= set(tails)
        assert len(_sep_incoming(a)[0]) == 2*m
        for anchor in (0, z):
            assert all(not layer[anchor] for layer in list(rows_from(a, anchor, q))[1:])
        assert all(min(col) > 0 for col in sep_bernstein(a, q, 'B'))
        assert sum(i+1 not in s for i in s) == length-p+1
        for rank in (lambda t: t*t, lambda t: t*(t+1)//2):
            w = [1+8*q*sum(rank(len(a[j])) for j in row) if len(row) == 1 else 1
                 for row in a]
            assert sum(w[i] for i in s) < (q-1)*sum(w[i] for i in _sep_incoming(a)[0])
    print("Projection controls: removing the pointed P term or sign projection changes the decision.")

# Additional checks for the endpoint and reconstruction statements.
def nonsingular_solution(rows, n):
    matrix = [list(map(Fraction, row)) for row in rows]
    assert len(matrix) == n
    for col in range(n):
        pivot = next((j for j in range(col, n) if matrix[j][col]), None)
        if pivot is None:
            return None
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        scale = matrix[col][col]
        matrix[col] = [x/scale for x in matrix[col]]
        for j in range(n):
            if j != col and matrix[j][col]:
                multiple = matrix[j][col]
                matrix[j] = [x-multiple*y for x, y in zip(matrix[j], matrix[col])]
    return tuple(row[-1] for row in matrix)


def pinned_value(a, q):
    # Enumerate active constraints in the column game with matrix read via (50).
    m = check_marked(a, q)
    n = len(m)
    eq = [1]*n+[0, 1]
    tests = [row+[-1, 0] for row in m]
    tests.extend([int(i == j) for i in range(n+1)]+[0] for j in range(n+1))
    tests.append([0]*n+[-1, -q])
    optimum = None
    for active in combinations(tests, n):
        x = nonsingular_solution([eq, *active], n+1)
        if x is not None and all(sum(c*y for c, y in zip(row, x)) >= row[-1]
                                 for row in tests):
            if optimum is None or optimum < x[-1]:
                optimum = x[-1]
    assert optimum is not None
    return optimum


def verify_tables():
    h, _, _ = _blind_graph(2, False)
    ht = _blind_reverse(h)
    assert [[len(h[i] & ht[j]) for j in range(15, 23)] for i in range(8)] == [
        [int(v) for v in row] for row in ('22101000', '22010100', '10200010',
                                         '01010101', '01001000', '10010000',
                                         '00100010', '00010001')]
    for side in (h, ht):
        assert all(len(side[i]) == 2 for i in range(8, 15))
    assert [sorted((len(h[u]) for u in ht[i]), reverse=True) for i in range(8, 15)] == [
        [3, 3], [3, 2], [3, 1], [3, 2], [3, 1], [2, 1], [2, 1]]
    assert [sorted((len(ht[u]) for u in h[i]), reverse=True) for i in range(8, 15)] == [
        [3, 3], [3, 2], [3, 1], [3, 1], [3, 2], [2, 1], [2, 1]]
    for q in range(2, 8):
        assert pinned_value(graph(3, ()), q) == Fraction(1, 3)
        assert pinned_value(graph(3, ((0, 1), (1, 2))), q) == Fraction(q, q+1)
        assert pinned_value(graph(4, ((0, 1), (1, 3))), q) == Fraction(q, 2*q+1)
    for q in range(2, 6):
        assert pinned_value(circle(q+1), q) == 1
    print('Internal multiplicity tables and active-constraint recovery passed.')


def main():
    assert __debug__ and sys.dont_write_bytecode
    here = Path(__file__).resolve().parent
    assert not list(here.rglob('__pycache__'))
    verify_kls()
    verify_forms()
    verify_hecke()
    print('Symbolic Hecke, zero specialization, TL traces and KL cells passed.')
    verify_substitution()
    verify_clocks()
    verify_separation()
    print('Both Bernstein laws and strict comparisons on 36 strong prime graphs passed.')
    verify_projections()
    verify_blindness()
    verify_recovery()
    verify_tables()
    assert not list(here.rglob('__pycache__'))
    print('PASS. Exact arithmetic, no bytecode artifacts.')


if __name__ == '__main__':
    main()
