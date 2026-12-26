#!/usr/bin/env python3
"""Exact finite audits for DATG 32. Run unoptimized with -B -W error.

All ranks use the rationals or a stated prime field. Length cutoffs
refer only to finite tests, never to the definition of the path category.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def rank(rows, p=0):
    """Sparse elimination, with arbitrary comparable coordinate labels."""
    pivots = {}
    for row in rows:
        v = {j: (a % p if p else Fraction(a)) for j, a in row.items() if a}
        while v:
            j = min(v)
            a = v.pop(j)
            if not a:
                continue
            if j not in pivots:
                inv = pow(a, -1, p) if p else 1 / a
                pivots[j] = {i: b*inv % p if p else b*inv for i, b in v.items()}
                break
            for i, b in pivots[j].items():
                c = v.get(i, 0) - a*b
                v[i] = c % p if p else c
    return len(pivots)


def cycle_ext(U, V):
    """Input entries are (tail dimension, arrow matrix) on the free cycle."""
    n = len(U)
    rows = []
    for i, (u, v) in enumerate(zip(U, V)):
        j = (i+1) % n
        for a in range(V[j][0]):
            for b in range(u[0]):
                row = {(i, c, b): v[1][a][c] for c in range(v[0])}
                row.update({(j, a, c): -u[1][c][b] for c in range(U[j][0])})
                rows.append(row)
    r = rank(rows)
    c0 = sum(u[0]*v[0] for u, v in zip(U, V))
    c1 = sum(u[0]*V[(i+1) % n][0] for i, u in enumerate(U))
    assert len(rows) == c1
    return c0-r, c1-r


def verify_intervals():
    pairs = 0
    for q, d in product((2, 5, 7, 11), (1, 2, 4)):
        n = q*d+1
        lengths = {0}
        for _ in range(q):
            lengths = {h+s for h in lengths for s in range(1, d+1)}
            assert min(lengths) > 0 and max(lengths) < n
        # Matrix order multiplication, including long paths.
        for x, h, k in product(range(n), range(2*n+1), (0, 1, d, n-1, n+1)):
            a, y = divmod(x+h, n)
            b, z = divmod(y+k, n)
            assert (a+b, z) == divmod(x+h+k, n)
            assert a >= int(y < x) and b >= int(z < y)
        # The bimodule resolution on a fixed path is the interval of cuts.
        for h in range(2*n+1):
            assert rank([{i: 1, i+1: -1} for i in range(h)]) == h
        for a in range(3):
            diffs = [{(i, a): -1, ((i+1) % n, a): 1} for i in range(n)]
            assert rank(diffs) == n-1
        simples = [[(int(i == x), [[]] if (i+1) % n == x else [])
                    for i in range(n)] for x in range(n)]
        for x, U in enumerate(simples):
            for y, V in enumerate(simples):
                assert cycle_ext(U, V) == (int(x == y), int((x+1) % n == y))
                pairs += 1
        line = [(1, [[1]])]*n
        for t in (0, 1, 2):
            J = [(2, [[1, 0], [0, 1]])]*(n-1) + [(2, [[t, 1], [0, t]])]
            assert cycle_ext(line, J) == (int(t == 1),)*2
            assert cycle_ext(J, J) == (2, 2)
        # T has contrast multiplier 1/2. Its powers distinguish competitors.
        for s in range(1, d+1):
            a = Fraction(1, 2**s)
            assert 0 < a < 1 and (s == d or a > Fraction(1, 2**d))
        assert 1+q*d == n and Fraction(1+q, n) <= 1
    print("Intervals: 12 orders,", pairs, "vertex Ext pairs, Euler and HH ranks")


def poset_ext(level, U, V):
    """Normalized Ext bar on the ordinal sum of antichains.

    U,V are convex supports with identity maps on the support. Internal
    faces compose, outer faces apply the source and target actions.
    """
    vertices = list(level)
    chains = [(x,) for x in vertices]
    dims, ranks = [], [0]
    while chains:
        selected = [a for a in chains if a[0] in U and a[-1] in V]
        dims.append(len(selected))
        if len(chains[0]) > 1:
            rows = []
            for a in selected:
                row = {}
                for i in range(len(a)):
                    b = a[:i]+a[i+1:]
                    if b[0] in U and b[-1] in V:
                        row[b] = (-1)**i
                rows.append(row)
            ranks.append(rank(rows))
        chains = [a+(x,) for a in chains for x in vertices if level[a[-1]] < level[x]]
    ranks.append(0)
    betti = {j: d-ranks[j]-ranks[j+1] for j, d in enumerate(dims)}
    assert min(betti.values()) >= 0
    return +Counter(betti)


def tensor(*factors):
    result = Counter({0: 1})
    for factor in factors:
        new = Counter()
        for i, a in result.items():
            for j, b in factor.items():
                new[i+j] += a*b
        result = +new
    return result



def verify_substitution():
    # Base is the free chain. Its positive gaps are just single arrows.
    tests = 0
    for widths in ([(2,), (3,), (2,)], [(2,), (2, 3), (2,)],
                   [(2, 2), (2,), (2, 2)], [(1,), (1,), (2,), (1,)]):
        fibers, level, reduced = [], {}, []
        for i, block in enumerate(widths):
            f = {(i, a, j): len(level)+a
                 for a, width in enumerate(block) for j in range(width)}
            level.update(f)
            fibers.append(f)
            w = poset_ext(f, f, f)
            w[0] -= 1
            reduced.append(+w)
        for i, f in enumerate(fibers):
            for j, g in enumerate(fibers):
                for U, V in product([{x} for x in f]+[set(f)], [{y} for y in g]+[set(g)]):
                    actual = poset_ext(level, U, V)
                    if i > j:
                        prediction = Counter()
                    elif i == j:
                        prediction = poset_ext(f, U, V)
                    else:
                        prediction = tensor(poset_ext(f, U, f), {j-i: 1},
                                            *reduced[i+1:j], poset_ext(g, g, V))
                    assert actual == prediction
                    tests += 1
        # Arbitrary convex intervals of the base, including the constant.
        base = dict(enumerate(range(len(fibers))))
        supports = [set(range(i, j+1)) for i in base for j in base if j >= i]
        for U, V in product(supports, repeat=2):
            actual = poset_ext(level, {x for x in level if x[0] in U},
                               {x for x in level if x[0] in V})
            pred = poset_ext(base, U, V)
            for i in base:
                for j in range(i, len(fibers)):
                    pred += tensor(poset_ext(base, U, {i}), {j-i: 1},
                                   *reduced[i:j+1], poset_ext(base, {j}, V))
            assert actual == pred
            tests += 1
        for U in supports:
            lifted = {x for x in level if x[0] in U}
            for i, f in enumerate(fibers):
                for x in f:
                    left, right = Counter(), Counter()
                    for j in range(i, len(fibers)):
                        left += tensor(poset_ext(f, {x}, f), {j-i: 1}, *reduced[i+1:j+1],
                                       poset_ext(base, {j}, U))
                    for j in range(i+1):
                        right += tensor(poset_ext(base, U, {j}), {i-j: 1},
                                        *reduced[j:i], poset_ext(f, f, {x}))
                    assert left == poset_ext(level, {x}, lifted)
                    assert right == poset_ext(level, lifted, {x})
                    tests += 2
    print("Substitution:", tests, "bar comparisons (internal, mixed, pullback)")
    # For a cyclic base and discrete fibres, fix the *total advance* h.
    # Unrolling the normalized bar gives one colour choice at each
    # retained internal time, including when the endpoints coincide.
    sectors = 0
    for q, width, bound in ((2, 2, 7), (5, 2, 7), (2, 3, 6)):
        n = q+1
        for h in range(1, bound+1):
            levels = {(i, j): i for i in range(h+1)
                      for j in range(width if 0 < i < h else 1)}
            assert poset_ext(levels, {(0, 0)}, {(h, 0)}) == {h: (width-1)**(h-1)}
            sectors += 1
        assert bound >= n
    print("Cyclic substitutions:", sectors, "fixed-advance bar sectors")


def verify_leray():
    # Bipartite base with all forward joins and discrete fibres.
    for sizes, targets in [((2, 3), (2, 1)), ((1, 3, 2), (2, 3, 1))]:
        a, b, m = sum(sizes), sum(targets), len(sizes)

        def incidence(s):
            edges = [{i: -1, s+j: 1} for i in range(s) for j in range(b)]
            r = rank(edges)
            return s+b-r, len(edges)-r

        source = [incidence(s) for s in sizes]
        assert all(x == 1 for x, _ in source)
        # A connected source comma restricts its constant to each sink sheet.
        restrictions = [{i: -1, m+j: 1} for i in range(m) for j in range(b)]
        d = rank(restrictions)
        e00, e10, e01 = m+b-d, len(restrictions)-d, sum(y for _, y in source)
        assert (e00, e10+e01) == incidence(a)
        assert (e10, e01) == ((m-1)*(b-1), (a-m)*(b-1))
        print("Comma Leray E2 (00,10,01):", (e00, e10, e01))


def shift(v, step):
    return v[-step:] + v[:-step]


def diff(u, v, p):
    return [(a-b) % p for a, b in zip(u, v)]


def vec_rank(vectors, p):
    return rank((dict(enumerate(v)) for v in vectors), p)


def verify_periods_and_descent():
    # Resolution for a finite cyclic group and its Hom into two modules.
    for k, p in product((2, 3, 5, 6, 10), (2, 3, 5, 7)):
        basis = [[int(i == j) for j in range(k)] for i in range(k)]
        aug = [diff(shift(x, 1), x, p) for x in basis]
        norm = [[sum(x) % p]*k for x in basis]
        assert vec_rank(aug, p) == k-1 and vec_rank(norm, p) == 1
        assert all(sum(x) % p == 0 for x in aug)
        assert all(shift(x, 1) == x for x in norm)
        # Apply Hom into the trivial module by evaluating each translated
        # generator against the equivariant functional (coefficient sum).
        d = vec_rank([[sum(column)] for column in aug], p)
        nrm = vec_rank([[sum(column)] for column in norm], p)
        ranks = [0] + [d, nrm]*7
        for i in range(1, 14):
            assert 1-ranks[i]-ranks[i+1] == int(k % p == 0)
        if k % p == 0:
            # g=1+J with J^2=0. N=kI+binom(k,2)J.
            def jordan(x):
                return [(x[0]+x[1]) % p, x[1]]

            J, norms = [], []
            for e in ([1, 0], [0, 1]):
                orbit = [e]
                for _ in range(k):
                    orbit.append(jordan(orbit[-1]))
                assert orbit[-1] == e
                J.append(diff(orbit[1], e, p))
                norms.append([sum(a) % p for a in zip(*orbit[:-1])])
            assert 2-vec_rank(J, p)-vec_rank(norms, p) == 1-int(k*(k-1)//2 % p != 0)
    for q, k, p in ((2, 2, 2), (5, 5, 5), (7, 3, 7), (8, 6, 2)):
        n, h = q+1, (q+1)*k
        basis = [[int(i == j) for j in range(h)] for i in range(h)]

        def delta(f):
            return diff(shift(f, -1), f, p)

        def N(f):
            return [sum(f[i::n]) % p for i in range(n)]*k

        def D(f):
            return diff(shift(f, n), f, p)

        assert vec_rank(map(delta, basis), p) == h-1
        assert vec_rank(map(D, basis), p)+vec_rank(map(N, basis), p) == h
        assert all(D(delta(v)) == delta(D(v)) and N(delta(v)) == delta(N(v))
                   for v in basis)
        e = basis[0]
        assert sum(e) == 1 and D([1]*h) == [0]*h
        if k % p == 0:
            # Lift the first horizontal boundary through delta, then take
            # the next one. These are the two possible d2 zigzags.
            for first, second in ((D, N), (N, D)):
                w = first(e)
                f = [0]
                for t in w[:-1]:
                    f.append((f[-1]+t) % p)
                assert delta(f) == w
                obstruction = second(f)
                assert len(set(obstruction)) == 1 and obstruction[0] != 0
        else:
            assert N([1]*h)[0] != 0
    print("Cyclic block: 20 field/period pairs, 4 covers, both d2 parities")


def cylinder_resolution(q, k, L=4):
    """Finite subcomplexes of every residual vertex resolution, over Z.

    L bounds the horizontal count of upper paths staying upstairs. Through-y
    bases are always retained. The first horizontal, if present, costs one.
    """
    m, H = 2*q+1, q+1
    M = k*m
    y = H+1, 0
    vertices = [(0,i) for i in range(m)] + [
        (r,j) for r in range(1,H+1) for j in range(M)] + [y]

    def basis(x, limit):
        r, j = x
        if x == y:
            for z in vertices:
                yield 0, z
        elif r == 0:
            for z in vertices:
                if z != y and z[1] % m >= j:
                    yield 0, z
        else:
            for z in vertices:
                yield -1, z   # go to y, then take the unique y-basis word
            for h in range(limit+1):
                for s in range(r, H+1):
                    yield h, (s, (j+h) % M)

    def prefix(x, u, p):
        if x == u:             # empty remainder of a linear term
            return p
        r, j = x
        h, z = p
        if x == y:
            return 0, z
        if r == 0:
            if u[0] == 0 or 0 <= h < m-j:
                return 0, z
            return None        # seam or a subsequent trip to y
        if u == y or h < 0:
            return -1, z
        return h + int(r == u[0]), z

    totals = [0,0,0]
    ext_totals = [0,0,0]
    for x in vertices:
        r, j = x
        # (first arrow head, competing head or zero, relation endpoint)
        rel = []
        if x == y:
            heads = [(0,0)]
        elif r == 0:
            a = (0,j+1) if j+1 < m else None
            heads = [a] if a else []
            for i in range(j,M,m):
                heads.append((1,i))
                rel.append(((1,i),a,(1,(i+1)%M)))
        else:
            h = r,(j+1)%M
            v = (r+1,j) if r < H else y
            heads = [h,v]
            rel = [(h,v,(r+1,h[1]) if r < H else y)]
        # Apply Hom(-,S_z) for all z. Surviving linear terms are detected
        # from the relation endpoints, independently of the path ranks.
        for z in set(heads) | {end for _, _, end in rel} | {x}:
            local = [(u, v) for u, v, end in rel if end == z]
            linear = rank([{w: sign for w, sign in ((u, 1), (v, -1)) if w == z}
                           for u, v in local])
            e0, e1, e2 = int(x == z), heads.count(z)-linear, len(local)-linear
            assert e1 == int(z in heads and z != y)
            assert e2 == int(bool(local) and r < H)
            assert e0-e1+e2 == int(x == z)-heads.count(z)+len(local)
            for degree, dim in enumerate((e0, e1, e2)):
                ext_totals[degree] += dim
        p0 = set(basis(x,L))
        d1 = {(u,p):prefix(x,u,p) for u in heads
              for p in basis(u,L-int(0 < r <= H and r == u[0]))}
        # Every d1 column is zero or a coordinate vector. Its image omits
        # precisely the identity. Each d2 column is a difference, including
        # differences from zero. Forest elimination proves independence.
        assert set(d1.values())-{None} == p0-{(0,x)}
        parent = {}
        def find(t):
            while t in parent:
                t = parent[t]
            return t
        n2 = 0
        for u,v,z in rel:
            for p in basis(z,L-1):
                left = (u,prefix(u,z,p))
                tail = prefix(v,z,p) if v else None
                right = (v,tail) if tail is not None else None
                assert d1[left] == (d1[right] if right else None)
                a,c = find(left),find(right)
                assert a != c
                parent[a] = c
                n2 += 1
        assert len(d1) == len(p0)-1+n2
        for idx, val in enumerate((len(p0),len(d1),n2)):
            totals[idx] += val
    assert ext_totals == [len(vertices), m+2*H*M, H*M]
    return tuple(totals), tuple(ext_totals)


def cylinder_normal_forms(q, k):
    """Check the group label and residual path type on every short word."""
    m, H = 2*q+1, q+1
    M, t = k*m, m-1
    y = (H+1,0)
    base = [(0,i) for i in range(m)]
    upper = [(r,j) for r in range(1,H+1) for j in range(M)]
    edges = {x:{} for x in base+upper+[y]}
    for x in base:
        edges[x][(0,(x[1]+1)%m)] = 1
    for r,j in upper:
        edges[(r,j)][(r,(j+1)%M)] = 1
        edges[(r-1,j if r>1 else j%m)][(r,j)] = 0
        if r == H:
            edges[(r,j)][y] = t-j
        if j == t:
            edges[(0,t)][(r,j)] = 0
    edges[(0,t)][y] = 0
    edges[y][(0,0)] = 1

    # None = group ideal. A nonnegative state is a path wholly within
    # upper rows, recorded by its horizontal count. -1 is the remaining
    # transient word, determined by its endpoints.
    def append(x, z, state):
        if state is None:
            return None
        if z == y:
            return -1 if state >= 0 else None
        if x[0] == z[0]:
            if state >= 0:
                return state+1
            if x[1] % m == t:
                return None
        return state

    words = 0
    for x in edges:
        layer = {x:(0, 0 if 0 < x[0] <= H else -1, 1)}
        seen = {}
        for _ in range(q):
            after = {}
            for u,(w,kind,count) in layer.items():
                for z,a in edges[u].items():
                    pair = (w+a)%M, append(u,z,kind)
                    assert z != x and seen.setdefault(z,pair) == pair
                    n = after[z][2] if z in after else 0
                    after[z] = (*pair,n+count)
                    words += count
            layer = after
    # Enter the ideal along e. Following all edges then reaches exactly
    # k compatible voltages per endpoint, including all k loops at y.
    todo, found = [(y,0)], {(y,0)}
    for x,w in todo:
        for z,a in edges[x].items():
            pair = z,(w+a)%M
            if pair not in found:
                found.add(pair)
                todo.append(pair)
    assert found == {(x,w) for x in edges for w in range(M)
                     if (w+t-(t if x == y else x[1]))%m == 0}
    return words


def verify_cylinders():
    cases = [(2,2),(5,3),(6,2)]
    words = sum(cylinder_normal_forms(q,k) for q,k in cases)
    dims = [cylinder_resolution(q,k,2*q+1) for q,k in cases]
    chains, exts = zip(*dims)
    print("Cylinders:", len(cases), "graphs,", words, "short words, chain dimensions",
          tuple(map(sum, zip(*chains))), "vertex Ext totals", tuple(map(sum, zip(*exts))))


def verify_morita():
    """Cut idempotents, full corner, and two exact games over the same cycle."""
    from fractions import Fraction as Rat
    from math import lcm

    def certify(q, out, w, p, value):
        # Check both strategies on the actual digraph in common denominators.
        assert min(w + p) >= 0 and sum(w) == sum(p) == 1
        assert len(out) == len(w) == len(p)
        den = lcm(value.denominator, *(z.denominator for z in w + p))
        u = [int(den * z) for z in w]
        v = [int(den * z) for z in p]
        columns = v.copy()
        rows = []
        for x, heads in enumerate(out):
            assert x not in heads and len(set(heads)) == len(heads)
            rows.append(u[x] + q * sum(u[y] for y in heads))
            for y in heads:
                columns[y] += q * v[x]
        assert min(rows) == den * value == max(columns)
        return out, w, p, value

    def rim(q, m, plus):
        # The line y,p,0,...,t is numbered 0,...,s-1 in that order.
        s = m + 2
        out = [{i+1} for i in range(s-1)] + [{1, 2}]
        for i in range(q, s):
            out[i].add(0)
            if plus and i > q:
                out[i].add(1)
        # Each defining relation respects the cut bit. A line path cannot
        # be touched by a nontrivial move, even in an extended context.
        for a in range(s):
            reach = {(a, False)}
            for j in range(1, q+1):
                reach = {(z, cut or z < y) for y, cut in reach for z in out[y]}
                assert all(z != a for z, _ in reach)
                if j == 2:
                    assert len(reach) == len({z for z, _ in reach})
                if j >= 2:
                    assert all(z not in out[a] or (cut and z < a)
                               for z, cut in reach)
        # Each spoke can expand into the next, including the long wrap.
        for i in range(q, s):
            route = [i, i+1, 0] if i+1 < s else [s-1, *range(2, q+1), 0]
            assert len(route)-1 <= q
            assert all(b in out[a] for a, b in zip(route, route[1:]))
        assert all({0, 1} <= out[i] for i in range(q+1, s) if plus or i == s-1)
        # Basis image of an arrow in M_s x k A_s is (E_ba, u E_ba).
        # Here u=1 on line paths and u=0 on cut paths. Check multiplication
        # on every composable pair, along with both bases' dimensions.
        basis = [[(s+b-a, b-a) if a <= b else (s+b-a,) for b in range(s)]
                 for a in range(s)]
        assert sum(len(entry) for row in basis for entry in row) == s*s+s*(s+1)//2
        for a in range(s):
            for b in range(s):
                for c in range(s):
                    for h in basis[a][b]:
                        for k in basis[b][c]:
                            end = a+h+k
                            assert end % s == c
                            length = (end if end < s else s + end % s) - a
                            assert length in basis[a][c]
                            u, v = int(a+h < s), int(b+k < s)
                            assert (1, u*v) == (1, int(a+length < s))
        if plus:
            law = [Rat(1, q+1)] * (q+1) + [Rat(0)] * (s-q-1)
            return certify(q, out, law, law, Rat(1))
        seq = [Rat(1, q)]
        for _ in range(q):
            seq.append((1-seq[-1])/q)
        mass = sum(seq)
        assert mass == 1 + (1-Rat(-1, q)**(q+1))/(q+1)**2
        w = seq + [Rat(0)] * (s-q-1)
        p = seq[q-1::-1] + [Rat(0), seq[q]] + [Rat(0)] * (s-q-2)
        return certify(q, out, [a/mass for a in w], [a/mass for a in p], 1/mass)

    def assemble(q, blocks, base, w, p, value):
        start = [0]
        for out, *_ in blocks:
            start.append(start[-1] + len(out))
        graph, primal, dual = [], [], []
        for i, (out, u, v, _) in enumerate(blocks):
            cross = [y for j in base[i] for y in range(start[j], start[j+1])]
            graph.extend([start[i]+y for y in heads] + cross for heads in out)
            primal.extend(w[i]*z for z in u)
            dual.extend(p[i]*z for z in v)
        return certify(q, graph, primal, dual, value)

    def corner(sizes):
        # Matrix units at advance 0 factor every diagonal idempotent
        # through the chosen representative. Check unit advances and laps too.
        n = len(sizes)

        def mul(f, g):
            x, y, h = f
            z, t, k = g
            assert y == z and (x[0]+h) % n == y[0] and (z[0]+k) % n == t[0]
            return x, t, h+k

        for i, size in enumerate(sizes):
            r = (i, 0)
            for a in range(size):
                x = (i, a)
                assert mul((x, r, 0), (r, x, 0)) == (x, x, 0)
                for h in (0, 1, n, n+1):
                    j = (i+h) % n
                    t, y = (j, 0), (j, sizes[j]-1)
                    assert mul(mul((x, r, 0), (r, t, h)), (t, y, 0)) == (x, y, h)

    cases = 0
    for q in (2, 5, 8):
        m, n, g = q+1, q+3, q+1
        small = rim(q, m, False)
        plus, w, p, _ = rim(q, m, True)
        s, a = m+2, small[3]
        uniform = [Rat(1, g)]*g
        inner = certify(q, [[(i+1) % g] for i in range(g)], uniform, uniform, Rat(1))
        large = assemble(q, [inner]*s, plus, w, p, Rat(1))
        masses, sizes = [], []
        r = Rat(-1, q)
        for d in (1, 2):
            blocks = [small if i in (0, d) else large for i in range(n)]
            t = [block[3] for block in blocks]
            sizes.append([len(block[0]) for block in blocks])
            corner(sizes[-1])

            def solution(direction):
                x = []
                for i in range(n):
                    prod = Rat(1)
                    acc = Rat(1)
                    for j in range(1, n):
                        prod *= t[(i-direction*j) % n]
                        acc += r**j * prod
                    x.append(acc/(q*(1-r**n*a*a)))
                assert all(t[i]*x[i] + q*x[(i+direction) % n] == 1 for i in range(n))
                return x

            x, y = solution(1), solution(-1)
            z = sum(x)
            assert z == sum(y)
            masses.append(z)
            graph, *_ = assemble(q, blocks, [[(i+1) % n] for i in range(n)],
                                 [b/z for b in x], [b/z for b in y], 1/z)
            assert min(map(len, graph)) == s + (1 if d == 1 else q+2)
            cases += 1
        assert sorted(sizes[0]) == sorted(sizes[1])
        assert all(sizes[0] != sizes[1][i:]+sizes[1][:i] for i in range(n))
        gap = (1-a)**2 * sum(r**j for j in range(2, n-1))/(q*(1-r**n*a*a))
        assert masses[0]-masses[1] == gap > 0
    print(f"Morita: cut multiplication, full corners, {cases} exact same-base games")


def verify_cones():
    """Flat stochastic systems on intervals and on the repeated prime gadget."""
    def matrix(a):
        return ((a, 1-a), (1-a, a))

    def mul(a, b):
        return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))
                           for j in range(2)) for i in range(2))

    reset, step = matrix(Fraction(1, 2)), matrix(Fraction(3, 4))
    assert mul(step, reset) == mul(reset, step) == mul(reset, reset) == reset
    # In odds r>0 the Hilbert derivative bound is D(r)-16r = 3(r-1)^2.
    a, b = (int(4*x) for x in step[0])
    assert (a*b, a*a+b*b-2*(a*a-b*b), a*b) == (3, -6, 3)
    assert all(min(row) > 0 and sum(row) == 1 for m in (step, reset)
               for row in m)
    assert all(sum(col) == 1 for m in (step, reset) for col in zip(*m))
    powers = [matrix(1)]
    for h in range(1, 10):
        powers.append(mul(step, powers[-1]))
        assert powers[h] == matrix(Fraction(2**h+1, 2**(h+1)))
        assert mul(powers[h], reset) == mul(reset, powers[h]) == reset

    def interior(sub, outer):
        lo, hi = sorted(outer[0])
        return (min(sub[0]) == max(sub[0]) == lo if lo == hi
                else lo < min(sub[0]) <= max(sub[0]) < hi)

    assert interior(reset, reset) and not interior(step, reset)
    assert all(not interior(powers[j], powers[d])
               for d in range(1, 10) for j in range(1, d))

    def bits(mask):
        while mask:
            low = mask & -mask
            yield low.bit_length()-1
            mask -= low

    pairs = 0
    cases = (2, 3, 4, 5, 6, 8)
    for q in cases:
        g = q+1
        n = 2*g*g
        full = (1 << n)-1

        def v(i, j):
            return 2*g*(i % g)+j

        old = [sum(1 << v(i, j) for j in range(g)) for i in range(g)]
        core = sum(old)
        # Bit 1 as a map label means step, bit 0 means reset.
        edges = [{} for _ in range(n)]
        for i in range(g):
            for j in range(2*g):
                row = edges[v(i, j)]
                row.update((v(i+1, k), 0) for k in range(g))
                if j < g:
                    row[v(i, (j+1) % g)] = 1
                else:
                    row[v(i, j+1 if j < 2*g-1 else 1)] = int(j < 2*g-1)
            edges[v(i, 0)][v(i+1, 2*g-1)] = 1
            edges[v(i, 1)][v(i, g)] = 1
        out = [sum(1 << y for y in row) for row in edges]
        inc = [sum(1 << x for x, row in enumerate(edges) if y in row)
               for y in range(n)]
        for adj in (out, inc):
            reached = pending = 1
            while pending:
                x = (pending & -pending).bit_length()-1
                pending ^= 1 << x
                pending |= adj[x] & ~reached
                reached |= pending
            assert reached == full

        for x, row in enumerate(edges):
            assert all(out[x] & out[y] for y in row)
            # Dynamic states (endpoint, bit) represent T^h or J at length h.
            states = {(x, 1)}
            for h in range(1, q+1):
                states = {(z, s & t) for y, s in states
                          for z, t in edges[y].items()}
                products = {}
                for z, s in states:
                    assert z != x
                    m = powers[h] if s else reset
                    if h == 2:
                        assert products.setdefault(z, m) == m
                    if z in row:
                        assert m == (step if row[z] else reset)
        for x in range(n):
            for y in range(x):
                # Close the pair under all vertices distinguishing it
                # from a fixed anchor, in either direction.
                closed = (1 << x) | (1 << y)
                pending = 1 << y
                while pending and closed != full:
                    low = pending & -pending
                    pending -= low
                    z = low.bit_length()-1
                    diff = (out[x] ^ out[z]) | (inc[x] ^ inc[z])
                    pending |= diff & ~closed
                    closed |= diff
                assert closed == full
                pairs += 1

        external = []
        for i, block in enumerate(old):
            nxt = old[(i+1) % g]
            union = 0
            for x in bits(block):
                assert out[x] & nxt == nxt
                union |= out[x]
                assert (out[x] & block).bit_count() == 1
                assert (inc[x] & block).bit_count() == 1
                for z, label in edges[x].items():
                    if (nxt >> z) & 1:
                        assert label == 0
                    elif not ((block >> z) & 1):
                        assert not interior(step if label else reset, reset)
            external.append(union & ~block)
            # The marker and u share a shortcut, forced to tie in rank one:
            # every arc of the private cycle has a common cone vertex.
            u, marker, r = v(i, 1), v(i, 2*g-1), v(i-1, 0)
            assert {marker, u} <= edges[r].keys() and u in edges[marker]
            cycle = [u, *range(v(i, g), marker+1), u]
            for x, y in zip(cycle, cycle[1:]):
                assert y in edges[x] and out[x] & out[y] & nxt == nxt
        for i in range(g):
            covered = old[i]
            for h in range(q):
                extra = external[(i+h) % g]
                assert not (covered & extra)
                covered |= extra
        # Uniform old primal. The private nonmarkers form an optimal
        # strict dual. The old dual also comes from the cluster windows.
        private = full ^ core ^ sum(1 << v(i, 2*g-1) for i in range(g))
        value = Fraction(q, g)
        assert private.bit_count() == g*q
        for x in range(n):
            inside = (core >> x) & 1
            dual = inside + q*(inc[x] & core).bit_count()
            score = inside + q*(out[x] & core).bit_count()
            private_score = ((private >> x) & 1) + q*(inc[x] & private).bit_count()
            assert Fraction(private_score, g*q) <= value <= Fraction(score, g*g)
            if inside:
                assert Fraction(private_score, g*q) == value
                assert dual == score == g*g
            else:
                assert dual < g*g and score < g*g
    print(f"cone systems: {len(cases)} strong primes, {pairs} pair closures, "
          "flatness, Hilbert bound, windows and exact values checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact assertions")
    verify_intervals()
    verify_substitution()
    verify_leray()
    verify_periods_and_descent()
    verify_cylinders()
    verify_cones()
    verify_morita()
    print("DATG 32: all exact checks passed")
