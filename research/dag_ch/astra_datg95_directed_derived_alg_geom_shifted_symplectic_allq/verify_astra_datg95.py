#!/usr/bin/env python3
"""Exact finite checks for DATG 95. Run with -B -W error, without -O."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial
import sys


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(c) for c in zip(*a)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(a, b):
    cols = transpose(b)
    return [[dot(r, c) for c in cols] for r in a]


def mv(a, v):
    return [dot(r, v) for r in a]


def plus(a, b, sign=1):
    return [[x + sign*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def reduce_matrix(a, width):
    rows = [list(map(F, row)) for row in a]
    pivots, det = [], F(1)
    for j in range(width):
        i = len(pivots)
        t = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if t is None:
            det = F(0)
            continue
        if i != t:
            rows[t], rows[i] = rows[i], rows[t]
            det *= -1
        b = rows[i][j]
        det *= b
        rows[i] = [x / b for x in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[j]:
                rows[k] = [x-row[j]*y for x, y in zip(row, rows[i])]
        pivots.append(j)
    return rows, pivots, det


def rank(a):
    return len(reduce_matrix(a, len(a[0]))[1]) if a else 0


def solve(a, b):
    n = len(a)
    rows, pivots, det = reduce_matrix([r+[s] for r, s in zip(a, b)], n)
    if len(pivots) < n:
        return None
    v = [r[-1] for r in rows]
    assert det and mv(a, v) == b
    return v


def matrix(graph, q=1, diag=0):
    return [[q*(j in row) + diag*(i == j) for j in range(len(graph))]
            for i, row in enumerate(graph)]


def interval(n, d=1):
    return [{(i+j) % n for j in range(1, d+1)} for i in range(n)]


def incoming(graph):
    rev = [set() for _ in graph]
    for i, row in enumerate(graph):
        for j in row:
            rev[j].add(i)
    return rev


def substitute(base, children):
    cells, owner = [], []
    for i, child in enumerate(children):
        cells.append(list(range(len(owner), len(owner)+len(child))))
        owner.extend([i]*len(child))
    graph = []
    for i, child in enumerate(children):
        cross = {v for j in base[i] for v in cells[j]}
        for row in child:
            graph.append(cross | {cells[i][j] for j in row})
    return graph, owner


def bits(row):
    return sum(1 << j for j in row)


def reach(graph, q, strong=True):
    n = len(graph)
    if strong:
        for adj in (graph, incoming(graph)):
            seen, stack = {0}, [0]
            while stack:
                for v in adj[stack.pop()]:
                    if v not in seen:
                        seen.add(v)
                        stack.append(v)
            assert len(seen) == n
    cur, reached = [1 << i for i in range(n)], [0]*n
    for j in range(1, q+2):
        new = []
        for row in graph:
            b = 0
            for v in row:
                b |= cur[v]
            new.append(b)
        cur = new
        on_cycle = {i for i, mask in enumerate(cur) if (mask >> i) & 1}
        if j <= q:
            assert not on_cycle
        if j < q:
            reached = [a | b for a, b in zip(reached, cur)]
    return sum(b.bit_count() for b in reached), on_cycle


def prime(graph):
    # Fix a. An included b forces every vertex distinguishing a and b.
    # Pair closure is reachability under these implications. For a=0
    # check strong connectivity off 0. For a>0 check that every b>a
    # reaches some earlier vertex, using one reverse traversal per a.
    n = len(graph)
    out, inc = list(map(bits, graph)), list(map(bits, incoming(graph)))
    full = (1 << n)-1
    for a in range(n-1):
        for forward in ((False,) if a else (True, False)):
            todo = (1 << a)-1 if a else 2
            seen = todo | (1 << a)
            while todo and seen != full:
                bit = todo & -todo
                b = bit.bit_length()-1
                if forward:
                    forced = (out[b] ^ out[a]) | (inc[b] ^ inc[a])
                else:
                    forced = ((inc[b] ^ (full if out[a] & bit else 0)) |
                              (out[b] ^ (full if inc[a] & bit else 0)))
                new = forced & ~seen
                seen |= new
                todo = (todo ^ bit) | new
            assert seen == full


def cycle_count(n, q):
    return sum(factorial(n) // (j*factorial(n-j))
               for j in range(2, min(n, q)+1))


def ambient(graph, q):
    # All cyclic monomial rows, using the least vertex as their first.
    n = len(graph)
    pivots, count = set(), 0
    for j in range(2, min(n, q)+1):
        for subset in combinations(range(n), j):
            for tail in permutations(subset[1:]):
                order = (subset[0],)+tail
                missing = [(a, b) for a, b in zip(order, order[1:]+order[:1])
                           if b not in graph[a]]
                assert missing
                count += 1
                if len(missing) == 1:
                    pivots.add(missing[0])
    assert count == cycle_count(n, q)
    assert len(pivots) == reach(graph, q)[0]
    powers, a = [], matrix(graph)
    cur = a
    for j in range(1, q+1):
        assert all(cur[i][i] == 0 for i in range(n))
        if j < q:
            powers.append([x for row in cur for x in row])
        cur = mul(a, cur)
    assert rank(powers) == q-1


def boolean_ambient():
    # Expand the inclusion-exclusion polynomial by collecting equal unions.
    for n in range(1, 5):
        arrows = [(i, j) for i in range(n) for j in range(n) if i != j]
        index = {a: 1 << i for i, a in enumerate(arrows)}
        N = len(arrows)
        for q in range(2, 6):
            cycles = []
            for k in range(2, min(n, q)+1):
                for vs in combinations(range(n), k):
                    for tail in permutations(vs[1:]):
                        w = (vs[0],)+tail
                        cycles.append(sum(index[a] for a in zip(w, w[1:]+w[:1])))
            assert len(cycles) == cycle_count(n, q)
            coeff = {0: 1}
            for c in cycles:
                for mask, z in list(coeff.items()):
                    addterm(coeff, mask | c, -z)
            expected = sum(z*(1 << (N-mask.bit_count())) for mask, z in coeff.items())
            actual = 0
            for mask in range(1 << N):
                rows = [0]*n
                for (i, j), bit in index.items():
                    if bit & mask:
                        rows[i] |= 1 << j
                cur = rows
                for _ in range(q):
                    if any((v >> i) & 1 for i, v in enumerate(cur)):
                        break
                    out = []
                    for row in rows:
                        dest = 0
                        for j in range(n):
                            if row >> j & 1:
                                dest |= cur[j]
                        out.append(dest)
                    cur = out
                else:
                    actual += 1
                    assert all((2*((mask >> i) & 1)-1)**2 == 1 for i in range(N))
            assert actual == expected


def check_complexes():
    # Degree slices of K(x_1,...,x_r,0,...,0). Work in multidegrees
    # with Koszul generators of weight one on coordinate factors.
    samples = 0
    for r in range(4):
        for excess in range(4):
            h = r+excess
            for weights in product(range(3), repeat=r):
                active = [i for i, v in enumerate(weights) if v]+list(range(r, h))
                groups = [list(combinations(active, j)) for j in range(h+1)]
                ranks = [0]
                for j in range(1, h+1):
                    prev = {term: i for i, term in enumerate(groups[j-1])}
                    d = [[0]*len(groups[j]) for _ in prev]
                    for c, word in enumerate(groups[j]):
                        for u, i in enumerate(word):
                            if i < r:
                                d[prev[word[:u]+word[u+1:]]][c] = (-1)**u
                    if j > 1 and d and last:
                        assert not any(any(row) for row in mul(last, d))
                    ranks.append(rank(d))
                    last = d
                ranks.append(0)
                betti = [len(block)-ranks[j]-ranks[j+1]
                         for j, block in enumerate(groups)]
                assert betti == [comb(excess, j)*int(not any(weights))
                                 for j in range(h+1)]
                assert sum((-1)**j*x for j, x in enumerate(betti)) == int(
                    not any(weights) and not excess)
                samples += 1
    cases = 0
    for q in range(2, 9):
        g = q+1
        graphs = [(interval(q*d+1, d), d) for d in range(1, 5)]
        tower = interval(g)
        for j in range(1, 4):
            graphs.append((tower, (g**j-1)//q))
            if j < 3:
                tower, _ = substitute(interval(g), [tower]*g)
        for graph, d in graphs:
            n, e = len(graph), sum(map(len, graph))
            assert e == n*d and n == 1+q*d
            assert all(len(r) == d for r in graph+incoming(graph))
            R, on = reach(graph, q)
            assert R == n*(n-1)-e and len(on) == n
            b = cycle_count(n, q)
            assert b >= R and e-(b-R) == n*(n-1)-b
            if n <= 14:
                M = matrix(graph, q, 1)
                assert solve(M, [1]*n) == solve(transpose(M), [1]*n) == [F(1, n)]*n
                assert rank([r+[-1] for r in M]+[[1]*n+[0]]) == n+1
                assert rank(M+[[1]*n]) == n
                incidence = [[int(j == v)-int(i == v) for v in range(n)]
                             for i, row in enumerate(graph) for j in row]
                assert rank(incidence) == n-1
                # Identity transports in rank 2 give four independent copies.
                if n <= 6:
                    gauge = [[coef*(a == c) for coef in row for c in range(4)]
                             for row in incidence for a in range(4)]
                    assert rank(gauge) == 4*(n-1)
                    assert 4*e-rank(gauge) == 4*(e-n+1)
            if n <= 9:
                ambient(graph, q)
            cases += 1
    print("Koszul multidegrees:", samples, "interval/tower profiles:", cases)


def chart_count(M, t):
    n = len(M)
    C = [r+s for r, s in zip(transpose(M), eye(n))]+[[1]*n+[0]*n]
    count = 0
    for subset in combinations(range(2*n), n+1):
        J = [[r[j] for j in subset] for r in C]
        x = solve(J, [t]*n+[1])
        if x and min(x) >= 0:
            count += 1
            N = n+1
            assert rank([[0]*N+r for r in transpose(J)]+[r+[0]*N for r in J]) == 2*N
            # Columns are bases of the two graph directions and annihilators.
            I = eye(N)
            assert rank([r+r for r in I]+[r+[0]*N for r in J]) == 2*N
            assert rank([[-v for v in r]+[0]*N for r in transpose(J)]+
                        [r+r for r in I]) == 2*N
    return count


def cover(M):
    n = len(M)
    best = None
    for k in range(1, n+1):
        for J in combinations(range(n), k):
            D = [[r[j] for j in J] for r in M]
            for I in combinations(range(n), k):
                x = solve([D[i] for i in I], [1]*k)
                if x and min(x) >= 0 and min(mv(D, x)) >= 1:
                    if best is None or sum(x) < best:
                        best = sum(x)
    return best


def check_gluing():
    for q in range(2, 8):
        h = q+1
        base = interval(h)
        children = [interval(h), [set(), set()], interval(h+1)] + [[set()]]*(h-3)
        graph, owner = substitute(base, children)
        n = len(graph)
        p = [[int(i == j) for j in range(h)] for i in owner]
        a0 = matrix(base)
        cross = mul(mul(p, a0), transpose(p))
        M = matrix(graph, q, 1)
        assert all(sum(row) == 1 for row in p)
        sizes = list(map(len, children))
        assert sum(map(len, graph)) == sum(sum(map(len, c)) for c in children) + sum(
            sizes[i]*sizes[(i+1) % h] for i in range(h))
        assert reach(graph, q)[0] == sum(reach(c, q, False)[0] for c in children) + sum(
            sizes[i]*sizes[(i+j) % h] for i in range(h) for j in range(1, q))
        D = [[M[i][j]-q*cross[i][j] for j in range(n)] for i in range(n)]
        factors = [matrix(c, q, 1) for c in children]
        assert [D[i][j] for i in range(n) for j in range(n) if owner[i] == owner[j]] == [
            x for block in factors for row in block for x in row]
        assert all(D[i][j] == 0 for i in range(n) for j in range(n) if owner[i] != owner[j])
        s = [sum(solve(c, [1]*len(c))) for c in factors]
        reduced = [[int(i == j)+q*s[i]*a0[i][j] for j in range(h)] for i in range(h)]
        ans = solve(M, [1]*n)
        assert mv(transpose(p), ans) == solve(reduced, s)
        det = reduce_matrix(reduced, h)[2]
        for c in factors:
            det *= reduce_matrix(c, len(c))[2]
        assert reduce_matrix(M, n)[2] == det and det % q == 1
        glue = [row+[q*x for x in ar] for row, ar in zip(D, mul(p, a0))]
        glue += [[-x for x in row]+er for row, er in zip(transpose(p), eye(h))]
        assert rank(glue) == n+h
        for r in (1, 2, 3):
            b = q-1
            virtual = (sum(map(len, graph))-n)*r*r-b
            child = sum((sum(map(len, c))-len(c))*r*r-b for c in children)
            assert virtual == child+sum(map(sum, cross))*r*r+(h-1)*b
        # A second level tests associativity on actual labeled rows.
        leaves = [interval(2, 0) if j % 3 == 0 else [set()] for j in range(n)]
        nested = [substitute(c, [leaves[j] for j, i in enumerate(owner) if i == k])[0]
                  for k, c in enumerate(children)]
        assert substitute(base, nested)[0] == substitute(graph, leaves)[0]
        x, y = list(range(n)), [i*i-3 for i in range(n)]
        sx, sy = mv(transpose(p), x), mv(transpose(p), y)
        ax, ay = ([F(z, m) for z, m in zip(sums, sizes)] for sums in (sx, sy))
        assert dot(x, y) == dot(sx, ay)+dot(
            [z-ax[i] for z, i in zip(x, owner)], [z-ay[i] for z, i in zip(y, owner)])
        if q <= 4:
            small, _ = substitute(base, [[set(), set()]]+[[set()]]*q)
            reduced_game = matrix(base, q, 1)
            reduced_game[0][0] = F(1, 2)
            assert cover(matrix(small, q, 1)) == cover(reduced_game)
            for n0 in (h, h+1):
                C = matrix(interval(n0), q, 1)
                assert cover(C) == F(n0, h)
                assert chart_count(C, F(h, n0)) > 0
                assert not chart_count(C, F(h, n0)-F(1, 11))
    print("Heterogeneous substitution, virtual degrees and conormal bases passed")



# Polynomial tests use monomial (x exponents, p exponents) in the normal algebra.
def addterm(poly, key, a):
    poly[key] = poly.get(key, 0)+a
    if not poly[key]:
        del poly[key]


def star(f, g, order=None):
    out = {}
    for (a, b), u in f.items():
        for (c, d), v in g.items():
            for alpha in product(*(range(min(i, j)+1) for i, j in zip(b, c))):
                if order is not None and sum(alpha) != order:
                    continue
                coeff = u*v
                for i, j, z in zip(b, c, alpha):
                    coeff *= comb(i, z)*comb(j, z)*factorial(z)
                key = tuple(tuple(i+j-z for i, j, z in zip(r, s, alpha))
                            for r, s in ((a, c), (b, d)))
                addterm(out, key, coeff)
    return out


def current(M):
    basis = list(map(tuple, eye(len(M))))
    return {(basis[i], basis[j]): x for i, row in enumerate(M)
            for j, x in enumerate(row) if x}


def difference(a, b):
    poly = a.copy()
    for i, v in b.items():
        addterm(poly, i, -v)
    return poly


def trace_on(f, r):
    value = 0
    for (a, b), u in f.items():
        if a != b:
            continue
        for ex in product(range(r+1), repeat=len(a)):
            if sum(ex) == r:
                term = u
                for i, j in zip(ex, a):
                    term *= comb(i, j)*factorial(j)
                value += term
    return value


def odd_op(poly, hess=None):
    # Either the BV Laplacian or the Koszul differential for a quadratic W.
    out = {}
    for (a, odd), v in poly.items():
        for k, j in enumerate(odd):
            rest = odd[:k]+odd[k+1:]
            if hess is None:
                if a[j]:
                    r = list(a)
                    r[j] -= 1
                    addterm(out, (tuple(r), rest), (-1)**k*a[j]*v)
            else:
                for i, x in enumerate(hess[j]):
                    r = list(a)
                    r[i] += 1
                    addterm(out, (tuple(r), rest), (-1)**k*x*v)
    return out


def check_quantization():
    f = {((1, 0), (2, 1)): 1, ((0, 2), (0, 1)): -2}
    h = {((3, 1), (0, 2)): 2, ((0, 0), (1, 1)): 1}
    j = {((2, 3), (1, 0)): 3}
    assert star(star(f, h), j) == star(f, star(h, j))
    for l in range(2, 7):
        obstruction = {}
        for a in range(1, l):
            term = difference(star(star(f, h, l-a), j, a), star(f, star(h, j, l-a), a))
            for key, v in term.items():
                addterm(obstruction, key, v)
        left = difference(star(f, star(h, j, l), 0), star(star(f, h, 0), j, l))
        right = difference(star(star(f, h, l), j, 0), star(f, star(h, j, 0), l))
        assert difference(left, right) == obstruction
        if l == 2:
            assert obstruction
        # Independent tensor expansion (21).
        other = {}
        for (a, b), u in f.items():
            for (c, d), v in h.items():
                for r in range(l+1):
                    blocks = [star({((a[i],), (b[i],)): 1},
                                   {((c[i],), (d[i],)): 1}, s)
                              for i, s in enumerate((r, l-r))]
                    for (k1, v1), (k2, v2) in product(*(w.items() for w in blocks)):
                        addterm(other, (k1[0]+k2[0], k1[1]+k2[1]), u*v*v1*v2)
        assert other == star(f, h, l)
    for q in range(2, 8):
        M = matrix(interval(3, 0), q, 1)
        M[0][1] = M[1][2] = q
        W = [[0]*3+row for row in M]+[row+[0]*3 for row in transpose(M)]
        assert rank(W) == 6
        for mask in range(64):
            a = {(tuple(range(6)), tuple(i for i in range(6) if mask >> i & 1)): 1}
            assert not odd_op(odd_op(a)) and not odd_op(odd_op(a, W), W)
            assert not difference(odd_op(odd_op(a, W)),
                                  {k: -v for k, v in odd_op(odd_op(a), W).items()})
        C = [[1, q, 0, 0], [0, 1, 0, 0], [0]*4, [0]*4]
        L = [[0]*4, [0]*4, [1, 0, 0, 0], [F(1, 2), F(1, 2), 0, 0]]
        H = difference(star(current(L), current(C)), star(current(C), current(L)))
        U = mul(L, C)
        assert H == current(U)
        Q = {k: F(v, 2) for k, v in star(H, H).items()}
        sq = star({(b, a): v for (a, b), v in Q.items()}, Q)
        G = mul(transpose(U), U)
        d, B = occupations(G)
        assert 2*trace_on(sq, 2) == B
        for i, row in enumerate(eye(4)):
            N = current([[x*y for x in row] for y in row])
            assert trace_on(star(sq, N), 2) == d[i]
        for i, x in enumerate(eye(3)):
            for j, y in enumerate(eye(3)):
                E = [[a*b for a in x] for b in y]
                assert trace_on(star(current(E), current(M)), 1) == M[i][j]
    print("BV differential, star obstruction, gluing and two-particle traces passed")


def split_graph(q, m, k):
    graph = [set() for _ in range(q+m+k)]
    for i in range(q-1):
        graph[i].add(i+1)
    graph[q-1].update(range(q, q+m))
    for i in range(m):
        graph[q+i].update([q+(i+1) % m, 0])
    for i in range(k):
        graph[q+i].add(q+m+i)
        graph[q+m+i].add(0)
    return graph


def occupations(G):
    diagonal = [row[i] for i, row in enumerate(G)]
    T = sum(diagonal)
    d = [T*x+dot(row, row) for x, row in zip(diagonal, G)]
    B = T*T+sum(dot(row, row) for row in G)
    assert B > 0 and sum(d) == B
    return d, B


def laws(graph, q, anchor, one_particle=False):
    # Both criteria from actual arcs. G is multiplied by |U|^2, which
    # cancels in the trace ratio. For coordinate F, ranks use bit sets.
    inc = incoming(graph)
    V = set(range(len(graph)))
    S = inc[anchor]
    R = V-S
    U = sorted(i for i in S if inc[i] & R)
    Z = S-set(U)
    m, r = len(U), len(R)+1
    if not m:
        return False, False
    leakage = [inc[z] & set(U) for z in sorted(Z)]
    coordinate = all(len(row) <= 1 for row in leakage)
    if coordinate:
        visible = set(U)-set().union(*leakage)
        d = len(visible)

        def rho(J):
            return len(J & visible)
    else:
        disjoint = sum(map(len, leakage)) == len(set().union(*leakage))

        def null(J):
            cols = [u for u in U if u not in J]
            if disjoint:
                return len(cols)-sum(bool(row-J) for row in leakage)
            return len(cols)-rank([[int(u in row) for u in cols] for row in leakage])
        d = null(set())

        def rho(J):
            return d-null(J)
        visible = {u for u in U if rho({u})}
    K = d > 0
    for j, pre in enumerate(inc):
        cj = int(j in R)+q*len(pre & R)
        cost = d*cj+(q-1)*rho(pre)+rho(pre | {j})
        K &= cost <= r*d-int(j not in R and j not in visible)
    C = [[int(i == j)+q*(i in graph[j]) for j in U] for i in U]
    mean = [sum(col) for col in zip(*C)]
    G = [[x*y for y in mean] for x in mean]
    for row in leakage:
        v = [0]*m
        for i in row:
            for j, a in enumerate(C[U.index(i)]):
                v[j] += m*a
        nz = [(i, x) for i, x in enumerate(v) if x]
        for i, x in nz:
            for j, y in nz:
                G[i][j] += x*y
    z, B = occupations(G)
    if one_particle:
        z = [row[i] for i, row in enumerate(G)]
        B = sum(z)
    masses = [B*int(i in R) for i in range(len(graph))]
    for i, mass in zip(U, z):
        assert mass > 0
        masses[i] = mass
    assert sum(masses) == r*B
    Q = all(masses[j]+q*sum(masses[i] for i in pre) <= r*B-int(j in Z)
            for j, pre in enumerate(inc))
    return K, Q


def check_separations():
    for q in range(2, 11):
        h = q+1
        tight = split_graph(q, h, 0)
        assert laws(tight, q, 0) == (True, True)
        p = [h]*q+[1]*h
        assert sum(p) == h*h
        for graph in (tight, incoming(tight)):
            assert all(p[i]+q*sum(p[j] for j in row) == h*h
                       for i, row in enumerate(graph))
        l = 16*q
        for m, k, answer in ((2*l-4, 2, (True, False)), (l, l-2, (False, True))):
            graph = split_graph(q, m, k)
            n = len(graph)
            assert n == q+2*l-2
            assert reach(graph, q)[1] == set(range(q+m))
            prime(graph)
            inc = incoming(graph)
            assert len(inc[0]) == m+k and len(graph[0]) == 1
            assert len(inc[q-1]) == 1 and len(graph[q-1]) == m
            assert 1+q*max(map(len, inc)) > n
            assert laws(graph, q, 0) == answer
            for i in range(1, n):
                assert len(inc[i]) <= 2 and q*(m+k-2) > n
            p = [m]*q+[1]*m+[0]*k
            loads = [p[j]+q*sum(p[i] for i in pre) for j, pre in enumerate(inc)]
            assert loads == [h*m]*q+[q*m+h]*m+[q]*k
            assert max(loads[q:]) < sum(p) == h*m
            a0 = 1+q*q
            if k == 2:
                delta = F(h*h, m)
                assert delta <= F(a0, 16)
                assert 3*a0*(q**3-a0) > a0*a0 > 8*a0*delta+2*delta**2
            else:
                assert F(4, m-2) < F(1, h)
            assert F(m, h*h) > F(1, h)
    # Verify the restriction bound and its equality condition on mixed kernels.
    mixed = 0
    for entries in product(range(2), repeat=6):
        A = [list(entries[:3]), list(entries[3:])]
        d = 3-rank(A)
        K = old_kernel(A+[[0]*3])
        assert len(K) == d
        gram = mul(K, transpose(K))
        P = transpose([mv(transpose(K), solve(gram, list(col))) for col in zip(*K)])
        assert mul(P, P) == P == transpose(P)
        if any(P[i][j] for i in range(3) for j in range(i)):
            mixed += 1
        for mask in range(8):
            J = {i for i in range(3) if mask >> i & 1}
            rho = d-(3-len(J)-rank([[x for j, x in enumerate(row) if j not in J]
                                    for row in A]))
            tr = sum(P[i][i] for i in J)
            assert tr <= rho
            assert (tr == rho) == all(P[i][j] == 0 for i in J for j in set(range(3))-J)
    assert mixed
    print("Equal-order prime separation pairs: 9, mixed restriction kernels:", mixed)


def old_kernel(rows):
    """Exact null basis of a square integer matrix via division-free elimination."""
    n = len(rows)
    pivots = []
    for j in range(n):
        r = len(pivots)
        pivot = next((i for i in range(r, n) if rows[i][j]), None)
        if pivot is None:
            continue
        pivots.append(j)
        rows[r], rows[pivot] = rows[pivot], rows[r]
        u = rows[r]
        for i, v in enumerate(rows):
            if i != r and v[j]:
                a, b = u[j], v[j]
                rows[i] = [a*x - b*y for x, y in zip(v, u)]
    basis = []
    for j in range(n):
        if j not in pivots:
            w = [F(0)] * n
            w[j] = F(1)
            for row, p in zip(rows, pivots):
                w[p] = F(-row[j], row[p])
            basis.append(w)
    return basis


def old_supports(G, q, m, k):
    """Reject both 66 candidates on every support surviving the common-successor test."""
    n, count = len(G), 0
    # Each of these q+1 cells has mass strictly below 1/q, even if its
    # common target is absent. All cells, hence all singles, must occur.
    for cell in [[j] for j in range(q)] + [list(range(q, n))]:
        assert set.intersection(*(G[u] for u in cell))
    for mask in range(1, 1 << (m+k)):
        # Radical row of z_i forces vanishing at 0 if b_i is absent.
        if mask >> m & ~mask:
            continue
        X = list(range(q)) + [q+i for i in range(m+k) if mask >> i & 1]
        count += 1
        S = [[(j in G[i]) - (i in G[j]) for j in X] for i in X]
        K = old_kernel(S)
        if not K or any(not any(col) for col in zip(*K)):
            continue
        # Verify the kernel equations and orthogonalize over Q.
        orth = []
        diag = [F(0)] * len(X)
        for v in K:
            assert all(sum(v[a]*((j in G[i]) - (i in G[j]))
                           for a, j in enumerate(X)) == 0 for i in X)
            for u, norm in orth:
                c = sum(x*y for x, y in zip(v, u)) / norm
                v = [x-c*y for x, y in zip(v, u)]
            norm = sum(x*x for x in v)
            assert norm > 0
            orth.append((v, norm))
            diag = [d + x*x/norm for d, x in zip(diag, v)]
        assert sum(diag) == len(K) and min(diag) > 0
        candidates = [[x / len(K) for x in diag]]
        if len(K) == 1 and (min(K[0]) > 0 or max(K[0]) < 0):
            candidates.append([x / sum(K[0]) for x in K[0]])
        for p in candidates:
            load = [F(0)] * n
            for i, a in zip(X, p):
                load[i] += a
                for j in G[i]:
                    load[j] += q*a
            assert any(v > 1 or (v == 1 and j not in X) for j, v in enumerate(load))
    assert count == (1 << (m-k))*3**k - 1
    return count


def check_old():
    total = 0
    for q in range(2, 7):
        m = q + 2 + q % 2
        for k in (1, m-2):
            G = split_graph(q, m, k)
            total += old_supports(G, q, m, k)
            a = [1] * len(G)
            for j in range(1, 5*(q+1) + 2):
                b = [0] * len(a)
                for i, row in enumerate(G):
                    for y in row:
                        b[y] += a[i]
                if j % (q+1) == 1:
                    assert min(a) > 0 and sum(a) == sum(b[:q]) + a[q-1]
                    assert min(b[q:q+m]) > a[q-1]
                    assert max(a) + q*max(b) > sum(a)
                a = b
    # Pillar 40, one factor per row. A simplex input defeats all elevations.
    for q in range(2, 17):
        lower = F(3*q, 4)**(q+3) / ((q-1)*4**(q-1))
        following = F(3*(q+1), 4)**(q+4) / (q*4**q)
        assert lower > 1 and following / lower >= F(9, 8)
        for m in (q + 2 + q % 2, 8*q):
            for k in (1, m-2):
                G = split_graph(q, m, k)
                w = [F(3, 4)] + [F(1, 4*(q-1))]*(q-1) + [F(0)]*(m+k)
                assert sum(w) == 1
                value = F(1)
                for i, row in enumerate(G):
                    value *= w[i] + q*sum(w[j] for j in row)
                assert value >= lower
    print("66 supports after forced inclusions:", total)


def blind_correlations(marked, length):
    """Closed words in the shift with two diagonal insertions."""
    return tuple(sum((i + j) % length in marked for i in marked)
                 for j in range(length))


def blind_triple(marked, t):
    length = 12 * t
    return sum((i + a * t) % length in marked and (i + 3 * t) % length in marked
               for i in marked for a in (1, 2))


def blind_spans(marked, r):
    return Counter((sub[j - 1] - sub[j]) % 12
                   for sub in combinations(sorted(marked), r) for j in range(r))


def blind_classify(patterns):
    """The two-point fiber, after normalizing the common lattice coset."""
    fiber = {sub for sub in combinations(range(12), 4)
             if blind_correlations(set(sub), 12) == (4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1)}
    assert len(fiber) == 48
    for b, u in enumerate(patterns):
        orbit = {tuple(sorted((sign * j + shift) % 12 for j in u))
                 for sign in (-1, 1) for shift in range(12)}
        assert len(orbit) == 24 and orbit <= fiber
        assert all(blind_triple(set(sub), 1) == b for sub in orbit)
        fiber -= orbit
    assert not fiber
    spans = ((1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 11),
             (4, 5, 6, 6, 7, 8, 9, 9, 10, 10, 11, 11), (6, 9, 10, 11),
             (3, 6, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11), (7, 8, 10, 11))
    for b, u in enumerate(patterns):
        for r in (2, 3, 4):
            assert blind_spans(u, r) == Counter(spans[0 if r == 2 else 2 * b + r - 2])


def blind_graph(q, marks):
    """Construct all actual arcs and compute positive shortest-distance counts."""
    h, length = q + 1, len(marks)
    n = h * length
    blocks = [((1 << h) - 1) << (i * h) for i in range(length)]
    rows = []
    reverse = [[] for _ in range(n)]
    for i, b in enumerate(marks):
        for j in range(h):
            start = ((i + 1) % length) * h
            succ = list(range(start, start + h))
            if b:
                succ.append(i * h + (j + 1) % h)
            rows.append(tuple(succ))
            for v in succ:
                reverse[v].append(i * h + j)
    indegrees = list(map(len, reverse))
    assert indegrees == list(map(len, rows)) == [h + b for b in marks for _ in range(h)]
    assert sum(indegrees) == length * h * h + 4 * h
    assert all(sum(1 << v for v in rows[i * h + j]) ==
               blocks[(i + 1) % length] | (b << (i * h + (j + 1) % h))
               for i, b in enumerate(marks) for j in range(h))
    powers = [1 << i for i in range(n)]
    reached = [0] * n
    for k in range(1, h + 1):
        new = []
        for succ in rows:
            bits = 0
            for v in succ:
                bits |= powers[v]
            new.append(bits)
        powers = new
        assert [((bits >> i) & 1) for i, bits in enumerate(powers)] == [
            b * (k == h) for b in marks for _ in range(h)]
        if k < q:
            reached = [a | b for a, b in zip(reached, powers)]
            assert sum(bits.bit_count() for bits in reached) == k * (n * h + 4 * h)
        if k == q:
            for u, succ in enumerate(rows):
                assert [v for v in succ if (powers[v] >> u) & 1] == [
                    v for v in succ if v // h == u // h]
    for adj in (rows, reverse):
        seen = {0}
        stack = [0]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    stack.append(v)
                    seen.add(v)
        assert len(seen) == n
    return rows


def blind_spectrum(h, marks):
    """Newton recursion for the transfer matrix on cell constants."""
    length = len(marks)
    powers = [[int(i == j) for j in range(length)] for i in range(length)]
    coeff = [(-1) ** j * comb(4, j) for j in range(5)] + [0] * (length - 4)
    coeff[length] = -(h ** length)
    traces = [0]
    for k in range(1, length + 1):
        powers = [[b * x + h * y for x, y in zip(powers[i], powers[(i + 1) % length])]
                  for i, b in enumerate(marks)]
        traces.append(sum(row[i] for i, row in enumerate(powers)))
        assert k * coeff[k] + sum(coeff[j] * traces[k - j] for j in range(k)) == 0
    return [traces[k] + 4 * (h * (k % h == 0) - 1) for k in range(1, length + 1)]


def blind_marginals(h, marks, t):
    """Walk starts, ends and totals obtained by independent recursions."""
    length = len(marks)
    starts = ends = [1] * length
    out_words = [[] for _ in marks]
    in_words = [[] for _ in marks]
    totals = []
    for k in range(1, 3 * t + 4):
        starts = [b * starts[i] + h * starts[(i + 1) % length] for i, b in enumerate(marks)]
        ends = [b * ends[i] + h * ends[i - 1] for i, b in enumerate(marks)]
        totals.append(h * sum(starts))
        assert sum(ends) == sum(starts)
        if k <= 3 * t:
            for i, x in enumerate(starts):
                out_words[i].append(x)
                in_words[i].append(ends[i])
    return (sorted(out_words), sorted(in_words)), totals


def blind_saddle(q, marks, rows):
    h, length = q + 1, len(marks)
    z = F(-1, q * h)
    factors = [1 + q * b for b in marks]
    den = 1 - z ** length * h ** 4
    assert den > 0
    primal, dual = [], []
    for step, out in ((1, primal), (-1, dual)):
        x = F(0)
        for j in range(length):
            x = F(1, q) + z * factors[(step * j) % length] * x
        x = x / den
        out.extend([F(0)] * length)
        for j in range(length):
            i = (step * j) % length
            out[i] = x
            x = F(1, q) + z * factors[i] * x
        assert x == out[0] and min(out) > 0
    mass = sum(primal)
    assert mass == sum(dual) and mass > 1
    loads = [dual[u // h] / h for u in range(len(rows))]
    for u, succ in enumerate(rows):
        assert primal[u // h] + q * sum(primal[v // h] for v in succ) == h
        for v in succ:
            loads[v] += q * dual[u // h] / h
    assert all(x == 1 for x in loads)
    return mass


def blind_windows(q, t, pattern, marks):
    length = len(marks)
    z = F(-1, q * (q + 1))
    products = [1] * length
    sums = []
    spans = {r: blind_spans(pattern, r) for r in (2, 3, 4)}
    for k in range(length):
        value = length + 4 * q * k
        for r in (2, 3, 4):
            value += q ** r * sum(m * max(0, k - s * t)
                                  for s, m in spans[r].items())
        assert sum(products) == value
        sums.append(value)
        products = [x * (1 + q * marks[(i + k) % length]) for i, x in enumerate(products)]
    assert products == [(1 + q) ** 4] * length
    return sum(z ** k * w for k, w in enumerate(sums))


def check_blindness():
    patterns = ((0, 1, 4, 6), (0, 1, 3, 7))
    blind_classify(patterns)
    for q in range(2, 13):
        for t in (2, 4):
            h, length = q + 1, 12 * t
            assert length > h
            z = F(-1, q * h)
            y = z ** t
            profiles, numerators, values, counts = [], [], [], []
            for b, u in enumerate(patterns):
                marked = {i * t for i in u}
                marks = [int(i in marked) for i in range(length)]
                assert blind_triple(marked, t) == b
                rows = blind_graph(q, marks)
                traces = blind_spectrum(h, marks)
                assert traces[:q] == [0] * q and traces[q] == 4 * h
                marginal, totals = blind_marginals(h, marks, t)
                profiles.append((blind_correlations(marked, length), traces, marginal,
                                 totals[:-1]))
                counts.append(totals[-1])
                mass = blind_saddle(q, marks, rows)
                num = blind_windows(q, t, u, marks)
                assert q * (1 - z ** length * h ** 4) * mass == num
                values.append(F(1) / mass)
                numerators.append(num)
            assert profiles[0] == profiles[1]
            assert counts[1] - counts[0] == h ** (3 * t + 1)
            diff = (q ** 3 * z * y ** 3 * (1 - y) * (1 - y ** 2)
                    * (1 - h * y ** 3) / (1 - z) ** 2)
            assert numerators[1] - numerators[0] == diff < 0
            assert 0 < values[0] < values[1] < 1
    print("Blindness: 495 normalized four-sets, 48 in the fiber, 22 pairs passed")


def check_exchange():
    for q in range(2, 13):
        h = q+1
        mixed = split_graph(q, 16*q, 1)
        mixed[q+1].add(q+16*q)
        assert laws(mixed, q, 0)[0]
        assert reach(mixed, q)[1] == set(range(q+16*q))

        # Sparse G0 plus a constant matrix. The nonzero rows of G0
        # are derived from the actual marked tails and the internal cycle.
        m = 32*h**3
        graph = split_graph(q, m, h)
        S = {i for i, row in enumerate(graph) if 0 in row}
        U = graph[q-1]
        assert U < S and len(U) == m
        Z = S-U
        assert len(Z) == h
        tails = [i for i in sorted(U) if graph[i] & Z]
        assert len(tails) == h
        sparse = {}
        for i in tails:
            assert len(graph[i] & Z) == 1
            pred = q+(i-q-1) % m
            assert i in graph[pred]
            row = {i: 1, pred: q}
            for u, a in row.items():
                for v, b in row.items():
                    r = sparse.setdefault(u, {})
                    r[v] = r.get(v, 0)+a*b
        c = F(h*h, m*m)
        T = sum(r[i] for i, r in sparse.items())+m*c
        diag2 = {i: sum(x*x for x in r.values())+2*c*sum(r.values())+m*c*c
                 for i, r in sparse.items()}
        tr2 = sum(diag2.values())+(m-len(sparse))*m*c*c
        assert all(h*(r[i]+c) < T for i, r in sparse.items())
        assert h*c < T
        nums = {i: T*(sparse[i][i]+c)+diag2[i] for i in sparse}
        assert q*nums[q]+nums[q+1] > T*T+tr2
        assert 4*h*(1+q*q)*m*c+2*(m*c)**2 < 2*q*q
        assert q*(m+h-2) > q+m+h
        del graph, S, U

        d, m = 16, 16*q
        n = m-d-1
        target = q+m-1
        graph = [set() for _ in range(q+m+d+1)]
        for i in range(q-1):
            graph[i].add(i+1)
        graph[q-1].update(range(q, q+m))
        for i in range(q, len(graph)):
            graph[i].add(0)
        for i in range(d):
            graph[q+i].update([target, q+m+i])
        for i in range(q+d, target):
            graph[i].add(len(graph)-1)
        assert reach(graph, q)[1] == set(range(q+m))
        assert laws(graph, q, 0)[1]
        assert not laws(graph, q, 0, one_particle=True)[1]
        for row in incoming(graph)[1:]:
            rest = len(graph)-q-len(row)
            assert rest >= 17 and q*rest > q+rest+1
        delta = F(d*h*h+n+1, m*m)
        assert delta == F(q+3, q*d) <= F(1, 4)
        assert n*n+d-2*m+1 >= F(5*m*m, 32) > F(m*m, 8)
        assert q*(4*(m-1)*delta+2*delta**2) < F(m*m, 8)
    print("Two directions of the exchange comparison and noncoordinate K: 11 cutoffs")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert sys.dont_write_bytecode
    boolean_ambient()
    check_complexes()
    check_gluing()
    check_quantization()
    check_separations()
    check_exchange()
    check_old()
    check_blindness()
    print("PASS: all exact checks for DATG 95")


if __name__ == "__main__":
    main()
