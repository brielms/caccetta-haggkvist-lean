#!/usr/bin/env python3
"""Exact finite checks for the DATG chapter. Python 3.10+, standard library only.

All matrices are lists of sparse columns. Nullspace bases retain identity
coordinates at the free variables. Ranks never depend on numerical tolerances.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
import resource
import sys

if not __debug__:
    raise RuntimeError("These checks require assertions (run without -O).")


def axpy(y, a, x):
    for i, b in x.items():
        c = y.get(i, 0) + a * b
        if c:
            y[i] = c
        else:
            y.pop(i, None)


def apply(A, x):
    y = {}
    for i, a in x.items():
        axpy(y, a, A[i])
    return y


def mul(A, B):
    return [apply(A, x) for x in B]


def plus(A, B):
    assert len(A) == len(B)
    C = [x.copy() for x in A]
    for x, y in zip(C, B):
        axpy(x, 1, y)
    return C


def transpose(A, n):
    T = [{} for _ in range(n)]
    for j, x in enumerate(A):
        for i, a in x.items():
            T[i][j] = a
    return T


def identity(n):
    return [{j: 1} for j in range(n)]


def scaled(x, a):
    return {i: a * v for i, v in x.items() if a * v}


def eliminate(cols, kernel=False):
    pivots, free, basis = {}, [], []
    for j, col in enumerate(cols):
        v, b = col.copy(), {j: 1} if kernel else {}
        while v:
            i = min(v)
            if i not in pivots:
                s = Q(1, v[i])
                pivots[i] = (scaled(v, s), scaled(b, s))
                break
            w, c = pivots[i]
            a = -v[i]
            axpy(v, a, w)
            axpy(b, a, c)
        else:
            if kernel:
                free.append(j)
                basis.append(b)
    if kernel:
        assert len(free) + len(pivots) == len(cols)
        return free, basis
    return len(pivots)


def inverse(A):
    n = len(A)
    free, K = eliminate(A + identity(n), True)
    assert free == list(range(n, 2*n))
    C = [{j: -v for j, v in b.items() if j < n} for b in K]
    assert mul(A, C) == identity(n)
    return C


def trace(A):
    return sum(x.get(i, 0) for i, x in enumerate(A))


def charpoly(A):
    """Monic, descending powers, via Newton identities on exact traces."""
    p, sums, C = [1], [0], identity(len(A))
    for k in range(1, len(A)+1):
        C = mul(A, C)
        sums.append(trace(C))
        p.append(-sum(p[k-i]*sums[i] for i in range(1, k+1)) * Q(1, k))
    return tuple(p)


def pmul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)


def graph(rows):
    G = tuple(tuple(sorted(set(row))) for row in rows)
    assert all(0 <= j < len(G) and i != j for i, row in enumerate(G) for j in row)
    return G


def interval(n, d=1):
    assert 0 <= d < n
    return graph([(i+s) % n for s in range(1, d+1)] for i in range(n))


def lex(G, fibers):
    offsets, n = [], 0
    for H in fibers:
        offsets.append(n)
        n += len(H)
    assert len(G) == len(fibers)
    return graph([offsets[i]+b for b in row] +
                 [offsets[j]+b for j in G[i] for b in range(len(fibers[j]))]
                 for i, H in enumerate(fibers) for row in H)


def flip(G, i=0, j=1):
    rows = [set(r) for r in G]
    rows[i].remove(j)
    rows[j].add(i)
    return graph(rows)


def walks(G, p):
    levels = [[(x,) for x in range(len(G))]]
    for _ in range(p):
        levels.append([u+(v,) for u in levels[-1] for v in G[u[-1]]])
    return levels


def distances(G):
    def row(x):
        d = [len(G)+1]*len(G)
        d[x] = 0
        queue = deque([x])
        while queue:
            i = queue.popleft()
            for j in G[i]:
                if d[j] > d[i]+1:
                    d[j] = d[i]+1
                    queue.append(j)
        return d
    return [row(i) for i in range(len(G))]


def girth(G):
    """Return the shortest positive cycle length, or None for a DAG."""
    d = distances(G)
    return min((1+d[j][i] for i, row in enumerate(G) for j in row
                if d[j][i] < len(G)), default=None)


class Complex:
    """Forbidden faces, Omega, genuine differentials and induced Gram matrices."""
    def __init__(self, levels, weight=None, reduced=False, front=None):
        self.levels = levels
        self.bases, self.D, self.rank, self.dim, self.grams = [], [], [], [], []
        prev, free = {}, []
        for p, words in enumerate(levels):
            good, bad = [], []
            for u in words:
                g, b = {}, {}
                if p or reduced:
                    for k in range(len(u)):
                        if 0 < k < len(u)-1 and u[k-1] == u[k+1]:
                            continue
                        v = u[:k]+u[k+1:]
                        s = (-1)**k
                        if k == 0 and len(u) > 1 and front is not None:
                            s *= front(u[0], u[1])
                        if v in prev:
                            axpy(g, s, {prev[v]: 1})
                        else:
                            axpy(b, s, {v: 1})
                good.append(g)
                bad.append(b)
            new_free, Z = eliminate(bad, True)
            assert not any(mul(bad, Z))
            coord = {i: j for j, i in enumerate(free)}
            Y = mul(good, Z)
            B = [{coord[i]: v for i, v in y.items() if i in coord} for y in Y]
            if p:
                assert mul(self.bases[-1], B) == Y
                assert not any(mul(self.D[-1], B))
            self.bases.append(Z)
            self.dim.append(len(Z))
            self.rank.append(eliminate(B))
            self.D.append(B)
            if weight is not None:
                W = [weight(w) for w in words]
                assert all(v > 0 for v in W)
                WZ = [{k: v*W[k] for k, v in z.items()} for z in Z]
                self.grams.append(mul(transpose(Z, len(words)), WZ))
            prev, free = {w: j for j, w in enumerate(words)}, new_free
        self.beta = [n-r-s for n, r, s in zip(self.dim, self.rank, self.rank[1:])]
        assert all(b >= 0 for b in self.beta)
        for k in range(len(self.beta)):
            assert sum((-1)**i*(self.dim[i]-self.beta[i]) for i in range(k+1)) == (
                (-1)**k*self.rank[k+1])
        self.adj = [[]]
        if weight is not None:
            for p in range(1, len(levels)):
                T = transpose(self.D[p], self.dim[p-1])
                self.adj.append(mul(inverse(self.grams[p]), mul(T, self.grams[p-1])))

    def lap(self, p):
        up = mul(self.D[p+1], self.adj[p+1])
        L = plus(up, mul(self.adj[p], self.D[p])) if p else up
        assert eliminate(L) == self.dim[p]-self.beta[p]
        assert mul(self.grams[p], L) == transpose(mul(self.grams[p], L), len(L))
        return L


def unit(_):
    return 1


def glmy(G, top, metric=None):
    return Complex(walks(G, top+1), metric)


def check_two(G, C, q, weights):
    n = len(G)
    w = [Q(a, sum(weights)) for a in weights]
    y = [sum((w[j] for j in r), Q(0)) for r in G]
    b, bw = [0]*n, [Q(0)]*n
    for col in C.bases[2]:
        ends = {(C.levels[2][i][0], C.levels[2][i][-1]) for i in col}
        assert len(ends) == 1
        x, z = ends.pop()
        b[x] += 1
        bw[x] += w[z]
    for x, row in enumerate(G):
        c = Counter(z for j in row for z in G[j])
        B = set(row).union(c)
        assert x not in B
        assert b[x] == sum(c.values()) - len(B) + len(row)
        assert b[x] <= C.rank[2]
        assert sum(w[z] for z in B) == y[x]+sum(y[j] for j in row)-bw[x]
    assert C.rank[2] == C.dim[1]-n+C.beta[0]-C.beta[1]
    g = girth(G)
    assert g is None or g > q
    if all(len(r)-q*bw[x] >= 2 for x, r in enumerate(G)):
        assert min(w[x]+q*y[x] for x in range(n)) <= 1
    return b


@lru_cache(None)
def normal(word, d, r):
    """Independent quadratic rewrite as immutable word-coefficient pairs."""
    for i, (a, b) in enumerate(zip(word, word[1:])):
        if a == d and b <= r:
            result = {}
            for k in range(b, d):
                other = word[:i]+(k, d+b-k)+word[i+2:]
                axpy(result, -1, dict(normal(other, d, r)))
            return tuple(sorted(result.items()))
    return ((word, 1),)


def test_words(C, n, d):
    r = min(d, n-d-1)
    for p, level in enumerate(C.levels[:5]):
        Z = defaultdict(dict)
        for i, path in enumerate(level):
            steps = tuple((y-x) % n for x, y in zip(path, path[1:]))
            for word, c in normal(steps, d, r):
                Z[path[0], word][i] = c
        assert len(Z) == C.dim[p]
        assert eliminate(C.bases[p]+list(Z.values())) == C.dim[p]


def test_intervals():
    total = 0
    for q, d, extra, top in [(2, 1, 0, 5), (3, 2, 0, 6), (4, 2, 2, 4),
                             (2, 3, 0, 4), (3, 3, 0, 3), (5, 4, 0, 2),
                             (7, 1, 3, 5), (6, 2, 0, 3)]:
        n = q*d+1+extra
        G = interval(n, d)
        C = glmy(G, top)
        assert girth(G) == (n+d-1)//d
        assert C.beta == [1, 1]+[0]*(top-1)
        assert C.dim == [n]+[n*d*(d-1)**k for k in range(top+1)]
        for p in range(top+1):
            assert sum((-1)**i*C.dim[i] for i in range(p+1)) == n*(1-d)**p
        assert check_two(G, C, q, range(1, n+1)) == [d*(d-1)]*n
        test_words(C, n, d)
        total += 1
    for n, d in [(2, 1), (3, 2), (4, 2), (5, 3), (6, 3), (5, 4)]:
        C = glmy(interval(n, d), 3)
        h = [1, d]
        for _ in range(3):
            h.append(d*h[-1]-(n-d-1)*h[-2])
        assert C.dim == [n*x for x in h] and C.beta == [1, 0, 0, 0]
        test_words(C, n, d)
        total += 1
    print("intervals: dimensions, normal forms, Betti and Euler OK", total)


def test_spectra():
    # Evaluate Laurent polynomials at the cyclic shift instead of floating roots.
    for n, top in [(5, 4), (7, 3), (9, 2)]:
        C = glmy(interval(n, 2), top, unit)
        def shift_sum(s):
            return [{(j+s) % n: 1, (j-s) % n: 1} for j in range(n)]
        def affine(k, v):
            return plus([{j: k} for j in range(n)],
                        [scaled(x, v) for x in shift_sum(1)])
        S = plus(affine(4, -1), [scaled(x, -1) for x in shift_sum(2)])
        assert C.lap(0) == S
        prev = charpoly(S)
        for p in range(1, top+1):
            m = p+1
            e = (-1)**m
            nxt = charpoly(mul(affine(m+1, e), affine(1+Q(2, m), -Q(e, m))))
            assert charpoly(C.lap(p)) == pmul(prev, nxt)
            prev = nxt
    G = interval(7, 3)
    C = glmy(G, 2, lambda u: Q(1, prod(i+1 for i in u)))
    for p in range(3):
        C.lap(p)
    assert C.beta == [1, 1, 0]
    print("Hodge: cyclic-shift characteristic polynomials and weighted ranks OK")


# Spectral data (dimension, nullity, first and second power sums).
def moments(C, p):
    L = C.lap(p)
    return len(L), C.beta[p], trace(L), trace(mul(L, L))


def direct_sum(out, data):
    for p, v in data.items():
        out[p] = tuple(a+b for a, b in zip(out.get(p, (0,)*4), v))


def tensor(X, Y, cap):
    out = {}
    for i, (m, h, s, u) in X.items():
        for j, (n, k, t, v) in Y.items():
            if i+j <= cap and m*n:
                direct_sum(out, {i+j: (m*n, h*k, n*s+m*t, n*u+m*v+2*s*t)})
    return out


def predict_lex(G, fibers, top):
    """Build the factors on the base and fibers only, in vertex count grading."""
    cap = top+1
    def metric(u):
        return Q(1, prod(len(fibers[i]) for i in u))
    def shifted(C):
        return {p+1: moments(C, p) for p in range(cap)}
    W = [[()]] + walks(G, cap)
    @lru_cache(None)
    def gap(i, j):
        def valid(u):
            if not u:
                return i is None or j is None or j in G[i]
            return (i is None or u[0] in G[i]) and (j is None or j in G[u[-1]])
        C = Complex([[u for u in level if valid(u)] for level in W], metric)
        return {p: moments(C, p) for p in range(cap+1)}
    ans = shifted(glmy(G, top, metric))
    R = [shifted(Complex(walks(H, cap), unit, reduced=True)) for H in fibers]
    partial = [tensor(gap(None, i), r, cap) for i, r in enumerate(R)]
    for _ in range(cap):
        more = [{} for _ in R]
        for i, data in enumerate(partial):
            if data:
                direct_sum(ans, tensor(data, gap(i, None), cap))
                for j, r in enumerate(R):
                    direct_sum(more[j], tensor(tensor(data, gap(i, j), cap), r, cap))
        partial = more
    return [ans[p] for p in range(1, cap+1)]


def test_substitution():
    E, I, T = interval(2, 0), interval(1, 0), graph([[1], []])
    join = graph([[1, 2], [2], []])
    diamond = graph([[1, 2], [3], [3], []])
    cases = [(join, [E, E, E], 3), (diamond, [T, E, I, E], 3),
             (interval(3), [interval(3)]*3, 2),
             (interval(4), [interval(4), T, E, I], 2),
             (interval(5, 2), [T, E, I, I, I], 2),
             (graph([[], [2], []]), [interval(3), E, E], 3)]
    for G, H, top in cases:
        C = glmy(lex(G, H), top, unit)
        assert [moments(C, p) for p in range(top+1)] == predict_lex(G, H, top)
        if G == join:
            assert C.beta == [1, 0, 1, 0]
        if G == interval(3):
            # L1 on C3[C3]. Neutral modes, one or two marks.
            poly = (1,)
            for val, mult in [(0, 1), (6, 3), (9, 20), (12, 12)]:
                for _ in range(mult):
                    poly = pmul(poly, (1, -val))
            assert charpoly(C.lap(1)) == poly
    for q, t, top in [(2, 1, 3), (3, 1, 2), (4, 1, 2), (2, 2, 2), (3, 2, 1)]:
        n, h = q*t+1, q+1
        N, d = n*h, t*h+1
        X = lex(interval(n, t), [interval(h)]*n)
        C = glmy(X, top)
        assert girth(X) == h and N == q*d+1
        assert C.dim == [N]+[N*d*(d-1)**p for p in range(top+1)]
        assert C.beta == [1, 1]+[0]*(top-1)
        assert check_two(X, C, q, [1]*N) == [d*(d-1)]*N
        def triangle_count(Z):
            return sum(len(set(Z[v]).intersection(Z[x])) for x in range(N) for v in Z[x])
        assert triangle_count(interval(N, d))-triangle_count(X) == N*t*h*(h-3)//2
    print("substitution: heterogeneous tensor factors, Hodge moments, tight modules OK")


def test_blind():
    for q in range(2, 5):
        h, n = max(q+1, 4), q+1
        H = interval(h)
        X, Y = (lex(interval(n), [F]*n) for F in [H, flip(H)])
        assert min(map(len, X)) == min(map(len, Y))+1
        assert girth(X) == girth(Y) == q+1
        for G in [X, Y]:
            assert max(map(max, distances(G))) < len(G)
        A, B = (glmy(G, 1, unit) for G in [X, Y])
        assert A.dim == B.dim and A.beta == B.beta
        assert A.lap(0) == B.lap(0)
        # Check the predicted signed arc conjugation of L1 entry by entry.
        idx = {u: i for i, u in enumerate(B.levels[1])}
        P = [{idx[u]: 1} if u in idx else {idx[u[::-1]]: -1} for u in A.levels[1]]
        assert mul(P, A.lap(1)) == mul(B.lap(1), P)
    print("blind pairs: minimum degree differs, L0 and signed L1 conjugacy OK")


def first_return(G, root, g):
    """Generate the first nonempty level using distances, without a step formula."""
    D = distances(G)
    vertices = [v for v in range(len(G)) if v != root and
                D[root][v]+D[v][root] == g]
    assert vertices and all(D[root][v]+D[v][root] >= g
                            for v in range(len(G)) if v != root)
    levels = [[(v,) for v in vertices]]
    for _ in range(g-1):
        levels.append([u+(v,) for u in levels[-1] for v in vertices
                       if v != u[-1] and D[root][u[-1]]+D[u[-1]][v] == D[root][v]])
    assert not levels[-1]
    return Complex(levels)


def test_returns():
    count = 0
    for q, t, h in [(2, 2, 1), (3, 5, 1), (3, 9, 1), (4, 3, 1), (5, 2, 1),
                    (2, 2, 3), (3, 1, 4), (3, 2, 4), (4, 1, 5)]:
        G = interval(q*t+1, t)
        if h != 1:
            G = lex(G, [interval(h)]*len(G))
        C = first_return(G, 0, q+1)
        b = sum(comb(q, j)*comb(t-1, j)*h**j*(h-1)**(q-j) for j in range(q+1))
        internal = int(h > 1)
        assert C.beta == [1+internal]+[0]*(q-2)+[b]
        for k in range(1, q+1):
            assert C.dim[k-1] == comb(q, k)*(comb(t+k-1, k)*h**k+internal)
        assert C.dim[0] == len(G)-1
        count += 1
    for q in range(2, 6):
        # Off the tight threshold the rank size c may be smaller than the degree.
        C = first_return(interval(4*q+3, 4), 0, q+1)
        assert C.dim[0] == 2*q and C.beta == [1]+[0]*(q-1)
        G = lex(interval(q+1), [interval(3, 0)]*(q+1))
        C = first_return(G, 0, q+1)
        assert C.beta == [1]+[0]*(q-2)+[2**q]
        assert C.beta[-1] > 2**(q-1)
        count += 2
    print("first return: ordered faces, two components and top Betti formulas OK", count)


def shortcut_columns(G, C, q):
    E = {e: i for i, e in enumerate(C.levels[1])}
    B = [v.copy() for v in C.D[2]]
    for level in walks(G, q)[3:]:
        for path in level:
            shortcut = path[0], path[-1]
            if shortcut in E:
                col = {E[shortcut]: -1}
                for e in zip(path, path[1:]):
                    axpy(col, 1, {E[e]: 1})
                B.append(col)
    assert not any(mul(C.D[1], B))
    return B


def projection(B, m):
    free, _ = eliminate(B, True)
    skip = set(free)
    A = [v for i, v in enumerate(B) if i not in skip]
    T = transpose(A, m)
    ones = dict.fromkeys(range(m), 1)
    p = apply(A, apply(inverse(mul(T, A)), apply(T, ones)))
    residual = ones.copy()
    axpy(residual, -1, p)
    assert not apply(T, residual)
    return sum(x*x for x in p.values())


def test_pairings():
    for q, d in [(2, 2), (3, 2), (4, 2), (3, 3), (5, 1)]:
        n = q*d+1
        G = interval(n, d)
        C = glmy(G, 1, unit)
        B = shortcut_columns(G, C, q)
        assert eliminate(B) == C.rank[2]
        ell = {i: (b-a) % n for i, (a, b) in enumerate(C.levels[1])}
        assert not apply(C.D[1], ell)
        assert not apply(transpose(B, len(ell)), ell)
        assert projection(B, n*d) == Q(n*d*(d-1), 4*d+2)
        TT = sum(c in G[a] for a, _, c in C.levels[2])
        U = mul(C.D[2], C.adj[2])
        assert sum(sum(col.values()) for col in U) == TT
        T = Complex(walks(G, 3), unit, front=lambda a, b: (-1)**((b-a) % n))
        assert T.beta == ([0, 0, 0] if n % 2 else [1, 1, 0])
        for p in range(3):
            T.lap(p)
    G = lex(interval(3), [interval(3)]*3)
    C = glmy(G, 1)
    assert projection(C.D[2], C.dim[1]) >= len(G)
    print("pairings: harmonic step form, twists, projection and upper energy OK")


def line(G):
    arcs = [(i, j) for i, row in enumerate(G) for j in row]
    return graph([k for k, (a, _) in enumerate(arcs) if a == j] for _, j in arcs)


def test_ch():
    total = 0
    for q in range(2, 9):
        G = line(interval(2*q+1, 2))
        C = glmy(G, 3, unit)
        n = len(G)
        assert C.dim == [n, 2*n, 0, 0, 0]
        assert C.beta == [1, n+1, 0, 0]
        assert trace(C.lap(0)) == trace(C.lap(1)) == 4*n
        for w in ([1]*n, list(range(n)), [int(i == 0) for i in range(n)]):
            assert check_two(G, C, q, w) == [0]*n
            total += 1
    for q in range(2, 7):
        # Introduce a shortcut in a line digraph with room in its girth.
        G = line(interval(6*q+1, 3))
        z = G[G[0][0]][0]
        G = graph([G[0]+(z,), *G[1:]])
        n = len(G)
        C = glmy(G, 1)
        b = check_two(G, C, q, range(1, n+1))
        assert sum(b) > 0
        # Every endpoint weight is at most 2/(n+1).
        assert all(2*q*b[x] <= (n+1)*(len(row)-2) for x, row in enumerate(G))
        total += 1
    for q in range(4, 301):
        h = q//2
        a, b = h//2, h-h//2
        alpha = Q(3*q-1, q*q)
        assert h*alpha/(2-alpha) > Q(3, 4)
        assert (1-alpha)**a+(1-alpha)**b < 1
    # Every orientation or deletion of each of the six undirected pairs.
    # For DAGs the last cutoff n is representative of longer cutoffs (a sink).
    checks = 0
    for pattern in product(range(3), repeat=6):
        rows = [[] for _ in range(4)]
        for (x, y), c in zip(combinations(range(4), 2), pattern):
            if c:
                rows[x if c == 1 else y].append(y if c == 1 else x)
        G = graph(rows)
        C = glmy(G, 2)
        D = distances(G)
        g = girth(G)
        for q in range(2, 5):
            assert (g is None or g > q) == all(D[x][y]+D[y][x] > q
                                                for x, y in combinations(range(4), 2))
            if g is None or g > q:
                check_two(G, C, q, [1, 3, 0, 2])
                assert min((1, 3, 0, 2)[i]+q*sum((1, 3, 0, 2)[j] for j in row)
                           for i, row in enumerate(G)) <= 6
                checks += 1
    print("CH: line graph weighted instances", total, "| small graph/cutoff checks", checks)


def main():
    test_intervals()
    test_spectra()
    test_substitution()
    test_blind()
    test_returns()
    test_pairings()
    test_ch()
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_bytes = peak if sys.platform == "darwin" else 1024*peak
    assert peak_bytes < 600_000_000
    print("PASS | exact arithmetic | peak RSS below 600 MB")


if __name__ == "__main__":
    main()
