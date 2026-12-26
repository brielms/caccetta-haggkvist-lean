#!/usr/bin/env python3
"""Finite exact checks for DATG 53. No external packages."""
from collections import deque
from fractions import Fraction as F
from math import comb, gcd, lcm


def steps(n, d):
    return [{(i+s) % n for s in range(1, d+1)} for i in range(n)]


def interval(q, d):
    return steps(q*d+1, d)


def substitute(B, H):
    off = [0]
    for D in H:
        off.append(off[-1]+len(D))
    return [{off[i]+v for v in row} |
            {v for j in B[i] for v in range(off[j], off[j+1])}
            for i, D in enumerate(H) for row in D]


def distances(A):
    result = []
    for i in range(len(A)):
        d = [None]*len(A)
        d[i] = 0
        queue = deque([i])
        while queue:
            u = queue.popleft()
            for v in A[u]:
                if d[v] is None:
                    d[v] = d[u]+1
                    queue.append(v)
        result.append(d)
    return result


def girth(A):
    d = distances(A)
    return min((1+d[v][u] for u, row in enumerate(A) for v in row
                if d[v][u] is not None), default=None)


def prime(A):
    """Close every pair under outside distinguishers."""
    n = len(A)
    J = [{i for i, row in enumerate(A) if j in row} for j in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            S, todo = {i, j}, [j]
            while todo:
                k = todo.pop()
                add = ((A[i] ^ A[k]) | (J[i] ^ J[k])) - S
                S.update(add)
                todo.extend(add)
            if len(S) != n:
                return False
    return True


def loads(A, q, p):
    b = p.copy()
    for i, row in enumerate(A):
        for j in row:
            b[j] += q*p[i]
    return b


def saddle(A, q, w, p, value):
    assert sum(w) == sum(p) == 1 and min(w+p) >= 0
    assert min(w[i]+q*sum(w[j] for j in row) for i, row in enumerate(A)) == value
    assert max(loads(A, q, p)) == value


def charpoly(A):
    """Newton identities with sparse left multiplication."""
    n = len(A)
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    coeff, traces = [1], [0]
    for k in range(1, n+1):
        P = [[sum(col) for col in zip(*(P[u] for u in row))] if row else [0]*n
             for row in A]
        traces.append(sum(P[i][i] for i in range(n)))
        a, r = divmod(-sum(coeff[k-j]*traces[j] for j in range(1, k+1)), k)
        assert not r
        coeff.append(a)
    return coeff


def turns(W):
    todo = [(u, v) for w in W for u, v in zip(w, w[1:])]
    seen = set()
    while todo:
        u, v = todo.pop()
        if (u, v) not in seen:
            seen.add((u, v))
            todo.append((W[u][-1], W[v][0]))
    return seen


def fold(n, edges, reverse=False):
    """One elementary fold at a time, retaining intermediate girths and ranks."""
    rep, E, history = list(range(n)), list(edges), []
    predicted = None
    while True:
        V = sorted(set(rep))
        name = {u: i for i, u in enumerate(V)}
        A = [set() for _ in V]
        for u, _, v in E:
            A[name[u]].add(name[v])
        d = distances(A)
        shortest = min(1+d[v][u] for u, row in enumerate(A) for v in row)
        if predicted is not None:
            assert shortest == predicted
        history.append((shortest, 1+len(E)-len(V)))
        seen = {}
        match = None
        for k in (reversed(range(len(E))) if reverse else range(len(E))):
            u, a, v = E[k]
            for key, x in (((u, a, 1), v), ((v, a, -1), u)):
                if key in seen:
                    match = k, x, seen[key]
                    break
                seen[key] = x
            if match:
                break
        if not match:
            return [name[x] for x in rep], {(name[u], a, name[v]) for u, a, v in E}, history
        k, x, y = match
        i, j = name[x], name[y]
        predicted = shortest if i == j else min(shortest, d[i][j], d[j][i])
        E.pop(k)
        rep = [y if z == x else z for z in rep]
        E = [(y if u == x else u, a, y if v == x else v) for u, a, v in E]


def tagged(n, d):
    return [(u, s, (u+s) % n) for u in range(n) for s in range(1, d+1)]


def pullback(n, E, m, H):
    A = [set() for _ in range(n*m)]
    for u, a, v in E:
        for x, b, y in H:
            if a == b:
                A[u*m+x].add(v*m+y)
    return A


def check_folds(q):
    g = q+1
    for d in (1, 2, 3):
        n = q*d+1
        E = tagged(n, d)
        rep, U, h = fold(n, E)
        assert rep == list(range(n)) and len(U) == n*d and h == [(g, 1+n*(d-1))]
        assert all(len({v for u, a, v in U if a == s}) == n for s in range(1, d+1))
        if d > 1:
            T = [(u, 1 if s == d else s, v) for u, s, v in E]
            r = gcd(n, d-1)
            for order in (False, True):
                f, R, hist = fold(n, T, order)
                assert all((f[u] == f[v]) == ((u-v) % r == 0)
                           for u in range(n) for v in range(n))
                assert len(R) == (d-1)*r and hist[-1] == (1, 1+(d-2)*r)
                assert all(ga >= gb and ra-rb in (0, 1)
                           for (ga, ra), (gb, rb) in zip(hist, hist[1:]))
        for m in (n, n+1, 2*n):
            P = pullback(n, E, m, tagged(m, d))
            length, count = lcm(n, m), gcd(n, m)
            assert girth(P) == (length+d-1)//d
            for a in range(count):
                ids = [(k % n)*m+(k+a) % m for k in range(length)]
                assert len(set(ids)) == length
                assert all(P[u] == {ids[(i+s) % length] for s in range(1, d+1)}
                           for i, u in enumerate(ids))
            uni = [F(1, n*m)]*(n*m)
            saddle(P, q, uni, uni, F(1+q*d, n*m))

    B = interval(q, 1)
    H = [[set(), set()]] + [[set()] for _ in range(q)]
    for inner in (False, True):
        if inner:
            H[0][0].add(1)
        D = substitute(B, H)
        cell = [0]+list(range(g))
        T = [(x, -1 if cell[x] == cell[y] else cell[x], y)
             for x, row in enumerate(D) for y in row]
        f, R, hist = fold(len(D), T)
        assert girth(D) == g and len(R) == g+int(inner)
        assert hist[0][1] == 2+int(inner) and hist[-1] == (1 if inner else g, 1+int(inner))
        assert len(set(f)) == g and f[0] == f[1]
        step_f, step_R, _ = fold(len(D), [(u, 2 if a < 0 else 1, v) for u, a, v in T])
        assert len(set(step_f)) == g and len(step_R) == g+int(inner)
        assert (len(step_R) == g*len({a for _, a, _ in step_R})) == (not inner)
        assert len(fold(len(D), [(x, k, y) for k, (x, _, y) in enumerate(T)])[2]) == 1
    n = 2*g
    E = tagged(n, 1)
    T = [(i, i, (i+1) % n) for i in range(n)] + [(g, 0, 1)]
    assert len({(u, a) for u, a, _ in T}) == len(T)
    assert fold(n, T)[2][-1][0] == g
    P = pullback(n, E, n, [(u, 2, v) for u, _, v in E])
    assert girth(P) is None
    uni = [F(1, n*n)]*(n*n)
    saddle(P, q, uni, uni, F(1, n*n))


def solve(rows, rhs):
    n = len(rows)
    R = [list(map(F, row))+[F(x)] for row, x in zip(rows, rhs)]
    for i in range(n):
        p = next(k for k in range(i, n) if R[k][i])
        R[i], R[p] = R[p], R[i]
        R[i] = [x/R[i][i] for x in R[i]]
        for j in range(n):
            if i != j and R[j][i]:
                R[j] = [x-R[j][i]*y for x, y in zip(R[j], R[i])]
    return [row[-1] for row in R]


def transitions(edges):
    go = {}
    for i, a, j in edges:
        assert (i, a) not in go and (j, -a) not in go
        go[i, a] = j
        go[j, -a] = i
    return go


def returns(go, word):
    state = 0
    for a in word:
        state = go.get((state, a))
        if state is None:
            return False
    return state == 0


def check_languages(q):
    """Intersection and the strict missing-germ case of the product bound."""
    n, m = 2*q+1, q+2
    E, H = tagged(n, 2), tagged(m, 2)
    first = transitions(E)
    for full in (False, True):
        T = H if full else H[1:]
        second = transitions(T)
        product = transitions([(i*m+x, a, j*m+y) for i, a, j in E
                               for x, b, y in T if a == b])
        words = [[1]*n, [1]*m, [1]*(m*n), [2, -1, -1], [-1, 2, -1]]
        for word in words:
            assert returns(first, word) == (sum(word) % n == 0)
            assert returns(product, word) == (returns(first, word) and returns(second, word))
        A = pullback(n, E, m, T)
        p = [F(1, n*m)]*(n*m)
        col = loads(A, q, p)
        assert max(col) == F(1, m) and (min(col) == max(col)) == full
        # If equality held every product row would bind. The exact integer
        # congruence rules out a zero entry of the resulting column law.
        assert all((int(i == j)+q*int(j in row)) % q == int(i == j)
                   for i, row in enumerate(A) for j in range(n*m))
        if not full:
            # A small explicit perturbation gives a strict minimizing law.
            # The constant-on-first-coordinate system reduces to m equations.
            C = steps(m, 2)
            C[0].remove(1)
            system = [[int(i == j)+q*int(j in C[i]) for i in range(m)] for j in range(m)]
            r = solve(system, [-int(j == 1) for j in range(m)])
            # Adding mass at the slack column direction raises that load only.
            assert sum(r) < 0
            eps = F(1, 2*m)/(1+max(map(abs, r)))
            corrected = [(F(1, m)-eps*x)/n for x in r]*n
            assert min(corrected) > 0 and sum(corrected) > 1
            assert m*max(loads(A, q, corrected)) < sum(corrected)


def check_profile(q):
    n = 2*q+1
    E = tagged(n, 2)
    for tight in (False, True):
        X = {1, 2, 3} if tight else {1, 3}
        A = interval(q, 2)+[X]
        A[0].add(n)
        assert girth(A) == q+1 and prime(A)
        dist = distances(A)
        assert all(min(dist[i][j], dist[j][i]) <= q
                   for i in range(n+1) for j in range(i))
        T = E+[(0, 3, n)]+[(n, 4, x) for x in X]
        f, R, hist = fold(n+1, T)
        assert len(set(f[:n])) == 1 and f[n] != f[0] and len(R) == 4
        assert hist[-1] == (1, 3)
        cells = (range(n), [n])
        profile = [[max(sum(int(y == x)+q*int(y in A[x]) for x in S)*F(1, len(S))
                        for y in H) for H in cells] for S in cells]
        assert profile == [[1, F(q, n)], [q, 1]]
        assert max(loads(A, q, [F(1, n+1)]*(n+1))) > 1
        w = [F(1, n)]*n+[F(0)]
        if tight:
            saddle(A, q, w, w, 1)
        else:
            T = [[int(i == j)+q*int(j in A[i]) for i in range(n)] for j in range(n)]
            r = solve(T, [-q*int(j in X) for j in range(n)])
            eps = F(1, 2*n)/(1+max(map(abs, r)))
            p = [F(1, n)+eps*x for x in r]+[eps]
            assert min(p) > 0 and max(loads(A, q, p)) == 1 < sum(p)


def circuits(A):
    for root in range(len(A)):
        stack = [(root,)]
        while stack:
            path = stack.pop()
            for j in A[path[-1]]:
                if j == root:
                    yield path
                elif j > root and j not in path:
                    stack.append(path+(j,))


def check_mixture(q):
    L = q-1
    n = 3*q+2
    A = [set() for _ in range(n)]
    strings = [list(range(2+i*L, 2+(i+1)*L)) for i in range(3)]
    ts = list(range(n-3, n))
    starts = [r[0] for r in strings]
    A[0], A[1] = set(starts), {0}
    for i, r in enumerate(strings):
        for x, y in zip(r, r[1:]):
            A[x].add(y)
        A[r[-1]] = {starts[(i+1) % 3], ts[i], 1}
        A[ts[i]] = {0}
    assert prime(A) and girth(A) == q+1
    assert sum(map(len, A))-n+1 == 9
    C = list(circuits(A))
    assert len(C) == 19
    assert sorted(map(len, C)) == sorted([3*L]+[k*L+2 for k in (1, 2, 3)]*6)
    K = 3*q*q+q-2
    a, b, beta = F(2*q-1, K), F(q, K), F(3*q*q, K)
    p = [a, F(0)]+[b]*(3*L)+[a/3]*3
    mix = [F(0)]*n
    for path in C:
        indicator = [int(i in path) for i in range(n)]
        assert max(loads(A, q, indicator)) > len(path)
        mass = (b-a/3 if 0 not in path else
                a/3 if len(path) == L+2 and 1 not in path else 0)
        for i in path:
            mix[i] += mass
    assert mix == p and min(p) >= 0 and sum(p) == 1
    z = loads(A, q, p)
    assert max(z) == z[1] == z[starts[0]] == beta <= 1
    assert {i for i, x in enumerate(z) if x == beta} == set(starts+[1])
    # Independent lower witness against all simple-cycle laws.
    # At the intersection choose the two affine slopes to cancel.
    slope = F(3*q*L-2*(q+1), 3*L)
    alpha = slope/(slope+F(2*q, L))
    w = [alpha if i == 1 else (1-alpha)/3 if i in starts else F(0) for i in range(n)]
    scores = [w[i]+q*sum(w[j] for j in row) for i, row in enumerate(A)]
    assert min(w) >= 0 and sum(w) == 1
    assert min(sum(scores[i] for i in path)/len(path) for path in C) == beta


def deficiency(A, p):
    best = 0
    for mask in range(1 << len(A)):
        S = {i for i in range(len(A)) if mask >> i & 1}
        N = set().union(*(A[i] for i in S))
        best = max(best, sum(p[i] for i in S)-sum(p[i] for i in N))
    return best


def check_hall(q):
    g = q+1
    B = interval(q, 1)
    for H0 in ([set(), set()], [{1}, set()], B):
        H = [H0]+[[set()] for _ in range(q)]
        A = substitute(B, H)
        for step in range(3):
            p = [F(1+(i*step) % 5) for i in range(len(A))]
            p = [x/sum(p) for x in p]
            a = [sum(p[:len(H0)])]+p[len(H0):]
            z = [deficiency(H0, p[:len(H0)])]+a[1:]
            predicted = 0
            for mask in range(1 << g):
                J = {i for i in range(g) if mask >> i & 1}
                N = {(i+1) % g for i in J}
                predicted = max(predicted, sum(z[i] for i in J-N)-sum(a[i] for i in N-J))
            assert deficiency(A, p) == predicted
            assert max(loads(A, q, p)) == max(
                [max(loads(H0, q, p[:len(H0)]))+q*a[-1]] +
                [a[i]+q*a[i-1] for i in range(1, g)])


def check_curve(q):
    """Upper phase laws and affine lower witnesses along the entire Hall curve."""
    g = q+1
    cycle = interval(q, 1)
    R = [[int(i == j)+q*int(j in cycle[i]) for j in range(g)] for i in range(g)]
    for s in (2, 3, g+1):
        T = [row.copy() for row in R]
        T[0][0] = F(1, s)
        col, row = solve(T, [1]*g), solve(list(zip(*T)), [1]*g)
        assert sum(col) == sum(row) > 1 and min(col+row) > 0
        v = 1/sum(row)
        a = [v*x for x in row]
        A = substitute(cycle, [[set() for _ in range(s)]]+[[set()] for _ in range(q)])
        w, p = [([v*x[0]/s]*s+[v*y for y in x[1:]]) for x in (col, row)]
        saddle(A, q, w, p, v)
        d = [-1]+[(-1)**(g-1-i) for i in range(1, g)]
        assert all(d[i]*(a[i]-a[i-1]) > 0 for i in range(g))
        k = [F(d[i]-d[(i+1) % g], 2) for i in range(g)]
        z = solve(R, k)
        assert z[0] == max(z) == (1-F(1, q)**(2*(g//2)))/((q-1)*(1-F(-1, q)**g))
        law = [(1-x/z[0])/g for x in z]
        assert sum(law) == 1 and min(law) == law[0] == 0
        assert all(sum(x*y for x, y in zip(r, law)) == 1-k[i]/(g*z[0])
                   for i, r in enumerate(T))
        for t in (F(0), F(1, 3), F(1)):
            b = [t*x+(1-t)/g for x in a]
            delta = sum(abs(b[i]-b[i-1]) for i in range(g))/2
            assert delta == sum(x*y for x, y in zip(k, b))
            upper = max(sum(x*y for x, y in zip(c, b)) for c in zip(*T))
            assert upper == 1-delta/(g*z[0]) == t*v+1-t


def evaluate(coeff, t):
    v = 0
    for a in coeff:
        v = v*t+a
    return v


def check_substitution(q):
    g = q+1
    C = interval(q, 1)
    for d in (1, 2, 3):
        A = interval(q, d)
        n = len(A)
        W = [[(i+s) % n for s in range(1, d+1)] for i in range(n)]
        assert list(map(set, W)) == A and abs(charpoly(A)[-1]) == d
        assert all(sorted(w[e] for w in W) == list(range(n)) for e in (0, -1))
        c = gcd(n, d-1)
        assert turns(W) == {(i, j) for i in range(n) for j in range(n)
                            if d > 1 and (j-i-1) % c == 0}
        power = A
        for k in range(1, q+3):
            assert girth(power) == next(t for t in range(1, n+1)
                                       if (k*t-1)//n < (d*k*t)//n)
            power = [set().union(*(A[j] for j in row)) for row in power]
        dist = distances(A)
        assert all(dist[j][i] == q for i, row in enumerate(A) for j in row)
        assert max(map(max, dist)) == q
        # Directed cycle stretch on two translation-invariant metrics.
        if d > 1:
            X = [d+1]*d
            Y = [2*s for s in range(1, d+1)]
            assert sum(X) == sum(Y)
            for x, y, val, s in ((X, Y, F(2*d, d+1), d), (Y, X, F(d+1, 2), 1)):
                assert max(F(b, a) for a, b in zip(x, y)) == val
                assert gcd(n, s) == 1 and y[s-1] == val*x[s-1]
                assert all((i+s) % n in A[i] for i in range(n))

    # Heterogeneous cycle base. Child regularity gives a degree-g quotient.
    H = [interval(q, 2)]+[C]+[[set()] for _ in range(g-2)]
    D = substitute(C, H)
    n = len(D)
    coeff = charpoly(D)
    factors = list(map(charpoly, H))
    degrees = [len(A[0]) for A in H]
    size_product = 1
    for A in H:
        size_product *= len(A)
    for t in range(3, n+4):
        den = num = 1
        for d, P in zip(degrees, factors):
            den *= t-d
            num *= evaluate(P, t)
        assert den*evaluate(coeff, t) == num*(den-size_product)
    lo, hi = F(2), F(n)
    for _ in range(32):
        t = (lo+hi)/2
        prod = 1
        for d in degrees:
            prod *= t-d
        if prod < size_product:
            lo = t
        else:
            hi = t
    assert evaluate(coeff, lo) < 0 <= evaluate(coeff, hi)
    w = [F(1, g*len(A)) for A in H for _ in A]
    saddle(D, q, w, w, 1)
    assert girth(D) == g
    # Anchored immersion and a second computation by inflating the words.
    B = interval(q, 2)
    h = len(B)
    A = substitute(C, [B]*g)
    W = []
    for i in range(g):
        block = [(i+1) % g*h+j for j in range(h)]
        for j in range(h):
            W.append([i*h+(j+1) % h]+block+[i*h+(j+2) % h])
    assert list(map(set, W)) == A
    assert all(sorted(w[e] for w in W) == list(range(g*h)) for e in (0, -1))
    assert all(len(w) == h+2 for w in W)
    # Two parenthesizations give the same globally ordered substitution words.
    cells = [[set(), set()]]+[[set()] for _ in range(g*h-1)]
    left = substitute(A, cells)
    right = substitute(C, [substitute(B, cells[i*h:(i+1)*h]) for i in range(g)])
    assert left == right
    assert turns(list(map(sorted, left))) == turns(list(map(sorted, right)))
    expected = turns(W)
    stage = W
    seen = set()
    for _ in range(h+1):
        for w in stage:
            seen.update(zip(w, w[1:]))
        if seen == expected:
            break
        # Retain boundary and internal turns without growing the actual words.
        stage = [[W[i][-1], W[j][0]] for i, j in seen]
    assert seen == expected
    ell = [1+(i % 5) for i in range(g*h)]
    Y = [sum(ell[j] for j in w) for w in W]
    assert sum(Y) == (h+2)*sum(ell)
    ratios = [F(y, (h+2)*x) for x, y in zip(ell, Y)]
    for i in range(g):
        ext = sum(ell[j] for j in range(g*h) if j//h in C[i])
        for u in range(h):
            assert Y[i*h+u] == ext+sum(ell[i*h+j] for j in B[u])
    assert max(ratios) > 1 > min(ratios)
    assert max(1/r for r in ratios) == 1/min(ratios)


def check_geometry(q):
    g = q+1
    # Pillar 42 comparison. A unit choice in each cell gives the cut mixture.
    r = g+1
    D = substitute(interval(q, 1), [[set() for _ in range(r)]]*g)
    d = distances(D)
    b = F(g*(r-1), r)
    for i, row in enumerate(d):
        for j, x in enumerate(row):
            cut = 0 if i == j else g if i//r == j//r else b
            assert x <= cut <= b*x
            if j in D[i]:
                assert d[j][i] == q < b
    # Directed common prefix fold, two laps of prescribed lengths.
    data = [(F(g)*(2+t), F(g)*(3-t), t) for t in (F(0), F(1, 3), F(2, 3), F(1))]
    for i, (a, b, t) in enumerate(data):
        assert a+b == 5*g and min(a-t, b-t) > 0
        for c, d, s in data[i+1:]:
            M = max(c/a, d/b)
            assert M == c/a and max(a/c, b/d) == b/d
            assert M*t <= s and c-M*t <= M*(a-t) and d-M*t <= M*(b-t)
    # Fixed volume potentials preserve every cycle length.
    for path in circuits(interval(q, 2)):
        edges = list(zip(path, path[1:]+path[:1]))
        assert sum(2*g+v-u for u, v in edges) == 2*g*len(path)


def good_turn_bound(T, n, cost):
    """No positive closed walk, detected by n rounds from a zero source."""
    p = [0]*n
    for _ in range(n):
        old = p
        p = old.copy()
        for u, v in T:
            p[v] = max(p[v], old[u]+cost[u])
        if p == old:
            return True
    return False


def integer_rank(rows):
    basis = {}
    for row in rows:
        v = row.copy()
        for i, x in enumerate(v):
            if not x:
                continue
            if i not in basis:
                basis[i] = v
                break
            b = basis[i]
            v[:] = [b[i]*y-x*z for y, z in zip(v, b)]
            scale = gcd(*v) or 1
            v[:] = [y//scale for y in v]
    return len(basis)


def check_turn_rank(q, W):
    """Compute the quotient rank by path integration, independently of (35b)."""
    n = len(W)
    A = list(map(set, W))
    assert all(len(x) == len(y) for x, y in zip(W, A))
    T = turns(W)
    out = [{v for a, v in T if a == i} for i in range(n)]
    classes = list(range(n))
    for row in out:
        labels = {classes[j] for j in row}
        classes = [min(labels) if j in labels else j for j in classes]
    names = {x: i for i, x in enumerate(sorted(set(classes)))}
    classes = [names[x] for x in classes]
    U = [set() for _ in names]
    for i, w in enumerate(W):
        U[classes[i]].add(classes[w[0]])
    assert all(len(row) == 1 for row in U)
    # charpoly coefficients in descending t order are det(I-zA) in ascending z.
    det = charpoly(A)
    assert det[1:q+1] == [0]*q
    numer = [x-y for x, y in zip(det+[0], [0]+det)]
    denom = charpoly(U)
    quotient = []
    for i, x in enumerate(numer):
        quotient.append(x-sum(denom[j]*quotient[i-j]
                              for j in range(1, min(i+1, len(denom)))))
    degree = max(i for i, x in enumerate(quotient) if x)
    assert degree >= q+1
    # Build P^n. The rank left after subtracting path potentials is rank Q^n.
    R = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(n):
        R = [[sum(col) for col in zip(*(R[j] for j in row))] for row in A]
    pot = {0: [0]*n}
    todo = [0]
    while todo:
        i = todo.pop()
        for j in out[i]:
            if j not in pot:
                pot[j] = [x+y for x, y in zip(pot[i], R[i])]
                todo.append(j)
    assert len(pot) == n
    defect = [[x+y-z for x, y, z in zip(pot[i], R[i], pot[j])] for i, j in T]
    assert integer_rank(defect) == degree
    assert all(sum(denom[j]*quotient[i-j] for j in range(len(denom))
                   if 0 <= i-j <= degree) == (numer[i] if i < len(numer) else 0)
               for i in range(n+len(denom)+1))


def check_rank_examples(q):
    for d in (2, 3):
        n = q*d+1
        check_turn_rank(q, [[(i+s) % n for s in range(1, d+1)] for i in range(n)])
    n = 2*q+1
    doubled = substitute(interval(q, 2), [[set(), set()]]*n)
    assert doubled[0] == doubled[1] and girth(doubled) == q+1
    check_turn_rank(q, list(map(sorted, doubled)))


def check_train(q):
    n = 3*q
    A = steps(n, 1)
    for i in (n-3, n-2):
        A[i].add(0)
    W = [sorted(row) for row in A]
    assert prime(A) and girth(A) == n-2 and 1+3*q > n
    check_turn_rank(q, W)
    P = charpoly(A)
    assert P == [1]+[0]*(n-3)+[-1]*3
    lo, hi = F(1), F(4, 3)
    for _ in range(40):
        t = (lo+hi)/2
        if evaluate(P, t) < 0:
            lo = t
        else:
            hi = t
    assert evaluate(P, lo) < 0 <= evaluate(P, hi)
    assert 1+q*hi < sum(hi**(-j) for j in range(n))
    T = turns(W)
    assert all(any(i == u for u, _ in T) for i in range(n))
    # Compare the first weak cycle bound with the first strict pointwise one.
    columns = [[int(i == j)+q*int(j in row)-1 for i, row in enumerate(A)]
               for j in range(n)]
    first = None
    pointwise = None
    for k in range(200*n):
        if first is None and all(good_turn_bound(T, n, c) for c in columns):
            first = k
        if pointwise is None and max(map(max, columns)) <= 0:
            pointwise = k
        if max(map(max, columns)) < 0:
            break
        columns = [[sum(c[j] for j in row) for row in A] for c in columns]
    assert first is not None and first <= pointwise <= k and max(map(max, columns)) < 0
    # Construct an integral incidence matrix from the strict rational dual.
    mass = [1]*n
    for _ in range(k):
        mass = [x-y for x, y in zip(loads(A, 1, mass), mass)]
    assert [x-sum(mass) for x in loads(A, q, mass)] == list(map(sum, columns))
    indeg = [x-1 for x in loads(A, 1, [1]*n)]
    r = lcm(*mass)*lcm(*indeg)
    weighted = [[r*mass[j]//(mass[i]*indeg[j]) if j in row else 0
                 for j in range(n)] for i, row in enumerate(A)]
    assert all(sum(mass[i]*x for i, x in enumerate(col)) == r*mass[j]
               for j, col in enumerate(zip(*weighted)))
    # Independent depth obstruction on the expanding tight interval.
    L = interval(q, 2)
    m = len(L)
    U = turns([[(i+1) % m, (i+2) % m] for i in range(m)])
    col = [int(i == 0)+q*int(0 in row)-1 for i, row in enumerate(L)]
    for _ in range(m+1):
        assert sum(col) == 0 and not good_turn_bound(U, m, col)
        col = [sum(col[j] for j in row) for row in L]
    return first, pointwise, k


def check_nielsen(W, heights, polynomial, reverse, gate):
    """Check rose inverses, illegal turns, metric inequalities and terminal folds."""
    from itertools import groupby

    n = len(W)
    first = [w[0] for w in W]
    assert sorted(first) == list(range(n))
    pre = {letter: i for i, letter in enumerate(first)}
    # Runs are (zero-based letter, signed exponent). Repeated letters stay compressed.
    pos = [[(j, sum(1 for _ in block)) for j, block in groupby(w)] for w in W]
    inv = [None] * n
    for i, word in enumerate(pos):
        assert word[0][1] == 1
        assert all(len(W[pre[j]]) == 1 for j, _ in word[1:])
        inv[first[i]] = [(i, 1)] + [(pre[j], -k) for j, k in word[:0:-1]]

    def compose(images, word):
        out = []
        for j, k in word:
            image = images[j]
            assert abs(k) == 1 or len(image) == 1
            for i, e in (image if k > 0 else reversed(image)):
                power = e * k
                if out and out[-1][0] == i:
                    power += out.pop()[1]
                if power:
                    out.append((i, power))
        return out

    for i in range(n):
        assert compose(pos, inv[i]) == compose(inv, pos[i]) == [(i, 1)]
        assert len(inv[i]) == 1 or inv[i][0][0] != inv[i][-1][0]
    last = [w[-1] for w in W]
    it = list(range(n))
    for _ in range(n):
        it = [last[j] for j in it]
    assert len(set(zip(it, gate))) == len(set(gate)) == len(set(it))

    # Isolate the Perron root, then check the two sides of the length equations.
    lo, hi = F(1), F(2)
    while polynomial(hi) < 0:
        hi *= 2
    for _ in range(24):
        mid = (lo + hi) / 2
        if polynomial(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert 1 < lo < hi and polynomial(lo) < 0 <= polynomial(hi)
    for t in (lo, hi):
        L = [t**j for j in heights]

        def lengths(words):
            return [sum(abs(k) * L[j] for j, k in w) for w in words]

        raw = lengths(pos)
        assert max(b / c for b, c in zip(lengths(inv), L)) == reverse(t)
        for w, b, c in zip(W, raw, L):
            assert b - t*c == (0 if len(w) == 1 else -polynomial(t))
        # Before normalization the singleton loops remain isometric throughout.
        start = volume = sum(raw)
        witness = next(raw[i] for i, w in enumerate(W) if len(w) == 1)
        for i, word in enumerate(pos):
            residual = raw[i]
            for j, k in word[:0:-1]:
                assert raw[pre[j]] == L[j]
                for p in (F(1, 2), F(k, 2), F(2*k-1, 2)):
                    partial = volume - p*L[j]
                    assert residual > p*L[j] > 0 and volume > partial > 0
                    assert (witness / partial) / (witness / start) == start / partial
                residual -= k*L[j]
                volume -= k*L[j]
            assert residual == L[first[i]]
        assert volume == sum(L)


def check_auto(q):
    for n, s in ((2*q+1, 1), (q*(q+1)+1, q), (2*q+2, 2)):
        a = 4*n*n
        W = [[i+1] for i in range(n-1)] + [[0] + [s]*a]
        D = list(map(set, W))
        c = gcd(n, s)
        # The first n Krylov rows are the standard basis. The next is e_0+a e_s.
        assert all(W[i] == [i+1] for i in range(n-1))
        assert [W[-1].count(i) for i in range(n)] == [
            int(i == 0) + a*int(i == s) for i in range(n)]
        coeffs = [1] + [0]*n
        coeffs[-1] = coeffs[n-s] = -1
        assert charpoly(D) == coeffs
        assert girth(D) == n-s >= q+1
        assert all((j-i-1) % c == 0 for i, w in enumerate(D) for j in w)
        assert turns(W) == ({(i, (i+s) % n) for i in range(s)} |
                            {(i, j) for i in range(s, n) for j in range(n)
                             if (i-j) % c == 0})
        assert (1-F(2, a))**(n*n) >= F(1, 2)
        balanced = {(k*s//c, k*(n-s)//c) for k in range(c+1)}
        for u in range(n+1):
            for v in range(n-u+1):
                assert (v*s == u*(n-s)) == ((u, v) in balanced)
        check_nielsen(W, range(n), lambda t: t**n-a*t**s-1,
                      lambda t: t**(n-1)+a*t**(s-1), [i % (n-s) for i in range(n)])

    h = q+1
    C = interval(q, 1)
    for A in (interval(q, 2), substitute(C, [C]*h)):
        n = len(A)
        d = len(A[0])
        assert all(len(row) == d for row in A)
        W = []
        gate = []
        for i, row in enumerate(A):
            W.extend([[i*h+j] for j in range(1, h)])
            W.append([i*h] + [j*h+h-1 for j in sorted(row)])
            for s in range(h):
                j = i
                for _ in range(s):
                    j = max(A[j])
                gate.append(j)
        # For nonpermutation last letters, eventual collisions on the base matter.
        for _ in range(n):
            gate = [max(A[j]) for j in gate]
        D = list(map(set, W))
        assert girth(D) == min(h, girth(A))
        transient = {(i*h+s, min(A[i])*h+(s-1) % h)
                     for i in range(n) for s in range(h-1)}
        assert {(j, k) for j, k in turns(W) if j % h != h-1} == transient
        check_nielsen(W, [i % h for i in range(n*h)], lambda t: t**h-d*t**(h-1)-1,
                      lambda t: t**(h-1)+d*t**(h-2), gate)
        if n*h <= 50:
            # Expand det((t^h-1)I - t^(h-1) A) in descending powers.
            expected = [0] * (n*h+1)
            for i, coeff in enumerate(charpoly(A)):
                for j in range(n-i+1):
                    expected[i+h*j] += coeff * comb(n-i, j) * (-1)**j
            assert charpoly(D) == expected


def check_blind(q):
    g = q + 1
    n = 3 * g
    vertices = range(n)

    def words(pattern):
        return [[(3*i + int(d)) % n for d in w] for i in range(g) for w in pattern]

    plus = words(("534", "305", "430"))
    minus = words(("53421", "35", "43"))
    A, B = ([set(w) for w in W] for W in (plus, minus))
    rev = [(-3*(v//3) + (-v) % 3) % n for v in vertices]
    assert all(rev[rev[v]] == v for v in vertices)
    assert {(rev[v], rev[u]) for u in vertices for v in A[u]} == {
        (u, v) for u in vertices for v in B[u]}
    for side, (W, D) in enumerate(((plus, A), (minus, B))):
        assert girth(D) == g and prime(D)
        assert sum(map(len, D)) == sum(map(len, W)) == 9*g
        assert (max(map(len, W)) >= 4) == bool(side)
        seeds = [(a, b) for w in W for a, b in zip(w, w[1:])]
        assert len(seeds) == 6*g and len(set(seeds)) == (5+side)*g
        deg = [sum(j in row for row in D) for j in vertices]
        assert (len(D[0]), deg[0]) == ((5, 3) if side else (3, 5))
        # Perron metrics on both delayed roses, including the irregular side.
        u = [1 if not side or i % 3 else 2 for i in vertices]
        assert all(sum(u[j] for j in row) == 3*u[i] for i, row in enumerate(D))
        for t in (F(3), F(4)):
            base = [t**(g-1)*u[i] for i in vertices]
            for i, row in enumerate(D):
                residual = u[i]+sum(base[j] for j in row)-t*base[i]
                assert residual == u[i]*(1+3*t**(g-1)-t**g)
                inverse = base[i]+t**(g-2)*sum(u[j] for j in row)
                assert inverse/u[i] == t**(g-1)+3*t**(g-2)
        assert {(a+b) % 3 for w in W for a, b in zip(w, w[1:])} == {0, 1, 2}
        assert turns(W) == {(u, v) for u in vertices for v in vertices}
        for end, step in ((0, 9), (-1, 6)):
            f = [w[end] for w in W]
            assert sorted(f) == list(vertices)
            assert all(f[f[f[v]]] == (v+step) % n for v in vertices)
    for end in (0, -1):
        assert all(minus[rev[plus[v][end]]][end] == rev[v] for v in vertices)
    assert all(len(row) == 3 for row in A)  # Perron right and transposed left
    poly = charpoly(A)
    assert poly == charpoly(B) and len(poly) == n+1
    for x in range(n+1):
        a, b = 2, -2*(x+1)
        for _ in range(2, g+1):
            a, b = b, -2*(x+1)*b + x*x*a
        target = (x**g-(-1)**g) * (-1)**g * ((-x*x)**g-b+1)
        assert sum(c*x**(n-i) for i, c in enumerate(poly)) == target
    centers = [F(int(v % 3 == 0), g) for v in vertices]
    leaves = [F(int(v % 3 != 0), 2*g) for v in vertices]
    saddle(A, q, centers, centers, F(1))
    saddle(B, q, centers, leaves, F(q, g))

    # Represent every geometric edge by its orientation in A.
    edges = {(u, v) for u in vertices for v in A[u]}
    spoke = {e for e in edges if e[0]//3 == e[1]//3}
    h = {e: sum(v % 3 != 0 for v in e) for e in edges}
    L, s, b, K = F(11, 7), F(3, 7), F(5, 7), F(19, 14)
    X = dict.fromkeys(edges, F(1))

    def fold(t):
        return {e: L+t if e in spoke else b+h[e]*(s-t) for e in edges}

    Z, Y = fold(F(0)), fold(s)
    assert sum(X.values()) == sum(Y.values()) == 9*g
    flow = {(i, j): (1 if (i, j) in spoke else F(1, 2) if i % 3
                     else F(3, 2) if j % 3 else 2) for i, j in edges}
    assert all(sum(flow[i, j] for j in A[i]) ==
               sum(flow[j, i] for j in vertices if i in A[j]) for i in vertices)
    assert sum(flow.values()) == sum(flow[e]*Y[e] for e in edges) == 9*g
    potential = [(2-K)*int(v % 3 != 0) for v in vertices]
    for u, v in edges:
        assert Y[u, v]-K <= potential[u]-potential[v]
        assert X[u, v] <= F(7, 5)*Y[u, v]
        assert Z[u, v] <= L

    def lap(labels, directed):
        path = [3*i+a for i in range(g) for a in labels]
        assert len(set(path)) == len(path)
        circuit = []
        for u, v in zip(path, path[1:] + path[:1]):
            if (u, v) not in edges:
                assert not directed and (v, u) in edges
                u, v = v, u
            circuit.append((u, v))
        return lambda M: sum(M[e] for e in circuit)

    plain, alternating, long = lap([0], True), lap([1, 0], True), lap([1, 0, 2], False)
    assert plain(X) == F(7, 5)*plain(Y) and alternating(Y) == K*alternating(X)
    assert long(Y) == L*long(X)
    mid = {e: (1+Z[e])/2 for e in edges}
    path = [X, mid, Z, fold(s/2), Y]
    for i, (U, V) in enumerate(zip(path, path[1:])):
        slope = long(V)/long(U)
        assert long(V)*sum(U.values()) > long(U)*sum(V.values())
        for e in edges:
            if i < 2:
                assert V[e] <= slope*U[e]
            else:
                assert slope == 1
                assert V[e] == U[e] + (1 if e in spoke else -h[e])*s/2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for cutoff in range(2, 8):
        check_folds(cutoff)
        check_languages(cutoff)
        check_profile(cutoff)
        check_mixture(cutoff)
        check_hall(cutoff)
        check_curve(cutoff)
        check_substitution(cutoff)
        check_geometry(cutoff)
        check_rank_examples(cutoff)
        depths = check_train(cutoff)
        check_auto(cutoff)
        check_blind(cutoff)
        print(f"q={cutoff}  turn depth={depths[0]}  weak row depth={depths[1]}  "
              f"strict row depth={depths[2]}  OK")
    print("All finite exact checks passed.")
