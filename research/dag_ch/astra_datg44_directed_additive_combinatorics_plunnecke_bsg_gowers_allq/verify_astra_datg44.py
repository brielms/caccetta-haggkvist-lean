#!/usr/bin/env python3
"""Exact finite checks for DATG 44. Run with -B -W error. No external packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, factorial, lcm
from pathlib import Path
from resource import getrusage, RUSAGE_SELF
import sys

if not __debug__:
    raise RuntimeError("Run without optimization so all assertions execute.")
sys.dont_write_bytecode = True
counts = Counter()


def vertices(D):
    return frozenset(range(len(D)))


def freeze(rows):
    return tuple(map(frozenset, rows))


def rev(D):
    R = [set() for _ in D]
    for i, row in enumerate(D):
        for j in row:
            R[j].add(i)
    return freeze(R)


def image(D, S):
    return frozenset().union(*(D[i] for i in S))


def gamma(D):
    return tuple(row | {i} for i, row in enumerate(D))


def ball(D, S, r):
    X = frozenset(S)
    for _ in range(r):
        X |= image(D, X)
    return X


def subsets(S, empty=False):
    for k in range(0 if empty else 1, len(S) + 1):
        for X in combinations(S, k):
            yield frozenset(X)


def mass(w, X):
    return sum(w[x] for x in X)


def uniform(n):
    return (F(1, n),) * n


def unit(n):
    return (1,) * n


def normalize(a):
    return tuple(F(i, sum(a)) for i in a)


def free(D, q, strong=True):
    V = vertices(D)
    for x in V:
        assert D[x] <= V
        S = {x}
        for _ in range(q):
            S = image(D, S)
            assert x not in S
    if strong:
        assert all(ball(G, {0}, len(D)) == V for G in (D, rev(D)))
    counts['short return checks'] += 1


def prime(D):
    V = vertices(D)
    R = rev(D)
    for a, b in combinations(V, 2):
        X, todo = {a, b}, [b]
        while todo and len(X) < len(D):
            v = todo.pop()
            forced = ((D[a] ^ D[v]) | (R[a] ^ R[v])) - X
            X.update(forced)
            todo.extend(forced)
        assert X == V
    counts['prime graphs'] += 1


def interval(n, d=1):
    return freeze({(i + j) % n for j in range(1, d + 1)} for i in range(n))


def fan(n, m, hub=1):
    D = list(interval(n))
    D[hub] |= {(hub + j) % n for j in range(2, m + 2)}
    return tuple(D)


def lex(G, H):
    cells = []
    start = 0
    for child in H:
        cells.append(tuple(range(start, start + len(child))))
        start += len(child)
    D = []
    for i, child in enumerate(H):
        outside = {v for j in G[i] for v in cells[j]}
        for row in child:
            D.append(outside | {cells[i][j] for j in row})
    return freeze(D), cells


def profile(D, S, r, w):
    val, args = None, set()
    for X in subsets(S):
        if mass(w, X) == 0:
            continue
        t = F(mass(w, ball(D, X, r)), mass(w, X))
        if val is None or t < val:
            val, args = t, {X}
        elif t == val:
            args.add(X)
    return val, args


def hall(G, A, U, Z, w, second=None):
    # Exact maximum over all endpoint subsets, including restricted layers.
    if second is None:
        second = G
    best = F(1)
    for a in A:
        M = G[a] & U
        for u in M:
            for T in subsets(second[u] & Z):
                Y = {y for y in M if second[y] & T}
                best = max(best, F(mass(w, T), mass(w, Y)))
    return best


def defects(D, A, U, Z, w):
    G = gamma(D)
    return hall(G, A, U, Z, w), hall(rev(G), Z, U, A, w)


def propagation(D, S, h, w):
    K, args = profile(D, S, 1, w)
    layers = [ball(D, S, i) for i in range(h + 1)]
    G = rev(gamma(D))
    ratios = [K]
    for i in range(1, h):
        f, b = defects(D, *layers[i-1:i+2], w)
        ratios.append(ratios[-1]*f*b)
    for X in args:
        prev, bound = X, mass(w, X)
        for r, ratio in enumerate(ratios, 1):
            Z = ball(D, X, r)
            bound *= ratio
            assert mass(w, Z) <= bound
            for T in subsets(Z):
                assert mass(w, T) <= ratio * mass(w, image(G, T) & prev)
            prev = Z
    counts['weighted propagation cases'] += 1


def lex_balls(G, H, D, cells, w, S, r):
    records = {}
    for X in subsets(S):
        pieces = [{j for j, x in enumerate(C) if x in X} for C in cells]
        J = {i for i, T in enumerate(pieces) if T}
        P, B = set(), J
        for _ in range(r):
            B = image(G, B)
            P.update(B)
        Y = {x for i in P for x in cells[i]}
        for i in J - P:
            Y.update(cells[i][x] for x in ball(H[i], pieces[i], r))
        assert Y == ball(D, X, r)
        records[X] = F(mass(w, Y), mass(w, X))
    val = min(records.values())
    assert (val, {X for X in records if records[X] == val}) == profile(D, S, r, w)
    counts['substitution ball subsets'] += len(records)


def colored(N, k, h, m, ell, r):
    # Data are keyed by a singleton (member), or by an inside/outside pair.
    layers, data = [], []
    for j in range(k, k+h+1):
        layer = []
        for X in subsets(range(N), True):
            if len(X) != j:
                continue
            keys = [(0, i) for i in X]
            keys += [(1, *pair) for pair in combinations(sorted(X), 2)]
            keys += [(2, *pair) for pair in combinations(sorted(set(range(N))-X), 2)]
            for vals in product(*(range((r, m, ell)[key[0]]) for key in keys)):
                layer.append(len(data))
                data.append((X, dict(zip(keys, vals))))
        assert len(layer) == comb(N, j)*r**j*m**comb(j, 2)*ell**comb(N-j, 2)
        layers.append(frozenset(layer))
    D = [set() for _ in data]
    for A, B in zip(layers, layers[1:]):
        for x, y in product(A, B):
            X, a = data[x]
            Y, b = data[y]
            if X < Y and all(a[t] == b[t] for t in a.keys() & b.keys()):
                D[x].add(y)
    D = freeze(D)
    free(D, h+2, False)
    A, U, Z = layers[0], layers[0] | layers[1], vertices(D)
    f, b = defects(D, A, U, Z, unit(len(D)))
    assert f <= m and b <= ell
    for i in range(1, h+1):
        assert profile(D, A, i, unit(len(D)))[0] == F(sum(map(len, layers[:i+1])), len(A))
    counts['colored systems'] += 1


def check_growth():
    for q in range(2, 9):
        for d in (1, 2, 3):
            n = q*d+1
            D = interval(n, d)
            V = vertices(D)
            free(D, q)
            assert defects(D, V, V, V, unit(n)) == (1, 1)
            for r in range(1, q+1):
                s = min(6, n)
                S = frozenset(range(s))
                assert profile(D, S, r, unit(n)) == (F(min(n, s+r*d), s), {S})
                if n <= 11:
                    for X in subsets(V):
                        t = min(n, len(X)+r*d)
                        consecutive = (X == V or len(image(interval(n), X)-X) == 1)
                        assert (len(ball(D, X, r)) == t) == (t == n or consecutive)
                        assert len(ball(D, X, r)) >= t
                    assert profile(D, V, r, unit(n)) == (1, {V})
        for k, m in product((1, 2, 5), (2, 4)):
            n = m+k+q+2
            D = fan(n, m)
            V = vertices(D)
            free(D, q)
            prime(D)
            S = frozenset(i % n for i in range(1-k, 1))
            assert profile(D, S, 1, unit(n)) == (F(k+1, k), {S})
            second = 1 + F(m+2, k)
            if k > 1:
                second = min(second, 1+F(2, k-1))
            assert profile(D, S, 2, unit(n))[0] == second > F(k+1, k)**2
            assert defects(D, V, V, V, unit(n)) == (m+1, 2)
            assert len(ball(D, S, 2)) == k+m+2
            # Compression (5), including overlapping copies.
            Y, budget = set(), 0
            for shift in (0, 1, 3, 4):
                Y.update((i+shift) % n for i in S)
                budget += sum(len(D[(i+shift) % n] ^ {(j+shift) % n for j in D[i]})
                              for i in V)
                assert len(ball(D, Y, 1)) <= F(k+1, k)*len(Y)+budget
        D = fan(q+5, 2)
        for w in (unit(len(D)), tuple(i%3+1 for i in range(len(D)))):
            propagation(D, {0, 1, 3}, min(q, 4), w)
    D = interval(5)
    assert profile(D, vertices(D), 1, (1, 0, 0, 0, 0))[0] == 1
    for args in ((3, 1, 2, 2, 2, 1), (4, 1, 2, 2, 1, 1),
                 (4, 2, 2, 1, 2, 1), (4, 1, 2, 1, 1, 2)):
        colored(*args)
    for m, ell, h in product((1, 2), (1, 3), range(2, 7)):
        def sharp_ratio(k):
            N = k*k
            ratios = [F((N-j)*m**j*ell**(j+1), j+1) for j in range(k, k+h)]
            x = F(1)
            for a in reversed(ratios):
                x = 1+a*x
            return x/(1+ratios[0])**h
        assert sharp_ratio(6) < sharp_ratio(30) < (m*ell)**comb(h, 2)


def scores(D, q, w):
    return tuple(w[i]+q*mass(w, row) for i, row in enumerate(D))


def certificate(D, q, x, y):
    assert min(x) >= 0 and min(y) >= 0 and sum(x) == sum(y) > 0
    assert min(scores(D, q, x)) >= 1 >= max(scores(rev(D), q, y))
    counts['exact cover/packing pairs'] += 1
    return F(1, sum(x))


def game(D, q):
    """Bland simplex on the packing. Check both certificates on the graph."""
    n = len(D)
    T = [[F((i == j)+q*(i in D[j])) for j in range(n)]
         + [F(i == j) for j in range(n)] + [F(1)] for i in range(n)]
    T.append([F(-1)]*n + [F(0)]*(n+1))
    base = list(range(n, 2*n))
    while True:
        j = next((j for j, a in enumerate(T[-1][:-1]) if a < 0), None)
        if j is None:
            break
        _, _, i = min((row[-1]/row[j], base[i], i)
                      for i, row in enumerate(T[:-1]) if row[j] > 0)
        base[i] = j
        T[i] = [a/T[i][j] for a in T[i]]
        for h, row in enumerate(T):
            if h != i and row[j]:
                T[h] = [a-row[j]*b for a, b in zip(row, T[i])]
    y = [F(0)]*(2*n)
    for i, j in enumerate(base):
        y[j] = T[i][-1]
    return certificate(D, q, T[-1][n:2*n], y[:n])


def inverse_core(q, d):
    n = q*d+1
    D = interval(n, d)
    T = [[F((i == j)+q*(j in D[i])) for j in range(n)]
         + [F(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        r = next(i for i in range(j, n) if T[i][j])
        T[j], T[r] = T[r], T[j]
        T[j] = [v/T[j][j] for v in T[j]]
        for i in range(n):
            if i != j and T[i][j]:
                T[i] = [a-T[i][j]*b for a, b in zip(T[i], T[j])]
    assert all(row[:n] == [int(i == j) for j in range(n)] for i, row in enumerate(T))
    return [row[n:] for row in T]


def orbital(D, q):
    n = len(D)
    mask = Counter((y-x) % n for x, row in enumerate(D) for y in row)
    step = {j for j, a in mask.items() if q*a > n*(q-1)}
    H = freeze({(x+i) % n for i in step} for x in range(n))
    U = {x for x in range(n) if D[x] <= H[x]}
    L = sum(F(a*(n-a), n) for a in mask.values())
    assert 2*n*L == sum(len(D[(x+i) % n] ^ {(y+i) % n for y in D[x]})
                        for x, i in product(range(n), repeat=2))
    assert n-len(U) <= q*L
    free(H, q, False)
    d = len(step)
    for r in range(q+1):
        assert len(ball(H, {0}, r)) >= 1+r*d
    if U:
        law = normalize([int(i in U) for i in range(n)])
        assert max(scores(rev(D), q, law)) <= F(1+q*d, len(U))
    counts['orbital tests'] += 1
    return U, H, L


def chord_check(q, n):
    D = fan(n, 1, 0)
    free(D, q)
    prime(D)
    U, H, L = orbital(D, q)
    assert U == vertices(D)-{0} and H == interval(n) and L == 1-F(1, n)
    z = [(1-F(-1, q)**i)/(q+1) for i in range(1, n)]
    x, y = [z[-1], 0]+z[:-1], [0]+z[::-1]
    v = certificate(D, q, x, y)
    assert 1/v == F(n-1, q+1)+(1-F(-1, q)**(n-1))/(q+1)**2
    assert v < 1
    if n == q+2:
        assert len(U) == q+1 and max(scores(rev(D), q, uniform(n))) > 1
    if n == 2*q+2:
        assert q*L <= n-1-q
    if n <= 16:
        assert game(D, q) == v


def high_graph(q, t):
    pairs = list(combinations(range(t), 2))
    sizes = [2, len(pairs), t]+[1]*(q-2)
    D, C = lex(interval(q+1), [freeze(set() for _ in range(m)) for m in sizes])
    D = list(D)
    D[0] -= {C[1][0]}
    for i, pair in zip(C[1], pairs):
        D[i] -= {C[2][j] for j in pair}
    return tuple(D), C


def moments(D, w, k):
    R = rev(D)
    return tuple(sum(w[i]*mass(w, row)**k for i, row in enumerate(T)) for T in (R, D))


def cover_cost(D, X):
    m, n = len(X), len(D)
    if m == 1:
        return 0, 1
    h = sum(len(D[x] ^ D[y]) for x, y in combinations(X, 2))
    a = [len(set(X) & row) for row in rev(D)]
    assert h == sum(z*(m-z) for z in a)
    p, E = F(sum(a), m*n), F(sum(z*z for z in a), m*m*n)
    assert h == m*m*n*(p-E)
    return h, min(m, max(1, h//(m-1)))


def ruzsa(D, w):
    # Squared exponentials of the distances. Products compare rational logs.
    V = vertices(D)
    sizes = [mass(w, row) for row in D]
    if min(sizes) == 0:
        return
    rho = [[mass(w, X | Y)**2/(sizes[i]*sizes[j])
            for j, Y in enumerate(D)] for i, X in enumerate(D)]
    for i, j, k in product(V, repeat=3):
        assert 1 <= rho[i][j] <= rho[i][k]*rho[k][j]
    # Use the least common denominator to keep exact products small.
    den = lcm(*(x.denominator for x in w))
    logs = []
    for i in V:
        p = F(1)
        for j in V:
            p *= rho[i][j]**int(den*w[j])
        logs.append(p)
    center = min(V, key=logs.__getitem__)
    threshold = F(9, 4)
    X = {j for j in V if rho[center][j] <= threshold}
    assert all(rho[i][j] <= threshold**2 for i, j in product(X, repeat=2))
    assert threshold**int(den*(1-mass(w, X))) <= logs[center]
    counts['Ruzsa extractions'] += 1


def extract(D, mu, nu, q):
    V, R = vertices(D), rev(D)
    a = [mass(mu, row) for row in R]
    p = sum(x*y for x, y in zip(a, nu))
    E = sum(x*x*y for x, y in zip(a, nu))
    e = p-E
    assert 2*e == sum(mu[x]*mu[y]*mass(nu, D[x]^D[y]) for x, y in product(V, repeat=2))
    assert E == sum(mu[x]*mu[y]*mass(nu, D[x]&D[y]) for x, y in product(V, repeat=2))
    eta = E/p
    U = sum(nu[z]*a[z]*mass(nu, image(D, R[z])) for z in V)/p
    for theta in (F(1, 2), F(2, 3)):
        candidates = [R[z] for z in V if a[z] >= theta*eta and nu[z]]
        X = min(candidates, key=lambda X: mass(nu, image(D, X))/mass(mu, X))
        assert mass(nu, image(D, X))*(1-theta)*eta <= U*mass(mu, X)
    if mu == nu:
        z = max(V, key=a.__getitem__)
        balls = [mass(mu, ball(D, {z}, j)) for j in range(q)]
        assert balls[-1] <= 1-a[z] <= 1-eta
        assert min(y/x for x, y in zip(balls, balls[1:]))**(q-1) <= (1-eta)/mu[z]
        r = F(1, 3)
        dist = [sum(mu[y]*(mass(mu, D[x]^D[y])+mass(mu, R[x]^R[y])) for y in V) for x in V]
        c = min(V, key=dist.__getitem__)
        X = {y for y in V if mass(mu, D[c]^D[y])+mass(mu, R[c]^R[y]) <= r}
        assert mass(mu, X) >= 1-2*(2*p-sum(moments(D, mu, 2)))/r
    for t, r in product((F(1, 3), F(1, 2), F(3, 4)), (F(1, 5), F(1, 2))):
        Y = {z for z in V if a[z] >= t}
        assert mass(nu, Y) <= p+e/t
        X = {x for x in V if mass(nu, D[x]^Y) <= r}
        assert mass(mu, X) >= 1-e/(r*min(t, 1-t))
        assert all(mass(nu, D[x]^D[y]) <= 2*r for x, y in combinations(X, 2))
        X = {x for x in V if D[x] <= Y and mass(nu, Y-D[x]) <= r}
        assert mass(mu, X) >= 1-sum(z for z in a if 0 < z < t)-e/(t*r)
        assert image(D, X) <= Y
    counts['weighted BSG extractions'] += 1


def row_hist(D):
    return Counter((len(x), len(y), len(x & y)) for x, y in product(D, repeat=2))


def density(D):
    return F(sum(map(len, D)), len(D)**2)


def gram_boxes(D, centered=True):
    """Direct sums of scaled integer products. Return U2^4, R3^8, U3^8."""
    n = len(D)
    p = density(D) if centered else F(0)
    a, b = p.numerator, p.denominator
    rows = [[b*(j in row)-a for j in range(n)] for row in D]
    g2 = g4 = correction = 0
    for x, y in product(rows, repeat=2):
        xy = [u*v for u, v in zip(x, y)]
        c, h = sum(xy), sum(z*z for z in xy)
        g2 += c*c
        g4 += c**4
        correction += (n*h-c*c)**2
    rect = F(g4, n**6*b**8)
    return F(g2, n**4*b**4), rect, rect+F(correction, n**6*b**8*(n-1))


def hist_boxes(n, p, hist):
    c2 = c4 = correction = F(0)
    for (i, j, h), cnt in hist.items():
        r, s, t = F(i, n), F(j, n), F(h, n)
        c = t-p*(r+s)+p*p
        b = t*(1-p)**4+(r+s-2*t)*p*p*(1-p)**2+(1-r-s+t)*p**4
        c2 += cnt*c*c
        c4 += cnt*c**4
        correction += cnt*(b-c*c)**2
    return c2/n**2, c4/n**2, (c4+correction/(n-1))/n**2


def literal_cube(D):
    # Six independent variables, including two full symmetric groups.
    n = len(D)
    p = density(D)
    a, b = p.numerator, p.denominator
    G = list(permutations(range(n)))
    f = [[b*(j in row)-a for j in range(n)] for row in D]
    total = 0
    for x, z, i, j in product(range(n), repeat=4):
        face = [f[x][s[i]]*f[x][s[j]]*f[z][s[i]]*f[z][s[j]] for s in G]
        total += sum(u*v for u, v in product(face, repeat=2))
    counts['literal permutation cubes'] += 1
    return F(total, n**4*factorial(n)**2*b**8)


def multiply(X, Y):
    cols = list(zip(*Y))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in X]


def trace(X):
    return sum(row[i] for i, row in enumerate(X))


def diamond(D, centered):
    n = len(D)
    p = density(D) if centered else F(0)
    a, b = p.numerator, p.denominator
    X = [[b*(j in row)-a for j in range(n)] for row in D]
    Y = multiply(X, X)
    N = n**4*b**4
    result = F(sum(z*z for row in Y for z in row), N)
    assert result >= abs(F(trace(multiply(Y, Y)), N))
    gram, other = multiply(X, list(zip(*X))), multiply(list(zip(*X)), X)
    diff = sum((u-v)**2 for row, col in zip(gram, other) for u, v in zip(row, col))
    assert result + F(diff, 2*N) == gram_boxes(D, centered)[0]
    if not centered:
        R = rev(D)
        assert result*N == sum(len(d & c)**2 for d, c in product(D, R))
    return result


def additive_cube(n, d):
    # Center scaled by n. Compare the interval formula with eight factors.
    V = range(n)
    J = set(range(1, d+1))
    f = [n*(i in J)-d for i in V]
    y = 0
    coeff = (n*n, -n*d, -n*d, d*d)
    for a in V:
        K = {(x-a) % n for x in J}
        cells = (J & K, J, K, set(V))
        for b in V:
            shifted = [{(x-b) % n for x in T} for T in cells]
            y += sum(u*v*len(X & Y) for X, u in zip(cells, coeff)
                     for Y, v in zip(shifted, coeff))**2
    z = 0
    for x, a, b, c in product(V, repeat=4):
        z += (f[x]*f[(x+a) % n]*f[(x+b) % n]*f[(x+c) % n]
              *f[(x+a+b) % n]*f[(x+a+c) % n]*f[(x+b+c) % n]*f[(x+a+b+c) % n])
    assert y == z >= 0
    counts['additive cube comparisons'] += 1
    return F(z, n**12)


def interval_boxes(q, d, h=1):
    N = q*d+1
    D = interval(N, d)
    if h > 1:
        D, _ = lex(D, [freeze(set() for _ in range(h))]*N)
    n, p = N*h, F(d, N)
    H = Counter()
    for j in range(d+1):
        mult = (N-2*d+1 if not j else 1 if j == d else 2)
        H[(d*h, d*h, j*h)] = N*mult*h*h
    assert row_hist(D) == H
    u, r, cube = gram_boxes(D)
    assert (u, r, cube) == hist_boxes(n, p, H)
    assert u == F(2*d**3+d, 3*N**3)-p**4
    assert cube >= r >= u*u
    if n <= 5:
        assert literal_cube(D) == cube
    if N <= 15 and h == 1:
        additive_cube(N, d)
    counts['interval and join box profiles'] += 1
    return D


def sub_checks(q):
    G = interval(q+1)
    H = [interval(q+1)] + [freeze([{1}, set(), set()])] + [(frozenset(),)]*(q-1)
    D, C = lex(G, H)
    n = len(D)
    free(D, q)
    for w in (unit(n), tuple((i*i+1) % 7+1 for i in range(n))):
        S = frozenset(range(min(n, 8)))
        for r in range(1, q+1):
            lex_balls(G, H, D, C, w, S, r)
        law = normalize(w)
        sizes = [mass(law, c) for c in C]
        edges = [mass(sizes, row) for row in G]
        hst = Counter()
        for i, j in product(range(len(G)), repeat=2):
            W = [law[x] for x in C[i]]
            Z = [law[x] for x in C[j]]
            for a, b in product(range(len(C[i])), range(len(C[j]))):
                X, Y = H[i][a], H[j][b]
                r, s = edges[i]+mass(W, X), edges[j]+mass(Z, Y)
                if i == j:
                    t = edges[i]+mass(W, X & Y)
                else:
                    t = (mass(sizes, G[i] & G[j])+(i in G[j])*mass(W, X)
                         +(j in G[i])*mass(Z, Y))
                A, B = D[C[i][a]], D[C[j][b]]
                assert (r, s, t) == (mass(law, A), mass(law, B), mass(law, A & B))
                if w == unit(n):
                    hst[(r*n, s*n, t*n)] += 1
        if hst:
            assert hist_boxes(n, density(D), hst) == gram_boxes(D)
    v = cycle_value(q, [game(child, q) for child in H])
    assert game(D, q) == v < 1
    counts['unequal substitutions'] += 1


def cycle_value(q, c):
    # Compose affine maps, then perform the same computation backwards.
    def solve(order):
        a, b = F(0), F(1)
        for i in order:
            a, b = (1-c[i]*a)/q, -c[i]*b/q
        z = [None]*len(c)
        v = a/(1-b)
        for i in order:
            z[i] = v
            v = (1-c[i]*v)/q
        assert z[order[0]] == v and min(z) > 0
        return z
    g = len(c)
    x, y = solve(list(range(g))), solve(list(reversed(range(g))))
    assert sum(x) == sum(y)
    for i in range(g):
        assert c[i]*x[i]+q*x[(i+1) % g] == c[i]*y[i]+q*y[i-1] == 1
    assert (sum(x) == 1) == all(z == 1 for z in c)
    counts['cycle equalizers'] += 1
    return 1/sum(x)


def run_checks(D, q):
    """Check the trace expansion termwise, with no extraction of real roots."""
    n, p = len(D), density(D)
    assert 0 < p < F(1, 2)
    u4, r8, u8 = gram_boxes(D)
    x, y = moments(D, uniform(n), 2)
    b2, a2, s = x-p*p, y-p*p, p*(1-p)
    assert u4 >= a2*a2+b2*b2
    regular = a2 == b2 == 0
    design = regular and len({len(D[i]&D[j]) for i, j in combinations(range(n), 2)}) == 1
    for m, value in ((2, u4), (4, r8)):
        bound = (s**m + abs(n*b2-s)**m/(n-1)**(m-1))/n
        assert value >= bound and (value == bound) == design
    if regular:
        assert 2*u4 >= (q//4)*p**4
    assert u8 >= r8 >= u4*u4
    # Work with the integer multiple n*den(p) of F.
    a, b = p.numerator, p.denominator
    f = [[b*(j in row)-a for j in range(n)] for row in D]
    Z = f
    runs = {}
    for length in range(1, q+1):
        pure = F(trace(Z), (n*b)**length)
        runs[length] = F(sum(map(sum, Z)), n*(n*b)**length)
        if length == 1:
            assert runs[length] == 0
        else:
            assert runs[length]**4 <= (a2*b2)**2*u4**(length-2)
        if length >= 3:
            if length == 3:
                assert pure**2 <= s*u4
            else:
                assert pure**4 <= u4**length
            total, mult = p**length + pure, Counter()
            for word in product((0, 1), repeat=length):
                j = sum(word)
                if j == 0 or j == length:
                    continue
                start = word.index(0)
                pieces = ''.join(map(str, word[start:]+word[:start])).split('0')
                parts = [len(z) for z in pieces if z]
                if min(parts) == 1:
                    continue
                t = len(parts)
                mult[j, t] += 1
                term = p**(length-j)
                for z in parts:
                    term *= runs[z]
                assert term**4 <= p**(4*(length-j))*(a2*b2)**(2*t)*u4**(j-2*t)
                total += term
            assert total == 0
            for j in range(1, length):
                for t in range(1, min(j//2, length-j)+1):
                    assert mult[j, t]*t == length*comb(j-t-1, t-1)*comb(length-j-1, t-1)
            counts['forbidden word expansions'] += 1
        if length < q:
            Z = multiply(Z, f)


def alternating_test(q):
    n = 4*q
    D = fan(n, 1, 0)
    G = gamma(D)
    R = rev(G)
    free(D, q)
    prime(D)
    ceiling = 0
    for w in (unit(n), tuple(i%3+1 for i in range(n))):
        lower, exact = F(0), F(0)
        for x in range(n):
            Y = G[x]
            Z = image(R, Y)
            assert Z == {i for i in range(n) if G[i] & Y}
            up = hall(G, {x}, Y, Z, w, R)
            down = hall(G, Z, Y, {x}, w, R)
            P = F(mass(w, Y), w[x])**2*up*down
            assert mass(w, Z) <= P*w[x]
            lower += 1/P
            exact += F(w[x], mass(w, Z))
            if w == unit(n) and x >= 3:
                assert P == 4
        assert lower <= exact
        ceiling = max(ceiling, -(-lower.numerator//lower.denominator))
        if w == unit(n):
            assert lower > q-1
        counts['alternating Hall packings'] += 1
    # An explicit packing on this family, as well as the minimax formula.
    X = range(2, n, 2)
    assert all(G[i].isdisjoint(G[j]) for i, j in combinations(X, 2))
    assert len(X) >= ceiling
    chord_check(q, n)


def test_thresholds(q):
    for n in (q+2, 2*q+2, 3*q+2):
        chord_check(q, n)
    n = 3*q+2
    D = fan(n, 1, 0)
    p = density(D)
    b2 = moments(D, uniform(n), 2)[0]-p*p
    assert b2 == F(n-1, n**4)
    cap = 1-F(2, 2*q-1)
    h = 1//cap
    R2 = n*(h*cap**2+(1-h*cap)**2)-1
    assert 0 <= b2*R2 <= ((1-F(1, n))/q-p)**2 and 1-F(1, n) >= q*p
    assert gram_boxes(D, False)[0] == F(n+5, n**4)
    # The large chord uses its exact Gram histogram, without allocating n^2.
    n = (5*q)**4
    p = F(n+1, n*n)
    hist = Counter({(2, 2, 2): 1, (1, 1, 1): n-1, (2, 1, 1): 1, (1, 2, 1): 1,
                    (1, 1, 0): (n-1)*(n-2), (2, 1, 0): n-2, (1, 2, 0): n-2})
    assert sum(hist.values()) == n*n
    u4 = hist_boxes(n, p, hist)[0]
    R2 = n*(h*cap**2+(1-h*cap)**2)-1
    assert 0 < (1-F(1, n))/q-p and u4*R2**2 <= ((1-F(1, n))/q-p)**4
    counts['low energy and box thresholds'] += 1


def gadget(q, state, d=2, extra=()):
    N = q*d+1
    u, S, T = N, list(range(N+1, N+5)), list(range(N+5, N+8))
    J, heads = set(range(1, d+1)), [d+1, d+2, (2*d+1) % N]
    R = list(map(set, interval(N, d))) + [set() for _ in range(8)]
    R[0].add(u)
    R[u] = J | {heads[0]} | set(S)
    for s in S:
        R[s] = J | set(extra)
    for i, (t, z) in enumerate(zip(T, heads)):
        R[t] = J | {z}
        for s in S:
            R[s].add(z if ((s in (S[0], S[i+1])) != bool(state)) else t)
    return freeze(R)


def switch_cert(D, q, d, weak):
    N = q*d+1
    x, y = [F(1, N)]*N+[F(0)]*8, [F(1, N)]*N+[F(0)]*8
    target = F(1)
    if weak:
        R = inverse_core(q, d)
        a = [int(j == 0)-R[0][j] for j in range(N)]
        assert a == [q*sum(R[i][j] for i in range(1, d+1)) for j in range(N)]
        h = max(a)
        j, tau = a.index(h), 1/(N*h)
        assert h >= F(q, N) and tau <= F(1, q)
        for i in range(N):
            x[i] += tau*R[i][j]
            y[i] -= tau*a[i]
        y[N+1] = tau
        target = 1/(1+tau/N)
    assert certificate(D, q, x, y) == target
    return target, x, y


def common_hist(D):
    # All subsets of distinct tails suffice, by grouping repeated indices.
    V = vertices(D)
    H = Counter()
    def visit(X, i, s):
        H[s, len(X)] += 1
        for j in range(i, len(D)):
            visit(X & D[j], j+1, s+1)
    visit(V, 0, 0)
    assert sum(H.values()) == 2**len(D)
    return H


def reflection(D, E, N):
    S = set(range(N+1, N+5))
    Dm, Em = rev(D), rev(E)
    assert all(Dm[i] == Dm[N+1] for i in S)
    for i in range(len(D)):
        assert len(D[i]) == len(E[i]) and len(Dm[i]) == len(Em[i])
        if i not in S:
            assert D[i] == E[i]
        else:
            for j in range(len(D)):
                assert 2*((j in E[i])+(j in D[i])) == len(Dm[j] & S)
    assert all(len(a & b) == len(c & d) for (a, c), (b, d) in product(zip(Dm, Em), repeat=2))
    assert row_hist(D) == row_hist(E) and row_hist(Dm) == row_hist(Em)
    counts['orthogonal reflections'] += 1


def blind(q):
    N = 2*q+1
    D, E = (gadget(q, t) for t in (0, 1))
    reflection(D, E, N)
    values = []
    for t, A in enumerate((D, E)):
        free(A, q)
        prime(A)
        v, _, _ = switch_cert(A, q, 2, t)
        assert game(A, q) == v
        values.append(v)
        assert len(A[N+1]) == 5 and len(rev(A)[N+1]) == 1
        if len(A) <= 15:
            assert profile(A, vertices(A), 1, unit(len(A))) == (1, {vertices(A)})
        if len(A) <= 17:
            run_checks(A, q)
    assert values[0] == 1 > values[1]
    w = uniform(len(D))
    # Degree histograms prove all orders. Check powers directly as well.
    for k in range(1, 2*len(D)+1):
        assert moments(D, w, k) == moments(E, w, k)
    if len(D) <= 17:
        assert common_hist(D) == common_hist(E)
        counts['full common-target histograms'] += 1
    for centered in (True, False):
        assert diamond(D, centered) == diamond(E, centered)
        for A, B in ((D, E), (rev(D), rev(E))):
            boxes = gram_boxes(A, centered)
            assert boxes == gram_boxes(B, centered)
            assert boxes == hist_boxes(len(A), density(A) if centered else F(0), row_hist(A))
    counts['prime blindness pairs'] += 1
    return values[1]


def tower(q, L, expand=False):
    g, m, d = q+1, L+1, L+3
    slots = list(product(range(g), repeat=m))
    N = q*d+1
    def symbol(z, state):
        return (sum(z) % g == (1-state), tuple(d+3+i for i in range(m) if z[i]))
    def join(z, w):
        return next(((b-a) % g == 1 for a, b in zip(z, w) if a != b), False)
    def shift(z, j):
        return z[:j]+((z[j]-1) % g,)+z[j+1:]
    # For every possible unused coordinate check the translation, on slots
    # and on each relevant internal edge type. Outer arcs use coordinate differences.
    for j in range(m):
        assert len({shift(z, j) for z in slots}) == len(slots)
        for z in slots:
            u = shift(z, j)
            s, X = symbol(z, 0)
            t, Y = symbol(u, 1)
            assert s == t and set(X)^set(Y) <= {d+3+j}
            if len(slots) <= 100:
                assert all(join(z, w) == join(u, shift(w, j)) for w in slots)
        counts['unused-coordinate bijections'] += 1
    cache, local = {}, {}
    for state in (0, 1):
        vals, children, xs, ys = [], [], [], []
        for z in slots:
            key = symbol(z, state)
            if key not in cache:
                s, X = key
                D = gadget(q, s, d, X)
                free(D, q)
                if X not in local:
                    A, B = gadget(q, 0, d, X), gadget(q, 1, d, X)
                    reflection(A, B, N)
                    local[X] = True
                cache[key] = (D, *switch_cert(D, q, d, s and not X))
            D, v, x, y = cache[key]
            vals.append(v)
            if expand:
                children.append(D)
                xs.append([a*v for a in x])
                ys.append([a*v for a in y])
        assert sum(v < 1 for v in vals) == state
        if expand:
            G = freeze({j for j, w in enumerate(slots) if join(z, w)} for z in slots)
            D, cells = lex(G, children)
            free(D, q)
            if state == 0:
                first = D
            else:
                assert row_hist(first) == row_hist(D)
                assert row_hist(rev(first)) == row_hist(rev(D))
        for _ in range(m):
            new, newx, newy = [], [], []
            for i in range(0, len(vals), g):
                c = vals[i:i+g]
                v = cycle_value(q, c)
                new.append(v)
                if expand:
                    def lift(step, parts):
                        order = [(step*j) % g for j in range(g)]
                        a, b = F(0), F(1)
                        for j in order:
                            a, b = (1-c[j]*a)/q, -c[j]*b/q
                        z = [None]*g
                        t = a/(1-b)
                        for j in order:
                            z[j] = t*v
                            t = (1-c[j]*t)/q
                        return [z[j]*a for j in range(g) for a in parts[i+j]]
                    newx.append(lift(1, xs))
                    newy.append(lift(-1, ys))
            vals, xs, ys = new, newx, newy
        assert len(vals) == 1 and (vals[0] < 1) == bool(state)
        if expand:
            v = vals[0]
            assert certificate(D, q, [a/v for a in xs[0]], [a/v for a in ys[0]]) == v
            counts['expanded tower graphs'] += 1
    counts['bounded-horizon pairs'] += 1


def extras():
    # An acyclic private-petal obstruction to union control.
    for m in (3, 7, 16):
        D = freeze([{m, m+1+i} for i in range(m)]+[set()]*(m+1))
        free(D, 2*m, False)
        mu = uniform(m)+(F(0),)*(m+1)
        nu = (F(0),)*m+(F(1, 2),)+(F(1, 2*m),)*m
        extract(D, mu, nu, m)
        for k in range(1, m+1):
            assert mass(nu, image(D, range(k))) == F(1, 2)+F(k, 2*m)
    for n in (3, 7, 11, 19, 23, 31):
        residues = {x*x % n for x in range(1, n)}
        D = freeze({(x+s) % n for s in residues} for x in range(n))
        free(D, 2)
        assert {len(a & b) for a, b in combinations(D, 2)} == {(n-3)//4}
        run_checks(D, 2)
        counts['tournament equality controls'] += 1
    # Strict positivity of the third-return forcing test, exact comparison:
    # p^3 > sqrt(s) u^2 + 3p ab, with a=b=0 on the regular complete digraph.
    for n in range(5, 12):
        D = interval(n, n-1)
        p = density(D)
        u4, _, u8 = gram_boxes(D)
        assert p**6 > p*(1-p)*u4 and p**12 > (p*(1-p))**2*u8
        A = [[int(i != j) for j in range(n)] for i in range(n)]
        assert trace(multiply(multiply(A, A), A)) > 0
        counts['positive forcing controls'] += 1
    for n in (3, 4, 5):
        D = fan(n, 1, 0)
        assert literal_cube(D) == gram_boxes(D)[2]


def main():
    check_growth()
    print("Growth, minimizers, sharpness and Hall defects passed.")
    for q in range(2, 9):
        sub_checks(q)
        test_thresholds(q)
        alternating_test(q)
        for d in (1, 2, 3):
            D = interval_boxes(q, d)
            v, H, loss = orbital(D, q)
            assert v == vertices(D) and H == D and loss == 0
            w = uniform(len(D))
            assert certificate(D, q, w, w) == 1
            run_checks(D, q)
        run_checks(interval_boxes(q, 1, 2), q)
        run_checks(fan(q+2, 1, 0), q)
        # Nontrivial equality in (6) with a proper tight component.
        n = q+1
        # Use two transitive cycle components and add an exit from every
        # second-component row. Rotate components independently, then swap.
        E = freeze(list(interval(n)) + [{0, 1, n+(i+1) % n} for i in range(n)])
        free(E, q, False)
        # The two directions of the cross orbital together have 2*n arcs.
        cross = sum((i//n != j//n) for i, row in enumerate(E) for j in row)
        assert F(cross, 2*n*n) == F(1, n) < 1-F(1, q)
        H = freeze(list(interval(n)) + [{n+(i+1) % n} for i in range(n)])
        assert {i for i in vertices(E) if E[i] <= H[i]} == set(range(n))
        z = uniform(n)+(F(0),)*n
        assert certificate(E, q, z, z) == 1
        for t in (5, 7):
            D, C = high_graph(q, t)
            free(D, q)
            prime(D)
            H = [cover_cost(rev(D) if i < 2 else D, X) for i, X in enumerate(C)]
            assert [a for a, _ in H] == [0, len(C[1])-1]+[0]*(q-1)
            assert sum(c for _, c in H) == q+1
            if t == 5:
                assert game(D, q) <= 1
                run_checks(D, q)
                w = uniform(len(D))
                extract(D, w, w, q)
                extract(D, normalize([i%5+1 for i in range(len(D))]), w, q)
                ruzsa(D, w)
                counts['irregular high-overlap certificates'] += 1
        D = interval(q+1)
        w = normalize([i%2+1 for i in range(q+1)])
        ruzsa(D, w)
        extract(D, w, w, q)
    extras()
    print("Overlap, energy, substitutions, cube sums and return bounds passed.")
    for q in (2, 3, 4, 5, 6, 7, 8, 11, 14):
        beta = blind(q)
        print(f"q={q}  prime pair values  1 and {beta}")
    for q, L, expand in ((2, 1, True), (2, 2, True), (3, 2, False),
                         (5, 2, False), (7, 1, False), (2, 4, False)):
        tower(q, L, expand)
    print("Exact switch and bounded-horizon certificates passed.")
    for key in sorted(counts):
        print(f"  {key} = {counts[key]}")
    assert not (Path(__file__).resolve().parent/'__pycache__').exists()
    rss = getrusage(RUSAGE_SELF).ru_maxrss
    assert rss < 600*1024
    print(f"PASS  peak RSS {rss} KiB  no local bytecode cache")


if __name__ == '__main__':
    main()

