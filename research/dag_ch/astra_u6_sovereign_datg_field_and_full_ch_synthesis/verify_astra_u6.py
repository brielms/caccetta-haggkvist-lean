#!/usr/bin/env python3
"""Exact examples, symbolic identities and counterchecks for the adjacent report.

Run with -u -B -W error. No external data, file writes, solvers, or sampling.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import sympy as sp


def check(ok):
    if not ok:
        raise AssertionError("certificate failed")


def cyc(n):
    return [{(i + 1) % n} for i in range(n)]


def walk_sets(g, k):
    a = [{i} for i in range(len(g))]
    for _ in range(k):
        a = [set().union(*(g[j] for j in row)) for row in a]
    return a


def returns(g, k):
    a = [{i} for i in range(len(g))]
    out = []
    for t in range(1, k + 1):
        a = [set().union(*(g[j] for j in row)) for row in a]
        if any(i in row for i, row in enumerate(a)):
            out.append(t)
    return out


def mass(w, ix):
    return sum((w[x] for x in ix), F(0))


def score(g, q, w):
    return min(w[i] + q * mass(w, row) for i, row in enumerate(g))


def delay(g, w, q):
    n = len(g)
    h = [u | {i+n} for i, u in enumerate(g)]
    h += [u | {j+n for j in g[i]} for i, u in enumerate(walk_sets(g, 2))]
    b = [q*v for v in w] + w
    d = score(g, q, w)
    check(all(mass(b, row) >= d for row in h))
    check(min(mass(b, row) for row in h) == d)
    for i, row in enumerate(h):
        for j in row:
            k = 1 + i//n - j//n
            check(j % n in ({i % n} if k == 0 else
                             g[i % n] if k == 1 else
                             set().union(*(g[v] for v in g[i % n]))))
    return h, b


def stationary(P):
    # Solve (P^T-I)u=0, sum u=2. Test fixtures have one recurrent class.
    nodes = sorted(P)
    n = len(nodes)
    a = [[P[j].get(i, F(0)) - int(i == j) for j in nodes] + [F(0)]
         for i in nodes]
    a[-1] = [F(1)]*n + [F(2)]
    for i in range(n):
        p = next(j for j in range(i, n) if a[j][i])
        a[i], a[p] = a[p], a[i]
        pivot = a[i][i]
        a[i] = [v / pivot for v in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                c = a[j][i]
                a[j] = [x-c*y for x, y in zip(a[j], a[i])]
    u = {v: a[i][-1] for i, v in enumerate(nodes)}
    check(min(u.values()) >= 0)
    for y in nodes:
        check(sum(u[x]*P[x].get(y, 0) for x in nodes) == u[y])
    return u


def bipartite(X, Y, rows, b, d, h):
    """Audit the recurrence, including its pointwise coupling and both losses."""
    sides = (X, Y)
    check(X.isdisjoint(Y) and X and Y and d > 0)
    for i, U in enumerate(sides):
        check(all(rows[x] <= sides[1-i] and mass(b, rows[x]) >= d for x in U))
    size = [mass(b, U) for U in sides]
    if h == 1:
        return min(size) - d
    P = {x: {y: b[y]/mass(b, rows[x]) for y in rows[x]} for x in X | Y}
    mu = stationary(P)
    check(all(mass(mu, U) == 1 for U in sides))
    beta = [d * sum(mu[x]**2/b[x] for x in U) for U in sides]
    chi = [sum((mu[x]-b[x]/m)**2/b[x] for x in U)
           for U, m in zip(sides, size)]
    check(sum(beta) == d*(sum(1/m for m in size) + sum(chi)))
    def val(U, R):
        return sum(mu[x]*mass(mu, R[x]) for x in U)
    R = rows
    first = [val(U, R) for U in sides]
    loss = sum(mu[x]*mu[y]*(1-d*P[x][y]/b[y]) for x in P for y in P[x])
    check(loss == sum(first)-sum(beta) and loss >= 0)
    for _ in range(1, h-1):
        T = {x: R[x] | set().union(*(rows[z] for y in rows[x] for z in R[y]))
             for x in P}
        for i, U in enumerate(sides):
            for x, a in product(U, repeat=2):
                common = sum(min(P[x][y], P[a][y]) for y in rows[x] & rows[a])
                hit = sum(P[x][y] for y in rows[x] if a in R[y])
                check(hit + common <= mass(P[a], rows[a] & T[x]))
            check(val(U, T) >= val(sides[1-i], R)+beta[1-i])
        R = T
    for i, U in enumerate(sides):
        check(all(x not in rows[y] for x in U for y in R[x]))
        check(val(U, R)+first[1-i] <= 1)
    delta = 2 - h*d*sum(1/m for m in size)
    check(delta >= h*d*sum(chi) + 2*loss >= 0)
    return delta


def layers(ell, h, width, extras, periodic):
    m = ell*h
    n = m*width
    g = [{((i//width+1) % m)*width+j for j in range(width)} for i in range(n)]
    if extras:
        # Intra-cell arcs, including a TT, all outside gate tails.
        for i in range(0, n, width):
            for j in range(1, width):
                g[i+j].update(range(i, i+j))
        check(gcd(*returns(g, m+1)) == 1)
    if periodic and width > 1:
        for i in range(0, n, 2*width):
            g[i].discard(((i//width+1) % m)*width+width-1)
    return g, [i//width % ell for i in range(n)]


def layer_tests():
    for ell, h, width, extras, periodic in [
        (2, 4, 1, False, True), (3, 3, 2, False, True),
        (4, 3, 3, True, False), (5, 2, 2, True, False),
        (6, 1, 3, True, False), (7, 4, 1, False, True)]:
        m = h*ell
        q = m-1
        g, colors = layers(ell, h, width, extras, periodic)
        n = len(g)
        check(returns(g, m) == [m])
        raw = [F(1 if width == 1 else 1 + (7*i+4) % 11) for i in range(n)]
        w = [x/sum(raw) for x in raw]
        t = score(g, q, w)
        H, b = delay(g, w, q)
        check(returns(H, m) == [m])
        col = colors + [(i+1) % ell for i in colors]
        blocks = [{v for v in range(2*n) if col[v] == i} for i in range(ell)]
        if extras:
            gates = set(range(0, n, width))
            for x in range(2*n):
                nxt = blocks[(col[x]+1) % ell]
                check(bool(H[x] & gates & nxt))
                if x in gates:
                    check(H[x] <= nxt)
        a = 1 if periodic else 2
        R, S = walk_sets(H, a), walk_sets(H, ell-a)
        deltas = []
        for i, X in enumerate(blocks):
            Y = blocks[(i+a) % ell]
            rows = {x: R[x] & Y for x in X} | {y: S[y] & X for y in Y}
            deltas.append(bipartite(X, Y, rows, b, t, h))
        if h >= 2:
            check(sum(deltas) <= 2*ell*(1-t))
        check(t == 1 if width == 1 else 1-t >= min(w)**2/(8*ell*m*m))
        print(f"  ell={ell}, h={h}, vertices={n}, score={t}, paired projections={ell}")


def fractional_and_even_returns():
    # Overlapping pair certificate: a cyclic arrangement of seven layers, two
    # unordered length splits, using every pair of nonconsecutive residue classes.
    ell, h = 7, 3
    q = ell*h-1
    g, col = layers(ell, h, 2, True, False)
    n = len(g)
    H, b = delay(g, [F(1)]*n, q)
    col += [(c+1) % ell for c in col]
    parts = [{v for v, c in enumerate(col) if c == i} for i in range(ell)]
    load = [F(0)]*(2*n)
    reward = F(0)
    for i, j in combinations(range(ell), 2):
        if j-i in (1, ell-1):
            continue
        X, Y = parts[i], parts[j]
        for U, V, length in [(X, Y, j-i), (Y, X, ell-j+i)]:
            R = walk_sets(H, length)
            for x in U:
                load[x] += F(1, 4)
                check(any(H[u] <= (R[x] & V) for u in range(n)))
        reward += F(2*h, 4)
    check(set(load) == {F(1)} and reward == q+1)
    # No even return through 2q, though there is an odd q+1 cycle.
    for q in (4, 8, 14):
        g = cyc(q+1)
        g = [{2*j+a for j in g[i//2] for a in (0, 1)} for i in range(2*len(g))]
        w = [F(1, len(g))]*len(g)
        H, b = delay(g, w, q)
        check(returns(H, 2*q) == [q+1])
        n = len(H)
        rows = {i: {y+n for y in row} for i, row in enumerate(H)}
        rows.update({i+n: row for i, row in enumerate(H)})
        bipartite(set(range(n)), set(range(n, 2*n)), rows, b+b, score(g, q, w), q+1)
    print("  fractional load = 1 on every lifted vertex, reward = 21, even-return tests passed")


def tight_matching():
    for q, d in [(2,3), (3,2), (5,3), (8,4)]:
        n = q*d+1
        g = [{(i+j) % n for j in range(1,d+1)} for i in range(n)]
        check(returns(g,q) == [])
        H, b = delay(g, [F(1)]*n, q)
        load = [F(0)]*(2*n)
        reward = F(0)
        center = [F(0)]*n
        for i in range(n):
            j = (i+d) % n
            check(H[i].isdisjoint(H[j]))
            gamma = F(1,2*n)
            center[i] += gamma
            center[j] += gamma
            lam = (q+1)*gamma/2
            left, right = H[i], H[j]
            parts = [left, {v+2*n for v in left}, right, {v+2*n for v in right}]
            rows = {v: parts[(k+1)%4] for k,P in enumerate(parts) for v in P}
            for v, targets in rows.items():
                check({x % (2*n) for x in targets} in [left,right])
                check(all(v not in rows[x] for x in targets))
                check(mass(b+b,targets) == n)
                load[v % (2*n)] += lam
            reward += 4*lam
        check(set(center) == {F(1,n)})
        check(all(center[i]+q*sum(center[j] for j in range(n) if i in g[j]) == 1
                  for i in range(n)))
        check(reward == q+1)
        check(all(q*load[v]+load[v+n] == q+1 for v in range(n)))
        check(sum(load[:n]) == d*sum(load[n:]) and min(load[:n])>1)
        # A length-one row from a primary uniquely fixes the fan center.
        check(all((H[u] <= H[v]) == (u == v) for u,v in product(range(n),repeat=2)))
    g = [{(i+j)%7 for j in (1,2,4)} for i in range(7)]
    check(not returns(g,2) and all(a & b for a,b in combinations(g,2)))
    print("  folded h=2 matching certificates, separate-load obstruction and empty F passed")


def skipped_layer():
    ell, h, width = 4, 3, 3
    m = ell*h
    g, col = layers(ell,h+1,width,True,False)
    g[1].add(2*width)
    n = len(g)
    check(returns(g, m+ell+1) == [m+ell-1,m+ell,m+ell+1])
    w = [F(1,n)]*n
    H, b = delay(g,w,m-1)
    col += [(i+1)%ell for i in col]
    parts = [{x for x,c in enumerate(col) if c==i} for i in range(ell)]
    gates = set(range(0,n,width))
    for i,row in enumerate(H):
        nxt = parts[(col[i]+1)%ell]
        check(bool(row & nxt & gates) and (i not in gates or row <= nxt))
    R = walk_sets(H,2)
    for i,X in enumerate(parts):
        Y = parts[(i+2)%ell]
        rows = {x: R[x] & Y for x in X} | {y: R[y] & X for y in Y}
        check(all(any(H[v] <= row for v in gates) for row in rows.values()))
        check(all(x not in rows[z] for x in rows for z in rows[x]))
        check(all(x not in set().union(*(rows[u] for y in rows[x]
                                        for z in rows[y] for u in rows[z])) for x in rows))
        check(mass(b,X)+mass(b,Y) >= 2*h*score(g,m-1,w))
    print("  aperiodic graph with an arc skipping a layer and a selected successor system passed")


def lex(g, inside):
    fibers, proj = [], []
    for i, block in enumerate(inside):
        fibers.append(list(range(len(proj), len(proj)+len(block))))
        proj.extend([i]*len(block))
    out = []
    for i, block in enumerate(inside):
        for row in block:
            out.append({fibers[i][j] for j in row} | set().union(*(set(fibers[a]) for a in g[i])))
    return out, fibers, proj


def mask(g, p, twin):
    n = len(g)
    r = (p+1)//2
    H = [set() for _ in g]
    for k in range(1, r+1):
        R = walk_sets(g, k)
        if 2*k <= p:
            for i, row in enumerate(R):
                H[i].update(row)
                for j in row:
                    H[j].add(i)
        else:
            for i, row in enumerate(R):
                H[i].update(row)
    for i in range(n):
        H[i].add(i)
        for j in range(n):
            if g[i] & g[j] or (twin and any({i, j} <= row for row in g)):
                H[i].add(j)
    return [[F(int(j in H[i])+int(i in H[j]), 2) for j in range(n)] for i in range(n)]


def master_checks():
    # Exact primal/dual squeeze using one nonconstant inner saddle law.
    for q in (3, 4, 8):
        k = q+1
        g = cyc(k)
        a = 3
        D, _, _ = lex(g, [[set() for _ in range(a)] for _ in g])
        for p in (q, k):
            check(all(x == 1 for row in mask(D, p, False) for x in row))
        c = F(k*a, q*a+1)
        check(c > 1 and c*(q*a+1) == len(D))
        # diag(1/a,1,...,1) game on cycle, with primal and dual solutions.
        diag = [F(1, a)] + [F(1)]*q
        M = sp.diag(*(sp.Rational(z.numerator, z.denominator) for z in diag))
        for i in range(k):
            M[i, (i+1) % k] = q
        one = sp.ones(k, 1)
        v, u = M.inv()*one, M.T.inv()*one
        check(min(v) > 0 and min(u) > 0 and sum(v) == sum(u) > 1)
        inside = [[set() for _ in range(a)]]+[[{1}, set()]]*q
        D, blocks, owner = lex(g, inside)
        vv, uu = [], []
        for i, block in enumerate(blocks):
            # TT2 column player chooses the sink, row player also the sink.
            vv.extend([v[i]/a]*a if not i else [0, v[i]])
            uu.extend([u[i]/a]*a if not i else [0, u[i]])
        check(min(vv[i]+q*sum(vv[j] for j in row) for i, row in enumerate(D)) == 1)
        check(max(uu[j]+q*sum(uu[i] for i, row in enumerate(D) if j in row)
                  for j in range(len(D))) == 1)
        check(sum(vv) == sum(uu) == sum(u))
    # The mask and the closed-neighborhood dictionary commute with expansion
    # on a sparse graph with zeros and half entries.
    G = cyc(10)
    G.append({2})
    G[4].add(6)
    D, blocks, owner = lex(G, [cyc(6) if i % 3 == 0 else [{1}, set()] for i in range(len(G))])
    for twin in (True, False):
        for p in (4, 5):
            A, B = mask(G, p, twin), mask(D, p, twin)
            check(any(0 in r for r in A))
            if p == 5:
                check(any(F(1, 2) in r for r in A))
            for i, j in product(range(len(D)), repeat=2):
                check(B[i][j] == A[owner[i]][owner[j]])
            def closed(g, m, v, side):
                S = {v}
                if side == 1:
                    S |= g[v]
                if side == -1:
                    S |= {x for x, row in enumerate(g) if v in row}
                return {x for x in range(len(g)) if any(m[x] == m[y] for y in S)}
            for x, side in product(range(len(D)), (-1, 0, 1)):
                L = closed(G, A, owner[x], side)
                check(closed(D, B, x, side) == {y for y, z in enumerate(owner) if z in L})
    print("  MASTER sandwich, heterogeneous saddle laws and sparse dictionary replication passed")


def repair():
    for q in (14, 16, 28, 42, 70):
        r = q//2
        s = q+1
        g = cyc(s)+[{2}]
        X = [[F(1)]*s+[F(0)] for i in range(s)]+[[F(0)]*(s+1)]
        X[1][2] = X[2][1] = F(q+1, q)
        v = [F(1), F(0)]
        for _ in range(2, q+1):
            v.append((1-v[-1])/q)
        for j in range(s):
            X[s][j] = X[j][s] = s*v[j]
        y = [min(z[j]+q*mass(z, row) for j, row in enumerate(g)) for z in X]
        check(y[3] == s-F(1, q*q))
        check(all(y[i] == s-(F(1, q**(i-1)) if i % 2 and 3 <= i < q else 0)
                  for i in range(q+2)))
        A = mask(g, q, False)
        check(A == mask(g, q, True))
        K = {0} | set(range(r+2, s))
        check({(i,j) for i,row in enumerate(A) for j,z in enumerate(row) if not z} ==
              {(u,s) for u in K} | {(s,u) for u in K})
        check(len({tuple(A[u]) for u in K}) == 1)
        check(2*mass(X[s], K) <= F(14*r*r, q))
        surplus = sum(z*t for a,x in zip(A,X) for z,t in zip(a,x))-sum(y)
        check(surplus == F(2,q)-(q-1+2*F(-1,q)**r)/s +
              sum(F(1,q**j) for j in range(2,q,2)) < 0)
    print("  S2 fixed-scale correction, all row minima, mask, scale endpoints and objective passed")


def quad_data(g, w, s, full=False):
    R = walk_sets(g, 2)
    N = [u-row-{i} for i, (u,row) in enumerate(zip(R, g))]
    out = [mass(w, row) for row in g]
    inc = [mass(w, (j for j, row in enumerate(g) if i in row)) for i in range(len(g))]
    # C and D are kept separate to include the limiting s=1 cost.
    adj = sum(v*t for v,t in zip(w,out))
    if full:
        D = [x+(s+1)*a-sum(w) for x,a in zip(w,out)]
        return s*sum(x*t for x,t in zip(w,D))/(s-1), D
    C = s*(adj-sum(x*mass(w,row) for x,row in zip(w,N)))
    D = [s*out[i]-inc[i]-(s-1)*(mass(w,N[i])+mass(w,(j for j,row in enumerate(N) if i in row)))/2
         for i in range(len(g))]
    return C,D


def clip(t, x, s):
    return max(-s*x, min(x,t))


def cost(C, D, w, s, r):
    y = [clip(r+d, x, s) for d,x in zip(D,w)]
    return C+sum(t*(t/2-d-r) for t,d in zip(y,D))


def response(data, w, s, r):
    p = clip(r,sum(w),s)
    return p*(r-p/2)+cost(*data,w,s,r)


def knots(data, w, s):
    _, D = data
    return sorted({-s*sum(w),sum(w)} | {t-d for x,d in zip(w,D) for t in (-s*x,x)})


def probes(breaks):
    # Three separate samples per polynomial piece, plus all knots and two rays.
    ans = set(breaks) | {min(breaks)-1, max(breaks)+1}
    for a,b in zip(breaks,breaks[1:]):
        ans.update(a+(b-a)*F(j,4) for j in (1,2,3))
    return ans


def max_response(data, w, s):
    _, D = data
    K = knots(data,w,s)
    pts = set(K)
    for a,b in zip(K,K[1:]):
        def slope(r):
            return clip(r,sum(w),s)-sum(clip(r+d,x,s) for d,x in zip(D,w))
        if slope(a)>0>slope(b):
            pts.add(a+(b-a)*slope(a)/(slope(a)-slope(b)))
    return max(response(data,w,s,r) for r in pts)


def profile_tests():
    # Height-three DAG with a missing two-step pair, a cycle and a poset.
    outer = cyc(4)
    inners = [[{1,2},{3},{3},set()], cyc(4), [{1,2},{2},set()], [set(),set()]]
    g, fibers, _ = lex(outer, inners)
    w = [F((7*i*i+3*i+4) % 13+1, 11) for i in range(len(g))]
    W = [mass(w,block) for block in fibers]
    samples = 0
    for s in map(F, (1,2,5,13)):
        base = quad_data(outer,W,s)
        small = [([w[i] for i in b],U) for b,U in zip(fibers,inners)]
        local = [(u,quad_data(U,u,s)) for u,U in small]
        data = quad_data(g,w,s)
        check(max_response(data,w,s) <= 0)
        for r in probes(knots(data,w,s)):
            expected = response(base,W,s,r)+sum(response(d,u,s,r+a)
                                                for (u,d),a in zip(local,base[1]))
            check(response(data,w,s,r) == expected)
            if r >= 0:
                k = len(g)
                G = [row | {k} for row in g]+[set()]
                z = w+[r/s]
            else:
                G = g+[set(range(len(g)))]
                z = w+[-r]
            check(cost(*quad_data(G,z,s),z,s,F(0)) == expected)
            samples += 1
    w2 = [F(1)]*2
    pair = quad_data([set(),set()], w2, F(2))
    check(response(pair,w2,F(2),F(0)) == 0)
    check(response(pair,w2,F(2),F(1,2)) == -F(1,8))
    # Full-gap threshold identity and the interpolated version at Gbar_3.
    for q in (3,4,7):
        s = F(q-1)
        for full in ([True,False] if q == 3 else [True]):
            data = quad_data(g,w,s,full)
            W0 = sum(w)
            gaps = [W0-w[i]-mass(w,row)-mass(w,(j for j,u in enumerate(g) if i in u))
                    for i,row in enumerate(g)]
            Cw = [d-(x+q*mass(w,row)-W0) for d,x,row in zip(data[1],w,g)]
            check(all(0 <= c <= f for c,f in zip(Cw,gaps)))
            for r in probes(knots(data,w,s)):
                if not -s*W0 <= r <= W0:
                    continue
                b = (W0-r)/q
                b0 = F(0)
                for row,x,c,f in zip(g,w,Cw,gaps):
                    v = b-mass(w,row)-c/q
                    b0 += max(v,0)**2-max(v-x,0)**2+x*(f-2*c/q)/(q*(q-2))
                check(2*response(data,w,s,r) == -q*q*(b0-b*b))
                samples += 1
    print(f"  {samples} exact response, apex or two-cap evaluations, including all breakpoints")


def cob_and_walks():
    # The cyclic Laplacian relaxation genuinely differs from triangle constraints.
    g = [{(i+j) % 7 for j in (1,2,3)} for i in range(7)]
    arcs = {(i,j) for i,S in enumerate(g) for j in S}
    triangles = {frozenset(((i,j),(j,k),(k,i))) for i,j in arcs for k in g[j] if i in g[k]}
    special = {(0,2),(2,4),(4,0)}
    check(special in triangles)
    X = {e: F(int(e in special),2) for e in arcs}
    check(mass(X, special) == F(3,2))
    for e in arcs:
        check(sum(mass(X,T) for T in triangles if e in T) <= sum(e in T for T in triangles))
    for i in range(7):
        check(sum(X[e] for e in arcs if e[0]==i) == sum(X[e] for e in arcs if e[1]==i))
    # Nonzero boundary divergence in a substituted triangle.
    triangle_edges = [{(0,2),(2,3),(3,0)}, {(1,2),(2,3),(3,1)}]
    path_edges = {(0,1),(1,2),(2,3),(3,0)}
    check(all(len(tri & path_edges) == 2 for tri in triangle_edges))
    check(all(sum(u==i for u,v in path_edges)==sum(v==i for u,v in path_edges)
              for i in range(4)))
    # Compare all segment-cost schedules with actual rooted walks.
    base = cyc(6)
    inside = [cyc(6) if j % 2 else [{1,2},{2},set()] for j in range(6)]
    D, blocks, owner = lex(base,inside)
    def paths(G,r):
        if r == 0:
            return [()]
        L = [(i,) for i in range(len(G))]
        for _ in range(r-1):
            L = [p+(x,) for p in L for x in G[p[-1]]]
        return L
    k = 5
    v = blocks[0][-1]
    price = [F((11*i+3) % 23,29) for i in range(len(D))]
    direct = {}
    for p in paths(D,k+1):
        if p[-1]!=v:
            continue
        check(len(set(p)) == k+1)
        key = tuple(owner[x] for x in p)
        val = mass(price,p[:-1])
        direct[key] = min(direct.get(key,val),val)
    found = {}
    def lengths(total,n):
        if n == 0:
            yield (total,)
        else:
            for j in range(1,total-n+2):
                for tail in lengths(total-j,n-1):
                    yield (j,)+tail
    for ell in range(k+1):
        for qpath in paths(base,ell+1):
            if qpath[-1] != 0:
                continue
            for R in lengths(k,ell):
                key = tuple(i for i,t in zip(qpath,R) for _ in range(t))+(0,)
                val = F(0)
                for j,(i,r) in enumerate(zip(qpath,R)):
                    last = j==ell
                    candidates = [mass(price,(blocks[i][x] for x in p[:r]))
                                  for p in paths(inside[i],r+int(last))
                                  if not last or blocks[i][p[-1]] == v]
                    if not candidates:
                        break
                    val += min(candidates)
                else:
                    found[key] = val
    check(direct == found and len(found)>1)
    print(f"  T7 strict LP separation and {len(direct)} realizable walk schedules passed")


def return_law():
    def audit(g, h):
        n = len(g)
        d = len(g[0])
        check(d>0 and all(len(row)==d for row in g))
        P = {x: {y:F(1,d) for y in g[x]} for x in range(n)}
        mu = {x:z/2 for x,z in stationary(P).items()}
        edges = [(x,y) for x in range(n) for y in g[x]]
        R = g
        def reach(R):
            return sum(mu[x]*mass(mu,row) for x,row in enumerate(R))
        kappa = {e:h for e in edges}
        # Independent even-return search by exact walk lengths.
        W = g
        for j in range(1,h):
            for z,y in edges:
                if z in W[y]:
                    kappa[z,y] = min(j,kappa[z,y])
            W = [set().union(*(g[u] for y in row for u in g[y])) for row in W]
        check(reach(R)==d*sum(v*v for v in mu.values()))
        slack = F(0)
        for j in range(1,h):
            before = reach(R)
            T = [row | set().union(*(g[u] for y in row for u in g[y])) for row in R]
            step = F(0)
            for z in range(n):
                U = {y for y in range(n) if z in R[y]}
                for x in range(n):
                    hit = len(g[x] & U)
                    common = len((g[x] & g[z])-U)
                    spare = len(g[x]-(U | g[z])) if hit else len((g[z] & T[x])-g[x])
                    check(len(g[z] & T[x]) == hit+common+spare)
                    step += mu[x]*mu[z]*spare/d
            active = sum(mu[x]*mu[y] for x,y in edges if kappa[x,y]>j)
            check(reach(T) == before+active+step)
            slack += step
            R = T
        paid = sum(mu[x]*mu[y]*kappa[x,y] for x,y in edges)
        check(1 == paid+slack+(1-reach(R)) and 0<paid<=1 and reach(R)<=1)
        incidence = [sum(h-kappa[e] for e in edges if x in e) for x in range(n)]
        check(n>=h*d-F(max(incidence),2))
        return paid, slack, 1-reach(R), incidence
    G,_,_ = lex(cyc(7),[[set(),set()]]*7)
    check(audit(G,8)[:3]==(1,0,0))
    for q,d in ((3,2),(4,2),(5,3)):
        n = q*d+1
        G = [{(i+t)%n for t in range(1,d+1)} for i in range(n)]
        pay, slack, holes, _ = audit(G,q+1)
        check(slack>0 and pay<1)
        G,_,_ = lex(cyc(2*q),[[set() for _ in range(d)] for _ in range(2*q)])
        G[0].remove(d)
        G[0].add(len(G))
        G.append(set(range(d,2*d)))
        check(returns(G,2*q+1) == [2*q,2*q+1])
        _,_,_,inc = audit(G,q+1)
        check(max(inc)==2*d and inc[-1]==0)
    print("  even-return identity, positive remainders, sharp odd cycles and degree criterion passed")


def shell_costs():
    for q in (3,4,7,8):
        a,b = (q+1)//2,(q+2)//2
        def f(u):
            return 2*int(1<=u<=a)+int(a<u<=b)
        g = cyc(q+1)
        M = mask(g,q+1,True)
        for i,j in combinations(range(len(g)),2):
            u,v = j-i,len(g)-(j-i)
            diff = f(u)+f(v)-2*M[i][j]
            check(diff == (int(a==b)+1 if {u,v}=={a,b} else 0))
        # Symmetric, nonnegative class-square witness, singleton failure.
        check(all(F(2*q)*r>=2 for r in (F(1,q),F(1),F(q))))
    print("  complementary-radius collisions and closed versus singleton payments passed")


def price_thresholds():
    # A minimum cut of size 2. There is a back arc from X into S.
    g,parts,_ = lex(cyc(7), [[{1},{2},{3},set()]]+[[set(),set()]]*6)
    g[parts[2][0]].add(parts[6][0])
    v = parts[0][-1]
    X = set(sum(parts[:3],[]))
    S = set(parts[6])
    V = set(range(len(g)))
    Y = V-X-S
    check(not returns(g,3) and all(not (g[i] & X) for i in Y))
    check(all(v in g[x] for x in S))
    def bd(A):
        return {x for x in V-A if g[x] & A}
    # Every single vertex deletion preserves strong connectivity.
    for j in V:
        for i in V-{j}:
            R = {i}
            for _ in range(len(g)):
                R |= set().union(*(g[x] for x in R))-{j}
            check(R==V-{j})
    T = {v}
    for _ in range(3):
        T |= bd(T)
    check(Y-T)
    for w in ([F(1,3)]*len(g),
              [F(1,4)+F(1,4)*int(v in row) for row in g]):
        w[v] = F(0)
        # Every 3-edge path has three nonroot vertices and an immediate predecessor.
        check(2*min(w[x] for x in V-{v})+min(w[x] for x in bd({v})) >= 1)
        phi = [F(int(x!=v)) for x in range(len(g))]
        for _ in range(2):
            phi = [min(phi[i],w[i]+min(phi[x] for x in row)) for i,row in enumerate(g)]
        check(all(phi[i] <= w[i]+phi[x] for i,row in enumerate(g) for x in row))
        pts = sorted(set(phi)|{F(0),F(1)})
        integral = F(0)
        for a,b in zip(pts,pts[1:]):
            Z = {x for x in V if phi[x]<b}
            check(len(bd(X|Z))>=2 and len(bd(Z)-X)>=len(S))
            integral += (b-a)*len(bd(Z)-X)
        check(mass(w,V-X)>=integral>=len(S))
    print("  BF exterior thresholds, two covers, an internal path and a back arc passed")


def complementary_tests():
    # Genuine reach matrices at both parities with a nonzero off-gap correction.
    samples = 0
    for q in (3,4,5,8):
        g = cyc(q+4)
        n = len(g)
        s = F(q-1)
        w = [F(1+(x*5+7)%11,7) for x in range(n)]
        W = sum(w)
        a,b = q//2,(q+1)//2
        H = [[set() for _ in g] for _ in range(2)]
        for p,r in enumerate((a,b)):
            for j in range(1,r+1):
                for i,row in enumerate(walk_sets(g,j)):
                    H[p][i].update(row)
        gap, Z, D = [],[],[]
        for i in range(n):
            out = mass(w,g[i])
            gap.append(W-w[i]-out-mass(w,(j for j in range(n) if i in g[j])))
            ball = sum((mass(w,U[i])+mass(w,(j for j in range(n) if i in U[j])))
                       for U in H)/2
            D.append(q*out-ball)
            Z.append(W-w[i]-ball)
        check(any(Z) and all(0<=c<=l for c,l in zip(Z,gap)))
        data = (s*sum(x*d for x,d in zip(w,D))/(s-1),D)
        if q==3:
            check(data==quad_data(g,w,s))
        for r in probes(knots(data,w,s)):
            if not -s*W<=r<=W:
                continue
            b = (W-r)/q
            rhs = -b*b
            for i in range(n):
                v = b-mass(w,g[i])-Z[i]/q
                rhs += max(v,0)**2-max(v-w[i],0)**2+w[i]*(gap[i]-2*Z[i]/q)/(q*(q-2))
            check(-2*response(data,w,s,r)==q*q*rhs)
            samples += 1
    print(f"  {samples} genuine complementary-reach evaluations at q = 3, 4, 5, 8 passed")


def symbolic():
    # Branch-free polynomial cancellations from the proofs.
    q,x,y,G,H,W,b,p,z,r,m,d,e,s,u,v = sp.symbols('q x y G H W b p z r m d e s u v')
    def zero(expr):
        check(sp.cancel(expr) == 0)
    zero((1/x+1/y)*(x+y)-4-(x-y)**2/(x*y))
    zero((1/x+1/y)-4/(x+y)-(x-y)**2/(x*y*(x+y)))
    zero((p-x/m)**2/x - (p*p/x-2*p/m+x/m**2))
    zero((W-q*b)**2/2-(W-q*b)*W+z/2+
         (z-W**2+q*(W**2-z-G)/2+H)/(q-2) -
         (q*q*b*b/2-(q*G-2*H)/(2*(q-2))))
    zero((x-q*y)**2/2-(x+q*d-W+e+W-q*b)*(x-q*y) -
         (x*x/2-(x+q*d+e-q*b)*x + q*q*(y*y/2+y*(d+e/q-b))))
    # QUAD gap versus a completed oriented edge at the dangerous corner.
    zero((s-1)/2-(s*s-s)/(s*s+1)-(s-1)**3/(2*(s*s+1)))
    zero(s*x*y-s*u*y+v*x-u*v-(x-u)*(s*y+v))
    zero(s*W*x-W*s*x+(s*x)**2/2-(s*x)**2/2)
    zero(s*W*x-W**2+W**2/2-(s*x*W-W**2/2))
    zero((x+y)**2+(x-y)**2-2*x*x-2*y*y)
    print("  symbolic cancellations passed")


if __name__ == "__main__":
    symbolic()
    layer_tests()
    fractional_and_even_returns()
    skipped_layer()
    tight_matching()
    master_checks()
    repair()
    profile_tests()
    cob_and_walks()
    return_law()
    shell_costs()
    price_thresholds()
    complementary_tests()
    print("PASS | exact arithmetic only | no graph census")
