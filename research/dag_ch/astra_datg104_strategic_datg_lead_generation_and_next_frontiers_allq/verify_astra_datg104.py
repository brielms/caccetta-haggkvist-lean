"""Exact replay for Pillar 104. Run with -u -B -W error from the repo root."""
import ast
import math
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

stats = Counter()

# Four archived blindness pairs and their marked score data.


def bl_transpose(G):
    return [{i for i, row in enumerate(G) if j in row} for j in range(len(G))]


def bl_distances(G, q, prime=False):
    n = len(G)
    D = []
    for i in range(n):
        d = [-1] * n
        d[i] = 0
        todo = [i]
        for j in todo:
            for k in G[j]:
                if k == i:
                    assert d[j] + 1 > q
                if d[k] == -1:
                    d[k] = d[j] + 1
                    todo.append(k)
        assert len(todo) == n
        D.append(d)
    if prime:
        for a, b in combinations(range(n), 2):
            S = {a, b}
            while len(S) < n:
                force = {j for j in range(n) if j not in S and
                         (0 < len(G[j] & S) < len(S) or
                          any((j in G[i]) != (j in G[a]) for i in S))}
                assert force
                S.update(force)
    return D


def bl_score(G, q):
    return [[int(i == j) + q * int(j in row) for j in range(len(G))]
            for i, row in enumerate(G)]


def bl_inverse(M):
    n = len(M)
    rows = [[F(a) for a in r] + [F(j == i) for j in range(n)]
            for i, r in enumerate(M)]
    for i in range(n):
        k = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [F(a, rows[i][i]) for a in rows[i]]
        for j in range(n):
            t = rows[j][i]
            if i != j and t:
                rows[j] = [a - t*b for a, b in zip(rows[j], rows[i])]
    return [r[n:] for r in rows]


def bl_saddle(G, q, w, p, mass, interior=False):
    assert len(w) == len(p) == len(G)
    assert sum(w) == sum(p) == mass and min(w + p) >= 0
    scores = [w[i] + q * sum(w[j] for j in row) for i, row in enumerate(G)]
    loads = list(p)
    for i, row in enumerate(G):
        for j in row:
            loads[j] += q * p[i]
    assert min(scores) == max(loads) == 1
    if interior:
        assert min(w + p) > 0 and max(scores) == min(loads) == 1
        return
    H = bl_inverse(bl_score(G, q))
    x = [sum(r) for r in H]
    y = [sum(c) for c in zip(*H)]
    assert all(x + y) and sum(x) == sum(y)
    for i,row in enumerate(H):
        delta = row[i]-1
        assert math.gcd(delta.denominator,q)==1 and delta.numerator % (q**(q+1)) == 0
        stats["inverse diagonal residues"] += 1
    # Both witnesses for the signed inverse mass correction.
    s = [a - 1 for a in scores]
    t = [1 - a for a in loads]
    assert [a + sum(b*c for b, c in zip(r, s)) for a, r in zip(x, H)] == w
    assert [a - sum(b*c for b, c in zip(r, t)) for a, r in zip(y, zip(*H))] == p
    assert sum(a*b for a, b in zip(y, s)) == mass - sum(x)
    assert -sum(a*b for a, b in zip(x, t)) == mass - sum(x)
    return H, x, y


def bl_reversal_and_switch(q):
    g = q + 1
    cycle = [{(i+1) % g} for i in range(g)]
    f = [F(1 - F(-1, q)**i, g) for i in range(g+1)]
    mass = 1 + F(f[g], g)
    # #56, Theorem 9.
    G = [row.copy() for row in cycle] + [{g+1, 0, 1}, {0, 1}]
    G[g-1].add(g)
    R = bl_transpose(G)
    D, E = [bl_distances(X, q, prime=True) for X in (G, R)]
    assert E == list(map(list, zip(*D))) and D != E
    unit = [F(1, g)] * g + [0, 0]
    H, x, y = bl_saddle(G, q, unit, unit, 1)
    w = [0] + f[g:1:-1] + [f[1], 0]
    p = [0] + f[:g-1] + [f[g-1], f[g]]
    K, u, v = bl_saddle(R, q, w, p, mass)
    assert K == list(map(list, zip(*H))) and u == y and v == x
    if q == 2:
        assert (sum(x), 1 - sum(x), mass - sum(u)) == (F(15, 17), F(2, 17), F(33, 136))
    assert mass > 1 and (g in G[g-1]) != (g in R[g-1])
    # #85, Theorem 10.1. All core indices are taken modulo g.
    n = g + 8
    u, x, y, c, d, e, a, b = range(g, n)
    j = 3 % g
    G = [row.copy() for row in cycle]
    G[0].add(u)
    G.extend([{1, 2, c, d, a, b}, {2, j}, {1, 2}, {1, j, x, y},
              {1, 2, j, x}, {1, 2, j}, {1, 2, x, e}, {1, j, y, e}])
    R = G[:-2] + [{1, x, y, e}, {1, 2, j, e}]
    for X in (G, R):
        bl_distances(X, q, prime=True)
    t = [int(i == a) - int(i == b) for i in range(n)]
    z = [int(i == c) - int(i == d) for i in range(n)]
    assert sum(z) == sum(t) == sum(r*s for r, s in zip(z, t)) == 0
    assert [len(r) for r in G] == [len(r) for r in R]
    assert all(len(G[i]) == 4 for i in (a, b, c, d))
    assert all(sum(t[j] for j in row) == 0 for row in G)
    for i, row in enumerate(G):
        for j in range(n):
            assert int(j in R[i]) == int(j in row) + t[i]*(
                int(j in G[c]) - int(j in G[d]))
    assert sum({2,x} <= row for row in G) == 1+sum({2,x} <= row for row in R)
    assert 2 in G[a] and 2 not in R[a]
    unit = [F(1, g)] * g + [0] * 8
    H, X, Y = bl_saddle(G, q, unit, unit, 1)
    w = [f[g]] + f[1:g] + [0]*8
    p = [0] + f[g-1:0:-1] + [0]*8
    p[a] = f[g]
    K, U, V = bl_saddle(R, q, w, p, mass)
    if q == 2:
        assert (sum(X), 1 - sum(X), mass - sum(U)) == (F(-211, 9), F(220, 9), F(1769, 72))
    assert V == Y and sum(X) == sum(U)
    assert U == [X[i] + t[i]*(X[c]-X[d]) for i in range(n)]


def bl_simplex(M):
    # Maximize sum p under M^T p <= 1. Bland's rule, identity slack basis.
    n, m = len(M), len(M[0])
    T = [[F(x) for x in r] + [F(i == j) for j in range(m)] + [F(1)]
         for i, r in enumerate(zip(*M))]
    T.append([F(-1)]*n + [F(0)]*(m+1))
    basis = list(range(n, n+m))
    while min(T[m][:-1]) < 0:
        j = next(j for j in range(n+m) if T[m][j] < 0)
        _, _, i = min((F(T[i][-1], T[i][j]), basis[i], i)
                      for i in range(m) if T[i][j] > 0)
        T[i] = [F(x, T[i][j]) for x in T[i]]
        for k in range(m+1):
            h = T[k][j]
            if k != i and h:
                T[k] = [a - h*b for a, b in zip(T[k], T[i])]
        basis[i] = j
    p = [F(0)]*n
    for i, j in enumerate(basis):
        if j < n:
            p[j] = T[i][-1]
    return T[m][n:n+m], p, T[m][-1]


def robust_simplex(G,q):
    M = bl_score(G,q)
    n = len(G)
    cols = set(zip(*M))
    for col in zip(*M):
        for i,j in combinations(range(n),2):
            z = list(col)
            z[i],z[j] = z[j],z[i]
            cols.add(tuple(z))
    B = list(zip(*sorted(cols)))
    w,p,s = bl_simplex(B)
    assert sum(w) == sum(p) == s and min(w+p) >= 0
    assert max(swap_cost(G,q,p)) == 1
    assert min(sum(a*b for a,b in zip(r,w)) for r in B) == 1
    stats["robust LPs"] += 1
    return p,s


def bl_arc(q):
    # #50, Theorem 9.
    n = 2*q + 1
    G = [{(i+1) % n, (i+2) % n} for i in range(n)]
    R = [{1}] + G[1:]
    for X in (G, R):
        bl_distances(X, q)
        B = bl_score(X, 1)
        for i in range(n):
            B[i][i] -= 1
        # Full column displacement space modulo three.
        for i in range(n):
            k = next(j for j in range(i, n) if B[j][i])
            B[i], B[k] = B[k], B[i]
            for j in range(i+1, n):
                B[j] = [(B[i][i]*a - B[j][i]*b) % 3 for a, b in zip(B[j], B[i])]
    unit = [F(1, n)] * n
    H, x, y = bl_saddle(G, q, unit, unit, 1)
    assert x == y == unit and R[0] == G[0] - {2}
    w, p, mass = bl_simplex(bl_score(R, q))
    K, u, v = bl_saddle(R, q, w, p, mass)
    assert mass > 1 and sum(u) == 1 + F(q, n*n*(1 - q*H[2][0]))
    if q == 2:
        assert sum(u) == F(5, 7) and mass - sum(u) == F(5, 14)
        bl_saddle(R, q, [F(i, 14) for i in (2, 6, 0, 4, 3)],
                  [F(i, 14) for i in (6, 2, 3, 4, 0)], F(15, 14))


def bl_arrangement(q):
    # #95, Theorems 10 and 11. Cell constants and zero-sum contrasts.
    t, L, g = 2, 24, q + 1
    data = []
    for U in ({0, 1, 4, 6}, {0, 1, 3, 7}):
        b = [int(i in {u*t for u in U}) for i in range(L)]
        a = [1 + q*v for v in b]
        G = []
        for i in range(L):
            cross = {(i+1) % L*g + j for j in range(g)}
            for j in range(g):
                G.append(cross | ({i*g + (j+1) % g} if b[i] else set()))
        bl_distances(G, q)
        # Traces through quotient dimension determine its characteristic polynomial.
        P = [[int(i == j) for j in range(L)] for i in range(L)]
        traces = []
        for _ in range(L):
            P = [[b[i]*x + g*y for x, y in zip(P[i], P[(i+1) % L])]
                 for i in range(L)]
            traces.append(sum(P[i][i] for i in range(L)))
        assert sum(b) == 4
        assert traces == [4]*(L-1) + [4+L*g**L]

        def affine(step):
            h = F(0)
            for k in range(L):
                h = F(1 - F(a[step*k % L], g)*h, q)
            v = [F(h, 1 - F(-1, q*g)**L*g**4)] + [None]*(L-1)
            for k in range(L-1):
                i = step*k % L
                v[(i+step) % L] = F(1 - F(a[i], g)*v[i], q)
            return [F(r, g) for r in v for _ in range(g)]
        w, p = affine(1), affine(-1)
        mass = sum(w)
        bl_saddle(G, q, w, p, mass, interior=True)
        z = F(-1, q*g)
        products = [1]*L
        numerator = F(0)
        for k in range(L):
            numerator += z**k * sum(products)
            products = [v*a[(i+k) % L] for i, v in enumerate(products)]
        assert mass == F(numerator, q*(1-z**L*g**4)) and mass > 1
        corr = [sum(b[i]*b[(i+j) % L] for i in range(L)) for j in range(L)]
        triple = sum(b[i]*b[(i+j*t) % L]*b[(i+3*t) % L]
                     for i in range(L) for j in (1, 2))
        data.append((mass, corr, triple))
    (sm, cm, tm), (sp, cp, tp) = data
    y = z**t
    assert cm == cp and (tm, tp) == (0, 1)
    assert sp - sm == F(q*q*z*y**3*(1-y)*(1-y*y)*(1-g*y**3),
                         (1-z)**2*(1-z**L*g**4)) < 0


def check_blindness():
    def spans(A,k):
        return Counter(max((j-i)%12 for j in T) for T in combinations(A,k) for i in T)
    for k,expected in enumerate(({}, {}, {3:1,4:-1,5:-1,7:1,8:1,9:-1},
                                  {6:-1,7:1,8:1,9:-1}),start=1):
        a,b = (spans(S,k) for S in ((0,1,3,7),(0,1,4,6)))
        a.subtract(b)
        assert {j:v for j,v in a.items() if v} == expected
        assert sum(a.values())==sum(j*v for j,v in a.items())==0
    fiber = [U for U in combinations(range(12), 4)
             if [sum((i+j) % 12 in U for i in U) for j in range(1, 12)]
             == [1]*5 + [2] + [1]*5]
    by_triple = [0, 0]
    for U in fiber:
        z = sum((i+j) % 12 in U and (i+3) % 12 in U for i in U for j in (1, 2))
        assert z in (0, 1)
        by_triple[z] += 1
        model = ({0, 1, 4, 6}, {0, 1, 3, 7})[z]
        assert any({(r + s*i) % 12 for i in model} == set(U)
                   for r in range(12) for s in (-1, 1))
    assert by_triple == [24, 24]
    for q in range(2, 9):
        bl_reversal_and_switch(q)
        bl_arc(q)
        bl_arrangement(q)
    print("Blindness: 28 pairs, 56 games with saddle certificates, 495 four-sets, fiber 24 + 24")


def interval(q, d):
    n = q*d+1
    return [{(i+h) % n for h in range(1, d+1)} for i in range(n)]


def substitute(base, children):
    blocks, n = [], 0
    for H in children:
        blocks.append(list(range(n, n + len(H))))
        n += len(H)
    G = []
    for i, H in enumerate(children):
        outside = {v for j in base[i] for v in blocks[j]}
        G.extend(outside | {blocks[i][j] for j in r} for r in H)
    return G, blocks


def loads(G, q, p):
    ans = list(p)
    for i, row in enumerate(G):
        for j in row:
            ans[j] += q*p[i]
    return ans


def swap_cost(G, q, p):
    R = bl_transpose(G)
    result = []
    for j, incoming in enumerate(R):
        h = [p[i] for i in incoming]
        z = [x for i, x in enumerate(p) if i != j and i not in incoming]
        delta = [0]
        if z:
            delta.append(max(z)-p[j])
        if h:
            delta.append((q-1)*(p[j]-min(h)))
        if h and z:
            delta.append(q*(max(z)-min(h)))
        result.append(p[j] + q*sum(h) + max(delta))
    return result


def brute_cost(G, q, p):
    # Independently change all row labels, including inactive rows.
    worst = loads(G, q, p)
    for a, b in combinations(range(len(G)), 2):
        p[a], p[b] = p[b], p[a]
        worst = list(map(max, worst, loads(G, q, p)))
        p[a], p[b] = p[b], p[a]
        stats["swaps"] += 1
    assert swap_cost(G, q, p) == worst
    return worst


def check_policy(G, q, t, shares=None):
    R = bl_transpose(G)
    if shares is None:
        shares = [{j: F(1, len(R[j])) for j in row} for row in G]
    for j, col in enumerate(R):
        assert sum(shares[i][j] for i in col) == int(bool(col))
    assert min(t) >= 0 and max(t) <= F(1, q)
    assert all((t[i]>0) == all(v>0 for v in row.values()) for i,row in enumerate(shares))
    for i, row in enumerate(G):
        y, j = min((F(shares[i][j]*(1-t[j]), q), j) for j in row)
        assert y == t[i]
    assert max(loads(G, q, t)) <= 1
    # The sum of unused open shares equals the sum of load deficits
    # on nonempty columns.
    assert sum(1-u for j,u in enumerate(loads(G, q, t)) if R[j]) == sum(
        shares[i][j]*(1-t[j])-q*t[i]
        for i, row in enumerate(G) for j in row)
    stats["split policies"] += 1


def split(G, q, shares=None):
    # Contraction intervals eventually certify the minimizing policy
    # unless exact ties survive. Try an exact solve at doubling times.
    h = list(map(len, bl_transpose(G)))
    if shares is None:
        shares = [{j:F(1,h[j]) for j in row} for row in G]
    z = [F(0)] * len(G)
    for step in range(129):
        pairs = [min((F(shares[i][j]*(1-z[j]), q), j) for j in row) for i,row in enumerate(G)]
        z = [a for a, _ in pairs]
        if step & (step+1):
            continue
        # Solve x_i = share_i * (1-x_f(i)) / q on the functional digraph.
        f = [j for _, j in pairs]
        x = [None]*len(G)
        for root in range(len(G)):
            order, pos, i = [], {}, root
            while x[i] is None and i not in pos:
                pos[i] = len(order)
                order.append(i)
                i = f[i]
            if x[i] is None:
                a, b = 0, 1
                for v in reversed(order[pos[i]:]):
                    c = F(shares[v][f[v]],q)
                    a, b = c*(1-a), -c*b
                x[i] = F(a, 1-b)
            for v in reversed(order):
                x[v] = F(shares[v][f[v]]*(1-x[f[v]]), q)
        if all(q*x[i] <= shares[i][j]*(1-x[j]) for i, row in enumerate(G) for j in row):
            check_policy(G, q, x, shares)
            return x
    raise AssertionError("No certified policy on the finite panel")


def prime_pairs(G):
    # The closure of a pair under exterior distinguishers is the least
    # directed module containing it. Use both incidence directions.
    n = len(G)
    masks = [[sum(1 << j for j in r) for r in H] for H in (G, bl_transpose(G))]
    a, b = masks
    V = (1 << n) - 1
    for i in range(n):
        diff = [(a[i] ^ a[j]) | (b[i] ^ b[j]) for j in range(n)]
        for j in range(i+1, n):
            seen = 1 << i
            todo = 1 << j
            while todo:
                bit = todo & -todo
                seen |= bit
                todo = (todo | diff[bit.bit_length()-1]) & ~seen
            assert seen == V
            stats["module closures"] += 1


def fan(q, m, spill):
    L = 2*q+2 if spill else q
    k = 2*q+3 if spill else 0
    n = L+m
    G = [{(i+1) % n} for i in range(n)]
    for i in range(L, n):
        G[i].add(0)
        if i >= n-k:
            G[i].update(range(L+1))
    return G, L


def separations():
    for q in range(2, 13):
        for spill in (False, True):
            for m in (5*q+7, 5*q+8, 6*q+11):
                G, L = fan(q, m, spill)
                n = len(G)
                R = bl_transpose(G)
                bl_distances(G, q)
                prime_pairs(G)
                assert len(set(map(len, G))) > 1 and len(set(map(len, R))) > 1
                assert len(R[0]) == m != len(G[0]) and 1+q*m > n
                # #34 chain, both #101 continuations, #46 diagonal metric,
                # #80 character range at parameter one.
                assert L+1 in R[0] and R[L+1] == {L} <= R[0]
                assert n-1 in G[n-2] and G[n-1] <= G[n-2]
                assert L+2 not in G[L] and L not in G[L+2]
                assert (q-1)*m > 2*(L-1)
                t = split(G, q)
                if spill:
                    p = [1]*L+[0]*m
                    assert max(brute_cost(G, q, p)) == 2*q+1 < L
                    assert sum(t) <= F(1, q)+F(L, q*(2*q+4)) < 1
                    stats["swap only"] += 1
                else:
                    assert len(set(t[L:])) == 1 and t[L] == F(1-t[0], q*m)
                    assert (q+1)*sum(t) == q+1+(m-1)*t[L] and sum(t) > 1
                    # A strict dual obstruction for the transposition LP:
                    # Average the high column over all spine-to-fan swaps.
                    rows = []
                    for i in range(L):
                        col = [int(i0 == 0) + q*int(i0 >= L) for i0 in range(n)]
                        for j in range(L, n):
                            col[i], col[j] = col[j], col[i]
                            rows.append(tuple(col))
                            col[i], col[j] = col[j], col[i]
                    c = [F(sum(v), len(rows)) for v in zip(*rows)]
                    assert c[0] == 1+F(q-1,q) and all(v == 1 for v in c[1:L])
                    assert c[L:] == [q-F(q-F(1,q),m)]*m
                    w = F(1,1+q*m)
                    t100 = [w]+([F(1-w,2)] if q==2 else [F(1,q+1)]*(q-1))+[w]*m
                    bill = loads(G,q,t100)
                    assert max(bill) == 1
                    assert (sum(t100)==1 if q==2 else sum(t100)<1)
                    for i,r in enumerate(G):
                        assert any(bill[j]==1 and max(t100[a] for a in R[j]|{j})==t100[i]
                                   for j in r|{i})
                    assert min(c[L:]) > 1
                    # Mix in columns x_2,...,x_(L-1) and the first fan head.
                    cols = [int(2 <= j <= L) + q*len(r & set(range(2, L+1)))
                            for j, r in enumerate(G)]
                    assert min(cols[1:L]) >= q
                    eps = F(1, 4*q*q)
                    assert min((1-(L-1)*eps)*u+eps*v for u,v in zip(c,cols)) > 1
                    den = math.lcm(*(w.denominator for w in t))
                    z = [int(w*den) for w in t]
                    assert max(brute_cost(G, q, z)) > sum(z)
                    stats["split only"] += 1



def trace(G, T):
    return {frozenset(r & T) for r in G}


def check_trace(G, T, weights):
    # The eight atom masses are affine functions of the top atom.
    mu = {p: sum(w for r, w in zip(G, weights) if p <= r)
          for k in range(4) for p in combinations(sorted(T), k)
          for p in [frozenset(p)]}
    L, U = [], []
    for p in mu:
        sign = (-1)**(3-len(p))
        c = sum((-1)**(len(s)-len(p))*m for s,m in mu.items() if p <= s and len(s)<3)
        assert c + sign*mu[frozenset(T)] == sum(
            w for w,r in zip(weights,G) if r & T == p)
        if sign > 0:
            L.append(-c)
        else:
            U.append(c)
    a = mu[frozenset(T)]
    assert max(L) <= a <= min(U)
    assert (a in (max(L), min(U))) == (len(trace(G,T)) < 8)
    stats["triple inversions"] += 1


def stop(G, S):
    return all(len((r | {i}) & S) != 1 for i,r in enumerate(G))


def sigma(G):
    for r in range(1, len(G)+1):
        for T in combinations(range(len(G)), r):
            stats["stopping subsets"] += 1
            if stop(G, set(T)):
                return r
    return None


def score_paths(G, q, word):
    z = [0]*len(G)
    out = [tuple(z)]
    for i in word:
        z = [v-1+int(i == j)+q*int(j in G[i]) for j,v in enumerate(z)]
        out.append(tuple(z))
    return out


def swing(G, q, word):
    path = score_paths(G, q, word)
    assert not any(path[-1])
    return [max(z)-min(z) for z in zip(*path)]


def mask_twice(G, q, D):
    incoming = bl_transpose(G)
    def B(i,j):
        return int(i == j or D[i][j] <= (q+1)//2 or D[j][i] <= q//2 or
                   bool(G[i] & G[j]) or bool(incoming[i] & incoming[j]))
    return [[B(i,j)+B(j,i) for j in range(len(G))] for i in range(len(G))]


def models():
    for q in range(2, 10):
        g = q+1
        for a,b in combinations(range(g),2):
            assert len({(a+1)%g,(a+2)%g} & {(b+1)%g,(b+2)%g})<=1
        if q>=3:
            # The regular filling of the blank interval on the counting boundary.
            A = interval(q,4)
            M = bl_score(A,q)
            B = [[h-1 for h in row[1:]] for row in M[1:]]
            for col in zip(*bl_inverse(B)):
                f = (F(0),)+col
                assert sum(f)-q*sum(f[j] for j in A[0])==1
                stats["blank directions"] += 1
        for d in range(1, 6):
            G = interval(q,d)
            n = len(G)
            D = bl_distances(G,q)
            prime_pairs(G)
            assert all(D[0][j] == (j+d-1)//d for j in range(n))
            assert all(a == 2 for row in mask_twice(G,q,D) for a in row)
            p = [F(1,n)]*n
            bl_saddle(G,q,p,p,1,interior=True)
            assert swap_cost(G,q,p) == [1]*n and split(G,q) == p
            assert swing(G,q,[i*d % n for i in range(n)]) == [q-1]*n
            r = (2*n+d)//(d+1)
            S = {i*n//r for i in range(r)}
            assert len(S) == r and stop(G,S)
            for j in range(1,n):
                assert sum({0,j} <= row for row in G) == max(0,d-min(j,n-j))
            if d>=2:
                assert all(sum({(i+1)%n,(i+d)%n} <= row for row in G) == 1 for i in range(n))
            if d==2:
                assert [sum(i in row for i in range(n)) for row in (G[0]|{0},(G[0]-{2})|{0})] == [3,2]
            if n<=11:
                reconstruct(G)
                erasure_controls(G)
                gap_counts(G,d)
            if n <= 16:
                assert sigma(G) == r
            if d >= 2:
                assert len(trace(G,{0,1})) == 4
                assert {frozenset({1}),frozenset({0,2})}.isdisjoint(trace(G,{0,1,2}))
            if n <= 15:
                for T in combinations(range(n),3):
                    assert len(trace(G,set(T))) < 8
            stats["intervals"] += 1
        B = interval(q,1)
        G, word = [set()], [0]
        for depth in range(1, 4 if q<=5 else 3):
            old = len(G)
            G, _ = substitute(B, [G]*g)
            n = len(G)
            word = [j*old+i for i in word for j in range(g)]
            assert sorted(word) == list(range(n))
            D = bl_distances(G,q)
            assert all(a == 2 for row in mask_twice(G,q,D) for a in row)
            assert all(1+q*len(row) == n for row in G)
            p = [F(1,n)]*n
            bl_saddle(G,q,p,p,1,interior=True)
            assert swap_cost(G,q,p) == [1]*n
            check_policy(G,q,p)
            assert swing(G,q,word) == [depth*(q-1)]*n
            assert stop(G,set(range(g))) and stop(bl_transpose(G),set(range(g)))
            if n <= 25:
                count = sum(stop(G,set(T)) for T in combinations(range(n),g))
                assert count == g**(depth-1)
                stats["tower leading counts"] += 1
            # Shortest possible bilateral stopping set.
            if n <= 16:
                assert sigma(G) == g
            T = {0,1,2}
            expected = {frozenset({j}) for j in T}
            if g > 3 or depth > 1:
                expected.add(frozenset())
            if depth > 1:
                expected.add(frozenset(T))
            assert trace(G,T) == expected
            stats["towers"] += 1


def heterogeneous():
    for q in range(2, 8):
        base = interval(q,1)
        H = [interval(q, 1+i%2) if i%3 else [set()] for i in range(q+1)]
        G, C = substitute(base,H)
        D = bl_distances(G,q)
        assert all(a == 2 for row in mask_twice(G,q,D) for a in row)
        p = [F(1,(q+1)*len(c)) for c in C for _ in c]
        bl_saddle(G,q,p,p,1,interior=True)
        assert max(brute_cost(G,q,p)) > 1 and sum(split(G,q)) < 1
        # Proportional allocation realizes the full B envelope.
        R = bl_transpose(G)
        theta = [{j:F(p[i],sum(p[k] for k in R[j])) for j in row}
                 for i,row in enumerate(G)]
        check_policy(G,q,p,theta)
        response(G,q,p,theta)
        extremal = [{j:F(i==min(R[j])) for j in row} for i,row in enumerate(G)]
        zero = split(G,q,extremal)
        assert min(zero)==0 and sum(zero)<1
        stats["boundary shares"] += 1
        order = [v for k in range(max(map(len,C))) for c in C for v in c[k:k+1]]
        seq = score_paths(G,q,order)
        weights = [i*i+1 for i in range(len(G))]
        ext = [sum(weights[u] for j in range(len(C)) if i in base[j] for u in C[j])
               for i in range(len(C))]
        for t in range(len(order)+1):
            P = set(order[:t])
            child_clock = [len(P & set(c)) for c in C]
            for i,c in enumerate(C):
                trans = {v:j for j,v in enumerate(c)}
                U = {trans[v] for v in P if v in trans}
                z = sum(child_clock[j] for j in base[i])
                for j,v in enumerate(c):
                    assert G[v] & P == ({c[h] for h in H[i][j] & U} |
                                          {w for a in base[i] for w in C[a] if w in P})
                    assert len((G[v] | {v}) & P) == z + len((H[i][j] | {j}) & U)
                    assert seq[t][v] == (q*sum(child_clock[a] for a in range(len(C))
                                                 if i in base[a]) + len(U) - t +
                                          sum(q*int(j in H[i][s]) + int(s==j)-1 for s in U))
                    assert loads(G,q,weights)[v] == q*ext[i]+loads(H[i],q,[weights[u] for u in c])[j]
            stats["heterogeneous prefixes"] += 1
        assert max(brute_cost(G,q,weights)) >= max(loads(G,q,weights))
        for T in combinations(range(min(len(G),12)),3):
            check_trace(G,set(T),weights)


def junctions():
    # Directed edges of a multigraph. At each junction either allow
    # everything or remove a full matching. All Gram entries are exact.
    for q in range(2,13):
        for L, d in ((q+1,1),(q+2,3),(q+3,4)):
            for sparse in range(1+int(d>1)):
                n = L*d
                G = [{((i//d+1)%L)*d+k for k in range(d) if not sparse or i%d != k}
                     for i in range(n)]
                D = bl_distances(G,q)
                om = mask_twice(G,q,D)
                s = (q+1)//2
                b = [F(0)]*(s+1)
                for j in range(s,0,-1):
                    b[j-1] = F(1+int(j<=q//2)-b[j],q)
                a = 1-b[0]
                gamma = F(a*q,q+1)
                assert sum(b)+F(a,q+1) == 1 and min(b) >= 0
                edge = [(v//d,(v//d+1)%L) for v in range(n)]
                Q, QM = [], []
                for root in range(n):
                    u = root
                    row = [F(0)]*n
                    row[u] = F(a,q+1)
                    for j in range(s):
                        row[u] += b[j]
                        u = min(G[u])
                    assert min(row) >= 0 and sum(row)==1
                    Q.append(row)
                    QM.append(loads(G,q,row))
                for i,(u,v) in enumerate(edge):
                    for j,(w,z) in enumerate(edge):
                        # 2 times the unit Gram matrix.
                        dot = int(u==w)+int(v==z)-int(u==z)-int(v==w)
                        lhs = QM[i][j]+QM[j][i]+gamma*dot
                        assert lhs <= om[i][j]
                        if d == 1:
                            assert lhs == om[i][j]
                stats["junction certificates"] += 1



def boundary_controls():
    # Every permutation of mass in a column agrees with the ordinary
    # loads on uniform tight models. Here extra labels cannot hide drift.
    for q in range(2, 10):
        N = 2*q
        G = [{(i+1)%N} for i in range(N)] + [set(range(N)) for _ in range(3)]
        assert all(len(G[i]) == 1 for i in range(N))
        # The averaged adversarial column exceeds one at every coordinate.
        c = [0]*len(G)
        for j in range(N):
            for src in range(N,N+3):
                z = [int(i==j)+q*int(j in row) for i,row in enumerate(G)]
                k = (j+1)%N
                z[k],z[src] = z[src],z[k]
                c = [a+b for a,b in zip(c,z)]
        assert c[:N] == [3*(2*q+1)]*N and c[N:] == [2*q*N]*3
        assert min(c)>3*N
        # A seven-pattern triple can acquire the missing atom from
        # a single legal edit, with no edge between target vertices.
        D = [{8+j for j in range(3) if v & (1<<j)} for v in range(7)]
        D += [{8,9},set(),set(),set()]
        T = {8,9,10}
        assert len(trace(D,T)) == 7
        check_trace(D,T,list(range(1,12)))
        D[7].add(10)
        assert all(all(j>i for j in r) for i,r in enumerate(D))
        assert len(trace(D,T)) == 8
        check_trace(D,T,list(range(1,12)))
        # First two strips, formula (19). An independent cyclic child
        # has constant degree 1/(q+1) on its equal cells.
        a, d = F(1,q), 2*q
        m = q*d+1
        assert F(1,m)<F(a,q)
        for b in range(2*q+3):
            u = F(b,2*q+3)
            z, j = F(F(1,q+1)-(1-u),m), F(1-u-a,m)
            assert j+z == F(d+F(1,q+1),m)-a
            stats["paired strip samples"] += 1
        # A proposed counterexample to (F1) cannot use
        # a matrix with a zero diagonal and a nonzero incident entry.
        for k in range(1,q+2):
            assert 0*0-k*k < 0
        # Profile loss in the scalar convolution comparison.
        for j in range(1,2*q+3):
            slope = F(q-1,q)
            assert (j*slope)**2-2*sum(slope*slope*(j-i) for i in range(1,j)) == j*slope**2
            stats["convolution identities"] += 1
    # Compare every 4-vertex sinkless oriented input (for each cutoff)
    # with its exact game optimum. Check both directions of split rigidity.
    edges = list(combinations(range(4),2))
    for directions in product(range(3),repeat=len(edges)):
        G = [set() for _ in range(4)]
        for d,(i,j) in zip(directions,edges):
            if d==1:
                G[i].add(j)
            if d==2:
                G[j].add(i)
        if not all(G):
            continue
        for q in (2,3):
            if q==3 and any(G[v]&bl_transpose(G)[i] for i,r in enumerate(G) for v in r):
                continue
            t = split(G,q)
            M = bl_score(G,q)
            w,p,s = bl_simplex(M)
            assert min(loads(bl_transpose(G),q,w))==max(loads(G,q,p))==1
            assert sum(t)<=s==sum(w)==sum(p)
            inv = bl_inverse(M)
            x = [sum(row) for row in inv]
            y = [sum(row) for row in zip(*inv)]
            positive = s==1 and min(x+y)>0 and sum(x)==1
            pa,sa = robust_simplex(G,q)
            assert sa <= s
            if sa >= 1:
                assert (s==1)==(min(x)>0 and all(1+q*len(r)==len(G) for r in bl_transpose(G)))
                if s==1:
                    assert len(set(pa))==1 and positive
            if sum(t)>=1:
                assert (s==1)==(sum(t)==1 and min(x)>0 and min(loads(G,q,t))==1)
            if positive:
                assert (max(swap_cost(G,q,y))<=1)==(len(set(y))==1)
                assert (sum(t)>=1)==all(len({y[i] for i in c})==1 for c in bl_transpose(G))
            stats["small games"] += 1


def main():
    assert __debug__
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    assert not any(isinstance(t, ast.Constant) and type(t.value) in (float, complex)
                   or isinstance(t, ast.Div) for t in ast.walk(tree))
    check_blindness()
    models()
    heterogeneous()
    junctions()
    terminal_controls()
    marginal_controls()
    boundary_controls()
    separations()
    for name, count in sorted(stats.items()):
        print(name, count)
    print("PASS. All arithmetic exact. No external data or solvers.")


def reconstruct(G):
    """Recover every weighted atom from low moments and missing traces."""
    n = len(G)
    rows = [sum(1 << j for j in row) for row in G]
    moments = []
    for S in range(1 << n):
        direct = sum(i+1 for i, row in enumerate(rows) if S & row == S)
        if S.bit_count() <= 2:
            moments.append(direct)
            continue
        bits = [1 << j for j in range(n) if S & (1 << j)][:3]
        T = sum(bits)
        present = {r & T for r in rows}
        U = next(sum(b for b,flag in zip(bits,z) if flag)
                 for z in product((0,1),repeat=3)
                 if sum(b for b,flag in zip(bits,z) if flag) not in present)
        free = T ^ U
        k, value = free, 0
        while k:
            value -= (-1)**k.bit_count()*moments[S ^ k]
            k = (k-1) & free
        assert value == direct
        moments.append(value)
    for j in range(n):
        for S in range(1 << n):
            if not S & (1 << j):
                moments[S] -= moments[S | (1 << j)]
    exact = Counter()
    for i, row in enumerate(rows):
        exact[row] += i+1
    assert all(a == exact[S] for S,a in enumerate(moments))
    stats["reconstructed atoms"] += len(moments)


def erasure_controls(G):
    # Test two opposite pivot orders and compare to the union of
    # all stopping subsets, propagated on the subset lattice.
    n = len(G)
    rows = [sum(1<<j for j in row | {i}) for i,row in enumerate(G)]
    closed = []
    for S in range(1<<n):
        U = S if all((S&r).bit_count()!=1 for r in rows) else 0
        for i in range(n):
            if S & (1<<i):
                U |= closed[S ^ (1<<i)]
        closed.append(U)
        for order in rows,rows[::-1]:
            a = S
            while True:
                pivot = next((r&a for r in order if (r&a).bit_count()==1),0)
                if not pivot:
                    break
                a ^= pivot
            assert a == U
        stats["erasure sets"] += 1


def gap_counts(G,d):
    n = len(G)
    for r in range(1,n+1):
        actual = sum(stop(G,set(T)) for T in combinations(range(n),r))
        count = 0
        for cuts in combinations(range(1,n),r-1):
            gaps = [b-a for a,b in zip((0,)+cuts,cuts+(n,))]
            count += all(a+gaps[i-1] <= d+1 for i,a in enumerate(gaps))
        assert r*actual == n*count
        stats["gap coefficients"] += 1


def response(G,q,p,theta):
    """Check the derivative witness and the whole share path at rational samples."""
    t = split(G,q)
    R = bl_transpose(G)
    direction = [a-b for a,b in zip(p,t)]
    assert sum(direction)>0
    assert all(v<=0 for v,a in zip(loads(G,q,direction),loads(G,q,t)) if a==1)
    for k in range(6):
        u = F(k,5)
        z = [(1-u)*x+u*y for x,y in zip(t,p)]
        psi = [{j:F((1-u)*F(1-t[j],len(R[j])) + u*(1-p[j])*theta[i][j],1-z[j])
                for j in row} for i,row in enumerate(G)]
        assert all(q*z[i] <= psi[i][j]*(1-z[j]) for i,row in enumerate(G) for j in row)
        b = split(G,q,psi)
        assert sum(b)-sum(z) >= F(q-1,q+1)*sum(abs(x-y) for x,y in zip(b,z))
        if k:
            assert sum(b)>sum(t)
        if k == 5:
            assert b == p
        stats["allocation path samples"] += 1
    d = [v-1 for v in swap_cost(G,q,p)]
    c = sum(w*v for w,v in zip(p,d))
    H = bl_inverse(bl_score(G,q))
    u = [sum(a*(c-b) for a,b in zip(col,d)) for col in zip(*H)]
    assert c > 0 and sum(u) == 0 and loads(G,q,u) == [c-b for b in d]
    eps = F(1,2)
    while any(a+eps*b <= 0 for a,b in zip(p,u)):
        eps *= F(1,2)
    for _ in range(3):
        trial = [a+eps*b for a,b in zip(p,u)]
        assert min(trial)>0 and sum(trial)==1
        height = max((1-eps)*a+eps*b for a,b in
                     zip(loads(G,q,trial),swap_cost(G,q,trial)))
        assert abs(height-1-eps*c) <= 2*q*max(map(abs,u))*eps**2
        stats["sensitivity trials"] += 1
        eps *= F(1,2)


def marginal_controls():
    """#68, a common *pair* of signed vectors and distinct game values."""
    for q in range(2,9):
        n = 2*q+1
        G = []
        for i in range(n):
            c = [(i+j)%n for j in range(5)]
            z = [3*n+k for k in c]
            G.append({c[1],c[2],i+n,i+2*n,z[0]})
        G += [{(i+j)%n for j in (2,3,4)} | {3*n+(i+j)%n for j in (0,1)}
              for i in range(n)]
        G += [{(i+j)%n for j in (1,2,3)} | {3*n+(i+j)%n for j in (1,2)}
              for i in range(n)]
        G += [{(i+j)%n for j in (2,3,4)} | {3*n+(i+j)%n for j in (1,2)}
              for i in range(n)]
        G1 = [r.copy() for r in G]
        G1[n] = (G[n]-{4}) | {3*n+2}
        G1[2*n] = (G[2*n]-{3*n+2}) | {4}
        H = bl_inverse(bl_score(G,q))
        x,y = list(map(sum,H)),list(map(sum,zip(*H)))
        law = [F(1,n)]*n + [0]*(3*n)
        for X in G,G1:
            bl_distances(X,q)
            assert loads(X,q,y) == loads(bl_transpose(X),q,x) == [1]*(4*n)
            assert max(loads(X,q,law))==1
            assert bl_transpose(X)[n] == bl_transpose(X)[2*n] == {0}
        assert min(loads(bl_transpose(G),q,law)) == 1
        C = bl_inverse(bl_score(interval(q,2),q))
        b = [a+c for a,c in zip(C[2],C[3])]
        eps = F(1,4*n*q*(1+q*max(map(abs,b))))
        p = [F(1-F(eps,n),n)-q*eps*v for v in b] + [eps] + [0]*(3*n-1)
        assert min(p) >= 0 and sum(p)==1 and max(loads(G1,q,p)) < 1
        stats["joint marginal pairs"] += 1


def open_distances(G,q):
    """Distance matrix with a sentinel for unreachable vertices."""
    D = []
    for i in range(len(G)):
        inf = q+len(G)+1
        d = [inf]*len(G)
        d[i] = 0
        todo = [i]
        for v in todo:
            for u in G[v]:
                if u == i:
                    assert d[v]+1>q
                if d[u] == inf:
                    d[u] = d[v]+1
                    todo.append(u)
        D.append(d)
    return D


def terminal_controls():
    for q in range(2,13):
        g,s = q+1,(q+1)//2
        b = [F(0)]*(s+1)
        for j in range(s,0,-1):
            b[j-1] = F(1+int(j<=q//2)-b[j],q)
        a = 1-b[0]
        gamma = F(a*q,g)
        # A cycle, two arcs from a single source, and a terminal chain
        # ending in parallel arcs. A second source supplies an isolated arc.
        E = [(j,(j+1)%g) for j in range(g)]+[(-1,0),(-1,1),(0,g)]
        E += [(g+i,g+i+1) for i in range(s)] + [(g+s-1,g+s),(-2,-3)]
        line = lambda arcs: [{j for j,(x,_) in enumerate(arcs) if v==x} for _,v in arcs]
        G = line(E)
        E = [(-10-i if u==-1 else u,v) for i,(u,v) in enumerate(E)]
        assert G == line(E)
        D = open_distances(G,q)
        om = mask_twice(G,q,D)
        QM, vectors = [], []
        for i,(u,v) in enumerate(E):
            t = min((k for k,r in enumerate(G) if not r),key=D[i].__getitem__)
            row = [F(0)]*len(G)
            if D[i][t] < s:
                row[t] = F(1)
                vec = {} if i==t else {u:-1}
            else:
                vec = {u:-1,v:1}
                row[i] += F(a,g)
                k = i
                for j in range(s):
                    row[k] += b[j]
                    if j+1<s:
                        k = min(G[k])
            assert min(row)>=0 and sum(row)==1 and all(D[i][k]<s for k,w in enumerate(row) if w)
            QM.append(loads(G,q,row))
            vectors.append(vec)
        for i,x in enumerate(vectors):
            for j,y in enumerate(vectors):
                dot = sum(v*y.get(k,0) for k,v in x.items())
                assert QM[i][j]+QM[j][i]+gamma*dot <= om[i][j]
        stats["terminal certificates"] += 1
        G = [{i+1} if (i+1)%g else {i+1-g,(i+1)%(4*g)} for i in range(4*g)]
        D = bl_distances(G,q)
        assert mask_twice(G,q,D)[g-1][3*g-1] == 0
        assert (gamma>0)==(q>2)
        stats["diameter four controls"] += 1


if __name__ == "__main__":
    main()
