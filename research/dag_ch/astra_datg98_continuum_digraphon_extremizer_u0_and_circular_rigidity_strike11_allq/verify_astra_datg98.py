#!/usr/bin/env python3
"""DATG 98. Exact integer and rational checks. No files or external dependencies."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

counts = Counter()


def check(ok, tag):
    if not ok:
        raise AssertionError(tag)
    counts[tag] += 1


def graph(rows):
    return tuple(map(frozenset, rows))


def trans(A):
    inc = [set() for _ in A]
    for i, row in enumerate(A):
        for j in row:
            inc[j].add(i)
    return graph(inc)


def image(A, X):
    return frozenset().union(*(A[x] for x in X))


def balls(A, x, depth):
    B = [frozenset(), A[x]]
    for _ in range(1, depth):
        B.append(B[-1] | image(A, B[-1]))
    return B


def mass(w, X):
    return sum(w[i] for i in X)


def circ(n, steps):
    return graph({(x+s) % n for s in steps} for x in range(n))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def matrix(A):
    return [[int(j in row) for j in range(len(A))] for row in A]


def mm(A, B):
    cols = tuple(zip(*B))
    return [[dot(row, c) for c in cols] for row in A]


def tr(A):
    return sum(row[i] for i, row in enumerate(A))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(A, B, c=1):
    return [[a+c*b for a, b in zip(u, v)] for u, v in zip(A, B)]


def cut(A, x, w, lo, forbidden, brute=False):
    # Integral split network. The two variables at i are F_i and G_i.
    n = len(A)
    inf, s, t = sum(w)+1, 2*n, 2*n+1
    cap = [{} for _ in range(t+1)]

    def arc(u, v, c):
        cap[u][v] = c
        cap[v].setdefault(u, 0)

    for i, row in enumerate(A):
        arc(i+n, i, w[i])
        arc(i, i+n, inf)
        for j in row:
            arc(i, n+j, inf)
    for i in A[x]:
        arc(s, n+i, inf)
    for i in lo:
        arc(s, i, inf)
    for i in forbidden:
        arc(i, t, inf)
    value = 0
    while True:
        pre = {s: s}
        queue = deque([s])
        while queue and t not in pre:
            i = queue.popleft()
            for j, c in cap[i].items():
                if c and j not in pre:
                    queue.append(j)
                    pre[j] = i
        if t not in pre:
            break
        j, step = t, inf
        while j != s:
            i = pre[j]
            step = min(step, cap[i][j])
            j = i
        j = t
        while j != s:
            i = pre[j]
            cap[i][j] -= step
            cap[j][i] += step
            j = i
        value += step
    V = frozenset(range(n))
    K = V.intersection(pre)

    def cost(U):
        return mass(w, (A[x] | image(A, U))-U)
    check(lo <= K <= V-forbidden and cost(K) == value, 'flow')
    if brute:
        free = tuple(V-lo-forbidden)
        ans, least = inf, V
        for bits in product((0, 1), repeat=len(free)):
            U = lo | {i for i, b in zip(free, bits) if b}
            c = cost(U)
            if c < ans:
                ans, least = c, U
            elif c == ans:
                least &= U
        check((ans, least) == (value, K), 'exhaustive cuts')
    return value, K


def excess(A, q, w, brute=False):
    T, n, N = trans(A), len(A), sum(w)
    V = range(n)
    cuts = [cut(A, i, w, frozenset(), T[i], brute) for i in V]
    K = [X for _, X in cuts]
    M = graph(A[i] & K[i] for i in V)
    R = graph({j for j in M[i] if T[i] & K[j]} for i in V)
    Rt = trans(R)
    D = L = C = E = 0
    for i in V:
        kap, X = cuts[i]
        boundary = (A[i] | image(A, X))-X
        d = mass(w, A[i])
        c = N-d-(q-1)*kap
        l = mass(w, boundary-(A[i] | Rt[i]))
        check(c >= w[i] and d-kap+l == mass(w, M[i])-mass(w, Rt[i]), 'local excess')
        check(all(K[j] < X for j in M[i]-R[i]), 'descent')
        D += w[i]*mass(w, M[i]-R[i])
        L += w[i]*l
        C += w[i]*c
        E += w[i]*d
    check(q*E-N*N == (q-1)*(D-L)-C, 'integrated excess')
    return D, L, C, E


def tower(A, q, x, w, brute=False, point=False):
    n, H = len(A), q+2
    T = trans(A)
    B, R = balls(A, x, H), balls(T, x, H)
    check(x not in B[q], 'girth')
    K = H-1
    Y = [None]+[T[x] | (R[s]-B[K-s]) for s in range(1, K+1)]
    prices = [0 if i in T[x] else a for i, a in enumerate(w)]
    vals = {}
    for j in range(q):
        for s in range(1, K-j+1):
            v, _ = cut(A, x, prices, B[j], Y[s], brute)
            vals[j, s] = v
            if j and s > 1:
                check(v+vals[j-1, s-1] >= vals[j-1, s]+vals[j, s-1], 'supermodular')
    seen = T[x]
    agg = mass(w, seen)
    orig = agg
    for j in range(1, q):
        v = vals[j, K-j]
        shell = (B[j+1]-B[j])-T[x]
        forced = shell & R[K-j]
        check(not (seen & forced) and mass(w, forced) <= v <= mass(w, shell), 'pin sandwich')
        seen |= forced
        if j < q-1:
            old, _ = cut(A, x, w, B[j], R[q-j], brute)
            check(v >= old, 'old pins')
            orig += old
        agg += v
    check(orig <= agg <= sum(w)-w[x]-mass(w, A[x]), 'tower budget')
    if point:
        check(agg == mass(w, seen), 'point prices')
    return seen


def ring(q, m):
    h = 2*q+1
    rows = []
    for x in range(h*m):
        i, u = divmod(x, h)
        rows.append({((i+1) % m)*h if u+s == h else i*h+(u+s) % h for s in (1, 2)})
    return graph(rows)


def sub(G, A):
    n = len(A)
    return graph({i*n+y for y in row} | {j*n+y for j in O for y in range(n)}
                 for i, O in enumerate(G) for row in A)


def rings(q):
    for m in (2, 3):
        A = ring(q, m)
        n = len(A)
        for G in (A, trans(A)):
            check(all(len(r) == 2 for r in G), 'regular ring')
            check(all(x not in balls(G, x, q)[q] for x in range(n)), 'girth')
            check(excess(G, q, [1]*n) == (2*m, m, n*(n-2*q)+(q-1)*m, 2*n), 'ring data')
        if m == 2:
            t = q+1
            X = sub(circ(t, (1,)), A)
            # Sample a full copy, including both connector and interior roots.
            T = trans(X)
            for i in range(n):
                kap, U = cut(X, i, [1]*len(X), frozenset(), T[i])
                k0, U0 = cut(A, i, [1]*n, frozenset(), trans(A)[i])
                check((kap, U) == (n+k0, U0) and i not in balls(X, i, q)[q], 'substitution cuts')
            if q <= 5:
                D, L, C, E = excess(X, q, [1]*len(X))
                check((D, L, C, E) == (t*2*m, t*m, t*(n*(n-2*q)+(q-1)*m),
                                       t*n*(n+2)), 'dense ring data')


def family_a(q, K):
    L = 3*q
    b, c = K*L, 4*L
    n = (q-1)*b+c
    V = range(n)
    H = {h for h in range(12*L+1, b) if (-h) % L != 1}
    targets = {n-h for h in H}
    check(len(H) == b-12*L-K+11 and q*(L+1+len(H))+1 > n, 'A fan size')
    # Exact reach sets from 0 in the translation-invariant part.
    reach = {0}
    steps = tuple(range(1, L+1))+(b,)
    for r in range(1, q+3):
        check(reach.isdisjoint(targets), 'A fan returns')
        reach = {(u+s) % n for u in reach for s in steps}
        check(0 not in reach, 'A base returns')
    check((q-1)*b < n and len({(i+b) % n for i in V}) == n, 'A permutation')
    # Check actual incidences without constructing a dense adjacency matrix.
    law = [int(i % L == 1) for i in V]
    indeg, incoming = [0]*n, [0]*n
    rows = []
    w = [1+(i*i+5*i) % 13 for i in V]
    for i in V:
        O = [(i+s) % n for s in steps]
        if i == 1:
            O.remove(5)
        if i in targets:
            O.append(0)
        check(len(set(O)) == len(O) and (i+1) % n in O, 'A unit cycle')
        for y in O:
            incoming[y] += law[i]
            indeg[y] += 1
        rows.append(mass(w, O))
        check(mass(law, O) == 1+law[i], 'A outgoing price')
    check(all(incoming[i] == 1+law[i]-int(i == 5) for i in V), 'A old and extended obstruction')
    check(max(indeg) == L+1+len(H) and min(indeg) == L and 0 not in targets, 'A irregular')
    check(all((i-L) % n not in targets or (i+1) % n != 0 for i in V), 'A predecessor witness')
    # Each gap has two potential witnesses even before the one extra
    # target is accounted for. Short gaps use opposite incidences.
    check(all(1 <= j-1 <= L and j-1 != 4 for j in (2, 3)), 'A short gaps')
    for j in range(4, n//2+1):
        check(sum((i-j) % n not in steps for i in (1, 2, 3)) >= 2, 'A long gaps')
    check(L >= 6 and L-1 in steps and L-1 != 4 and L+1 not in steps
          and L+1 not in H, 'A gap witnesses')
    # Evaluate the circular identity from degrees and exact incoming weights.
    total = sum(w)
    inn = [sum(w[(i-s) % n] for s in steps) for i in V]
    inn[0] += mass(w, targets)
    inn[5] -= w[1]
    scores = [w[i]+q*rows[i] for i in V]
    rhs = 0
    for i in V:
        indices = [(i+j*b) % n for j in range(q-1)]
        rem = total-w[i]-inn[i]-mass(rows, indices)
        if rem < 0:
            raise AssertionError('negative circular residual')
        rhs += 2*w[i]*(q*rem+scores[i]+mass(scores, indices))
        rhs += sum((w[i]-w[j])**2 for j in indices[1:])
    check(rhs == 2*q*total*total, 'A square identity')
    if q > 2:
        # Place the A family on equal intervals. Integrate the jump at n/q
        # by the triangular difference distribution of two unit phases.
        def kept(h):
            z = F(n, q)-h
            return (max(z+1, 0)**2-2*max(z, 0)**2+max(z-1, 0)**2)/F(2)
        overlap = (n*sum(kept(t) for t in steps)+sum(kept(t) for t in H)-kept(4))/(n*n)
        mean = F(sum(indeg), n*n)
        extent, floor = F(2*b+1, 2*n), F(L, n)
        check(mean > overlap and extent+mean+(q-2)*floor <= 1 and
              mean+F(1, q)-2*overlap <= (2*q+1)*(F(1, q)-floor),
              'irregular step stability')
    counts['A vertices'] += n


def family_b(q, k):
    h = q+2
    layers = [tuple(range(4*k))]+[tuple(range((i+3)*k, (i+4)*k)) for i in range(1, h)]
    n = (q+5)*k
    V = range(n)
    rows = [set() for _ in V]
    atom = [1 if i < 4*k else 4 for i in V]
    idx = {}
    for i, part in enumerate(layers):
        for a, x in enumerate(part):
            idx[x] = i
            for b, y in enumerate(layers[(i+1) % h]):
                if i == 0:
                    omit = (a//4+a % 4) % k == b
                elif i == h-1:
                    omit = b//4 == a
                else:
                    omit = a == b
                if not omit:
                    rows[x].add(y)
    cycle = tuple(4*i for i in range(1, k))
    for u, v in zip(cycle, cycle[1:]+cycle[:1]):
        rows[u].add(v)
    A = graph(rows)
    T = trans(A)
    check(set(cycle) <= A[layers[-1][0]] and len(image(A, layers[0])) < 4*k, 'B matching obstruction')
    check(len(T[4*k]) == len(A[layers[-1][0]]) == 4*(k-1) and
          1+q*len(T[4*k]) > n and len(A[4*k]) < len(T[4*k]), 'B irregular')
    for layer in layers:
        check(len({(A[x]-set(layer), T[x]-set(layer)) for x in layer}) == len(layer), 'B signatures')
    cols = [0]*n
    for x in V:
        B, R = balls(A, x, h), balls(T, x, h)
        check(x not in B[h-1] and len(B[h] | image(A, B[h])) == n, 'B strong and girth')
        check(mass(atom, A[x]) == mass(atom, T[x]) == 4*(k-1)+int(x in cycle), 'B old obstruction')
        seen = set(T[x])
        for i in range(2, q+1):
            seen |= (B[i]-B[i-1]) & R[h-i]
            check(set(layers[(idx[x]+i) % h]) <= (B[i]-B[i-1]) & R[h-i], 'B middle layers')
        for y in seen:
            cols[y] += atom[x]
        if x in (0, 4, 4*k, n-1):
            check(tower(A, q, x, atom) == seen, 'B flow test')
    check(all(cols[y] > (q-1)*mass(atom, T[y]) for y in V), 'B strict columns')
    # Exhaust all pairs by module closure using bitsets.
    full = (1 << n)-1
    masks = [[sum(1 << y for y in row) for row in G] for G in (A, T)]
    for i, j in combinations(V, 2):
        used, new = 1 << i, 1 << j
        while new and used != full:
            bit = new & -new
            z = bit.bit_length()-1
            used |= bit
            new = (new | (masks[0][i] ^ masks[0][z]) | (masks[1][i] ^ masks[1][z])) & ~used
        if used != full:
            raise AssertionError(('module', i, j))
    counts['B pairs closed'] += n*(n-1)//2


def convolution(u, v):
    n = len(u)
    return [sum(a*v[(i-j) % n] for j, a in enumerate(u) if a) for i in range(n)]


def cell_power(q, n, j):
    # Conditional expectation of the j-th path operator on equal cells.
    if not j:
        return [1]+[0]*(n-1)
    row = []
    for d in range(n):
        u = 0
        for base in (d, d+n):
            for t in range(j+1):
                for i, c in ((-1, 1), (0, -2), (1, 1)):
                    u += (-1)**t*comb(j, t)*c*max(0, q*(base+i)-n*t)**(j+1)
        row.append(F(n*u, (q*n)**(j+1)*factorial(j+1)))
    check(min(row) >= 0 and sum(row) == F(1, q**j), 'spline cells')
    return row


def mixed(q):
    n = q+1
    G = [cell_power(q, n, i) for i in range(q)]
    # K is the unit forward cycle step kernel. Cyclic words containing K
    # are evaluated via their runs between K's. Use a marked K and k/r.
    moves = [[row[-1]/F(n)]+[v/F(n) for v in row[:-1]] for row in G]
    cache = {(): G[0]}

    def word(gaps):
        key = tuple(sorted(gaps))
        if key not in cache:
            cache[key] = convolution(word(key[:-1]), moves[key[-1]])
        return cache[key]

    for k in range(2, q+1):
        by = [F(0)]*(k+1)
        for bits in product((0, 1), repeat=k-1):
            slots = [0]+[i+1 for i, b in enumerate(bits) if b]+[k]
            gaps = tuple(b-a-1 for a, b in zip(slots, slots[1:]))
            r = len(gaps)
            by[r] += F(k*n, r)*word(gaps)[0]
        coeff = [sum((-1)**(j-r)*comb(k-r, j-r)*by[r] for r in range(j+1))
                 for j in range(k+1)]
        first = k*n*moves[k-1][0]
        second = F(k*n, 2)*sum(convolution(moves[i], moves[k-2-i])[0] for i in range(k-1))
        check(coeff[1] == first and coeff[2] == second-(k-1)*first, 'continuum variations')
        check(sum(coeff) == by[k] == 0 and min(by) >= 0, 'continuum endpoints')
        t = F(2, 5)
        check(sum(z*t**i for i, z in enumerate(coeff)) ==
              sum(z*t**i*(1-t)**(k-i) for i, z in enumerate(by)), 'continuum interpolation')
    check(by[1] > 0, 'strict tangent')


def finite_cones(q):
    n, d = 2*q+1, 2
    old = circ(n, (1, 2))
    swap = [1, 0]+list(range(2, n))
    moved = graph({swap[j] for j in old[swap[i]]} for i in range(n))
    # Common units 1/3. Some surviving old arcs are partially deleted.
    B = [[3*e for e in row] for row in matrix(old)]
    W = [[(2+(i+j) % 2)*e for j, e in enumerate(row)] for i, row in enumerate(matrix(moved))]
    D = [[max(0, b-w) for b, w in zip(u, v)] for u, v in zip(B, W)]
    A = [[max(0, w-b) for b, w in zip(u, v)] for u, v in zip(B, W)]
    E = add(A, D, -1)
    powers, live = [eye(n)], eye(n)
    terms = [eye(n)]
    for j in range(1, q):
        powers.append(mm(powers[-1], B))
        live = mm(live, W)
        terms = [add(mm(terms[r], B) if r < j else [[0]*n for _ in B],
                     mm(terms[r-1], D) if r else [[0]*n for _ in B]) for r in range(j+1)]
        for x in range(n):
            for y in range(n):
                if not A[x][y]:
                    continue
                z = [T[y][x] for T in terms]
                check(live[y][x] == sum((-1)**r*c for r, c in enumerate(z)) == 0, 'forced paths')
                pair = z[2] if j >= 2 else 0
                check(F(2*pair, j) <= z[1]-z[0] <= pair, 'quadratic cone')
                coeff = sum((-1)**r*comb(j, r)*comb(n-((y-x) % n)-r*d-1, j-1)
                            for r in range(j+1) if n-((y-x) % n)-r*d >= j)
                check(z[0] == 3**j*coeff, 'composition cone')
        k = j+1
        p = [eye(n)]
        for _ in range(k):
            nxt = [mm(u, B) for u in p]+[[[0]*n for _ in B]]
            for i, u in enumerate(p):
                nxt[i+1] = add(nxt[i+1], mm(u, E))
            p = nxt
        second = sum(tr(mm(mm(mm(E, powers[i]), E), powers[j-1-i])) for i in range(j))
        check(tr(p[1]) == k*tr(mm(A, powers[j])) and 2*tr(p[2]) == k*second
              and sum(map(tr, p)) == 0, 'finite variations')


def spectral(q):
    # Unequal incoming columns, constant outgoing degrees.
    n = 2*q+3
    A = list(circ(n, (1, 2)))
    A[0] = frozenset((1, 3))
    check(all(i not in balls(A, i, q)[q] for i in range(n)), 'girth')
    P = [[F(t, 2) for t in row] for row in matrix(A)]
    R = eye(n)
    X = [[0]*n for _ in A]
    for m in range(1, q):
        R = mm(R, P)
        X = add(X, R, (-1)**m*m)
        for y in range(n):
            B = balls(A, y, q-m)[q-m]
            col = [u[y] for u in X]
            h = F(sum(col), n)
            s = F(len(B), n)
            check(s < 1 and all(col[i] == 0 for i in B), 'forced zero columns')
            residual = sum((col[i]-(0 if i in B else h/(1-s)))**2 for i in range(n))
            check(sum((v-h)**2 for v in col) == n*s*h*h/(1-s)+residual, 'Gram residual')


def two_bands(q):
    # Exact integration on all equal-slot rectangles, including both jumps.
    a = F(1, q)
    m = q*(3*q+2)+1
    d = (m-1)//q
    b = F(1, m)
    check(q*b < a, 'two bands')
    # At slot difference i, P(old arc) = area of u-v in (i-ma,i).
    def cdf(z):
        return (max(z+1, 0)**2-2*max(z, 0)**2+max(z-1, 0)**2)/F(2)
    old = [sum(cdf(i+j)-cdf(i+j-m*a) for j in (0, m)) for i in range(m)]
    check(sum(old) == m*a and old[0] == F(1, 2) and
          all(v == int(i <= d) for i, v in enumerate(old) if i not in (0, d, d+1)), 'jump areas')
    distance = sum(abs(v-int(1 <= i <= d)) for i, v in enumerate(old))/m
    check(distance == (1-a+a*a)/m, 'step distance')
    if q > 2:
        extent = F(2*d+1, 2*m)
        degree = F(d, m)
        check((q-1)*(d+1) <= m and extent+(q-1)*degree <= 1
              and distance <= (2*q+1)*(a-degree), 'quantitative stability')
    # Children are a cycle of q+1 cells. Test row error at several phases.
    for u in (F(0), a/2, a, (1+a)/2, 1-a/2):
        inner = (F(1, q+1)-(1-u))/m
        outer = (1-u-a)/m
        check(inner+outer == (F(1, q+1)-a)/m, 'band substitution')
    # Reference shells of the unperturbed circle.
    for j in range(1, q):
        check(j*a+(q-j)*a == 1, 'reference shells')
    # Piecewise linear phase with extra turns, using rational slope integrals.
    eta = a/8
    delta = eta*a
    rows = [(0, delta, 1/delta), (delta, a, a/(a-delta))]
    check(sum((r-l)*s for l, r, s in rows) == 1+a, 'phase lift')
    # Loss area if a reparametrized circle makes one extra turn per sector.
    ff = delta**2*(1-a)**2/2
    fs = delta*(a-delta)*(1-a)
    check(2*q*(ff+fs) == 2*delta*(1-a)-q*delta**2*(1-a*a), 'phase loss')


def solve(B, rhs):
    n = len(rhs)
    A = [list(map(F, row))+[F(rhs[i])] for i, row in enumerate(B)]
    for j in range(n):
        k = next((k for k in range(j, n) if A[k][j]), None)
        if k is None:
            return None
        A[j], A[k] = A[k], A[j]
        A[j] = [t/A[j][j] for t in A[j]]
        for k in range(n):
            if k != j and A[k][j]:
                A[k] = [u-A[k][j]*v for u, v in zip(A[k], A[j])]
    return [r[-1] for r in A]


def vc_and_equality(q):
    # A strict violation has an invertible equalized induced subgame.
    # Enumerate every labelled orientation through order four.
    for n in range(1, 5):
        V = range(n)
        pairs = list(combinations(V, 2))
        for code in product(range(3), repeat=len(pairs)):
            rows = [set() for _ in V]
            for (i, j), e in zip(pairs, code):
                if e == 1:
                    rows[i].add(j)
                if e == 2:
                    rows[j].add(i)
            if any(i in balls(rows, i, q)[q] for i in V):
                continue
            if any(len({(i in row, j in row) for row in rows}) == 4 for i, j in pairs):
                continue
            M = [[int(i == j)+q*int(j in rows[i]) for j in V] for i in V]
            sol = solve(M, [1]*n)
            if min(sol) > 0 and sum(sol) <= 1:
                check(sum(sol) == 1 and (n == 1 or
                      (n == q+1 and all(len(r) == 1 for r in rows))), 'VC equality')
            u = solve(matrix(rows), [1]*n)
            check(u is None or min(u) <= 0 or sum(u) >= q+1, 'VC equalizers')
    n = 2*q+1
    A = circ(n, (1, 2))
    M = [[int(i == j)+q*int(j in A[i]) for j in range(n)] for i in range(n)]
    check(solve(M, [1]*n) == [F(1, n)]*n, 'interval equality')
    check(all(tower(A, q, i, [1]*n) | A[i] | {i} == set(range(n))
              for i in range(n)), 'tight return cover')


def multi_cones(q):
    # Reorder a tight interval. Track separate positions marked as new.
    n = q+1
    A = circ(n, (1,))
    perm = list(reversed(range(n)))
    U = graph({perm[j] for j in A[perm[i]]} for i in range(n))
    # The reversed cycle has many new positions. Use a second, partly
    # overlapping cycle to include surviving old factors.
    for changed in (U, graph({(j+1) % n} if j not in (0, 1, n-1) else
                              {2 if j == 0 else 0 if j == 1 else 1} for j in range(n))):
        new = graph(row-A[i] for i, row in enumerate(changed))
        lost = graph(row-changed[i] for i, row in enumerate(A))
        for k in range(2, q+1):
            for bits in product((0, 1), repeat=k-1):
                if not any(bits):
                    continue
                word = (1,)+bits
                for x in range(n):
                    v, holes = x, 0
                    for mark in word:
                        S = new if mark else A
                        if not S[v]:
                            v = None
                            break
                        if not mark:
                            holes += int(bool(lost[v]))
                        v = next(iter(S[v]))
                    if v == x:
                        check(holes > 0, 'multi-addition return')


def band_controls(q):
    a = F(1, q)
    eta = a/5
    s = eta/128
    # Local slab bound and the two possible types of step on its example.
    width = a/F(3*q)
    c = width/(q-1)
    length = width+c
    check((q-1)*(a+2*width) < 1 and (q-1)*c == width and c == a*length,
          'slab scale')
    for x in (F(0), c/2, c, width, width+c/2, length):
        check(min(x, c)+max(F(0), length-x-width) == c, 'slab scores')
    for alpha in (a, (a+F(1, 2))/2, F(1, 2)):
        loss = F(0)
        h = alpha*width/(1-(1-alpha)**(q-1))
        for _ in range(q-1):
            loss = h+(1-alpha)*loss
        check(loss == width and h >= c, 'slab recursion')
    # Exact reversal of the rectangle [0,s) x [s,2s) in W_q.
    check(2*s < a-eta and s*s < eta*eta/1024 and (q-1)*a < 1,
          'reversal and terminal strip')
    step = [a-s, a+s, a]
    check(dot([s, s, 1-2*s], step) == a and min(step) == a-s, 'reversal scores')
    # Three possible lifted region transitions near each exchanged pair.
    # A negative edge is confined to the inverted pair. In the new order
    # all retained positive steps and all negative steps go forward.
    order = (1, 0, 2)
    check(all(order[i] < order[j] for i, j in ((1, 0), (1, 2), (0, 2))),
          'reversal order')
    # Check the thresholds for the signed two-band disjunction.
    b = a/F(2*q+1)
    for k in range(2, q+1):
        check(-k*b > -1 and k*(a+b) < 2 and
              (k == q or k*(a+b) < 1) and (k-1)*b < a-b and
              1-(k-1)*(a+b) >= a-(q-1)*b, 'winding split')
    # The band-control inequality on each prefix of a rational grid.
    # Integrate the boundary triangle by section lengths for r steps.
    for r in range(1, 9):
        w = b/r
        cross = sum(w*(b-i*w)-w*w/2 for i in range(r))
        check(cross == b*b/2, 'backward capacity')
    # Controls for the sharp first-order profile and the perforated band.
    if q > 2:
        j = q-1
        for den in (2, 5, 11):
            u = a/den
            t = 1-a-u
            num = sum((-1)**i*comb(j, i)*max(F(0), t-i*a)**(j-1)
                      for i in range(j+1))
            check(num == u**(j-1), 'vanishing cone order')
        # Every surviving subset larger than half meets every reflection.
        for n in range(1, 7):
            big = [z for z in range(1 << n) if 2*z.bit_count() > n]
            for mask in big:
                rev = int(format(mask, '0%db' % n)[::-1], 2)
                check(all(rev & p for p in big), 'reflected terminal subsets')


def rank_check(q):
    # Attaining the tail recurrence algebraically and testing raw masses
    # on a finite type graph. No maximizer is assumed to exist here.
    a = F(1, q)
    for n in range(1, 2*q+3):
        weights = [q**(n-i) for i in range(1, n+1)]
        tot = sum(weights)
        val = max(a*w-(1-a)*sum(weights[i+1:]) for i, w in enumerate(weights))
        check(val/tot == 1/sum(a**(-i) for i in range(1, n+1)), 'rank recurrence')
    A = circ(q+1, (1,))
    for w in ([1]*(q+1), list(range(1, q+2))):
        lower = min(mass(w, O) for O in A)
        check(a-F(lower, sum(w)) >= 1/sum(a**(-i) for i in range(1, len(w)+1)),
              'rank finite types')
    for n in (q+1, 2*q+1):
        X = circ(n, (1,))
        T = trans(X)
        check(all(max(int(y in X[i]) for i in T[y]) == 1 and
                  all(y not in X[i] for i in range(n) if i not in T[y]) for y in range(n)),
              'support cores')


def main():
    for q in range(2, 9):
        finite_cones(q)
        multi_cones(q)
        band_controls(q)
        rank_check(q)
        mixed(q)
        two_bands(q)
        spectral(q)
        vc_and_equality(q)
        rings(q)
        for K in (24*q+10, 24*q+13):
            family_a(q, K)
        for k in (q+9, q+12):
            family_b(q, k)
        for t in (q+1, q+2, q+3):
            A = circ(t, (1,))
            for x in range(t):
                w = [i+1 for i in range(t)]
                tower(A, q, x, w, t <= 7)
                for y in range(t):
                    tower(A, q, x, [int(i == y) for i in range(t)], False, True)
            excess(A, q, w, t <= 7)
        print('q', q, 'passed')
    for key, value in sorted(counts.items()):
        print(key, value)
    print('PASS')


if __name__ == '__main__':
    main()
