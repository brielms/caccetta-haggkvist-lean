#!/usr/bin/env python3
"""Pillar 70. Exact finite checks without external dependencies."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True) if a and b), F(0))


def tr(a):
    return list(map(list, zip(*a, strict=True)))


def mv(a, x):
    return [dot(row, x) for row in a]


def mul(a, b):
    bt = tr(b)
    return [[dot(r, c) for c in bt] for r in a]


def lp(a, b, c):
    """Max c.x subject to Ax <= b, x >= 0. Exact two-phase dictionary.

    The returned primal and dual are checked from scratch. Only bounded,
    feasible problems are used here. The extra variable is a common phase-I
    relaxation. Bland ordering uses permanent labels.
    """
    m, n = len(b), len(c)
    assert len(a) == m and all(len(r) == n for r in a)
    art = m+n
    base, free = list(range(n, art)), list(range(n))+[art]
    tab = [list(r)+[-1, h] for r, h in zip(a, b, strict=True)]
    tab += [[-v for v in c]+[0, 0], [0]*n+[1, 0]]
    den = 1

    def pivot(i, j):
        nonlocal den
        pivot_row = tab[i]
        p = pivot_row[j]
        sg = 1 if p > 0 else -1
        assert p
        for k, row in enumerate(tab):
            if k != i:
                z = row[j]
                if z or abs(p) != den:
                    tab[k] = [(x*p-z*y)//(sg*den)
                              for x, y in zip(row, pivot_row, strict=True)]
                tab[k][j] = -sg*z
        tab[i] = [sg*x for x in pivot_row]
        tab[i][j] = sg*den
        den = abs(p)
        base[i], free[j] = free[j], base[i]

    def optimize(obj):
        while True:
            j = min((h for h, v in enumerate(free) if v != art and tab[obj][h] < 0),
                    key=free.__getitem__, default=None)
            if j is None:
                return
            i = None
            for k in range(m):
                if tab[k][j] <= 0:
                    continue
                if i is None or (tab[k][-1]*tab[i][j], base[k]) < (
                        tab[i][-1]*tab[k][j], base[i]):
                    i = k
            assert i is not None
            pivot(i, j)

    if min(b) < 0:
        pivot(b.index(min(b)), n)
        optimize(-1)
        assert tab[-1][-1] == 0
        if art in base:
            i = base.index(art)
            pivot(i, next(j for j in range(n+1) if tab[i][j]))
    optimize(-2)
    x, y = [F(0)]*n, [F(0)]*m
    for k, v in enumerate(base):
        if v < n:
            x[v] = F(tab[k][-1], den)
    for j, v in enumerate(free):
        if n <= v < art:
            y[v-n] = F(tab[-2][j], den)
    assert min(x+y) >= 0
    assert all(z <= h for z, h in zip(mv(a, x), b, strict=True))
    assert all(z >= h for z, h in zip(mv(tr(a), y), c, strict=True))
    assert dot(x, c) == dot(y, b) == F(tab[-2][-1], den)
    return dot(x, c), x, y


def rev(g):
    a = [set() for _ in g]
    for i, row in enumerate(g):
        for j in row:
            a[j].add(i)
    return a


def interval(q, d=1):
    n = q*d+1
    return [{(i+h) % n for h in range(1, d+1)} for i in range(n)]


def sub(g, children):
    cells, k = [], 0
    for h in children:
        cells.append(set(range(k, k+len(h))))
        k += len(h)
    rows = []
    for i, h in enumerate(children):
        outside = set().union(*(cells[j] for j in g[i]))
        rows.extend(outside | {min(cells[i])+j for j in row} for row in h)
    return rows


def mat(g, q, centered=True):
    return [[int(i == j)+q*(j in row)-int(centered) for j in range(len(g))]
            for i, row in enumerate(g)]


def game(g, q):
    n = len(g)
    s, u, w = lp(tr(mat(g, q, False)), [1]*n, [1]*n)
    return 1/s, [x/s for x in u], [x/s for x in w]


def shore(g, q, S, B):
    """Return eta, degree optimum, row law, dual prices and slack vector."""
    n, k = len(g), len(S)
    S = sorted(S)
    assert k and k < n and not set(S) & B
    assert all(g[i] <= set(S) | B for i in S)
    N = mat(g, q)
    a = [[N[i][j] for i in S] for j in S]+[[1]*k, [-1]*k]
    val, u, y = lp(a, [0]*k+[1, -1], [-len(g[i]) for i in S])
    p, prices = [F(0)]*n, [F(0)]*n
    for j, v, h in zip(S, u, y[:k], strict=True):
        p[j], prices[j] = v, h
    costs = [len(g[i])+dot(N[i], prices) for i in S]
    assert min(costs) == -val == sum(p[i]*len(g[i]) for i in S)
    load = mv(tr(N), p)
    assert sum(p) == 1 and max(load[i] for i in S) <= 0
    assert all(load[i]*prices[i] == 0 for i in S)
    eta = k-1+q*len(B)+q*val
    slack = [(-load[i] if i in S else q-1-load[i] if i in B else F(0))
             for i in range(n)]
    assert min(slack) >= 0 and sum(slack) == eta
    return eta, -val, p, prices, slack


def deletion(g, q, i):
    return shore(g, q, set(range(len(g)))-{i}, {i})


def profile(g, q):
    return [deletion(g, q, i)[0] for i in range(len(g))]


def show(v):
    return ' '.join(map(str, v))


SEED = [{1, 3, 5, 6}, {2, 3, 6, 7, 8}, {0, 5, 7}, {2, 4, 5},
        {0, 1, 2, 7, 8}, {1, 4, 6}, {2, 3, 4, 7}, {0, 3, 5, 8}, {0, 2, 3, 5, 6}]


def packet(k):
    g = [s.copy() for s in SEED]
    for _ in range(k):
        a, b = len(g), len(g)+1
        g.extend([{b}, set()])
        for i in range(a):
            positive = (i not in (5, 7)) if i < 9 else (i % 2 == 1)
            if positive:
                g[i].add(a)
                g[b].add(i)
            else:
                g[i].add(b)
                g[a].add(i)
    return g


def ext(q, d):
    g = interval(q, d)
    g[0].add(len(g))
    return g+[set(range(1, d+2))]


def p56(q):
    g = interval(q)
    a = q+1
    g[q].add(a)
    return g+[{a+1, 0, 1}, {0, 1}]


def p60(q, d):
    g = sub(interval(q), [interval(q, d)]+[[set()]]*q)
    g[0].add(len(g))
    return g+[{q*d+1, q*d+2}]


def p22(q, chain=False):
    m = q+1
    g = sub(interval(q), [interval(q) for _ in range(m)])
    if chain:
        g[0].add(m*m)
        return g+[{m*m+j+1, m+1} for j in range(q-2)]+[
            {i for i in range(m*m) if i % m}]
    for i in range(m):
        g[((i-1) % m)*m].add(m*m+i)
    return g+[g[i*m]-{m*m+((i+1) % m)} for i in range(m)]


def balanced(q, t):
    s = q*t+1
    g = sub(interval(q, 3), [interval(q, t) for _ in range(3*q)]+[[set()]])
    for i in range(3*q):
        a, b = i*s, ((i+2) % (3*q))*s
        g[a].remove(b)
        g[b].add(a)
    return g


def structure(g, q, *, prime=True, sharp=False, irregular=True):
    n = len(g)
    h = rev(g)
    assert all(i not in g[i] and not g[i] & h[i] for i in range(n))
    if irregular:
        assert all(len(set(map(len, a))) > 1 for a in (g, h))
        assert any(len(g[i]) != len(h[i]) for i in range(n))
    D = 0
    for i in range(n):
        dist = {i: 0}
        todo = [i]
        for j in todo:
            for v in g[j]:
                if v not in dist:
                    dist[v] = dist[j]+1
                    todo.append(v)
        assert len(dist) == n and min(dist[j] for j in h[i]) >= q
        D = max(D, max(dist.values()))
    if sharp:
        assert D == q
        for a in (g, h):
            assert not any(s <= t for i, s in enumerate(a)
                           for j, t in enumerate(a) if i != j)
    if prime:
        out, inc = ([sum(1 << j for j in s) for s in a] for a in (g, h))
        full = (1 << n)-1
        for i, j in combinations(range(n), 2):
            todo = 1 << j
            seen = todo | (1 << i)
            while todo and seen != full:
                bit = todo & -todo
                k = bit.bit_length()-1
                new = ((out[k] ^ out[i]) | (inc[k] ^ inc[i])) & ~seen
                todo = (todo ^ bit) | new
                seen |= new
            assert seen == full


def check_packets():
    assert is_prime_small(SEED)
    a = [1, 7, 3, 3, 15, 23, 9, 17, 7]
    u = [[0, 1, 1, 0, 5, 7, 3, 5, 3], [0, 5, 1, 3, 3, 7, 1, 5, 0]]
    y = [[0, 84, 44, 0, 384, 548, 234, 406, 200],
         [0, 348, 68, 200, 248, 556, 98, 382, 0]]
    expect = ['23/25 1 11/25 1 19/9 7/3 13/9 17/9 31/25',
              '19/25 7/5 1 27/25 5/3 19/9 11/9 39/25 1']
    for i in range(9):
        for b in (True, False):
            assert any((i in SEED[j]) != ((j not in (5, 7)) == b)
                       for j in range(9) if j != i)
    for k in range(13):
        g = packet(k)
        structure(g, 2, sharp=True)
        n = len(g)
        assert sum(map(len, g)) == n*(n-1)//2
        for side, h in enumerate([g, rev(g)]):
            N = mat(h, 2)
            w = a+[5, 5]*k
            assert min(w[1:]) > w[0] and sum(w) == 85+10*k
            assert mv(N, w) == mv(tr(N), w) == [0]*n
            j, t = [(3, 3), (8, 7)][side]
            law = u[side]+[1, 1]*k
            res = mv(tr(N), law)
            assert res == [t*(i == 0)-(i == j) for i in range(n)]
            eta, value, p, _, _ = deletion(h, 2, 0)
            assert p == [F(x, sum(law)) for x in law]
            assert eta == 1-F(t-1, sum(law)) and value == (n-eta)/2
            if k <= 3:
                v = profile(h, 2)
                if not k:
                    assert show(v) == expect[side]
                    assert dot(w, v)/sum(w) == F([34057, 30347][side], 19125)
                    assert mv(N, [25+z for z in y[side]])[1:] == [t-1]*8
                print('packet', k, side, show(v))
    # Enumerate every reversal of a single directed triangle of the seed.
    changes = Counter()
    for i, j, k in combinations(range(9), 3):
        K = {i, j, k}
        if not all(len(SEED[t] & K) == 1 for t in K):
            continue
        g = [r.copy() for r in SEED]
        for t in K:
            g[t] ^= K-{t}
        changes['tried'] += 1
        v, p, w = game(g, 2)
        assert v == 1 and p == w
        if min(w) == 0:
            continue
        changes['positive'] += 1
        if not is_prime_small(g):
            continue
        changes['prime'] += 1
        structure(g, 2, sharp=True)
        roots = [i for i in range(9) if w[i] == min(w)]
        losses = [deletion(h, 2, i)[0] for h in (g, rev(g)) for i in roots]
        assert max(losses) <= 1
        changes['fail'] += int(max(losses) < 1)
    assert changes == Counter(tried=27, positive=5, prime=5, fail=1)
    print('triangle reversals', dict(changes))
    counts = Counter()
    for signs in product((-1, 1), repeat=9):
        t = dot(a, signs)
        if t <= 0:
            continue
        counts['positive'] += 1
        g = [s.copy() for s in SEED]+[{10}, set()]
        for i, sign in enumerate(signs):
            g[i].add(9+(sign < 0))
            g[9+(sign > 0)].add(i)
        w = normalize(a+[t, t])
        assert mv(mat(g, 2), w) == [0]*11
        if not is_prime_small(g):
            continue
        structure(g, 2, sharp=True)
        counts['prime'] += 1
        counts['tied'] += int(t == 1)
        roots = [i for i, x in enumerate(w) if x == min(w)]
        values = [profile(h, 2) for h in (g, rev(g))]
        assert all(dot(w, x) >= 1 for x in values)
        assert all(x[i] <= 1 for x in values for i in roots)
        counts['fail'] += int(all(x[i] < 1 for x in values for i in roots))
    assert counts == Counter(positive=256, prime=255, tied=13, fail=242)
    print('all signs on first added pair', dict(counts))


def is_prime_small(g):
    n = len(g)
    h = rev(g)
    for cut in range(1, (1 << n)-1):
        X = {i for i in range(n) if cut >> i & 1}
        if len(X) > 1 and all(len(s & X) in (0, len(X)) for j in range(n)
                              if j not in X for s in (g[j], h[j])):
            return False
    return True


def coordinate_min(g, q, i, j):
    # Remove i. Minimize just the mass at j, not the degree.
    if i == j:
        return F(0)
    N = mat(g, q)
    S = sorted(set(range(len(g)))-{i})
    k = len(S)
    a = [[N[u][v] for u in S] for v in S]+[[1]*k, [-1]*k]
    return -lp(a, [0]*k+[1, -1], [-int(u == j) for u in S])[0]


def check_models():
    total = 0
    for q in range(2, 9):
        g = p56(q)
        structure(g, q)
        assert game(g, q)[0] == 1
        assert profile(g, q) == [q+1-F(2*q, q+1)]+[q+1]*q+[q+F(1, q+1)]*2
        total += len(g)
        r = [F(0)]
        for _ in range(q):
            r.append((1-r[-1])/q)
        for d in range(1, 4):
            U = interval(q, d)
            l = len(U)
            structure(U, q, sharp=True, irregular=False)
            assert deletion(U, q, 0)[:2] == (q-1, d)
            core = sub(interval(q), [U]+[[set()]]*q)
            assert game(core, q)[0] == 1
            k = sum(r[1:q-1])
            assert profile(core, q) == [q-1]*l+[q-1+q*d*k]+[q-1+q*d]*(q-1)
            h = p60(q, d)
            structure(h, q)
            assert game(h, q)[0] == 1
            eta = profile(h, q)
            total += len(h)+len(core)+1
            costs = [coordinate_min(U, q, i, 0) for i in range(l)]
            assert eta[:l] == [q-F(q, q+1)*c for c in costs]
            assert eta[l] == q+q*d*k+q*(d-1)*r[q-1]
            assert eta[l+1:-1] == [q+q*d]*(q-1)
            assert eta[-1] == q-F(q, l*(q+1))
            if d >= 2:
                g = ext(q, d)
                structure(g, q)
                assert game(g, q)[0] == 1
                for i in range(l):
                    e, _, p, _, _ = deletion(U, q, i)
                    assert e == q-1 and q*p[0] <= 1
                    load = mv(tr(mat(g, q)), p+[0])
                    assert load[i] > 0 and load[(i+d) % l] < 0
                    assert sum(load[:l]) == 0 and load[-1] <= 0
                assert gcd(l, d) == 1
                v = profile(g, q)
                total += len(v)
                assert v[-1] == q-F(q, l)
                assert all(v[i] == q-q*costs[i] for i in range(l) if i != 1)
                constraints = tr(mat(U, q))
                constraints[1] = [q*int(j == 0)+int(j == 1)-1 for j in range(l)]
                optimum = lp(constraints+[[1]*l, [-1]*l], [0]*l+[1, -1],
                             [-int(j in (0, 1)) for j in range(l)])[0]
                assert v[1] == q+q*optimum
                if q == 5 and d == 2:
                    print('extended interval', q, d, show(v))
    print('interval, substitution, extension, 56 and 60 profiles', total)
    for q in range(2, 9):
        for k in (3, 4):
            for exits in combinations(range(1, 5), k):
                g = ext(q, 2)
                g[-1] = set(exits)
                structure(g, q)
                v, p, w = game(g, q)
                assert v == 1 and p[-1] == w[-1] == 0
                ell = profile(g, q)
                assert ell[-1] == q-F(q, 2*q+1)
                assert min(ell) >= 0 and max(ell) <= q
    print('extended interval exit sets passed')


def prior():
    # Pillar 23, one missing join between depth-three towers.
    for q in range(2, 6):
        tree = [set()]
        for _ in range(3):
            tree = sub(interval(q), [tree]+[[set()]]*q)
        g = sub(interval(q), [tree, tree]+[[set()]]*(q-1))
        g[0].remove(len(tree))
        structure(g, q)
        v, p, w = game(g, q)
        m = q+1
        c = 1/(1-F(-1, q)**m)
        assert v == 1/(1+F(q, m**8)/(1-c/m**6)) < 1
        assert min(w+p) > 0
        print('23 damaged', q, 'v', v, 'eta', show(profile(g, q)))
    for t in range(1, 4):
        g = balanced(2, t)
        structure(g, 2, sharp=True)
        v, p, w = game(g, 2)
        assert v == 1 and p == w and w[-1] == F(1, 7)
        assert all(x == F(1, 7*(2*t+1)) for x in w[:-1])
        for h in [g, rev(g)]:
            eta = profile(h, 2)
            assert eta[:-1] == [1]*(len(h)-1) and eta[-1] > 1
            assert eta[-1] == [F(53, 39), F(9, 5), F(11, 5)][t-1]
            print('balanced', t, eta[-1])
    for q in range(2, 6):
        m = q+1
        g = sub(interval(q), [interval(q)]*m)
        for i in range(m):
            g[i*m+1].remove(((i+1) % m)*m)
        for label, h in [('15', g), ('22 markers', p22(q)), ('22 chain', p22(q, True))]:
            v = game(h, q)[0]
            assert v <= 1
            assert (v == 1) == (label == '22 chain' and q == 2)
            roots = range(m) if label == '15' else (
                list(range(m))+[m*m] if label == '22 markers' else range(len(h)))
            print(label, q, 'v', v, 'eta', show(deletion(h, q, i)[0] for i in roots))


def twin_graph(q):
    """Six groups per phase, indexed by unordered pairs of four marks."""
    L = q+1
    pairs = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]
    H, g = [], []
    for i in range(L):
        layer = []
        for _ in pairs:
            cell = list(range(len(g), len(g)+(6 if not i else 2)))
            g.extend(set() for _ in cell)
            layer.append(cell)
        H.append(layer)
    R = [[cell[0] for cell in layer[:4]] for layer in H]
    for i, layer in enumerate(H):
        nxt = H[(i+1) % L]
        all_next = set().union(*nxt)
        for j, cell in enumerate(layer):
            if j < 4:
                g[cell[0]] = set().union(*(nxt[k] for k, p in enumerate(pairs) if j in p))
            else:
                g[cell[0]] = all_next-set(nxt[5])
            g[cell[1]] = set(all_next)
            for k, x in enumerate(cell[2:], 1):
                g[x] = all_next-set(nxt[k])
    for i, layer in enumerate(H):
        for j, cell in enumerate(layer):
            yield g, set(cell), {R[i-1][k] for k in pairs[j]}, set().union(*R)


def check_couplings():
    for q in range(2, 10):
        n = 2*q+8
        g = [{(i+1) % n} for i in range(n)]
        for i in range(5):
            g[i].add(6)
        structure(g, q)
        assert 1+q*max(map(len, rev(g))) > n
        R = set(range(6, 7+2*q, 2))
        N = mat(g, q)
        rows = []
        for r, s in [(6, 8), (8, 6)]:
            u = [F(0)]*n
            u[r] = F(3, 2*q)
            for j in R-{r, s}:
                u[j] = (1-u[r])/(q-1)
            b = mv(tr(N), u)
            assert sum(u) == 1 and u[r+1] == 0
            assert b[r+1] == F(1, 2) and b[s+1] == -1
            assert all(b[i] < 0 for i in range(n) if i != r+1)
            rows.append(b)
        assert max(map(sum, zip(*rows))) < 0
    for q in range(2, 8):
        menu = list(twin_graph(q))
        g, _, _, marks = menu[0]
        structure(g, q)
        h = rev(g)
        assert 1+q*max(map(len, h)) > len(g)
        assert len(marks) == 4*(q+1) < len(menu) == 6*(q+1)
        assert sum(len(B) for _, B, _, _ in menu) == len(g)
        for _, B, P, _ in menu:
            assert all(h[x] == h[min(B)] for x in B) and len(B) >= 2
            u = [F(0)]*len(g)
            s = F(3, 5*q)
            for x in P:
                u[x] = s
            rest = marks-B-P
            for x in rest:
                u[x] = (1-2*s)/len(rest)
            assert sum(u) == 1 and all(u[x] == 0 for x in B)
            for j, incoming in enumerate(h):
                load = u[j]+q*sum(u[i] for i in incoming & marks)
                assert load == F(6, 5) if j in B else load < 1
    print('partial two-root and simultaneous multi-deletion tests passed')


def normalize(x):
    mass = F(sum(x))
    return [t/mass for t in x]


def check_conservation(g, q):
    """Check the exact tight identities, including stationary barycenters."""
    v, p, w = game(g, q)
    n = len(g)
    assert min(p+w) > 0 and v == 1
    m = min(w)
    U, Z, t, eta, exc = [], [], [], [], []
    N = mat(g, q)
    for i in range(n):
        e, _, u, _, slack = deletion(g, q, i)
        b = mv(tr(N), u)
        t.append(b[i])
        assert t[i] > 0
        z = [-x if i != j else F(0) for j, x in enumerate(b)]
        assert dot(w, z) == t[i]*w[i]
        assert e == q-1-t[i]+sum(z)
        U.append(u)
        Z.append(z)
        eta.append(e)
        exc.append(dot(slack, [r-m for r in w]))
        assert (q-1)*w[i] == m*e+exc[-1]
    for law in [p, w, [F(1, n)]*n]:
        assert m*dot(law, eta)+dot(law, exc) == (q-1)*dot(law, w)
    # The left kernel of UN intersects the probability simplex. Solve for
    # one such point by clearing each row, then undo the scaling.
    B = mul(U, N)
    den = [lcm(*(x.denominator for x in row)) for row in B]
    A = tr([[int(x*d) for x in row] for d, row in zip(den, B, strict=True)])
    _, beta, _ = lp(A+[[1]*n, [-1]*n], [0]*n+[1, -1], [0]*n)
    gamma = normalize([d*x for d, x in zip(den, beta, strict=True)])
    assert mv(tr(U), gamma) == p and dot(gamma, eta) == q-1
    assert mv(tr(B), gamma) == [0]*n
    for i in range(n):
        assert sum(Z[i]) == t[i] if eta[i] == q-1 else sum(Z[i]) != t[i]
    # Proper shores, without restricting to single deletions.
    for i in range(n):
        for S in ({i} | g[i], set(range(n))-{i, (i+1) % n}):
            B = set().union(*(g[j] for j in S))-S
            e, _, _, _, a = shore(g, q, S, B)
            assert sum(w[j] for j in S)+q*sum(w[j] for j in B)-1 == dot(a, w)
            assert dot(a, w) >= m*e


def abstract_test():
    """Formal rational matrices only. They are not graph adjacency data."""
    for n in range(3, 14):
        for a in (F(n-1), F(2*n-1, 2)):
            N = [[1-a*(i == j) for j in range(n)] for i in range(n)]
            T = [[(1/(n-a)-int(i == j))/a for j in range(n)] for i in range(n)]
            assert mul(N, T) == [[int(i == j) for j in range(n)] for i in range(n)]
            choices = []
            for i in range(n):
                rows = []
                for k in range(n):
                    if i == k:
                        continue
                    u = [F(j != i)/a+(a-n+1)*(j == k)/a for j in range(n)]
                    assert sum(u) == 1
                    b = mv(tr(N), u)
                    z = [F(j == i)-b[j] for j in range(n)]
                    assert min(z) >= 0 and z[i] == 0 and b[i] == 1
                    assert all(T[i][j] == u[j]+z[k]*T[k][j] for j in range(n))
                    rows.append((u, k, z[k]))
                choices.append(rows)
            L = [[F(0)]*n for _ in range(n)]
            totals = []
            for _ in range(2):
                old = L
                L = [[max(u[j]+r*L[k][j] for u, k, r in choices[i])
                      for j in range(n)] for i in range(n)]
                assert all(L[i][j] <= T[i][j] for i in range(n) for j in range(n))
                totals.append(sum(map(sum, L)))
                if n <= 7:
                    # Independently solve (36) and (47) after clearing prices.
                    for j in range(n):
                        col = [row[j] for row in old]
                        cost = [int(i == j)-v for i, v in enumerate(mv(N, col))]
                        den = lcm(*(v.denominator for v in cost))
                        demands, rewards = [], []
                        for i in range(n):
                            S = sorted(set(range(n))-{i})
                            C = [[int(2*N[x][y]) for x in S] for y in S]
                            obj = [int(den*cost[x]) for x in S]
                            opt, _, _ = lp(C+[[1]*(n-1), [-1]*(n-1)],
                                           [0]*(n-1)+[1, -1], obj)
                            assert L[i][j] == old[i][j]+opt/den
                            for u, k, r in choices[i]:
                                demands.append([int(x == i) for x in range(n)])
                                rewards.append(u[j]+r*old[k][j])
                        for i, k in combinations(range(n), 2):
                            u = [F(x not in (i, k), n-2) for x in range(n)]
                            b = mv(tr(N), u)
                            demands.append([int(x in (i, k)) for x in range(n)])
                            assert [max(0, x) for x in b] == demands[-1]
                            rewards.append(u[j]+dot([max(0, -x) for x in b], col))
                        den = lcm(*(v.denominator for v in rewards))
                        opt, _, _ = lp(tr(demands), [1]*n, [int(den*v) for v in rewards])
                        assert sum(row[j] for row in L) <= opt/den <= sum(row[j] for row in T)
            assert (totals[1] > totals[0]) == (a > n-1)
            assert (totals[0] == sum(map(sum, T))) == (a == n-1)
    print('two-step inequalities on formal matrices passed')


def check_corners():
    # Direct minimization over all eligible sets at every root of tight graphs.
    for g, q in [(SEED, 2), (rev(SEED), 2)]+[
            (sub(interval(t), [interval(t)]+[[set()]]*t), t) for t in range(2, 6)]:
        v, p, w = game(g, q)
        assert v == 1
        I, V = rev(g), set(range(len(g)))

        def mass(X):
            return sum((w[j] for j in X), F(0))

        def boundary(x, X):
            return (g[x].union(*(g[i] for i in X)))-X

        K, outer = [], []
        for x in range(len(g)):
            domain = sorted(V-I[x]-{x})
            costs = [(mass(boundary(x, X)), X) for k in range(len(domain)+1)
                     for X in map(set, combinations(domain, k))]
            least = min(vv for vv, _ in costs)
            S = set.intersection(*(X for vv, X in costs if vv == least))
            B = boundary(x, S)
            assert mass(B) == least
            K.append(S)
            outer.append(B)
        def terms(x):
            S, B = K[x], outer[x]
            if S:
                eta, _, _, _, slack = shore(g, q, S, B)
                W = dot(slack, [t-min(w) for t in w])
                assert mass(S) == w[x]+q*(mass(g[x])-mass(B))+min(w)*eta+W
            incoming = {y for y in I[x] if x in K[y] and I[y] & K[x]}
            residual = B-((g[x]-S) | incoming)
            marked = {y for y in g[x] & S if not I[x] & K[y]}
            return mass(marked)-mass(residual)
        assert sum(w[x]*terms(x) for x in V) == sum(
            w[x]*(mass(g[x])-mass(outer[x])) for x in V)


def main():
    check_packets()
    check_models()
    prior()
    check_couplings()
    check_corners()
    for g in [SEED, rev(SEED), packet(3)]:
        check_conservation(g, 2)
    for q in range(2, 8):
        check_conservation(sub(interval(q), [interval(q)]+[[set()]]*q), q)
    abstract_test()
    print('PASS')


if __name__ == '__main__':
    main()
