"""Pillar 84. Run from the repository root with -u -B -W error.

All numerical predicates use integers or rational numbers. Section numbers
match report.md. Each finite cone certificate is checked by substitution.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def check12():
    pairs = 0
    for p in (5, 7, 11):
        subsets = [frozenset(x) for n in range(2, (p-1)//2+1)
                   for x in combinations(range(p), n) if 0 in x]
        runs = {}
        for X in subsets:
            runs[X] = {d for d in range(1, p)
                       if len(X | {(x+d) % p for x in X}) == len(X)+1}
        for X, Y in combinations(subsets, 2):
            Z = {(x+y) % p for x in X for y in Y}
            assert len(Z) >= len(X)+len(Y)-1
            if len(Z) == len(X)+len(Y)-1 <= p-2:
                pairs += 1
                assert runs[X] & runs[Y]
    for t in (1, 2):
        for extra in range(t-1, 81):
            assert (2*(3-t)+3*extra)**2 <= 2*(3*extra+5-2*t)**2
    table = []
    for t in range(1, 5):
        for L in range(2):
            b = t-2+2*L
            if b < 0 or 5*L+t >= 8:
                continue
            d, x = t-1+5*L, 5-t
            mx = max(prod(x+5*h for h in a)
                     for a in product(range(b+1), repeat=3) if sum(a) <= b)
            table.append((t, L, b, mx, d**3+t**3+3*d*t*x))
    assert sorted(table) == [(1, 1, 1, 144, 186), (2, 0, 0, 27, 27),
                             (2, 1, 2, 192, 332), (3, 0, 1, 28, 71), (4, 0, 2, 36, 127)]
    assert all(a <= b for _, _, _, a, b in table)

    def passes(M):
        U = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))
        cols = tuple(zip(*M))
        for a, b in combinations(cols + U, 2):
            v = [a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3)]
            if max(v) <= 0:
                v = [-z for z in v]
            if min(v) >= 0 and max(v) > 0 and all(sum(x*y for x, y in zip(v, c)) <= 0 for c in cols):
                return True
        return False

    n = dense = 0
    for q in (3, 4, 5):
        for t in range(1, q):
            if q == 4 and t == 2:
                continue
            for counts in product(range(4), repeat=6):
                X = dict(zip(permutations(range(3), 2), counts))
                cycles = []
                for W in ((0, 1), (0, 2), (1, 2), (0, 1, 2), (0, 2, 1)):
                    ed = tuple(zip(W, W[1:]+W[:1]))
                    if all(X[e] for e in ed):
                        cycles.append((W, 1+sum(X[e]-1 for e in ed)))
                if len(set().union(*(set(w) for w, _ in cycles))) != 3:
                    continue
                ell = []
                for i in range(3):
                    gain = [0]+[-1]*q
                    for j in range(1, q+1):
                        gain[j] = max([gain[j-len(w)]+b for w, b in cycles if i in w
                                       and len(w) <= j and gain[j-len(w)] >= 0]+[-1])
                    if gain[q] >= t:
                        break
                    ell.append(max([0]+[(gain[j]+1-t+q-j-1)//(q-j)
                                        for j in range(q) if gain[j] >= 0]))
                if len(ell) < 3:
                    continue
                M = [[q*X.get((i, j), 0)-t+(1-q*ell[i])*(i == j)
                      for j in range(3)] for i in range(3)]
                n += 1
                if not passes(M):
                    assert (q, t) in ((3, 2), (5, 3)) and set(counts) == {1}
                    dense += 1
    assert [(q, g) for q in range(4, 16) if all(q % d for d in range(2, q))
            for g in (3, 4) if q//g <= q%g-1] == [(5, 3), (7, 4), (11, 4)]
    assert Fraction(2, 3)**3 < Fraction(9, 16)*Fraction(59, 45)**2*Fraction(14, 45)
    assert Fraction(7, 10)**3 < Fraction(9, 16)*Fraction(73, 45)**2*Fraction(28, 45)
    assert 2*5*32**3 < 27*30*Fraction(47, 2)**2
    print("Critical progression pairs, small-cutoff games, dense exceptions", pairs, n, dense)


# Section 3.1-3.6. All matrices have tail rows and four columns.
from functools import lru_cache

V3 = tuple(range(4))
E3 = tuple(permutations(V3, 2))


def e3(c):
    return tuple(zip(c, c[1:] + c[:1]))


def prim3():
    seen = set()
    for bits in range(1 << len(E3)):
        if bits in seen:
            continue
        G = tuple(e for i, e in enumerate(E3) if bits >> i & 1)
        if any(not any(i == u for u, v in G) or not any(i == v for u, v in G)
               for i in V3):
            continue
        for perm in permutations(V3):
            seen.add(sum(1 << E3.index((perm[u], perm[v])) for u, v in G))
        cycles = [e3(c) for g in (2, 3, 4) for c in permutations(V3, g)
                  if c[0] == min(c) and set(e3(c)) <= set(G)]
        lengths = set(map(len, cycles))
        if 3 in lengths and (lengths & {2, 4}) and set().union(*cycles) == set(G):
            yield G, cycles


def det3(x, y, z):
    return (x[0] * (y[1]*z[2] - y[2]*z[1])
            + x[1] * (y[2]*z[0] - y[0]*z[2])
            + x[2] * (y[0]*z[1] - y[1]*z[0]))


@lru_cache(maxsize=8192)
def cone3(H):
    """Return a nonzero nonnegative integer p with p dot h <= 0 for every h."""
    def ok(p):
        a, b, c, d = p
        return all(a*u + b*v + c*w + d*x <= 0 for u, v, w, x in H)
    for mask in range(1, 16):
        p = tuple(mask >> i & 1 for i in V3)
        if ok(p):
            return p
    units = tuple(tuple(int(i == j) for i in V3) for j in V3)
    for a, b, c in combinations(tuple(H) + units, 3):
        p = tuple((-1)**i * det3(a[:i]+a[i+1:], b[:i]+b[i+1:], c[:i]+c[i+1:])
                  for i in V3)
        if max(p) <= 0:
            p = tuple(-x for x in p)
        if min(p) >= 0 and max(p) > 0 and ok(p):
            return p
    return None


def top3(X, q, t, ell=(0, 0, 0, 0)):
    return tuple(tuple(q*X.get((i, j), 0) - t + (i == j)*(1 - q*ell[i])
                       for j in V3) for i in V3)


def charge3(X, c):
    return 1 + sum(X[e] - 1 for e in c)


def kn3(q, L):
    """Exact-fill charge, or -1 for an impossible fill."""
    v = [0]
    for i in range(1, q + 1):
        v.append(max((v[i-j] + a for j, a in L.items() if i >= j and v[i-j] >= 0),
                     default=-1))
    return v[-1]


def weights3(G, cycles, q, t, cap, fourcap=None):
    # A separate monotone upper bound on each cycle accelerates the loop.
    base = dict.fromkeys(map(len, cycles), 1)
    B = {g: max((a for a in range(1, 2 + g*(cap-1))
                 if kn3(q, base | {g: a}) < t), default=0) for g in base}
    if fourcap is not None:
        B[4] = min(B[4], fourcap)
    through = {e: [c for c in cycles if e in c] for e in G}
    X = dict.fromkeys(G, 1)

    def rec(i):
        if i == len(G):
            L = {g: max(charge3(X, c) for c in cycles if len(c) == g) for g in B}
            K = kn3(q, L)
            if K < t:
                yield X, L, K
            return
        e = G[i]
        stop = min(cap, min(B[len(c)] + 1 - charge3(X, c) for c in through[e]))
        for a in range(1, stop + 1):
            X[e] = a
            yield from rec(i + 1)
        X[e] = 1
    yield from rec(0)


def rays3(types, r):
    n, misses = 0, []
    for G, cycles in types:
        lengths = set(map(len, cycles))
        u = r + 12 if r in (6, 8, 9) and 2 not in lengths else r
        for g in lengths:
            assert kn3(u, dict.fromkeys(lengths, 1) | {g: u}) >= u
        for X, L, K in weights3(G, cycles, u, u-1, u-2):
            assert 0 <= K <= u-2
            n += 1
            a = max(12*L[g]//g for g in L)
            M = top3(X, u, K+1)
            D = tuple(tuple(x-int(i == j) for j, x in enumerate(row))
                      for i, row in enumerate(top3(X, 12, a)))
            if not cone3(tuple(zip(*M)) + tuple(zip(*D))):
                assert max(X.values()) == 1
                misses.append(G)
    return n, misses


def small3(types, q, no_pair):
    n, misses = 0, []
    cap = 7 if q == 5 and no_pair else 4
    for G, cycles in types:
        lengths = set(map(len, cycles))
        if (2 not in lengths) != no_pair:
            continue
        for t in range(1, q):
            fourcap = t + 2 if q == 5 and no_pair else None
            for X, L, K in weights3(G, cycles, q, t, cap, fourcap):
                n += 1
                lower = [0]*4
                inc = [[] for _ in V3]
                for c in cycles:
                    r, h = divmod(q, len(c))
                    if h:
                        for j, _ in c:
                            lower[j] = max(lower[j], (r*charge3(X, c) + 1-t+h-1)//h)
                for e in G:
                    if X[e] != cap:
                        continue
                    # Decide whether extra units above the cap could occur.
                    X[e] += 1
                    L1 = {g: max(charge3(X, c) for c in cycles if len(c) == g)
                          for g in lengths}
                    X[e] -= 1
                    if kn3(q, L1) >= t or (fourcap is not None and L1[4] > fourcap):
                        continue
                    candidates = [c for c in cycles if e in c]
                    h, r = min((q % len(c), q // len(c)) for c in candidates)
                    assert h and 2*h % r == 0
                    intercept = max((r*charge3(X, c) + 1-t)//h for c in candidates
                                    if (q % len(c), q // len(c)) == (h, r))
                    i, j = e
                    lower[j] = min(lower[j], intercept)
                    inc[j].append((i, 2*h//r))
                constraints = tuple(tuple(-2 if i == j else dict(lst).get(i, 0)
                                          for i in V3) for j, lst in enumerate(inc) if lst)
                if not cone3(tuple(zip(*top3(X, q, t, lower))) + constraints):
                    assert max(X.values()) == 1
                    misses.append((t, G))
    return n, misses


def qthree3(types):
    n = special = 0
    for G, cycles in types:
        omit = {i for i, j in G if min(len(c) for c in cycles if (i, j) in c) == 4}
        flex = [e for e in G if e[::-1] in G
                and not any(len(c) == 3 and e in c for c in cycles)]
        for values in product((1, 2), repeat=len(flex)):
            X = dict.fromkeys(G, 1) | dict(zip(flex, values))
            if G == ((0,1), (0,2), (0,3), (1,0), (1,2), (2,0), (3,0)) and X[0,3] == 2:
                special += 1
                continue
            lower = [max([charge3(X, c)-1 for c in cycles if len(c) == 2
                          and any(k == j for k, _ in c)] + [0]) for j in V3]
            for j in V3:
                leaves = [i for i in V3 if i != j and (i, j) in G and (j, i) in G]
                if any((a,b) in G and (b,a) in G for a,b in combinations(leaves, 2)):
                    lower[j] = max(lower[j], 1)
                if any(all(e in G for e in e3(c)) for c in permutations(leaves, 3)):
                    lower[j] = max(lower[j], 1)
            constraints = [tuple(int(i == j) for i in V3) for j in omit]
            for j in V3:
                incoming = [i for i, v in flex if v == j and X[i,j] == 2]
                if incoming:
                    lower[j] = min(X[i,j]+X[j,i]-2 for i in incoming)
                    constraints.append(tuple(-1 if i == j else int(i in incoming) for i in V3))
            n += 1
            assert cone3(tuple(zip(*top3(X, 3, 2, lower))) + tuple(constraints))
    return n, special


def check3():
    types = list(prim3())
    assert len(types) == 74
    no_pair = [cycles for G, cycles in types if 2 not in set(map(len, cycles))]
    assert sorted(sorted(map(len, C)) for C in no_pair) == [[3, 3, 4], [3, 4]]
    assert 2*Fraction(47, 60)**3 + Fraction(31, 80)**4 < 1
    trees3()
    print("Complete support: tested, free, tight", complete3())
    assert qthree3(types) == (339, 8)
    print("Primitive support: 74 types, q=3, 339 cone and 8 direct assignments")
    ray_counts = [550, 1363, 600, 1138, 906, 1186, 526, 1497, 668, 1012, 869, 1189]
    small_counts = iter((1980, 120, 1328, 13776, 144, 540, 268))
    for r in range(6, 18):
        n, misses = rays3(types, r)
        print("ray", r, n, len(misses))
        assert n == ray_counts[r-6] and len(misses) == 8
        rays_bad = misses
        for G in misses:
            assert all(any(j in c and all(e in G for e in e3(c))
                           for c in permutations(V3, 3)) for j in V3)
            assert (any(all(e in G for e in permutations(c, 2)) for c in combinations(V3, 3))
                    or any(all((i,j) in G and (j,i) in G for j in c)
                           and all(e in G for e in e3(c))
                           for i in V3 for c in permutations([j for j in V3 if j != i])))
    for q in (4, 5, 6, 8, 9):
        for no_pair in ([False, True] if q <= 5 else [True]):
            n, misses = small3(types, q, no_pair)
            assert n == next(small_counts)
            print("small", q, no_pair, n, len(misses))
            if not no_pair:
                assert len(misses) == (1 if q == 4 else 8)
                assert all(t == 3 and G in rays_bad for t, G in misses)
            else:
                assert not misses


def complete3():
    # Test the attaining masks on small primes, including both sides of (3.2).
    nr = passed = tight = 0
    for q in range(2, 13):
        for k in range(4, 8):
            for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                nr += 1
                m, t = divmod(p, q)
                if t == 0:
                    # At exact divisibility the internal intervals alone return.
                    assert m and m*q == p
                    continue
                S = [[range(int(i >= j), m + 1 + int(i > j))
                      for j in range(k)] for i in range(k)]
                free = True
                for start in range(k):
                    rows = [set() for _ in range(k)]
                    rows[start].add(0)
                    for _ in range(q):
                        rows = [{(x+a) % p for i in range(k) for x in rows[i]
                                 for a in S[i][j]} for j in range(k)]
                        if 0 in rows[start]:
                            free = False
                            break
                    if not free:
                        break
                assert free == (t >= q - (q-1)//k)
                if free:
                    passed += 1
                    sums = [1 + q*sum(map(len, row)) for row in S]
                    assert max(sums) <= k*p
                    assert (min(sums) == k*p) == (k*t == (k-1)*q + 1)
                    tight += int(k*t == (k-1)*q + 1)
    assert 0 < tight < passed < nr
    return nr, passed, tight


def trees3():
    assert 3*16 < 49 and (1-Fraction(4, 9))*(1-Fraction(16, 49)) > Fraction(2, 9)
    for t in (1, 2):
        for v in range(2, 40):
            assert 7*(3*v + 6 - 2*t) <= 8*(3*v + 5 - 2*t)
        assert 49*(3-t)*(6-t) <= 16*(8-2*t)**2
        assert 49*(3-t)**2 <= 16*(5-2*t)*(8-2*t)
        for is_path in (True, False):
            edges = [(0,1), (1,2), (2,3)] if is_path else [(0,1), (0,2), (0,3)]
            w = ((1,1,1,1) if is_path else (2,1,1,1)) if t == 1 else (1,1,0,0)
            X = {a: 1 for e in edges for a in (e, e[::-1])}
            M = top3(X, 3, t, [2-t]*4)
            assert all(sum(x*y for x,y in zip(w, col)) <= 0 for col in zip(*M))
    # Direct exceptional dual in section 3.6.
    for b,c,d,e in product(range(5), repeat=4):
        if d == 0:
            continue
        X = {(0,1):1, (1,0):1+c, (0,2):1+b, (2,0):1,
             (0,3):1+d, (3,0):1+e, (1,2):1}
        M = top3(X, 3, 2, (max(b,c,d+e),c,b,d+e))
        assert all(col[0]+col[2]+col[3] <= 0 for col in zip(*M))


# Sections 3.7-3.8. Only the truncated counts enter these finite games.
from math import lcm


def graphs38():
    yield [(0, 1), (0, 2), (0, 3)]
    yield [(0, 1), (1, 2), (2, 3)]
    for mask in (1, 3, 5, 7, 15):
        yield ([(0, 1, 2, 3)] + [(i, (i+1) % 4) for i in V3 if mask >> i & 1]
               + [(0, 3, 2, 1)] * (mask == 15))


def bounded38(q):
    total = 0
    for T in graphs38():
        C = list(map(e3, T))
        E = sorted(set().union(*C))
        through = {e: min((c for c in C if e in c), key=len) for e in E}
        for t in range(1, q):
            R, D = q//4, q//2
            cap2 = 2 if q % 2 else (t-1)//D
            cap4 = max(2, (t+R-2)//R) if q % 2 else (t-1-int(q%4 == 2))//R
            cap = {e: cap2 if len(through[e]) == 2 else cap4 for e in E}
            for A in product(*(range(1, cap[e]+1) for e in E)):
                X = dict(zip(E, A))
                U, V = [0]*4, []
                b = {c: charge3(X, c) for c in C}
                z = max(b[c] for c in C if len(c) == 2)
                y = max([b[c] for c in C if len(c) == 4]+[0])
                if q%2 == 0:
                    if D*z >= t or (y and R*y + (q%4)//2*z >= t):
                        continue
                else:
                    for j in V3:
                        h = max([b[c] for c in C if len(c) == 2 and any(v == j for _, v in c)]+[0])
                        P = max(0, R*y+1-t)
                        U[j] = max(0, D*h+1-t, P)
                        if q%4 == 3 and y:
                            U[j] = max(U[j], R*y+z+1-t)
                        slopes = []
                        for e in E:
                            if e[1] != j or X[e] != cap[e]:
                                continue
                            c = through[e]
                            r = q//len(c)
                            u = r*b[c]+1-t
                            assert u >= 0
                            slopes.append((e[0], r))
                            U[j] = min(U[j], u)
                        if slopes:
                            M = lcm(*(r for _, r in slopes))
                            V.append(tuple(-M if i == j else sum(M//r for a, r in slopes if a == i)
                                           for i in V3))
                total += 1
                assert cone3(tuple(zip(*top3(X, q, t, U))) + tuple(V))
    return total


def broad38():
    Q, S = 17, 8
    total = 0
    for T in graphs38():
        C = list(map(e3, T))
        E = sorted(set().union(*C))
        through = {e: min((c for c in C if e in c), key=len) for e in E}
        cap = {e: 2 if len(through[e]) == 2 else 5 for e in E}
        for v in range(S):
            for counts in product(*(range(1, cap[e]+1) for e in E)):
                X = dict(zip(E, counts))
                U, V = [0]*4, []
                b = {c: charge3(X, c) for c in C}
                bounds = {}
                for c in C:
                    g = len(c)
                    n = (Q-g+1)*b[c]*S-Q*g*(v+1)
                    d = S*g*(g-1)
                    extra = int(g == 2 and (b[c] >= 2 or v < S//2))
                    bounds[c] = max(extra, (n+d-1)//d), max(extra, n//d)
                for j in V3:
                    U[j] = max(bounds[c][0] for c in C if any(w == j for _, w in c))
                    slopes = []
                    for e in E:
                        if e[1] != j or X[e] != cap[e]:
                            continue
                        c = through[e]
                        g = len(c)
                        slopes.append((e[0], Q//g, g-1))
                        U[j] = min(U[j], bounds[c][1])
                    if slopes:
                        M = lcm(*(r for _, r, _ in slopes))
                        V.append(tuple(-M if i == j else sum(M*h//r for a, r, h in slopes if a == i)
                                       for i in V3))
                game = tuple(tuple(S*X.get((i, j), 0)-v-(S*U[j] if i == j else 0)
                                   for i in V3) for j in V3)
                half = tuple(tuple(2*int(i == j)-1 for i in V3) for j in V3)
                assert cone3(game + tuple(V) + half)
                total += 1
    return total


def compositions38(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(1, n-k+2):
            for t in compositions38(n-i, k-1):
                yield (i,)+t


def layers38(q, g):
    r, h = divmod(q, g)
    total = cones = exceptions = 0
    for t in range(1, q):
        def short(b):
            return max(0, (r*b+1-t+h-1)//h) if h else 0

        def d(b):
            return t-1+q*short(b)

        for b in range(1, 50 if h else min(50, (t-1)//r+1)):
            for c in (range(1, b+1) if g == 3 else [b]):
                total += 1
                assert min(d(b), d(c)) > 0
                if ((q*(b+g-1)-g*t)**g*d(c) + (g == 3)*(q*(c+g-1)-g*t)**g*d(b)
                        <= g**g*d(b)**g*d(c)):
                    continue
                if g == 4:
                    games = ({(i, (i+1)%4): x[i] for i in V3} for x in compositions38(b+3, 4))
                else:
                    games = ({(0, 1): a, (1, 2): z, (2, 0): u, (1, 3): s, (3, 0): w}
                             for a in range(1, c+1) for z, u in compositions38(b+2-a, 2)
                             for s, w in compositions38(c+2-a, 2))
                for X in games:
                    cones += 1
                    ell = [short(b)]*3+[short(c)]
                    M = top3(X, q, t, ell)
                    if cone3(tuple(zip(*M))):
                        continue
                    exceptions += 1
                    assert (g, q, t, b, c) == (3, 5, 1, 2, 2) and X[0, 1] == 2
                    W = tuple(tuple(a-q*int((j, i) in X) for j, a in enumerate(row))
                              for i, row in enumerate(M))
                    assert cone3(tuple(zip(*W)))
    return total, cones, exceptions


def check38():
    for g in (3, 4):
        stats = tuple(map(sum, zip(*(layers38(q, g) for q in range(4, 30)))))
        print("Cyclic layers", g, stats)
    print("Mutual, q from 4 to 16", [bounded38(q) for q in range(4, 17)])
    print("Mutual, all larger cutoffs", broad38())


# Section 3.9. Integer pivoting only proposes laws. Check all of their
# coefficients directly against all matrices, independent of pivot selection.
from fractions import Fraction as _F39
from itertools import product as _prod39, permutations as _perm39


def _law39(A, n):
    # Ax <= 0, x >= 0. Maximize sum x with sum x <= 1 from slack basis.
    A = list(set(tuple(a) for a in A if max(a) > 0)) + [(1,)*n]
    X = [list(a)+[int(i == len(A)-1)] for i, a in enumerate(A)] + [[-1]*n+[0]]
    B, N, old = list(range(n, n+len(A))), list(range(n)), 1
    while min(X[-1][:-1]) < 0:
        j = min((j for j, v in enumerate(X[-1][:-1]) if v < 0), key=N.__getitem__)
        i = min((i for i, r in enumerate(X[:-1]) if r[j] > 0),
                key=lambda i: (_F39(X[i][-1], X[i][j]), B[i]))
        r = X[i]
        h = r[j]
        for k, line in enumerate(X):
            if k != i:
                u = line[j]
                if u:
                    X[k] = [(a*h-u*b)//old for a, b in zip(line, r)]
                    X[k][j] = -u
                elif h != old:
                    X[k] = [a*h//old for a in line]
        r[j] = old
        old = h
        B[i], N[j] = N[j], B[i]
    return [X[B.index(j)][-1] if j in B else 0 for j in range(n)]


def _atom39(edge):
    H = [[0]*4 for _ in range(4)]
    for i, t in enumerate(edge):
        j = (i+1) % 4
        if t in (1, 2, 4):
            H[i][j] = 2
            for z in (j, (j+1) % 4):
                H[z][z-2] = -1
        if t in (2, 3, 4):
            H[i][i] = H[j][j] = -2
        if t in (3, 4):
            H[j][i] = 2
        if t == 1:
            H[j][i] = -1
    return H


def checkq3():
    V = range(4)
    count = 0
    # p=3. Larger diagonals replaced by 0 at vertices adjacent only to
    # forward-full, reverse-empty edges, permitting all singleton cases.
    for arcs in _prod39(((6, -3), (3, 0)), repeat=4):
        M = [[-3]*4 for _ in V]
        for i, (f, g) in enumerate(arcs):
            j = (i+1) % 4
            M[i][j], M[j][i] = f, g
            M[i][i] = 0 if min(f, arcs[i-1][0]) == 6 else -2
        law = _law39(zip(*M), 4)
        assert min(law) >= 0 and sum(law) > 0
        assert all(sum(x*y for x, y in zip(law, r)) <= 0 for r in zip(*M))
        count += 1
    nums = []
    for m in (0, 1, 5, 3):
        types = [(0, 2, 3) if m >> i & 1 else ((0, 1) if m == 3 else (0, 1, 2))
                 for i in V]
        matrices = [_atom39(E) for E in _prod39(*types)]
        if m in (1, 5):
            base = [(4,) if m >> i & 1 else (1, 2) for i in V]
            matrices.extend(_atom39(E) for E in _prod39(*base))
        if m == 3:
            matrices.append([[-3, 2, -1, -1], [2, -3, 2, -1],
                             [-1, 2, -3, 2], [2, -1, -1, 0]])
        n = 0
        for order in _perm39(V):
            if (m == 0 and order[0] != 0) or (m == 5 and order[0] >= 2):
                continue
            A = []
            for H in matrices:
                for a in V:
                    for b in range(a, 4):
                        y = [0]*16
                        for i in V:
                            y[a*4+i] += sum(H[i][j] for j in order[:b+1])
                            y[b*4+i] += sum(H[i][j] for j in order[:a+1])
                        A.append(y)
            u = _law39(A, 16)
            assert min(u) >= 0 and sum(u) > 0
            assert all(sum(x*y for x, y in zip(u, row)) <= 0 for row in A)
            n += 1
        nums.append((len(matrices), n))
    print('Section 3.9:', count, 'order-three games, (matrices, orders)', nums)


# Section 3.10. Check matched masks, column loads and all returns.
def checkcycle():
    from math import isqrt
    count = 0
    for k in range(4, 33):
        root = isqrt(k-1) + 1
        for r in range(root, root+11):
            for h in range(k):
                q = k*r+h
                assert (r+1)*(k+1) <= 2*k*r
                assert k*(k-1)*r + q*(r-h) >= k*r*r + (k-1)*r - (k-1)**2 > 0
        if k > 8:
            continue
        for t in range(root+1, root+5):
            q = k*t-1
            for m in range(3):
                p = q*m+t
                if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                    continue
                S = [[range(int(i >= j), m+int(i >= j)+int((i+1) % k == j))
                      for j in range(k)] for i in range(k)]
                assert all(1+q*sum(len(S[i][j]) for i in range(k)) == k*p for j in range(k))
                assert all(1+q*sum(map(len, row)) == k*p for row in S)
                for i in range(k):
                    Z = [set() for _ in range(k)]
                    Z[i] = {0}
                    for _ in range(q):
                        Z = [{(z+a) % p for j in range(k) for z in Z[j] for a in S[j][h]}
                             for h in range(k)]
                        assert 0 not in Z[i]
                count += 1
    assert count
    print("Single heavy cycle, tight instances", count)


# Section 3.11. A family of bidirected supports and the prescribed-prime lift.
def check_unrestricted():
    supports = lifts = 0
    for q in range(3, 18):
        for t in range((q+2)//2, q):
            for k in range(2, 9):
                for cut in range(1, k):
                    # Choose the edge 0,cut in a complete bipartite support.
                    for j in range(k):
                        load = sum(q*int((i < cut) != (j < cut)) - t + int(i == j)
                                   for i in (0, cut))
                        assert load == q - 2*t + int(j in (0, cut)) <= 0
                        if 2*t > q+1:
                            assert load < 0
                    supports += 1
    for q, p, a in product(range(2, 10), (2, 3, 5), (1, 2, 3)):
        # The base is a directed cycle of length q+1, with a source.
        k = q+2
        base = {(i, (i+1) % (q+1)) for i in range(q+1)} | {(k-1, 0), (k-1, 1)}
        M = p**a
        b, rem = divmod(M-1, q)
        full = set(range(M))
        masks = {(i, j): (full if (i, j) in base else
                           set(range(1, b+1)) if i == j else set())
                 for i in range(k) for j in range(k)}
        for x in range(M):
            assert len({(x+h*(M//p)) % M for h in range(p)}) == p
        for (i, j), X in masks.items():
            assert (int(i == j) + q*len(X) ==
                    M*(int(i == j)+q*int((i, j) in base))-rem*int(i == j))
            assert all(((x+M//p) - (M//p)) % M == x for x in X)
        for root in range(k):
            curr = {root: {0}}
            for _ in range(q):
                nxt = {}
                for i, X in curr.items():
                    for j in range(k):
                        Y = masks[i, j]
                        if not Y:
                            continue
                        if len(Y) == M or len(X) == M:
                            nxt[j] = full
                        elif nxt.get(j) != full:
                            nxt.setdefault(j, set()).update((x+y) % M for x in X for y in Y)
                assert 0 not in nxt.get(root, ())
                curr = nxt
        lifts += 1
    print("Section 3.11: bidirected supports and prescribed-prime lifts", supports, lifts)


# Section 4. The defect inequalities and the zero-completions.
def window4():
    rows = 0
    lifts = 0
    for q in range(5, 121):
        r, eps = divmod(q, 2)
        for t in range(r + 1, 2*q//3 + 1):
            e = t-r
            assert 1 <= e and 2*e <= r and 3*e <= r+2*eps
            assert t-1-r < r//2 and 0 < 2*q-3*t+1 < q
            for m in (0, 1, 2, 5, 19):
                n, b = q*m+t, 2*m+1
                assert r*b+1 > n//2 and 2*b < n
                if q >= 6:
                    assert 3*b+1 <= n
                a, j = 2*e-eps, r-e+eps
                assert a+2*j == q and a*(m+1)+j*b == n
                assert j >= e and 2*m+e <= j*b
                for k, copies, pairs, extra, lo, hi in (
                    (1, a, j, 0, m+1, m+e-1 if eps else 2*m+e),
                    (2, e, r-e, eps, b+1, 2*m+e)
                ):
                    # First multiple entering the completable interval.
                    assert k*copies+2*pairs+extra == q and pairs >= e
                    assert copies*lo + pairs*b + extra*m == n
                    for c in range(lo, hi+1):
                        lim = pairs*b + extra*m
                        rep = (n-lim+c-1)//c
                        assert 1 <= rep <= copies and 1 <= n-rep*c <= lim
                        lifts += 1
                for delta in range(2, t):
                    j, f = divmod(t, delta)
                    left = q-3*j-2*f
                    assert j >= 1 and left >= 0
                    assert j*(3*m+delta)+f*b+left*m == n
                    lifts += 1
                for a in (1, 3, 5, 11, 51):
                    assert 0 < q*((a-1)//2)+t < 2*(r*a+1)
                rows += 1
    return rows, lifts


def atoms4():
    # Critical three-free masks on small cyclic and noncyclic groups.
    from itertools import combinations, product
    examined = accepted = layers = 0
    for a, b in [(1, n) for n in range(4, 20)] + [(2, 4), (3, 3), (2, 6), (4, 4), (2, 8), (3, 6)]:
        n = a*b
        points = list(product(range(a), range(b)))
        add = [[((x+u) % a)*b+(y+v) % b for u, v in points] for x, y in points]
        hom = []
        for order in range(4, n+1):
            if n % order:
                continue
            for c in range(order):
                if c*a % order:
                    continue
                for d in range(order):
                    if d*b % order:
                        continue
                    image = tuple((c*x+d*y) % order for x, y in points)
                    if len(set(image)) == order:
                        hom.append((order, image))
        for p in range(1, (n-1)//3+1):
            for items in combinations(range(1, n), p):
                examined += 1
                R = set(items)
                RR = {add[x][y] for x in R for y in R}
                if 0 in RR or len(R | RR) != 2*p:
                    continue
                if any(add[x][y] == 0 for x in R for y in RR):
                    continue
                if any(all(add[x][y] in R for x in R) for y in range(1, n)):
                    continue
                generated = {0}
                while True:
                    new = {add[x][y] for x in R for y in generated}
                    if new <= generated:
                        break
                    generated |= new
                if len(generated) < n:
                    continue
                accepted += 1
                for order, image in hom:
                    v = max(image[x] for x in R)
                    if v and 3*v < order and all(x in R for x in range(n) if 1 <= image[x] <= v):
                        if order < n:
                            assert any(image[x] == 0 for x in R)
                            layers += 1
                        break
                else:
                    raise AssertionError((a, b, R))
    return examined, accepted, layers


def family4(q, t, m, depth):
    # Explicit sharp and strict tests in cyclic extensions, with a
    # nontrivial stabilizer at the center and both residual leaf arcs.
    s = q//2+1
    N = q*m+t
    n = N*s
    V = range(3)
    edges = {(i, j): set() for i in V for j in V}
    for i, j in edges:
        off = int(i > 0 and j == 0)
        if i == 0 or j == 0:
            lo, hi = (1, m) if i == j else (off, m+off)
        else:
            lo, hi = 1, m
        edges[i, j] = {v for v in range(n) if lo <= v % N <= hi}
    edges[1, 2].add(0)
    edges[2, 1].add(N)
    ell = [s, 1, 1]
    def game():
        return [[q*len(edges[i, j]) + (ell[i] if i == j else 0)-n for j in V] for i in V]
    E = game()
    for _ in range(depth):
        outer = q+1
        n *= outer
        prefix = set(range(1, n, outer))
        for key in edges:
            edges[key] = prefix | {v*outer for v in edges[key]}
        assert game() == E
    assert 0 < -E[0][0] < E[0][1]+E[1][0]
    assert E == [list(x) for x in zip(*E)]
    scores = [2*row[0]+row[1]+row[2] for row in E]
    tight = (2*t == q+1)
    assert all(v == 0 if tight else v < 0 for v in scores)
    allbits = (1 << n)-1
    def shift(S, d):
        return ((S << d) & allbits) | (S >> (n-d))
    def plus(S, U):
        v = 0
        for d in U:
            v |= shift(S, d)
        return v
    L = sum(1 << i for i in range(0, n, n//s))
    masks = {k: sum(1 << v for v in vals) for k, vals in edges.items()}
    for i, j in edges:
        if i == 0 or j == 0:
            assert shift(masks[i, j], n//s) == masks[i, j]
    P = plus(masks[0, 1], edges[1, 0])
    assert sum(1 << i for i in range(n) if shift(P, i) == P) == L
    assert P.bit_count() == (2*((n//s)//q)+1)*s and n//s % q == t
    for root in V:
        R = [int(i == root) for i in V]
        for _ in range(q):
            R = [plus(R[0], edges[0, j]) | plus(R[1], edges[1, j]) | plus(R[2], edges[2, j]) for j in V]
            assert not (R[root] & (L if root == 0 else 1))
    return int(tight)


def check4():
    rows, completions = window4()
    examined, accepted, layers = atoms4()
    tests = tight = 0
    for q in range(5, 14):
        for t in range(q//2+1, 2*q//3+1):
            for m in (0, 1, 2):
                for depth in range(1 + (m == 0 or (m == 1 and q <= 7)) + (m == 0 and q == 5)):
                    tight += family4(q, t, m, depth)
                    tests += 1
    print("Section 4:", rows, "window rows,", completions, "completions,",
          examined, "mask candidates,", accepted, "critical,", layers,
          "proper layers,", tests, "tower models,", tight, "tight")


def check46():
    from itertools import combinations, product
    # Capped-star inverse step: free internal B with a boundary witness.
    cand = free = viable = outer = 0
    for a, b in [(1, n) for n in (2, 5, 8, 11, 14, 17)] + [(2, 4), (2, 10)]:
        n = a*b
        m = n//3
        pts = list(product(range(a), range(b)))
        plus = [[((x+u) % a)*b+(y+v) % b for u, v in pts] for x, y in pts]
        neg = [(-x % a)*b + (-y % b) for x, y in pts]
        hom = []
        for d in range(2, n+1):
            if n % d or (d < n and d % 3 != 1):
                continue
            for c in range(d):
                if a*c % d:
                    continue
                for v in range(d):
                    if b*v % d:
                        continue
                    img = [(c*x+v*y) % d for x, y in pts]
                    if len(set(img)) == d:
                        hom.append((d, img))
        for A in combinations(range(1, n), m):
            cand += 1
            B = (0,)+A
            bad = {neg[i] for i in A}
            if any(plus[i][j] in bad for i in B for j in B):
                continue
            free += 1
            if not any(len({plus[i][j] for i in B for j in (0,)+X}) == 2*m+1
                       for X in combinations(range(1, n), m)):
                continue
            viable += 1
            for d, img in hom:
                if all((1 <= img[i] <= d//3) == (i in B) for i in range(n) if img[i]):
                    outer += int(d < n)
                    break
            else:
                raise AssertionError((a, b, B))
    for m in range(4):
        for depth in range(3):
            assert family4(3, 2, m, depth) == 1
    checks = 0
    for den in range(1, 31):
        for num in range((den+2)//3):
            for i in range(10):
                for j in range(i+1):
                    if 3*(i+j-1)*(den-num) < 3*den*j+den-3*num:
                        assert i <= 1 and 3*(i+1)*(den-num) > 3*den*i+den-3*num
                    if 3*(i+j)*(2*den-num) < 6*den*j+4*den-3*num:
                        assert i == j == 0
                    checks += 1
    print("Section 4.6:", cand, "candidates,", free, "free,", viable,
          "with witness,", outer, "proper layers,", checks, "support checks, 12 tight models")


def check47():
    # Ineq. (4.16) with lambda = h/s and 3 delta integral.
    checks = 0
    for s in range(1, 32):
        for h in range((s+2)//3):
            for u in range(3):
                if u == 2 and 6*h >= s:
                    continue
                for i in range(15):
                    for j in range(15):
                        if 3*j*(s-h) < (3+u)*s+3*i*h:
                            assert (1+i+j)*h <= s*i+2*h
                            checks += 1
    # Enumerate the single- and double-spoke interval completions.
    shifts = 0
    for m in range(15):
        n = 3*m+2
        for w in range(n):
            X = {(w+i) % n for i in range(m+1)}
            J = set(range(1, m+1))
            T = {j for j in range(n) if all((j+i+x) % n for i in J for x in X)}
            assert T == {(i-w) % n for i in range(m+2)}
            summ = {(x+i-w) % n for x in X for i in range(1, m+2)}
            assert summ == set(range(1, 2*m+2))
            assert {(-x) % n for x in summ}.isdisjoint(range(m+1))
            shifts += 1
    print("Section 4.7:", checks, "threshold comparisons,", shifts, "cyclic shifts")


def check48():
    from itertools import combinations, product
    total = valid = proper = 0
    for a, b in ((1, 2), (1, 5), (1, 8), (2, 4), (1, 11), (1, 14)):
        n = a*b
        m = n//3
        pts = list(product(range(a), range(b)))
        add = [[((x+u) % a)*b+(y+v) % b for u, v in pts] for x, y in pts]
        neg = [(-x % a)*b+(-y % b) for x, y in pts]
        homs = []
        for d in range(2, n+1):
            if n % d or (n > d and d % 3 != 1):
                continue
            for c, e in product(range(d), repeat=2):
                if c*a % d or e*b % d:
                    continue
                h = [(c*x+e*y) % d for x, y in pts]
                if len(set(h)) == d:
                    homs.append((d, h))
        def certified(X, Y, Z):
            for d, h in homs:
                starts = []
                for S in (X, Y, Z):
                    count = [0]*d
                    for x in S:
                        count[h[x]] += 1
                    start = next((i for i in range(d) if count[i] and not count[i-1]), None)
                    if start is None:
                        break
                    u = d//3
                    expected = [m+1-u*(n//d)]+[n//d]*u+[0]*(d-1-u)
                    if count[start:]+count[:start] != expected:
                        break
                    starts.append(start)
                if len(starts) == 3 and sum(starts) % d == int(n == d):
                    return d
            raise AssertionError((a, b, X, Y, Z))
        sets = [(0,)+X for X in combinations(range(1, n), m)]
        for X in sets:
            for Y in sets:
                total += 1
                pair = {add[x][y] for x in X for y in Y}
                if len(pair) != 2*m+1:
                    continue
                Z = [neg[i] for i in range(n) if i not in pair]
                if len({add[w][z] for w in pair for z in Z}) != n-1:
                    continue
                valid += 1
                proper += int(certified(X, Y, Z) < n)
    print("Section 4.8:", total, "normalized pairs,", valid, "critical triples,", proper, "proper layers")


def check49():
    from itertools import combinations
    # Threshold and interval calculations in a tight outer quotient.
    counts = intervals = tests = 0
    for den in range(1, 49):
        for holes in range((den+5)//6):
            for j in range(1, 17):
                for k in range(17):
                    if 2*(den*(k-1)-(j+k-1)*holes) < den:
                        assert k <= j
                        assert den*(1-j)+(j+k)*holes <= 2*holes
                    counts += 1
    for u in range(1, 6):
        n = 3*u+1
        for J in combinations(range(1, n), u):
            if any((-x) % n in J for x in J):
                continue
            Tstar = [y for y in range(n) if all((x+y) % n <= 2*u for x in (0,)+J)]
            if len(Tstar) < u+1:
                continue
            assert set(J) in (set(range(1, u+1)), set(range(n-u, n)))
            if n-1 in J:
                assert u in Tstar and n-u in J
            else:
                assert Tstar == list(range(u+1))
                for G in (range(1, u+1), range(u+1)):
                    P = {x+y for x in range(1, u+1) for y in G}
                    if len(G) > u:
                        assert P == set(range(1, 2*u+1))
                    else:
                        assert P == set(range(2, 2*u+1))
            intervals += 1
    # Concrete lifted forward triangles with a cyclic bottom. Exhaust
    # internal masks of the relevant sizes. Take the largest reverse
    # compatible with that mask and a single forward occurrence.
    for u, z, s in [(1, 2, 1), (2, 2, 1), (1, 2, 2), (1, 5, 1)]:
        Z, M = z*s, 3*u+1
        n = Z*M
        add = [[((x//Z+y//Z) % M)*Z+(x+y) % Z for y in range(n)] for x in range(n)]
        neg = [(-(x//Z)) % M*Z+(-x) % Z for x in range(n)]
        assert all(add[x][neg[x]] == 0 for x in range(n))
        m = z//3
        mask = set(range(Z, (u+1)*Z)) | {t for t in range(Z) if t % z <= m}
        last = set(range(Z, (u+1)*Z)) | {t for t in range(Z) if 1 <= t % z <= m+1}
        triple = {add[add[x][y]][w] for x in mask for y in mask for w in last}
        assert triple == set(range(n)) - set(range(0, Z, z))
        for width in range((n-1)//3+1):
            deficit = n-1-3*width
            if deficit >= 3*s:
                continue
            for H in combinations(range(1, n), width):
                if any(neg[x] in H for x in H):
                    continue
                if any(neg[add[x][y]] in H for x in H for y in H):
                    continue
                reverse = set(range(n)) - {neg[add[x][y]] for x in mask for y in (0,)+H}
                if 3*len(reverse)-n > -2*s:
                    assert {x//Z for x in H if x >= Z} == set(range(1, u+1))
                    assert all(y//Z <= u for y in reverse)
                tests += 1
    print('Section 4.9:', counts, 'threshold checks,', intervals, 'interval cases,',
          tests, 'lifted edge checks')


# Section 5. Triangle charges, lifted subgroup costs, and bottom completions.
def check5():
    rows = low = tests = 0
    large_reverse = set()
    for q in range(6, 101):
        r, e = divmod(q, 3)
        for t in range(q):
            for c in range(1, 2*q+1):
                x = q-t
                if r*c > t-1:
                    if not e:
                        continue
                    J = (r*c-t+e)//e
                    assert 3*r*(c+3*J) >= q*(c+2)-3*t
                else:
                    assert 1 <= c <= 3
                    if c >= 2:
                        for extras in product(range(c), repeat=3):
                            if sum(extras) > c-1:
                                continue
                            F = sorted((x+q*h for h in extras), reverse=True)
                            if prod(F) <= (r*c)**3:
                                continue
                            assert sorted(extras) == [0, c-2, 1]
                            assert q == 3*r+2 and t == r*c+1
                            assert F[1]*F[2] <= t*r*c
                            large_reverse.add((q, t, c))
                    if c > 1 or t < q-1:
                        assert t-1-c < q-3
                rows += 1
        for t in range(r+1, q-r):
            for w in range(2, t+1):
                for d in range(2, w+1):
                    if w % d == 0:
                        assert 3*(w//d)+d-1 <= q
            for c0 in range(1, t//2+1):
                assert 3*c0+1 <= q
                for a in range(1, c0):
                    j = (c0+a-1)//a
                    assert 1 <= q+c0-j*(3+a) <= q-3*j
            for k in range(1, q+1):
                if k*(q-4) < 2*(q-t):
                    assert (k*(q-1)) % q != t
                for u in range(1, k):
                    if (q*u+t) % k == 0 and (q*u+t)//k >= 2:
                        assert q*u+t-k >= q-t
            if 2*t > q:
                continue
            assert q-2*t <= r and 2*(q-2*t+1) <= q
            for a in range(1, t):
                j, f = divmod(t-1, a)
                assert 2*j+3*(f+1) <= q or (a == 1 and 2*t == q)
            for m in (1, 2, 5, 23):
                n = q*m+t
                for a in range(2, t):
                    j = (t+a-1)//a
                    if (q, t, a) == (6, 3, 2):
                        assert 2*(3*m+1) < n and (3*m+1)+(3*m+2) == n
                    else:
                        assert 3*j+a-1 <= q and 0 <= n-j*(3*m+a) <= (q-3*j)*m
                for a in range(1, t-1):
                    j = (t-2+a)//a
                    if q-2*j < 3:
                        assert a == 1 and q == 2*t and t*(2*m+1) == n
                    else:
                        assert 1 <= n-j*(2*m+a) <= (q-2*j)*m+1
                    tests += 1
                low += 1
    assert large_reverse == {(8, 5, 2), (11, 7, 2)}
    for q, t, c in large_reverse:
        r = q//3
        for a in range(2, 251):
            k = q*a-t
            u = k-a
            assert k >= q*(a-1)+1 and 2*u+1 >= k and 2*(k-a+2) > k+a-1
            for v in (0, 1, 7):
                m = k*v+u
                assert q*m+t == k*(r*(3*v+3)+2*v+1)
                assert q*m+t-r*(3*m+c) == 2*m+1
                assert (v+1)*k-m-2 == a-2
                assert (v+2)*k-m-1 == k+a-1
                assert (2*v+2)*k-2*m-2 == 2*a-2
    # Integer lifts in the order 6m+3 bottom. Normalize a tuple at the
    # upper endpoint and explicitly test all possibilities for m=1,2.
    for m in (1, 2):
        n = 6*m+3
        masks = [(0,)+A for A in combinations(range(1, 3*m+2), m)]
        for X, Y, Z in product(masks, repeat=3):
            R = {(3*m+2-x-y-z) % n for x in X for y in Y for z in Z}
            if len(R) == 3*m+1 and R <= set(range(1, 3*m+3)):
                assert any((-x) % n in R for x in R)
    print("Large reverse exclusions", sorted(large_reverse))
    # A nontrivial period, optionally with a tight outer layer. The
    # model has masks of starts 0,0,1; opposite masks avoid the starts.
    models = 0
    for q in (6, 7, 8, 9, 10, 11, 12, 13, 14, 17):
        for t in range(q//3+1, q//2+1):
            for m in (0, 1):
                for depth in (0, 1):
                    n = (q*m+t)*2
                    forward = {(0, 1), (1, 2), (2, 0)}
                    masks = {}
                    for i, j in product(range(3), repeat=2):
                        a = int(i >= j)
                        masks[i, j] = {h+u*(n//2) for h in range(a, a+m+int((i, j) in forward))
                                       for u in range(2)}
                    if depth:
                        masks = {ij: {x*(q+1) for x in X} | set(range(1, n*(q+1), q+1))
                                 for ij, X in masks.items()}
                        n *= q+1
                    def add(X, Y):
                        return {(x+y) % n for x in X for y in Y}
                    T = add(add(masks[0, 1], masks[1, 2]), masks[2, 0])
                    assert sum({(x+y) % n for x in T} == T for y in range(n)) == 2
                    for i in range(3):
                        walk = [{0} if j == i else set() for j in range(3)]
                        for _ in range(q):
                            walk = [set().union(*(add(walk[k], masks[k, j]) for k in range(3)))
                                    for j in range(3)]
                            assert 0 not in walk[i]
                        assert 1 + q*sum(len(masks[i, j]) for j in range(3)) <= 3*n
                    models += 1
    print("Triangle charge rows, bottom rows, pair completions, models", rows, low, tests, models)


# Sections 6 and 7. Exact local matrices and a cyclic position graph encode
# the large examples without allocating a quadratic matrix on all vertices.
from fractions import Fraction as F67
from itertools import product as product67


def _indices67(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word -= low


def _proj67(weights, vectors):
    """Weighted Gram reduction including singular lists."""
    def dot(x, y):
        return sum(w * a * b for w, a, b in zip(weights, x, y))

    basis = []
    for v in vectors:
        for u in basis:
            t = dot(u, v) / dot(u, u)
            v = tuple(x - t*y for x, y in zip(v, u))
        if dot(v, v):
            basis.append(v)
    res = (1,)*len(weights)
    for u in basis:
        t = dot(u, res) / dot(u, u)
        res = tuple(x - t*y for x, y in zip(res, u))
    assert all(dot(res, u) == 0 for u in vectors)
    return res, dot(res, res)


def _small67():
    # The regular 2 by 2 binary matrices, in row-major order.
    regs = [tuple((b >> i) & 1 for i in range(4)) for b in (0, 6, 9, 15)]
    oriented = [(x, y) for x in regs for y in regs
                if not any(x[i] and y[i] for i in range(4))]
    weights = tuple(F67(i, 20) for i in (1, 2, 3, 4, 4, 3, 2, 1))
    gn = tn = 0
    for x, y in oriented:
        xy = x + y
        # Two opposite blocks at q=2. All regular 2x2 arrays are symmetric.
        masks = [i for i, hit in enumerate(y+x) if hit]
        for sel in range(1 << len(masks)):
            word = [masks[j] for j in _indices67(sel)]
            # Nonorthogonal spans of successive partial sums.
            vs = [tuple(int(i in word[:a+1]) for i in range(8))
                  for a in range(len(word))]
            for offset in (0, 4):
                for coeff in ((1, 1, -1, -1), (1, -1, 1, -1)):
                    vs.append(tuple(F67(coeff[i % 4], 1)/weights[i]
                                    if offset <= i < offset+4 else 0 for i in range(8)))
            if sum(x) == sum(y):
                vs.append(tuple(F67(1 if i < 4 else -1, 1)/weights[i] for i in range(8)))
            res, ub = _proj67(weights, vs)
            gap = ub - F67(sum(xy), 8)
            assert gap == sum(w*(t-u)**2 for w, t, u in zip(weights, res, xy))
            assert (gap == 0) == (res == xy)
            gn += 1
        for u, v in product67(range(16), repeat=2):
            # Two exceptional steps with a possible zero-length closing walk.
            c = [max(((b >> i) & 3).bit_count() for i in (0, 2)) for b in (u, v)]
            g = [max(0, sum(m)//2 - cap) for m, cap in zip((x, y), c)]
            starts = set()
            actual = allowed = 0
            for i, j, k in product67(range(2), repeat=3):
                ij, jk = 2*i+j, 2*j+k
                if x[ij] and not (u >> ij) & 1:
                    starts.add(j)
                if not ((u >> ij) & 1 or (v >> jk) & 1):
                    allowed += i != k
                    actual += x[ij]*y[jk]
            low = 2*g[0]*g[1]
            sat = all(sum(x[2*i+h]*((u >> (2*i+h)) & 1) for h in range(2)) == c[0]
                      for i in range(2))
            sat &= all(sum(y[2*j+h]*((v >> (2*j+h)) & 1) for h in range(2)) == c[1]
                       for j in starts)
            assert low <= actual <= allowed
            assert (actual == low) == (sat if low else actual == 0)
            tn += 1
    return gn, tn


def _reach67(out, start, steps):
    row = 1 << start
    for unused in range(steps):
        nxt = 0
        for x in _indices67(row):
            nxt |= out[x]
        yield nxt
        row = nxt


def _circulant67(n, d):
    return [sum(1 << ((i+j) % n) for j in range(1, d+1)) for i in range(n)]


def _boundary67(q, j):
    d = 2*j+1
    n = q*d+1
    m = n//2
    out = _circulant67(n, d)
    power = list(_reach67(out, 0, q))
    assert all(not (v & 1) for v in power)
    assert 1 + q*d == n
    seen = 0
    for v in power[:-1]:
        seen |= v
    slots = [t for t in range(1, n, 2) if not (seen >> (n-t)) & 1]
    assert slots == list(range(1, d+1, 2))
    # Count every tuple left by the forbidden-coordinate projection.
    closing = 1
    for v in power[:-2]:
        closing |= v
    allowed = [(x, y, z) for x in range(0, n, 2) for y in range(1, n, 2)
               if (y-x) % n in slots[j:] for z in range(0, n, 2)
               if (z-y) % n in slots[j:] and not (closing >> ((x-z) % n)) & 1]
    assert len(allowed) == m
    assert F67(len(allowed), m**3) == F67(len(slots)-j, m)**2
    assert q*len(slots)-m == m-1-q*j > 0


def _prime67(out):
    # The outer digraph is circulant, so it suffices to close pairs (0,x).
    n = len(out)
    inc = [sum(1 << j for j, row in enumerate(out) if (row >> i) & 1) for i in range(n)]
    full = (1 << n)-1
    split = [(out[0]^out[x]) | (inc[0]^inc[x]) for x in range(n)]
    for x in range(1, n):
        seen = 1
        todo = 1 << x
        while todo and seen != full:
            k = (todo & -todo).bit_length()-1
            seen |= 1 << k
            todo = (todo | split[k]) & ~seen
        assert seen == full


def _labels67(k, p, q, L, color):
    # Store each local block exactly, including individual missing-label arcs.
    C = 8*q*L+1
    b = [1 << i for i in range(k)]
    m = [a*C for a in b]
    intervals, inc, joins, rev = {}, {}, {}, {}
    for i, size in enumerate(m):
        width = 8*L*b[i]
        rows = _circulant67(size, width)
        intervals[i] = rows
        inc[i] = [sum(1 << ((z-t) % size) for t in range(1, width+1))
                  for z in range(size)]
        assert all(row.bit_count() == width for row in rows+inc[i])
        assert all(not (row & 1) for row in _reach67(rows, 0, q))
    for i, j in product67(range(k), repeat=2):
        rows = [(1 << m[j])-1]*m[i]
        cols = [(1 << m[i])-1]*m[j]
        if i != j:
            for y in range(m[j]):
                xlab = (y//b[j] + y % b[j]) % C
                for x in range(b[i]*xlab, b[i]*(xlab+1)):
                    rows[x] ^= 1 << y
                    cols[y] ^= 1 << x
        joins[i, j] = rows
        rev[i, j] = cols
        assert all(row.bit_count() == m[j] - (i != j)*b[j] for row in rows)
        assert all(col.bit_count() == m[i] - (i != j)*b[i] for col in cols)
        # A local step followed by this join covers a full target position.
        assert intervals[i][0].bit_count()+cols[0].bit_count() > m[i]
    for i, j, z in product67(range(k), repeat=3):
        assert joins[i, j][0].bit_count()+rev[j, z][0].bit_count() > m[j]
    for i in range(k):
        j = (i+1) % k
        assert len(set(zip(joins[i, j], rev[j, i]))) == m[i]
    z = k-1
    diff = ((intervals[z][0] & intervals[z][1]).bit_count()
            - (inc[z][0] & inc[z][1]).bit_count())
    for i in range(k):
        times = color.count(i) - (i == z)
        diff += times*((joins[z, i][0] & joins[z, i][1]).bit_count()
                       - (rev[i, z][0] & rev[i, z][1]).bit_count())
    assert diff == sum(color.count(i)*b[i] for i in range(z)) > 0
    return joins, rev, intervals


def _example67(family, k, p, L):
    if family == 1:
        color = [v for i in range(k-1) for v in (i, i, k-1, i, k-1, i, k-1)]
        color += [k-1]*(p-len(color))
        s = 3
    else:
        color = (list(range(k)) + [k-1])*(p//(k+1))
        s = k+2
    assert len(color) == p
    ell = list(map(color.count, range(k)))
    q = p+s
    C, r, d = 8*q*L+1, q-1, p-1
    M = p*r
    assert M == q*d+s
    out = _circulant67(M, d)
    if L == 1:
        _prime67(out)
    joins, rev, intervals = _labels67(k, p, q, L, color)
    typ = color*r
    parts = [sum(1 << j for j, z in enumerate(typ) if z == i) for i in range(k)]
    sizes = [len(intervals[i])*slots.bit_count() for i, slots in enumerate(parts)]
    B = []
    for i in range(k):
        row = [joins[i, z][0].bit_count()*(ell[z]-(z == i))
               + (i == z)*intervals[i][0].bit_count() for z in range(k)]
        assert all(row[z] == (ell[z]-(z == i))*rev[z, i][0].bit_count()
                   + (i == z)*intervals[i][0].bit_count() for z in range(k))
        B.append(row)
    assert len(set(map(sum, B))) == k
    H = [[r*(F67(q*B[i][j]+(i == j), sizes[j])-1) for j in range(k)] for i in range(k)]
    assert all(H[i][j] == H[j][i] == 1-F67(q, C) > 0
               for i in range(k) for j in range(k) if i != j)
    assert sum(row[-1] for row in H) > 0
    assert sum(row[0]*sz for row, sz in zip(H, sizes)) > 0
    # Count all reachable and candidate positions, with translation by p.
    extras = [0]*M
    avail = [[[] for j in range(k)] for i in range(k)]
    total = [F67(0)]*q
    powers = list(_reach67(out, 0, q))
    assert not any(row & 1 for row in powers)
    assert all((out[x] >> ((x+1) % M)) & 1 for x in range(M))
    seen = 0
    for t in range(1, q):
        seen |= powers[t-1]
        assert seen == (1 << (d*t+1))-2
        if k == 2:
            # For t=1 include the individual omitted arcs. At t>=2
            # the composed label matrices fill every attainable offset.
            if t == 1:
                total[t] = F67(C-1, C*r)
            else:
                for a, i in enumerate(color):
                    row = (seen << a) | (seen >> (M-a))
                    total[t] += F67((row & parts[1-i]).bit_count(), 2*ell[i]*ell[1-i]*r)
    reach_rev = sum(1 << ((-x) % M) for x in _indices67(seen))
    for a, i in enumerate(typ):
        row = (reach_rev << a) | (reach_rev >> (M-a))
        for j in range(k):
            if i == j:
                continue
            candidates = parts[j] & ~row
            extra = candidates & ~out[a]
            extras[a] |= extra
            assert (out[a] & parts[j]).bit_count() == ell[j]
            avail[i][j].append(F67(candidates.bit_count(), r*ell[j]))
            assert all(d+2 <= (x-a) % M <= d+s-1 for x in _indices67(extra))
    old = [row[:] for row in H]
    new = [row[:] for row in H]
    for i, j in product67(range(k), repeat=2):
        if i == j:
            continue
        f = avail[i][j]
        old[i][j] = r*(q*sum(f)/len(f)-1)
        if family == 1:
            assert min(f) == F67(1, r)
            assert old[i][j] == 1 + F67(3*q*(max(i, j) == k-1), ell[i]*ell[j])
        else:
            assert set(f) == {F67(p+k+1, p*r)}
            assert old[i][j] == 1+F67(q*(k+1), p)
        new[i][j] = 1
    assert all(sum(v*x for v, x in zip(row, ell)) > 0 for row in old)
    assert all(sum(v*x for v, x in zip(row, ell)) < 0 for row in new)
    if family == 2:
        a = (s+1)//2
        for u in range(M):
            endpoints = list(_reach67(extras, u, a))[-1]
            assert endpoints and all((powers[q-a-1] >> ((u-z) % M)) & 1
                                     for z in _indices67(endpoints))
    if k == 2:
        start = 6 if family == 1 else 1
        assert color[start] == 1
        end = 0
        for v in _indices67(out[start] & parts[0]):
            end |= out[v] & parts[1]
        assert F67(end.bit_count(), r*ell[1]) < F67(3, q+q//2+1)
        for t in range(1, q):
            b = (q-1-t)//2
            cap = (1-total[t]+total[1])/(b+2)
            assert q*cap > 1 and (r*(q*cap-1))**2 > H[0][0]*H[1][1]
    return sum(sizes)


def check67():
    g, t = _small67()
    for q, j in product67(range(3, 14, 2), range(1, 4)):
        _boundary67(q, j)
    examples = [(1, 2, 14), (1, 3, 14), (2, 2, 15), (2, 3, 16)]
    sizes = [_example67(f, k, p, L) for f, k, p in examples for L in (1, 2)]
    print('Sections 6-7:', g, 'Gram tests,', t, 'tensor tests, 18 tight cycles,',
          len(sizes), 'compressed graphs, orders', sizes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check12()
    check3()
    check38()
    checkq3()
    checkcycle()
    check_unrestricted()
    check4()
    check46()
    check47()
    check48()
    check49()
    check5()
    check67()
    print("PASS: all Pillar 84 exact checks")
