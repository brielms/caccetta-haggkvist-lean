"""Deterministic arithmetic checks for the accompanying paper proofs.

Run with -u -B -W error. Only the Python standard library is used.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt, lcm


def finite_shadow():
    # The small-order local test is justified in the report. Check its
    # polynomial by interpolation (degrees at most 4 in each parameter).
    for t, j in product(range(5), repeat=2):
        a = t + 3
        r = 2*a - 1 + j
        f = Q(a, a-1)*(Q(a, 4)+Q(t, 2)-Q(t*t, 4*(r-1)))
        poly = (5*t+10)*j*j+(8*t*t+38*t+56)*j+24*t+64
        assert (Q(5*r+1, 16)-f)*16*(a-1)*(r-1) == poly

    def low(x, h):
        s, b, w = r-h, x-h, r-x
        p = x*(x-2*h-1)//2
        v = s*(x*(x*x//4)+x*p-m*x*(x-1))-p*p
        if p < 0 or v < 0:
            return 2*r*r  # impossible rectangle
        return max(x*m, x*(x+1)//2, x*b-(b*p+isqrt(b*w*v))//s)

    checked = 0
    for r in range(1, 320):
        m = min((623*r+1999)//2000, 1+(153*r+499)//500)
        if 16*m >= 5*r:
            continue
        for x in range(1, r-m+1):
            for z in range(1, r-m+1):
                h = x+z-r
                target = 2*r*(r+1)+7*r*h
                if 4*m*(2*x+z) >= target:
                    continue
                checked += 1
                assert 4*(2*low(x, h)+low(z, h)) >= target, (r, x, z)

    # Coordinates have denominator grid. Every lower bound returned by
    # box_low is in units of 1/grid, including the downward rounding.
    grid, cutoff, K, unit = 2**19, 320, 306000, 10**6
    nodes = 0
    depth = 0

    def box_low(a, z, step):
        num = ((10*grid-a-9*z)*unit-16*K*grid)*a*cutoff
        num += max(0, 5*grid-20*a)*grid*unit
        if num < 0:
            return 10*grid
        s = 2*grid-a-z
        base = (grid-z-step)*(2*grid-a)//(2*s)
        err = isqrt((grid-z)*(grid-a)*num//(s*16*unit*a*cutoff))+1
        return max(K*a//unit, a*(base-err)//grid)

    def visit(a, z, step, level):
        nonlocal nodes, depth
        nodes += 1
        depth = max(depth, level)
        if max(a, z)*unit > (unit-K)*grid:
            return
        target = 2*(cutoff+1)*grid+7*cutoff*(a+z+2*step-grid)
        if 4*cutoff*K*(2*a+z) >= unit*target:
            return
        if min(a, z) > 0:
            if 4*cutoff*(2*box_low(a, z, step)+box_low(z, a, step)) >= target:
                return
        assert step > 1, (a, z, step)
        half = step//2
        for i, j in product((a, a+half), (z, z+half)):
            visit(i, j, half, level+1)

    visit(0, 0, grid, 0)
    assert checked == 526694
    print("finite shadow: size pairs, dyadic nodes, depth =", checked, nodes, depth)


def constants():
    # Section 3, including independent concavity in h and w.
    m = Q(5, 18)
    L, S, R = 2*m-Q(1, 8), 2-16*m/5, 2-4*m
    H, W, rho = Q(".053"), Q(".18"), Q(".9")
    assert (2+2*H-S)**2 > S*R and R-(2-S)**2/S < W
    assert Q(1, 18)-H > Q(".002") and L-Q(1, 3) > Q(".097")
    assert Q(8, 9)/(1-L+Q(1, 8)) > Q(5, 4)
    sig = 2/S-1-1/(16*rho)
    tau = sig+1/(8*rho)
    fs, ft = sig*(sig+2), tau*(tau+2)
    k0 = L-rho*R+4*rho*sig-rho*(fs+ft)*S/2
    assert k0 == Q(2039, 129600) > Q(".015")
    assert 4*rho*sig == Q("2.63") and 4*rho*tau-1 > 2
    assert rho*(fs-(ft-fs)/8) > Q("1.73")
    assert (1-L)*5/8/(4*Q("1.73")) < Q(".052")
    assert Q(5, 4)*Q(9, 8)*Q("2.63")-Q(25, 32)*Q("2.63")**2 < 0
    vals = []
    for h, w in product((0, H), (0, W)):
        u = Q(".015")+Q("2.63")*h+Q(".15")*w
        vals.append(Q(5, 4)*((L+9*h*Q(1, 8))*u-Q(".052")*w)
                    -Q(25, 32)*(u+Q(".052"))**2-h)
    assert min(vals) > Q(".003")
    print("matching: smallest corner margin =", min(vals))

    m = Q(".288")
    R, S = 2-4*m, 2-16*m/5
    assert R == Q(".848") and S == Q("1.0784")
    for s, v in [("1.0392", ".989"), ("1.0542", ".9999"), ("1.0544", "1")]:
        assert (2*Q(v)-Q(s))**2 > R*Q(s)
    assert R < Q(".9")**2*Q("1.0542")
    d, dp = Q(".511975"), Q(".4951")
    for s, a in [(Q("1.0392"), dp), (Q("1.0542"), d)]:
        assert s/2-5*(S-s)/8 >= a
    assert (2-d-dp)/4 < m and (1-2*m)/(1-m) < Q(".596")
    assert Q(".596")-dp <= Q(".101")
    assert Q(".75")-Q(".101")/d > Q(".55")
    eta = 5*(S-Q("1.0542"))/8
    assert eta == Q(".015125")
    cap = Q(".0542")+eta/Q(".55")**2
    assert cap+Q(".011") <= d*(1-Q(".774"))
    assert cap <= d*(1-Q(".796"))
    assert m-eta/Q(".274")**2 > S-1
    a = Q(".725")*Q("1.6")
    t = Q(".011")*Q(".45")*Q(".296")**2
    b, c = -t/Q(".274")**2-Q(".725")*Q(".024"), t*m
    assert b*b < 4*a*c
    print("shadow: discriminant =", b*b-4*a*c)

    # Section 5, rational upper bound pi < 22/7.
    for u in map(Q, range(5)):  # polynomial of degree four
        assert 2+11*u*u-4*u**4-9*u == (1-u)*(2*u-1)**2*(u+2)
    assert 1-4*Q(24999, 200000) == Q(".50002")
    T, ip = Q(".500021"), Q(".333332")
    gap = Q(".000016")
    assert 2*ip**2/T > Q(".44") and 2*T/3-ip <= gap
    assert Q(2, 3)-gap/Q(".44") > Q(".6666")
    assert (1-2*Q(".6666")**2)/2 < Q(".24")**2
    assert gap/(Q(2, 3)-Q(".24")) < Q(".00004")
    assert 3*ip/2-Q(".00004") > Q(".4999")
    assert Q(".00004")/2 < Q(".0045")**2
    assert (Q(".4999")-Q(".45"))/(Q(".501")-Q(".45")) > Q(8, 9)
    assert Q(".45")**2/2 > Q(".30")**2
    assert (Q(".501")*Q(22, 7)/8)**2 < (Q(".5")-9*Q(".0045"))**2*Q(".4999")/2
    assert gap/Q("1.2") < Q(2, 100*9**3)
    print("spectral: angular and triangle inequalities OK")

    # Section 6 after dividing by the indicated powers of K >= 1.
    assert 29000-6 >= 28672 and 7600-6 >= 7456
    assert Q(3, 8)+Q(1, 12)+Q(12, 7456) < Q(1, 2)
    assert 4*56*128 <= 28672 and 4*65*24 <= 28672 and 4*49*96 <= 28672
    assert 4*224*8 <= 7456 and 4*233*8 <= 7456

    # Theorem 7 and its finite forward-order bound.
    ratio = Q(2, 23)
    assert 7*ratio/4+ratio*ratio/4 < Q(47, 300)
    for t in range(3, 201):
        cutoff = Q(t, 5)
        forward = sum((t-i)*(1-i/cutoff) for i in range(1, t//5+1))
        assert forward <= Q(7, 75)*t*t-Q(t, 2)+Q(3, 4)


def rot(n):
    return {(i, (i+d) % n) for i in range(n) for d in range(1, (n+1)//2)}


def data(T):
    E = sorted(T)
    n = 1+max(max(e) for e in T)
    assert len(E) == comb(n, 2) and all(i != j and (j, i) not in T for i, j in E)
    ix = {e: i for i, e in enumerate(E)}
    C = [(ix[a, b], ix[b, c], ix[c, a]) for a, b in E if a < b
         for c in range(a+1, n) if (b, c) in T and (c, a) in T]
    score = [2*sum(i == u for i, _ in E)-(n-1) for u in range(n)]
    sign = [[int((i, j) in T)-int((j, i) in T) for j in range(n)] for i in range(n)]
    count = [0]*len(E)
    for tri in C:
        for k in tri:
            count[k] += 1
    for k, (i, j) in enumerate(E):
        dot = sum(a*b for a, b in zip(sign[i], sign[j]))
        assert dot == n-4*count[k]-score[i]+score[j]
    assert 24*len(C) == n**3-n-3*sum(t*t for t in score)
    return E, C


def lp(T, den, x, weights, theta, point=False, drop=False):
    E, C = data(T)
    assert len(E) == len(x) and all(0 <= t <= den for t in x)
    assert min(weights) >= 0 and len(weights) == (len(C) if point else len(E))
    assert not drop or x[0] == 0
    theta = [-t for t in theta]  # stored equality prices use incoming minus outgoing
    n = len(theta)
    assert n == max(max(e) for e in T)+1
    div = [0]*n
    used, cover = [0]*len(E), [0]*len(E)
    cost = 0
    for i, (a, b) in enumerate(E):
        div[a] += x[i]
        div[b] -= x[i]
    assert not any(div)
    for j, tri in enumerate(C):
        mass = sum(x[i] for i in tri)
        price = weights[j] if point else sum(weights[i] for i in tri)
        cost += price
        if point:
            assert mass <= den
        for i in tri:
            used[i] += mass-den
            cover[i] += price
    if not point:
        assert max(used) <= 0
    cost += sum(max(0, 2*den+theta[a]-theta[b]-cover[i])
                for i, (a, b) in enumerate(E) if not drop or i != 0)
    assert cost == 2*sum(x), (cost, 2*sum(x))
    return Q(cost, den)


def examples():
    T = {(1, 3), (4, 0), (2, 1), (3, 4), (1, 5), (5, 4), (0, 3),
         (4, 2), (0, 2), (0, 5), (1, 0), (3, 2), (4, 1), (3, 5), (5, 2)}
    a = lp(T, 28, [0,18,2,13,13,0,15,0,3,28,7,11,3,12,18],
           [60,45,0,0,0,21,0,39,0,0,0,10,0,0,23], [33,29,-35,22,21,0])
    b = lp(T, 11, [0,7,1,5,5,0,6,0,1,11,3,4,1,5,7],
           [20,20,6,18,0,12,28], [16,18,-10,14,12,0], point=True)
    assert a == Q(143, 14) and b == Q(112, 11)
    E, C = data(T)
    for k in range(1, 1 << len(E)):
        if any(sum((k >> i) & 1 for i in tri) > 1 for tri in C):
            continue
        bal = [0]*6
        for i, (x, y) in enumerate(E):
            if k >> i & 1:
                bal[x] += 1
                bal[y] -= 1
        assert any(bal)
    print("six-vertex optima: averaged, pointwise, binary =", a, b, 0)
    parts = [[0, 1], [2], [3], [4], [5]]
    T = {(0, 1)} | {(x, y) for i, j in rot(5) for x in parts[i] for y in parts[j]}
    a = lp(T, 3, [2,1,0,2,1,2,1,2,1,1,0,2,2,1,0],
           [0,0,6,0,0,0,0,0,0,0,6,0,0,0,6], [0,-6,-6,-6,0,0])
    b = lp(T, 6, [0,3,1,3,1,4,2,4,2,1,1,4,3,3,0],
           [0,0,0,0,0,0,2,8,2,0,0,0,0,0,18], [-10,-10,-20,-12,-8,0], drop=True)
    assert a == 12 and b == Q(32, 3)
    print("split P5: unrestricted, internally balanced =", a, b)


def nod():
    X, Z, H = range(1, 4), range(4, 7), range(7, 11)
    T = {(0, i) for i in [4,5,6,9,10]} | {(i, 0) for i in [1,2,3,7,8]}
    T |= set(product(X, Z)) | set(product(Z, H)) | set(product(H, X))
    T |= {(i+k, j+k) for i, j in rot(3) for k in (1, 4)}
    T |= {(8,7), (9,10), (7,9), (10,7), (9,8), (10,8)}
    E, C = data(T)
    assert all(sum(a == i for a, _ in E) == 5 for i in range(11))
    assert {y for a, y in T if a == 0 and any((y, x) in T for x in X)} == {9, 10}
    mat = [(i,j,k) for a,b,c in C for i,j,k in ((a,b,c),(b,c,a),(c,a,b))]
    full = {4,7,12,18,26,33,44,57,82,91,114,122,130,161,162,163}
    half = {45,46,47,60,63,65,68,74,80,96,101,105,107,110,113,
            135,139,143,149,151,153,156,157,158}
    row, col, cov = ([0]*len(E) for _ in range(3))
    for t, (i, j, k) in enumerate(mat):
        w = 2*(t in full)+(t in half)
        row[i] += w
        col[j] += w
        cov[i] += w
        cov[k] += w
    assert max(row) <= 2 and max(col) <= 2 and min(cov) >= 2
    av = lp(T, 627, [528]*3+[0,0]+[528,209,143,143,143]*3
            +[209,132,66,341,418]*3+[0,341,341,341,0,0,418,418,418,99,
                                     132,132,132,528,99,66,66,66,528,627],
            [372]*4+[0]+[288,418,0,0,0]*3+[418,264,0,0,370]*3
            +[288,0,0,0,1530,0,356,356,356,0,264,264,264,0,42,0,0,0,0,0],
            [102]+[144]*6+[606,330,-318,0])
    pt = lp(T, 2640, [2107]*3+[0,0]+[2053,880,640,640,640]*3
            +[880,533,371,1413,1710]*3+[0,1467,1467,1467,0,162,1629,1629,
                                        1629,591,587,587,587,2049,429,290,
                                        290,290,2211,2478],
            [5280,0]*3+[5280]*3+[0]*5+[5280]*2+[880,1760]*18+[5280,7920,7920],
            [0]*7+[2640,0,-2640,0], point=True)
    assert av == Q(808,19) and pt == 42
    print("regular T11 optima: averaged, pointwise =", av, pt)
    print("T11 noD: local Hall failure and exact shadow coverage OK")


def simplex(rows, r):
    """Maximize twice the sum, nonnegative variables and <= rows with b>=0.

    All tableau entries share the positive denominator den. Bland's rule
    chooses the entering column and resolves minimum ratio ties.
    """
    m = len(rows)
    a = [row[:-1]+[int(i == j) for j in range(m)]+[row[-1]]
         for i, row in enumerate(rows)] + [[-2]*r+[0]*(m+1)]
    basis = list(range(r, r+m))
    den = 1
    while True:
        col = next((k for k, t in enumerate(a[-1][:-1]) if t < 0), None)
        if col is None:
            break
        idx = min((i for i in range(m) if a[i][col] > 0),
                  key=lambda i: (Q(a[i][-1], a[i][col]), basis[i]))
        q = a[idx][col]
        for i, row in enumerate(a):
            if i == idx:
                continue
            v = row[col]
            new = []
            for t, u in zip(row, a[idx]):
                y, rem = divmod(q*t-v*u, den)
                assert not rem
                new.append(y)
            a[i] = new
        den = q
        basis[idx] = col
    x = [0]*r
    for i, j in enumerate(basis):
        if j < r:
            x[j] = a[i][-1]
    z = a[-1][r:r+m]
    assert min(x+z) >= 0
    assert all(sum(t*u for t, u in zip(x, row)) <= den*row[-1] for row in rows)
    assert all(sum(t*row[j] for t, row in zip(z, rows)) >= 2*den for j in range(r))
    assert sum(t*row[-1] for t, row in zip(z, rows)) == 2*sum(x)
    return Q(2*sum(x), den)


def cyclic_sweep():
    count = tight = local = 0
    for r in range(1, 11):
        n = 2*r+1
        for signs in product((-1, 1), repeat=r-1):
            steps = [1]+[(i*t) % n for i, t in enumerate(signs, 2)]
            idx = {s: i for i, s in enumerate(steps)}
            rows, graph = [], []
            for i, a in enumerate(steps):
                row, neigh = [0]*(r+1), []
                for j, b in enumerate(steps):
                    k = idx.get((-a-b) % n)
                    if k is not None:
                        row[i] += 1
                        row[j] += 1
                        row[k] += 1
                        row[-1] += 1
                        neigh.append(j)
                rows.append(row)
                graph.append(neigh)
            rows += [[int(i == j) for i in range(r)]+[1] for j in range(r)]
            val = simplex(rows, r)
            assert val <= r
            count += 1
            tight += val == r
            mate = [-1]*r

            def augment(i, seen):
                for j in graph[i]:
                    if j in seen:
                        continue
                    seen.add(j)
                    if mate[j] < 0 or augment(mate[j], seen):
                        mate[j] = i
                        return True
                return False

            if all(augment(i, set()) for i in range(r)):
                assert sorted(mate) == list(range(r))
                assert all(j in graph[i] for j, i in enumerate(mate))
                local += 1
    print("cyclic step sets: tested, LP tight, local perfect =", count, tight, local)


def band(r, j, k, U, F):
    """Check the actual dual with integral weights after clearing denominators.

    U,F contain (original tail, original clockwise length). The small test
    orders exercise the identities without relying on the sufficient bound.
    """
    n, K = 2*r+1, j+k
    assert r > 3*K+3
    delta = [0]*n
    for a, h in U:
        assert 1 <= h <= j
        delta[a] -= 1
        delta[(a+h) % n] += 1
    for a, h in F:
        assert r-k <= h <= r
        assert delta[a]-delta[(a+h) % n] <= r-h
    T = rot(n)
    for a, h in U | F:
        b = (a+h) % n
        T.remove((a, b))
        T.add((b, a))
    O = [set() for _ in range(n)]
    I = [set() for _ in range(n)]
    for a, b in T:
        O[a].add(b)
        I[b].add(a)

    def orient(a, b):
        return (a, b) if b in O[a] else (b, a)

    def v(i):
        return i*r % n

    def g(i, s):
        return orient(v(i), v(i+2*s+1))

    S = {g(i, s) for i in range(n) for s in range(K+1)}
    H = {g(i, 0) for i in range(n)}
    den = lcm(8, r-3*K-3, 128*K*K, 8*j, *(24*K*(s+1) for s in range(1, K+1)))
    w = {e: den if e in H else 0 for e in S}
    M = set(H)

    def correct(i, s, t):
        w[g(i, s)] += t
        for h in range(2*s+1):
            w[g(i+h, 0)] += t if h % 2 else -t

    for i in range(n):
        if delta[v(i+1)] > delta[v(i+2)]:
            M.add(g(i, 1))
            correct(i, 1, den//8)
        for s in range(1, k+1):
            if (v(i), r-s) in F:
                M.add(g(i, s))
                correct(i, s, den//(24*K*(s+1)))

    def partners(a, b):
        return ([(b, z) for z in O[a] & O[b] if (b, z) in S]
                + [(z, a) for z in I[a] & I[b] if (z, a) in S])

    Z = (M | {f for e in M for f in partners(*e)}) - H
    for i in range(n):
        for s in range(K+1):
            a, b = g(i, s)
            cost = n-2-len(O[a] & I[b])-len(partners(a, b))-r
            assert cost == (s if a == v(i) else -s-1)-delta[a]+delta[b]
            if (a, b) in Z:
                correct(i, s, 4*den//(r-3*K-3))
    out, inc = [0]*n, [0]*n
    assert min(w.values()) >= 0
    for (a, b), z in w.items():
        out[a] += z
        inc[b] += z
    assert all(x+y == 2*den for x, y in zip(out, inc))
    th = [den-t for t in out]

    def dual():
        cov = dict.fromkeys(T, 0)
        lin = 0
        for (a, b), z in w.items():
            if z:
                for c in O[b] & I[a]:
                    lin += z
                    cov[a, b] += z
                    cov[b, c] += z
                    cov[c, a] += z
        return lin+sum(max(0, 2*den+th[a]-th[b]-cov[a, b]) for a, b in T)

    original = dual()
    leak = 0
    for a, b in T:
        z = w.get((a, b), 0)
        if z:
            ell = sum(w[f] for f in partners(a, b))
            leak += z*(n-2-len(O[a] & I[b]))-min(ell, z*len(O[b] & I[a]))
    assert leak == original
    clean = set()
    for a, h in U:
        b = (a+h) % n
        if not {(a, r), ((b-r) % n, r), (b, r-h), ((b-r) % n, r-h)} & F:
            clean.add((b, a))
            w[b, a] = den//(128*K*K if F else 8*j)
    paths = sum((c, b) in clean and (a, c) in T
                for b, a in clean for c in I[b])
    result = dual()
    assert result <= original-paths*(den//(128*K*K if F else 8*j))
    assert result <= den*len(T)
    print("band: n, short, far, exact m-J =", n, len(U), len(F), Q(den*len(T)-result, den))


def bands():
    r = 115
    n = 2*r+1
    U = {(a, h) for a in range(n) for h in (1, 2) if (11*a+5*h) % 17 < 6}
    band(r, 2, 0, U, set())
    U = {(a, 2) for a in range(0, n-1, 2)} | {(n-1, 1)}
    F = {(a, r-s) for a in range(n) for s in (0, 1) if (a*17+13*s) % 23 < 11}
    band(r, 2, 1, U, F)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    constants()
    finite_shadow()
    examples()
    nod()
    cyclic_sweep()
    bands()
    print("All exact checks passed.")

