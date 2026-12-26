"""Exact checks for Wave 5, slot 4. Standard library only. No input files."""
from fractions import Fraction as F

# Unscaled partial thresholds starting at radius 4, in millionths.
# The last entry on even rows is used only in the sum with its predecessor.
TABLE = {
    6: (591000,),
    7: (515000,),
    8: (456500, 566500),
    9: (409770, 509000),
    10: (371720, 462110, 552000),
    11: (340130, 423050, 505000),
    12: (313490, 390070, 466550, 540500),
    13: (290720, 361880, 432970, 500400),
    14: (271030, 337470, 403850, 470140, 531200),
}

# One fixed-point unit. All upper bounds round up and lower bounds round down.
N = 10**12


def ceildiv(a, b):
    assert b > 0
    return -((-a)//b)


def up(a):
    return ceildiv(a.numerator*N, a.denominator)


def down(a):
    return (a.numerator*N)//a.denominator


def cells(start, end):
    x = start
    while x < end:
        y = min(end, x + N//4000 + (x-start)//20)
        yield x, y
        x = y


def envelope(values, gains):
    # v_k <= o + c g_k. Exclude a slope if it requires division by zero.
    pairs = []
    for o in [0]+values:
        if any(v > o and g <= 0 for v, g in zip(values, gains)):
            continue
        c = max([0]+[ceildiv((v-o)*N, g) for v, g in zip(values, gains) if v > o])
        pairs.append((o, c))
    return pairs


def upper(lines, mass, cost):
    return ceildiv(min(o*mass+c*cost for o, c in lines), N)


def shells(q):
    y = F(1, q)
    p = 1-y
    j = (q+1)//2
    r = q+1-j
    # Work in units of q times the original mass.
    ell = [F(0), F(1), 2-y, 3-2*y+y*y][:r+1]
    ell += [F(q*v, 10**6) for v in TABLE.get(q, ())]
    assert len(ell) == r+1
    assert all(ell[h] > ell[h-1] for h in range(1, r+1))
    if q >= 4:
        assert 2*y+(2-4*y)*y >= (ell[3]-1)/(q-1)
        assert (q-1)*(y-y*y) >= 2*y
    level = y*(ell[j]+ell[r])
    assert level >= F(10007, 10000)
    if q <= 5:
        print("bare", q, level)
        return
    assert ell[r] < q*F(3, 5)
    a = [y*sum(p**(n-h) for n in (j, r) if h <= n) for h in range(1, r+1)]
    tail = [sum(a[h:]) for h in range(r)]
    assert 0 < tail[0] < 1
    a0 = tail[0]
    loss = [max(0, 1-2*y*v) for v in ell[:-1]]
    lam = [F(1)]+[tail[k] for k in range(1, r-2)]
    bonus = [F(0)]
    for k in range(1, r-2):
        assert 0 < lam[k] < lam[k-1]
        b = (2-lam[k])/p*max(0, ell[k+1]-1-p*ell[k])
        assert (2-lam[k])*ell[k]+lam[k]*q+b <= q
        bonus.append(b)
    assert 2*ell[r-1] <= q
    future = ell[:j+1]+[q-(q-ell[j])*p**(n-j) for n in range(j+1, q+1)]
    short = [up(v) for v in loss]
    long = [up(v) for v in tail]
    # Precompute floor constants for the nonnegative gains.
    aw = [down(v) for v in a]
    tw = [down(v) for v in tail]
    fw = [down(v) for v in future]

    def lines(w, leak):
        gains = []
        for k in range(1, r+1):
            g = 0
            for h in range(min(r, q-k)):
                b = N-ceildiv(w*N, fw[q-k-h])-ceildiv(leak*N, tw[h])
                g += aw[h]*max(0, b)
            gains.append(g//N)
        return envelope(short, gains), envelope(long, gains)

    def abel(i, xx):
        # The cap before the term -X m, evaluated at X's upper endpoint.
        x = F(xx, N)
        base = x*x
        paid = F(0)
        for h in range(1, i-1):
            k = i-1-h
            paid += (ell[h]-ell[h-1])*ell[k]
            kh = (x-ell[k])**2 + 2*ell[h]*ell[k]-2*paid
            base += (1/lam[k]-1/lam[k-1])*kh
            base -= (1-x*y)*bonus[k]/lam[k]
        return up(base-paid)

    end = ceildiv(3*q*N, 5)
    # z lower, z upper, previous z upper, last mass upper, R,J,U,L upper,
    # and next mass lower. The first shell needs no return budget.
    states = [(x, X, 0, X, 0, 0, 0, 0, N-ceildiv(X, q)) for x, X in cells(N, end)]
    visits = 0
    margins = []
    for i in range(2, r):
        prepared = []
        for row in states:
            x, X, w, T, B, J, U, L, m = row
            prepared.append((*row, abel(i, X), *lines(w, L), *lines(w, 0)))
        states = []
        for u, v in cells(down(ell[i]), end):
            low = N+1
            wo = to = bo = jo = uo = lo = 0
            for x, X, w, T, B, J, U, L, lower, ab, ca, cb, ax, bx in prepared:
                if x+lower > v:
                    continue
                visits += 1
                s, sm = v-x, max(lower, u-X)
                assert 0 < sm <= s
                M = q*(N-s)
                rad = ceildiv(2*(min(X*X, ab*N)-min(x*M, X*M)), q*N)
                if rad < 0:
                    continue
                if i == 2:
                    jn, un, ln = rad, 0, 0
                else:
                    t = N-ceildiv(w, q)
                    assert 0 < t <= T
                    b = max(T*(T-M), t*(t-M))
                    jn = min(rad, ceildiv(2*(b+N*min(B, J+q*U)), q*N))
                    if jn < 0:
                        continue
                    am = (a0.numerator*M)//a0.denominator
                    b = max(T*(T-am), t*(t-am))
                    dd = ceildiv(b+N*J+max(0, M)*L, q*N)
                    dd0 = ceildiv(b+N*B, q*N)
                    if min(dd, dd0) < 0:
                        continue
                    un = min(upper(ca, s, dd), upper(ax, s, dd0))
                    ln = min(upper(cb, s, dd), upper(bx, s, dd0))
                D = min(v, max(z+ceildiv(rad*N, z) for z in (s, sm)))
                if sm > un:
                    D = min(D, max(ceildiv(z*z+jn*N, z-un) for z in (s, sm)))
                low = min(low, N-ceildiv(D, q))
                wo, to, bo = max(wo, X), max(to, s), max(bo, rad)
                jo, uo, lo = max(jo, jn), max(uo, un), max(lo, ln)
            if low <= N:
                states.append((u, v, wo, to, bo, jo, uo, lo, low))
        assert states
        if i >= 3:
            paired = int(i == r-1 and j < r)
            target = ell[i+1]+paired*ell[i]
            margin = min((1+paired)*row[0]+row[-1] for row in states)-up(target)
            assert margin > 0, (q, i+1, margin)
            margins.append(margin)
    print("bare", q, level, "transitions", visits, "minimum margin (units)", min(margins))



def linear_width():
    """Endpoints for the all-q analytic estimates. All inequalities are rational."""
    y = F(1, 800)
    c, p = F(1, 100), F(1, 100)
    # (1-1/q)^r from below and (1-1/q)^j from above.
    assert 1-(F(1, 2)+y)+F(1, 4)*(F(1, 2)-y)-(F(1, 2)+y)**3/6 > F(3, 5)
    exp4 = 1+F(1, 2)+F(1, 8)+F(1, 48)+F(1, 384)
    assert 1/exp4 < F(61, 100)
    assert 2*(1-F(1, 10)-2*y-1/exp4) >= F(58, 100)
    assert F(1, 10)-y >= F(9, 100) and 1-F(100, 109) > F(8, 100)
    a, b = F(78, 100), F(80, 100)
    h = F(58, 100)
    g = 1-c/F(8, 100)
    T = 1+p
    prev = 2*c*(c+p)
    J = 2*(T*p+prev)
    assert J <= F(21, 1000)
    leak = F(18, 1000)
    assert ((1-a)*T*T*y+b*T*p+prev)/(h*g) < leak
    C, D = F(54, 100), F(17, 10)
    assert ((1-a)*T*T+J+T*leak)/(h*(g-leak)) < C
    assert b*T/(h*(g-leak)) < D
    assert (2*(J+C)+C*(1-c))/(1-c-leak) < F(18, 10)
    assert (2*T+D*(1-c))/(1-c-leak) < 5
    assert 2*D/(1-c-leak) < 4
    assert 2*c*(4*c/p+1)/(1-c)+9*y < 1-y
    assert F(18, 10)*(1+2*y) < 2*(1-y*y)/(1+y)**2
    print("linear width: constants valid for q >= 800")


def wall():
    # Here (only) use the original units of W3.
    q = 11
    y = F(1, q)
    p = 1-y
    ell = [sum(((1-(-y)**h)/(q+1) for h in range(1, i+1)), F(0)) for i in range(7)]
    z = ell[:4]+[F(v, 10000) for v in (3393, 4203, 4995)]
    R = [F(v, 100000) for v in (0, 0, 0, 0, 150, 433, 845)]
    assert 2*z[6] == F(999, 1000)
    assert z[1] >= y and all(z[i-1]+q*(z[i]-z[i-1]) >= 1 for i in range(2, 7))
    for t in range(3, 7):
        x, u, w = z[t-2], z[t-1], z[t-3]
        v = u-x
        m, d = 1-q*v, 1-q*(z[t]-u)
        assert 0 < v <= d <= u and m <= x
        c = p**(-5)-1
        assert d < 2*y and v+c*(2*y-2*d+v) >= 0
        assert R[t] >= v*(d-v)+min(v, c*(d-v))*(2*y-d)
        assert R[t] <= 2*y*x*(x-m)
        total = F(0)
        charged = F(0)
        for i in range(1, t-1):
            s, a = t-2-i, z[i]-z[i-1]
            h = (int(i == 1) if t < 6 else F([0, 9, 1, 0, 0][i], 10))*R[t]
            floor = m+q*h/(2*a)
            assert m <= floor <= 1
            lam = 2-2*p**(6-s)
            total += a*max(floor, 2*ell[s], 2*ell[s]+lam*(floor-ell[s]))
            charged += h
            if i == t-2:
                assert h == 0
        assert total <= x*x and charged == R[t]
        if t == 3:
            continue
        a = 2-2*p**(9-t)
        paid = sum((z[i]-z[i-1])*ell[t-2-i] for i in range(1, t-2))
        assert R[t] <= 2*y/a*(x*x-(x-(1-a)*w)*m-(2-a)*paid)
        assert (x-w)*(x-w-m)+R[t-1] >= 0
        lines = [(2*ell[2], F(0)), (2*y+2*ell[4]*d, 2*ell[4]*d),
                 (d, 2*ell[5]*d)]
        tests = {F(0)} | {(b-a)/(s-h) for a, s in lines for b, h in lines if s != h}
        for tau in tests:
            if tau >= 0:
                assert v*(min(b+s*tau for b, s in lines)-(1+tau)*v) <= R[t]
        if t == 4:
            # Direct rejection by the new long returns. J_3 = R_2 = 0.
            a = [2*y*p**(6-h) for h in range(1, 7)]
            certified = ell[:4]+[F(i, 10**6) for i in TABLE[q][:-1]]+[F(1, 2)]
            for _ in range(5):
                certified.append(p*certified[-1]+y)
            gain = [sum(ah*y*max(0, 1-w/certified[11-h-k])
                        for h, ah in enumerate(a) if 11-h-k > 0) for k in range(1, 7)]
            assert min(gain) > 0
            cost = y*((x-w)**2-sum(a)*(x-w)*m)
            leak = cost*max((1-2*certified[k])/gain[k] for k in range(6))
            assert v*(d-v) > d*leak
    print("W3 scalar wall 11:", 2*z[6], "rejected at shell 3 by long returns")


def layers(q, style, seed=0, size=4):
    # Returns adjacency, number of layers, size of a layer and max internal step.
    L = q+2
    if style == 'half':
        assert q == 3 and size % 2 == 0 and size >= 8
        d, m = size, 3*size+1
    elif style in ('thin', 'skip'):
        d, m = size, (q+1)*size
    else:
        d, m = size, q*size+1
    adj = []
    for i in range(L):
        for a in range(m):
            step = int(style == 'half' or (style == 'ragged' and (a+i+seed) % 3 == 0))
            out = {i*m+(a+h) % m for h in range(1+step, d+1)}
            if style == 'half':
                ext = {2*a % m} | {(2*a+d+k) % m for k in range(3*d//2-1)}
            elif style in ('thin', 'skip'):
                b = (a+(i+1)*seed) % m
                ext = {(b+k*d) % m for k in range(q+1)} | {(b+1) % m}
                if (a+2*i+seed) % (seed+2) == 0:
                    ext.add((b+d+1) % m)
                if style == 'skip' and i == 0 and (a+seed) % 3 != 0:
                    out.update(2*m+(a+3*seed+3+k*d) % m for k in range(q+1))
            elif style == 'complete':
                ext = set(range(m))
            else:
                perm = (-1 if (i+seed) % 2 else 1)*a+(i+1)*seed
                ext = set(range(m))-{perm % m}
            out.update(((i+1) % L)*m+b for b in ext)
            adj.append(out)
    return adj, L, m, d


def bits(it):
    return sum(1 << v for v in it)


def mask(adj, q, prime=True):
    n = len(adj)
    full = (1 << n)-1
    out = [bits(row) for row in adj]
    inc = [0]*n
    for x, row in enumerate(adj):
        assert row and all(row & adj[v] for v in row)
        for y in row:
            inc[y] |= 1 << x
        current = {x}
        for _ in range(q):
            current = set().union(*(adj[v] for v in current))
            assert x not in current
    for rows in (out, inc):
        todo, seen = 1, 0
        while todo:
            u = todo & -todo
            seen |= u
            todo = (todo | rows[u.bit_length()-1]) & ~seen
        assert seen == full
    if prime:
        # A module containing the pivot and v must contain every distinguisher.
        for x in range(n-1):
            dist = [(out[x] ^ out[y]) | (inc[x] ^ inc[y]) for y in range(n)]
            for y in range(x+1, n):
                done = 1 << x
                reached = done | (1 << y)
                while reached != full and reached != done:
                    u = (reached ^ done) & -(reached ^ done)
                    done |= u
                    reached |= dist[u.bit_length()-1]
                assert reached == full, (n, x, y)
    two = [set().union(*(adj[v] for v in row)) for row in adj]
    return [[2 if x == y or x in adj[y] or y in adj[x] or out[x] & out[y]
             else (2 if (x in two[y] or y in two[x]) else 0) if q == 4
             else int(x in two[y])+int(y in two[x]) for y in range(n)] for x in range(n)]


def primal(adj, q, B, L, m, H, exact):
    # Uniform cell laws, directed cycle selector, and its signed Gram penalty.
    b = F(q-2, q)/H
    a = (3-b)/(1+q*H)
    k = 1-a
    assert min(a, b, k) >= 0 and a+b == (q+1)/(1+q*H)
    den = a.denominator*b.denominator*m
    A, C, K = int(den*a/m), int(den*b/m), int(den*k)
    n = len(adj)
    W = [[0]*n for _ in range(L)]
    for i in range(L):
        for j, val in ((i, A), ((i+1) % L, C)):
            for x in range(j*m, (j+1)*m):
                W[i][x] += val
                for y in adj[x]:
                    W[i][y] += q*val
        assert (A+C)*m == (a+b)*den
    for x in range(n):
        i = x//m
        for y in range(n):
            j = y//m
            p = K*(2*(i == j)-((i+1) % L == j)-((j+1) % L == i))
            assert W[i][y]+W[j][x]+p <= den*B[x][y]
    if exact:
        assert sum(map(sum, B)) == 2*n*(a+b)*min(1+q*len(row) for row in adj)


def shifts(q):
    # f, penalty step, penalty multiplicity, common denominator, exact level.
    if q == 3:
        return {0: 34, 1: 85, 3: 27, 4: 51, 6: 34, 10: 7, 14: 33}, 6, 61, 255, F(271, 255)
    return ({0: 554, 3: 232, 4: 572, 5: 824, 8: 400, 10: 186, 14: 1072,
             16: 324, 17: 132}, 10, 893, 4164, F(358, 347))


def shift_test(q, adj, B):
    f, step, weight, den, level = shifts(q)
    m, n = 4*(q+1), len(adj)
    assert sum(f.values()) == den*level and min(f.values()) > 0 and weight > 0
    # Universal internal, one-layer and two-layer bounds for arbitrary twists.
    for v in range(m):
        def internal(k):
            return f.get(k % m, 0)+q*sum(f.get((k-h) % m, 0) for h in range(1, 5))
        price = 2 if min(v, m-v) <= 4 or v % 4 != 2 else 0
        if q == 3:
            price = max(price, int(v <= 8)+int(m-v <= 8))
        elif min(v, m-v) <= 8:
            price = 2
        penalty = 2*weight*(2*(v == 0)-(v == step)-(v == m-step))
        assert internal(v)+internal(-v)+penalty <= den*price
        assert q*sum(mass for h, mass in f.items()
                     if (v-h) % 4 == 0 or (v-h) % m in (1, 5)) <= 2*den
        assert q*sum(mass for h, mass in f.items() if (v-h) % 4 == 3) <= (q-2)*den
    # Independently form every entry of the actual symmetrized product.
    W = [[0]*n for _ in range(n)]
    for x in range(n):
        for h, mass in f.items():
            v = x//m*m+(x+h) % m
            W[x][v] += mass
            for u in adj[v]:
                W[x][u] += q*mass
        y = x//m*m+(x+step) % m
        W[x][x] += weight
        W[y][y] += weight
        W[x][y] -= weight
        W[y][x] -= weight
    assert all(W[i][j]+W[j][i] <= den*B[i][j] for i in range(n) for j in range(n))


def rays(adj, q, B):
    n = len(adj)
    def score(x):
        return [x[i]+q*sum(x[j] for j in row) for i, row in enumerate(adj)]
    def pairing(X):
        return sum(sum(v*b for v, b in zip(row, maskrow)) for row, maskrow in zip(X, B))
    # Three integer Gram directions. The last has rank n-1.
    rank_one = [(-1)**i*(1+(i % 3)) for i in range(n)]
    Z = [((i % 5)-2, (i*i % 7)-3, (-1)**i) for i in range(n)]
    G1 = [[a*b for b in rank_one] for a in rank_one]
    G2 = [[sum(a*b for a, b in zip(x, y)) for y in Z] for x in Z]
    G3 = [[0]*n for _ in range(n)]
    for i in range(n-1):
        c = 1+i % 7
        G3[i][i] += c
        G3[i+1][i+1] += c
        G3[i][i+1] = G3[i+1][i] = -c
    best = None
    total = 0
    for G in (G1, G2, G3):
        slope = list(map(score, G))
        cost1 = pairing(G)
        for b in ([1]*n, [1+i % 4 for i in range(n)],
                  [q*q if (i*i+3*i) % 7 < 3 else 1 for i in range(n)]):
            lim = min(F(b[i]*b[j], -g) for i, row in enumerate(G)
                      for j, g in enumerate(row) if g < 0)
            assert all(lim.denominator*b[i]*b[j]+lim.numerator*g >= 0
                       for i, row in enumerate(G) for j, g in enumerate(row))
            mb = score(b)
            cost0 = pairing([[u*v for u in b] for v in b])
            knots = {F(0), lim}
            intercept = [[v*u for u in mb] for v in b]
            # For each slope keep its least intercept. Walk the lower hull.
            for values, slopes in zip(intercept, slope):
                by_slope = {}
                for u, v in zip(values, slopes):
                    by_slope[v] = min(by_slope.get(v, u), u)
                hull = []
                for v in sorted(by_slope, reverse=True):
                    u = by_slope[v]
                    while hull:
                        U, V, start = hull[-1]
                        cross = F(u-U, V-v)
                        if start is None or cross > start:
                            break
                        hull.pop()
                    hull.append((u, v, cross if hull else None))
                knots.update(t for _, _, t in hull if t is not None and 0 < t < lim)
            total += len(knots)
            for t in sorted(knots):
                a, c = t.numerator, t.denominator
                floor = sum(min(c*u+a*v for u, v in zip(values, slopes))
                            for values, slopes in zip(intercept, slope))
                cost = c*cost0+a*cost1
                assert cost >= 2*floor >= 0
                if floor:
                    ratio = F(cost, 2*floor)
                    best = ratio if best is None else min(best, ratio)
    return total, best


def examples():
    for q in (3, 4):
        adj, L, m, d = layers(q, 'complete', size=1)
        # Can also use L=q+1 for the two lexicographic squares.
        adj = [{v % ((L-1)*m) for v in row} for row in adj[:(L-1)*m]]
        B = mask(adj, q, False)
        primal(adj, q, B, L-1, m, F(1), True)
        for style in ('twist', 'ragged', 'thin', 'skip'):
            best = None
            total = holes = 0
            for seed in range(4):
                adj, L, m, d = layers(q, style, seed)
                B = mask(adj, q)
                if style in ('twist', 'ragged'):
                    primal(adj, q, B, L, m, F(m-1, m), style == 'twist')
                else:
                    shift_test(q, adj, B)
                    assert any(B[x][y] == 0 for x in range(m) for y in range(2*m, 3*m))
                holes += sum(row.count(0) for row in B)
                count, ratio = rays(adj, q, B)
                total += count
                best = ratio if best is None else min(best, ratio)
            print("rays", q, style, "points", total, "ordered zeros", holes, "minimum", best)
    adj, L, m, _ = layers(3, 'half', size=8)
    B = mask(adj, 3)
    assert B[0][2*m-1] == 1
    primal(adj, 3, B, L, m, F(1), False)


if __name__ == "__main__":
    for n in range(3, 15):
        shells(n)
    linear_width()
    wall()
    examples()
