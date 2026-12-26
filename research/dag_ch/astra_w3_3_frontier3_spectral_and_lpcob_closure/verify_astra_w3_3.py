"""Exact arithmetic checks for the accompanying paper proofs."""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations


def check_spectral():
    A, tmin, lam = Q(526, 1000), Q(48, 100), Q(29, 100)
    q, d, rho, tau = Q(55, 100), Q(1, 20), Q(194, 100), Q(2, 3)
    B = 4*A*rho/(3*q)
    a0 = 1/(3*A)
    assert Q(2, 9)/A > Q(42, 100)
    assert A/2 + Q(21, 100)*(A-Q(42, 100)) < Q(1, 3)
    assert a0 > Q(633, 1000) and Q(1, 2)-a0*a0 < Q(315, 1000)**2
    assert (a0-Q(315, 1000))/A > Q(60, 100)
    assert a0 > 2*Q(315, 1000)
    s = A-tmin
    assert tau*A - (tau-Q(315, 1000)+Q(6, 5)*s)*s < Q(1, 3)

    # The low-variance part of the one-star inequality.
    for i in range(4096):
        assert 1-Q(2*(i+1), 3*4096) >= rho*(tau-Q(i*i, 3*4096**2))**2
    assert rho < 3

    # Cosine polynomial in Section 1. All coefficients are nonnegative.
    coeff = [Q(v, 10**7) for v in (
        241000, 264005, 145590, 221429, 264096, 152170, 0,
        81594, 96228, 31149, 0, 6609, 4451)]
    lip = sum(i*i*v for i,v in enumerate(coeff))
    ys = [Q(t, 100) for t in (77, 82, 90, 100, 110, 120, 130)]
    assert all(2*y >= 1+A for y in ys)
    def root_bounds(x):
        n = 10**10
        k = isqrt((n*n*x.numerator)//x.denominator)
        return Q(k,n), Q(k+1,n)

    def cost(c, f):
        # min_{k>=0} lam (k-c)_+^2 + f (tau-k^2)_+
        if c*c >= tau or f <= 0:
            return Q(0)
        if f < lam and (lam*c)**2 <= tau*(lam-f)**2:
            return f*(tau-lam*c*c/(lam-f))
        return lam*max(0, root_bounds(tau)[0]-c)**2

    def certify(lo, hi, depth):
        mid = (lo+hi)/2
        p, t = 1, mid
        upper = coeff[0] + lip*(hi-lo)/2
        for v in coeff[1:]:
            upper += v*t
            p, t = t, 2*mid*t-p
        l, h = sorted((abs(lo), abs(hi)))
        lower = A*(2+11*l*l-4*h**4-9*h)/9
        if lo >= 0:
            c = root_bounds(2*A*A*(1-lo*lo)/tmin)[1]
            f = max(2*B*d*min(1, q*lo*(2/y-(1-A*lo)/y**2))
                    - (2*B*d*q*hi)**2*tau/(2*y**4) for y in ys)
            lower += cost(c, f)
        if lower >= upper:
            return 1, depth
        assert depth < 19, (lo, hi, upper, lower)
        i, a = certify(lo, mid, depth+1)
        j, b = certify(mid, hi, depth+1)
        return i+j, max(a,b)
    left = certify(Q(-1), Q(0), 0)
    right = certify(Q(0), Q(1), 0)
    # Complete the square after (1-S/A)^2 >= 1-2S/A.
    lin = lam + 2*coeff[0]/A + Q(315, 1000) - tau
    net = coeff[0]-B*d*d - (tau*A-Q(1,3)) - lin**2/(4*Q(6,5))
    assert lin > 0 and net > Q(3, 10000)
    print("Spectral check (intervals, depth, margin)",
          left[0]+right[0], max(left[1], right[1]), net)




def check_gram():
    """Test (1.13) and its even counterpart by direct row products."""
    hosts = 0
    for n in range(1, 42):
        r = n//2
        for seed in range(1 if n%2 else 4):
            rows = [sum(1 << ((i+d) % n) for d in range(1, (n+1)//2))
                    for i in range(n)]
            if n%2 == 0:
                for i in range(r):
                    if (i*i + seed*i + seed) % 5 < 2:
                        rows[i] |= 1 << (i+r)
                    else:
                        rows[i+r] |= 1 << i
                eta = [2*((row >> ((i+r) % n)) & 1)-1
                       for i,row in enumerate(rows)]
            else:
                eta = [0]*n
            total = 0
            for i,row in enumerate(rows):
                for j,b in enumerate(rows):
                    if row >> j & 1:
                        d = (j-i) % n
                        value = n-2*(row ^ b).bit_count()
                        if 2*d == n:
                            assert value == 2-n
                        else:
                            assert 2*d < n and value == n-4*d+eta[i]-eta[j]
                        total += 2*value*(1 if 4*d < n else -1)
            optimum = 2*sum(abs(n-4*j) for j in range(1,(n+1)//2))
            if n%2 == 0:
                optimum += n-2
            assert total == n*optimum
            assert optimum == (n-1)**2//2 - (2 if n%4 == 0 else 0)
            hosts += 1
    print("Rotation Gram checks", hosts)


def _extend(old):
    """Append a minimum-score vertex, breaking ties by out-neighbor scores."""
    m = len(old)
    deg = [a.bit_count() for a in old]
    for d in range(min([m//2]+[s+1 for s in deg])+1):
        allowed = [i for i in range(m) if deg[i] >= d]
        for out in combinations(allowed, d):
            row = sum(1 << i for i in out)
            gains = [1-((row >> i) & 1) for i in range(m)]
            M = tuple(a | (g << m) for a,g in zip(old,gains)) + (row,)
            ds = [s+g for s,g in zip(deg,gains)] + [d]
            sig = sum(ds[i] for i in out)
            if all(ds[x] != d or
                   sum(ds[i] for i in range(m+1) if M[x] >> i & 1) >= sig
                   for x in range(m)):
                yield M


def _cut_test(M):
    n = len(M)
    cut = n*(n-1)*(n-5) - 9*sum((2*a.bit_count()-n+1)**2 for a in M)
    if cut <= 0:
        return True
    for i,row in enumerate(M):
        scores = []
        for j,b in enumerate(M):
            if i != j:
                sign = 2*((row >> j) & 1)-1
                scores.append((n-2*(row ^ b).bit_count())*sign)
        p = n-1-row.bit_count()
        twice = p*(n-1-p)-sum(sorted(scores,reverse=True)[:p])
        assert twice >= 0 and twice % 2 == 0
        cut -= 12*twice
        if cut <= 0:
            return True
    return False


def _relabel(M):
    """Only identical resulting bit matrices are merged."""
    n = len(M)
    cl = [r.bit_count() for r in M]
    for _ in range(3):
        sig = [(cl[i],sum(1 << (4*cl[j]) for j in range(n) if r >> j & 1))
               for i,r in enumerate(M)]
        dic = {v:i for i,v in enumerate(sorted(set(sig)))}
        if len(dic) == len(set(cl)):
            break
        cl = [dic[x] for x in sig]
        if len(dic) == n:
            break
    p = sorted(range(n),key=cl.__getitem__)
    return tuple(sum(((M[i] >> j) & 1) << k for k,j in enumerate(p)) for i in p)


def _dual_check(M):
    """Build the averaged LP and recover a nonnegative dual by integer pivots."""
    n = len(M)
    arcs = [(i,j) for i,r in enumerate(M) for j in range(n) if r >> j & 1]
    num = {e:k for k,e in enumerate(arcs)}
    m = len(arcs)
    rows = []
    for k,(i,j) in enumerate(arcs):
        row = [0]*(m+1)
        for z in range(n):
            if (j,z) in num and (z,i) in num:
                row[k] += 1
                row[num[j,z]] += 1
                row[num[z,i]] += 1
                row[-1] += 1
        rows.append(row)
        rows.append([int(a == k) for a in range(m)]+[1])
    for i in range(n-1):
        bal = [int(i == a)-int(i == b) for a,b in arcs]+[0]
        rows.extend((bal, [-t for t in bal]))
    # Common-denominator tableau as in the W2 checker. Only the directly
    # verified dual inequalities below are needed for the result.
    size = len(rows)
    basis = list(range(m,m+size))
    tab = [row[:-1]+[int(i == j) for j in range(size)]+row[-1:]
           for i,row in enumerate(rows)] + [[-2]*m+[0]*(size+1)]
    den = 1
    for _ in range(1000):
        col = next((j for j,v in enumerate(tab[-1][:-1]) if v < 0), None)
        if col is None:
            break
        p = min((i for i in range(size) if tab[i][col] > 0),
                key=lambda i: (Q(tab[i][-1],tab[i][col]),basis[i]))
        pivot = tab[p]
        newden = pivot[col]
        for i,row in enumerate(tab):
            if i != p:
                x = row[col]
                tab[i] = [(newden*t-x*v)//den for t,v in zip(row,pivot)]
        basis[p] = col
        den = newden
    z = tab[-1][m:m+size]
    assert den > 0 and min(z) >= 0
    assert all(sum(t*row[j] for t,row in zip(z,rows)) >= 2*den for j in range(m))
    assert sum(t*row[-1] for t,row in zip(z,rows)) <= m*den


def check_orders():
    current, pending = {()}, set()
    counts = []
    for n in range(1,10):
        children = set()
        total = 0
        for old in sorted(current):
            for M in _extend(old):
                total += 1
                if n < 9:
                    children.add(_relabel(M))
                if not _cut_test(M):
                    pending.add(_relabel(M))
        counts.append(total)
        current = children
    assert counts == [1,1,2,6,14,81,573,8070,212907]
    assert [sum(len(M)==n for M in pending) for n in (7,8,9)] == [2,2,21]
    for M in sorted(pending):
        _dual_check(M)
    print("All orders 1..9, matrices tested by order", counts, "extra duals",len(pending))


def check_rotations():
    """Section 4. Check the returns, alternating paths and path charges."""
    from collections import Counter
    from fractions import Fraction

    def reserved(r, a, j):
        n = 2*r + 1
        indices = {0, j, r + 1, r + j + 1}
        if j < r and 3*j > 2*r + 3:
            indices.update(t*r for t in range(2*(r-j)+1))
        return {(a+i) % n for i in indices}

    def check_host(r, flips):
        n = 2*r + 1
        out = [{(i+d) % n for d in range(1, r+1)} for i in range(n)]
        for a, j in flips:
            b = (a+j) % n
            out[a].remove(b)
            out[b].add(a)
        inc = [{v for v in range(n) if i in out[v]} for i in range(n)]
        used = set()
        for a, j in flips:
            group = reserved(r, a, j)
            assert not used & group
            used.update(group)

            def translate(i):
                return (i+a) % n

            def returns(i, k):
                b, c = translate(i), translate(k)
                assert c in out[b]
                return {(z-a) % n for z in inc[b] & out[c]}

            def omitted(i, k, missing_out, missing_in):
                ret = set(map(translate, returns(i, k)))
                assert out[translate(k)] - ret == set(map(translate, missing_out))
                assert inc[translate(i)] - ret == set(map(translate, missing_in))

            omitted(j, j+r, {0}, set())
            omitted(r+1, 0, set(), {j})
            assert len(returns(j, j+r)) == len(returns(r+1, 0)) == r-1
            assert returns(j, 0) == set(range(1, j))
            if j == r:
                omitted(r, 0, set(), set())
                continue
            omitted(0, r, set(), {j})
            omitted(r+j+1, j, {0}, set())
            assert len(returns(0, r)) == len(returns(r+j+1, j)) == r
            assert returns(r+j, 0) == set(range(j+1, r+1))
            assert returns(j, r+1) == set(range(r+j+1, 2*r+1))
            omitted(r+j, 0, range(1, j), [j, *range(r+1, r+j)])
            if 3*j <= 2*r+3:
                assert 2*(r-j) >= j-3 and (r-j)*(r-1) >= 1
                continue
            s = r-j
            assert (s+1)*(j+1) > s*(s-1) and (j-1)*(j+1) > 4*s
            for k in range(j, r+1):
                path = [(t*r) % n for t in range(2*(r-k)+2)]
                assert path[-1] == k and set(map(translate, path[:-1])) <= group
                starts = set(path[:-1:2])
                assert starts == {(-t) % n for t in range(r-k+1)}
                assert set(path[1:-1:2]) == set(range(k+1, r+1))
                assert len(starts & {0, r+j+1}) == 1 + (k == j)
                if k > j:
                    ret = set(range(r+1, r+k+1))
                    assert returns(0, k) == ret
                    assert returns(j-k, j) == {(j-z) % n for z in ret}
                    omitted(0, k, range(k+1, r+1), [j, *range(r+k+1, n)])
        for i in set(range(n)) - used:
            assert inc[i] == out[(i+r) % n] and len(inc[i]) == r

    singles = groups = 0
    for r in range(1, 33):
        for j in range(1, r+1):
            check_host(r, [(0, j)])
            singles += 1
        for seed in range(4):
            chosen, covered = [], set()
            for t in range(2*r+1):
                a, j = (t+3*seed) % (2*r+1), 1+(t*t+seed*7+3*t) % r
                group = reserved(r, a, j)
                if not group & covered:
                    chosen.append((a, j))
                    covered.update(group)
            if len(chosen) > 1:
                check_host(r, chosen)
                groups += 1
    assert groups > 0
    for q in range(1, 65):
        h = q//2
        slices = [Counter() for _ in range(3)]
        total = 0
        short, long = Counter(), Counter()
        n = 4*q
        for u in range(1, h+1):
            for v in range(1, h+1):
                w = q-u-v
                if not 1 <= w <= h:
                    continue
                units = 1 if 2*max(u, v, w) == q else 2
                for column, key in zip(slices, (u, v, w)):
                    column[key] += units
                a, b = q-u, q-v
                total += units*(a+b)
                if q <= 16:
                    for start in range(n-a-b, n):
                        mid, end = (start+a) % n, (start+a+b) % n
                        assert (mid < start) + (end < mid) == 1 and end < start
                        short[start, mid] += units
                        short[mid, end] += units
                        long[start, end] += units
        assert all(load <= 2*d for column in slices for d, load in column.items())
        assert 3*total == q*(q*q-(1 if q % 2 else 4))
        assert all(load <= 4*(q-(j-i) % n) for (i, j), load in short.items())
        assert all(load <= 4*((j-i) % n-q) for (i, j), load in long.items())
        if q <= 16:
            assert sum(long.values()) == total
    t = Fraction(4, 15)
    assert t/4 - t*t/2 + t**3/12 == Fraction(331, 10125)
    print("Section 4:", singles, "single flips,", groups, "multiple flips; feedback q=1..64")


def _shadow_small(stop):
    from math import isqrt

    def square_sum(total, size):
        quotient, left = divmod(total, size)
        return size * quotient**2 + left * (2 * quotient + 1)

    def bounds(x, z):
        b, w, h = r-z, r-x, x+z-r
        p = x * (x-2*h-1) // 2
        u = x*(x*x//4) + x*p - m*x*(x-1)
        v = (b+w)*u - p*p
        if p < 0 or v < 0:
            return None
        root = isqrt(b*w*v)
        lo = max(m*x, x*(x+1)//2, x*b-(b*p+root)//(b+w))
        hi = min(x*b, x*b+(root-b*p)//(b+w))
        return (lo, hi, u) if lo <= hi else None

    def simple(x, z, c):
        b, w, h = r-z, r-x, x+z-r
        q = (5*m*b*x + (2*g-5*m-5*b)*c)*5*(b+w) - 2*g*g*b*w
        return 51*q >= 500*h*r*r*(b+w)

    def lower(x, z, data, first, refine):
        # Units are 1/100 for the bound on twice the margin.
        lo, hi, u = data
        b, w = r-z, r-x
        alpha = (6*g-15*b+5*m-5*x if first else 2*g-10*b+20*m-5*x)
        base = (100*m*x*(b-m+x if first else x-2*m)
                + x*x*(25*x-20*g) - 4*w*g*g
                + 20*x*(5*b-5*m-g) + 50*x*x + 25*x)
        slope = 20*(alpha-5)
        if not refine:
            c = max(lo, min(hi, x*b - (b*slope//200)))
            return base + min(slope*j + 100*(x*b-j)**2//b
                              for j in (max(lo, c-1), c))
        best = None
        for c in range(lo, hi+1):
            if first and simple(x, z, c):
                continue
            ss = square_sum(x*b-c, b)
            if ss + square_sum(c-x*(x+1)//2, w) > u:
                continue
            score = (base + slope*c + 100*ss
                     + (100 if first else 200)*(c-m*x)**2//x
                     + 4*w*min(g % 5, (-g) % 5)**2)
            best = score if best is None else min(score, best)
        return best

    local, tests, refined = 0, 0, 0
    for r in range(1, stop):
        m, g = 8*r//27+1, 2*r  # g is five times the shift
        if not any(bounds(x, r+1-x) and bounds(r+1-x, x)
                   for x in range(m+1, r-m+1)):
            local += 1
            continue
        for x in range(1, r-m+1):
            for z in range(1, r-m+1):
                h, b, w = x+z-r, r-z, r-x
                if -500*h*r*r*(b+w) >= 102*g*g*b*w:
                    continue
                s = bounds(x, z)
                if s is None or simple(x, z, s[0] if 2*g >= 5*(m+b) else s[1]):
                    continue
                t = bounds(z, x)
                if t is None:
                    continue
                tests += 1
                for refine in (False, True):
                    refined += int(refine)
                    left = lower(x, z, s, True, refine)
                    right = lower(z, x, t, False, refine)
                    if left is None or right is None or 51*(left+right) >= 4000*h*r*r:
                        break
                else:
                    raise AssertionError((r, m, x, z, left, right))
    print("shadow finite checks (local, quadratic, refined)", local, tests, refined)


def _shadow_large(R, k):
    # x,z in units of 1/N, c in units of 1/N^2.
    from math import isqrt
    N=1000*2**17
    M=k*(N//1000)
    G=2*N//5
    A=255
    nodes=depth=0
    def side(x,z,d,first):
        X,Z=x+d,z+d
        B,W=N-z,N-x
        b,w=max(M,B-d),max(M,W-d)
        X=min(X,N-M)
        if x:
            num=((10*N-x-9*z-16*M)*x*R+16*M*N-4*x*N)
            if num<0:return None
            e=1+isqrt((B*W*num)//((B+W)*16*x*R))
            L=b*(2*N-X)//(2*(b+W))-e
            H=B*(2*N-x+N//R+1)//(2*(B+w))+1+e
            lo=x*max(M,x//2,L)
            hi=X*min(B,H)
        else:
            lo,hi=0,X*B
        if lo>hi: return None
        alpha=(6*G-3*B+M-X if first else 2*G-2*B+4*M-X)
        if alpha>=0:
            q=max(2*lo,2*x*b-alpha*B)
            f=alpha*q//2+max(0,2*x*b-q)**2//(4*B)
        else:
            f=alpha*hi
        if first:
            f+=M*x*(b-M+x)
        else:
            f+=M*(max(0,x-M,M-X)**2-M*M)
        f+=X*X*(X-4*G)//4-W*G*G
        f+=min(0,x*b-X*(M+G)+x*x//2-hi)*N//R
        a=2*G-M-B
        basic=M*x*b+a*(lo if a>=0 else hi)
        return f,basic
    def visit(x,z,d,lev):
        nonlocal nodes,depth
        nodes+=1
        depth=max(depth,lev)
        if max(x,z)>N-M:return
        h=x+z+2*d-N
        B,W=N-z,N-x
        target=100*h*N*N
        leakage=(2*G*G*B*W+B+W-1)//(B+W)
        if -A*leakage>=target:return
        s=side(x,z,d,True)
        if s is None or A*(s[1]-leakage)>=target:return
        u=side(z,x,d,False)
        if u is None or A*(s[0]+u[0])>=2*target:return
        assert lev < 17, (R, k, x, z, d)
        half=d//2
        for i in (x,x+half):
            for j in (z,z+half):
                visit(i,j,half,lev+1)
    visit(0,0,N,0)
    print('shadow dyadic check (cutoff, per mille, boxes, depth)', R, k, nodes, depth)


def check_shadow():
    """Section 3. Check every finite Hall inequality used in the shadow proof."""
    assert 51*16 <= 20*25*2  # a*(2g/r)^2/2 <= 1
    _shadow_small(160)
    for cutoff, per_mille in ((160, 296), (300, 295), (500, 294), (1500, 293)):
        _shadow_large(cutoff, per_mille)



def check_matching():
    """Section 2. Check the seven affine certificates for reverse charges."""
    from fractions import Fraction as F
    k = F(67, 250)
    R, M = 2-4*k, F(17, 25)-k
    A, B = F(9, 100), F(16, 25)
    L, K = (B-M)/(B-A), (B-A)/M
    assert 0 < L < F(1, 2) < M/(A+B) < 1-L <= F(3, 5)
    table = (
        (0, 20, 88854, 46677, 5802, 81570, 30102, 34701),
        (20, 30, 83128, 47708, 12280, 79816, 35287, 26609),
        (30, 35, 79774, 43079, 15546, 79074, 38924, 21784),
        (35, 40, 79227, 39652, 15997, 77851, 39538, 19171),
        (40, 45, 77441, 38000, 18131, 78364, 42152, 16718),
        (45, 50, 75677, 38000, 19915, 77451, 44834, 11580),
        (50, 60, 73197, 38000, 22403, 77174, 49218, 6090),
    )
    prev, count, lower = 0, 0, F(1)
    for lo, hi, *nums in table:
        assert lo == prev < hi
        prev = hi
        v, a, c, H, P, N = (F(num, 100000) for num in nums)
        assert H > 0 and P >= 0 and 0 <= N < 2
        mid = F(lo+hi, 200)
        for t in (F(lo, 100), F(hi, 100)):
            for s, b in ((L, 1-L), (1-L, L), (M/(A+B), M/(A+B))):
                eps = M-A*s-B*b
                for d in (1-b, s):
                    for q in (1-d, b):
                        for y in (F(0), d):
                            for z in (F(0), 1-d):
                                u = d-t
                                j, w = d-y, d-y+z
                                e = (w+2*v*(2*q-b)-v*v*b
                                     +2*a*(2*d-s-j)-a*a*(s-j)
                                     +2*c*(z+b-2*q+2*d-s)-c*c*(2-z-b-s))
                                root = H*eps+(1-L)*(t*(y+z+d-2*mid)+mid**2)/(4*H)
                                bound = (1-d-q+(4/(2-N)**2-1)*u-2*N*N/(2-N)**2
                                         +K*(t*(L-d/2+y/2-F(4, 5)*z)-root)
                                         +P*(e-R))
                                assert bound > F(1, 2500), (lo, t, s, b, d, q, y, z)
                                lower = min(lower, bound)
                                count += 1
    assert prev == 60 and count == 672
    print('matching affine tests, least lower bound', count, lower)


if __name__ == "__main__":
    check_spectral()
    check_gram()
    check_orders()
    check_matching()
    check_shadow()
    check_rotations()
    print("All exact checks passed.")
