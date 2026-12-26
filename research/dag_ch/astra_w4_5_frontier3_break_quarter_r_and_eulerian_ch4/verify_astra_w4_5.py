"""Exact certificates for Wave 4 Slot 5. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial, isqrt


def check_eulerian():
    # Compare the rational bounds for the logarithm and radical in (E4).
    assert Q(2, 5)*Q(5, 12) == Q(1, 6)
    assert Q(1, 5)/(1+Q(5, 12)) > Q(27, 50)/4
    for lo, hi, bound in ((Q(0), Q(1, 2), Q(9, 5)), (Q(1, 2), Q(1), Q(8, 5))):
        assert 1-Q(3, 5)*hi >= (bound-1)**2
        assert Q(2, 5)*(Q(1, 2)+lo/3) > Q(27, 50)/bound**2

    def verify_graph(p, edges, all_orders=False):
        # Work with unnormalized positive integer vertex masses.
        nodes = range(len(p))
        out = [{j for a,j in edges if a == i} for i in nodes]
        inc = [{i for i,b in edges if b == j} for j in nodes]

        def mass(a):
            return sum(p[j] for j in a)

        deg = list(map(mass, out))
        assert deg == list(map(mass, inc))
        H = edges | {(i,k) for i,j in edges for k in out[j]}
        assert all((j,i) not in H for i,j in H)
        z = sum(p[i]*deg[i] for i in nodes)
        beta = sum(p[i]*p[j] for i,j in H-edges)
        assert 5*beta >= 3*z
        signed = Q(0)
        for A, I in ((out,inc),(inc,out)):
            for i in nodes:
                if not deg[i]:
                    continue
                ts = us = tus = 0
                for j in A[i]:
                    t,u = mass(A[i]&A[j]),mass(A[i]&I[j])
                    ts += p[j]*t
                    us += p[j]*u
                    tus += p[j]*t*u
                    signed += p[i]*p[j]*u*(Q(1,deg[i])-Q(1,deg[j]))
                assert ts == us
                assert 3*deg[i]*tus <= 2*us*(deg[i]**2-us)
        assert signed == 0
        M = [{j for j in nodes if i != j and (i,j) not in H and (j,i) not in H}
             for i in nodes]
        a = [sum(p[j]*(((i,j) in H)-((j,i) in H)) for j in nodes) for i in nodes]
        three_ev = sum(p[i]*(3*a[i]**2 + mass(M[i])**2
                              + 2*sum(p[j]**2 for j in M[i])) for i in nodes)
        D = sum(p[i]*deg[i]**2 for i in nodes)
        B0 = sum(p[i]**2*deg[i] for i in nodes)
        J = sum(p[i]*p[j]*p[k] for i in nodes for j,k in combinations(out[i], 2)
                if (j,k) not in edges and (k,j) not in edges)
        ev = 0
        for order in permutations(nodes) if all_orders else (tuple(nodes),):
            pos = {v:h for h,v in enumerate(order)}
            T = H | {(i,j) for i in nodes for j in M[i] if pos[i] < pos[j]}
            v = sum(p[i]*sum(p[j]*(((i,j) in T)-((j,i) in T)) for j in nodes)**2
                    for i in nodes)
            ev += v
            K = [[((i,j) in T)-((j,i) in T) for j in nodes] for i in nodes]
            gram = 2*sum(p[i]*p[j]*(1 if (i,j) in edges else -1)
                         *sum(p[h]*K[i][h]*K[j][h] for h in nodes) for i,j in T)
            loss = empty = 0
            for triple in combinations(nodes,3):
                x,y,w = triple
                arcs = [(i,j) for i,j in permutations(triple,2) if (i,j) in T]
                marks = [e for e in arcs if e in edges]
                cyclic = len({i for i,j in arcs}) == 3
                if cyclic:
                    assert len(marks) <= 1
                    pay = not marks
                    if pay:
                        empty += p[x]*p[y]*p[w]
                else:
                    pay = len(marks) == 1 and all(
                        (marks[0][0],h) in T and (h,marks[0][1]) in T
                        for h in triple if h not in marks[0])
                if pay:
                    loss += p[x]*p[y]*p[w]
            assert 12*(D+B0+2*(J+loss))+3*v == sum(p)**3-sum(w**3 for w in p)
            excess = sum(w*w for w in p)+4*z-sum(p)**2
            assert 3*gram == (3*sum(p)*excess + sum(p)**3 - sum(w**3 for w in p)
                              + 3*v + 48*empty)
        if all_orders:
            assert 3*ev == factorial(len(p))*three_ev
        return len(H)

    verify_graph([1,2]*3, {(i,(i+1)%6) for i in range(6)}, True)
    verify_graph([1,3,4,4,4,4], {(0,2),(1,2),(2,3),(3,4),(4,5),(5,0),(5,1)}, True)
    # A regular quotient on five vertices, each arc subdivided.
    E = set()
    for i in range(5):
        for step in (1,2):
            j = 5+2*i+step-1
            E.update(((i,j),(j,(i+step)%5)))
    verify_graph([100]*5+[1]*10, E)
    for k in range(1, 8):
        n = 4*k+1
        E = {(i,(i+j)%n) for i in range(n) for j in range(1,k+1)}
        assert verify_graph([1]*n, E) == n*(n-1)//2
        assert 4*len(E)+n == n*n
        assert 3*(16*k*k+1) > 2*n*n
    n = 129
    k = (n-1)//4
    E = {(i,(i+j)%n) for i in range(n) for j in range(2,k+1)}
    H = E | {(i,(i+j+h)%n) for i in range(n) for j in range(2,k+1)
             for h in range(2,k+1)}
    assert H == {(i,(i+j)%n) for i in range(n) for j in range(2,2*k+1)}
    t = Q(1,n)
    assert 16*t*t < Q(1,9)
    assert (1-t)**2/2-8*t > Q(1,3)+16*t*t
    assert (1-t*t)/8-t > Q(331,10125)
    assert Q(1,16)+4*t < Q(471,4000)
    print("Eulerian checks OK, including 1440 priority orders and both rotation families")


def check_order_55():
    def possible(k, ell):
        p = k*(27-ell)-k*(k-1)//2
        s = 55-k-ell
        if p < 0:
            return False
        q, rem = divmod(p,s)
        internal = k*(k*k-1-int(k%2 == 0))//4
        return 8*k*(k-1) <= internal + k*p - s*q*q-rem*(2*q+1)

    cap = [55]+[max(l for l in range(28) if possible(k,l)) for k in range(1,20)]
    assert cap[1:] == [27,19,19,18,18,17,17,16,16,16,16,15,15,15,15,15,15,14,14]
    types = [(x,z) for x in range(1,20) for z in range(1,20)
             if x+z >= 27 and cap[x] >= z+1 and cap[z] >= x+1]
    assert types == [(13,14),(14,13),(14,14)]
    for x,z in types:
        for a,b in types:
            for k in range(min(x,a)+1):
                for l in range(min(z,b)+1):
                    if max(k,l) < 2 or x+a+1-k > cap[l] or z+b+1-l > cap[k]:
                        continue
                    if max(x+z,a+b) == 28:
                        assert max(cap[k],cap[l]) <= 15
                    if (x,z) == (a,b):
                        assert (z == 14 and cap[k] <= 15) or (x == 14 and cap[l] <= 15)
            for t in range(1,15):
                if 32*(t-1) <= (55-z-a-2)*t:
                    assert t <= (5 if max(x+z,a+b)==28 else 6)
    assert 29+28+28-9-9-10 > 55 and 3 < 8-3
    print("Order 55 intersection bounds OK")


def check_finite_shadow():
    """W3 integer cut bounds with a common active count and a new mass floor."""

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
        q = (100*m*b*x + (2*g-100*m-100*b)*c)*100*(b+w) - 2*g*g*b*w
        return A*q >= 1000000*h*r*r*(b+w)

    def lower(x, z, data, first, refine):
        # Units are 1/10000 for the lower bound on 2F.
        lo, hi, u = data
        b, w = r-z, r-x
        alpha = (6*g-300*b+100*m-100*x if first else 2*g-200*b+400*m-100*x)
        base = (10000*m*x*(b-m+x if first else x-2*m)
                + x*x*(2500*x-100*g) - w*g*g
                + 100*x*(100*b-100*m-g) + 5000*x*x + 2500*x)
        slope = 100*(alpha-100)
        if not refine:
            c = max(lo, min(hi, x*b - (b*slope//20000)))
            return base + min(slope*j + 10000*(x*b-j)**2//b
                              for j in (max(lo, c-1), c))
        best = []
        for c in range(lo, hi+1):
            if first and simple(x, z, c):
                continue
            ss = square_sum(x*b-c, b)
            if ss + square_sum(c-x*(x+1)//2, w) > u:
                continue
            score = (base + slope*c + 10000*ss
                     + (10000 if first else 20000)*(c-m*x)**2//x)
            best.append((score, w*g-100*(c-x*(x+1)//2)))
        return sorted(best)

    orders, local, tests, refined = 0, 0, 0, 0
    assert 5*500 > 147*17
    for r in range(1,500):
        m = 5*r//17 + 1
        if (r==27 or m*27>8*r or (r>=160 and 1000*m>=296*r)
                or (r>=300 and 1000*m>=295*r)):
            continue
        orders += 1
        A,G = (290,38) if r in (44,61) else (255,40)
        assert 2*A*G*G <= 100**3
        g = G*r
        if not any(bounds(x, r+1-x) and bounds(r+1-x, x)
                   for x in range(m+1, r-m+1)):
            local += 1
            continue
        for x in range(1, r-m+1):
            for z in range(1, r-m+1):
                h, b, w = x+z-r, r-z, r-x
                if -1000000*h*r*r*(b+w) >= 2*A*g*g*b*w:
                    continue
                s = bounds(x, z)
                if s is None or simple(x, z, s[0] if 2*g >= 100*(m+b) else s[1]):
                    continue
                t = bounds(z, x)
                if t is None:
                    continue
                tests += 1
                for refine in (False, True):
                    refined += int(refine)
                    left = lower(x, z, s, True, refine)
                    right = lower(z, x, t, False, refine)
                    if refine:
                        target=2000000*h*r*r
                        for l,d1 in left:
                            for t,d2 in right:
                                if (l+t)*A>=target: break
                                low=(d1-d2)**2//(b+w)
                                if (l+t+low)*A < target:
                                    raise AssertionError((r,x,z,l,t,low))
                        break
                    if A*(left+right) >= 2000000*h*r*r:
                        break
    assert (orders,local,tests,refined) == (145,0,74748,56)
    print("Shadow cuts (orders, local, quadratic, coupled)", orders,local,tests,refined)


def check_matching_obstruction():
    # W3 (2.1)-(2.6) with the reference density still 1/5.
    k, A, B = Q(26,100), Q(9,100), Q(64,100)
    M = Q(17,25)-k
    L, K = (B-M)/(B-A), (B-A)/M
    d,q,s,b,y,z = (Q(t,100) for t in (55,48,58,54,7,9))
    j,w,t = d-y,d-y+z,d
    assert A*b+B*s <= M and A*s+B*b <= M
    assert d <= s and q <= b and d+q > 1
    assert 0 <= y <= d and 0 <= z <= 1-d
    assert min(b,s-j,2-z-b-s) > 0
    assert max(abs((2*q-b)/b), abs((2*d-s-j)/(s-j)),
               abs((z+b-2*q+2*d-s)/(2-z-b-s))) <= 1
    projection = w+(2*q-b)**2/b+(2*d-s-j)**2/(s-j)+(z+b-2*q+2*d-s)**2/(2-z-b-s)
    assert projection == Q(56783,59250) < 2-4*k
    assert (M-A*b)/B == Q(".5803125") > t
    radicand = (1-L)*(M-A*s-B*b)*t*(y+z)
    lower = Q(34,1000)
    assert radicand == Q(3663,3125000) > lower**2
    bracket = t*(L-d/2+y/2-4*z/5)-lower
    assert 0 < bracket and 1-d-q+K*bracket < -Q(1,100)
    print("W3 matching obstruction at 13/50", projection, radicand)


def check_local_hall():
    p, state = 71,117
    r,n = 2*p-1,4*p-1
    rows = [0]*n

    def next_word():
        nonlocal state
        state = (1664525*state+1013904223) % (1<<32)
        return state

    def arc(i,j):
        assert i != j and not (rows[j]>>i & 1)
        rows[i] |= 1<<j

    steps = sorted({i*i % p for i in range(1,p)})
    for v in range(2*p):
        for step in steps:
            arc(v,v-v%p+(v+step)%p)
    steps = [i if next_word() >> 31 else r-i for i in range(1,p)]
    for v in range(r):
        for step in steps:
            arc(2*p+v,2*p+(v+step)%r)
    for i in range(p):
        pool = list(range(1,r))
        for t in range((p-3)//2):
            j = t+next_word()%(r-1-t)
            pool[t],pool[j] = pool[j],pool[t]
        selected = {0,*pool[:(p-3)//2]}
        for j in range(p):
            arc(i,p+j)
        for j in range(r):
            a = 2*p+j
            if j in selected:
                arc(i,a)
                arc(a,p+i)
            else:
                arc(p+i,a)
                arc(a,i)

    assert all(m.bit_count()==r for m in rows)
    assert all(sum((rows[i]>>j&1,rows[j]>>i&1))==1
               for i in range(n) for j in range(i))
    mu = min((rows[j] & ~rows[i]).bit_count()
             for i in range(n) for j in range(n) if rows[i]>>j & 1)
    assert mu == 36 and 4*mu > r
    pivot = 2*p
    X = (1<<p)-1
    Z = X<<p
    assert rows[pivot] & Z == Z and not rows[pivot] & X
    assert all(rows[i] & Z == Z and rows[i]>>pivot & 1 for i in range(p))
    assert 2*p > r
    print("Regular local Hall witness (n, r, mu)", n, r, mu)


def check_fpm():
    """Section 2. Check the nine affine certificates for reverse charges."""
    from fractions import Fraction as F
    k = F(133, 500)
    R, M = 2-4*k, F(17, 25)-k
    A, B = F(9, 100), F(16, 25)
    L, K = (B-M)/(B-A), (B-A)/M
    assert 0 < L < F(1, 2) < M/(A+B) < 1-L <= F(3, 5)
    table = (
        (0,20,891333,461967,38149,814761,293020,345836),
        (20,30,834186,453424,105241,799621,342961,266051),
        (30,35,803073,422881,138366,793108,376105,217890),
        (35,38,792455,399695,148676,786465,388332,189046),
        (38,40,788162,391580,154103,782227,394285,171058),
        (40,42,780381,381936,164791,785503,406114,167297),
        (42,45,769454,368062,178940,787185,423360,148221),
        (45,50,760098,352973,201330,788875,447413,109836),
        (50,60,767239,337833,242819,794680,476718,15686),
    )
    prev, count, lower = 0, 0, F(1)
    for lo, hi, *nums in table:
        assert lo == prev < hi
        prev = hi
        v, a, c, H, P, N = (F(num, 1000000) for num in nums)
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
                                root = H*eps+(1-L)*(t*(y+z+(M-A*b)/(2*B)-mid)+mid**2/2)/(4*H)
                                bound = (1-d-q+(4/(2-N)**2-1)*u-2*N*N/(2-N)**2
                                         +K*(t*(L-d/2+y/2-F(4, 5)*z)-root)
                                         +P*(e-R))
                                assert bound > F(1, 10000), (lo, t, s, b, d, q, y, z)
                                lower = min(lower, bound)
                                count += 1
    assert prev == 60 and count == 864
    print('matching affine tests, least lower bound', count, lower)


def check_donors():
    k, lam, nu = Q('.284'),Q('.022'),Q('.0001')
    S, R, L = 2-16*k/5,2-4*k,2*k-Q('.125')
    s0, sp = Q('1.048'),Q('1.018')
    d0, dp, D = Q('.497'), Q('.463'), Q('.551')
    eta0, c = Q('.027'), Q('.46')
    for s, y, low in ((s0,1-nu,d0),(sp,1-lam,dp)):
        assert 2*y>s and (2*y-s)**2 > R*s
        assert s/2-5*(S-s)/8 >= low
    assert eta0 == 5*(S-s0)/8 and S/2+eta0/5 <= D
    assert R < (4*Q('.73')-2)**2*s0
    assert (2-d0-dp)/4 < k and (1-2*k)/(1-k) < Q('.604')
    assert d0+dp > Q('.604')
    assert Q('.75')-(Q('.604')-dp)/d0 > c
    assert L==Q('.443') and S==Q('1.0912')
    leaves,depth = 0,0
    def visit(a,b,u,v,level):
        nonlocal leaves,depth
        if u>b:
            return
        v=min(v,b)
        s=S-8*a/5
        d=S/2-9*b/5
        h=v/c**2
        for _ in range(2):
            h=v/max(c,(dp-h/2)/D-Q('.25'))**2

        def count(tol):
            g=(s-1+tol+h)/d
            if g>=Q('.5'):
                return 10
            return (b-u)/((Q('.5')-g)**2+(b-u)/s)+v/(2*(Q('.75')-g/2)**2)

        p,p0=count(lam),count(0)
        H=Q('.73')*(s-s0)
        delta=H/(L+9*H/8)
        if k-p > S-1 and p0*delta < lam*(k-p):
            leaves+=1
            depth=max(level,depth)
            return
        assert level < 18, (a,b,u,v,p,p0)
        mid,half=(a+b)/2,(u+v)/2
        for i,j in ((a,mid),(mid,b)):
            for x,y in ((u,half),(half,v)):
                visit(i,j,x,y,level+1)
    visit(Q(0),eta0,Q(0),eta0,0)
    assert (leaves,depth) == (196,5)
    print("Shadow donor intervals (leaves, depth)",leaves,depth)


def check_spectral():
    A, tmin, lam = Q(529, 1000), Q(479, 1000), Q(27, 100)
    q, d, rho, tau = Q(3, 5), Q(84, 1000), Q(1156, 1000), Q(84, 100)
    B = 4*A*rho/(3*q)
    a0 = 1/(3*A)
    assert Q(2, 9)/A > Q(42, 100)
    assert A/2 + Q(21, 100)*(A-Q(42, 100)) < Q(1, 3)
    assert a0 > Q(630, 1000) and Q(1, 2)-a0*a0 < Q(321, 1000)**2
    assert (a0-Q(321, 1000))/A > Q(58, 100)
    assert a0 > Q(195,100)*Q(321, 1000)
    s = A-tmin
    assert Q(2,3)*A - (Q(2,3)-Q(321, 1000)+Q(113, 100)*s)*s < Q(1, 3)

    # The low-variance part of the one-star inequality.
    for i in range(4096):
        assert 1-Q(2*(i+1), 3*4096) >= rho*(tau-Q(i*i, 3*4096**2))**2
    # For larger y use the endpoint bound and 2/3-y together.
    assert Q(917,1000)**2 > tau
    for i in range(3333,8400):
        assert max(Q(83,1000), Q(2,3)-Q(i+1,10000)) >= rho*(tau-Q(i,10000))**2

    # Cosine polynomial in the asymptotic spectral theorem. All coefficients are nonnegative.
    coeff = [Q(v, 10**7) for v in (
        293300, 367212, 223210, 271349, 286265, 150409, 0,
        69219, 88861, 26906, 0, 8662, 721)]
    assert min(coeff) >= 0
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
        assert depth < 22, (lo, hi, upper, lower)
        i, a = certify(lo, mid, depth+1)
        j, b = certify(mid, hi, depth+1)
        return i+j, max(a,b)
    left = certify(Q(-1), Q(0), 0)
    right = certify(Q(0), Q(1), 0)
    # Complete the square after (1-S/A)^2 >= 1-2S/A.
    lin = lam + 2*coeff[0]/A + Q(321, 1000) - Q(2,3)
    net = coeff[0]-B*d*d - (Q(2,3)*A-Q(1,3)) - lin**2/(4*Q(113,100))
    assert lin > 0 and net > Q(13, 100000)
    assert left[0]+right[0] == 12277 and max(left[1],right[1]) == 16
    print("Spectral check (intervals, depth, margin)",
          left[0]+right[0], max(left[1], right[1]), net)


def check_finite_spectral():
    # Work with exponents to avoid constructing the order bound.
    dim = 10**12
    exponent = 29*dim
    assert 27*(dim+2) <= exponent
    assert 3*(exponent+7) < 10**14
    assert 30*dim-exponent > 16
    eps = Q(1, 10**6)
    assert 8*eps**2 < (3*eps)**2
    assert Q(50001, 10**5)-4*eps**2-Q(1, 2)-3*eps >= 6*eps
    assert 3*Q(1, 10**7)+3*eps < 6*eps
    M = Q(500021, 10**6)
    assert Q(50001, 10**5)+Q(1,10**10) < M
    corr = Q(333332, 10**6)
    assert (1-eps**2)/3-eps > corr
    assert 2*corr*corr > Q(44,100)*M
    gap = 16*eps
    assert 2*M/3-corr < gap
    assert Q(2,3)-gap/Q(44,100) > Q(6666,10**4)
    assert Q(1,2)-Q(6666,10**4)**2 < Q(24,100)**2
    assert gap/(Q(2,3)-Q(24,100)) < 40*eps
    t0 = Q(4999,10**4)
    assert 3*corr/2-40*eps > t0
    op = Q(45,10**4)
    assert 20*eps < op**2
    assert Q(45,100)/9+8*M/9+Q(1,10**10) < t0
    assert Q(45,100)**2/2 > Q(3,10)**2
    assert (Q(501,1000)*Q(22,7)/8)**2 < t0/2*(Q(1,2)-9*op)**2
    assert (Q(1,4)-Q(1,11**2)) / 24 > Q(1,100)
    assert Q(6,5)*Q(6,100*3*9**3) > gap
    print("Finite spectral constants OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Exact checks require enabled assertions")
    check_eulerian()
    check_order_55()
    check_matching_obstruction()
    check_local_hall()
    check_fpm()
    check_donors()
    check_finite_shadow()
    check_finite_spectral()
    check_spectral()
    print("All exact checks passed.")
