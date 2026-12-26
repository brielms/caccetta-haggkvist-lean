#!/usr/bin/env python3
"""DATG 105. Run from the project root with -B -u -W error."""
import ast
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


def verify_cuts():
    # Each tuple records Q_0, 100 C, 1000 H, 1000 U.
    rows = [(720,590,166,215), (800,450,155,195), (1000,330,140,157),
            (1250,270,121,132), (1500,240,116,111), (2000,210,101,89),
            (2200,199,99,82), (3000,181,88,65), (5000,161,76,45),
            (8000,149,65,33), (10000,144,66,28), (20000,134,61,18),
            (50000,125,43,11), (100000,120,37,8), (10**6,111,21,3),
            (10**7,106,12,1), (10**8,104,7,1)]

    def highroot(x):
        u = isqrt((x.numerator*10**12)//x.denominator)+1
        z = F(u,10**6)
        assert (z-F(1,10**6))**2 <= x < z*z
        return z
    # Bound after subtracting (1+2 sigma)q/4, increasing with sigma.
    assert F(7,4)+F(1,8)+(F(1,2)+F(1,1440))**2/2 < F(15,4)
    for n,c,h,v in rows:
        y,C,H,U = F(1,n),F(c,100),F(h,1000),F(v,1000)
        a = 1-C*y
        m0 = highroot(7*y+15*y*y)
        D0 = 2*(m0+3*y)/(a*(1-y))
        assert 2*D0 <= 3
        m1 = highroot((1+4*D0)*y+15*y*y)
        D1 = 2*(m1+2*y)/(a*(1-y))
        K = (1-y)/2-H-U-2*y
        R = 1-m1/(a*H)
        Rp = 1-m1/(a*U)
        assert C>=1 and a>0 and K*a>y and R>0
        assert Rp > 1+D1-R/2, n
        assert 2*a*K*C>=2-R, n
    s=F(1,32)
    a=1-2*s**4
    assert 1+F(7,2)*s<2
    assert 7+15*s**4 <= F('2.65')**2
    assert 2*(F('2.65')+3*s*s)/(a*(1-s**4)) <= F('5.4')
    assert 1+4*F('5.4')*s*s+15*s**4 <= F('1.02')**2
    assert 2*(F('1.02')+2*s*s)/(a*(1-s**4)) <= F('2.1')
    assert F('1.02')/(a*F('0.7')) <= F('1.46')
    assert 1-F('1.02')/(a*3)>=F('0.65')>1+F('2.1')*s*s-(1-F('1.46')*s)/2
    assert F('1.4')+6*s+7*s**3 <= F('1.59')
    assert F('3.5')-F('1.59')*(1+F('3.5')*s) >= F('1.46')
    assert 1-F('1.59')*s>2*s**4
    assert 1+F(5,6)+F(25,72)>2
    assert (2+F(2,3))/16<F(1,5)
    # The shifted common-column implication at p=q+1.
    assert 2*F(1,10**30)<F(1,10**10)
    assert 2/(1-2*F(1,10**60)) < 4
    # Independent summation by parts with split masses and integral square slack.
    checked=0
    for m in range(1,33):
        for a in (F(1),F(17,19),F(99,100)):
            for w in range(1,m+1):
                shells=[a+F((i*13+m)%5,11) for i in range(1,w+1)]
                shells[-1]*=F(2,5)
                y=sum(shells)
                cost=sum(a*(m-i)*x for i,x in enumerate(shells,1))
                lowsum=a*(m-w)*y+a*a*w*(w-1)/2
                lower=(m-F(1,2))*a*y-y*y/2-a*a/8
                assert cost>=lowsum>=lower
                assert lowsum-lower==(a*w-a/2-y)**2/2
                checked+=1
    # Exact loss of the earlier scalar continuation and the excess term
    # that its final summation by parts omitted.
    assert 1/(F(167,1000)-F(1,10**7))+F(1,10**4)<6
    for q in (10**7,10**7+1,10**9+7,10**15):
        N=167*q//1000
        old=1-F(1,q)-F(1000,q*q)
        assert q*(1-(old-F(1,N)+F(1,q)))==F(q,N)+F(1000,q)
    convolutions=0
    for t in range(2,65):
        for a in (F(7,8),F(99,100),F(1)):
            for offset in range(4):
                f=[a*i for i in range(t+1)]
                e=[F(0)]+[F((i*11+offset)%7,11) for i in range(1,t+1)]
                z=[fi+ei for fi,ei in zip(f,e)]
                value=2*sum((z[i]-z[i-1])*f[t-i] for i in range(1,t))
                slack=2*sum(e[i]*(f[t-i]-f[t-i-1]) for i in range(1,t))
                assert value-slack==a*a*t*(t-1)
                assert f[t]**2-(value-slack)==a*a*t
                convolutions+=1
    print("Convolution loss",convolutions,"exact identities")
    print('Cut bounds', len(rows), 'uniform ranges, one infinite formula,',checked,'split prefixes')


def verify_paths():
    from itertools import product
    stars=vertices=0
    for q in range(2,101):
        for p in (q,q+1):
            j,r=p//2,(p+1)//2
            n=2*q+3+r
            a=[{(i+1)%n} for i in range(n)]
            for i in range(n-r,n):
                a[i].add(r+1)
            rev=[set() for _ in a]
            for i,row in enumerate(a):
                for v in row:
                    rev[v].add(i)
                cur={i}
                for _ in range(p):
                    cur={z for u in cur for z in a[u]}
                    assert i not in cur
            def ball(adj,l):
                seen={0}
                for _ in range(l):
                    seen |= {z for u in seen for z in adj[u]}
                return seen
            x=[F(0)]
            w=[F(0)]*(r+2)
            for i in range(1,r+1):
                x.append((1-x[-1])/q)
                assert x[i]==(1-F(-1,q)**i)/(q+1)
            x += [F(1)]*(2*q+2-r)+[F(0)]*r
            assert len(x)==n and min(x[i]+q*sum(x[v] for v in a[i]) for i in range(n))==1
            D=(2-F(-1,q)**j-F(-1,q)**r)/(q+1)**2
            assert 0<D<=(F(1,4) if p>q else F(1,3))
            cost=sum(x[i] for l,b in ((j,r),(r,j)) for i in ball(a,l)|ball(rev,b))
            assert cost==F(p,q+1)+D
            assert (p>q or (cost==1 if q==2 else cost<1))
            for i in range(r,0,-1):
                w[i]=(1+int(i<=j)-w[i+1])/q
            assert all(0<w[i] and q*w[i]+w[i+1]==1+int(i<=j) for i in range(1,r+1))
            assert sum(w)==cost
            # The reduced square LP for the directed path has this exact inverse pair.
            assert all(x[i-1]+q*x[i]==1 for i in range(1,r+1))
            stars+=1
            vertices+=n
    # Scalar tests here exercise the affine identity, without claiming realizability.
    affine=0
    for q in range(2,13):
        j,r=(q+1)//2,(q+2)//2
        D=(2-F(-1,q)**j-F(-1,q)**r)/(q+1)**2
        w=[F(0)]*(r+2)
        for i in range(r,0,-1):
            w[i]=(1+int(i<=j)-w[i+1])/q
        for tail in product([0,1,2],repeat=r):
            s=(0,)+tail
            assert sum(s[:j+1])+sum(s)==q*(1+D)+sum(
                w[i]*(s[i-1]+q*s[i]-q) for i in range(1,r+1))
            affine+=1
    print('Path bounds',stars,'star graphs,',vertices,'vertices,',affine,'affine checks')


def verify_twins():
    from itertools import combinations
    S={0,1,3}
    tests=0
    for q in range(4,51):
        l=2*q+5
        for p in (q,q+1):
            j,r=p//2,(p+1)//2
            path=sum((1-F(-1,q)**i)/(q+1) for k in (j,r) for i in range(1,k+1))
            assert path>F(q,q+1)
            if p==q+1:
                assert path==1+(2-F(-1,q)**j-F(-1,q)**r)/(q+1)**2
            b=F(2,q)
            assert b<=1-F(2,q) and path+b>1
            assert 1-F(2,q)-b*(1+3*q)<0
            assert l-1>r
            # Reconstruct all label masks on a representative layer.
            out=[{(x+i)%7 for i in S} for x in range(7)]
            inc=[{x for x in range(7) if i in out[x]} for i in range(7)]
            T=[set(range(7))-row for row in inc]
            assert all(len(row)==4 for row in T)
            assert all(sum(i in row for row in T)==4 for i in range(7))
            for x,y in combinations(range(7),2):
                assert out[x]!=out[y] and len(inc[x]&inc[y])==len(out[x]&out[y])==1
            for x in range(7):
                for y in range(7):
                    assert F(len(T[x]&inc[y]),4)*b*q==int(x!=y)
            # Module closure for each displacement, up to translation.
            assert {i%7 for i in range(l+1)}==set(range(7))
            assert all((d+1)%l != 1 for d in range(1,l))
            tests+=1
    print('Twin/PSD tests',tests,'prime layer models')

def verify_boost():
    """Endpoint checks for (1.B) and (1.C), with all roundings adverse."""
    from fractions import Fraction
    F = Fraction
    q = 10**60
    u = F(1, q)
    w = F(1, 10**30)
    eps = F(1, 10**13)
    delta = F(1, 10**10)
    beta = F(1, 10**5)
    assert w*w == u and (2*eps)**4 >= 7**4*u
    a = 1-(1+eps)*u
    second = 1-F(3, 2)*u
    low_ell = (1-u)/2
    assert 0 < second < a < 1
    # (1.C) with J in [-1/10,beta*q].  The bound for y uses X<q.
    assert F(1, 2)+beta+2*u < F('0.6')
    assert F('0.6')*beta+4*u < F(1, 200)**2/4
    hit = 1-F(1, 200)/(a*F(1, 40))
    scale = 2*a*(low_ell-2*(F(1, 40)+u))
    loss = (F(1, 200)+2*u)/(a*low_ell)
    assert loss < F('0.011') and hit > F('0.79') and scale > F('0.89')
    assert min(2*hit, F(3, 2)*scale) > 2*F('1.011')-F('0.79')
    # Small-excess cuts, including the worst backward step.
    h = F(1, 10**14)
    assert 7+15*u <= 16
    R = 1-4*w/(a*h)
    k = low_ell-2*(h+u)
    assert R >= 1-h and 2*second*k >= 1-5*h
    assert (4*w+3*u)/(a*low_ell) < h
    assert 2*R > 2*(1+20*delta+h)-R
    denom = 1-5*h-2*u
    assert (1+eps)*denom >= 1+h and 3*denom >= 2
    assert 2*8 <= 20 and 1+eps+60*delta <= 1+F(7, 10**9)
    bad_fraction = (2*delta+F(7, 2*10**9))/F(1, 10**7)
    assert bad_fraction < F('0.04')
    assert low_ell-2*u-bad_fraction >= F('0.45')
    # The internal degree test and the two disjoint contributions.
    V = 1+F(3, 10**9)
    assert 1+20*delta+h <= V
    floor = 1-F(1, 10**7)
    baseline = 1-F(2, 10**7)
    assert min(2*R, 2*floor*a*k) >= baseline
    assert 2*V-R <= 1+F(7, 10**9)
    assert F('0.001')/(1+F(7, 10**9)) >= 2*u+beta
    assert min(2*R, 2*floor*(second*k+beta)) > 1+beta
    bad_mass = V*(1+F(7, 10**9)-baseline)/(1+beta-baseline)
    assert bad_mass < F('0.03') and R-bad_mass >= F('0.96')
    assert 1-V*u-F('0.001') >= F('0.998')
    assert F('0.002')*V/(F('0.96')-F('0.75')) < F('0.01')
    assert baseline/2 > F('0.49') and F('0.49')+F('0.75') > V
    assert F('0.998')-F('0.01') >= 1-F('0.02')
    assert baseline/2-(V-R) > F('0.48')
    assert F('0.48')-F('0.02')-F(1, 4)-V*u > F('0.20')
    assert F('0.20')*F('0.96')*F('0.45') > delta+eps
    print("Common-column gain: all rational envelopes passed, C =",
          1-delta, "for q >= 10^60")
def verify_abelian():
    """The finite leaves of A.5, algebra in A.2--6, and independent mask tests."""
    from itertools import combinations, combinations_with_replacement, product
    from math import prod

    leaves = residual_count = 0
    residual = []
    for t in range(5):
        for c in range(1, 13):
            d = c + 3 * max(0, (c + 2 - t) // 2)
            for vs in combinations_with_replacement(range(c), 3):
                if sum(vs) >= c:
                    continue
                bounds = tuple(5 - t + 5 * v for v in vs)
                if c >= 5:
                    leaves += 1
                    if bounds[-1] <= d or 2 * prod(bounds) <= d**3:
                        continue
                    assert max(bounds[-1] - (t or 5), 10 - t) <= d
                    residual.append((t, c, d, *bounds))
                elif c >= t or (c, t) in ((2, 3), (3, 4)):
                    leaves += 1
                    z = t or 5
                    assert prod(bounds) <= d**3 + z**3 + d * z * sum(bounds)
                    # Determinant identity behind the two strict comparisons.
                    a, b, g = bounds
                    assert ((a*g - d*z)*(b*g - d*z) -
                            (d*d + z*g)*(d*g + z*z) ==
                            g*(prod(bounds) - d**3 - z**3 - d*z*sum(bounds)))
                else:
                    assert (c, t) in ((1, 2), (1, 3), (1, 4), (2, 4))
                    residual_count += 1
    assert residual == [(0, 5, 14, 10, 10, 15), (2, 5, 11, 8, 8, 13),
                        (4, 5, 8, 6, 6, 11)]
    assert all(5 * 13 >= 53 + 3 * t for t in range(5))
    assert [h for h in range(1, 101) if 3*(2*h//5+1)-2 < h] == [2]
    assert [k for k in range(1, 4) if 4*k % 5 == 3] == [2]
    for k in range(2, 501):
        for t in range(5):
            for tp in (2, 3, 4):
                u, rem = divmod(k*tp-t, 5)
                if rem or u < 0:
                    continue
                assert 0 <= u < k and 5*(u+1) > k*tp
                if tp == 4:
                    assert 2*(u+1) > k + k-u-1
                    assert 5*(k-u)-t == k
        if (3*k-3) % 4 == 0:
            u = (3*k-3)//4
            assert k % 4 == 1 and 2*(u+1) > k
    for k in range(3, 45):
        for h in range((k-3)//2 + 1):
            for l in range(16):
                assert l*k+h+1 < (2*l+1)*(k-h)
                for j in range(1, 16):
                    assert ((j-1)*k + 2*h + 2) * max(1, 1+l-j) > 2*l*h
    # Check the critical-pair lemma on all X and all minimum-size
    # Y or D in the indicated cyclic groups and two noncyclic groups.
    mask_count = 0
    for n, block in [(n, n) for n in range(2, 11)] + [(8, 4), (9, 3)]:
        def plus(x, y):
            return ((x//block + y//block) % (n//block))*block + (x+y) % block
        for m in range(n//2):
            ys = list(combinations(range(n), m+1))
            for X in combinations(range(n), m+2):
                sizes = [len({plus(x, y) for x in X for y in Y}) for Y in ys]
                if 2*m+2 in sizes:
                    assert min(sizes) >= 2*m+2
                mask_count += len(ys)
    # Test the small-quotient alignment when a gap of length one
    # does not specify the common step of the three summands.
    align = 0
    for sets in product(combinations(range(5), 2), repeat=3):
        if {sum(x) % 5 for x in product(*sets)} != set(range(4)):
            continue
        zs = [x for x in product(*sets) if sum(x) % 5 == 0]
        align += 1
        if len(zs) == 1:
            assert all((b-a) % 5 in (1, 4) for a, b in sets)
        else:
            assert any(sum(a != b for a, b in zip(x, y)) == 2
                       for x, y in combinations(zs, 2))
    arithmetic = 0
    for q in range(4, 257):
        r, e = divmod(q, 3)
        if q >= 6:
            assert (r-1)**2*(4*r+1) < 4*r**3
            assert 2*(3*r+3)**2 <= (3*r)**3
            for c, J in product(range(2, 8), range(1, 5)):
                lhs = 4*(e*c+6*r+2*e-3+3*e*J)
                if lhs > 9*r*(c+3*J):
                    assert (r, e, c, J) == (2, 2, 2, 1)
                    assert 2*13*25 < 10**3
            for t in range(2*r+1, q):
                x = q-t
                if x*x*(x+q) > 4*r**3:
                    assert (e, t-2*r) in ((1, 1), (2, 1), (2, 2))
                    assert (r+1)**2 <= 2*r*t
                    for m in (0, 1, 7):
                        N = q*m+t
                        if (e, t-2*r) == (2, 1):
                            assert N-r*(3*m+2) == 2*m+1
                        else:
                            a, b = (r, 1) if e == 2 else (r-1, 2)
                            assert (N-1-a*(3*m+2))//b == 2*m+1
        elif q == 4:
            assert all(20*c >= 5+15*t for c in range(1, 6)
                       for t in range(min(c, 3)+1))
        r, eps = divmod(q, 2)
        for t in range(r+1, 2*q//3 + 1):
            E = t-r
            assert q >= 5 and 2*E <= r and 3*E <= r+2*eps
            assert (q-t)**2 <= t*(t-1)
            for m in (0, 1, 2, 13):
                N = q*m+t
                b = 2*m+1
                a, j = 2*E-eps, r-E+eps
                assert a+2*j == q and a*(m+1)+j*b == N
                assert N-1-((q-1)//2)*b <= j*b
                assert E*(2*m+2)+(r-E)*b+eps*m == N
                assert 2*m+E <= (r-E)*b
                assert N-1-((q-3)//2)*b-(1-eps)*m <= 3*m+E+1
                for delta in range(2, E+2):
                    l, f = divmod(t, delta)
                    assert 3*l+2*f <= q and (f or l >= 2)
                    assert l*(3*m+delta)+f*b+(q-3*l-2*f)*m == N
                a, j = 2*E+1-eps, r-E-2+eps
                assert j >= 0 and a+3+2*j == q
                assert N-1-(3*m+1)-((q-4)//2)*b-eps*m == m+E
                assert m+E <= 3*m+1+j*b and a*(m+1)+3*m+1+j*b == N
                arithmetic += 1
    # Real orbit witnesses, including a mutual pair and a singly
    # heavy edge of positive pair total when the parameters permit it.
    examples = 0
    for q in range(2, 27):
        for n in (q+1, q+2):
            assert 1+q <= n and (1+q == n) == (n == q+1)
            # Every nonempty proper module would be closed under predecessors.
            for x in range(n):
                assert len({(x-i) % n for i in range(n)}) == n
        if q < 5:
            continue
        r = q//2
        t, s = r+1, r+1
        n = t*s
        K = set(range(0, n, t))
        F = {(x+1) % n for x in K}
        # P84 (4.12) at m=0. The leaves have distinct internal labels
        # in the residual pair, and the center stabilizer has order s.
        S = [[set(), K, K], [F, set(), {0}], [F, {t}, set()]]
        H = [[q*len(S[i][j])-n + ((s if i == 0 else 1) if i == j else 0)
              for j in range(3)] for i in range(3)]
        p = (2, 1, 1)
        for B in (H, list(zip(*H))):
            scores = [sum(a*b for a, b in zip(row, p)) for row in B]
            assert max(scores) <= 0 and (max(scores) == 0) == (q % 2 == 1)
            assert (min(scores) == 0) == (q % 2 == 1)
        for i in range(3):
            states = {(i, 0)}
            for _ in range(q):
                states = {(j, (x+y) % n) for v, x in states
                          for j in range(3) for y in S[v][j]}
                assert (i, 0) not in states
        examples += 1
        # Exactly one mutual pair. The singly heavy 31 has positive total.
        # Use three regular orbits so the truncated 13 mask is admissible.
        S = [[set(), K, set(sorted(K)[:n//q])], [F, set(), K], [F, set(), set()]]
        H = [[q*len(S[i][j])-n + int(i == j)
              for j in range(3)] for i in range(3)]
        assert H[0][2] <= 0 < H[0][2] + H[2][0]
        assert min(H[0][1], H[1][0], H[1][2], H[2][0]) > 0
        assert H[2][1] < 0 and max(H[0][j]+H[2][j] for j in range(3)) <= 0
        for i in range(3):
            states = {(i, 0)}
            for _ in range(q):
                states = {(j, (x+y) % n) for v, x in states
                          for j in range(3) for y in S[v][j]}
                assert (i, 0) not in states
        examples += 1
    print("Abelian A:", leaves, "finite leaves,", residual_count,
          "structural tuples,", len(residual), "arithmetic exceptions,",
          mask_count, "critical-pair sums,", align, "alignment triples,",
          arithmetic, "bottom checks,", examples, "orbit games")

def verify_balls():
    """Replay the shell and order inequalities, then build the reset graphs."""
    from itertools import combinations, product

    cuts = 0
    for d in range(2, 49):
        for q in range(max(3, 2*d-4), 2*d+10):
            i, l = q//2, (q+1)//2
            for j in range(2, l+1):
                assert j*d-1 <= (2*j-1)*(d-1) <= q*(d-1)
                for b in range(1, d):
                    # For fixed b the maximal order in (G6) is decreasing in e.
                    for e in sorted({1, 2, d-b}):
                        if e > d-b:
                            continue
                        a, c = j*d-e-b, 2*d-e-b
                        order = a+c*(b-1)
                        assert order == j*d-2*d+b*(2*d-e-b)
                        if q >= 2*d-2:
                            assert order <= j*d+d*d-3*d <= q*(d-1)
                        elif j < l or e >= 2:
                            assert order <= q*(d-1)
                        else:
                            assert l == q-d+2 and a+c*b <= q*d
                            eta = int(i == l)
                            copies = q*d-eta-a
                            assert copies == d*(d-2)+1+b-eta > 0
                            if eta:
                                assert copies > c and 2*copies >= q*d
                                assert copies*copies+c*copies > c*q*d
                        cuts += 1
        for b in range(d):
            assert -1-b+b*(2*d-1-b) <= d*(d-2)
        for j in range(1, 2*d+15):
            bound = d if j < max(2, 2*d-4) else (j-1)*d+2
            assert bound >= d*j-max(0, d-2, d*(2*d-6))
            assert (d-1)*d > 0

    # All acyclic first layers of order at most six, up to a topological sort.
    dag_count = 0
    for d in range(3, 7):
        pairs = list(combinations(range(d), 2))
        for mask in range(1 << len(pairs)):
            rows = [[] for _ in range(d)]
            for u, (x, y) in enumerate(pairs):
                if mask >> u & 1:
                    rows[x].append(y)
            distance = [0]*d
            for x in reversed(range(d)):
                if rows[x]:
                    distance[x] = 1+min(distance[y] for y in rows[x])
            possible = [x for x in range(d) if distance[x] >= d-1]
            if possible:
                assert possible == [0]
                assert rows == [[x+1] for x in range(d-1)]+[[]]
            dag_count += 1

    terminal = 0
    for d in range(3, 257):
        assert 1+3+2*(d-1) > 2*d+1
        if d < 5:
            continue
        assert 1+4+3*(d-1) > 3*d+1
        for c in range(d+1):
            h = max(0, c-d+3)
            assert c-h <= d-3
            assert 3*d-c+h <= 3*d
            assert 3*d-c+2*h <= max(3*d, 2*d+6) <= 3*d+1
            terminal += 1
        for t in (-1, 0):
            for c in range(d+t+1):
                h = max(0, c-d+4)
                assert c-h <= d-4
                m = 4*d+t-c+(2-t)*h
                assert m <= max(4*d+t, 3*d+(2-t)*(4+t)) <= 4*d+4
                terminal += 1

    # Independent scalar check of the SSG exclusions.
    exclusions = 0
    for k in range(2, 1001):
        for d in range(2, max(4, min(k+1, 6), (k+5)//2)):
            if k == 2:
                lower = d
            elif k >= 2*d-3:
                assert k-1 >= max(2, 2*d-4)
                lower = (k-2)*d+2
            else:
                lower = {(4, 4): 12, (5, 5): 19, (5, 6): 23}[d, k]
            assert k*(d-1) < lower+2
            exclusions += 1
        if k >= 5:
            assert 5*k-3 >= (9*k)//2
        if k >= 11:
            assert (9*(k-1))//2 > 4*k
    for j, bound in enumerate((0, 5, 10, 15, 19)):
        assert bound >= (9*j)//2
    for k in range(2, 8):
        for xs in product(range(4), repeat=k-1):
            if sum(xs) <= k-2:
                assert 0 in xs and 1+sum(xs) <= k-1

    def reaches(out, q):
        rows = [sum(1 << y for y in row) for row in out]
        current = [0]*len(out)
        for _ in range(q):
            new = rows.copy()
            for x, row in enumerate(out):
                for y in row:
                    new[x] |= current[y]
                assert not (new[x] >> x & 1)
            current = new
            yield current

    def reset(out, ball, prev, d):
        vertices = [x for x in range(len(out)) if ball >> x & 1]
        labels = {x: d+y for y, x in enumerate(vertices)}
        new = [[labels[y] for y in out[0]] for _ in range(d)]
        for x in vertices:
            new.append([labels[y] for y in out[x]] if prev >> x & 1
                       else list(range(d)))
        return new

    graphs = resets = tests = 0
    for d in range(1, 10):
        for q in range(2, 18):
            n = q*d+1
            interval = [[(x+t) % n for t in range(1, d+1)] for x in range(n)]
            layers = [[((x//d+1) % (q+1))*d+t for t in range(d)]
                      for x in range((q+1)*d)]
            for out in (interval, layers):
                graphs += 1
                prev = 0
                for j, row in enumerate(reaches(out, q), start=1):
                    for m in row:
                        assert m.bit_count() == d*j
                        if d >= 5 and q >= 5:
                            assert m.bit_count() >= 9*j//2
                        tests += 1
                    if d >= 2 and (j >= max(2, 2*d-4) or (d, j) == (5, 5)):
                        new = reset(out, row[0], prev, d)
                        m = len(new)
                        assert min(map(len, new)) >= d
                        balls = list(reaches(new, j))
                        a, b = balls[j//2-1], balls[(j+1)//2-1]
                        assert min(x.bit_count() for x in a) >= d*(j//2)
                        assert min(x.bit_count() for x in b) >= d*((j+1)//2)
                        z_size = (row[0] & ~prev).bit_count()
                        gaps = m*(m-1)-sum(x.bit_count() for x in a+b)
                        assert m*(m-1-j*d) >= gaps >= d*(d-1)+z_size*(z_size-1)
                        for start, stop in ((0, d), (m-z_size, m)):
                            part = (1 << stop)-(1 << start)
                            assert all(not (balls[-1][x] & part)
                                       for x in range(start, stop))
                        resets += 1
                    prev = row[0]
    for d in range(3, 32, 2):
        t = (d+1)//2
        out = [list(range(d, 2*d)) for _ in range(d)]
        for x in range(d):
            out.append([d+(x+i) % d for i in range(1, t)]+list(range(2*d, 2*d+t)))
        out.extend(list(range(d)) for _ in range(t))
        assert min(map(len, out)) >= d
        assert list(reaches(out, 2))[-1][0].bit_count() == 2*d-(d-1)//2
        graphs += 1
    print("Balls:", cuts, "cuts,", dag_count, "DAGs,", terminal, "terminal segments,",
          exclusions, "SSG exclusions,", graphs, "graphs,", tests, "root-radius checks,",
          resets, "resets")

def verify_strips():
    """Independent finite replay of the line and coupled-strip estimates."""
    from itertools import product
    from fractions import Fraction as Q

    def advance(bits, adj):
        out = 0
        while bits:
            bit = bits & -bits
            out |= adj[bit.bit_length() - 1]
            bits -= bit
        return out

    def balls(adj, depth):
        ans = []
        for i in range(len(adj)):
            seen = 0
            layer = 1 << i
            for _ in range(depth):
                layer = advance(layer, adj)
                if layer & (1 << i):
                    return None
                seen |= layer
                if not layer:
                    break
            ans.append(seen)
        return ans

    def retreat(rows):
        return max([0] + [i - (b & -b).bit_length() + 1
                          for i, b in enumerate(rows) if b])

    def equalizing_law(matrix):
        n = len(matrix)
        arr = [[Q(row[t] - row[0]) for row in matrix] + [Q(0)]
               for t in range(1, n)]
        arr.append([Q(1)] * (n+1))
        for c in range(n):
            pivot = next((r for r in range(c,n) if arr[r][c]), None)
            if pivot is None:
                return None
            arr[c], arr[pivot] = arr[pivot], arr[c]
            arr[c] = [x / arr[c][c] for x in arr[c]]
            for r in range(n):
                if r != c and arr[r][c]:
                    arr[r] = [x - arr[r][c]*y for x,y in zip(arr[r], arr[c])]
        w = [row[-1] for row in arr]
        return w if min(w) >= 0 else None

    def game_check(graph, short, k):
        from itertools import combinations
        n = len(graph)
        intervals = [((1 << (j+1)) - (1 << i))
                     for j in range(n) for i in range(j+1)
                     if i == j or short[j] & (1 << i)]
        packs = [mask for mask in range(1 << n)
                 if all((mask & only).bit_count() <= 1 for only in intervals)]
        maximal = [mask for mask in packs
                   if not any(mask != m and mask & m == mask for m in packs)]
        costs = [[(row & mask).bit_count() for mask in maximal] for row in graph]
        mass = [1 + ((row + i) % 4) for i,row in enumerate(graph)]
        width = max(sum(mass[i] for i in range(n) if only & (1 << i))
                    for only in intervals)
        counts = [0]*n
        for h in range(width):
            s = mask = 0
            for i,w in enumerate(mass):
                if (h - s) % width < w:
                    mask |= 1 << i
                    counts[i] += 1
                s += w
            assert mask in packs
        assert counts == mass
        aug = [row | sum(1 << j for j in range(i+1,n) if sum(mass[i:j+1]) > width)
               for i,row in enumerate(graph)]
        assert balls(aug, k+1) is not None
        for size in range(1, min(n,len(maximal))+1):
            for left in combinations(range(n),size):
                for right in combinations(range(len(maximal)),size):
                    block = [[costs[i][j] for j in right] for i in left]
                    p = equalizing_law(block)
                    w = equalizing_law(list(zip(*block)))
                    if p is None or w is None:
                        continue
                    upper = max(sum(x*costs[i][j] for x,i in zip(p,left))
                                for j in range(len(maximal)))
                    lower = min(sum(x*costs[i][j] for x,j in zip(w,right))
                                for i in range(n))
                    if upper == lower:
                        assert k*upper <= 1
                        return
        raise AssertionError("missing packing saddle")

    count = resets = games = 0
    for n in range(2, 6):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        for choices in product(range(3), repeat=len(pairs)):
            graph = [0] * n
            for (i, j), state in zip(pairs, choices):
                if state == 1:
                    graph[i] |= 1 << j
                elif state == 2:
                    graph[j] |= 1 << i
            degree = min(x.bit_count() for x in graph)
            if not degree:
                continue
            for q in range(2, n):
                k = q - 1
                if balls(graph, q) is None:
                    break
                short = balls(graph, k)
                r = retreat(short)
                aug = [row | (((1 << n) - 1) ^ ((1 << min(n, i + r + 1)) - 1))
                       for i, row in enumerate(graph)]
                assert balls(aug, q) is not None
                assert retreat(balls(aug, k)) == r
                assert r + 1 >= k * min(x.bit_count() for x in aug)
                for i in range(n):
                    for j in range(i + 1, n):
                        if j - i + 1 > r + 1:
                            assert aug[i] & (1 << j)
                count += 1
                if n <= 4:
                    game_check(graph, short, k)
                    games += 1
                if q < 3:
                    continue
                inner = balls(graph, k - 1)[-1]
                last = short[-1] & ~inner
                reset = [graph[-1] if last & (1 << i) else
                         graph[i] if inner & (1 << i) else 0 for i in range(n)]
                assert short[-1].bit_count() <= r
                assert balls(reset, q - 2) is not None
                assert min(row.bit_count() for row in reset if row) >= degree
                assert all(row & ~short[-1] == 0 for row in reset)
                resets += 1

    layers = recurrences = coupled = 0
    for q in range(2, 21):
        k, a = q - 1, Q(1, q)
        for d in range(1, 6):
            m = q*d + 1
            graph = [sum(1 << ((i + j) % m) for j in range(1, d + 1))
                     for i in range(m)]
            assert balls(graph, q) is not None
            rows = balls(graph, k)
            assert retreat([sum(1 << ((i-j) % m) for j in range(1, k*d + 1))
                            for i in range(m)]) == k*d
            assert all(rows[i] == sum(1 << ((i + j) % m)
                                       for j in range(1, k*d + 1)) for i in range(m))
            for case in range(3):
                mass = [1 if not case else 1 + (i*i + case*i + q) % (case+3)
                        for i in range(m)]
                width = max(sum(mass[i:i + k*d + 1]) for i in range(d + 1))
                for i in range(m):
                    for j in range(i+1, m):
                        if sum(mass[i:j+1]) > width:
                            assert graph[j] & (1 << i)
                for rho in (0, a):
                    loads = [rho * mass[i] + sum(mass[j] for j in range(m)
                                                     if graph[i] & (1 << j))
                             for i in range(m)]
                    floor = min(loads)
                    assert (k*d+1)*floor <= (d+rho)*width
                    assert k*floor <= width
                    if case == 0:
                        assert (k*d+1)*floor == (d+rho)*width
                    layers += 1

        for w in range(5):
            alpha = a + (Q(1, 2)-a) * Q(w, 4)
            base = 0
            for _ in range(k):
                base = 1 + (1-alpha)*base
            assert base == (1 - (1-alpha)**k) / alpha
            if k >= 3:
                lam = alpha**2/16
                assert alpha - lam - 2*(alpha/4) >= alpha/4
                target = base + (1-alpha)**(k-2)*alpha**3/16
                for u in (0, alpha*lam/2, alpha*lam, 2*alpha*lam):
                    t = 1 - alpha + u
                    r = 1 - alpha*(1 + t)
                    if u < alpha*lam:
                        assert 1-t > alpha*(1-lam)
                        r = max(r, 1-alpha*t-lam-2*(alpha/4))
                    value = 1+t+r
                    for _ in range(k-3):
                        value = 1+(1-alpha)*value
                    assert value >= target > base
                    recurrences += 1

        d = 2*q+1
        m = q*d+1
        b = Q(1, 2*q*q+1)
        assert Q(1, m) < b < a/(2*q)
        for low, high in ((a, a), (a/2, a/2), (a, a/2)):
            zmean = jmean = 0
            for lo, hi, child in ((Q(0), Q(1,2), low), (Q(1,2), Q(1), high)):
                u = (lo+hi)/2
                z = (child - 1 + u) / m
                jump_end = Q(d+1, m)
                j = jump_end - u/m - a
                assert z+j == (child-a)/m
                assert jump_end-u/m == a+j
                zmean += (hi-lo)*z
                jmean += (hi-lo)*j
            assert jmean == (Q(1,2)-a)/m
            assert high > 0 and 1-a > 0
            min_gain = (min(low,high)-a)/m
            slack = zmean+jmean-min_gain
            rhs = 2*zmean
            slot = 0
            for i in range(1, q-1):
                slot = max(slot + hop for hop in range(d+1))
                assert slot == i*d and slot+1 < m
                rhs += high/m
            assert q*min_gain + 2*slack <= rhs <= 0
            if low == high:
                assert q*min_gain == rhs
            coupled += 1

    lift_checks = 0
    for q in range(3,257):
        # Clear q^2 at the limiting width b=1/q^2. The span plus
        # the longest step is strictly smaller for all actual b.
        for i in range(1,q-1):
            assert i < q-1
            assert i*(q+2) < q*q
            assert (i+1)*(q+1)+1 <= q*q
            lift_checks += 1
    print("Line and strips", count, "ordered completions,", resets, "resets,", games, "packing saddles,",
          layers, "layer cases,", recurrences, "deletion bounds,", coupled,
          "coupled profiles,", lift_checks, "lift bounds")



def verify_certificates():
    # Check the directed primal on every pair, after clearing the path
    # coefficients. A layer translation suffices for the intact family.
    # For the deletion we also check the two modified interfaces directly.
    certs = pairs = wide = 0
    S = (0, 1, 3)
    for q in range(4,51):
        ell=2*q+5
        n=ell*7
        adj=[{7*((x//7+1)%ell)+(x+s)%7 for s in S} for x in range(n)]
        incoming=[set() for _ in adj]
        for x,row in enumerate(adj):
            for y in row:
                incoming[y].add(x)
        proxy=[{7*((x//7-1)%ell)+i for i in range(7)}-incoming[x] for x in range(n)]
        for p in (q,q+1):
            j,r=p//2,(p+1)//2
            den=4*q**r
            w=[0]*(r+2)
            for i in range(r,0,-1):
                w[i],rem=divmod((1+int(i<=j))*den-w[i+1],q)
                assert rem==0 and w[i]>0
            beta=2*den//q
            assert w[1]<=beta
            L=F(sum(w),den)
            if p==q:
                assert L<1 and (1-L)*(q+1)>1-F(2,q)
                assert F(2,q**2)<F(2,q)
            for omit in (False,True):
                if omit:
                    adj[0].remove(10)
                    incoming[10].remove(0)
                assert all({7*((x//7+1)%ell)+(x+s)%7 for s in (0,1)}<=adj[x] for x in range(n))
                assert len({tuple(sorted(row)) for row in adj})==n
                assert sum(len(row)==2 for row in adj)==int(omit)
                assert all(adj[x]&adj[y] or incoming[x]&incoming[y]
                           for k in range(ell) for x in range(7*k,7*k+7)
                           for y in range(7*k,7*k+7) if x!=y)
                # Construct rows of strictly integral den*Q*M and den*P.
                # Only the initial 7 labels are needed by translation in the
                # original. A deleted arc only decreases the directed product.
                def directed(x):
                    row={}
                    def add(y,v):
                        row[y]=row.get(y,0)+v
                        for z in adj[y]:
                            row[z]=row.get(z,0)+q*v
                    for y in proxy[x]:
                        add(y,beta//4)
                    t={x}
                    costs={x:den}
                    for i in range(1,r+1):
                        u=(x+7*(i-1))%n
                        assert u in t
                        add(u,w[i])
                        t={z for y in t for z in adj[y]}
                        for z in t:
                            assert z not in costs
                            costs[z]=(1+int(i<=j))*den
                    for y in proxy[x]:
                        row[y]-=beta//4
                    row[x]=row.get(x,0)+beta
                    return row,costs
                for x in range(14):
                    row,costs=directed(x)
                    for y,value in row.items():
                        extra=den*int(x!=y and x//7==y//7)
                        assert value<=costs.get(y,0)+extra
                        pairs+=1
                if omit:
                    adj[0].add(10)
                    incoming[10].add(0)
                certs+=1
    for q in range(20,201):
        r=(q+2)//2
        n=q+2
        reached=set(range(q+4-r))
        for i in range(1,r):
            assert len(reached)==n-(r-1-i)
            if i<r-1:
                assert sum((x+1)%n not in reached for x in reached)==1
            else:
                assert all((x+1)%n in reached for x in reached)
            reached|={(x+1)%n for x in reached}
        assert (F(q,2)-3-F(1,q))*(1-F(1,q))>4
        assert (q+1)*(F(q,2)+1)/q<F(q,2)+2
        # A real local demand with a negative last error, but a positive
        # aggregate. All old vertices have weight q/(q+1).
        j=(q+1)//2
        u=F(q,q+1)
        shells=[F(0),(q+4-r)*u]+[u]*(r-2)+[F(0)]
        assert len(shells)==r+1 and shells[1]>=1 and (q+1)*u==q
        agg=F(0)
        wi=F(0)
        for i in range(r,0,-1):
            wi=(1+int(i<=j)-wi)/q
            err=shells[i-1]+q*shells[i]-q
            if i==r:
                assert err<0
            agg+=wi*err
        delta=(2-F(-1,q)**j-F(-1,q)**r)/(q+1)**2
        assert agg>0 and sum(shells)+sum(shells[:j+1])==q*(1+delta)+agg
        wide+=1
    print('Constructive PSD',certs,'layer models,',pairs,'product entries,',wide,'wide cycle prefixes')


def verify_branched():
    # The two directed cycles have just one shared vertex. Translation
    # of labels lets us check the primal at one label of every base root.
    cases = entries = 0
    for q in range(5, 51):
        branches = [list(range(1, q+3)), list(range(q+3, 2*q+6))]
        L = 2*q+6
        step = [set() for _ in range(L)]
        for branch in branches:
            for i,j in zip([0]+branch, branch+[0]):
                step[i].add(j)
        parent = [set() for _ in step]
        for x,row in enumerate(step):
            for y in row:
                parent[y].add(x)
        children = step[0]
        assert len(children) == 2 and set.union(*(parent[x] for x in children)) == {0}
        assert not parent[0] & children
        assert all((len(step[i]),len(parent[i])) == ((2,2) if i==0 else (1,1))
                   for i in range(L))
        assert len(branches[1])-len(branches[0]) == 1
        def label(k,i):
            return k*7+i%7
        n=7*L
        adj=[{label(j,x+s) for j in step[x//7] for s in (0,1,3)} for x in range(n)]
        inc=[set() for _ in adj]
        for x,row in enumerate(adj):
            for y in row:
                inc[y].add(x)
        T=[{label(min(parent[x//7]),a) for a in range(7)}-inc[x] for x in range(n)]
        load=[0]*n
        for x,row in enumerate(T):
            assert len(row)==4
            for y in row:
                load[y]+=1
        assert max(load)==8 and min(load)==0
        assert 3<=q-2
        assert all(len({tuple(sorted(adj[x])) for x in range(7*i,7*i+7)})==7
                   for i in range(L))
        for p in (q,q+1):
            j,r=p//2,(p+1)//2
            den=4*q**r
            w=[0]*(r+2)
            for i in range(r,0,-1):
                w[i],rem=divmod((1+int(i<=j))*den-w[i+1],q)
                assert rem==0 and w[i]>0
            beta=2*den//q
            assert sum(w)+beta > den
            for x in range(0,n,7):
                # Projected paths have a unique arrival time in these radii.
                cur={x//7}
                seen=set(cur)
                for t in range(1,p+1):
                    cur=set.union(*(step[a] for a in cur))
                    assert x//7 not in cur
                    if t<=r:
                        assert not (cur&seen)
                        seen.update(cur)
                if x//7 in children:
                    assert seen&children=={x//7}
                row={x:den-beta}
                cost={x:den}
                # The directed -beta*T in the PSD term cancels beta*T.
                for y in T[x]:
                    for z in adj[y]:
                        assert z!=x and inc[x]&inc[z]
                        assert z//7==x//7 or {z//7,x//7}==children
                        assert z//7==x//7 or z//7 not in seen
                        row[z]=row.get(z,0)+q*beta//4
                        cost[z]=den
                reached={x}
                u=x
                for i in range(1,r+1):
                    assert u in reached
                    row[u]=row.get(u,0)+w[i]
                    for z in adj[u]:
                        row[z]=row.get(z,0)+q*w[i]
                    reached=set.union(*(adj[y] for y in reached))
                    for z in reached:
                        assert z not in cost
                        cost[z]=(1+int(i<=j))*den
                    u=label(min(step[u//7]),0)
                assert all(val<=cost[z] for z,val in row.items())
                entries+=len(row)
            cases+=1
    print("Branched PSD",cases,"models,",entries,"product entries")



def verify_threshold():
    # Prefix the seven-label construction by a directed path. Reconstruct
    # both twin tests and the dual star on the actual graph.
    models = psd = 0
    for q in range(2, 101):
        a,h = q//2, (q+1)//2
        Lq = F(q,q+1)+(2-F(-1,q)**a-F(-1,q)**h)/(q+1)**2
        b=1-Lq+F(1,q**3)
        for p in (q,q+1):
            j,r=p//2,(p+1)//2
            n=7*(2*q+5)
            off=max(r,2)
            adj=[{x+1} for x in range(off)]
            adj.extend({off+((y//7+1)*7)%n+(y+s)%7 for s in (0,1,3)}
                       for y in range(n))
            inc=[set() for _ in adj]
            for u,row in enumerate(adj):
                for v in row:
                    inc[v].add(u)
            assert not inc[0] and adj[0]=={1} and inc[1]=={0}
            x=[F(0)]
            for i in range(1,r+1):
                x.append((1-x[-1])/q)
            L=sum(x[1:j+1])+sum(x[1:])
            assert L==F(p,q+1)+(2-F(-1,q)**j-F(-1,q)**r)/(q+1)**2
            assert (L==Lq if p==q else L>Lq)
            x.extend([F(1)]*(n+off-r-1))
            assert min(x[u]+q*sum(x[y] for y in row) for u,row in enumerate(adj))==1
            active={0}
            for i in range(1,r+1):
                active=set.union(*(adj[v] for v in active))
                assert active=={i}
            assert all(not adj[0]&row and not inc[0]&inc[i]
                       for i,row in enumerate(adj) if i)
            if q>=7:
                f=[(i+1)*(r+1-i) for i in range(r+1)]
                for i,v in enumerate(f):
                    nbr=(f[i-1] if i else 0)+(f[i+1] if i<r else 0)
                    assert nbr==2*(v-1) and (r+2)**2 >= 4*v
                assert 0<b*q<=2 and L+b>=1+F(1,q**3)
                assert b*(q+1)-(1-F(2,q)) <= 4*b*q/(r+2)**2
                # Leading minors after clearing the factor 2 on the path.
                prev,cur=F(1),2*(1-F(2,q)-b)
                for i in range(r):
                    prev,cur=cur,2*(1-F(2,q)-b)*cur-(b*q)**2*prev
                    assert cur>0
                if q>=12:
                    assert b*(q+1)-(1-F(2,q)) <= (3+F(3,q))/q**2
                    assert b*q>=1-F(3,q)>=F(3,4) and 4*(r+2)<=3*q
                    assert 3+F(3,12)<F(16,3)
                psd+=1
            models+=1
    print("Pure twin optima",models,"path models,",psd,"strict PSD gains")



def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    assert not any(isinstance(t, ast.Constant) and type(t.value) in (float, complex)
                   for t in ast.walk(tree))
    assert not any(isinstance(t, ast.Call) and isinstance(t.func, ast.Name)
                   and t.func.id in ("float", "complex", "eval", "exec") for t in ast.walk(tree))
    assert not any(Path(__file__).resolve().parent.rglob("__pycache__"))
    verify_cuts()
    verify_paths()
    verify_twins()
    verify_certificates()
    verify_branched()
    verify_threshold()
    verify_boost()
    verify_abelian()
    verify_balls()
    verify_strips()
    print("DATG 105 exact checks passed")


if __name__ == "__main__":
    main()
