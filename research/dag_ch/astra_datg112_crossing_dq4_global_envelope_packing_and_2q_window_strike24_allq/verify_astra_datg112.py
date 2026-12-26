"""DATG 112. Standalone exact arithmetic. Use -B -W error."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("assertions are required")

cache = {}
counts = [0]*6


def rates(d, E, t, cycle=False, h=1):
    key = d, E, t, cycle, h
    if key in cache:
        return cache[key]
    D, b = d-1, t-1
    assert 1 <= h < d and 1 <= E <= d
    rm = max((k-1)*b**k*t**(d-k) for k in range(1,d))
    num, den = 2*D, 1
    if D >= t+E-1:
        num -= E-int(cycle)
        for k in range(1,E+1):
            assert (D-k)*b**(E-k) <= (D-E)*t**(E-k)
    if num*(t**E-b**E) < D*t**E:
        num, den = D*t**E, t**E-b**E
    unit = den*t**d
    value = (num*t**(d-1), max((D-1)*unit, num*b**h*t**(d-h)),
             max(den*rm, num*b**d), unit)
    cache[key] = value
    return value


def bridge(q, d, a, v, x=0, direct=False):
    counts[0] += 1
    D, N = d-1, q*(d-1)+1+int(d<=q)
    assert a < q*D+1
    if v == d or a <= q*v:
        return True
    top = d+v+x-1
    if a+top*(D-v) < N:
        return True
    low = max(1, (N-a+D-v-1)//(D-v))
    assert top <= 4*q
    for start,end,r in ((1,q,0), (q+1,q+1,int(v==1)), (q+2,2*q,1),
                        (2*q+1,3*q,2), (3*q+1,4*q,3)):
        lo, hi = max(start,low), min(end,top)
        if lo > hi:
            continue

        def at(left,right):
            if v <= r or r+1 >= d:
                return False
            for t in (10,8,12,6,14,16,5,4,3,20,18,7,9,11,13):
                M, _, K, U = rates(d,min(v-r,20),t,start==q+1)
                if all((a-c-N)*U+c*M+(d+top-c)*K < 0 for c in (left,right)):
                    return True
            return False

        if at(lo,hi):
            counts[1] += 1
            continue
        for c in range(lo,hi+1):
            if at(c,c):
                counts[2] += 1
                continue
            if direct:
                return False
            emax = d+top-c
            for rc in range((emax-1)//q+1):
                assert rc+1 < d
                el, er = rc*q+1, min(emax,(rc+1)*q)
                ok = False
                for s in (6,8,10,7,5,4,3,12,9,11,13,14,15):
                    if not rc < s < d:
                        continue
                    m = max(c-d+s,0)
                    for t in (8,10,12,6,9,11,14,7,5,4,3,16,18,20):
                        M,A,K,U = rates(d,s-rc,t,False,max(1,v-(c-1)//q))
                        if all((a-c-e+m-N)*U+m*A+e*M+(d+emax-e)*K < 0
                               for e in (el,er)):
                            ok = True
                            break
                    if ok:
                        break
                if not ok:
                    return False
                counts[3] += 1
    return True


def collar(q,d):
    x = 0
    counts[4] += 1
    for r in range((q+1)//2-2,0,-1):
        s = next(s for s in range(1,d) if d <= s*(q-x-s)+int(s>=2))
        for u in range(s+1,d+1):
            assert bridge(q,d,r*d+x+u,u,x+1,True), (q,d,r,u)
        x += s
        assert d+s*x <= q*s+int(s>=2)
        assert d+x <= q*s
        counts[5] += 1


def finite():
    for q in range(2,102):
        cap = 5*q//6 if q < 42 else q if q < 60 else q+3
        l = (q+1)//2
        for d in range(2,cap+1):
            if q >= 2*d-2:
                continue
            assert d >= 3
            for v in range(1,d+1):
                a = (l-1)*d-1+v if d <= q else l*d-2+v
                if not bridge(q,d,a,v):
                    assert v == 1 and d <= q, (q,d,v)
                    collar(q,d)
    assert counts[4:] == [20,108]
    print("Finite bridge q=2..101. Calls, slabs, singles, step-backs, collars, stages", counts)
    cache.clear()


def sample_constants(t,E,d0):
    u = F(t-1,t)
    M = max(F(2), 1/(1-u**E))
    assert d0 >= t+1
    return M, max((t-1)*u**t,M*(d0-1)*u**d0)


def margins(q,wide):
    # For fixed q every cost corner is convex in d.
    q = F(q)
    d0 = 128 if wide else 51
    regimes = ((22,12,28,0),(24,26,None,0),(20,14,14,18)) if wide else (
        (14,3,11,0),(16,10,None,0),(12,10,3,12))
    for d in (q/2,2*q-1 if wide else q+3):
        D = d-1
        for t,E,vmax,s in regimes:
            M,K = sample_constants(t,E,d0)
            v = vmax or d-1
            a = (q+1)*d/2+v
            yield q*D-a-int(vmax is None)
            for c in (F(0),d+v):
                if not s:
                    yield q*D-(a-c+c*M*D/t+(2*d+v-c)*K)
                else:
                    m = max(0,c-d+s)
                    for e in (F(0),2*d+v-c):
                        f = 3*d+v-c-e
                        yield q*D-(a-c-e+m*(1+M*D)+e*M*D/t+f*K)


def envelopes(q):
    q = F(q)
    for d in (q+1,2*q-20):
        D = d-1
        a = (q+1)*d/2+1
        M,K = sample_constants(20,12,257)
        # c <= d-14, discard A and sample C
        for e in (F(0),2*d-q):
            yield q*D-(a+e*M*D/20+(3*d-q-e)*K)
        # c >= d-13, e<=d+13. Drop all deleted bases from savings.
        M,K = sample_constants(22,15,257)
        for e in (F(0),d+13):
            m = max(0,e+2-d+19)
            for f in (F(0),2*d+13-e):
                yield q*D-(a+m*(1+M*D)+f*M*D/22+(3*d+13-e-f)*K)


def positive_polys(fn,start):
    # degree <= 2, in the basis 1,z,z(z-1)/2 with z=q-start
    rows = [list(fn(start+i)) for i in range(4)]
    assert len(set(map(len,rows))) == 1
    for k,(a,b,c,d) in enumerate(zip(*rows)):
        assert d-3*c+3*b-a == 0
        assert a > 0 and b >= a and c-2*b+a >= 0, (k,a,b-a,c-2*b+a)
    return len(rows[0])


def analytic():
    n = positive_polys(lambda q:margins(q,False),102)
    n += positive_polys(lambda q:[m-q for m in margins(q,True)],256)
    n += positive_polys(lambda q:[m-q for m in envelopes(q)],256)
    print("Infinite-window quadratic and affine certificates",n)


def tie_and_tail():
    for q in range(60,102):
        d = q+2
        for v in range(1,d+1):
            assert bridge(q,d,(q//2-1)*d+v,v,1)
    cache.clear()
    # Seeded terminal accounting. For u^E G = G-1, the length-k
    # truncated bill with terminal T is G + (u^E)^k (T-G).
    for t in range(3,25):
        for E in range(1,24):
            p = F(t-1,t)**E
            G = 1/(1-p)
            assert p*G == G-1
            for T in (F(2), F(5,3)):
                z = T
                for k in range(12):
                    assert z == G+p**k*(T-G) and z <= max(G,T)
                    z = 1+p*z
    # Each of the affine hypotheses in the record and tie boxes.
    for start,lines in (
        (102,lambda q:(q-14, q-6, q-9, q-24, q-51)),
        (256,lambda q:(q-14, q-13, q-20, q-40, q-2*22)),
        (60,lambda q:(q-2*3-1,q-4,q-3,q-2*6-1,3*q-78))):
        positive_polys(lines,start)
    print("Tie descent q=60..101 and terminal reuse passed")


def quadratic():
    # t>=4: 6(t-1)^2 times (four-term lower bound - 8/3).
    for t in (4,5,6):
        a = t-1
        assert 6*a*a*(1+F(t,a)+F(t,2*a)+F(t*(t-2),6*a*a)-F(8,3)) == 9*a-1
    p = F(3,8)
    assert p < F(2,3)**2 and p**3 < F(1,2)**4 and 33*p**11 < p
    def lines(q):
        q = F(q)
        t = q/12+1
        r = 3*q/200
        v = t/2+r+1
        s = 3*t/4+r+1
        target = q/2-q/190-3
        ratio = F(480,479)
        return (q-11*t, q-v, q-s, q-1-F(190,200)*q,
                q-1-r, q-s-r, q-2*v, q-2*s,
                q/12-v, target-6*12*q/200-(3+F(1,12))*ratio*p*t,
                target-(2+F(1,479))*(v+s)-2*12*q/200-2*ratio*p*t)
    positive_polys(lines,480)
    print("Multi-rank induction d<=q^2/200 passed")


def budgets():
    # Bilinear and quadratic identities on the full polynomial degree grid.
    for q in range(3,9):
        for z in range(1,7):
            d, g = q+z, q+1
            for w in range(g,g+6):
                for eps in range(3):
                    n = q*d+eps
                    cap = 2*n-2*w-(q+2)*(d-1)
                    assert w*(q-2)-cap == (w-d)*q+2*d-q-2-2*eps
                    assert (d-1)*(q-2)-cap == 2*(w-q-eps)
                    assert g*(q-2)-cap+g == (3-z)*q+2*z-1-2*eps+2*(w-g)
                    if z == 3 and eps == 1 and w == d-1:
                        assert (d-1)*(q-2)-cap == 2
    for z in (1,2,3):
        positive_polys(lambda q: (q-2, q-4, (3-z)*q+2*z-1),60)
    # Closed-form margins in the carried-layer, degree and order comparisons.
    positive_polys(lambda q: (q*(q-1)-2*(2*q-1), q*q-2*(2*q-1),
                                q-2*19, q-2*20, q-4*5),256)
    positive_polys(lambda q: (q*q+q-F(q*q,190)-F(q*q,100),
                                2*q-F(q+1,2), F(q-1,2)),480)
    # Uniform bounds for q>=max(256,9*z*(z-2)), z>=4.
    # z<=q/32 for z<=8, and 9(z-2)>32 thereafter.
    assert 8*32 == 256 and 9*(9-2) > 32
    assert 9*F(254,256) > (7+F(4,4))*F(33,32)
    assert F(31,32) > F(1,2)
    assert 2*F(1,32)+F(1,2)+F(2,256) < 1
    # Exterior seed and missed-charge accounting with both parities.
    for q in range(60,321):
        i,l = q//2,(q+1)//2
        assert (l-3)**2//4 > q
        assert sum(max(0,(l+1-h)//2-2) for h in range(l)) == (l-3)**2//4
        for z in range(1,q//2+1):
            d = q+z
            assert l+z <= q and (q+1)*(d-1) == q*d+z-1
            assert (d-2)//(q-1) == 1
            if z >= 3:
                assert (q*d+1)//(d-1) == q
            if q >= 256 and z >= 4 and q >= 9*z*(z-2):
                assert 9*z*(q+1)*(q-2) > (7*z+4)*q*d
                assert 9*z*(z-2)*(q-2) < q*(d-1)+1
                assert q+2-z >= l-1 and i-z >= 2*z
            if z == 3:
                for h in (i,l):
                    for marks in (0,1):
                        assert h-marks-1-(h-1) >= -1
    for z in range(3,81):
        for r in range(z):
            assert (z-1-r)+2*r <= 2*z-2
            for hidden in range(z):
                s = hidden+1
                assert s-hidden >= 1 and s <= z
                for mark in (1,2*z):
                    # points in U of size >=d-1 and the remaining deficit
                    assert s+mark-1-hidden >= mark
                    if mark == 2*z:
                        assert s+mark-1-hidden > z-1+r
    # Infinite parity tails for rigidity, degree-three degeneracy, the
    # reset and the exceptional second record. q=2m+b, l=m+b.
    for b in range(2):
        def parity(m):
            q, l = 2*m+b, m+b
            return ((l-3)**2-4*(q+1), 3*q-(q+4), q+1-l,
                    q+1-(l-2)-2-2, q+4-2*(l-1), q-3)
        positive_polys(parity,30)
        for r in range(2):
            # increasing l by 2 adds the two new positive summands
            for m in range(15,18):
                l = 2*m+r
                assert ((l-1)**2//4-(l-3)**2//4 ==
                        ((l+2)//2-2)+((l+3)//2-2))
    for s in (2,3):
        for r in range(3):
            for u_gap in (0,1):
                a = 5-s
                assert a+s-u_gap > 2+r-u_gap
                if s == 2:
                    assert 2+s-u_gap > 2-r-u_gap
    for h in (30,31,32):
        assert 1+h-3-(h-1) == -1
    assert 4*F(1,32)*F(33,32) < F(254,256)
    assert F(1,2)-F(1,256) > F(3,32)
    # Affine identities for the elementary degree induction, packing,
    # topological index, clone count and exterior packet size.
    for d in range(2,8):
        for j in range(2,8):
            assert (2*j-1)*(d-1)-(j*d+d*d-3*d)==(d-2)*(j-d)+1
            assert (2*j-1)*(d-1)-(j*d-1)==(j-1)*(d-2)
            for b in range(1,d):
                assert (j*d+d*d-3*d)-(j*d-2*d+b*(2*d-1-b)) == (d-b)*(d-b-1)
        for h in range(1,d):
            assert d-(d-1-h)==h+1
    for q in (256,257,258):
        for z in (3,4,5):
            d = q+z
            assert (q+1)*(d-1)-(q*d+1)==z-2
            assert (q+1)*d-1 == d+(d-1)+(q-1)*d
            for r in (0,1,2):
                w = q+1+r
                assert w-(2*q+2-w)==2*r
                assert (d-w)+r+1 == z
            for a in (1,2,3):
                for t in (3,4,5):
                    for H in (0,1):
                        s = H+1
                        assert (t*d-a)-((t-1)*d+s-H)==d-a-s+H
                        assert d-a-s+H < d-1
    print("Global charge budgets, reset, packet overlap, rigidity and packing passed")


def construction_formulas():
    # Symbolic families checked by low-degree identities on a degree grid,
    # parity splitting for the alternating gaps, and large-parameter controls.
    for q in (*range(2,18),60,102,256,257,480,960,2402):
        g = q+1
        k = (q+2)//2
        assert k <= q < 2*k <= q+2
        for rank in (1,2,3,5,11):
            size = q*rank+1
            d = size+rank
            assert q*rank < size and g*size == q*d+1
            for j in (1,q//2,(q+1)//2,q):
                assert j*size+j*rank == j*d and j*rank < size
        for z in (3,4,5,6,7,11,q+1):
            d = q+z
            for width in (d-1,d):
                extra = width-g
                for j in (1,extra):
                    need = d-g-(extra-j)
                    assert 1 <= need <= d-1 and g+(extra-j)+need == d
            assert (d-1)+d+(d-1)==3*d-2
            assert g*(d-1)==q*d+z-1 and (q+1)*d-1==q*d+d-1
            assert g*(q-2)-(2*(q*d+1)-2*(d-1)-(q+2)*(d-1))+q == (
                2*(z-2)-(z-2)*(q-2)+q)
        assert 4*g+9 <= 3*(2*g+1) and 4+q <= 2*g+1


def graph_checks():
    def inspect(rows,q,d=None,regular=False,exact=False):
        n = len(rows)
        if d is not None:
            assert all(len(R)==d for R in rows)
        if regular:
            assert all(sum(x in R for R in rows)==d for x in range(n))
        for x in range(n):
            seen, layer = set(), {x}
            for j in range(1,q+1):
                layer = set().union(*(rows[y] for y in layer))-seen
                seen.update(layer)
                assert x not in seen
                if exact:
                    assert len(seen)==j*d
            if exact:
                assert len(seen)==n-1
                # Every missing x->y is blocked by a path y->x of length <=q-1.
                assert len(layer)==d and all(x in rows[y] for y in layer)

    def add(rows,k):
        start = len(rows)
        rows.extend(set() for _ in range(k))
        return list(range(start,start+k))

    def join(rows,left,right):
        for v in left:
            rows[v].update(right)

    def cycle(rows,A,rank=1):
        for i,x in enumerate(A):
            rows[x].update(A[(i+k)%len(A)] for k in range(1,rank+1))

    def reach(rows,S):
        return set(S).union(*(rows[y] for y in S))

    for a in range(3,26):
        for length in range(1,a-1):
            masks = [{(k-j)%a for j in range(1,length+2)} for k in range(a)]
            assert all(len(x)==length+1 for x in masks)
            assert all(len(masks[0]&x)<=length for x in masks[1:])
        for p in range(4,a+1):
            indices = range(2,p-1)
            assert len(indices)==p-3 and max(indices)<=a-2
        for r in range(13):
            rows = []
            C, extra = add(rows,a),add(rows,r)
            cycle(rows,C)
            join(rows,C[:2],extra)
            for k,x in enumerate(extra):
                rows[x].update(extra[k+1:]+[2])
            inspect(rows,a-1)
            assert 2*(sum(map(len,rows))-a-r) == r*(r+3)
            assert 2*(3*r+r*(r-1)//2-r) == r*(r+3)
    # The exceptional geodesic collision in the all-r extension.
    for a in range(4,16):
        rows = []
        C,P = add(rows,a),add(rows,a-1)
        cycle(rows,C)
        join(rows,C,[P[0]])
        join(rows,[P[-1]],C)
        for x,y in zip(P,P[1:]):
            rows[x].add(y)
        inspect(rows,a-1)
        assert not rows[P[1]].intersection(C)
        assert all(P[1] not in rows[v] for v in C)
    for q in range(2,11):
        g = q+1
        for rank in (1,2):
            d = rank*g+1
            rows = []
            cells = [add(rows,rank*q+1) for _ in range(g)]
            for i,A in enumerate(cells):
                cycle(rows,A,rank)
                join(rows,A,cells[(i+1)%g])
            assert len(rows)==q*d+1
            inspect(rows,q,d,True,True)
            assert all(all(rows[y]&R for y in R) for R in rows)
            d = rank*q+1
            rows = []
            root = add(rows,1)
            rim = add(rows,d)
            cells = [rim,add(rows,d-rank)]+[add(rows,d) for _ in range(q-1)]
            cycle(rows,rim,rank)
            join(rows,root,rim)
            for i,A in enumerate(cells):
                join(rows,A,cells[(i+1)%g])
            inspect(rows,q,d)
            assert len(reach(rows,rim))==2*d-rank
        weights = [1]+[2]*(g-2)+[4]
        assert sum(weights)==2*g+1 and sum(a*a for a in weights)==4*g+9
        assert 4*g+9 <= 3*(2*g+1) and 4+q <= 2*g+1
        rows = []
        fiber = [add(rows,k) for k in weights]
        for j,A in enumerate(fiber):
            join(rows,A,fiber[(j+1)%g])
        inspect(rows,q)
        assert min(map(len,rows))==1
        assert all(len(rows[x])!=1 or x in fiber[-1] for x in range(len(rows)))
        for delta in (3,4,6):
            d = q+delta
            rows = []
            U = add(rows,d)
            B = add(rows,d-1)
            tail = [add(rows,d) for _ in range(q-1)]
            cycle(rows,U[:g])
            join(rows,U[:g],B)
            for j in range(g,d):
                rows[U[j]].update(U[:g]+U[j+1:])
                rows[U[j]].update(B[:d-len(rows[U[j]])])
            for left,right in zip([B]+tail,tail+[U]):
                join(rows,left,right)
            inspect(rows,q,d)
            assert len(rows)==(q+1)*d-1
            W = set(B)
            for h in range(1,(q+1)//2+1):
                W = reach(rows,W)
                assert len(W)==(h+1)*d-1
            assert 4-2*(q-2)+q == 8-q
            d = q+delta
            for alt in (False,True):
                rows = []
                k = (q+2)//2 if alt else g
                units = [add(rows,d-1+int(alt)) for _ in range(k)]
                gaps = [add(rows,d-1) for _ in range(k)] if alt else []
                for i,U in enumerate(units):
                    V = units[(i+1)%k]
                    B = gaps[i] if alt else V
                    if alt:
                        join(rows,B,V)
                    T,Z = U[:g],U[g:]
                    cycle(rows,T)
                    join(rows,T,B)
                    for j,x in enumerate(Z):
                        rows[x].update(T+Z[j+1:])
                        rows[x].update(B[:d-len(rows[x])])
                    assert reach(rows,U)-set(U)==set(B)
                inspect(rows,q,d)
                if alt:
                    assert k<=q<2*k
                    B = set(gaps[0])
                    assert reach(rows,B)-B == set(units[1])
                    assert reach(rows,reach(rows,B))-reach(rows,B) == set(gaps[1])
                else:
                    assert len(rows)==q*d+delta-1
                    if delta==4:
                        assert (g-d)*q+2*d-q-2+g == 7-q
        d = q+2
        rows = []
        cycle(rows,add(rows,q*d+1),d)
        inspect(rows,q,d,True,True)
        assert all(any(not rows[y]&R for y in R) for R in rows)
    print("Sharp ears, collision paths, circulants, lexicographic, record and envelope examples passed")


if __name__ == "__main__":
    finite()
    analytic()
    tie_and_tail()
    quadratic()
    budgets()
    construction_formulas()
    graph_checks()
    print("DATG 112: all exact checks passed.")

