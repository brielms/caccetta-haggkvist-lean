
# S3
def check_relay():
    """Rational continuum bounds, selector obstructions, prime graph and actual law."""
    from fractions import Fraction as Q
    import sympy as sy
    a, alpha, R = Q(333,1000), Q(81,50), Q(229,200)
    pos = lambda x: max(0,x)
    b = Q(3,10)
    assert Q(39,50)+a==Q(1113,1000)
    assert 3/(3+a)==Q(1000,1111) and b+a/3<Q(3,5)
    assert (1-1/alpha)*(3-(1-1/alpha))>1
    assert alpha-a==Q(1287,1000)
    assert alpha/3-Q(1,5)==Q(17,50) and Q(5,2)-alpha==Q(22,25)
    assert max(Q(23,50)/Q(17,50),(1+2*alpha)/Q(22,25),alpha/(3-alpha))<=5
    z0,z1=Q(7,50),Q(7,40)
    def head(z):
        return min(Q(1,2)-Q(5,14)*pos(1-a*z)**2,
                   Q(1,2)-pos(1-Q(1113,1000)*z)**2/2)
    ell=alpha-a-Q(39,50)
    for z in (Q(0),z0):
        assert head(z)>=(alpha-a)*z-ell*z*(1-alpha*z)+Q(5,2)*(ell*z)**2
    assert alpha*z0+5*((alpha-a)*z0-Q(1,10))>=Q(1,2)
    assert head(z1)-(alpha-a)*z1+(1-alpha*z1)**2/10>0 and Q(1113,1000)<alpha-a
    for z in (Q(0),z1):
        assert head(z)>=max((alpha-a)*z-Q(17,200),Q(39,50)*z)
        assert (alpha-a)*z-Q(22,25)*(Q(1,2)/alpha-z)<=Q(39,50)*z
        assert (alpha-a)*z-Q(11,25)<=Q(39,50)*z
    assert Q(3,2)*Q(7,10)-Q(3,5)==Q(9,20)
    assert Q(47,10)+Q(13,10)==6 and 6-Q(3,5)-Q(47,10)>=Q(9,20)
    assert Q(8,9)*(1+alpha)<=Q(47,10)
    c=(2+alpha)/Q(47,10)
    assert c>=max(Q(2,3),Q(10,13))
    assert Q(1,3)<=alpha/Q(47,10) and Q(8,9)*(c+alpha/Q(47,10))<=1
    assert 2*R/3<=1 and 2*R*(1+alpha)<=6
    def excess(z,t):
        return Q(1,2)-head(z)-a*z*(1-t)-b*t*t
    def gain(v,price):
        return R*(pos(v)**2-pos(v-price/(2*R))**2)
    for z in (Q(4,5),Q(3,5)/a):
        assert excess(z,a*z/(2*b))<0
    stack=[(z1,Q(4,5),Q(0),Q(1),0)]
    counts,depth=[0,0,0,0],0
    while stack:
        z,Z,h,H,d=stack.pop()
        depth=max(depth,d)
        assert d<36
        v=1-Z-H/3
        e=excess(z,max(h,a*z/(2*b)))
        t=max(h,(a*z+Q(9,40)*H)/Q(21,20))
        e1=excess(z,t)-Q(9,40)*t*(t-H)
        f=min(Q(27,5)*h,6*h-a*Z)
        base=R*pos(2*H/3-z)**2
        price=6*h-a*Z
        K=h/2+min(h,Q(39,10)*z)/5+a*z
        Kmax=H/2+min(H,Q(39,10)*Z)/5+a*Z
        e2=excess(z,min(1-h,a*z/(2*b)))
        if e<=0:
            counts[0]+=1
        elif e1<=Q(4,9)*pos(min(v,1-5*H/3))**2:
            counts[1]+=1
        elif f>=0 and h>0 and e+base<=min(gain(v,min(f,3*h/2+3*a*z)),
                                      b*h*h+a*z*h+gain(v-2*H/3,f)):
            counts[2]+=1
        elif price>=0 and h>0 and e2+base<=h*h+min(
                gain(v,min(price,3*K))-H*Kmax, gain(v-2*H/3,price)):
            counts[3]+=1
        elif H-h>=Z-z:
            stack.extend([(z,Z,h,(h+H)/2,d+1),(z,Z,(h+H)/2,H,d+1)])
        else:
            stack.extend([(z,(z+Z)/2,h,H,d+1),((z+Z)/2,Z,h,H,d+1)])


    assert (counts,depth)==([31,321,6946,216],22)
    at=Q(49,200)
    assert 3/(3+at)==Q(600,649)
    for z in (Q(0),Q(6,25),Q(4,7)):
        B=at*z-(at*z)**2/2
        c=(Q(3,2)-at)*z
        if z<=Q(6,25):
            assert max(c*c/2,c-Q(1,4),0)<=B
        if z>=Q(6,25):
            assert Q(3,14)*(Q(1,3)+(1-at)*z)**2<=B
    assert (1-at*Q(4,7))**2<=Q(3,4)
    x,t,z,v,m,p,l,A=sy.symbols("x t z v m p l A")
    assert sy.expand(p*p-(p-sy.Rational(3,2)*m)*(sy.Rational(7,10)*p+A)
                     -b*p*p+A*p-sy.Rational(3,5)*p*m-
                     (sy.Rational(9,20)*p+sy.Rational(3,2)*A)*m)==0
    assert sy.expand((1-p)**2/2+A*p+p*p/5-
                     (sy.Rational(1,2)-Q(5,14)*(1-A)**2+
                      Q(7,10)*(p-Q(5,7)*(1-A))**2))==0
    assert sy.expand((1-p)**2/2+A*p-
                     (sy.Rational(1,2)-(1-A)**2/2+(p-(1-A))**2/2))==0
    assert sy.expand((p-t/2)**2-t*t/4-p*(p-t))==0
    assert sy.expand((p-3*m)*(sy.Rational(7,10)*p+A)-p*p+
                     sy.Rational(3,10)*p*p-A*p+sy.Rational(3,5)*p*m+
                     (sy.Rational(3,2)*p+3*A)*m)==0
    assert sy.expand(R*v**2-R*(v-l/(2*R))**2-l*(v-l/(2*R))-l*l/(4*R))==0
    assert sy.expand(Q(5,14)*(1-a*z)**2-a*z*(1-t)-b*t*t-(Q(5,14)*(1-a*z)**2-a*z+a*a*z*z/(4*b)
                                        -b*(t-a*z/(2*b))**2))==0
    ar=lambda u:3*u*(1-2*u)/(2-u)
    assert sy.factor(sy.diff(ar(x),x)-6*(x*x-4*x+1)/(2-x)**2)==0
    assert sy.simplify(ar(2-sy.sqrt(3))-(21-12*sy.sqrt(3)))==0
    assert max((Q(j,100) for j in range(1,50)),key=ar)==Q(27,100)
    x=Q(1,4)
    t=1-x
    z=(2-x)/3
    assert x+2*t==3*z
    r=4
    cash=Q(0)
    for j in range(1,r):
        u=j*t/r
        assert cash<=u*u/2
        cash+=u*t/r
    assert cash==t*t*(1-Q(1,r))/2 and x*(t-x)+cash>t*t/2

    old,Y,C,i,V=range(60),range(60,120),set(range(120,124)),124,range(125)
    def P(b,u):
        return {15*(b%4)+(u+w)%15 for w in (1,2,4,8)}
    O=[P(u//15,u)|{u+60} for u in old]
    O+=[{i,120+u//15}|P(u//15,u+1)|P(u//15+1,-2**((u//15+1)%4)) for u in old]
    O+=[{120+(b+1)%4}|set().union(*(P(d,-2**b) for d in range(4) if d!=b))
        for b in range(4)]+[C.copy()]
    I=[{u for u in V if v in O[u]} for v in V]
    N=[O[v]|I[v] for v in V]
    assert I[i]==set(Y) and all(O[u]&I[i] for u in old)
    assert all(len(O[v]&set(range(0,60,15)))==3 for v in C)
    assert all(1+3*len(I[v]&C)==4 for v in C)
    assert 1/(Q(3)-1)>Q(3)/Q(9,4)-1
    for v in V:
        assert v not in N[v] and not O[v]&I[v]
        for w in O[v]:
            assert O[v]&O[w] and not I[v]&O[w]
            for u in N[w]&O[v]:
                assert not N[u]&N[w]&O[v]
        if v!=i:
            T=next(P(b,u) for b in range(4) for u in range(15) if P(b,u)<=O[v])
            assert all(int(k in T)+3*len(I[k]&T)<=6 for k in V)
    for adj in [I,O]:
        todo=[i]
        seen={i}
        while todo:
            new=adj[todo.pop()]-seen
            todo.extend(new)
            seen.update(new)
        assert seen==set(V)
    out=[sum(1<<k for k in s) for s in O]
    inc=[sum(1<<k for k in s) for s in I]
    full=(1<<len(V))-1
    for v in V:
        diff=[(out[v]^out[u])|(inc[v]^inc[u]) for u in V]
        for w in range(v+1,len(V)):
            seen=(1<<v)|(1<<w)
            todo=1<<w
            while todo and seen!=full:
                bit=todo&-todo
                fresh=diff[bit.bit_length()-1]&~seen
                seen|=fresh
                todo=(todo^bit)|fresh
            assert seen==full
    p=[Q(19,250) if u%15==0 else Q(1,10000) for u in old]+[Q(1,2)]*60+[Q(1,12)]*4+[Q(1,100)]
    L=[]
    for u in V:
        row={v:Q(1) for v in O[u]}
        row[u]=Q(1,3)
        frozen=row.get(i,0)*p[i]
        ratio=(Q(1,3)-frozen)/sum(q*p[v] for v,q in row.items() if v!=i)
        assert 0<ratio<=1
        L.append({v:q if v==i else q*ratio for v,q in row.items()})
        assert sum(q*p[v] for v,q in L[-1].items())==Q(1,3)
    for X in (C|{i},set(V)):
        b_i=3*sum(p)-1-3*sum(L[u].get(i,0)*p[u] for u in V)-3*sum(L[i].get(u,0)*p[u] for u in X)
        assert b_i==Q(-32,625)
    print("Relay: general 1000/1111, box counts and depth",counts,depth,
          "triangle-free 600/649, R26 prime",len(V),"price",b_i)
# /S3


# S4
def check_slack():
    """Section 4. Exact identities, rational covers, and finite transport controls."""
    from fractions import Fraction as Q
    from itertools import product
    from random import Random
    import sympy as sp

    def zero(expr):
        assert sp.cancel(expr)==0,expr

    q,b,xi,pi,x,p,s,G,z,u,d,t = sp.symbols("q b xi pi x p s G z u d t")
    m=q*(q-2)
    U=b+pi-xi
    R=b+(xi-pi)/(q-1)-q*G/(q-1)
    score=x-q*p+q*s/(q-1)
    zero(q*(b+p-s-x-G-z)-(U-z-x-m*p)-(q-1)*(R-z-score))
    zero(2*z*(t-d)-z*z-((t-d)**2-(t-d-z)**2))
    zero(2*z*u-z*z-(u*u-(u-z)**2))
    zero((x*x+2*x*s)*q/(q-1)-(2*x*(x+q*s/(q-1))-x*x)-x*x/(q-1))
    zero(d*d+Q(2,3)*(t+d/2)**2-Q(4,7)*t*t-Q(7,6)*(d+2*t/7)**2)
    assert Q(3,22)+Q(2,9)*(1-Q(42,75)) > Q(2,9)
    assert Q(73,253)>Q(2,9)
    assert Q(3,22)<(1-Q(42,75))/3
    rng=Random(5004)
    for q0 in (3,4,7,18):
        for _ in range(25):
            rows=[]
            for _ in range(17):
                a=Q(rng.randrange(1,31),20)
                y=Q(rng.randrange(8),20) if rng.randrange(2) else Q(0)
                w=Q(rng.randrange(16),20) if not y else Q(0)
                rows.append((a-q0*y+Q(q0,q0-1)*w,a+q0*(q0-2)*y,(a-y)**2+2*a*w))
            rows.sort(reverse=True)
            prefix=Q(0)
            target=sum(r[1] for r in rows)
            for value,mass,cost in rows:
                target=min(target,prefix+value)
                prefix+=mass
            target=max(Q(0),target)
            remaining=target
            charge=Q(0)
            for value,mass,cost in rows:
                part=min(remaining,mass)
                assert 2*part*value-part**2 <= Q(q0,q0-1)*cost
                charge+=2*part*value-part**2
                remaining-=part
            assert remaining==0 and charge>=target**2

    E,T,c,r,h,P,w,a,B,K,J,L,lam,D,M,n,Y,S = sp.symbols("E T c r h P w a B K J L lam D M n Y S")
    zero(n*b+Y-S-(1+b+D*(1+b+m*Y))
         -((n-1-D)*b-(1+m*Y)*D-(1-Y)-S))
    zero((1+b+D*(1+b+m*Y))/D-(b+1+m)-(1+b)/D-m*(Y-1))
    zero((q-1)**2-1-m)
    zero(2*((c-1)*r+(c-2)*(T+(E-r)/2))-c*(r-E)
         -2*((c-1)*E+(c-2)*T))
    zero(2*((c-1)*r+(c-2)*P)-c*(r-E)-((c-2)*(r+2*P)+c*E))
    zero((K-B)**2+2*B*D-(K**2+2*B*(D-K)+B**2))
    zero((q-1)/(2*q-1)-sp.Rational(2,5)-(q-3)/(5*(2*q-1)))
    root=sp.sqrt(15)/3
    a0=sp.Rational(12,7)
    lower=sp.Rational(2,5)*(c-1)**2
    upper=c*(c-2)
    zero((lower-upper).subs(c,1+root))
    for gap in (lower-(c-a0)**2,lower-(c-a0)**2/4-(c-a0)):
        assert gap.subs(c,a0)>0 and gap.subs(c,1+root)>0
        assert sp.diff(gap,c,2)<=0 or sp.diff(gap,c).subs(c,1+root)<0
    for gap in (upper-(c-a0)**2,upper-(c-a0)**2/4-(c-a0)):
        assert gap.subs(c,1+root)>0 and sp.diff(gap,c).subs(c,1+root)>0
        assert sp.diff(gap,c,2)>=0
    for q0,b0,sharp,cutoff,result in (
        (3,Q(42,25),Q(71,21),Q(12,7),Q(178,21)),
        (4,Q(131,50),Q(581,131),Q(7,4),Q(5565,524))):
        assert 1+(q0-1)**2/b0==sharp
        assert sharp<cutoff*(cutoff-1)/(2-cutoff)
        assert 2*sharp+cutoff==result

    # Independent exterior incidence coordinates, with unit piece masses.
    exchanged=0
    for _ in range(24):
        records=[(rng.randrange(1,128),rng.randrange(1,128)) for _ in range(7)]
        def totals(recs):
            return tuple(sum(bool(v[k] & (1<<i)) for v in recs)
                         for k in (0,1) for i in range(7))
        old=totals(records)
        D0=max(old[:7])
        def incomparable(a,b):
            return bool((a & ~b) and (b & ~a))
        def pairs():
            return ((i,j) for i in range(len(records)) for j in range(i)
                    if incomparable(records[i][0],records[j][0]))
        while True:
            pair=next(((i,j) for i,j in pairs()
                       if records[i][1].bit_count()+records[j][1].bit_count()<=7),None)
            if pair is None:
                break
            i,j=pair
            a,f=records[i]
            b0,g=records[j]
            records[i]=(a&b0,f&g)
            records[j]=(a|b0,f|g)
            assert (a&b0).bit_count()**2+(a|b0).bit_count()**2>a.bit_count()**2+b0.bit_count()**2
            assert totals(records)==old
            exchanged+=1
        records=[r for r in records if r[0]]
        edges=list(pairs())
        assert all(records[i][1].bit_count()+records[j][1].bit_count()>7 for i,j in edges)
        cover=min((x for x in product(range(3),repeat=len(records))
                   if all(x[i]+x[j]>=2 for i,j in edges)),key=sum)
        assert 7*sum(cover)<=2*sum(f.bit_count() for _,f in records)
        assert cover.count(0)<=D0
        k=sum(cover)
        assert 2*len(edges)<=max(k*k,Q(k*k,4)+k*D0)
    assert exchanged>0

    # The three inequalities in the terminal SCC proof.
    l,e,delta,y,H,theta=sp.symbols("l e delta y H theta")
    A=delta-h
    P=M+h
    Sm=(5*P-l*M)/4 + (A-r)
    zero(Sm-(delta+h/4-r-(l-5)*M/4))
    def need(k,rho):
        return (delta-h/4+(k-5)*P/(4*k)-rho*A+(A-r)/k
                -(1+rho)*(delta+h/4-r-(k-5)*M/4)/3)
    zero(need(sp.Integer(5),Q(2,5))-(delta/3-h/6+4*r/15))
    zero(need(sp.Integer(6),Q(1,2))-((delta+M)/6+r/3))
    zero(need(l+1,Q(1,2))-need(l,Q(1,2))-
         (M/8+(5*P/4-(A-r))/(l*(l+1))))
    assert Q(2,42)<Q(1,8)
    # Normalize delta to 1. In each polynomial the constant term in y
    # has negative discriminant in r and positive leading coefficient.
    M=1+y
    for Q0 in (sp.Rational(1,3)-h/6+4*r/15,(1+M)/6+r/3,
               (1+M)/2-(1+h/4-r)/3):
        expr=sp.expand(120*(Q0*(M-h/4+r)-r*(1-h-3*r/4)))
        base=expr.subs(y,0)
        disc=sp.discriminant(base,r)
        assert base.coeff(r,2)>0 and sp.diff(disc,h,2)>=0
        assert all(disc.subs(h,a)<0 for a in (-1,1))
        for value in [theta,-theta*(1+y)]:
            poly=sp.Poly(expr.subs(h,value),y)
            assert poly.degree()<=2
            assert all(v>=0 for v in sp.Poly(poly.nth(2),r,theta).coeffs())
            linear=sp.expand(poly.nth(1))
            k=linear.coeff(theta,2)
            assert k.is_number and k>=0
            bilinear=sp.Poly(linear-k*theta**2,r,theta)
            assert max(bilinear.degree_list())<=1
            assert all(bilinear.eval({r:a,theta:b})>=0 for a,b in product((0,1),repeat=2))

    # The T48 leader envelopes, with the new ordered charge and two-step exclusion.
    def bound3(B):
        f=Q(3,22)
        stack=[(Q(0),B/3,Q(0),Q(1,2),0)]
        count=depth=0
        peak=Q(-5)
        while stack:
            a,A,v,V,j=stack.pop()
            count+=1
            depth=max(depth,j)
            a=max(a,v)
            V=min(V,A,1-a)
            if a>A or v>V: continue
            T=1-a-v
            l=(1-A)/3
            lv=(1-V)/3
            assert l>=f
            g=lambda x: 4*x*x-max(0,4*x-B)**2
            R=min(f,max(Q(0),min(lv,f+6*a/25)-V))
            c=min(V,max(T-l,25*(T-f)/31),T-R)
            if c<0: continue
            S=max(u*u+min(u,T-u-R)*(T-u) for u in [c,min(c,(T-R)/2)])
            if g(A)+g(V)+4*S<4-B*B:
                peak=max(peak,g(A)+g(V)+4*S-4+B*B)
                continue
            def floorx(p,P):
                z=Q(0)
                for _ in range(2): z=(p*p+z*z)/(2*(1-P))
                return z
            ta,tv=floorx(a,min(lv,f+6*a/25)),floorx(v,min(l,f+6*v/25))
            if ta+3*a>B or tv+3*v>B: continue
            Csum=[]
            if 3*(a+v)+ta+tv>B+c:
                cases=[(max((5-11*T)/8,(1-2*T)/3),Q(0)),(lv,Q(1)),(l,Q(2))]
                for C,kind in cases:
                    C=max(Q(0),C)
                    if C>T: continue
                    h=f
                    if T<h+2*C/3: continue
                    eta=min(Q(6,25),(l-h)/c) if c else Q(6,25)
                    cost=C*(2*(T-h)-C)/(1+2*eta)+(T-C)**2
                    if kind:
                        pk=A if kind==1 else V
                        penalty=max(Q(0),Q(4,7)*max(0,B-9*T/2)**2-max(0,4*pk-B)**2,
                                    Q(2,3)*max(0,B-((A-ta) if kind==1 else (V-tv))/2-9*T/2)**2)
                    elif C>0:
                        penalty=max(Q(2,3)*max(0,B-9*T/2)**2,max(0,3*(ta+tv-2*T+2*C)/2)**2)
                    else: penalty=0
                    Csum.append(min(S,cost)-Q(1,4)*penalty)
                if not Csum: continue
                S=min(S,max(Csum))
            E=g(A)+g(V)+4*S-4+B*B
            if E<0:
                peak=max(peak,E)
                continue
            if j>35: raise ValueError(a,v,E,Csum)
            if A-a>V-v:
                x=(a+A)/2
                stack.extend([(a,x,v,V,j+1),(x,A,v,V,j+1)])
            else:
                x=(v+V)/2
                stack.extend([(a,A,v,x,j+1),(a,A,x,V,j+1)])
        return count,depth,peak

    def bound4(B):
        f=Q(2,31)
        stack=[(Q(0),B/8,Q(0),B/8,Q(0),B/8,0)]
        count=depth=0
        peak=Q(-5)
        while stack:
            a,A,v,V,c,C,j=stack.pop()
            count+=1
            depth=max(depth,j)
            v=max(v,c)
            a=max(a,v)
            V=min(V,A,1-a)
            C=min(C,V,1-a-v)
            if a>A or v>V or c>C: continue
            T=1-a-v-c
            if T<f: continue
            penalty=Q(0)
            if 8*(v+c)>B+A:
                if 7*T<1+c: continue
                if 3*(1+T+c)>16*T:
                    G=8*T-(1-A-V)
                    penalty=Q(3,4)*max(0,min(B-1,B-A/3-4*max(G,0)/3))**2
            g=lambda x: 9*x*x-max(0,9*x-B)**2
            z=min(C,T-f)
            E=g(A)+g(V)+g(C)+9*T*z-9+B*B-penalty
            if E<0:
                peak=max(peak,E)
                continue
            if j>32: raise ValueError(a,v,c,E)
            p=[a,A,v,V,c,C]
            k=max([0,2,4],key=lambda k:p[k+1]-p[k])
            for r in (k,k+1):
                q=p.copy()
                q[r]=(p[k]+p[k+1])/2
                stack.append((*q,j+1))
        return count,depth,peak


    cert3=bound3(Q(42,25))
    cert4=bound4(Q(131,50))
    assert cert3==(1305,17,-Q(232241,78848000000))
    assert cert4==(9319,28,-Q(1349,2621440000))
    print("Branch 2 | rational box counts",cert3[:2],cert4[:2],
          "| exchange controls",exchanged,"| layer and rigidity checks passed")
# /S4


# S2
def check_caps():
    from fractions import Fraction as Q
    from itertools import combinations, product
    from random import Random
    import sympy as sp

    # The endpoint lower-error test and the two block-price inequalities.
    y, z, t, r, m, c, a, d, f, g = sp.symbols("y z t r m c a d f g")
    w = y + z
    # Substitute y*(Aw) = y*(b-r) and sum y*b=b^2.
    assert sp.expand(y*(a-r)-t*w-g*w+r**2-y*a -
                     (-r*(y-r)-(g+t)*w)) == 0
    assert sp.expand(y*(a-r)-t*y-g*y+r**2-(r-y)**2-y*a -
                     (-y*(y+t-r)-g*y)) == 0
    assert sp.expand(y*(a-r)-t*w-g*w-y*a -
                     (-y*r-(g+t)*w)) == 0
    assert sp.expand((1+m*c)-c*(1+m)-(1-c)) == 0
    # Pair strict m A^T y > F(y+z), m A z > F((m+1)y+z).
    assert sp.expand(y*(m*a-f-(1+m)*g)+z*(m*d-f-g) -
                     (m*(y*a+z*d)-f*(y+z)-g*((1+m)*y+z))) == 0
    # Eliminate tau by using tau <= I y-Fw/m.
    assert sp.expand(m*(a-d-f+(d-(f+g)/m)) -
                     (m*a-(m+1)*f-g)) == 0
    assert sp.expand(3*a-f-(a+y) - (3*a+z-(a+y+z+f))) == 0

    def strong(O,U):
        if len(U)<2:
            return False
        for reverse in (False,True):
            S={min(U)}
            while True:
                T=S|{k for k in U-S if (bool(S&O[k]) if reverse
                                       else any(k in O[j] for j in S))}
                if S==T:
                    break
                S=T
            if S!=U:
                return False
        return True

    def prime(O):
        V=set(range(len(O)))
        for i,j in combinations(sorted(V),2):
            H={i,j}
            while True:
                T={x for x in V-H if len({(x in O[y],y in O[x]) for y in H})>1}
                if not T:
                    break
                H|=T
            if H!=V:
                return False
        return True

    def validate(O,q):
        V=set(range(len(O)))
        assert prime(O) and strong(O,V)
        for i in V:
            S={i}
            for _ in range(q):
                S=set().union(*(O[x] for x in S))
                assert i not in S
            S=O[i]
            while S:
                T={j for j in S if O[j]&S}
                assert T!=S
                S=T

    # Rational simplex with Bland tie-breaking. The LP starts at zero.
    # Read both prices and the primal point and recheck the original (P6),(P7).
    def joint(O,noz=frozenset(),notau=frozenset()):
        V=range(len(O))
        D=[i for i in V if i not in noz]
        T=[i for i in V if i not in notau]
        F=[set(V)-O[i]-{i}-{j for j in V if i in O[j]} for i in V]
        rows=[[-(j in O[i])-(j==i) for j in V]+[-(j in O[i]) for j in D]
              +[-(j==i) for j in T]+[1] for i in V]
        rows+=[[int(j in F[i])-3*(i in O[j]) for j in V]
               +[int(j in F[i]) for j in D]+[3*(i==j) for j in T]+[0] for i in V]
        rows.append([1]*len(O)+[0]*(len(D)+len(T)+1))
        n=len(rows[0])
        M=len(rows)
        tab=[[Q(x) for x in row]+[Q(i==j) for j in range(M)]+[Q(i==M-1)]
             for i,row in enumerate(rows)]
        tab.append([Q(0)]*(n-1)+[Q(-1)]+[Q(0)]*(M+1))
        base=list(range(n,n+M))
        while True:
            k=next((j for j,x in enumerate(tab[-1][:-1]) if x<0),None)
            if k is None:
                break
            h=min((i for i in range(M) if tab[i][k]>0),
                  key=lambda i:(tab[i][-1]/tab[i][k],base[i]))
            base[h]=k
            pivot=tab[h][k]
            tab[h]=[x/pivot for x in tab[h]]
            for i in range(M+1):
                if h!=i and (coeff:=tab[i][k]):
                    tab[i]=[x-coeff*u for x,u in zip(tab[i],tab[h])]
        X=[Q(0)]*(n+M)
        for i,j in enumerate(base):
            X[j]=tab[i][-1]
        prices=tab[-1][n:-1]
        assert min(X)>=0 and min(prices)>=0
        val=X[n-1]
        assert val==tab[-1][-1]==prices[-1]
        Y=X[:len(O)]
        Z=dict(zip(D,X[len(O):]))
        Tau=dict(zip(T,X[len(O)+len(D):]))
        u=prices[:len(O)]
        v=prices[len(O):-1]
        assert sum(Y)==sum(u)==1
        for i in V:
            assert sum(Y[j]+Z.get(j,0) for j in O[i])+Y[i]+Tau.get(i,0)>=val
            assert sum(Y[j]+Z.get(j,0) for j in F[i])+3*Tau.get(i,0)<=3*sum(
                Y[j] for j in V if i in O[j])
            diff=sum(u[j] for j in V if i in O[j])-sum(v[j] for j in F[i])
            assert diff+u[i]+3*sum(v[j] for j in O[i])<=val
            assert i not in D or diff<=0
            assert i not in T or u[i]<=3*v[i]
        return val

    R=[set(map(int,row)) for row in ("14","2","3","0","125","1236","0137","0134")]
    validate(R,3)
    assert joint(R)==Q(82,81)
    assert joint(R,{1})==Q(187,208) and joint(R,set(),{1})==Q(43,59)
    Y=[56,0,0,0,47,32,27,0]
    Z=[85,61,49,141,0,0,0,0]
    T=[0,115,23,23,0,0,0,0]
    assert sum(Y)==162
    def scores(y,z,t):
        sc=[]
        gap=[]
        for i,A in enumerate(R):
            I={j for j,N in enumerate(R) if i in N}
            F=set(range(8))-A-I-{i}
            sc.append(sum(y[j]+z[j] for j in A)+y[i]+t[i])
            gap.append(3*(sum(y[j] for j in I)-t[i])-sum(y[j]+z[j] for j in F))
        return sc,gap
    assert scores(Y,Z,T)==([164,164,164,164,189,310,370,390],[0]*8)
    sc,sl=scores(Y,[x*Q(163,164) for x in Z],[x*Q(163,164) for x in T])
    assert min(sc)>=163 and [164*x for x in sl]==[49,486,154,130,141,85,49,49]
    assert 163-Q(141,800)>162 and Q(202,800)<min(sl)
    assert max(Z[1:4])==141 and max(Z[1],Z[3],Z[1]+Z[3],Z[2])==202

    # Strict feasibility is checked on all strong induced subgraphs of the base.
    labels=set(range(8))
    count=0
    for n0 in range(4,9):
        for U in combinations(sorted(labels),n0):
            if not strong(R,set(U)):
                continue
            count+=1
            B=[{j for j,l in enumerate(U) if l in R[i]} for i in U]
            if joint(B)>1:
                j=U.index(1)
                assert max(joint(B,{j}),joint(B,set(),{j}))<=1
    assert count==15

    def lift(cells):
        O=[set() for _ in range(sum(map(len,cells)))]
        for i,S in enumerate(cells):
            for j,x in enumerate(S):
                O[x]=set(S[j+1:]).union(*(cells[k] for k in R[i]))
        return O
    for h in (3,5):
        cells=[[i] for i in range(8)]
        for i in (1,2,3):
            cells[i]+=list(range(8+(i-1)*(h-1),8+i*(h-1)))
        O=lift(cells)
        for i in (1,2):
            for x,y0 in zip(cells[i],cells[i+1]):
                O[x].remove(y0)
        validate(O,3)

    G=lift([[0],[1,8],[2,9],[3,11,10],[4],[5],[6],[7]])
    for i,j in [(1,2),(2,11),(7,11)]:
        G[i].remove(j)
    validate(G,3)
    V=set(range(len(G)))
    assert joint(G)==Q(82,81)
    for j in V:
        assert joint(G,{j})=={0:Q(189,232),9:Q(501,496)}.get(j,Q(82,81))
        assert joint(G,set(),{j})=={
            1:Q(702,719),8:Q(43,59),9:Q(33,34),10:Q(234,239)}.get(j,Q(82,81))
    for pair,vals in [((1,8),[Q(187,208)]+[Q(43,59)]*3),
                      ((2,9),[Q(87,100),Q(1002,1039),Q(33,34),Q(33,34)]),
                      ((3,10),[Q(9,13),Q(234,239),Q(234,239),Q(234,239)])]:
        for mask,val in enumerate(vals):
            T0={i for j,i in enumerate(pair) if mask>>j&1}
            assert joint(G,set(pair)-T0,T0)==val

    # Randomized graph generation only. Each LP is checked over Q.
    rng=Random(5002)
    def clique(O):
        return next((C for C in combinations(range(len(O)),4)
                     if all(x in O[y] or y in O[x] for x,y in combinations(C,2))),None)
    assert clique(G)
    samples=set()
    for _ in range(500):
        O=[s.copy() for s in G]
        while (C:=clique(O)):
            a0,b0=rng.choice([(i,j) for i in C for j in C if j in O[i]])
            O[a0].remove(b0)
        key=tuple(tuple(sorted(s)) for s in O)
        if key in samples or not strong(O,V) or not prime(O):
            continue
        samples.add(key)
        validate(O,3)
        assert joint(O)<=1
        if len(samples)==16:
            break
    assert len(samples)==16

    # Independent adversaries grown from directed Hamilton cycles.
    def eligible(O):
        for i,S in enumerate(O):
            if any(i in O[j] or any(i in O[k] for k in O[j]) for j in S):
                return False
            while S:
                N={j for j in S if S&O[j]}
                if N==S:
                    return False
                S=N
        return clique(O) is None
    fresh=set()
    for _ in range(100):
        n0=rng.choice((9,10,11,12))
        O=[{(i+1)%n0} for i in range(n0)]
        P=[(i,j) for i in range(n0) for j in range(n0)
           if (j-i)%n0 not in (0,1,n0-1)]
        rng.shuffle(P)
        for i,j in P:
            if i in O[j]:
                continue
            O[i].add(j)
            if not eligible(O):
                O[i].remove(j)
        key=tuple(tuple(sorted(s)) for s in O)
        if key in fresh or not prime(O):
            continue
        validate(O,3)
        assert not clique(O) and joint(O)<=1
        fresh.add(key)
        if len(fresh)==16:
            break
    assert len(fresh)==16

    # Check the rim/path pricing argument on one genuine wheel.
    wheel=[{(i+1)%7} for i in range(7)]+[{0,1,2,3},{9},{10},{11},{7}]
    wheel[6].add(8)
    for n0 in range(4,13):
        for U in combinations(range(12),n0):
            S=set(U)
            if not strong(wheel,S):
                continue
            P={8,9,10,11} if 8 in S else set(range(7))
            assert P<=S
            for i in S:
                r0=len(P&wheel[i])
                s0=sum(i in wheel[k] for k in P)
                assert max(r0,s0)<=len(P)-r0-s0-(i in P)
    # Two pentagons, a return, and the obstruction to common prices.
    H=[{1,5,7,11},{2,6,8,10},{3,7,9},{4,5,8},{0,6,9,10},
       {10,6},{7},{8},{9},{5},{7,11},{2,6,8}]
    validate(H,4)
    I=[{j for j in V if i in H[j]} for i in V]
    F=[V-{i}-H[i]-I[i] for i in V]
    assert all(not ((I[i]|H[i])&(I[j]|H[j])) for i in V for j in H[i])
    assert all(j in I[i]|H[i] for i,j in [(0,1),(1,2),(2,11),(11,0)])
    Y=[2,3,2,2,3]+[0]*7
    Z=[0]*5+[2,3,2,3,2,0,0]
    assert [2*sum(Y[j] for j in I[i])+2*sum(Z[j] for j in H[i])-
            sum(Y[j]+Z[j] for j in F[i]) for i in range(12)]==[2,5,1,2,2,1,5,2,2,2,2,2]
    def dual(S,C,K):
        return all(3*len(F[i]&C)+9*len(F[i]&K)>=24*len(H[i]&C)
                   and 3*len(F[i]&C)+len(F[i]&K)>=8*len(I[i]&K) for i in S)
    assert dual(V,set(range(5)),set(range(5,10)))
    sets=[set(C) for n in range(5,13) for C in combinations(range(12),n)]
    restrictions=[S for S in sets if strong(H,S)]
    cycles=[C for C in restrictions if all(len(H[i]&C)==1 for i in C)]
    assert len(cycles)==8 and all(len(C)==5 for C in cycles)
    need=0
    for S in restrictions:
        L=[C for C in cycles if C<=S]
        if any(dual(S,C,C) for C in L):
            continue
        need+=1
        assert any(dual(S,C,K) for C,K in product(L,repeat=2))
    assert (len(restrictions),need)==(36,15)
    # Universal half-neighbor and quarter-contact estimates.
    assert 3+9==24//2 and 3+1==8//2
    assert 3*2+9*2>=24 and 3*2+2>=8
    h=sp.symbols("h",nonnegative=True)
    assert sp.expand(2*((6+h)-3)-(6+h))==h
    assert sp.expand((4+h)-3-1)==h
    print("S2 | complementary LPs, prime split obstruction, 32 K4-free samples,"
          " q=4 two-cycle prices on 36 restrictions")
# /S2
