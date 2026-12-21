"""Turn 53 offline exact replay. All accepted assertions use integers or rationals."""
from itertools import product, permutations, combinations
from fractions import Fraction as Q
from collections import defaultdict, Counter
from random import Random
import sympy as sp


def flags4():
    # a_ij in {-1,0,1} for reverse, gap, forward. Types include all labelled permutations.
    edges=list(combinations(range(4),2))
    out={}
    for key in product((-1,0,1),repeat=6):
        a=[[0]*4 for _ in range(4)]
        for (i,j),e in zip(edges,key):
            a[i][j],a[j][i]=e,-e
        if any(a[i][j]==a[j][k]==a[k][i]==1 for i,j,k in permutations(range(4),3)):
            continue
        canon=min(tuple(a[p[i]][p[j]] for i,j in edges) for p in permutations(range(4)))
        rc=min(tuple(-a[p[i]][p[j]] for i,j in edges) for p in permutations(range(4)))
        out.setdefault(min(canon,rc),[]).append(a)
    return [out[k] for k in sorted(out)]


def design(a):
    # One column for each orbit under relabelling and reversal.
    groups=flags4()
    n=len(groups)
    equations=defaultdict(lambda:[0]*n)
    mats=[[[[0]*n for j in range(9)] for i in range(9)] for _ in (0,1)]
    for t,orb in enumerate(groups):
        for b in orb:
            pat=(b[0][1],b[0][2],b[1][2])
            equations[pat][t]+=a.denominator*(b[0][3]==1)-a.numerator
            e=b[0][1]
            if e>=0:
                i,j=[3*(1+b[0][k])+1+b[1][k] for k in (2,3)]
                mats[e][i][j][t]+=1
    return groups,sp.Matrix(list(equations.values())),mats


# Coordinates refer to the lexicographic orbit order in flags4().
LAW=(235435,65117,13213,7382,42186,13764,289880,8336,308888,96416,
     85680,22608,5952,5952,5952,5952,95232,41664,83328,142848,59520,654720,89280)
BASES=(
    [(0,1,8,8),(0,6,4,6),(0,6,6,4),(0,6,8,2),(0,8,7,1),(0,9,5,2),
     (1,5,5,5),(1,5,6,5),(1,6,5,5),(1,10,5,6),(11,5,5,11),(13,3,3,11),
     (16,0,0,10),(16,0,0,13),(16,0,0,16)],
    [(1,16,0,0),(1,16,2,0),(1,16,8,0),(3,14,1,0),(5,12,3,1),
     (7,10,1,3),(10,7,1,7),(13,4,3,12),(16,1,0,12),(16,1,0,15)])


def extension_table(r):
    i,j,k,l=r
    z=sp.Matrix([[i,j,17-i-j],[k,l,16-k-l],[17-i-k,16-j-l,i+j+k+l-16]])
    assert min(z)>=0 and z*sp.ones(3,1)==z.T*sp.ones(3,1)==sp.Matrix([17,16,17])
    return z.reshape(9,1)


def verify_flags():
    groups,eq,mats=design(Q(17,50))
    assert len(groups)==len(LAW) and min(LAW)>0 and eq*sp.Matrix(LAW)==sp.zeros(eq.rows,1)
    mass=sum(len(orb)*w for orb,w in zip(groups,LAW))
    assert len(groups)==23 and sum(map(len,groups))==549 and mass==47625000
    print('four-point certificate: orbits, labelled patterns, mass',len(groups),
          sum(map(len,groups)),mass)
    # Check all labelled conditional in/out equations, disjoint independence,
    # and the vertex-wise common-exit vs independent-triple deficit.
    margins=Counter()
    disjoint=Counter()
    law={}
    y=z=0
    for orb,w in zip(groups,LAW):
        for b in orb:
            law[tuple(map(tuple,b))]=w
            disjoint[b[0][1],b[2][3]]+=w
            if b[0][1]==0:
                y+=w*int(b[0][2]==b[1][2]==1)
                z+=w*int(b[0][2]==b[1][2]==0)
            for p in permutations(range(4)):
                i,j,k,l=p
                for s in (1,-1):
                    margins[p,b[i][j],b[i][k],b[j][k],s]+=w*(50*(b[i][l]==s)-17)
    assert not any(margins.values())
    assert all(law[tuple(tuple(e*b[p[i]][p[j]] for j in range(4)) for i in range(4))]==w
               for b,w in law.items() for p in permutations(range(4)) for e in (1,-1))
    assert all(2500*disjoint[u,v]==mass*(16+abs(u))*(16+abs(v))
               for u,v in product((-1,0,1),repeat=2))
    assert Q(3*y-z,mass)==-Q(1,2500)
    assert (Q(y,mass),Q(z,mass))==(Q(3471,317500),Q(527,15875))
    print('pseudo Y, Z, 3Y-Z',Q(y,mass),Q(z,mass),Q(3*y-z,mass))
    for e,(m,base,ix) in enumerate(zip(mats,BASES,([0,1,2,3,4],[0,1,3,4]))):
        X=(sp.Matrix([m[i][j] for i,j in product(range(9),repeat=2)])*sp.Matrix(LAW)).reshape(9,9)
        V=[extension_table(z) for z in base]
        # cell 2 is j -> third -> i, cell 6 is i -> third -> j.
        assert all(v[6]>=1 and (v[2]==0 if e else v[2]>=1) for v in V)
        pairs=[(i,j) for i in ix for j in ix if i<=j]
        B=sp.Matrix([[v[i]*v[j] for v in V] for i,j in pairs])
        beta=B.inv()*sp.Matrix([X[i,j] for i,j in pairs])
        assert min(beta)>0 and sum((b*v*v.T for b,v in zip(beta,V)),sp.zeros(9))==X
        assert X.rank()==len(ix)
        assert min(beta)==(Q(62802991,71531595),Q(17521,184))[e]
        assert sum(X)*50==mass*(16+e)
        print('pair',e,'rank',X.rank(),'positive factors',len(V),'least coefficient',min(beta))


def tr(M):
    return M.trace()


def had(A,B):
    return A.multiply_elementwise(B)


def wm(A,x):
    return (x.T*A*x)[0]


def square(v,x):
    return sum(w*u*u for w,u in zip(x,v))


def rin(n):
    return sp.ones(n,1)


def check_kernel(C,x,equal=True):
    n=len(x)
    one=rin(n)
    X=sp.diag(*x)
    G=sp.ones(n)-C-C.T
    K=(C-C.T)/2
    assert min(C)>=0 and min(G)>=0 and min(x)>0 and sum(x)==1
    b=C*x
    a=min(b)
    h=3*a-1
    delta=b-a*one
    gI=G*x
    g=sum(x[i]*gI[i] for i in range(n))
    W=C*X*C
    Z=tr((G*X)**3)
    T=tr((C*X)**3)
    L=tr(G*X*K.T*X*K*X)
    gap=2*T-h*h
    assert 4*gap==12*L-Z+12*a*(1-2*a)-3*g-12*(delta.T*X*(gI+delta))[0]
    if not equal:
        return gap
    assert not any(delta) and g==1-2*a and 2*K*x==gI-g*one
    assert 4*gap==12*L-Z+3*g*(1-2*g)
    Y=C*X*C.T
    U=C.T*X*C
    z=G*X*G
    v=square(gI-g*one,x)
    y=wm(had(G,Y),x)
    u=wm(had(G,U),x)
    assert y-u==v and gap==3*y-Z
    assert wm(had(G,W),x)*2==g-2*g*g-v+Z-2*y
    assert tr(G*X*G*X*G*X)==wm(had(G,z),x)
    return gap


def even_rows(C,x):
    b=C*x
    assert min(b)>0
    return sp.diag(*[min(b)/u for u in b])*C


def random_soft(rng,n,diag=False):
    x=sp.Matrix([rng.randrange(1,8) for _ in range(n)])
    x=x/sum(x)
    C=sp.eye(n)/2 if diag else sp.zeros(n)
    for i,j in combinations(range(n),2):
        u=rng.randrange(1,15)
        v=rng.randrange(1,21-u)
        C[i,j],C[j,i]=sp.Rational(u,20),sp.Rational(v,20)
    return C,x


def cycle(n,steps):
    return sp.Matrix(n,n,lambda i,j:int((j-i)%n in steps))


def interval(n,d):
    return cycle(n,set(range(1,d+1)))


def verify_identities():
    rng=Random(53002)
    for it in range(36):
        n=rng.randrange(3,10)
        C,x=random_soft(rng,n,it%2)
        check_kernel(C,x,False)
        check_kernel(even_rows(C,x),x)
    for n in (7,12,19):
        C=interval(n,(n-1)//2)
        if n%2==0:
            C+=cycle(n,[n//2])/2
        for A in (C,C+sp.eye(n)/2):
            x=rin(n)/n
            assert check_kernel(A,x)>=0
    for n in (7,8,11):
        # Digons and unbalanced positive weights, with a strictly supercritical equalized row.
        for i in range(7):
            x=sp.Matrix([rng.randint(70,85) for _ in range(n)])
            x=x/sum(x)
            C=sp.zeros(n)
            for j,k in combinations(range(n),2):
                C[j,k]=sp.Rational(rng.randrange(43,55),100)
                C[k,j]=sp.Rational(99,100)-C[j,k]
            A=even_rows(C,x)
            assert min(A*x)>sp.Rational(1,3) and check_kernel(A,x)>0
    print('weighted trace and row identities passed')


def triple_test(C,x):
    D=check_kernel(C,x)
    n=len(x)
    X=sp.diag(*x)
    G=sp.ones(n)-C-C.T
    d=G*x
    g=(x.T*d)[0]
    s2=square(d-g*rin(n),x)
    b=[(di-g)**2/di if di else 0 for di in d]
    qstar=1-6*g+4*g*g/(1+g)
    J=C*X*C.T+C.T*X*C
    z=G*X*G
    W=sp.Matrix(n,n,lambda i,j:J[i,j]+(b[i]+b[j])/2)
    Z=tr((G*X)**3)
    # Allow zero gap rows in the half-diagonal chart.
    lost=sum(x[i]*g*g for i in range(n) if not d[i])
    assert 2*D==3*wm(had(G,W),x)-2*Z+3*lost
    R=P=L=mass=0
    for i,j,k in product(range(n),repeat=3):
        wt=x[i]*x[j]*x[k]*G[i,j]*G[j,k]*G[k,i]
        if not wt: continue
        mass+=wt
        order=sorted([(z[a,c],a,c,l) for a,c,l in ((i,j,k),(j,k,i),(k,i,j))],reverse=True)
        (T,u,v,w),(U,*_),(V,*_)=order
        assert V>0
        M=sum(x[l]*G[i,l]*G[j,l]*G[k,l] for l in range(n))
        allsigned=sum(x[l]*(1-G[i,l])*(1-G[j,l])*(1-G[k,l]) for l in range(n))
        assert allsigned==1-d[i]-d[j]-d[k]+T+U+V-M and M<=V
        assert J[i,j]+J[j,k]+J[k,i]>=allsigned
        r=sum(W[a,c]/t for t,a,c,_ in order)-2
        p=sum(J[a,c]/t for t,a,c,_ in order)-2
        assert p*T>=1-4*max(d)
        B=(b[u]+b[v])/2+b[w]
        m=min(d[u],d[v])
        assert T-U-B*(T/U-1)<=g*g/m
        assert r*T>=1-6*g+g*g/d[w]+g*g/max(d[u],d[v])>=qstar
        R+=wt*r
        P+=wt*p
        L+=wt/T
    assert mass==Z
    free=lambda A:sum(x[i]*x[j]*G[i,j]*A[i,j] for i,j in product(range(n),repeat=2) if not z[i,j])
    assert 2*D==R+3*free(W)+3*lost==P+3*free(J)+3*s2
    assert R>=qstar*L and P>=(1-4*max(d))*L
    return D,g,Z,L


def sym_identities():
    a,g,v,Z,L,T,U,B,m=sp.symbols('a g v Z L T U B m')
    h=3*a-1
    assert sp.expand(1-3*g+3*(1-2*a)**2-4*h*h-12*a*(1-2*a)+3*g)==0
    assert sp.expand((12*a*(1-2*a)-3*g).subs(a,(1-g)/2)-3*g*(1-2*g))==0
    # Square behind the ordered common-gap estimate.
    t,r,b=sp.symbols('t r b')
    assert sp.cancel((t-b)**2-(t*t-r*r-b*b*(t*t/r**2-1))-(r-b*t/r)**2)==0
    assert sp.cancel(m-(m-g)**2/m-(2*g-g*g/m))==0
    assert sp.factor((1-6*g+4*g*g/(1+g))*(1+g)-(1-5*g-2*g*g))==0
    # Polynomial homogeneous tangent expansion in a row-preserving chart.
    y,w,p=sp.symbols('y w p')
    assert sp.expand((3*(a+y*w)-1)**2-h*h-6*y*w*h-9*y*y*w*w)==0
    # Tournament diagonal and endpoint bounds.
    assert sp.expand(sp.Rational(1,4)-(sp.Rational(1,2)-3*m)**2-3*m+9*m*m)==0
    assert sp.expand((w/2)*(sp.Rational(1,2)+m-w/2)-w**2/12
                     -w*(1-w)/4-w*(m/2-w/12))==0
    assert sp.expand((1-m)*m/2-5*m*m/2-(m/2-3*m*m))==0
    assert sp.expand(m*(sp.Rational(1,2)-3*m)+(5*m-sp.Rational(1,2))*2*m/12
                     -m*(5-26*m)/12)==0
    assert sp.expand(2*a**3-(3*a-1)**2-(2*a-1)*(a**2-4*a+1))==0
    for n in range(3,16):
        for d in range(n//3+1,(n-1)//2+1):
            C=interval(n,d)
            x=rin(n)/n
            assert check_kernel(C,x)>0
            assert check_kernel(C+sp.eye(n)/2,x)==0
            H=sp.ones(n)-C-C.T-sp.eye(n)
            if max(H):
                W=C*C
                assert min(W[j,i] for i,j in product(range(n),repeat=2) if H[i,j])==3*d-n+2
                rate=6*wm(had(H,W.T/n),x)-6*(3*d*x[0]-1)*min(H*x)
                assert rate>=12*wm(H,x)/n>0
    # Circle convolution, valid for 1/3 <= a <= 1/2.
    z=sp.symbols('z')
    assert sp.simplify(sp.integrate(3*a-1-z,(z,0,3*a-1))-(3*a-1)**2/2)==0


def verify_tournaments():
    rng=Random(53019)
    checks=0
    for n in (8,13,21):
        for _ in range(12):
            C=sp.zeros(n)
            for i,j in combinations(range(n),2):
                C[i,j]=sp.Rational(rng.randrange(35,66),100)
                C[j,i]=1-C[i,j]
            x=sp.Matrix([rng.randrange(80,131) for _ in range(n)])
            x=x/sum(x)
            a=min(C*x)
            if 3*a<=1: continue
            m=sp.Rational(1,2)-a
            X=sp.diag(*x)
            p=(C*X*C).diagonal()
            k=(C-C.T)*x/2
            S2=sum(z**2 for z in x)
            S3=sum(z**3 for z in x)
            D=check_kernel(C,x,False)
            assert S2<=2*m and S3<=(sp.Rational(1,2)+m)*S2
            assert D==sp.Rational(1,4)-3*square(k,x)-S3/4-3*sum(z*z*u for z,u in zip(x,p))-(3*a-1)**2
            assert D/3>=m*(sp.Rational(1,2)-3*m)+(5*m-sp.Rational(1,2))*S2/12>0
            checks+=1
    print('finite soft tournament checks',checks)


def spectral_and_counts():
    # Rational eigenbasis, including two negative eigenvalues and the PSD case.
    U=sp.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
    assert U.T*U==sp.eye(4)
    K=(cycle(4,[1])-cycle(4,[3]))/4
    for G in (sp.zeros(4),sp.eye(4),cycle(4,[2])/2,cycle(4,[2])):
        C=(sp.ones(4)-G)/2+K
        D=check_kernel(C,rin(4)/4)
        E=U.T*G*U/4
        F=U.T*K*U/4
        assert E.is_diagonal()
        lam=sorted(E.diagonal())
        omega=max(0,-lam[0]-lam[1])
        L=sum((E[i,i]+E[j,j])*F[i,j]**2 for i,j in combinations(range(4),2))
        g=sum(G)/16
        assert tr(G*K.T*K)/64==L
        s=1-2*g+tr(E**2)
        assert 4*tr(F.T*F)<=s
        assert 4*D>=3*g*(1-2*g)-tr(E**3)-3*omega*s/2
    # Direct unordered counts, including graphs with unequal indegrees.
    for A in (interval(13,5),cycle(16,TRAP),lex(interval(4,1),interval(4,1)),
              cycle(11,[1,3,4,5]),interval(12,4)):
        A=A.as_mutable()
        n=A.rows
        d=sum(A[0,:])
        F=sp.ones(n)-sp.eye(n)-A-A.T
        for _ in range(2):
            assert min(F)>=0 and A*rin(n)==d*rin(n)
            def gaps(v):
                return sum(F[i,j] for i,j in combinations([u for u in range(n) if v[u]],2))
            Y=sum(gaps(A[:,v]) for v in range(n))
            Z=sum(gaps(F[:,v]) for v in range(n))/sp.Integer(3)
            D=check_kernel(A+sp.eye(n)/2,rin(n)/n)
            assert n**3*D==6*(Y-Z)==2*tr(A**3)-n*(1+3*d-n)*(2+3*d-n)
            # Replace one exit by a gap in that row.
            j=next(j for j in range(n) if A[0,j])
            k=next(k for k in range(n) if F[0,k])
            A[0,j],A[0,k]=0,1
            F=sp.ones(n)-sp.eye(n)-A-A.T
    print('spectral and vertex-wise integer certificates passed')


def test_triples():
    rng=Random(53177)
    cases=[]
    for n,d in ((7,3),(10,4),(13,5),(16,6),(19,7)):
        C=interval(n,d)
        cases.extend([(C,rin(n)/n),(C+sp.eye(n)/2,rin(n)/n)])
    for j in range(14):
        n=rng.choice((5,6,7,8))
        C,x=random_soft(rng,n)
        cases.append((even_rows(C,x),x))
    for j in range(8):
        n=9
        C,x=random_soft(rng,n)
        C=(C-C.T)/10+(sp.ones(n)-sp.eye(n))/2
        x=sp.Matrix([rng.randrange(100,112) for _ in range(n)])
        x=x/sum(x)
        cases.append((even_rows(C,x),x))
    # Half-loop kernel with a zero-gap row.
    C=sp.ones(6)/2
    C[1,2]=C[2,1]=C[3,4]=C[4,3]=0
    for i in (1,2,3,4):
        for j in (0,5):
            C[i,j]+=sp.Rational(1,12)
            C[j,i]-=sp.Rational(1,12)
    cases.append((C,rin(6)/6))
    for A,x in cases: triple_test(A,x)
    print('triple charge audits',len(cases))


def poly_check(C,x,H,a,alpha,z):
    """Full mixed first and second variations on an affine (C,x,a) line."""
    t=sp.symbols('t')
    X=sp.diag(*x)
    Z=sp.diag(*z)
    M=C*X
    L=H*X+C*Z
    B=H*Z
    R=2*tr((M+t*L+t*t*B)**3)-(3*(a+t*alpha)-1)**2
    poly=sp.Poly(sp.expand(R),t)
    assert poly.nth(1)==6*(tr(M*M*L)-(3*a-1)*alpha)
    assert poly.nth(2)==6*(tr(M*M*B)+tr(M*L*L))-9*alpha**2
    if not any(z):
        assert poly.nth(3)==2*tr(L**3)
    return poly


def variational_tests():
    rng=Random(53033)
    for n in range(3,8):
        C,x=random_soft(rng,n,True)
        H=sp.Matrix(n,n,lambda i,j:int(i!=j)*rng.randrange(-2,3))
        z=sp.Matrix([1,-1]+[0]*(n-2))
        poly_check(C,x,H,min(C*x),sp.Rational(2,5),z)
        # Cycle clearing, checked at both endpoint parameters.
        order=rng.sample(range(n),n)
        H=sp.zeros(n)
        for j in range(n):
            u,v=order[j-1],order[j]
            H[u,v]=1/(x[u]*x[v])
            H[v,u]=-H[u,v]
        G=sp.ones(n)-C-C.T
        poly=poly_check(C,x,H,min(C*x),0,sp.zeros(n,1))
        assert H*x==sp.zeros(n,1) and H+H.T==sp.zeros(n)
        assert poly.nth(3)==0
        assert poly.nth(2)==-6*sum(G[order[j-1],order[(j+1)%n]]/x[order[j]] for j in range(n))
        ends=[func(-C[i,j]/H[i,j] for i,j in product(range(n),repeat=2) if H[i,j]*sign>0)
              for sign,func in ((1,max),(-1,min))]
        assert min(poly.eval(t) for t in ends)<=poly.eval(0)
        for t in ends:
            D=C+t*H
            assert min(D)==0 and D+D.T==C+C.T and D*x==C*x
        H=sp.zeros(n)
        H[0,1]=1/x[1]
        H[0,2]=-1/x[2]
        assert poly_check(C,x,H,min(C*x),0,sp.zeros(n,1)).degree()<=1
        H=sp.Matrix(n,n,lambda i,j:int(j==(i+1)%n)/x[j])
        assert poly_check(C,x,H,min(C*x),1,sp.zeros(n,1)).nth(2)<=-3
    # A simultaneous product of two fractional cells, with half diagonals.
    A=sp.Matrix([[sp.Rational(1,2),sp.Rational(2,5)],[sp.Rational(1,4),sp.Rational(1,2)]])
    x=sp.Matrix([sp.Rational(2,7),sp.Rational(5,7)])
    for m in (3,7):
        B=interval(m,(m-1)//2)
        C=sp.kronecker_product(A-sp.eye(2)/2,sp.ones(m))+sp.kronecker_product(sp.eye(2),B)
        y=sp.kronecker_product(x,rin(m)/m)
        loss=tr((A*sp.diag(*x))**3)-tr((C*sp.diag(*y))**3)
        assert loss==sum(u**3 for u in x)/(8*m*m)+3*sum(
            x[i]*x[i]*x[1-i]*A[i,1-i]*A[1-i,i] for i in range(2))/(2*m)
        assert C*y==sp.kronecker_product(A*x-x/(2*m),rin(m))
        D=sp.kronecker_product(A-sp.eye(2)/2,sp.ones(m))+sp.eye(2*m)/2
        assert D*y==sp.kronecker_product((A-sp.eye(2)/2)*x+x/(2*m),rin(m))
        assert tr((D*sp.diag(*y))**3)-tr(((A-sp.eye(2)/2)*sp.diag(*x))**3)==loss
    print('mixed variations, cycle elimination and diagonal conversion passed')


TRAP={1,2,3,5,7,10}


def trap_check():
    assert (2*cycle(16,TRAP)+sp.eye(16)).det()%2==1
    for k in (0,1,2,4):
        n=16*(3*k+1)
        d=16*k+6
        base=[(i//16,i%16) for i in range(n)]
        def arc(i,j):
            u,v=base[i]
            a,b=base[j]
            return ((b-v)%16 in TRAP) if u==a else 0<(a-u)%(3*k+1)<=k
        rows=[set(j for j in range(n) if arc(i,j)) for i in range(n)]
        cols=[set(j for j in range(n) if arc(j,i)) for i in range(n)]
        assert all(len(u)==len(v)==d and not u&v for u,v in zip(rows,cols))
        # 4 times the unnormalized two-step kernel of A+I/2.
        costs=[[4*len(rows[i]&cols[j])+4*int(j in rows[i])+int(i==j)
                for j in range(n)] for i in range(n)]
        if k==0: print('trap two-step numerator / 4',costs[0])
        rc=4*(3*d-n)+6
        assert rc==14
        for i in range(n):
            for j in range(n):
                if j in rows[i]:
                    assert costs[j][i]<min(rc,costs[i][j])
                elif i!=j and j not in cols[i]:
                    assert costs[j][i]>rc
            # 8 n^2 times rooted return load, and the x-stationarity equation.
            load=1+2*sum(costs[j][i] for j in rows[i])
            assert load==97
            assert (2*len(cols[i])+1)*rc-load==(2*d+1)*rc-97
        assert Q(97-49,4*n*n)==Q(12,n*n)
        r=[4*int(i in (0,1,2,4,11,14) or 0<i//16<=k)+3*int(i==9) for i in range(n)]
        s=[int(i in (6,7,8,10,12,13,15) or i//16>2*k) for i in range(n)]
        assert max(u+4*v for u,v in zip(r,s))<=4 and sum(r)==4*d+3
        assert sum(s)==16*k+7
        rcost=sum(r[i]*(2*sum(s[j] for j in rows[i])+s[i]) for i in range(n))
        assert rcost==108
        assert 28*sum(s)-rcost-((2*d+1)*14-97)==3
        if k==0:
            C=cycle(n,TRAP)+sp.eye(n)/2
            x=rin(n)/n
            a=(C*x)[0]
            h=3*a-1
            p=rin(n)*h
            X=sp.diag(*x)
            t=sp.Matrix((C*X*C*X*C).diagonal()).T
            T=x.dot(t)
            assert C.T*X*p-t==rin(n)*(a*h-T)
            R=sp.Matrix(r)/4
            S=sp.Matrix(s)
            w=C.inv()*S
            alpha=a*(sum(w)-1)
            z=x*(alpha/a)-w
            assert sum(z)==-1 and C*z+S==alpha*rin(n)
            E=C.row_join(S).col_join(R.T.row_join(sp.Matrix([[sp.Rational(1,2)]])))
            u=x.col_join(sp.Matrix([0]))
            v=z.col_join(sp.Matrix([1]))
            pol=poly_check(E,u,sp.zeros(n+1),a,alpha,v)
            gain=(p-C.T*X*R).dot(X*S)
            assert pol.nth(1)==6*(a*h-T-gain)==-sp.Rational(9,4*n*n)
            step=sp.Rational(1,64)
            y=u+step*v
            assert min(y)>0 and min(E*y)==a+step*alpha
            assert check_kernel(E,y,False)==pol.eval(step)<pol.eval(0)
    print('strict KKT traps passed')


def best_insertion():
    # Exact maximum for the 16-site trap, normalized by n^2.  An endpoint
    # has six ones and one half. Only ties can improve between endpoints.
    c=[[2*int((j-i)%16 in TRAP)+int(i==j) for j in range(16)] for i in range(16)]
    opt=set()
    best=-1
    for full in combinations(range(16),6):
        other=[i for i in range(16) if i not in full]
        y={j:14-2*sum(c[i][j] for i in full) for j in other}
        for k in other:
            val=sum((2-int(j==k))*max(y[j]-c[k][j],0) for j in other)
            if val>best:
                best=val
                opt.clear()
            if val==best:
                opt.add((full,k))
    assert best==97 and len(opt)==96
    count=0
    mid=-1
    for full,k in opt:
        for j in range(16):
            if j==k: continue
            other=full if j not in full else tuple(sorted(set(full)-{j}|{k}))
            if (other,j) not in opt: continue
            count+=1
            w=[2*(i in full)+(i==k)+2*(i in other)+(i==j) for i in range(16)]
            assert sum(w)==26
            val=sum((4-w[i])*max(28-sum(w[l]*c[l][i] for l in range(16)),0)
                    for i in range(16))
            mid=max(mid,val)
    assert count==224 and mid==388
    # Fixed subset: deviation from the chord on [0,1] is <= t(1-t)/8.
    t=sp.Symbol('t')
    assert sp.expand((97-t)/8+t*(1-t)/8-(97-t*t)/8)==0
    print('best insertion, scaled earning',Q(best,8),'tied segments',count//2)
    return min(opt)


def mixture_test(endpoint):
    # Symbolic remainder identities for the enlargement and interpolation.
    e,a,g,t,b,h,s,u=sp.symbols('e a g t b h s u')
    assert sp.expand((1-e)*(a+2*e*(1-a))-(a+e*(1-a)-2*e**2)-e*(1-2*a)-2*e**2*a)==0
    assert sp.expand((1-e)*a+e*(1-2*e)*s-(a+e*(s-a)-2*e**2*s))==0
    assert sp.expand(3*e**2*(1-e)+e**3-3*e**2+2*e**3)==0
    bound=(1-e)**3*t+3*e*(1-e)**2*(b+2*e)+3*e**2
    rem=t+3*e*(b-t)+12*e**2-bound
    assert sp.expand(rem-e**2*((3-3*t)+e*t+3*(2-e)*(b+2*e)))==0
    assert sp.expand((-6*e*g+30*e**2).subs(e,g/10)+3*g**2/10)==0
    assert sp.expand(2*(t+3*e*(b-t)+12*e**2)-2*t-6*h*(e*(s-a)-2*e**2*s)
                     +6*e*(h*s-b-(a*h-t))-e**2*(24+12*h*s))==0
    assert sp.expand(u*(1-u)+(u-sp.Rational(1,2))**2-sp.Rational(1,4))==0
    ell,n,m=sp.symbols('ell n m')
    assert sp.cancel((1/(2*n*n))*(1/(2*m))**2/4-1/(32*m*m*n*n))==0
    assert sp.expand((ell-a)**2-(ell**2-a**2-2*a*(ell-a)))==0
    n=16
    C=cycle(n,TRAP)+sp.eye(n)/2
    x=rin(n)/n
    X=sp.diag(*x)
    a0=min(C*x)
    T=tr((C*X)**3)
    full,k=endpoint
    r=sp.Matrix([int(i in full) for i in range(n)])
    r[k]=sp.Rational(1,2)
    assert r.dot(x)==a0
    for sharp in (True,False):
        poly=(3*a-1)**2 if sharp else 2*((a-sp.Rational(1,3))/4)**6/25
        H=sp.diff(poly,a).subs(a,a0)/6
        assert 0<H<=sp.Rational(1,2)
        F=lambda y: poly.subs(a,y) if 3*y>1 else sp.Integer(0)
        # All rotations of a single type form a primal mixture.  For the
        # sharp objective uniform prices are certified optimal in best_insertion.
        bracket=H*rin(n)-C.T*X*r
        v=sp.Matrix([(1-r[i]) if bracket[i]>0 else 0 for i in range(n)])
        R=sp.Matrix(n,n,lambda i,j:r[(j-i)%n])
        S=sp.Matrix(n,n,lambda i,j:v[(i-j)%n])
        assert min(R)>=0 and min(S)>=0 and max(R+S.T)<=1
        assert R*x==a0*rin(n)
        sig=v.dot(x)
        assert S*x==sig*rin(n)
        cost=r.dot(X*C*X*v)
        w=H*x
        assert all((R*X*C*X*S)[i,i]==cost for i in range(n))
        assert all((S.T*w)[i]==H*sig for i in range(n))
        assert C.T*w-sp.Matrix((C*X*C*X*C).diagonal()).T==(a0*H-T)*rin(n)
        gain=H*sig-cost-(a0*H-T)
        assert gain>0
        if sharp:
            assert n*n*(H*sig-cost)==sp.Rational(97,8)
            assert n*n*gain==sp.Rational(3,2)
        eps=gain/10
        assert 0<eps<=sp.Rational(1,4)
        Rp=(1-2*eps)*R+2*eps*sp.ones(n)
        Sp=(1-2*eps)*S
        E=C.row_join(Sp).col_join(Rp.row_join(sp.eye(n)/2))
        y=((1-eps)*x).col_join(eps*x)
        assert min(E)>=0 and max(E+E.T)<=1 and min(y)>0 and sum(y)==1
        anew=min(E*y)
        new=tr((E*sp.diag(*y))**3)
        assert anew>=a0+eps*(sig-a0)-2*eps**2*sig
        assert new<=(1-eps)**3*T+3*eps*(1-eps)**2*(cost+2*eps)+3*eps**2
        assert F(anew)>=F(a0)+6*H*(anew-a0)
        assert 2*new-F(anew)<=2*T-F(a0)-3*gain**2/10
    print('mixed insertion, primal/dual equality and both finite descents passed')


def residue_rounding():
    # Nonuniform sizes, both directions positive, independent shifts on
    # unordered pairs.  Every assignment is checked, including repetitions.
    rates=sp.Matrix([[0,1,1],[1,0,1],[2,1,0]])/3
    sizes=(3,6,6)
    n=sum(sizes)
    x=sp.Matrix(sizes)/n
    assert rates*x==sp.Matrix([4,3,4])/15
    # The rounding identity need not assume equal row scores.
    pair=list(combinations(range(3),2))
    labels=[(i,j%3) for i in range(3) for j in range(sizes[i])]
    tot=0
    for shifts in product(range(3),repeat=len(pair)):
        z=dict(zip(pair,shifts))
        A=sp.zeros(n)
        for i,j in combinations(range(n),2):
            p,r=labels[i]
            q,s=labels[j]
            if p==q: continue
            b=(s-r+z[p,q])%3
            if b<3*rates[p,q]: A[i,j]=1
            elif b<3*(rates[p,q]+rates[q,p]): A[j,i]=1
        assert A*rin(n)==sp.Matrix([(rates*x)[i]*n for i,_ in labels])
        t=tr(A**3)
        assert tr((A+sp.eye(n)/2)**3)==t+sp.Rational(n,8)
        tot+=t
    assert sp.Rational(tot,n**3*27)==tr((rates*sp.diag(*x))**3)
    print('exact residue rounding and half diagonal passed')


def lex(A,B):
    return sp.kronecker_product(A,sp.ones(B.rows))+sp.kronecker_product(sp.eye(A.rows),B)


def tight_obstruction():
    A=interval(4,1)
    A=lex(A,lex(A,A))
    n=A.rows
    C=A+sp.eye(n)/2
    G=sp.ones(n)-C-C.T
    Z=G*G
    S=C*C.T+C.T*C
    assert check_kernel(C,rin(n)/n)==0
    assert G*rin(n)==21*rin(n)
    assert Z[0,8]==18 and S[0,8]==32 and S[8,32]==S[0,32]==0
    profile=Counter()
    for i,j,k in combinations(range(n),3):
        if G[i,j]*G[j,k]*G[i,k]:
            profile[sum(S[u,v]/Z[u,v] for u,v in ((i,j),(j,k),(k,i)))]+=1
    assert min(profile)<2<max(profile)
    assert profile=={sp.Rational(16,9):2048,sp.Integer(2):512,sp.Rational(50,9):128}
    assert sum((key-2)*val for key,val in profile.items())==0
    print('nested tight triple obstruction',dict(profile))


def stress():
    # C_ij = f_ij/(2 m_i m_j), x_i=m_i/W. The scaled matrix B=144 W C X
    # has row sums 72 A, because all m_i divide 72. No float proposals.
    import numpy as np
    rng=Random(530713)
    counts=Counter()
    best={}
    def base(m,A,half,kind):
        n=len(m)
        W=sum(m)
        f=np.zeros((n,n),dtype=np.int64)
        if kind!='paired':
            if kind=='nested':
                D=lex(interval(4,1),interval(7,2))
            elif kind=='trap':
                D=cycle(16,TRAP)
            elif kind=='residue':
                D=cycle(n,sorted({i*i%n for i in range(1,n)})[3:])
            else:
                D=interval(n,(A//m[0]-half)//2)
            f[:]=np.array(D.tolist(),dtype=np.int64)*2*m[0]**2
            for i in range(n): f[i,i]=half*m[i]**2
            return f
        for i in range(n):
            f[i,i]=half*m[i]**2
            need=A*m[i]-int(f[i,i])
            assert 0<need<=m[i]*(W-m[i])
            for j in range(n):
                if i!=j: f[i,j]=need*m[j]//(W-m[i])
            left=A*m[i]-int(f[i].sum())
            js=[j for j in range(n) if j!=i and f[i,j]<m[i]*m[j]]
            for j in rng.sample(js,left): f[i,j]+=1
        return f
    def walk(m,A,half,kind,steps):
        n=len(m)
        W=sum(m)
        cap=2*np.outer(m,m)
        scale=144*W
        assert n*scale**3<2**63 and 3*A>2*W
        f=base(m,A,half,kind)
        rows=np.array([72//z for z in m],dtype=np.int64)
        def score(f):
            assert (f>=0).all() and (f+f.T<=cap).all()
            b=rows[:,None]*f
            assert (np.diag(f)==np.array(m)**2*half).all() and (b.sum(axis=1)==72*A).all()
            r=int(((b@b)*b.T).sum())
            z=2*r-scale*(216*A-scale)**2
            assert z>=0,(m,A,half,f.tolist())
            counts['trials']+=1
            counts['equal']+=int(z==0)
            counts['unequal mass']+=int(min(m)!=max(m))
            counts['near boundary']+=int(4*A<=3*W)
            key=(kind,half)
            if key not in best or Q(z,scale**3)<best[key]:
                best[key]=Q(z,scale**3)
            return z
        current=score(f)
        for _ in range(steps):
            i=rng.randrange(n)
            if rng.randrange(5):
                lose=np.flatnonzero(f[i]).tolist()
                if i in lose: lose.remove(i)
                grow=np.flatnonzero(cap[i]>f[i]+f[:,i]).tolist()
                if i in grow:grow.remove(i)
                if not lose or not grow:continue
                j=rng.choice(lose)
                k=rng.choice(grow)
                if j==k:continue
                maximum=int(min(f[i,j],cap[i,k]-f[i,k]-f[k,i]))
                w=rng.choice((1,maximum,rng.randint(1,maximum)))
                b=f.copy()
                b[i,j]-=w
                b[i,k]+=w
            else:
                j,k=rng.sample([j for j in range(n) if j!=i],2)
                maximum=int(min(f[i,j],f[j,k],f[k,i]))
                if not maximum:continue
                w=rng.choice((1,maximum,rng.randint(1,maximum)))
                b=f.copy()
                for u,v in ((i,j),(j,k),(k,i)):
                    b[u,v]-=w
                    b[v,u]+=w
            new=score(b)
            if new<=current or rng.randrange(25)==0:
                f,current=b,new
    for n in (9,15,24,36):
        m=[rng.choice((6,8,9,12)) for i in range(n)]
        for half in (0,1):
            for A in (2*sum(m)//3+1,3*sum(m)//4,4*sum(m)//5):
                walk(m,A,half,'paired',900)
    for n,d,kind in ((13,5,'interval'),(28,9,'nested'),(16,6,'trap'),(31,12,'residue'),
                     (30,10,'interval'),(39,14,'interval')):
        for half in (0,1):
            if 3*(2*d+half)>2*n:
                walk([6]*n,6*(2*d+half),half,kind,650)
    print('exact pressure search',dict(counts))
    print('minimum defects by starting family',best)


def main():
    sym_identities()
    verify_identities()
    spectral_and_counts()
    verify_tournaments()
    test_triples()
    variational_tests()
    trap_check()
    mixture_test(best_insertion())
    residue_rounding()
    tight_obstruction()
    verify_flags()
    stress()
    print('PASS')


if __name__=='__main__':
    main()
