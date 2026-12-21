"""Turn 57. Exact integer/rational audit. No previous lab or optimizer required."""
from fractions import Fraction as Q
from math import comb, factorial as fac, prod
from itertools import combinations, product
from collections import Counter
from random import Random
import sympy as sy

def frac(q,j):
    return comb(q,j)*fac(j-1)

def F(q,a,T,shift=False):
    h=max(0,q*a-1)
    return sum((comb(q-1,j-1) if shift else comb(q,j))*fac(j-1)*h**(q-j)*T[j]
               for j in range(3,q+1))-h**(q-1)

def interval(j,a,multi=True):
    return sum((-1)**r*comb(j,r)*max(0,(j-r)*a-w)**(j-1)
               for w in range(1,j//2+1 if multi else 2)
               for r in range(j+1))/Q(fac(j-1))

def cyclic(n,steps,half=0):
    return [[half if i==j else 2*int((j-i)%n in steps) for j in range(n)] for i in range(n)]

def traces(A,w,q=8,scale=2):
    n=len(A)
    assert min(w)>0 and len(w)==n
    assert all(0<=A[i][j] and A[i][j]+A[j][i]<=scale for i in range(n) for j in range(n))
    B=[[v*y for v,y in zip(r,w)] for r in A]
    D=scale*sum(w)
    a=Q(min(map(sum,B)),D)
    P=B
    cols=list(zip(*B))
    T=[0]
    for j in range(1,q+1):
        T.append(Q(sum(P[i][i] for i in range(n)),D**j))
        if j<q:
            P=[[sum(x*y for x,y in zip(r,c)) for c in cols] for r in P]
    return a,T

def cyc_traces(A,q):
    n=len(A)
    row=A[0]
    assert all(A[i]==row[-i:]+row[:-i] for i in range(n))
    p=[1]+[0]*(n-1)
    T=[0]
    for j in range(1,q+1):
        p=[sum(p[(i-s)%n]*v for s,v in enumerate(row) if v) for i in range(n)]
        T.append(Q(n*p[0],(2*n)**j))
    return Q(sum(row),2*n),T

def audit():
    rng=Random(5701)
    counts=Counter()
    minima={}
    def check(key,a,T):
        for q in range(3,len(T)):
            if q*a<=1:continue
            v=F(q,a,T)
            assert v>=0,(key,q,a,T,v)
            counts[key]+=1
            rel=v/(q*a-1)**(q-1)
            if q not in minima or rel<minima[q][0]:
                minima[q]=(rel,key,a)
    for n in range(3,16):
        for half in [0,1]:
            for d in range(1,(n-1)//2+1):
                A=cyclic(n,range(1,d+1),half)
                check('interval',*cyc_traces(A,14))
                for _ in range(3):
                    w=[rng.randrange(4,13) for _ in range(n)]
                    check('unequal',*traces(A,w,10))
        for choices in product((0,1,-1),repeat=(n-1)//2):
            if not any(choices):continue
            S={i*s%n for i,s in enumerate(choices,1) if s}
            for half in [0,1]:
                A=cyclic(n,S,half)
                check('circulant',*cyc_traces(A,9))
    for n in [7,11,19,23,31]:
        check('Paley',*cyc_traces(cyclic(n,{j*j%n for j in range(1,n)}),12))
    for n in range(3,10):
        for diag in [0,1]:
            for mode in range(4):
                for _ in range(15):
                    den=10
                    A=[[5*diag*int(i==j) for j in range(n)] for i in range(n)]
                    for i,j in combinations(range(n),2):
                        if mode<2 and i%(2+mode)==j%(2+mode):continue
                        if mode==2:
                            u,v=(0,10) if i==0 and j==n-1 else (10,0)
                        else:
                            u=rng.choice([0,1,5,9,10])
                            v=rng.choice([0,den-u])
                        A[i][j],A[j][i]=u,v
                    w=[rng.randrange(8,13) for i in range(n)]
                    check(['bipartite','tripartite','backarc','soft'][mode],*traces(A,w,9,den))
    print('supercritical exact audit',dict(counts))
    print('relative minima',minima)


BAD = [[3,5,6,10,11],[8,9,10],[4,5,6,11],[0,5,6,11],[2,5,6,11],[0,2,3,4,6,8],
       [0,2,3,4,5,8],[9,10],[1,5,6,11],[1,7],[0,1,7],[0,2,3,4,8]]
ORIENT = ['111000012200','112121000000','101200011200','010120022000',
          '200010011120','010001020220','020000110220','121010110001',
          '001010021210','000210000122','002200001012','020002210001']
PAIR = [(7,9),(1,8),(10,0),(3,5),(11,2),(4,6)]

def edge(f,S):
    return sum(len(f[i]&S) for i in S)//2

def balmin(f,S,d):
    return min((edge(f,set(V))+edge(f,S-set(V)),V) for V in combinations(sorted(S),d))

def obstruction():
    f=list(map(set,BAD))
    T=set(range(12))
    A=[list(map(int,row)) for row in ORIENT]
    assert all(sum(r)==8 for r in A) and all(A[i][i]==1 for i in T)
    assert all(A[i][j]+A[j][i]==2*int(j not in f[i]) for i,j in product(T,repeat=2))
    assert all(j in f[i] for i,j in PAIR) and {v for p in PAIR for v in p}==T
    opt=[balmin(f,T-u,4) for u in f]
    var=sum((len(u)-4)**2 for u in f)
    z=sum(edge(f,u) for u in f)//3
    assert [c for c,p in opt]==[0,3,0,0,0,0,0,3,0,3,2,0]
    assert (sum(c for c,p in opt),var,z)==(11,20,11)
    a,tr=traces(A,[1]*12)
    assert a==Q(1,3) and tr[3]==Q(7,192)
    assert cost(f)==-6
    assert [edge(f,v) for v in f]==[4,0,4,4,4,7,7,0,1,0,0,2]
    # Direct soft bound, with half-diagonal masses available to the colors.
    assert 3*Q(2*sum(c for c,p in opt),12**3)+3*Q(var,12**3)-2*Q(6*z,12**3)==-Q(6,12**3)
    print('balanced obstruction',opt,'variance',var,'triangles',z,'actual base trace',tr[3])
    # Orientation of r-clone cells, with two extra steps in each matched pair.
    # Verify quotient counts and disjointness of the rows
    # on concrete clone systems.
    def build(r):
        N=r*12
        O=[set() for _ in range(N)]
        for i,j in product(T,repeat=2):
            if i==j:steps=range(1,r//2)
            elif A[i][j]==2:steps=range(r)
            elif A[i][j]==0:steps=[]
            elif i<j:steps=range(r//2)
            else:steps=range(1,r//2+1)
            for t in range(r):
                O[r*i+t].update(r*j+(t+s)%r for s in steps)
        for i,j in PAIR:
            for t in range(r):
                for s in (1,2):
                    O[r*i+t].add(r*j+(t+s)%r)
                    O[r*j+t].add(r*i+(t+s)%r)
        return O
    for r in (6,10):
        G=build(r);N=len(G)
        U=set(range(N))
        I=[{i for i in U if j in G[i]} for j in U]
        H=[U-G[i]-I[i]-{i} for i in U]
        assert all(len(g)==4*r+1 and not g&I[i] and i not in g for i,g in enumerate(G))
        mono=0
        for i in U:
            x=i//r
            assert len(I[i])==(8-len(f[x]))*r+1
            assert H[i] <= {j for j in U if j//r in f[x]}|{i//r*r+(i+r//2)%r}
            S=I[i]|G[i]
            base={j for j in U if j//r not in f[x]}
            new=sorted(S-base)
            assert len(new)==4 and len(base-S)==2
            R={j for j in S&base if j//r in opt[x][1]}
            R.update(new[:4*r+1-len(R)])
            assert len(R)==4*r+1
            mono+=edge(H,R)+edge(H,S-R)
        assert sum((len(i)-(4*r+1))**2 for i in I)==20*r**3
        assert mono<=11*r**3+360*r*r
        assert sum(edge(H,h) for h in H)//3>=11*r**3-144*r*r
    # A slightly cleaner lift uses one extra antipodal gap and 4 removed gaps.
    # Bound the change against the initial blowup INCLUDING the root.
    r=2048
    n=12*r
    assert Q(1,3)<Q(4*r+1,n)<Q(3,8)
    assert -r**3+12*r*(4*6*r+6*r) +2*24*r*6*r==-5872025600
    assert 2*comb(r//2-1,2)>9
    print('ordinary balanced bound at r=2048',-r**3+12*r*(4*6*r+6*r) +2*24*r*6*r)


def products():
    def join(A,cells):
        addr=[(i,k) for i,L in enumerate(cells) for k in range(len(L))]
        return [[A[i][j] if i!=j else cells[i][k][l] for j,l in addr] for i,k in addr]
    rng=Random(5703)
    count=Counter()
    def check(key,A,w):
        a,t=traces(A,w,10)
        for q in range(3,11):
            if q*a>1:
                assert F(q,a,t)>=0,(q,a,t)
                count[key]+=1
    for r,m in product(range(3,8),range(3,6)):
        A=join(cyclic(r,[1]),[cyclic(m,[1]) for _ in range(r)])
        check('tower',A,[1]*len(A))
        check('unequal tower',A,[rng.randrange(7,14) for _ in A])
    for L,S,d in [(12,11,16),(16,13,20),(19,11,20),(10,8,12),(7,6,9)]:
        for diag in (0,1):
            A=join(cyclic(4,[1]),[cyclic(m,range(1,d-(L+S-m)+1),diag) for m in (L,S,L,S)])
            check('alternating',A,[1]*len(A))
    # Exact row perturbations of an interval. Every deleted step and eligible
    # new head in row zero is tried. Translation covers every choice of row.
    for q in range(4,9):
        for n in (q+3,2*q+1,3*q-1):
            for diag in (0,1):
                d=n//q+1
                if 2*d>=n:continue
                A=cyclic(n,range(1,d+1),diag)
                for j,l in product(range(1,d+1),range(d+1,n-d)):
                    for x in (1,2):
                        A[0][j]-=x
                        A[0][l]+=x
                        a,t=traces(A,[1]*n,q)
                        assert F(q,a,t)>=0
                        count['row moves']+=1
                        A[0][j]+=x
                        A[0][l]-=x
    print('products and moves',dict(count))

def circular():
    count=0
    for a in [Q(i,40) for i in range(1,21)]+[Q(1,n) for n in range(3,16)]:
        T=[0]*3+[interval(j,a) for j in range(3,19)]
        for q in range(3,19):
            h=q*a-1
            if h<=0:continue
            c=sum(comb(q,k)*(k*a-w)**(k-1)*(h-(k*a-w))**(q-k)
                  for w in range(1,q//2+1) for k in range(3,q+1) if k*a>w)
            assert c-h**(q-1)==F(q,a,T)>=0
            assert (F(q,a,T)==0)==((q-1)*a<=1)
            count+=1
    assert interval(5,Q(1,2))>interval(5,Q(1,2),False)
    # Shifted binomial failure at the stated order and actual first witness.
    for n in (4,5,6):
        a,T=cyc_traces(cyclic(n,[1],1),4)
        print('shift q4',n,a,F(4,a,T,True),F(4,a,T))
    print('all-winding checks',count)

def closure_algebra():
    # Rank-one comparison, derivative and coefficient cancellation.
    a,q,b,t,h=sy.symbols('a q b t h')
    assert sy.cancel(sy.diff(a**3/(q*a-1)**2,a)*(q*a-1)**3-a**2*(q*a-3))==0
    for j in range(3,6):
        assert frac(j,3)*Q(1,8)>=(Q(j,2)-1)**2
    assert sy.expand((q-1)*(q-2)*9-4*q**2).subs(q,6)>0
    assert Q(3,8)>Q(5,2)*Q(1,2)/4
    for j in range(3,11):
        T=sy.symbols('T:'+str(j+1))
        def G(k):
            return sum(h**(k-i)*T[i]/(i*sy.factorial(k-i)) for i in range(3,k+1))-h**(k-1)/sy.factorial(k)
        assert sy.expand(sy.diff(G(j),h)-G(j-1)-h**(j-2)/fac(j))==0
        assert sy.expand(h*sy.diff(G(j),h)-(j-1)*G(j)+
                 sum((i-1)*h**(j-i)*T[i]/(i*sy.factorial(j-i)) for i in range(3,j+1)))==0
    print('scalar and Appell identities OK')


def spectrum_and_tournaments():
    s,y,b=sy.symbols('s y b',real=True)
    z=-s+sy.I*y
    p=sy.expand(sy.re(z**3+z**4/2))
    assert sy.expand(p-(-s**3+s**4/2+3*s*(1-s)*y**2+y**4/2))==0
    assert sy.factor(s/2-s**3+s**4/2)==sy.factor(s*(1-s)*(1+s-s**2)/2)
    assert sy.expand(1-b*(b-2)/4-b*(3-b)**2/2+(b-2)*(2*b**2-7*b+2)/4)==0
    # Pseudo-spectrum. A positive root c then sets beta and imaginary part.
    c=sy.Symbol('c')
    beta=(1+2*c)/32
    y2=c**2+(1+32*beta**2)/2
    r2=c**2+y2
    f=1+2*(c**3-3*c*y2)-32*beta**3
    u,v=sy.Rational(281,1000),sy.Rational(282,1000)
    assert f.subs(c,u)>0>f.subs(c,v) and sy.Poly(f,c).count_roots(u,v)==1
    assert sy.expand(1+2*c-32*beta)==0
    assert sy.expand(1+2*(c**2-y2)+32*beta**2)==0
    assert (2*r2**2+32*beta**4).subs(c,v)<1
    assert (1+2*r2+32*beta**2).subs(c,v)<sy.Rational(14,5)
    assert 2*v<sy.Rational(4,5)
    # Tournament score majorization. Integrate all breakpoints of the two
    # quantile laws to check dominance and the exact triangle formula.
    rng=Random(572)
    for n in range(2,13):
        for half in [0,1]:
            for _ in range(6):
                w=[rng.randrange(1,10) for i in range(n)]
                A=[[half*int(i==j) for j in range(n)] for i in range(n)]
                for i,j in combinations(range(n),2):
                    A[i][j]=rng.randrange(3) if half else 2*rng.randrange(2)
                    A[j][i]=2-A[i][j]
                a,T=traces(A,w,4)
                W=sum(w)
                deg=[Q(sum(x*y for x,y in zip(r,w)),2*W) for r in A]
                # Filling an empty diagonal with a transitive interval.
                pieces=sorted([(deg[i]+Q(j,W),Q(1,W)) for i in range(n)
                               for j in range(w[i])]) if not half else sorted(zip(deg,[Q(x,W) for x in w]))
                second=sum(dx*(d*d+(0 if half else d*dx+dx**2/3)) for d,dx in pieces)
                assert 2*T[3]==1-3*second and T[3]>=a**3
                if half:
                    h=area=Q(0)
                    for d,dx in pieces:
                        h+=dx;area+=d*dx
                        assert area>=max(a*h,h*h/2)
    print('spectral obstruction and tournament moments OK')

def sharp_coefficient():
    t=sy.Symbol('t')
    for q in range(4,16):
        W=sy.prod(t+j-sy.Rational(q,2) for j in range(1,q))
        main=sy.Poly(W-t**(q-1),t)
        assert main.nth(q-2)==0 and main.nth(q-3)==-sy.Rational(frac(q,3),8)
        # j=3 contributes 2*C(q,3)/8. Directly check the diagonal.
        d=3*q
        n=q*d-d//2
        h=sy.Rational(q,2)+q*d-n
        a,T=cyc_traces(cyclic(n,range(1,d+1),1),q)
        assert all(T[j]==Q(1,2**j*n**(j-1)) for j in range(3,q))
        assert fac(q-1)*n**(q-1)*T[q]==W.subs(t,h)+sy.Rational(fac(q-1),2**q)
    print('sharp cubic coefficient OK')


def P(q,t,b):
    return t**(q-2)*(t+Q(q-2,2)*(max(0,1+b-t)**2-1)+b-t)

def transfer():
    rng=Random(574)
    t0,b0=sy.symbols('t0 b0')
    for q in range(3,10):
        r=q-1
        P0=t0**(q-2)*(b0+sy.Rational(q-2,2)*((1+b0-t0)**2-1))
        dP=(q-2)*t0**(q-3)*(b0-t0)*(q-1+sy.Rational(q-2,2)*(b0-t0)-t0)
        assert sy.expand(P0.diff(t0)-dP)==0
        assert sy.expand(P0.subs(t0,b0)-b0**r)==0
        assert sy.expand((q-1+sy.Rational(q-2,2)*(b0-t0)-t0).subs(t0,1+b0)
                         -sy.Rational(q-2,2)+b0)==0
        for k in range(1,5):
            n=q*k+1
            for rep in range(25):
                # Include near-uniform cells so both signs of the shifts occur.
                raw=[rng.randrange(100,104) if rep%2 else rng.randrange(1,20) for _ in range(n)]
                x=[Q(v,sum(raw)) for v in raw]
                o=[sum(x[(i+j)%n] for j in range(1,k+1)) for i in range(n)]
                s=[u+q*v-1 for u,v in zip(x,o)]
                assert sum(s)==0
                v=[Q(1,q)-w for w in o]
                N=[sum(v[(i+j*k)%n] for j in range(1,q-1)) for i in range(n)]
                assert all(sum(v[(i+j*k)%n] for j in range(q))==x[i] for i in range(n))
                def bracket(z):
                    return sum(max(0,u-y+z)**2-u*u-2*u*y/(q-2) for u,y in zip(x,s))-2*z-z*z
                assert bracket(0)==q*q*sum(max(0,j)**2 for j in v)-Q(q,q-2)*sum(u*j for u,j in zip(x,N))>=0
                b=min(y+Q(q-2,2)*u for u,y in zip(x,s))
                if b<=0:continue
                for t in (b,b/2,2*b/3):
                    z=b-t
                    assert bracket(z)>=bracket(0)+(n-1)*z*z
                    lower=sum(u**q*P(q,t/u,(b-y)/u) for u,y in zip(x,s))
                    assert lower-P(q,t,b)==Q(q-2,2)*t**(q-2)*bracket(z)>=0
                    for u,y in zip(x,s):
                        h=(b-y)/u
                        assert P(q,t/u,h)<=max(0,h)**r
                    assert P(q,t,b)<=b**r
        # Tight cycles with heterogeneous actual inners. Direct path count.
        n=q+1
        w=[1000+i for i in range(n)]
        cells=[cyclic(3,[1],1) if i%2 else cyclic(5,[1,2],1) for i in range(n)]
        addr=[(i,j) for i,G in enumerate(cells) for j in range(len(G))]
        A=[[cells[i][u][v] if i==j else 2*int((j-i)%n==1) for j,v in addr] for i,u in addr]
        weights=[15*w[i]//len(cells[i]) for i,u in addr]
        a,T=traces(A,weights,q)
        for j in range(3,q+1):
            assert T[j]==sum(Q(w[i],sum(w))**j*cyc_traces(G,q)[1][j] for i,G in enumerate(cells))
    # Scalar-only obstruction at q=4, k=1. Give a pure cubic to the cells
    # with y_i>1, and a pure fourth moment to the others.
    q=4
    x=[Q(u,1000) for u in (201,199,200,200,200)]
    s=[u+4*x[(i+1)%5]-1 for i,u in enumerate(x)]
    h=Q(1,10)
    b=[(h-y)/u for u,y in zip(x,s)]
    assert min(b)>0 and max(b)<1
    cost=sum(u*min((1-y/h)**2,(1-y/h)**3) for u,y in zip(x,s))
    assert cost<1
    print('frozen-time transfer and synthetic scalar ratio',cost)

def generating():
    z=sy.Symbol('z')
    # Exact Lagrange coefficients by finite formal power series.
    N=9
    a=sy.Rational(2,5)
    A=sy.Matrix(cyclic(5,[1,2]))/10
    Ts=[0]+[(A**i).trace() for i in range(1,N+1)]
    L=sum(Ts[j]*z**j/j for j in range(3,N+1))
    d=(sy.eye(5)-z*A).det()
    assert sy.series(-d.diff(z)/d-Ts[1]-z*Ts[2]-L.diff(z),z,0,N).removeO().expand()==0
    def mul(x,y):
        return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(N+1)]
    one=[1]+[0]*N
    u=[0]+[(a*j)**(j-1)/fac(j) for j in range(1,N+1)]
    powers=[one]
    for i in range(N):powers.append(mul(u,powers[-1]))
    def exp(c):
        return [sum(c**j*col[i]/sy.factorial(j) for j,col in enumerate(powers)) for i in range(N+1)]
    assert exp(a)[:N]==u[1:]
    numer=[sum(Ts[j]*powers[j][i]/j for j in range(3,N+1)) for i in range(N+1)]
    den=[sum(a**j*col[i] for j,col in enumerate(powers)) for i in range(N+1)]
    series=mul(exp(-1),[b+c for b,c in zip(one,mul(numer,den))])
    for j in range(3,N+1):
        assert fac(j)*series[j]==F(j,a,Ts)
    print('determinant and tree series OK')

def balanced(f,V,d):
    L=sorted(V,key=lambda i:-len(f[i]&V))
    m=len(L)
    if not 0<=d<=m:return 999999
    d=min(d,m-d)
    b=10**7
    bits={i:sum(1<<j for j in f[i]&V) for i in V}
    def rec(i,s,t,v):
        nonlocal b
        if v>=b:return
        if i==m:b=v;return
        j=L[i]
        a=(s&bits[j]).bit_count()
        u=(t&bits[j]).bit_count()
        if s.bit_count()<d: rec(i+1,s|1<<j,t,v+a)
        if t.bit_count()<m-d: rec(i+1,s,t|1<<j,v+u)
    rec(0,0,0,0)
    return 2*b+sum(i in f[i] for i in V)
def cost(f):
    n=len(f); d=n//3; T=set(range(n))
    return sum(3*balanced(f,T-v,d)+3*(d-len(v))**2-2*sum(len(f[i]&v) for i in v) for v in f)
def discover(n,trial=6000):
    rng=Random(57+n)
    d=n//3
    pairs=list(combinations(range(n),2))
    m=n*d//2
    assert not n%6
    best=10**6
    for step in range(trial):
        if step%500==0:
            edges=set(rng.sample(pairs,m))
            f=[set() for i in range(n)]
            for i,j in edges:f[i].add(j);f[j].add(i)
            val=cost(f)
        (i,j)=rng.choice(sorted(edges))
        (k,l)=rng.choice(pairs)
        if l in f[k]:continue
        f[i].remove(j);f[j].remove(i);f[k].add(l);f[l].add(k)
        score=cost(f)
        if score<best:
            best=score
            if best<0:
                assert n==12 and step==9240 and f==list(map(set,BAD))
                print('balanced negative search reproduced',step,best)
                return step
        if score<=val or rng.randrange(60)==0:
            edges.remove((i,j));edges.add((k,l));val=score
        else:
            f[k].remove(l);f[l].remove(k);f[i].add(j);f[j].add(i)
    print('unreg',n,best,flush=True)

def runreg(n,trial=6000):
    rng=Random(571+n)
    d=n//3
    best=10**6
    for step in range(trial):
        if step%1000==0:
            f=[{(i+j)%n for j in range(-d//2,d//2+1) if j} for i in range(n)]
            val=cost(f)
        i,k=rng.sample(range(n),2)
        if not (x:=f[i]-f[k]-{k}) or not (y:=f[k]-f[i]-{i}):continue
        j,l=rng.choice(sorted(x)),rng.choice(sorted(y))
        for a,b,c in [(i,j,l),(k,l,j),(j,i,k),(l,k,i)]:f[a].remove(b);f[a].add(c)
        sc=cost(f)
        if sc<best:
            best=sc
            if best<0:print('KILL',n,step,best,f,flush=True);return
        if sc<=val or rng.randrange(55)==0:val=sc
        else:
            for a,b,c in [(i,j,l),(k,l,j),(j,i,k),(l,k,i)]:f[a].remove(c);f[a].add(b)
    print('regular',n,best,flush=True)
def loopreg(n,trial=6000):
    rng=Random(571+n)
    d=n//3
    best=10**6
    for step in range(trial):
        if step%1000==0:
            f=[{(i+j)%n for j in range(-(d//2),d//2+1) if j or d%2} for i in range(n)]
            val=cost(f)
        if rng.randrange(5)==0:
            i,j=rng.sample(range(n),2)
            if (i in f[i])!=(j in f[j]) or (j in f[i])==(i in f[i]):continue
            def flip():
                f[i]^={i,j};f[j]^={i,j}
            flip()
            sc=cost(f)
            if sc<best:
                best=sc
                if best<0:print("KILL",n,step,best,f,flush=True);return
            if sc<=val or rng.randrange(50)==0:val=sc
            else:flip()
            continue
        i,k=rng.sample(range(n),2)
        if not (x:=f[i]-f[k]-{k}) or not (y:=f[k]-f[i]-{i}):continue
        j,l=rng.choice(sorted(x)),rng.choice(sorted(y))
        if i==j or k==l:continue
        for a,b,c in [(i,j,l),(k,l,j),(j,i,k),(l,k,i)]:f[a].remove(b);f[a].add(c)
        sc=cost(f)
        if sc<best:
            best=sc
            if best<0:print('KILL',n,step,best,f,flush=True);return
        if sc<=val or rng.randrange(55)==0:val=sc
        else:
            for a,b,c in [(i,j,l),(k,l,j),(j,i,k),(l,k,i)]:f[a].remove(c);f[a].add(b)
    print('regular',n,best,flush=True)
def link(f,L,d):
    V=sorted(L,key=lambda i:-len(f[i]&L))
    b=10**8
    bits=[sum(1<<i for i in w) for w in f]
    def rec(i,s,t,v):
        nonlocal b
        if v>=b:return
        if i==len(V):b=v;return
        j=V[i]
        a=(s&bits[j]).bit_count()
        u=(t&bits[j]).bit_count()
        if u<a:a,u,s,t=u,a,t,s
        if s.bit_count()<d: rec(i+1,s|1<<j,t,v+a)
        if t.bit_count()<d: rec(i+1,s,t|1<<j,v+u)
    rec(1,1<<V[0],0,0)
    return 2*b+sum(i in f[i] for i in V)
def group(n,di):
    m=n//2 if di else n
    def diff(i,j):
        return (m if (i//m)!=(j//m) else 0)+((j-i)*(-1 if i>=m else 1))%m
    table=[[diff(i,j) for j in range(n)] for i in range(n)]
    blocks=sorted({tuple(sorted({i,diff(i,0)})) for i in range(n)})
    return table,blocks
def search(n,di,seed,count):
    d=n//3
    tab,blocks=group(n,di)
    rng=Random(seed)
    T=set(range(n))
    best=10**5; data=None
    for r in range(count):
        if r==0 or r%150==0:
            rng.shuffle(blocks)
            F=set()
            for B in blocks:
                if len(F)+len(B)<=d:F.update(B)
            if len(F)!=d:continue
            last=10**6
        else:
            if len(F)!=d:continue
            x=rng.choice(blocks);y=rng.choice(blocks)
            if (x[0] in F)==(y[0] in F):continue
            B=set(x+y)
            if len(x)!=len(y):
                z=rng.choice(blocks)
                if z==x or z==y:continue
                B.update(z)
            F=F^B
            if len(F)!=d:F^=B;continue
        f=[{j for j,x in enumerate(t) if x in F} for t in tab]
        z=sum(len(f[i]&F) for i in F)
        v=3*link(f,T-F,d)-2*z
        if v<best:best=v;data=(F.copy(),z)
        if v<0:break
        if v<=last or rng.randrange(25)==0:last=v
        else:F^=B
    print(n,di,best,data,flush=True)


def insertion():
    v=sy.Symbol('v')
    A=sy.Matrix(cyclic(5,[1,2]))/2
    B=sy.Matrix(cyclic(5,[2,4]))/2
    R=sy.eye(5)+sy.Matrix(cyclic(5,[1]))/2
    S=sy.Matrix(cyclic(5,[2,3]))/2
    C=A.row_join(S.T).col_join(R.row_join(B))
    assert max(C+C.T)==1 and C*sy.ones(10,1)==4*sy.ones(10,1)
    X=Y=sy.eye(5)/5
    P0=[B]+[R*X*(A*X)**(l-1)*S.T for l in range(1,8)]
    Z=[p*Y for p in P0]
    a=sy.Rational(2,5)
    for q in range(3,9):
        h=q*a-1
        G=0
        d1=d2=0
        cost=sy.zeros(5)
        W=sy.zeros(5,5)
        K=0
        for j in range(3,q+1):
            T=((A*X)**j).trace()
            w=h**(q-j)/fac(q-j)
            W+=w*A*(X*A)**(j-3)
            K+=w*T
            G+=w*(1-v)**j*T/j
            for k in range(1,j+1):
                t=0
                for sep in combinations(range(1,j),k-1):
                    pos=(0,)+sep+(j,)
                    U=sy.eye(5)
                    for l,r in zip(pos,pos[1:]):U=U*Z[r-l-1]
                    t+=U.trace()
                G+=w*v**k*(1-v)**(j-k)*t/k
            U=Z[j-1].trace()
            d1+=w*(U-T)
            d2+=w*((j-1)*(T-2*U)+sum((Z[l]*Z[j-2-l]).trace() for l in range(j-1)))/2
            cost+=w*P0[j-2]
        assert sy.Poly(G,v).nth(1)==d1 and sy.Poly(G,v).nth(2)==d2
        assert (R*X*W*X*S.T*Y).trace()==d1+K
        assert cost==R*X*sum((h**(q-j)*(A*X)**(j-3)/fac(q-j)
                                  for j in range(3,q+1)),sy.zeros(5))*S.T
        for p in range(q+1):
            u=sy.Rational(p,q)
            M=C*sy.diag((1-u)*X,u*Y)
            assert G.subs(v,u)==sum(h**(q-j)*(M**j).trace()/(j*fac(q-j)) for j in range(3,q+1))
        # Finite exact price/cut optimization with a prescribed (positive)
        # price. Translation is the matching primal, even at positive defect.
        H=h**(q-2)/fac(q-2)
        def earn(E,L):return H*len(L)/5-sum(W[i,j] for i in E for j in L)/25
        best=-100
        for E in combinations(range(5),2):
            rest=set(range(5))-set(E)
            L=[j for j in rest if 5*H>sum(W[i,j] for i in E)]
            val=earn(E,L)
            assert val==max(earn(E,L1) for l in range(4) for L1 in combinations(rest,l))
            if val>best:best=val;winning=E,L
        E,L=winning
        assert best>=a*H-K
        assert all(sum((i-j)%5 in L for j in range(5))==len(L) for i in range(5))
        assert all(earn([(i+j)%5 for i in E],[(i+j)%5 for i in L])==best for j in range(5))
        # Exact min-cost internal LP. Symmetrize, sort opposite step pairs,
        # and use the last fee as a constant row price in the dual.
        fee=[cost[i,0] for i in range(5)]
        assert all(cost[i,j]==fee[(i-j)%5] for i,j in product(range(5),repeat=2))
        offers=sorted(min(fee[i],fee[-i]) for i in (1,2))
        lam=offers[-1]
        dual=a*lam-sum(max(0,lam-cost[j,i],lam-cost[i,j]) for i,j in combinations(range(5),2))/25
        assert dual==sum(offers)/5
    # Affine threshold movement. Check product rule in integer-scaled form.
    h,H,c,g=sy.symbols('h H c g')
    for q in range(3,9):
        T,U,V=sy.symbols('T:'+str(q+1)),sy.symbols('U:'+str(q+1)),sy.symbols('V:'+str(q+1))
        def obj(z,T):
            return sum(z**(q-j)*T[j]/(j*sy.factorial(q-j)) for j in range(3,q+1))-z**(q-1)/fac(q)
        D=obj(h,T)
        # Shift only the trace part in the mixed term.
        A1=obj(h,U)+h**(q-1)/fac(q)
        A2=obj(h,V)+h**(q-1)/fac(q)
        p=sy.Poly(obj(h+c*v,[i+v*j+v*v*k for i,j,k in zip(T,U,V)]),v)
        assert sy.expand(p.nth(1)-A1-c*D.diff(h))==0
        assert sy.expand(p.nth(2)-A2-c*A1.diff(h)-c*c*D.diff(h,2)/2)==0
    print('Fredholm interaction polynomials, price dual and internal LP OK')


def uniform_bounds():
    # General scalar identities in the one-return test.
    B,r,q,u=sy.symbols('B r q u',positive=True)
    assert sy.cancel(1/B-(r-1)/(q-B)-(q-r*B)/(B*(q-B)))==0
    assert sy.simplify(sy.diff(sy.log(1+u)-u/(1+u),u)-u/(1+u)**2)==0
    assert sum(Q(1,fac(j)) for j in range(5))>Q(8,3)
    assert sy.cancel(sy.diff((3*q-2*r)**2/q**3,q)+3*(3*q-2*r)*(q-2*r)/q**4)==0
    assert 56*55>=54*57 and Q(14*13,225)>=Q(12,15)
    cases=0
    for m in range(3,15):
        for k in range(m,57):
            z=3*k-2*m
            assert (sum(frac(k,j)*comb(j,m)*2**(m-1)*z**(k-j) for j in range(m,k+1))
                    +comb(k,3)*z**(k-3)>=z**(k-1))
            cases+=1
        _,T=cyc_traces(cyclic(m,[1],1),2*m)
        for j in range(3,2*m+1):
            assert T[j]==sum(Q(comb(j,l)*2**l,2**j*m**(j-1)) for l in range(0,j+1,m))
    print('regular tournament interiors, finite residual cases',cases)
    for d in range(4,44):
        assert Q(2*d,d-1)<=Q(8,3)
        for m in range(d+1,2*d*d+1):
            x=max(Q(m,d),Q(d))
            assert prod(range(m-d+1,m+1))>=d*x*(m-x)**(d-1)
    # Exact support prices from the derivative, on analytic and finite inputs.
    for m in range(3,14):
        t=Q(1,5)
        w=[t**(m-j)/fac(m-j) for j in range(3,m+1)]
        tr=[Q(0)]*len(w)
        for j in range(3,m+1):
            tr[j-3]=t**(m-1)*j/(2*fac(m)*w[j-3])
            K=sum(s*v for s,v in zip(w,tr))
            H=m*((m-1)*t**(m-2)/fac(m)-sum((m-i)*s*v/(i*t) for i,(s,v) in enumerate(zip(w,tr),3)))
            C=100*m**(m+6)
            assert H>=2*m*t**(m-2)/fac(m)
            assert (H+K)/(2*C)<=min(Q(1,4),t/(4*m))
            tr[j-3]=0
        assert ((2*m+2*m*m)*(m+1)+2*m*m+m*(m+1))*m**m<C
    # Pointwise boosted scores and the uniform trace remainder.
    for i in range(17):
        v=Q(i,64)
        for a,s in product([Q(0),Q(1,2)],[Q(0),Q(1)]):
            assert (1-v)*(a+2*v*(1-a))>=a+v*(s-a)-2*v*v*s
        for j in range(3,15):
            for T,c in product((0,1),repeat=2):
                assert ((1-v)**j*T+j*v*(1-v)**(j-1)*(c+2*v)+comb(j,2)*v*v
                        <=T+j*v*(c-T)+j*(j+1)*v*v)
    print('one-return and uniform descent estimates OK')

def extra():
    # Unbalanced ordinary and half-diagonal one-step cycles at every r<=q.
    tests=0
    for q in range(3,17):
        for r in range(3,q+1):
            for diag in (0,1):
                A=cyclic(r,[1],diag)
                for w in ([1]*r,[q+(j%3) for j in range(r)],[j+1 for j in range(r)]):
                    a,T=traces(A,w,q)
                    assert F(q,a,T)>=0
                    tests+=1
    print('pure cycles',tests)
    assert F(4,*cyc_traces(cyclic(4,[1],1),4),True)==-Q(1,512)
    # Shifted cap and the sharp single-time inequalities.
    m=0
    for n in range(1,25):
        for d in range((n+1)//2):
            a,T=cyc_traces(cyclic(n,range(1,d+1),1),10)
            for q in range(3,11):
                b=q*a-1
                if b<=0:continue
                for i in range(1,17):
                    t=i*b/16
                    assert sum(frac(q,j)*T[j]*t**(q-j) for j in range(3,q+1))>=P(q,t,b)
                    m+=1
    print('two-parameter checks',m)
    # Two independent nonuniform link families and two degree-preserving
    # switch searches at the critical quotient. Balance is exact.
    for n in (6,8):
        for k in range(1,4):
            N=n*k
            g=[{j for j in range(N) if (i//k-j//k)%n in (1,n-1)} for i in range(N)]
            if n==6:
                for u in range(1,k+1):
                    f=[v.copy() for v in g]
                    for l,r,s in [(0,5,2),(2,3,0),(3,2,5),(5,0,3)]:
                        for i in range(l*k,l*k+u):
                            f[i]-=set(range(r*k,r*k+u))
                            f[i]|=set(range(s*k,s*k+u))
                    assert cost(f)>=0
            else:
                assert all(edge(g,u)==0 for u in g)
                # The complement has 6k sites in each link.
                assert balanced(g,set(range(N))-g[0],3*k)>=0

if __name__=='__main__':
    audit()
    products()
    circular()
    extra()
    closure_algebra()
    spectrum_and_tournaments()
    sharp_coefficient()
    generating()
    transfer()
    insertion()
    uniform_bounds()
    assert discover(12,10000)==9240
    discover(18,3000)
    runreg(12,4000)
    runreg(18,5000)
    for n in (9,12,15,18):loopreg(n,3500)
    for n in range(12,34,3):
        for di in range(1+int(n%2==0)):search(n,di,57,800)
    obstruction()
    print('PASS')

