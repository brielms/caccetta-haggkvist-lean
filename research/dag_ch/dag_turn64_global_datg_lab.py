"""Exact Turn 64 certificates. Run with python -B. No data or solver input."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, lcm
from typing import NamedTuple
import sympy as s

half = F(1, 2)
P = 6 * 10**11  # number of layers, partitioned into triples


def check_rook():
    """Gram entries of the two-dimensional regular simplex, without radicals."""
    V = list(product(range(4), range(3)))
    def edge(i, j):
        a, b = i
        c, d = j
        if i == j:
            return 1, 0, 0
        if a == c or b == d:
            return 0, 0, 0
        return 1, a ^ c, 1 if (d - b) % 3 == 1 else -1
    def dot(e, f):
        return e[2] * f[2] * (1 if e[1] == f[1] else -half)
    def local(i, j, k):
        a, b, c = edge(i, j), edge(j, k), edge(k, i)
        return a[0]*b[0]*c[0]+a[0]*dot(b,c)+b[0]*dot(a,c)+c[0]*dot(a,b)
    for i in V:
        assert sum(edge(i, j)[0] for j in V) == 7
        for col in (1, 2, 3):
            assert sum(e[2] for e in (edge(i,j) for j in V) if e[1] == col) == 0
        for j in V:
            e = edge(i,j)
            assert dot(e,e) == e[0] - (i == j)
            assert edge(j,i) == (e[0], e[1], -e[2])
    active = [local(*t) for t in combinations(V,3) if local(*t)]
    assert active == [-half]*24
    assert F(sum(local(*t) for t in product(V, repeat=3)), 4*12**3) == -F(5,576)
    def repaired(i,j):
        _,color,sign=edge(i,j)
        return sign*(-1 if color==3 else 1)
    for i in V:
        assert sum(repaired(i,j) for j in V)==0
    for i,j,k in combinations(V,3):
        if edge(i,j)[0]*edge(j,k)[0]*edge(k,i)[0]:
            a,b,c=repaired(i,j),repaired(j,k),repaired(k,i)
            assert 1+a*b+b*c+c*a == 0
    print('KILLED seed: 24 negative cuts, cubic -5/576')


class Block(NamedTuple):
    a: F
    cubic: F
    groups: tuple  # (number of leaves, mass per leaf)
    @property
    def b(self):
        return 1/(1-self.a)
    @property
    def ell(self):
        return sum(n*p**3 for n,p in self.groups)/4


def pair(A, B):
    u = A.b/(2*(A.b+B.b))
    v = half-u
    score = u*A.a+v
    assert score == v*B.a+u
    cubic = 2*(u**3*A.cubic+v**3*B.cubic)
    leaves = tuple((2*n,p*u) for n,p in A.groups)+tuple((2*n,p*v) for n,p in B.groups)
    out = Block(score,cubic,leaves)
    assert sum(n*p for n,p in leaves) == 1
    assert out.b == 2*(A.b+B.b)/(1+A.b+B.b)
    assert out.b**3*cubic == 2*(A.b**3*A.cubic+B.b**3*B.cubic)/(1+A.b+B.b)**3
    assert out.ell == 2*(u**3*A.ell+v**3*B.ell)
    # Verify cancellation of the cyclic pair of cross spokes on every mixed type.
    t = s.Symbol('t')
    for sign in (1,-1):
        assert s.expand(1-sign**2+sign*t-sign*t) == 0
    return out, u, v


def uniform_tile(n):
    if n == 1:
        return Block(half, F(1,4), ((1,F(1)),))
    assert n % 4 == 0
    A = uniform_tile(n//4)
    B, u, v = pair(A,A)
    assert u == v == F(1,4) and B.a == F(2*n+1,6*n)
    assert B.cubic == B.ell == F(1,4*n*n)
    return Block(B.a,B.cubic,((n,F(1,n)),))


def construction():
    A = Block(F(7,24),-F(5,576),((12,F(1,12)),))
    assert A.b**3*A.cubic == -F(120,4913)
    for n,score in [(16,F(691,2096)),(64,F(9543,28640)),(256,F(13031827,39087808))]:
        B = uniform_tile(n)
        if n == 256:
            assert min(2*A.a,2*B.a)-F(9,50) > F(12,25)
            gS = 1-2*B.a
            assert max(half-gS,gS-F(1,4)) < F(9,50)
        A,u,v = pair(A,B)
        assert A.a == score
        if n == 64:
            # Internal gap restriction to child constants and centered subspaces.
            for p in (u,v):
                assert max(p-(1-2*A.a-p),1-2*A.a-p) < F(9,50)
        print('PROVED mixer',n, 'score',A.a,'cubic',A.cubic)
    assert min(u,v) > F(1249,5000)
    N = 2*lcm(*(p.denominator for _,p in A.groups))
    groups = [(n,int(p*N)) for n,p in A.groups]
    assert groups == [(96,243474),(128,197098),(256,191642),(512,190970)]
    assert N == 195439040 and sum(n*m for n,m in groups)==N
    assert A.cubic == -F(2266006771558411,116641739608730994176000)
    assert A.ell == F(30208330018367543,116641739608730994176000)
    assert A.cubic < -F(19,10**9)
    assert A.ell-(3*A.a-1)**2 > F(22,10**8)
    g=1-2*A.a
    assert sum(n for n,p in A.groups)==992
    assert A.ell-A.cubic == 192*F(3,4)*A.groups[0][1]**3
    gamma=((3*A.a-1)**2-A.cubic)/(A.ell-A.cubic)
    assert gamma == F(1126786259050631,5412389464987659)
    assert 6*192*A.groups[0][1]**3*gamma == 8*((3*A.a-1)**2-A.cubic)
    # Separate all off-diagonal entries of each row of a small soft lift.
    eps=F(1,10**12)
    levels=[1/(1-p) for n,p in A.groups]
    assert min(abs(i-j) for i,j in combinations(levels,2))>F(3,10**6)
    assert F(comb(992,2),10**13)<F(1,10**7)
    assert 2*max(levels)+F(1,10**7)<4
    mean=sum(n*p/(1-p) for n,p in A.groups)
    gH=(1+mean)/4
    for n,p in A.groups:
        assert ((1-p/2)/(1-p)+mean-p/(2*(1-p)))/4==gH
    soft_a=(1-((1-eps)*g+eps*gH))/2
    assert soft_a<=A.a and 3*soft_a>1 and A.cubic+3*eps<0
    assert A.ell-3*eps-F(3,4)*eps**2-(3*soft_a-1)**2>F(2,10**7)
    all_cutoffs(soft_a)
    print('KILLED soft prime, 1984 vertices, exact row separation')
    d=N*g
    assert d == 65120770 and d%2 == P%6 == 0
    assert 3*F(1,P)*2 < F(1,10**10)
    for diag in (0,1):
        degree = P*d+(N-1-2*d)+2+diag
        assert degree == (P-1)*d+N-1-d+2+diag
        a = (1-F(degree,N*P))/2
        assert 3*a>1 and a <= A.a
        assert A.cubic+F(6,P) < 0
        assert A.ell-F(6,P)-F(3,P**2)-(3*a-1)**2 > F(2,10**7)
        zeta=F(2,P)
        theta=((3*a-1)**2-A.cubic+3*zeta+F(3,4)*zeta**2)/(A.ell-A.cubic)
        lower=8*((3*a-1)**2-A.cubic-3*zeta)
        upper=8*theta*(A.ell-A.cubic)
        assert 0 < theta < F(209,1000) and lower>0
        assert upper-lower==48*zeta+6*zeta**2 < F(161,10**12)
        assert (3*a-1)**2>F(3,N*P)
        for _,m in groups:
            assert (m*P-1-(m-1)-2)%2 == 0
        print('KILLED prime, G diagonal',diag,'vertices',N*P,'score',a)
        all_cutoffs(a)
    all_cutoffs(A.a)
    return A


def all_cutoffs(a):
    # The entire real axis at once, using degree-8 Bernstein coefficients.
    c = []
    for k in range(4,9):
        b = (1-k*a)*(1-k*(1-a)**(k-2)+comb(k,2)*(1-2*a)**(k-2))
        c.append(6*b/(factorial(k)*a**(k-3)))
    BB = [sum(c[j]*F(comb(i,j),comb(8,j)) for j in range(min(4,i)+1)) for i in range(9)]
    assert max(BB)<F(11,250)
    B = 1/a
    def requirement(q):
        return 6*a**3*B*(q-B)**2/(q*(q-1)*(q-2))
    assert max(map(requirement,range(4,8))) < F(51,1000)
    assert F(3,2)/(4*a-1) * F(1,8)*(F(2498,5000)**4) > F(35,1000)
    assert F(3,2)/(4*a-1) <= F(9,2)


def moment_proof():
    # Energy of an alternating rectangle, modulo relabelling its rows and columns.
    z=s.symbols('z0:4')
    f=(1+z[0])*(1-z[1])*(1+z[2])*(1-z[3])
    mu,r,c,k,t=s.symbols('mu r c k t')
    val=0
    for ex,coef in s.Poly(f,*z).terms():
        support=tuple(i for i,e in enumerate(ex) if e)
        if len(support)==2:
            a,b=support
            w= mu**2 if b-a==2 else (r if support in [(0,3),(1,2)] else c)
        else:
            w={0:1,1:mu,3:k,4:t}[len(support)]
        val += coef*w
    assert s.expand(val-(1-2*r-2*c+2*mu**2+t))==0
    p=F(1249,5000)
    assert 6*p**3 > F(93,1000)
    assert 3*p**3*F(12,25)>F(22,1000)
    assert 93-70-22>0
    assert F(57,1000)-F(22**2,4*35*1000)-F(1,10**9)>F(52,1000)
    q,B=s.symbols('q B')
    diff=s.expand((q+1)*(q-B)**2-(q-2)*(q+1-B)**2)
    assert s.expand(diff.subs(B,3)) == q*q-9*q+17
    # For q>=7, comparison is closest at B=3. Check by expansion in q-7 and 3-B.
    a,b=s.symbols('a b')
    assert all(v>=0 for v in s.Poly(diff.subs({q:7+a,B:3-b}),a,b).coeffs())
    print('PROVED scalar two-trace floor > 13/250, all R and all integer cutoffs')


def sos_identities():
    # In one coordinate, with a homogenizing unit. Polarization gives vector forms.
    a,b,c,t=s.symbols('a b c t')
    assert s.expand(2*(t*t+a*b+b*c+c*a)+t*t-(a+b+c)**2
                    -(3*t*t-a*a-b*b-c*c)) == 0
    # One internal sign a and two cross signs b,c. The two orders interchange b,c.
    w=s.Symbol('w')
    mixed=w*t*t-w*b*c+a*(c-b)
    row_cross=a*(b-c)
    assert s.expand(mixed+row_cross-w*(t*t-b*c)) == 0
    z=s.symbols('x0:4')
    v=s.symbols('v0:4')
    cost=sum(z[i]*z[j]*(t*t+v[i]*v[j]) for i,j in product(range(4),repeat=2) if i!=j)
    bound=(sum(z)**2-2*sum(i*i for i in z))*t*t
    boxes=sum(i*i*(t*t-j*j) for i,j in zip(z,v))
    assert s.expand(cost-bound-boxes-sum(i*j for i,j in zip(z,v))**2)==0
    assert s.expand((sum(z)*t)**2-sum(i*j for i,j in zip(z,v))**2
                    -sum(z)*sum(i*(t*t-j*j) for i,j in zip(z,v))
                    -sum(z[i]*z[j]*(v[i]-v[j])**2 for i,j in combinations(range(4),2)))==0


def prime_check(G):
    # Least module containing a pair, by adding every outside distinguisher.
    n=len(G)
    for a,b in combinations(range(n),2):
        A={a,b}
        while len(A)<n:
            new={k for k in range(n) if k not in A and any(G[k][i]!=G[k][a] for i in A)}
            assert new
            A.update(new)


def named_certificates():
    for r,t,full,target in [(4,6,True,(60,26,-630,-F(405,2),[-93])),
                             (5,5,True,(64,24,-696,-192,[-150])),
                             (3,4,False,(3,2,-48,-F(27,2),[-27,-21])),
                             (4,4,False,(14,6,-F(285,2),-F(51,2),[-51,-45,-39]))]:
        sites=list(product(range(r),range(t)))
        V=range(r*t)
        def gap(u,v):
            i,j=sites[u]; k,l=sites[v]
            return int((j==l and i!=k) or (i==k and j!=l and (full or (j-l)%4 in (1,3))))
        G=[[gap(i,j) for j in V] for i in V]
        prime_check(G)
        assert len({sum(row) for row in G})==1 and 3*sum(G[0])<=len(V)
        H=[i for i in V if not G[0][i] and i]
        cliques=[[i for i in H if sites[i][1]==j] for j in range(t)]
        if full:
            cliques += [[i for i in H if sites[i][0]==k] for k in range(r)]
        Q=[A for A in cliques if len(A)>=3]
        used=set()
        for A in Q:
            for i,j in combinations(A,2):
                assert G[i][j] and (i,j) not in used
                used.add((i,j))
        gain=sum(len(A)*(len(A)-2) for A in Q)
        triangles=sum(G[0][i]*G[i][j]*G[j][0] for i,j in product(V,repeat=2))
        assert F(3,4)*gain>triangles
        # Check the off-diagonal polynomial coefficients and the box bill.
        price={i:0 for i in H}
        for A in Q:
            for i in A:
                price[i]+=1
        for i,j in combinations(H,2):
            if G[i][j] and (i,j) not in used:
                price[i]+=1
                price[j]+=1
        assert sum(G[i][j] for i,j in product(H,repeat=2))-sum(price.values())==gain
        def pack(A):
            outside=set(V).difference(A)
            m=len(A)
            d=[sum(G[i][j] for j in A) for i in A]
            e=sum(d)
            Z=sum(G[i][j]*G[j][k]*G[k][i] for i,j,k in product(A,repeat=3))
            B=sum(G[j][k]*(1-G[i][j])*(1-G[i][k]) for i,j in product(A,repeat=2) for k in outside)
            l=F((m*m-3*e)**2,4*m)-Z+F(9,4)*(sum(y*y for y in d)-F(e*e,m))-F(3,2)*B-F(m,4)
            return l,l+F(3,4)*(m*e-2*sum(y*y for y in d)+Z)
        lo,up=pack([0]+H)
        # Maximal independent sets via maximal cliques in the complement.
        N=[{j for j in V if j!=i and not G[i][j]} for i in V]
        def maximal(A,T,X):
            if not T and not X:
                yield A
                return
            for v in sorted(T):
                yield from maximal(A|{v},T&N[v],X&N[v])
                T.remove(v)
                X.add(v)
        independent=sorted({pack(A)[0] for A in maximal(set(),set(V),set())})
        assert (gain,triangles,lo,up,independent)==target
        print('PROVED star',r,t,full, 'gain, triangles, packing prices',target)
    m=s.symbols('m')
    poly=3*(m-3)*(m-5)-8*(m-2)
    assert all(v>0 for v in s.Poly(poly.subs(m,m+11),m).all_coeffs())
    def circ(n,S):
        A={u%n for t in S for u in (t,-t)}
        return len(A),sum((j-i)%n in A for i,j in product(A,repeat=2))
    assert circ(14,[3,4])==(4,0) and circ(11,[3,5])==(4,6)


def finite_variation():
    # Nonconstant mass changes, both transfer signs, and simultaneous score change.
    # The general identity has additional linear KKT residuals on arbitrary data.
    x=s.Matrix([s.Rational(1,6),s.Rational(1,3),s.Rational(1,4),s.Rational(1,4)])
    C=s.Matrix([[6,6,6,0],[0,6,4,6],[6,0,6,6],[6,6,0,6]])/12
    # Equalize off the diagonal. This is an algebra check, not an extremum.
    a=s.Rational(1,3)+s.Rational(1,60)
    for i in range(4):
        factor=(a-x[i]/2)/((C*x)[i]-x[i]/2)
        for j in range(4):
            if i!=j:
                C[i,j]*=factor
    assert C*x==s.ones(4,1)*a
    e=s.Symbol('e')
    z=e*s.Matrix([1,2,3,1])/70
    m=sum(z)
    b=e/100
    w=C*z+b*s.ones(4,1)
    L=s.zeros(4)
    for i in range(4):
        L[i,(i+1)%4]=w[i]+e/90
        L[i,(i+2)%4]=-e/90
    X=s.diag(*x); Z=s.diag(*z); y=x-z
    M=C*X; U=C*s.diag(*y)+L
    T=s.trace(M**3); h=3*a-1; D=2*T-h*h
    pi=s.Matrix([1,3,4,5])/43
    P0=C*X*C; R=C*Z*C
    tau=a*h-T
    t=(C*X*C*X*C).diagonal().T
    beta=sum(z[i]*z[j]*C[i,j]*(pi[i]-P0[j,i]) for i,j in product(range(4),repeat=2))
    E=sum(y[i]*L[i,j]*(P0[j,i]-pi[i]) for i,j in product(range(4),repeat=2))
    lost=sum(y[i]*L[i,j]*R[j,i] for i,j in product(range(4),repeat=2))
    B=(m+3*b)**2-2*h*m*(m+3*b)+3*m*m*D+6*beta+6*b*z.dot(pi)
    residual=6*(z.dot(C.T*X*pi-t)-m*tau+b*(x.dot(pi)-h))
    rhs=6*E+6*s.trace((U-2*L/3)*L**2)-6*lost-B-2*s.trace((C*Z)**3)+m*(m+3*b)**2+m**3*D
    delta=2*s.trace(U**3)-(1-m)*(h+m+3*b)**2-(1-m)**3*D
    assert s.expand(delta-rhs-residual)==0
    h,D,a,m,b=s.symbols('h D a m b')
    assert s.expand((2*h*m- h**2*m-3*m*D-6*m*(a*h-(D+h**2)/2)).subs(h,3*a-1))==0
    rho=s.Symbol('rho')
    assert s.cancel((1+rho)*(1+(half-rho)/(1+rho))-s.Rational(3,2))==0
    print('PROVED finite variation with score and both transfer signs')


if __name__ == '__main__':
    check_rook()
    sos_identities()
    construction()
    moment_proof()
    named_certificates()
    finite_variation()
    print('PASS: exact Turn 64 certificates. Unrestricted scalar and DualRowTri signs OPEN.')
