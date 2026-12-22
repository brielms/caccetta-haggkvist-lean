"""Turn 65. Standalone rational and symbolic certificates. Run with python -B."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import sympy as s

H = F(1, 2)


def composition():
    b,c=s.symbols('b c')
    u,v=b/(2*(b+c)),c/(2*(b+c))
    h,k=2-3/b,2-3/c
    assert s.cancel(u*(1-1/b)+v-v*(1-1/c)-u)==0
    r=3*(u*(1-1/b)+v)-1
    assert s.cancel(2*u*u*h+2*v*v*k-r-2*(u-v)**2)==0
    A,B=s.symbols('A B')
    assert s.cancel(2*u**3*A*A+2*v**3*B*B-(2*u*u*A+2*v*v*B)**2-4*u*v*(u*A-v*B)**2)==0
    a,d,e,f,g=s.symbols('a d e f g')
    assert s.expand((a+d+e)**2+2*f**2-a*a-d*d-e*e-2*(f*f+a*d+d*e+e*a))==0
    # Three zero-cut pair sums are orthogonal for unit vectors.
    l,m,n=s.symbols('l m n')
    assert s.expand((2+2*l)+(2+2*m)+(2+2*n)-4-2*(1+l+m+n))==0
    print("PROVED composition identities and local norm identity")


def pentagon():
    # Perfect matching colors on {infinity} union Z/5. Infinity is index 5.
    def color(i,j):
        return min(i,j) if 5 in (i,j) else (3*(i+j))%5
    def skew(i,j):
        return 1 if (j-i)%5 in (1,2) else -1
    for i in range(6):
        assert sorted(color(i,j) for j in range(6) if j!=i)==list(range(5))
    for i in range(5):
        assert sum(skew(i,j) for j in range(5) if i!=j)==0
    gram=(5*s.eye(5)-s.ones(5))/4
    assert gram**2==s.Rational(5,4)*gram and gram.rank()==4
    assert 2+sum(gram[i,j] for i,j in combinations(range(5),2))==-H
    # All signed triangle tests on arbitrary palette coordinates, repeats included.
    def dot(e,f):
        return e[1]*f[1]*(1 if e[0]==f[0] else -F(1,4))
    def bracket(x,y,z):
        return 1+dot(x,y)+dot(y,z)+dot(z,x)
    palette=list(product(range(5),[-1,1]))
    assert min(bracket(*t) for t in product(palette,repeat=3))==0
    V=list(product(range(6),range(5)))
    def edge(p,q,scalar):
        i,j=p; k,l=q
        if p==q:
            return 1,(0,0)
        if i==k or j==l:
            return 0,(0,0)
        col=color(i,k)
        sign=skew(j,l)
        if scalar:
            return 1,(0,sign*(1 if col<3 else -1))
        return 1,(col,sign)
    for scalar,target in [(False,F(181,3600)),(True,F(193,3600))]:
        E={(i,j):edge(i,j,scalar) for i,j in product(V,repeat=2)}
        total=0
        for i in V:
            assert sum(E[i,j][0] for j in V)==21
            for c in range(5):
                assert sum(E[i,j][1][1] for j in V if E[i,j][1][0]==c)==0
        for i,j,k in product(V,repeat=3):
            (a,A),(b,B),(c,C)=E[i,j],E[j,k],E[k,i]
            if a*b*c:
                value=bracket(A,B,C)
                assert value>=0
                total+=value
        assert total/(4*F(30)**3)==target
        assert (target-F(1,400))*900==43+3*scalar
    print("PROVED pentagonal objective separation: vector 181/3600, scalar 193/3600")


def local_bill():
    # Order statistics of the four absolute deviations (one is zero).
    x,y,z,r,t=s.symbols('x y z r t')
    assert s.expand(x+(y-x)+(z-x)-(x+y+z-2*x))==0
    assert s.expand(2*(1-x*y)-(x-y)**2-(1-x*x)-(1-y*y))==0
    assert s.expand((x-r)**2+2*r*x-r*r-x*x)==0
    # The outside pivot of a two-inside triple has residual -W, even for soft W.
    assert s.expand(x+(1-x-1))==0
    assert [1-k+2*int(k==3) for k in range(4)]==[1,0,-1,0]
    # Polynomial for the T(m) star gain.
    p=3*(t-3)*(t-5)-8*(t-2)
    assert all(k>0 for k in s.Poly(p.subs(t,t+11),t).all_coeffs())
    for a,b,rook,gain,tri in [(4,6,True,60,26),(5,5,True,64,24),
                              (3,4,False,3,2),(4,4,False,14,6)]:
        V=list(product(range(a),range(b)))
        def gap(p,q):
            i,j=p; k,l=q
            return (j==l and i!=k) or (i==k and j!=l and (rook or (j-l)%4 in (1,3)))
        H0={i for i in V if i!=V[0] and not gap(V[0],i)}
        Q=[{p for p in H0 if p[1]==j} for j in range(b)]
        if rook:
            Q += [{p for p in H0 if p[0]==i} for i in range(a)]
        Q=[q for q in Q if len(q)>2]
        for q in Q:
            i,j=sorted(q)[:2]
            assert q=={k for k in H0 if (k==i or gap(k,i)) and (k==j or gap(k,j))}
        assert sum(len(q)*(len(q)-2) for q in Q)==gain
        assert sum(gap(V[0],i)*gap(i,j)*gap(j,V[0]) for i,j in product(V,repeat=2))==tri
        assert F(3,4)*gain>tri
    print("PROVED common-star dictionary on the four products and T(m)")


def rook(i,j):
    return i!=j and (i//3==j//3 or i%3==j%3)


def gap42(i,j):
    a,u=i; b,v=j
    if a!=b:
        return (a-b)%4==2
    if a==0:
        return rook(u,v)
    return (u-v)%10 in (4,5,6)


def small_inhomogeneous():
    p=[F(k,141957) for k in [35022,37185,34385,35365]]
    x={(i,j):p[i]/n for i,n in enumerate([12,10,10,10]) for j in range(n)}
    V=list(x)
    d={i:sum(x[j] for j in V if gap42(i,j)) for i in V}
    g=sum(x[i]*d[i] for i in V)
    var=sum(x[i]*(d[i]-g)**2 for i in V)
    assert (1-g)/2==F(189599,567828)
    dist={(i,j):sum(x[k] for k in V if gap42(i,k)!=gap42(j,k)) for i,j in product(V,repeat=2)}
    def bucket(i,j):
        if gap42(i,j) or i==j:
            return 0
        if dist[i,j]>H:
            return 1
        return 2 if i[0]==0 else 0
    for i,j in product(V,repeat=2):
        if not gap42(i,j):
            assert (bucket(i,j)==1)==(i[0]!=j[0])
            assert (d[i]-d[j])*(bucket(i,j)!=1)==0
    def R(i,j,k):
        return int(bucket(i,j)!=0 and bucket(i,j)==bucket(i,k))
    paid=0; ncuts=0
    for i,j,k in product(V,repeat=3):
        a,b,c=1-gap42(i,j),1-gap42(j,k),1-gap42(k,i)
        theta=a*b*c*min(R(i,j,k),R(j,i,k),R(k,i,j))
        if theta:
            assert i[0]==j[0]==k[0]==0
            ncuts+=1
        residual=a*c*(1-b-R(i,j,k))+theta
        paid+=x[i]*x[j]*x[k]*(a*b*c-theta-3*abs(residual))
    diag=sum(w**3 for w in x.values())
    assert ncuts==6*24 and paid==diag
    assert paid/4-((1-3*g)/2)**2==F(135666294247,953562543864831)
    assert paid/4-((1-3*g)/2)**2-F(3,4)*var==F(141661444619,1907125087729662)
    # The 12-site example. Gap adjacency is between opposite cells only.
    p=[F(9,25),F(7,50)]*2
    g=sum(p[i]*p[(i+2)%4] for i in range(4))
    assert (1-g)/2==F(877,2500)
    assert all(not ((i-j)%4==(j-k)%4==(k-i)%4==2) for i,j,k in product(range(4),repeat=3))
    print("PROVED G42 exact 24 cuts and the inhomogeneous 12-site case")


def large_annuli():
    # Gap rows as integer bitsets. Only the two child structures are used here.
    # Leaf tag: (population, route, local index). The route stops on a rook or leaf.
    def labels(level,depth,path=()):
        if level==0:
            return [(0,path,k) for k in range(12)]
        if depth==0:
            return [(level,path,0)]
        return [item for j in range(4) for item in labels(level,depth-1,path+(j,))]
    def build(level,path=()):
        if level==0:
            return labels(0,0,path)
        return [item for j in range(4) for item in
                (build(level-1,path+(j,)) if j%2==0 else labels(level,level+1,path+(j,)))]
    V=build(3)
    w=[243474,197098,191642,190970]
    N=195439040
    assert len(V)==992 and sum(w[i] for i,_,_ in V)==N
    def gap(p,q):
        for a,b in zip(p[1],q[1]):
            if a!=b:
                return (a-b)%4==2
        return p[0]==0 and rook(p[2],q[2])
    rows=[sum(1<<j for j,q in enumerate(V) if gap(p,q)) for p in V]
    masks=[sum(1<<j for j,q in enumerate(V) if q[0]==k) for k in range(4)]
    def weight(bits):
        return sum(n*(bits&m).bit_count() for n,m in zip(w,masks))
    d=65120770
    assert set(map(weight,rows))=={d}
    assert len(set(rows))==len(rows)
    # At a fixed pivot the positive active distances are disjoint bands.
    # All pairs within a band are one-gap payments or square terms. Check
    # exactly that a gap across bands cannot be missed and count equilateral triples.
    eq=0
    for pop in range(4):  # four vertex orbits
        l=next(i for i,v in enumerate(V) if v[0]==pop)
        bands={}
        spokes=((1<<len(V))-1)^rows[l]^(1<<l)
        for j in range(len(V)):
            if (spokes>>j)&1:
                radius=weight(rows[l]^rows[j])
                assert radius>0
                bands[radius]=bands.get(radius,0)|(1<<j)
        count=0
        for radius,band in bands.items():
            for i in range(len(V)):
                if not (band>>i)&1:
                    continue
                assert not (rows[i]&spokes&~band)
                # Distinct active pairs in each band. Inside a join their
                # difference has smaller support than the pivot radius.
                others=band & ~rows[i] & ~(1<<i)
                while others:
                    bit=others&-others
                    j=bit.bit_length()-1
                    others-=bit
                    distance=weight(rows[i]^rows[j])
                    assert distance<=radius
                    if distance==radius:
                        assert V[i][0]==V[j][0]==pop==0 and V[l][1]==V[i][1]==V[j][1]
                        count+=1
        assert count==(12 if pop==0 else 0)
        eq+=count*masks[pop].bit_count()
    assert eq==192*6
    g=F(d,N)
    ell=sum(F(w[i],N)**3 for i,_,_ in V)/4
    assert ell==F(30208330018367543,116641739608730994176000)
    for eta in (F(1,10**12),F(2,6*10**11)):
        assert 4*eta<F(1,N)
        assert ell-((1-3*g)/2)**2-3*eta>F(2,10**7)
    print("PROVED 992-site distance bands, 192 types and prime-lift margins")


def moment_certificates():
    a,q,B,u,v=s.symbols('a q B u v')
    h=3*a-1
    def b(k):
        return (1-k*a)*(1-k*(1-a)**(k-2)+comb(k,2)*(1-2*a)**(k-2))
    P4=(4*a-1)**3-4*h**3
    P5=(5*a-1)**4-5*(4*a-1)**4+10*h**4
    assert s.expand(P4-b(4)-4*a*h*h)==0
    assert s.expand(P5-b(5)-5*a*P4)==0
    assert s.expand(P4.subs(a,(u+1)/3)*27-(1+12*u+48*u**2-44*u**3))==0
    J=P4/(4*(4*a-1))
    assert s.cancel(J-(6*a-1)**2/20+(7*a-2)*(13*a*a-10*a+2)/(5*(4*a-1)))==0
    assert 10**2 < 4*13*2
    diff=(q+1)*(q-B)**2-(q-2)*(q+1-B)**2
    assert all(x>0 for x in s.Poly(diff.subs({q:u+7,B:3-v}),u,v).coeffs())
    table=[
        [0,0,F(1,9),F(5,9),F(4,9)],
        [F(1,162),F(13,162),F(22,27),F(128,81),F(68,81)],
        [F(1,54),F(77,270),F(101,45),F(379,135),F(359,270)],
        [F(23,567),F(259,405),F(596,135),F(1696,405),F(787,405)]]
    for k in range(4,8):
        t=k*a-1
        poly=h*h*t*t+s.Rational(k-3,4)*t*P4+s.Rational((k-3)*(k-4),20)*P5-6*t**4/(k*(k-1)*(k-2))
        coeff=s.Poly(poly.subs(a,(1+u)/3),u)
        assert [coeff.nth(j) for j in range(5)]==table[k-4]
        assert all(c>=0 for c in table[k-4])
    print("KILLED old two-trace gate. PROVED continuous three-trace replacement.")


def signed_release():
    m,h,P,pi,D,T,r,d=s.symbols('m h P pi D T r d')
    # Common absolute half-score shift in the finite identity.
    b=-m/2
    K=(m+3*b)**2-2*h*m*(m+3*b)+3*m*m*D+3*m*m*(pi-P)+6*b*pi*m
    rhs=K+2*m**3/8-m*(m+3*b)**2-m**3*D-(1-m)**3*D
    assert s.expand(rhs-m*m*(s.Rational(1,4)+h-3*P)-(3*m-1)*D)==0
    t=s.symbols('t')
    assert s.expand(1+2*t**3-3*t*t-(1-t)**2*(1+2*t))==0
    assert s.expand(2*m*m-3*m+1-(1-m)*(1-2*m))==0
    assert F(2,3)**3/4+F(1,25)>(F(1,4)+F(2,25))**2
    assert F(2,3)**3/4>F(1,4)**2
    # Weighted reversals and the diagonal subtractions in both directions.
    x,y,z=s.symbols('x y z',positive=True)
    Q,R=s.symbols('Q R')
    X=s.diag(x,y,z)
    pos=s.Matrix([[0,Q/x,R/x],[0,0,1+Q/y],[0,1+R/z,0]])
    neg=s.Matrix([[0,0,0],[Q/y,0,0],[R/z,0,0]])
    assert neg**2==s.zeros(3)
    assert s.cancel(s.trace(X*(neg*pos+pos*neg))/2-
                    (Q**2*(1/x+1/y)+R**2*(1/x+1/z))/2)==0
    rho=s.symbols('rho')
    assert s.cancel((1+rho)*(1+(H-rho)/(1+rho)))==s.Rational(3,2)
    print("PROVED signed Hall arithmetic and half-score deletion bonus")


def rigid_price_barrier():
    # The prior 16-label KKT obstruction, checked only as a local price system.
    S={1,2,3,5,7,10}
    C=s.Matrix(16,16,lambda i,j: s.Rational(1,2) if i==j else int((j-i)%16 in S))
    a=sum(C[0,:])/16
    p=3*a-1
    P=C**2/16
    assert (2*C).det()%2==1
    assert all(P[j,i]<min(p,P[i,j]) for i,j in product(range(16),repeat=2) if i!=j and C[i,j])
    assert all(P[j,i]>p for i,j in product(range(16),repeat=2) if not C[i,j]+C[j,i])
    assert 2*s.trace((C/16)**3)-p**2==F(12,256)
    assert len(set((C**3).diagonal()))==1
    # Evaluate both sides of (18) directly, including a surplus child.
    # This is a polynomial identity even though the parent here has D>0.
    m=s.Rational(1,16)
    D=2*s.trace((C/16)**3)-p**2
    bill=m*m*(s.Rational(1,4)+p-3*P[0,0])-(1-3*m)*D
    for rate in [(a-m)/(1-2*m),s.Rational(1,2)]:
        child=s.eye(15)/2+rate*(s.ones(15)-s.eye(15))
        L=(child-C[1:,1:])*m
        surplus=child*s.ones(15,1)*m-(a-m/2)*s.ones(15,1)
        assert min(surplus)>=0
        paid=sum(m*L[i-1,j-1]*(P[j,i]-p-m*C[j,0]*C[0,i])
                 for i,j in product(range(1,16),repeat=2))+m*p*sum(surplus)
        quad=s.trace((C[1:,1:]*m+L/3)*L**2)
        assert 6*(paid+quad)-bill==2*s.trace((child*m)**3)-(1-m)*(p-m/2)**2
        plus=L.applyfunc(lambda t:max(t,0))
        minus=plus-L
        old=C[1:,1:]
        close=(2*old+s.ones(15))/3
        caps_pos=(s.ones(15)-old-s.eye(15)/2)*close*m
        caps_neg=(old-s.eye(15)/2)*close*m
        assert quad<=m*s.trace(plus*caps_pos+minus*caps_neg)
    print("BARRIER simultaneous rigid sets, positive defect only")


if __name__=='__main__':
    composition()
    pentagon()
    local_bill()
    small_inhomogeneous()
    large_annuli()
    moment_certificates()
    signed_release()
    rigid_price_barrier()
    print('PASS. Survivor A and the unrestricted scalar conjecture remain OPEN.')

