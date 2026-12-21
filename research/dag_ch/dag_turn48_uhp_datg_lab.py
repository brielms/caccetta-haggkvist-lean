"""Turn 48. Exact certificates and seeded adversarial probes."""
from fractions import Fraction as Q
import sympy as sp


# Section 1. Weighted clipping and spectral constraints.
def spectral48(target):
    from math import isqrt
    def up(x):
        assert x>=0
        scale=10**10
        return Q(isqrt(x.numerator*scale**2//x.denominator)+1,scale)
    R=Q(17,8)
    todo=[(Q(0),Q(1),Q(0),Q(1,4),0)]
    visited=depth=0
    while todo:
        a,b,s,t,j=todo.pop()
        visited+=1
        depth=max(depth,j)
        r2=(1-a*a)/2-2*s
        if r2<0:
            continue
        c=min(up(r2),Q(1,2)+up(2*t))
        l=a**3/4-c*r2
        assert 1+l>0
        A=Q(3,2)-2*s-2*(1+l)/(3*b)
        Z=R**2*(1+12*t+24*c*t-8*l)/27
        if min(A,Z)<0:
            continue
        A=min(A,up(Z))
        low=max(0,8*target-up(Z))
        for _ in range(8):
            if low>A:
                break
            Z=min(Z,R*(A+2*up(t*max(0,Z-low**2)))/3)
            low=max(0,8*target-up(Z))
        if low>A:
            continue
        if j>50:
            raise ValueError((a,b,s,t,A,Z))
        if b-a>8*(t-s):
            mid=(a+b)/2
            todo.extend([(a,mid,s,t,j+1),(mid,b,s,t,j+1)])
        else:
            mid=(s+t)/2
            todo.extend([(a,b,s,mid,j+1),(a,b,mid,t,j+1)])
    return visited,depth


def clipped48():
    def zero(expr):
        assert sp.cancel(expr)==0,expr
    x,w,a,h,j,z,s,b,r,c=sp.symbols('x w a h j z s b r c')
    d=x+sp.S.Half
    t=sp.S.Half+3*x/8
    R=sp.Rational(17,8)
    coef=9*d*(1-d)-d*(6*(1-t)*(1-d)-(1-t)**2)+2*(1-d)*t
    zero(coef-R+3*x*x*(301+90*x)/128)
    zero((coef.subs(x,-x))-(9*d*(1-d)-(1-d)*(6*t*d-t*t)+2*d*(1-t)))
    zero(z*z-2*t*z+t*t-(z-t)**2)
    zero(2*(a+h)*((1+w*w)*(a+h)/2-a-w*j)-((a+h)*w-j)**2-(h*h-a*a-j*j))
    zero(1-9*sp.Rational(1,3)+27*(1+4*s)/9-27*z-(1+12*s-27*z))
    zero((1+b**3/4-c*r*r)-3*b*(sp.Rational(3,2)-2*s-a)/2-
         (3*b/2)*(a-sp.Rational(3,2)+2*s+2*(1+b**3/4-c*r*r)/(3*b)))
    zero((1-3*w)**2-9*w**2+6*w-1)
    def bracket(d,u,v):
        return 9*d*(1-d)*v-((1-d)*max(0,3*d*v-u)**2/v if v else 0)
    for i in range(41):
        d=Q(i,40)
        for u in map(Q,range(8)):
            for v in map(Q,range(8)):
                assert 0<=bracket(d,u,v)
                assert bracket(d,u,v)+bracket(1-d,v,u)<=min(Q(17,8),9*d*(1-d))*(u+v)
    assert bracket(Q(1,2),Q(1),Q(1))==Q(17,8)

    # Exact identity on a nonuniform equalizer. Only the identity uses
    # this control, which is legal but has e < 0.
    T=[i for i,l in enumerate([2,3,4,2,5]) for _ in range(l)]
    n=len(T)
    I,one=sp.eye(n),sp.ones(n,1)
    A=sp.Matrix([[int((j-i)%5==1) for j in T] for i in T])
    F=one*one.T-I-A-A.T
    p=(I+3*A).inv()*one
    P=sum(p)
    delta=(1-P)*(1+3*P)
    assert min(p)>0 and delta<0 and p.dot(p+3*F*p)-1==-delta
    w=sp.Matrix([1+(7*i)%11 for i in range(n)])
    w/=sum(w)
    lhs=rhs=loss=0
    for i in range(n):
        z=I[:,i]-w
        a=p[i]/(1-w[i])
        x=p-a*z
        r=one-3*A*x
        assert min(x)==x[i]==0 and r==p+3*a*A*z
        clipped=sum(max(y,0)**2 for j,y in enumerate(r) if j!=i)+3*x.dot(F*x)-1
        neg=sum(min(y,0)**2 for y in r)
        predicted=a*a*sum((1-A[j,i])*max(0,3*y-p[j]/a)**2 for j,y in enumerate(A*w))
        assert neg==predicted
        loss+=neg
        lhs+=w[i]/a*(clipped+max(0,r[i])**2+neg+delta)
        rhs+=w[i]*a*(9*(A*z).dot(A*z)+3*z.dot(F*z))
    assert lhs==rhs and loss>0


def insertion48():
    # A rational control below the critical degree, testing the moment,
    # cut, flow, split and gain steps of (48.2)-(48.4).
    R=sp.Rational
    W=sp.zeros(4)
    for i in (0,1):
        for j in (2,3):
            W[i,j]=R(5 if i+j in (2,4) else 3,8)
            W[j,i]=1-W[i,j]
    old=sp.ones(4,1)/4
    assert W*old==old
    V=sp.Matrix([[1,1],[R(1,4),R(1,4)]])
    M=V*V.T/4
    rho=V.T*sp.Matrix([2,0])
    assert M*sp.Matrix([2,0])==V[:,0] and V*rho/4==V[:,0]
    t=R(1,16)
    r=sp.Matrix([1-2*t,1-2*t,1,1])
    D=W[:,0]-W[:,:2]*rho/4
    demand=-t*r.multiply_elementwise(D)
    assert sum(demand)==0 and D[0]==D[1]==0
    J=W.applyfunc(lambda a:a*(1-a))
    T=sp.zeros(4)
    for j in (2,3):
        for i in (0,1):
            T[j,i]=2*demand[j]
            T[i,j]=-T[j,i]
    assert T==-T.T and T*old==demand
    for mask in range(1,15):
        X=[i for i in range(4) if mask>>i&1]
        cut=sum(J[i,j] for i in X for j in range(4) if j not in X)/16
        assert cut>=abs(sum(demand[i] for i in X))/4
        assert cut>=R(15,256)*min(len(X),4-len(X))/4
    for u in (sp.Matrix([5,1,2,4]),sp.Matrix([0,-1,-2,0])):
        assert (u.dot(demand)/4<=sum(J[i,j]*abs(u[i]-u[j]) for i in range(4)
                                      for j in range(4))/32)
    K=sp.zeros(7)
    for i in range(4):
        for j in range(4):
            correction=T[i,j]/(r[i]*r[j])
            assert abs(correction)<=J[i,j]
            K[i,j]=W[i,j]+correction
    beta=R(1,4)
    for j in (2,3):
        K[4,j]=K[5,j]=int(j==2)
        K[6,j]=(W[0,j]-beta*K[4,j])/(1-beta)
        for i in (4,5,6):
            K[j,i]=1-K[i,j]
    p=sp.Matrix(list(r/4)+[t*beta/2,t*beta/2,t*(1-beta)])
    assert sum(p)==1 and min(K)>=0 and K*p==sp.ones(7,1)/4
    K[4,5]=1
    assert max(K+K.T)==1 and min(K*p)==R(1,4) and p.dot(K*p)==R(1,4)+p[4]*p[5]
    assert sp.trace(K**3)==0
    # The low-capacity exterior correction is expressed per old unit mass.
    t,d,g,w,r=sp.symbols('t d g w r')
    correction=-t*d*w/(g*r)
    assert sp.cancel(correction*r*g/w+t*d)==0


def sorting48():
    from itertools import product
    # Local rational alphabet for the two-tag operation. Verify all
    # predecessor-successor paths, including equal outside positions.
    alphabet=[(Q(0),Q(0))]+[(Q(i,8),Q(8-i,8)) for i in range(9)]
    def pair(a,b):
        x,u=a
        y,v=b
        high,low=max(x,y),min(x,y)
        upper,lower=max(u,v),min(u,v)
        cap=min(high,upper) if min(x,y,u,v)>0 else 0
        return high,low,upper,lower,cap
    def move(a,b,r):
        high,low,upper,lower,cap=pair(a,b)
        t=r*cap
        return ((high-t,lower+t),(low+t,upper-t))
    for a,b in product(alphabet,repeat=2):
        for r in (Q(0),Q(1,3),Q(1)):
            C,D=move(a,b,r)
            assert all(0<=min(T) and sum(T)<=1 for T in (C,D))
            assert all(C[i]+D[i]==a[i]+b[i] for i in (0,1))
            if (not sum(a) and min(b)>0) or (not sum(b) and min(a)>0):
                assert 0<sum(C)<1 and 0<sum(D)<1
            for u,v in product(alphabet,repeat=2):
                E,F=move(u,v,r)
                if C[1]*E[0]+D[1]*F[0]:
                    assert a[1]*u[0]+b[1]*v[0]>0
    # A positive mismatch and a gap-double conflict. The original two
    # rows and both repaired rows have the same outgoing mass.
    a=[alphabet[i] for i in [0,6,5,4,7,5]]
    b=[alphabet[i] for i in [3,5,4,5,6,5]]
    assert sum(x for x,_ in a)==sum(x for x,_ in b)
    d=sum(abs(x[0]-y[0]) for x,y in zip(a,b))/2
    c=sum(pair(x,y)[-1] for x,y in zip(a,b))
    assert 0<d<c
    out=list(zip(*(move(x,y,d/c) for x,y in zip(a,b))))
    assert all(sum(x for x,_ in tag)==sum(x for x,_ in a) for tag in out)
    assert all(0<sum(tag[0])<1 for tag in out)


def mixed48():
    from random import Random
    from math import comb,prod
    rng=Random(4816)
    best=Q(0)
    def count(X,Y,Z):
        return sum(((-x-y)%n) in Z for x in X for y in Y)
    for trial in range(192):
        n=3*rng.randrange(17,65)
        steps={1,n-1}
        order=list(range(2,n-1))
        rng.shuffle(order)
        for x in order:
            ext=steps|{x}
            if all((-x-y)%n not in ext for y in ext):
                steps=ext
        rev={-x%n for x in steps}
        S,L=steps-rev,steps&rev
        assert L and not S&L and 0 not in steps
        assert sum(count(X,Y,Z) for X,Y,Z in ((S,S,S),(S,S,L),(S,L,L),(L,L,L)))==0
        mean=Q(2*len(S)+len(L),2*n)
        assert mean==Q(len(steps|rev),2*n)
        assert mean< Q(1,3)
        best=max(best,mean)
    # Coefficient functional in the circle proof.
    p=101
    A=rng.sample(range(1,34),21)
    r=len(A)
    C=set(rng.sample(range(p),2*r-2))
    weights={a:pow(prod(a-b for b in A if b!=a),-1,p) for a in A}
    for i in range(r):
        assert sum(weights[a]*a**i for a in A)%p==int(i==r-1)
    val=sum(weights[a]*weights[b]*prod(a+b-c for c in C) for a in A for b in A)
    assert val%p==comb(2*r-2,r-1)%p!=0
    assert Q(3,4)>3*Q(1,10)
    return best

def erasure48():
    def zero(expr):
        assert sp.cancel(expr)==0,expr
    q,n,z,d,r,t,H,v=sp.symbols('q n z d r t H v')
    h=q-2
    E=(n+z)*(q-z)**2/q+q*(n-2)*(n-1-2*(n+z)/q)/h-n**2
    zero(E.subs({q:5,z:1})-(118-17*n)/15)
    E0=E.subs(z,0)
    zero(E0-((q-1)*(q-4)*n+2*q)/h)
    zero(n+q*n*(n-1-2*n/q)/h-(n+1)**2+2*(q-1)*n/h+1)
    # Off the erased row the column sum of A*u is n*t/q - (A*u)_i.
    # Half the derivative is (n-2)z - n*t + q*(A*u)_i.
    zero((n-1)*z+q*n/q-q*(n*t/q-v)-(n+z)-((n-2)*z-n*t+q*v))
    zero(-2*q**2*n/q**2+2*q*(n-2-2*n/q)/h+4*q/h)
    zero(E0-q**2-4*q/h-(((q-1)*(q-4)*n-2*q)/h-q**2))
    pos=sp.Poly(sp.expand((((q-1)*(q-4)*n-2*q)-q**2*h).subs(n,q**3).subs(q,5+r)),r)
    assert min(pos.all_coeffs())>0
    zero(4-sp.Rational(8,3)*(1-r/n)**2-(sp.Rational(4,3)+16*r/(3*n)-8*r*r/(3*n**2)))
    assert 4*5<5**2 and Q(4,3)**2/2==Q(8,9)<1
    zero(v*v-7*v/n-v*(v-7/n))

    # A non-inregular control tests the exact projected quadratic.
    n=15
    q=5
    d=3
    A=sp.zeros(n)
    for i in range(n):
        for j in (1,2,3):
            A[i,(i+j)%n]=1
    A[0,1],A[0,4]=0,1
    one=sp.ones(n,1)
    F=one*one.T-sp.eye(n)-A-A.T
    V=A.T*one
    C=one.row_join(V).row_join(sp.eye(n)[:,4])
    P=sp.eye(n)-C*(C.T*C).inv()*C.T
    assert P*P==P==P.T and P*C==sp.zeros(n,3)
    B=q*q*A.T*A+sp.Rational(q,q-2)*F
    b=n+1
    def ordinary(x):
        y=b*one-q*A*x
        return y.dot(y)+sp.Rational(q,q-2)*x.dot(F*x)-b*b
    delta=sp.Rational(8*n,3)+1
    assert ordinary(one)==-delta and A*one==d*one
    squares=trace=0
    for i in range(n):
        col=P[:,i]
        step=max(col)
        assert step>=P[i,i]>=0
        if not step:
            assert col==sp.zeros(n,1)
            continue
        x=one-col/step
        assert min(x)==0
        cost=col.dot(B*col)
        assert ordinary(x)==-delta+cost/step**2
        squares+=step**2
        trace+=cost
    assert trace==sp.trace(B*P) and squares*n>=sp.trace(P)**2
    assert trace==q*q*sum(a*a for a in A*P)+sp.Rational(q,q-2)*sp.trace(F*P)

    # A genuine regular comparison with the forbidden q-cycle.
    from random import Random
    rng=Random(485)
    n=q**3
    d=q*q
    O=[set() for _ in range(n)]
    I=[set() for _ in range(n)]
    V=range(n)
    for i in V:
        x,y,a=i//d,(i//q)%q,i%q
        for u in range(q):
            for v in range(q):
                j=u*d+v*q+(a+1+x*v-y*u)%q
                O[i].add(j)
                I[j].add(i)
    for i in V:
        assert len(O[i])==len(I[i])==d and i not in O[i] and not O[i]&I[i]
        assert (i//q)*q+(i+1)%q in O[i]
    for G in (O,I):
        assert max(len(G[i]&G[j]) for i in V for j in range(i))==d//q
        # Integer numerators, common denominator 40.
        den=40
        for trial in range(32):
            i=rng.randrange(n)
            u=[0]*n
            for _ in range(rng.randrange(den+1)):
                u[rng.choice([a for a in V if a!=i])]+=1
            w=[a+den*(j!=i) for j,a in enumerate(u)]
            row=[sum(w[j] for j in G[k]) for k in V]
            gap=sum(w)**2-sum(a*a for a in w)-2*sum(v*x for v,x in zip(w,row))
            for z in (-q*den,0,q*den,rng.randint(-q*den,q*den)):
                b=n*den+z
                sq=sum(max(0,b-q*row[k])**2 for k in V if k!=i)
                assert sq>=den**2*q*q*d+2*n*den*z-2*n*den*sum(u)
                excess=(sq-b*b)*(q-2)+q*gap
                assert excess>=den**2*((q-1)*(q-4)*n-2*q-q*q*(q-2))>0


def run_branch():
    clipped48()
    insertion48()
    sorting48()
    erasure48()
    best=mixed48()
    assert best==Q(25,93)
    boxes=spectral48(Q(5,36))
    assert boxes==(1293,20)
    print("Branch 1. Spectral boxes and depth",boxes,"sampled mixed maximum",best)


# Section 2. A rational primal/dual simplex and the two different selector obstructions.
def cap48_simplex(A,b,c):
    n,m=len(c),len(b)
    T=[[Q(v) for v in row]+[Q(i==j) for j in range(m)]+[Q(rhs)] for i,(row,rhs) in enumerate(zip(A,b))]
    T.append([Q(-a) for a in c]+[Q(0)]*(m+1))
    base=list(range(n,n+m))
    while True:
        col=next((i for i,v in enumerate(T[-1][:-1]) if v<0),None)
        if col is None:
            x=[Q(0)]*(n+m)
            for i,j in enumerate(base):
                x[j]=T[i][-1]
            d=T[-1][n:-1]
            v=T[-1][-1]
            assert min(x)>=0 and min(d)>=0
            assert all(sum(z*u for z,u in zip(a,x))<=r for a,r in zip(A,b))
            assert all(sum(A[i][k]*d[i] for i in range(m))>=c[k] for k in range(n))
            assert sum(a*z for a,z in zip(c,x))==v==sum(z*r for z,r in zip(d,b))
            return v,x[:n],d
        row=min((i for i in range(m) if T[i][col]>0),key=lambda i:(T[i][-1]/T[i][col],base[i]))
        base[row]=col
        T[row]=[v/T[row][col] for v in T[row]]
        for i in range(m+1):
            if i==row: continue
            r=T[i][col]
            if r:T[i]=[a-r*b for a,b in zip(T[i],T[row])]


def cap48_joint(O,D,T):
    n=len(O);V=range(n)
    F=[set(V)-{i}-O[i]-{j for j in V if i in O[j]} for i in V]
    # variables y,d,tau,L where Y≤1, maximize L on A(y+d)+y+tau>=L, F(y+d)<=3(A^Ty-tau)
    A=[[-(k in O[i])-(k==i) for k in V]+[-(k in O[i]) for k in V]+[-(k==i) for k in V]+[1] for i in V]
    A+=[[int(k in F[i])-3*(i in O[k]) for k in V]+[int(k in F[i]) for k in V]+[3*(k==i) for k in V]+[0] for i in V]
    A+=[[int(k==n+i) for k in range(3*n+1)] for i in V if i not in D]
    A+=[[int(k==2*n+i) for k in range(3*n+1)] for i in V if i not in T]
    val,X,price=cap48_simplex(A+[[1]*n+[0]*(2*n+1)],[0]*len(A)+[1],[0]*(3*n)+[1])
    y,z,t=X[:n],X[n:2*n],X[2*n:3*n]
    u,v=price[:n],price[n:2*n]
    assert sum(y)==sum(u)==1
    for i in V:
        a=sum(u[j] for j in V if i in O[j])-sum(v[j] for j in F[i])
        assert a+u[i]+3*sum(v[j] for j in O[i])<=val
        assert i not in D or a<=0
        assert i not in T or u[i]<=3*v[i]
        assert i in D or not z[i]
        assert i in T or not t[i]
    return val,y,z,t


def cap48_prices(O,theta):
    n=len(O)
    V=range(n)
    E=sorted((i,j) for i in V for j in O[i] if not O[i]&O[j])
    F=[set(V)-{i}-O[i]-{j for j in V if i in O[j]} for i in V]
    A=[[-3*(i in O[k])-(j==k)+theta*(k in F[i]-O[j]) for k in V]
       +[3*(i==k)-(j==k) for k in V]+[1] for i,j in E]
    val,X,price=cap48_simplex(A+[[1]*n+[0]*(n+1)],[0]*len(A)+[1],[0]*(2*n)+[1])
    y,t=X[:n],X[n:2*n]
    f=price[:-1]
    p=[sum(x for x,(i,j) in zip(f,E) if i==k) for k in V]
    h=[sum(x for x,(i,j) in zip(f,E) if j==k) for k in V]
    v=[sum(x for x,(i,j) in zip(f,E) if k in F[i]-O[j]) for k in V]
    assert sum(y)==sum(f)==1
    assert all(h[k]<=3*p[k] and 3*sum(p[j] for j in O[k])+h[k]-theta*v[k]<=val for k in V)
    def margin(r):
        return min(3*(sum(r[k] for k in V if i in O[k])-t[i])+r[j]+t[j]-
                   theta*sum(r[k] for k in F[i]-O[j]) for i,j in E)-sum(r)
    assert margin(y)==val-1
    return val,y,t,f,margin([a+Q(1,1000) for a in y])


def cap48_cliques(O):
    from itertools import combinations
    return [s for s in combinations(range(len(O)),4)
            if all(i in O[j] or j in O[i] for i,j in combinations(s,2))]


def cap48_strong(O):
    for i in range(len(O)):
        if not O[i]:
            return False
        X={i}
        while True:
            Y=X|set().union(*(O[u] for u in X))
            if X==Y:
                break
            X=Y
        if len(X)!=len(O):
            return False
    return True


def cap48_validate(O):
    assert cap48_strong(O)
    for i,T in enumerate(O):
        assert i not in T
        for j in T:
            assert i not in O[j] and all(i not in O[k] for k in O[j])
        while T:
            R={i for i in T if O[i]&T}
            assert R!=T
            T=R


def cap48_search(O,seen):
    # Delete an arc hitting the first forced four-clique, stopping at a strict witness.
    key=tuple(tuple(sorted(T)) for T in O)
    if key in seen or not cap48_strong(O):
        return
    seen.add(key)
    C=cap48_cliques(O)
    if not C:
        if cap48_prices(O,0)[0]>1:
            return O
        return
    for i in C[0]:
        for j in sorted(O[i]&set(C[0])):
            B=[X.copy() for X in O]
            B[i].remove(j)
            good=cap48_search(B,seen)
            if good:
                return good


def cap48_restrictions(O):
    n=len(O)
    strong=0
    split=[]
    for mask in range(1,1<<n):
        U=[i for i in range(n) if (mask>>i)&1]
        B=[{j for j,y in enumerate(U) if y in O[x]} for x in U]
        if not cap48_strong(B):
            continue
        V=set(range(len(B)))
        strong+=1
        val,y,z,t=cap48_joint(B,V,V)
        if val<=1:
            continue
        i=U.index(1)
        s=cap48_joint(B,V-{i},V)[0]
        r=cap48_joint(B,V,V-{i})[0]
        assert max(s,r)<=1 and z[i]*t[i]>0
        split.append((mask,val,s,r))
    return strong,split


def cap48_algebra():
    h,q,g,r,s,a,b,L,T,P,U,V,x,z,t,u,v=sp.symbols("h q g r s a b L T P U V x z t u v")
    m=q*(q-2)
    k=q-1
    assert sp.expand(m*(a+k*b)-(k**2*U+V)-k*(U+V)-
                     q*((q-2)*(a+k*b)-k*U-V))==0
    assert sp.expand(g-r-s-(q-2)*r-(g-k*r-s))==0
    assert sp.expand(g-r-s-(q-2)*s-(g-r-k*s))==0
    assert sp.expand(g-3-(q-2)-(g-q-1))==0
    assert sp.expand((m-q).subs(q,x+4)-(x+4)*(x+1))==0
    # (P4) to (P5), and (P6) to (P7), per matrix entry.
    i,j,edge,gap,theta,y,f=sp.symbols("i j edge gap theta y f")
    assert sp.expand(f*(3*(edge*y-i*t)+j*y+j*t-theta*gap*y)
                     -f*((3*edge+j-theta*gap)*y+(j-3*i)*t))==0
    # a=A_ij, b=A_ji, gap=F_ij, j is the identity indicator.
    Qc=u*a-v*gap
    assert sp.expand(u*(a*(y+z)+j*(y+t))+v*(3*b*y-gap*(y+z)-3*j*t)
                     -((Qc+u*j+3*v*b)*y+Qc*z+j*(u-3*v)*t))==0
    # A shortest directed cycle and arbitrary contacts obeying the spacing rule.
    from random import Random
    rng=Random(4802)
    for _ in range(64):
        cutoff=rng.randrange(3,25)
        length=rng.randrange(cutoff+1,12*cutoff)
        number=rng.randrange(1,length//(cutoff-1)+1)
        sites=list(range(0,number*(cutoff-1),cutoff-1))
        assert all(min((i-j)%length,(j-i)%length)>=cutoff-1
                   for i in sites for j in sites if i!=j)
        R=sum(rng.randrange(2) for _ in sites)
        S=number-R
        assert (cutoff-2)*max(R,S)<=length-number
        assert (cutoff-2)<=length-3


def cap48_prime_family(base):
    from itertools import combinations
    for r in (0,17):
        G=[T.copy() for T in base]
        X={5}|set(range(8,8+2*r,2))
        Z={6}|set(range(9,8+2*r,2))
        G[4]|=X
        G[5]|=Z
        for i in sorted(X-{5}):
            G.extend([{1,2,3,i+1},{1,3,7}])
        cap48_validate(G)
        assert not cap48_cliques(G)
        V=set(range(len(G)))
        for i,j in combinations(V,2):
            C={i,j}
            while C!=V:
                more={a for a in V-C if any((a in G[k],k in G[a])!=(a in G[i],i in G[a]) for k in C)}
                assert more
                C|=more
        y=[Q(a,14) for a in (0,0,0,0,3,3,0,4)]+[Q(0)]*(2*r)
        t=[Q(a,14) for a in (0,6,3,6,0,0,0,0)]+[Q(0)]*(2*r)
        for j in Z:
            y[j]=Q(4,14*len(Z))
        H=[{j for j in G[i] if not G[i]&G[j]} for i in V]
        assert H[4]=={2} and all(H[i]=={3} for i in X) and all(H[i]=={1,3} for i in Z)
        for k in V:
            y[k]+=Q(1,56*len(V))
        assert min(y)>0 and sum(y)==Q(57,56)
        assert all(3*(sum(y[k] for k in V if i in G[k])-t[i])+y[j]+t[j]
                   >=sum(y)+Q(3,56) for i in V for j in H[i])


def run_cap():
    cap48_algebra()
    O=[{1,4},{2},{3},{0},{1,2,5},{1,2,3,6},{0,1,3,7},{0,1,3,4}]
    G=cap48_search(O,set())
    assert G==[{4},{2},{3},{0},{2,5},{1,2,3,6},{1,3,7},{0,1,3,4}],G
    cap48_validate(O)
    cap48_validate(G)
    cap48_prime_family(G)
    assert not cap48_cliques(G)
    v,y,t,f,r=cap48_prices(G,0)
    assert v==Q(15,14) and r==Q(59,875)
    assert [14*a for a in y]==[0,0,0,0,3,3,4,4]
    assert [14*a for a in t]==[0,6,3,6,0,0,0,0]
    assert [126*a for a in f]==[6,0,7,18,21,27,0,20,0,27]
    assert cap48_prices(G,1)[0]==Q(912,1039)
    v,y,t,f,r=cap48_prices(O,1)
    assert v==Q(82,81) and r==Q(119,16200)
    assert [162*a for a in y]==[56,0,0,0,47,32,27,0]
    assert [162*a for a in t]==[0,115,23,23,0,0,0,0]
    assert [243*a for a in f]==[7,28,25,21,47,38,27,50]
    V=set(range(8))
    assert cap48_joint(G,V,V)[0]==Q(1233,1693)
    w,y1,z,t1=cap48_joint(O,V,V)
    assert (w,y1,t1)==(v,y,t)
    assert [162*a for a in z]==[85,61,49,141,0,0,0,0]
    assert cap48_restrictions(G)==(12,[])
    assert cap48_restrictions(O)==(15,[
        (127,Q(82,81),Q(15,16),Q(69,82)),
        (255,Q(82,81),Q(187,208),Q(43,59))])
    print("Two caps | strict selector witnesses, complementary LPs on 27 strong restrictions, 64 cycle-price controls")


# Section 3. Two generations of the selector and a prime obstruction.
def relay48_prime(h=9):
    n=15*h
    y=14*h
    apex=2*n
    V=range(2*n+1)
    C=set(range(n,2*n))
    P=[{(u+h*s)%n for s in (1,2,4,8)} for u in range(n)]
    O=[p.copy() for p in P]+[set() for _ in C]+[C.copy()]
    for u in range(n):
        O[u].add(n+u)
    O[y].add(apex)
    groups=[]
    for u in range(n):
        block=u%h
        choices={}
        for b in range(h):
            if (b-block)%h in (1,h-1):
                continue
            pool=P[u] if b==block else {b+h*s for s in (14,13,11,7)}
            opts=[a for a in pool if y not in P[a] and
                  (not groups or groups[-1].get(b)!=a) and
                  (u<n-1 or groups[0].get(b)!=a)]
            assert opts
            choices[b]=min(opts)
        groups.append(choices)
        O[n+u]={n+(u+1)%n}|set().union(*(P[a] for a in choices.values()))
    I=[{u for u in V if i in O[u]} for i in V]
    N=[O[i]|I[i] for i in V]
    def reach(i,S):
        R={i}
        stack=[i]
        while stack:
            z=(O[stack.pop()]&S)-R
            R.update(z)
            stack.extend(z)
        return R
    for i in V:
        assert i not in N[i] and not I[i]&O[i]
        assert reach(i,set(V))==set(V)
        for j in O[i]:
            assert O[j]&O[i] and not O[j]&I[i]
            for k in O[i]&N[j]:
                assert not O[i]&N[j]&N[k]
    F=set(V)-{apex}-N[apex]
    assert all(O[u]&(C|I[apex]) for u in F)
    assert not set.intersection(*(O[i] for i in C))
    assert all(6*len(O[i]&set(range(h)))>3*h for i in C)
    assert all(reach(i,C)==C for i in C)
    for u in range(n):
        G=groups[u]
        assert not set(G.values())&set(groups[(u+1)%n].values())
        for a in G.values():
            assert all(reach(i,O[n+u])==P[a] for i in P[a])
        assert len(reach(n+(u+1)%n,O[n+u]))>1
    # Local packing on an old neighborhood or a contained old cycle.
    # A single safe old component suffices at the apex.
    for i in V:
        if i==apex:
            T={v for v in range(n) if v%h==1}
        elif i<n:
            T=P[i]
        else:
            T=P[groups[i-n][i%h]]
        assert T<=(O[i] if i!=apex else F)
        assert all(2*(int(v in T)+3*len(I[v]&T))<=3*len(T) for v in V)
        if i==apex:
            assert all(O[u]<=F|C for u in T)
    # Close every pair under external distinguishers.
    out=[sum(1<<j for j in a) for a in O]
    inc=[sum(1<<j for j in a) for a in I]
    full=(1<<len(V))-1
    for i in V:
        diff=[(out[i]^out[j])|(inc[i]^inc[j]) for j in V]
        for j in range(i+1,len(V)):
            seen=(1<<i)|(1<<j)
            todo=1<<j
            while todo and seen!=full:
                t=todo&-todo
                add=diff[t.bit_length()-1]&~seen
                seen|=add
                todo=(todo^t)|add
            assert seen==full
    return len(V)

def relay48_algebra():
    def zero(x):
        assert sp.cancel(x)==0,x
    a=sp.Rational(5,18)
    lam=sp.Rational(54,59)
    assert a==3*(1-lam)/lam and lam>sp.Rational(9,10)
    assert (3+2)/sp.Integer(5)>sp.Rational(1,2)+a/3
    p,x,z,c,m,f,U,H,w,t,E,D,G,R,J,K=sp.symbols("p x z c m f U H w t E D G R J K")
    tau=p/2+a*x
    mcap=3*(U+z+lam*c-x)/2-p/2
    raw=m+f/2-p/2+H-3*U-3*c-a*z
    zero(raw.subs({m:mcap,H:tau})-((sp.Rational(3,2)-a)*z-p/2-f)
         +3*(U-f)/2+(3-3*lam/2)*c+(sp.Rational(3,2)-a)*x)
    zero((sp.Rational(3,2)-a)*z*w-w**2/4-
         ((sp.Rational(3,2)-a)*z)**2+(w/2-(sp.Rational(3,2)-a)*z)**2)
    zero(m-p/2+(1-2*m/p)*tau-3*c-a*z-(a*(x-z)-2*a*x*m/p-3*c))
    zero((1-p)**2/2+a*z*p-(p-1+a*z)**2/2-(a*z-a*a*z*z/2))
    # In a unit fiber the pair sum is (1-D)/2.
    # D in this check denotes the sum of squared individual masses.
    head=sp.symbols("head")
    zero((1-D)/2-D/2+H-3*U-a*z-((1-head)**2/2+a*z*head)
         -(H-D+head-3*U-a*z-head*(head/2+a*z)))
    zero(3*(z/lam+c-z)-(a*z+3*c))
    first=E-D/2-a*z*w-5*(J+K)/2
    second=E/3-5*D/6+(1-a)*z*w-3*J/2-5*K/2
    zero(first-second-(2*E/3+D/3-z*w-J))
    sub={E:G+w*t-R,D:w*w-2*G-J+R}
    zero(first.subs(sub)-(w*t-w*w/2-a*z*w+2*G-6*R)+2*(J-R)+5*(K-R)/2)
    zero(second.subs(sub)-(w*t/3-5*w*w/6+(1-a)*z*w+2*G-13*R/3)
         +2*(J-R)/3+5*(K-R)/2)
    zero(w*(1-w)-w*w/2+(2-6*(1-w)/w)*w*w/4+w*(1-w)/2)
    zero((1-a*z)**2/6-w*(1-w)+w*w/2+a*z*w-3*(w-(1-a*z)/3)**2/2)
    u=sp.Rational(1,3)+(1-a)*z
    zero(3*u*u/14-(w*(1-w)/3-5*w*w/6+(1-a)*w*z)-7*(w-3*u/7)**2/6)
    B=a*z-(a*z)**2/2
    z0=sp.Rational(60,331)
    zero((B-(sp.Rational(3,2)-a)**2*z**2).subs(z,z0))
    gap=3*u*u/14-B
    assert sp.diff(gap,z,2)>0
    assert gap.subs(z,z0)==-sp.Rational(40037,13804686)
    assert gap.subs(z,1/(4*a))==-sp.Rational(97,8400)
    assert 4*Q(3,4)**2<3
    # Row-only obstruction. The singleton comparisons 1 -> 3/2 -> 2 cap
    # F_1(2)-F_1(1) at 7/4. Two unit children require at least two.
    assert Q(3,2)*Q(1,2)+2*Q(1,2)==Q(7,4)<2
    zero(p*(p-x)-(p*p-x*x)/2-(p-x)**2/2)
    y=sp.Rational(7,5)
    rate=sp.Rational(510,547)
    zero(2*(y-1-x)+sp.S.Half-y*(y-1+x)-sp.Rational(37,50)+17*x/5)
    zero(sp.Rational(37,50)-17*3*(1-rate)/(5*rate))
    j0,r0=sp.symbols("j0 r0",integer=True,positive=True)
    zero(sp.summation(j0/r0**2,(j0,1,r0-1))-(1-1/r0)/2)
    assert Q(54,59)>Q(9,10) and Q(54,59)<Q(510,547)
    # Convex mixture in (R26) and discrete step uniqueness.
    zero((1-t)*(p-1+3*f)+t*(2*p-2+3*(f+m))-((1+t)*(p-1)+3*(f+t*m)))
    S=(1,2,4,8)
    assert len({(i-j)%15 for i in S for j in S if i!=j})==12
    assert max(sum((i+j)%15==v for i in S for j in S) for v in range(15))==2


def run_relay():
    relay48_algebra()
    n=relay48_prime()
    assert n==271
    print("Relay. Two-generation bounds 54/59, row relaxation and prime of order",n)


# Section 4. Exact continuum exclusion at both cutoffs.
def dense48_envelope(B):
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
                    penalty=Q(2,5)*max(0,B-((A-ta) if kind==1 else (V-tv))/2-9*T/2)**2
                elif C>0:
                    penalty=max(Q(2,5)*max(0,B-9*T/2)**2,max(0,3*(ta+tv-2*T+2*C)/2)**2)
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

def dense48_four(B):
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
        if 8*(v+c)>B+A and 7*T<1+c: continue
        g=lambda x: 9*x*x-max(0,9*x-B)**2
        z=min(C,T-f)
        E=g(A)+g(V)+g(C)+9*T*z-9+B*B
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

def dense48_algebra():
    def zero(x):
        assert sp.cancel(x)==0,x
    a,v,c,x,y,b,f,p,u,P,T,C,m,R,M,g,z,q,D,l,d,h,e,j=sp.symbols(
        "a v c x y b f p u P T C m R M g z q D l d h e j")
    # Aggregate forms of (D9) and (D15). Y and U are total residual
    # and total slack. The summed identity holds at every finite order.
    n,Y,U,xx,xy,yy,xs=sp.symbols("n Y U xx xy yy xs")
    zero((n*b+Y-U)-(1+b+d*(1+b+m*Y))-
         ((n-1-d)*b-(1+m*Y)*d-(1-Y)-U))
    zero((1+b+d*(1+b+m*Y))/d-(b+(1+m))-(1+b)/d-m*(Y-1))
    zero((q-1)**2-1-q*(q-2))
    # F[x]=m*(Y-yy) and x^T A x=(1+b)-xy+xs.
    zero((1+b)**2-xx-2*(1+b-xy+xs)-m*(Y-yy)
         -((1+m)*yy-(xx-2*xy+yy)-1-m*Y+b*b-2*xs))
    # Source packing, gap recursion and leader deletion.
    zero(9*P-2-p+1-p-P-g-(8*P-1-2*p-g))
    zero((8*P-1-2*p-u+P/3).subs(u,sp.Rational(3,22))-
         sp.Rational(25,3)*(P-sp.Rational(3,22)-6*p/25))
    zero((1-x)**2-1+2*x*P+p**2-(x*x+p**2-2*x*(1-P)))
    zero((T-f)/(1+sp.Rational(6,25))-25*(T-f)/31)
    zero((2+a-T)/8+(2+1-T-a-T)/8-T-(5-11*T)/8)
    zero((2-a-v)/3-T-(1-2*T)/3-(1-T-a-v)/3)
    zero(2*(P*(T-P)+(P**2-z)/2-P*f-e*z)
         -(P*(2*(T-f)-P)-(1+2*e)*z))
    cost=P*(2*(T-f)-P)/(1+2*e)+(T-P)**2
    zero((1+2*e)*sp.diff(cost,P)+2*f+4*e*(T-P))
    zero(sp.diff(cost,T)-2*P/(1+2*e)-2*(T-P))
    zero(sp.diff(c*c+(T-c-R)*(T-c),c,2)-4)
    # Reverse CH on the surviving predecessor layer. y is x_i, a is p_i.
    zero(3*(g+z+(b+a-y-z-(x+3*p))/3-(b+p-h-x))
         -2*(x-3*p+z+3*h/2-(b+(y-a)/2-3*g/2)))
    zero(sp.integrate(R-M-3*h/2,(h,0,2*(R-M)/3))-(R-M)**2/3)
    zero(M*M+2*(R-M)**2/3-2*R**2/5-(5*M-2*R)**2/15)
    zero((b-a-v+2*T-2*C-(x+3*p)/3-(b+p-x))*3
         -2*(x-3*p-3*(a+v-2*T+2*C)/2))
    for k in (2,3):
        zero(sp.diff(k*k*p*p-(k*k*p-b)**2,p)-2*k*k*(b-(k*k-1)*p))
    assert 1+4/Q(67,40)==Q(227,67)<Q(17,5)
    assert 1+9/Q(18,7)==Q(9,2)
    assert (1-Q(18,7)/8)/8>Q(2,31)
    assert (1-Q(67,40)/3)/3>Q(3,22)
    assert 2-3*Q(5,11)>Q(67,40)/3
    # Variable-mass sorting.
    zero((D+z+h)**2+D**2-(D+z)**2-(D+h)**2-2*z*h)
    alpha=sp.Rational(12,37)
    zero(2*alpha*(b-M)-2*(alpha*b-M+D*e)-2*((1-alpha)*M-D*e))
    zero(3*(2*D+1)-(6*D+3))
    assert 1-alpha/4>2*alpha and 1-alpha>sp.Rational(1,6)
    assert 6*alpha/5+alpha<1 and 6*alpha/5/6==alpha/5<alpha/4
    assert Q(24,37)+Q(1,6)==Q(181,222)
    assert Q(181,222)**2<Q(2,3)
    for bound,ceil in ((Q(227,67),17),(Q(9,2),20)):
        assert 6+Q(37,12)*bound<ceil
    # Cycles allowing arbitrarily many additional internal exits.
    zero(l*(D-e)-(l-M-h)/4+(M+h)+R-
         (5*(M+h)/4-l*M/4-l*e+R)-l*(D-(1-M)/4))
    zero(2*d-5*h/4-d/4-(d-h)-(3*d-h)/4)
    zero(e+(d-h)/4+(5*h/4-5*e+d/4)/3-(d/3+h/6-2*e/3))
    zero((d-h-x)/2+3*(e+x+v)/2+u-v-
         ((d-h)/2+x+3*(e+u)/2)+(u-v)/2)
    zero(d-h/4-(d-h)/2-5*h/8-R/2-
         (d/2-3*h/8-R/2))
    zero(d/2-3*h/8-R/2-(d-h)/4-(2*d-h-4*R)/8)
    zero(l*(1-d)/3-(l-4*P)/3+R-((4*P-l*d)/3+R))
    assert max(5*Q(1,20)+18*Q(1,120),Q(1,6))+3*Q(1,6)+3*Q(1,40)<1
    zero(1-5*M-5*e-6*e+h-e-3*((4*h-l*d)/3+R)-6*e-
         (1-5*M-18*e-3*h-3*R+l*d))



def dense48_records():
    # Seeded rational transport controls. The two coordinates of each
    # record are predecessor and successor masks on disjoint exterior sets.
    from random import Random
    rng=Random(4804)
    changes=frozen=0
    for trial in range(24):
        d=6
        h=6*d+9
        masses=[rng.randrange(2,21) for _ in range(h)]
        lam=sorted(masses,reverse=True)[6*d+2]
        take=[min(x,lam) for x in masses]
        M=sum(take)
        assert (6*d+3)*lam<=M
        assert sum(x>lam for x in masses)<=6*d+2
        # Each of 17 external suppliers initially hits at most d columns.
        V=range(17)
        succ=range(6)
        sizes=[rng.randrange(3,12) for _ in succ]
        maxmiss=14
        cols=[0]*h
        for j in V:
            for i in rng.sample(range(h),d):
                cols[i]|=1<<j
        records={}
        miss=lambda k:sum(sizes[i] for i in succ if not k>>i&1)
        for j in range(h):
            mask=63^(1<<rng.randrange(6))
            a=cols[j],mask
            records[a]=records.get(a,0)+take[j]
        def stats():
            incoming=[sum(w for (i,o),w in records.items() if i>>j&1) for j in V]
            outgoing=[sum(w for (i,o),w in records.items() if o>>j&1) for j in succ]
            paths={(j,k) for (i,o),w in records.items() if w for j in V for k in succ
                   if i>>j&1 and o>>k&1}
            return incoming,outgoing,paths
        old=stats()
        assert max(old[0])<=d*lam
        while True:
            ready=[a for a,w in records.items() if w and miss(a[1])<=maxmiss]
            pair=next(((a,b) for a in ready for b in ready
                       if a[0]&~b[0] and b[0]&~a[0]),None)
            if not pair: break
            a,b=pair
            u,v=min(records[a],records[b]),(a[0]&b[0],a[1]|b[1])
            z=(a[0]|b[0],a[1]&b[1])
            gain=sum(x[0].bit_count()**2 for x in (v,z))-sum(x[0].bit_count()**2 for x in (a,b))
            assert gain==2*(a[0]&~b[0]).bit_count()*(b[0]&~a[0]).bit_count()>0
            assert max(miss(v[1]),miss(z[1]))<=2*maxmiss
            records[a]-=u
            records[b]-=u
            for r in (v,z): records[r]=records.get(r,0)+u
            changes+=1
        state=stats()
        assert state[:2]==old[:2] and state[2]<=old[2]
        frozen_mass=sum(w for (i,o),w in records.items() if miss(o)>maxmiss)
        frozen+=frozen_mass
        assert frozen_mass*maxmiss<=sum(w*miss(o) for (i,o),w in records.items())
        assert sum(w for (i,o),w in records.items() if i and miss(o)<=maxmiss)<=d*lam
        # Compress the surviving columns while retaining total mass,
        # exterior gap cost and the exact prescribed incoming totals.
        rows=[(i,o) for (i,o),w in records.items() if w and (i or miss(o)>maxmiss)]
        payload=sp.Matrix([records[k] for k in rows])
        A=sp.Matrix([[1,miss(o)+17-i.bit_count(),*((i>>j)&1 for j in range(3))]
                     for i,o in rows]).T
        target=A*payload
        while len(rows)>A.rows:
            z=A.nullspace()[0]
            payload-=z*min(y/x for x,y in zip(z,payload) if x>0)
            assert min(payload)==0 and A*payload==target
            j=list(payload).index(0)
            payload.row_del(j)
            A.col_del(j)
            rows.pop(j)
        assert A*payload==target
    assert changes==2443 and frozen==1384
    return changes,frozen


def run_dense():
    print('Variable-mass sorting trials',dense48_records())
    dense48_algebra()
    a=dense48_envelope(Q(67,40))
    v=dense48_four(Q(18,7))
    assert a==(979,17,Q(-98047,15003648000)),a
    assert v==(197,14,Q(-9,50176)),v
    print("Dense envelopes and rigidity",a,v)


if __name__=="__main__":
    run_branch()
    run_cap()
    run_relay()
    run_dense()
    print("All Turn 48 exact checks passed.")
