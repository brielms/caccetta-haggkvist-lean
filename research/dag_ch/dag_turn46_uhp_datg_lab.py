"""Turn 46. Standalone rational and polynomial verification, with seeded searches."""
from fractions import Fraction as Q
import sympy as sp


# Section 1. Equalizers, stratified rounding and deletion controls.
def erasure_algebra():
    q, a, n, d, z, x, r, u = sp.symbols('q a n d z x r u')
    h = q-2
    f = (n+a)/q*(q-a)**2+q/h*(n-2)*(n-1-2*(n+a)/q)-n**2
    assert sp.cancel(f.subs(a,0)-((q-1)*(q-4)*n+2*q)/h)==0
    assert sp.cancel(f.subs({q:4,a:1})+11*(n-3)/4)==0
    degree=(n+a)/q
    for cost in ((q-a)**2,sp.Integer(0)):
        actual=r*cost+q/h*(n*(n-1-2*degree)-2*(n-1-degree-r))-n**2
        avg=degree*cost+q/h*(n-2)*(n-1-2*degree)-n**2
        assert sp.cancel(actual-avg-(r-degree)*(cost+2*q/h))==0
    assert sp.cancel((16+2*q/h).subs(q,4))==20
    assert sp.cancel((q*d)**2*(d/q)**2-d**4)==0
    assert sp.cancel((q*d*(d-d/q)**2).subs(q,4)-9*d**3/4)==0
    assert sp.cancel((2*q*(q*d)/h).subs(q,4)-16*d)==0
    assert sp.cancel(sp.diff(f,a)-(q-a)*(q-2*n-3*a)/q+2*(n-2)/h)==0
    assert sp.expand(d*(4-z)**2+2*(4*d-2)*(2*d-1)-(4*d-z)**2-4-(d-1)*z**2)==0
    assert sp.cancel((q/h)*(q*d-1-2*d-x)-q**2*r+q**2*(r-d/q)+q/h*(1+x))==0
    assert sp.cancel(4*4*d*(16*d**2+4*d)/(256*d**3)-1-1/(4*d))==0
    assert Q(11,4)>Q(8,5)**2 and Q(1,5)<Q(9,20)**2 and Q(21,20)<Q(21,20)**2
    assert sp.expand((1+x)**2-1-2*x-x**2)==0
    assert Q(3,16)<Q(9,32) and Q(1,3)-2*Q(1,3)**2==Q(1,9)
    assert sp.expand((n-2)**2/2+2+2*(n-2)-n**2/2)==0
    assert sp.expand((2*a)*(1-2*a)/2-(a-2*a*a))==0
    assert sp.cancel(u+q/h*(1-1/n-2*a)-1-2*q/h*(1/q-1/(2*n)+h*u/(2*q)-a))==0
    assert sp.expand((r-x)**2-((r-u)**2+2*(r-u)*(u-x)+(u-x)**2))==0
    # Spectral parity. Small squares cost at most 4/3 of the loss,
    # and the large ones have shortfall at most four times the loss.
    assert sp.expand(4*x*x*(1-x*x)-3*x*x-x*x*(1-4*x*x))==0
    assert sp.expand(4*x*x*(1-x*x)-(1-x*x)-(1-x*x)*(4*x*x-1))==0
    assert sp.expand(3*(1-x*x)-2*(1-x**3)-(1-x)**2*(1+2*x))==0
    assert (Q(1,9)**2/Q(1,3))/(Q(1,3)**4)==3
    assert min(abs(2*j-3) for j in range(4))==1


def erasure_matrix(A,q,groups):
    n = A.rows
    one = sp.ones(n,1)
    B = sp.eye(n)+q*A
    F = sp.ones(n)-sp.eye(n)-A-A.T
    p = B.inv()*one
    lam = B.T.inv()*one
    P = sum(p)
    assert min(p)>0 and min(lam)>0 and P==sum(lam)
    nu,xi,mu = p/P,lam/P,one/n
    U = B/q
    C = lambda x: sum((a-b)**2/b for a,b in zip(mu,x))
    err = (mu.T*A*mu)[0]+sp.Rational(1,q*n)-1/(q*P)
    assert err==((mu-xi).T*U*(mu-nu))[0]
    assert (q*P*err)**2<=C(nu)*C(xi)
    V = A.T*one
    scale = sp.Rational(q,q-2)
    gap = (1-P)*(1+scale*P)
    assert p.dot(p)+scale*p.dot(F*p)-1==-gap
    for cell in groups:
        w = sp.Matrix([1/p[i] if i in cell else 0 for i in range(n)])
        w /= sum(w)
        total = 0
        for i in cell:
            z = sp.eye(n)[:,i]-w
            c = p[i]/(1-w[i])
            x,b = p-c*z,1-c*q*V.dot(z)/(n-1)
            assert x[i]==0 and min(x)>=0 and b>=0
            r = b*one-q*A*x
            lost = r[i]**2+sum(min(0,r[j])**2 for j in range(n) if j!=i)
            val = sum(max(0,r[j])**2 for j in range(n) if j!=i)+scale*x.dot(F*x)-b*b
            total += ((val+lost+gap)/c**2 + q*q*V.dot(z)**2/(n-1)
                      - q*q*(A*z).dot(A*z)-scale*z.dot(F*z))/(1-w[i])
        assert total==0
    return C(nu),C(xi)

def erasure_trials():
    sizes = [2,3,4,2,5]
    labels = [i for i,b in enumerate(sizes) for _ in range(b)]
    n = len(labels)
    A = sp.Matrix(n,n,lambda i,j:int((labels[j]-labels[i])%5==1))
    for q in (3,4):
        for M in (A,A.T):
            assert min(erasure_matrix(M,q,[list(range(0,n,2)),list(range(1,n,2))]))>0
    # Controls at n=qd have forbidden q-cycles. Only the legal controls
    # are used for the two-step support inequality.
    for q,d,extra in [(4,5,0),(5,4,0),(4,6,1),(6,3,1)]:
        n = q*d+extra
        A = sp.Matrix(n,n,lambda i,j:int(0<int(j-i)%n<=d))
        F = sp.ones(n)-sp.eye(n)-A-A.T
        C = A.T*A
        W = A*A
        assert sum(w*w for w in W)==sum(c*z for c,z in zip(C,A*A.T))
        assert sum(w*w for w in W)<=sum(w*w for w in C)
        if extra:
            assert not any((A**l).trace() for l in range(1,q+1))
            assert sum(bool(w) for w in W)<=n*(n-1)//2
            assert sum(w*w for w in C)*(n-1)>=2*n*d**4
            continue
        assert (A**q).trace()>0
        scale=sp.Rational(q,q-2)
        R=q*q*d*d+scale*(n-1-2*d)
        one = sp.ones(n,1)
        i=0  # all deletions are translates
        x=one-sp.eye(n)[:,i]
        E=d*q*q+scale*(n-2)*(n-1-2*d)-n*n
        G=scale*F*x-q*q*C[:,i]
        G[i]=0
        v=-G/R
        assert min(x+v)>=0
        r=n*one-q*A*(x+v)
        val=r.dot(r)+scale*(x+v).dot(F*(x+v))-n*n
        assert val==E+2*G.dot(v)+v.dot((q*q*C+scale*F)*v)
        assert val<=E-G.dot(G)/R
        if q==4:
            assert E==4 and val<0
            b=n-sp.Rational(1,n)
            z=b*one-q*A*x
            assert sum(max(0,s)**2 for s in z)+scale*x.dot(F*x)-b*b==4+sp.Rational(d-1,n*n)


def erasure_round(D, tau):
    """Match unit pair capacities to integer tail demands."""
    from itertools import combinations
    V=range(len(D))
    arcs={}
    load=[Q(0) for i in V]
    for i,j in combinations(V,2):
        pair=(i,j)
        opts=[k for k in pair if D[k][i+j-k]>tau]
        if not opts:
            continue
        arcs[pair]=opts
        a=D[i][j] if i in opts else Q(0)
        b=D[j][i] if j in opts else Q(0)
        assert a+b<=1
        load[i]+=a
        load[j]+=b
        load[opts[0]]+=1-a-b
    assigned={}
    def augment(i,seen):
        for edge,allowed in arcs.items():
            if i not in allowed or edge in seen:
                continue
            seen.add(edge)
            if edge not in assigned or augment(assigned[edge],seen):
                assigned[edge]=i
                return True
        return False
    for i in V:
        for _ in range(int(load[i])):
            assert augment(i,set())
    for pair in arcs:
        assigned.setdefault(pair,arcs[pair][0])
        assert assigned[pair] in arcs[pair]
    counts=[list(assigned.values()).count(i) for i in V]
    assert all(counts[i]>=int(load[i]) and
               load[i]>=sum(D[i][j] for j in V if j!=i)-len(V)*tau for i in V)
    return counts


def erasure_sampling():
    from itertools import product
    from random import Random
    rng=Random(4601)
    # Each stratum has two equiprobable labels. Compute the expectation two ways.
    s=6
    labels=range(2*s)
    V=range(s)
    X=[(2*i,2*i+1) for i in V]
    q=3
    D=[[Q(0) for _ in labels] for _ in labels]
    for i in range(s):
        for j in range(s,2*s):
            a=rng.randrange(1,14)
            b=rng.randrange(1,16-a)
            D[i][j],D[j][i]=Q(a,17),Q(b,17)
    tau=Q(2,17)
    sides=[range(s),range(s,2*s)]
    Z=[[sum(D[i][j] for i in U for j in T)/(s*s) for T in sides] for U in sides]
    C=[[Z[i//s][j//s] for j in labels] for i in labels]
    energy=sum((D[i][j]-C[i][j])**2 for i in labels for j in labels)/(2*s)**2
    assert energy==sum(D[i][j]**2-C[i][j]**2 for i in labels for j in labels)/(2*s)**2
    exposed=lambda i,j:max(D[i][j],D[j][i])>tau
    double=lambda i,j:min(D[i][j],D[j][i])>tau
    area=sum(exposed(i,j) for i in labels for j in labels)
    L=sp.Matrix([[int(double(i,j)) for j in labels] for i in labels])
    assert 2*sum(D[i][j]>tau for i in labels for j in labels)==area+sum(L)
    assert (L**4).trace()*(2*s)**4>=sum(L)**4
    paths=L**2
    assert sum(paths)==sum(sum(L.row(i))**2 for i in labels)
    assert all(not paths[i,j] or not exposed(i,j) for i in labels for j in labels)
    assert sum(paths)**2<=((2*s)**2-area)*(L**4).trace()
    assert (L**3).trace()==0 and (L**4).trace()==sum(v*v for v in paths)
    assert (sp.Matrix(D)**3).trace()==0
    mean=edges=Q(0)
    for u in product(*X):
        M=[[D[i][j] for j in u] for i in u]
        counts=erasure_round(M,tau)
        mean+=sum((sum(row)/s-Q(1,q))**2 for row in M)
        edges+=Q(sum(counts),s*s)
        assert sum(counts)==sum(exposed(u[i],u[j]) for i in V for j in range(i))
        assert Q(sum(counts),s*s)<=Q(1,q)-Q(1,2*s)+Q(q-2,2*q)*sum(
            max(0,1-Q(q*k,s))**2 for k in counts)
    bias=var=Q(0)
    for i in V:
        for x in X[i]:
            means=[(D[x][2*j]+D[x][2*j+1])/2 for j in V if j!=i]
            bias+=(sum(means)/s-Q(1,q))**2/2
            var+=sum((D[x][2*j]-D[x][2*j+1])**2 for j in V if j!=i)/(8*s*s)
    assert mean/2**s==bias+var and var<=energy
    assert edges/2**s>=Q(area,2*(2*s)**2)-Q(1,2*s)
    # Additional seeded arbitrary rational orientation demands.
    for _ in range(40):
        n=rng.randrange(7,24)
        M=[[Q(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i):
                a=rng.randrange(18)
                M[i][j],M[j][i]=Q(a,17),Q(rng.randrange(18-a),17)
        erasure_round(M,tau)


def run_erasure():
    erasure_algebra()
    erasure_trials()
    erasure_sampling()
    print("Branch 1 | identities, gradients, 64 stratified draws and 40 rounding trials passed")


# Section 2. Two clipped terms, endpoint systems and sorting.
def cap_bareiss(A, b):
    """Positive leading pivots and an integer augmented elimination."""
    n = len(A)
    R = [a+[z] for a,z in zip(A,b)]
    prev = 1
    for i in range(n):
        p = R[i][i]
        if p <= 0:
            return None
        for j in range(i+1,n):
            for k in range(i+1,n+1):
                R[j][k], r = divmod(R[j][k]*p-R[j][i]*R[i][k],prev)
                assert not r
        prev = p
    w = [0]*n
    for i in reversed(range(n)):
        w[i] = Q(R[i][-1]-sum(R[i][j]*w[j] for j in range(i+1,n)),R[i][i])
    assert [sum(x*y for x,y in zip(a,w)) for a in A] == b
    return w


def cap_endpoint(O, rng, den, stats):
    """All induced supports. A is in units of 1/den."""
    from itertools import product
    V = range(len(O))
    A = [[(den if den==1 else den-rng.randrange(4)) if j in O[i] else 0
          for j in V] for i in V]
    for i in V:
        assert i not in O[i]
        for j in O[i]:
            assert i not in O[j] and all(i not in O[k] for k in O[j])
    F = [[(i!=j)*den-A[i][j]-A[j][i] for j in V] for i in V]
    for mask in range(1,1<<len(V)):
        E = [i for i in V if (mask>>i)&1]
        r = [sum(A[i][j]**2 for i in E) for j in V]
        if any(not r[i] for i in E):
            continue
        G = [[den*F[i][j]+3*sum(A[k][i]*A[k][j] for k in E) for j in V] for i in V]
        if cap_bareiss([[G[i][j] for j in E] for i in E],[0]*len(E)) is None:
            continue
        h = [3*den*sum(A[i][j] for i in E) for j in V]
        other = [j for j in V if j not in E and r[j]]
        for pat in product(*[range(3 if r[j]>den*den else 2) for j in other]):
            S = {i for i,p in zip(other,pat) if p==1}
            T = {i for i,p in zip(other,pat) if p==2}
            U = set(E)|S|T
            if any(not O[i]&U for i in U):
                continue
            L = sorted(U)
            H = [[G[i][j]-3*den*(int(i in T)*A[i][j]+int(j in T)*A[j][i]
                                    +den*int(i==j and i in T)) for j in L] for i in L]
            rhs = [h[i]-3*den**2*(i in T) for i in L]
            stats[0]+=1
            stats[1]+=bool(T)
            z = cap_bareiss(H,rhs)
            if z is None:
                continue
            stats[2]+=1
            if min(z)<=0 or sum(z)<=1:
                continue
            w = dict(zip(L,z))
            a = {i:1-sum(A[i][j]*w[j] for j in L)/den for i in L}
            if (any(a[i]>=0 for i in S) or any(a[i]<=w[i] for i in T)
                    or any(not 0<=a[i]<=w[i] for i in E)):
                continue
            f = sum(max(0,a[i])**2-max(0,a[i]-w[i])**2 for i in L)-1
            f += sum(F[i][j]*w[i]*w[j] for i in L for j in L)/(3*den)
            assert f == len(E)-1-sum(rhs[i]*z[i] for i in range(len(z)))/(3*den**2)
            assert f == sum(min(w[i],max(0,a[i])) for i in L)-1
            assert f>=0
            stats[3]+=1
            stats[4]+=bool(S or T)


def cap_allowed(O, forbid4, acyclic):
    V = range(len(O))
    N = [O[i]|{j for j in V if i in O[j]} for i in V]
    if forbid4:
        for i in V:
            for j in O[i]:
                X = N[i]&N[j]
                if any(O[k]&X for k in X):
                    return False
    if acyclic:
        for X in O:
            a = X.copy()
            while a:
                b = {i for i in a if O[i]&a}
                if b==a:
                    return False
                a = b
    return True


def cap_probe():
    from random import Random
    rng = Random(460202)
    results = []
    for acyclic in (True,False):
        stats = [0]*5
        for rep in range(6):
            # Saturate a directed Hamilton cycle or an apex over a directed square.
            n = 10
            O = [{(i+1)%n} for i in range(n)]
            if not acyclic:
                O[0] |= {1,2,3,4}
                O[4].add(1)
            pairs = [(i,j) for i in range(n) for j in range(n) if i!=j]
            rng.shuffle(pairs)
            for i,j in pairs:
                if (j in O[i] or i in O[j] or any(i in O[k] for k in O[j])):
                    continue
                O[i].add(j)
                if not cap_allowed(O,not acyclic,acyclic):
                    O[i].remove(j)
            assert cap_allowed(O,not acyclic,acyclic)
            assert acyclic == cap_allowed(O,False,True)
            for den in (1,17):
                cap_endpoint(O,rng,den,stats)
        results.append(stats)
    return results

def cap_algebra():
    # Scalar forms of the two LP pairings, degree elimination and packing correction.
    P,H,R,a,V=sp.symbols("P H R a V")
    # P=||p||^2, H=||h||^2, R=p^T h, a=A[p], V=p^T(F-PA)p.
    assert sp.expand(2*(3*a+R-1)+(3*(1-P-2*a-V)+H-1)-
                     (2*(H-P)-(P+H-2*R)-3*V))==0
    d,j,g,M,r,u,v,K,t=sp.symbols("d j g M r u v K t")
    assert sp.expand(g*(j-r+g)-(d-r)*(M*(j-r)-g)-
                     (g*(g+j+d-2*r)-M*(j-r)*(d-r)))==0
    # Sum of the deficits in z and M*d equals gamma times the w-deficit.
    ww,ll=sp.symbols('ww ll')
    assert sp.expand(ww+M*ll+M*(ww-ll)-(1+M)*ww)==0
    assert sp.Rational(2,3)*3/(3*sp.Rational(4,3))==sp.Rational(1,2)
    # g=d+delta, j=d+sigma, M=3(1-delta) on the sink window.
    assert sp.expand(3*(1-u)*d*(d+v)-(d+u)*(3*d+v+u)-
                     (2*d*v-u*(3*d*(d+v)+4*d+v+u)))==0
    # The retained degree deficit is the same in both equalities.
    b,W,S,T,R0=sp.symbols("b W S T R0")
    first=M*d*b-g*W-M*T-R0
    second=M*j*(W-b)-g*(W+M*b)-M*S-(1+M)*R0
    assert sp.expand(second-(1+M)*first-M*((g+j)*W-(g+j+d*(1+M))*b-S+(1+M)*T))==0
    alpha,ell,tail,tau,cl,u=sp.symbols("alpha ell tail tau cl u")
    nu=alpha*cl-1
    assert sp.expand(nu*ell-tail-alpha*S+alpha*tau-
                     (alpha*(cl*ell-S+tau)-ell-tail))==0
    a0,e0,w0,z0=sp.symbols("a0 e0 w0 z0")
    # Eta=uniform+a0, xi=uniform, coefficient rearrangement in the packing test.
    f=(u**2*e0-u*nu*(e0+a0))*ell+(u*(e0+a0)-nu*e0)*tail
    f+=alpha*(u*(e0+a0)-e0)*S+alpha*u*(u*e0-e0-a0)*tau
    assert sp.expand(f+u*a0*(nu*ell-tail-alpha*S+alpha*tau)-
                     e0*((u-nu)*(u*ell+tail)+alpha*(u-1)*(S+u*tau)))==0
    assert sp.expand(2*(2+9*cl)-9*cl-(4+9*cl))==0
    # Flat test direction in T44 (1.5).
    n,c,m,y=sp.symbols("n c m y")
    assert sp.expand(m*(n-S-T)*y**2+2*m*c*T*y-m*c*c*T-
                     (m*n*y**2-m*S*y**2-m*T*(y-c)**2))==0
    assert sp.expand(n*y**2-c*(d+y)**2-
                     ((n-c)*(y-c*d/(n-c))**2-c*n*d**2/(n-c))).cancel()==0


def cap_sort_check():
    from random import Random
    rng = Random(461217)
    reduced = 0
    for _ in range(48):
        # Four cyclic layers. Unrestricted incoming signatures on U, common
        # outgoing core, and a varying extra exterior exit.
        U = set(range(8))
        X,Y,Z = {8,9,10},{11,12},{13,14,15}
        V = U|X|Y|Z
        O = {i:({8,9}|({10} if rng.randrange(2) else set())) for i in U}
        O.update({i:Y for i in X})
        O.update({i:Z for i in Y})
        O.update({i:{j for j in U if rng.randrange(2)} for i in Z})
        w = {i:rng.randrange(1,15) for i in V}
        w[8]=w[9]=9
        b = 16
        def score(A,x,delta):
            return sum(max(0,b-sum(x[j] for j in A[i]))**2-
                       max(0,b-sum(x[j] for j in A[i])-(1-delta)*x[i])**2
                       for i in A)+sum(x[i]*x[j]*(delta if i==j else
                       int(j not in A[i] and i not in A[j])) for i in A for j in A)/Q(3)
        def good(A):
            for i in A:
                assert i not in A[i]
                for j in A[i]:
                    assert i not in A[j] and all(i not in A[k] for k in A[j])
        good(O)
        L = sum(w[i] for i in U)
        B = V-U
        ins = {i:sum(w[j] for j in O[i]&U) for i in B}
        outs = {i:sum(w[j] for j in U if i in O[j]) for i in B}
        P = {i for i in B if sum(w[j] for j in O[i]-U)<b}
        base = sorted({0,L}|{L-ins[i] for i in P})
        columns=[]
        for lo,hi in zip(base,base[1:]):
            def pair(x):
                return ({i for i in B if L-ins[i]<=x},{i for i in B if x<outs[i]})
            def quality(x):
                I,A=pair(x)
                return sum(w[i] for i in I|A)
            x=max(range(lo,hi),key=quality)
            I,A=pair(x)
            assert not I&A and all(any(r in O[i] and j in O[r] for r in U)
                                     for i in I for j in A)
            assert sum(w[i] for i in A)>=b
            columns.append((I,A,hi-lo))
        C=set(range(len(columns)))
        D={r:a|{j for j in C if j>r} for r,(_,a,_) in enumerate(columns)}
        D.update({i:(O[i]-U)|{r for r,(a,_,_) in enumerate(columns) if i in a} for i in B})
        x={r:u for r,(_,_,u) in enumerate(columns)}
        x.update({i:w[i] for i in B})
        good(D)
        assert len(C)<len(U) and sum(x.values())==sum(w.values())
        assert all(sum(x[j] for j in D[i]&C)==ins[i] for i in P)
        assert score(D,x,Q(2,5))<score(O,w,Q(2,5))
        reduced+=len(U)-len(C)
    return reduced



def cap_selector_check():
    from random import Random
    rng=Random(46119)
    for h,extra in [(3,False),(8,False),(13,False),(4,True),(13,True)]:
        vertices=set(range(5*h+2))
        gates=lambda j:{h+2*j,h+2*j+1}
        context=gates(h)
        origins=lambda j:gates(h+1+j)
        O={i:set(range(i+1,h))|gates(i) for i in range(h)}
        for j in range(h):
            for a in gates(j):
                O[a]=gates(j-1) if j else context
            for a in origins(j):
                O[a]={j}|(gates(h-1) if j==0 else set())
        for a in context:
            O[a]=set.union(*(origins(j) for j in range(h)))
        I={j:{i for i in vertices if j in O[i]} for j in vertices}
        good={i:{j for j in O[i] if not (O[i]&O[j] or I[i]&I[j])} for i in vertices}
        if extra:
            for a in origins(h-1):
                O[a]|=gates(h-1)|gates(h-3)
                good[a]=gates(h-3)
            I={j:{i for i in vertices if j in O[i]} for j in vertices}
            assert all(I[h-1]&I[j] for j in O[h-1])
        for j in vertices:
            tails={i for i in vertices if j in good[i]}
            assert all(not (O[i]&O[j] or O[i]&tails) for i in tails)
        assert cap_allowed([O[i] for i in range(len(O))],False,True)
        for i in vertices:
            assert len(I[i])>=2 and good[i] and not I[i]&O[i]
            assert all(not O[j]&I[i] for j in O[i])
            reach=O[i]-good[i]
            while True:
                add={a for b in reach for a in O[b]}-good[i]-reach
                if not add:
                    break
                reach|=add
            assert i not in reach
        p={i:rng.randrange(1,12) for i in vertices}
        z=sum(p.values())
        p={i:Q(a,z) for i,a in p.items()}
        f={(i,j):p[i]/len(good[i]) for i in vertices for j in good[i]}
        w={j:sum(f.get((i,j),0) for i in vertices) for j in vertices}
        Fp={i:sum(p[j] for j in vertices-{i}-O[i]-I[i]) for i in vertices}
        Ap={i:sum(p[j] for j in O[i]) for i in vertices}
        V=sum(p[i]*Fp[i]-w[i]*Ap[i] for i in vertices)
        H=sum(a*a for a in w.values())
        P=sum(a*a for a in p.values())
        assert V>=max(0,H-P)
        t=sum((2*p[i]+w[i])*(3*Ap[i]+w[i]-1) for i in vertices)
        assert t==2*(H-P)-sum((p[i]-w[i])**2 for i in vertices)-3*V<=0
    # Matching primal and dual values of the priced-arc LP on a cyclic
    # orientation. Verify the coefficient pairing for a nonuniform tau too.
    for k in (4,17):
        mass=Q(1,k)
        f={(i,(i+1)%k):mass for i in range(k)}
        p=[sum(v for (i,j),v in f.items() if i==a) for a in range(k)]
        w=[sum(v for (i,j),v in f.items() if j==a) for a in range(k)]
        assert sum(p)==sum(w)==1
        assert all(w[i]<=3*p[i] and 3*p[(i+1)%k]+w[i]==4*mass for i in range(k))
        assert min(3*mass+mass for i,j in f)==4*mass<=1
        tau=[Q(i+1,k*k) for i in range(k)]
        y=[2*t/(k+1)*k for t in tau]
        assert sum(y)==1
        lhs=sum(v*(3*(y[i-1]-tau[i])+y[j]+tau[j]) for (i,j),v in f.items())
        assert lhs==sum((3*p[(i+1)%k]+w[i])*y[i]+(w[i]-3*p[i])*tau[i] for i in range(k))


def run_cap():
    cap_selector_check()
    cap_algebra()
    r = cap_sort_check()
    stats = cap_probe()
    assert r==196
    assert stats==[[103339,76057,1507,639,0],[16563,10340,438,226,0]]
    print("Two caps. Sorted 48 blocks, labels saved",r,". Stationary searches",stats)


# Strike 3. Prime obstruction, residual layers, crossing prices.
def relay_prime():
    # A single explicit obstruction to both row tests and to mixed coverage.
    d = 7
    n = (1 << d) - 1
    apex, y = n, (-9) % n
    C = [n + 1 + j for j in range(d)]
    V = set(range(n + d + 1))
    P = [{(u + (1 << j)) % n for j in range(d)} for u in range(n)]
    W = [P[(-7 * (1 << j)) % n] for j in range(d)]
    O = [T.copy() for T in P] + [set(C)] + [W[j] | {0, C[(j+2) % d]} for j in range(d)]
    O[y].update((apex, C[0]))
    I = [{i for i in V if j in O[i]} for j in V]
    G = [I[i] | O[i] for i in range(len(V))]

    def reach(u, subset):
        seen, todo = {u}, [u]
        while todo:
            more = (O[todo.pop()] & subset) - seen
            seen.update(more)
            todo.extend(more)
        return seen

    def unique_terminal(T, component):
        assert component <= T
        assert all(reach(u, T) == component for u in component)
        assert all(component <= reach(u, T) for u in T - component)

    for i in V:
        assert i not in G[i] and not (I[i] & O[i]) and reach(i, V) == V
        for u in O[i]:
            assert O[u] & O[i] and not (O[u] & I[i])
            for v in G[u] & O[i]:
                assert not (G[u] & G[v] & O[i])
        if i == apex:
            unique_terminal(O[i], set(C))
            assert all(0 in O[u] for u in C) and 3 > Q(3, 2)
            assert not ((O[0] | {0}) & (G[i] | {i}))
            continue
        T = P[i] if i < n else W[i-n-1]
        unique_terminal(O[i], T)
        assert len(T) == d and max(Q(int(v in T) + 3*len(T & I[v]), d)
                                   for v in V) <= Q(3,2)
    assert len({frozenset(t) for t in W}) == d and 16 > d
    assert P[y] & W[0] == {n-5} and 0 not in P[y]
    assert all(P[0] & W[j] == {1 << j} and not (I[0] & W[j]) and
               not (W[j] & W[(j+2)%d]) for j in range(d))
    # Close every pair under exterior distinguishers of either orientation.
    full = (1 << len(V)) - 1
    out = [sum(1 << u for u in row) for row in O]
    inc = [sum(1 << u for u in row) for row in I]
    for i in V:
        dist = [(out[i] ^ out[u]) | (inc[i] ^ inc[u]) for u in V]
        for j in range(i+1, len(V)):
            seen = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and seen != full:
                bit = todo & -todo
                new = dist[bit.bit_length()-1] & ~seen
                todo = (todo ^ bit) | new
                seen |= new
            assert seen == full
    return len(V)


def relay_algebra():
    r, d, eta = Q(6,17), Q(11,34), Q(1,3)
    assert 2*d == 1-r
    kappa = 1/r
    for alpha, lam in [(Q(5,3),Q(51,61)), (Q(3,2),Q(17,20))]:
        a = r*alpha
        assert a == 3*(1-lam)/lam
        assert Q(8,9) > Q(1,2) + (a+d*alpha)/3
        assert eta <= Q(1,2) and 3 > alpha*lam and (a+d*alpha)*lam < 3
        assert kappa*(Q(5,2)-alpha) >= alpha+Q(1,2)
        assert kappa*(alpha/3-d) >= Q(1,2)
    y = Q(37,25)
    h = max((y-r)**2/(2+4*d), (y-r-d)**2/2)
    assert r*y*y/2-h == Q(551,595000)
    assert y*y/2-d*y-(1-r)/(8*r)-h == Q(5693,3570000)
    assert y-d > max((y-r)/(1+2*d), y-r-d)
    assert 1 > 1/(1+2*d)
    # Row identities and the coefficients of the low layer.
    v, Gs, al, u, f, X, c, z, p, m, l, h0 = sp.symbols('v Gs al u f X c z p m l h0')
    rr, dd, ee, kk = map(sp.Rational, (r,d,eta,kappa))
    ll = al+3*(u+c)-m-f/2-ee*X
    mcap = al*(u+1+l*c-z-p/3)
    assert sp.expand((ll-al*z).subs(m,mcap) -
                     ((3-al)*u-f/2-ee*X+(3-al*l)*c+al*p/3)) == 0
    B = ll-rr*al*z-dd*h0
    W0 = p/2+3*(u+c)+rr*al-ee*X-rr*al*z-dd*h0
    assert sp.expand(W0-(p/2+m+f/2+B-(1-rr)*al)) == 0
    assert sp.expand(v*v/2-(1-rr)*al*v+(1-rr)*(al*v-(v*v-Gs)/2)-dd*Gs-rr*v*v/2)==0
    # Gs here is sqrt(2*kappa*G); the remainder is a square.
    bound = Gs**2/(2*kk)+(1-rr)*(al*v/2-al**2/8-al*Gs/2)
    assert sp.expand(bound-dd*al*v+(1-rr)*al**2/(8*rr)-
                     (Gs-kk*(1-rr)*al/2)**2/(2*kk)) == 0
    t, E, dx, eps, delta, Y, H, e, M, zj, zk, zi, dj, pj = sp.symbols(
        't E dx eps delta Y H e M zj zk zi dj pj')
    cap = sp.Rational(1,3)-2*E/5-t+H+X-Y
    head = 3*(cap-t+delta+dx+eps)+4*(e-X)/3
    assert sp.expand(head.subs(E,(1-pj)/3+delta-t) -
                     ((3+2*pj)/5-24*t/5+9*delta/5+3*dx+3*eps+
                      5*X/3+4*e/3+3*(H-Y))) == 0
    aa = sp.Rational(5,3)
    excess = aa*(u+zk-zi-p/3)+f/2-3*(u+M-zj+dj+eps)+4*(X-e)/3
    rhs = zi+4*(M-zj)/5+p/3+f/2+4*(e+u-f-X)/5+9*(dj+eps)/5
    assert sp.expand(excess-aa*(zk+zj-M-rhs)) == 0


def relay_stress():
    # Exact scaled crossing laws from T44 §2.4. Search every cut fiber of
    # the displayed selector, including every nested subset for (R11).
    from itertools import combinations
    O = [{1,2,4,5},{2,3,4,5},{3,6},{4,6},{5,6},{2,6},{7,8},{0,1,8},{0,1}]
    v = [12,12,30,12,24,30,78,3,228]
    V = set(range(9))
    cut = V-{3,8}
    I = [{i for i in V if j in O[i]} for j in range(9)]
    F = [V-O[i]-I[i]-{i} for i in range(9)]
    T = [s & cut for s in O]
    E = [s-cut for s in O]
    sigma = {}
    for i in V:
        assert i not in O[i] and not (I[i] & O[i])
        assert not any(O[a] & I[i] for a in O[i])
        if i in cut:
            sigma[i], = [k for k in T[i] if not T[k] & T[i]]
    assert sigma[0] == sigma[1] == 2 and T[2] == {6} and sigma[6] == 7
    assert {0,1} <= O[7] and 3 in E[1] & E[2] and 6 in O[3]
    use = {i:{u for u in T[sigma[i]] if i not in O[sigma[u]]} for i in cut}
    Z = {i:{u for u in cut if i in use[u]} for i in cut}
    N = [[v[j]*((i==j)+3*(j in O[i])) for j in range(9)] for i in range(9)]
    for i,j,h in [(3,6,216),(4,6,186),(5,6,180),(6,8,213),(7,8,225)]:
        N[i][j] = h
    assert all(sum(row)==300 for row in N)
    checks = 0
    for scale, alpha in [(Q(1),None),(Q(51,61),Q(5,3)),(Q(17,20),Q(3,2))]:
        p = [Q(q,300)/scale for q in v]
        mass = lambda S: sum((p[j] for j in S),Q(0))
        L = [[scale*Q(N[i][j],3*v[j]) for j in range(9)] for i in range(9)]
        D = [[Q(i==j,3)+int(j in O[i])-L[i][j] for j in range(9)] for i in range(9)]
        assert all(min(row)>=0 for row in D)
        assert all(sum(L[i][j]*p[j] for j in V)==Q(1,3) for i in V)
        col = lambda i: sum(L[j][i]*p[j] for j in V)
        b = [3*sum(p)-1-3*col(i)-3*sum(L[i][j]*p[j] for j in cut) for i in range(9)]
        total = sum(p[i]*b[i] for i in cut)
        assert total > 0
        if scale == 1:
            assert total*300**2 == 90873
        z = [sum(L[i][j]*p[j] for j in E[i]) for i in range(9)]
        dx = [sum(D[i][j]*p[j] for j in cut) for i in range(9)]
        ep = [sum(D[j][i]*p[j] for j in V) for i in range(9)]
        bp = {i:b[i]+(mass(use[i])-mass(Z[i]))/3 for i in cut}
        assert sum(p[i]*bp[i] for i in cut) == total
        for j in cut:
            if E[j]:
                ext = set().union(*(O[u] for u in E[j]))
                delta = sum(D[j][a]*p[a] for a in V)
                lhs = b[j]+Q(4,3)*(mass(use[j])-mass(Z[j]))
                rhs = ((3+2*p[j])/5-24*mass(T[j])/5+9*delta/5+3*dx[j]+3*ep[j]+
                       (5*mass(Z[j])+4*mass(use[j]))/3+3*(mass(T[j]-ext)-mass(Z[j]&ext)))
                assert lhs >= rhs
            group = sorted(i for i in cut if sigma[i]==j)
            for ksize in range(1,len(group)+1):
                for chosen in combinations(group,ksize):
                    S = set(chosen)
                    checks += 1
                    data = {}
                    for i in S:
                        M = mass((O[i]|F[i])-cut)
                        U = mass((F[i]&cut)-O[j])+dx[i]
                        f, m = mass(F[i]&S), mass(O[i]&S)
                        assert U >= f+mass(Z[i])
                        Qi = U+M-z[j]+dx[j]+ep[i]
                        assert b[i] == p[i]-p[j]+3*Qi
                        for h in O[i]&S:
                            excess = sum(p[a]*max(0,L[j][a]+L[h][a]-1) for a in E[j]&E[h])
                            assert excess >= z[h]+z[j]-M
                        if alpha is None:
                            continue
                        if m:
                            assert any(m<=alpha*(U+z[h]-z[i]-p[i]/3) for h in O[i]&S)
                        r, d = Q(6,17), Q(11,34)
                        tau = p[i]/2+r*alpha*z[i]+d*min(p[i],alpha*z[i])
                        w = bp[i]+p[j]-tau
                        if not z[j]:
                            assert w>=p[i]/2+m+f/2
                            continue
                        # Use original units, multiplying the normalized alpha by z[j].
                        A = alpha*z[j]
                        c = M-z[j]/scale
                        s = alpha*z[i] if m else A/2
                        B = A+3*(U+c)-m-f/2-mass(Z[i])/3-(tau-p[i]/2)
                        g = B-(1-r)*s
                        assert c>=0 and g>=0
                        if m:
                            assert g/r >= (alpha+Q(1,2))*U+p[i]/2
                        data[i] = (w,B,g,s)
                    if data:
                        assert set(data)==S
                        vv = mass(S)
                        ww, BB, gg = [sum(p[i]*data[i][u] for i in S) for u in range(3)]
                        assert ww >= vv**2/2-(1-r)*A*vv+BB >= r*vv**2/2
                        assert BB >= d*A*vv-(1-r)*A*A/(8*r)
                        for t in {data[i][3] for i in S if data[i][3]<A/2}:
                            R = {i for i in S if data[i][3]<=t}
                            assert mass(R)**2/2 <= sum(p[i]*(t-data[i][3]) for i in R)+gg/r
    return checks


def run_relay():
    relay_algebra()
    print("Relay verification | prime order",relay_prime(),"| crossing fiber subsets",relay_stress())


# Strike 4. Full rational continuum certificate and supporting identities.
def dense_envelope(B):
    f=Q(1,8)
    stack=[(Q(0),B/3,Q(0),Q(1,2),0)]
    boxes=0
    peak=Q(-4)
    depth=0
    while stack:
        a0,a1,v0,v1,j=stack.pop()
        boxes+=1
        depth=max(depth,j)
        a0=max(a0,v0)
        v1=min(v1,a1,1-a0)
        if a0>a1 or v0>v1:
            continue
        T=1-a0-v0
        l=(1-a1)/3
        assert l>f
        r=min(f,max(Q(0),min((1-v1)/3,f+a0/4)-v1))
        c=min(v1,max(T-l,4*(T-f)/5),T-r)
        if c<0:
            continue
        S=max(x*x+min(x,T-x-r)*(T-x) for x in [c,min(c,(T-r)/2)])
        if T<(3-B)/4:
            C=min(l,(5-11*T)/8)
            if T<f+2*C/3 or C>T:
                continue
            eta=min(Q(1,4),(l-f)/c) if c else Q(1,4)
            S=min(S,C*(2*(T-f)-C)/(1+2*eta)+(T-C)**2)
        def cost(lo,hi):
            x=max(lo,min(hi,B/3))
            return 4*x*x-max(0,4*x-B)**2
        E=cost(a0,a1)+cost(v0,v1)+4*S-4+B*B
        if E<0:
            peak=max(peak,E)
            continue
        if j>32:
            raise ValueError(a0,v0,E)
        if a1-a0>v1-v0:
            x=(a0+a1)/2
            stack += [(a0,x,v0,v1,j+1),(x,a1,v0,v1,j+1)]
        else:
            x=(v0+v1)/2
            stack += [(a0,a1,v0,x,j+1),(a0,a1,x,v1,j+1)]
    return boxes,depth,peak

def dense_algebra():
    def zero(expr):
        assert sp.cancel(expr) == 0, expr

    T, a, v, c, b, r, x, h, u, P, D, d, m, e, l, j, f, eta, A, Z = sp.symbols(
        "T a v c b r x h u P D d m e l j f eta A Z")
    # Clipped increment inequalities by sign regions of the old and new residual.
    zero((a+b)**2-a*a-2*a*b-b*b)
    zero(-a*a-2*a*b-b*b+(a+b)**2)
    # Crossing from negative to nonnegative: old=-a, new=b, a,b>=0.
    zero((a+b)**2-b*b-a*(a+2*b))
    # Gap form and threshold after the signed direction step.
    zero(((x-h)**2-x*x)*f+2*x*h*f-h*h*f)
    zero(1-(1-b*c)**2-2*b*c+b*b*c*c)
    # Energy conversion from F[x]=(1+b)^2-||x||^2-2 x.Ax.
    zero((1+b)**2-x*x-2*(1+b-x*r+h)-3*(u-r*r)
         -(4*r*r-(x-r)**2-(1+3*u-b*b+2*h)))
    # Sinkless bound and the nonadjacent-leader intersection.
    zero(9*P-(2+a-(1-P-a))-8*(P-sp.Rational(1,8)-a/4))
    zero((2+a-T)/8+(2+(1-T-a)-T)/8-T-(5-11*T)/8)
    zero((1-T)/2-(2+a-T)/8-(2-3*T-a)/8)
    # Tail orientation charge in (D6): Z denotes the internal squared mass.
    zero(2*(P*(T-P)+(P*P-Z)/2-P*f-eta*Z)
         -(P*(2*(T-f)-P)-(1+2*eta)*Z))
    tail=P*(2*(T-f)-P)/(1+2*eta)+(T-P)**2
    zero((1+2*eta)*sp.diff(tail,P)+2*f+4*eta*(T-P))
    zero(sp.diff(tail,T)-2*P/(1+2*eta)-2*(T-P))
    zero(sp.diff(c*c+(T-c-r)*(T-c),c,2)-4)
    zero(sp.diff(4*a*a-(4*a-b)**2,a)-8*(b-3*a))
    zero((1+4/(sp.Rational(5,3)))-sp.Rational(17,5))

    # Section 4.3. M=m, D=m+d, a=D-e, cycle mass m+h.
    s=5*(m+h)/4-l*m/4-l*e
    zero(l*(D-e)-(l-m-h)/4+(m+h)-s-l*(D-(1-m)/4))
    zero(5*h/4-5*e-s-(l-5)*(m/4+e))
    zero((1-5*(m+h)/l)/4-(1-m)/4+h/4-(l-5)*(m+h)/(4*l))
    zero(e+d-h+(5*h/4-5*e)/3-(d-7*h/12-2*e/3))
    zero((d-h-r)/2+3*(e+r+v)/2+u-v-((d-h)/2+r+3*(e+u)/2)+(u-v)/2)
    zero(3*(e+(5*h/4-5*e)/3)/2-5*h/8+e)
    zero(d-h/4-(d-h)/2-5*h/8-(d/2-3*h/8))
    zero(d-h-(d/2-3*h/8)-(4*d-5*h)/8)
    zero(d/2-3*h/8-(d-h)/4-(2*d-h)/8)
    # Weighted Mantel inequality: total edge weight A, degree-sum 2A.
    zero((2*A)**2-A*T*T-A*(4*A-T*T))
    # Section 4.4. d=d_i, a=lambda_i, b=lambda_z, c=g'_i, r=g'_z.
    zero(l*(1-d)/3-(l-4*P)/3-(4*P-l*d)/3)
    zero(((1-d)-4*(1-x)/3+l*d).subs({d:x/2,l:4})-(17*x-2)/6)
    cost=a+((1-a+c)/3-h+(1-a)/3-((1-b+r)/3-v))/2+u-v
    zero(6*(cost-(1-4*h/l)/3)-(-r-(1-b-4*a-c+(3-8/l)*h-6*u+3*v)))


def dense_controls():
    # Rational legal stress controls for the hinge, deletion, directional
    # expansion and the support function. The theorem does not use sampling.
    import random
    rng = random.Random(460414)
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))
    def mv(M, x):
        return [dot(row,x) for row in M]
    hinge=lambda t:max(Q(0),t)**2
    checks=0
    for trial in range(32):
        q=3+trial%5
        m=q*(q-2)
        n=23+trial%7
        A=[[int(0<(j-i)%n<=(n-1)//q and rng.randrange(4)>0)
            for j in range(n)] for i in range(n)]
        F=[[int(i!=j)-A[i][j]-A[j][i] for j in range(n)] for i in range(n)]
        x=[Q(rng.randrange(1,18),31) for _ in A]
        h=[Q(rng.randrange(-9,10),9*n) for _ in A]
        theta=Q(1,11)
        a=[u-theta*v for u,v in zip(x,h)]
        assert min(a)>0 and sum(map(abs,h))<=1
        r=[1-v for v in mv(A,x)]
        order=sorted(range(n),key=r.__getitem__,reverse=True)
        C=[i for i in order[:4] if r[i]>0]
        g=mv(A,h)
        off=sorted(set(range(n))-set(C),key=g.__getitem__,reverse=True)
        J=off[:3]
        c=g[J[-1]]
        assert c<=sum(g[i] for i in J)/3
        assert all(g[i]<=c for i in off[3:])
        b=1-theta*c
        gap=dot(a,mv(F,a))-dot(x,mv(F,x))
        assert gap==-2*theta*dot(h,mv(F,x))+theta**2*dot(h,mv(F,h))
        assert abs(dot(h,mv(F,h)))<=1
        rp=[b-v for v in mv(A,a)]
        diff=sum(hinge(y)-hinge(z) for y,z in zip(rp,r))
        upper=sum(2*theta*r[i]*(g[i]-c) for i in C)
        upper+=4*theta*sum(max(0,r[i]) for i in J)+4*theta**2*(len(C)+len(J))
        assert diff<=upper
        t=min(range(n),key=a.__getitem__)
        kept=[i for i in range(n) if i!=t]
        erased=sum(hinge(rp[i]-(1-A[i][t])*a[t]) for i in kept)
        erased+=sum(a[i]*F[i][j]*a[j] for i in kept for j in kept)/m
        assert erased<=sum(map(hinge,rp))+dot(a,mv(F,a))/m
        checks+=1
    return checks


def run_dense():
    dense_algebra()
    checks=dense_controls()
    cert=dense_envelope(Q(5,3))
    assert cert==(1019,17,Q(-4913,143327232)),cert
    print("Dense bound, signed transfer and rigidity",checks,cert)

if __name__ == "__main__":
    run_erasure()
    run_cap()
    run_relay()
    run_dense()
    print("All Turn 46 exact checks passed.")
