"""Turn 47, Track A. Run offline with Python -B. All accepted certificates are exact."""


def spectral_boxes47():
    """Bound (a + sqrt(z))/8 by 1/7. Exhaustion of a real rectangle."""
    from fractions import Fraction as Q
    from math import isqrt
    def up(x):
        assert x >= 0
        scale = 10**10
        return Q(isqrt((x.numerator*scale**2)//x.denominator)+1, scale)
    pending = [(Q(0),Q(1),Q(0),Q(1,4),0)]
    visited = 0
    while pending:
        lo,hi,s,t,depth = pending.pop()
        visited += 1
        r2 = (1-lo**2)/2-2*s
        if r2<0:
            continue
        c = min(up(r2),Q(1,2)+up(2*t))
        low_cube = lo**3/4-c*r2
        assert 1+low_cube>0
        a = Q(3,2)-2*s-2*(1+low_cube)/(3*hi)
        z = Q(3,2)*(Q(1,8)+Q(3,2)*t+3*t*c-low_cube)
        if a<0 or z<0:
            continue
        a=min(a,up(z))
        # z <= .75 a + 1.5 sqrt(s) sqrt(z-a^2)
        # Use lower bound on a from the violation being tested.
        amin=max(0,Q(8,7)-up(z))
        if amin>a:
            continue
        for _ in range(5):
            z=min(z, Q(3,4)*a+Q(3,2)*up(t*max(0,z-amin**2)))
            amin=max(0,Q(8,7)-up(z))
        if amin>a:
            continue
        assert depth < 70, (lo,hi,s,t,a,z)
        if hi-lo>8*(t-s):
            mid=(lo+hi)/2
            pending.extend([(lo,mid,s,t,depth+1),(mid,hi,s,t,depth+1)])
        else:
            mid=(s+t)/2
            pending.extend([(lo,hi,s,mid,depth+1),(lo,hi,mid,t,depth+1)])
    return visited


def strike1():
    """Weighted projection, spectral certificate, moment rounding, comparison."""
    import sympy as sp
    from fractions import Fraction as Q
    from itertools import combinations, product
    from random import Random

    q,h,k,b,c,t,u,r,s,z,a,x,y=sp.symbols('q h k b c t u r s z a x y')
    assert sp.factor(x**2/y+y**2/x-x-y-(x+y)*(x-y)**2/(x*y))==0
    assert sp.expand((a+z)*(1+u*u)-2*(a+u*b)
                     -((z-a)+(z+a)*u*u-2*u*b))==0
    assert sp.expand(((a+z)*(1+u*u)-2*(a+u*b))*(a+z)
                     -((a+z)*u-b)**2-(z*z-a*a-b*b))==0
    assert sp.expand(x**3+y**3-(x+y)**3/4-3*(x+y)*(x-y)**2/4)==0
    assert sp.expand((x-y)**2-2*(x*x+y*y)+(x+y)**2)==0
    assert sp.expand((1-2*x)**2-(1-4*x+4*x**2))==0
    assert sp.cancel((1+12*s-8*(t-3*c*s))*sp.Rational(3,16)
                     -sp.Rational(3,2)*(sp.Rational(1,8)+3*s/2+3*c*s-t))==0
    assert 1**3<2<2**3 and 2**3<4**3
    assert Q(2,3)/(1-Q(2,3))==2  # m^2/(1-m^2) at the sign bound
    # Exact expansions for a constant mode and unrestricted centered block.
    S=sp.Matrix([[0,x,y,0],[x,a,b,c],[y,b,r,t],[0,c,t,s]])
    R=sp.Matrix([[0,x,y,0],[-x,0,z,u],[-y,-z,0,k],[0,-u,-k,0]])
    J=sp.diag(1,0,0,0)
    G=J-2*S
    S0,R0=S[1:,1:],R[1:,1:]
    U=S[1:,0]
    def tr(M):
        return sp.expand(sp.trace(M))
    assert (S+R)[:,0]==sp.zeros(4,1)
    assert tr(G**3)==sp.expand(1+12*U.dot(U)-8*tr(S**3))
    assert tr(S**3)==sp.expand(tr(S0**3)+3*U.dot(S0*U))
    assert tr((S+R+J)**3)==sp.expand(1+tr(S0**3)-3*tr(S0*R0.T*R0))
    for A,C in [(S,S0),(R,R0)]:
        assert tr(A.T*A)==sp.expand(2*U.dot(U)+tr(C.T*C))
    assert sp.expand((q-1)**2-1-q*(q-2))==0
    assert sp.cancel(u+q/(q-2)*(1-1/s-2*a)-1-
                     2*q/(q-2)*(1/q-1/(2*s)+(q-2)*u/(2*q)-a))==0
    assert sp.expand(9*u+3*(1-x-2*(sp.Rational(1,3)-u))-1+3*x-15*u)==0
    # Matrix identity (47.5) before dropping ordinary excess.
    rng=Random(470101)
    for q in (3,4,7):
        for n in (q+1,2*q+1):
            A=sp.zeros(n)
            for i in range(n):
                for j in range(1,(n-1)//q+1):
                    A[i,(i+j)%n]=1
            if n==2*q+1:
                A[0,2]=sp.Rational(999,1000)
            I=sp.eye(n)
            one=sp.ones(n,1)
            p=(I+q*A).inv()*one
            F=sp.ones(n)-I-A-A.T
            P=sum(p)
            assert min(p)>0
            scale=sp.Rational(q,q-2)
            delta=(1-P)*(1+scale*P)
            def excess(v):
                resid=one-q*A*v
                return resid.dot(resid)+scale*v.dot(F*v)-1
            assert excess(p)==-delta
            w=sp.Matrix([p[j]*rng.randrange(1,10) for j in range(n)])
            w=w/sum(w)
            total=0
            variance=0
            for i in range(n):
                direction=I[:,i]-w
                step=p[i]/(1-w[i])
                inp=p-step*direction
                assert min(inp)==inp[i]==0
                v=q*A*direction
                total+=w[i]*((excess(inp)+delta)/step-step*(v.dot(v)+scale*direction.dot(F*direction)))
                variance+=w[i]*v.dot(v)
            assert total==0
            assert variance==sum(w[j]*A[:,j].dot(A[:,j]) for j in range(n))*q*q-(q*A*w).dot(q*A*w)
    # A finite saturated support with double neighborhoods and two components.
    # This tests (47.7), the two-marginal identity (47.9), reserve repetitions,
    # and exact orientation by matching. No equality graphon is presumed.
    n=10
    W=[[Q(0) for _ in range(n)] for _ in range(n)]
    groups=[list(range(4)),list(range(4,10))]
    for C in groups:
        for i,j in zip(C,C[1:]+C[:1]):
            W[i][j]=Q(1+(i%3),5)
            W[j][i]=1-W[i][j]
    for i in groups[0]:
        for j in groups[1]:
            W[i][j]=Q(1)
    G=[[1-W[i][j]-W[j][i] for j in range(n)] for i in range(n)]
    d=[Q(sum(0<w<1 for w in row),n) for row in W]
    v=[sum(9*w*(1-w) for w in row)/n for row in W]
    g=[sum(row)/n for row in G]
    assert all(w in (0,1) for row in G for w in row)
    cube=lambda A:sum(A[i][j]*A[j][l]*A[l][i] for i,j,l in product(range(n),repeat=3))/n**3
    assert cube(W)==0 and cube(G)>=sum(w*w for w in d)/n>=Q(16,81)*sum(w*w for w in v)/n
    assert sum(w*w for w in v)<=Q(9,4)*sum(i*j for i,j in zip(g,v))
    ids=[1,3,4,6,7,8,0,9,1,1,6,6]
    for C in groups:
        H=[[W[i][j]*int(i in C) for j in range(n)] for i in range(n)]
        row=[sum(t)/n for t in H]
        phi=[sum(t)/n for t in zip(*H)]
        avg=sum(phi)/n
        K=[[H[i][j]-row[i]-phi[j]+avg for j in range(n)] for i in range(n)]
        assert not any(map(sum,K)) and not any(map(sum,zip(*K)))
        assert sum(H[i][j]-row[i] for i in ids for j in ids)==len(ids)*sum(phi[j]-avg for j in ids)+sum(K[i][j] for i in ids for j in ids)
    # For every subset compare the full fractional slack to the available
    # reverse crossing mass. Round down each row and match demand copies.
    pairs=[(i,j) for i,j in combinations(range(n),2) if not G[i][j]]
    demand=[int(sum(t)) for t in W]
    for mask in range(1<<n):
        S={i for i in range(n) if mask>>i&1}
        count=sum(any(j in S and W[j][i+j0-j]>0 for j in (i,j0)) for i,j0 in pairs)
        assert count>=sum(demand[i] for i in S)
    matched={}
    def assign(i,used):
        for edge in pairs:
            if edge in used or i not in edge or not W[i][sum(edge)-i]:
                continue
            used.add(edge)
            if edge not in matched or assign(matched[edge],used):
                matched[edge]=i
                return True
        return False
    for i,val in enumerate(demand):
        for _ in range(val):
            assert assign(i,set())
    assert all(sum(w==i for w in matched.values())==demand[i] for i in range(n))
    # Dyadic integral bounds, including all leaves of (47.8).
    assert spectral_boxes47()==2759
    print("§1 exact weighted and spectral checks, 2759 boxes, sampling algebra OK",flush=True)

    q,n,alpha=sp.symbols('q n alpha',positive=True)
    k=q-1
    eta=q*q*alpha/(1+q*alpha*(n+2*k))
    assert sp.cancel(q*alpha-eta/q-eta*alpha*(n+2*k))==0
    assert sp.expand((k*k*x+c*c*y)*(k*k*y+c*c*x)-(k*k+c*c)**2*x*y-k*k*c*c*(x-y)**2)==0
    assert sp.expand((1+k**2)*(x**2+y**2)-(x-k*y)**2-(k*x+y)**2)==0
    assert sp.expand((x+2*y)**2/x-8*y-(x-2*y)**2/x)==0
    w=sp.Symbol('w',positive=True)
    C0=(k+1/k)/2
    Z0=(w+1/w)/2
    chi=lambda v:(v-1)**2/(1+v*v)
    assert sp.cancel(chi(k*w)+chi(k/w)-2+2*C0*Z0/(C0*C0+Z0*Z0-1))==0
    assert sp.cancel(2-C0/((k-1/k)/2)-(k*k-3)/(k*k-1))==0
    assert sp.cancel((2-2/C0).subs(q,3))==sp.Rational(2,5)
    assert sp.cancel((C0*C0-1)-(k-1/k)**2/4)==0
    assert 4*Q(1,7)<1 and Q(5,4)**2<2<Q(5,3)**2
    # Exact comparison model. Check K,H, rates, B9 breakpoints, B10 and
    # B11's two componentwise inequalities, before taking norms.
    for q in (3,4):
        k=q-1
        h=q-2
        n=q**3+1
        one=sp.ones(n,1)
        I=sp.eye(n)
        J=sp.ones(n)
        R=one+k*I[:,0]
        C=one+k*I[:,1]
        alpha=4*q
        eta=sp.Rational(q*q*alpha,1+q*alpha*(n+2*k))
        H=alpha*R*C.T+I/q
        K=q*I-eta*R*C.T
        A=(K+J-I)/q
        assert K*H==I and 0<min(A)<=max(A)<=1
        e=1/(1+sum(H))
        p,l=e*H*one,e*H.T*one
        assert (K+J)*p==(K+J).T*l==one and sum(p)==sum(l)==1-e
        assert e*7*n<1 and min(p)>e/k and min(l)>e/k
        r0,l0=n*p/(1-e),n*l/(1-e)
        val=(r0-one).dot(r0-one)+(l0-one).dot(l0-one)
        assert val>(Q(2,5) if k==2 else Q(k*k-3,k*k-1))
        tau=k*n*e/(1-e)
        assert val>=min((j*h+2*tau)**2/(j*(1+k*k)) for j in range(1,n+1))
        X=H.T*(I[:,0]-k*I[:,1])
        Z=H*(I[:,1]-k*I[:,0])
        assert X==alpha*C+(I[:,0]-k*I[:,1])/q
        assert Z==alpha*R+(I[:,1]-k*I[:,0])/q
        assert sum(X)==sum(Z) and min(X)>0 and min(Z)>0
        X,Z=X/sum(X),Z/sum(Z)
        U,V=K.T*X,K*Z
        assert max(k*U+V)<=0 and max(U+k*V)<=0
        assert min(-H.T*K*Z-k*X)>=0 and min(-H*K.T*X-k*Z)>=0
        assert (p-l).dot(p-l)>8*h*e**2
        for t in {0}|{k*y/x for x,y in zip(p,l)}|{y/(k*x) for x,y in zip(p,l)}:
            assert k*e*(1+t)<=sum(max(0,t*x-k*y)+max(0,y-k*t*x) for x,y in zip(p,l))
        F=J-I-A-A.T
        for Y in (A,A.T):
            B=q*q*Y.T*Y
            assert min(B[i,i]+B[j,j]-2*B[i,j]-sp.Rational(2*q,h)*F[i,j] for i,j in combinations(range(n),2))>=2
        assert min(H)>=alpha
        assert all(2*alpha**2>sp.Rational(2*k,h)*d-1+max(0,1-d)**2 for d in H.diagonal())
    print("§1 comparison scaling barrier verified",flush=True)


def strike2():
    """Exact direct kernels, flexible hosts and bipartite selector charges."""
    from fractions import Fraction as Rat
    import random
    import numpy as np
    import sympy as sp
    import dag_turn39_trackA_lab as old
    import dag_turn45_trackA_lab as prev

    def direct(A, q, capped=True):
        # Homogenize with variable t. Every radius entry, including holds,
        # is a variable. The uncapped comparison imposes only zero capacities.
        n, h = len(A), q-2
        F = old.gap(A)
        moves = list(zip(*np.where(old.reach(A, h))))
        basis = np.eye(1+len(moves), dtype=np.int64)
        t = basis[0]
        E = np.tile(-t, (2*n, 1))
        P = np.zeros((n, n, len(t)), dtype=np.int64)
        for (i, j), row in zip(moves, basis[1:]):
            E[i] += row
            E[n+j] += row
            P[i, j] = row
        PA = np.einsum("ikl,kj->ijl", P, A)
        L = np.array([2*F[i,j]*t-h*(PA[i,j]+PA[j,i])
                      for i in range(n) for j in range(i,n)
                      if capped or not F[i,j]])
        w = old.solve(L, E, t, weak=True)  # checks primal or dual over Z
        if w is None:
            return False
        M = P @ w
        assert min(w) >= 0 and w[0] > 0 and not any(E @ w)
        assert min(L @ w) >= 0 and not M[~old.reach(A,h)].any()
        Q = M @ A
        assert not Q[F == 0].any() and (M.sum(0) == w[0]).all()
        if capped:
            assert (h*(Q + Q.T) <= 2*w[0]*F).all()
        return True

    def lift(A, D, M, labels, q):
        # Actual landing distributions scaled by h. Here each landing
        # choice can depend on the actual row and desired host destination.
        h = q-2
        prev.rad_kernel(D,q,M)
        assert old.free(A,q) and old.easy(A) and old.reach(A,len(A)).all()
        H = np.eye(len(D), dtype=np.int64)[labels]
        U = old.reach(A,h)
        assert (old.gap(A) >= H @ old.gap(D) @ H.T).all()
        for K in (h*np.eye(len(D),dtype=np.int64),M):
            T = np.zeros_like(A)
            for i,row in enumerate(H @ K):
                for a in np.flatnonzero(row):
                    heads = np.flatnonzero((labels==a) & U[i])
                    v = heads[i % len(heads)]
                    assert (A[v] <= D[a] @ H.T).all()
                    T[i,v] += row[a]
            assert (T.sum(1) == h).all() and not T[~U].any()
            assert (T @ H == H @ K).all()
            assert (T @ T.T <= H @ K @ K.T @ H.T).all()
            assert (T @ A <= H @ K @ D @ H.T).all()

    rng = random.Random(470211)
    cases = []
    for q in (4,5):
        N = q+1
        D = old.interval(N)
        M = old.circulant(N, range(1,q-1))
        labels = np.array([0,*range(N)])
        A = D[np.ix_(labels,labels)]
        assert direct(A,q,False) and not direct(A,q)
        lift(A,D,M,labels,q)
        cases.append((q,A))
        # Attack with broken joins and asymmetric cell sizes, retaining
        # only strong primes and insisting on a safe perfect matching.
        found = False
        for trial in range(180):
            sizes = [2,2,2]+[rng.randint(1,2) for _ in range(N-3)]
            rng.shuffle(sizes)
            labels = np.repeat(np.arange(N),sizes)
            B = D[np.ix_(labels,labels)]
            edges = list(zip(*np.where(B)))
            rng.shuffle(edges)
            for i,j in edges:
                if min(B[i].sum(),B[:,j].sum())>=2 and rng.randrange(4):
                    B[i,j] = 0
            if not old.reach(B,len(B)).all() or not old.prime(B):
                continue
            assert old.free(B,q) and old.easy(B)
            if not direct(B,q,False) or direct(B,q):
                continue
            lift(B,D,M,labels,q)
            cases.append((q,B))
            expected={4:[8,4,48,16,64,64,128,3],5:[6,8,16,64,32,128,128,256,1]}
            assert list(old.codes(B))==expected[q]
            print("Kernels: prime, matching, capacity failure",q,trial,
                  sizes,[sum(int(v)<<j for j,v in enumerate(r)) for r in B])
            found = True
            break
        assert found
    for q,A in cases:
        for w in ([1]*len(A), [1+(j+2)**3 for j in range(len(A))],
                  [1+19*(j==0) for j in range(len(A))]):
            assert old.qp(A,q,w) >= 0

    # Non-interval hosts with missing joins, uneven cells and
    # no common choice of a landing within a prescribed position needed.
    for q in (4,5):
        D0,R = prev.rad_layers(q+1,q+2)
        D1 = old.circulant(39,[1,11,20,24])
        for D,M in ((D0, sum(np.linalg.matrix_power(R,r) for r in range(1,q-1))),
                    (D1, old.circulant(39,[1,11,12][:q-2]))):
            labels = np.repeat(np.arange(len(D)),[2+(j%3==0) for j in range(len(D))])
            A = D[np.ix_(labels,labels)]
            for i,j in zip(*np.where(D)):
                rows,cols = np.flatnonzero(labels==i),np.flatnonzero(labels==j)
                A[rows[0],cols[-1]] = 0
            lift(A,D,M,labels,q)

    X,Y,G,H,d,u,v = sp.symbols('X Y G H d u v')
    R = X*G+Y*H-G**2-G*H-H**2
    U,V = 2*X-Y-3*G,2*Y-X-3*H
    assert sp.expand(3*((X+Y)**2-3*(X*Y+R))-U**2-U*V-V**2)==0
    assert sp.expand(X*Y-X**2-R-(Y-2*X)*(X-H)
                     -G**2-G*(H-X)-(H-X)**2)==0
    assert sp.expand((X+Y)**2-3*(2*X*Y-X**2)-(Y-2*X)**2)==0
    assert sp.expand((X+Y+u+v)**2-(X+Y)**2-3*(u*X+v*Y)
                     -(u+v)**2-u*(2*Y-X)-v*(2*X-Y))==0
    assert sp.expand((d+v-2*u)**2-v**2-u**2-
                     (d-2*u)**2-2*v*(d-2*u)+u**2)==0
    # Directly check the prefix envelope and every intermediate charge.
    def envelope(C,W,T):
        m = [sum(W[j] for j in row) for row in T]
        f = sum(w*(a+min([a]+[m[j] for j in row]))
                for w,a,row in zip(W,m,T))
        x = sum(w*c for w,c in zip(W,C))
        y = sum(W)-x
        assert (x+y)**2-3*f >= max(0,x-2*y,y-2*x)**2
        return f,x,y

    def fiber(C,W,T,Z):
        n = len(W)
        base,x,y = envelope(C,W,T)
        prev.sel_prefix(C,W)
        big = [set(t) for t in T]
        cut = [Rat(i) for i in W]
        loss = missing = 0
        reductions = [0,0]
        for c in (0,1):
            A = {i for i in Z if C[i]==c}
            assert all(not T[i] for i in A)
            if not A:
                continue
            tails = {i for i in range(n) if T[i] & A}
            z = sum(W[j] for j in A)
            r = sum(W[i] for i in tails)
            D = sum(W[i]*W[j] for i in tails for j in A-T[i])
            missing += D
            for i in tails:
                big[i].update(A)
            b = 0
            for j in A:
                qj = sum(W[i] for i in tails if j in T[i])
                paid = sum((Rat(W[j]*W[i],sum(W[l] for l in A&T[i]))
                            for i in tails if j in T[i]),Rat(0))
                b += max(W[j]-paid,0)**2
                assert paid >= Rat(W[j]*qj,z)
                cut[j] *= Rat(min(z,r),z)
            reductions[c] = max(z-r,0)
            assert b <= reductions[c]**2+2*D
            loss += b
        f,_,_ = envelope(C,W,big)
        g,x0,y0 = envelope(C,cut,big)
        v,u = reductions
        assert (x-x0,y-y0)==(u,v)
        assert base+missing <= f <= g+u*x0+v*y0
        assert (x+y)**2-3*f >= u*u+v*v
        assert (x+y)**2-3*base-loss >= missing

    for r in range(240):
        n = rng.randint(8,41)
        C = [1,0,1,0]+[rng.randrange(2) for j in range(n-4)]
        W = [rng.randint(1,21) for i in C]
        if r%3:
            W[r%2] *= n
        T = [set() if i<4 else {j for j in range(i)
                if C[j]!=C[i] and rng.randrange(4)==0} for i in range(n)]
        for i in range(5,n):
            if C[i]!=C[i-1]:
                T[i].add(i-1)
        Z = {0,1,2,3}
        fiber(C,W,T,Z)
    print("Kernels and projections, 12 exact QPs, 240 selected-terminal DAGs OK",flush=True)

    # Full quotient LP on unequal complete cycle expansions, including
    # profiles with no singleton cell. The equal case has a direct lift.
    for q in (4,5,7,11):
        N,h = q+1,q-2
        positions = [(i,(i+j)%N) for i in range(N) for j in range(1,h+1)]
        basis = np.eye(1+len(positions),dtype=np.int64)
        t = basis[0]
        R = np.zeros((N,N,len(t)),dtype=np.int64)
        for ij,b in zip(positions,basis[1:]):
            R[ij] = b
        L = np.array([2*t-h*(R[i,j-1]+R[j,i-1])
                      for i in range(N) for j in range(i+1,N)
                      if 2<=j-i<=N-2])
        for masses in ([2]*N, [2,3]+[2]*(N-2), [3+(i%2) for i in range(N)],
                       [rng.randint(3,13) for i in range(N)]):
            E = np.vstack((R.sum(1)-t,np.einsum("i,ijk->jk",masses,R)
                           -np.outer(masses,t)))
            w = old.solve(L,E,t,weak=True)
            assert (w is not None)==(len(set(masses))==1)
            if w is not None:
                M = R@w
                assert (M.sum(0)==w[0]).all() and not (L@w).any()
                labels = np.repeat(np.arange(N),masses)
                A = old.interval(N)[np.ix_(labels,labels)]
                U = old.circulant(N,range(1,h+1))[np.ix_(labels,labels)]
                assert (U.sum(0)==2*h).all() and (U.sum(1)==2*h).all()
                assert old.reach(A,h)[U>0].all()
                assert (U@A + (U@A).T <= 4*old.gap(A)).all()


# Section 3. Translated windows and parallel conditioning.
def strike3():
    from collections import Counter
    from fractions import Fraction as Q
    import numpy as np
    import sympy as sp
    import dag_turn45_trackA_lab as t
    from dag_turn45_trackA_lab import t39,t41
    def windows():
        # Integer primal witnesses with both global mass identities.
        for q in range(4,16):
            k,h=q-1,q-2
            width=5 if q<=6 else 4
            n=q*width+1
            I=np.eye(5*n+2,dtype=np.int64)
            a,b,u,v,e=I[2:].reshape(5,n,-1)
            F,G=I[:2]
            g=e+k*b+h*k*v
            W=a+b+h*(u+v)
            J=(np.arange(n)[:,None]+np.arange(q))%n
            E=np.vstack([q*(a+b)-(a-e)[J].sum(1)-q*F,
                         q*W[J[:,-1]]-(W+g)[J].sum(1)+q*G,
                         a[0],b[0],u[0],v[0],e[0],(n*(a+b-u-v)-b-k*v).sum(0)])
            U=(a+b).sum(0)-F
            L=np.vstack([2*a-q*v,G-k*F,U-n*F])
            z=t39.solve(L,E,G-k*F)
            assert z is not None and z[0]>0 and z[1]>k*z[0]
            assert min(z)>=0 and min(L@z)>=0 and not any(E@z)
            # Check original core equations directly in translated order.
            A=t39.interval(n,width)
            ids=(np.arange(n)*width)%n
            A=A[np.ix_(ids,ids)]
            B=np.eye(n,dtype=np.int64)+q*A
            D=(a+b)@z
            Y=(u+v)@z
            assert min(U@z,(G-k*F)@z)>0
            assert not any(B@D-U@z-(e+b)@z)
            assert not any((q-B-B.T)@D-h*(B.T@Y+(b+k*v)@z))
        r=sp.Symbol('r',nonnegative=True)
        q=r+16
        k,h=q-1,q-2
        def positive(expr):
            num,den=sp.cancel(expr).as_numer_denom()
            assert all(min(sp.Poly(p,r).all_coeffs())>=0 and p.subs(r,0)>0 for p in (num,den))
        c=1-1/k**2
        lo=h+(1+2*h*k/q)*c/q
        hi=h+(1+2*h*k/q)/q
        H=3*h*k/(2*q)
        for test in (q-hi,H-q,q*(lo-sp.Rational(3,2))-k**2,
                     H*c-sp.Rational(3,2)-k,3*k-(2+2*H),
                     sp.Rational(3,2)*k-(2+H),(h-sp.Rational(3,2))/k-3/q,
                     3*k*(h-3)*c/(2*q)-h-1/q):
            positive(test)
        # Check the analytic periodic formula, including the fixed point,
        # without accumulating floating roundoff.
        for q in [16,19,32,57]:
            k,h=q-1,q-2
            a=[Q(0),Q(0)]+[1-Q(1,k**(h-i)) for i in range(2,h)]
            a[1]=a[2]/q
            e=[Q(0)]*h
            e[1]=h+a[1]
            v=[3*w/(2*q) for w in a]
            v[1]=2*a[1]/q
            v[-1]=Q(0)
            g=[m+h*k*l for m,l in zip(e,v)]
            def iterate(tau):
                W=[Q(0)]
                for i in range(1,h):W.append((W[-1]+g[i-1]+g[i]-tau)/k)
                return W
            t0,t1=iterate(0)[-1],iterate(1)[-1]
            tau=t0/(1-t1+t0)
            W=iterate(tau)
            F,G=sum(e)/h,sum(g)/h
            assert tau==W[-1] and G>k*F>0
            for i in range(h):
                j=[(i+l)%h for l in range(q)]
                assert q*a[i]==sum(a[l]-e[l] for l in j)+q*F
                assert q*W[j[-1]]==sum(W[l]+g[l] for l in j)-q*G
                assert W[i]>=a[i]+h*v[i] and 2*a[i]>=q*v[i]
        print('Strike 3 periodic untested window obstructions verified',flush=True)

    def variation():
        k=sp.Symbol('k',positive=True)
        q=k+1
        theta=(k-1)/(2*k)
        assert sp.cancel(3+1/k+(q/k)*(sp.Rational(11,4)+sp.Rational(7,4)/(1-theta))-(37*k+15)/(4*k))==0
        z=sp.Symbol('z')
        # Multiplication by 1-z^q removes the inverse pole.
        for q in (3,4,8,19):
            k=q-1
            m=sum(z**j for j in range(1,k+1))
            assert sp.expand((q*z-k-z**q)-(1-z)*(m-k))==0
            assert sp.cancel((1-z**q)/(q*z-k-z**q)-(1-q/(k-m)))==0
            for width in (1,4):
                n=q*width+1
                order=np.arange(n)*width%n
                A=t39.interval(n,width)[np.ix_(order,order)]
                B=sp.eye(n)+q*sp.Matrix(A)
                U=B.inv()
                assert sum(abs(U[i,0]-U[i-1,0]) for i in range(n))<=Q(37*k+15,4*k*k)
                H=sp.eye(n)
                S=H[list(range(1,n))+[0],:]
                assert B*(H-S**q)==q*S-k*H-S**q
        assert 1+1+Q(1,2)+Q(1,6)+Q(1,24)*Q(5,4)<Q(11,4)

    def cert():
     Hmin=t39.masks((34824,2052,637944,0,524288,526337,769929,524288,526336,526337,526337,0,8192,557209,788481,0,526336,526337,563341,2049))
     D=np.argwhere(t.pr_seed()-Hmin)
     assert len(D)==70 and min((t.pr_seed()-Hmin).flat)>=0 and not Hmin[16,7] and not Hmin[17,4]
     G=t.pr_seed()
     L,E,d,b,x,y,s=t41.pr_model(G)
     Z=([0,0,0,140397,0,0,0,158838,0,0,0,118383,0,0,0,44160,0,0,0,73200,0,-3843,0,-30195,0,0,-17751,-32391,0,-17751,0,0,71919,-23973,28548,0,0,0,-61854,11529,17751,-165182],
     [0,0,0,111,0,0,0,399,0,0,0,480,0,0,0,678,0,0,0,390,0,-108,0,162,0,0,-144,-27,0,0,-150,0,36,-12,27,0,0,0,0,0,216,-589],
     [0,0,0,4581447,0,0,0,9590661,0,0,0,16207866,0,0,0,3527304,0,0,0,13199012,46449234,44142300,-11333496,81848284,0,-15483078,-56938530,-17262009,0,-57909540,-67074357,-56309862,16207866,-20885700,-8521178,-19199163,0,-15483078,-18742134,51769740,54686593,-437691515,-360480045])
     def ok(D):
      for z,T,margin in zip(Z,[[s[2]],[s[6]],[y[2],y[6]]],[369796,1469,657056]):
       z=np.array(z,dtype=object)
       H=z@np.vstack([s,d,E,T])
       assert min(z[:21])>=0 and H[0]==-margin
       for i,j in D:
        assert G[i,j] and i not in (2,6)
        H+=3*(max(0,z[21+j])*(x[i]+y[i])+max(0,z[21+i]-z[i])*x[j])
       if max(H)>0:return False
      return True
     assert ok(D)
     # Check the column perturbation formula against the original model.
     for i,j in D:
        A=G.copy()
        A[i,j]=0
        _,Ei,_,_,_,_,si=t41.pr_model(A)
        assert np.array_equal(si-s,-3*np.outer(np.eye(20,dtype=np.int64)[i],x[j]))
        assert np.array_equal(Ei-E,3*(np.outer(np.eye(20,dtype=np.int64)[j],x[i]+y[i])+np.outer(np.eye(20,dtype=np.int64)[i],x[j])))

    def hunt():
        from collections import Counter
        rng=np.random.default_rng(47107)
        seen=set()
        counts=Counter()
        hist=Counter()
        forced=[i for i in range(20) if i%4!=3]
        def evaluate(A,kind):
            key=t39.codes(A)
            if key in seen or not t41.pr_admissible(A): return
            seen.add(key)
            det=t.pr_noncore(A)
            if not det:return
            counts[kind]+=1
            L,E,d,b,x,y,s=t41.pr_model(A)
            w=t39.solve(L,E,d)
            if w is None:return
            counts[kind+'+']+=1
            pts=[w]
            mask=[]
            for j,f in enumerate(np.vstack([s,y])):
                if any(f@z==0 for z in pts):continue
                z=t39.solve(L,np.vstack([E,f]),d,True)
                if z is None:mask.append(j)
                else:pts.append(z)
            batch=np.vstack([y,s])[mask]
            assert t39.solve(L,np.vstack([E,batch]),d) is None
            if kind=='trio':
                assert mask==forced
                # Minimal two-equation exclusions, certifying both success
                # and failure of each pair by homogeneous integer vectors.
                from itertools import combinations
                bad=set()
                for j,l in combinations(mask,2):
                    if any(d@z>0 and not (y[j]+y[l])@z for z in pts):continue
                    H=np.vstack([E,y[j],y[l]])
                    z=t39.solve(L,H,d)
                    if z is None:
                        assert t39.solve(L,H,d,True) is None
                        bad.add((j,l))
                    else:pts.append(z)
                cycle={(2,6),(2,18),(6,10),(10,14),(14,18)}
                extra={(2,10),(2,14),(5,14),(6,14),(6,18),(10,13),(10,16),(12,14),(14,16)}
                if det==2772871:assert bad==cycle
                else:assert bad==(cycle-{(2,18)})|extra
                assert all(any(d@z>0 and y[j]@z==0 for z in pts) for j in mask)
            hist[len(mask)]+=1
            return mask
        A=t.pr_seed()
        roots=[]
        for arc,det in zip([None,(16,7),(17,4)],[2772871,1580439,524421]):
            if arc:A[arc]=0
            assert t.pr_noncore(A)==det
            roots.append((A.copy(),evaluate(A,'trio')))
        B=dict(t39.fixtures())['Relax14']
        roots.append((B,evaluate(B,'relax')))
        assert all(m for _,m in roots)
        for n,p in [(15,3),(15,5),(16,4),(18,3),(20,4),(20,5),(21,3),(24,3),(24,4)]:
            for _ in range(14):
                G=t39.orbits(n,p,3,rng)
                mask=evaluate(G,'orbit')
                if mask:roots.append((G,mask))
        # Glue two chains at an arc of a collective or Relax seed.
        for j in range(58):
            G=roots[j%4][0]
            n=int(rng.integers(len(G)+2,25))
            i,l=rng.permutation(np.argwhere(G))[0]
            c=int(rng.integers(2,n-len(G)+1))
            blocks=[t39.one]*len(G)
            for u,w in [(i,c),(l,n-len(G)+2-c)]:
                blocks[u]=np.triu(np.ones((w,w),dtype=np.int64),1)
            H=t39.lex(G,blocks)
            off=np.cumsum([0]+[len(B) for B in blocks])
            a=slice(off[i],off[i+1])
            b=slice(off[l],off[l+1])
            H[a,b]=rng.integers(0,2,size=H[a,b].shape)
            mask=evaluate(H,'glue')
            if mask:roots.append((H,mask))
        for j in range(156):
            G,mask=roots[int(rng.integers(len(roots)))]
            n=len(G)
            H=G.copy()
            if j%3:
                i=int(rng.choice(mask))
                T=H if i<n else H.T
                i%=n
                T[i,rng.choice(np.flatnonzero(T[i]))]=0
            else:
                i,l=rng.choice(n,2,replace=False)
                H[i,l]^=1
            m=evaluate(H,'edit')
            if m:
                roots.append((H,m))
                roots=sorted(roots,key=lambda p:len(p[1]))[:16]
        print("Strike 3 exact noncore hunt",counts,hist,flush=True)
        assert counts==Counter(edit=115,orbit=107,glue=35,trio=3,relax=1,**{'edit+':62,'orbit+':1,'glue+':25,'trio+':3,'relax+':1})
        assert min(hist)==10 and sum(hist.values())==92

    windows()
    variation()
    cert()
    hunt()


def strike4():
    """§4. Pair deletion algebra, oriented fractional sieve and mixed apexes."""
    from fractions import Fraction as Fr
    import numpy as np
    import sympy as sp
    import dag_turn39_trackA_lab as t39
    import dag_turn43_trackA_lab as t43
    import dag_turn45_trackA_lab as t45

    q,x,g,m,y,f,S,T,W,j,b=sp.symbols('q X gamma m Y f S T W j b')
    h,k=q-2,q-1
    V=(g+1)/q+h*m
    D=(g-y)/q
    # Subtract the whole incoming block. S denotes the off-diagonal mass.
    QI=h*(y*y-S)+q*(S-2*T)
    cross=y*(V-x-y-D)-S/q+T-W
    L0=h*(x*x+y*y)+2*q*(x*D+y*(V-x-y-D))
    assert sp.cancel(h*x*x+QI+2*q*(x*f+cross)-L0-2*q*x*(f-D)+2*q*W)==0
    assert sp.cancel((g*y-(y*y-S))/q-S/2-y*D+h*S/(2*q))==0
    R=h*(m*(1+q*h*m)-(g-q*x)**2)-L0
    Y=(g-x)/q-(g*g-1-q*h*m)/(2*q*q*x)
    t=g-x-q*y
    R0=h*(m-1)*(1+q*h*m)-2*g*x-h*k*k*x*x+2*((q*k*k+1)*x-1-q*h*m)*y+q*y*y
    assert sp.cancel((R-R0).subs(y,Y))==0
    assert sp.cancel(sp.diff(R.subs(y,Y),m,2)/2-h*h*(2*q*x-1)**2/(4*q*x*x))==0
    assert sp.cancel((k-x)/q-Y.subs(m,1)-(g-k)*(g+k-2*q*x)/(2*q*q*x))==0
    rho=(2*q*q-2*q+1)/q**3
    E=sp.cancel(R0.subs({m:1,g:k,y:(k-x)/q}))
    assert sp.cancel(E.subs(x,1/q)+rho)==0
    assert sp.cancel(sp.diff(E,x,2)+2*(q*q*k*k+1)/q)==0
    poly=sp.Poly(sp.cancel((q*q*sp.diff(E,x).subs(x,1/q)/2).subs(q,b+3)),b)
    assert min(poly.all_coeffs())>0
    assert sp.cancel(q*q*sp.diff(E,x).subs(x,1/q)/2-(q**5-4*q**4+5*q**3-3*q**2+q-1))==0
    assert sp.cancel((k-x)/q-Y.subs(m,0)-(g-k)*(g+k-2*q*x)/(2*q*q*x)-h/(2*q*x))==0
    assert Fr(3,2)*Fr(13,27)/6 < 1-Fr(3,36)
    za,oa,ex=sp.symbols('za oa ex')
    assert sp.expand(x+q*(za+oa+ex)-(za+q*oa)-x-k*za-q*ex)==0
    # Signed first-variation screen on actual oriented fractional matrices.
    rng=np.random.default_rng(470444)
    fixtures=dict(t39.fixtures())
    samples=[(t39.interval(n,(n-1)//3),55) for n in (4,7,10,13,16)]
    samples += [(A,16) for A in (t45.pr_seed(),fixtures['Relax14'],fixtures['Mirror14'])]
    def split_rates(lower,upper):
        # Integer rate endpoints in hundredths. Covers every slack set.
        n=len(upper)
        Im=np.eye(2*n+1,dtype=np.int64)
        unit=Im[0]
        x,y=Im[1:n+1],Im[n+1:]
        d=unit-y.sum(0)
        B=100*np.eye(n,dtype=np.int64)+3*upper
        D=100*np.eye(n,dtype=np.int64)+3*lower
        S=B@x-100*unit
        R=D@x-100*unit
        Ehi=(300-B-B.T)@x-B.T@y
        Elo=(300-D-D.T)@x-D.T@y
        if np.array_equal(lower,upper):
            L=np.vstack([unit-x,d,S])
            E=Ehi
        else:
            L=np.vstack([unit-x,d,S,Elo,-Ehi])
            E=np.empty((0,2*n+1),dtype=np.int64)
        def branch(L,E):
            w=t39.solve(L,E,d)
            if w is None:
                return 1
            j=next((i for i in range(n) if R[i]@w>0 and y[i]@w>0),None)
            assert j is not None
            left=branch(L,np.vstack([E,y[j]]))
            if np.array_equal(lower,upper):
                right=branch(L,np.vstack([E,R[j]]))
            else:
                right=branch(np.vstack([L,-R[j]]),E)
            return 1+left+right
        return branch(L,E)

    continuum=[]
    for graph,rate in ((t45.pr_seed(),85),(fixtures['Relax14'],85),(fixtures['Mirror14'],0)):
        for A in (graph,graph.T):
            assert t39.free(A,3)
            continuum.append(split_rates(rate*A,100*A))
    assert continuum==[19,21,17,33,1,1]
    print("§4 continuum rate intervals, exact split tree sizes",continuum,flush=True)
    count=[0]*5
    full_nodes=[]
    low=None
    for idx,(G,reps) in enumerate(samples):
        n=len(G)
        assert t39.free(G,3) and t39.reach(G,n).all()
        for r in range(reps):
            G=G.T
            H=G*(100-(rng.integers(0,7,G.shape)==0)*rng.integers(1,3+r,G.shape))
            if np.array_equal(H,100*G):
                continue
            assert (H>=0).all() and (H<=100).all() and not np.diag(H).any()
            assert not (H*H.T).any() and not ((H@H)*H.T).any()
            count[0]+=1
            full_nodes.append(split_rates(H,H))
            B=sp.eye(n)+3*sp.Matrix(H)/100
            L=3*sp.ones(n)-B-B.T
            U=B.inv(method='DM')
            e=sp.ones(n,1)
            T=U.T*L*U
            a,p=T*e,U*e
            for i in range(n):
                count[1]+=1
                assert T[i,i]!=0
                if T[i,i]<0 or a[i]>=0:
                    continue
                count[2]+=1
                t=-a[i]/T[i,i]
                z=p+t*U[:,i]
                if min(z)<=0:
                    continue
                count[3]+=1
                mu=a+t*T[:,i]
                if min(mu)<0:
                    continue
                count[4]+=1
                assert B*z==e+t*sp.eye(n)[:,i] and B.T*mu==L*z and mu[i]==0
                M=z.dot(L*z)
                assert M==sum(mu) and M>=1
                low=M if low is None else min(low,M)
    assert count==[289,3370,443,51,8]
    assert len(full_nodes)==289 and sum(w>1 for w in full_nodes)==32 and sum(full_nodes)==623
    print("§4 arbitrary slack sets, exact tree total",sum(full_nodes),flush=True)
    assert low==sp.Rational(52220079748578365933919,50140429107865151857408)
    print("§4 oriented rates [matrices,labels,curved/slack,positive,KKT]",count,"minimum",low,flush=True)

    # All signatures on a single directed exterior cycle, with two-way contacts.
    for n in (4,5):
        u,a=sp.symbols('u a')
        b=sp.Rational(n*(n-2),4)
        d=sp.Rational(6-n,4)+b*u/2
        e=4+b*u-b
        threshold=4+sp.Rational(3*n-26,2)/b
        assert threshold==[sp.Rational(1,2),sp.Rational(38,15)][n-4]
        assert sp.expand(n+d-2*(e+b*a)-b*(threshold-3*u-4*a)/2)==0
        assert sp.expand(2+2*d+2*b/n-e-b)==0 and 2+4*b/n==n
        assert 2+2*b/3<=n+d.subs(u,0) and 10<=22*threshold
        assert n*n<=2*(1+n+n*(n-1)//2)
        P=list(t45.ap_masks(n))
        w=n+5
        for copies in (2,3):
            size=copies*len(P)
            A=np.zeros((w+size,w+size),dtype=np.int64)
            A[:n,:n]=t39.interval(n)
            A[n:w-1,n:w-1]=t39.interval(4)
            A[n:w-1,w-1]=1
            A[w-1,:n]=1
            A[w:,w:]=t39.interval(size)
            for r in range(size):
                for a in P[r%len(P)]:
                    A[a,w+r]=1
            A[n,w]=1
            A[w+2:,n:w-1]=1
            assert t43.ap_valid(A,n,w) and t39.reach(A[w:,w:],size).all()
            assert {frozenset(np.flatnonzero(A[:n,a])) for a in range(w,w+size)}==set(P)
            # Verify the sparse price with rational arithmetic scaled by 8*size.
            B=Fr(n*(n-2),2)   # twice the price mass on D
            E=8+B*(Fr(2,size)-1)
            d=(8+Fr(2*B,size)-4-(n-2))/4
            X,Z=n+d,(E+B)/2
            assert min(d,E)>=0 and X>=2+Fr(B,size) and X>=E+Fr(B,size)
            x=np.zeros(len(A),dtype=np.int64)
            z=x.copy()
            x[:n]=8*size
            x[w-1]=int(d*8*size)
            z[w-1]=int(E*4*size)
            z[w:]=4*B
            assert sum(x)==X*(8*size) and sum(z)==Z*(8*size)
            assert max(x+A.T@x+2*A@z)<=sum(x) and max(z+2*A.T@x+A@z)<=sum(z)
            assert max(z[w:]+3*A[w:,w:]@z[w:])<=sum(z[w:])
    print("§4 simultaneous deletion and all-signature apex certificates verified",flush=True)


if __name__ == "__main__":
    strike1()
    strike2()
    strike3()
    strike4()
    print("Turn 47 Track A: all exact checks passed.")
