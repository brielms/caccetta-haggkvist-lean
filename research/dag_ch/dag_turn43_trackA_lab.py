"""Turn 43 Track A. Exact offline replay with read-only Turn 39/41 helpers."""
from fractions import Fraction as Q
from itertools import combinations, product
import numpy as np
import sympy as sp
import dag_turn39_trackA_lab as t39
import dag_turn41_trackA_lab as t41


# Radius projections and independent convex optimality checks
def rad_samples():
    # Replay the RNG stream of T39 acyclic_sweep including its discarded draws.
    rng = np.random.default_rng(391041)
    seen = set()
    for q in (3,4,5,6):
        for n in (2*q+3,3*q+1,4*q+2,5*q+1,6*q+4):
            for j in range(15):
                G = t39.interval(n,1 if j%2 else (n-1)//q)
                if not j%2:
                    G[rng.integers(100,size=G.shape)<22] = 0
                A = t39.saturate(G,q,rng)
                while not t39.easy(A):
                    for u in rng.permutation(n):
                        J = np.flatnonzero(A[u])
                        V = A[np.ix_(J,J)]
                        E = np.argwhere(V & t39.reach(V,len(J)).T)
                        if len(E):
                            a,b = E[rng.integers(len(E))]
                            A[J[a],J[b]] = 0
                            break
                for G in (A,A*(rng.integers(100,size=A.shape)>12)):
                    key = q,t39.codes(G)
                    if key in seen:
                        continue
                    seen.add(key)
                    if q >= 4:
                        assert t39.free(G,q) and t39.easy(G)
                        W = t39.raw(G,q)
                        if W is not None:
                            t39.check_witness(G,q,W)
                        yield q,G,W
    assert len(seen)==599

def rad_fold(A,q):
    """Search T41(3) with the host an anchored directed (q+1)-cycle."""
    n,m = len(A),q+1
    adj = [list(map(int,np.flatnonzero(a))) for a in A]
    balls = [t39.reach(A,j) for j in range(m+1)]
    H = t39.interval(m)
    R = t39.reach(H,q-2)
    G = t39.gap(H)
    def cycles(p):
        j = p[-1]
        if len(p)==m:
            if A[j,p[0]]:
                yield p
            return
        for u in adj[j]:
            if u>p[0] and balls[m-len(p)][u,p[0]]:
                yield from cycles(p+[u])
    def extend(C):
        D = balls[q-2][:,C]
        Z = A[C,:]
        assert np.array_equal(Z[:,C],H)
        roots = [u for u in range(n) if u not in C and (Z[:,u].any() or not D[u].all())]
        opts = {}
        for u in roots:
            opts[u] = [j for j in range(m) if (Z[:,u]<=H[:,j]).all() and
                       (R[j]<=D[u]).all() and (G[j]<=1-A[u,C]-Z[:,u]).all()]
            if not opts[u]:
                return
        roots.sort(key=lambda u:len(opts[u]))
        phi = dict(zip(C,range(m)))
        def walk(a):
            if a==len(roots):
                return phi.copy()
            u = roots[a]
            for j in opts[u]:
                if any(G[j,l] and (A[u,v] or A[v,u]) for v,l in phi.items()):
                    continue
                phi[u] = j
                ans = walk(a+1)
                if ans:
                    return ans
                del phi[u]
        return walk(0)
    for i in range(n):
        for C in cycles([i]):
            phi = extend(C)
            if phi:
                b = balls[q-2][:,C]
                S,J = list(phi),list(phi.values())
                assert (A[np.ix_(C,S)]<=H[:,J]).all()
                assert (t39.gap(A)[np.ix_(S,S)]>=G[np.ix_(J,J)]).all()
                assert (b[S]>=R[J]).all()
                assert all(b[u].all() and not A[C,u].any() for u in set(range(n))-set(S))
                return C,phi

def rad_hunt():
    rng = np.random.default_rng(4317)
    counts = [0]*5
    for q,A,W in rad_samples():
        n = len(A)
        if W is None and (q>5 or not t39.reach(A,n).all() or rng.integers(6)):
            continue
        weights = [rng.integers(1,11,n)**4]
        if W is not None:
            counts[0] += 1
            counts[1] += int(bool(rad_fold(A,q)))
            x,y = W[1:n+1],W[n+1:]
            weights.extend([x,x+y,x*37+W[0]*np.ones(n,dtype=object)])
        counts[2] += 1
        for w in weights:
            assert min(w)>=0 and sum(w)>0
            val = t39.qp(A,q,w)
            assert val>=0
            counts[3] += 1
            counts[4] += int(not val)
    print("Radius raw failures, anchored folds, graphs, QPs, zero margins",counts,flush=True)
    return counts

def rad_check():
    q,h,g,l = sp.symbols("q h g l",positive=True)
    assert sp.simplify((q*h*((l-g)/2)**2-h*l**2/q).subs({g:(q-2)*l/q,h:q-2}))==0
    assert sp.expand(g*l-q*h*(g/h)**2-g*(h*l-q*g)/h)==0
    rng = np.random.default_rng(4382)
    checks = 0
    for q,d in ((3,3),(4,4),(5,3),(7,2),(8,3)):
        N,h = q*d+1,q-2
        H = t39.interval(N,d)
        P = t39.circulant(N,range(d,h*d+1,d))
        assert (P.sum(0)==h).all() and (P.sum(1)==h).all()
        assert np.array_equal(P@H,t39.gap(H))
        # A cyclic host with more positions than needed and nonuniform fibers.
        for m in (N,N+2*d+1):
            H = t39.interval(m,d)
            P = t39.circulant(m,range(d,h*d+1,d))
            assert (P@H<=t39.gap(H)).all()
            phi = np.repeat(np.arange(m),rng.integers(1,4,m))
            n = len(phi)
            last = np.searchsorted(phi,np.arange(m),side='right')-1
            A = H[np.ix_(phi,phi)]*(rng.integers(100,size=(n,n))<42)
            A = A.astype(np.int64)
            for i,j in enumerate(phi):
                if i!=last[j]:
                    A[i,last[j]]=1
                A[i,last[(j+d)%m]]=1
            assert t39.free(A,q) and t39.easy(A)
            assert (t39.gap(A)>=t39.gap(H)[np.ix_(phi,phi)]).all()
            assert (A[last,:]<=H[:,phi]).all()
            assert (t39.reach(A,h)[:,last]>=(P+np.eye(m,dtype=int))[phi]).all()
            for weights in (np.ones(n,dtype=int), (phi<2).astype(int),rng.integers(1,30,n)**3):
                x = sp.Matrix(weights)/int(sum(weights))
                b = sp.Matrix(np.eye(m,dtype=int)[phi]).T*x
                gap = b.dot(sp.Matrix(t39.gap(H))*b)
                p = b if q*gap>=h*(1-b.dot(b)) else sp.Matrix(P).T*b/h
                assert sum(p)==1 and min(p)>=0 and p.dot(p)<=b.dot(b)
                assert q*h*(p.dot(sp.Matrix(A[last,:])*x))**2 <= x.dot(sp.Matrix(t39.gap(A))*x)*(1-p.dot(p))
                checks += 1
    assert checks==30 and rad_hunt()==[11,11,34,67,0]

def price_check():
    o,I = sp.ones(3,1),sp.eye(3)
    for i,rows,Z,M,den in [
            (1,[[10,10,3],[14,10,17],[7,10,10]],[280,1453,120],[773,0,884],1769),
            (2,[[10,3,11],[2,10,12],[17,16,10]],[34070,8830,210750],[75600,113475,0],268544)]:
        B = sp.Matrix(rows)/10
        K,L,U = B-o*o.T,3*o*o.T-B-B.T,B.inv()
        T,V = U.T*L*U,U*L*U.T
        z,mu = sp.Matrix(Z)/den,sp.Matrix(M)/den
        v,s,m = z+mu,B*z-o,sum(mu)
        assert min(z)>0 and min(mu)==0 and min(s)==0 and mu.dot(s)==0
        assert min(L)>=0 and L*z==B.T*mu and m==z.dot(L*z)<1
        ga = 3*sum(z)-1
        assert B.T*v==ga*o-s and L*v==3*m*o-B*mu
        assert ga**2==1+3*m+6*z.dot(s)
        a = v+s
        Delta = a.dot(L*a)-m*ga**2
        r = sp.Matrix(sp.symbols('r:3'))
        g = mu-3*m*z-U*(L*s-3*m*s)
        assert sp.expand((a+U.T*r).dot(L*(a+U.T*r))-m*ga**2-Delta+2*r.dot(g)-r.dot(V*r))==0
        p,la,D = U*o,U.T*o,s.dot(T*s)
        ga0 = 3*sum(p)-1
        assert v+U.T*s==ga*la and p.dot(s)==ga0*la.dot(s)+D
        assert ga0**2==1+3*(m+D) and U*L*la==ga0*p-la
        assert V==3*p*p.T-U-U.T
        if i==1:
            assert Delta==sp.Rational(-1542446640,5535839609) and min(B.T*a-ga*o)>=0
            continue
        H,e = K.inv(),1-sum(p)
        assert U==H-p*la.T/e and mu==(ga+p.dot(s)/e)*la-z-H.T*s
        assert T[2,2]==sp.Rational(1342720,889249) and s==sp.Rational(14253,den)*I[:,2]
        D0 = sp.eye(7)
        b,y,r,al,w = D0[0,:],D0[1:4,:],D0[4,:],D0[5,:],D0[6,:]
        X = z*b-U[:,2]*r+v*al
        price,sig = B.T*y-L*X,B*X-o*b
        g = price-sig+2*sp.diag(0,0,1)*(X-y)
        assert g[:,5]==-(1+3*m)*o-s+2*I[:,2]*v[2]
        R = sp.Matrix.vstack(3*X-y,b-o.T*y,sig[2,:],g-o*w,price[2,:]-2*y[2,:]/3-w)
        dual = sp.Matrix([[33,46,0,36,0,0,10,0,60]])
        assert dual*R==-32787*b/33568-108920*r/943+1974515*al/134272-70*w
        sol = sp.Matrix([1000,497,228,275,1,96,1])/1000
        assert min(R*sol)>=0 and min(sig*sol)>=0 and min(X*sol)>0 and 0<sol[4]<s[2]
        assert T[2,2]*sol[4]**2<1-m
    q,t,h0,u,m,X,J,R,L0,rr,jj = sp.symbols("q t h0 u m X J R L0 rr jj")
    h = q-2
    loss = 2*t*(m*(1-q*X)-J/q)+t**2*R/q**2
    assert sp.cancel(t*L0/q-q*m*t*rr+loss/(2*u)+jj*u/2-
        (-q*m*t*rr+t*m*(1-q*X)/u+jj*u/2+t*(L0-J/u)/q+t**2*R/(2*u*q**2)))==0
    e,d,ga0,r = sp.symbols("e d ga0 r",positive=True)
    M = d/e+sp.sqrt(d**2/e**2+(q+2*ga0/e)/h)
    assert sp.simplify(h*M**2-q-2*(ga0+h*d*M)/e)==0
    assert sp.cancel(2-2*q/h+4/h)==0
    # P6 support dual and exact cost of the free slope in abstract dot products.
    aZ,aUr,av,zxi,etaS,xiUr,xiv,etaR,etaB,al = sp.symbols(
        'aZ aUr av zxi etaS xiUr xiv etaR etaB al')
    assert sp.expand(aZ-aUr+al*av+zxi-xiUr+al*xiv+etaS-etaR+al*etaB-
                     (aZ+zxi+etaS-(aUr+xiUr+etaR)+al*(av+xiv+etaB)))==0
    print("Reverse repair, scalar threshold and two-direction certificates OK",flush=True)


# Selector-fiber theorem. LP objectives are certified by simultaneous primal-dual reconstruction.
def sel_law(A, target, cert=False):
    n = len(A)
    I = np.eye(n, dtype=np.int64)
    P = I[target]
    F = t39.gap(A)
    assert np.all(P <= A) and np.all(P @ A <= F)
    same = P @ P.T
    T = same*A
    G = same*F
    E = F-P@A-G
    W = P.T
    C = 3*A+W-1
    H = (2*I+P)@C-4*T+G+3*E+(I-P)@(I-W)
    assert not (H+H.T).any()
    active = T.any(1)
    term = T.any(0)&~active
    selected = W.any(1)
    # Verify the two local lower bounds coefficient by coefficient.
    assert np.all(E >= T.T@W)
    B = np.zeros_like(T)
    Z = np.zeros_like(T)
    for i in np.flatnonzero(active):
        for a in np.flatnonzero(T[i])[::-1]:
            unshared = T[i]*(1-T[a])
            common = W[a]*A[:,i]
            D = 3*E[i]+C[i]-C[a]-3*unshared+3*G[i]-W[i]-2*W[a]+3*common
            assert min(D)>=0
            strong = 3*E[i]+C[i]-C[a]-3*T[i]+3*T[a]-W[i]-2*W[a]+3*common
            assert min(strong)>=0
            if not T[a]@T[i] and not B[i].any():
                B[i,a] = 1
                Z[i,a] = (2 if not common.any() else -1)
        assert B[i].sum()==1
        a = np.argmax(B[i])
        # In the sink case, charge only actual second exits.
        assert min(3*E[i]+C[i]-C[a]-3*T[i]+3*T[a]-W[i]-Z[i,a]*W[a])>=0
    R = T+B@T
    assert R.max()<=1 and not R.diagonal().any()
    if cert:
        assert Z.min()>=0 and not (R*R.T).any()
        U = R+R.T
        for i,j in np.argwhere(R):
            common = np.flatnonzero(U[i]*U[j])
            assert not U[np.ix_(common,common)].any()
            if selected[j] and term[j]:
                assert Z[i,j]==2
            for k in common:
                triple = [i,j,k]
                for v in triple:
                    if active[v] and selected[v]:
                        assert (Z[triple,v]==2).any() or any(T[v,a] and term[a] for a in triple)
        M = G-4*T+(I-P)@(I-W)+3*active[:,None]*(T-B@T)+active[:,None]*W+Z@W+3*(~active)[:,None]*(T.T@W)
        N = same-3*R + P@W - 2*(I@W)+active[:,None]*W+Z@W+3*(~active)[:,None]*(T.T@W)
        assert not (M+M.T-N-N.T).any()
    K = (T+T.T)*active[:,None]*active[None,:]
    return (int((K*(K@K)).any()), int((selected&term).any()),
            int((active&~(T[:,term].any(1))).any()))


def sel_seed(width, depth, mode):
    # A transitive block with private exits and an arbitrarily deep chain
    # enter the same label 0. Common and private sources make the incoming
    # sets incomparable. The last preimage arrangement is deliberately dirty.
    m = 2*width+depth
    A = np.zeros((6+2*m,6+2*m),dtype=np.int64)
    S = np.arange(6,6+m)
    D = S+m
    Z = S[width:2*width]
    A[0,1] = A[1,2] = A[2,3] = A[3,5] = A[4,5] = A[5,0] = 1
    A[2,D] = A[3,S] = A[D,S] = A[S,0] = A[D,4] = 1
    for k in range(width):
        A[S[k],S[k+1:width]] = 1
        A[S[k],Z[k]] = 1
    L = S[2*width:]
    A[L[:-1],L[1:]] = 1
    target = np.array([1,2,3,5,5,0]+[0]*m+[4]*m)
    for k in ([width] if not mode else range(width,2*width)):
        target[D[k]] = S[k]
        if mode==2:
            A[D[k],S[k-width]] = 1
    if mode:
        target[D[-1]] = S[-1]
    assert t39.free(A,3) and t39.easy(A) and t39.reach(A,len(A)).all()
    assert sel_law(A,target,width==3 and mode==0)==(1,1,1)
    if not mode:
        for j in set(target):
            members = np.flatnonzero(target==j)
            for i,k in combinations(members,2):
                assert np.array_equal(A[:,i],A[:,k]) or (np.any(A[:,i]>A[:,k]) and np.any(A[:,i]<A[:,k]))
            for i,k,l in combinations(members,3):
                assert A[:,i]@A[:,k] or A[:,i]@A[:,l] or A[:,k]@A[:,l]
    return A,target,S,D


def sel_value(A,t):
    R = 3*A.T+np.eye(len(A),dtype=np.int64)[t]
    n = len(A)
    sol = t39.lp(np.ones(n),-R,-np.ones(n))
    assert sol.success
    b,u,v = np.split(np.eye(2*n+1,dtype=np.int64),[1,n+1])
    w = t39.vertex(np.vstack((R@u-b,b-R.T@v)),(u-v).sum(axis=0,keepdims=True),
                   np.r_[1,sol.x,-sol.ineqlin.marginals])
    x,y = (u@w),(v@w)
    assert min(w)>=0 and min(R@x)>=w[0]>=max(R.T@y) and sum(x)==sum(y)
    assert w[0]>0
    return Q(sum(x),w[0]),x

def sel_core():
    rng = np.random.default_rng(438903)
    seen = set()
    tally = [0,0,0,0,0]
    for d,r,l in [(2,4,5),(3,3,7),(5,5,4)]:
        N = 3*d+1
        V = np.arange(r+l)
        W = np.zeros((len(V),len(V)),np.int64)
        W[:r,:r] = np.triu(np.ones((r,r),np.int64),1)
        W[r-1,r] = 1
        W[V[r:-1],V[r+1:]] = 1
        G = t39.lex(t39.interval(N,d),[W]+[np.zeros((1,1),np.int64)]*(N-1))
        c = np.r_[0,np.arange(len(V),len(G))]
        t = np.r_[np.full(len(V),c[d]),c[(np.arange(1,N)+d)%N]]
        t[c[-d]] = V[-1]
        closed = G.copy()
        closed[V[:-1],V[-1]] = 1
        assert t39.free(closed,3) and t39.easy(closed) and t39.reach(closed,len(closed)).all()
        assert sel_law(closed,t)==(1,1,0)
        assert sel_value(closed,t)[0]==sel_price(closed)==1
        for round_no in range(20):
            H = G.copy()
            if round_no:
                drop = rng.integers(100,size=H.shape)<rng.integers(10,70)
                drop[np.ix_(c,c)] = False
                drop[np.ix_(V,V)] = False
                H[drop] = 0
                H[np.arange(len(t)),t] = 1
            if t39.codes(H) in seen:
                continue
            seen.add(t39.codes(H))
            assert t39.free(H,3) and t39.easy(H) and t39.reach(H,len(H)).all()
            assert sel_law(H,t)==(1,1,1)
            P = np.eye(len(H),dtype=np.int64)[t]
            p = np.isin(np.arange(len(H)),c).astype(np.int64)
            assert sum(p)==N and max(3*H@p+P.T@p)<=N
            score, _ = sel_value(H,t)
            raw = sel_price(H)
            assert min(score,raw)>=1
            tally[0] += 1
            tally[1] += int(score==1)
            tally[2] += int(raw==1)
            tally[3] += int(t39.prime(H))
            # Release all constraints and take the first eligible sink.
            z = np.argmax(H&(H@H.T==0),axis=1)
            if not np.array_equal(t,z):
                sel_law(H,z)
                assert sel_value(H,z)[0]>=1
                tally[4] += 1
    return tally

def sel_price(A):
    n = len(A)
    R = np.block([[3*A,np.eye(n,dtype=np.int64)],[-t39.gap(A),A.T]])
    rhs = np.r_[np.ones(n,dtype=np.int64),np.zeros(n,dtype=np.int64)]
    cost = 1-rhs
    sol = t39.lp(cost,-R,-rhs)
    assert sol.success
    b,u,v = np.split(np.eye(4*n+1,dtype=np.int64),[1,2*n+1])
    L = np.vstack([R@u-rhs[:,None]*b, cost[:,None]*b-R.T@v])
    w = t39.vertex(L,(cost@u-rhs@v)[None,:],np.r_[1,sol.x,-sol.ineqlin.marginals])
    assert min(L@w)>=0 and min(w)>=0 and w[0]>0 and cost@u@w==rhs@v@w
    return Q(cost@u@w,w[0])

def sel_hunt():
    rng = np.random.default_rng(430031)
    seen = set()
    cases = set()
    low = [Q(100),Q(100)]
    count = [0,0,0,0,0]
    for width,depth,mode in [(3,4,0),(3,8,1),(3,6,2),(4,4,1),(5,5,2),(6,7,0)]:
        base,t,S,D = sel_seed(width,depth,mode)
        A = base.copy()
        n = len(A)
        keep = np.zeros(n,dtype=bool)
        keep[S] = True
        keep[D[t[D]!=4]] = True
        current = Q(100)
        for step in range(42):
            H = A.copy()
            if step:
                H[(base==0)&(rng.integers(100,size=H.shape)<8)] = 0
                # Try long joins and new incomparabilities, preserving the
                # protected selections throughout each accepted mutation.
                found = 0
                for a in rng.permutation(np.flatnonzero(((H==0)&~t39.reach(H,2).T).ravel()))[:46]:
                    i,j = divmod(int(a),n)
                    if H[j]@H[:,i]:
                        continue
                    H[i,j] = 1
                    if (H[keep]*H[t[keep]]).any() or not t39.easy(H):
                        H[i,j] = 0
                    else:
                        found += 1
                    if found>=7:
                        break
            code = t39.codes(H)
            if code in seen:
                continue
            seen.add(code)
            assert t39.free(H,3) and t39.easy(H) and t39.reach(H,n).all()
            sinks = H & (H@H.T==0)
            assert sinks.any(1).all()
            z = np.array([rng.choice(np.flatnonzero(row)) for row in sinks]) if step else t.copy()
            z[keep] = t[keep]
            val = sel_price(H)
            assert val>=1
            low[0] = min(low[0],val)
            count[0] += int(val==1)
            for k in range(3):
                key = (code,tuple(z))
                if key in cases:
                    break
                cases.add(key)
                events = sel_law(H,z)
                count[1] += int(all(events))
                score,x = sel_value(H,z)
                assert score>=1
                low[1] = min(low[1],score)
                count[2] += int(score==1)
                count[3] += int(k>0)
                count[4] += int(score<val)
                if k!=2:
                    for i in np.flatnonzero(~keep):
                        j = max(np.flatnonzero(sinks[i]),key=lambda j:x[j])
                        if x[j]>x[z[i]]:
                            z[i] = j
            energy = score+val/10
            if energy<=current or (energy-current)*int(rng.integers(1,101))<=Q(42-step,5):
                current,A = energy,H
    return len(seen),len(cases),count,low


def sel_check():
    x,y,z = sp.symbols("x y z")
    f = x*x+y*y-x*y
    g = f+z*z-(x+y)*z
    assert sp.expand(f-x*x/4-(y-x)**2-x*(y-x/4))==0
    assert sp.expand(f-x*x/4-(y-x/2)**2-x*x/2)==0
    assert sp.expand(g-(y-x-z)**2-(y-x-z)*(x+z)-(x-z)**2-x*z)==0
    assert sp.expand(2*g-(x-y)**2-(y-z)**2-(x-z)**2)==0
    assert sp.expand(4*(f-(x*x+y*y)/4)-2*(x-y)**2-x*x-y*y)==0
    data = sel_hunt()
    assert data==(252,410,[0,406,0,158,410],[Q(2),Q(31,27)])
    core = sel_core()
    assert core==[60,3,0,51,54]
    print("Selector graphs, policies, counts, minima, lifted cores",data,core,flush=True)



# Section 7. Diverse exact first-round search and interval inverse certificates.
def pr_extension(d,labels,rng):
 n=3*d+1
 B=t39.interval(n,d)
 I=np.r_[np.arange(n),np.array(labels,dtype=np.int64)]
 A=B[np.ix_(I,I)].copy()
 A[n:, :n]+=np.eye(n,dtype=np.int64)[labels]
 A[n:,n:] *= rng.integers(0,2,size=(len(labels),len(labels)))
 for i in range(n,len(A)):
  for j in range(n,i):
   if I[i]==I[j]:A[i,j]=rng.integers(2)
 return A

def pr_classes(A):
    # Small isomorphism invariants, for a lower bound on diversity only.
    return tuple(sorted(zip(map(int,A.sum(0)),map(int,A.sum(1)),
                             map(int,np.diag(np.linalg.matrix_power(A,4))))))

def pr_batch(A,w,model):
    L,E,d,b,x,y,s=model
    n=len(A)
    mask=np.zeros(2*n,dtype=bool)
    faces=np.vstack((s,y))
    # Reuse a whole certified primal point across original face tests.
    work=[w]
    for j,f in enumerate(faces):
        if any(f@z==0 for z in work):
            continue
        v=t39.solve(L,np.vstack((E,f)),d,True)
        if v is None:
            mask[j]=True
        else:
            work.append(v)
    B=np.vstack((y,s))[mask]
    assert len(B) and t39.solve(L,np.vstack((E,B)),d) is None, t39.codes(A)
    singles=[i for i,g in enumerate(B) if t39.solve(L,np.vstack((E,g)),d) is None]
    return int(sum(mask[:n]&mask[n:])),len(singles),len(B),mask

def pr_hunt():
    from collections import Counter
    rng=np.random.default_rng(431473)
    seen=set()
    tested=Counter()
    passed=Counter()
    signatures=set()
    diverse=set()
    reached=set()
    scores=Counter()
    base=t39.masks((6,92,24,368,96,449,384,773,513,23))
    seeds=[]
    def test(A,kind):
        if not t41.pr_admissible(A):
            return
        key=t39.codes(A)
        if key in seen: return
        seen.add(key)
        tested[kind]+=1
        reached.add(len(A))
        model=t41.pr_model(A)
        w=t39.solve(*model[:3])
        if w is None: return
        p,s,f,mask=pr_batch(A,w,model)
        signatures.add(pr_classes(A))
        if p==0: diverse.add(pr_classes(A))
        passed[kind]+=1
        scores['double']+=int(p>0)
        scores['multiple']+=int(s==0)
        scores['forces']+=f
        if kind in ('interval','star'):
            r=3*((len(A)-3)//3)+1
            assert mask[r:len(A)].all() and not mask[:r].any() and not mask[len(A)+r:].any()
        return (p,s,f)
    score=test(base,'pair')
    seeds.append((base,score))
    for n in range(10,21):
        for _ in range(6):
            test(t39.saturate(t39.interval(n),3,rng),'saturated')
        for p in (2,3):
            if n%p==0:
                for _ in range(4):
                    test(t39.orbits(n,p,3,rng),'orbits')
        if n>=12:
            d=(n-3)//3
            r=3*d+1
            found=0
            for _ in range(32):
                labels=rng.integers(0,r,size=n-r)
                A=pr_extension(d,labels,rng)
                score=test(A,'interval')
                if score is not None:
                    seeds.append((A,score))
                    found+=1
                    if found>=2: break
    for d in (3,4,5):
        for labels in [[0,d-1],[0,1],[0,2],[0,d-1,d],[0,d-2,d-1,d]]:
            # Distinct positions required.
            if len(set(labels))!=len(labels): continue
            A=pr_star(d,labels,[(0,j) for j in range(1,len(labels))])
            test(A,'star')
    for A,score in seeds:
        n=len(A)
        for step in range(4):
            seen_here=0
            for ij in rng.permutation(n*n)[:80]:
                i,j=divmod(int(ij),n)
                if i==j: continue
                G=A.copy()
                G[i,j]^=1
                if step%2==1 and n>=12:
                    r=3*((n-3)//3)+1
                    # Reattach one exterior vertex to a new location of the
                    # original interval. Fall back to a toggle after any core edit.
                    if np.array_equal(A[:r,:r],t39.interval(r,(r-1)//3)):
                        labels=[]
                        for j1 in range(r,n):
                            ix=np.flatnonzero(A[j1,:r] & (1-np.roll(A[j1,:r],1)))
                            if len(ix)!=1:break
                            labels.append(int(ix[0]))
                        if len(labels)==n-r:
                            labels[int(rng.integers(n-r))]=int(rng.integers(r))
                            G=pr_extension((r-1)//3,labels,rng)
                pre=len(seen)
                trial=test(G,'edit')
                seen_here+=len(seen)-pre
                if trial is not None:
                    cost=lambda u:(2*n+1)**2*u[0]+(2*n+1)*u[1]+u[2]
                    change=cost(trial)-cost(score)
                    if change<=0 or int(rng.integers(10**6))*(4-step+change)<10**6*(4-step):
                        A,score=G,trial
                    break
                if seen_here>=4: break
    assert reached==set(range(10,21))
    assert (sum(tested.values()),sum(passed.values()),scores['double'],scores['multiple'],
            scores['forces'],len(signatures),len(diverse))==(264,27,2,0,412,17,16)
    assert [passed[k] for k in ('interval','star','pair','orbits','edit')]==[8,5,1,1,12]
    print("Prime stress",tested,passed,scores,len(signatures),len(diverse),flush=True)

def pr_star(d,labels,missing):
 n=3*d+1
 B=t39.interval(n,d)
 I=np.r_[np.arange(n),np.array(labels,dtype=np.int64)]
 A=B[np.ix_(I,I)].copy()
 A[n:, :n]+=np.eye(n,dtype=np.int64)[labels]
 for i,j in missing:
  assert A[n+i,n+j]
  A[n+i,n+j]=0
 return A

def pr_check():
    # Universal aggregate algebra. X=1+p.(b+e), Y=X-p.(b+kv).
    q,h,k,N,J=sp.symbols('q h k N J')
    q=k+1
    h=k-1
    a,t,u,y,mi,mo,fg,ei,sl=sp.symbols('a t u y mi mo fg ei sl')
    # a-u-ky is at least t + q/h * (mi+mo) for the chosen vertex.
    assert sp.cancel((ei+k*a+t+q*fg-q*mo) -
        (ei+a+k*t+h*(u+k*y)+q*fg+q*mi) -
        h*(a-u-k*y-t-q/h*(mi+mo)))==0
    D,Y,R,e,b,v,W=sp.symbols('D Y R e b v W')
    # If U=B^-1, weighted core inverse gives D-Y.
    ue,ub,ve,vb,vv,p,g=sp.symbols('ue ub ve vb vv p g')
    D=p+ue+ub
    R=(k+q*g)*p-ve-k*vb-h*k*vv
    assert sp.expand(k*D-R-(k*ue+ve+k*(ub+vb)+h*k*vv-q*p*g))==0
    def pos(poly):
        pp=sp.Poly(sp.cancel(poly).as_numer_denom()[0].subs(k,J+3),J)
        assert all(c>=0 for c in pp.all_coeffs()) and pp.TC()>0
    pos(q*h-k)
    # Every k consecutive terms after the first window contract their
    # oscillation by at most theta, from common weights j/k^2.
    theta=(k-1)/(2*k)
    C=1+7*(k-1)**2/(4*k*(3*k-1))
    assert sp.simplify(1+q*sp.Rational(7,4)/k*theta**2/(1-theta**2)-C)==0
    assert sp.simplify(1-k*(k+1)/2/k**2-theta)==0
    assert 1+Q(1,1)+Q(1,2)+Q(1,6)+Q(1,24)*Q(5,4) < Q(11,4)
    pos(q*h-2*k*C-h*k/(2*k+3)**2)
    pos(q-2*C-h/(2*k+3)**2)
    pos(h-2*(C-1)-h/(2*k+3)**2)
    # Pseudoinverse diagonal from the root-of-unity filter.
    tail=sp.Symbol('tail')
    constant=1-sp.Integer(2)/q
    g1=2*h/(3*q)
    rhs=1-1/N+1/N**2-q/k*((N-1)/(q*N)+constant+tail-g1/N)
    assert sp.factor(rhs-(1/N**2-h/(3*k*N)-q/k*tail))==0
    # q=3 impulse response and safe rational bounds.
    z=sp.Symbol('z')
    assert sp.cancel(3/(2-z-z**2)-1/(1-z)-1/(2+z))==0
    assert Q(1,49)+Q(1,254)<Q(1,40)
    assert (Q(1,2)+Q(1,32))*Q(128,127)<Q(5,6)
    assert Q(1,2)+(Q(1,4)+Q(1,16))*Q(128,127)<Q(5,6)
    assert 2*Q(5,6)+2*Q(21,40)<3 and 4*Q(21,40)<3
    assert 4*Q(1,40)<1
    # Two-slack construction. Columns 2d and 3d, test positions 0 and 4d.
    x,eps=sp.symbols('x eps')
    def lim_u(j):
        return sp.Integer(j==0)-Q(1,2)-Q(-1,2)**j/2 if j>=0 else Q(1,2)
    M0=sp.Matrix([[2*lim_u(r-i)+lim_u(i-r) for r in (2,3)] for i in (0,4)])
    b0=sp.Matrix([-2*lim_u(-4),1-2*lim_u(0)])
    assert M0.det()!=0 and M0.inv()*b0==sp.Matrix([sp.Rational(8,9)]*2)
    # Exponential/geometric error variables for exactly the same limits.
    def sym_u(j):
        r=(-sp.Rational(1,2))**j*(eps if j<0 else 1)/(2*(1-eps))
        ans=int(j==0)-sp.Rational(1,2)+int(j<0)+j*x-x/6+x*x-r
        assert ans.subs({x:0,eps:0})==lim_u(j)
        return ans
    for i in range(-4,5):
        sym_u(i)
    for d in (4,5,7):
        n=3*d+1
        A=pr_star(d,[0,d-1],[(0,1)])
        assert t41.pr_admissible(A)
        U=(sp.eye(n)+3*sp.Matrix(A[:n,:n])).inv()
        for r in range(n):
            assert U[0,(r*d)%n]==sym_u(r).subs({x:sp.Rational(1,n),eps:(-sp.Rational(1,2))**n})
        M=2*U+U.T-sp.ones(n)*3/n**2
        j=d-1
        idx=[0,j]
        r=M.extract(idx,[2*d,3*d]).inv()*(sp.Matrix([0,1])-2*U.extract([j],idx).T)
        assert min(r)>0 and sum(r)<2
        t=sp.ones(n,1)/n
        v=sp.zeros(n,1)
        v[j]=sp.Rational(1,100*n)
        e=sp.zeros(n,1)
        e[2*d],e[3*d]=v[j]*r
        t+=U*e
        y=t-M*e-2*U.T*v-v
        w=sp.Matrix([1,*t,0,0,*y,0,v[j]])
        L,H,deficit,*_=t41.pr_model(A)
        assert min(w)>=0 and min(sp.Matrix(L)*w)>=0 and not any(sp.Matrix(H)*w)
        assert (sp.Matrix([deficit.tolist()])*w)[0]>0
    # Periodic multiplier. The nonconstant modes have the (q+1)-cycle inverse.
    r=k+2
    C0=sp.Symbol('C0')
    ne=sp.Symbol('ne')
    assert sp.cancel((k+1)*(C0-1/r**2+1/(r*ne))-(k+1)/(ne*r)-q*(C0-1/r**2))==0
    assert Q(2)*(Q(57,80)-Q(3,16))+2*(-Q(1,80)-Q(1,16)+Q(1,64))<1
    pos(h*h-q+k*q/r**2)
    print('All-q group subtraction, interval renewal and strict prime family verified',flush=True)
    pr_hunt()



# Turn 43, §6. Exterior mass for half-contact apexes.
def ap_target(d):
    """Blocks C,P,b,i,F,s. P is an arbitrary-size tight interval in the replay."""
    m = 3*d+1
    N = m+11
    G = np.zeros((N,N),dtype=np.int64)
    b = m+4
    i,f,s = b+1,b+2,N-1
    G[:4,:4] = G[f:s,f:s] = t39.interval(4)
    G[4:b,4:b] = t39.interval(m,d)
    G[4:b,b:i+1] = 1
    G[b:i+1,:4] = 1
    G[b,i] = G[b,s] = 1
    G[s,:4] = G[s,f:s] = G[f:s,4:b] = 1
    for j in range(4):
        G[[j,(j+1)%4],f+j] = 1
        G[f+j,(j+2)%4] = 1
    return G,f


def ap_symbolic():
    # All vectors below are per vertex. The predecessor block need only be
    # d-in/out regular. R and S are the outgoing and incoming quotient counts.
    d = sp.Symbol('d')
    m = 3*d+1
    sizes = sp.Matrix([4,m,1,1,4,1])
    R = sp.Matrix([[1,0,0,0,2,0],[0,d,1,1,0,0],[4,0,0,1,0,1],
                   [4,0,0,0,0,0],[1,m,0,0,1,0],[4,0,0,0,4,0]])
    S = sp.Matrix([[1,0,1,1,1,1],[0,d,0,0,4,0],[0,m,0,0,0,0],
                   [0,m,1,0,0,0],[2,0,0,0,1,1],[0,0,1,0,0,0]])
    assert sp.diag(*sizes)*R == S.T*sp.diag(*sizes)
    t = sp.Matrix([0,0,520*m,0,81*m-6,0])
    p = sp.Matrix([107*m-2,120,128*m+32,0,120*m,0])
    x = sp.Matrix([116*d+44,92,0,392*d+136,102*d+26,0])
    z = sp.Matrix([0,184,4*(3*m+2),0,0,632*d+208])
    o = sp.ones(6,1)
    a,b = t+R*(t+2*p)-o*sizes.dot(t),p+S*(p+2*t)-o*sizes.dot(p)
    u,v = x+S*x+2*R*z-o*sizes.dot(x),z+R*z+2*S*x-o*sizes.dot(z)
    def nn(r):
        return all(k>=0 for w in r for k in sp.Poly(w,d).all_coeffs())
    eps = 4*(3*m+2)
    assert nn([*t,*p,*x,*z,*(-u),*(-v)]) and sizes.dot(x+z)==920*m
    assert nn(a-eps*o) and nn([b[j]-eps for j in (0,1,3,5)])
    assert b[2]==eps-920*m and b[4]==eps-(552*m+48) and z[2]==eps
    # Opposite endpoint, all predecessor prices are a scaled packing.
    y = sp.Matrix([m*(26+66*d),4*(17+45*d),0,4*m*(21+57*d),m*(19+63*d),0])
    g = sp.Matrix([0,4*(29+81*d),0,0,m*(5+9*d),4*m*(33+93*d)])
    f1 = y+S*y+2*R*g-o*sizes.dot(y)
    f2 = g+R*g+2*S*y-o*sizes.dot(g)
    assert nn([*y,*g,*(-f1),*(-f2)])
    assert sp.expand(sizes.dot(y+g)-m*(552*m+48))==0
    assert sp.expand(4*g[4]-m*eps)==0
    assert sp.expand(sizes.dot(x.multiply_elementwise(a)+z.multiply_elementwise(b)))==0
    return d,(a,b,u,v,f1,f2),(t,p,x,z,y,g)


def ap_valid(G,n,w):
    return (t39.free(G,3) and t39.reach(G,len(G)).all()
            and np.array_equal(G[:n,:n],t39.interval(n))
            and list(np.flatnonzero(G[w-1]))==list(range(n))
            and list(np.flatnonzero(G[:,w-1]))==list(range(n,w-1))
            and max(G[:n,w:].sum(0))<=2)


def ap_pack(G,w):
    # Only the D restriction, with the first vector and all other z free.
    N = len(G)
    R = np.eye(N-w,dtype=np.int64)+3*G[w:,w:]-1
    M = np.vstack([t41.matrix_game(G,3).T,np.pad(R,((0,0),(N+w,0)))])
    L = np.pad(-M,((0,0),(1,0)))
    E = np.array([[-1]+[1]*(2*N)],dtype=np.int64)
    v = t39.solve(L,E,-E[0],weak=True)
    assert v is not None and min(v)>=0 and sum(v[1:])>0 and max(M@v[1:])<=0


def ap_hunt():
    # Mutate all non-apex, non-cycle arcs, then greedily complete where legal.
    rng = np.random.default_rng(430781)
    seen = set()
    for n,G,w in [(4,*ap_target(1)),(4,*t41.apex_graph(4)),(5,*t41.apex_graph(5))]:
        N = len(G)
        can = np.ones_like(G)
        can[:n,:n] = can[w-1,:] = can[:,w-1] = 0
        A = G
        for k in range(115):
            if k%10==0:
                A = G
            B = A*(1-(can & (rng.integers(100,size=G.shape)<(3+4*(k%5)))))
            for l in rng.permutation(np.flatnonzero((can*(1-B)).ravel())):
                i,j = divmod(int(l),N)
                if i==j or B[j,i] or B[j]@B[:,i]:
                    continue
                if i<n and j>=w and B[:n,j].sum()>=2:
                    continue
                B[i,j] = 1
            key = n,w,t39.codes(B)
            if key in seen or not t39.reach(B,N).all():
                continue
            assert ap_valid(B,n,w)
            ap_pack(B,w)
            seen.add(key)
            A = B
    return len(seen)


def ap_check():
    D,polys,inp = ap_symbolic()
    for d in (0,1,5):
        G,w = ap_target(d)
        assert ap_valid(G,4,w)
        M = t41.matrix_game(G,3)
        def expand(y):
            return np.repeat([int(a.subs(D,d)) for a in y],[4,3*d+1,1,1,4,1])
        t,p,x,z,y,g = map(expand,inp)
        a,b,u,v,f1,f2 = map(expand,polys)
        assert np.array_equal(M.T@np.r_[y,g],np.r_[f1,f2])
        assert max((np.eye(w-5,dtype=np.int64)+3*G[4:w-1,4:w-1]-1)@g[4:w-1])==0
        assert np.array_equal(M@np.r_[t,p],np.r_[a,b])
        assert np.array_equal(M.T@np.r_[x,z],np.r_[u,v])
        assert max((np.eye(5,dtype=np.int64)+3*G[w:,w:]-1)@z[w:])==0
        # At s the parent-free source rule applies, with B={b}.
        x1,z1 = np.zeros_like(x),np.zeros_like(z)
        x1[:4],x1[w-1],z1[w-2],z1[-1] = 5,4,12,8
        assert max(M.T@np.r_[x1,z1])<=0
    for n in (4,5):
        G,w = t41.apex_graph(n)
        assert ap_valid(G,n,w)
        N = len(G)
        x,z = np.zeros(N,dtype=np.int64),np.zeros(N,dtype=np.int64)
        x[:n],x[w-1],z[w-1],z[w:] = 8,2*n,5*n,n
        assert max(t41.matrix_game(G,3).T@np.r_[x,z])<=0
        assert 1+3*max(G[w:,w:].sum(1))<=N-w
        # The old certificates had nonuniform exterior mass.
        old = np.array([0,0,0,0,0,30,30] if n==4 else [1,5,0,28,21,28,0,0])
        previous = ([0, 0, 17, 22, 15, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 18, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 30, 30] if n==4 else
                    [32, 0, 0, 0, 0, 38, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 14, 0, 1, 5, 0, 28, 21, 28, 0, 0])
        assert max(t41.matrix_game(G,3).T@previous)<=0 and np.array_equal(previous[N+w:],old)
        assert max(old+3*G[w:,w:]@old)>sum(old)
        # Parent-free dominant block rule, coefficients multiplied by five.
        assert Q(2,n)+Q(2,5)<=1 and Q(4,n)<=1
        assert 2*(3*Q(1,3)+2)==6 and 2*3==6
    count = ap_hunt()
    assert count==196
    print("Half contacts: exact exterior price, both former obstructions repaired,",
          count,"strong D-packing samples",flush=True)


def inv_game(A,q):
    n = A.rows
    C = sp.eye(n)-sp.ones(n)
    return (A+C).row_join((q-1)*A).col_join(((q-1)*A.T).row_join(A.T+C))

def inv_aggregate(A,q,r,l):
    k,h,n = q-1,q-2,A.rows
    I,o = sp.eye(n),sp.ones(n,1)
    F = o*o.T-I-A-A.T
    K = I+q*A-o*o.T
    a,b = K*r,K.T*l
    assert sum(r)==sum(l)>0
    t,z = (k*l-r)/h,(k*r-l)/h
    u,v = t+k*z,z+k*t
    assert u==q*r and v==q*l and min(u)>=0 and min(v)>=0
    s = A*u+t-sum(t)*o
    ss = A.T*v+z-sum(z)*o
    pairing = u.dot(s)+v.dot(ss)
    assert pairing==q*(r.dot(a)+l.dot(b)-sp.Rational(k,h)*(r-l).dot(r-l))
    sq = lambda x:max(0,x)**2
    erased,correction,neg = 0,0,0
    for i in range(n):
        J = [j for j in range(n) if j!=i]
        sub = A.extract(J,J)
        tj,zj = t[J,:],z[J,:]
        uj,vj = u[J,:],v[J,:]
        assert min(sum(tj),sum(zj))>=0
        sj = sub*uj+tj-sum(tj)*o[J,:]
        ssj = sub.T*vj+zj-sum(zj)*o[J,:]
        assert sj==s[J,:]+t[i]*o[J,:]-A[J,i]*u[i]
        assert ssj==ss[J,:]+z[i]*o[J,:]-A.T[J,i]*v[i]
        erased += uj.dot(sj)+vj.dot(ssj)
        term = sum(t[j]**2+z[j]**2-sq(r[j]-a[j]-t[i]+q*A[j,i]*r[i])
                   -sq(l[j]-b[j]-z[i]+q*A[i,j]*l[i]) for j in J)
        correction += term
        gap = F.extract(J,J)
        E = sum(map(sq,tj-sj))+sum(map(sq,zj-ssj))-sum(tj)**2-sum(zj)**2
        E += (uj.dot(gap*uj)+vj.dot(gap*vj))/(q*h)
        neg -= q*h*E
        assert -q*h*E==2*(uj.dot(sj)+vj.dot(ssj))+q*h*term
    assert erased==(n-2)*pairing and neg==2*(n-2)*pairing+q*h*correction
    return neg

def inv_check():
    I,o = sp.eye(6),sp.ones(6,1)
    B = I.copy()
    for i,j,rate in [(0,1,2999),(1,2,2999),(2,3,2999),(3,0,2999),
                     (4,0,3000),(3,4,3000),(5,2,3000),(1,5,3000),
                     (4,1,1067),(0,5,1067),(2,4,1056),(5,3,1056),(4,5,600)]:
        B[i,j] = sp.Rational(rate,1000)
    A,K = (B-I)/3,B-o*o.T
    H = K.inv()
    assert min(H)>0 and A[1,2]*A[2,4]*A[4,1]>0
    e = 1/(1+sum(H))
    p,la = e*H*o,e*H.T*o
    assert B*p==o and B.T*la==o
    assert max(H[i,j]/H[j,i] for i in range(6) for j in range(6))==sp.Rational(2473286858879,393847757096)>6
    N,Np = -H.T*K,-H*K.T
    assert N*Np==I
    assert min((B.T+4*I/3)*H-4*o*la.T/(3*e))<0
    assert min(((B.T+4*I/3)*H)[2,:]+2*I[2,:]/3+I[4,:]-4*la.T/(3*e))>0
    assert [i for i in range(6) if A[2,i]]==[3,4] and max(B[4,3],B[4,4])==1
    assert inv_aggregate(A,3,p,la)<=0
    for C,D in ((B,H),(B.T,H.T)):
        lam = e*D.T*o
        # The defect identities do not assume that the sign holds on the control.
        T = 2*I/3+I[[4,5,4,0,0,2],:]
        defect = 3*o*o.T-C.T-4*I/3-T*C
        d1 = 4*o*lam.T/(3*e)-(C.T+4*I/3)*D-T
        assert defect*D==d1
        assert D.T*d1==lam*lam.T/(3*e**2)-4*D.T*D/3-D-D.T*T
        assert C*D==I+o*lam.T/e
        for j in range(6):
            r = D[:,j]
            assert max(r)/sum(r)<sp.Rational(1,3) and r.dot(r)/sum(r)**2<sp.Rational(1,4)
            g = (C-o*o.T).T*r
            X = (C-I)/3
            for i in range(6):
                J = [l for l in range(6) if l!=i]
                exact = (sum(max(0,sum(r)-3*v)**2 for v in X.extract(J,J)*r[J,:])
                         +3*r[J,:].dot((o*o.T-I-X-X.T).extract(J,J)*r[J,:])-sum(r)**2)
                bound = -2*D[j,j]+2*r[i]*(int(i==j)+2*g[i])+(9*X[:,i].dot(X[:,i])-1)*r[i]**2
                assert bound>=exact>=0
    x,z = H.T*(I[:,4]-2*I[:,5]),H*(I[:,5]-2*I[:,4])
    x,z = x/sum(x),z/sum(z)
    U,V = K.T*x,K*z
    assert min(x)>0 and min(z)>0 and max(U+2*V)<=0 and max(2*U+V)<=0
    a,b = U.applyfunc(lambda w:max(0,w)),V.applyfunc(lambda w:max(0,w))
    assert a.dot(b)==0 and min(H.T*(a-2*b)-x)>=0 and min(H*(b-2*a)-z)>=0
    assert a.dot((H-4*H.T)*b)>=max(a.dot(z+2*x),b.dot(x+2*z))>0
    assert min(N*z-2*x)>=0 and min(Np*x-2*z)>=0
    assert min(N.applyfunc(lambda w:max(0,w))*Np.applyfunc(lambda w:max(0,w))*x-4*x)>=0
    # Test the corrected LP by its zero-cost converse and exact weak duals.
    M = inv_game(A,3)
    L = np.array(3000*M,dtype=np.int64)
    assert sp.Matrix(L)==3000*M
    c = np.eye(13,dtype=np.int64)
    sol = t39.solve(L@c[1:]-c[0],np.empty((0,13),dtype=np.int64),c[0],weak=True)
    assert sol is not None and min(M*sp.Matrix(sol[1:]))>0
    for i in range(6):
        J = [j for j in range(12) if j%6!=i]
        R = L[np.ix_(J,J)]
        E = np.array([[-1]+[1]*10],dtype=np.int64)
        w = t39.solve(np.column_stack((np.zeros(10,dtype=np.int64),-R.T)),E,
                      np.eye(11,dtype=np.int64)[0],weak=True)
        assert w is not None and max(R.T@w[1:])<=0 and sum(w[1:])==w[0]>0
        g = sp.zeros(12,1)
        for j,v in zip(J,w[1:]):
            g[j] = sp.Rational(v,w[0])
        x,y = g[:6,:],g[6:,:]
        omitted = K.T*x+K*y
        eta = omitted[i]
        loss = eta*I[:,i]-omitted
        assert min(loss)>=0 and eta<=2
        assert x+H.T*loss==N*y+eta*H.T[:,i] and y+H*loss==Np*x+eta*H[:,i]
    B[0,5],B[4,5] = sp.Rational(1076,1000),sp.Rational(2160,1000)
    A,K = (B-I)/3,B-o*o.T
    assert min(K.inv())>0
    t,z = sp.Matrix([828750,769165,821833,826720,0,57941]),sp.Matrix([824933,824332,775271,828392,0,52910])
    scores = inv_game(A,3)*t.col_join(z)
    assert min(scores)>99 and t[4]==z[4]==0
    r,l,d = (t+2*z)/3,(z+2*t)/3,(z-t)/3
    sig = sum(r-l+d)
    assert r-l-d==sp.zeros(6,1) and r[4]==l[4]==d[4]==0
    assert scores==(K*r+sig*o-2*d).col_join(K.T*l-sig*o+2*d)
    # Signed, unequal inputs of equal mass. Test the identity even outside girth.
    for q in (3,4,5,9):
        r,l = sp.Matrix([9,3,7,1,6,2]),sp.Matrix([1,5,2,9,4,7])
        inv_aggregate(A,q,r,l)
    q,s,t,h,j,m,d,g,u,f = sp.symbols('q s t h j m d g u f')
    k = q-1
    assert sp.expand((q-1)**2-1-q*(q-2))==0
    assert sp.cancel((k*t-1)/(k-t)-t-(t*t-1)/(k-t))==0
    assert (3*Q(9,16)-1)/(3-Q(9,16))==Q(11,39)
    # Erase a coordinate of H[:,j] and bound its surviving residual by the
    # unshifted linear residual. Verify the general H5 formula.
    h = q-2
    val = -2*f-2*u*(h*s-j-g)+h*u*u+2*h*u*(g+s-u)+h*q*q*d*u*u
    assert sp.expand(val+2*f-2*u*(j+k*g)-h*(q*q*d-1)*u*u)==0
    print("Girth defects, comparison, signed aggregate, full and common-zero controls OK",flush=True)


def ap_pentagon():
    # Common-predecessor minimax proof, affine budgets on p(P)+p(B)=1.
    a,b = sp.symbols("a b")
    assert sp.expand(6*a+3*b-5*(a+b/3)-(a+b)-b/3)==0
    assert min(Q(3)-Q(8,3),Q(6)-Q(8,3))>=0
    assert 6+2*3<=12 and 8+3<=11 and 2*(3+3)<=12 and 4+2*3<=12
    # Five rotations for the single-parent exterior theorem.
    for j in range(5):
        x = np.roll([9,8,8,8,3],j)
        z = np.roll([0,0,0,0,2],j)
        for v in range(5):
            y = x[(v-1)%5]+8
            w = z[(v+1)%5]+12*(v==j)
            assert x[v]+y+2*w<=44 and z[v]+w+2*y<=34
        for P in product(range(2),repeat=5):
            if sum(P)>2: continue
            for O in product(range(2),repeat=5):
                if any(O[i] and (P[i] or P[(i+1)%5]) for i in range(5)): continue
                U,W = x@P,z@O
                assert U<=17 and (U!=17 or W==0)
                assert U+2*W<=44 and 2*U+W<=34
    assert 2*(2+12+Q(20,3))<=44 and 2*22<=44 and 14+2*9<=34


def ap_forced():
    """Extra adversaries with forced exterior law, separated by construction."""
    rng = np.random.default_rng(434252)
    seen = set()
    totals = [0,0]
    for n in (4,5):
        for d in (1,2):
            m = 3*d+1
            w = n+m+1
            for family in (0,1):
                b = w+(1 if not family else 0)
                s = b+(1 if not family else 0)
                f,N = s+1,s+1+n
                for trial in range(30):
                    G = np.zeros((N,N),dtype=np.int64)
                    G[:n,:n] = G[f:,f:] = t39.interval(n)
                    G[n:w-1,n:w-1] = t39.interval(m,d)
                    G[n:w-1,w-1] = 1
                    G[w-1,:n] = G[s,f:] = 1
                    if family:
                        G[[0,1+trial%2],s] = 1
                    else:
                        G[w,b] = G[b,s] = 1
                        G[f:,w] = 1
                    for j in range(n):
                        G[[j,(j+1)%n],f+j] = 1
                    if trial%3==0:
                        G[f:,n:w-1] = 1
                    for pair in rng.permutation(N*N):
                        i,j = divmod(int(pair),N)
                        if i==j or i==w-1 or j==w-1 or (i<n and j<n): continue
                        if G[i,j] or G[j,i] or G[j]@G[:,i]: continue
                        if i<n and j>=w and G[:n,j].sum()>=2: continue
                        G[i,j] = 1
                    key = (n,w,t39.codes(G))
                    if key in seen or not t39.reach(G,N).all(): continue
                    seen.add(key)
                    assert ap_valid(G,n,w)
                    if family:
                        assert G[w,w+1:].all()
                    elif n==4:
                        # C4 with its last cell expanded to a square.
                        l = np.array([4,4,4,1,1,1,1],dtype=np.int64)
                        B = np.eye(len(l),dtype=np.int64)+3*G[w:,w:]
                        assert (B@l==sum(l)).all() and (B.T@l==sum(l)).all()
                    ap_pack(G,w)
                    totals[family] += 1
    print("Additional exterior stress, four-layer and dominant",totals,flush=True)
    return totals

def main():
    sel_check()
    rad_check()
    price_check()
    inv_check()
    ap_check()
    ap_pentagon()
    assert ap_forced()==[120,94]
    pr_check()
    print("Turn 43 Track A exact replay passed.",flush=True)

if __name__ == "__main__":
    main()
