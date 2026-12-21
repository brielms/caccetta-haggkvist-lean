"""Turn 21, Track B. Offline, single-threaded. All accepted signs are rational.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn21_trackB_lab.py
"""
from fractions import Fraction as F
from collections import Counter
import numpy as np
import dag_turn18_trackB_lab as prev
from dag_turn18_trackB_lab import old,eye,one,interval,lex,cut
from dag_turn15_trackB_lab import solve,free_strong

def margins(w,z,q):
    W=sum(w)
    h=q-2
    d=W-q
    mu=W-2
    l=min(z)
    S=w@((z-mu)**2)
    L=sum(w*np.maximum(z-mu,0))
    assert 2*L==w@abs(z-mu)
    tau=mu+S/(W*(mu-l)) if S else mu
    B=(2*d-h*S/(l*tau))/(q*mu)
    Phi=1-F(h,q)*sum(w/z)
    assert Phi-B==F(h,q)*sum(w*(z-l)*(z-tau)**2/z)/(l*tau**2)
    flow=2*d-h*L*(1/l-1/(mu+1))
    return d,B,Phi,flow,L,S

def wrap(q,k):
    A=np.zeros((2,2),int)
    for i in range(k):
        A=lex(interval(q+1),[A]+[np.zeros((1,1),int)]*q)
    return A

def compressed(R,q):
    return np.maximum(R.max(-2),q*R.diagonal(axis1=-2,axis2=-1))

def metrics(R,q,obj,thin=False):
    h=q-2
    n=R.shape[1]
    w=compressed(R,q)
    z=w.sum(1)[:,None]-1-(w[:,None,:]@R)[:,0,:]/w
    d=w.sum(1)-q
    mu=d+h
    l=z.min(1)
    mv=lambda A,u:(A@u[:,:,None])[:,:,0]
    if obj=='A3':
        v=q-h*(w/z).sum(1)
    elif obj=='B':
        V=(w*(z-mu[:,None])**2).sum(1)
        tau=mu+V/np.maximum(1.e-20,(d+q)*(mu-l))
        v=2*d-h*V/(l*tau)
    elif obj=='flow':
        L=(w*abs(z-mu[:,None])).sum(1)/2
        v=2*d-h*L*(1/l-1/(1+mu))
    elif obj=='M':
        Z=np.eye(n)-R
        Z[:,:,0]=1
        v=np.linalg.solve(Z,(z-h)[:,:,None])[:,0,0]
    elif obj=='A1':
        v=1-abs(np.linalg.eigvals(h*R/z[:,:,None])).max(1)
    elif obj=='R3':
        v=mv(R,mv(R,mv(R,z-h))).min(1)
    elif obj=='E':
        high=z>h
        Z=z[:,:,None]*np.eye(n)-h*R
        u=np.linalg.solve(np.where(high[:,:,None],Z,np.eye(n)),(~high)[:,:,None].astype(float))
        v=(w*(Z@u)[:,:,0]).sum(1)
        v=np.where(high.all(1),2+l-h,v)
    elif obj in ('A2','cut'):
        N=z[:,:,None]*np.eye(n)-h*R
        T=N*np.sqrt(w[:,:,None]/w[:,None,:])
        T=(T+T.swapaxes(1,2))/2
        if obj=='A2':
            v=np.linalg.eigvalsh(T)[:,0]
        else:
            u=np.linalg.eigh(T)[1][:,:,0]
            rank=np.argsort(np.argsort(-abs(u)/np.sqrt(w),axis=1),axis=1)
            X=(rank[:,None,:]<=np.arange(n)[None,:,None]).astype(float)
            v=(((X*w[:,None,:])@N*X).sum(2)/mv(X,w)).min(1)
    else:
        raise ValueError(obj)
    v=v/np.maximum(1.e-9,d)
    return np.where((d<1.e-8)|((d>.005)&thin),np.inf,v)

def rational(R,q):
    A=np.where(R>0,np.maximum(1,np.rint(R*10**10)),0).astype(np.int64).astype(object)
    R=A*F(1)/A.sum(1)[:,None]
    w=compressed(R,q)
    return R/w,w

def attack(R,q,obj,rng,steps,thin=False):
    n=len(R)
    mask=R>0
    R=np.where(mask,np.maximum(R,2.e-9),0.)
    R/=R.sum(1)[:,None]
    A=np.argwhere(mask)
    best=cur=metrics(R[None],q,obj,thin)[0]
    record=R
    b=18
    for step in range(steps):
        P=np.repeat(R[None],b,axis=0)
        I,J=A[rng.integers(len(A),size=b)].T
        h=np.arange(b)
        k=np.argmax(mask[I]*rng.random((b,n)),axis=1)
        v=R[I,J]*rng.choice([.01,.1,.45,.9,.9999,1.],size=b)
        if thin: v*=10.**rng.uniform(-7,-1,size=b)
        P[h,I,J]-=v
        P[h,I,k]+=v
        # Cap and equalize cells against the other entries of their column.
        w=compressed(R,q)
        for t in range(5):
            i=I[t]
            costs=np.where(np.arange(n)==i,w/q,w)*mask[i]
            j=J[t]
            if t<3:
                cap=min(costs[j],1.)
                f=(cap-R[i,j])/max(1-R[i,j],1.e-15)
                P[t,i]=(1-f)*R[i]
                P[t,i,j]=cap
            else:
                order=np.argsort(-rng.random(n)*mask[i])
                vals=costs[order]
                v=np.minimum(vals,np.maximum(1-(np.cumsum(vals)-vals),0))
                P[t,i,order]=v
        scales=10.**rng.uniform(-6 if thin else -3,-1 if thin else .35,(4,1,1))
        P[-4:]=R*np.exp(np.clip(scales*rng.normal(size=(4,n,n)),-8,8))
        P=np.where(mask,np.maximum(P,2.e-9),0.)
        P/=P.sum(2)[:,:,None]
        score=metrics(P,q,obj,thin)
        j=score.argmin()
        if score[j]<cur+.002*(1-step/steps)**2*rng.exponential():
            cur,R=score[j],P[j]
            if cur<best: best,record=cur,R
    return best,record

def seeds():
    for name,q,K,cap in prev.starts():
        K=K.astype(float)
        w=np.linalg.solve(K,np.ones(len(K)))
        yield name,q,K*w,cap is not None
    for q in (3,4,5,6,8):
        n=q+1
        for r in (1,2):
            B=lex(interval(n),[interval(q+1) if i<r else np.zeros((1,1),int)
                                 for i in range(n)])
            K=B+np.eye(len(B))/q
            w=np.linalg.solve(K,np.ones(len(K)))
            yield 'blocks'+str(r),q,K*w,q==5
        for mode in (0,1):
            A=lex(interval(n),[np.array([[0,1],[0,0]])]+[np.zeros((1,1),int)]*q)
            K=A+np.eye(len(A))/q
            if mode:
                K[0,2]=.02
                K[-1,1]=.02
            yield 'split'+str(mode),q,K/K.sum(1)[:,None],False
        for r in (2,3):
            A=interval(q*r+1,r)
            R=(q*A+np.eye(len(A)))/(q*r+1)
            yield 'interval'+str(r),q,R,q==5

def verify(K,w,q,compressed_only=False):
    n=len(w)
    h=q-2
    assert (K@w==1).all() and min(w)>0 and K.min()>=0 and K.max()<=1
    assert max(K.diagonal())<=F(1,q)
    assert free_strong(K>eye(n),q)
    R=K*w
    if compressed_only: assert (w==compressed(R,q)).all()
    y=solve(K.T,one(n))
    z=sum(w)-1-K.T@w
    assert min(z)>0 and sum(w)==sum(y)
    d,B,Phi,flow,L,S=margins(w,z,q)
    assert d>=0 and B>=0 and Phi>=0
    flags=Counter({'total':1,'left_neg':int(min(y)<0),'left_zero':int(min(y)==0),
                   'flow_neg':int(flow<0),'low':int(min(z)<=h)})
    N=np.diag(z)-h*R
    H=(w[:,None]*N+N.T*w)/2
    assert H.sum()==sum(w)*d
    if d==0:
        assert (z==h).all() and (H.sum(1)==0).all()
        flags['tight']=1
        return flags
    assert old.positive(N)
    T=eye(n)-R
    T[:,0]=1
    u=old.scaled(np.linalg.solve(T.astype(float),(z-h).astype(float)))
    u[0]=0
    if min((z-h)*10**24+R@u-u)<=0:
        pi=prev.stationary(R)
        assert min(pi)>0 and pi@(z-h)>=0 and (pi@R==pi).all()
    if q==3: assert min(R@(R@(R@(z-h))))>=0
    high=z>h
    if not high.all():
        v=one(n)
        if high.any():
            v[high]=solve(N[np.ix_(high,high)],-N[np.ix_(high,~high)].sum(1))
        assert min(v)>0 and ((N@v)[high]==0).all() and w@(N@v)>=0
    assert cut(H)==0
    if q<=4 or (q==5 and d<=F(1,100)):
        assert old.positive(H)
    return flags

def sweep():
    rng=np.random.default_rng(21777)
    counts=Counter()
    cases=Counter()
    for index,(name,q,R,thin) in enumerate(seeds()):
        objs=['B','flow','A3','M','A1','cut','E']
        if q<=4 or q==5 and thin: objs+=['A2']
        if q==3: objs+=['R3']
        for obj in objs:
            best,rec=attack(R,q,obj,rng,65,thin)
            K,w=rational(rec,q)
            try:
                obs=verify(K,w,q,True)
            except Exception:
                print('CHECK',index,name,q,obj,best,flush=True)
                raise
            if thin:
                assert sum(w)-q<F(51,10000)
                obs['thin']+=1
                if q==5: obs['thin5']+=1
            counts.update(obs)
            cases[q]+=1
        if index%10==0: print(index,counts,flush=True)
    print('compressed sweep',cases,counts,flush=True)


def polarization():
    from itertools import combinations,product
    from sympy import Matrix
    U=eye(4)
    A=3*U+np.roll(U,1,axis=0)
    M=np.vstack([U,A])
    vertices=set()
    for I in combinations(range(8),4):
        B=M[list(I)]
        if Matrix(B.tolist()).det()==0: continue
        for b in product(*[((0,1) if i<4 else (1,)) for i in I]):
            a=solve(B,np.array(b,object))
            if min(a)>=0 and max(a)<=1: vertices.add(tuple(a))
    pairs=0
    best=F(0)
    for sig in product((-1,1),repeat=4):
        V=np.array([a for a in vertices if min(sig*(A@a-1))>=0],object)
        w=np.maximum(1-np.roll(V,1,axis=1),3*V)
        d=w.sum(1)-3
        assert min(d)>=0
        for i in range(len(V)):
            for j in range(i+1):
                G=w[i]*(1-V[j])+w[j]*(1-V[i])
                L=sum(abs(G-np.roll(G,1)))/2
                assert 5*L<=6*(d[i]+d[j])
                if L: best=max(best,L/(d[i]+d[j]))
                pairs+=1
    assert best==F(6,5)
    print('four-cycle vertices, pairs',len(vertices),pairs,flush=True)

def wrap_certificates():
    for q,k in [(3,6),(4,8),(5,10),(6,12)]:
        A=wrap(q,k)
        K=A+F(1,q)*eye(len(A))
        w=solve(K,one(len(A)))
        y=solve(K.T,one(len(A)))
        assert min(w)>0 and min(y)>0 and free_strong(A,q)
        assert (compressed(K*w,q)==w).all()
        z=sum(w)-1-K.T@w
        d,B,Phi,flow,L,S=margins(w,z,q)
        assert B>0 and flow<0 and d>0
        N=q*10**40+2
        J=(eye(len(K))+q*A)*(N-1)
        assert all((int(t)-1)%q==0 and q+1<=t<N for t in J.diagonal())
        a=F(N-1,N)
        assert (K*a==J*F(1,q*N)).all()
        X=w/a
        Z=sum(X)-1-(K*a).T@X
        assert ((K*a)@X==1).all() and ((K*a).T@(y/a)==1).all()
        D,b,phi,f,l,s=margins(X,Z,q)
        assert b>0 and f<0
        print('flow wrap',q,k,len(A),'floor 1e6 times direct and prime normalized margins',
              int(10**6*flow//d),int(10**6*f//D),flush=True)


def split_polynomial(q):
    from collections import defaultdict
    from math import lcm,comb
    n=q+1
    h=q-2
    def point(i):
        A=F(3*n) if i==n else F(0)
        D=[F(3*n,q) if j==i else F(0) for j in range(n)]
        D[1]+=A/q
        y=F(0)
        for u in D: y=1+u-y/q
        y/=1-F(-1,q)**n
        x=[]
        for u in D:
            y=1+u-y/q
            x.append(y)
        assert all(x[i]+x[i-1]/q==1+D[i] for i in range(n))
        return [A]+x
    V=[point(i) for i in range(-1,n)]
    extra=point(n)
    assert extra[1]<extra[0]
    for v in V[:]:
        B=v[1]-v[0]
        if B>0:
            r=B/(B-extra[1]+extra[0])
            V.append([(1-r)*a+r*b for a,b in zip(v,extra)])
    assert len(V)==2*q+3
    G=[]
    for v in V:
        scale=q*lcm(*(a.denominator for a in v))
        assert all((a*scale)%q==0 for a in v)
        G.append([scale]+[int(a*scale) for a in v])
    def lin(f):
        return {1<<(4*i):f(v) for i,v in enumerate(G)}
    def add(P,Q,k=1):
        T=P.copy()
        for i,x in Q.items():
            T[i]=T.get(i,0)+k*x
        return T
    def mul(P,Q):
        T=defaultdict(int)
        for i,x in P.items():
            for j,y in Q.items(): T[i+j]+=x*y
        return dict(T)
    A=lin(lambda g:g[1])
    B=lin(lambda g:g[2]-g[1])
    x=[lin(lambda g,i=i:g[i+2]) for i in range(n)]
    weights=[A,B]+x[1:]
    M=lin(lambda g:sum(g[2:])-g[0])
    D=[lin(lambda g,i=i:g[i+2]-g[0]+g[2+(i-1)%n]//q) for i in range(n)]
    Z=[]
    for i,W in enumerate(weights):
        prev=x[-1] if i==0 else add(x[-1],A) if i==1 else x[i-2]
        Z.append(add(add(M,prev,-1),{k:a//q for k,a in W.items()},-1))
    J=add({},mul(A,B),q-2)
    for i in range(n):
        J=add(J,mul(x[i],D[(i+1)%n]),q)
    P={0:q*q}
    Q={0:1}
    for z,w in zip(Z,weights):
        P=add(mul(P,z),mul(Q,w),-h*q)
        Q=mul(Q,z)
    P=add(mul(P,mul(M,M)),mul(J,Q),h)
    assert len(P)==comb(len(G)+q+3,q+4) and min(P.values())>=0
    print('split polynomial',q,len(G),len(P),'zero',sum(x==0 for x in P.values()))

def split_all():
    def f(m,v):
        return m-v if 2*v<=m else m*m/(4*v)
    for q in (5,6):
        h=q-2
        E=F(h,q+1)+F(1,q*q)
        def cost(v):
            return (q+1)*h*(1/(h-min(v,E))-1/(h+1+v/(q+1)))
        def val(v):
            return F(1,q-1)+f(F(q,q+1)+F(q,q*q-1)*v,v)
        grid=[F(i,32) for i in range(33)]+[F((q+1)*i,2) for i in (1,2,3)]
        assert max(cost(b)*max(val(a),val(b)) for a,b in zip(grid,grid[1:]))<2
    for i in range(8):
        a,b=F(i,8),F(i+1,8)
        C=(1+9*b/8)*F(8,6)/(1-b/5)
        assert C*(F(1,6)+max(f(1+7*v/48,v) for v in (a,b)))<2
    p0=(1+F(7,48))**2/4
    p1=(1+F(7,6))**2/32
    p2=(1+F(7,4))**2/48
    assert F(8,7)*3*F(100,87)*(F(1,6)+max(p0,p1))<2
    assert F(8,7)*F(7,2)*F(100,87)*(F(1,6)+max(p1,p2))<2
    from sympy import symbols,Poly,cancel
    t=symbols('t')
    q=t+5
    E=(q-2)/(q+1)+1/q**2
    a=cancel(3*(q-2)-2*(q+3)*E)
    assert all(min(Poly(v,t).all_coeffs())>=0 for v in a.as_numer_denom())


def sink_polynomials():
    from sympy import Rational as Q, symbols, Poly, cancel
    a,b=symbols('a b')
    c=Q(24,17)
    gamma=2-c
    for T,k in [(Q(3,10),c-1-Q(3,10)-Q(27,400)),(Q(1,3),Q(1,30))]:
        G=lambda u:(u**2+T*u**3+3*T**2*u**4/4+k*u**5)/c
        P=lambda M:G(1-c*M)+1-G(1)
        D=1+2*a+b
        for i,j in ((a,a+b),(a+b,a)):
            M=i/(c*D)
            x=j/(c*D)
            u=1-c*M
            v=1-c*(M+x)
            s=u-gamma*a/(c*D)-x
            diff=(cancel((G(u)-G(v))/x)-x-2*s)*(1-T*s)-3*T*s*s
            coeff=Poly(cancel(D**5*diff),a,b).coeffs()
            print('fiber',T,i,'coefficients',len(coeff),'minimum',min(coeff),flush=True)
            assert min(coeff)>=0
        if T==Q(3,10):
            assert G(1)==1
            assert min(Poly(cancel((1+2*a)**5*(P(a/(1+2*a))-(1+2*a)**(-2))),a).all_coeffs())>=0
        else:
            assert P(Q(11,20))>0 and P(Q(21,50))>Q(9,100)
    r=Q(21,50)
    assert (3-Q(12,17))*r*r-(Q(2,3)+Q(5,17))*r>0
    assert 2*(3-Q(12,17))*r-Q(2,3)-Q(5,17)>Q(9,10)
    assert 1-c*(Q(11,20)-Q(1,3))-gamma*Q(13,100)-Q(351,1000)<Q(29,100)
    for mu in (1,4):
        p=Q(1,3)
        assert 2*(mu-p)*(1+p)>=p*(mu+1)*(mu+1-p)


def split_moments():
    for q in (5,6):
        h=q-2
        n=q+1
        E=F(h,n)+F(1,q*q)
        def box(a,b,r,s,depth):
            assert depth<=24
            # a <= v <= b, r <= A/v <= s.
            A,B=a*r,b*s
            M=F(q,n)+F(q,q*q-1)*b
            m=F(q,n)-b/(q*q-1)
            if M<A: return 1,depth
            c1=max(m-B,0)*max(1-b/(q*m),0)+A*max(1-M+A,0)/M
            Q=min(E+b/n,b/(q-1)+F(q-1,q)*B)
            l=max(h-E,h+a/n-Q)
            C=max(h-2*a*l/(n*(q+b/n)*Q),0)
            S=(1+Q)/(q-1)+s*(M-A)*(1+Q-F(q-1,q)*c1)
            if n*C*S<2*l*(h+a/n): return 1,depth
            mid=(a+b)/2
            m0=(r+s)/2
            if depth%2:
                parts=[box(a,b,r,m0,depth+1),box(a,b,m0,s,depth+1)]
            else:
                parts=[box(a,mid,r,s,depth+1),box(mid,b,r,s,depth+1)]
            return sum(x for x,y in parts),max(y for x,y in parts)
        print('split moment boxes',q,box(F(0),F(3*n,2),F(0),F(1),0),flush=True)
    def f(m,v):
        return m-v if 2*v<=m else m*m/(4*v)
    for q in (7,8,9):
        h=q-2
        E=F(h,q+1)+F(1,q*q)
        def val(v):
            return F(1,q-1)+f(F(q,q+1)+F(q,q*q-1)*v,v)
        for i in range(24*(q+1)):
            a,b=F(i,16),F(i+1,16)
            l=h-min(E,b)
            cost=(q+1)*h*((1+h+b/(q+1)-l)/(l*(h+b/(q+1))))
            assert cost*max(val(a),val(b))<2
    for i in range(16):
        a,b=F(i,16),F(i+1,16)
        C=F(11,8)*(1+12*b/11)/(1-b/8)
        assert C*(F(1,9)+max(f(1+F(10,99)*v,v) for v in (a,b)))<2
    r0=(1+F(10,99))**2/4
    r1=(1+F(10,9))**2/44
    r2=(1+F(5,3))**2/66
    assert F(11,8)*3*F(8,7)*(F(1,9)+max(r0,r1))<2
    assert F(11,8)*F(7,2)*F(8,7)*(F(1,9)+max(r1,r2))<2


def partial_sinks():
    from sympy import Rational as Q, symbols, Poly, cancel
    a,b=symbols('a b')
    c=Q(24,17)
    gamma=Q(1,4)
    T=Q(1,3)
    k=Q(1,30)
    G=lambda u:(u**2+T*u**3+3*T**2*u**4/4+k*u**5)/c
    P=lambda M:G(1-c*M)+1-G(1)
    D=1+2*a+b
    for i,j in ((a,a+b),(a+b,a)):
        M=i/(c*D)
        x=j/(c*D)
        u=1-c*M
        v=1-c*(M+x)
        s=u-gamma*a/(c*D)-x
        diff=(cancel((G(u)-G(v))/x)-x-2*s)*(1-T*s)-3*T*s*s
        coeff=Poly(cancel(D**5*diff),a,b).coeffs()
        print('partial fiber',i,len(coeff),min(coeff))
        assert min(coeff)>=0
    r=Q(23,50)
    a0=Q(11,20)
    beta=Q(71,200)
    assert Q(3,4)*r*r-r/3>0 and 3*r/2-Q(1,3)>beta
    assert 1-c*r-beta<0
    H=lambda M:1-c*M-gamma*min(M,a0-M)-beta*(a0-r)/(a0-M)
    for i in range(64):
        assert P((i+1)*r/64)>max(0,H(i*r/64))**2
    for mu in (Q(1),Q(37,10)): assert 6*mu>=(mu+1)**2
    assert Q(3,2)-Q(1,4)*Q(3,5)/(Q(13,3)+Q(3,5))<Q(28,19)


def cut_replay(A,x,S,omit_paid):
    n=len(x)
    O=[set(np.flatnonzero(A[i])) for i in range(n)]
    I=[set(np.flatnonzero(A[:,i])) for i in range(n)]
    V=set(range(n))
    G=[V-O[i]-I[i]-{i} for i in range(n)]
    mass=lambda U:sum((x[i] for i in U),F(0))
    g=[mass(N) for N in G]
    d=[mass(N&S) for N in O]
    e=[mass(N-S) for N in O]
    sigma={}
    special=0
    for i in S:
        C=O[i]&S
        heads=[j for j in C if not O[j]&C]
        if C and not heads:
            special+=1
            t=min(x[j]+3*mass(C&O[j]) for j in C)
            assert 3*(g[i]-d[i])>=x[i]-t
        if heads and not(omit_paid and 3*(g[i]-d[i])>=x[i]/2):
            sigma[i]=min(heads)
    FIB=[{i for i in sigma if sigma[i]==j} for j in range(n)]
    U={i:mass((G[i]&S)-O[j]) for i,j in sigma.items()}
    K={i:e[i]-e[j]+mass(G[i]-S) for i,j in sigma.items()}
    for i,j in sigma.items():
        assert K[i]>=0 and g[i]-d[i]==U[i]+K[i]+(x[i]-x[j])/3
    v=[mass(C) for C in FIB]
    Z=sum((x[i]-v[i])**2 for i in S)/2
    Z+=sum(x[i]*(3*(g[i]-d[i])-x[i]/2) for i in S-sigma.keys())
    value=3*sum(x[i]*(g[i]-d[i]) for i in S)
    total=bound=Z
    for j in S:
        B=FIB[j]
        if not B: continue
        m={i:mass(O[i]&B) for i in B}
        a={i:x[i]+3*m[i] for i in B}
        omega={i:mass((O[i]&O[j])-S) for i in B}
        f=sum(x[i]*mass(G[i]&B) for i in B)/2
        D=f+sum(x[i]*m[i] for i in B)
        assert 2*D==v[j]**2-sum(x[i]**2 for i in B)
        arcs=[(i,k) for i in B for k in O[i]&B]
        Q=3*sum(x[i]*(U[i]+K[i]) for i in B)-D
        R=6*v[j]*f-v[j]*D+sum(x[i]*x[k]*(a[i]-a[k]) for i,k in arcs)
        assert R>=sum(x[i]*x[k]**2 for i,k in arcs)
        for i,k in arcs:
            assert FIB[i]<=((G[k]&S)-O[j])-B
            assert a[i]-a[k]<=3*(U[i]-mass(G[i]&B)+K[i]+omega[k]-e[i])
        b1=5*f+3*sum(x[i]*K[i] for i in B)+sum(x[k]*(3*v[i]-x[i]) for i,k in arcs)
        b2=(R+3*sum(x[k]*((v[j]-m[k])*v[i]+x[i]*(e[i]-omega[k])) for i,k in arcs))/v[j]
        assert Q>=max(b1,b2)
        bound+=max(b1,b2)
        total+=Q
    assert value==total>=bound and value>=0
    # Weighted second-neighborhood witness on each current debtor set.
    Y={i for i in S if g[i]<d[i]}
    while Y:
        for i in sorted(Y):
            reachable=set().union(*(O[j]&Y for j in O[i]&Y))
            missed=(G[i]&Y)-reachable
            if mass(O[i]&Y)<=mass((G[i]&Y)-missed):
                assert mass(O[i]&(S-Y))>=d[i]-g[i]+mass(G[i]-Y)+mass(missed)
                Y.remove(i)
                break
        else: raise AssertionError('second-neighborhood witness')
    return int(bound>=0),int(special>0)

def cuts():
    total=success=exception=0
    for A in (interval(4),interval(7,2),old.BASE,wrap(3,2),
              lex(interval(4),[interval(4)]+[np.zeros((1,1),int)]*3)):
        x=prev.direct(A)[1]
        for mask in range(1,2**len(A)):
            S={i for i in range(len(A)) if (mask>>i)&1}
            results=[cut_replay(A,x,S,o) for o in (True,False)]
            total+=1
            success+=max(t for t,u in results)
            exception+=results[0][1]
    print('cut replay',total,success,exception,flush=True)


def negative_left():
    for q,k in [(3,5),(4,8),(5,10)]:
        A=np.zeros((q+2,q+2),int)
        A[0,1]=1
        A[1:,1:]=interval(q+1)
        for i in range(k):
            A=lex(interval(q+1),[A]+[np.zeros((1,1),int)]*q)
        K=A+F(1,q)*eye(len(A))
        w=solve(K,one(len(A)))
        y=solve(K.T,one(len(A)))
        assert min(w)>0 and min(y)<0 and free_strong(A,q)
        assert (compressed(K*w,q)==w).all()
        N=q*10**40+2
        J=(eye(len(K))+q*A)*(N-1)
        assert J.max()==q*(N-1) and (N-2)%q==0
        floors=[]
        for a in [F(1),F(N-1,N)]:
            X=w/a
            assert ((K*a).T@(y/a)==1).all() and ((K*a)@X==1).all()
            d,b,phi,f,l,s=margins(X,sum(X)-1-(K*a).T@X,q)
            assert b>0 and f<0
            floors.append(int(10**6*f//d))
        assert floors[0]==floors[1]
        print('negative left flow',q,len(A),floors,flush=True)

def split_limit():
    # Explicit compressed split systems with a prescribed tiny extra label.
    for q in (3,4,5,6,8):
        n=q+1
        h=q-2
        for exponent in (3,7,13):
            A=F(1,10**exponent)
            for Rpa in (A,A/2,A/10):
                # D_0=A-Rpa, D_1=A/q. Solve the cyclic recurrence for x.
                D=one(n)*0
                D[0]=A-Rpa
                D[1]=A/q
                x=solve(eye(n)+F(1,q)*interval(n).T,one(n)+D)
                w=np.r_[A,x[0]-A,x[1:]]
                K=F(1,q)*eye(q+2)
                K[-1,0]=Rpa/A
                K[-1,1]=K[0,1]=K[1,2]=1
                K[0,2]=(1-A/q-w[1])/w[2]
                for j in range(2,q+1): K[j,j+1]=1
                assert (K@w==1).all() and min(w)>0
                assert min(K.flat)>=0 and K.max()<=1
                assert free_strong(K>eye(q+2),q)
                assert (compressed(K*w,q)==w).all()
                z=sum(w)-1-K.T@w
                d=sum(w)-q
                assert d==A*(1-F(q,n)*K[-1,0])
                R=K*w
                N=np.diag(z)-h*R
                H=(w[:,None]*N+N.T*w)/2
                assert old.positive(H)
                a=H.sum(1)[0]
                assert a==A*(d+F(q,2)*(z[0]-h-d))
                assert margins(w,z,q)[1]>0
    print('split limits',45,flush=True)


def constants():
    from sympy import symbols, expand, factor, Rational as Q
    q,d,t,z,m,L,a=symbols('q d t z m L a')
    assert expand(2*(q-1)*(q*q-2*q-1)-(q-2)*(q+1)**2-
                  ((q-5)**3+9*(q-5)**2+20*(q-5)+4))==0
    assert F(10,3)*(F(16,25)-F(9,125))<2
    assert F(6,5)**2<F(8,5)
    assert expand(20*d-3*(3+d)*(d+Q(1,3))+(d-3)*(3*d-1))==0
    assert F(4,5)*F(7,5)<F(4,3)
    assert F(529,2040)<F(5,18)
    assert F(8,5)*3*F(529,2040)<F(4,3)
    assert F(13,17)*F(24,13)==F(24,17) and F(4,17)*3==F(12,17)
    assert F(8,13)+F(8,13)**2<1
    # Sharp large-mass simplification, mu=W-2 and h=q-2.
    W=m+2
    assert expand(2*(W-q)*L*(m+1)-(q-2)*W*(m-L)-m*((2*W-q)*L-(q-2)*W))==0
    # Uniform scalar square identity with b=m and x=d.
    assert factor(d*(d+2*(m-d)+3*t*(m-d)**2/(1-t*(m-d)))-
                  (m*m-(d-m)**2*(1-3*t*d/(1+t*(d-m)))))==0
    assert expand((q-2)*4*q+4*q-q*q-q*(3*q-4))==0
    assert F(3,4)*(2-F(3,5))>1
    assert (F(30,78))/(F(23,78)+F(1,3))==F(30,49)
    assert (F(7,8)+F(1,49))<1 and F(1,8)+F(1,245)<F(13,100)
    assert F(8,13)+F(5,39)-F(1,6)>0

def validate_fibers(A,K,w):
    n=len(w)
    O=[set(np.flatnonzero(r)) for r in A]
    V=set(range(n))
    gaps=[V-{i}-O[i]-set(np.flatnonzero(A[:,i])) for i in range(n)]
    p=w/3
    t=np.minimum(p,F(1,3))
    R=K*w
    W=sum(w)
    z=W-1-K.T@w
    r=z-1
    alpha=R.diagonal()
    plus=np.array([sum((w[k]-R[i,k] for k in O[i]),F(0)) for i in V],object)
    minus=np.array([sum((w[k]*(1-K[k,i]) for k in V if i in O[k]),F(0)) for i in V],object)
    sig={}
    u={}
    for i in V:
        heads=[j for j in O[i] if not O[j]&O[i]]
        if not heads:
            assert r[i]>=3*t[i]/4
            continue
        j=sig[i]=min(heads)
        u[i]=r[i]-t[i]+t[j]
        assert u[i]>=0
        assert u[i]==3*p[i]-2*alpha[i]-t[i]+t[j]-alpha[j]+plus[i]+minus[i]+plus[j]+sum(w[k] for k in gaps[i]-O[j])
    for j in V:
        fiber=[i for i in sig if sig[i]==j]
        for mask in range(1,2**len(fiber)):
            B={i for k,i in enumerate(fiber) if mask>>k&1}
            m=sum(t[i] for i in B)
            sq=sum(t[i]**2 for i in B)
            U=sum(t[i]*u[i] for i in B)
            assert U>=F(12,17)*(m*m-sq)+F(10,17)*sum(t[i]*min(t[i],m-t[i]) for i in B)
            assert U+sq>=F(3,2)*m*m+sq/2-(1-3*t[j])*m
            for i in B:
                mi=sum(t[k] for k in B&O[i])
                gi=sum(t[k] for k in B&gaps[i])
                assert u[i]>=3*gi+t[i]+3*mi+3*t[j]-1
                for k in O[i]&B:
                    assert u[i]>=3*gi+t[i]+3*mi-t[k]-3*sum(t[l] for l in O[k]&B)
        if W<=F(57,10):
            lam=1/W
            assert sum(max(F(0),t[i]**2-2*t[i]*(r[i]/z[i]-lam*r[i])/(1-lam))
                       for i in fiber)<=t[j]**2
    assert margins(w,z,3)[2]>=0

def local_replays():
    rng=np.random.default_rng(21043)
    count=0
    for A in [interval(4),interval(7,2),interval(13,4),old.BASE,old.BEST]:
        K=A+F(1,3)*eye(len(A))
        w=solve(K,one(len(A)))
        validate_fibers(A,K,w)
        for k in range(16):
            R=(A+np.eye(len(A)))*rng.integers(1,100,size=A.shape)
            K,w=rational(R/R.sum(1)[:,None],3)
            if k%3==1:
                extra=F(13,10)*eye(len(w))[0]
                K=K*w/(w+extra)
                w=w+extra
            assert (K@w==1).all()
            validate_fibers(A,K,w)
            count+=1
    print('local-sink finite and partial replays',5,count,flush=True)

if __name__=='__main__':
    constants()
    local_replays()
    sink_polynomials()
    partial_sinks()
    for q in (3,4): split_polynomial(q)
    split_all()
    split_moments()
    polarization()
    split_limit()
    wrap_certificates()
    negative_left()
    cuts()
    sweep()
