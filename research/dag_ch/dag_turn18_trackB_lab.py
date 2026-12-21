"""Track B, Turn 18. In-memory numerical proposals and exact certificates.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn18_trackB_lab.py
"""
from fractions import Fraction as F
from math import lcm
from collections import Counter
import numpy as np
import dag_turn15_trackB_lab as old
from dag_controls import lex,interval

def eye(n):
    return np.eye(n,dtype=object)

def one(n):
    return np.full(n,F(1),object)

def cut(H):
    """Minimum over all type cuts, including empty. Integer max-flow and cut certificate."""
    n=len(H)
    scale=lcm(*(F(t).denominator for t in H.flat))
    A=np.array([[int(t*scale) for t in row] for row in H],object)
    a=A.sum(1)
    C=np.zeros((n+2,n+2),object)
    C[:n,:n]=np.diag(A.diagonal())-A
    C[n,:n]=np.maximum(-a,0)
    C[:n,n+1]=np.maximum(a,0)
    assert C.min()>=0
    G=C.copy()
    flow=0
    while True:
        prev={n:None}
        todo=[n]
        for i in todo:
            for j,t in enumerate(G[i]):
                if t and j not in prev:
                    prev[j]=i
                    todo.append(j)
            if n+1 in prev: break
        if n+1 not in prev: break
        j=n+1
        path=[]
        while j!=n:
            path.append((prev[j],j))
            j=prev[j]
        f=min(G[i,j] for i,j in path)
        for i,j in path:
            G[i,j]-=f
            G[j,i]+=f
        flow+=f
    u=np.array([int(i in prev) for i in range(n)],object)
    assert min(G.flat)>=0 and ((C-G).sum(1)==[0]*n+[flow,-flow]).all()
    assert (C-G+(C-G).T==0).all()
    assert u@A@u==flow-C[n].sum()
    return u@H@u

def diagnostics(data,q):
    K,w,y,z,zz,R,H,U,L=data
    n,h=len(w),q-2
    p=w/q
    P=sum(p)
    d=P-1
    mu=q*P-2
    a=min(z)
    V=p@((z-mu)**2)
    Phi=1-h*sum(p/z)
    if V:
        tau=mu+V/(P*(mu-a))
        bound=(2*d-h*V/(a*tau))/mu
        assert Phi-bound==h*sum(p*(z-a)*(z-tau)**2/z)/(a*tau**2)
    else:
        bound=2*d/mu
        assert bound==Phi
    assert bound<=Phi
    if min(z)==max(z)==h:
        assert d==Phi==0 and (H.sum(1)==0).all()
        return True,Phi,F(0),F(0),F(0),bound,V
    pd,phi,M,r3,E=old.one_sided(data,q)
    assert phi==Phi and M<=d and (pd or q>=5)
    assert cut(H)==0
    return pd,Phi,M,r3,E,bound,V

def rounded(K,q,N=None):
    if N is None: N=1+q*10**22
    return old.forms(old.round_types(K,q,N),q,N)

def direct(A,q=3):
    return old.forms(eye(len(A))+q*A.astype(object),q,1,True)

def support(data):
    K=data[0]
    return ((K-np.diag(K.diagonal()))>0).astype(int)

def threshold(data,q,N):
    K,w=data[:2]
    x=w/q
    P=sum(x)
    h=q-2
    U=1-K-K.T
    A=support(data)
    G=1-eye(len(K))-A-A.T
    assert min(K.diagonal())>0 and max(K.diagonal())<F(1,q)
    assert ((U-G-F(h,q)*eye(len(K)))>=0).all()
    assert (q*K@x==1).all()
    Phi=F(q,h)*(x@U@x)
    assert Phi==P*(q*P-2)/h>1
    res=np.maximum(1-q*(A@x),0)
    assert 1<=res@res+F(q,h)*(x@G@x)<Phi
    for u in (x,x/2,2*x,one(len(K))):
        r=np.maximum(1-q*K@u+u/N,0)
        finite=N*(r@r)-(u@u)/N+F(q,h)*(u@U@u)
        assert finite>1
        if (u==x).all(): assert finite==Phi

def main_cases():
    for name,q,A in old.controls()[5:]:
        yield name,q,direct(A,q)
    for name,A in [('base10',old.BASE),('Best14',old.BEST)]:
        yield name,3,direct(A)
    I=np.eye(5,dtype=int)
    yield 'S5',3,direct(np.block([[0*I,I],[1-I,0*I]]))
    yield 'turn13-3',3,old.forms(old.J3,3,133)
    yield 'turn13-4',4,old.forms(old.J4,4,393)
    data=old.compact()[0]
    threshold(data,3,5000)
    yield 'compact',3,data
    N=10**8+1
    data=rounded(old.small_five(),5,N)
    threshold(data,5,N)
    yield 'small5',5,data
    for q,d in [(3,4),(4,4),(4,8),(5,5),(6,2),(7,1)]:
        N=10**13+1
        data=rounded(old.heavy(q,d),q,N)
        threshold(data,q,N)
        yield f'heavy{q}.{d}',q,data
    for q in range(3,8):
        for low in [False,True]:
            N=1+q*10**17
            data=rounded(old.paired(q,F(1,1000),low),q,N)
            threshold(data,q,N)
            yield f'paired{q}.{int(low)}',q,data

def show_cases():
    for name,q,data in main_cases():
        a,Phi,M,r3,E,bound,V=diagnostics(data,q)
        print(name,'A2',int(a),'floor(1e8 * [P-1,A3,bound,M])',
              [int((10**8*t)//1) for t in (sum(data[1])/q-1,Phi,bound,M)],flush=True)


def scores(K,q,target):
    if target not in ('E','cut','moment'):
        return old.scores(K,q,target)
    n=K.shape[-1]
    h=q-2
    inv=np.linalg.inv(K)
    w=inv.sum(2)
    ans=np.full(len(K),np.inf)
    ok=(w.min(1)>1.e-11)&(inv.sum(1).min(1)>1.e-11)
    if not ok.any(): return ans
    K,w=K[ok],w[ok]
    R=K*w[:,None,:]
    D=w.sum(1)-q
    z=D[:,None]+q-1-(K.swapaxes(1,2)@w[:,:,None])[:,:,0]
    N=z[:,:,None]*np.eye(n)-h*R
    if target=='E':
        low=z<=h
        Z=np.where(low[:,:,None],np.eye(n),N)
        v=np.linalg.solve(Z,low[:,:,None].astype(float))
        val=(w*(N@v)[:,:,0]).sum(1)
        val[~low.any(1)]=np.min(z-h,axis=1)[~low.any(1)]+2.
    elif target=='moment':
        a=z.min(1)
        mu=D+h
        V=(w*(z-mu[:,None])**2).sum(1)
        tau=mu+V/np.maximum((D+q)*(mu-a),1.e-20)
        val=(2*D-h*V/(a*tau))/mu
    else:
        Z=N*np.sqrt(w[:,:,None]/w[:,None,:])
        _,u=np.linalg.eigh((Z+Z.swapaxes(1,2))/2)
        rank=np.argsort(np.argsort(-abs(u[:,:,0])/np.sqrt(w),axis=1),axis=1)
        X=(rank[:,None,:]<=np.arange(n)[None,:,None]).astype(float)
        val=(((X*w[:,None,:])@N*X).sum(2)/(X@w[:,:,None])[:,:,0]).min(1)
    ans[ok]=val/np.clip(D,1.e-9,1.)
    return ans

def attack(K,q,target,rng,steps,cap=None):
    """Inverse-update proposals, column compression, row transfers and multi-entry moves."""
    n=len(K)
    K=np.array(K,float)
    upper=np.ones_like(K)-np.eye(n)*(1-1/q)
    K=np.minimum(K,upper*(1-2.e-14))
    initial=K.copy()
    best=v=scores(K[None],q,target)[0]
    assert np.isfinite(best)
    rec=K
    cells=np.argwhere(K>0)
    for step in range(steps):
        b=16
        P=np.repeat(K[None],b,axis=0)
        V=np.linalg.inv(K)
        w,y=V.sum(1),V.sum(0)
        i,j=cells[rng.integers(len(cells),size=b)].T
        s=rng.choice([-1,1],b)
        room=np.where(s>0,upper[i,j]-K[i,j],K[i,j])
        rates=np.maximum((V[:,i].T*w[j,None]/w-V[j,i,None])*s[:,None],
                         (V[j]*y[i,None]/y-V[j,i,None])*s[:,None])
        dist=np.minimum(room,1/np.maximum(1.e-10,rates.max(1)))
        P[np.arange(b),i,j]+=s*dist*rng.choice([.1,.5,.95,.999,.99999],b)
        f=(K/upper).max(0)
        P[-1]=K/(.02+.98*f)
        for k in (-2,-3,-4):
            u,r=i[k],j[k]
            c=rng.choice(np.flatnonzero(K[u]))
            if r==c: continue
            change=min(w[r]*K[u,r],w[c]*(upper[u,c]-K[u,c]))*.999
            P[k,u,r]-=change/w[r]
            P[k,u,c]+=change/w[c]
        if step%3==1:
            t=rng.uniform(-1,1,(2,n,n))*10**rng.uniform(-5,-.15,(2,1,1))
            P[-6:-4]=K+np.where(t>0,upper-K,K)*t
        P=np.where(initial>0,np.clip(P,1.e-14,upper-1.e-14),0.)
        cost=scores(P,q,target)
        if cap is not None:
            cost[np.linalg.inv(P).sum((1,2))>q+cap]=np.inf
        k=cost.argmin()
        if cost[k]<v+.002*(1-step/steps)**2*rng.exponential():
            v,K=cost[k],P[k]
            if v<best: best,rec=v,K
    return rec

def chain(q,d,T,m):
    n=q*d+1
    K=np.zeros((n+m,n+m),object)
    K[:n,:n]=interval(n,d)
    K[n-d:n,n]=K[-1,:d]=1
    for j in range(n,n+m-1):
        K[j,j+1]=F(1,T)
    a=F(1,10**6)
    return (1-a)*K+np.diag([a]*n+[4*a/T]*m)

def starts():
    for name,q,K in old.seeds():
        yield name,q,K,None
    for q in (3,4,5,6,7):
        for m in (2,4):
            yield 'chain'+str(m),q,chain(q,2,100,m),None
        n=q+1
        B=interval(n)
        I=np.zeros((1,1),int)
        for depth in range(3):
            B=lex(interval(n),[B]+[I]*q)
        yield 'wrap',q,.99999*(B+np.eye(len(B))/q),.001
        if q>=5:
            yield 'thin',q,old.paired(q,F(1,1000)),.001
    yield 'small5',5,old.small_five(),None
    yield 'compact',3,old.compact()[0][0],None
    yield 'wide',4,old.heavy(4,5),None

def sweep():
    rng=np.random.default_rng(18037)
    counts=Counter()
    obs=Counter()
    for idx,(name,q,K,cap) in enumerate(starts()):
        for obj in ['A2','cut','A3','A1','M','E','moment']+(['R3'] if q==3 else []):
            rec=attack(K,q,obj,rng,42,cap)
            data=rounded(rec,q)
            pd,phi,M,r3,E,bound,V=fast(data,q)
            counts[q]+=1
            if min(data[3])<=q-2: obs['low']+=1
            if bound<0:
                print('negative bound',name,q,obj,flush=True)
                obs['negative bound']+=1
            if cap is not None:
                assert 0<sum(data[1])-q<F(1001,10**6) and pd
                obs['thin']+=1
            if not pd: obs['A2 fail']+=1
        if idx%10==0: print('sweep',idx,counts,obs,flush=True)
    print('total',counts,obs,flush=True)


def fast(data,q):
    """Rational supersolutions avoid large stationary determinants on long wraps."""
    K,w,y,z,zz,R,H,U,L=data
    n,h=len(w),q-2
    N=np.diag(z)-h*R
    d=sum(w)-q
    assert d>0 and old.positive(N)
    # A positive subsolution certifies the stationary average.
    B=eye(n)-R
    B[:,0]=1
    u=old.scaled(np.linalg.solve(B.astype(float),(z-h).astype(float)))
    u[0]=0
    lower=min((z-h)*10**24+R@u-u)
    if lower<=0: return diagnostics(data,q)
    v=one(n)
    high=z>h
    if high.any() and not high.all():
        v[high]=old.solve(N[np.ix_(high,high)],-N[np.ix_(high,~high)].sum(1))
    E=w[~high]@(N@v)[~high]/q
    if not high.all(): assert min(v)>0 and ((N@v)[high]==0).all() and E>0
    P=sum(w)/q
    mu=sum(w)-2
    V=w@((z-mu)**2)/q
    a=min(z)
    tau=mu+V/(P*(mu-a)) if V else mu
    phi=1-F(h,q)*sum(w/z)
    bound=(2*(P-1)-h*V/(a*tau))/mu
    assert phi>=bound and phi>0
    r3=min(R@(R@(R@(z-h))))/q
    assert q!=3 or r3>0
    pd=old.positive(H)
    assert pd or q>=5
    assert cut(H)==0
    return pd,phi,F(lower,10**24*q),r3,E,bound,V

def heavy_certificates():
    for q in (14,20,31):
        T=8
        N=10**9+1
        K=old.heavy(q,1,T)
        data=rounded(K,q,N)
        w,z,zz,H=data[1],data[3],data[4],data[6]
        v=one(len(w))*0
        v[0]=1
        v[-1]=F(q-2,2*(q+8))
        assert v@H@v<0 and min(z)>q-2 and min(zz)>q-2
        assert 9<sum(w)-q<F(9001,1000)
        assert not fast(data,q)[0]
        threshold(data,q,N)
        print('bounded T',q,'floor at 1e6',int((v@H@v)*10**6//1),flush=True)
    for q in (3,4):
        h=q-2
        for d in (1,2,5):
            for T in [F(101,100),F(3),F(1000)]:
                n=q*d+1
                K=np.zeros((n+1,n+1),object)
                K[:n,:n]=interval(n,d)
                K[-1,:d]=1
                w=np.array([F(1,d)]*n+[T],object)
                R=K*w
                z=sum(w)-1-K.T@w
                H=np.diag(w*z)-F(h,2)*(w[:,None]*R+R.T*w)
                u=one(n+1)
                u[d:n]=h/(2*(T+F(1,d))+h)
                u[-1]=F(h,2)/z[-1]
                assert min(H@u)>=0 and max(H@u)>0

def variation(K,q):
    n=len(K)
    w=old.solve(K,one(n))
    W=sum(w)
    z=W-1-K.T@w
    R=K*w
    c=w/z**2
    ell=1/z-sum(c)+K@c
    dual=old.solve(K.T,ell)
    assert sum(dual)==-sum(c)
    for i,j in list(zip(*np.nonzero(K)))[:6]:
        dw=-old.solve(K,eye(n)[i]*w[j])
        dz=sum(dw)-K.T@dw-eye(n)[j]*w[i]
        assert sum(dw/z-c*dz)==w[j]*(w[i]/z[j]**2-dual[i])
        dz=1-K[i]+eye(n)[i]*(W-1-z[i])/w[i]
        assert min(dz)>=0
        deriv=1/z[i]-c@dz
        assert deriv==-(W-1-z[i])**2/((W-1)*z[i]**2)-(w-R[i])@(1/z**2-1/(W-1)**2)<=0

def algebra():
    for A in [old.BASE,interval(4),old.BEST]:
        n=len(A)
        blocks=[interval(5) if i==1 else np.zeros((1,1),int) for i in range(n)]
        child=direct(lex(A,blocks))
        outer=direct(A)
        before=diagnostics(outer,3)[1]
        after=diagnostics(child,3)[1]
        if n==10:
            assert F(1299,10000)<after<F(13,100)<F(1305,10000)<before<F(1306,10000)
        if n==4: assert before==0<after
        variation(child[0],3)
        v=one(len(child[1]))
        v+=np.arange(len(v),dtype=object)/F(7)
        K,w,y,z,zz,R=child[:6]
        p=w/3
        assert (p/v**2)@((np.diag(z)-R)@v)==(sum(w)-3)*sum(p/v)-p@(R@(1/v)+(R@v)/v**2-2/v)
    for q in (3,4,5):
        variation(rounded(old.paired(q),q)[0],q)


def interior():
    from sympy import Matrix
    A=interval(8)
    K=F(999,1000)*A.astype(object)+F(333,1000)*eye(8)
    for arc in '02 13 15 40 46 52 57 60 62 72 73'.split():
        i,j=map(int,arc)
        K[i,j]=F(999,4000)
    vals=[]
    det=[]
    assert old.free_strong(K>eye(8),3)
    for t in (62,63,64):
        K[1,2]=F(t,200)
        det.append(int(Matrix((K*4000).tolist()).det()))
        w=old.solve(K,one(8))
        y=old.solve(K.T,one(8))
        z=sum(w)-1-K.T@w
        assert min(w)>0 and min(y)>0 and min(z)>0
        vals.append(sum(w/z))
    assert det[0]*det[-1]>0 and det[0]+det[2]==2*det[1]
    assert vals[1]>max(vals[0],vals[2])
    print('interior floors', [int(t*10**8//1) for t in vals])

def constants():
    # Exact endpoint tests for (14), (17), (20)-(22) and the heavy direction.
    from sympy import symbols, Rational as Q, expand, factor
    t,d,b,r,u,a,l,q=symbols('t d b r u a l q')
    assert expand(2*(Q(5,12)-7*t/9)-Q(3,8)*(1-4*t/3)*(Q(23,12)-t)
                  -Q(11,96)+2*t/9+t**2/2)==0
    assert F(11,96)-F(1,18)-F(1,32)==F(1,36)
    assert expand((Q(3,4)-3*t)-(Q(3,4)-2*t/(1-4*t/3))*(1-4*t/3)).simplify()==0
    assert factor(Q(32,27)-(1-u)*(1+u)**2-(3*u-1)**2*(3*u+5)/27)==0
    assert F(8,13)+F(8,13)**2<1
    A=F(9,20)
    R=3*A
    assert 6*A>=2 and (1-A)*F(8,13)>F(1,3) and R*F(29,39)>1
    assert [(1-A)*(F(29,39)-x)-(1-A)**2/6-(1-R*x)**2/3
            for x in (0,F(1,2))]==[F(787,31200),F(3017,62400)]
    for x in (F(1,2),1/R): assert 1-x>=F(3,2)*(1-R*x)
    for x in (F(16,39),1/R): assert 12*(1-x)>=13*(1-R*x)
    assert (39-24*R)/R<5
    assert expand((1-t+2*(t-r*d))*(t-r*d)/3-(2*(t-r*d))**2/12
                  -(t-r*d)*(1-r*d)/3)==0
    assert expand((q-1)*(q+8)-2*(q-2)**2+(q-14)**2+13*(q-14)+2)==0
    # Source deletion comparison, with the second-order leftover.
    assert factor((a-1+b/q)*(a+b-1-b/q)-(a-1)*(a+b-1)-b**2*(q-1)/q**2)==0

def cubic(K,p,q,eps,S,T):
    n=len(K)
    A=K-F(eps,q)*eye(n)
    G=1-K-K.T-F((q-2)*eps,q)*eye(n)
    ps=p*S
    s=sum(ps)
    m=A@ps
    r=A.T@ps
    g=G@ps
    a=eps*p+q*m
    C=q*G@(p*(1-S-T))
    V=q*A@(p*T)
    D=(s*s-eps*(ps@ps))/2
    f2=ps@g
    poly=q*s*f2-s*D+ps@(a*(m-r))
    J=ps@(C*m-(V+a)*(m-r))
    end=ps@(C*(s-m)+V*(s+m-r))
    assert poly+J+end==s*(q*f2+ps@(C+V)-D)
    assert J==sum(ps[i]*A[i,j]*ps[j]*(C[i]-V[i]+V[j]-a[i]+a[j])
                  for i,j in zip(*np.nonzero(A)))
    return np.array([m,r,g,a,C,V],object)

def stationary(R):
    B=eye(len(R))-R.T
    B[0]=1
    return old.solve(B,eye(len(R))[0])

def substitutions(q,r):
    n=q*r+1
    A=interval(n,r)
    blocks=[interval(q+2) if i==1 else interval(q+1) if i==2
            else np.zeros((1,1),int) for i in range(n)]
    big=direct(lex(A,blocks),q)
    sub=[direct(B,q) for B in blocks]
    P=np.array([sum(D[1])/q for D in sub],object)
    x=old.solve(np.diag(1/P)+q*A,one(n))
    y=x/P
    t=q*(1-eye(n)-A-A.T)@x
    D=q*A*x
    barR=np.diag(y)+D
    pi=stationary(big[5])
    bp=stationary(barR)
    assert min(bp)>0
    Z=big[3]
    p=big[1]/q
    mu=q*sum(x)-2
    h=q-2
    E=F(2)
    # Resolvent block elimination at a rational parameter.
    B=E*np.diag(Z)-h*big[5]
    v=old.solve(B,one(len(B)))
    S=np.array([int(i%3!=0) for i in range(len(p))],object)
    T=np.array([int(i%6==0) for i in range(len(p))],object)
    offsets=np.cumsum([0]+[len(g) for g in blocks])
    seg=[slice(i,j) for i,j in zip(offsets,offsets[1:])]
    totals=np.array([[p[I]@M[I] for I in seg] for M in (S,T,1-S-T)],object)
    G=1-eye(n)-A-A.T
    ext=np.array([A@totals[0],A.T@totals[0],G@totals[0],
                  q*A@totals[0],q*G@totals[2],q*A@totals[1]],object)
    mass=totals[0]
    V=F(0)
    cost=t@mass/q-h*mass@A@mass
    means=t+y*(q*P-2)
    J=x@((means-mu)**2/means)
    norm=np.array([p[I]@v[I]/x[i] for i,I in enumerate(seg)],object)
    for eps in (0,1):
        large=cubic(big[0],p,q,eps,S,T)
        for i,I in enumerate(seg):
            K,w= sub[i][:2]
            local=cubic(K,w/q,q,eps,S[I],T[I])
            assert (large[:,I]==y[i]*local+ext[:,i,None]).all()
    for i,I in enumerate(seg):
        K,w,_,z,_,R,H=sub[i][:7]
        nu=w/(q*P[i])
        assert (p[I]==y[i]*w/q).all() and (Z[I]==t[i]+y[i]*z).all()
        lam=(1-y[i])*old.solve(eye(len(K))-y[i]*R.T,nu)
        assert (pi[I]==bp[i]*lam).all()
        inv=old.solve(E*np.diag(Z[I])-h*y[i]*R,one(len(K)))
        assert norm[i]==(nu@inv)*(1+h*D[i]@norm)
        cost+=y[i]**2*(S[I]@H@S[I])/q**2
        V+=x[i]*(means[i]-mu)**2+y[i]**3*(w@((z-q*P[i]+2)**2))/q
        J+=(mu/means[i])**2*y[i]**3*(w@((z-q*P[i]+2)**2/Z[I]))/q
    assert cost==S@big[6]@S/q**2
    assert V==p@((Z-mu)**2) and J==p@((Z-mu)**2/Z)
    assert (means-mu==np.roll(y,-(q-1)*r)-y).all()
    d=sum(x)-1
    k=F(8,q+2)
    assert sum((y-np.roll(y,j*r))@(y-np.roll(y,j*r)) for j in range(1,q))==2*q*(d*sum(y)-y@(x-y))
    assert V<=k*d and J<=k*d/h
    assert mu**2*(1-h*sum(p/Z))==2*d*mu-h*J

def discrete():
    # Exhaust every nonempty cut on three finite named controls.
    count=0
    for A in (interval(4),old.BASE,interval(7,2)):
        K,w,_,z,_,R,H=direct(A)[:7]
        n=len(A)
        g=(1-eye(n)-A-A.T)@w
        for mask in range(1,2**n):
            u=np.array([(mask>>j)&1 for j in range(n)],object)
            cost=(w*u)@(g-A@(w*u))
            assert cost==u@H@u>=0
            count+=1
    print('enumerated cuts',count)


def symbolic():
    from sympy import symbols, factor, expand
    q,z,a,t,m,b=symbols('q z a t m b')
    # Exact all-q numerator, expressed around the first certified cutoff.
    T=2+20/q
    Z=T+q-1+1/q
    assert factor(4*q*Z*((q-1)/2-(q-2)**2*T/(4*Z))
                  +2*(6*(q-9)**2+52*(q-9)+43))==0
    # Pointwise moment and double-centering identities before averaging.
    assert factor((z-a)*(z-t)**2/(a*t**2*z)-
                  (z**2-(a+2*t)*z+2*a*t+t**2)/(a*t**2)+1/z)==0
    assert factor((z-m)**2/z-(b-m)**2/b
                  -(1-m**2/b**2)*(z-b)-(m/b)**2*(z-b)**2/z)==0
    assert expand((q-2)**2-q**2+4*q-4)==0
    for Q in (9,10,25,100,1000):
        tt=2+F(20,Q)
        assert F(Q-1,2)-(Q-2)**2*tt/(4*(tt+Q-1+F(1,Q)))<0

def folds():
    def check(A,n,u,v):
        # Transfer u to v and drop the other non-retained coordinates.
        oldA=A[:n,:n]
        assert (A[:n,n:].sum(1)==A[:n,u]).all()
        assert (A[:n,u]<=oldA[:,v]).all()
        assert (A[:n,u]+A[u,:n]<=oldA[:,v]+oldA[v,:]+np.eye(n,dtype=int)[v]).all()
    for q in range(3,8):
        for low in (False,True):
            K=old.paired(q,F(1,1000),low)
            A=support((K,))
            check(A,q+2,2*q+3,0)
            B=lex(interval(q+1),[np.zeros((1,1),int)]*q+[np.array([[0,0],[1,0]])])
            assert (A[:q+2,:q+2]==B).all()
        for m in (2,4):
            A=support((chain(q,2,100,m),))
            check(A,2*q+1,2*q+1,0)
    check(support(old.compact()[0]),5,9,0)
    A=support((old.small_five(),))
    perm=[*range(9),9,11,10,12]
    B=lex(interval(6),[interval(6)]+[np.zeros((1,1),int)]*3+
          [np.array([[0,1],[0,0]]),np.array([[0,0],[1,0]])])
    assert (A[np.ix_(perm,perm)]<=B).all()

def nested_heavy():
    """Insert at the last position of a chain. Scale to keep outer masses."""
    for q in (3,4,5):
        outer=chain(q,2,100,4)
        for k in (0,1):
            if k==0:
                inner=rounded(chain(q,1,12,2),q,10**11+1)
            elif q==3:
                inner=direct(old.BASE)
            elif q==4:
                inner=old.forms(old.J4,q,393)
            else:
                inner=rounded(old.small_five(),q,10**8+1)
            labels=list(range(len(outer)-1))+[len(outer)-1]*len(inner[0])
            K=outer[np.ix_(labels,labels)]
            j=len(outer)-1
            K[j:,j:]=outer[-1,-1]*sum(inner[1])*inner[0]
            w=old.solve(outer,one(len(outer)))
            full=np.r_[w[:-1],w[-1]*inner[1]/sum(inner[1])]
            assert (K@full==1).all()
            N=1+q*10**23
            data=rounded(K,q,N)
            threshold(data,q,N)
            pd,phi,M,r3,E,bound,V=fast(data,q)
            assert bound>0
            print('nested heavy',q,k,'A2',int(pd),'types',len(K),flush=True)


def sparse():
    from sympy import symbols, expand, factor
    k=symbols('k')
    q=k+5
    assert expand(2*(q-1)*(q*q-2*q-1)-(q-2)*(q+1)**2)==k**3+9*k**2+20*k+4
    assert F(10,3)*(F(5,7)-F(1,6))<2
    assert F(4,9)/(1-F(1,81))==F(9,20)
    D=F(19,16)
    assert 1/(1-D/5)-1/(2+D)<1 and F(3,2)-1/(D+2)<D
    assert factor((k-F(3,2)+1/(k+2))*(k+2)-(k**2+k/2-2))==0
    rng=np.random.default_rng(11851)
    count=0
    for q in range(3,10):
        for n in (q+1,q+2,q+5):
            for trial in range(8):
                a=np.array([F(int(i),200) for i in rng.integers(1,200,n)],object)
                if trial==0: a=one(n)/(q+1)
                if trial==1: a=one(n)/(q+1)+eye(n)[1]*F(1,1000)
                b=1-np.roll(a,1)
                w=np.maximum(q*a,b)
                R=np.diag(a)+interval(n)*(1-a)[:,None]
                z=sum(w)-1-(R/w).T@w
                g=w*(1-a)
                delta=sum(w)-q
                mu=delta+q-2
                h=q-2
                omega=F(q,q+1)
                s=w-b
                t=w/q-a
                assert min(s)>=0 and min(t)>=0 and max(g)<=max(1,F(q,4))
                assert (w*(z-mu)==g-np.roll(g,1)).all()
                assert sum(s+t)==F(q+1,q)*sum(w)-n
                assert min(z)>=h-F(q-1,q+1)
                if q==3:
                    if n==4:
                        assert min(w)>=omega-F(9,20)*delta
                        assert min(z)>=1-delta/5 and max(g)<=1
                    else: assert min(z)>=F(13,9)
                L=sum(np.maximum(g-np.roll(g,1),0))
                J=sum(w*(z-mu)**2/z)
                assert L<=sum(s)+sum(abs(b-omega))<=F(q+1,q-1)*delta
                assert J<=mu*L*(1/min(z)-1/(mu+1))
                assert h*J<=2*mu*delta and h*sum(w/z)<=q
                count+=1
    print('continuous cycles',count,flush=True)

if __name__=="__main__":
    constants()
    symbolic()
    sparse()
    folds()
    interior()
    algebra()
    discrete()
    for q,r in ((3,1),(3,2),(4,1),(5,1),(7,2)):
        substitutions(q,r)
    heavy_certificates()
    nested_heavy()
    show_cases()
    sweep()
