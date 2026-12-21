"""Turn 19. Offline rational certificates. Run with -B and OPENBLAS_NUM_THREADS=1."""
from fractions import Fraction as Q
from math import lcm
from collections import Counter
from itertools import product, combinations
import numpy as np
import sympy as sp
import dag_turn15_trackB_lab as tb
from dag_controls import interval, lex, circulant

def eye(n):
    return np.eye(n, dtype=object)

def ones(n):
    return np.full(n, Q(1), object)

def reach_counts(J, q, N, steps):
    """Closed offset intervals. -1 means absent, k>=0 means [0,k]."""
    n = len(J)
    assert N >= 1 and (J % q == eye(n)).all()
    L = (J-eye(n))//q
    assert L.min() >= 0 and L.max() <= N and max(L.diagonal())*q < N
    A = ((L-np.diag(L.diagonal()))>0).astype(int)
    assert tb.free_strong(A,q)
    D = L - 1 + eye(n)
    V = eye(n)-1
    out = []
    for _ in range(steps):
        V = np.maximum.reduce([np.where((V[:,k,None]>=0)&(D[k,:]>=0),
                               V[:,k,None]+D[k,:],-1) for k in range(n)])
        V = np.minimum(V,N-1)
        out.append((V+1-eye(n))*Q(1,N))
    return out

def cut(w, b, T, direct):
    """Scaled capacities, residual min cut and exact divergence."""
    n=len(w)
    a=w*b
    links=w[:,None]*w*T
    if direct:
        links=links*((b[:,None]<0)&(b>0))
    links=links.copy()
    np.fill_diagonal(links,0)
    C=np.zeros((n+2,n+2),object)
    C[:n,:n]=links
    C[n,:n]=np.maximum(-a,0)
    C[:n,n+1]=np.maximum(a,0)
    scale=lcm(*(Q(t).denominator for t in C.flat))
    C=np.array([[int(t*scale) for t in row] for row in C],object)
    assert C.min()>=0
    R=C.copy()
    flow=0
    while True:
        prev={n:None}
        todo=[n]
        for i in todo:
            for j,t in enumerate(R[i]):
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
        f=min(R[i,j] for i,j in path)
        for i,j in path:
            R[i,j]-=f
            R[j,i]+=f
        flow+=f
    assert min(R.flat)>=0 and ((C-R).sum(1)==[0]*n+[flow,-flow]).all()
    assert (C-R+(C-R).T==0).all()
    X=[i for i in range(n) if i in prev and (not direct or a[i]<0)]
    cross=sum((w[j]*min(b[j],sum(w[i]*T[i,j] for i in X))
               for j in range(n) if b[j]>0),Q()) if direct else sum(
            (links[i,j] for i in X for j in range(n) if j not in X),Q())
    value=sum(a[X],Q())+cross
    assert value==Q(flow-sum(C[n]),scale)<=0
    return value,X,cross

def types(J,q,N):
    J=J.astype(object)
    R=reach_counts(J,q,N,q)
    assert all((R[i-1]+R[q-i-1].T+eye(len(J))*Q(1,N)<=1).all() for i in range(1,q))
    m=q//2
    for L,M,T in [(J,R[m-1],R[q-m-2]),(J.T,R[m-1].T,R[q-m-2].T)]:
        w=tb.solve(L,ones(len(L))*(q*N))
        assert min(w)>0 and (L@w==q*N).all()
        b=sum(w)-q+(M-M.T)@w
        assert w@b==sum(w)*(sum(w)-q)
        if q==3:
            assert (b==sum(w)-2-L.T@w*Q(1,q*N)).all()
        direct,relay=(cut(w,b,T,kind) for kind in (True,False))
        assert direct[0]<=relay[0]
        yield w,b,direct,relay

def fixtures():
    yield 'compact',3,5000,tb.compact()[0][0]*15000
    for q in range(3,7):
        N=1+q*10**13
        for low in [True,False]:
            yield ('split' if low else 'pair')+str(q),q,N,tb.round_types(tb.paired(q,low=low),q,N)
    yield 'small5',5,10**8+1,tb.round_types(tb.small_five(),5,10**8+1)
    for q,d in [(5,4),(6,2),(7,1)]:
        N=10**13+1
        yield 'heavy'+str(q),q,N,tb.round_types(tb.heavy(q,d),q,N)
    yield 'power3',3,133,tb.J3
    yield 'power4',4,393,tb.J4
    for q in range(3,9):
        n=2*(q//2+1)
        N=10**6+1
        for c in (0,1):
            K=interval(n).astype(object)
            for i in range(n):
                K[i,i]=Q(1,q+1) if i%2==0 else Q(1,N)*2
                if c:
                    K[i,(i+1)%n]-=Q(i+1,10000)
                    K[i,i]+=Q((i+1)**2,10**5)
            yield f'alt{q}.{c}',q,N,tb.round_types(K,q,N)
        A=lex(interval(n),[interval(q+1),np.zeros((q,q),int)]*(n//2))
        yield f'alt{q}.graph',q,1,eye(len(A))+q*A

def replay():
    stats=Counter()
    for name,q,N,J in fixtures():
        row=[]
        for w,b,d,r in types(J,q,N):
            stats['runs']+=1
            stats['debt']+=int(min(b)<0)
            stats['direct fail']+=int(d[0]<0)
            stats['relay fail']+=int(r[0]<0)
            row.append([int(sum(b<0)),d[1],r[1]])
            if d[0]<0: print('negative',name,int(10**9*d[0]//1),d[1],r[1])
        print(name,row,flush=True)
    assert (stats["runs"],stats["debt"],stats["direct fail"],stats["relay fail"])==(66,23,12,0)
    print(stats)


def split_profile():
    for q in range(4,61):
        m=q//2
        w=Q(q,q+1)
        s=Q(-1,q)
        u=[-s**(j+1)/(1-s**(q+1)) for j in range(q+1)]
        u[q]=-1/(1-s**(q+1))
        d=[Q(1,q+1)+sum(u[(i+j)%(q+1)]-u[(i-j)%(q+1)] for j in range(1,m+1))
           +int(q-m<=i<q)-int(i<m or i==q) for i in range(q+1)]
        assert d[-1]<0 and all(q*d[j]+d[j-1]==0 for j in range(q-m-1))
        assert d[-1]+sum(max(x,0) for x in d[:q-m-1])<0


def continuous(K,q):
    D=np.where(K>0,K,-np.inf)
    M=D.copy()
    T=D.copy()
    for r in range(1,q//2):
        M=np.minimum(1.,np.max(M[:,:,:,None]+D[:,None,:,:],axis=2))
        if r<(q-1)//2: T=M
    return np.maximum(0,M),np.maximum(0,T)

def score(K,q,mode):
    n=K.shape[-1]
    inv=np.linalg.inv(K)
    w,y=inv.sum(2),inv.sum(1)
    good=(w.min(1)>1e-11)&(y.min(1)>1e-11)
    result=np.full(len(K),np.inf)
    if not good.any(): return result
    w=w[good]
    M,T=continuous(K[good],q)
    delta=w.sum(1)-q
    b=delta[:,None]+((M-M.transpose(0,2,1))@w[:,:,None])[:,:,0]
    if mode=='direct':
        credit=np.minimum(np.maximum(b[:,None,:],0),w[:,:,None]*T)*w[:,None,:]
        a=w*b+credit.sum(2)
        res=(a/(w+1e-12)).min(1)/np.maximum(1e-7,delta)
    else:
        np.einsum('ijj->ij',T)[:]=0
        links=(T+T.transpose(0,2,1))*w[:,None,:]
        rows=b+(T@w[:,:,None])[:,:,0]
        # Greedy deletion from V. Every stopping time supplies a cut.
        active=np.ones_like(w)
        val=delta*w.sum(1)
        res=np.full(len(w),np.inf)
        marginal=rows-links.sum(2)
        ix=np.arange(len(w))
        for _ in range(n-1):
            j=np.argmax(np.where(active>0,marginal,-np.inf),1)
            active[ix,j]=0
            val=(active*w*(rows-((T*w[:,None,:])@active[:,:,None])[:,:,0])).sum(1)
            marginal+=links[ix,:,j]
            res=np.minimum(res,val/np.maximum(1e-12,(active*w).sum(1)))
        res/=np.maximum(1e-6,delta)
    result[good]=res
    return result

def scout(K,q,mode,rng,steps):
    K=K.copy()
    n=len(K)
    up=1-np.eye(n)*(1-1/q)
    pos=np.argwhere(K>0)
    best=v=score(K[None],q,mode)[0]
    record=K
    for t in range(steps):
        count=12
        cand=np.repeat(K[None],count,axis=0)
        i,j=pos[rng.integers(len(pos),size=count)].T
        sign=rng.choice([-1,1],size=count)
        room=np.where(sign>0,up[i,j]-K[i,j],K[i,j])
        H=np.linalg.inv(K)
        w=H.sum(1)
        y=H.sum(0)
        rates=np.maximum((H[:,i].T*w[j,None]/w-H[j,i,None])*sign[:,None],
                         (H[j]*y[i,None]/y-H[j,i,None])*sign[:,None])
        size=np.minimum(room,1/np.maximum(1e-12,rates.max(1)))
        cand[np.arange(count),i,j]+=sign*size*rng.choice([.1,.6,.95,.999],count)
        z=rng.uniform(-1,1,(3,n,n))*10**rng.uniform(-5,-.1,(3,1,1))
        cand[-3:]=K+z*np.where(z>0,up-K,K)
        cand=np.where(K>0,np.clip(cand,1e-12,up-1.e-12),0.)
        costs=score(cand,q,mode)
        k=np.argmin(costs)
        if costs[k]<v+.015*(1-t/steps)**2*rng.exponential():
            v,K=costs[k],cand[k]
            if v<best: best,record=v,K
    return best,record

def price(M):
    n=M.rows
    C=M.col_join(-sp.eye(n))
    for I in combinations(range(2*n),n-1):
        B=C[list(I),:].col_join(sp.ones(1,n))
        if B.det()==0: continue
        v=B.inv()[:,-1]
        if max(C*v)<=0: return v
    return None

def hereditary(K,details=False):
    for k in [1,2,3,4]:
        for I in combinations(range(5),k):
            T=K[list(I),list(I)]
            C=2*T+T.T
            for m in [C,C.T,T,T.T]:
                y=price(m)
                if y is None: return False
                if details: print(I,list(y))
    return True

def pentagon():
    A=interval(5,2)
    rng=np.random.default_rng(100)
    for rep in range(100):
        n=5000
        J=np.arange(5)
        V=rng.integers(-12,13,(n,5))
        X=np.tile(A,(n,1,1))*40
        X[:,J,(J+2)%5]+=V
        X[:,J,(J+1)%5]-=V[:,(J+1)%5]+V[:,(J+3)%5]
        X[:,J,(J+1)%5]-=rng.integers(1,3,(n,5))
        K=X+20*(np.eye(5)-1)
        good=(X.max((1,2))<60)&(np.abs(np.linalg.det(K))>.01)
        K=K[good]
        H=np.linalg.inv(K)
        K=K[H.min((1,2))>0]
        M=2*K+K.transpose(0,2,1)
        keep=np.abs(np.linalg.det(M))>.01
        M,K=M[keep],K[keep]
        G=np.linalg.inv(M)
        keep=(G.sum(1).max(1)<0)&(G.sum(2).max(1)<0)
        for T in K[keep]:
            if max(np.linalg.inv(T).sum(1).max(),np.linalg.inv(T).sum(0).max())>.3333*(20+np.linalg.inv(T).sum()):continue
            L=sp.Matrix(T.astype(int).tolist())
            if hereditary(L):
                print('pentagon search',L,flush=True)
                return L

def exact_matrix(A):
    return sp.Matrix(A.tolist())

def cone_test(K,y,x):
    n=K.rows
    I=sp.eye(n)
    J=sp.ones(n)
    u=sp.ones(n,1)
    A=(K+J-I)/3
    assert min(A)>=0 and min(J-I-A-A.T)>=0
    H=K.inv(method='DM')
    eps=1/(1+sum(H))
    p=eps*H*u
    r=eps*H.T*u
    assert H*K==K*H==I and min(H)>0 and 0<eps<1
    assert (K+J)*p==(K.T+J)*r==u
    y,x=y/sum(y),x/sum(x)
    S=-H.T*K
    R=-H*K.T
    M=2*K+K.T
    assert S*R==I and S*p==-r and R*r==-p
    assert K.T*S==-K and S.T*K*S==K
    assert min(y)>0 and min(x)>0 and max(M.T*y)<=0 and max(M*x)<=0
    assert min(S*y-2*y)>=0 and min(R*x-2*x)>=0
    assert S*y-2*y==-H.T*M.T*y and R*x-2*x==-H*M*x
    b=(J-I-2*A-A.T)*p
    pi=(I+3*A)*sp.diag(*p)
    vec=(pi.T-I).nullspace()[0]
    vec=vec/sum(vec)
    assert min(vec)>0 and (y.dot(b)>=0>p.dot(b)) and vec.dot(b)<=-eps
    print('cone',n,'P',sum(p),'min H',min(H))
    return H,S,R,p,r,b,vec

def cones():
    K=sp.Matrix([[0,2,-5],[-5,0,8],[8,-5,0]])/5
    y=sp.Matrix([12,2,1])
    x=sp.Matrix([2,12,1])
    H,S,R,p,r,b,pi=cone_test(K,y,x)
    assert S==sp.Matrix([[40,15,-104],[24,10,-65],[15,6,-40]])
    assert 436*p==sp.Matrix([135,215,85]) and 436*r==sp.Matrix([215,135,85])
    assert 1308*b==sp.Matrix([77,29,-211]) and 19211*pi==sp.Matrix([5967,8127,5117])
    assert max((2*K.T+K)*y)<0 and max((2*K+K.T)*x)<0
    A=(K+sp.ones(3)-sp.eye(3))/3
    for n in [1,2]:
        for ids in combinations(range(3),n):
            B=A[list(ids),list(ids)]
            assert any(not sum(B.row(i)) for i in range(n))
            assert any(not sum(B.col(i)) for i in range(n))
    assert H==sp.Matrix([[200,125,80],[320,200,125],[125,80,50]])/3
    for V,v in [(S,y),(R,x)]:
        assert V**3==10*V**2+10*V-sp.eye(3)
        assert min(V*v-2*v)>0 and min(V**2*v-2*V*v)>0
    print('three',S,p,r,b,pi)
    # Exact enumeration of basic feasible prices, including all proper sets.
    L=sp.Matrix([[0,24,23,-20,-20],[-20,0,31,26,-20],
                [-20,-20,0,26,16],[9,-20,-20,0,21],[19,12,-20,-20,0]])
    K=L/20
    A=(K+sp.ones(5)-sp.eye(5))/3
    assert all(A[i,j]+A[j,k]+A[k,i]<2 for i,j,k in product(range(5),repeat=3)
               if len({i,j,k})==3)
    assert all(A[i,j]*A[j,i]==0 for i,j in product(range(5),repeat=2))
    M=2*K+K.T
    y=-M.T.inv()*sp.ones(5,1)
    x=-M.inv()*sp.ones(5,1)
    H,S,R,p,r,b,pi=cone_test(K,y,x)
    assert sum(p)==Q(30375,30398) and min(H)==Q(816,23)
    assert y*34371==sp.Matrix([669920,904580,618120,1422350,1507700])
    assert x*34371==sp.Matrix([1695350,716630,907290,647120,1156280])
    assert max(p.col_join(r))<Q(1,3)
    assert hereditary(L)
    assert pentagon()==L
    print('five',p,r,'prices before normalization',y,x)
    U=circulant(45,[1,2,3,4,5,6,7,14,22,30])
    A=lex(interval(4),[interval(3),interval(1),U,interval(1)])
    K=sp.eye(50)+3*exact_matrix(A)-sp.ones(50)
    x,y=[sp.Matrix([Q(a,3)]*3+[b]+[Q(c,len(U))]*len(U)+[d]) for
         a,b,c,d in [(3,3,4,4),(3,4,4,3)]]
    assert ((1-eye(50)-A-A.T)*(A@A==0)).sum()==0
    assert (A@A@A).trace()>0
    assert sum(cone_test(K,y,x)[3])==Q(10810,10811)

def finite_kills():
    for q in range(4,11):
        N=1+q*10**13
        K=tb.paired(q,low=False)
        J=tb.round_types(K,q,N)
        h=q-q//2-1
        for side,(w,b,d,r) in enumerate(types(J,q,N)):
            v=q+side*(q+2)
            T=reach_counts(J,q,N,h)[-1]
            if side: T=T.T
            heads=[j for j in range(len(w)) if j!=v and T[v,j]]
            assert heads==list(range(side*(q+2),side*(q+2)+h))
            raw=w[v]*b[v]+sum(max(0,b[j])*w[j] for j in heads)
            assert raw<0 and d[0]<=raw and sum(w)>q and r[0]==0
            if not side: print('split q-node',q,'floor(1e9 * uncapped margin)',raw*10**9//1)
    A=lex(interval(5),[interval(1)]*3+[interval(6),interval(1)])
    w,b,d,r=next(types(eye(len(A))+4*A,4,1))
    p=w/4
    assert list(6149*p)==[1217,1233,1229]+[205]*6+[1281]
    assert list(6149*b[:2]/4)==[-8,2] and d[0]/16==-Q(7270,37810201)
    print('q4 example',p,b/4,p[0]*b[0]/4,p[1]*b[1]/4,d,r)
    assert d[0]<0==r[0] and p[0]*b[0]+p[1]*b[1]<0
    # Check the other law and a fully interior lift.
    for n in [1,10**6+1]:
        J=eye(len(A))+4*A if n==1 else tb.round_types(
            (eye(len(A))*Q(1,4)+A)*Q(99999,100000),4,n)
        for w,b,d,r in types(J,4,n):
            assert d[0]<0==r[0]

def opt(steps=95):
    rng=np.random.default_rng(190319)
    stats=Counter()
    for mode in ('direct','relay'):
        seeds=list(tb.seeds())
        for q in range(5,9):
            seeds.append((f'cycle{q}',q,.999*(np.eye(q+1)/q+interval(q+1))))
        for name,q,K in seeds:
            if mode=='direct' and q!=3: continue
            v,U=scout(K,q,mode,rng,steps)
            # Independent exact replay of every endpoint after rounding.
            # A proposal near a positivity boundary is retried at higher precision.
            for e in (16,23,32):
                N=1+q*10**e
                try:
                    J=tb.round_types(U,q,N)
                    cases=list(types(J,q,N))
                    break
                except AssertionError:
                    if e==32: raise
            for w,b,d,r in cases:
                stats[mode,'laws']+=1
                stats[mode,'direct failures']+=int(d[0]<0)
                stats[mode,'relay failures']+=int(r[0]<0)
                if r[0]<0 or (q==3 and d[0]<0): print('new',q,J.tolist(),d,r)
    assert [stats[t,"laws"] for t in ("direct","relay")]==[36,80]
    assert stats["direct","direct failures"]==stats["relay","relay failures"]==0
    print('optimized',stats)

def balls(A,q):
    R=[np.zeros_like(A,dtype=int)]
    for _ in range(q):
        R.append(((R[-1]@A+A)>0).astype(int))
    assert not R[q].trace()
    return R

def graph_law(A,q):
    B=eye(len(A))+q*A
    p=tb.solve(B,ones(len(A)))
    assert min(p)>0 and (B@p==1).all()
    return p

def arc_test(A,q):
    n=len(A)
    p=graph_law(A,q)
    P=sum(p)
    o=A@p
    inc=A.T@p
    F=1-eye(n)-A-A.T
    R=balls(A,q)
    total=upper=var=0
    raw=0
    sink_pairs=[]
    all_sinks=True
    for i,j in zip(*np.where(A)):
        U=np.flatnonzero(A[i]*A[j]).tolist()
        E=[k for k in range(n) if F[j,k] and not A[k,i]]
        z=np.any(R[q-2][[j]+U,:],axis=0)
        z[U]=False
        M=sum(p[z])
        assert all(k in E or A[j,k] for k in np.flatnonzero(z))
        assert M<=o[j]-sum(p[U])+sum(p[E])
        D=p[j]-p[i]+q*(sum(p[U])-sum(p[E]))+(q-3)*(1-p[j])
        c=q-2-p[i]-(q-3)*p[j]-q*M
        assert D<=c
        total+=p[i]*p[j]*D
        upper+=p[i]*p[j]*c
        raw+=(q-2)*int(A[i].sum())-int(z.sum())
        if q==3 and U:
            assert c<=min(p[k]+3*(A[k,U]@p[U]) for k in U)-p[i]
            sinks=[k for k in U if not A[k,U].any()]
            if not sinks: all_sinks=False
            sink_pairs.extend((i,j,k,U,E) for k in sinks)
    var=q*(p@((inc-o)**2))
    assert total==(1-P)*(P-p@p)+var<=upper
    if len(set(p))==1:
        r=int(A[0].sum())
        assert raw>=n*r*(1+q*r-n)+sum(int(x-r)**2 for x in A.sum(0))
        if q==3 and all_sinks:
            assert n>=3*r+1
            if n==3*r+1:
                assert var==upper==raw==0
                for i,j,k,U,E in sink_pairs:
                    assert set(np.flatnonzero(A[k]))==(set(np.flatnonzero(A[j]))-set(U))|set(E)
                    assert ((A[i]*A[k])==(A[i]*F[j])).all()
    return total,upper

def local_square(A,p,X):
    P=sum(p)
    x=np.zeros(len(p),object)
    x[X]=p[X]
    g=(1-eye(len(A))-A-A.T)@p
    d=A@x
    a=A@(p-x)
    c=A.T@(p-x)
    w=g-d
    cost=x@w
    t=Q()
    for i in X:
        for j in X:
            if not A[i,j]: continue
            U=[k for k in X if A[i,k] and A[j,k]]
            E=[k for k in range(len(A)) if k!=j and not (A[j,k] or A[k,j])
               and not (A[k,i] and k in X)]
            D=p[j]-p[i]+3*(sum(p[U])-sum(p[E]))
            if U: assert D<=min(p[k]+3*A[k,U]@p[U] for k in U)-p[i]
            t+=p[i]*p[j]*D
    eps=1-P
    rhs=x@(3*w*w+p*(2*a-c-eps)-3*(a-c)*w)-t
    assert rhs==(1-3*eps)*cost
    return cost

def selector(A,p,X):
    F=1-eye(len(A))-A-A.T
    g=F@p
    x=np.zeros(len(p),object)
    x[X]=p[X]
    d=A@x
    B=(8+5*p)/39
    assert min(g-B)>=0
    alpha=Q(9,20)
    sigma={i:min([j for j in X if A[i,j]],key=lambda j:(sum(x[A[i]*A[j]>0]),p[j],j),
                 default=None) for i in X}
    reserve=charge=loss=brackets=0
    groups={j:[] for j in X}
    for i,j in sigma.items():
        if j is None:
            reserve+=p[i]*(F[i]@x)
            continue
        overlap=sum(x[A[i]*A[j]>0])
        hold=sum(x[k] for k in X if F[i,k] and not A[j,k])
        assert g[i]-d[i]>=hold+(p[i]-p[j])/3-overlap
        loss+=p[i]*overlap
        reserve+=p[i]*hold
        if p[i]<p[j]:
            groups[j].append(i)
            bad=sum(x[k] for k in X if A[j,k] and not A[i,k] and
                    sigma[k]!=None and A[sigma[k],i])
            loss+=alpha*p[i]*(overlap+bad)
            charge+=p[i]*(d[j]-overlap-bad)
    for j,Y in groups.items():
        t=p[j]
        a=sum(p[Y],Q())
        m=Q(1,3)-t
        G=p[Y]@F[np.ix_(Y,Y)]@p[Y]
        charge+=G
        assert G+p[Y]@p[Y]>=max(0,a-m)**2/2
        # Peel using a reverse gap witness and verify the telescoping estimate.
        W=Y[:]
        while W:
            i=next(i for i in W if p[W]@A[W,i]<=p[W]@F[W,i])
            assert p[i]+2*(p[W]@F[W,i])>=sum(p[W])-m
            W.remove(i)
        L=sum((p[i]*(t-p[i])/3 for i in Y),Q())-alpha*G
        E=alpha*a*d[j]+(1-alpha)*t*max(0,B[j]-d[j])-L
        assert L<=t/9 and E>=0
        brackets+=E
    assert reserve>=charge
    cost=x@(g-d)
    assert cost>=brackets-loss
    return not loss

def graph_checks():
    count=Counter()
    for name,q,A in tb.controls()[5:]+[('base10',3,tb.BASE),('Best14',3,tb.BEST)]:
        p=graph_law(A,q)
        arc_test(A,q)
        count['square']+=1
        if q==3:
            sets=[list(range(len(A)))]
            sets += [list(np.flatnonzero(row)) for row in A]
            if len(A)<=10:
                sets += [[j for j in range(len(A)) if mask>>j&1] for mask in range(1,2**len(A))]
            for X in sets:
                cost=local_square(A,p,X)
                ok=selector(A,p,X)
                assert cost>=0
                count['subsets']+=1
                count['zero losses']+=int(ok)
    print('graphs',count)


def master_and_completion():
    for q in (3,4):
        A=lex(interval(q+1),[interval(q+1)]+[interval(1)]*q)
        B=eye(len(A))+q*A
        p=graph_law(A,q)
        R=balls(A,q)
        v=len(A)-1
        for k in range(1,q):
            U=list(np.flatnonzero(R[k][v]))
            L=B[np.ix_(U,U)]
            req=1-L@p[U]
            if k==1:
                x=ones(q+1)*Q(q,(q+1)**2)
                y=ones(q+1)*Q(q,q+1)
            else:
                x=eye(len(U))[-1]*Q(q,q+1)
                y=eye(len(U))[-1]*q
            assert min(x)>=0 and min(L@x-req)>=0 and min(y)>=0 and max(L.T@y)<=q
            assert sum(x)==y@req/q==Q(q,q+1) and sum(p[U])+sum(x)>=1
        for v in range(len(A)):
            k=q-2
            U=list(np.flatnonzero(R[k][v]))
            Z=R[k][np.ix_(U,U)]
            zz=R[2][np.ix_(U,U)]
            for i in U:
                S=[j for j in np.flatnonzero(A[i]) if j not in U and A[j,U].any()]
                X=U+S
                assert v not in X
                W=balls(A[np.ix_(X,X)],q)
                assert W[2][X.index(i)]@p[X]-sum(p[S])==R[2][i,U]@p[U]
            u=Z@p[U]
            t=zz@p[U]
            slack=sum(p[U])**2-p[U]@p[U]-p[U]@(u+t)
            assert slack==p[U]@(1-eye(len(U))-Z.T-zz)@p[U]>=0
            if q==3: assert slack==0
    print('master and completion primal/dual checks passed')

def threshold_checks():
    for q in (3,4):
        A=interval(q)
        n=len(A)
        F=1-eye(n)-A-A.T
        K=eye(n)+q*A-1
        H=np.array([[Q(t) for t in row] for row in exact_matrix(K).inv().tolist()],object)
        assert H.min()>=0
        S=-H.T@K
        for m in range(1,2**n-1):
            D=[i for i in range(n) if m>>i&1]
            Y=[i for i in range(n) if i not in D]
            u=np.array([Q(i+1) if i in D else Q(0) for i in range(n)],object)
            x=H@u
            z=x.copy()
            z[Y]=0
            w=x-z
            t=K@z
            assert (K@w)[Y].tolist()==list(-t[Y])
            a=sum(w)
            y=np.maximum(a-q*A@w,0)[Y]
            assert (y==np.maximum(w+t,0)[Y]).all()
            cost=y@y+Q(q,q-2)*(w@F@w)-a*a
            neg=np.minimum(w+t,0)[Y]
            assert w@K@w==u@S@z+z@K@z
            assert cost==t[Y]@t[Y]-neg@neg-Q(2*(q-1),q-2)*(w@K@w)>=0
    print('threshold identity on all proper complements of two forbidden cycles')

def dispersion_constants():
    a=Q(9,20)
    for t in [Q(0),Q(1,3)]:
        B=(8+5*t)/39
        assert a*B>=t/3 and (1-a)*B>Q(1,9)
        assert (Q(1,3)-t)/3+t/6<=Q(1,9)
    for q in range(3,90):
        m=q//2
        l=q-m
        t=l-1
        for u in (1-Q(3,2*q),1-Q(1,q)):
            c=sum((1-u**j)/(q*(1-u)) for j in (m,l,t))-1
            assert c>0
            if u==1-Q(3,2*q): assert u**m+u**l<1
            if u==1-Q(1,q) and q in (3,4): assert 2*c=={3:Q(4,9),4:Q(1,4)}[q]
    # Coefficients of the all-q exponential bound after shifting q.
    v=sp.symbols('v')
    for par,Q0 in [(0,4),(1,3)]:
        q=v+Q0
        b=sp.Rational(3,2)/q
        r=(q-2+par)/2
        t=(2-par)/(2*q)
        margin=sp.cancel(q**2*(t+t*t/2+r*(b+b*b/2)-sp.Rational(93,128)))
        assert min(sp.Poly(margin,v).all_coeffs())>=0
    z=Q(93,128)
    assert 1+z+z*z/2+z**3/6>2

def vt_checks():
    for q in range(3,12):
        for d in (1,2,5):
            A=interval(q*d+1,d)
            R=balls(A,q)
            assert all((R[j].sum(1)==d*j).all() for j in range(q+1))
            m=q//2
            assert ((R[2*m]-2*R[m]).sum(0)==0).all()
    # Product-set argument with a nontrivial stabilizer. V = C4[C4^4].
    n=4
    G=list(product(range(n),repeat=5))
    def mul(g,h):
        return ((g[0]+h[0])%4,)+tuple((h[1+i]+g[1+(i+h[0])%4])%4 for i in range(4))
    def image(g): return 4*g[0]+g[1]
    A=lex(interval(4),[interval(4)]*4)
    R=balls(A,3)
    H={g for g in G if image(g)==0}
    B={g for g in G if g in H or A[0,image(g)]}
    for j in range(1,4):
        U={g for g in G if g in H or R[j-1][0,image(g)]}
        W={mul(g,h) for g in U for h in B}
        assert W=={g for g in G if g in H or R[j][0,image(g)]}
        assert len(W)>=len(U)+len(B)-len(H)
    print('transitive ball checks passed')

def fan_detail(A,q):
    R=balls(A,q)
    n=len(A)
    r=int(A[0].sum())
    assert (A.sum(1)==r).all()
    stats=Counter()
    for i,j in zip(*np.where(A)):
        U=np.flatnonzero(A[i]*A[j]).tolist()
        z=np.any(R[q-2][[j]+U,:],axis=0)
        z[U]=False
        extra=(q-2)*r-int(z.sum())
        assert extra==0
        stats[(len(U),extra)]+=1
    print('fan',q,n,r,stats,arc_test(A,q))

def bridge():
    for name,q,A in tb.controls()[5:]:
        if q!=3: continue
        p=graph_law(A,q)
        M=1-eye(len(A))-2*A-A.T
        R=(eye(len(A))+3*A)*p
        C=eye(len(p))-R.T
        C[0]=1
        pi=tb.solve(C,eye(len(p))[0])
        assert (R.T@pi==pi).all() and min(pi)>0
        if min(M.T@p)<0 and min(M.T@pi)<0:
            assert name=='Mirror14' and min(M.T@p)==-Q(525971,4477292)
            assert p@M@p>0 and pi@M@p>0
            print('bridge',name,min(M.T@p),min(M.T@pi),p@M@p,pi@M@p)
            break
    else: assert False


def explicit_offsets():
    # Cross-check quotient reach against literal shortest paths, including a wrap.
    for q in (3,4,5,6):
        N=13
        n=q+1
        L=interval(n).astype(object)
        for i in range(n): L[i,(i+1)%n]=2+(i*5)%11
        L+=eye(n)*2
        J=eye(n)+q*L
        row=np.arange(N)
        blocks=[[((row[None,:]-row[:,None])%N<int(L[i,j])).astype(int)
                 if i!=j else interval(N,int(L[i,i])) for j in range(n)] for i in range(n)]
        A=np.block(blocks)
        R=balls(A,q)
        for h,M in enumerate(reach_counts(J,q,N,q),1):
            assert (R[h].reshape(n,N,n,N).sum(3)==(M*N)[:,None,:]).all()
    print('literal offset checks passed')

def same_law_checks():
    tested=0
    for q,A in [(3,tb.BASE),(3,tb.BEST),(4,interval(13,3))]:
        p=graph_law(A,q)
        B=eye(len(A))+q*A
        F=1-eye(len(A))-A-A.T
        eps=1-sum(p)
        m0=(A-A.T)@p-eps
        assert (B.T@p==1-q*(eps+m0)).all()
        for v in range(len(A)):
            iv=list(np.flatnonzero(A[:,v]))
            for k in range(1,min(len(iv),3)+1):
                for ids in combinations(iv,k):
                    Y=list(ids)
                    # Up to three vertices the reverse price uses a source.
                    j=next(j for j in Y if not sum(A[Y,j]))
                    assert max(B[Y,j])<=1
                    N=[i for i in range(len(A)) if F[v,i] and A[i,Y].any()]
                    assert q*sum(p[N])>=(q-1)*sum(p[Y])+p[v]+q*(m0[v]-m0[j])
                    tested+=1
    print('reverse price checks',tested)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    cones()
    bridge()
    split_profile()
    explicit_offsets()
    finite_kills()
    replay()
    master_and_completion()
    same_law_checks()
    threshold_checks()
    dispersion_constants()
    vt_checks()
    for q in (3,4,5):
        for d in [1,2]:
            fan_detail(lex(interval(q+1),[interval(q*d+1,d)]*(q+1)),q)
    graph_checks()
    opt()
    print('PASS Turn 19')
