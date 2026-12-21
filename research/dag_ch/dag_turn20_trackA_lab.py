"""Turn 20, Track A. Exact rational certificates, offline and in memory.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn20_trackA_lab.py
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.optimize import linprog, minimize
import dag_turn15_trackB_lab as types
from dag_turn14_trackA_lab import (free, gap, reach, prime, saturated, saturate, mutate,
                                   named, is_pd, interval, lex)
from dag_turn17_trackA_lab import fixtures, planted, forms


def forest_fit(n,z,c,edges,exact):
    """Solve for stationary transport on a forest. Mass units sum(z)."""
    N=sum(z)
    adj=[[] for _ in range(2*n)]
    for i,j in edges:
        adj[i].append(n+j)
        adj[n+j].append(i)
    seen=set()
    trees=[]
    num=0
    den=N*N
    for i in range(n):
        if i in seen or not adj[i]:
            continue
        order=[i]
        parent={i:-1}
        for k in order:
            for u in adj[k]:
                if u==parent[k]:
                    continue
                assert u not in parent
                order.append(u)
                parent[u]=k
        seen.update(order)
        X=sum(z[k] for k in order if k<n)
        C=sum(c[k-n] for k in order if k>=n)
        size=sum(k>=n for k in order)
        num+=Q(X*C,size) if exact else X*C/size
        den-=Q(X*X,size) if exact else X*X/size
        trees.append((order,parent,X,C,size))
    if num==0:
        return None
    assert den>0
    b=N*num/den
    bal=z[:]+[0]*n
    v=[0]*n
    f={}
    for order,par,X,C,size in trees:
        level=(C+b*X/N)/size
        for k in order:
            if k>=n:
                v[k-n]=level-c[k-n]
                bal[k]=N*v[k-n]/b
        for k in order[:0:-1]:
            u=par[k]
            f[min(u,k),max(u,k)-n]=bal[k]
            bal[u]-=bal[k]
        if exact:
            assert bal[order[0]]==0
    return b,v,f


def optimal(A,q,z,radius=1,exact=True,access=None):
    """Min D over y for x=z/sum(z), plus b,y,L. Only the final exact
    transport and KKT signs certify an optimum. Floating mode proposes x.
    """
    n=len(A)
    R=reach(A,radius) if access is None else access
    N=sum(map(int,z))
    assert N>0 and min(z)>=0
    c=list(map(int,q*(A@z)))
    z=list(map(int,z))
    support=[i for i in range(n) if z[i]]
    edges={(i,i):z[i] for i in support}
    tol=0 if exact else 1.e-9
    for it in range(50*n+20):
        sol=forest_fit(n,z,c,edges,exact)
        if sol is None:
            b=0
            y=[0]*n
            break
        b,y,target=sol
        neg=[k for k in target if target[k]<-tol]
        if neg:
            step,k=min((edges[k]/(edges[k]-target[k]),k) for k in neg)
            edges={a:edges[a]+step*(target[a]-edges[a]) for a in edges if a!=k}
            continue
        edges=target
        prices=[float(a+d) for a,d in zip(c,y)]
        choices=np.argmin(np.where(R,prices,np.inf),axis=1)
        best=[None]*n
        for i,j in edges:
            best[i]=j
        diff,i=min((prices[choices[i]]-prices[best[i]],i) for i in support)
        if diff>=-1.e-8:
            if not exact:
                break
            price=[a+d for a,d in zip(c,y)]
            order=sorted(range(n),key=price.__getitem__)
            rank=np.argsort(order)
            choices=np.argmin(np.where(R,rank,n),axis=1)
            diff,i=min((price[choices[i]]-price[best[i]],i) for i in support)
            if diff>=0:
                break
        edges[i,int(choices[i])]=0
    else:
        raise ArithmeticError("transport iteration")
    if exact:
        price=[a+d for a,d in zip(c,y)]
        order=sorted(range(n),key=price.__getitem__)
        rank=np.argsort(order)
        cols=np.argmin(np.where(R,rank,n),axis=1)
        L=[price[k] for k in cols]
        assert all(R[i,i] for i in range(n))
        assert sum(a*d for a,d in zip(z,L))==N*b
        if b:
            row=[0]*n
            col=[0]*n
            for (i,j),w in edges.items():
                assert R[i,j] and w>=0 and price[j]==L[i]
                row[i]+=w
                col[j]+=w
            assert row==z and all(b*u==N*v for u,v in zip(col,y))
        assert min(y)>=0 and sum(y)==b
        G=int(np.array(z,dtype=object)@gap(A)@np.array(z,dtype=object))
        cost=(Q(q*G,q-2)+sum(a*a for a in y)-b*b)/N**2
        return cost,Q(b,N),[Q(a,N) for a in y],[Q(a,N) for a in L]
    x=np.asarray(z)/N
    y=np.asarray(y,dtype=float)/N
    L=np.min(np.where(R,np.asarray(c)/N+y,np.inf),axis=1)
    return q/(q-2)*(x@gap(A)@x)+y@y-(b/N)**2,b/N,y,L


def path(n):
    return np.eye(n,k=1,dtype=np.int64)


def descend(A,q,z,radius=1,steps=12):
    """Projected descent with exact independent replay at the end."""
    R=reach(A,radius)
    F=gap(A)
    alpha=.22
    def project(x):
        a=np.sort(x)[::-1]
        u=(a.cumsum()-1)/np.arange(1,len(a)+1)
        return np.maximum(x-u.max(),0)
    def evaluate(z):
        x=z/sum(z)
        ans=optimal(A,q,z,radius,False,R)
        D,b,y,L=ans
        return D,q/(q-2)*(F@x)-b*L-q*(A.T@y)
    f,g=evaluate(z)
    for _ in range(steps):
        u=project(z/sum(z)-alpha*g)
        zz=np.rint(1.e6*u).astype(np.int64)
        ff,gg=evaluate(zz)
        if ff<f:
            z,f,g=zz,ff,gg
            alpha=min(.45,1.5*alpha)
        else:
            alpha*=.35
    return z,optimal(A,q,z,radius,True,R)


def digs(A,rng):
    n=len(A)
    yield rng.integers(1,201,n)
    yield np.maximum(1,np.rint(1000*rng.exponential(1,n)**3)).astype(np.int64)
    yield np.ones(n,dtype=np.int64)
    z=np.ones(n,dtype=np.int64)
    i,j=np.argwhere(A)[rng.integers(int(A.sum()))]
    z[i]=z[j]=500
    yield z


def prime17(r):
    A,K,D=planted(r,True)
    k=3*r+1
    for j in (0,1):
        A[2*j*k+r+1:(2*j+1)*k,4*k+j]=1
    return A


def lift(A,N,k,h):
    n=len(A)
    delta=(np.arange(N)[None,:]-np.arange(N)[:,None])%N
    return np.block([[(interval(N,int(k[i])) if i==j else
                       (delta<h[i,j]).astype(np.int64)) for j in range(n)]
                     for i in range(n)])


def badrows(A):
    return int(((A.sum(1)>0)&((A*(A@A.T==0)).sum(1)==0)).sum())


def cases():
    for name,q,A in named():
        if name in ('Z31','Z31edit','Mirror14','C7[C4^7]','nested','SplitCrown18',
                    'C4^3','Z63extra','double','Paley43','Z31binary','C13(1..3)',
                    'C16(1..3)','C6[C7,1,1,1,1,1]','product'):
            yield name+'-q'+str(q),q,A
    for name,A in fixtures():
        if name!='Mirror14':
            yield name,3,A
    for r in (1,6):
        k=3*r+1
        yield '4x'+str(k),3,lex(interval(4),[interval(k,r)]*4)
    yield 'Prime102',3,prime17(8)
    for q in (3,4,5,6):
        yield 'interval'+str(q),q,interval(3*q+1,3)
        yield 'DAG'+str(q),q,np.triu(np.ones((11,11),dtype=np.int64),1)
        yield 'path'+str(q),q,path(3)
    for q,J in [(3,types.J3),(4,types.J4)]:
        N=8 if q==3 else 9
        h=np.where(J>0,np.maximum(1,(J*N)//(q*(133 if q==3 else 393))),0)
        np.fill_diagonal(h,0)
        yield 'lift'+str(q),q,lift(h>0,N,np.ones(len(h),dtype=int),h)


def random_prime(n,q,rng,need_bad=True):
    for j in range(300):
        A=saturate(interval(n),q,rng)
        if prime(A) and (not need_bad or badrows(A)):
            assert reach(A,n-1).all() and free(A,q) and saturated(A,q)
            return A
    raise AssertionError((n,q))


def D_search():
    rng=np.random.default_rng(20311)
    totals=Counter()
    def run(A,q,radius,name,z,steps):
        zz,p=descend(A,q,z,radius,steps)
        totals[q,radius]+=1
        if p[0]<0:
            print("negative D",q,radius,name,zz.tolist(),p[0],flush=True)
            if q<=4 or radius>=q-2:
                print(A.tolist(),p,flush=True)
                raise AssertionError("new D counterexample")
            totals['known']+=1
        elif p[0]==0:
            totals['equal']+=1
        return p[0]
    for name,q,A in cases():
        assert free(A,q)
        stats=Counter()
        for j,r in sorted({(3,1),(q,q-2),(q,1)}):
            for z in digs(A,rng):
                val=run(A,j,r,name,z,10 if len(A)<45 else 3)
                stats[int(val>0)-int(val<0)]+=1
        print("D probes",name,len(A),badrows(A),dict(stats),flush=True)
    for q in (3,4):
        for n in range(12,29):
            for trial in range(3):
                A=random_prime(n,q,rng,q==3)
                for z in list(digs(A,rng))[:2]:
                    for radius in sorted({1,q-2}):
                        run(A,q,radius,'prime',z,14)
    print("D totals",dict(totals),flush=True)


def farkas(A,q):
    """Exclude the b-marginal itself by one strict integer combination."""
    g=forms(A,q)
    f=g.pop('f')
    L=np.vstack(list(g.values()))
    V=np.vstack((L,f))
    lp=linprog(np.r_[np.ones(len(L)),np.zeros(len(f))],V.T,-np.ones(V.shape[1]),
               bounds=[(0,None)]*len(L)+[(None,None)]*len(f))
    if not lp.success:
        return False
    w=np.rint(10**7*lp.x).astype(np.int64)
    assert min(w[:len(L)])>=0
    assert max(w.astype(object)@V)<0
    return True


def conditional(A):
    """Saturate the b-column with implications of y_i s_i = 0.
    Every added equality has a strict integer certificate."""
    G=forms(A)
    f=G.pop('f')
    L=np.vstack(list(G.values()))
    n=len(A)
    def exclusion(rows):
        V=np.vstack((L,f,*rows))
        lp=linprog(np.r_[np.ones(len(L)),np.zeros(len(V)-len(L))],
                   V.T,-np.ones(V.shape[1]),
                   bounds=[(0,None)]*len(L)+[(None,None)]*(len(V)-len(L)))
        if not lp.success:
            return False
        w=np.rint(10**8*lp.x).astype(np.int64)
        assert min(w[:len(L)])>=0 and max(w.astype(object)@V)<0
        return True
    rows=[]
    while not exclusion(rows):
        E=np.vstack((f,*rows))
        r=linprog(np.r_[np.zeros(n),np.ones(n)],-L[:,1:],L[:,0],
                  E[:,1:],-E[:,0])
        if not r.success:
            return None
        z=np.r_[1,r.x]
        gain=(G['y']@z)*(G['s']@z)
        for i in np.argsort(-gain):
            if gain[i]<1.e-8:
                return None
            u,v=G['y'][i],G['s'][i]
            if exclusion(rows+[v]):
                rows.append(u)
                break
            if exclusion(rows+[u]):
                rows.append(v)
                break
        assert len(rows)<=2*n
    return len(rows)


def marginal_stress():
    from dag_controls import masks
    rows=(7686,15884,15896,16176,16224,16321,16259,16135,6657,1024,
          10240,4096,512,6400)
    A=masks(rows)
    assert prime(A) and saturated(A,3) and reach(A,13).all()
    assert is_pd(gap(A)+3*A.T@A)[0]
    t=np.eye(14,dtype=np.int64)[[4,9,10,11,12]].sum(0)
    y3=np.eye(14,dtype=np.int64)[6]
    assert (gap(A)@t==A.T@y3).all() and min(3*A@t+y3)>=3
    assert int((A@t)[6])==4
    assert conditional(A)==3
    print("positive support marginal witness",3,flush=True)
    rng=np.random.default_rng(2020)
    c=Counter()
    seen=set()
    Z=dict(fixtures())['Relax14']
    for _ in range(240):
        B=mutate(Z,3,rng,np.ones(14))
        if not prime(B) or not reach(B,13).all() or B.tobytes() in seen:
            continue
        seen.add(B.tobytes())
        assert saturated(B,3)
        cnt=conditional(B)
        c[cnt]+=1
        if cnt is None:
            print('hard marginal', [sum(int(a)<<j for j,a in enumerate(row)) for row in B])
    assert not c[None] and sum(c.values())==35
    print("conditional certificates",dict(c),flush=True)


def complementary():
    A=dict(fixtures())['Relax14']
    G=forms(A)
    b=G['b'][0]; t,y,s,d,f=map(G.get,('t','y','s','d','f'))
    u=4*t[0]+6*t[5]+10*y[8]+6*y[10]+6*y[12]+2*s[8]+3*s[9]+3*s[11]+12*s[13]+12*d
    v=(13*t[0]+12*t[1]+42*t[2]+30*t[5]+90*y[3]+169*y[8]+51*y[10]+51*y[12]
       +59*s[8]+57*s[9]+57*s[11]+102*s[13]+102*d)
    assert (42*y[7]-8*b==u+np.array([-8,-3,-3,3,-3,3,-3,11,0,4,-3,4,-3,-6])@f).all()
    assert (42*s[7]-131*b==v+np.array([16,-30,0,0,0,30,-30,14,0,13,-15,13,-15,-30])@f).all()
    assert 8*131==1048


def prime_identity(r):
    k=3*r+1
    A=prime17(r)
    F=gap(A)
    assert prime(A) and free(A,3) and saturated(A,3)
    n=len(A)
    shift=np.r_[(np.arange(4*k)+2*k)%(4*k),4*k+1,4*k]
    assert (A[np.ix_(shift,shift)]==A).all()
    t=np.zeros(n,dtype=np.int64)
    y3=t.copy()
    for a in (0,2*k):
        t[a+r+1]=t[a+k+r]=1
        y3[a+2*r+1]=y3[a+k+2*r]=1
    assert (F@t==A.T@y3).all() and min(3*A@t+y3)>=3 and sum(y3)==4
    # Verify row identities on the whole symmetric variable space.
    I=np.eye(4*k+2,dtype=np.int64)
    ids=np.r_[np.arange(2*k),np.arange(2*k),2*k,2*k]
    t,y=I[ids],I[ids+2*k+1]
    z,u=4*k,k+r
    assert (A[:,u]>=A[:,z]).all() and (F[z]>=F[u]).all()
    assert set(np.flatnonzero(F[z]-F[u]))==set(range(1,r+1))
    assert set(np.flatnonzero(A[:,u]-A[:,z]))==set(range(r+1))|set(range(k+1,k+r))|{z}
    # Only the forced zeros contribute no coefficient.
    t=t.copy()
    y=y.copy()
    t[ids<=r]*=(ids[ids<=r]==0)[:,None]
    y[(ids<=r)|((ids>k)&(ids<k+r))]=0
    f=F@t-3*A.T@y
    e=t[:k]-3*y[(np.arange(k)+r)%k]
    a,b,c=t[:k].sum(0),t[k:2*k].sum(0),t[z]
    p,l,rho=y[:k].sum(0),y[k:2*k].sum(0),y[z]
    lam=3*(l+rho)-a
    D=3*rho-t[k]
    for i in range(k):
        W=e[(i+r+1+np.arange(r))%k].sum(0)
        assert (f[i]==W-lam-(i==0)*D+(1<=i<=r)*c).all()
    assert (f[k:2*k].sum(0)==(r+k)*b-3*(r*l+k*p+2*r*rho)+t[0]+(r+k)*c).all()
    assert ((A@t+y)[0]==b-t[k]).all()
    E=I[0]
    subs=np.array([E if j in (0,r) else E-c if j==2*r+1 else E+D for j in range(k)])
    win=np.array([subs[(i+r+1+np.arange(r))%k].sum(0) for i in range(k)])
    assert all((win[i]-win[-1]==(i==0)*D-(1<=i<=r)*c).all() for i in range(k))


def plus_tests():
    A=planted(6,False)[0]
    assert (A.sum(0)==25).all() and (A.sum(1)==25).all()
    assert (gap(A).sum(1)==25).all()
    complementary()
    for r in (8,9,10,12,16):
        prime_identity(r)
    print("positive-support identities, periods 8 9 10 12 16",flush=True)
    target={'Z31-q3','Z31edit-q3','Best14','Mirror14-q3','Prime10','base10','Arc12',
            'SplitCrown18-q3','Z63extra-q4','double-q3','Prime102'}
    for name,q,A in cases():
        if name in target:
            assert farkas(A,q),name
            target.remove(name)
    assert not target
    rng=np.random.default_rng(200314)
    for q in (3,4):
        cnt=Counter()
        for n in range(15,41):
            for _ in range(3):
                A=random_prime(n,q,rng,False)
                assert farkas(A,q),(q,n,A.tolist())
                cnt['linear']+=1
                cnt['badO']+=int(badrows(A)>0)
        print("positive-support random",q,dict(cnt),flush=True)


def supports():
    for q,J,N in [(3,types.J3,133),(4,types.J4,393)]:
        yield "power",q,J.astype(object)*Q(1,q*N)
    yield "compact",3,types.compact()[0][0]
    for q in range(3,6):
        yield "paired",q,types.paired(q)
    yield "small",5,types.small_five()
    for q,d in [(5,4),(6,2),(7,1)]:
        yield "heavy",q,types.heavy(q,d)
    for q in (4,5,6,7,10):
        yield "connected",q,types.paired(q,low=False)


def support(K):
    A=(K>0).astype(np.int64)
    np.fill_diagonal(A,0)
    return A


def bridge_transfer(A,q):
    n=q+2
    L=A[:n,:n]
    assert len(A)==2*n and A[:n,n:].sum()==A[n-1,-1]==1
    assert (L==lex(interval(q+1),[interval(1)]*q+[path(2)])[np.ix_(
        list(range(q))+[q+1,q],list(range(q))+[q+1,q])]).all()
    # Original label 0 has distance q to E.
    assert L[n-1,0] and (gap(L)[0]<=reach(L,q-2)[:,n-1]).all()
    P=np.zeros((2*n,n),dtype=np.int64)
    P[:n]=np.eye(n,dtype=np.int64)
    P[-1,0]=1
    assert (A[:n]<=L@P.T).all() and (gap(A)>=P@gap(L)@P.T).all()


def original_signs(name,K,q):
    if name=='compact':
        assert max(types.compact()[1])<0
        return
    if name=='power':
        N,J=(133,types.J3) if q==3 else (393,types.J4)
    else:
        N={'heavy':10**13+1,'small':10**8+1,
           'paired':1+q*10**13,'connected':1+q*10**22}[name]
        J=types.round_types(K,q,N)
    data=types.forms(J,q,N)
    C,w,_,_,_,R,H,_,_=data
    assert np.array_equal(support(C),support(K))
    if name in ('power','connected'):
        qm=sum(w)-q+1-C.T@w
        assert min(R@R@qm)<0
    elif name=='paired':
        v=np.zeros(q+2,dtype=np.int64)
        v[[2,q]]=1
        assert max(types.cut_data(data,q,np.r_[v,v],np.r_[v,v]))<0
    else:
        v=np.zeros(len(w),object)
        if name=='small':
            v[[0,10]]=1
        else:
            v[:(len(w)-3)//q]=1
        v[-1]=Q(q-2,2000)
        assert v@H@v<0


def hereditary(A,q):
    """A minimal induced failure is strong and prime, its H is PD,
    and the b-marginal has f=0. Every exclusion is exact."""
    counts=Counter()
    n=len(A)
    for size in range(q+1,n+1):
        for U in combinations(range(n),size):
            M=A[np.ix_(U,U)]
            if not (M.sum(1).min() and M.sum(0).min() and reach(M,size-1).all()):
                continue
            counts['strong']+=1
            if (M.sum(1)==1).all():
                counts['cycle']+=1
            elif not prime(M):
                counts['module']+=1
            elif not is_pd(gap(M)+q*(q-2)*M.T@M)[0]:
                counts['curvature']+=1
            elif farkas(M,q):
                counts['linear']+=1
            else:
                raise AssertionError(("undecided subset",q,U,M.tolist()))
    return dict(counts)


def integer_V(A,z,N,q):
    z=np.asarray(z,dtype=object)
    h=q-2
    y=np.maximum(0,N-q*A@z)
    return Q(h*(y@y)+q*(z@gap(A)@z),h*N*N)


def compare_lift():
    rng=np.random.default_rng(9045)
    for q in range(3,8):
        N=2*q+1
        B=interval(q+1)
        k=rng.integers(1,3,q+1)
        h=B*rng.integers(1,N,B.shape)
        A=lift(B,N,k,h)
        assert free(A,q)
        C=(h+np.diag(k)).astype(object)*Q(1,N)
        for _ in range(5):
            z=rng.integers(1,11,q+1).astype(object)
            a=z*Q(1,10)
            y=np.maximum(0,1-q*C@a)
            J=np.ones(B.shape,dtype=object)
            D=J-Q(1,N)*np.eye(q+1,dtype=object)-C-C.T
            uniform=N*(y@y)+Q(q,q-2)*a@D@a
            assert uniform==integer_V(A,np.repeat(z,N),10*N,q)
            t=rng.integers(0,11,len(A)).astype(object)
            mass=t.reshape(q+1,N).sum(1)
            assert integer_V(A,t,31,q)>=integer_V(B,mass,31,q)>=1
    A=lift(interval(4),4,[1]*4,interval(4))
    z=np.array([0,1,1,0]*2+[1,1,1,0]*2,dtype=np.int64)
    m=np.repeat(z.reshape(4,4).sum(1),4)
    assert integer_V(A,z,3,3)==22 and integer_V(A,m,12,3)==Q(68,3)
    u=np.array([0]*8+[1,0,0,0]+[1]*4)
    assert integer_V(A,u,3,3)==Q(31,3)
    assert integer_V(A,np.repeat([0,0,1,2],4),6,3)==Q(32,3)
    print("type expansion and averaging counterexample",flush=True)


def density_score(K,q,z):
    """Scale an integer ray precisely to the least covering scale."""
    n=len(z)
    a=np.array(list(map(int,z)),dtype=object)
    m=q*min(K@a)
    assert m>0
    J=np.ones((n,n),dtype=object)
    val=Q(q,q-2)*(a@(J-K-K.T)@a)/m**2
    assert val>=1,(K.tolist(),q,z.tolist(),val)
    return Q(val)


def density_ray(K,q,rng):
    # Improve a ray by minimizing the gap quadratic subject to coverage.
    n=len(K)
    C=K.astype(float)
    H=1-C-C.T
    x=rng.uniform(.1,2,n)
    x/=q*min(C@x)
    res=minimize(lambda u:(u@H@u,2*H@u),x,jac=True,method='SLSQP',
                 bounds=[(0,None)]*n,options={'maxiter':80,'ftol':1.e-11},
                 constraints={'type':'ineq','fun':lambda u:q*C@u-1,'jac':lambda u:q*C})
    w=np.clip(res.x,0,1.e6)
    return np.maximum(1,np.rint(w*10**6)).astype(np.int64)


def type_checks():
    from dag_turn14_trackA_lab import split_certificate
    rng=np.random.default_rng(2033)
    c=Counter()
    for name,q,K in supports():
        A=support(K)
        assert free(A,q) and min(K.flat)>=0 and max(K.flat)<=1 and max(K.diagonal())<=Q(1,q)
        n=len(A)
        original_signs(name,K,q)
        if name in ('paired','compact','connected'):
            bridge_transfer(A,q)
        if name=='heavy':
            # Remove b by transfer to 0, then delete the new source c.
            S=A[:,:].copy()
            U=list(range(n-2))+[n-1]
            B=S[np.ix_(U,U)]
            P=np.eye(n-1,dtype=int)[list(range(n-2))+[0,n-2]]
            assert (B@P.T>=S[U]).all() and (gap(S)>=P@gap(B)@P.T).all()
            assert not B[:,-1].any()
            assert (B[:-1,:-1]==interval(n-2,(n-3)//q)).all()
            how='transfer'
        elif name=='connected':
            how='bridge'
        elif name in ('paired','compact'):
            how=hereditary(A,q)
        else:
            how=split_certificate(A,q)
        print('type support',name,q,n,how,flush=True)
        for _ in range(5):
            z=density_ray(K,q,rng)
            val=density_score(K,q,z)
            c['input']+=1
        best=None
        for i in range(20):
            den=1000
            P=A*rng.integers(700,1001,A.shape)
            np.fill_diagonal(P,rng.integers(1,den//q+1,n))
            if i==0:
                U=A.astype(object)+Q(1,q)*np.eye(n,dtype=object)
            else:
                U=P.astype(object)*Q(1,den)
                if best is not None:
                    U=np.where(rng.random(A.shape)<.15,U,best[1])
            z=density_ray(U,q,rng)
            val=density_score(U,q,z)
            if best is None or val<best[0]:
                best=val,U
            c['perturbed']+=1
    # Independent random high-transitivity supports. Optimize both the
    # rational density matrix and its ray, without assuming the theorem.
    for q in (3,4,5,6):
        for n in range(12,27,2):
            A=max((saturate(interval(n),q,rng) for _ in range(4)),
                  key=lambda A:int((A*(A@A)).sum()))
            assert free(A,q) and saturated(A,q)
            best=None
            for i in range(12):
                H=A*rng.integers(600,1001,A.shape)
                np.fill_diagonal(H,rng.integers(100,1001,n)//q)
                U=H.astype(object)*Q(1,1000)
                if best is not None:
                    U=np.where(rng.random(A.shape)<.25,U,best[1])
                z=density_ray(U,q,rng)
                val=density_score(U,q,z)
                if best is None or val<best[0]:
                    best=val,U
                c['random']+=1
    print('type trials',dict(c),flush=True)


def radii_checks():
    for q in range(3,14):
        z=np.r_[1,1,1,np.zeros(q-2,dtype=int)]
        val,b,y,L=optimal(interval(q+1),q,z)
        if q>=4:
            assert (b==Q(2*q,13) and val==Q(2*q,9*(q-2))-Q(2*q*q,117)
                    and y[:4]==[b/6,b/6,b/3,b/3])
            assert (val<0)==(q>=5)
        for s in range(1,7):
            z=np.array([s+1]+[1]*(s+1))
            v,b,y,L=optimal(path(s+2),q,z,s)
            G=Q(s*(3*s+1),4*(s+1)**2)
            assert b==Q(q,3*s+2) and y==[b/(2*s+2)]*(s+1)+[b/2]
            assert v==Q(q,q-2)*G-Q(q*q,4*(s+1)*(3*s+2))
            assert (v<0)==(q*(q-2)>9*s*s+Q(2*s,s+1))
        for d in (1,2,3):
            for surplus in (1,2,5):
                n=q*d+surplus
                A=interval(n,d)
                P=interval(n,1)
                P=np.linalg.matrix_power(P,d)
                V=sum(np.linalg.matrix_power(P,j) for j in range(1,q-1))
                assert (V@A<=gap(A)).all() and not V.diagonal().any()
                assert (V.sum(1)==q-2).all() and (V.sum(0)==q-2).all()
    a,m=sp.symbols('a m')
    assert sp.expand((1-(1-a)*m)**2-a*(2-a)*(1-m*m)-(1-a-m)**2)==0
    print('path, cycle and radius certificates passed',flush=True)


def verify_fiber(A,x,b,choice):
    """No radicals needed. Verify (6) after cancelling the scalar v.w."""
    n=len(A)
    N=int(sum(x))
    assert free(A,3) and (A[np.arange(n),choice]>0).all()
    F=gap(A)
    y=np.maximum(0,b-3*A@x)
    s=np.maximum(0,3*A@x-b)
    J=np.eye(n,dtype=np.int64)[choice]
    v=J.T@x
    K=int(v@s)
    same=J@J.T
    g=(same*F)@x
    e=(F*(1-J@A))@x
    m=(same*A)@x
    indeg=(same*A.T)@x
    mu=(A*(J@A))@x
    W=(A*(1-same))@x
    lam=np.array([max(mu[k]-mu[i] for k in range(n)
                      if k==i or same[i,k]*A[i,k]) for i in range(n)])
    G0,E,G,U,L=map(int,(x@g,x@e,x@F@x,x@mu,x@lam))
    assert G0<=E and int(v@A@x)==G-E+U
    R=int(x@(b-3*W))
    A0=int(v@v)
    D=int(3*G+y@y-b*b)
    d=N-b
    assert D==b*d+y@y-v@y+K+3*(E-U)
    assert 3*N*d==3*A0-2*R-3*G0-v@y+K+3*(E-U)
    # H = v.w + H0. Both occurrences of v.w cancel exactly.
    H0=Q(6*E-3*G0+6*L-2*R,2)
    P0=6*E-3*G0-12*U-6*L+4*K+2*H0
    C0=3*E+3*U+6*L-K-2*H0
    assert 3*(D+d*d)==A0+int(y@y)+3*G0+2*int((v-y)@(v-y))+P0
    assert 3*N*(b-N)+3*A0==int(v@y)+C0
    for j in set(choice):
        S=np.flatnonzero(choice==j)
        p=int(v[j])
        pair=Q(p*p-int(x[S]@x[S]),2)
        eg=int(x[S]@g[S])
        E0=int(x[S]@e[S])
        U0=int(x[S]@mu[S])
        ell=y-s-x
        theta=x+3*(m+mu)+ell
        C=3*p*eg-p*pair
        rest=0
        for i in S:
            rest+=3*int(x[i]*((e[i]-g[i])*(p-m[i])+mu[i]*(p+m[i]-indeg[i])))
            for k in S:
                if not A[i,k]:
                    continue
                assert W[k]-W[i]<=e[i]-g[i]+mu[k]-mu[i]
                rho=3*(e[i]-g[i])-theta[i]+theta[k]
                assert rho>=0
                C+=int(x[i]*x[k]*(x[i]-x[k]+3*(m[i]-m[k])))
                rest+=int(x[i]*x[k]*(rho+ell[i]-ell[k]))
        assert C>=0 and C+rest==3*p*(E0+U0)-p*pair
    return E,U,L,G0,K,H0,R,A0,v,y


def elimination_checks():
    rng=np.random.default_rng(20017)
    count=0
    for name,q,A in cases():
        if A.sum(1).min()==0:
            continue
        n=len(A)
        z=rng.integers(1,16,n)
        # Second-neighborhood selection and minimum overlap may differ.
        for i in range(n):
            S=np.flatnonzero(A[i])
            B=A[np.ix_(S,S)]
            alpha=B@z[S]
            second=((B@B>0)*gap(B))@z[S]
            assert max(second-alpha)>=0
            assert min(3*alpha+z[S])<=sum(z[S])
            assert 3*int(min(alpha))**2<=int(z[S]@gap(B)@z[S])
        for _ in range(3):
            sel=np.array([rng.choice(np.flatnonzero(row)) for row in A])
            verify_fiber(A,z,int(sum(z)),sel)
            count+=1
    A=lex(interval(4),[interval(4)]*4)
    out=verify_fiber(A,np.ones(16,dtype=np.int64),16,(np.arange(16)+4)%16)
    E,U,L,G0,K,H0,R,A0,v,y=out
    assert (E,U,L,G0,K)==(16,16,0,0,0)
    assert np.array_equal(v,y) and min(v)==1 and max(v)==1
    assert H0+int(v@y)==48
    # Run the one-charge elimination with exact squared bounds.
    for name,A in fixtures():
        n=len(A)
        F=gap(A)
        z=rng.integers(1,18,n)
        y=rng.integers(0,13,n)
        r=3*A@z+y
        L=np.min(np.where(reach(A,1),r,10**8),axis=1)
        U=set(range(n))
        w2=int(3*z@F@z+y@y)
        charge=0
        while U:
            T=sorted(U|set(np.flatnonzero(A[sorted(U)].sum(0))))
            low=min(int(3*A[i,T]@z[T]+y[i]) for i in T)
            cand=[(int(L[i]-3*sum(z[j] for j in range(n) if j not in U and F[i,j])),i)
                  for i in U]
            val,i=min(cand)
            assert val<=low and low**2<=w2
            charge+=int(z[i])*(int(L[i])-val)
            U.remove(i)
        assert 2*charge==3*int(z@F@z)
    print("fiber, overlap, cubic and elimination checks",count,flush=True)


def reversed_checks():
    count=0
    for name,q,A in cases():
        n=len(A)
        h=q-2
        F=gap(A)
        e=np.ones(n,dtype=np.int64)
        I=np.eye(n,dtype=np.int64)
        T=np.block([[I-q*h*A,h*e[:,None]],[q*e[None,:],np.array([[-1]])]])
        Tt=T.copy()
        Tt[:n,:n]=I-q*h*A.T
        M=np.diag([q]*n+[h])
        H=F+q*h*A.T@A
        v=A.T@e
        S=np.block([[q*H,-q*h*v[:,None]],[-q*h*v[None,:],np.array([[h*(n-1)]])]])
        assert np.array_equal(T.T@M,M@Tt)
        assert np.array_equal(T.T@M@T-(q-1)**2*M,q*h*S)
        # Exact expansion including the stationarity errors g and d.
        x=np.array([Q((i*29)%11+1,5*n) for i in range(n)],dtype=object)
        y=np.maximum(0,1-q*A@x)
        s=np.maximum(0,q*A@x-1)
        a=x+h*y
        B=q*sum(x)-1
        u=B-q*A.T@a
        for eps in (Q(0),Q(1,13)):
            c=1-eps
            d=sum(y)-c
            g=F@x+eps*x-h*A.T@y
            assert (u==q*c*x-y+s+q*g).all()
            gp=F@a+eps*a-h*A@u
            assert (gp==g+h*(d-c*s-A@s)-q*h*A@g).all()
            ordrev=u@u+Q(q,h)*(a@F@a+eps*(a@a))-c*B*B
            assert ordrev==s@s+d*(q*sum(a)-B)+q*((u+s)@g)+Q(q,h)*(a@g)
        count+=1
    for name,A in fixtures():
        F=sp.Matrix(gap(A))
        A=sp.Matrix(A)
        n=A.rows
        e=sp.ones(n,1)
        H=F+3*A.T*A
        Hp=F+3*A*A.T
        if not H.det(method='domain-ge') or not Hp.det(method='domain-ge'):
            continue
        G=Hp.inv(method='DM')
        x=H.inv(method='DM')*A.T*e
        xp=G*A*e
        y=e-3*A*x
        delta=1-sum(y)
        dp=1-n+3*sum(A.T*xp)
        B,bp=3*sum(x)-1,3*sum(xp)-1
        assert B*xp==x+y+delta*G*e and dp*B==delta*bp
        if delta:
            assert B*bp==1+3*sum(y)+3*delta*sum(G*e)
    # Nonuniform equality pair with active thresholds, including zero residuals.
    A=dict(fixtures())['Five']
    x=np.array([1,3,3,3,2],dtype=object)*Q(1,12)
    y=1-3*A@x
    B=3*sum(x)-1
    xp=(x+y)/B
    yp=(3*x-y)/B
    bp=3*sum(xp)-1
    assert min(y)>=0 and min(yp)>=0 and B*bp==4
    assert (3*x==y+B*yp).all() and (3*xp==yp+bp*y).all()
    assert (A@(y+B*yp)+y==1).all() and (A.T@(yp+bp*y)+yp==1).all()
    print("reversal identities and scaled singular matrix",count,flush=True)


def all_cutoff_checks():
    q,E,G0,K,A0,u2,y2,uy,vw,eta,d,H=sp.symbols("q E G0 K A0 u2 y2 uy vw eta d H")
    h=q-2
    kappa=q/h
    R=vw+q*(E-G0)+eta*q*G0/2-H
    qd=q*A0-2*R-q*G0-h*uy+q*E+K
    prod=qd+q*y2-q*uy+kappa*(q*E+K)
    square=(A0+y2+kappa*G0-2*vw+(q-1)*(u2+y2-2*uy)
            +(q-1)*(A0-u2)+2*kappa*E+(q-kappa-eta*q)*G0+(1+kappa)*K)
    assert sp.cancel(prod-square-2*H)==0
    assert sp.cancel(4+h**2/(q-1)-q**2/(q-1))==0
    m=sp.Symbol("m")
    assert sp.expand((q-1-m)*(1+h)-h*q*(1-m*m)
                     -(1-(q-1)*m+q*h*m*m))==0
    assert sp.expand((q-1)**2-q*h)==1
    # Persistent repeated target on a tight cycle with an extra feeder.
    for q in range(4,13):
        h=q-2
        n=q+3
        A=np.zeros((n,n),dtype=np.int64)
        A[:q+1,:q+1]=interval(q+1)
        A[-2:,0]=1
        A[-2,-1]=1
        assert free(A,q)
        sig=np.r_[np.arange(1,q+1),0,0,0]
        P=np.eye(n,dtype=np.int64)[sig]
        assert (A[np.arange(n),sig]>0).all()
        V=sum(np.linalg.matrix_power(P,j) for j in range(1,h+1))
        assert (V@A<=gap(A)).all() and not V.diagonal().any()
        x=np.arange(1,n+1,dtype=np.int64)
        v=P.T@x
        hu=V.T@x
        assert hu@hu<=h*h*(v@v)
        assert (hu<=sum(x)-x).all()
        assert int(hu@A@x)==int(x@gap(A)@x-x@(gap(A)-V@A)@x)
    A=np.zeros((8,8),dtype=np.int64)
    A[0,1:5]=1
    for i,j in ((1,2),(2,3),(3,4),(4,5),(5,1),(5,6),(6,7),(7,0)):
        A[i,j]=1
    assert free(A,4) and prime(A) and reach(A,7).all()
    for row in A:
        U=np.flatnonzero(row)
        assert not np.linalg.matrix_power(A[np.ix_(U,U)],len(U)).any()
    sinks=A*(A@A.T==0)
    assert list(np.flatnonzero(sinks[0]))==[4] and list(np.flatnonzero(sinks[4]))==[5]
    assert A[0]@A[5]>0
    print('successive-row obstruction',hereditary(A,4),flush=True)


def extra_probes():
    rng=np.random.default_rng(171)
    c=Counter()
    for k in range(600):
        n=int(rng.integers(4,16))
        A=np.triu((rng.random((n,n))<rng.uniform(.2,1)).astype(np.int64),1)
        if not A.sum():
            continue
        if k%2:
            A=saturate(interval(n),4,rng) if n>4 else A
            A=A*(rng.random((n,n))<rng.uniform(.55,1))
        if not A.sum():
            continue
        assert free(A,4)
        for z in list(digs(A,rng))[:2]:
            zz,p=descend(A,4,z,steps=13)
            assert p[0]>=0,(A.tolist(),zz.tolist(),p)
            c['DAG' if k%2==0 else 'deleted']+=1
    for name,q,A in cases():
        if badrows(A)==0:
            continue
        for z in list(digs(A,rng))[:2]:
            z,_=descend(A,3,z,steps=8)
            for floor in (1,1000):
                a=z+floor
                assert min(a)>0 and optimal(A,3,a)[0]>=0
                c['positive3']+=1
    print("additional exact transport minima",dict(c),flush=True)


def main():
    radii_checks()
    D_search()
    extra_probes()
    elimination_checks()
    all_cutoff_checks()
    plus_tests()
    marginal_stress()
    reversed_checks()
    compare_lift()
    type_checks()
    print("All Turn 20 checks passed.",flush=True)


if __name__=='__main__':
    main()

