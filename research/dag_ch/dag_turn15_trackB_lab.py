"""Turn 15, Track B. Floating point proposes, integers and fractions certify.
Run with OPENBLAS_NUM_THREADS=1 and -B. No file outputs. K=J/(qN), w=qp, y=qr.
"""
from fractions import Fraction as F
from math import lcm
from argparse import ArgumentParser
from collections import Counter
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from dag_controls import masks, interval, controls

BASE=masks([48,5,128,70,544,524,19,337,75,270])
BEST=masks([14848,13317,10241,4119,8198,29,186,52,744,208,928,1856,3712,7424])
J3=np.eye(10,dtype=int)*133+396*BASE
for i,j,c in [(1,1,4),(3,1,219),(4,5,378),(6,1,117),
              (8,0,3),(8,3,333),(8,6,255),(9,1,174)]:
    J3[i,j]=c
J4=np.array([
 [5,0,0,0,1568,1568,0,0,0,0,0],
 [1568,5,0,0,0,0,0,0,0,0,0],
 [0,0,393,0,0,0,0,1568,0,0,0],
 [0,1552,388,245,0,0,0,1568,0,0,0],
 [0,0,0,0,393,1564,0,0,0,1252,1568],
 [0,0,1384,0,0,393,0,0,0,1564,0],
 [444,4,0,0,1568,0,393,0,0,0,0],
 [0,1164,0,0,0,0,1568,393,0,0,0],
 [0,784,388,396,0,0,0,1568,393,0,0],
 [0,0,1568,1568,0,0,0,0,1568,393,0],
 [0,0,656,92,0,1568,0,0,1568,712,393]])

def solve(A,b):
    a,rhs=[],[]
    for row,v in zip(A,b):
        t=lcm(F(v).denominator,*(F(x).denominator for x in row))
        a.append([int(x*t) for x in row])
        rhs.append([int(v*t)])
    X,d=DomainMatrix.from_list(a,ZZ).solve_den(DomainMatrix.from_list(rhs,ZZ))
    x=np.array([F(int(v[0]),int(d)) for v in X.to_list()],object)
    assert (A@x==b).all()
    return x

def free_strong(A,q):
    A=A.astype(int)
    B=np.eye(len(A),dtype=int)
    reach=B.copy()
    for t in range(1,len(A)+1):
        B=((B@A)>0).astype(int)
        if t<=q and B.trace(): return False
        reach|=B
    return bool(reach.all())

def paired(q,a=F(1,1000),low=True):
    """Split cycle and reverse, connected or split transport."""
    n=q+1
    s=F(1,q)
    I=np.eye(n,dtype=object)
    L=interval(n).astype(object)+s*I
    b=-solve(L,I[q-1])
    z=1/(1+s)+a*b
    w=np.append(z,a)
    K=np.zeros((n+1,n+1),object)
    K[:n,:n]=L
    K[q-1,n]=K[n,q]=1
    K[n,n]=s
    K[n,0]=(1-z[q]-s*a)/z[0]
    assert min(w)>0 and (K@w==1).all()
    g=s/(1+s)-L.T@b-I[q]-s*I[0]
    assert g[2]+g[q]<0
    rho,eps,eta,bridge=F(1,10**7),F(1,10**8),F(1,10**10),F(1,1000)
    x=(1+rho)*w
    G=np.zeros_like(K)
    G[n,n]=bridge
    Y=K+eta*np.eye(n+1,dtype=object)
    Y=Y*((1-eps*G.sum(1))/(Y@x))[:,None]
    demand=1-eps*Y.sum(0)
    D=np.zeros_like(K)
    reg=list(range(q-1,-1,-1))+[q]
    groups=([[2,q],[i for i in reg if i not in (2,q)]] if low else [reg])
    attach=reg[q-2:q] if low else reg[q-1:q+1]
    for i in attach:
        D[i,n]=D[n,i]=demand[n]/sum(x[k] for k in attach)
    for ids in groups:
        m=len(ids)
        for i,v in enumerate(ids,1):
            for j,u in enumerate(ids,1):
                if (i+j)%m in (0,1): D[u,v]=(1+s)/2
        tree=[ids[-1]]
        edges=[]
        for v in tree:
            for u in ids:
                if u not in tree and D[v,u]:
                    tree.append(u)
                    edges.append((u,v))
        assert len(tree)==m and D[tree[0],tree[0]]>0
        for u,v in reversed(edges):
            D[u,v]+=(demand[u]-D[u]@x)/x[v]
            D[v,u]=D[u,v]
        v=tree[0]
        D[v,v]+=(demand[v]-D[v]@x)/x[v]
    assert (D@x==demand).all() and (D==D.T).all()
    H=np.block([[Y,G],[D,Y.T]])
    w=np.r_[x,[eps]*(n+1)]
    y=np.r_[[eps]*(n+1),x]
    assert (H@w==1).all() and (H.T@y==1).all()
    assert H.min()>=0 and H.max()<1 and 0<H.diagonal().min()<=H.diagonal().max()<s
    assert free_strong(H-np.diag(H.diagonal())>0,q)
    return H

def round_types(K,q,N):
    J=np.array([[int(q*(N*F(x)//1)) if i!=j else
                 int(1+q*((N*F(x)-F(1,q))//1)) for j,x in enumerate(row)]
                for i,row in enumerate(K)],object)
    assert ((J>0)==(K>0)).all()
    return J

def forms(J,q,N,direct=False):
    """Arrays for q times the mass forms in the text."""
    J=J.astype(object)
    n=len(J)
    h=q-2
    d=J.diagonal()
    A=J-np.diag(d)
    if direct: assert N==1 and (d==1).all() and ((A==q)|(A==0)).all()
    else: assert min(d)>=q+1 and all((x-1)%q==0 and x-1<N for x in d)
    assert A.min()>=0 and (direct or A.max()<q*N) and all(x%q==0 for x in A.flat)
    assert free_strong(A>0,q)
    one=np.ones(n,object)
    K=J*F(1,q*N)
    w,y=solve(K,one),solve(K.T,one)
    W=sum(w)
    assert min(w)>0 and min(y)>0 and W==sum(y)
    R=K*w
    z=W-1-K.T@w
    zz=W-1-K@y
    assert min(z)>0 and min(zz)>0
    assert (R.sum(1)==1).all() and (y@R==w).all()
    assert w@z==y@zz==W*(W-2)
    H=np.diag(w*z)-F(h,2)*(w[:,None]*R+R.T*w)
    U=y[:,None]*R
    L=np.block([[np.diag(y*zz),-h*U],[-h*U.T,np.diag(w*z)]])
    assert H.sum()==W*(W-q) and L.sum()==2*H.sum()
    return K,w,y,z,zz,R,H,U,L

def cut_data(data,q,left,right):
    K,w,y,z,zz,R,H,U,L=data
    u,v=np.array(left,object),np.array(right,object)
    h=q-2
    e=u@U@v
    C=u@(y*zz)+v@(w*z)-2*h*e
    assert C==np.r_[u,v]@L@np.r_[u,v]
    return C/q,(C-F(h,2)*(u@y+v@w-2*e))/q

def witness(q,N,a=F(1,1000),verbose=False):
    J=round_types(paired(q,a),q,N)
    data=forms(J,q,N)
    K,w,y,z,zz,R,A2,U,L=data
    G=np.zeros(q+2,dtype=int)
    G[[2,q]]=1
    o=G*0
    eq=cut_data(data,q,np.r_[G,G],np.r_[G,G])
    dis=cut_data(data,q,np.r_[o,G],np.r_[G,o])
    if verbose: print('J',J.tolist(),'w',w.tolist(),'y',y.tolist(),'cuts',eq,dis)
    assert max(eq+dis)<0 and sum(w)>q
    return J,data,eq,dis

def seeds():
    I=np.eye(5)
    crown=np.block([[0*I,I],[1-I,0*I]])
    mirror=next(A for name,q,A in controls() if name=='Mirror14')
    for name,A in [('base10',BASE),('Mirror14',mirror),('Best14',BEST),('S5',crown)]:
        yield name,3,(A+np.eye(len(A))/3)*.999
    yield 'T13-3',3,.999*J3/(3*133)
    yield 'T13-4',4,.999*J4/(4*393)
    for q in (3,4,5,6):
        for low in (False,True):
            yield ('split' if low else 'pair')+str(q),q,paired(q,F(1,10),low).astype(float)
    for q in (3,4):
        for n in range(6,17):
            rng=np.random.default_rng(15000+n*10+q)
            A=interval(n)
            holes=[(i,j) for i in range(n) for j in range(n) if not A[i,j] and i!=j]
            rng.shuffle(holes)
            for i,j in holes:
                A[i,j]=1
                if not free_strong(A,q): A[i,j]=0
            for i,j in zip(*np.where((A==0)&(A.T==0))):
                A[i,j]=1
                assert not free_strong(A,q)
                A[i,j]=0
            # Maximal support. Retain a dense feasible starting point when possible.
            B=.999*(A+np.eye(n)/q)
            for t in (1,.8,.5,.25,.08,.02):
                K=t*B+(1-t)*.999*(interval(n)+np.eye(n)/q)
                if min(np.linalg.solve(M,np.ones(n)).min() for M in (K,K.T))>1e-5: break
            yield f'sat{q}-{n}',q,K

def scores(K,q,obj):
    """Batched numerical screen. Lower is worse. Last axis is a column."""
    n=len(K[0])
    h=q-2
    tr=lambda X:X.swapaxes(-2,-1)
    mv=lambda A,v:(A@v[...,None])[...,0]
    diag=lambda v:np.eye(v.shape[-1])*v[...,None,:]
    V=np.linalg.inv(K)
    w=V.sum(2)
    y=V.sum(1)
    ok=(w.min(1)>1e-10)&(y.min(1)>1e-10)
    val=np.full(len(K),np.inf)
    if not ok.any(): return val
    K,w,y=K[ok],w[ok],y[ok]
    delta=w.sum(1)-q
    z=delta[:,None]+q-1-mv(tr(K),w)
    R=K*w[:,None,:]
    scale=np.clip(abs(delta),1e-8,1.)
    if obj=='A2':
        H=np.sqrt(w[:,:,None]*w[:,None,:])*K
        v=np.linalg.eigvalsh(diag(z)-h*(H+tr(H))/2)[:,0]
    elif obj in ('L','free'):
        zz=delta[:,None]+q-1-mv(K,y)
        B=K*np.sqrt(y[:,:,None]*w[:,None,:])
        H=np.concatenate([np.concatenate([diag(zz),-h*B],2),
                          np.concatenate([-h*tr(B),diag(z)],2)],1)
        if obj=='L':
            v=np.linalg.eigvalsh(H)[:,0]
        else:
            # Independent price test, with a sharpening update below.
            _,vec=np.linalg.eigh(H)
            v=free_price(R,y,w,zz,z,h,vec[:,:,0])
    elif obj=='A3':
        v=q-h*(w/z).sum(1)
    elif obj=='M':
        P=np.eye(n)-tr(R)
        P[:,0,:]=1
        pi=np.linalg.solve(P,np.broadcast_to(np.eye(n)[:,0:1],(len(K),n,1)))[:,:,0]
        v=(pi*(z-h)).sum(1)
    elif obj=='A1':
        v=1-abs(np.linalg.eigvals(h*R/z[:,:,None])).max(1)
    elif obj=='R3':
        v=mv(R,mv(R,mv(R,z-h))).min(1)
    else: raise ValueError(obj)
    val[ok]=v/scale
    return val

def free_price(R,y,w,zz,z,h,vec):
    mass=np.c_[y,w]
    pot=np.c_[zz,z]-h
    U=y[:,:,None]*R
    lam=np.maximum(vec**2/mass,1e-24)
    best=np.full(len(w),np.inf)
    for _ in range(4):
        a,b=lam[:,:len(w[0]),None],lam[:,None,len(w[0]):]
        t=(a-b)/(a+b)
        g=pot+h*np.c_[(U*(t-t*t/2)).sum(2)/y,(U*(-t-t*t/2)).sum(1)/w]
        value=(lam*mass*g).sum(1)/(lam*mass).sum(1)
        best=np.minimum(best,value)
        lam*=np.exp(np.clip(-g/h,-5,5))
    return best

def optimize(K,q,obj,rng,steps):
    """Exact feasible interval in the inverse-update parameter, up to fp error.
    Include single-entry moves, correlated row moves and full random directions.
    """
    n=len(K)
    K=K.copy()
    v=scores(K[None],q,obj)[0]
    assert np.isfinite(v)
    upper=np.ones_like(K)-np.eye(n)*(1-1/q)
    pos=np.argwhere(K>0)
    best,record=v,K
    accepted=0
    for step in range(steps):
        b=12
        P=np.repeat(K[None],b,axis=0)
        V=np.linalg.inv(K)
        w=V.sum(1)
        y=V.sum(0)
        i,j=pos[rng.integers(len(pos),size=b)].T
        sign=rng.choice([-1,1],size=b)
        room=np.where(sign>0,upper[i,j]-K[i,j],K[i,j])
        # K'=K+d e_i e_j^T. Inverse denominator 1+d V_ji.
        rates=np.maximum((V[:,i].T*w[j,None]/w- V[j,i,None])*sign[:,None],
                         (V[j]*y[i,None]/y- V[j,i,None])*sign[:,None])
        limit=1/np.maximum(1e-9,rates.max(1))
        size=np.minimum(room,limit)*rng.choice([.12,.5,.85,.99,.9998],size=b)
        P[np.arange(b),i,j]+=sign*size
        if step%3==1:
            # Move several entries in the last four proposals.
            t=rng.uniform(-1,1,(4,n,n))*10**rng.uniform(-4,-.2,(4,1,1))
            P[-4:]=np.where(K>0,K+np.where(t>0,upper-K,K)*t,0)
        P=np.where(K>0,np.clip(P,1e-13,upper-1.e-13),0.)
        costs=scores(P,q,obj)
        k=costs.argmin()
        temp=.004*(1-step/steps)**3
        if costs[k]<v+temp*rng.exponential():
            v,K=costs[k],P[k]
            accepted+=1
            if v<best: best,record=v,K
    return best,record,accepted

def heavy(q,d,T=1000):
    """Old interval, H', H. Perturb the zero diagonals before rounding."""
    n=q*d+1
    K=np.zeros((n+2,n+2),object)
    K[:n,:n]=interval(n,d).astype(object)
    K[n-d:n,n]=K[n+1,:d]=1
    K[n,n+1]=F(1,T)
    a=F(1,10**6)
    K*=1-a
    K[:n,:n]+=a*np.eye(n,dtype=object)
    K[n,n]=K[n+1,n+1]=4*a/T
    return K

def heavy_check(q,d,T=1000,N=10**13+1,verbose=False):
    J=round_types(heavy(q,d,T),q,N)
    data=forms(J,q,N)
    K,w,y,z,zz,R,H,U,L=data
    v=np.zeros(len(w),object)
    v[:d]=1
    v[-1]=F(q-2,2*T)
    cost=v@H@v
    if verbose: print('J',J.tolist(),'w',w.tolist(),'test',v.tolist(),'cost',cost)
    assert sum(w)>q and cost<0
    return J,data,cost

def small_five():
    # Tight outer C6 with its 0 replaced by another C6. The 5 -> 0
    # incidence is reduced. The added two labels complete a long return.
    A=interval(6)+F(1,5)*np.eye(6,dtype=object)
    K=np.zeros((13,13),object)
    K[:6,:6]=A
    K[6:11,6:11]=A[1:,1:]
    K[:6,6]=K[10,:6]=1
    K[5,0]=F(9,10)
    K[12,[0,10]]=1
    K[12,1]=F(7549,68745)
    K[8:10,11]=F(1028053,1713005)
    K[11,12]=F(1,1000)
    a=F(1,200000)
    return (1-a)*K+np.diag([a/10]*11+[4*a/1000]*2)

def extra_a2(steps,verbose):
    N=10**8+1
    V=small_five()
    J=round_types(V,5,N)
    data=forms(J,5,N)
    v=np.zeros(13,object)
    v[[0,10]]=1
    v[-1]=F(3,2000)
    assert min(min(data[3]),min(data[4]))>3 and v@data[6]@v<0
    print('13 types at five',floors([v@data[6]@v,min(data[3])-3]))
    if verbose: print('13-type J',J.tolist(),'test',v.tolist())
    if not steps: return
    for q,V in [(5,V),(6,heavy(6,2)),(7,heavy(7,1))]:
        best,rec,accepted=optimize(V.astype(float),q,'A2',np.random.default_rng(5500+q),steps)
        N=1+q*10**20
        J=round_types(rec,q,N)
        data=forms(J,q,N)
        w,H=data[1],data[6]
        root=np.sqrt(w.astype(float))
        _,vec=np.linalg.eigh(H.astype(float)/np.outer(root,root))
        v=scaled(abs(vec[:,0])/root)
        energy=(v@H@v)/(w@(v*v))
        assert sum(w)>q and energy<0
        print('optimized A2',q,'types',len(w),'Rayleigh floor',floors([energy]))
        if verbose: print('N',N,'J',J.tolist(),'test',v.tolist(),'Rayleigh',energy)

def scaled(v):
    """An integer vector on the proposed ray."""
    return np.array([round(float(x)*10**24) for x in v],object)

def positive(Z):
    """Exact inverse-positive witness, or exact negative quadratic witness."""
    A=Z.astype(float)
    v=scaled(np.linalg.solve(A,A.diagonal()))
    if min(v)>0 and min(Z@v)>0: return True
    if (Z==Z.T).all():
        u=scaled(abs(np.linalg.eigh(A)[1][:,0]))
        if u@Z@u<0: return False
    v=solve(Z,Z.diagonal())
    if min(v)>0: return True
    assert (Z==Z.T).all()
    v=scaled(abs(np.linalg.eigh(A)[1][:,0]))
    assert v@Z@v<0
    return False

def one_sided(data,q,verbose=False):
    K,w,y,z,zz,R,H,U,L=data
    n=len(w)
    h=q-2
    C=np.eye(n,dtype=object)-R.T
    C[0]=1
    pi=solve(C,np.eye(n,dtype=object)[0])
    assert min(pi)>0 and sum(pi)==1 and (pi@R==pi).all()
    N=np.diag(z)-h*R
    assert (H+H.T==w[:,None]*N+N.T*w).all()
    m=(z-h)/q
    M=pi@m
    R3=min(R@(R@(R@m)))
    A3=1-F(h,q)*sum(w/z)
    assert M>0 and (q!=3 or R3>0)
    assert A3>0 and positive(N)
    low=(z<=h)
    high=~low
    v=np.ones(n,object)
    if low.any() and high.any():
        v[high]=solve(N[np.ix_(high,high)],-N[np.ix_(high,low)].sum(1))
    residual=N@v
    E=w[low]@residual[low]/q if low.any() else F(0)
    if low.any():
        assert (residual[high]==0).all() and E>0
    if verbose: print('pi',pi.tolist(),'A3 M R3 scalar',A3,M,R3,E)
    return positive(H),A3,M,R3,E

def free_sign(data,q):
    """Tangent planes at rational prices. Positive vertex residuals prove PASS.
    Negative price-weighted sum proves FAILURE, including near the boundary.
    """
    K,w,y,z,zz,R,H,U,L=data
    n=len(w)
    h=q-2
    mu=np.r_[y,w]
    pot=np.r_[zz,z]-h
    B=L.astype(float)/np.sqrt(np.outer(mu.astype(float),mu.astype(float)))
    lam=np.maximum(np.linalg.eigh(B)[1][:,0]**2/mu.astype(float),1.e-20)
    a,b=U.astype(float)/y.astype(float)[:,None],U.astype(float)/w.astype(float)
    for j in range(4000):
        lam=np.maximum(lam/max(lam),1e-19)
        t=(lam[:n,None]-lam[None,n:])/(lam[:n,None]+lam[None,n:])
        g=pot.astype(float)+h*np.r_[((t-t*t/2)*a).sum(1),((-t-t*t/2)*b).sum(0)]
        if g.min()>0 or g@(lam*mu.astype(float))<0:
            d=scaled(lam)
            r=pot*mu
            for i,k in zip(*np.nonzero(U)):
                v=F(d[i]-d[n+k],d[i]+d[n+k])
                r[i]+=h*U[i,k]*(v-v*v/2)
                r[n+k]+=h*U[i,k]*(-v-v*v/2)
            if min(r)>=0: return True
            if d@r<0: return False
        lam*=np.exp(np.clip(-.8*g/h,-10,10))
    raise ArithmeticError('price sign unresolved')

def all_cuts(data,q):
    """Exact nonempty A2 minimum, two-sided and free cut minima (empty allowed).
    Gray order on left subsets. Optimize each right label independently.
    """
    K,w,y,z,zz,R,H,U,L=data
    n=len(w)
    h=q-2
    M=np.block([[H,np.zeros_like(H)],[-2*h*U,np.zeros_like(H)]])
    b=np.r_[y*zz,w*z,h*y,h*w]
    scale=lcm(*(F(x).denominator for x in np.r_[M.ravel(),b]))
    H2=[[int(x*scale) for x in row] for row in H]
    E=[[int(2*h*x*scale) for x in row] for row in U]
    a,c,f,g=np.array([int(x*scale) for x in b],object).reshape(4,n).tolist()
    val=lval=pen=0
    mask=0
    cross=[0]*n
    ma=None
    ml=mf=0
    for t in range(1,1<<n):
        i=(t&-t).bit_length()-1
        bit=1<<i
        sign=-1 if mask&bit else 1
        val+=H2[i][i]+2*sign*sum(H2[i][j] for j in range(n) if mask>>j&1)
        lval+=sign*a[i]
        pen+=sign*f[i]
        mask^=bit
        ma=val if ma is None else min(ma,val)
        cost,free=lval,2*lval-pen
        for j in range(n):
            cross[j]+=sign*E[i][j]
            cost+=min(0,c[j]-cross[j])
            free+=min(0,2*c[j]-g[j]-cross[j])
        ml=min(ml,cost)
        mf=min(mf,free)
    # Include empty left and unrestricted right.
    ml=min(ml,sum(min(0,x) for x in c))
    mf=min(mf,sum(min(0,2*x-y) for x,y in zip(c,g)))
    return F(ma,scale*q),F(ml,scale*q),F(mf,2*scale*q)

def compact():
    # Ten types, q=3, N=5000. An independently rounded split example.
    Y=np.array([[4999,14997,0,0,0],[0,4999,14997,0,0],
        [0,0,4999,14997,14997],[14997,0,0,4999,0],[5733,0,0,14997,4999]])
    G=np.zeros_like(Y)
    G[-1,-1]=3
    D=np.array([[9945,8952,0,0,9903],[8952,9987,0,0,9894],
        [0,0,9987,10959,0],[0,0,10959,9888,0],[9903,9894,0,0,0]])
    J=np.block([[Y,G],[D,Y.T]])
    data=forms(J,3,5000)
    v=[0,0,1,1,0]*2
    eq=cut_data(data,3,v,v)
    dis=cut_data(data,3,[0]*5+v[:5],v[:5]+[0]*5)
    assert max(eq+dis)<0 and one_sided(data,3)[0]
    return data,eq,dis

def crown():
    I=np.eye(3,dtype=int)
    A=np.block([[0*I,I],[1-I,0*I]])
    assert free_strong(A,3)
    for i,j in zip(*np.where((A+A.T+np.eye(6))==0)):
        assert (A@A)[i,j]>0
    for m in range(1,63):
        S=[j for j in range(6) if m>>j&1]
        if len(S)>1:
            assert any(len({(A[i,j],A[j,i]) for j in S})>1 for i in range(6) if i not in S)
    # Direct singleton graph, no type-size assumption.
    data=forms(np.eye(6,dtype=int)+3*A,3,1,direct=True)
    cost=cut_data(data,3,[0]*3+[1]*3,[1]*3+[0]*3)
    assert cost==(F(24,289),-F(6,289))
    assert positive(data[-1]) and not free_sign(data,3)
    return data

def scan(steps=80,verbose=False):
    summary=Counter()
    for i,(name,q,K) in enumerate(seeds()):
        outcomes=[]
        for j,obj in enumerate(['A2','L','free','A3','A1','M']+(['R3'] if q==3 else [])):
            rng=np.random.default_rng(1505100+100*i+j)
            best,rec,accepted=optimize(K,q,obj,rng,steps)
            N=1+q*10**20
            J=round_types(rec,q,N)
            data=forms(J,q,N)
            assert sum(data[1])>q
            yes,A3,M,R3,E=one_sided(data,q)
            assert yes
            summary['positive one-sided']+=1
            summary['nonempty low']+=int(E>0)
            summary['R3 at three']+=int(q==3)
            exact=positive(data[-1])
            sq=free_sign(data,q)
            assert exact or not sq
            summary['both']+=1
            summary['L < 0']+=int(not exact)
            summary['free < 0']+=int(not sq)
            if not sq: outcomes.append((obj,exact,sq))
            if verbose:
                print('record',name,q,obj,'accepted',accepted,'N',N,'J',J.tolist(),
                      'rational A3 M R3 E',A3,M,R3,E,flush=True)
        print(name,'certified',j+1,'two-sided exceptions',outcomes,flush=True)
    print('search',summary)

def local(A,p,q,S,T):
    """Cubic identity with an arbitrary common exterior and improved transport."""
    S=set(S)
    T=set(T)
    assert not S&T
    if not S: return F(0),F(0),F(0)
    gap=1-A-A.T-np.eye(len(A),dtype=int)
    mass=lambda v,E:sum((p[j] for j in E if v[j]),F(0))
    s=sum(p[i] for i in S)
    other=set(range(len(A)))-T
    m={i:mass(A[i],S) for i in S}
    n={i:mass(A[:,i],S) for i in S}
    G={i:mass(gap[i],S) for i in S}
    a={i:p[i]+q*m[i] for i in S}
    C={i:q*(mass(gap[i],other)-G[i]) for i in S}
    V={i:q*mass(A[i],T) for i in S}
    f=sum(p[i]*G[i] for i in S)/2
    D=f+sum(p[i]*m[i] for i in S)
    R=2*q*s*f-s*D
    residual=gain=F(0)
    cap={i:p[i] for i in S}
    net=cap.copy()
    for i in S:
        for k in S:
            if not A[i,k]: continue
            dif=a[i]-a[k]
            d=C[i]-V[i]+V[k]-dif
            assert d>=0
            t=p[i]*p[k]
            R+=t*dif
            residual+=t*d
            extra=min(s-m[i],s+m[k]-n[k])/s if dif>0 else F(0)
            gain+=t*extra*dif/s
            flow=t*(1+extra)/s
            cap[i]-=flow
            net[k]-=flow
            net[i]+=flow
    assert min(cap.values())>=0 and min(net.values())>=0
    total=2*q*f+sum(p[i]*(C[i]+V[i]) for i in S)
    residual+=sum(p[i]*(C[i]*(s-m[i])+V[i]*(s+m[i]-n[i])) for i in S)
    assert s*total==s*D+R+residual and min(R,residual,gain)>=0
    assert total>=D+R/s+gain
    if len(S)>1:
        u=min(p[i] for i in S)
        assert R>0 and (s-u)*total>=(s+(q-2)*u)*D
    lower=D+R/s+gain
    if len(S)>1: lower=max(lower,(s+(q-2)*u)*D/(s-u))
    return total,lower,D

def cubic(A,verbose=False):
    q=3
    n=len(A)
    assert free_strong(A,q)
    p=solve(np.eye(n,dtype=object)+q*A,np.ones(n,object))
    assert min(p)>0
    gap=1-A-A.T-np.eye(n,dtype=int)
    R=(np.eye(n,dtype=object)+q*A)*p
    B=np.eye(n,dtype=object)-R.T
    B[0]=1
    pi=solve(B,np.eye(n,dtype=object)[0])
    o=A.astype(object)@p
    g=gap.astype(object)@p
    X=set(range(n))
    def mass(v,S):
        return sum((p[k] for k in S if v[k]),F(0))
    E=U=bound=strong=F(0)
    sel=[]
    for i in X:
        S=set(np.flatnonzero(A[i]).tolist())
        T=X-S-set(np.flatnonzero(gap[i]).tolist())
        correction=F(0)
        for k in X:
            if not gap[i,k]: continue
            gain=mass(gap[k],S)-mass(A[:,k],S)
            if gain>0: T.add(k)
            correction+=p[k]*(mass(A[k],S)+max(0,gain))
        total,improved,D=local(A,p,q,S,T)
        e=sum(p[j]*mass(A[j],S) for j in S)
        f=D-e
        unused=sum(p[j]*(g[i]-o[j]+mass(A[j],S)) for j in S)
        assert q*unused==total-2*q*f+q*correction
        E+=pi[i]*unused/o[i]
        U+=pi[i]*e/o[i]
        bound+=pi[i]*(improved-2*q*f+q*correction)/(q*o[i])
        # No column constraints when T={i} union predecessors at the root.
        aa={j:p[j]+q*mass(A[j],S) for j in S}
        val=sum(p[j]*(aa[j]-min([aa[j]]+[aa[k] for k in S if A[j,k]])) for j in S)
        val+=q*sum(p[k]*mass(A[k],S) for k in X if gap[i,k])
        assert val<=q*unused
        strong+=pi[i]*max(val,improved-2*q*f+q*correction)/(q*o[i])
        sel.append(min(S,key=lambda j:(mass(A[j],S),j)))
    J=sum(pi[i]*p[j]*(o[j]/o[i]-1) for i in X for j in X if A[i,j])
    M=pi@(g-o)
    assert M==E+J-U and M>=strong+J-U>=bound+J-U and J>=0
    d=extra=V=Um=F(0)
    for j in X:
        S={i for i in X if sel[i]==j}
        T=set(np.flatnonzero(A[j]).tolist())
        total,improved,D=local(A,p,q,S,T)
        d+=D
        extra+=improved-D
        V+=(p[j]-sum(p[i] for i in S))**2/2
        Um+=sum(p[i]*mass(A[i],T) for i in S)
    P=sum(p)
    assert 6*Um>=3*P*(1-P)+V+extra
    if verbose: print('M, lower, Umin, V, surplus',M,bound+J-U,Um,V,extra)
    return M,bound+J-U,strong+J-U,Um,V,extra

def triple_table(q):
    # Enumerate every orientation with missing edges on three labelled vertices.
    from itertools import product
    coeff=set()
    for state in product((-1,0,1),repeat=3):
        A=np.zeros((3,3),int)
        for i,t in enumerate(state):
            if t==1: A[i,(i+1)%3]=1
            if t==-1: A[(i+1)%3,i]=1
        c=2*q*(3-A.sum())-3+2*q*sum(A.sum(1)==2)-q*(A@A).sum()
        assert (c<0)==bool(np.trace(A@A@A))
        coeff.add(int(c))
    assert coeff=={q-3,4*q-3,2*q-3,6*q-3,-3*q-3}

def floors(vals):
    return [int(v*10**12//1) for v in vals]

def constants():
    for q in (3,4,5,6):
        u={3:F(8,13),4:F(7,10),5:F(5,7),6:F(79,100)}[q]
        assert u**(q//2)+u**(q-q//2)<1
        h=q-2
        if q==3:
            assert 269**2<4*48*637
            assert F(9,20)*F(8+F(5,3),39)>F(1,9)
            assert F(11,20)*F(8,39)>F(1,9)
            continue
        a=sum(u**i for i in range(1,h))
        c=u**(h-1)/q
        D=F(1,q)+F(h-1,2)
        b=F(h-1,2)+c*c/(4*D)
        e=1-F(1,q)
        assert D>b and D-b*e**2>0 and (a-2*b)**2*e**2<4*(D-b*e**2)*(a-b)
    for q,num in enumerate([7000,7071,7578,7937,8203,8408,8572],4):
        u=F(num,10000)
        assert u**(q//2)+u**(q-q//2)<=1
        assert sum(u**j for j in range(q-2))-u**(q-3)/q>F(q-1,2)
    for q in range(3,41):
        triple_table(q)
        n=q+1
        omega=F(q,n)
        zeta=1-F(1,q)-F(1,n)
        b=q//2
        ds=[j for j in range(1,q+2) if j!=b]
        assert ds[b-1]==b+1
        W=[omega if i!=b else omega*zeta for i in range(1,q+1)]
        T=np.zeros((q,q),object)
        for full in (False,True):
            ids=[i for i in range(q) if full or i!=b-1]
            m=len(ids)
            for i,v in enumerate(ids,1):
                for j,u in enumerate(ids,1):
                    if full and q==4: p=F(int(i!=j),3)
                    else: p=F(int((i+j)%m in (0,1)),2)
                    T[v,u]+=p*omega*(zeta if full else 1-zeta)
        assert (T.sum(0)==W).all() and (T==T.T).all()
        for i,j in zip(*np.nonzero(T)):
            assert ds[i]+ds[j]>=q-1 and 0<T[i,j]<W[i]*W[j]
        s=F(1,q)
        lam=[(1-(-s)**j)/(1-(-s)**n) for j in range(n)]
        U=sum(lam[1:q-1])
        for i,v in [(1,U/q),(2,-U/q**2)]:
            assert (q-2)*lam[i]-sum(lam[(i+j)%n] for j in range(1,q-1))==v

def amplify(q,m):
    """Ratio in the zero-secondary-mass limit, before perturbation."""
    n=q+1
    s=F(1,q)
    lam=[(1-(-s)**j)/(1-(-s)**n) for j in range(n)]
    U=sum(lam[1:q-1])
    beta=U*n/q
    t,d=F(n),F(1)
    mass=cost=F(0)
    for j in range(m):
        x=[t+d]+[t+c*d for c in lam[1:]]
        tn=n*t+q*lam[1]*d
        assert sum(x)==tn+d/n
        assert all(x[i]+q*x[(i+1)%n]==tn for i in range(1,n))
        if j>=m-2: mass+=x[1]
        if j<m-1:
            mass+=x[2]
            cost+=x[2]*d
        t,d=tn,d/n
    assert q*mass>t
    return beta/q-beta*cost/(q*q*d*mass)

def explicit_lift():
    """Materialize one irregular small lift independently of the reduction."""
    q,N,n=3,5,4
    J=4*np.eye(n,dtype=int)+12*interval(n)
    J[0,1]=9
    A=np.zeros((n*N,n*N),dtype=int)
    for i in range(n):
        for a in range(N):
            A[i*N+a,i*N+(a+1)%N]=1
            for k in range(J[i,(i+1)%n]//q):
                A[i*N+a,((i+1)%n)*N+(a+k)%N]=1
    small=forms(J,q,N)
    full=forms(np.eye(n*N,dtype=int)+q*A,q,1,direct=True)
    K,w,y,z,zz,R,H,U,L=small
    I=np.repeat(np.eye(n,dtype=object),N,axis=0)
    O=I*0
    T=np.block([[I,O],[O,I]])
    assert (N*full[1]==I@w).all() and (N*full[2]==I@y).all()
    assert (full[3]==I@z).all() and (full[4]==I@zz).all()
    assert (full[5]@I==I@R).all() and (I.T@full[6]@I==H).all()
    assert (I.T@full[7]@I==U).all() and (T.T@full[8]@T==L).all()
    assert one_sided(small,q)==one_sided(full,q)
    assert free_sign(small,q)==free_sign(full,q)

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--certificates',action='store_true')
    parser.add_argument('--steps',type=int,default=80)
    args=parser.parse_args()
    verbose=args.certificates
    if verbose:
        import sys
        if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
    constants()
    explicit_lift()
    C=crown()
    print('crown minima',all_cuts(C,3))
    D,eq,dis=compact()
    print('compact floors P, minima, equal and disjoint',floors([sum(D[1])/3,*all_cuts(D,3),*eq,*dis]))
    if verbose: print('compact',D[1].tolist(),eq,dis)
    for q in (3,4,5,6,8,10,16):
        N=1+q*10**13
        J,data,eq,dis=witness(q,N,verbose=verbose)
        assert one_sided(data,q,verbose)[0] and (J==np.roll(np.roll(J.T,q+2,0),q+2,1)).all()
        print('split',q,N,floors([sum(data[1])/q-1,*eq,*dis]),'wrap ratio',floors([amplify(q,100)]),flush=True)
    for q,d in [(5,4),(6,2),(7,1),(8,1),(10,1)]:
        J,data,cost=heavy_check(q,d,verbose=verbose)
        K,w,y,z,zz,R,H,U,L=data
        assert min(min(z),min(zz))>q-2
        assert max(sum(w/z),sum(y/zz))<F(q,q-2)
        assert positive(np.diag(z)-(q-2)*R)
        print('heavy',q,d,len(w),floors([sum(w)/q,min(z)-(q-2),cost]),flush=True)
    for name,q,K in list(seeds())[:6]:
        A=(K>0).astype(int)-np.eye(len(K),dtype=int)
        if name.startswith('T13'):
            N,J=(133,J3) if q==3 else (393,J4)
            data=forms(J,q,N)
        else:
            data=forms(np.eye(len(A),dtype=int)+q*A,q,1,direct=True)
            print('cubic',name,floors(cubic(A,verbose)))
        mins=all_cuts(data,q)
        print('cut minima',name,floors(mins),flush=True)
        assert mins[0]>0
    for i in range(1,8):
        assert cubic(interval(3*i+1,i))[2]==0
    for name,q,A in controls():
        if name in ('C7[C4^7]','nested','C4^3','C4[C7,C4,C4,1]'):
            scores_=cubic(A)
            print('stationary barrier',name,floors(scores_[:3]),flush=True)
            assert scores_[0]>=0>scores_[2]
    extra_a2(args.steps,verbose)
    if args.steps: scan(args.steps,verbose)
    print('PASS')

if __name__=='__main__':
    main()
