"""Turn 27 Track A, offline discovery with exact replay.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn27_trackA_lab.py
"""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations,product
from math import gcd
import numpy as np
import sympy as sp
import dag_turn25_trackA_lab as prev
from dag_turn25_trackA_lab import (cone,optimize,safe_cert,codes,lp,rational_ray,
       prime,free,reach,gap,interval,lex,masks,controls,fixtures,mutate,saturate,targets)
from dag_turn23_trackA_lab import q_face
from dag_turn20_trackA_lab import badrows

def probe(A,q,k):
    g,L,E=cone(A,q,k)
    d=g['d'][0]
    steps=[]
    # A floating proposal must pass the integer Farkas check.
    for it in range(2*len(A)+1):
        r=optimize(g,L,E)
        if not r.success or r.fun>=1-1.e-8:
            assert safe_cert(L,E) or safe_cert(L,E,d)
            return steps
        x=rational_ray(L,E,np.r_[1,r.x])
        assert d@x>0
        p=(g['s']@x)*(g['y']@x)
        for i in sorted(range(len(p)),key=lambda i:-p[i]):
            for a,b in ('sy','ys'):
                if g[a][i]@x==0 or (g[b][i]==E).all(1).any(): continue
                G=np.vstack((E,g[a][i]))
                if not optimize(g,L,G).success:
                    assert safe_cert(L,G)
                    steps.append((b,int(i),int(p[i]>0)))
                    E=np.vstack((E,g[b][i]))
                    break
            else: continue
            break
        else:
            print('STALLED',q,k,codes(A),it,flush=True)
            raise AssertionError
    raise AssertionError

V6=[
(16142,16140,16152,16176,16192,16336,16259,16135,512,1024,10240,12544,512,4352),
(491570,491572,491576,491569,1015904,1016000,1032576,1032960,1048079,1047583,1034303,1036351,1040447,1033279,163855,65536,655360,262144,557056,16384)]
Q19=[
(524286,524284,524280,524272,524256,524224,524160,524032,523776,523264,522240,520192,516096,507904,491520,458752,393216,262144,0,524287),
(258046,258044,258040,258032,258016,257984,257920,257792,257536,257024,256000,253952,1044479,245760,229376,196608,131072,0,782335,258047),
(65534,65532,65528,65520,65504,65472,65408,65280,65024,0,64000,61952,57856,49664,33280,512,983039,851967,589823,65535)]
def closure(A,q,k,verbose=False):
    """Parallel implications, exact proof of termination or strict face witnesses."""
    assert free(A,q)
    g,L,E=cone(A,q,k)
    pending=set(range(len(A)))
    rounds=[]
    while True:
        r=optimize(g,L,E); d=g['d'][0]
        if not r.success or r.fun>=1-1.e-8:
            assert safe_cert(L,E) or safe_cert(L,E,d)
            return rounds,None
        x=rational_ray(L,E,np.r_[1,r.x])
        assert d@x>0
        available={}
        batch=[]
        for i in sorted(pending):
            for a,b in ('sy','ys'):
                if g[a][i]@x==0:
                    available[a,i]=x
                    continue
                J=np.vstack([E,g[a][i]])
                t=optimize(g,L,J)
                if not t.success:
                    assert safe_cert(L,J)
                    batch.append((b,i))
                    break
                available[a,i]=t
        if verbose: print('deficit',R(int(d@x),int(x[0])),batch,flush=True)
        if not batch:
            rays=[x]
            for i in sorted(pending):
                for a in 'sy':
                    t=available[a,i]; J=np.vstack([E,g[a][i]])
                    w=x if t is x else rational_ray(L,J,np.r_[1,t.x])
                    assert min(L@w)>=0 and not any(J@w) and w[0]>0
                    rays.append(w)
            return rounds,rays
        rounds.append(batch)
        E=np.vstack([E]+[g[b][i] for b,i in batch])
        pending.difference_update(i for b,i in batch)

def twin(A):
    for i,j in zip(*np.nonzero(A)):
        if (A[i]^A[j]).sum()==1 and (A[:,i]^A[:,j]).sum()==1:return True
    return False

def cases():
    rng=np.random.default_rng(27013)
    R0=dict(fixtures())['Relax14']; one=interval(1)
    for name,q,A in list(prev.tests())+[('R-H',3,masks(V6[0])),('R-B',3,masks(V6[1]))]:
        for j in range(18):
            B=A.copy()
            if j<min(14,len(A)):
                B=np.delete(np.delete(B,j,0),j,1)
            else:
                B=mutate(B,q,rng,rng.random(len(B)))
            yield q,B
    for q in (3,4,5):
        for n in (q+4,2*q+3,3*q+2,4*q+1,5*q+4,7*q+2):
            for trial in range(30):
                A=saturate(interval(n),q,rng)
                if trial%3==0: A[rng.random(A.shape)<.06]=0
                yield q,A
        for k in range(1,5):
            for j in range(45):
                H=interval(q*k+1,k)
                if q==3 and j%3==0: H=R0
                J=lex(interval(q+1),[H if u<1+j%3 else one for u in range(q+1)])
                if j%2: J=mutate(J,q,rng,rng.random(len(J)))
                J[rng.random(J.shape)<.015*(1+j%7)]=0
                yield q,J
        for n in (10,14,18,24):
            for trial in range(60):
                H=prev.TT(n-q)
                H[rng.random(H.shape)<.12+rng.random()*.3]=0
                J=lex(interval(q+1),[H]+[one]*q)
                J[rng.random(J.shape)<.04]=0
                yield q,J
    for j in range(180):
        A=R0.copy(); B=masks(V6[j%2])
        for _ in range(j%3):
            i=int(rng.integers(len(A)))
            A=np.delete(np.delete(A,i,0),i,1)
        C=lex(interval(4),[A,B,one,one])
        C[rng.random(C.shape)<.02*(1+j%8)]=0
        yield 3,C

def hunt(generator):
    stats=Counter(); seen=set(); best={}
    for q,A in generator():
        if twin(A) or not reach(A,len(A)).all() or (q,A.tobytes()) in seen:continue
        assert free(A,q)
        seen.add((q,A.tobytes()))
        for k in ('V','Q'):
            rounds,rays=closure(A,q,k)
            if rays is not None:
                print('STALL',q,k,codes(A),rounds,flush=True)
                raise AssertionError
            stats[q,k,'all']+=1
            if rounds:
                stats[q,k,'low']+=1
                stats[q,k,'prime']+=int(prime(A))
                stats[q,k,'sinkless']+=int(badrows(A)>0)
                if len(rounds)>best.get((q,k),0):
                    best[q,k]=len(rounds)
                    print('new batch',q,k,len(rounds),codes(A),rounds,flush=True)
    print('hunt',stats,best,flush=True)


def layers(A):
    C=[set(r[0]) for r in targets(A)]
    O=[set(map(int,np.flatnonzero(row))) for row in A]
    H=[];M=[];T=[];P=[]
    for i in range(len(A)):
        S={j for j in range(len(A)) if C[i]==C[j]}
        X=set.union(*(O[j] for j in C[i]))-C[i]
        U=set.union(*(O[j] for j in ((O[i]|{i})&S)))-S
        for l,D in zip((M,H,T,P),(U,X,C[i],S)):l.append([int(j in D) for j in range(len(A))])
    return tuple(map(np.array,(M,H,T,P)))

def raw(A,q,x,v):
    from math import isqrt
    F=gap(A); M,H,T,P=layers(A)
    N=int(sum(x)); a=A@x+v
    base=q*(q-2); side=N*N*(base*int(v@v)+int(x@F@x))
    def charge(M,P):
        def lo(w):
            z=w*x
            return isqrt((int(w@(v*v))*base+int(z@F@z))*10**12//base)
        return int(x@M@x)*10**6+sum(int(y)*lo(w) for y,w in zip(x,P))
    W=sum(int(x[i])*min(int(a[j]) for j in [i]+list(np.flatnonzero(row))) for i,row in enumerate(A))
    assert W*W*base<=side
    return min(charge(M,P),charge(H,T))**2*base>side*10**12

def raw_search(A,q):
    n=len(A); F=gap(A)
    M,H,T,P=layers(A)
    rgen=np.random.default_rng(271)
    for size in (3,4,5,7,10,n):
        for _ in range(12):
            x=np.zeros((500,n),dtype=int); ix=np.arange(len(x))[:,None]
            x[ix,rgen.integers(n,size=(len(x),size))]=rgen.integers(1,7,size=(len(x),size))
            w=x/x.sum(1)[:,None]
            m=(w*(w@M.T)).sum(1); h=(w*(w@H.T)).sum(1)
            g=(w*(w@F)).sum(1)/(q*(q-2))
            for ratio in (0.,.25,.5,1,2):
                v=np.rint(x*ratio).astype(int)
                if ratio: v[np.arange(len(x)),(w@T).argmax(1)]+=rgen.integers(0,5,len(x))
                c=v/x.sum(1)[:,None]
                left=m+(w*np.sqrt((c*c)@P.T)).sum(1)
                right=h+(w*np.sqrt((c*c)@T.T)).sum(1)
                j=np.argmax(np.minimum(left,right)**2-g-(c*c).sum(1))
                if min(left[j],right[j])**2>g[j]+c[j]@c[j]+1.e-6 and raw(A,q,x[j],v[j]):
                    show=lambda y:{int(i):int(y[i]) for i in np.flatnonzero(y)}
                    print('raw',n,q,show(x[j]),show(v[j]),flush=True)
                    return
    print('no raw',q,n)


def overload(A,q,k,i,P):
    n=len(A); I=np.eye(n,dtype=int)
    if k=='Q':
        B=I+q*A
        H=B.T; rhs=B[i]
        obj=np.ones(n,dtype=int)
    else:
        H=np.vstack([np.column_stack([A.T,np.zeros(n,dtype=int)]),
                     np.column_stack([I[P],-np.ones(len(P),dtype=int)])])
        rhs=np.r_[A[i],I[i,P]]
        obj=np.r_[np.ones(n,dtype=int),-1]
    t=lp(-obj,H,rhs)
    if not t.success or -t.fun<=1+1.e-8: return False
    w=np.array([R(float(a)).limit_denominator(10**5) for a in t.x],dtype=object)
    assert (H@w<=rhs).all() and min(w)>=0 and obj@w>1
    return True

def final_price(A,q,k,P):
    n=len(A); h=q-2
    I=np.eye(n,dtype=int);B=I+q*A
    if k=='V':
        M=np.block([[-gap(A),h*A.T],[q*A[P],I[P]]])
    else:
        M=np.block([[-(h*I+q*gap(A)),h*B.T],[B[P],0*A[P]]])
    H=np.vstack((M,np.r_[0*I[0],-np.ones(n,dtype=int)]))
    rhs=np.r_[0*I[0],np.ones(len(P),dtype=int),-1]
    t=lp(np.ones(2*n,dtype=int),H,rhs)
    if not t.success:return False
    w=np.array([R(float(a)).limit_denominator(10**6) for a in t.x],dtype=object)
    assert min(w)>=0 and (H@w<=rhs).all()
    return True

def certificates():
    for i,r in enumerate(V6+[codes(dict(fixtures())['Relax14'])]):
        A=masks(r); n=len(A)
        for k in ('V','Q'):
            P=list(range(n))
            removed=[j for j in P if overload(A,3,k,j,P)]
            assert final_price(A,3,k,sorted(set(P)-set(removed)))
            print('packing-prices',i,k,removed,flush=True)
    for q in (3,4,5):
        A=masks(Q19[q-3])
        assert (A+A.T+np.eye(len(A),dtype=int)==1).all()
        assert not (A&reach(A,len(A)).T).any()

def barriers():
    X=[({0:4,1:3,2:6,12:4,13:5},{0:1,1:1,2:2,4:2,12:1,13:1}),
       ({17:4,24:1,25:4},{2:2,17:1,25:1}),
       ({20:4,24:6,26:5},{20:1,24:2,26:1,28:3}),
       ({18:2,33:2,34:5},{34:1,35:2})]
    for j,d in zip((7,5,6,21,22),(0,1,1,2,3)):
        name,q,A=controls()[j]
        C=targets(A)
        assert free(A,q) and all(len(r)==1 for r in C)
        assert A[0,1] and C[0]!=C[1] and set(C[0][0])&set(C[1][0])
        M,H,_,_=layers(A)
        count=sum(1 for i,k in combinations(range(len(A)),2)
                  if C[i]!=C[k] and set(C[i][0])&set(C[k][0])
                  and M[i,k]+M[k,i]+H[i,k]+H[k,i]>0)
        assert count=={7:10,5:403,6:404,21:310,22:1323}[j]
        x=np.zeros(len(A),dtype=int); x[:2]=1
        assert x@gap(A)@x==0 and (A@x)[1]==0 and sum(x)**2-x@x==2
        x,v=[np.array([z.get(i,0) for i in range(len(A))]) for z in X[d]]
        assert raw(A,q,x,v)
        print(name,'two separate bounds fail',flush=True)

def local3(A):
    n=len(A)
    L=[[(i+j)%n for j in (3,4,9,17)] for i in range(n)]
    H=np.zeros_like(A)
    used=set()
    for i,J in enumerate(L):
        H[i,J]=1
        D=[list(np.flatnonzero(A[i]&A[k])) for k in J]
        if i==0: assert D==[[4],[8],[17],[2,3]]
        for a,b in ((0,2),(1,3)):
            for j,k in product(D[a],D[b]):
                e=tuple(sorted((int(j),int(k))))
                assert gap(A)[j,k] and e not in used
                used.add(e)
    assert free(A,3) and (H<=A).all() and (H.sum(1)==4).all()
    assert (H@H.T-4*np.eye(n,dtype=int)).max()<=1
    assert (H@A*A).max()<=1
    C=H@A*gap(A)
    assert (C+C.T).max()<=5
    assert list((C+C.T)[0,[5,6,7,10,11,12,13]])==[4,4,2,3,5,5,4]
    return L

def local4(A):
    n=len(A)
    L=[list(np.flatnonzero(row)) for row in A]
    assert free(A,4) and (A.sum(1)==5).all()
    assert (A@A.T-5*np.eye(n,dtype=int)).max()<=1
    assert (A@A*gap(A)).max()<=3
    assert not ((A@A>0)&(A@A>0).T).any()
    for J in L:
        H=A[np.ix_(J,J)]
        assert (H.sum(1)==1).all() and (H.sum(0)==1).all() and reach(H,4).all()
    return L

def rowlaw(q,c):
    if q==3:
        w=np.zeros(4,dtype=object)
        for i,j in ((0,2),(1,3)):
            w[i]=R(int(c[j]),2*int(c[i]+c[j])) if c[i]+c[j] else R(1,4)
            w[j]=R(1,2)-w[i]
        return w,int(c[0]*c[2]+c[1]*c[3])
    ids=sorted(range(5),key=lambda j:c[j])
    a,b,l,d,e=[int(c[j]) for j in ids]
    if l==0 or 3*(l*l+2*(a+b)*l+(a+b)*(d+e-2*l))>=2*(a+b+l)**2:
        w=[R(1,3)]*3+[R(0)]*2
    else:
        z=min(R(1,3),1-R(2*(a+b),int(sum(c))))
        w=[z,z]+[(1-2*z)/3]*3
    t=np.zeros(5,dtype=object); t[ids]=w
    return t,None

def shipments(A,q,L,x):
    N=int(sum(x)); K=(N*N-int(x@x))//2
    T=int(x@gap(A)@x)//2
    kappa=R(2,q*(q-2))
    u=np.zeros(len(A),dtype=object)
    un=u.copy()
    local=0
    for i,J in enumerate(L):
        if not x[i]: continue
        c=A[J]@(x*A[i])
        w,g=rowlaw(q,c)
        if q==4:
            v=x*A[i]; g=int(v@gap(A)@v)//2
        assert sum(w)==1 and min(w)>=0 and max(w)<=R(1,q-1)
        assert (w@c)**2<=kappa*g*(1-w@w)
        local+=int(g)
        u[J]+=int(x[i])*w
        un[J]+=R(int(x[i]),len(J))
    assert local<=T and sum(u)==N and sum(un)==N
    assert un@A@x <= (R(K,4)+T if q==3 else R(K+2*T,5))
    for j,r in enumerate([x.astype(object),un,u]):
        if (r@A@x)**2<=kappa*T*(N*N-r@r):return j
    raise AssertionError

def ship_checks():
    r,s=sp.symbols('r s')
    eq=lambda a,b:sp.cancel(a-b)==0
    z=1-4*r/(2*r+3+s)
    norm=2*z*z+(1-2*z)**2/3
    cost=2*z*r+(1-2*z)*(1+s/3)
    low=1+4*r+2*r*s
    assert eq(low-4*cost**2/(1-norm),4*(1-r)**2+2*(1-r)*s+s*s/3)
    assert eq(5*low-3*(2*r+1+s/3)**2,-12*r*r+8*r+2+(6*r-2)*s-s*s/3)
    assert eq(2*(2*r+1)**2-3*low,8*r*r-4*r-1-6*r*s)
    assert eq((1-r*r)/8+(1-r)**2/8,(1-r)/4)
    assert eq((5-r*r)/8,sp.Rational(2,3)*(1-r*r/4-(1-r*r)/16))
    assert eq((2*r*s/(r+s))**2-sp.Rational(4,3)*r*s*(1-(r*r+s*s)/(2*(r+s)**2)),
              -sp.Rational(2,3)*r*s*(r-s)**2/(r+s)**2)
    assert R(4,5)<R(80,81) and R(8,9)<R(80,81)
    rng=np.random.default_rng(2711)
    for q,j in [(3,5),(4,21)]:
        A=controls()[j][2]; L=local3(A) if q==3 else local4(A)
        counts=Counter()
        for trial in range(130):
            x=np.zeros(len(A),dtype=int); support=rng.choice(len(A),size=1+trial%len(A),replace=False)
            x[support]=rng.integers(1,25,len(support))
            if trial%4==0:x[support[0]]=400
            counts[shipments(A,q,L,x)]+=1
        print('shipments',q,counts,flush=True)
    for c in product(range(6),repeat=5):
        w,_=rowlaw(4,np.array(c))
        g=sum(c[i]*c[(i+2)%5] for i in range(5))
        assert max(w)<=R(1,3) and min(w)>=0 and sum(w)==1 and 4*(w@np.array(c))**2<=g*(1-w@w)


def ray_search(A,q,i,z,mu,s):
    n=len(A); I=np.eye(n,dtype=int); B=I+q*A
    L=I+R(q,q-2)*gap(A)
    U=prev.inv(B); T=U.T@L@U
    h=q-2; a=z+h*mu; m=sum(mu); gamma=q*sum(z)-1
    p=U.sum(1); lam=U.sum(0); t=s[i]; P=sum(p)
    m0=p@L@p
    assert min(z)>0 and min(mu)>=0 and min(s)>=0 and T[i,i]>0 and t>0
    assert m==m0-t*t*T[i,i] and T[i,i]*t==-T[i].sum()
    assert (L@z==B.T@mu).all() and a@L@a==m*(1+q*h*m)
    assert (B.T@a==gamma-s).all() and U[i,i]*t==gamma*lam[i]-z[i]
    assert 2*z@L@mu+h*(mu@L@mu)==q*m*m
    D=U-np.outer(p,lam)/P
    C=np.delete(np.delete(B,i,0),i,1)
    assert D[i,i]<0 and D[i,i]==U[i,i]*prev.inv(C).sum()/P
    assert (m.numerator-(n-1)*m.denominator)%(q//gcd(q,h))==0
    best=(m0,'eq',-1,R(0))
    Qr=U@L@U.T
    for j in range(n):
        low=R(0); high=None
        for b,v in zip(lam,U[j]):
            if v>0:low=max(low,-b/v)
            if v<0:high=min(high,-b/v) if high is not None else -b/v
            if not v and b<0: high=R(-1)
        if high is not None and high<low:continue
        opts=[low]
        if high is not None: opts.append(high)
        if Qr[j,j]>0:
            opt=-sum(Qr[j])/Qr[j,j]
            if opt>=low and (high is None or opt<=high):opts.append(opt)
        for r in opts:
            y=lam+U[j]*r
            correction=gamma*y-a
            assert min(y)>=0 and min(B.T@correction-s)>=0
            f=y@L@y
            assert f==m0+2*r*sum(Qr[j])+Qr[j,j]*r*r
            if f<best[0]: best=(f,'signed' if min(correction)<0 else 'plus',j,r)
    return best

FACES=[(3,(6,4,8,48,3,3),0),(4,(2,4,8,48,65,65,3),6),
       (5,(2,4,8,112,224,128,128,1),4)]
def reverse_min(A,q):
    n=len(A); h=q-2; B=np.eye(n,dtype=int)+q*A.T; L=h*np.eye(n,dtype=int)+q*gap(A)
    best=None; count=0
    for k in range(1,n+1):
        for X in combinations(range(n),k):
            rows=B[:,X]
            if min(rows.sum(1))==0:continue
            for r in range(1,k+1):
                for T in combinations(range(n),r):
                    G=rows[list(T)]
                    if min(G.sum(0))==0:continue
                    H=np.block([[L[np.ix_(X,X)],-G.T],[G,np.zeros((r,r),dtype=int)]])
                    count+=1
                    C=sp.Matrix(H).to_DM()
                    rhs=sp.Matrix([0]*k+[1]*r).to_DM()
                    try: v,d=C.solve_den(rhs)
                    except sp.polys.matrices.exceptions.DMNonInvertibleMatrixError:continue
                    sol=np.array([R(int(t),int(d)) for t in v.to_Matrix()],dtype=object)
                    assert (H@sol==np.r_[np.zeros(k,dtype=int),np.ones(r,dtype=int)]).all()
                    x=sol[:k]
                    if min(x)<=0 or min(rows@x)<1:continue
                    m=x@L[np.ix_(X,X)]@x/h
                    if best is None or m<best[0]:best=(m,X,T,x)
    print('signed minimum',q,count,best,flush=True)
    return best



def port_checks():
    rel=dict(fixtures())['Relax14']; I=interval(1)
    for H in [I,interval(4),controls()[5][2],controls()[7][2],prev.TT(7)]:
        A=lex(rel,[H]+[I]*13); n=len(A); b=len(H)
        assert free(A,3) and reach(A,n).all()
        if not twin(H): assert not twin(A)
        for k in ['V','Q']:
            g,L,E=cone(A,3,k)
            if k=='V':
                t=[0]*b+[0,0,3,0,0,0,0]+[3]*6
                y=[0]*b+[0,0,0,0,1,0,1]+[0]*6
                W=np.array([3]+t+y,dtype=object)
                X=[2,0,1,0,3,0]; Y=[0,5,0,3,0,4]; N=12
                off=list(range(b,b+7))
                assert (A[[b+8,b+9,b+10]].sum(0)<=A[off]).all()
            else:
                t=[0]*b+[6300,0,7872,5572,1596,3256,0,18312,19617,16485,19617,16485,14136]
                y=[0]*b+[0,5880,0,6832,0,6376,21204,0,0,0,0,0,10962]
                W=np.array([69072]+t+y,dtype=object)
                X=[21,3,9,0,0,7];Y=[0,24,0,30,0,16];N=70
                off=list(range(b+7))
                assert ((A+np.eye(n,dtype=int))[[b+8,b+10]].sum(0)<=A[off]).all()
            assert min(L@W)>=0 and not any(E@W) and g['d'][0]@W>0
            X=np.array([0]*(n-6)+X);Y=np.array([0]*(n-6)+Y)
            D=Y@g['s']-X@g['f']+N*g['d'][0]
            D[n+1+np.array(off)]=0
            assert sum(Y)==N and max(D)<=0,(k,D)
    print('arbitrary substitution port checked',flush=True)

def witness_checks():
    for k,rows,q in [('V',row,3) for row in V6]+[('Q',row,3+i) for i,row in enumerate(Q19)]:
        A=masks(rows)
        steps=probe(A,q,k)
        R0,rays=closure(A,q,k)
        assert len(steps)==(19 if k=='Q' else 6) and len(R0)==1 and rays is None
        assert all(p and b=='y' and (b,i) in R0[0] for b,i,p in steps)
        print('trace',k,q,len(A),[i for b,i,p in steps],len(R0),flush=True)

def check_faces():
    for q,row,i in FACES:
        A=masks(row); h=q-2;n=len(A); B=np.eye(n,dtype=int)+q*A
        assert free(A,q) and reach(A,n).all()
        z,mu,s=q_face(A,q,[i]); m=sum(mu); gam=q*sum(z)-1
        y=ray_search(A,q,i,z,mu,s)
        assert min(z)>0 and all(mu[j]>0 for j in range(n) if j!=i) and s[i]>0
        assert z[i]<=(1-R(q-1,q)**h)*(q-1)*gam/(q*q*h*m)
        assert m>1 and y[1]=='signed'
        L=np.eye(n,dtype=int)+R(q,h)*gap(A)
        a=z+h*mu
        t=s[i]
        U=prev.inv(B); T=U.T@L@U
        p=U.sum(1); P=sum(p); lam=U.sum(0)
        ell=U[:,i]-p*lam[i]/P
        assert sum(ell)==0 and ell@B@ell<0
        assert q*q*(A@ell)@(A@ell)>ell@ell+(B@ell)@(B@ell)
        assert T[i,i]*(p@L@p)-T[i].sum()**2==T[i,i]*m
        assert m==z@L@z and (T[i,i]*t**2==(p@L@p)-m)
        for j in range(n):
            w=U[:,i]*j-U[:,j]
            z0=z.copy();z0[j]=0; w[j]=0
            assert (z0+w)@L@(z0+w)==m+z[j]**2-2*z[j]*(L@z)[j]+2*mu@B@w-2*R(q,h)*z[j]*(gap(A)[j]@w)+w@L@w
        if q<=4:
            best=reverse_min(A,q)
            assert best[0]==y[0]>m
            nums,den=([41,0,38,47,20,20],161) if q==3 else ([0,413,397,461,205,205,409],2049)
            target=np.array(nums,dtype=object)*R(1,den)
            assert min(B.T@target)==1 and target@L@target==best[0]
        else:
            v=np.array([1,1,1,1,1,0,0,1],dtype=object)*R(1,6)
            r=gam*v-a
            assert min(r)<0 and min(a+r)>=0 and min(B.T@r-s)>=0 and v@L@v==1<m
            assert r@L@r+2*(L@a)@r-2*q*m*z@s==gam**2*(1-m)
        print('signed face',q,m,z[i],s[i],y,flush=True)
    b,C,t,x,d,u=sp.symbols('b C t x d u')
    a0=t*x/(2*d)
    f=lambda u:C*u*u-2*b*u
    assert sp.cancel(f(b/C)+x*x/d+b*b/C-x*x/d)==0
    assert sp.cancel(-f(a0)-x*x/d-(b*t*x/d-C*t*t*x*x/(4*d*d)-x*x/d))==0
    assert sp.cancel(f((b-x/t)/C)+2*x*(b-x/t)/(C*t)+(b-x/t)**2/C)==0
    for k in (1,2,3):
        A=interval(3*k+1,k);n=len(A);U=prev.inv(np.eye(n,dtype=int)+3*A)
        p=U.sum(1);lam=U.sum(0);P=sum(p);D=U-np.outer(p,lam)/P
        for a in (1,2,3):
            J=list(range(a)); Y=list(range(a,n))
            C=np.eye(n,dtype=int)+3*A
            lhs=sp.Matrix(D[np.ix_(J,J)]).det()*sp.Matrix(C).det()*P
            rhs=sp.Matrix(C[np.ix_(Y,Y)]).det()*prev.inv(C[np.ix_(Y,Y)]).sum()
            assert lhs==rhs

def walk_test(A,q,x,sig,graded):
    n=len(A);h=q-2;N=int(sum(x));rho=int(x@x); F=gap(A)
    assert free(A,q) and (A[np.arange(n),sig]==1).all()
    W=A.astype(bool); seen=W.copy()
    for k in range(2,q):
        W=W@A.astype(bool)
        assert not (W&(seen if graded else A.astype(bool))).any()
        seen |= W
    e=F.copy(); paths=[]; w=[]
    a=np.arange(n)
    for _ in range(h):
        a=sig[a]
        e-=A[a]
        y=np.zeros(n,dtype=np.int64)
        np.add.at(y,a,x)
        w.append(y);paths.append(a)
    E=int(x@e@x);G=int(x@F@x);r=sum(w)
    assert min(e.ravel())>=0 and r@A@x==G-E
    if graded:
        assert all(y@y-rho<=E for y in w)
    else:
        assert q==4
        p,y=w; g=z=R(0)
        for j in range(n):
            members=x*(paths[1]==j)
            a=int(members@A@members); b=int(members@F@members)//2
            t=int(y[j]);l=int(p[j]); beta=R(a,t) if t else R(0)
            assert 4*a<=t*t and a<=2*l*beta+R((t-l)**2,4)
            g+=b;z+=l*beta
        assert 2*g+z<=E
        assert int(p@p)-rho<=2*g
    assert r@r-h*h*rho<=q*h*E
    assert q*(x@A@x)**2*h<=G*(N*N-rho) or q*h*(r@A@x)**2<=G*(h*h*N*N-r@r)

def walks():
    rng=np.random.default_rng(27011)
    for q in range(3,10):
        A=lex(interval(q+1),[np.zeros((j%3+2,)*2,dtype=int) for j in range(q+1)])
        assert (A@A).max()>1
        for _ in range(12):
            x=rng.integers(0,16,len(A)); sig=np.array([rng.choice(np.flatnonzero(r)) for r in A])
            walk_test(A,q,x,sig,True)
            if q==4: walk_test(A,q,x,sig,False)
        # A clean cycle with an arbitrarily complicated legal core at a port.
        core=prev.TT(q+3); m=q+1; n=m+len(core)+q
        C=np.zeros((n,n),dtype=int)
        C[:m,:m]=interval(m)
        C[m:m+len(core),m:m+len(core)]=core
        C[0,m]=1
        for i in range(m+len(core)-1,n-1): C[i,i+1]=1
        C[-1,0]=1
        assert free(C,q) and reach(C,n).all()
        a=np.zeros(n,dtype=int);a[:m]=1
        assert max(q*C@a+a)<=m
        for i in range(m):
            assert (sum(C[(i+d)%m] for d in range(1,q-1))<=gap(C)[i]).all()
    # Two directed routes to a common head of lengths two and three.
    A=np.zeros((7,7),dtype=int)
    for i,j in ((0,1),(1,4),(0,2),(2,3),(3,4),(4,5),(5,6),(6,0)):A[i,j]=1
    assert ((A@A>0)&(A@A@A>0)).any()
    for j in (1,2):
        sig=np.array([j,4,3,4,5,6,0])
        for _ in range(24):walk_test(A,4,rng.integers(0,16,len(A)),sig,False)
    print('walk/port tests passed',flush=True)

def adapt():
    rng=np.random.default_rng(270431)
    rel=dict(fixtures())['Relax14']
    for q in (3,4,5):
        for n in (q+3,q+7,q+9,q+13):
            A=interval(n)
            if q==3 and n>=10:A=rel.copy()
            for j in range(110):
                B=A.copy()
                if j%4==0 or not B.any(): B=mutate(A,q,rng,rng.random(len(A)))
                elif j%4==1: B=saturate(B,q,rng)
                elif j%4==2:
                    i,k=rng.choice(np.argwhere(B))
                    B[i,k]=0
                else:
                    i,k=rng.choice(len(B),size=2,replace=False)
                    B[i,:]=B[k,:];B[:,i]=B[:,k];B[i,i]=0
                if not reach(B,len(B)).all() or twin(B): continue
                yield q,B
                low=False
                for typ in ('V','Q'):
                    t=optimize(*cone(B,q,typ))
                    if t.success and t.fun<1-1.e-8:low=True
                if low or rng.random()<.15:A=B
    for q in (3,4,5):
        for n in (10,13,17,20):
            for j in range(12):
                labels=[1+int(rng.integers(3)) for i in range(q+1)]
                labels[0]=n-q
                A=lex(interval(q+1),[saturate(interval(m),q,rng) if m>q else np.zeros((m,m),int) for m in labels])
                A[rng.random(A.shape)<.05]=0
                yield q,A



def prices_nonnegative():
    for q,row,i in FACES:
        A=masks(row); n=len(A);h=q-2; F=gap(A)
        z,mu,s=q_face(A,q,[i]); a=z+h*mu;m=sum(mu);t=s[i]
        B=np.eye(n,dtype=int)+q*A; L=np.eye(n,dtype=int)+R(q,h)*F
        c=L@a
        J=[i]+list(np.flatnonzero(A[:,i]))
        costs=[]
        for k in range(1,len(J)+1):
            for C in combinations(J,k):
                if any(F[j,l] for j,l in combinations(C,2)):continue
                b=B[:,i].astype(object)
                b=np.array([int(u) for u in b],dtype=object)
                theta=(t+sum(b[j]*c[j] for j in C))/sum(b[j]**2 for j in C)
                r=np.zeros(n,dtype=object)
                for j in C:r[j]=theta*b[j]-c[j]
                if min(r)<0:continue
                assert min(B.T@r-s)>=0
                costs.append(r@L@r+2*c@r-2*q*m*z@s)
        print('nonnegative minimum',q,min(costs),flush=True)
        assert min(costs)>0

def projected():
    for q,row,i in FACES:
        A=masks(row);n=len(A);I=np.eye(n,dtype=int);B=I+q*A
        L=I+R(q,q-2)*gap(A);U=prev.inv(B);T=U.T@L@U
        z,mu,s=q_face(A,q,[i])
        d=np.array([(j+1)*R(1,9) if j!=i else 0 for j in range(n)],dtype=object)
        e=d.copy(); e[i]=-(T[i]@d)/T[i,i]
        w=z+U@e; y=T@(1+s+e)
        assert y[i]==0 and (L@w==B.T@y).all() and (B@w==1+s+e).all()
        assert sum(y)==sum(mu)+mu@d
        assert sum(y)+y@s==sum(mu)+mu@(s+e)
        F=gap(A);h=q-2
        eta=np.array([R(1,n)]*n,dtype=object)
        xi=U@B.T@eta
        r=(L-B)@xi;u=(L-B.T)@eta;w=((q-1)*xi+eta)*R(1,q)
        assert (1-B@w==R(h,q)*u).all() and (L@w-B.T@eta==((q-1)*r+u)*R(1,q)).all()
    print('column and pivot identities passed',flush=True)

def arc_and_window():
    # A binary triangle-free directed graph with K4-free underlying triangles.
    rng=np.random.default_rng(2719)
    for j in (5,7,15,21):
        A=controls()[j][2]; n=len(A);F=gap(A);x=rng.integers(1,16,n)
        o=A@x; inc=A.T@x; d=inc-o; m=3*o+x-sum(x)
        total=0; lower=0
        for i,k in zip(*np.nonzero(A)):
            U=A[i]*A[k]; E=F[k]*(1-A[:,i])
            s=o[i]-o[k]+U@x-E@x
            total+=x[i]*x[k]*s
            D=[int(b) for b in np.flatnonzero(U) if not A[b]@U] if U.any() else [k]
            if D:
                assert s<=o[i]-max(o[b] for b in D)
                lower+=x[i]*x[k]*min(o[i]-o[b] for b in D)
        assert total==x@(d*d+inc*m)
    print('arc identity checked',flush=True)




def crossing():
    C=controls()[21][2];J=[1,2,4,5,7,8,11,16,19]
    Q=C[np.ix_(J,J)];Z=Q+Q.T
    assert np.trace(Z@Z@Z)==0 and min(Q.sum(1))>0
    for d in (2,3,5,7):
        n=31*d;A=np.kron(np.eye(d,dtype=int),C)
        for i in range(d):
            for j in range(d):
                if i!=j:A[31*i,np.array(J)+31*j]=1
        assert reach(A,n).all() and free(A,3)
        assert badrows(A)==n
        F=gap(A);P=np.zeros(n,dtype=int);P[:31]=2
        a=np.zeros(n,dtype=int);a[:31]=1
        D=F@P-A.T@a
        assert min(D)>=0 and max(a+3*A@P-D)<=31
        assert max(a+3*A@P)>31
        assert set(D[:31])=={35} and set(D[31::31])=={44}
        for j in range(n):
            N=np.flatnonzero(A[j])
            R0=A[np.ix_(N,N)];R0=R0+R0.T
            assert np.trace(R0@R0@R0)==0
            for k in N:
                assert (A[j]@A[k])>=1
        v=np.zeros(n,dtype=int);w=v.copy()
        for i,j in zip(*np.nonzero(C)):
            b=np.flatnonzero(A[i]&A[j])
            assert len(b)==1 and (A[b[0]]<=F[i]+F[j]).all()
            v[i]+=1;v[j]+=1;w[b[0]]+=1
        assert (v==5*P).all() and (w==5*a).all()
        # Polynomial pricing identity before dropping the signs.
        u=np.arange(1,n+1,dtype=int).astype(object)*R(1,n)
        y=u*R(2,7)
        s=A@u+y-1
        f=F@u-3*A.T@y
        assert (a+3*A@P-D)@y-D@(u-y)-(a+P)@s+P@(f+s)==31
    A=interval(3)
    D=A.astype(object)*R(37,44)
    t=R(7,4); c=R(11,16)
    p=np.array([R(1,3)]*3,dtype=object);u=p*(1+t)
    y=c*p
    assert t*t==1+3*c and (D@u+y==1).all() and (D.T@u+y==1).all()
    s=A@u+y-1; sr=A.T@u+y-1
    assert (gap(A)@u-3*A.T@y+s==-(1-c)*u-t*sr).all()
    assert y@y+u@gap(D)@u/3==c-(1-c)*(u@u)/3<1
    print('cross-copy paired prices verified',flush=True)

def main():
    witness_checks()
    certificates()
    port_checks()
    projected()
    barriers()
    ship_checks()
    walks()
    arc_and_window()
    crossing()
    check_faces()
    prices_nonnegative()
    hunt(cases)
    hunt(adapt)
    print('Turn 27 exact replay complete',flush=True)

if __name__=='__main__':
    main()
