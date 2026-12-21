"""Turn 29 offline exact replay. No output files.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn29_uhp_datg_lab.py
"""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from math import gcd, lcm
import numpy as np
import dag_turn26_uhp_datg_lab as p
from dag_turn26_uhp_datg_lab import eye, inv, interval, lex, gap, is_pd
from dag_turn28_uhp_datg_lab import bits, bsets


def dense(k):
    m=(1<<k)-1
    C=np.array([[(i&j).bit_count()%2 for j in range(1,m+1)] for i in range(1,m+1)],int)
    A=np.zeros((2*m+1,2*m+1),int)
    A[:m,m:2*m]=C
    A[m:2*m,:m]=1-C.T
    A[-1,1:m]=1
    A[0,-1]=1
    A[-1,m:2*m]=C[0]
    assert p.free(A,3) and p.saturated(A,3) and p.prime(A) and p.reach(A,6).all()
    assert p.badrows(A)==1 and len(A)==4*int(min(A.sum(1)))+3
    assert (C@C.T==2**(k-2)*(1+np.eye(m,dtype=int))).all()
    assert p.centered(A,3)=='passes' and p.spectrum(A,3)==('plus','faces',1)
    return A

def symdense():
    import sympy as sp
    a=sp.Symbol("a")
    d=2*a
    sizes=sp.Matrix([1,2*d-2,d,d-1,1])
    W=sp.diag(*sizes)
    n=sum(sizes)
    u=sp.ones(5,1)
    A=sp.Matrix([[0,0,d,0,1],[0,0,a,a,0],[0,d-1,0,0,0],[1,d-2,0,0,0],[0,2*d-2,d,0,0]])
    C=W*A
    v=A.T*sizes
    M=sizes*sizes.T-W-C-C.T+3*A.T*C
    L=(n-1)*M-3*v*v.T
    def f(x):return sp.factor(x)
    def pos(expr):
        num,den=sp.fraction(sp.cancel(expr))
        for term in (num,den):
            coeff=sp.Poly(term,a).shift(2).all_coeffs()
            assert min(coeff)>=0 and coeff[-1]>0
    for i in range(1,6): pos(L[:i,:i].det())
    T=M.inv(method='DM')
    r=(u-3*A*T*v).applyfunc(f)
    S=f((r.T*sizes)[0]-1)
    pos(S)
    R=sp.eye(5)-3*A*T*A.T*W
    diag=[]
    for i in range(5):
        l=sizes[i]
        diag.append(f((R[i,i]-(l-1)/(3*a-1))/l))
    for j in range(4):
        pos(r[j])
        pos(-diag[j])
    pos(-r[4])
    pos(diag[4])
    pos(S*diag[4]-r[4]**2)
    assert f((S*diag[4]-r[4]**2)/diag[4]-2*(2*a-1)*(66*a**2-47*a+3)/((6*a-1)*(30*a**2-11*a-5)))==0
    for k in (3,4,5):
        D=dense(k)
        b=2**(k-2)
        lengths=list(map(int,sizes.subs(a,b)))
        X=np.eye(5,dtype=int)[np.repeat(np.arange(5),lengths)]
        m=4*b-1
        X[m:2*m]=np.eye(5,dtype=int)[3-D[0,m:2*m]]
        assert np.array_equal(D@X,X@np.array(A.subs(a,b),int))
        Z,l=inv(gap(D)+3*D.T@D)
        Y=eye(len(D))*l-3*D@Z@D.T
        assert (Y.diagonal()==X@np.array([f(l*v.subs(a,b)) for v in diag],object)).all()
    print('dense family, all symbolic sign tests and full lifts verified',flush=True)

def pack(B):
    # Feasible from slack basis. Bland's rule, integer pivot tableaux.
    n=len(B)
    T=np.block([[B.astype(object),eye(n),np.ones((n,1),object)],
                [-np.ones((1,n),object),np.zeros((1,n+1),object)]])
    base=list(range(n,2*n))
    den=1
    while T[-1,-1]<den:
        j=next((i for i in range(2*n) if T[-1,i]<0),None)
        if j is None: return None
        k=min((i for i in range(n) if T[i,j]>0),key=lambda i:(Q(T[i,-1],T[i,j]),base[i]))
        a=T[k,j]
        M=a*T-np.outer(T[:,j],T[k])
        assert not (M%den).any()
        M//=den
        M[k]=T[k]
        T,den=M,a
        base[k]=j
    x=np.zeros(2*n,object)
    x[base]=T[:-1,-1]
    x=x[:n]//gcd(*x[:n])
    assert min(x)>=0 and sum(x)>0 and max(B@x)<=sum(x)
    return x

def hunt():
    seen=set()
    for q,A in p.samples():
        if q>3: break
        n=len(A)
        B=eye(n)+q*A
        M=gap(A)+3*A.T@A
        if not is_pd(M)[0]: continue
        v=A.sum(0).astype(object)
        Z,d=inv(M)
        a=Z@v
        S=(n-1)*d-q*(a@v)
        U,l=inv(B)
        P=Q(U.sum(),l)
        tags={tag for tag,c in [('negative',P<0),('small',0<P<1),('Sneg',S<0),('both',S<0 and P<1),('floor',S<0 and P<1 and p.centered(A,q)=='passes')] if c}-seen
        if not tags: continue
        r=pack(B)
        s=pack(B.T)
        if r is None or s is None: continue
        seen.update(tags)
        if 'floor' in tags:
            assert (P,Q(S,d),Q(min(a),d))==(Q(21274,21313),Q(-890,747),Q(-107,249))
            assert np.array_equal(A,p.masks([2,260,968,17,35,967,137,265,520,73]))
            assert tuple(r)==(0,0,1,1,1,1,0,0,0,0) and tuple(s)==(1,1,0,1,0,0,0,0,1,0)
            assert p.badrows(A)==1 and p.spectrum(A,3)[0]=='minor'
            assert p.saturated(A,3) and p.prime(A) and p.free(A,3) and p.reach(A,n-1).all()
        if 'negative' in tags:
            assert P==Q(-962,79)
            assert np.array_equal(A,p.masks([70,76,8,528,545,583,132,284,575,65]))
            for T,J in [(B,[5,6,7,8]),(B.T,[2,3,6,9])]:
                assert max(T[:,J].sum(1))<=len(J)
        if len(seen)==5: break
    assert len(seen)==5
    print("signed Schur and packing separations verified",flush=True)

def near(k,l,s):
    block=interval(4)
    H=lex(interval(3*k+1,k),[block]+[interval(1)]*(3*k))
    n=len(H)
    A=np.zeros((n+1,n+1),int)
    A[:-1,:-1]=H
    S=set(range(s))|set(range(4,4+l))
    T=set(range(n))-S-set(np.flatnonzero(H[list(S)].sum(0)))
    A[-1,list(S)]=1
    A[list(T),-1]=1
    return A


def reduced():
    import sympy as sp
    k=sp.Symbol('k')
    H=sp.Matrix(p.masks((2,4,24,17,1)).tolist())
    e=sp.eye(5)[:,4]
    z=sp.Matrix(sp.symbols("z:9"))
    # use actual five block weights with t as final variable, eliminate d2 via u
    b=sp.Matrix(z[4:])
    u=z[0]
    d=sp.Matrix([z[1],z[2],u-sum(b)-z[1]-z[2], z[3],sp.Symbol('end')])
    z=z.col_join(sp.Matrix([d[4]]))
    L=3*k-3
    t=b[4]
    zk=u-d[1]-d[2]-d[3]
    r=d[0]*sp.ones(5,1)+H*b-e*zk
    F=sp.ones(5)-sp.eye(5)-H-H.T
    f=sum((d[i]-d[i+1])**2 for i in range(4))+k*u**2+(b.T*F*b)[0]+2*t*(d[4]-d[1])+3*(2*t*d[2]+t**2+r.dot(r)-d[0]**2)
    g=(d[4]-d[0])**2
    M=sp.hessian(f,z)/2
    C=sp.hessian(g,z)/2

    G=(L*M+C)
    T=G.inv(method='DM')*L
    rhs=k*u-(L+1)*(d[0]+d[4])/2-d[1]-d[2]-d[3]
    def vec(x): return sp.Matrix([x.diff(c) for c in z])
    h=vec(rhs)
    den=sp.factor(h.dot(T*h)+L*(L**2-1)/12)
    def pos(f):
        a,b=sp.fraction(sp.cancel(f))
        for term in (a,b):
            c=sp.Poly(term,k).shift(3).all_coeffs()
            assert min(c)>=0 and c[-1]>0,(term,c)
    det=sp.factor(G.det(method='domain-ge'))
    assert sp.expand(det-944784*(k-1)**9*(327*k**2-863*k+846))==0
    pos(det)
    pos(den)
    assert is_pd(np.array(M[1:,1:].tolist(),object))[0]
    E=list(r)+[d[1],d[2]+t,d[3],d[4]]
    vals=[]
    for i,expr in enumerate(E):
        c=vec(expr)
        a=sp.factor(c.dot(T*h))
        R=sp.factor(1-3*(c.dot(T*c)-a*a/den))
        pos(-R)
        vals.append(R)
    for w in [L-1,L**2/4]:
        pos(w/L-3*w*w/(L*(L**2-1))-sp.Rational(1,3))
    for j in [3,6,13]:
        A=near(j,j-1,1)
        n=len(A)
        assert p.free(A,3) and p.saturated(A,3) and p.prime(A) and p.reach(A,n-1).all()
        assert p.badrows(A)>0 and n==3*min(A.sum(1))+5
        assert p.centered(A,3)=='passes' and p.spectrum(A,3)==('plus','row',0)
        Z,l=inv(gap(A)+3*A.T@A)
        R=eye(n)*l-3*A@Z@A.T
        assert max(R.diagonal())<0
        idx=[0,1,2,3,n-1]+[(j*a)%(3*j+1)+3 for a in range(1,5)]
        assert all(Q(R[i,i],l)==v.subs(k,j) for i,v in zip(idx,vals))
        assert Q(sum(R.flat)-l,l)==1/den.subs(k,j)/3
    print('near family, Dirichlet determinant and every row excluded',flush=True)

def host():
    rows=((1,2,4,5),(2,3,4,5),(3,6),(4,6),(5,6),(2,6),(7,8),
          (8,0,1),(9,0,1),(10,0,1),(7,0,1))
    return p.masks([sum(1<<i for i in row) for row in rows])

def obstruction():
    A=host()
    v=np.array([38,29]+[32]*4+[95]+[53]*4,object)
    assert ((eye(11)+3*A)@v==413).all() and p.free(A,3)
    # Certify the proper-CH hypotheses for every nonnegative vector on
    # each induced support, hence also for every smaller link matrix.
    for mask in range(1,1<<len(A)):
        S=list(bits(mask))
        B=eye(len(S))+3*A[np.ix_(S,S)]
        for T in (B,B.T):
            x=pack(T)
            assert x is not None and max(T@x)<=sum(x)
    O,I,F=map(p.sets,(A,A.T,gap(A)))
    mass=lambda S:sum(v[i] for i in S)
    local=0
    bad=[]
    for mask in range(1,1<<11):
        X=set(bits(mask))
        T=[R&X for R in O]
        E=[R-X for R in O]
        sinks=[{j for j in R if not R&O[j]} for R in T]
        if any(T[i] and not sinks[i] for i in X):continue
        w=[mass(F[i])-mass(T[i]) for i in range(11)]
        C=sum(v[i]*w[i] for i in X)
        assert C>0
        local+=1
        U=sorted(i for i in X if 6*w[i]<v[i])
        if not U or min(w[i] for i in U)>=0: continue
        fail=True
        for sel in product(*(sinks[i] for i in U)):
            s=dict(zip(U,sel))
            t=[0]*11
            cost=0
            old=True
            for j in set(sel):
                S={i for i in U if s[i]==j}
                t[j]=mass(S)
                assert 3*mass({i for i in S if w[i]<0})<413
                for i in S:
                    K=O[i]&S
                    m=mass(K)
                    f=mass(F[i]&S)
                    u=mass((F[i]&X)-O[j])
                    c=mass(E[i])+mass(F[i]-X)-mass(E[j])
                    assert u>=f and c>=0 and 3*w[i]==v[i]-v[j]+3*(u+c)
                    short=2*m+f-6*(u+c)
                    cost-=v[i]*short
                    if K and all(3*mass(K&O[k])+6*mass(T[i]&T[k]&F[j])>
                                 v[i]+3*f for k in K): old=False
                    for k in K:
                        D=T[i]&T[k]&F[j]
                        R=(O[k]&O[j])-O[i]
                        W=mass(K&O[k])
                        assert short<=2*m-5*f
                        if not R:
                            assert short<=4*W-2*m-2*v[i]+f
                        else:
                            assert 3*short<=12*mass(D)+6*W-2*v[i]-9*f-2*(v[k]-6*w[k])-12*c
            norm=sum((v[i]-t[i])**2 for i in X)
            bonus=sum(v[i]*(6*w[i]-v[i]) for i in X-set(U))
            assert norm+cost+bonus==6*C
            if old:fail=False
        if not fail: continue
        assert U==[0,1] and sinks[0]==sinks[1]=={2}
        assert w[:2]==[2,-1] and min(w[2],w[4])>=117
        if mask==55:
            assert (w[4],w[2],C)==(212,244,21423)
        assert T[0]&T[1]&F[2]=={4}
        assert 3*w[4]>=v[4]//2+2*v[0]
        assert 9*w[2]>413 and v[0]*v[1]<v[4]*(3*w[4]-v[4]//2)
        assert 6*C>=norm
        bad.append(mask)
    assert local==1983 and bad==[55+64*t for t in range(32)]
    print('crossing structure, all 32 exceptional cuts paid',flush=True)

def all_single(B,v,d):
    # w=3v/d, cap(B/3). Units of 3/d^2 for flows and debts.
    P=sum(v)
    assert min(B@v)>=d and min(v)>0 and P>=d
    n=len(B)
    tested=0
    for i in range(n):
        x=v[i]
        if sum(v*np.minimum(d,B[:,i]*x))<=(3*P-2*d)*x:continue
        H=[j for j in range(n) if j!=i and B[i,j]]
        assert len(H)<=10   # the only input here is the eleven-label host
        size=1<<len(H)
        costs=[]
        values=[]
        for mask in range(size):
            G=x*B[:,i]
            c=0
            for t in bits(mask):
                j=H[t]
                G+=v[j]*B[:,j]
                c+=v[j]*(3*P-2*d)
            values.append(x*(3*P-d)+c-sum(v*np.minimum(d,G)))
            costs.append(x*min(d,G[i]))
        for t in range(len(H)):
            for mask in range(size):
                if mask>>t&1:
                    values[mask]=max(values[mask],values[mask^(1<<t)])
        assert all(a>=b for a,b in zip(values,costs)),(i,H,v,d,B,values,costs)
        tested+=1
    return tested

def continuous(B,v,d,rng):
    M=B*np.outer(v,v)
    for i in range(len(v)):
        left=int(sum(M[i])-v[i]*d)
        assert left>=0
        for j in rng.permutation(len(v)):
            if not left: break
            a=min(left,M[i,j])
            M[i,j]-=a
            left-=a
        assert not left
    assert min(M.flat)>=0 and (M.sum(1)==v*d).all()
    return M

def scan_local(A,v,d,M,sets):
    P=sum(v)
    O=p.sets(A)
    actual=[{j for j in row if M[i,j]>0} for i,row in enumerate(O)]
    beta=(3*P-2*d)*v-M.sum(0)
    for i in range(len(v)):
        assert -beta[i]<=sum(min(M[i,j],max(0,beta[j])) for j in O[i])
    best=None
    for X in sets:
        T=[row&X for row in O]
        if any(T[i] and not any(not T[i]&O[j] for j in T[i]) for i in X):continue
        c={i:beta[i]+d*v[i]-sum(M[i,j] for j in X) for i in X}
        score=sum(c.values())
        assert score>=0
        # Exact worst cut over all partial rates, at these same masses.
        if len(A)==11 and np.array_equal(A,host()):
            B=eye(11)+3*A
            R=B[:,list(X)]@v[list(X)]
            worst=(3*P-d)*sum(v[i] for i in X)-sum((1+(k in X))*v[k]*min(d,R[k]) for k in range(len(v)))
            assert 0<=worst<=score
        if min(c.values())<0:
            T=[row&X for row in actual]
            sinks={i:{j for j in T[i] if not T[i]&actual[j]} for i in X}
            if any(T[i] and not sinks[i] for i in X):continue
            for i in X:
                if c[i]>=0:continue
                assert sinks[i]
                for j in sinks[i]:
                    assert v[i]<v[j] and 2*v[j]<d
                    assert c[i]>=v[i]*(v[i]-v[j])
            for j in X:
                S=[i for i in X if c[i]<0 and j in sinks[i]]
                assert 3*sum(v[i] for i in S)<d
            val=Q(score,3*d*d)
            if best is None or val<best:best=val
    return best

def attacks():
    rng=np.random.default_rng(290903)
    A=host()
    B=eye(11)+3*A
    U,l=inv(B)
    cuts=[set(bits(55+64*t)) for t in range(32)]
    st=Counter()
    minimum={}
    def record(tag,w):
        if w is not None:
            st[tag]+=1
            minimum[tag]=min(w,minimum.get(tag,w))
    for _ in range(850):
        D=np.zeros(11,object)
        for j in rng.choice(11,size=int(rng.integers(1,6)),replace=False):
            D[j]=int(rng.integers(1,100))
        v=U@(500+D)
        d=500*l
        if min(v)<=0 or sum(v)<d:continue
        st["price tests"]+=all_single(B,v,d)
        M=continuous(B,v,d,rng)
        record('partial',scan_local(A,v,d,M,cuts))
    opts=[(1,0),(2,0),(3,0),(4,1),(5,1),(7,2),(8,1),(10,3)]
    for _ in range(620):
        sizes=[opts[int(rng.integers(len(opts)))] if rng.integers(3)==0 else (1,0) for i in range(11)]
        sizes[0]=sizes[1]=(1,0)
        if rng.integers(2):sizes[2]=sizes[4]=(1,0)
        C=lex(A,[interval(m,d) for m,d in sizes])
        assert p.free(C,3)
        V,d=inv(eye(len(C))+3*C)
        w=V.sum(1)
        if min(w)<=0: continue
        assert sum(w)>=d
        cells=np.repeat(np.arange(11),[m for m,_ in sizes])
        chosen=[{i for i,j in enumerate(cells) if j in X} for X in cuts[::5]]
        chosen+=[{i for i,j in enumerate(cells) if j in X and (not i or cells[i-1]!=j)} for X in cuts[::7]]
        record('finite',scan_local(C,w,d,(eye(len(C))+3*C)*np.outer(w,w),chosen))
    print('adversarial trials with negative rows and envelope tests',st,minimum,flush=True)
    assert st==Counter({'price tests':695,'finite':498,'partial':257})
    assert minimum=={'partial':Q(313321293,2665140625),'finite':Q(332836581,2754908645)}

def branches():
    from sympy import Matrix
    seen=0
    for q,A in [(3,interval(3)),(4,interval(4)),(3,interval(8,3)),
                (3,p.masks([2,260,968,17,35,967,137,265,520,73])),(3,dense(3))]:
        n=len(A)
        h=q-2
        m=q*h
        I=eye(n)
        Pi=I-Q(1,n)
        B=I+q*A
        K=B-1
        U,l=inv(B)
        U=U*Q(1,l)
        P=sum(U.flat)
        e=1-P
        v=A.sum(0).astype(object)
        H,d=inv(K)
        H=H*Q(1,d)
        assert (H@K==I).all()
        det=int(Matrix(K.tolist()).det())
        assert (det-1+n)%q==0 and (det*H-(1-n)*I-1).__mod__(q).sum()==0
        L=Q(q,h)*gap(A).astype(object)+q*q*(A.T@A)
        L0=L-Q(q*q,n-1)*np.outer(v,v)
        alpha=Q(q-1,h)
        M=I-Q(1,n-1)-alpha*(H+H.T)
        assert (L0==K.T@M@K).all()
        x=U.sum(1)
        y=U.sum(0)
        Z=U-np.outer(x,y)/P
        bar=y/P-Q(1,n)
        W=Pi-Q(n,n-1)*np.outer(bar,bar)-alpha*(Z+Z.T)
        assert (Z@B@Pi==Pi).all()
        assert (Pi@B.T@W@B@Pi==Pi@L0@Pi).all()
        assert (Pi@B.T@bar==-Q(q,n)*(Pi@v)).all()
        assert x@L0@x==(P-1)*((q*P+h)/h-(P-1)/Q(n-1))
        if e>0 and min(x)>0 and min(H.flat)>=0:
            seen+=1
            assert all(q*H[j,i]>=1 for i,j in zip(*A.nonzero()))
            for i in range(n):
                for j in range(n):
                    t=I[i]+2*I[j]
                    a=H@t
                    mu=min(a/x)
                    z=a-mu*x
                    b=sum(a)-mu
                    assert min(z)==0 and b>=0 and (B@z==t+b).all()
                    loss=z@z-sum(max(0,r)**2 for r in z-t)
                    V=sum(max(0,r)**2 for r in b-q*A@z)+Q(q,h)*(z@gap(A)@z)
                    assert h*(V-b*b)==2*mu*((x+(q-1)*y)@t)-e*(q*P+h)*mu**2-2*t@a-h*loss
        D=gap(A)+m*A.T@A
        if is_pd(D)[0]:
            Z,l=inv(D)
            a=Q(h,l)*(Z@v)
            r=1-q*A@a
            assert (gap(A)@a==h*A.T@r).all()
            u=a+h*r
            assert (K.T@u+(q-1)*K@a==h*(1-sum(r))).all()
    assert seen>=2
    # Arbitrary clipped data: the defect when stationarity is relaxed.
    A=host()
    q=3
    K=eye(11)+q*A-1
    x=np.array([Q(j+1,32) for j in range(11)],object)
    y=np.maximum(0,1-q*A@x)
    s=np.maximum(0,q*A@x-1)
    assert max(s)>0 and sum(y)>0
    assert (K.T@(x+y)+2*K@x==1-sum(y)+s-q*(gap(A)@x-A.T@y)).all()
    print('branch identities, congruences and clipped boundary algebra verified',flush=True)

def orientation_checks():
    for q in (3,4):
        for d in (1,2,5):
            A=interval(q*d+1,d)
            E=A+A.T
            for i in range(len(A)):
                for j in np.flatnonzero(E[i]):
                    a=min((i-j)%len(A),(j-i)%len(A))
                    assert gap(A)[i]@E[j]==a
                O=set(np.flatnonzero(A[i]))
                assert [j for j in O if not any(A[j,k] for k in O)]==[(i+d)%len(A)]
                # A disjoint-tail/head switch cannot unblock any new arc.
                for j in np.flatnonzero(gap(A)[i]):
                    T=A.copy()
                    T[i,:]=0
                    T[:,j]=0
                    assert p.reach(T,q-1)[j,i]
        common=None
        def orient(d,b):
            A=interval(q*d+1,d)
            return A.T if b else A
        for r,s,t in product(range(2),repeat=3):
            C=lex(orient(1,s),[orient(2,t)]+[interval(1)]*q)
            A=lex(orient(2,r),[C]+[interval(1)]*(2*q))
            assert p.free(A,q) and p.saturated(A,q)
            B=eye(len(A))+q*A
            Z,l=inv(B+B.T)
            v=2*Z.sum(1)
            assert min(v)>0 and sum(v)==l and (B@v==l).all() and (B.T@v==l).all()
            if common is None:common=(B+B.T,v,l)
            E,w,m=common
            assert (B+B.T==E).all() and (v*m==w*l).all()
            for size in (len(C),2*q+1):
                P=A[:size,:size].astype(object)
                h=q*(P-P.T)@v[:size]
                assert (h==0).all() and (A[:size,size:]==A[0,size:]).all()
                assert (A.T[:size,size:]==A.T[0,size:]).all()
    print('undirected module and independent reversals verified',flush=True)

def modules():
    # A module in a saturated balanced graph. Check all maximal separated
    # targets for every nonempty outgoing set, and the deletion quadratic.
    for q in (3,4):
        A=lex(interval(q+1),[interval(q+1)]+[interval(1)]*q)
        n=len(A)
        h=q-2
        assert p.saturated(A,q) and p.free(A,q) and not p.prime(A)
        assert min(A.sum(1))<max(A.sum(1))
        B=eye(n)+q*A
        U,l=inv(B)
        v=U.sum(1)
        assert min(v)>0 and sum(v)==l and (B.T@v==l).all()
        assert set(v)=={l//(q+1),l//((q+1)**2)}
        rows=bsets(p.reach(A,h))
        for s in range(1,(1<<n)-1):
            reach=0
            for i in bits(s):reach|=rows[i]
            t=((1<<n)-1)^reach
            if not t:continue
            o=np.array([(s>>i)&1 for i in range(n)],object)
            r=np.array([(t>>i)&1 for i in range(n)],object)
            b=q*(o@v)-l
            a=q*(r@v)-l
            assert min(a,b)<0
            if b>=0: assert b+(q-1)*a<=0
            if a>=0: assert a+(q-1)*b<=0
            C=np.block([[A,r[:,None]],[o[None,:],np.zeros((1,1),object)]])
            assert p.free(C.astype(int),q)
            F=gap(C)
            for i in range(n):
                z=v.copy()
                z[i]=0
                w=np.append(z,2)
                R=l-q*C@w
                actual=h*(sum(R[j]**2 for j in range(n) if j!=i)+max(0,R[-1])**2-l*l)+q*(w@F@w)
                E=(q*q*int(A[:,i].sum())-1)*v[i]**2+max(0,q*o[i]*v[i]-b)**2
                c=b+(q-1)*a+q*v[i]*(h*q*(r@A[:,i])-h*r[i]+F[i,n])
                assert actual==h*E-4*c+4*h*q*q*(sum(r)-r[i])
                # This pair is not heavy. Check the inequalities too.
                assert E>=0 and max(0,c)**2<=h*h*q*q*(sum(r)-r[i])*E
    print('nontransitive saturated balanced substitutions and deletion tests verified',flush=True)

def direct():
    import sympy as sp
    x,y,f,t=sp.symbols("x y f t")
    s=x+y
    d=1-x/3-y
    L=s*(s+f-2)-x-y*y/3+y*t+(s-1)*(3-s-f-t)
    assert sp.expand(L.subs(t,1-f/3).subs(f,1-y/3)+d*(3-y)/3-(4*y-3)/9)==0
    assert sp.expand(2*s/3-1+2*d-1+4*y/3)==0
    assert sp.expand(2*x+1-y-(3-y)/3-2*(x-y/3))==0
    # Independent recipients with different exterior sets. Every i is a
    # genuine debtor. The entire four-layer box has proper weighted CH.
    for m in (2,5,9,24):
        x=Q(1,4*m)
        y=(1-x/3)/m
        c=1-x
        b=Q(1,12*m*m)
        t=3*(1-x)
        v=np.array([x]+[y]*m+[c]+[b]*m+[t],object)
        L=np.zeros((len(v),len(v)),object)
        L[0,0]=L[-1,-1]=Q(1,3)
        L[-1,0]=1
        L[0,1:m+1]=1
        L[m+1:-1,-1]=1/t
        for j in range(1,m+1):
            L[j,j]=(1-c-b)/y
            L[j,m+1]=L[j,m+1+j]=1
        assert min(L.flat)>=0 and max(L.flat)<=1 and max(L.diagonal())<=Q(1,3)
        assert (L@v==1).all() and sum(v)>=3
        beta=sum(v)-2-L.T@v
        assert beta[0]==-Q(1,12*m)
        assert -x*beta[0]<=sum(min(x*y,y*max(0,beta[j])) for j in range(1,m+1))
        if m<=9:
            A=(L>0).astype(int)
            np.fill_diagonal(A,0)
            assert p.free(A,3)
            den=lcm(*(z.denominator for z in v))
            assert all_single(eye(len(v))+3*A,np.array([int(z*den) for z in v],object),3*den)>0
    rng=np.random.default_rng(2929)
    for a in (1,3,8,19):
        n=3*a+1
        A=interval(n,a)
        B=eye(n)+3*A
        U,l=inv(B)
        for _ in range(6):
            v=U@np.array([10000+int(i) for i in rng.integers(0,8,n)],object)
            d=10000*l
            assert min(v)>0
            M=continuous(B,v,d,rng)
            b=(3*sum(v)-2*d)*v-M.sum(0)
            D=B@v-d
            eta=(B*np.outer(v,v)-M).sum(0)
            for i in range(n):
                j=(i+a)%n
                assert b[i]==v[i]*(v[i]-v[j]+D[i]+D[j])+eta[i]
                assert 2*b[i]*v[j]+b[j]*v[i]==(3*(sum(v)-d)+D[i]+2*D[j])*v[i]*v[j]+2*eta[i]*v[j]+eta[j]*v[i]
                if b[i]<0: assert -b[i]<=min(b[j],M[i,j])
    print("singleton envelope algebra and interval shipments verified",flush=True)

if __name__=='__main__':
    assert __debug__
    reduced()
    symdense()
    hunt()
    branches()
    orientation_checks()
    modules()
    direct()
    obstruction()
    attacks()
    print('Turn 29 exact verification passed.')

