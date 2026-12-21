"""Turn 37 Track A. Exact offline checks with deterministic adversarial proposals."""

def conditioning37():
    from fractions import Fraction as R
    from itertools import combinations,product
    import numpy as np
    import sympy as sp
    from collections import Counter
    from dag_turn27_trackA_lab import (masks,codes,free,reach,
                                        cone,optimize,rational_ray,safe_cert,gap)
    rows = (64,65,779,275,35,7,128,828,19)
    def ray(g,L,E,strict):
        p=optimize(g,L,E)
        if not p.success:
            assert safe_cert(L,E)
            return None
        w=rational_ray(L,E,np.r_[1,p.x])
        assert w[0]>0 and min(L@w)>=0 and not any(E@w)
        if not strict or g["d"][0]@w>0:return w
        assert safe_cert(L,E,g["d"][0])
        return None
    def partner(A):
        n=len(A)
        U=(sp.eye(n)+3*sp.Matrix(A)).inv()
        return U.T*(sp.eye(n)+3*sp.Matrix(gap(A)))*U
    def crossing(T,C):
        for u,v,w in combinations(C,3):
            for i,j,k in ((u,v,w),(v,u,w),(u,w,v)):
                a,b,c=T[i,j],T[j,k],-T[i,k]
                x,y,z=T[i,i],T[j,j],T[k,k]
                if min(a,b,c,x,y,z)<=0: continue
                A,B,H,G=a*a/(x*y),b*b/(y*z),c*c/(x*z),a*b*c/(x*y*z)
                if A+B+H+2*G>=1:continue
                V=A+B+G
                W=A*B+H+2*G
                assert V<1
                if W>(1-V)**2:yield (i,j,k),V,W
    C=[2,3,4,5,8,9]
    def cloned():
        for b in (275,283):
            H=masks(rows+(b,64))
            H[1,0]=0
            H[C,10]=1
            for values in product(range(3),repeat=3):
                G=H.copy()
                for v,(i,j) in zip(values,[(1,0),(10,0),(10,1)]):
                    if v==1:G[i,j]=1
                    if v==2:G[j,i]=1
                if not free(G,3):continue
                yield G
                for i,j in product(C,(0,1,10)):
                    A=G.copy()
                    A[i,j]=0
                    yield A
    cnt=Counter()
    seen=set()
    # Check the uncapped one-round identity by its complete row of coefficients.
    e,T,D,Rr,U,X,W,P,Q,V=np.eye(10,dtype=np.int64)
    assert np.array_equal(324*(W+P+Q+V-e),
        99*(T+3*Rr-e)+63*(Rr+3*U-e)+123*(U+3*X-e)+39*(X+3*(T+D)-e)
        +84*(V+3*Q-X-3*Rr)+80*(3*V-D-3*U)-108*(Rr+3*X-P-3*W)
        -72*(U+3*(T+D)-Q-3*P)+179*D)
    assert np.array_equal(324*(W+P+Q+V)-328*e,
        48*(T+6*Rr-2*e)+68*(Rr+3*U-e)+108*(U+3*X-e)+56*(X+3*(T+D)-e)
        +21*(4*V+12*Q-3*X-12*Rr)+80*(3*V-D-3*U)-108*(Rr+3*X-P-3*W)
        -72*(U+3*(T+D)-Q-3*P)+4*Rr+7*X+128*D)
    def template(A,d,H):
        # d,H,r,u,C in the text. The core mass is uniform on 2,8,4,5.
        B=np.eye(len(A),dtype=np.int64)+3*A
        eta=np.array([int(i in (2,8,4,5)) for i in range(len(A))])
        beta=np.array([int(i in (2,9,4,5)) for i in range(len(A))])
        assert eta.sum()==beta.sum()==4 and max((B@beta)[C])<=4 and max((B.T@eta)[C])<=4
        assert min(((np.eye(len(A),dtype=np.int64)+3*gap(A))@beta)[C])>=3
        if len(H)==2:assert not A[np.ix_(H,H)].any()
        assert min(A[np.ix_(H,H)].sum(1))==0
        D=A.copy()
        D[np.ix_(H,H)]=0
        D[np.ix_(C,C)]=0
        D[np.ix_(C,[d]+H)]=0
        G=np.zeros_like(A)
        G[d,H]=G[[d]+H,6]=G[6,7]=G[7,C]=1
        assert np.array_equal(D,G) and free(A,3)
        g,L,E=cone(A,3,'Q')
        assert safe_cert(L,np.vstack([E,g['s'][d]]))
        assert safe_cert(L,np.vstack([E,g['y'][d]]),g['d'][0])
    for b in (275,283):
        template(masks(rows+(b,)),1,[0])
    example=(64,64,1803,1299,1059,1031,128,828,1043,1299,67)
    template(masks(example),10,[0,1])
    # All 25 legal oriented interiors, 19 exterior patterns and two bases.
    # Reconstruct positive columns or certify the alternative on every test.
    for A in cloned():
        assert free(A,3) and reach(A,11).all()
        assert codes(A) not in seen
        seen.add(codes(A))
        cnt['legal']+=1
        g,L,E=cone(A,3,'Q')
        F=np.vstack([E,g['s'][1]])
        z=ray(g,L,F,True)
        if z is None:
            # Include restorations occurring only on the weak boundary.
            if ray(g,L,F,False) is not None:
                cnt['weak only']+=1
                assert ray(g,L,E,True) is None
            elif not safe_cert(L,np.vstack([E,g['y'][1]]),g['d'][0]):
                from dag_turn27_trackA_lab import closure
                rounds,terminal=closure(A,3,'Q')
                assert terminal is None and len(rounds)<=1
            continue
        cnt['restored']+=1
        d=g['d'][0]
        # An individual forced price already rules out strictness globally.
        assert any(safe_cert(L,np.vstack([E,g['s'][v]])) and
                   safe_cert(L,np.vstack([E,g['y'][v]]),d) for v in (0,10))
        cnt['one pivot']+=1
        T=partner(A)
        over=False
        for J in ([],[3],[9],[3,9]):
            M=T-T[:,J]*T[J,J].inv()*T[J,:] if J else T
            if sum(M)<=1:continue
            X=np.vstack([F,g['y'][J]])
            if ray(g,L,X,True) is None:continue
            V=list(crossing(M,[v for v in range(11) if v not in J and v!=1]))
            if not V:continue
            over=True
            cnt['charts']+=1
            flex={}
            for R0,u,w in V:
                for j,k in product(R0,'sy'):
                    if (j,k) not in flex:
                        flex[j,k]=ray(g,L,np.vstack([X,g[k][j]]),True) is not None
                a=sum(flex[j,k] for j,k in product(R0,'sy'))
                cnt['faces',a]+=1
                if codes(A)==example and J==[3] and R0==(4,6,8):
                    assert sum(M)==R(251197016,180033881)
                    assert M[list(R0),list(R0)].det()==R(533246,180033881)
                    assert u==R(4694797851228429343595847,15174016962547232501581025)
                    assert w==R(105034519255668158358554933895876,148462232959171984209121212236425)
                    assert a==5 and (R(115,100)-u)**2<w<(R(116,100)-u)**2
                    assert safe_cert(L,np.vstack([E,g['y'][10]]))
                    fixed=np.array([628650969,80716245,80716245,35648879,6850680,
                          32132913,37406862,182644908,148668687,47954760,0,0,
                          7637130,7637130,21257078,0,42675438,18496836,143962635,
                          201078252,0,13701360,157613925],dtype=object)
                    assert min(L@fixed)>=0 and not any(X@fixed) and d@fixed>0
                    cnt['example']+=1
                    print('Restored example, strict (threshold, inputs, prices)',
                          list(ray(g,L,X,True)),flush=True)
                B=np.vstack([X]+[g['s'][v] for v in range(11) if v not in J and v not in R0])
                if ray(g,L,B,True) is not None:
                    cnt['residual']+=1
        cnt['crossing graphs']+=int(over)
    assert cnt==Counter({'legal':950,'restored':42,'weak only':18,'one pivot':42,'charts':79,
        'crossing graphs':40, ('faces',2):12,('faces',3):36,('faces',4):61,
        ('faces',5):18,'example':1})
    print('Conditioning surgery',cnt,flush=True)


import sympy as sp
import numpy as np
from itertools import combinations
from dag_turn27_trackA_lab import masks, codes, free, reach, lp, rational_ray
from fractions import Fraction as Rat

def data(A,q):
    n=len(A)
    B=sp.eye(n)+q*sp.Matrix(A)
    e=sp.ones(n,1)
    L=(q*e*e.T-B-B.T)/(q-2)
    return e,B,L

def joint_dual(B,L,q,S):
    # Matrix of q times the strict rows evaluated on (r,y), qx=r+y.
    n=B.rows
    k,h=q-1,q-2
    I=sp.eye(n)
    X=I.row_join(I)
    Y=sp.zeros(n).row_join(I)
    U=B*X-q*sp.ones(n)*Y
    V=h*(q*B.T*Y-L*X)
    F=V-U
    for i in S:
        F[i,:]+=k*(X-q*Y)[i,:]
    M=U.col_join(F).col_join((V-k*Y)[list(S),:])
    assert all(v.is_Integer for v in M)
    G=np.array(M.tolist(),dtype=np.int64)
    m=len(G)
    prop=lp(np.zeros(m),G.T,np.zeros(2*n),np.ones((1,m)),[1])
    assert prop.success
    P=np.vstack([np.eye(m,dtype=np.int64),-G.T])
    E=np.array([[-1]+[1]*m],dtype=np.int64)
    v=rational_ray(np.column_stack([np.zeros(len(P),dtype=np.int64),P]),E,np.r_[1,prop.x])
    w=sp.Matrix(list(v[1:]))
    assert min(w)>=0 and sum(w)>0 and max(M.T*w)<=0
    a,b=w[:n,:],w[n:2*n,:]
    c,bb=sp.zeros(n,1),sp.zeros(n,1)
    for j,i in enumerate(S):
        c[i]=w[2*n+j]
        bb[i]=b[i]
    cx=B.T*(a-b)-h*L*(b+c)+k*bb
    cy=sum(b-a)*sp.ones(n,1)+h*B*(b+c)-k*bb-sp.Rational(k,q)*c
    assert cx.col_join(cx+q*cy)==M.T*w
    return list(w)

def check_lifts():
    # A single slack with Z>1. B is rational, not a graph matrix.
    e=sp.ones(2,1)
    z=sp.Matrix([25,76])/100
    mu=sp.Matrix([7,0])/10
    t=((3*sum(z)+1)*(sum(z)-1)+1-sum(mu))/(2*z[1])
    b=(1-z[0])/z[1]
    c=(3*sum(z)-1-z[0]-mu[0])/z[1]
    d=(1+t-c*z[0])/z[1]
    B=sp.Matrix([[1,b],[c,d]])
    L=3*e*e.T-B-B.T
    x=sp.Matrix([8,13])/20
    y=sp.Matrix([13,12])/25
    w=B.T*y-L*x
    sig=B*x-e
    Rev=3*(w-sig)/2
    assert min(L)>0 and B*z==e+sp.Matrix([0,t]) and sum(z)>1 and t>0
    assert B.T*mu==L*z and 3*z[0]<1 and z.dot(L*z)==sum(mu)<1
    assert min(sig)>0 and min(Rev)>0 and min(3*x-y)>0 and sum(y)==1
    assert Rev[1]+3*(x[1]-y[1])>0 and 3*w[1]>2*y[1]
    T=B.inv().T*L*B.inv()
    assert T[1,1]>0 and sum(T)>1
    print("Algebraic singleton",B,"m0",sum(T),"reverse",list(Rev))
    # Strict separation with a directed triangle. This control is deliberately illegal.
    A=np.zeros((6,6),dtype=np.int64)
    for i in range(3):
        A[i,3+i]=A[3+i,3+(i+1)%3]=1
        for j in range(3):
            if i!=j:A[3+j,i]=1
    assert not free(A,3) and not (A*A.T).any()
    e,B,L=data(A,3)
    def pair(a,b,d):
        return sp.Matrix([a]*3+[b]*3)/d
    z,mu=pair(1,21,64),pair(7,0,64)
    assert B*z==pair(64,90,64) and B.T*mu==L*z==pair(7,21,64)
    assert sum(z)==sp.Rational(66,64) and z.dot(L*z)==sum(mu)==sp.Rational(21,64)
    assert 3*sum(z[:3])==sp.Rational(9,64)<1
    x,y=pair(1,20,60),pair(1,19,60)
    sig=B*x-e
    w=B.T*y-L*x
    R=3*(w-sig)/2
    assert min(3*x-y)>=0 and sum(y)==1
    assert sig==pair(1,26,60) and R==pair(107,33,40)
    assert min(R+3*(x-y))>0 and min(3*w-2*y)>0
    t,p=y,(3*x-y)/2
    assert B*(t+2*p)-3*sum(t)*e==3*sig
    assert B.T*(p+2*t)-3*sum(p)*e==R
    print("Nonlegal separation",codes(A),"Q",sum(mu))
    # The two legal stationary controls have m>1. Check (2),(3) directly
    # at r=z, beta=1 and (8) by a reconstructed nonnegative dual.
    for q,i,rows in [
        (3,2,(14,60,120,112,448,448,896,513,513,3)),
        (4,7,(28,28,56,112,480,960,1920,3840,3584,7168,30720,61440,57347,32775,32775,15))]:
        A=masks(rows)
        assert free(A,q)
        e,B,L=data(A,q)
        U=B.inv()
        T=U.T*L*U
        t=-sum(T[i,:])/T[i,i]
        s=t*sp.eye(len(A))[:,i]
        z=U*(e+s)
        mu=U.T*L*z
        m=sum(mu)
        assert min(z)>0 and min(mu)==mu[i]==0 and m==z.dot(L*z)>1
        assert t>0 and T[i,i]>0 and B*z==e+s and B.T*mu==L*z
        v=z+(q-2)*mu
        gamma=q*sum(z)-1
        assert B.T*v==gamma*e-s and L*v==q*m*e-B*mu
        assert v.dot(L*v)==m*(1+q*(q-2)*m)==m*gamma**2-2*q*m*z[i]*t
        J=list(map(int,np.flatnonzero(A[:,i])))
        for support in [J]+[[j] for j in J]:
            rho=sp.Matrix([int(j in support) for j in range(len(A))])/len(support)
            u=v+t*rho/q
            assert min(B.T*u-gamma*e)>=0
            rhs=m*(1-q*z[i])+t*rho.dot(L*rho)/(2*q*q)-rho.dot(B*mu)/q
            assert u.dot(L*u)-m*gamma**2==2*t*rhs
        assert max((B*z)[j] for j in range(len(A)) if j!=i)-z.dot(L*z)==1-m<0
        assert 2*t*z[i]==(q*sum(z)+q-2)*(sum(z)-1)+(q-2)*(1-m)
        dual=joint_dual(B,L,q,[i])
        print("Legal control",q,"m",m,"joint dual",dual)
        # Replay the scalar threshold expansion at signed thresholds and
        # nonconstant r; this identity does not require the deficit sign.
        for r in (z,e,mu,sp.Matrix(range(len(A)))):
            for beta in (-1,0,1,max(B*r),sp.Rational(5,4)):
                d=(1-m)*beta
                d2=beta-r.dot(L*z)
                for j,b in enumerate(B*r):
                    if j==i:continue
                    d+=mu[j]*max(beta-b,0)+(q*z[j]-mu[j])*max(b-beta,0)
                    d2+=q*z[j]*max(b-beta,0)
                assert d==d2
        star_checks(A,q,z,i,t)
    # Local cell inequalities, both sides of the reciprocal transition.
    for q in (3,4,5,11,31):
        k=q-1
        for T in (Rat(0),Rat(1,10),Rat(9,10)):
            P=Rat(1)
            D=k*(P-T)
            u,v=T+k*P,P+k*T
            for frac in (Rat(0),Rat(1,2*q+1),Rat(1,q+1),Rat(1,2),Rat(99,100)):
                g=frac*D
                f=k*(g+T)+Rat(1,1000)
                if frac<Rat(1,q+1):
                    N=1
                    while D/N>=f:N+=q
                    assert g<D/N<f
                else:
                    r=((v+g)/q+min(P,f/k))/2
                    assert 0<r<P and q*(u-k*r)>u-f and q*r>v+g
                    N=1
                    while True:
                        a=(u-k*r)*(1-Rat(1,N))+q*T/N
                        b=q*r+(v-r)*(1-Rat(1,N))+q*(P-r)/N
                        if a>u-f and b>v+g:break
                        N+=q
                        assert N<1000000
    print("Lift and cell checks passed",flush=True)


def star_checks(A,q,z,i,t):
    n=len(A)
    h=q-2
    e,B,L=data(A,q)
    v=B.inv()[:,i]
    C=v.dot(L*v)
    H=[j for j in range(n) if j!=i]
    O=set(map(int,np.flatnonzero(A[i])))
    I=set(map(int,np.flatnonzero(A[:,i])))
    R=reach(A[np.ix_(H,H)],h)
    def mass(y,D):
        return sum(y[j] for j in D)
    for l in range(1,len(O)+1):
        for Q in combinations(sorted(O),l):
            P=set(Q)
            E=set(H)-I-{j for j in H if any(R[H.index(a),H.index(j)] for a in O-P)}
            A1=A.copy()
            for j in P:A1[i,j]=0
            for j in E:A1[j,i]=1
            assert free(A1,q)
            _,B1,L1=data(A1,q)
            for r in (-t,0,t,2*t):
                y=z+r*v
                s=B1*y-e
                assert s[i]==t+r-q*mass(y,P)
                assert all(s[j]==q*y[i]*int(j in E) for j in H)
                assert y.dot(L1*y)-z.dot(L*z)==C*r*r+2*q*y[i]*(mass(y,P)-mass(y,E))/h

def branch_checks():
    for q,n in [(3,12),(4,16),(5,21),(9,36)]:
        I=sp.eye(n)
        o=sp.ones(n,1)
        J=o*o.T
        k,h=q-1,q-2
        alpha=sp.Rational(k,h)
        u=o/n
        w=I[:,0]-I[:,1]
        th=sp.Rational(1,4*q)
        eta=sp.Rational(k,q)
        t=16*q**4*n*n
        delta=eta*w/n
        a,b=u+delta,u-delta
        G=I-J/n-(1-th)*w*w.T/2
        W=I-J/n+(1/th-1)*w*w.T/2
        d=sp.Rational(1,t)+delta.dot(G*delta)
        H=t*a*b.T-W
        K=d*J+(G*delta)*o.T-o*(G*delta).T-G
        assert K*H==I and min(H)>0 and min(K+J)>0
        assert max(K.diagonal())<0 and min(h*(J-I)-K-K.T)>=0
        x=H.T*(I[:,0]-k*I[:,1])
        z=H*(I[:,1]-k*I[:,0])
        assert min(x)>0 and min(z)>0 and sum(x)==sum(z)==sp.Rational(t,n)
        assert K.T*x+k*K*z==-q*h*I[:,0] and k*K.T*x+K*z==-q*h*I[:,1]
        M=I-J/(n-1)-alpha*(H+H.T)
        assert o.dot(M*o)<0 and d*n*n*max(W.diagonal())<=1-sp.Rational(3,4*q)
        assert 2*alpha*sp.Rational(3,4*q)>4*n*d/(n-1)
        ell=th/(th+2*alpha)
        p,r=u+ell*delta,u-ell*delta
        assert min(k*p-r)>0 and min(k*r-p)>0
        assert K*p+alpha*(r-p)==K.T*r+alpha*(p-r)==(d-ell*delta.dot(G*delta))*o
        assert min(K*p+alpha*(r-p))>0
        Minv=M.inv()
        for H0,K0 in ((H,K),(H.T,K.T)):
            T=-H0*Minv*H0.T
            assert min(T)>0 and (K0.T*M*K0)*T==-I
            R=(K0.T*M*K0)[1:,1:]
            for l in range(1,n):assert R[:l,:l].det(method="domain-ge")>0
            p=H0*o/(t+1)
            lam=H0.T*o/(t+1)
            assert (K0+J)*p==o and sum(p)==sp.Rational(t,t+1)
            for c in [I[:,i] for i in range(n)]+[a-I[:,0]*a[0],b-I[:,1]*b[1]]:
                v=H0*c
                nu=min(v[j]/p[j] for j in range(n))
                z=v-nu*p
                b0=sum(v)-nu
                assert min(z)==0 and b0>=0 and (K0+J)*z==b0*o+c
                loss=z.dot(z)-sum(max(0,r)**2 for r in z-c)
                lhs=2*nu*(p+k*lam).dot(c)-(q*sum(p)+h)*nu**2/(t+1)
                assert lhs>=2*c.dot(v)+h*loss
        print("Inverse comparison model checked",q,n,flush=True)


def local_checks():
    # Independently check (14) by two integer matrix inequalities, with
    # a common denominator for both weight columns.
    def certify(A,q,R,D,den=1):
        n=len(A)
        F=1-np.eye(n,dtype=np.int64)-A-A.T
        r=np.zeros(n,dtype=np.int64)
        b=r.copy()
        if den==1:
            r[R]=1
            b[D]=1
        else:
            r[R]=q
            b[D]=den-1
        assert free(A,q) and r.sum()==den*q
        assert min(F@b-(q-2)*A.T@r)>=0 and max(r+q*A@b)<=q*den
    for q in (3,4,5,6,11):
        for left,right in [([q],[q]),([q+2,q,q+1],[q,q+3])]:
            paths=[[],[]]
            arcs=[(1,0),(2,0)]
            n=3
            for k,lengths in enumerate((left,right)):
                for d in lengths:
                    v=[k]+list(range(n,n+d-1))+[k+1]
                    paths[k].append(v)
                    n+=d-1
                    arcs.extend(zip(v,v[1:]))
                    arcs.extend([(2,j) if k==0 else (j,0) for j in v[1:-1]])
            A=np.zeros((n,n),dtype=np.int64)
            for i,j in arcs:A[i,j]=1
            assert reach(A,n).all() and free(A,q)
            for i in range(n):
                O=np.flatnonzero(A[i])
                G=A[np.ix_(O,O)]
                assert not (G & reach(G,len(G)).T).any()
            for v in paths[0]:
                for w in paths[1]:
                    certify(A,q,v[:q],w[2:q])
                H=[i for i in range(n) if i!=2]
                C=[H.index(j) for j in v]
                certify(A[np.ix_(H,H)],q,C,C,len(C))
            for w in paths[1]:
                H=list(range(1,n))
                C=[H.index(j) for j in w+[paths[0][0][-2]]]
                certify(A[np.ix_(H,H)],q,C,C,len(C))
            if len(left)==1 and q>=5:
                F=1-np.eye(n,dtype=np.int64)-A-A.T
                allowed=[j for j in range(n) if not max(A[j]*(1-F[2]))]
                assert allowed==[paths[0][0][-2]] and A[allowed[0],1]
                assert q*(q-2)>8
    # Two opposite color classes, cyclic parents, no external source.
    A=np.zeros((11,11),dtype=np.int64)
    for j in range(4):
        A[j,(j+1)%4]=A[4+j,4+(j+1)%4]=1
        A[4+j,8]=A[8,j]=1
        A[4+j,j]=A[4+j,(j+2)%4]=1
        A[j,9+j%2]=A[9+(1-j%2),4+j]=1
    assert free(A,3) and reach(A,11).all()
    assert max(sum((A[i,j]+A[j,i]) for i,j in combinations(C,2))
               for C in combinations(range(11),4))<6
    assert max((1-np.eye(11,dtype=np.int64)-A-A.T)[:,:4].sum(1))==2
    for j in (0,1):
        R=[4+(1-j),6+(1-j)]
        P=[j,j+2,9+(1-j)]
        assert not (A+A.T)[np.ix_(R,P)].any()
        assert all(A[9+j,r] for r in R)
        assert set(np.flatnonzero(A[:,9+j]))==set(P[:2])
    x=np.array([1]*4+[0]*4+[2,0,0])
    z=np.array([0]*4+[1]*4+[2,0,0])
    assert max(x+A.T@x+2*A@z)<=sum(x)
    assert max(z+A@z+2*A.T@x)<=sum(z)
    for l,a,expected in [(4,Rat(1),[Rat(3,4),Rat(5,8),Rat(1,2)]),
                         (5,Rat(4,5),[Rat(11,12),Rat(19,24),Rat(2,3)]),
                         (5,Rat(6,5),[Rat(25,36),Rat(11,18),Rat(19,36),Rat(4,9)])]:
        e=(2-Rat(2,l))/3
        d=(1-Rat(4,l))/3+a/2
        assert 2*e+a/2<=1+d and Rat(2,l)+2*d<=e+a
        for b,r in enumerate(expected):
            assert r==min((1+d-Rat(b,l))/(2*a),1+(e-Rat(2*b,l))/a)
    print("Path and cycle certificates checked",codes(A),flush=True)

def surgery_identities():
    # Replay the duplicate surgery unconditionally on all inclusions in
    # chosen templates. Exact score and cost differences also work for
    # nonstationary inputs. No below-one global minimizer is assumed.
    total=0
    for q in (3,4,6):
        for n in (q+2,2*q+1):
            A=np.triu(np.ones((n,n),dtype=np.int64),1)
            z=sp.Matrix([1+(7*j+3)%9 for j in range(n)])/11
            e,B,L=data(A,q)
            s=B*z-e
            for a in range(n):
                for j in range(a):
                    I,J=map(lambda u:set(np.flatnonzero(A[:,u])),(a,j))
                    assert J<=I
                    D=sum(z[v] for v in I-J-{j})
                    G=A.copy()
                    G[j]=A[a]
                    G[:,j]=A[:,a]
                    G[j,j]=G[a,j]=0
                    G[j,a]=1
                    assert free(G,q)
                    _,B1,L1=data(G,q)
                    x,w=z[a],z[j]
                    d=z.dot(L1*z)-z.dot(L*z)
                    assert d==2*w*(s[j]-s[a]-(q-1)*x-w-q*D)/(q-2)
                    y=z.copy()
                    if w>x:y[j]=y[a]=(x+w)/2
                    assert 2*(z.dot(L1*z)-y.dot(L1*y))==max(0,w-x)**2
                    assert (B1*y)[a]>=(B*z)[a] and (B1*y)[j]>=(B*z)[a]
                    assert all((B1*y)[l]>=(B*z)[l] for l in range(n) if l!=j)
                    total+=1
    print("Duplicate identities",total,flush=True)

if __name__=="__main__":
    check_lifts()
    branch_checks()
    local_checks()
    surgery_identities()
    conditioning37()
    print("All Turn 37 checks passed.",flush=True)

