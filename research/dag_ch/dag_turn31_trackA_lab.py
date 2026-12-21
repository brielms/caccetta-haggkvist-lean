"""Turn 31 Track A. Offline discovery and exact replay.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn31_trackA_lab.py
"""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations, product
import numpy as np
from dag_controls import controls, masks, lex, interval, circulant
from dag_turn14_trackA_lab import free, reach, gap, prime, saturate
from dag_turn30_trackA_lab import ship_qp, ship_segment


def first31():
    for q in (5,6):
        n=8*q+1
        for k in (1, 5, n-1):
            A=np.triu(np.ones((n,n),dtype=int),1)-np.triu(np.ones((n,n),dtype=int),k+1)
            assert free(A,q)
            z=np.array([1+((17*i+31)**2%37) for i in range(n)])
            f,d,g=ship_qp(A,q,z,reach(A,q-2))
            assert f>=0
            print("path width",q,k,"order",n,"exact normalized margin",R(f,int(sum(z))**4),flush=True)


from dag_turn23_trackA_lab import lp
from dag_turn20_trackA_lab import badrows


def edge_matrix31(A,q=3,radius=1):
    i,j=np.where(reach(A,radius))
    F=q*gap(A)[np.ix_(i,i)]
    D=q*(q-2)*A[np.ix_(j,i)]
    N=(q-2)*(j[:,None]!=j[None,:]).astype(int)
    return i,j,F,-(D+D.T),N


def dual31(data,left,right,degree=1,pivot=None,drop=None):
    """Verify an interval of K(b) by a polynomial vector, in homogeneous coordinates."""
    from math import lcm
    from scipy.linalg import qr
    from sympy import Matrix
    i,j,F,L,N=data
    n=len(i)
    p=lcm(left.denominator,right.denominator)
    l,r=int(left*p),int(right*p)
    coeff=[p*p*F+p*l*L+l*l*N,2*p*p*F+p*(l+r)*L+2*l*r*N,p*p*F+p*r*L+r*r*N]
    if drop is not None:
        coeff=[np.delete(x,drop,0) for x in coeff]
    zero=np.zeros_like(coeff[0])
    M=np.block([[coeff[t-k] if 0<=t-k<=2 else zero
                 for k in range(degree+1)] for t in range(degree+3)])
    Q=np.kron(np.eye(degree+1,dtype=int),np.ones((1,n),int))
    lb=np.zeros(n)
    if pivot is not None:
        lb[pivot]=-np.inf
    bounds=list(zip(np.tile(lb,degree+1),[None]*Q.shape[1]))
    G=np.vstack([M,Q])
    rhs=np.r_[np.zeros(len(M),int),np.ones(len(Q),int)]
    ans=lp(np.ones(G.shape[1]),-G,-rhs,bounds=bounds)
    if not ans.success:
        return False
    idx=np.flatnonzero(abs(ans.x)>1.e-9)
    B=G[:,idx]
    def valid(w):
        return (all(x>=0 or k%n==pivot for k,x in zip(idx,w)) and
                min(B[:-len(Q)]@w)>=0 and min(B[-len(Q):]@w)>0)
    fr=[R(float(v)).limit_denominator(10**6) for v in ans.x[idx]]
    den=lcm(*(a.denominator for a in fr))
    w=np.array([int(a*den) for a in fr],object)
    if not valid(w):
        tight=np.flatnonzero(abs(B@ans.x[idx]-rhs)<1.e-7)
        piv=qr(B[tight].T,pivoting=True,mode='economic')[2][:len(idx)]
        rows=tight[piv]
        sol,d=Matrix(B[rows]).to_DM().solve_den(Matrix(rhs[rows]).to_DM())
        w=np.array([int(a)*(1 if d>0 else -1) for a in sol.to_Matrix()],object)
    assert valid(w)
    return True


def poly_cover31(A,q=3,radius=1):
    data=edge_matrix31(A,q,radius)
    i,j=data[:2]
    act=[k for k in range(len(i)) if i[k]==j[k] and A[i[k]].sum()
         and (A[i[k]]*(A@A.T==0)[i[k]]).sum()==0]
    kind=Counter()
    def close(l,r,depth=0):
        def dual(**kw):
            return dual31(data,l,r,**kw)
        if dual():
            kind['direct']+=1
            return True
        if r-l<=1:
            for e in act:
                if dual(drop=e) and dual(pivot=e):
                    kind['single']+=1
                    return True
            if r-l<=R(1,2):
                killed=[e for e in range(len(i)) if dual(pivot=e)]
                if killed and dual(drop=killed):
                    kind['batch']+=1
                    return True
        if depth==5:
            return False
        return close(l,(l+r)/2,depth+1) and close((l+r)/2,r,depth+1)
    assert close(R(0),R(1)) and close(R(1),R(q))
    return kind


def canon31(H):
    """Isomorphic keys literally are equal labeled matrices after a permutation."""
    n=len(H)
    ids=list(range(n))
    def refine(col):
        while True:
            f=[(col[j],tuple(sorted(col[i] for i in np.flatnonzero(H[j]))),
                tuple(sorted(col[i] for i in np.flatnonzero(H[:,j])))) for j in ids]
            labels={t:k for k,t in enumerate(sorted(set(f)))}
            w=tuple(labels[t] for t in f)
            if w==col:
                break
            col=w
        if len(set(w))==n:
            J=list(np.argsort(w))
            return H[np.ix_(J,J)].tobytes()
        v=next(a for a in sorted(set(w)) if w.count(a)>1)
        return min(refine(tuple(n if i==j else w[i] for i in ids))
                   for j in ids if w[j]==v)
    return refine((0,)*n)


def mirror31():
    A=controls()[7][2]
    assert np.array_equal(A,masks((1638,7612,4440,12320,8320,6480,4752,10504,13312,6554,6232,12292,8208,1)))
    assert len(A)==14 and free(A,3)
    out={}
    for bits in range(1,1<<len(A)):
        if bits.bit_count()<5:
            continue
        J=[i for i in range(len(A)) if bits>>i&1]
        H=A[np.ix_(J,J)]
        if not badrows(H) or not prime(H):
            continue
        key=canon31(H)
        if key not in out:
            out[key]=[H,0]
        out[key][1]+=1
    print('Mirror14 prime supports with a bad row:',sum(v for H,v in out.values()),
          'canonical matrices',len(out),flush=True)
    assert (sum(v for H,v in out.values()),len(out))==(1819,481)
    stats=Counter()
    for H,v in out.values():
        stats.update(poly_cover31(H))
    print('Mirror14 Bernstein intervals',stats,flush=True)
    assert stats==Counter(direct=944,single=18,batch=2)

def covers31():
    """Singleton KKT, true probability duals, deletion endpoints and tight search."""
    import numpy as np
    import sympy as sp
    from fractions import Fraction as Fr
    from collections import Counter
    from itertools import combinations
    from dag_controls import interval, lex, masks
    from dag_turn14_trackA_lab import free, saturated, saturate, reach, prime, gap
    from dag_turn23_trackA_lab import lp

    def price(B, i, sign):
        n = len(B)
        c = np.eye(n,dtype=int)[i]*sign
        r = lp(c,B,np.ones(n),np.ones((1,n)),[1])
        assert r.success
        w = np.array([Fr(float(x)).limit_denominator(10**6) for x in r.x], object)
        p = np.array([Fr(float(-x)).limit_denominator(10**6)
                      for x in r.ineqlin.marginals], object)
        assert min(w)>=0 and sum(w)==1 and max(B@w)<=1
        assert min(p)>=0 and min(B.T@p+c)-sum(p)==c@w
        return sp.Rational(w[i].numerator,w[i].denominator)

    def check(A,q,i,signed):
        n,h=len(A),q-2
        assert free(A,q) and reach(A,n-1).all()
        B=sp.eye(n)+q*sp.Matrix(A)
        U,e=B.inv(),sp.ones(n,1)
        L=(q*e*e.T-B-B.T)/h
        T=U.T*L*U
        v,p=T*e,U*e
        C=T[i,i]
        t=-v[i]/C
        z,mu=p+t*U[:,i],v+t*T[:,i]
        m,m0,Z,X=sum(mu),sum(v),sum(z),z[i]
        delta=1-m
        P,lam=sum(p),sum(U[:,i])
        I=[j for j in range(n) if j!=i]
        V=B.extract(I,I).inv()
        PH=sum(V)
        diag=U[i,i]
        G=q*Z-1
        D=Z-1
        b=(B.extract([i],I)*V*sp.ones(n-1,1))[0]-1
        assert C>0 and t>0 and m0>=1 and min(mu[j] for j in I)>0 and mu[i]==0
        assert B*z==e+t*sp.eye(n)[:,i] and L*z==B.T*mu
        assert m0-m==C*t*t and 2*X*t==(q*Z+h)*D+h*delta
        assert P*PH*diag<0 and b*X==G*PH-Z-h*m
        assert h*(C*X**2-delta*diag**2)==diag**2*(PH-1)*(q*PH+h)
        for P0 in (P,PH):
            r=1 if P0==P else diag
            assert h*(C*D**2-delta*lam**2)*(t**2 if P0==P else X**2)==(
                r**2*(P0-1)*((q*P0+h)*D**2-h*delta*(P0+1-2*Z)))
        W=np.array(B,dtype=np.int64)
        lo,hi=price(W,i,1),price(W.T,i,-1)
        assert lo>(q-1)*hi and lo>X/Z
        assert X/Z<(q*Z+h)*hi/(2*Z)
        bad=[j for j in range(n) if C*z[j]**2<delta*U[j,i]**2]
        if signed:
            assert prime(A) and saturated(A,q) and delta>0 and Z<1
            assert z[0]<0 and X<0 and 0 in bad and PH==1
            S=18963*(T-T[:,i]*T[i,:]/C+mu*mu.T/delta)
            K=sp.zeros(n)
            K[1,1],K[3,3],K[7,7]=1315,7237,5095
            K[1,3]=K[3,1]=-134
            K[1,7]=K[7,1]=-1205
            assert min(S-K)>=0 and S[i,:]==sp.zeros(1,n)
            assert all(K.extract([1,3,7][:j],[1,3,7][:j]).det()>0 for j in (1,2,3))
            assert C*z[0]**2-delta*U[0,i]**2==-sp.Rational(4601,64009)
        else:
            assert not saturated(A,q) and min(z)>0 and Z>1 and m>1 and not bad
            for j in I:
                r=sp.symbols('r')
                y=z+r*U[:,i]
                Y=y-y[j]*sp.eye(n)[:,j]
                assert sp.expand(Y.dot(L*Y)-m-C*r*r+2*y[j]*(L*y)[j]-y[j]**2)==0
            assert 2*X/(q*Z+h)=={3:sp.Rational(1317,118241),
                4:sp.Rational(126284,26575245),5:sp.Rational(8949065,4035033347)}[q]
        print('cover suite',q,n,'lo X/Z reverse floor hi m Z bad',lo,X/Z,2*X/(q*Z+h),hi,m,Z,bad,flush=True)

    for q in (3,4,5):
        check(lex(interval(q+1),[masks((2,0))]+[interval(1)]*(q-1)+[masks((0,0))]),q,0,False)
    check(masks((6,12,24,48,224,129,163,3)),3,6,True)

    def tree(A,q):
        # Contract a proper module if one exists. At a prime
        # node certify regular tightness and the actual expansion bound.
        n=len(A)
        if n==1:
            return True
        for i,j in combinations(range(n),2):
            J={i,j}
            todo=[j]
            while todo and len(J)<n:
                k=todo.pop()
                M=np.flatnonzero((A[i]!=A[k])|(A[:,i]!=A[:,k]))
                for m in M:
                    if int(m) not in J:
                        J.add(int(m))
                        todo.append(int(m))
            if len(J)<n:
                C=sorted(J)
                K=[i]+sorted(set(range(n))-J)
                return tree(A[np.ix_(C,C)],q) and tree(A[np.ix_(K,K)],q)
        d=(n-1)//q
        if q*d+1!=n or not all((A.sum(j)==d).all() for j in (0,1)):
            return False
        Y=[sum(1<<int(j) for j in np.flatnonzero(r)) | (1<<i) for i,r in enumerate(A)]
        W=[0]*(1<<n)
        for v in range(1,1<<n):
            k=v&-v
            W[v]=W[v-k]|Y[k.bit_length()-1]
            if W[v]!=(1<<n)-1 and W[v].bit_count()<v.bit_count()+d:
                return False
        return True

    def cuts(A,q,p):
        n=len(A)
        Y=[sum(1<<int(j) for j in np.flatnonzero(r)) for r in reach(A,q-2)]
        d=int(sp.ilcm(*[u.q for u in p]))
        a=[int(d*u) for u in p]
        U=[0]*(1<<n)
        W=[0]*(1<<n)
        count=0
        for v in range(1,1<<n):
            k=v&-v
            j=k.bit_length()-1
            U[v]=U[v-k]|Y[j]
            W[v]=W[v-k]+a[j]
        for v in range(1,1<<n):
            t=((1<<n)-1)^U[v]
            if t:
                assert q*W[v]+(q-1)*min(q*W[t],d)<=q*d
                count+=1
        return count

    rng=np.random.default_rng(310405)
    def trials(q):
        for k in range(2,16//q+1):
            n=q*k+1
            if n>16: continue
            H=interval(n,k)
            blocks=[interval(q+1)]+[interval(1)]*(q*(k-1))
            J=lex(interval(q*(k-1)+1,k-1),blocks)
            yield H
            yield J
            for j in range(110):
                if j%4==0: A=interval(n)
                else:
                    A=(J if j%4==1 else H).copy()
                    for _ in range(1+j%3):
                        x,y=map(int,rng.choice(np.argwhere((1-np.eye(n,dtype=int)-A)>0)))
                        A[y,reach(A,q-2)[:,x]]=0
                        A[x,y]=1
                yield saturate(A,q,rng)

    for q in (3,4,5):
        seen=set()
        c=Counter()
        for A in trials(q):
            n=len(A)
            if A.tobytes() in seen or not reach(A,n-1).all(): continue
            assert free(A,q) and saturated(A,q)
            seen.add(A.tobytes())
            c['total']+=1
            # (I+qA)^{-1}1 mod q^8 via the finite geometric series.
            m=q**8
            u=np.ones(n,dtype=np.int64)
            for _ in range(7):
                u=(1-q*(A@u))%m
            if (sum(u)-1)%m or ((u+q*A.T@u-1)%m).any():
                continue
            B=sp.eye(n)+q*sp.Matrix(A)
            U=B.inv()
            e=sp.ones(n,1)
            p=U*e
            if min(p)<=0 or sum(p)!=1 or B.T*p!=e: continue
            c['balanced']+=1
            c['trees']+=int(tree(A,q))
            c['cuts']+=cuts(A,q,p)
            assert B*p==e and U.T*e==p
            # Duplicate derivatives for every backed equality law.
            for j in range(n):
                w=U[:,j]-sp.eye(n)[:,j]
                assert B*w==-q*sp.Matrix(A[:,j]) and sum(w)==p[j]-1
                assert q*sum(p[k] for k in range(n) if A[j,k])+p[j]==1
                assert q*sum(p[k] for k in range(n) if A[k,j])+p[j]==1
        assert tuple(c[key] for key in ('total','balanced','trees','cuts')) == {
            3:(284,8,8,23256),4:(95,4,4,1360),5:(81,4,4,2246)}[q]
        print("tight search q, strong saturated, balanced, trees, maximal cuts",q,
              *(c[key] for key in ('total','balanced','trees','cuts')),flush=True)

    # Verify transitive-duplicate descent and arbitrarily many splits.
    for q in (3,4,5):
        h=q-2
        A=lex(interval(q+1),[interval(q+1)]+[interval(1)]*q)
        n=len(A)
        B=sp.eye(n)+q*sp.Matrix(A)
        U=B.inv()
        p=U*sp.ones(n,1)
        L=sp.eye(n)+sp.Rational(q,h)*sp.Matrix(gap(A))
        T=U.T*L*U
        eps=sp.Symbol('eps')
        for j in (0,n-1):
            D=lex(A,[masks((2,0)) if i==j else interval(1) for i in range(n)])
            u=p+eps*(U[:,j]-sp.eye(n)[:,j])
            y=sp.Matrix(list(u[:j])+[eps]+list(u[j:]))
            s=(sp.eye(n+1)+q*sp.Matrix(D))*y-sp.ones(n+1,1)
            assert free(D,q) and sp.expand(s[j]-eps-(q-1)*u[j])==0
            assert all(sp.expand(s[k])==0 for k in range(n+1) if k!=j)
            L0=sp.eye(n+1)+sp.Rational(q,h)*sp.Matrix(gap(D))
            assert sp.expand(y.dot(L0*y)-1-(T[j,j]-2*U[j,j]+2)*eps**2)==0
    k,X,v=sp.symbols('k X v', positive=True)
    assert sp.cancel(X**2-k*(v/k)**2-(X-v)**2-(2*X*v-(1+1/k)*v*v))==0


def linear31():
    from collections import Counter
    from itertools import product
    import numpy as np
    import sympy as sp
    from dag_turn27_trackA_lab import (cone, optimize, safe_cert, rational_ray,
        prime, reach, free, fixtures, interval, lex, masks)
    from dag_turn14_trackA_lab import saturated

    # The 3x3 SPD barrier. All rows and endpoints are rational.
    S=sp.Matrix([[16,12,-4],[12,16,4],[-4,4,15]])/7
    C=sp.Matrix([-544,-576,-18])/7
    K=10000
    assert all(S[:i,:i].det()>0 for i in (1,2,3))
    star=sp.Matrix([16,24,0])
    assert S*star+C == sp.Matrix([0,0,2])
    def check(w):
        p=sp.Matrix([16,24,2])+sp.Matrix([[4,-3,4],[-3,4,-4],[-4,4,4]])*w/4
        s=sp.Matrix([p[0],p[1],w[2]])
        y=sp.Matrix([w[0],w[1],p[2]])
        D=16*y[0]+24*y[1]-2*s[2]
        assert D == -C.dot(s-star)
        assert y==S*s+C
        Y=1+(1-D)/K**2
        assert min(s)>=0 and min(y)>=0 and max(s)<K and sum(y)/K<Y<1
        return s,y,D
    w=sp.Matrix([7,10,6])
    s,y,D=check(w)
    assert D==340 and s==sp.Matrix([86,91,24])/4 and y==sp.Matrix([7,10,11])
    endpoints=[]
    for i,(a,t,d,e) in enumerate((
          ([7,sp.Rational(47,5),0],320,108032,sp.Rational(768,319)),
          ([6,10,6],48,15552,sp.Rational(768,47)),([7,0,6],2,200,480))):
        a=sp.Matrix(a)
        s1,y1,d1=check(t*a)
        s2,y2,d2=check(t*(w-a)/(t-1))
        assert d1==d and d2==e
        assert s1[i]==y2[i]==0 if i<2 else y1[i]==s2[i]==0
        endpoints.append((i,t,s1,y1,s2,y2))
    # Verify each affine chart and the same three convex certificates in it.
    I=sp.eye(3)
    for mask in product((0,1),repeat=3):
        J=sp.diag(*mask)
        T=I-J+J*S
        M=(J+(I-J)*S)*T.inv()
        c=(I-J)*C-M*J*C
        assert all(c)
        def chart(u,v):
            w=(I-J)*u+J*v
            assert c+M*w==J*u+(I-J)*v
            return w
        for i,t,s1,y1,s2,y2 in endpoints:
            assert t*chart(s,y)==chart(s1,y1)+(t-1)*chart(s2,y2)
    print("SPD false split point: all 8 charts and 6 strict endpoints",flush=True)

    def query(g,L,E):
        """2 = empty normalized cone, 1 = tight only, 0 = strict witness."""
        r=optimize(g,L,E)
        if not r.success:
            assert safe_cert(L,E)
            return 2,None
        x=rational_ray(L,E,np.r_[1,r.x])
        assert x[0]>0 and not any(E@x) and min(L@x)>=0
        if g['d'][0]@x>0:
            return 0,x
        assert safe_cert(L,E,g['d'][0])
        return 1,x

    # Recreate the Turn 30 graph catalog and certify both faces of each
    # initially flexible pair. Every new test uses the original equations.
    A=masks((491570, 491572, 491576, 491569, 1015904, 1016000, 1032576, 1032960, 1048079, 1047583, 1034303, 1036351, 1040447, 1033278, 163855, 327680, 917504, 262144, 524288, 16384))
    small=[masks(c) for c in ((8,9,3,16,4),(28,5,24,48,32,2),(48,52,49,7,96,64,8),(114,116,112,23,96,192,128,8),(226,228,232,225,47,192,384,256,16))]
    def catalog(A,small):
        one=interval(1)
        R=dict(fixtures())['Relax14']
        for B in [A,*small]:
            yield B
            for i,j in zip(*B.nonzero()):
                C=B.copy()
                C[i,j]=0
                yield C
            for i,j in zip(*np.nonzero(~reach(B,2).T&~B.astype(bool))):
                C=B.copy()
                C[i,j]=1
                yield C
        for B in [A,small[0],R]:
            for C in [small[0],R]:
                for r in (1,2):
                    blocks=[B,one,one,one]
                    blocks[r]=C
                    yield lex(interval(4),blocks)
            for i in range(len(B)):
                H=[one]*len(B)
                H[i]=interval(4)
                yield lex(B,H)
    def elim(A):
        sub=(A@(1-A).T).T==0
        sub &= A.astype(bool)
        return np.flatnonzero((sub@A).max(1)<sub.sum(1)).tolist()
    count=Counter()
    seen=set()
    for j,B in enumerate(catalog(A,small)):
        if B.tobytes() in seen or not reach(B,len(B)).all():continue
        seen.add(B.tobytes())
        assert free(B,3)
        g,L,E=cone(B,3,'Q')
        H=elim(B)
        result,x=query(g,L,np.vstack([E,g['y'][H]]))
        if result:continue
        count['survive']+=1
        fixed=[]
        flexible=[]
        for i in range(len(B)):
            if i in H:continue
            for a,b in ('sy','ys'):
                if g[a][i]@x==0:continue
                if query(g,L,np.vstack([E,g[a][i]]))[0]==2:
                    fixed.append((b,i))
                    break
            else:
                flexible.append(i)
        if len(flexible)<2:continue
        count['flex',len(flexible),prime(B)]+=1
        def impose(batch):
            return query(g,L,np.vstack([E]+[g[a][i] for a,i in batch]))
        if j==95:
            assert prime(B) and len(flexible)==3
            assert B[10,11]==0 and A[10,11]==1 and np.count_nonzero(A-B)==1
            # All ordinary packing pivots, as well as all price and slack
            # implications individually, leave strict rational rays.
            assert ('y',0) in fixed and ('y',1) in fixed
            assert all(impose([ab])[0]==0 for ab in fixed+[('y',i) for i in H])
            assert impose([('y',0),('y',1)])[0]==2
            count['pair']+=1
        elif j in (272,274):
            label=4 if j==272 else 1
            assert np.array_equal(B,masks((66,68,72,65,79,31,128,32) if j==272 else
                                           (64,65,11,19,35,7,128,60)))
            assert ('y',label) in fixed
            assert impose([('y',label)])[0]==1
            r,wit=impose(fixed+[('y',i) for i in H])
            assert r==1 and (g['t']@wit==g['y']@wit).all()
            for i in flexible:
                assert impose(fixed+[('y',i)])[0]==2
            count['tight']+=1
        else:
            # Both zero faces at a single label are already empty.
            assert any(a=='y' and safe_cert(L,np.vstack([E,g[a][i]])) for a,i in fixed)
            count['empty']+=1
    assert len(seen)==277
    assert count==Counter({'survive':112,'pair':1,'tight':2,'empty':23,
             ('flex',2,True):15,('flex',3,True):4,('flex',2,False):1,
             ('flex',4,False):3,('flex',5,False):3})
    print("26 multi-flexible original cones",count,flush=True)

    def graft(q,d,m,rng,full):
        n=q*d+1
        B=np.zeros((n+m,n+m),int)
        B[:n,:n]=interval(n,d)
        first=[]
        for j in range(n,n+m):
            start=int(rng.integers(n))
            first.append(start)
            length=int(rng.integers(d+1,2*d+1))
            B[j,(start+np.arange(length))%n]=1
            B[(start-np.arange(1,2*d+2-length))%n,j]=1
        pairs=[(i,j) for i in range(n,n+m) for j in range(n,n+m) if i!=j]
        for i,j in rng.permutation(pairs):
            if not reach(B,q-1)[j,i] and (full or rng.random()<.9):
                B[i,j]=1
        assert free(B,q) and reach(B,len(B)).all()
        for i,j in enumerate(first,n):
            assert (B[:,i]<=B[:,j]).all()
            if full:assert (B[j]<=B[i]).all()
        if full:assert saturated(B,q)
        return B

    # Try to keep one strict ray after removing a heavy supplier by coupling
    # it to other heavy suppliers. Even unfilled legal attachment arcs allowed.
    rng=np.random.default_rng(310200)
    seen=set()
    counts=Counter()
    for d in (1,2,3,4):
        n=3*d+1
        for m in range(2,8):
            for trial in range(200):
                B=graft(3,d,m,rng,False)
                if B.tobytes() in seen:continue
                seen.add(B.tobytes())
                g,L,E=cone(B,3,'Q')
                r,x=query(g,L,E)
                if r:continue
                counts[d]+=1
                for i in range(n,n+m):
                    assert safe_cert(L,np.vstack([E,g['s'][i]]))
                # ν = uniform on H gives the exact stationary price identity.
                J=np.ones(n,dtype=np.int64)
                a=3*(n-B[n:,:n].sum(1)-2*B[:n,n:].sum(0))
                b=3*B[n:,:n].sum(1)-n
                assert min(a)>=0 and min(b)>0
                assert np.array_equal(-n*g['d'][0],J@(g['s'][:n]-E[:n])+
                                      a@g['t'][n:] - b@g['y'][n:])
    assert len(seen)==4422 and counts==Counter({1:295,2:35,3:17,4:22})
    print("Heavy attachments, original cones",len(seen),counts,flush=True)
    for q in (3,4,5,6):
        for d in (1,2,4):
            for m in (2,5,8):
                graft(q,d,m,rng,True)



def signed31():
    """One game for the two signed-price obstructions. Verify every dual over Z."""
    import numpy as np
    from collections import Counter
    from fractions import Fraction
    from math import lcm
    from dag_controls import masks, lex, interval
    from dag_turn14_trackA_lab import free, gap, reach, prime, saturate
    from dag_turn23_trackA_lab import lp, rational_ray
    from dag_turn26_uhp_datg_lab import fixtures

    rng = np.random.default_rng(313015)
    seen, counts, features = set(), Counter(), Counter()
    def classify(A):
        # For legal q, a K4 is transitive and detected at its top two vertices.
        sink, independent = True, True
        for i, j in zip(*np.nonzero(A)):
            U = np.flatnonzero(A[i] & A[j])
            if len(U) >= 2:
                H = A[np.ix_(U,U)]
                if H.any():
                    independent = False
                    if H.any(1).all():
                        sink = False
                        break
        return sink, independent

    def certify(A, q, tag):
        n, k = len(A), q-1
        assert free(A,q)
        I = np.eye(n, dtype=int)
        M = np.block([[A+I-1, k*A], [k*A.T, A.T+I-1]])
        r = lp(np.r_[np.zeros(2*n), -1], np.column_stack((-M,np.ones(2*n))),
               np.zeros(2*n), np.array([np.r_[np.ones(2*n),0]]), [1],
               bounds=[(0,None)]*(2*n)+[(None,None)])
        assert r.success
        # A positive lower bound would certify both strict obstructions.
        if r.fun < -1e-9:
            t, p = np.split(np.array([int(round(float(a)*10**13))
                                       for a in r.x[:-1]],object),2)
            assert min(np.r_[t,p]) >= 0 and min(M@np.r_[t,p]) > 0
            for H,y,d in ((A,t,p),(A.T,p,t)):
                u,b = y+k*d,sum(y)+1
                s = H@u+y-b
                assert min(s)>=0 and min(u-y)>=0 and sum(y)<b
                assert max(gap(H)@u+s-q*(q-2)*(H.T@y))<=0
            raise AssertionError((q,A.tolist(),t.tolist(),p.tolist()))
        w = -r.ineqlin.marginals
        z = np.array([int(round(float(a)*10**10)) for a in w],object)
        if max(z@M)>0:
            frac = [Fraction(float(a)).limit_denominator(10**6) for a in w]
            den = lcm(*(a.denominator for a in frac))
            z = np.array([int(a*den) for a in frac],object)
        if max(z@M)>0:
            L = np.column_stack((np.zeros(4*n,int),np.vstack((np.eye(2*n,dtype=int),-M.T))))
            E = np.r_[-1,np.ones(2*n,int)][None,:]
            z = rational_ray(L,E,np.r_[1,w])[1:]
        assert min(z)>=0 and sum(z)>0 and max(z@M)<=0
        x,d = np.split(z,2)
        if k*sum(x)<=sum(d):
            x,d,A = d,x,A.T
        a,b = k*x-d,k*sum(x)-sum(d)
        D = gap(A)@d-A.T@a
        assert sum(a)==b>0 and min(a+d)>=0 and min(d)>=0
        assert min(D)>=0 and max(a+q*(q-2)*(A@d)-D)<=b
        key = (q, min(A.tobytes(),A.T.tobytes()))
        if key not in seen:
            seen.add(key)
            counts[q,tag]+=1
            if reach(A,n).all() and prime(A):
                features[q,'strong prime']+=1
                f,g = classify(A)
                rev = classify(A.T)[0]
                if f or rev: features[q,'U sink either']+=1
                if f and rev: features[q,'U sink both']+=1
                if g and (np.ptp(A.sum(0)) or np.ptp(A.sum(1))):
                    features[q,'irregular K4-free']+=1
        # Heuristic only. An LP strategy pair scores which forbidden arc to force.
        t,p = np.split(r.x[:-1],2)
        x,d = np.split(w,2)
        return -r.fun, np.outer(x,t+k*p)+np.outer(p+k*t,d)

    def build(n,q,k4):
        A = interval(n)
        dist = np.minimum(q,(np.arange(n)[None,:]-np.arange(n)[:,None])%n)
        for raw in rng.permutation(n*n):
            i,j = divmod(int(raw),n)
            if dist[j,i]<q or A[i,j]: continue
            A[i,j] = 1
            if not classify(A)[int(k4)]:
                A[i,j] = 0
            else:
                np.minimum(dist,dist[:,i,None]+1+dist[j,:],out=dist)
        return A

    for name,q,A in fixtures():
        if name in ('Mirror14','Best14','Relax14','H76','H102','Z31','Z31edit',
                    'Paley43','nested92','Z31binary','Z63extra') and q in (3,4,5):
            certify(A,q,'control')
    P = masks((962,2020,872,1776,4065,64,128,256,512,1056,2144,4320,485))
    R = masks((7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256))
    for q in (3,4,5):
        n = q+1
        C = interval(n)
        seed = R if q==3 else P if q==4 else interval(11,2)
        for j in range(n):
            blocks = [interval(1)]*n
            blocks[j],blocks[(j+1)%n] = seed,C
            B = lex(C,blocks)
            certify(B,q,'layer')
            for rep in range(3):
                D = B.copy()
                D[rng.random(B.shape)<.12] = 0
                certify(saturate(D,q,rng),q,'layer')
        for rep in range(10):
            B = lex(np.triu(np.ones((3,3),int),1),[C,seed,C])
            B[rng.random(B.shape)<.14] = 0
            certify(B,q,'layer')
        for n in (2*q+3,3*q+2,4*q+1):
            for k4 in (True,False):
                for _ in range(12):
                    B = build(n,q,k4)
                    assert classify(B)[int(k4)]
                    certify(B,q,'constrained')
        for n in (2*q+2,3*q+3,4*q+2,5*q+1):
            for run in range(2):
                A = saturate(interval(n),q,rng)
                score,grad = certify(A,q,'saturated')
                for i in range(95):
                    cand = np.flatnonzero((1-A-np.eye(n,dtype=int)).ravel())
                    pool = rng.choice(cand,size=min(len(cand),16))
                    b = pool[np.argmax(grad.ravel()[pool]*rng.uniform(.1,1,len(pool)))]
                    u,v = divmod(int(b),n)
                    Z = A.copy()
                    if rng.random()<.5: Z[v,reach(A,q-2)[:,u]]=0
                    else: Z[reach(A,q-2)[v],u]=0
                    Z[u,v] = 1
                    if rng.random()<.18: Z[rng.random(Z.shape)<.1] = 0
                    Z = saturate(Z,q,rng)
                    if (q,min(Z.tobytes(),Z.T.tobytes())) in seen or not reach(Z,n).all():
                        continue
                    s,g = certify(Z,q,'saturated')
                    if s>=score or rng.random()<np.exp((s-score)/(.05*np.exp(-i/45))):
                        A,score,grad = Z,s,g
    assert len(seen)==1138
    assert [[counts[q,w] for w in ('control','layer','constrained','saturated')] for q in (3,4,5)] == [
        [9,26,72,329],[3,30,72,275],[1,34,72,215]]
    assert [[features[q,w] for w in ('strong prime','U sink either','U sink both','irregular K4-free')]
            for q in (3,4,5)] == [[68,59,53,34],[71,68,59,33],[50,48,46,32]]
    print("Signed game verified by integer prices",len(seen),sorted(counts.items()),
          "prime subsets",sorted(features.items()),flush=True)



def recover31(A,z,d):
    """Recover a particular optimal flow by exact augmentations on cheapest moves."""
    n=len(A)
    x=np.array(list(map(int,z)),object)
    u=np.array(d,object)
    C=R(x@gap(A)@x,3)
    c=A@x
    price=C*u+(c@u)*c
    assert C>0
    W=reach(A,1)
    for i in range(n):
        W[i] &= (price==min(price[W[i]]))
    cap=np.zeros((2*n+2,2*n+2),object)
    src,snk=2*n,2*n+1
    cap[src,:n],cap[n:2*n,snk]=x,u
    cap[:n,n:2*n]=W*int(sum(x))
    while any(cap[src]):
        walk=[src]
        p={src:None}
        for i in walk:
            if i==snk:break
            for j in np.flatnonzero(cap[i]>0):
                if j not in p:
                    p[j]=i
                    walk.append(j)
        assert snk in p
        edges=[]
        j=snk
        while j!=src:
            edges.append((p[j],j))
            j=p[j]
        amt=min(cap[i,j] for i,j in edges)
        for i,j in edges:
            cap[i,j]-=amt
            cap[j,i]+=amt
    flow=cap[n:2*n,:n].T
    assert (flow>=0).all() and (flow[~W]==0).all()
    assert (flow.sum(1)==x).all() and (flow.sum(0)==u).all()
    return flow

def kfree31(A):
    return all(not A[np.ix_(A[i]*A[j]>0,A[i]*A[j]>0)].any()
               for i,j in zip(*A.nonzero()))

def cycle_laws31():
    # k cycle labels, then apex i, predecessor r, and satellites.
    for k,d in ((10,1),(20,21),(80,45)):
        i,r=k,k+1
        n=k+3+d
        A=np.zeros((n,n),int)
        A[:k,:k]=interval(k)
        A[i,:k]=1
        A[r,i]=1
        A[k+2:,r]=1
        A[:k//10,k+2]=1
        A[:min(2,k//10),k+3:]=1
        assert free(A,3) and reach(A,n).all() and kfree31(A)
        assert badrows(A)==1 and k>=10 and (A[r].sum()==1)
        assert max(A[k+1:,:k].sum(1))<=k//10 and max(A[:k,k+1:].sum(0))<=k//10
        support=np.array([1]*k+[0]*(n-k),int)
        assert min(gap(A)@support-3*(A.T@support))>=0
        if k>=20: assert A[0]@A[1]>=d and (A@A)[i,k+2]==k//10
        for move in (False,True):
            B=A.copy()
            t=k+2
            if not move:B[t,r]=0
            m=25*k
            w=np.zeros(n,int)
            w[:k],w[t]=15,10*k
            v=w.copy()
            if move:v[r],v[t]=3*k,7*k
            assert sum(w)==sum(v)==m
            assert not move or B[t,r]
            a,b=np.where(reach(B,1))
            assert (3*((B.T@v)[a]+(B@w)[b])**2<=4*(gap(B)@w)[a]*(m-v[b])).all()
    print("Cyclic out-neighborhood certificates verified",flush=True)


def irregular31():
    """Test Theorem 3A, including both sides cyclic and nontrivial transfers."""
    # Every tuple is (upper sum, lower gap, upper target load) from the proof.
    for s,f,e in [
            (R(2,3),R(495,1000),R(27,100)),(R(45,100)+R(11,300),R(495,1000),R(45,100)),
            (R(73,100),R(45,100),0),(R(63,100)+R(11,600),R(45,100),R(11,600)),
            (R(82,100),R(55,100)*R(29,30),0),
            (R(2,3),R(1,3),0),(R(7,15),R(4,15),0),
            (R(65,100),R(35,100),0),(R(475,1000),R(175,1000),0),
            (R(3,4),R(1,2),R(1,12)),(R(62,100),R(35,100),R(8,100)),
            (R(78,100),R(525,1000),R(8,100))]:
        assert 3*s*s<=4*f*(1-e)
    def verify(A,G):
        assert free(A,3) and kfree31(A)
        assert min(G.flat)>=0 and G.sum()>0 and not G[~reach(A,1)].any()
        w,eta=G.sum(1),G.sum(0)
        a,j=np.where(reach(A,1))
        assert (3*((A.T@eta)[a]+(A@w)[j])**2<=4*(gap(A)@w)[a]*(G.sum()-eta[j])).all()
    for l in (4,5,6,9,13):
        k=60
        i,n=k+l,k+l+1
        for heavy in (0,1,2):
            A=np.zeros((n,n),int)
            A[:k,:k]=interval(k)
            A[k:i,k:i]=interval(l)
            A[k:i,i]=1
            A[i,:k]=1
            for j in range(heavy):
                A[k:i-(l%2):2,2*j]=1
            if not heavy:A[k,0]=1
            # Incidences at the boundary of the two cycle parts are sparse.
            assert max(A[k:i,:k].sum(1))<=k//30
            G=np.zeros((n,n),int)
            if l==4:
                G[k:i,i]=175
                G[i,5:9]=75
                for j in range(heavy):
                    G[k,2*j]=80
                    G[k,i]-=80
            else:
                G[k:i,i]=8
                G[i,5:9]=l
            verify(A,G)
    # Gap t reaches two predecessors. Only the latter is their induced sink.
    k=60
    i,r,s,t=k,k+1,k+2,k+3
    A=np.zeros((k+4,k+4),int)
    A[:k,:k]=interval(k)
    A[i,:k]=1
    A[[r,s],i]=1
    A[r,s]=1
    A[t,[r,s]]=1
    A[s,0]=1
    A[2,t]=1
    G=np.zeros_like(A)
    G[np.arange(k),np.arange(k)]=55
    G[t,s]=18*k
    G[t,t]=27*k
    verify(A,G)
    print("Irregular cyclic predecessor and successor tests passed",flush=True)


def attacks31():
    from dag_turn17_trackA_lab import fixtures
    rng=np.random.default_rng(311031)
    stats=Counter()
    def test(A,q,name,rounds=5):
        assert free(A,q)
        radius=1 if q==3 else q-2
        W=reach(A,radius)
        n=len(A)
        seeds=[np.ones(n,int),1+(np.arange(n)**2+7*np.arange(n))%23,
               rng.integers(0,7,n),np.maximum(1,np.rint(300*rng.exponential(1,n)**3)).astype(np.int64)]
        z=np.zeros(n,int)
        z[:3]=[2,1,1]
        seeds.append(z)
        stats[q,'graphs']+=1
        for idx,z in enumerate(seeds):
            step,best=1.5,None
            for it in range(rounds+1):
                f,d,g=ship_qp(A,q,z,W)
                assert f>=0, (q,name,g)
                score=R(f,int(sum(z))**4)
                stats[q,'QP']+=1
                if not f:stats[q,'zero']+=1
                if q==3 and it==0 and idx<2:
                    flow=recover31(A,z,d)
                    split=int(((flow>0).sum(1)>1).sum())
                    occupied=sum(a>0 for a in d)
                    hold=sum(flow.diagonal())
                    stats[q,'flows']+=1
                    stats[q,'split']+=int(split>0)
                    if name!='edited':
                        expected={
                            'Mirror':[(5,7,R(299,3108)),(5,8,R(417850,3340113))],
                            'Z15':[(0,15,R(1)),(8,12,R(498833,2249742))],
                            'Relax':[(4,6,R(3,14)),(6,6,R(290957,1527195))]
                        }
                        assert (split,occupied,R(hold,int(sum(z))))==expected[name][idx]
                        print("flow",name,idx,"split,occupied,hold,margin",
                              split,occupied,R(hold,int(sum(z))),score,flush=True)
                        if name=='Mirror' and idx==1:
                            assert score==R(309521581072,5754078035883)
                            assert (flow[1,3],flow[1,4])==(R(109892,21007),R(79171,21007))
                            print("Mirror nonzero moves",[(int(i),int(j),str(flow[i,j]))
                                  for i,j in zip(*np.nonzero(flow))],flush=True)
                if best is None or score<best[0]:
                    if best is not None and ship_segment(A,q,best[1],best[2],z,d):
                        stats[q,'segments']+=1
                    best=score,z,d,g
                    step=min(6.,step*1.4)
                else:step*=.35
                if not score:break
                x=best[1]/sum(best[1])-step*best[3]
                theta=max((np.cumsum(np.sort(x)[::-1])-1)/np.arange(1,n+1))
                z=np.rint(10**6*np.maximum(0.,x-theta)).astype(np.int64)
    Z=circulant(15,[1,2,4,8])
    for name,A in [('Mirror',controls()[7][2]),('Z15',Z),('Relax',dict(fixtures())['Relax14'])]:
        assert prime(A) and reach(A,len(A)).all() and kfree31(A)==(name=='Z15')
        test(A,3,name)
    seen=set()
    for _ in range(300):
        A=Z.copy()
        A[(rng.random(A.shape)<.23)&(interval(15)==0)]=0
        if A.tobytes() in seen or not prime(A) or not np.ptp(A.sum(1)) or not badrows(A):continue
        assert kfree31(A) and reach(A,len(A)).all()
        seen.add(A.tobytes())
        test(A,3,'edited',3)
        if len(seen)==20:break
    assert len(seen)==20
    for q in (5,6):
        n=5*q+3
        for k in (1,3,n-1):
            test(np.triu(np.ones((n,n),int),1)-np.triu(np.ones((n,n),int),k+1),q,'DAG')
        for _ in range(3):
            A=np.triu((rng.random((n,n))<.25).astype(int),1)
            test(A|np.eye(n,k=1,dtype=int),q,'deep')
        for d in (1,2,5):
            test(interval(q*d+1,d),q,'interval')
        for j in (0,1,2):
            blocks=[]
            for a in range(q+1):
                m=2+(a%3)
                block=np.triu(np.ones((m,m),int),1)
                if j==0:block*=0
                blocks.append(block)
            H=lex(interval(q+1),blocks)
            if j==2:H[rng.random(H.shape)<.19]=0
            test(H,q,'blowup')
        seen=set()
        for j in range(600):
            n=q+7+j%15
            A=saturate(interval(n),q,rng)
            A[(rng.random((n,n))<.11)&(interval(n)==0)]=0
            if not prime(A) or A.tobytes() in seen:continue
            assert reach(A,n).all()
            seen.add(A.tobytes())
            test(A,q,'prime',4)
            if len(seen)==24:break
        assert len(seen)==24
        for A in (np.eye(3,k=1,dtype=int),interval(q+1)):
            z=[2,1,1] if len(A)==3 else [1,1,1]+[0]*(q-2)
            assert ship_qp(A,q,z,reach(A,1))[0]<0<=ship_qp(A,q,z,reach(A,q-2))[0]
    print('Adaptive shipment search',sorted(stats.items()),flush=True)


    assert [[stats[q,k] for k in ('graphs','QP','zero','segments')] for q in (3,5,6)]==[
        [23,417,42,278],[36,849,45,607],[36,863,24,628]]
    assert (stats[3,'flows'],stats[3,'split'])==(46,45)


if __name__ == "__main__":
    first31()
    cycle_laws31()
    irregular31()
    attacks31()
    mirror31()
    linear31()
    signed31()
    covers31()
    print("Turn 31 exact assertions passed",flush=True)

