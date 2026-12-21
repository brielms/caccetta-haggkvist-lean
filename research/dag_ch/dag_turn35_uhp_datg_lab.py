"""Turn 35. Offline deterministic exact replay, no output files.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn35_uhp_datg_lab.py
"""
from collections import Counter
from itertools import product
from random import Random
from math import lcm
from dag_turn34_uhp_datg_lab import (np,Q,eye,inv,masks,maskrows,interval,
    lex,free,saturated,prime,bits,gap,graph10,binary25)


def cliques(A,k):
    C=maskrows(A+A.T)
    def extend(S,r):
        if r==0:
            yield ()
        while S.bit_count()>=r>0:
            i=(S&-S).bit_length()-1
            S^=1<<i
            for z in extend(S&C[i],r-1):
                yield (i,)+z
    return list(extend((1<<len(A))-1,k))


def substitutions():
    C=interval(4)
    E=interval(1)
    for J in ((0,1,2,3),(0,),(0,2),(0,1),()):
        A=lex(C,[C if i in J else E for i in range(4)])
        p=np.array([x for i in range(4) for x in ([1]*4 if i in J else [4])],object)
        assert free(A,3) and saturated(A,3)
        assert sum(p)==16 and (p+3*A@p==16).all() and (p+3*A.T@p==16).all()
        K4=cliques(A,4)
        assert len(K4)==16*sum((i+1)%4 in J for i in J)
        assert prime(A)==(not J)
        if not K4:triangle_tests(A,p)
        if len(J)==4:
            assert (0,1,4,5) in K4 and (A.sum(1)==5).all()
        print('expanded cells',J,'order',len(A),'K4',len(K4),flush=True)


def transfer(A,v,d,trim,J,w,vec):
    # p=v/d, w in units 1/(3d), diagonal rate losses trim/(3d).
    # Check the transfer, the disjoint charges, and every fiber bound.
    F=gap(A)
    O=maskrows(A)
    H=maskrows(F)
    X=sum(1<<i for i in J)
    out=((1<<len(v))-1)^X
    sigma=dict(zip(J,vec))
    mass=lambda S:sum(v[i] for i in bits(S))
    inc=[0]*len(v)
    avail=[0]*len(v)
    t=[mass(row&X) for row in O]
    for i,j in sigma.items():
        assert O[i]>>j&1 and not O[i]&O[j]&X
        for k in bits(O[j]&X):
            assert H[k]>>i&1
            if O[sigma[k]]>>i&1:
                continue
            inc[k]+=v[i]
            avail[i]+=v[k]
    b=w-inc+np.array(avail,object)
    assert b[J]@v[J]==w[J]@v[J]
    for i,j in sigma.items():
        extra=mass(H[i]&~O[j]&X)+mass((O[i]|H[i])&out)-mass(O[j]&out)
        assert w[i]==v[i]-v[j]+3*extra+trim[j]+2*trim[i]
        assert 2*w[i]>=d+v[i]-6*t[i]
        assert 3*b[i]>=d+2*v[i]-7*t[i]
    for j in set(vec):
        S=[i for i in J if sigma[i]==j and 2*b[i]<v[i]]
        if not S:continue
        mask=sum(1<<i for i in S)
        p=v[j]
        V=sum(v[S])
        R=sum(v[i]*(avail[i]+2*inc[i]) for i in S)
        D2=sum(v[i]*(v[i]-2*b[i]) for i in S)
        W6=0
        for i in S:
            f=mass(H[i]&mask)
            l=mass(O[i]&mask)
            assert w[i]-v[i]+p>=3*(f+inc[i])+trim[i]
            W6+=v[i]*(v[i]+6*f+2*max(0,3*l+v[i]-d+3*p))
        assert D2<=2*(V*p-R)-W6
        assert D2<=2*(V*(d-2*p)-R)-3*V*V
        assert D2<=sum(max(0,p-avail[i]-2*inc[i])**2 for i in S)
        if 3*p<=d:
            assert 12*W6>=max(0,3*V-d+3*p)**2
            r=max(0,p*V-R)
            assert 3*D2*V**2<=2*(d-3*p)*r*V+4*r*r


def relay_family():
    for r in (1,2,3,4,7,12,23):
        n=3*r+1
        labels=[list(range(4))]
        blocks=[interval(4)]
        cursor=4
        for i in range(1,n):
            size=2 if i==2*r else 1
            blocks.append(np.zeros((size,size),int))
            labels.append(list(range(cursor,cursor+size)))
            cursor+=size
        A=lex(interval(n,r),blocks)
        assert free(A,3)
        inds=[(2*r-i*r)%n for i in range(n)]
        z=[(-Q(1,2))**t/(2*(1-(-Q(1,2))**n)) for t in range(n)]
        g=[Q(t,n)+int(t==0)-z[t]-Q(1,2)-Q(1,6*n)+Q(1,n*n) for t in range(n)]
        c=Q(1,n)/(2-g[0])
        w=[c*(Q(1,3*n)+int(t==0)-z[t]) for t in range(n)]
        p=np.zeros(cursor,object)
        mw=np.zeros(cursor,object)
        for t,i in enumerate(inds):
            p[labels[i]]=(Q(1,n)+c*g[t])/len(labels[i])
            mw[labels[i]]=w[t]
        B=eye(cursor)+3*A
        assert min(p)>0 and (B@p==1).all() and sum(p)==1+c/n
        assert (3*mw==3*sum(p)-2-B.T@p).all()
        X=list(range(1,cursor))
        a=p[0]
        W=mw+A[:,0]*a
        assert (3*W[X]==3*sum(p)-1-(B.T@p)[X]-(B[:,X]@p[X])[X]).all()
        assert W[1]==W[2]<0 and 0<W[labels[r][0]]<Q(1,9)
        sel={}
        for i in X:
            T=[j for j in X if A[i,j]]
            sel[i]=[j for j in T if not any(A[j,k] for k in T)]
        assert all(sel.values()) and sel[1]==sel[2]==labels[r]
        assert sum(len(S)>1 for S in sel.values())==1
        assert max(map(len,sel.values()))==2
        for choice in product(*sel.values()):
            follow=dict(zip(X,choice))
            for i in X:
                path=[]
                while i not in path:
                    path.append(i)
                    i=follow[i]
                C=path[path.index(i):]
                assert len(C)==n and 3 in C
                assert sum(W[C])==c+(r+1)*a and 4*sum(W[C])>min(p[C])
        cost=p[X]@W[X]
        assert cost==sum(p)*(sum(p)-1)-a*w[2]+a*(sum(p)-Q(2,3)-a/3-w[2])
        assert 0<cost<2*Q(1,n)
        if r==1:
            assert cost==Q(5505,103684)
    print('forced weak collisions, exact cyclic family passed',flush=True)


def game_matrices(A,q):
    n=len(A)
    C=1-eye(n)
    return q*A-C,np.block([[A-C,(q-1)*A],[(q-1)*A.T,A.T-C]])


def alt(M):
    den=lcm(*(Q(t).denominator for t in M.flat))
    T=(M.T+1)*den
    T=np.array([[int(v) for v in row] for row in T],object)
    assert (T==(M.T+1)*den).all()
    n=len(T)
    R=np.block([[T,eye(n),np.full((n,1),den,object)],
                [-np.ones((1,n),object),np.zeros((1,n+1),object)]])
    base=list(range(n,2*n))
    l=1
    while R[-1,-1]<l:
        j=next((k for k in range(2*n) if R[-1,k]<0),None)
        if j is None:
            v=R[-1,n:2*n]
            assert min(v)>=0 and min(M@v)>0
            return None,v
        i=min((k for k in range(n) if R[k,j]>0),key=lambda k:(Q(R[k,-1],R[k,j]),base[k]))
        a=R[i,j]
        W=a*R-np.outer(R[:,j],R[i])
        assert not (W%l).any()
        W//=l
        W[i]=R[i]
        R,l,base[i]=W,a,j
    z=np.zeros(2*n,object)
    z[base]=R[:-1,-1]
    z=z[:n]
    assert min(z)>=0 and sum(z)>0 and max(M.T@z)<=0
    return z,None


def triangle_tests(A,p):
    # Numerator form. No left-law or regularity assumption.
    n=len(A)
    d=sum(p)
    assert min(p)>0 and (p+3*A@p==d).all() and free(A,3) and not cliques(A,4)
    g=p+3*A.T@p-d
    W={}
    F=gap(A)
    for i,j in zip(*np.nonzero(A)):
        u=sum(p[(A[i]&A[j])>0])
        v=sum(p[(A[:,i]&A[:,j])>0])
        E=sum(p[(F[j]>0)&(A[:,i]==0)])
        D=p[j]-p[i]+3*(u-E)
        assert D==2*(p[j]-p[i])+3*(u-v)+g[i]+g[j]
        W[i,j]=D
    assert 3*sum(p[i]*p[j]*D for (i,j),D in W.items())==sum(p*g*g)
    for i,j in W:
        for k in np.flatnonzero(A[i]&A[j]):
            assert W[i,j]<=p[k]-p[i]<=W[j,k]-g[i]-g[j]-g[k]
            if not (A[j]&A[k]).any():
                assert p[k]>=2*(p[i]+p[j])+g[i]
    if saturated(A,3):
        for i in range(n):
            if sum(A[i])!=1:continue
            j=int(np.flatnonzero(A[i])[0])
            assert sum(A[:,j])==1 and (F[i]==A[j]).all()
            assert g[i]==4*p[j]-d and g[j]==-2*g[i]
            assert sum(p*g*g)>=(d+p[j])*g[i]**2
    if not any(g) and prime(A) and saturated(A,3):
        from dag_turn32_uhp_datg_lab import classify
        if max(p)<=4*min(p):
            assert classify(A,3)


def k4_hunt():
    # Complete reattachment on sampled K4-free bases. Check the right
    # probability independently, then distinguish positive left laws.
    from dag_turn32_uhp_datg_lab import maximal_pairs, classify
    rng=Random(3516)
    stats=Counter()
    seen=set()
    for n in (7,10,13,16):
        for rep in range(68):
            C=interval(4)
            if n==7 and rep%2==0:
                A=interval(7,2)
            elif n<=10 and rep%3==0:
                A=lex(C,[C,interval(1),C if n==10 else interval(1),interval(1)])
            else:
                A=interval(n)
                if rep%2:
                    A[0,2]=1
            if rep>3:
                ids=list(zip(*np.nonzero(A)))
                rng.shuffle(ids)
                for i,j in ids[:rep%max(2,len(ids)//2)]:
                    A[i,j]=0
            pairs=list(permuted_pairs(n))
            rng.shuffle(pairs)
            for i,j in pairs:
                if A[i,j] or A[j,i] or any(A[j]&A[:,i]):
                    continue
                L=A+A.T
                common=np.flatnonzero(L[i]&L[j])
                if len(common)>1 and L[np.ix_(common,common)].any():
                    continue
                A[i,j]=1
            assert not cliques(A,4) and free(A,3)
            w=rep%n
            C=np.delete(np.delete(A,w,0),w,1)
            if C.tobytes() in seen:
                continue
            seen.add(C.tobytes())
            stats['bases']+=1
            Z,b=inv(eye(n-1)+3*C)
            p,l=Z.sum(1),Z.sum(0)
            for O,I in maximal_pairs(C,3):
                stats['trials']+=1
                r=b-9*sum(Z[np.ix_(O,I)].flat)
                x,y=b-3*sum(p[O]),b-3*sum(l[I])
                if (b-sum(p))*r!=x*y or x*r<=0:
                    continue
                P=np.append((r*p-3*x*Z[:,I].sum(1))*(1 if r>0 else -1),abs(x)*b)
                if min(P)<=0:
                    continue
                D=np.zeros((n,n),int)
                D[:-1,:-1],D[I,-1],D[-1,O]=C,1,1
                if cliques(D,4):
                    continue
                triangle_tests(D,P)
                stats['right hits']+=1
                if not (P+3*D.T@P==sum(P)).all():
                    raise AssertionError(('unbalanced',maskrows(D),P))
                if min(P)!=max(P):
                    stats['irregular']+=1
                if prime(D):
                    stats['prime']+=1
                    assert classify(D,3)
    assert stats['prime'] and stats['irregular']
    print('K4-free right laws',dict(stats),flush=True)


def permuted_pairs(n):
    return ((i,j) for i in range(n) for j in range(n) if i!=j)


def scalar_checks():
    import sympy as sp
    # A whole ray of scalar tests. Coefficients after clearing denominators
    # certify each strict inequality on the ray, independent of graph existence.
    z=sp.Symbol('z')
    d=z+4
    N=4*d
    n=N+1
    Y=1-d**(-4)
    delta=1-Y
    U=1/d
    W=(n+(3*d-1)*Y+U)/(N-d)
    X=W/3
    Z=X+Y
    Delta=(N-3*d)*(N+d)
    T=N-2*d+3*d*d
    c=(Delta+T*delta+(N-2*d)*U)/(3*(N-d))
    assert sp.cancel(c-((N-2*d)*X-d*Y))==0
    polys=[W*(N+delta+U)-delta*n*n-N*Y*Y-2*Y*U-U**2/(n-2),
           W*(N+delta-2*U+U*U)-delta*n*n-Y**2, 3*(1+4*Y)/2-W,
           (N+delta)*U**2-U**2-delta*(3*Z*(Delta+T*delta)+3*U*c)/(N-d),
           3*Y-U, W-2+Y/(2*d)]
    for p in polys:
        for M in sp.fraction(sp.cancel(p)):
            poly=sp.Poly(M,z)
            assert min(poly.all_coeffs())>=0 and poly.eval(0)>0
    # Exact layer/return envelope.
    p=sp.Symbol('p')
    r=(20*p-2)/21
    assert sp.expand(882*((1-3*p)*r+2*r*r-3*p*p/2))==-2243*p*p+772*p-68
    assert 772**2<4*2243*68
    print('unbounded scalar ray and return envelope passed',flush=True)


def stationary():
    # Signed algebra controls, not claimed to meet sign or girth hypotheses.
    from sympy import Matrix
    cases=Counter()
    for q,A in ((3,graph10()),(3,interval(5)),(4,interval(7)),(3,interval(3)),
                (3,masks([2,260,968,17,35,967,137,265,520,73]))):
        n,h,k,m=len(A),q-2,q-1,q*(q-2)
        N=n-1
        F=gap(A).astype(object)
        for J in ([],[0],[1],[0,2]):
            D=np.ones(n,object)
            D[J]=0
            M=F+m*A.T@(D[:,None]*A)
            if not Matrix(M.tolist()).det():
                continue
            W,l=inv(M)
            t=W@(A.T@D)*Q(m,l)
            x=t*Q(1,q)
            y=(1-A@t)*D
            s=y-1+A@t
            Y=sum(y)
            delta=1-Y
            b=sum(t)-1
            u=x+h*y
            U=sum(s)
            assert s@y==0 and (F@t==m*A.T@y).all()
            assert (t+A.T@(t+m*y)==b+y-s).all()
            z=t*(1-D)
            a=u-z*Q(1,q)
            g=A.T@z
            rev=b-q*A.T@a
            L=Q(q,h)*F+q*q*A@A.T
            E=rev@(D*rev)+Q(q,h)*(a@F@a)-b*b
            assert E==-delta*(1+m*Y-2*sum(z))+Q(1,m)*(z@F@z)+g@g-sum((z+g)[J]**2)
            assert sum(D*rev)-b==delta-sum(z)+D@g
            assert (L@u-q*b*A.sum(1).astype(object)==-q*(delta+s+A@s)).all()
            if J:
                cases['erased']+=1
            if min(A.sum(1))==max(A.sum(1)) and N+delta!=0:
                d=int(A.sum(1)[0])
                Z=sum(u)
                c=(A.sum(0).astype(object)-d)@x
                alpha=((d+delta)*U-q*delta*c)/(N+delta)
                H=L-Q(q*q*d*d,1)/(N+delta)
                assert (H@u==q*(alpha-s-A@s)).all()
                diff=(N+delta)*(s@s)-U*U-delta*(q*Z*((N-q*d)*(N+h*d)+(N-2*d+m*d*d)*delta)+q*U*c)/(N-d)
                assert (N+delta)*(u@H@u)==diff
                cases['depth']+=1
    print('stationary identities',dict(cases),flush=True)


def game():
    rng=Random(3501)
    cases=Counter()
    for q,A in ((3,interval(3)),(4,interval(4)),(3,graph10()),(3,interval(5)),
                (4,interval(7)),(3,binary25()[0])):
        n=len(A)
        h,k=q-2,q-1
        K,G=game_matrices(A,q)
        F=gap(A).astype(object)
        I=eye(n)
        U,l=inv(K+1)
        p,lam=U.sum(1)*Q(1,l),U.sum(0)*Q(1,l)
        e=1-sum(p)
        assert e
        H,l=inv(K)
        H=H*Q(1,l)
        v,w=alt(G)
        if v is not None:
            assert free(A,q)
            cases['legal dual']+=1
            x,y=np.split(v*Q(1,sum(v)),2)
            u,z=np.split(-G.T@np.hstack((x,y)),2)
            r=(A.T+F)@y-(A+F)@x
            assert (H.T@r==x+H.T@z).all() and (-H@r==y+H@u).all()
            assert (p-lam)@r==e+lam@u+p@z
            assert k*(p-lam)@(x-y)==h*e+(k*lam-p)@u+(k*p-lam)@z
        else:
            assert not free(A,q) and min(H.flat)>0
            cases['short control']+=1
        for _ in range(8):
            X,Z=(np.array([rng.randrange(10) for i in range(n)],object) for j in range(2))
            Z[0]=0
            R,S=np.split(G.T@np.hstack((X,Z)),2)
            a,b=(k*R-S)*Q(1,h),(k*S-R)*Q(1,h)
            y,yp=(k*X-Z)*Q(1,h),(k*Z-X)*Q(1,h)
            cost=(k*k*(X@R+Z@S)-k*(X@S+Z@R))*Q(1,h*h)
            for M,V,f,g in ((A,Z,y,a),(A.T,X,yp,b)):
                r=sum(f)-q*M@V
                t=Q(-2,3)
                assert (r==f-g).all()
                value=(r-t)@(r-t)+Q(q,h)*(V@F@V)-(sum(f)-t)**2
                assert value==g@g-cost+2*t*sum(g)+(n-1)*t*t
        if min(H.flat)>0:
            d=np.arange(1,n+1,dtype=object)
            r=H@d
            sigma=sum(r)
            g=K.T@r
            for i in range(n):
                J=[j for j in range(n) if j!=i]
                t=sigma*Q(1,7)
                Y=r+q*A[:,i]*r[i]-t
                R=r.copy()
                R[i]=0
                a=Q(q,h)*(R@F@R)+sum(np.maximum(0,(Y-d)[J])**2)-(sigma-t)**2
                gain=sum(Y[J]**2-np.maximum(0,(Y-d)[J])**2)
                deg=int(A[:,i].sum())
                assert a==(-2*(r@d-r[i]*d[i])*Q(1,h)+2*Q(k,h)*r[i]*g[i]
                         +(q*q*deg-1)*r[i]**2-2*t*(q*deg-1)*r[i]+(n-2)*t*t-gain)
    print('game and subtraction identities',dict(cases),flush=True)


def piece(values,lin,L=None):
    # Minimize sum (w-x)_+^2 + 2 lin*x - (L-x)^2 on x<=L,
    # omitting the last square and bound if L=None.
    assert values and (L is not None or lin>=0)
    br=sorted(set(values+([] if L is None else [L])))
    if L is not None:
        br=[u for u in br if u<=L]
    cand=br.copy()
    for i,b in enumerate(br):
        S=[x for x in values if x>=b]
        a=len(S)-int(L is not None)
        if a<=0:continue
        z=(sum(S)-(L if L is not None else 0)-lin)/a
        if z<=b and (i==0 or z>=br[i-1]):
            cand.append(z)
    return min((sum(max(0,w-z)**2 for w in values)+2*lin*z-
        (0 if L is None else (L-z)**2),z) for z in cand)


def plane(d,I,O):
    A=interval(3*d+1,d)
    n=len(A)
    W,l=inv(eye(n)+3*A)
    W=W*Q(1,l)
    nu=W.sum(1)
    answers=[]
    for B,U,J,T in ((A,W,I,O),(A.T,W.T,O,I)):
        u=3*U[:,J].sum(1)
        L=max(u/nu)
        z=L*nu-u
        G=[i for i in range(n) if z[i]]
        R=L-3*sum(z[T])
        a,b=3*sum(nu[J])-1,3*sum(nu[T])-1
        if R<=1+a or len(G)==n:
            return []
        g=sum(z[i] for i in G if i not in J+T)
        g=Q(g)
        X=[i for i in G if i in J]
        if not X:return []
        m,t=piece([z[i] for i in G if i not in J]+[R],-g,L)
        r,v=piece([z[i] for i in X],g)
        low=m+r+3*(z@gap(B)@z)+6*g
        if low<0:return []
        for i in range(n):
            E=(9*int(sum(B[:,i]))-1)*nu[i]**2+max(0,3*nu[i]*(i in T)-b)**2
            C=b+2*a+3*nu[i]*(3*int(sum(B[J,i]))-(i in J)+(i not in J+T))
            if max(0,C)**2>9*(len(J)-(i in J))*E:return []
        C=np.zeros((n+1,n+1),int)
        C[:n,:n],C[J,-1],C[-1,T]=B,1,1
        idx=G+[n]
        C=C[np.ix_(idx,idx)]
        w=np.append(z[G],1+(max(v,t-3)-t)/3)
        score=L-t
        F=gap(C).astype(object)
        res=score-3*C@w
        def value(w,b):
            r=np.maximum(0,b-3*C@w)
            return r@r+3*w@F@w-b**2
        base=value(w,score)
        assert base>=low
        if v>=t-3:
            assert base==low
        dirs=[(np.append(nu[G],Q(0)),Q(1))]
        dirs.extend((e,Q(0)) for e in eye(len(w))[:-1])
        best=(base,-1,0)
        for i,(f,b0) in enumerate(dirs):
            r=b0-3*C@f
            slope=np.maximum(0,res)@r+3*w@F@f-score*b0
            quad=r@r+3*f@F@f-b0**2
            if quad<=0:continue
            step=max(-w[i-1] if i else -min(z[G]/nu[G]),Q(-slope,quad))
            val=value(w+step*f,score+step*b0)
            assert val<=base+2*step*slope+step*step*quad
            if i==0:assert val==base+2*step*slope+step*step*quad
            best=min(best,(val,i,step))
        answers.append((low,t,v,base,best))
    return answers


def plane_control():
    I,O=[0,2,3,8,12],[1,4,7,10,11]
    f,r=plane(4,I,O)
    assert f[:3]==(Q(1860062535,2520926018),Q(13575,142012),Q(16596,35503))
    assert r[0]==Q(35542959408,8823241063)
    assert f[-1]==(-Q(2024460906147,262176305872),0,Q(859827,142012))
    M=np.zeros((14,14),int)
    M[:-1,:-1],M[I,-1],M[-1,O]=interval(13,4),1,1
    assert M[1,2] and not free(M,3)
    H,l=inv(eye(14)+3*M-1)
    assert Q(min(H.flat),l)==-Q(1833,5462)
    print('two entire planes pass, third direction fails',f[-1][0],flush=True)


def stress():
    rng=Random(3553)
    stats=Counter()
    least=Q(1)
    for r in (1,2,3,5,8):
        n=3*r+1
        A=lex(interval(n,r),[interval(4) if i==0 else np.zeros((2,2),int)
                           if i==2*r else interval(1) for i in range(n)])
        B=eye(len(A))+3*A
        Z,l=inv(B)
        J=list(range(1,len(A)))
        O=maskrows(A)
        choices=[[j for j in J if A[i,j] and not (O[i]&O[j]&~1)] for i in J]
        assert all(choices) and choices[0]==choices[1]==[r+3]
        cyc=[]
        for vec in product(*choices):
            j=1
            seen=[]
            while j not in seen:
                seen.append(j)
                j=vec[j-1]
            cyc.append(seen[seen.index(j):])
            assert all(next_i in seen or next_i in (2*r+3,2*r+4) for next_i in vec)
        assert len(cyc)==2
        for trial in range(150):
            rhs=np.full(len(A),5000*n,object)
            for _ in range(1+trial%5):
                rhs[rng.randrange(len(A))]+=rng.randrange(1,2401)
            v=Z@rhs
            d=l*5000*n
            trim=B@v-d
            if min(v)<=0 or min(v-trim)<=0:continue
            assert sum(v)>=d and min(trim)>=0
            w=3*sum(v)-d-B.T@v+trim-B[:,J]@v[J]+trim
            if max(w[1],w[2])>=0 or 3*w[r+3]>=d:continue
            if any(4*sum(w[C])<=3*min(v[C]) for C in cyc):continue
            for vec in product(*choices):
                transfer(A,v,d,trim,J,w,vec)
            stats['inside']+=1
            c=Q(w[J]@v[J],3*d*d)
            cap=np.minimum(d,B[:,J]@v[J])
            u=Q((3*sum(v)-d)*sum(v[J])-v@cap-v[J]@cap[J],3*d*d)
            assert 0<=u<=c
            least=min(u,least)
    assert stats['inside']
    print('both children in debt, weak collision, high loss',dict(stats),'least box',least,flush=True)


def cap_checks():
    # At arbitrary inputs retain the Euler errors in the reversal.
    rng=Random(3508)
    count=Counter()
    for q,A in ((3,interval(3)),(4,interval(4)),(3,graph10()),(4,interval(7))):
        h,m=q-2,q*(q-2)
        F=gap(A).astype(object)
        for j in range(24):
            x=np.array([Q(rng.randrange(1,30),100) for _ in A],object)
            c=Q(rng.randrange(1,10),10)
            b=Q(rng.randrange(1,11),10)
            r=b-q*A@x
            s=np.maximum(0,-r)
            t=np.maximum(0,r-q*c*x)
            y=r+s-t
            D=F+(1-c)*eye(len(A))
            err=D@x-h*(A.T@y-c*t)
            eta=sum(y)-c*b
            g=1+m*c
            u=x+h*y
            B=q*sum(x)-b
            yp=q*c*x-y
            assert (B-q*A.T@u==yp+s-g*t+q*err).all()
            assert (u+h*yp==g*x).all()
            assert sum(yp)==c*B-eta
            assert (D@u-h*(A@yp-c*s)==err+h*eta).all()
            phi=np.maximum(0,r)@np.maximum(0,r)-t@t+Q(q,h)*(x@D@x)-c*b*b
            assert phi==Q(q,h)*(x@err)+b*eta
            count['upper']+=int(any(t))
            count['lower']+=int(any(s))
    assert min(count.values())>0
    print('two-cap reversal with Euler errors',dict(count),flush=True)


if __name__=='__main__':
    substitutions()
    k4_hunt()
    game()
    cap_checks()
    plane_control()
    scalar_checks()
    stationary()
    relay_family()
    stress()
    print('Turn 35 exact replay passed')

