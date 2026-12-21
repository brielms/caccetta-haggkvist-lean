"""Turn 36 Track A. Exact offline verification and adversarial examples."""

def conditioning_lab():
    """Use LP proposals only after rational ray or integer Farkas checks."""
    from itertools import combinations
    from math import isqrt
    from fractions import Fraction as R
    import sympy as sp
    import numpy as np
    from dag_turn27_trackA_lab import (masks,codes,lex,interval,free,reach,
                                        cone,optimize,rational_ray,safe_cert,gap)
    from collections import Counter
    def column(g,L,E):
        p=optimize(g,L,E)
        if not p.success:
            assert safe_cert(L,E)
            return None
        w=rational_ray(L,E,np.r_[1,p.x])
        assert w[0]>0 and min(L@w)>=0 and not any(E@w)
        if g["d"][0]@w:
            return w
        assert safe_cert(L,E,g["d"][0])
        return None
    def partner(A):
        n=len(A)
        assert free(A,3) and reach(A,n).all()
        U=(sp.eye(n)+3*sp.Matrix(A)).inv()
        return U.T*(sp.eye(n)+3*sp.Matrix(gap(A)))*U
    def mixed(T,C):
        # Normalized entries may be irrational. The score is V + sqrt(W).
        # Use rational tests for strictness and a certified decimal interval.
        for u,v,w in combinations(C,3):
            for i,j,k in ((u,v,w),(v,u,w),(u,w,v)):
                a,b,c=T[i,j],T[j,k],-T[i,k]
                if min(a,b,c)<=0: continue
                x,y,z=T[i,i],T[j,j],T[k,k]
                if min(x,y,z)<=0:continue
                A,B,H,G=a*a/(x*y),b*b/(y*z),c*c/(x*z),a*b*c/(x*y*z)
                if A+B+H+2*G>=1: continue
                W=A*B+H+2*G
                V=A+B+G
                assert V<1
                rad=R(W)
                bound=R(V)+R(isqrt(rad.numerator*10**20//rad.denominator),10**10)
                yield (i,j,k),bound,W>(1-V)**2,(A,B,H,G)
    seed=masks((64,65,11,19,35,7,128,60))
    def blocks(S):
        return lex(seed,[interval(4 if i in S else 1) for i in range(8)])
    cnt=Counter()
    best={}
    def bigger(one,two):
        # Compare two signed sums of a rational and a positive square root.
        A,B,H,G=one
        a,b,h,g=two
        d=A+B+G-(a+b+g)
        W,w=A*B+H+2*G,a*b+h+2*g
        if d<0:
            z=W-w-d*d
            return z>0 and z*z>4*d*d*w
        if not d:return W>w
        z=w-W-d*d
        return z<0 or z*z<4*d*d*W
    def update(key,T,C,S,J=()):
        trials=list(mixed(T,C))
        if not trials:return
        cnt[key,'graphs']+=1
        cnt[key,'triples']+=len(trials)
        if any(a[2] for a in trials):cnt[key,'overgraphs']+=1
        cnt[key,'over']+=sum(1 for a in trials if a[2])
        for R0,b,o,values in trials:
            if key not in best or bigger(values,best[key][-1]):
                best[key]=(b,S,J,R0,values)

    # Replay all 36 prior substitutions, including exact tests for all
    # unassigned triples and for the six individually strict faces.
    for r in (1,2):
        for S in combinations(range(8),r):
            A=blocks(S)
            T=partner(A)
            assert sum(T)==R(2576,1681)>1
            g,L,E=cone(A,3,'Q')
            assert column(g,L,E) is not None
            pairs=[i for i in range(len(A)) if all(
                column(g,L,np.vstack([E,g[typ][i]])) is not None for typ in 'sy')]
            update('all',T,range(len(A)),S)
            update('flex',T,pairs,S)
            J=[1+3*int(0 in S)+j for j in range(4 if 1 in S else 1)]
            for i in J:
                assert safe_cert(L,np.vstack([E,g['s'][i]]))
            assert safe_cert(L,np.vstack([E,g['y'][J]]),g['d'][0])
    def check_counts(key,expected):
        counts=tuple(cnt[key,k] for k in ('graphs','triples','overgraphs','over'))
        assert counts==expected
        print('Conditioning',key,'charts, triples, crossing charts, crossings',counts,
              'maximizer',best[key][1:4],flush=True)
    check_counts('all',(36,2652,28,88))
    check_counts('flex',(30,560,0,0))

    # Explicit crossings. The extra constraints certify positivity of all
    # input masses and all six partners simultaneously on another strict ray.
    for a in (283,273,275):
        A=masks((64,65,779,275,35,7,128,828,19,a))
        g,L,E=cone(A,3,'Q')
        J,K,R0=([9],[],[4,0,8]) if a==273 else ([9],[],[2,0,8]) if a==283 else ([3,9],[0,4,5,7,8],[1,6,2])
        E1=np.vstack([E,g['y'][J],g['s'][K]])
        T=partner(A)
        U=T-T[:,J]*T[J,J].inv()*T[J,:]
        (triple,bound,over,values),=list(mixed(U,R0))
        assert list(triple)==R0 and over
        M=U[R0,R0]
        if a==283:
            assert sum(U)==R(60696024,39075209) and M.det()==R(272701,312601672)
            assert R(1326,1000)<bound<bound+R(1,10**10)<R(1328,1000)
            deficits=[]
            for i in R0:
                for t in "sy":
                    x=column(g,L,np.vstack([E1,g[t][i]]))
                    deficits.append(R(int(g["d"][0]@x),int(x[0])))
            assert deficits==[R(3055,967029),R(7903,783915),R(113,10893),
                              R(113,10893),R(3445,390439),R(113,10893)]
        elif a==273:
            assert sum(U)==R(44266929,23332739) and M.det()==R(26230663,46665478)
            assert R(1004,1000)<bound<bound+R(1,10**10)<R(1005,1000)
            deficits=[]
            for i in R0:
                for t in 'sy':
                    x=column(g,L,np.vstack([E1,g[t][i]]))
                    deficits.append(R(int(g['d'][0]@x),int(x[0])))
            assert deficits==[R(5,3717),R(5,2253),R(5,2253),R(5,2253),R(3,2675),R(5,2253)]
        else:
            assert sum(U)==R(684419,447709) and M.det()==R(305983,71633440)
            assert R(1179,1000)<bound<bound+R(1,10**10)<R(1181,1000)
            c=(U*sp.ones(10,1))[R0,:]
            assert c+M[:,0]/2==sp.Matrix([0,4,1])/16
        L1=np.vstack([L,10**5*g['t']-g['b'],10**5*g['s'][R0]-g['b'],
                        10**5*g['y'][R0]-g['b']])
        x=column(g,L1,E1)
        assert x is not None
        assert safe_cert(L,np.vstack([E,g['s'][1]]))
        assert safe_cert(L,np.vstack([E,g['y'][1]]),g['d'][0])
        print("threshold",a,"strict ray",list(x),flush=True)

    # Toggle any arc touching the duplicate and inspect all four price
    # assignments on it and its model. Search all unassigned triples,
    # then leave only the crossing triple free by fixing all other slacks.
    base=masks((64,65,779,275,35,7,128,828,19,275))
    candidates=[base]
    for i in range(9):
        for j,k in ((9,i),(i,9)):
            W=base.copy()
            W[j,k]^=1
            if free(W,3) and reach(W,len(W)).all():candidates.append(W)
    for A in candidates:
        g,L,E=cone(A,3,'Q')
        T=partner(A)
        cnt['clones']+=1
        if column(g,L,E) is None:continue
        cnt['strict']+=1
        assert safe_cert(L,np.vstack([E,g['s'][1]]))
        assert safe_cert(L,np.vstack([E,g['y'][1]]),g['d'][0])
        for J in ([],[3],[9],[3,9]):
            E1=np.vstack([E,g['y'][J]])
            U=T-T[:,J]*T[J,J].inv()*T[J,:] if J else T
            if sum(U)<=1 or column(g,L,E1) is None:continue
            cnt['charts']+=1
            S=codes(A)
            P=[i for i in range(10) if i not in J]
            update('raw',U,P,S,J)
            pairs=[i for i in P if all(
                column(g,L,np.vstack([E1,g[typ][i]])) is not None for typ in 'sy')]
            update('six',U,pairs,S,J)
            for R0,b,o,values in mixed(U,P):
                if not o:continue
                K=sorted(set(P)-set(R0))
                if column(g,L,np.vstack([E1,g['s'][K]])) is None:continue
                cnt['isolated']+=1
                if 'isolated' not in best or bigger(values,best['isolated'][-1]):
                    best['isolated']=(b,S,J,R0,values)
    assert (cnt['clones'],cnt['strict'],cnt['charts'],cnt['isolated'])==(9,7,27,1)
    check_counts('raw',(26,375,26,91))
    check_counts('six',(11,15,7,9))
    assert best['six'][1:4]==(codes(base)[:-1]+(283,),[9],(2,0,8))
    assert best['isolated'][1:4]==(codes(base),[3,9],(1,6,2))
    print('Conditioning, toggles, strict, charts, isolated',9,7,27,1,flush=True)

    # Uniform strict core, interacting suppliers with a common target,
    # intervening guard layers. Check the shifted certificate on the quotient
    # and its product with heterogeneous strictly packed blocks.
    for q in (3,4,5,7):
        h=q-2
        m=2*q+2
        n=m+6
        A=np.zeros((n,n),dtype=np.int64)
        A[:m,:m]=interval(m,2)
        A[1,3]=0
        A[m-1,m]=1
        for i in range(m,m+5):A[i,i+1]=1
        A[m+3:,:3]=1
        assert free(A,q) and reach(A,n).all()
        # Scale both outer measures by mq, so xi=h*e0 in these units.
        p=np.r_[np.full(m,q,dtype=np.int64),np.zeros(6,dtype=np.int64)]
        v=p.copy()
        v[0]-=h
        blocks0=[interval(q+2) if i in (0,m-1,m+1,m+4) else interval(1)
                 for i in range(n)]
        for G,u,w in ((A,v,p),(lex(A,blocks0),*[np.array(
                [mass*((q+2)//len(D)) for mass,D in zip(row,blocks0) for _ in D])
                for row in (v,p)])):
            assert free(G,q)
            I=np.eye(len(G),dtype=np.int64)
            B=I+q*G
            assert min(u)>=0 and max(B@u)<=sum(w)
            assert min((h*I+q*gap(G))@u-h*B.T@w)>=0
    print('Shifted core certificates and heterogeneous substitutions verified',flush=True)


from fractions import Fraction as Rat
from itertools import combinations, product
import numpy as np
import sympy as sp
from dag_controls import masks, lex, interval
from dag_turn14_trackA_lab import free, reach, gap


def block_game(A, q):
    n = len(A)
    C = np.ones_like(A)-np.eye(n, dtype=np.int64)
    return np.block([[A-C, (q-1)*A], [(q-1)*A.T, A.T-C]])


def game_lab():
    # A scaled three-cycle matrix is an algebra control, not a legal graph.
    R = sp.diag(5, sp.Rational(1, 5), 1)
    C = sp.Matrix(interval(3))
    K = 100*R*(2*C-C.T)*R.inv()
    H = K.inv()
    r, l = H*sp.ones(3, 1), H.T*sp.ones(3, 1)
    assert min(H)>0 and (r[0]+2*l[0])/(l[1]+2*r[1]) == 1
    for v in (2, 3):
        x, z = H.T*sp.Matrix([1,-v,0]), H*sp.Matrix([-v,1,0])
        assert min(x)>0 and min(z)>0 and sum(x)==sum(z)
        for e in product((0,1),repeat=3):
            if v==2 and any(e):continue
            E = sp.diag(*e)
            a,b = K.T*x+2*E*(z-x),K*z+2*E*(x-z)
            assert max(a+2*b)<=0 and max(2*a+b)<=0
    # Exact quotient transfer, geometry, and cyclic interval aggregation.
    for q in (3,4,5,7,10):
        k,h,n = q-1,q-2,q+1
        C = sp.Matrix(interval(n))
        R = (sp.eye(n)+q*C).inv()
        assert R[0,0]==1/(1-(-sp.Integer(q))**n)
        a,b = sp.Integer(5),sp.Integer(-2)
        g = sp.Integer(30)*n
        f = g+q*(a-b)/(2*k*n)
        U = f*sp.ones(n,1)/n-a*R[:,0]
        V = g*sp.ones(n,1)/n-b*R.T[:,0]
        assert min(U)>0 and min(V)>0 and min(k*U-V)>0 and min(k*V-U)>0
        T,P = sum(k*V-U)/(q*h),sum(k*U-V)/(q*h)
        assert f-q*T==g-q*P==(a+b)/(2*n)
        assert (sp.eye(n)+q*C)*U+a*sp.eye(n)[:,0]==f*sp.ones(n,1)
        assert (sp.eye(n)+q*C.T)*V+b*sp.eye(n)[:,0]==g*sp.ones(n,1)
        shapes=[interval(1+q*(i%3),i%3) for i in range(n)]
        A=lex(interval(n),shapes)
        assert free(A,q)
        t=sp.Matrix([1+i*i for i in range(n)])
        p=sp.Matrix([1+(3*i+1)%7 for i in range(n)])
        u,v=t+k*p,p+k*t
        def lift(d,share):
            return sp.Matrix([w/(len(J) if share else 1) for w,J in zip(d,shapes) for _ in J])
        E=sp.diag(*[sp.Rational(1,len(J)) for J in shapes])
        s=sp.Rational(k,h)*((sum(u)-sum(v))*sp.ones(n,1)+E*(v-u))
        K=sp.eye(n)+q*C-sp.ones(n)
        lhs=q*sp.Matrix(block_game(A,q))*lift(t,True).col_join(lift(p,True))
        assert lhs==lift(K*u+s,False).col_join(lift(K.T*v-s,False))
        # Verify the product dual on mixed orientations in a balanced quotient.
        cell=masks((2,0))
        blocks=[cell if i%2 else cell.T for i in range(n)]
        G=lex(interval(n),blocks)
        x=np.concatenate([np.array([0,1]) if i%2 else np.array([1,0]) for i in range(n)])
        assert free(G,q) and max(block_game(G,q).T@np.r_[x,1-x])<=0
    # The depth recurrence and the two leading diagonal identities.
    g,rho,k,L=sp.symbols('g rho k L')
    ds=g/(1-rho)
    assert sp.cancel(g+rho*(ds+(k-ds)*L)-ds-(k-ds)*rho*L)==0
    a,b,c=sp.symbols('a b c')
    D=1-a*a-b*b-c*c-2*a*b*c
    z=a*a+b*b+a*b*c-1
    Q=(z-a*b-c)*(z+a*b+c)
    full=sp.Matrix([[1-b*b,-a-b*c,0],[-a-b*c,1-c*c,-b-a*c],[0,-b-a*c,1-a*a]])
    two=sp.Matrix([[1,-a,0],[-a,1,-b-a*c],[-c-a*b,0,D]])
    assert sp.expand(full.det()-Q)==sp.expand(two.det()-Q+b*(b+a*c)*z)==0
    print('Inverse algebra control, cycle matching, interval scores, product dual OK',flush=True)


def path_lab():
    samples=0
    for q in (5,6,7,8,11):
        N,h=q//2+1,q-2
        i=2*N
        n=i+q
        A=np.zeros((n,n),dtype=np.int64)
        A[:i,:i]=interval(i)
        A[i,:i:2]=1
        A[1,i+1]=1
        for j in range(i+1,n):A[j,j+1 if j+1<n else i]=1
        assert free(A,q) and reach(A,n).all()
        for row in A:
            J=np.flatnonzero(row)
            assert not A[np.ix_(J,J)].any()
        F=gap(A)
        # Exhaust the only two branching rows: the apex and b_0.
        for head,other in product(np.flatnonzero(A[i]),np.flatnonzero(A[1])):
            sigma=A.argmax(axis=1)
            sigma[i],sigma[1]=head,other
            target=(head+2)%i
            x=np.eye(n,dtype=np.int64)[i]+np.eye(n,dtype=np.int64)[target]
            assert x@F@x==0 and (A@x)[target]==0 and A[i,target]
            W=np.zeros(n,dtype=np.int64)
            y=x.copy()
            for _ in range(h):
                y=np.array([sum(y[sigma==a]) for a in range(n)])
                W+=y
            assert W@A@x>=1 and sum(W)==2*h
            samples+=1
        # Every outgoing neighborhood is an induced path. The unit and
        # adjacent-pair tests leave a single possible destination at i.
        b,i=q,2*q
        n=2*q+1
        A=np.zeros((n,n),dtype=np.int64)
        for j in range(i):A[j,j+1]=1
        A[b:i,0]=1
        A[i,:q]=1
        assert free(A,q) and reach(A,n).all()
        sigma=[]
        for row in A:
            J=np.flatnonzero(row)
            H=A[np.ix_(J,J)]
            assert H.sum()==len(J)-1 and max(H.sum(0))<=1 and max(H.sum(1))<=1
            assert not np.any(H&reach(H,len(H)).T)
            last,=J[H.sum(1)==0]
            sigma.append(last)
        assert sigma[i]==q-1 and sigma[q-1]==b
        F=gap(A)
        assert [j for j in range(n) if (A[j]<=F[i]).all()]==[q-1]
        assert A[q-1,b] and F[i,b] and h>2 and q*h>8
        x=np.eye(n,dtype=np.int64)[i]+np.eye(n,dtype=np.int64)[0]
        y=x.copy()
        W=np.zeros(n,dtype=np.int64)
        for _ in range(h):
            y=np.array([sum(y[np.array(sigma)==a]) for a in range(n)])
            W+=y
        assert x@F@x==0 and W@A@x>=1 and (A@x)[0]==0
        x=np.eye(n,dtype=np.int64)[i]+np.eye(n,dtype=np.int64)[b]
        assert x@F@x==2 and q*h*(A@x)[q-1]**2>4*(x@F@x)
        m=2*h+3
        A=lex(interval(q+1),[np.zeros((m,m),dtype=np.int64)]+[interval(1)]*q)
        assert free(A,q)
        y=np.r_[np.ones(m,dtype=np.int64),np.zeros(q,dtype=np.int64)]
        W=0*y
        for _ in range(h):
            y=A.T@y
            W+=y
        assert W@W==h*m*m
    # An irregular graph with a transitive triangle on the anchors.
    for q in (3,4,5,7,9):
        h=q-2
        n=q*(q+2)
        A=interval(n)
        J=np.arange(0,n,q)
        A[np.ix_(J,J)]=np.triu(np.ones((len(J),len(J)),dtype=np.int64),1)
        P=interval(n,h)
        assert free(A,q) and reach(A,h)[P.astype(bool)].all()
        assert (P.sum(0)==h).all() and (P.sum(1)==h).all()
        assert np.all(P@A<=gap(A)) and np.all(A@P<=gap(A))
    print('All selector obstructions',samples,'and spaced-anchor certificates OK',flush=True)


def contacts_lab():
    # Enumerate every local incidence type meeting the exact dual bound.
    count=0
    for q in (3,4,5,7):
        k=q-1
        for l in range(q+1,2*q+9):
            for a0 in range(l//2+1):
                b=1-Rat(a0,l)
                X=Rat(k,k*k-1)*(1+b-Rat(k*k+2,l))
                Z=b+X/k
                if X<0:continue
                assert X+Rat(3*k,l)<=X+k and k*X+Rat(k*k+2,l)==1+Z
                for a in range(a0+1):
                    assert k*(Z+Rat(a,l))<=k+X and Z+Rat(a,l)<=Z+1
                for a in range(l+1):
                    for r in range(l+1-a):
                        for apex_exit in (0,1):
                            if a+k*k*r<=l*(1+Z-k*X*apex_exit):
                                assert Rat(k*(a+r),l)+X*apex_exit<=k+X
                                assert Rat(a+k*k*r,l)+k*X*apex_exit<=1+Z
                                count+=1
    # Full rows for a square, pentagon and a nearly complete contact.
    for l in (4,5,6,13,23):
        n=l+4
        A=np.zeros((n,n),dtype=np.int64)
        i,v,f,g=l,l+1,l+2,l+3
        A[:l,:l]=interval(l)
        A[i,:l]=1
        A[v,i]=A[f,g]=A[g,v]=1
        C=list(range(l))
        if l<6:
            A[:2*l//3,f]=1
            marks=C
            beta=[v]
        else:
            A[5:l,f]=1
            marks=C[:6]
            beta=C
        assert free(A,3) and reach(A,n).all()
        assert all(sum(int(A[j,k]+A[k,j]) for j,k in combinations(S,2))<6
                   for S in combinations(range(n),4))
        F=gap(A)
        alpha=np.array([Rat(int(j in marks),len(marks)) for j in range(n)])
        B=np.array([Rat(int(j in beta),len(beta)) for j in range(n)])
        a0=max((A@B)[j] for j in np.flatnonzero(A[:,i]))
        assert min((F@B-3*A.T@alpha)[C])>=0
        assert min((F@B+1-a0-3*A.T@alpha)[F[i].astype(bool)])>=0
        assert min((1-A@B-alpha)[C])>=0
        if l in (4,5):
            # Keep two contacts for the direct apex-only dual.
            A[:l,f]=0
            A[:2,f]=1
            X=Rat(2,3)*(2-Rat(6,l))
            Z=1+X/2
            x=np.array([Rat(2,l)]*l+[X,0,0,0])
            z=np.array([Rat(1,l)]*l+[Z,0,0,0])
            assert max(block_game(A,3).T@np.r_[x,z])<=0
    print('Apex exterior types',count,'and weighted contact witnesses OK',flush=True)


def scalar_lab():
    # Algebra controls: these are NOT stationary graph counterexamples.
    counts=[0,0,0]
    for q in range(3,13):
        h,k=q-2,q-1
        Z,X=Rat(101,100),Rat(1,q+2)
        for delta in (Rat(1,1000),Rat(1,100),Rat(1,10)):
            d0=delta/(k*Z)
            d1=k*delta/(h+Z)
            for d in ((3*d0+d1)/4,(d0+3*d1)/4):
                a=k-h*d
                F=(k*delta-(h+Z)*d)/X
                R=(k*Z*d-delta)/X
                assert F>0 and R>0 and F+R>q*h*d
                for ell in [Rat(-1,100),Rat(0),Rat(1,2*q+1),Rat(1,q+1),
                            Rat(1,3),Rat(1,2),Rat(99,100),Rat(1)]:
                    x=R+k*(1-d)*ell
                    if x<=0:continue
                    upper=(F+a*x)/(k*(1-d))
                    if 0<=ell<1:assert upper>k*ell
                    for E in (Rat(0),Rat(1),Rat(1,q+1),Rat(1,2*q+1)):
                        t=x*X
                        lo=max(d0,(t+delta-k*E*X)/(k*(Z-E*X)))
                        hi=min(d1,(k*delta+k*t-k*E*X)/(h+Z+h*t-k*E*X))
                        assert (lo<d<hi)==(ell<E<upper)
                    if ell<Rat(1,q+1):
                        j=(upper.denominator//upper.numerator+1) if ell==0 else 1
                        assert ell<0 or any(ell<Rat(1,1+q*s)<upper for s in (1,2,j))
                        counts[0]+=1
                    elif ell<1:
                        lo=(1+x-R)/q
                        hi=min((q-k*d)/q,(F+a*x)/k)
                        assert lo<hi
                        r=(lo+hi)/2
                        assert q*r>1+x-R and 1+k*r>1+x-R
                        assert q*(a-k*r)>=a-k*r>a-F-a*x
                        counts[1]+=1
                    else:
                        assert 1+x-R>=q-k*d and 1-k*d/q>Rat(1,2)
                        counts[2]+=1
    q,k,h=3,2,1
    Z,X,delta,d=Rat(101,100),Rat(1,5),Rat(1,125),Rat(3,500)
    t=((q*Z+h)*(Z-1)+h*delta)/(2*X)
    F,R=(k*delta-(h+Z)*d)/X,(k*Z*d-delta)/X
    x=t/X
    a=k-h*d
    ell,upper=(x-R)/(k*(1-d)),(F+a*x)/(k*(1-d))
    assert Rat(1,4)<ell<upper<1
    r=((1+x-R)/q+min((q-k*d)/q,(F+a*x)/k))/2
    for m in (4,7,10,31,100):
        G=lex(masks((2,0)),[interval(1),interval(m,(m-1)//q)])
        T=np.array([Rat(0)]+[d/(q*m)]*m)
        P=np.array([r]+[((q-k*d)/q-r)/m]*m)
        assert free(G,q) and min(T)>=0 and min(P)>=0
        if min(q*(G@(T+k*P)+T))>a-F-a*x and min(q*(G.T@(P+k*T)+P))>1+x-R:
            break
    else:raise AssertionError("split cell did not meet both margins")
    print('Reciprocal gap',ell,upper,'filled at lower size',m,'scalar cases',counts,flush=True)
    Z,X,delta,d=Rat(1001,1000),Rat(2,25),Rat(3,100),Rat(1,10000)
    t=((q*Z+h)*(Z-1)+h*delta)/(2*X)
    assert k*X+k*(Z-X)*k*delta/(h+Z)-delta<t<k*X+q*h*delta
    F0,R0=k*delta-(h+Z)*d,k*Z*d-delta
    alpha=Rat(h,k)*F0-d*d
    F1,R1=F0-Rat(k,h)*alpha,R0+alpha/h
    assert min(F1,R1)>0 and F1+R1>h*d and 0<alpha<h*delta
    assert t-R1-q*alpha<k*(1-d)*X<F1+(k-h*d)*t
    print('Redistribution scalar control',t,alpha,flush=True)
    # Closed-score gain in the signed change and the reverse competitor.
    Q,Z,m,s,X,d,alpha=sp.symbols('Q Z m s X d alpha')
    k,h=Q-1,Q-2
    a=k-h*d
    gamma=Q*Z-1
    W=Z+h*m
    F0=k*(1-m)-(h+Z)*d
    R0=k*Z*d-(1-m)
    assert sp.cancel(a*(1-Z+s)+k*(a*Z-W-alpha)/h-F0+k*alpha/h-a*s)==0
    assert sp.cancel(gamma-W-alpha-s+k*(W+alpha-a*Z)/h-R0-alpha/h+s)==0
    twoXt=Q*Z**2-2*Z-h*m
    assert sp.expand(Q*W**2-2*gamma*W+twoXt-h*m*(gamma**2-Q*twoXt))==0


def deletion_lab():
    controls=[
        (3,2,(14,60,120,112,448,448,896,513,513,3)),
        (4,7,(28,28,56,112,480,960,1920,3840,3584,7168,30720,61440,57347,32775,32775,15))]
    total=0
    for q,i,code in controls:
        h,k=q-2,q-1
        A=masks(code)
        n=len(A)
        assert free(A,q)
        H=[j for j in range(n) if j!=i]
        E=sp.ones(n,1)
        B=sp.eye(n)+q*sp.Matrix(A)
        L=(q*E*E.T-B-B.T)/h
        U=B.inv()
        T=U.T*L*U
        C=T[i,i]
        t=-sum(T[i,:])/C
        z=U*E+t*U[:,i]
        X,Z=z[i],sum(z)
        mu=U.T*L*z
        m=sum(mu)
        assert min(z)>0 and min(mu)==mu[i]==0 and t>0 and C>0 and m>1
        assert 2*X*t==(q*Z+h)*(Z-1)+h*(1-m)
        v=z+h*mu
        gamma=q*Z-1
        assert B.T*v==gamma*E-t*sp.eye(n)[:,i]
        assert L*v==q*m*E-B*mu
        assert v.dot(L*v)==m*gamma**2-2*q*m*X*t
        V=B.extract(H,H).inv()
        p=V*sp.ones(n-1,1)
        L0=L.extract(H,H)
        D=p.dot(L0*p)-m
        assert D==C*(X/U[i,i])**2 and sum(p)>1
        e=U[:,i]
        low=max([-t]+[-z[j]/e[j] for j in range(n) if e[j]>0])
        high=min(-z[j]/e[j] for j in range(n) if e[j]<0)
        I=set(np.flatnonzero(A[:,i]))
        for r in (low,sp.Integer(0),high):
            y=z+r*e
            x,s=y[i],t+r
            assert min(y)>=0 and s>=0 and y.dot(L*y)==m+C*r*r
            for j in H:
                w=y[j]
                S=x+w
                a=int(A[i,j])
                N=set(np.flatnonzero(A[:,j]))-I-{i}
                M=I-set(np.flatnonzero(A[:,j]))-{j}
                c1,d1=sum(y[b] for b in N),sum(y[b] for b in M)
                R=max(0,x-s+q*w*a)
                if R>S:continue
                split=min(S/2,S-R)
                change=C*r*r+2*x*w-2*split*(S-split)+2*w/h*(-k*x-w-s+q*S*a-q*(d1-c1))
                G=A.copy()
                G[j]=A[i]
                G[:,j]=A[:,i]
                G[j,j]=G[i,j]=0
                G[j,i]=1
                assert free(G,q)
                u=y.copy()
                u[j],u[i]=split,S-split
                B1=sp.eye(n)+q*sp.Matrix(G)
                L1=(q*E*E.T-B1-B1.T)/h
                lost=sp.Matrix([q*w*int(b in N) for b in range(n)])
                assert min(B1*u-E+lost)>=0 and min(u)>=0
                assert u.dot(L1*u)-m==change
                assert min(B1*(u+lost)-E)>=0
                total+=1
        # Check the stronger saving, including its positive-part branch,
        # on all positive intervals of the earlier duplicate rays.
        G=A[np.ix_(H,H)]
        for j in range(n-1):
            a=V[:,j]
            w=a-sp.eye(n-1)[:,j]
            g=p[j]-p.dot(L0*a)
            curvature=a.dot(L0*a)-2*w[j]
            assert min(p)>0
            upper=min(-p[b]/w[b] for b in range(n-1) if w[b]<0)
            epsilons=[upper/2,upper]
            if curvature>0 and 0<g/curvature<upper:
                epsilons.append(g/curvature)
            graph=lex(G,[masks((2,0)) if b==j else interval(1) for b in range(n-1)])
            assert free(graph,q)
            B1=sp.eye(n)+q*sp.Matrix(graph)
            L1=(q*E*E.T-B1-B1.T)/h
            for eps in epsilons:
                old=p+eps*w
                S=old[j]+eps
                r=min(eps,S/2)
                u=sp.Matrix(list(old[:j])+[r,S-r]+list(old[j+1:]))
                assert min(u)>=0 and min(B1*u)>=1
                assert u.dot(L1*u)-m==D-2*g*eps+curvature*eps**2-max(sp.S.Zero,eps-old[j])**2/2
    print('Deletion and reallocation checks on nonfailing controls',total,flush=True)


if __name__=='__main__':
    game_lab()
    path_lab()
    contacts_lab()
    scalar_lab()
    deletion_lab()
    conditioning_lab()
    print('Turn 36 Track A: all exact checks passed',flush=True)

