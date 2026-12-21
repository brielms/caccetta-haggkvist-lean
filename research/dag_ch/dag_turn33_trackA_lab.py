"""Turn 33 Track A. Offline verification, with exact primal and dual checks.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn33_trackA_lab.py
"""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations
import numpy as np
from dag_controls import controls, masks, lex, interval, circulant
from dag_turn14_trackA_lab import free, reach, gap, prime, saturate
from dag_turn17_trackA_lab import fixtures
from dag_turn30_trackA_lab import ship_qp, ship_segment
from dag_turn31_trackA_lab import (badrows, lp, edge_matrix31, dual31, poly_cover31,
                                    canon31, kfree31)


def relax_reps33():
    A=dict(fixtures())['Relax14']
    assert free(A,3) and len(A)==14
    out={}
    for bits in range(1,1<<len(A)):
        if bits.bit_count()<5:continue
        J=[i for i in range(len(A)) if bits>>i&1]
        H=A[np.ix_(J,J)]
        if not badrows(H) or not prime(H): continue
        key=canon31(H)
        if key not in out:out[key]=[H,0,J]
        out[key][1]+=1
    return list(out.values())

def relax33():
    A=dict(fixtures())['Relax14']
    assert np.array_equal(A,masks((7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256)))
    O=relax_reps33()
    assert (len(O),sum(v for H,v,J in O))==(569,1227)
    stats=Counter()
    for H,v,J in O:
        stats.update(poly_cover31(H))
    assert stats==Counter(direct=1058,batch=78,single=74)
    print('Relax14',len(O),'representatives, intervals',stats,flush=True)
    S=[0,1,2,6,8,13]
    G=A[np.ix_(S,S)]
    assert np.array_equal(G,masks((6,36,32,51,1,16)))
    assert free(G,3) and prime(G) and kfree31(G) and badrows(G)==1
    i,j,F,L,N=edge_matrix31(G)
    w={(0,1):4,(1,5):4,(3,3):2,(4,0):4,(5,4):5}
    y=np.array([w.get(e,0) for e in zip(i,j)],int)
    K=16*F+12*L+9*N
    assert sum(y)==19 and (K@y).tolist()==[-21,-57,-21,-69,-33,-33,-9,-9,-9,-45,-459,-18,-9,-33,-42,-42,-33]
    assert poly_cover31(G)==Counter(single=1,direct=1)
    print("Strict unsigned move separation",w,max(K@y),flush=True)


def acyclic_out33(A):
    for row in A:
        J=np.flatnonzero(row)
        D=A[np.ix_(J,J)]
        if len(D) and np.any(D & reach(D,len(D)).T):
            return False
    return True


def covers33():
    """Search complete one-vertex extensions, and replay singleton line certificates."""
    import numpy as np
    import sympy as sp
    from collections import Counter
    from dag_controls import interval, masks, lex
    from dag_turn14_trackA_lab import prime, free, saturated, saturate, reach, gap

    def parents(q, rng):
        for d in range(2, 19//q+1):
            m=q*d
            A=interval(m+1,d)
            D=lex(interval(m-q+1,d-1),[interval(q+1)]+[interval(1)]*(m-q))
            yield A[:m,:m].copy()
            yield D[:m,:m].copy()
            yield D[1:,1:].copy()
            yield interval(m)
            for j in range(66):
                if j%5==0:
                    G=interval(m)
                elif j%5==1:
                    G=interval(m+1)
                else:
                    G=(A if j%2 else D).copy()
                    for _ in range(1+j%4):
                        x,y=map(int,rng.choice(np.argwhere(1-np.eye(m+1,dtype=int)-G)))
                        G[y,reach(G,q-2)[:,x]]=0
                        G[x,y]=1
                G=saturate(G,q,rng)
                if len(G)>m:
                    k=int(rng.integers(m+1))
                    P=[x for x in range(m+1) if x!=k]
                    G=G[np.ix_(P,P)]
                yield G

    def masks33(X):
        return [int.from_bytes(r,'little') for r in np.packbits(X,axis=1,bitorder='little')]

    def extensions(A,q):
        # All maximal separated nonempty external sides by unions of radius-h balls.
        R=masks33(reach(A,q-2))
        m=len(A)
        allbits=(1<<m)-1
        unions={0}
        for r in R:
            unions |= {s|r for s in unions}
        for s in sorted(unions):
            if not s or s==allbits: continue
            inn=allbits^s
            out=sum(1<<j for j,r in enumerate(R) if not r&inn)
            yield inn,out

    def search(q):
        rng=np.random.default_rng(330400+q)
        seen=set()
        stats=Counter()
        for H in parents(q,rng):
            key=H.tobytes()
            if key in seen: continue
            seen.add(key)
            assert free(H,q)
            stats['parents']+=1
            n=len(H)+1
            W=np.zeros((n,n),dtype=np.int64)
            W[:-1,:-1]=H
            for inn,out in extensions(H,q):
                W[:-1,-1]=[(inn>>j)&1 for j in range(n-1)]
                W[-1,:-1]=[(out>>j)&1 for j in range(n-1)]
                stats['extensions']+=1
                if not saturated(W,q): continue
                assert free(W,q)
                if not reach(W,n-1).all(): continue
                stats['strong_sat']+=1
                ispr=prime(W)
                stats['prime_sat']+=int(ispr)
                # Modulo q^8 the geometric finite sum is the exact inverse.
                u=np.ones(n,dtype=np.int64)
                for _ in range(7):
                    u=(1-q*(W@u))%(q**8)
                if (int(u.sum())-1)%q**8: continue
                stats['screen']+=1
                B=sp.eye(n)+q*sp.Matrix(W)
                U=B.inv()
                E=sp.ones(n,1)
                p,l=U*E,U.T*E
                if sum(p)!=1: continue
                assert B*p==B.T*l==E and sum(l)==1
                stats['tight']+=1
                if min(p)<=0 or min(l)<=0:
                    assert not ispr and p!=l and q==3 and n==16
                    continue
                stats['positive']+=1
                if ispr:
                    stats['prime_positive']+=1
                if p!=l:
                    print(q,'UNBALANCED',masks33(W),p.T,l.T,flush=True)
                    stats['unbalanced']+=1
        print('cover complete extension search',q,stats,flush=True)
        return stats
    for q in (3,4):
        stats=search(q)
        assert tuple(stats[key] for key in ('parents','extensions','strong_sat','prime_sat',
            'screen','tight','positive','prime_positive','unbalanced'))=={
            3:(341,79635,24267,12055,25,18,17,5,0),
            4:(208,11864,3723,588,10,10,10,3,0)}[q]
    def boundary(A,q,i):
        n=len(A)
        h=q-2
        H=[j for j in range(n) if i!=j]
        E=sp.ones(n,1)
        B=sp.eye(n)+q*sp.Matrix(A)
        L=(q*E*E.T-B-B.T)/h
        V=B.extract(H,H).inv()
        PH=sum(V)
        U=B.inv()
        T=U.T*L*U
        C=T[i,i]
        t=-sum(T[i,:])/C
        e=U[:,i]
        z=U*E+t*e
        X=z[i]
        m=z.dot(L*z)
        Z=sum(z)
        beta=1/U[i,i]
        b=t-beta*X
        c=C*beta**2
        assert C>0 and q*X<1 and min(z)>0 and t>0
        assert c*h==q*(Z-PH)**2/X**2-2*beta
        d=sp.Rational(1,2)
        def f(a):
            u=min(a,d)
            return 2*u*(1-u)
        def phi(rho):
            return f((t-b*rho)/X)-c*rho**2
        p=z-X*beta*e
        assert sum(p)==PH and p[i]==0
        assert free(A,q) and reach(A,n-1).all()
        assert sum(T)>m>1 and Z>1 and PH>1
        assert min((T*E+t*T[:,i])[j] for j in H)>0
        assert phi(0)>0 and phi(1-q*X)<0
        assert all(phi(z[j]/p[j])<0 for j in H)
        # No real R for these nonfailing local minima. Test the centre and
        # BOTH boundaries of the actual feasible free line instead.
        low=max([-t]+[-z[j]/e[j] for j in range(n) if e[j]>0])
        high=min(-z[j]/e[j] for j in range(n) if e[j]<0)
        assert low<0<high
        for r in (low, 0, high):
            y=z+r*e
            x=y[i]
            s=t+r
            assert y.dot(L*y)==m+C*r*r and s==b+beta*x
            assert min(y)>=0 and s>=0
            if x>0:
                rho=1-X/x
                assert (1-rho)*y==z-rho*p
                assert phi(rho)*x*x==x*x*f(s/x)-C*r*r
            M=(sum(y)-x)/(n-1)
            for k in range(1,n):
                v=min(k*x/(k+1),s)
                rhs=C*r*r+m*(1-max(0,1-q*k*M)**2)-k*M*M
                assert 2*x*v-(1+sp.Rational(1,k))*v*v<=rhs
        # Solve the corrected deletion parabola and recheck the actual
        # graph including the transitive duplicate and all coverage rows.
        G=A[np.ix_(H,H)]
        L0=L.extract(H,H)
        j=H.index({3:0,4:4}[q])
        w=V[:,j]-sp.eye(n-1)[:,j]
        p0=V*sp.ones(n-1,1)
        assert p0==p.extract(H,[0]) and min(p0)>0
        K=V[:,j].dot(L0*V[:,j])-2*w[j]
        g=p0[j]-p0.dot(L0*V[:,j])
        assert K>0 and g>0
        eps=g/K
        v=p0+eps*w
        AA=lex(G,[masks((2,0)) if b0==j else interval(1) for b0 in range(n-1)])
        y=sp.Matrix(list(v[:j])+[eps]+list(v[j:]))
        assert free(AA,q) and min(y)>0 and min((sp.eye(n)+q*sp.Matrix(AA))*y)==1
        L1=sp.eye(n)+sp.Rational(q,h)*sp.Matrix(gap(AA))
        value=y.dot(L1*y)
        assert value==m+c*X**2-2*g*eps+K*eps**2 and 1<value<m
        print('corrected deletion q,i,j,m0,m,PH,eps,new',q,i,H[j],sum(T),m,PH,eps,value,flush=True)

    boundary(masks([14,60,120,112,448,448,896,513,513,3]),3,2)
    boundary(masks([28,28,56,112,480,960,1920,3840,3584,7168,30720,61440,57347,32775,32775,15]),4,7)

    # Formal checks of the directional envelope and the two signed endpoints.
    P,q,t,b,X,c,r,a=sp.symbols('P q t b X c r a')
    h=q-2
    beta=(t-b)/X
    x=X+r
    rho=r/x
    assert sp.cancel((1-rho)*(t+beta*r)-(t-b*rho))==0
    assert sp.cancel(x**2*c*rho**2-c*r**2)==0
    assert sp.cancel((1-rho)*(P+a*x)-(P+a*X-rho*P))==0
    pj,lj,Vjj=sp.symbols('pj lj Vjj')
    g=(q-1)*(pj-lj)/h
    K=(q*lj**2-2*(q-1)*Vjj+2*h)/h
    assert sp.expand(sp.cancel(h*(K*pj-2*g*(1-Vjj))
                              -2*(q-1)*lj*(1-Vjj)+pj*(2-q*lj**2)))==0


def linear33():
    """Mixed SPD triples, strict columns, the original batch and charged cores."""
    from itertools import combinations
    from fractions import Fraction as Fr
    import numpy as np
    import sympy as sp
    from dag_turn27_trackA_lab import (masks, codes, lex, interval, reach, free,
        gap, cone, optimize, rational_ray, safe_cert, prime)

    # Algebra of the three-pair necessary condition. The pivot J={2,3}
    # follows by interchanging the two outer labels in the {1,2} identity.
    a,b,c=sp.symbols("a b c")
    D=1-a*a-b*b-c*c-2*a*b*c
    Q=(1-a*a)*D-(b+a*c)**2*(1-b*b)
    all_chart=sp.Matrix([[1-b*b,-a-b*c,0],
                         [-a-b*c,1-c*c,-b-a*c],[0,-b-a*c,1-a*a]])
    two_chart=sp.Matrix([[1,-a,0],[-a,1,-b-a*c],[-c-a*b,0,D]])
    z=a*a+b*b+a*b*c-1
    assert sp.expand(Q-all_chart.det())==sp.expand(Q-(z-a*b-c)*(z+a*b+c))==0
    assert sp.expand(two_chart.det()-Q+b*(b+a*c)*z)==0

    def matrices(A,J=()):
        assert free(A,3) and reach(A,len(A)).all()
        I=sp.eye(len(A))
        U=(I+3*sp.Matrix(A)).inv()
        T=U.T*(I+3*sp.Matrix(gap(A)))*U
        if J:T-=T[:,J]*T[J,J].inv()*T[J,:]
        assert T==T.T
        return T

    def mixed(T,R):
        M=T[R,R]
        return (M[0,1]>0 and M[0,2]<0 and M[1,2]>0 and
                all(M[:i,:i].det()>0 for i in (1,2,3)))

    def ray(g,L,E):
        result=optimize(g,L,E)
        if not result.success:
            assert safe_cert(L,E)
            return None
        x=rational_ray(L,E,np.r_[1,result.x])
        assert x[0]>0 and min(L@x)>=0 and not any(E@x)
        if g['d'][0]@x==0:
            assert safe_cert(L,E,g['d'][0])
        return x

    def faces(A,J,K,R,dead,total,det):
        g,L,E=cone(A,3,'Q')
        T=matrices(A,J)
        assert mixed(T,R) and sum(T)==Fr(*total)>1 and T[R,R].det()==Fr(*det)
        F=np.vstack([E,g['y'][J],g['s'][K]])
        deficits=[]
        for i in R:
            for typ in 'sy':
                x=ray(g,L,np.vstack([F,g[typ][i]]))
                assert x is not None and g['d'][0]@x>0
                deficits.append(Fr(int(g['d'][0]@x),int(x[0])))
        assert set(deficits)=={Fr(5,2253),Fr(5,3321)}
        assert safe_cert(L,np.vstack([E,g['s'][dead]]))
        assert safe_cert(L,np.vstack([E,g['y'][dead]]),g['d'][0])
        print("Six strict faces",codes(A),R,J,K,deficits,flush=True)

    seed=masks((64,65,11,19,35,7,128,60))
    # Outer columns have NO individual mass cap. The external score of
    # block 1 is at least 3/2. This single certificate covers every split.
    g,_,E=cone(seed,3,'Q')
    L=np.vstack([g[k] for k in ('b','t','y','s','d')])
    stacked=np.vstack([L,E])
    w=np.zeros(len(stacked),object)
    w[10],w[17],w[19:23],w[24],w[25]=4800,9360,588,2712,3684
    w[26:]=[5640,-6480,-291,-291,-291,-291,-3108,-192]
    assert min(w[:len(L)])>=0
    assert not any(w@stacked-3580*(2*g['s'][1]-2*g['t'][1]-g['b'][0]))
    law=np.array([4,0,1,1,1,1,4,4],object)
    witness=np.r_[16,law,law]
    assert min(L@witness)>=0 and not any(E@witness) and (w@stacked)@witness==0
    assert not any(16*g['d'][0]+law@g['s']-8*g['y'][1]-law@E)
    assert safe_cert(L,np.vstack([E,g['y'][1]]),g['d'][0])
    print("Uncapped quotient external score 3/2, attained and certified",flush=True)
    one=interval(1)
    four=interval(4)
    def blocks(S):
        return lex(seed,[four if i in S else one for i in range(8)])

    # Targeted search. Split one or two labels by a tight C4. Recompute
    # strict face feasibility for every label, then inspect every triple.
    found=0
    for size in (1,2):
        for S in combinations(range(8),size):
            A=blocks(S)
            T=matrices(A)
            assert sum(T)==Fr(2576,1681)
            g,L,E=cone(A,3,'Q')
            flexible=[]
            for i in range(len(A)):
                for typ in 'sy':
                    x=ray(g,L,np.vstack([E,g[typ][i]]))
                    if x is None or not g['d'][0]@x: break
                else: flexible.append(i)
            if any(mixed(T,[i,j,k]) for u,v,w in combinations(flexible,3)
                   for i,j,k in ((u,v,w),(v,u,w),(u,w,v))):
                found+=1
    assert found==30
    print("Tight substitutions with mixed SPD, all six faces strict",found,"of 36",flush=True)
    A=blocks([2])
    assert codes(A)==(512,513,75,83,99,71,131,259,63,1024,508)
    faces(A,[],[],[2,0,6],1,(2576,1681),(32471,537920))
    B=blocks([0,2])
    assert codes(B)==(4098,4100,4104,4097,4111,607,671,799,575,1055,2079,511,8192,4064)
    faces(B,[5,7],[2,3,12,13],[0,9,1],4,(428646,281111),(1842397,140555500))

    # Only the three displayed pairs remain unassigned. In the original
    # cone a single other face test already forces Y>=1.
    A=masks((64,65,267,275,35,7,128,316,19))
    R=[1,6,4]
    T=matrices(A,[3])
    M=T[R,R]
    assert mixed(T,R) and sum(T)==Fr(478339,313229) and M.det()==Fr(1539743,50116640)
    g,L,E=cone(A,3,'Q')
    x=np.array([10152126,2778483,10205,153462,272100,504654,1325676,2457881,
                2568150,272100,2043348,362465,1413297,0,955803,81630,2824418,
                2460960,0],dtype=object)
    s,y=g['s']@x,g['y']@x
    assert min(L@x)>=0 and not any(E@x) and min(g['t']@x)>0
    assert y[3]==0 and not any(s[[0,2,5,7,8]]) and g['d'][0]@x==10205
    assert min(s[R])>0 and min(y[R])>0
    c0=(T*sp.ones(9,1))[R,:]
    assert c0+M*sp.Matrix([sp.Rational(1,2),0,0])==sp.Matrix([0,4,1])/16
    assert safe_cert(L,np.vstack([E,g['s'][1]]))
    assert safe_cert(L,np.vstack([E,g['y'][1]]),g['d'][0])
    print("Exactly three unassigned, strict, original implication kills",flush=True)

    # The prime Turn 30 seed already has the raw sign pattern at strict Y.
    A=masks((491570,491572,491576,491569,1015904,1016000,1032576,1032960,
             1048079,1047583,1034303,1036351,1040447,1033278,163855,327680,
             917504,262144,524288,16384))
    assert prime(A)
    T=matrices(A)
    g,L,E=cone(A,3,'Q')
    x=ray(g,L,E)
    assert x is not None and g['d'][0]@x>0 and sum(T)>1
    assert mixed(T,[6,0,15])
    print("Prime raw pattern at (6,0,15)",flush=True)

    # Check the charged-core identity and the original face tests. No
    # balancing or common successor of a supplier and its guard is used.
    for q in (3,4,5,6):
        h=q-2
        for width in (1,2,4):
            m=q*width+2
            n=m+6
            A=np.zeros((n,n),dtype=np.int64)
            A[:m,:m]=interval(m,width)
            if width>1:A[1,1+width]=0
            A[m-1,m:m+3]=1
            A[m,m+1]=A[m+1,m+2]=1
            A[m:m+3,m+3:]=np.eye(3,dtype=np.int64)
            A[m+3:,:width+1]=1
            assert free(A,q) and reach(A,n).all()
            I=np.eye(n,dtype=np.int64)
            B=I+q*A
            p=np.r_[np.ones(m,dtype=np.int64),np.zeros(6,dtype=np.int64)]
            C=(h*I+q*gap(A))@p-h*B.T@p
            d=B@p-m
            assert min(C)>0 and min(d[m+3:])==max(d[m+3:])==h
            g,L,E=cone(A,q,'Q')
            assert np.array_equal(-m*h*g['d'][0],h*p@g['s']+C@g['t']-
                                  h*d@g['y']-p@E)
            for i in range(m+3,n):
                b=B[:,0]-B[:,i]
                assert min((q-1)*C+h*(b-I[:,i]))>0 and min(h*b-(q-1)*d)>=0
                assert all(not (A[:,i]<=A[:,j]).all() for j in np.flatnonzero(A[i]))
                assert safe_cert(L,np.vstack([E,g['s'][i]]))
    print("Original one-round charged cores verified",flush=True)



def game33():
    """Simultaneous signed game. LP proposals only, verified integer game caps."""
    import numpy as np
    from collections import Counter
    from fractions import Fraction
    from math import lcm
    from dag_controls import masks, lex, interval
    from dag_turn14_trackA_lab import free, gap, reach, prime, saturate, saturated
    from dag_turn23_trackA_lab import lp, rational_ray
    rng = np.random.default_rng(338411)
    seen, counts, features = set(), Counter(), Counter()
    def solve(M,active):
        b,c = len(M),len(active)
        r = lp(np.r_[np.zeros(c),-1],np.column_stack((-M[:,active],np.ones(b))),
               np.zeros(b),np.array([np.r_[np.ones(c),0]]),[1],
               bounds=[(0,None)]*c+[(None,None)])
        assert r.success
        x = np.zeros(b)
        x[active] = r.x[:-1]
        return -r.fun,x,-r.ineqlin.marginals

    def checked(M,v):
        # Propose an integer row with row @ M <= 0.
        z = np.array([int(round(a*10**10)) for a in v],object)
        if max(z@M)>0:
            f = [Fraction(float(a)).limit_denominator(10**6) for a in v]
            d = lcm(*(t.denominator for t in f))
            z = np.array([int(t*d) for t in f],object)
        if max(z@M)>0:
            n = len(M)
            L = np.column_stack((np.zeros(2*n,int),np.vstack((np.eye(n,dtype=int),-M.T))))
            E = np.r_[-1,np.ones(n,int)][None,:]
            z = rational_ray(L,E,np.r_[1,v])[1:]
        assert min(z)>=0 and sum(z)>0 and max(z@M)<=0
        return z

    def certify(A,q,tag,mode):
        n,k = len(A),q-1
        assert free(A,q) and reach(A,n).all()
        I = np.eye(n,dtype=int)
        M = np.block([[A+I-1,k*A],[k*A.T,A.T+I-1]])
        score,rate,price = solve(M,np.arange(2*n))
        if score>1e-9:
            t,p = np.split(np.array([int(round(a*10**13)) for a in rate],object),2)
            assert min(np.r_[t,p])>=0 and min(M@np.r_[t,p])>0
            for H,y,d in ((A,t,p),(A.T,p,t)):
                u,b = y+k*d,sum(y)+1
                s = H@u+y-b
                assert min(s)>=0 and min(u-y)>=0 and sum(y)<b
                assert max(gap(H)@u+s-q*(q-2)*(H.T@y))<=0
            raise AssertionError((q,A.tolist(),t.tolist(),p.tolist()))
        z = checked(M,price)
        key = (q,min(A.tobytes(),A.T.tobytes()))
        if key not in seen:
            seen.add(key)
            counts[q,tag]+=1
            features[q,'strong primes']+=int(prime(A))
            features[q,'irregular']+=int(np.ptp(A.sum(0))>0 or np.ptp(A.sum(1))>0)
            features[q,'saturated']+=int(saturated(A,q))
            if max(z@M)==0:
                # Check a genuine zero game if the optimizer claims one.
                if score>-1e-9:
                    witness = checked(-M.T,rate)
                    assert min(M@witness)==max(z@M)==0
                    features[q,'zero game']+=1
                    t,p = np.split(witness,2)
                    if not any(t*p):
                        features[q,'zero disjoint']+=1
                    if prime(A):
                        assert not np.ptp(A.sum(0)) and not np.ptp(A.sum(1))
                        features[q,'zero prime']+=1
                    assert (t+k*p)@(M@witness)[:n]+(p+k*t)@(M@witness)[n:]==0
                else:
                    z = np.array([int(round(a*10**14)) for a in price],object)
                    assert min(z)>=0 and max(z@M)<0
        if mode:
            J = np.arange(n)
            side = J%2==0 if mode==1 else J<n//2
            side = np.roll(side,int(rng.integers(n)))
            halo = np.zeros(n,bool)
            if mode==3:
                halo[rng.choice(n,max(1,n//6),replace=False)]=True
            active = np.r_[J[side|halo],n+J[~side|halo]]
            # The full-game certificate covers every restricted support as well.
            assert max(z@M[:,active])<=0
            sub,rate,price = solve(M,active)
            score = .8*sub+.2*score
            features[q,'staggered proposals']+=1
        t,p = np.split(rate,2)
        x,d = np.split(price,2)
        return score,np.outer(x,t+k*p)+np.outer(p+k*t,d)

    def force(A,q,grad):
        n = len(A)
        choices = np.flatnonzero((1-A-np.eye(n,dtype=int)).ravel())
        pool = rng.choice(choices,size=min(18,len(choices)),replace=False)
        b = pool[np.argmax(grad.ravel()[pool]*rng.uniform(.1,1,len(pool)))]
        u,v = divmod(int(b),n)
        Z = A.copy()
        if rng.random()<.5: Z[v,reach(A,q-2)[:,u]]=0
        else: Z[reach(A,q-2)[v],u]=0
        Z[u,v]=1
        if rng.random()<.17:
            Z[rng.random(Z.shape)<.105]=0
        return saturate(Z,q,rng)
    
    def key(A,q):
        return (q,min(A.tobytes(),A.T.tobytes()))

    def glue(A,B,q):
        # A forward dense join. A return via q-1 fresh labels costs q arcs.
        u,v,d = len(A),len(B),q-1
        H = np.zeros((u+v+d,u+v+d),int)
        H[:u,:u],H[u:u+v,u:u+v] = A,B
        H[:u,u:u+v] = rng.random((u,v))<.65
        H[int(rng.integers(u)),u+int(rng.integers(v))]=1
        H[u+int(rng.integers(v)),u+v]=1
        for i in range(u+v,len(H)-1):
            H[i,i+1]=1
        H[-1,int(rng.integers(u))]=1
        return H
    P = masks((962,2020,872,1776,4065,64,128,256,512,1056,2144,4320,485))
    R = masks((7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256))
    for q in (3,4,5,6):
        C = interval(q+1)
        seed = R if q==3 else P if q==4 else interval(2*q+1,2)
        certify(seed,q,'seed',0)
        for mode in range(4):
            B = lex(C,[np.triu(np.ones((u,u),int),1)
                       for u in rng.integers(1,5,len(C))])
            for start,tag in ((glue(seed,C,q),'glue'),(glue(seed,seed.T,q),'glue'),
                              (B,'stagger'),(interval(3*q+1,3),'interval'),
                              (saturate(interval(3*q+4),q,rng),'evolved')):
                A = start
                score,grad = certify(A,q,tag,mode)
                for i in range(125):
                    Z = force(A,q,grad)
                    if key(Z,q) in seen or not reach(Z,len(Z)).all():
                        continue
                    s,g = certify(Z,q,tag,mode)
                    if s>=score or rng.random()<np.exp((s-score)/(.045*np.exp(-i/52))):
                        A,score,grad = Z,s,g
        for n in (2*q+3,3*q+2,4*q+1,5*q+3):
            for rep in range(110):
                H=saturate(interval(n),q,rng)
                H[rng.random((n,n))<rng.uniform(.04,.42)] = 0
                H |= interval(n)
                if not prime(H) or key(H,q) in seen: continue
                mode=1+rep%3
                score,grad=certify(H,q,'prime',mode)
                for _ in range(2):
                    Z=force(H,q,grad)
                    Z[rng.random((n,n))<rng.uniform(.05,.25)] = 0
                    if not reach(Z,n).all() or not prime(Z) or key(Z,q) in seen:
                        continue
                    s,g=certify(Z,q,'prime',mode)
                    if s>=score:
                        H,score,grad=Z,s,g
    assert len(seen)==5312
    assert [[sum(v for (j,w),v in counts.items() if j==q),
             *(features[q,w] for w in ('irregular','strong primes','saturated',
                 'zero game','zero disjoint','zero prime','staggered proposals'))]
            for q in (3,4,5,6)] == [
        [1834,1833,770,1118,222,82,1,1540],
        [1392,1391,581,835,188,43,1,1144],
        [1089,1087,501,616,65,32,2,946],
        [997,995,472,545,39,5,2,871]]
    print("Integer game caps",len(seen),sorted(counts.items()),sorted(features.items()),flush=True)

def radius33():
    """Gradient proposals with exact active-set signs and quartic segments."""
    rng=np.random.default_rng(330202)
    stats=Counter()
    def probes(A,q,tag):
        assert free(A,q) and acyclic_out33(A) and not badrows(A)
        n=len(A)
        W=reach(A,q-2)
        stats[q,tag]+=1
        stats[q,'strong prime']+=int(prime(A) and reach(A,n).all())
        S=np.ones(n,dtype=np.int64)
        a,b=map(int,rng.choice(np.argwhere(A)))
        S[a],S[b]=600,300
        seeds=[S,rng.integers(1,37,n),rng.integers(0,5,n),
               np.maximum(1,np.rint(500*rng.exponential(1,n)**3)).astype(np.int64)]
        if tag=='interval':seeds.append(np.ones(n,dtype=int))
        for z in seeds:
            best=None
            step=1.9
            for it in range(6):
                f,d,g=ship_qp(A,q,z,W)
                assert f>=0,(q,tag,A.tolist(),g)
                stats[q,'QP']+=1
                stats[q,'zero']+=int(f==0)
                score=R(f,int(sum(z))**4)
                if not score:break
                if best is None or score<best[0]:
                    if best and ship_segment(A,q,best[1],best[2],z,d):
                        stats[q,'segments']+=1
                    best=score,z,d,g
                    step=min(7.,step*1.45)
                else:step*=.38
                x=best[1]/sum(best[1])-step*best[3]
                cutoff=max((np.cumsum(np.sort(x)[::-1])-1)/np.arange(1,n+1))
                z=np.rint(10**6*np.maximum(0.,x-cutoff)).astype(np.int64)
    for q in (5,6):
        seen=set()
        for d in (2,4,6):
            B=interval(q*d+1,d)
            probes(B,q,'interval')
            for j in range(3):
                A=B.copy()
                A[(rng.random(A.shape)<.22)&(interval(len(A))==0)]=0
                probes(A,q,'shortcuts')
        for rep in range(8):
            G=lex(interval(q+1),[np.triu(np.ones((d,d),int),1)
                               for d in rng.integers(2,6,q+1)])
            G[rng.random(G.shape)<.15]=0
            probes(G,q,'layer')
        for rep in range(700):
            n=q+6+rep%13
            G=saturate(interval(n),q,rng)
            G[(rng.random(G.shape)<.12)&(interval(n)==0)]=0
            if G.tobytes() in seen or not prime(G) or not acyclic_out33(G):continue
            assert reach(G,n).all()
            seen.add(G.tobytes())
            probes(G,q,'edited')
            if len(seen)==(44 if q==5 else 20):break
        assert len(seen)==(44 if q==5 else 20)
    print("Acyclic outgoing neighborhoods",sorted(stats.items()),flush=True)

    assert [[stats[q,j] for j in ('QP','zero','segments','strong prime')] for q in (5,6)]==[
        [1380,106,879,58],[906,30,612,31]]


def templates33():
    """Two cubic tests for each of two elementary templates."""
    def verify(A,C,D,l,r):
        i,j,F,L,N=edge_matrix31(A)
        co=[F+l*L+l*l*N,2*F+(l+r)*L+2*l*r*N,F+r*L+r*r*N]
        z=np.zeros_like(F)
        M=np.block([[co[0],z],[co[1],co[0]],[co[2],co[1]],[z,co[2]]])
        assert min(C)>=0 and min(D)>=0 and min(sum(C),sum(D))>0
        assert min(M@np.array(list(C)+list(D),object))>=0
    A=lex(interval(4),[interval(1),interval(4),interval(1),interval(1)])
    i,j,*_=edge_matrix31(A)
    keep=~((j==5)&(i>=2)&(i<=4))
    assert free(A,3)
    for l,r,C,D in [
        (0,1,[113,4,4,4,39,0,0,35,35,0,35,0,35,0,97,19,67,89],
             [108,0,36,0,0,0,0,36,0,36,0,36,36,0,108,36,36,108]),
        (1,3,[36,0,0,0,0,0,9,0,0,9,0,9,9,0,36,0,0,36],
             [44,0,0,0,8,0,0,16,14,2,12,4,14,2,52,24,0,56])]:
        z=np.zeros(len(i),int)
        w=z.copy()
        z[keep]=C
        w[keep]=D
        verify(A,z,w,l,r)
    for n in (5,6,9,21):
        A=lex(interval(4),[interval(1),interval(n),interval(1),interval(1)])
        i,j,*_=edge_matrix31(A)
        terms=[(0,0),(0,1),(1,1),(2,2),(2,3),(3,3),(3,0)]
        cells=np.array([0]+[1]*n+[2,3])
        proj=np.array([((cells[i]==x)&(cells[j]==y)&((i==j)|(x!=y))).astype(int)
                       for x,y in terms]).T
        for l,r,C,D in [
             (0,1,[50505,1400,15538,48165,0,20280,47460],
                  [72230,496,12896,56730,0,50220,4960]),
             (1,3,[64105,0,12150,66825,21580,59390,18860],
                  [58515,3888,22368,54435,0,47280,0])]:
            scale=np.array([n,5,5,n,n,n,n])
            verify(A,proj@(scale*C),proj@(scale*D),l,r)
    print('Short-cycle template coefficients passed',flush=True)


def bridge33():
    """Matrix identities and staggered equality. No strict CH example assumed."""
    import sympy as sp
    k,U,V,d,bd,ad,eps,f,g=sp.symbols('k U V d bd ad eps f g')
    c=k/(k-1)
    assert sp.cancel((k+1)*(k*V-U)/(k*k-1)-U-c*(V-U))==0
    D=(bd-ad)/2
    shift=D-bd
    assert sp.expand(-(d-bd)+shift+d+eps*(g-f)-(D+eps*(g-f)))==0
    assert sp.expand(d-ad-shift-d+eps*(f-g)-(D+eps*(f-g)))==0
    # A stationary covering column, with no complementarity required.
    z,mu,s,Z,Y,r,e=sp.symbols('z mu s Z Y r e')
    h=k-1
    a=k-h*r
    H=Z+h*Y
    C=k*e*((1-r)*z-mu)
    out=a*(1+s-Z)+c*(a*Z-H)+c*e*(z+h*mu-a*z)
    inc=(k+1)*Z-1-s-H+c*(H-a*Z)+c*e*(a*z-z-h*mu)
    assert sp.cancel(out-(k*(1-Y)-(h+Z)*r+a*s-C))==0
    assert sp.cancel(inc-(k*Z*r-(1-Y)-s+C))==0
    assert sp.expand(k*a*z-z-h*mu-h*((k+1-k*r)*z-mu))==0
    for q in (3,4,5,6):
        k,h=q-1,q-2
        m=q*h
        G=interval(2*q+1,2)
        n=len(G)
        H=lex(G,[masks((2,0)) for a in range(n)])
        I=np.eye(2*n,dtype=int)
        M=np.block([[I+H-1,k*H],[k*H.T,I+H.T-1]])
        t=np.arange(2*n)%2
        p=1-t
        assert free(H,q) and reach(H,len(H)).all()
        assert not (M@np.r_[t,p]).any() and max(M.T@np.r_[t,p])==0
        for A in (G,H,dict(fixtures())['Relax14'] if q==3 else interval(q+1)):
            l=len(A)
            I=np.eye(l,dtype=int)
            M=np.block([[I+A-1,k*A],[k*A.T,I+A.T-1]])
            W=np.block([[k*I,I],[I,k*I]])
            assert (W@M==M.T@W).all()
            F=gap(A)
            assert (W@M==np.block([[-k*F,m*A-F],[m*A.T-F,-k*F]])).all()
            for it in (1,4):
                t=(3*np.arange(l)**2+it)%17
                p=(2*np.arange(l)+it**2)%13
                u,v=t+k*p,p+k*t
                s,r=np.split(M@np.r_[t,p],2)
                assert (F@u+s+k*r==m*A.T@t).all()
                assert (F@v+r+k*s==m*A@p).all()
                assert m*(t@t-sum(t)**2)+u@F@u==m*t@s-u@(s+k*r)
                assert m*(t@t+p@p-sum(t)**2-sum(p)**2)+u@F@u+v@F@v==-2*(u@s+v@r)
        z=2*q+1
        A=lex(G,[G for _ in range(n)])
        t=np.arange(n)+2
        p=t[::-1].copy()+1
        U,V=t+k*p,p+k*t
        K=np.eye(n,dtype=int)+q*G-1
        for B,w,x,Y in [(A,t,U,K),(A.T,p,V,K.T)]:
            margins=np.repeat(w,z)+B@np.repeat(x,z)-z*sum(w)
            assert (q*margins==np.repeat(z*(Y@x+sum(x)-q*sum(w))+q*w-x,z)).all()
    k,D=sp.symbols('k D')
    for r in range(3):
        assert sp.expand((2*k-3*D)-3*D).subs(k,3*D+r)==2*r
    # A strong short-cycle example for the vertex-contact and layer tests.
    for k in (4,5,6,9,12):
        n=2*k+3
        A=np.zeros((n,n),int)
        A[1:k+1,1:k+1]=interval(k)
        A[0,1:k+1]=1
        for t in range(k):
            A[1+(t+np.arange(k//3))%k,k+1+t]=1
            A[k+1+t,2*k+1+t%2]=1
        A[-2:,0]=1
        assert free(A,3) and reach(A,n).all() and kfree31(A)
        assert badrows(A)==1 and not acyclic_out33(A)
        assert max(A[1:k+1,k+1:].sum(0))<=k//3
        assert not A[k+1:,1:k+1].any()
    print("Exact game, threshold, lift, staggered and contact checks passed",flush=True)


if __name__=="__main__":
    bridge33()
    templates33()
    relax33()
    radius33()
    game33()
    covers33()
    linear33()
    print("Turn 33 exact assertions passed",flush=True)

