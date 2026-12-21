"""Turn 38. Exact, deterministic, in-memory. Run with Python -B from dag_ch.
Read-only graph, matrix and combinatorial helpers from previous labs.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
import sympy as sp
from dag_turn35_uhp_datg_lab import (np, Q, eye, inv, interval, lex, bits,
    free, saturated, prime, gap, maskrows, cliques, graph10, triangle_tests)


def tight_checks(A,p):
    n, M = len(A), max(p)
    assert (p+3*A.T@p == sum(p)).all()
    triangle_tests(A,p)
    if prime(A):
        for i,j in zip(*np.nonzero(A)):
            assert p[i]==p[j] and sum(A[i]&A[j])==sum(A[:,i]&A[:,j])
    F = gap(A)
    for c in np.flatnonzero(p == M):
        T = np.flatnonzero(A[:, c])
        for b in T:
            u = p[(A[b] & A[c]) > 0].sum()
            v = p[(A[:, b] & A[:, c]) > 0].sum()
            D = 2*(M-p[b])+3*(u-v)
            assert D <= M-p[b]
            for a in T:
                if A[a,b]:
                    assert p[a] >= p[b] and M-p[a] <= D
                    if M-p[a] == D:
                        assert (A[:,a] == A[:,b]*(1-A[:,c])+F[b]*(1-A[c])).all()
        sources = [j for j in T if not A[T,j].any()]
        if sources:
            for j in sources:
                assert p[j] == M and not (A[j] & A[c]).any()
                assert (F[j] == A[c]).all() and (F[c] == A[:,j]).all()
        else:
            assert 4*M == sum(p) and len(T) == 4
            R, Z = np.flatnonzero(A[c]), np.flatnonzero(F[c])
            assert A[np.ix_(R,Z)].all() and A[np.ix_(Z,T)].all()
            assert (A[np.ix_(T,R)] == 0).all()


def tight_controls():
    for d in range(1,26):
        n = 3*d+1
        A = interval(n,d)
        order = [(i*d) % n for i in range(n)]
        G = gap(A)[np.ix_(order,order)]
        C = A[np.ix_(order,order)]
        assert (C == np.roll(G,1,axis=0)).all()
        assert (np.roll(G,1,axis=0)+G+np.roll(G,-1,axis=0) == 1-eye(n)).all()
        assert list(np.flatnonzero(C[:,0])) == list(range(3,n,3))
        if d <= 2:
            assert prime(A)
            tight_checks(A,np.ones(n,object))
        else:
            assert (A[:4,:4]+A[:4,:4].T == 1-eye(4)).all()
    assert not interval(1).any() and prime(interval(1))
    for mask in range(16):
        blocks = [interval(4 if (mask >> i) & 1 else 1) for i in range(4)]
        A = lex(interval(4),blocks)
        p = np.array([4//len(B) for B in blocks for _ in B],object)
        assert free(A,3) and saturated(A,3)
        assert (p+3*A@p == 16).all() and (p+3*A.T@p == 16).all()
        assert bool(cliques(A,4)) == any(mask >> i & 1 and mask >> ((i+1)%4) & 1
                                         for i in range(4))
        if not cliques(A,4):
            tight_checks(A,p)
    print('tight checks: cycle recurrence, four-cell choices, maximum rows')


def sum_or(it):
    value = 0
    for x in it:
        value |= x
    return value


def hunt():
    """Forced clean attachment with two common predecessors."""
    rng = Random(3804)
    counts = Counter()
    for n in (25,28):
        for r in range(51):
            if r == 0:
                k = n-3
                D = lex(interval(4),[interval(k,(k-1)//3)]+[interval(1)]*3)
                ix = [0,k-1,k-2]+list(range(1,k-2))+[k+1,k+2,k]
                D = D[np.ix_(ix,ix)]
            else:
                D = np.zeros((n,n),int)
                D[1:3,0] = D[:3,-1] = D[-1,3:5] = 1
                idx = list(range(5,n-1))
                rng.shuffle(idx)
                m = n//4
                T = [0,1,2]+idx[:m-3]
                R = [3,4]+idx[m-3:2*m-5]
                D[T,-1] = D[-1,R] = 1
                for f in idx[2*m-5:]:
                    D[rng.choice(R),f] = D[f,rng.choice(T)] = 1
                edges = [(i,j) for i in range(n-1) for j in range(n-1) if i != j]
                rng.shuffle(edges)
                for i,j in edges:
                    if D[i,j] or D[j,i] or (D[j] & D[:,i]).any() or (i == 0 and j in R):
                        continue
                    L = D+D.T
                    X = np.flatnonzero(L[i] & L[j])
                    if len(X)>1 and L[np.ix_(X,X)].any():
                        continue
                    D[i,j] = 1
                assert not cliques(D,4)
            assert free(D,3)
            A = D[:-1,:-1]
            assert bool(cliques(A,4)) == (r == 0)
            Z,d = inv(eye(n-1)+3*A)
            p,l = Z.sum(1),Z.sum(0)
            L = maskrows(A+A.T)
            C = maskrows(A+np.eye(n-1,dtype=int))
            full = (1 << (n-1))-1
            rights = {full}
            for i,row in enumerate(C):
                if not (row & 7 or C[0] >> i & 1):
                    rights |= {t & ~row for t in rights}
            for t in rights:
                s = sum(1 << i for i,row in enumerate(C) if not row & t)
                if not s or C[0] & s:
                    continue
                assert t & 7 == 7 and s & t == 0
                assert t == full & ~sum_or(C[i] for i in bits(s))
                counts['forced'] += 1
                H = s | t
                k4 = not r or any(L[i] & L[j] & H for i in bits(H) for j in bits(L[i] & H))
                if not k4:
                    counts['K4-free'] += 1
                    assert (full ^ H) & ~sum(1 << i for i in np.flatnonzero(A[:,0]).tolist())
                O,I = list(bits(s)),list(bits(t))
                h = d-9*sum(Z[np.ix_(O,I)].flat)
                x,y = d-3*sum(p[O]),d-3*sum(l[I])
                assert h != 0
                if (d-sum(p))*h != x*y or x*h <= 0:
                    continue
                P = np.append((h*p-3*x*Z[:,I].sum(1))*(1 if h>0 else -1),abs(x)*d)
                if min(P) <= 0:
                    continue
                B = np.zeros((n,n),int)
                B[:-1,:-1],B[I,-1],B[-1,O] = A,1,1
                assert free(B,3) and (P+3*B@P == sum(P)).all()
                assert B[1:3,0].all() and not (B[0] & B[-1]).any()
                if not (P+3*B.T@P == sum(P)).all() or P[-1] <= 4*P[0]:
                    continue
                counts['high balance'] += 1
                assert k4 and r == 0 and saturated(B,3) and not prime(B)
                assert P[-1] == (n-3)*P[0]
    assert counts == {'forced':24610,'K4-free':1368,'high balance':2}
    print('attachment samples:',dict(counts),flush=True)


def stationary():
    """Arbitrary signed faces only test identities. No assumed legal failure."""
    count = 0
    for q,A in [(3,graph10()),(3,interval(4)),(4,interval(7)),(5,interval(9)),
                (3,interval(3)),(6,interval(8))]:
        n,m,k = len(A),q*(q-2),q-1
        F = gap(A).astype(object)
        for J in ([],[0],[1],[0,2]):
            E = np.ones(n,object)
            E[J] = 0
            M = F+m*A.T@(E[:,None]*A)
            if not sp.Matrix(M.tolist()).det():
                continue
            U,d = inv(M)
            t = U@(A.T@E)*Q(m,d)
            y = (1-A@t)*E
            s = y-1+A@t
            Y,W = sum(y),sum(t)
            b,delta = W-1,1-Y
            assert (F@t == m*A.T@y).all() and y@s == 0
            assert (t+A.T@(t+m*y) == b+y-s).all()
            assert 1+m*Y-b*b+2*t@s == m*(y@y)+2*t@y-t@t
            deg = A.sum(1).astype(object)
            E1 = np.array([Q(Y-yi,int(di)) for yi,di in zip(y,deg)],object)
            price = b+E1-t-m*y
            assert b*b+b*Y+y@E1+Q(1,4)*(y@y) == (1+m*Y+2*t@s
                     +(t-y*Q(1,2))@(t-y*Q(1,2))+y@price)
            z = t*(1-E)
            g = A.T@z
            a = t+m*y-z
            rev = b-A.T@a
            eq = -delta*(1+m*Y-2*sum(z))+Q(1,m)*(z@F@z)+g@g-sum((z+g)[J]**2)
            assert eq == rev@(E*rev)+Q(1,m)*(a@F@a)-b*b
            if max(deg) == min(deg):
                D = int(deg[0])
                assert (n-1-D)*W == n+(m*D-1)*Y+sum(s)
                assert (n-1-D)*b-(m*Y+1)*D-delta == sum(s)
            K = eye(n)+q*A-1
            if sp.Matrix(K.tolist()).det() and sum(E)!=Y:
                H,l = inv(K)
                H = H*Q(1,l)
                N = n-1
                u = (q*A@H).sum(0)*Q(1,N)
                R = q*A[J,:]@H
                v = N*u-R.sum(0)
                M0 = eye(n)-Q(1,N)-Q(k,q-2)*(H+H.T)
                P = M0+N*np.outer(u,u)-R.T@R-np.outer(v,v)*Q(1,sum(E)-Y)
                f0 = K@t*Q(1,q)
                assert (P@f0==0).all() and v@f0==sum(E)-Y
                fp,fm = np.maximum(f0,0),np.maximum(-f0,0)
                assert fp@P@fm==fp@P@fp==fm@P@fm
                assert (K.T@P@K == Q(q,q-2)*F+q*q*A.T@(E[:,None]*A)
                        -q*q*np.outer(A.T@E,A.T@E)*Q(1,sum(E)-Y)).all()
            count += 1
    r,t,y,m = sp.symbols('r t y m')
    err = 2*(1-r)*y*(t+m*y)-(t-r*y)**2-(m*y*y+2*t*y-t*t)
    assert sp.expand(err+(r*r+2*m*r-m)*y*y) == 0
    a,b = Q(65,48),Q(255,256)
    assert a*a+a+Q(1,4) < 1+3*b
    assert Q(4,3)+Q(1,3*4**2) == a and 1-Q(1,4**4) == b
    # Lower root exceeds 4/3 at q=3, since ell < 3/2.
    assert 3**2+3 > (3+Q(1,4))**2 and Q(16,9)+Q(3,2)*Q(4,3) < 4
    for x in [Q(37,25),Q(73,20)]:
        assert (4-x)*(x/4-Q(1,3)) > (2*x+Q(1,3))/100
    assert (Q(73,20)-1)**2 > 7
    for n in (5,6,9,12):
        pairs = list(combinations(range(n),2))
        U = np.array([[int(i in p) for p in pairs] for i in range(n)],object)
        L = U.T@U-2*eye(len(pairs))
        assert (U@U.T == (n-2)*eye(n)+1).all()
        assert (1-eye(len(L))-L == 1+eye(len(L))-U.T@U).all()
        assert free(np.triu(L.astype(int),1),n)
        assert ((L-(2*n-4)*eye(len(L)))@(L-(n-4)*eye(len(L)))@
                (L+2*eye(len(L))) == 0).all()
        assert 2*n-4+(n-4)*(n-1)-2*(len(L)-n) == 0
    print('signed stationary identities:',count,'; ray, core and line graph checks')


def pd(A):
    return all(A[:i,:i].det() > 0 for i in range(1,A.rows+1))


def games():
    for q,n,entries,den in [
        (3,10,[(4,0,2),(6,1,1),(6,2,7),(7,3,1),(8,4,5)],500),
        (4,9,[(6,3,1),(7,4,1),(8,5,1)],20)]:
        A = sp.Matrix(interval(n,n//q))
        for i,j,v in entries:
            A[i,j] = sp.Rational(v,den)
        I,J,o = sp.eye(n),sp.ones(n),sp.ones(n,1)
        k,h,N = q-1,q-2,n-1
        K = I+q*A-J
        F = J-I-A-A.T
        H = K.inv()
        assert min(H)>0 and min(F)>=0 and (A**3).trace()>0
        p,l = (I+q*A).inv()*o,(I+q*A.T).inv()*o
        e = 1-sum(p)
        assert e>0 and p == e*H*o and l == e*H.T*o
        G = sp.BlockMatrix([[A+I-J,k*A],[k*A.T,A.T+I-J]]).as_explicit()
        B = sp.BlockMatrix([[k*I,-I],[-I,k*I]]).as_explicit()
        assert G*B == B*G.T
        for R,w0 in [(A,p),(A.T,l)]:
            assert w0+q*R*w0 == o
            assert w0.dot(w0)+q*w0.dot(F*w0)/h-1 == -e*(1+q*(1-e)/h)
            L = q*q*R.T*R+sp.Rational(q,h)*F
            T = -(L-q*q*R.T*J*R/N).inv()
            assert min(T)>0 and pd(L)
        dif = p-l
        D = sum(map(abs,dif))/2
        assert D>e and min(l-dif/h)>0 and min(p+dif/h)>0
        old = G*l.col_join(p)
        new = G*(l-dif/h).col_join(p+dif/h)
        assert min(new) == e-k*max(map(abs,dif))/h > 0
        if q == 3:
            assert D/e == Q(2211597051,1401617486)
            assert min(old[:n,:])/e == -Q(96978862,700808743)
            assert min(new)/e == Q(80225783,700808743)
        else:
            assert D/e == Q(375421,253351) and max(map(abs,dif))/e == Q(148080,253351)
            assert min(old[:n,:]) == min(old[n:,:]) == -e*Q(7665,36193)
            assert min(new[:n,:]) == min(new[n:,:]) == e*Q(31231,253351)
        # Arbitrary nonuniform cone inputs and the exact subtraction formula.
        a,b = sp.Matrix(range(1,n+1)),sp.Matrix(range(n,0,-1))
        r,l = H*a,H.T*b
        d = sp.Matrix([(-1)**i*i for i in range(n)])
        R,sig = r-l-h*d,sum(r-l+d)
        t,z = l-d,r+d
        score = (a+sig*o-k*d-(I+A)*R).col_join(b-sig*o+k*d+(I+A.T)*R)
        assert score == G*t.col_join(z)
        g = sp.Matrix(range(1,2*n+1))
        g /= sum(g)
        j = -G.T*g   # signed test, not an assertion of dual feasibility
        W = G.T.inv()*sp.ones(2*n,1)
        assert min(W)>0 and W.dot(B*j) == -h
        beta = max(g[i]/W[i] for i in range(2*n))
        Y = beta*W-g
        cost = k*Y.dot(B*(G.T*Y))/h**2
        assert cost == k*(beta**2*sum(W)-2*beta)/h-k*g.dot(B*j)/h**2
        for j0 in (0,1):
            X,Z,U,V,R = Y[:n,:],Y[n:,:],j[:n,:],j[n:,:],A
            if j0:
                X,Z,U,V,R = Z,X,V,U,A.T
            y0,a0 = (k*X-Z)/h,(k*U-V)/h
            assert sum(y0)*o-q*R*Z == y0-a0-beta*o
            rho = sp.Rational(-2,7)
            P = [i for i in range(n) if Z[i]]
            res = y0-a0-rho*o
            val = sum(max(0,res[i])**2 for i in P)+q*Z.dot(F*Z)/h-(sum(y0)+beta-rho)**2
            assert val == (a0.dot(a0)+2*rho*sum(a0)+N*rho**2-beta**2+2*beta*rho
                         -cost-sum(min(0,x)**2 for x in res)
                         -sum(max(0,res[i])**2 for i in range(n) if i not in P))
        print('fractional control q',q,'D/e',D/e,'old/new minima',min(old)/e,min(new)/e)



def qmat(A,c,m,S,T):
    n = A.rows
    M = m*c
    D = sp.ones(n)-c*sp.eye(n)-A-A.T
    P = (-A).row_join(sp.ones(n,1))
    Q0 = sp.diag(D,-M)+m*P.T*P
    R = P.extract(S+T,range(n+1))
    for j,i in enumerate(T):
        R[len(S)+j,i] -= c
    return Q0-m*R.T*R,Q0,R


def cap_experiment():
    """All faces of a rational first-zero control, then both orientations."""
    q,m,k = 3,3,2
    f = sp.Rational
    c = f(16,27)
    M,gamma = m*c,1+m*c
    A = sp.Matrix([[0,f(47327,216000),f(13243,40500)],
                   [f(1233,1600),0,f(47327,216000)],
                   [f(13,20),f(1233,1600),0]])
    assert A.T == A[::-1,::-1] and min(sp.ones(3)-sp.eye(3)-A-A.T)>=0
    assert A[0,1]*A[1,0]>0
    feasible = Counter()
    systems = 0
    for n in range(1,4):
        for J in combinations(range(3),n):
            a = A.extract(J,J)
            for pat in product('SET',repeat=n):
                S,T = [[i for i,r in enumerate(pat) if r == label] for label in 'ST']
                B,_,_ = qmat(a,c,m,S,T)
                o = sp.ones(n,1).col_join(sp.zeros(1,1))
                K = B.row_join(-o).col_join(o.T.row_join(sp.zeros(1,1)))
                assert K.det() != 0
                systems += 1
                x = K.inv()[:,n+1]
                w,b = x[:n,:],x[n]
                r = b*sp.ones(n,1)-a*w
                if min(w)<=0 or b<=0 or b>=1:
                    continue
                if not all({'S':r[i]<=0,'T':r[i]>=c*w[i],
                            'E':0<=r[i]<=c*w[i]}[y] for i,y in enumerate(pat)):
                    continue
                v = x[:n+1,:]
                D = sp.ones(n)-c*sp.eye(n)-a-a.T
                true = sum(max(0,r[i])**2-max(0,r[i]-c*w[i])**2 for i in range(n))
                assert v.dot(B*v) == x[-1] == m*true+w.dot(D*w)-M*b*b
                feasible[n] += 1
                assert x[-1]>=0
                if not x[-1]:
                    assert n==3 and pat==tuple('TES') and b==f(3,8)
                    assert list(w)==[f(9,32),f(1,4),f(15,32)]
                else:
                    assert n<3
    assert systems==63 and feasible=={2:3,3:1}
    w,b = sp.Matrix([1,f(8,9),f(5,3)]),f(4,3)
    for turn in range(2):
        o,I = sp.ones(3,1),sp.eye(3)
        C = sp.ones(3)-I
        D = C+(1-c)*I-A-A.T
        r = b*o-A*w
        s = (-r).applyfunc(lambda x:max(x,0))
        t = (r-c*w).applyfunc(lambda x:max(x,0))
        l = (r+s-t)/c
        d = w-l
        z = gamma*l+d
        assert sum(l)==b and min(l)>=0 and min(d)>=0
        assert D*w == M*(A.T*l-t) and D*z == M*(A*d-s)
        assert sum(d)*o-A.T*z == c*d+s-gamma*t
        if not turn:
            assert list(l)==[1,f(1,3),0] and s[2]==f(1,600) and t[0]==f(1,1000)
        S,T = [[i for i in range(3) if row[i]>0] for row in (s,t)]
        E = [i for i in range(3) if i not in S+T]
        assert len(E)==len(S)==len(T)==1
        R = sp.BlockMatrix([[gamma*D,D-M*A],[D-M*A.T,D]]).as_explicit()
        X = l.col_join(d)
        assert R*X == -M*s.col_join(t)
        idx = [i for i in range(3) if i not in S]+[i+3 for i in range(3) if i not in T]
        B = R.extract(idx,idx)
        assert B.det()==0 and pd(B[:-1,:-1])
        v = sp.Symbol('v')
        Dv = D+(c-v)*I
        Rv = sp.BlockMatrix([[(1+m*v)*Dv,Dv-m*v*A],[Dv-m*v*A.T,Dv]]).as_explicit()
        assert sp.diff(Rv.extract(idx,idx).det(),v).subs(v,c)!=0
        L,Q0,W0 = qmat(A,c,m,S,T)
        assert pd(L[:-1,:-1]) and L*w.col_join(sp.Matrix([b]))==sp.zeros(4,1)
        assert pd(Q0) and pd(D+m*A.T*A-m*A.T*sp.ones(3)*A/(3-c))
        B0 = sp.eye(2)-m*W0*Q0.inv()*W0.T
        err = sp.Matrix([-s[S[0]],t[T[0]]])
        assert B0*err==sp.zeros(2,1) and B0[0,0]>0
        G = sp.BlockMatrix([[A-C,k*A],[k*A.T,A.T-C]]).as_explicit()
        # Check the identity coefficientwise on the full dual basis.
        for i in range(6):
            X,Z = sp.eye(6)[:3,i],sp.eye(6)[3:,i]
            U,V = -G.T[:3,i],-G.T[3:,i]
            theta = sp.Symbol('theta')
            lhs = (X-k*Z).dot(t)+theta*(Z-k*X).dot(s)
            rhs = ((1-c)*(X.dot(l)+theta*Z.dot(d))+l.dot(U)+theta*d.dot(V)
                   +(k*theta-1)*X.dot(D*z)/M+(k-gamma*theta)*Z.dot(D*w)/M)
            assert sp.expand(lhs-rhs)==0
        A,w,b = A.T,z,sum(d)
    print('two-cap matrix: all',systems,'bordered systems;',dict(feasible),'feasible; both reversals')


def formal_checks():
    f = sp.Rational
    p,rho,t,a,d,H,L,b,u,e,x,cc = sp.symbols('p rho t a d H L b u e x cc')
    r = (20*p-2)/21
    assert sp.expand(882*((1-3*p)*r+2*r*r-3*p*p/2)) == -2243*p*p+772*p-68
    assert 772**2 < 4*2243*68
    assert sp.expand(f(3,5)*(3*p/2-3*a/2)+f(2,5)*(3*p/4+9*a/4))==6*p/5
    assert sp.expand(f(4,9)*(p-t)+f(5,9)*((3+2*p)/5-3*t))==(1+2*p)/3-19*t/9
    # Layer integrals and both head comparisons.
    assert sp.expand(sp.integrate(2*u+2*d+u/6,(u,0,1)))==f(13,12)+2*d
    assert sp.expand(sp.integrate(2*d+u/6,(u,-12*d,1))-(1+12*d)**2/12)==0
    h1 = 1-t+3*(t+d)-5*e/3
    h2 = 3*d+4*e/3
    h3 = 3*L/2+f(1,2)-9*t/2+4*e/3
    first = sp.expand((4*h1+5*h3)/9)
    second = sp.expand((4*h1+5*h2)/9)
    assert first == 5*L/6+f(13,18)-29*t/18+4*d/3
    F = sp.expand(6*(first.subs(L,b+f(1,5)+t+d)-5*b/6))
    assert F == f(16,3)-14*t/3+13*d
    assert second == f(4,9)+8*t/9+3*d
    assert sp.solve(F-f(13,12)-2*d,t)==[f(51,56)+33*d/14]
    assert sp.solve(second-f(13,12)-2*d,t)==[f(23,32)-9*d/8]
    assert f(51,56)>f(23,32)
    assert sp.solve(F.subs(d,-f(1,12))-f(13,12),t)==[f(19,28)] and f(19,28)>f(1,3)
    for v in (0,f(5,6)):
        assert f(25,36)+11*v/3 > f(1,2)+5*v/3+25*v*v/18
    # Signed determinant, weighted averaging, game coefficients.
    c,q = sp.symbols('c q',positive=True)
    gamma = 1+((q-1)**2-1)*c
    theta = q/(q-1+gamma)
    assert sp.cancel((q-1)*theta-1-((q-1)-gamma*theta))==0
    assert sp.cancel((q-1)*theta-1-q*(q-2)*(1-c)/(q-1+gamma))==0
    # Verify the gap-column variation for arbitrary cardinality of E.
    M,c,N,g,h,r = sp.symbols('M c N g h r')
    m = sp.Symbol('m')
    qform = -2*c-M*c*r+m*(N*b*b-2*b*g+h)+2*M*b*a-M*b*b
    assert sp.cancel((qform.subs(M,m*c).subs(b,(g-c*a)/(N-c))
                      -m*h+2*c+m*c*c*r+m*(g-c*a)**2/(N-c)))==0
    # Coefficient certificates for both transfer schemes, with d = a - t.
    # All slack variables passed to nonneg are nonnegative.
    def nonneg(poly):
        assert all(v>=0 for v in sp.Poly(sp.expand(poly)).coeffs())
    y,F,X,U,price,pk,z = sp.symbols('y F X U price pk z')
    for eta,score in [(f(4,3),f(6,5)),(f(3,2),sp.Integer(1))]:
        alpha = 3-eta
        # Completing the price bound from (7), including sibling gaps.
        den = 3-score
        lower = (p+den*y-3*rho)/den+3*(1-1/den)*(F+X+U)
        debt = y+F/2-lower+eta*X-eta*e
        nonneg(3*rho/den-p/den-eta*e-debt)
        # Equation (9), before dropping the strictly positive marking slack.
        w = (pk/2-z+eta*X-eta*e)/3
        need = pk/3+rho/2-w+X+t-e
        assert sp.expand(need-pk/6-rho/2-t-alpha*(X-e)/3-z/3)==0
        # Both layer estimates pointwise in the low set.
        B = p/2+3*(F+U)+alpha*X+eta*e
        nonneg(4*B/3-(2*p/3+3*F+F+U+X))
        nonneg(2*B/3-2*F-p/3)
        nonneg((2*alpha/(3*eta))*B-2*F-2*alpha*e/3)
        K = f(8,5) if eta==f(4,3) else f(4,3)
        nonneg(K*(p/2+3*F+alpha*U)-(2*p/3+3*F+U))
        # Transfer budget for the internal returns.
        assert sp.expand((t-(2*t/3-alpha*X)/eta)
                         -((t/2+5*X/4) if eta==f(4,3) else (5*t/9+X)))==0
    H1 = 1-t+3*(t+d)-3*e/2
    H2 = 3*d+3*e/2
    H3 = 3*L/2+f(1,2)-9*t/2+3*e/2
    assert sp.expand((H1+H2)/2)==f(1,2)+t+3*d
    assert sp.expand(4*((H1+H3).subs(L,b+f(1,3)+t+d)/2-3*b/4))==4-2*t+9*d
    for z0 in (0,f(2,3)):
        assert f(5,6)+15*z0/4>f(1,2)+3*z0/2+9*z0*z0/8
    print('exact symbolic layer, transfer and curvature identities')



def transfer_audit(A,v,d,X,rows,stats):
    """A realized box minimizer. All masses below are in units 1/d."""
    n = len(v)
    X = set(X)
    outside = set(range(n))-X
    mass = lambda S: sum(v[i] for i in S)
    cap = [[v[j]*(int(i==j)+3*int(A[i,j])) for j in range(n)] for i in range(n)]
    assert all(sum(row)==d for row in rows)
    assert all(0<=rows[i][j]<=cap[i][j] for i in range(n) for j in range(n))
    O = [{j for j in range(n) if i!=j and rows[i][j]} for i in range(n)]
    I = [{j for j in range(n) if i in O[j]} for i in range(n)]
    F = [set(range(n))-O[i]-I[i]-{i} for i in range(n)]
    T = [r & X for r in O]
    E = [r & outside for r in O]
    opts = {i:sorted(j for j in T[i] if not T[j] & T[i]) for i in X if T[i]}
    if not all(opts.values()):
        stats['nonlocal audited'] += 1
        return
    stats['local audited'] += 1
    p = v
    L = Q(d,3)
    tx = [mass(r) for r in T]
    delta = [mass(O[i])+Q(p[i],3)-L for i in range(n)]
    dx = [tx[i]+Q(p[i]*int(i in X)-sum(rows[i][j] for j in X),3) for i in range(n)]
    inc = [Q(sum(p[j]*rows[j][i] for j in range(n)),3*p[i]) for i in range(n)]
    eps = [mass(I[i])+Q(p[i],3)-inc[i] for i in range(n)]
    w = [sum(p)-L-inc[i]-Q(sum(rows[i][j] for j in X),3) for i in range(n)]
    assert min(delta+dx+eps)>=0
    assert sum(p[i]*w[i] for i in X)>=0
    for i in X:
        assert w[i]==mass(F[i])-tx[i]+delta[i]+dx[i]+eps[i]
        if O[i]:
            assert 3*w[i]>=(3*d+2*p[i])*Q(1,5)-3*tx[i]
            assert min(p[j]+3*mass(O[j]&O[i]) for j in O[i])<=Q(6,5)*mass(O[i])
    if min(w[i] for i in X)<0:
        stats['debt cuts'] += 1
    for last in (0,-1):
        sig = {i:o[last] for i,o in opts.items()}
        Z = [set() for _ in p]
        usable = [set() for _ in p]
        eta = Q(4,3)
        u,c,P = {},{},{}
        for i,j in sig.items():
            u[i] = mass((F[i]&X)-O[j])
            c[i] = mass(E[i]|(F[i]&outside))-mass(E[j])
            P[i] = u[i]+c[i]+delta[j]+dx[i]+eps[i]
            assert c[i]>=0 and 3*w[i]==p[i]-p[j]+3*P[i]
            for y in T[j]:
                assert i in F[y]
                if y in sig and i in O[sig[y]]:
                    stats['internal returns'] += 1
                else:
                    usable[i].add(y)
                    Z[y].add(i)
        x,e = list(map(mass,Z)),list(map(mass,usable))
        b = [3*w[i]-eta*x[i]+eta*e[i] for i in range(n)]
        assert sum(p[i]*(b[i]-3*w[i]) for i in X)==0
        for i,j in sig.items():
            assert b[i]>=p[i]-p[j]+Q(5,3)*x[i]+eta*e[i]
            assert 9*b[i]>=3*d+6*p[i]-19*tx[i]
        for j in set(sig.values()):
            S = {i for i in sig if sig[i]==j and 2*b[i]<p[i]}
            if not S:
                continue
            v0 = mass(S)
            B = {i:Q(p[i],2)+3*P[i]-eta*x[i]+eta*e[i] for i in S}
            D = sum(p[i]*(p[j]-B[i]) for i in S)
            f = {i:mass(F[i]&S) for i in S}
            m = {i:mass(O[i]&S) for i in S}
            rho = {i:mass(E[i]&E[j]) for i in S}
            R = max(rho.values())
            assert 0<=min(B.values()) and max(B.values())<p[j]
            assert D<=Q(p[j]**2,2)+Q(5,3)*p[j]*R+Q(25,18)*R*R
            if len(S)>1:
                stats['marked collisions'] += 1
            for i in S:
                assert u[i]>=f[i]+x[i]
                for k in O[i]&S:
                    assert p[i]+3*m[i]-p[k]-3*mass(O[i]&O[k]&S)<=3*P[i]+3*rho[k]
            if p[j]*3<=d:
                avg = sum(p[i]*(eta*e[i]+Q(5,3)*x[i]) for i in S)/v0
                r = max(0,p[j]-avg)
                assert 3*D<=(d-3*p[j])*r+2*r*r
            crosses = any(vv in O[sig[xx]] and xx in O[rr] for vv in S|{j}
                          for rr in E[vv]&E[j] for xx in sig)
            if not crosses and j in sig and E[j]:
                stats['crossing-free price audits'] += 1
                U = set()
                for k in S:
                    for r0 in E[k]&E[j]:
                        U |= T[k]&F[j]&O[r0]
                a,t,H = mass(U),tx[j],p[sig[j]]
                assert not (U & Z[j]) and not any(O[i]&S for i in U)
                for k in S:
                    if rho[k]:
                        assert a>Q(p[k],6)+Q(rho[k],2)+Q(5,9)*x[k]+t-Q(5,9)*e[k]
                assert b[j]>=Q(3,2)*L+Q(p[j],2)-Q(9,2)*t+Q(5,3)*x[j]+eta*e[j]
                assert b[j]>=p[j]-H+3*a-Q(5,3)*e[j]+Q(5,3)*x[j]+3*c[j]
                assert b[j]>=p[j]-H+eta*a+3*c[j]
                assert b[j]>=3*(a-t)+eta*e[j]+Q(5,3)*x[j]
                p0 = p[j]
                assert D<=max(Q(4,5)*p0*p0,p0*(L-p0*Q(1,5)-a))
                assert D<=(Q(13,12)*p0*p0+2*(a-t)*p0 if a>=t
                           else p0*p0+Q(max(0,p0+12*(a-t))**2,12))
            if D<=p[j]*max(Q(p[j],2),b[j]):
                continue
            stats['overloaded heads'] += 1
            assert j in sig and len(S)>=2 and R>0
            assert sum(p[i]*(tx[j]-e[i]-Q(5,4)*x[i]) for i in S)>Q(v0*tx[j],2)
            assert any(vv in O[sig[xx]] and xx in O[rr] for vv in S|{j}
                       for rr in E[vv]&E[j] for xx in sig)


def relay():
    """Minimize over the entire continuous rate box, no mass floor imposed."""
    rng = Random(3812)
    stats = Counter()
    best = {}
    for case in range(300):
        certified = case%2==0
        if certified:
            # Any independent or C4 cell has hereditary weighted CH.
            blocks = [rng.choice([interval(1),interval(4),np.zeros((2,2),int)])
                      for _ in range(4)]
            blocks[case%4] = interval(4)
            A = lex(interval(4),blocks)
            base = [3,6,5,12] if case%6==0 else [6]*4
            seed = [200*base[i]//len(B) for i,B in enumerate(blocks) for _ in B]
        else:
            # Joined squares with chords subject only to legality.
            n = rng.randrange(9,17)
            A = np.zeros((n,n),int)
            for shift in (0,3):
                J = list(range(shift,shift+4))
                A[np.ix_(J,J)] = interval(4)
            edges = [(i,j) for i in range(n) for j in range(n) if i!=j]
            rng.shuffle(edges)
            for i,j in edges:
                if not A[j,i] and not (A[j]&A[:,i]).any():
                    A[i,j] = 1
            seed = [rng.randrange(60,1300) for _ in A]
        assert free(A,3)
        n = len(A)
        V = list(range(n))
        for rep in range(4):
            v = [max(1,a+rng.randrange(-a//4,a//4+1)) if rep else a for a in seed]
            caps = [[(int(i==j)+3*int(A[i,j]))*v[j] for j in V] for i in V]
            d = min(map(sum,caps))
            if d<=0:
                continue
            stats['mass vectors'] += 1
            stats['P below one'] += int(sum(v)<d)
            if certified:
                assert sum(v)>=d
            label = 'hereditary' if certified else 'unrestricted'
            def test(mask,realize=False):
                J = list(bits(mask))
                h = [min(d,sum(row[j] for j in J)) for row in caps]
                val = (3*sum(v)-d)*sum(v[j] for j in J)-sum(v[i]*h[i] for i in V)-sum(v[j]*h[j] for j in J)
                assert val>=0,(label,mask,v,d,A)
                stats[label] += 1
                if mask != (1<<n)-1:
                    cost = Q(val,3*d*d)
                    best[label] = min(cost,best.get(label,cost))
                if realize:
                    rows = [[0]*n for _ in V]
                    for i in V:
                        remain = d
                        for j in J+[a for a in V if a not in J]:
                            rows[i][j] = min(remain,caps[i][j])
                            remain -= rows[i][j]
                        assert not remain and sum(rows[i][j] for j in J)==h[i]
                    transfer_audit(A,v,d,J,rows,stats)
                return val
            if certified and case%6==0:
                test((1 << (len(blocks[0])+len(blocks[1])))-1,True)
            for _ in range(3):
                mask = rng.getrandbits(n) or 1
                value = test(mask)
                for _ in range(2):
                    order = V.copy()
                    rng.shuffle(order)
                    for j in order:
                        nxt = mask^(1<<j)
                        if nxt:
                            score = test(nxt)
                            if score<value:
                                value,mask = score,nxt
                test(mask,rep==0)
            for r in range(60):
                test(rng.getrandbits(n) or 1,r==0 and rep==1)
    assert stats['internal returns'] and stats['debt cuts']
    print('rate boxes:',dict(stats),'minimum proper-cut values:',best,flush=True)
    A = lex(interval(4),[interval(1),interval(1),np.zeros((2,2),int),interval(1)])
    assert free(A,3)
    rows = [[3,18,0,0,0],[0,6,3,12,0],[0,0,1,0,20],[0,0,0,4,17],[9,0,0,0,12]]
    control = Counter()
    transfer_audit(A,[3,6,1,4,12],21,[0,1,2],rows,control)
    assert control['crossing-free price audits']==2 and control['debt cuts']==1
    print('exterior price control:',dict(control))



if __name__ == '__main__':
    relay()
    formal_checks()
    stationary()
    cap_experiment()
    games()
    tight_controls()
    hunt()
    print('Turn 38 exact replay passed',flush=True)
