"""Turn 32. Offline integer and rational replay, no output files.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn32_uhp_datg_lab.py
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random
import numpy as np
from dag_controls import interval, lex, masks
from dag_turn14_trackA_lab import free, prime, gap, reach, saturated, saturate
from dag_turn26_uhp_datg_lab import eye, inv
from dag_turn29_uhp_datg_lab import pack, host


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b


def maskrows(A):
    return [sum(int(x) << i for i, x in enumerate(row)) for row in A]


def maximal_pairs(A, q):
    """Every two-sided maximal separated pair with both sides nonempty."""
    C = maskrows(reach(A, q-2))
    all_ = (1 << len(C))-1
    fronts = {all_}
    for r in C:
        fronts |= {t & ~r for t in fronts}
    for t in sorted(fronts):
        if not t or t == all_:
            continue
        s = sum(1 << i for i, row in enumerate(C) if not row & t)
        assert s and s & t == 0
        yield list(bits(s)), list(bits(t))


def classify(A, q):
    n = len(A)
    d = (n-1)//q
    assert n == q*d+1
    order, i = [], 0
    while i not in order:
        order.append(i)
        J = [j for j in range(n) if A[i,j] and not np.any(A[i] & A[j])]
        if len(J) != 1:
            return False
        i = J[0]
    orbit = [(d*j) % n for j in range(n)]
    return (i == 0 and len(order) == n and
            np.array_equal(A[np.ix_(order, order)], interval(n,d)[np.ix_(orbit,orbit)]))


def tree(q, d, mode):
    if not mode:
        return interval(q*d+1, d)
    u = 1 if mode == 1 else max(1,d//2)
    C = interval(q*(d-u)+1, d-u)
    return lex(C, [interval(q*u+1,u)] + [interval(1)]*(len(C)-1))


def check19(A,q,v,l):
    """Both orientations, exact T29 (19) for maximal heavy pairs."""
    assert (A@v*q+v == l).all() and (A.T@v*q+v == l).all() and sum(v) == l
    ans = []
    for O, I in maximal_pairs(A,q):
        a, b = q*sum(v[I])-l, q*sum(v[O])-l
        if min(a,b) <= 0:
            continue
        passes = True
        for C, J, Y, x, y in ((A,I,O,a,b), (A.T,O,I,b,a)):
            for i in range(len(v)):
                E = (q*q*int(sum(C[:,i]))-1)*v[i]**2+max(0,q*v[i]*(i in Y)-y)**2
                h = q-2
                hC = y+(q-1)*x+q*v[i]*(h*(q*int(sum(C[J,i]))-(i in J))+(i not in J+Y))
                passes &= E >= 0 and max(0,hC)**2 <= h*h*q*q*(len(J)-(i in J))*E
        ans.append((O,I,passes))
    return ans


def extensions():
    rng = np.random.default_rng(320110)
    stats = Counter()
    seen = set()
    hit = set()
    for q, d in [(3,j) for j in range(3,8)]+[(4,j) for j in range(2,6)]:
        n = q*d+1
        for rep in range(50):
            m = n-1
            if rep % 5 == 4:
                C = interval(m)
            else:
                A = tree(q,d,rep % 3)
                k = 0 if rep <= 2 else int(rng.integers(n))
                C = np.delete(np.delete(A,k,0),k,1)
                if rep >= 3:
                    ix = np.flatnonzero(C)
                    C.flat[rng.choice(ix,size=1+rep % max(2,len(ix)//3),replace=False)] = 0
            if rep >= 3 and rep % 4:
                D = np.zeros((n,n),int)
                D[:m,:m] = C
                if rep % 5 == 4:
                    D[-1,0] = D[m-1,-1] = 1
                C = saturate(D,q,rng)[:m,:m].copy()
            key = (q,C.tobytes())
            if key in seen:
                continue
            seen.add(key)
            assert free(C,q)
            U,l = inv(eye(m)+q*C)
            p, lam = U.sum(1), U.sum(0)
            stats['bases'] += 1
            for O,I in maximal_pairs(C,q):
                stats['maximal attachments'] += 1
                r = l-q*q*U[np.ix_(O,I)].sum()
                a = l-q*sum(p[O])
                b = l-q*sum(lam[I])
                assert r != 0
                if (l-sum(p))*r != a*b:
                    continue
                stats['signed mass one'] += 1
                if a*r <= 0 or b*r <= 0:
                    continue
                u = (p*r-q*a*U[:,I].sum(1)) * (1 if r>0 else -1)
                v = (lam*r-q*b*U[O,:].sum(0)) * (1 if r>0 else -1)
                if min(min(u),min(v)) <= 0:
                    continue
                A = np.zeros((n,n),int)
                A[:m,:m],A[-1,O],A[I,-1] = C,1,1
                p1 = np.append(u,abs(a)*l)
                p2 = np.append(v,abs(b)*l)
                B = eye(n)+q*A
                assert (B@p1==l*abs(r)).all() and (B.T@p2==l*abs(r)).all()
                assert sum(p1) == sum(p2) == l*abs(r)
                assert free(A,q)
                stats['positive pairs'] += 1
                if not (saturated(A,q) and reach(A,n-1).all()):
                    continue
                balanced = np.array_equal(p1,p2)
                reg = min(p1) == max(p1) and balanced
                stats['regular' if reg else 'irregular'] += 1
                hit.add((q,n,reg))
                if not balanced:
                    raise AssertionError(('unbalanced!',maskrows(A),p1,p2))
                if prime(A):
                    stats['prime'] += 1
                    if not classify(A,q):
                        raise AssertionError(('noninterval!',maskrows(A),p1,
                                              check19(A,q,p1,l*abs(r))))
    assert all((q,n,reg) in hit for q,ns in ((3,(10,13,16,19)),(4,(9,13,17)))
               for n in ns for reg in (False,True))
    print('tight extension tests',dict(stats),flush=True)



def direct_box(A,w,i,Y):
    # T29 (21) with full template caps, for all admissible row fillings.
    L = A+Q(1,3)*eye(len(A))
    def m(S):
        return w*np.minimum(1,L[:,S]@w[S])
    def score(T):
        return (sum(w)-2)*sum(w[T])-sum(m([i]+T))
    return (w[i]*(sum(w)-1)-m([i]+Y)[i]+
            max(score([Y[j] for j in bits(s)]) for s in range(1<<len(Y))))


def costs(A,L,w):
    n = len(A)
    assert free(A,3) and min(w)>0 and sum(w)>=3
    assert min(L.flat)>=0 and (L<=A+eye(n)*Q(1,3)).all() and (L@w==1).all()
    assert list(np.flatnonzero(A[0]))==[1,2,3,4]
    assert np.array_equal(A[np.ix_([4,1,3,2],[4,1,3,2])],np.triu(np.ones((4,4),int),1))
    beta = sum(w)-2-L.T@w
    assert beta[0]<0 and min(beta[1:])>=0
    def cost(Y):
        return (w[0]*(beta[0]+sum(w[i]*L[0,i] for i in range(1,5) if i not in Y))+
                sum(w[i]*max(0,beta[i]) for i in Y))
    D = cost([1,2])
    assert D<0 and D==min(cost([j+1 for j in bits(s)]) for s in range(16))
    assert all(cost([j+1 for j in bits(s)])>=0 for s in range(16) if s!=3)
    db = direct_box(A,w,0,[1,2])
    assert db<=D
    print('exact pair and full link box',n,D,db,flush=True)
    return D,beta


def direct():
    A = masks([30,44,96,100,46,192,384,769,515,7])
    assert prime(A) and free(A,3) and reach(A,9).all()
    assert not (A[1]&A[2]&A[0]).any()
    assert set(np.flatnonzero(A[1]&A[2]))=={5}
    # A nonnegative packing on each induced graph, plus the reverse.
    for mask in range(1,1024):
        J = list(bits(mask))
        B = eye(len(J))+3*A[np.ix_(J,J)]
        for T in (B,B.T):
            z = pack(T)
            assert z is not None and min(z)>=0 and sum(z)>0 and max(T@z)<=sum(z)
    w = np.array([135,351,414,21,69,348,414,370,392,360],object)*Q(1,900)
    L = A+eye(10)*Q(1,3)
    for i,j,t in [(3,6,Q(131,414)),(4,5,Q(91,348)),(7,9,Q(749,1080)),
                  (8,9,Q(85,108)),(9,9,0)]:
        L[i,j] = t
    D,beta = costs(A,L,w)
    assert sum(w)==Q(479,150) and D==-Q(1,15000)
    assert list(beta[:3])==[-Q(31,300),Q(1,900),0]
    def relay(mask):
        X = list(bits(mask))
        return sum(w[X]*(beta[X]+1-L[np.ix_(X,X)]@w[X]))
    assert min((relay(k),k) for k in range(1,1024))==(Q(1967,54000),8)

    # Search a restricted binary lift. Two quarter rates come from
    # selecting individual members of tight interval cells. The last cell
    # has k independent vertices, j and k of which get the last two joins.
    def lift(j,k):
        sizes = [1,1,1,1,1,4,4,1,1,k]
        cells = [np.flatnonzero(np.repeat(range(10),sizes)==i) for i in range(10)]
        C = lex(A,[interval(b) if i in (5,6) else np.zeros((b,b),int)
                   for i,b in enumerate(sizes)])
        for a,b,t in [(3,6,1),(4,5,1),(7,9,j)]:
            C[np.ix_(cells[a],cells[b][t:])] = 0
        return C
    killed = []
    for k in range(2,11):
        for j in range(1,k+1):
            C = lift(j,k)
            assert free(C,3)
            U,l = inv(eye(len(C))+3*C)
            z = U.sum(1)*Q(3,l)
            if min(z)<=0:
                continue
            assert sum(z)>=3
            L = C+eye(len(C))*Q(1,3)
            b = sum(z)-2-L.T@z
            val = z[0]*(b[0]+z[3]+z[4])+z[1]*max(0,b[1])+z[2]*max(0,b[2])
            if val<0:
                killed.append((j,k))
    assert (6,10) in killed
    C = lift(6,10)
    d = 1982945
    w = np.array([282732,464163,1205007,203505,16026]+[104928]*4+[290391]*4+
                 [681477,914280]+[93129]*10,object)*Q(1,d)
    D,b = costs(C,C+eye(25)*Q(1,3),w)
    assert sum(w)==Q(6279756,d) and D==-Q(104647374,786414174605)
    assert (d*b==[-307425,14817,14481,1483110,2025792,285261]+[301287]*3+
            [98454]+[301959]*3+[505431,166065]+[687066]*6+[1368543]*4).all()
    assert reach(C,24).all() and C[0,2] and C[2,10]
    assert -w[0]*b[0] < min(w[0]*w[2],w[2]*w[10],w[10]*b[10])
    print('induced packing certificates, relay cuts and binary path passed',killed,flush=True)


def algebra():
    import sympy as sp
    x,b,r = sp.symbols('x b r')
    a = 1-x-b-r
    c,z = (b-a)/3,(1+x+2*r-2*b)/3
    h,d = 1-4*b/3,b
    t,u = 1-h/3-d,1-d/3-(1-h/3-d)
    m = sp.Symbol('m')
    w = sp.Matrix([x,a,b,c,z,h,d,t,u,m])
    A = masks([30,44,96,100,46,192,384,769,515,7])
    L = sp.Matrix(A)+sp.eye(10)/3
    L[9,9] = r/m
    for i,j in [(3,6),(4,5),(7,9),(8,9)]:
        L[i,j] = (1-(L*w)[i]+w[j])/w[j]
    assert all(sp.cancel(y-1)==0 for y in L*w)
    beta = (sum(w)-2)*sp.ones(10,1)-L.T*w
    assert sp.cancel(beta[2])==sp.cancel(beta[1]-(b-3*x-3*r)/9)==0
    assert sp.cancel(beta[0]+c+z-(3*x+3*r-b)/3)==0
    assert sp.cancel(x*(beta[0]+c+z)+a*beta[1]-(a-3*x)*(b-3*x-3*r)/9)==0
    assert list(w.subs({x:sp.Rational(3,20),b:sp.Rational(23,50),r:0,m:sp.Rational(2,5)})*900)==[135,351,414,21,69,348,414,370,392,360]
    print('symbolic direct family verified',flush=True)

def cycle_tests():
    # An exact family with one row loss, on full cuts of arbitrary period.
    for d in [1,2,3,4,5,8,11]:
        n = 3*d+1
        A = interval(n,d)
        U,l = inv(eye(n)+3*A)
        g = U[:,0]*Q(1,l)
        eps = Q(1,100*n*n)
        p = np.full(n,Q(1,n),object)+eps*g
        L = A+eye(n)*Q(1,3)
        L[0,0] -= eps/(3*p[0])
        assert min(p)>0 and L[0,0]>0 and (L@p==Q(1,3)).all()
        w = sum(p)-Q(2,3)-L.T@p
        assert (6*w<p).all() and (9*w<1).all() and w[-2*d]<0<w[-d]
        assert p@w==sum(p)*(sum(p)-1)>0
        for k in range(n):
            i = (-k*d)%n
            a = Q(1,n)+(k==0)-(k==1)-Q(3,2)*(-Q(1,2))**k/(1-(-Q(1,2))**n)
            assert g[i]-g[(i+d)%n]==a
            assert 3*w[i]==eps*(a+2*(k==0)+(k==1))
    A = lex(interval(4),[np.zeros((2,2),int)]+[interval(1)]*3)
    u = np.array([20,20,47,38,41],object)
    assert free(A,3) and ((eye(5)+3*A)@u==161).all()
    assert ((gap(A)-A)@u==[11,11,3,-1,7]).all()
    print('weak cycle exact identities and finite example passed',flush=True)


def cut_search():
    # Link-box minimum for each local cut and exact cycles on realized supports.
    rng = Random(3204)
    st = Counter()
    for A in (host(),masks([30,44,96,100,46,192,384,769,515,7]),interval(10,3)):
        n = len(A)
        B = eye(n)+3*A
        Z,l = inv(B)
        O = maskrows(A)
        C = []
        for mask in range(1,1<<n):
            X = list(bits(mask))
            choices = {i:[j for j in bits(O[i]&mask) if not O[j]&O[i]&mask] for i in X}
            if any(not choices[i] and O[i]&mask for i in X):
                continue
            sel = {i:min(j) for i,j in choices.items() if j}
            cycles = set()
            for i in X:
                chain = []
                while i in sel and i not in chain:
                    chain.append(i)
                    i = sel[i]
                if i in chain:
                    cycles.add(tuple(sorted(chain[chain.index(i):])))
            C.append((X,cycles))
        for rep in range(24):
            score = np.full(n,4000,object)
            for _ in range(1+rep%4):
                score[rng.randrange(n)] += rng.randrange(1,50)
            u,d = Z@score,4000*l
            if min(u)<=0:
                continue
            assert (B@u>=d).all()
            # Realize the deficits by lowering diagonal links only.
            deficit = B@u-d
            if max(deficit-u)>=0:
                continue
            N = 3*sum(u)
            incoming = B.T@u-deficit
            for X,cycles in C:
                z = B[:,X]@u[X]
                cost = (N-d)*sum(u[X])-sum(u*np.minimum(d,z))-sum(u[X]*np.minimum(d,z[X]))
                assert cost>=0
                w = N-d-incoming[X]-z[X]+deficit[X]
                actual = u[X]@w
                assert actual>=cost
                st['box'] += 1
                if min(w)<0:
                    st['debt'] += 1
                for cycle in sorted(cycles):
                    I = [X.index(i) for i in cycle]
                    assert sum(w[I])>=0
                    st['cycles'] += 1
                    if min(w[I])<0 and (2*w[I]<u[list(cycle)]).all():
                        st['weak debt cycles'] += 1
    assert st['weak debt cycles'] and st['debt']
    print('local cut search',dict(st),flush=True)


def matrices():
    # Outside the admissible class as well, to exercise nonzero skew at P=1.
    for q in (3,4):
        n = 2*q+1
        C = interval(n,2)
        C[0,1], C[0,4] = 0,1
        assert not free(C,q)
        for A in (C,C.T,interval(n,2)):
            I = eye(n)
            Pi = I-Q(1,n)
            U,l = inv(I+q*A)
            U = U*Q(1,l)
            p,lam = U.sum(1),U.sum(0)
            assert min(p)>0 and min(lam)>0 and sum(p)==1
            if not free(A,q):
                assert np.any(p!=lam)
            h,alpha = q-2,Q(q-1,q-2)
            Z = U-np.outer(p,lam)
            bar = lam-Q(1,n)
            W = Pi-Q(n,n-1)*np.outer(bar,bar)-alpha*(Z+Z.T)
            v = A.sum(0).astype(object)
            L = Q(q,h)*gap(A).astype(object)+q*q*(A.T@A)
            L0 = L-Q(q*q,n-1)*np.outer(v,v)
            V = np.diag(p)-np.outer(p,p)
            B = I+q*A
            T = Z.T@np.diag([1/s for s in p])@Z
            Tinv = Pi@B@V@B.T@Pi
            assert (Tinv@T==Pi).all()
            assert np.trace(Tinv@W)==q*q*sum(p*v*(1-v*Q(1,n-1)))
            for i in range(n):
                z = Z[i]*Q(1,p[i])
                J = Z-np.outer(p,z)
                assert (J[i]==0).all()
                assert (J.T@L0@J==W+alpha*(np.outer(p-lam,z)+np.outer(z,p-lam))).all()
            # Full weighted arc identity in the legal interval control.
            if q==3 and free(A,q):
                assert classify(A,q)
    for A,q in ((host(),3),(interval(5),3),(interval(7),4)):
        n,h = len(A),q-2
        I = eye(n)
        K = I+q*A-1
        U,l = inv(K)
        H = U*Q(1,l)
        M = I-Q(1,n-1)-Q(q-1,h)*(H+H.T)
        v = A.sum(0).astype(object)
        L = Q(q,h)*gap(A).astype(object)+q*q*(A.T@A)
        W,l = inv(h*L)
        W = W*Q(h,l)
        for s in (np.zeros(n,object),I[1]*Q(1,17)):
            x = W@(q*A.T@(1+s))
            y = 1+s-q*A@x
            delta = 1-sum(y)
            f = K@x
            assert (gap(A)@x==h*A.T@y).all()
            assert (M@f==s-H.T@(s+delta)-(delta+sum(s))*Q(1,n-1)).all()
            # A frozen slack is not in general complementary.
            assert f@M@f==s@s-(s@y)-delta-(delta+sum(s))**2*Q(1,n-1)
            for d in (I[0],np.ones(n,object),np.maximum(0,-f)):
                z = H@d
                t = Q(1,n-1)*(q*(v@z)+delta)
                a = y+t-q*A@z
                w = x+z
                value = a@a+Q(q,h)*(w@gap(A)@w)-(1+t)**2
                assert value==d@M@d-2*delta*q*(v@z)*Q(1,n-1)-delta-delta**2*Q(1,n-1)+s@y
    print('centered, stationary, slack and projection identities passed',flush=True)


def deletion():
    # Exercise both signs using deliberately non-separated test pairs too.
    for q in (3,4):
        A = tree(q,3,1)
        n,h = len(A),q-2
        U,l = inv(eye(n)+q*A)
        assert not check19(A,q,U.sum(1),l)
        U = U*Q(1,l)
        nu = U.sum(1)
        assert np.array_equal(nu,U.sum(0))
        for J,O in [(list(range(n//2)),list(range(n//2,n))),
                    (list(range(2,n-1)),[0,1,n-1])]:
            for M,V,I,T in [(A,U,J,O),(A.T,U.T,O,J)]:
                a,b = q*sum(nu[I])-1,q*sum(nu[T])-1
                u = q*V[:,I].sum(1)
                c = q*sum(u[T])
                L = max(u/nu)
                z = c-1-a-b*L
                assert L>0
                R = np.zeros((n+1,n+1),int)
                R[:n,:n],R[I,-1],R[-1,T] = M,1,1
                w = np.append(L*nu-u,Q(1))
                r = L-q*R@w
                assert min(w)==0 and (r[:-1]==w[:-1]).all() and r[-1]==1+a+z
                value = h*(r@r-L*L)+q*(w@gap(R)@w)
                assert value==-2*(q-1)*a*(L-1-a)+2*(q-1+h*a)*z+h*z*z
                assert sum(r)==L+z
    print('whole-vector boundary formula verified',flush=True)


def orbit_search():
    # Complete normalized scan under the two-orbit theorem for cyclic actions.
    # X is the common within-orbit step set. Normalize 0 in the first cross set.
    stats = Counter()
    for m in (5,8,11,14,17):
        a,b = (m-2)//3,(m+1)//3
        V = set(range(m))
        def graph(S):
            return np.array([[int((j-i)%m in S) for j in range(m)] for i in range(m)])
        cross = [(0,)+c for c in combinations(range(1,m),b-1)]
        for x in combinations(range(1,m),a):
            X = set(x)
            if any((-i)%m in X or any((-i-j)%m in X for j in X) for i in X):
                continue
            J = X|{0}
            for Z in cross:
                stats['step pairs'] += 1
                W = V-{(-i-j)%m for i in J for j in Z}
                if len(W)!=b:
                    continue
                D = graph(X)
                A = np.block([[D,graph(Z)],[graph(W),D]])
                assert free(A,3) and (3*A.sum(1)==2*m-1).all() and (A.sum(1)==A.sum(0)).all()
                if not (saturated(A,3) and prime(A)):
                    continue
                stats['prime tight'] += 1
                assert classify(A,3),('noninterval',maskrows(A),check19(A,3,np.ones(2*m,object),2*m))
    print('cyclic two-orbit tests',dict(stats),flush=True)

if __name__ == '__main__':
    direct()
    algebra()
    cycle_tests()
    matrices()
    deletion()
    extensions()
    orbit_search()
    cut_search()
