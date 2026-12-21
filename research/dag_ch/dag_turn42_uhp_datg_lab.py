"""Turn 42. Deterministic exact replay. Run with the specified Python -B.
All data and working arrays stay in memory. No imports of other workspace scripts.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
import sympy as sp
import numpy as np
from math import lcm

R = sp.Rational

# Graph, flow and algebra routines adapted from the standalone Turn 40 lab.
def masks(rows):
    return np.array([[(row >> j) & 1 for j in range(len(rows))]
                     for row in rows], dtype=np.int64)


def circulant(n, steps):
    a = np.arange(n)
    return np.isin((a[None, :] - a[:, None]) % n, list(steps)).astype(np.int64)


def interval(n, k=1):
    return circulant(n, range(1, k + 1))


def lex(base, blocks):
    """Substitute a list of graphs, preserving both index orders."""
    assert len(base) == len(blocks)
    labels = np.repeat(np.arange(len(base)), [len(b) for b in blocks])
    result = base[np.ix_(labels, labels)]
    offset = 0
    for b in blocks:
        s = slice(offset, offset + len(b))
        result[s, s] = b
        offset += len(b)
    return result


def gap(A):
    return 1 - np.eye(len(A), dtype=np.int64) - A - A.T


def reach(A, t):
    M = np.eye(len(A), dtype=bool)
    Z = A.astype(bool)
    for _ in range(t):
        M |= M @ Z
    return M


def free(A, q):
    return (np.array_equal(A, A.astype(bool)) and
            not np.any(A & reach(A, q-1).T))


def saturated(A, q):
    return np.array_equal(A, ~reach(A, q-1).T)


def prime(A):
    rows = [int.from_bytes(np.packbits(row, bitorder='little'), 'little')
            for M in (A, A.T) for row in M]
    n = len(A)
    allbits = (1 << n)-1
    for i, j in combinations(range(n), 2):
        included = 1 << i
        todo = 1 << j
        while todo and included != allbits:
            b = todo & -todo
            k = b.bit_length()-1
            included |= b
            todo = (todo | (rows[i] ^ rows[k]) | (rows[n+i] ^ rows[n+k])) & ~included
        if included != allbits:
            return False
    return True


def eye(n):
    return np.eye(n, dtype=object)


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b


def maskrows(A):
    return [sum(int(x) << i for i, x in enumerate(row)) for row in A]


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


def game(A,q):
    C = sp.ones(A.rows)-sp.eye(A.rows)
    return (A-C).row_join((q-1)*A).col_join(((q-1)*A.T).row_join(A.T-C))


def audit_relay(A,v,d,x,M,stats):
    # Integer M_ij=3 L_ij v_j. Values b_i in units of 1/d.
    n=len(v)
    p=list(map(int,v))
    X=set(map(int,np.flatnonzero(x)))
    O=[set(map(int,np.flatnonzero(row))) for row in A]
    I=[{j for j in range(n) if i in O[j]} for i in range(n)]
    F=[set(range(n))-O[i]-I[i]-{i} for i in range(n)]
    mass=lambda S:sum(p[i] for i in S)
    val=lambda i,S:int(sum(M[i,j] for j in S))
    assert min(M.flat)>=0 and (M.sum(1)==d).all()
    assert ((M>0)|(~A.astype(bool))).all() and (M<=(3*A+np.eye(n,dtype=int))*v).all()
    delta=[Q(p[i]-d,3)+mass(O[i]) for i in range(n)]
    dx=[Q(p[i]*(i in X)-val(i,X),3)+mass(O[i]&X) for i in range(n)]
    inc=[Q(int(v@M[:,i]),3*p[i]) for i in range(n)]
    eps=[Q(p[i],3)+mass(I[i])-inc[i] for i in range(n)]
    b=[3*sum(p)-d-3*inc[i]-val(i,X) for i in range(n)]
    cost=lambda z:int((3*sum(p)-d)*(v@z)-((1+z)*v)@M@z)
    assert sum(p[i]*b[i] for i in X)==cost(x)
    for i in range(n):
        a=p[i]*b[i]-int((v*x)@M[:,i])
        sign=1-2*int(x[i])
        u=x.copy()
        u[i]=1-u[i]
        assert cost(u)-cost(x)==sign*a-p[i]*int(M[i,i])
    if any(not O[i] for i in X):return
    stats['cuts checked']+=1
    J,B,U={},set(),set()
    for i in X:
        assert b[i]==3*(mass(F[i])-mass(O[i]&X)+delta[i]+dx[i]+eps[i])
        if 2*b[i]>=p[i]:
            U.add(i)
            continue
        sinks=[j for j in O[i] if not O[i]&O[j]]
        if not sinks:
            B.add(i)
            H={u:(O[u]&O[i])|{u} for u in O[i]}
            for a in H:
                for u in H:
                    if a in H[u]: H[u]|=H[a]
            for a,R0 in H.items():
                if all(a in H[u] for u in R0):
                    assert 12*mass(R0&X)>5*p[i]+18*mass(O[i]-X)
            continue
        assert set(sinks)<=X
        J.setdefault(min(sinks),set()).add(i)
    base=sum(Q(p[i]**2,2) for i in X-set(J))
    for j,S in J.items():
        stats['full fibers']+=1
        loss=Q((mass(S)-p[j])**2,2)
        for i in S:
            m=mass(O[i]&S)
            f=mass(F[i]&S)
            q0=mass(O[i]-X)+mass(F[i]-O[j])+delta[j]+dx[i]+eps[i]
            assert q0>=f and b[i]==p[i]-p[j]+3*q0
            for k in O[i]&S:
                assert p[i]+3*m-p[k]-3*mass(O[i]&O[k]&S)<=3*q0
            if m:assert 3*q0>=p[i]+Q(3*m,2)
            di=m+Q(f,2)-3*q0
            assert di<=0
            loss-=p[i]*di
        base+=loss
    base+=sum(p[i]*(b[i]-Q(p[i],2)) for i in U|B)
    assert base==cost(x)
    if not B:assert base>=0
    stats['unassigned']+=len(B)


def mincut(v,d,M):
    # Source--sink cut for a fixed realized rate matrix. All capacities integer.
    n=len(v)
    p=list(map(int,v))
    b=[(3*sum(p)-2*d)*p[i]-int(v@M[:,i]) for i in range(n)]
    c=[[0]*(n+2) for _ in range(n+2)]
    for i in range(n):
        for j in range(n):
            if i!=j:c[i][j]=p[i]*int(M[i,j])
        c[n][i]=max(0,-b[i])
        c[i][n+1]=max(0,b[i])
    res=[r[:] for r in c]
    flow=0
    while True:
        queue=[n]
        prev={n:None}
        for i in queue:
            for j,k in enumerate(res[i]):
                if k and j not in prev:
                    queue.append(j)
                    prev[j]=i
        if n+1 not in prev:break
        arcs=[]
        j=n+1
        while j!=n:
            i=prev[j]
            arcs.append((i,j))
            j=i
        t=min(res[i][j] for i,j in arcs)
        flow+=t
        for i,j in arcs:
            res[i][j]-=t
            res[j][i]+=t
    assert flow==sum(c[i][j] for i in prev for j in range(n+2) if j not in prev)
    x=np.array([int(i in prev) for i in range(n)],np.int64)
    assert flow-sum(c[n])==(3*sum(p)-d)*(v@x)-((1+x)*v)@M@x
    return int(flow-sum(c[n])),x


def named():
    return [masks(row) for row in [
        (1638,7612,4440,12320,8320,6480,4752,10504,13312,6554,6232,12292,8208,1),
        (7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256),
        (30,44,96,100,46,192,384,769,515,7)]]


def star_check(A,v,d,x,M,S,H,sigma=None):
    # d times masses, d^2 times quadratic costs. Integer and rational only.
    n=len(A)
    O=[set(np.flatnonzero(row).tolist()) for row in A]
    Z=set.union(*(O[a]-H for a in H))
    X=set(np.flatnonzero(x).tolist())
    assert reach(A[np.ix_(sorted(H),sorted(H))],len(H)).all()
    p=lambda U:sum(int(v[i]) for i in U)
    w=lambda U:p(U&X)
    theta=d-3*p(Z)
    e=p(H-X)
    z=max(0,theta-e)
    assert theta<=min(int(v[i])+3*p(O[i]&H) for i in H)
    total=credits=0
    for i in S:
        F=set(np.flatnonzero(gap(A)[i]).tolist())
        assert H<=O[i] and Z<=F
        if i not in X:continue
        a=int(v[i])
        b=3*p(set(range(n)))-d-Q(int(v@M[:,i]),a)-int(M[i]@x)
        q=b-a+theta
        eps=a+3*sum(int(v[j]) for j in range(n) if i in O[j])-Q(int(v@M[:,i]),a)
        assert q==3*p(O[i]-X)+3*p(F-Z)+a+3*w(O[i])-int(M[i]@x)+eps
        m,f=p(O[i]&S),p(F&S)
        mx,fx=w(O[i]&S),w(F&S)
        assert q>=3*(e+f)
        c=q-e-mx-Q(fx,2)
        assert c>=Q(fx,2)
        if m:assert 2*q>=2*a+3*m
        for j in O[i]&S:
            t=p(O[j]&O[i]&S)
            assert q>=a+3*m-int(v[j])-3*t
            if not t:assert c>=Q(fx,2)+mx+Q(2*(a-w({j})),3)
        total+=a*(b-Q(a,2))
        credits+=a*c
    assert 2*total==(w(S)-z)**2-z*z+2*w(S)*max(0,e-theta)+2*credits
    if sigma:
        assert set(sigma)==set(sigma.values())==S
        for i,j in sigma.items():assert j in O[i] and not O[j]&O[i]&S
        norm=sum(w({i})**2 for i in S)
        assert credits>=Q(w(S)**2-norm,2)+sum(Q((w({i})-w({j}))**2,3) for i,j in sigma.items())
    return total


def box(A,v,x,floor):
    n=len(A)
    B=3*A+np.eye(n,dtype=np.int64)
    d=int(min(B@v))
    M=floor*A.copy()
    room=B*v-M
    need=d-M.sum(1)
    assert min(need)>=0
    opt=M@x+np.minimum(need,room@x)
    for j in sorted(range(n),key=lambda j:-int(x[j])):
        used=np.minimum(need,room[:,j])
        need-=used
        M[:,j]+=used
    assert not need.any() and np.array_equal(M@x,opt)
    cost=int((3*sum(v)-d)*(v@x)-((1+x)*v)@opt)
    assert cost==int((3*sum(v)-d)*(v@x)-((1+x)*v)@M@x)
    return d,M,cost


def relay():
    rng=Random(42001)
    v=np.array([5,14,2,4,4,4,4,28,85])
    M=np.diag(v)
    M[0,1:3]=[42,5]
    M[0,3:7]=12
    M[1,2],M[1,7]=2,84
    M[2,3:7]=4
    M[2,7]=82
    for j in range(4):
        M[3+j,3+(j+1)%4],M[3+j,7]=12,84
    M[7,8],M[8,0]=72,15
    A=(M>0).astype(np.int64)-np.eye(9,dtype=int)
    x=np.array([1,1,0,1,1,1,1,0,0])
    stats=Counter()
    assert free(A,3) and sum(v)==150
    assert all(not (A[i]@x) or any(A[i,j] and x[j] and not (A[j]*A[i])@x
                for j in range(9)) for i in range(9) if x[i])
    assert A[0,1] and not (A[0]*A[1])@x and min((A@A[0])[A[0]>0])>0
    assert 3*sum(v)-100-Q(int(v@M[:,0]),5)-int(M[0]@x)==-5
    assert (3*sum(v)-100)*(v@x)-((1+x)*v)@M@x==9089
    assert mincut(v,100,M)[0]==0
    audit_relay(A,v,100,x,M,stats)
    star_check(A,v,100,x,M,{0},set(range(3,7)))
    # Each cycle's uniform row price has norm squared 16/a.
    for size in [4,5,16,19]:
        H=interval(size)
        h=(sp.eye(size)+3*sp.Matrix(H)).T*sp.ones(size,1)/size
        assert max(h)<=1 and h.dot(h)==R(16,size)
        if size>=16:assert (sp.eye(size)-h*h.T).is_positive_semidefinite
    # Odd cycles and attached trees, exact marginal feasibility for (5).
    for n in (5,7,15):
        a=2*n//5
        J=[{(r+2*j)%n for j in range(n//2)} for r in range(n)]
        assert all(not any((i+1)%n in S for i in S) for S in J)
        assert Q(n//2,n)>=Q(2,5) and Q(3,5)*Q(2,3)==Q(2,5)
    graphs=[(A,None) for A in named()]
    for d,r in [(1,1),(1,2),(2,1),(2,2)]:
        a,h=3*d+1,3*r+1
        A=lex(interval(a,d),[interval(h,r)]*a)
        n=len(A)
        assert free(A,3) and np.all(1+3*A.sum(1)==n)
        assert all(min((A@row)[row>0])>0 for row in A)
        groups=[]
        for i in range(a):
            start=h*i
            S=set(range(start,start+h))
            H={((i+d)%a)*h+j for j in range(h)}
            sigma={start+j:start+(j+r)%h for j in range(h)}
            groups.append((S,H,sigma))
        v=x=np.ones(n,dtype=np.int64)
        M=np.eye(n,dtype=np.int64)+3*A
        old=stats['unassigned']
        audit_relay(A,v,n,x,M,stats)
        assert stats['unassigned']==old+n and mincut(v,n,M)[0]==0
        assert sum(star_check(A,v,n,x,M,*g) for g in groups)==-Q(n,2)
        graphs.append((A,groups))
    for A,groups in graphs:
        n=len(A)
        assert free(A,3) and n<=49
        # int64 worst-case cut and box terms are below 10^11 here.
        for trial in range(32):
            v=np.array([rng.randrange(20,91) for i in range(n)],dtype=np.int64)
            if trial<12:v=np.array([60+rng.randrange(-2,3) for i in range(n)])
            x=np.array([int(rng.randrange(12)>trial%6) for i in range(n)])
            if trial%4==0:x[:]=1
            for floor in (0,1):
                d,M,cost=box(A,v,x,floor)
                minimum,y=mincut(v,d,M)
                assert minimum==0 and cost>=minimum
                stats['boxes']+=1
                if floor:
                    audit_relay(A,v,d,x,M,stats)
                    if groups:
                        a=sum(star_check(A,v,d,x,M,*g) for g in groups)
                        assert a+Q(int((v*v)@x),2)==cost
    assert stats['boxes']==448 and stats['unassigned']==282
    print("Relay, integer box optima and certified minimum cuts",dict(stats),flush=True)

def rigidity():
    # Test tight laws on complete substitutions, with independent expansions.
    for q in (3,4):
        for ex in (set(),{0},{0,2}):
            blocks=[interval(q+1) if i in ex else interval(1,0) for i in range(q+1)]
            A=lex(interval(q+1),blocks)
            n=len(A)
            assert free(A,q) and saturated(A,q) and not cliques(A,4)
            p=sp.Matrix([R(1,(q+1)*len(Z)) for Z in blocks for i in range(len(Z))])
            B=sp.eye(n)+q*sp.Matrix(A)
            assert B*p==B.T*p==sp.ones(n,1) and sum(p)==1
            if ex:assert not prime(A)
            mass=lambda ix:sum(p[j] for j in ix)
            for G in (A,A.T):
                O=[set(np.flatnonzero(row).tolist()) for row in G]
                I=[set(np.flatnonzero(row).tolist()) for row in G.T]
                if ex:assert any(p[i]==max(p) and all(O[i]&O[j] for j in O[i]) for i in range(n))
                for i in range(n):
                    F=set(range(n))-{i}-O[i]-I[i]
                    H=set.union(*(O[j] for j in O[i]))-O[i]
                    if q==4:
                        assert 4*mass(H)>=1-mass(O[i])
                        if p[i]==max(p):assert mass(O[i])==mass(H)==R(1,5)
                    else:
                        for j in O[i]:
                            assert p[j]+3*mass(O[j]&O[i])==p[i]+3*mass(F-O[j])
                            for k in O[i]&O[j]:
                                common=F&O[j]&O[k]
                                assert all(not O[l]&common for l in common)
    for q,d in [(4,1),(4,2),(4,5),(3,3),(3,2)]:
        n=q*d+1
        A=interval(n,d)
        assert free(A,q)
        if q==4:
            S=circulant(n,[d])
            ball=reach(A,2).astype(int)-np.eye(n,dtype=int)
            assert np.array_equal(ball,A+S@A) and np.array_equal(ball,A+A@S)
            assert (ball+ball.T+np.eye(n,dtype=int)==1).all()
            assert not np.any((A.T@A)*S) and not np.any((A@A.T)*S)
            assert bool(cliques(A,4))==(d>=3)
        else:
            assert not cliques(A,5)
            for i,j in zip(*np.where(A)):
                U=np.flatnonzero(A[i]*A[j])
                V=np.flatnonzero(A[:,i]*A[:,j])
                assert len(U)==len(V)
                if len(U):
                    assert 3*len(V)-2*len(U)>=1 and 3*len(U)-2*len(V)>=1
                    assert min(A[np.ix_(U,U)].sum(1))==min(A[np.ix_(V,V)].sum(0))==0
    # Symbolic elimination of the sphere and the common-set tests.
    b,c,z,u,v=sp.symbols("b c z u v")
    D=lambda x:(1-x)/4
    assert sp.expand(16*(b+D(b)+D(c)+D(z)+(1-D(z))/4-1+z))==12*b-4*c+13*z-1
    r=3*v-2*u-2*c+b
    s=3*u-2*v-2*b+c
    assert sp.expand(3*r+2*s)==5*v-4*c-b and sp.expand(2*r+3*s)==5*u-c-4*b
    assert sp.expand(c+3*(u-v+(c-b)/3)-u+r)==0
    assert sp.expand(1-3*(D(c)*4/3+2*(c-b)/3+u-v)-v+s)==0
    print("Rigidity, cell equalities, compatibility and common-set bounds passed")


def leader():
    # Exact piecewise-quadratic maximization in the proof of (11).
    a=sp.Symbol("a")
    u=1-a
    B=R(13,8)
    lines=[sp.Integer(0),a,2*u/3,u/3,4*(u-R(1,8))/9]
    cuts={sp.Integer(0),B/3,B/4}
    for f,g in combinations(lines,2):
        for r in sp.solve(f-g,a):
            if 0<r<B/3:cuts.add(r)
    cuts=sorted(cuts)
    vals=[]
    for lo,hi in zip(cuts,cuts[1:]):
        mid=(lo+hi)/2
        at=lambda f:f.subs(a,mid)
        vmax=min(lines[1:3],key=at)
        for j in (3,4):
            for v in [lines[0],vmax,lines[j]]:
                if at(v)>at(vmax):continue
                L=2*u/3-v if j==3 else 4*(u-v-R(1,8))/5
                c=min([v,L],key=at)
                P=sp.expand(4*(a*a+v*v+c*(u-v))-(0 if mid<B/4 else (4*a-B)**2)-4+B**2)
                assert sp.degree(P,a)<=2
                candidates=[lo,hi]+[x for x in sp.solve(P.diff(a),a) if lo<x<hi]
                vals.extend(P.subs(a,x) for x in candidates)
    assert max(vals)==-R(71,8880)<0
    assert 1+4/B==R(45,13)<R(3462,1000)
    print("Leader continuous upper bound minus required value, maximum",max(vals))


def branch2():
    leader()
    # Threshold deletion algebra, new tangent and endpoint signs.
    a,r,lam,p,d0,N,v,Ri,R0=sp.symbols("a r lam p d0 N v Ri R0",positive=True)
    raw=-d0-r*r+a*a*v-2*lam*a*(1-d0-r+a*v)+N*(lam*a)**2+2*lam*a-(lam*a)**2
    rhs=a*a*(v-2*lam*v+(N-1)*lam**2)+2*lam*a*(d0+r)-d0-r*r
    assert sp.expand(raw-rhs)==0
    assert sp.expand((r+a*lam)**2-4*r*a*lam-(r-a*lam)**2)==0
    assert sp.factor((v-2*lam*v+N*lam**2).subs(v,N*lam**2)/(2*lam))== -N*lam*(lam-1)
    assert sp.simplify(lam*(1-lam)*(1+1/lam)-(1-lam**2))==0
    assert sp.diff(1+p**(-R(1,2)),p,2)==3/(4*p**R(5,2))
    L=R(9,2)
    b=4/(L-1)
    cap=b*L/(2*(L-1)*(1+sp.sqrt(L-1)))
    assert b==R(8,7) and cap<R(13,50) and 2*(4-sp.sqrt(12))<R(27,25)
    assert 4-b*b>R(27,25)*(1+R(13,50))*(b+3*R(13,50))
    q,m,Y,i,P=sp.symbols("q m Y i P",positive=True)
    assert sp.expand(q*m*Y*P+1-Y*i+Y*(1-P-i)-q-
             (Y*((q*m-1)*P-2*i-(q-2))-(q-1)*(1-Y)))==0
    assert R(5,3)*R(24,13)-3==R(1,13) and R(1,13)-R(2,100)>R(1,26)
    c,k,b=sp.symbols("c k b")
    assert sp.expand(k**2-b**2-k**2*(1-c*b)**2-b*(2*k*k*c-b*(1+k*k*c*c)))==0
    for q0 in (3,4,8):
        n=q0*3+1
        A=sp.Matrix(interval(n,3))
        F=sp.ones(n)-sp.eye(n)-A-A.T
        E=[i for i in range(n) if i%3]
        o=sp.ones(n,1)
        M=q0*(q0-2)
        T=A.extract(E,range(n))
        G=F/M+T.T*T
        assert G.det()!=0
        t=G.inv()*T.T*sp.ones(len(E),1)
        assert A.T*o-G*t==(n-1-3)*o+G*((3*M-1)*t-M*o)
        assert (3*t-o).dot(G*(3*t-o))==(3*t-o).dot(F*(3*t-o))/M+(T*(3*t-o)).dot(T*(3*t-o))
    print("Branch 2, moving erasure, response and diffuse-price bounds passed")

def ctrl():
    A=sp.zeros(6)
    for i in range(4):A[i,(i+1)%4]=2999
    for i,j in [(4,0),(3,4),(5,2),(1,5)]:A[i,j]=3000
    A[4,1]=A[0,5]=1067
    A[2,4]=A[5,3]=1056
    A[4,5]=600
    yield "A39",3,A/3000
    for q,n,ed,d in [(3,10,[(4,0,2),(6,1,1),(6,2,7),(7,3,1),(8,4,5)],500),
                     (4,9,[(6,3,1),(7,4,1),(8,5,1)],20)]:
        A=sp.Matrix(interval(n,n//q))
        for i,j,v in ed:A[i,j]=R(v,d)
        yield "T38/"+str(q),q,A
    yield "steps124",3,sp.Matrix(circulant(7,[1,2,4]))*R(71,100)


def aggregate(A,q,t,z,eta=None):
    n=A.rows
    k,m=q-1,q*(q-2)
    u,v=t+k*z,z+k*t
    G=game(A,q)
    sc=G*t.col_join(z)
    s,r=sc[:n,:],sc[n:,:]
    pair=u.dot(s)+v.dot(r)
    H=lambda x,y:x*x-max(0,x-y)**2
    if eta is None:eta=min(sc)
    assert eta<=min(sc)
    score=2*(n-2)*pair
    floor=2*(n-2)*eta*(sum(u)+sum(v))
    cost=loss=rebate=0
    F=sp.ones(n)-sp.eye(n)-A-A.T
    for i in range(n):
        ix=[j for j in range(n) if j!=i]
        for j in ix:
            for a,b,d in [(t[j],s[j],t[i]-A[j,i]*u[i]),(z[j],r[j],z[i]-A[i,j]*v[i])]:
                score+=m*H(a,b+d)
                loss+=d*d
                rebate+=max(0,b+d-a)**2
                floor+=m*H(a,eta+d)
        for B,w,y in [(A,u,t),(A.T,v,z)]:
            w1=w.copy()
            w1[i]=0
            b=sum(y)-y[i]
            cost+=m*(sum(max(0,b-h)**2 for j,h in enumerate(B*w1) if j!=i)-b*b)+w1.dot(F*w1)
    assert score==-cost and floor<=score
    assert score==2*(n-2)*(pair+m*(t.dot(s)+z.dot(r)))+m*(rebate-loss-(n-3)*(s.dot(s)+r.dot(r)))
    if all(a in (0,1) for a in A):
        assert loss==sum((n-1-sum(A[:,i]))*t[i]**2+sum(A[:,i])*k*k*z[i]**2+
                   (n-1-sum(A[i,:]))*z[i]**2+sum(A[i,:])*k*k*t[i]**2 for i in range(n))
        if eta>0:
            damage=sum(2*a*max(0,b-eta)+max(0,b-eta)**2
                       for i in range(n) for j in range(n) if A[i,j]
                       for a,b in [(t[i],k*z[j]),(z[j],k*t[i])])
            assert floor>=2*(n-2)*q*eta*(sum(t)+sum(z))-m*damage
    return score,floor


def erased(A,q,p,e):
    k,h,n=q-1,q-2,A.rows
    o=sp.ones(n,1)
    B=sp.eye(n)+q*A
    g=B.T*p-o
    F=sp.ones(n)-sp.eye(n)-A-A.T
    P=sum(p)
    assert P==1-e and B*p==o
    delta=e*(1+q*P/h)
    assert p.dot(p)+R(q,h)*p.dot(F*p)-1==-delta
    assert -q*A.T*p+R(q,h)*F*p==-(q*e*o+k*g)/h
    assert p.dot(g)==0
    C=P*sum(1/x for x in p)/n**2-1
    assert C>=0 and C/P==sum(x*(1/(n*x)-1/P)**2 for x in p)
    assert (sum(g)/n)**2<=C*sum(x*y*y for x,y in zip(p,g))/P
    total=rem=var=right=0
    for i in range(n):
        a=(q*sum(A[:,i])-1)*p[i]-e
        rho=a/(n-2)
        assert rho<=1
        w=p.copy()
        w[i]=0
        residual=(1-rho)*o-q*A*w
        residual[i]=0
        J=sum(min(z,0)**2 for z in residual)
        value=sum(max(z,0)**2 for z in residual)+R(q,h)*w.dot(F*w)-(1-rho)**2
        cost=q*q*A[:,i].dot(A[:,i])*p[i]**2
        assert value==cost-delta-p[i]**2+2*(q*e+k*g[i])*p[i]/h-a*rho-J
        total+=value/p[i]
        rem+=J/p[i]
        var+=(a-(n-2)*p[i])**2/((n-2)*p[i])
        right+=cost/p[i]
    assert total==right+2*(n*q*e+k*sum(g))/h-delta*sum(1/x for x in p)-(n-1)*P-var-rem
    return total


def branch1():
    A0,G0,y,g=sp.symbols("A0 G0 y g", positive=True)
    u=(A0+sp.sqrt(A0**2+G0))/2
    assert sp.simplify(u*(1+y*y)-A0-sp.sqrt(G0)*y-u*(y-sp.sqrt(G0)/(2*u))**2)==0
    assert sp.expand((1+g)*(G0-g)+g*g-(G0-1)*g)==G0
    endpoint=(3+sp.sqrt(21))/12
    assert sp.simplify(u.subs({A0:R(1,2),G0:R(1,3)})-endpoint)==0 and endpoint<R(632,1000)
    for name,q,A in ctrl():
        n,k,h=A.rows,q-1,q-2
        o=sp.ones(n,1)
        I=sp.eye(n)
        K=I+q*A-sp.ones(n)
        H=K.inv()
        assert min(H)>0
        G=game(A,q)
        e=1/(1+sum(H))
        p,la=e*H*o,e*H.T*o
        D=p-la
        W=G.inv()*sp.ones(2*n,1)
        assert min(W)>0
        vals=[aggregate(A,q,W[:n,:],W[n:,:])[0]]
        fill=D/h
        if name=="A39":
            fill=sp.Matrix([min(la[i],max(-p[i],fill[i])) for i in range(n)])
            assert sum(fill)==0
        for d in [sp.zeros(n,1),fill]:
            t,z=la-d,p+d
            assert min(t)>=0 and min(z)>=0
            diff=D-h*d
            assert G*t.col_join(z)==((e+sum(d))*o-k*d-(I+A)*diff).col_join(
                                      (e-sum(d))*o+k*d+(I+A.T)*diff)
            if name.startswith("T38") and d==D/h:assert min(G*t.col_join(z))>0
            a=max(map(abs,d))
            L=min(sum(min(a,la[i],D[i]/h) for i in range(n) if D[i]>0),
                  sum(min(a,p[i],-D[i]/h) for i in range(n) if D[i]<0))
            assert L==sum(max(0,z0) for z0 in d)
            floor=e-sum(map(abs,D))/2+h*L-k*a
            vals.append(aggregate(A,q,t,z,floor)[0])
        scores=[erased(A,q,p,e),erased(A.T,q,la,e)]
        if name!='steps124':assert min(scores)>0
        if name=="steps124":
            assert G*sp.ones(2*n,1)==R(39,100)*sp.ones(2*n,1)
            assert aggregate(A,q,o,o)[0]/(2*n)==R(6129,2500)
            assert min(vals)>0 and max(scores)<0
        else:assert max(vals)<=0
        print(name,"aggregate signs",list(map(sp.sign,vals)),"weighted excess signs",list(map(sp.sign,scores)))
    # A nonzero directed transport from perturbed columns. This binary
    # positive game control has short cycles and constant row/column sums.
    for q,n,d in [(3,5,2),(4,7,3)]:
        A=sp.Matrix(interval(n,d))
        o,I=sp.ones(n,1),sp.eye(n)
        K=I+q*A-sp.ones(n)
        G=game(A,q)
        r,l=o.copy(),o.copy()
        r[0]+=R(1,10)
        l[1]+=R(1,10)
        a=min(min(K*r),min(K.T*l))
        cost=R(1,10)
        assert G*l.col_join(r)==(K*r-(I+A)*(r-l)).col_join(K.T*l+(I+A.T)*(r-l))
        assert a>cost/(q-1)
        gamma=R(q*d-(n-1),2*n)
        x=sp.ones(2*n,1)/(2*n)
        assert G*x==G.T*x==gamma*sp.ones(2*n,1)
        b=(a-cost/(q-1))/(sum(r)+sum(l)+2*cost/(q-1))
        assert 0<b<=gamma
        aggregate(A,q,x[:n,:],x[n:,:],b)
    for A in named():
        n=len(A)
        aggregate(sp.Matrix(A),3,sp.Matrix(range(n)),sp.Matrix(range(n,0,-1)))
    print("Deletion expansion, directed transport and inverse-weighted erasures verified")

def cap_algebra():
    # Formula valid for all path lengths, plus actual contact submatrices.
    q,c=sp.symbols("q c")
    a=2-q
    products=a*a+2*a+(q-2)
    assert sp.expand((2*a+q-1)**2-2*products+(q-1)*(q-3))==0
    H,X,Y,M=sp.symbols('H X Y M')
    assert sp.expand((H+X)*(H+Y)-(1+M)*X*Y-H*(H+X+Y)+M*X*Y)==0
    for q in [3,4,5,9,17]:
        n=q+1
        m=q*(q-2)
        A=sp.Matrix(interval(n))
        v=sp.Matrix([2-q]+[1]*(q-1)+[2-q])
        c=R(3,8)
        M=m*c
        x,y=n-2,n-1
        assert (A*v)[:q-1,:]==sp.ones(q-1,1)
        assert v.dot((sp.ones(n)-A-A.T)*v)==-(q-1)*(q-3)
        for i,j in product([0,1],repeat=2):
            T=[a for a,b in [(x,i),(y,j)] if b]
            S=[a for a in [x,y] if a not in T]
            mat,_,_=qmat(A,c,m,S,T)
            V=v.col_join(sp.ones(1,1))
            value=V.dot(mat*V)
            assert value==-(q-1)*(q-3)-c*v.dot(v)-M+2*M*(q-1)*(i-(q-2)*j)-M*c*(i+(q-2)**2*j)
            if not i or j:assert value<0
        # Exhaust all possible contact intervals of span at most two.
        for i in range(q-2):
            for extra in [None,i-1,i+2]:
                if extra is not None and not 0<=extra<q-1:continue
                left={i}
                right={i+1}
                if extra is not None:(left if extra<i else right).add(extra)
                assert max(right)-min(left)<=2
                assert [p for p in left if p+1 in right]==[i]
                assert left=={i} or right=={i+1}
                for j in range(i):assert i-j+2<=q
    A=np.kron(np.eye(2,dtype=int),interval(4))
    A[0,4]=1
    A[4,1:3]=A[5,1:4]=1
    A[6:,:4]=1
    A[6:,2]=0
    assert free(A,3) and reach(A,8).all()
    F=sp.Matrix(gap(A))
    A=sp.Matrix(A)
    I=sp.eye(8)
    T=(2*I).row_join(I).col_join(I.row_join(2*I))
    B=T*game(A,3)
    assert B==B.T==(-2*F).row_join(3*A-F).col_join((3*A.T-F).row_join(-2*F))
    inp=sp.Matrix([0,0,0,0,4512,3072,2592,5376,4008,2856,2280,6696,0,0,0,0])
    assert min(B*inp)==144
    # Strict-gap identity on actual two-sided stationary data (triangle control of T40).
    A=sp.Matrix([[0,R(11,14),R(4,5),0,0],
        [0,0,R(129,140),R(151,1715),0],[0,0,0,R(129,140),R(4,5)],
        [R(887,1300),0,0,0,R(11,14)],[R(76957,84500),R(887,1300),0,0,0]])
    c,m=R(11,16),3
    M=m*c
    l=sp.Matrix([8,7,15,0,14])
    d=R(7,4)*l[::-1,:]
    s,t=R(7,40)*sp.eye(5)[:,3],R(1,10)*sp.eye(5)[:,1]
    pos=lambda z:z.applyfunc(lambda x:max(x,0))
    norm=lambda z:z.dot(z)
    for A,u,v,S,T in [(A,l,d,s,t),(A.T,d,(1+M)*l,(1+M)*t,s)]:
        w,b=u+v,sum(u)
        F=sp.ones(5)-sp.eye(5)-A-A.T
        D=F+(1-c)*sp.eye(5)
        o=sp.ones(5,1)
        z=w+M*u
        r=b*o-A*w
        assert r==c*u+T-S and S==pos(-r) and T==pos(r-c*w)
        assert D*w==M*(A.T*u-T) and D*z==M*(A*v-S)
        assert norm(pos(r))-norm(T)+w.dot(D*w)/m==c*b*b
        I=sp.eye(5)
        assert min((2*I).row_join(I).col_join(I.row_join(2*I))*game(A,3)*u.col_join(v/2))>0
        nr=lambda Z:sum(h*h for h,s0 in zip(Z,S) if not s0)
        for a in (0,R(1,3),b):
            for beta in [sp.zeros(5,1),o,3*w]+[6*I[:,i] for i in range(5)]:
                V=w+beta
                val=norm(pos((b-a)*o-A*V))+V.dot(F*V)/m-(b-a)**2
                J=A*beta+a*o
                difference=nr(T-J)+beta.dot(F*beta)/m-2*c*T.dot(beta)
                difference-=(1-c)*(norm(w)+2*w.dot(beta))/m+(a-(1-c)*b)**2+c*(1-c)*b*b
                difference-=nr(pos(J-c*u-T))
                assert val==difference
    tau,coef,x=sp.symbols("tau coef x",positive=True)
    assert sp.expand(coef*tau**2-2*x*tau+x*x/coef-coef*(tau-x/coef)**2)==0
    print("Contact path, ramp and strict-gap expansion in both orientations verified")


def cap_min(B,D,w,m=3):
    # B=D*A integer. Evaluate the exact minimum m D^2 Phi_1 for fixed w.
    n=len(w)
    assert n<=50 and max(w)<=200 and D<=100 and min(w)>=0
    W=D*int(sum(w))
    f=D*int(w@(D*(np.ones((n,n),dtype=np.int64)-np.eye(n,dtype=np.int64))-B-B.T)@w)
    lo,hi=list(map(int,B@w)),list(map(int,B@w+D*w))
    assert max(hi)<=W
    knots=sorted(set([0,W]+lo+hi))
    assert f>=0
    # Sweep the derivative and polynomial coefficients across all breakpoints.
    jumps=Counter(lo)
    jumps.subtract(hi)
    a,b,c=-1,0,0
    best=Q(f)
    arg=Q(0)
    for t,end in zip(knots,knots[1:]):
        a+=jumps[t]
        b+=jumps[t]*t
        c+=jumps[t]*t*t
        for u in (t,end):
            val=f+m*(a*u*u-2*b*u+c)
            if val<best:best,arg=Q(val),Q(u)
        if a>0 and a*t<b<a*end:
            val=Q(f+m*c)-Q(m*b*b,a)
            if val<best:best,arg=val,Q(b,a)
    assert best==f+m*(sum(max(0,arg-u)**2 for u in lo)-sum(max(0,arg-u)**2 for u in hi)-arg**2)
    return best/Q(m*D*D),arg/D


def augment(A,q,rng):
    n=len(A)
    edges=[(i,j) for i in range(n) for j in range(n) if i!=j]
    rng.shuffle(edges)
    for i,j in edges:
        if not A[i,j] and not reach(A,q-1)[j,i]:A[i,j]=1
    assert free(A,q) and saturated(A,q)
    return A


def cap_search():
    rng=Random(42501)
    counts=Counter()
    seen=set()
    # Saturate Hamiltonian starts and mutate high-coverage starts.
    for n in range(7,13):
        for seed in range(32):
            A=interval(n,1 if seed%2 else (n-1)//3)
            for i,j in zip(*A.nonzero()):
                if (j-i)%n!=1 and rng.randrange(5)<3:A[i,j]=0
            A=augment(A,3,rng)
            seen.add(tuple(maskrows(A)))
            counts['supports']+=1
            if prime(A):counts['prime']+=1
            D=64
            B=A*D
            for i,j in zip(*np.nonzero(A)):
                if rng.randrange(3)==0:B[i,j]-=rng.randrange(1,25)
            if (A*D==B).all():B[0,1]-=1
            assert np.array_equal(B>0,A) and not np.any((B@B)*B.T)
            assert min(B.flat)>=0 and max(B.flat)<=D
            w=np.full(n,24,dtype=np.int64)
            current=cap_min(A,1,w)[0]/int(sum(w))**2
            for it in range(36):
                if it%9==0:
                    z=np.array([rng.randint(1,50) for i in range(n)])
                else:
                    z=w.copy()
                    j=rng.randrange(n)
                    z[j]=max(0,min(150,z[j]+rng.randrange(-18,19)))
                    if not z.any():z[j]=1
                b,t=cap_min(A,1,z)
                c,r=cap_min(B,D,z)
                assert c>=b>=0
                counts['paired columns']+=1
                if 0<r<sum(z):
                    v=B@z
                    if min(v)<D*r<max(v) and min(v+D*z)<D*r:counts['both clips at minimizer']+=1
                value=b/int(sum(z))**2
                if value<=current or it%9==0:w,current=z,value
    assert counts['paired columns']==6912 and counts['both clips at minimizer']==3720
    counts['distinct labeled']=len(seen)
    print("Girth-constrained cap stress, all thresholds per column",dict(counts),flush=True)

def tight_search():
    # A targeted search, not an enumeration. Prefer legal edges that
    # do not create a forbidden clique, then require actual saturation.
    rng=Random(42103)
    counts=Counter()
    seen=set()
    for q,k in [(3,4),(3,5),(4,4)]:
        for trial in range(160):
            n=rng.randint(q+3,18)
            if trial%4==0:n=q*2+1
            if trial%4==1:n=2*q+1
            if trial%4==1:
                A=lex(interval(q+1),[interval(q+1)]+[interval(1,0)]*q)
            else:A=interval(n,min((n-1)//q,k-2))
            for i,j in zip(*A.nonzero()):
                if (j-i)%n!=1 and rng.randrange(4)<(1+trial%3):A[i,j]=0
            edges=[(i,j) for i in range(n) for j in range(n) if i!=j and not A[i,j]]
            rng.shuffle(edges)
            for i,j in edges:
                if reach(A,q-1)[j,i]:continue
                common=np.flatnonzero((A[i]+A[:,i])*(A[j]+A[:,j]))
                if len(common)>=k-2 and cliques(A[np.ix_(common,common)],k-2):continue
                A[i,j]=1
            assert free(A,q) and not cliques(A,k)
            key=q,tuple(maskrows(A))
            if key in seen or not saturated(A,q):continue
            seen.add(key)
            counts['saturated']+=1
            if not prime(A):continue
            counts['prime']+=1
            B=sp.eye(n)+q*sp.Matrix(A)
            o=sp.ones(n,1)
            for G in [B,B.T]:
                v=G.inv()*o
                assert G*v==o
                counts['laws']+=1
                if min(v)<=0 or sum(v)!=1:continue
                counts['tight']+=1
                assert G.T*v==o
                d=(n-1)//q
                assert q*d+1==n
                # Certify isomorphism via the unique last-step selector.
                O=[{j for j in range(n) if G[i,j]==q} for i in range(n)]
                last=[[j for j in r if not O[j]&r] for r in O]
                assert all(len(row)==1 for row in last)
                ix=[0]
                while last[ix[-1]][0]!=0:ix.append(last[ix[-1]][0])
                assert len(set(ix))==n
                assert all(O[ix[a]]=={ix[b] for b in range(n) if 1<=(d*(b-a))%n<=d} for a in range(n))
    assert (counts['saturated'],counts['prime'],counts['laws'],counts['tight'])==(71,53,106,6)
    print("Sampled saturation and exact right-law search",dict(counts),flush=True)


def cloning():
    # Explicit exterior reassignment with selector-edge constraints.
    # Directed 4-cycle X, every tail hits the same exterior target r.
    # Total scaled mass in r equals 1, use 16 clones and bipartite independent sets.
    A=np.zeros((5,5),dtype=np.int64)
    A[:4,:4]=interval(4)
    A[:4,4]=1
    assert free(A,3)
    L=sp.zeros(5)
    for i in range(4):
        L[i,(i+1)%4]=R(1,3)
        L[i,4]=R(1,4)
    L[4,4]=R(1,3)
    p=sp.Matrix([R(1,4)]*4+[1])
    assert L*p==sp.ones(5,1)/3
    def cut(L,p):
        x=p.copy()
        for j in range(4,len(p)):x[j]=0
        return x.dot((sum(p)-R(1,3))*sp.ones(len(p),1)-L.T*p-L*x)
    B=sp.zeros(20)
    B[:4,:4]=L[:4,:4]
    B[4:,4:]=(sp.eye(16)+3*sp.Matrix(interval(16,5)))/3
    for j in range(16):
        for i in range(4):
            if i%2==j%2:B[i,j+4]=R(1,2)
    v=sp.Matrix([R(1,4)]*4+[R(1,16)]*16)
    assert B*v==sp.ones(20,1)/3 and cut(B,v)==cut(L,p)
    G=np.array([[int(i!=j and bool(B[i,j]>0)) for j in range(20)] for i in range(20)])
    assert free(G,3) and all(not (G[i]&G[(i+1)%4]).any() for i in range(4))
    # Four disjoint square components sharing one upstream tail.
    price=sp.ones(4,1)
    P=sp.diag(*[price*price.T/4 for _ in range(4)])
    assert P*P==P and P.T==P
    print("Exterior cloning, stable sets and split-square certificate passed")


def compression():
    # Direct verification of the three threshold regimes and of the
    # external gap comparison on one-sided equal-predecessor cells.
    def psi(u,r):
        return max(0,r)**2-max(0,r-u)**2
    def val(A,w,b,m):
        f=gap(A)
        return sum(psi(int(u),b-int(t)) for u,t in zip(w,A@w))+Q(int(w@f@w),m)
    for q,d in [(3,2),(4,3),(7,2)]:
        m=q*(q-2)
        H=interval(q*d+1,d)
        s=len(H)
        A=lex(interval(q+1),[H]+[interval(1,0)]*q)
        A[:s:2,s]=0
        assert free(A,q)
        w=np.array([1+(i*i+5*i)%11 for i in range(len(A))])
        g=w[:s].copy()
        u=int(g.sum())
        t=int(w[s])
        for a in [-1,0,1,u//2,u,u+1,u+3]:
            internal=val(H,g,a,m)
            if a>=u:
                assert internal==psi(u,a)+(1+Q(1,m))*int(g@gap(H)@g)
            assert internal>=psi(u,a)
            merged=w.copy()
            merged[:s]=0
            merged[1]=u
            assert val(A,w,t+a,m)>=val(A,merged,t+a,m)
        assert cap_min(H,1,g,m)[0]>=0
        assert (len(H)-1-d)**2==(1+m)*d*d
    # Universal algebra in the upper regime, in terms of total internal
    # mass u, squared norm b, and directed quadratic a.
    u,r,b,a,m=sp.symbols("u r b a m",positive=True)
    F=u*u-b-2*a
    assert sp.simplify(2*r*u-b-2*a+F/m-(2*r*u-u*u)-(1+1/m)*F)==0
    # The nonnegative subtracted and circulation terms of the relay theorem.
    x,y,z,theta,e,v=sp.symbols("x y z theta e v")
    assert sp.expand(2*(x*(x-y)+y*(y-z)+z*(z-x))-(x-y)**2-(y-z)**2-(z-x)**2)==0
    assert sp.expand((v-theta+e)**2-(theta-e)**2-v*v+2*v*(theta-e))==0
    print("One-sided compression, upper-threshold identity and circulation verified")


if __name__=="__main__":
    relay()
    cloning()
    rigidity()
    tight_search()
    branch2()
    branch1()
    cap_algebra()
    compression()
    cap_search()
    print("PASS Turn 42. All exact checks completed. Finite searches do not prove unrestricted CH.")

