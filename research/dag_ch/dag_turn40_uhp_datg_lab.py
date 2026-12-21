"""Turn 40. Deterministic exact replay. Run with the specified Python -B.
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

# Inlined from dag_controls.py for standalone replay.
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

# Inlined from dag_turn14_trackA_lab.py for standalone replay.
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

# Inlined from dag_turn26_uhp_datg_lab.py for standalone replay.
def eye(n):
    return np.eye(n, dtype=object)

# Inlined from dag_turn32_uhp_datg_lab.py for standalone replay.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b


def maskrows(A):
    return [sum(int(x) << i for i, x in enumerate(row)) for row in A]

# Inlined from dag_turn34_uhp_datg_lab.py for standalone replay.
def graph10():
    return masks([30,44,96,100,46,192,384,769,515,7])

# Inlined from dag_turn35_uhp_datg_lab.py for standalone replay.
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

# Inlined from dag_turn38_uhp_datg_lab.py for standalone replay.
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

# Inlined from dag_turn39_trackA_lab.py for standalone replay.
def pd(M):
    return all(M[:j,:j].det(method="domain-ge")>0 for j in range(1,M.rows+1))


def check_track_a_control():
    n=6
    e=sp.ones(n,1);J=e*e.T;I=sp.eye(n)
    N=sp.zeros(n)
    for i in range(4):N[i,(i+1)%4]=2999
    for i,j in [(4,0),(3,4),(5,2),(1,5)]:N[i,j]=3000
    N[4,1]=N[0,5]=1067
    N[2,4]=N[5,3]=1056
    N[4,5]=600
    N=N/1000
    assert min(N)>=0 and max(N)==3 and N.multiply_elementwise(N.T)==sp.zeros(n)
    perm=[1,0,3,2,5,4]
    assert N.extract(perm,perm)==N.T and (N**3).trace()>0
    K=I+N-J
    H=K.inv()
    G=3*(J-I)-N-N.T
    M=I-J/5-2*(H+H.T)
    assert min(H)>0 and min(G)>=0
    x=H.T*(I[:,4]-2*I[:,5])
    z=H*(I[:,5]-2*I[:,4])
    assert min(x)>0 and min(z)>0 and sum(x)==sum(z)
    assert K.T*x+2*K*z==-3*I[:,4] and 2*K.T*x+K*z==-3*I[:,5]
    game=(I+N/3-J).row_join(2*N/3).col_join((2*N.T/3).row_join(I+N.T/3-J))
    assert min(game.inv()*sp.ones(12,1))>0
    P=H*e/(1+sum(H))
    assert sum(P)<1 and (I+N)*P==e and P.dot((I+G)*P)<1
    lam=H.T*e/(1+sum(H))
    assert (I+N.T)*lam==e and sum(lam)==sum(P)
    for c,d in [(1,1),(2,1),(1,3),(4,5)]:
        f=(c*P-2*d*lam).applyfunc(lambda a:max(a,0))
        g=(d*lam-2*c*P).applyfunc(lambda a:max(a,0))
        assert (2*(c+d)*(1-sum(P))*sum(x)+f.dot((I+N)*z)
                +g.dot((I+N.T)*x)<=sum(f+g)*sum(x))
    best=None
    for B in (N,N.T):
        C=I+B-J
        G0=B.T*B+G-(B.T*e)*(B.T*e).T/5
        assert G0==C.T*M*C
        assert pd(G0[:5,:5]) and G0.det()<0 and min(-G0.inv())>0
        for i in range(n):
            J0=[j for j in range(n) if j!=i]
            assert pd(G0.extract(J0,J0))
        for k in range(2,n):
            for Y in combinations(range(n),k):
                D=B.extract(Y,Y)
                E=G.extract(Y,Y)
                for choices in product([0,1],repeat=k):
                    T=[j for j in range(k) if choices[j]]
                    V=D[T,:]
                    R=E+V.T*V
                    if not pd(R):continue
                    w=R.inv()*V.T*sp.ones(len(T),1)
                    if min(w)<=0:continue
                    y=sp.ones(k,1)-D*w
                    if not all((r>=0)==bool(a) for r,a in zip(y,choices)):continue
                    u=y.applyfunc(lambda v:max(0,v))
                    value=u.dot(u)+w.dot(E*w)
                    assert value==sum(u)>1
                    if best is None or value<best:best=value
    assert best==sp.Rational(51841668443785809118082125918,51840463397318029836574221511)
    print("Fractional oriented model, minimum tested interior cost",best,flush=True)


def game(A,q):
    C = sp.ones(A.rows)-sp.eye(A.rows)
    return (A-C).row_join((q-1)*A).col_join(((q-1)*A.T).row_join(A.T-C))


def cap():
    A = sp.Matrix([[0,R(11,14),R(4,5),0,0],
                   [0,0,R(129,140),R(151,1715),0],
                   [0,0,0,R(129,140),R(4,5)],
                   [R(887,1300),0,0,0,R(11,14)],
                   [R(76957,84500),R(887,1300),0,0,0]])
    c, m = R(11,16), 3
    M = m*c
    l = sp.Matrix([8,7,15,0,14])
    d = R(7,4)*l[::-1,:]
    w = l+d
    s = R(7,40)*sp.eye(5)[:,3]
    t = R(1,10)*sp.eye(5)[:,1]
    z = (1+M)*l+d
    assert min(A)==0 and max(A)<1 and A.multiply_elementwise(A.T)==sp.zeros(5)
    assert A.T == A[::-1,::-1] and (A**3).trace()>0
    assert sum(w)==121 and sum(l)==44 and sum(d)==77
    for a,u,v,x,h,b,S,T in [(A,l,d,w,z,44,s,t),(A.T,d,(1+M)*l,z,(1+M)*w,77,(1+M)*t,s)]:
        D = sp.ones(5)-c*sp.eye(5)-a-a.T
        r = b*sp.ones(5,1)-a*x
        assert r==c*u-S+T and D*x==M*(a.T*u-T) and D*h==M*(a*v-S)
        assert x==u+v and h==(1+M)*u+v and sum(u)==b
        pos = lambda X:X.applyfunc(lambda r:max(r,0))
        assert pos(-r)==S and pos(r-c*x)==T
        clip = pos(r).dot(pos(r))+x.dot((D-(1-c)*sp.eye(5))*x)/m-b*b
        assert clip == T.dot(T)-(1-c)*(b*b+x.dot(x)/m)
        si,ti = [[i for i,r in enumerate(y) if r] for y in (S,T)]
        Q0,Qa,W = qmat(a,c,m,si,ti)
        w0 = x.col_join(sp.Matrix([b]))
        assert Q0*w0==sp.zeros(6,1) and Q0.rank()==5
        assert all(Q0[:j,:j].det()>0 for j in range(1,6))
        assert all(Qa[:j,:j].det()>0 for j in range(1,7))
        Schur = sp.eye(2)-m*W*Qa.inv()*W.T
        assert Schur.trace()>0 and Schur*W*w0==sp.zeros(2,1) and Schur.rank()==1
        theta=sp.symbols('theta')
        score=game(a,3)*(u.col_join(theta*v))
        assert all(sp.expand(x)==0 for x in score-(
            (1-c)*u+2*theta*S-T+(2*theta-1)*D*h/M).col_join(
            theta*(1-c)*v+2*T-theta*S+(2-(1+M)*theta)*D*x/M))
    tested=feasible=hits=0
    for n in range(1,6):
        for J in combinations(range(5),n):
            a=A.extract(J,J)
            for pat in product("SET",repeat=n):
                S,T=[[i for i,r in enumerate(pat) if r==lab] for lab in "ST"]
                if any(not any(a[j,i] for j in range(n) if j not in S)
                       or not any(a[i,j] for j in range(n) if j not in T)
                       for i in range(n)):
                    continue
                tested+=1
                G,_,_=qmat(a,c,m,S,T)
                o=sp.ones(n,1).col_join(sp.zeros(1,1))
                K=G.row_join(-o).col_join(o.T.row_join(sp.zeros(1,1)))
                assert K.det()
                x=K.inv()[:,n+1]
                assert K*x==sp.eye(n+2)[:,-1]
                v,b=x[:n,:],x[n]
                if min(v)<=0 or not 0<b<1:
                    continue
                r=b*sp.ones(n,1)-a*v
                if not all({"S":r[i]<=0,"T":r[i]>=c*v[i],
                            "E":0<=r[i]<=c*v[i]}[y] for i,y in enumerate(pat)):
                    continue
                feasible+=1
                u=(r+pos(-r)-pos(r-c*v))/c
                D=sp.ones(n)-c*sp.eye(n)-a-a.T
                assert D*v==M*(a.T*u-pos(r-c*v))+x[-1]*sp.ones(n,1)
                assert D*(v+M*u)==M*(a*(v-u)-pos(-r))+x[-1]*sp.ones(n,1)
                assert m*(pos(r).dot(pos(r))-pos(r-c*v).dot(pos(r-c*v))-c*b*b)+v.dot(D*v)==x[-1]
                if x[-1]<=0:
                    assert n==5 and x[-1]==0 and v==w/121
                    assert b==R(44,121) and ''.join(pat)=='ETESE'
                    hits+=1
    assert (tested,feasible,hits)==(121,6,1)
    print('Oriented cap certificate, systems / feasible / zeros',tested,feasible,hits)


def template(cyclic):
    A=np.zeros((10,10),dtype=np.int64)
    for i,j in ([(0,1)]+[(i,j) for i in [0,1] for j in ([2,3,4,5] if cyclic else [2,3])]
                +[(2,3),(3,4),(4,5),(5,2),(2,6),(3,6),(6,7),(7,0),(7,1),(3,8),(8,9),(9,1)]):
        A[i,j]=1
    return A


def crossing(A):
    O=[set(map(int,np.flatnonzero(row))) for row in A]
    X=set(range(10))-{3}
    T=[o & X for o in O]
    sig={0:2,1:2,2:6,4:5,5:2,6:7,7:1,8:9,9:1}
    if any(j not in T[i] or T[i]&T[j] for i,j in sig.items()):return False
    if T[2]!={6}:return False
    Z=lambda j:{x for x in X if j in T[sig[x]] and x not in T[sig[j]]}
    return (4 in Z(2) and 8 in Z(1) and {4,6,8}<=O[3] and {0,1}<=O[sig[6]]
            and all(3 in O[u] for u in (0,1,2)))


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
    if mass(X)>d or any(not O[i] for i in X):return
    stats['mass at most one']+=1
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


def relay():
    rng=Random(4002)
    n=10
    X=np.array([[int((i>>j)&1) for j in range(n)] for i in range(1<<n)],dtype=np.int64)
    target=len(X)-1-(1<<3)
    totals=Counter()
    for family in ('acyclic','mixed','unfiltered'):
        stats=Counter()
        best=None
        for step in range(100):
            A=template(family!='acyclic')
            if family=='unfiltered':
                opts=list(zip(*np.nonzero(1-np.eye(n,dtype=int)-A-A.T)))
                rng.shuffle(opts)
                for i,j in opts:
                    if rng.randrange(3):continue
                    A[i,j]=1
                    if A[j,i] or not free(A,3) or not crossing(A):A[i,j]=0
            assert free(A,3) and crossing(A)
            if family=='acyclic':
                for o in maskrows(A):
                    while o:
                        i=next(i for i in bits(o) if not maskrows(A)[i]&o)
                        o^=1<<i
            v=np.array([rng.randrange(8,513) for _ in range(n)],dtype=np.int64)
            if step%2:
                v[[3,4,5,8,9]]=rng.randrange(8,33)
                v[[2,6,7]]=rng.randrange(230,310)
                v[0],v[1]=rng.randrange(50,130),rng.randrange(120,195)
            B=3*A+np.eye(n,dtype=np.int64)
            cap=B*v
            d=int(min(cap.sum(1)))
            assert d>=max(A.sum(1)) and max(v)<=512
            for lower in (np.zeros_like(A),A):
                # v<=512, d<=28*512. All products and sums here are <2**40.
                h=lower@X.T+np.minimum((d-lower.sum(1))[:,None],(cap-lower)@X.T)
                C=(3*sum(v)-d)*(X@v)-np.sum(((1+X)*v)*h.T,axis=1)
                stats['boxes']+=len(X)
                assert min(C)==C[0]==0 and d<=sum(v)
                assert C[-1]==3*sum(v)*(sum(v)-d)
                assert C[target]>0
                value=Q(int(C[target]),3*d*d)
                best=value if best is None else min(best,value)
                if not lower.any():continue
                x=X[target]
                M=lower.copy()
                for j in sorted(range(n),key=lambda i:-int(x[i])):
                    M[:,j]+=np.minimum(d-M.sum(1),cap[:,j]-M[:,j])
                assert (M@x==h[:,target]).all()
                realized=(3*sum(v)-d)*(X@v)-np.sum(((1+X)*v)*(X@M.T),axis=1)
                assert (realized>=C).all() and realized[target]==C[target]
                assert min(realized)==0
                stats['target nonmin']+=1
                stats['nonempty minimizers']+=int(sum(realized[1:]==0))
                audit_relay(A,v,d,x,M,stats)
                audit_relay(A,v,d,X[1+int(np.argmin(realized[1:-1]))],M,stats)
        totals.update(stats)
        print('Coupled cuts',family,dict(stats),'min target',best)
    A=interval(4).astype(np.int64)
    for x in ([1,1,1,0],[1,1,0,0],[1,1,1,1]):
        v=np.array([1,1,1,1],dtype=np.int64)
        audit_relay(A,v,4,np.array(x,dtype=np.int64),np.eye(4,dtype=np.int64)+3*A,totals)
    assert totals['boxes']==614400 and totals['target nonmin']==300
    # A genuine unassigned marked row with a sinkless full neighborhood.
    C,E=interval(4),interval(1)
    A=lex(C,[C,E,E,E])
    v=np.array([1,1,1,1,4,4,4],dtype=np.int64)
    M=(np.eye(7,dtype=np.int64)+3*A)*v
    x=np.ones(7,dtype=np.int64)
    assert free(A,3) and (M.sum(1)==16).all() and mincut(v,16,M)[0]==0
    audit_relay(A,v,16,x,M,totals)
    assert totals['unassigned']>=1
    print('Relay totals',dict(totals))


def games():
    check_track_a_control()
    A=sp.zeros(6)
    for i in range(4):A[i,(i+1)%4]=2999
    for i,j in [(4,0),(3,4),(5,2),(1,5)]:A[i,j]=3000
    A[4,1]=A[0,5]=1067
    A[2,4]=A[5,3]=1056
    A[4,5]=600
    cases=[(3,A/3000,True)]
    for q,n,ed,d in [(3,10,[(4,0,2),(6,1,1),(6,2,7),(7,3,1),(8,4,5)],500),
                     (4,9,[(6,3,1),(7,4,1),(8,5,1)],20)]:
        A=sp.Matrix(interval(n,n//q))
        for i,j,v in ed:A[i,j]=R(v,d)
        cases.append((q,A,True))
    cases += [(q,sp.Matrix(interval(q*d+1,d)),False) for q,d in [(3,2),(4,3),(6,2)]]
    count=strict=0
    pos=lambda v:v.applyfunc(lambda a:max(0,a))
    for q,A,control in cases:
        n,k,m,h=A.rows,q-1,q*(q-2),q-2
        o,I,J=sp.ones(n,1),sp.eye(n),sp.ones(n)
        K=I+q*A-J
        F=J-I-A-A.T
        G=game(A,q)
        b0=(k*I).row_join(-I).col_join((-I).row_join(k*I))
        assert G*b0==b0*G.T
        if control:
            H=K.inv()
            W=G.T.inv()*sp.ones(2*n,1)
            T,Tp=[-(q*q*B.T*B+R(q,h)*F-q*q*B.T*J*B/(n-1)).inv() for B in (A,A.T)]
            assert min(H)>0 and min(W)>0 and min(T)>0 and min(Tp)>0
            inp=G.inv()*sp.ones(2*n,1)
            assert min(inp)>0 and min(G*inp)>0
            strict+=1
        else:
            assert free(np.array(A.tolist(),int),q)
            inp=sp.ones(2*n,1)
            assert G*inp==G.T*inp==sp.zeros(2*n,1)
        t,z=inp[:n,:],inp[n:,:]
        u,v=t+k*z,z+k*t
        s,s1=(G*inp)[:n,:],(G*inp)[n:,:]
        pairing=u.dot(s)+v.dot(s1)
        agg=cost=pair=0
        for i in range(n):
            r=[j for j in range(n) if j!=i]
            D=r+[j+n for j in r]
            g0,_=alt(np.array(G.extract(D,D).tolist(),dtype=object))
            assert g0 is not None
            g=sp.zeros(2*n,1)
            for j,a in zip(D,g0):g[j]=int(a)
            g/=sum(g)
            j0=-G.T*g
            x,y,U,V=g[:n,:],g[n:,:],j0[:n,:],j0[n:,:]
            assert min(g)>=0 and sum(g)==1 and x[i]==y[i]==0
            assert all(j0[j]>=0 for j in D)
            assert K.T*x+K*y==-U-V
            assert U[i]==sum(x)-(A.T*x+k*A*y)[i] and V[i]==sum(y)-(A*y+k*A.T*x)[i]
            assert sum(inp[j]*max(0,-j0[j]) for j in D)==0
            assert min(G*inp)<=-j0.dot(inp)
            tr,zr,ur,vr=[a.extract(r,[0]) for a in [t,z,u,v]]
            out=G.extract(D,D)*inp.extract(D,[0])
            f,f1=out[:n-1,:],out[n-1:,:]
            assert all(f[b]==s[j]+t[i]-A[j,i]*u[i] and f1[b]==s1[j]+z[i]-A[i,j]*v[i]
                       for b,j in enumerate(r))
            if control:
                assert min(U[i],V[i])<0 and min(out)<=0
                # Force a literal common zero and leave its two outputs free.
                erase=inp.copy()
                erase[i]=erase[n+i]=0
                a,b=q*(G*erase)[:n,:],q*(G*erase)[n:,:]
                P=J/(n-1)-I
                u0=T*(K.T*P*a+R(k,h)*(a+b))
                v0=Tp*(K*P*b+R(k,h)*(a+b))
                assert u0[i]==v0[i]==0 and (k*v0-u0).col_join(k*u0-v0)==m*erase
                beta=max(g[j]/W[j] for j in range(2*n))
                Y0=beta*W-g
                assert W.dot(b0*j0)==-h and min(Y0)==0
                for rev in [False,True]:
                    B=A.T if rev else A
                    L=H.T if rev else H
                    X,Z=Y0[:n,:],Y0[n:,:]
                    u1,v1=U,V
                    x1,y1=x,y
                    if rev:X,Z,u1,v1,x1,y1=Z,X,V,U,y,x
                    c=sp.Matrix(range(1,n+1))
                    w=L*c
                    assert y1.dot((I+q*B.T-J)*w)==-x1.dot(c)-(U+V).dot(w)
                    if n==6:
                        # Exact (23) at independently optimized deletion thresholds.
                        # Sup L_a amounts to minimizing clipped cost minus threshold^2.
                        aweights=2*R(k,h)
                        left=0
                        for index in range(n):
                            if not y1[index]:continue
                            Jsub=[r0 for r0 in range(n) if r0!=index]
                            vals=sorted((q*(B.extract(Jsub,Jsub)*w.extract(Jsub,[0]))),reverse=False)
                            gapcost=R(q,h)*w.extract(Jsub,[0]).dot(F.extract(Jsub,Jsub)*w.extract(Jsub,[0]))
                            cand=[sp.S.Zero]+vals
                            for size in range(2,len(vals)+1):
                                zeta=sum(vals[:size])/(size-1)
                                if vals[size-1]<=zeta and (size==len(vals) or zeta<=vals[size]):
                                    cand.append(zeta)
                            exc=min(sum(max(0,r0-v0)**2 for v0 in vals)+gapcost-r0**2 for r0 in cand)
                            assert exc>=0
                            left+=y1[index]*(aweights*w[index]*((I+q*B.T-J)*w)[index]-exc)/w[index]
                        assert left<=-aweights*(x1.dot(c)+(U+V).dot(w))
                    if min(Z)>0:continue
                    a0,y0=(k*u1-v1)/h,(k*X-Z)/h
                    rho=sum(y0)+beta-1
                    res=y0-a0-rho*o
                    assert res==o-q*B*Z
                    val=sum(max(res[j],0)**2 for j in range(n) if Z[j])+R(q,h)*Z.dot(F*Z)-1
                    rhs=(a0.dot(a0)+2*rho*sum(a0)+(n-1)*rho**2-beta**2+2*beta*rho
                         -R(k,h)*(beta**2*sum(W)-2*beta)+R(k,h*h)*g.dot(b0*j0)
                         -pos(-res).dot(pos(-res))-sum(max(res[j],0)**2 for j in range(n) if not Z[j]))
                    assert val==rhs
                    if n==6:assert val>=0
            Pr=ur.dot(f)+vr.dot(f1)
            Hs=tr.dot(tr)+zr.dot(zr)-pos(tr-f).dot(pos(tr-f))-pos(zr-f1).dot(pos(zr-f1))
            L=F.extract(r,r)
            excess=(ur.dot(L*ur)+vr.dot(L*vr))/m-sum(tr)**2-sum(zr)**2
            excess+=pos(tr-f).dot(pos(tr-f))+pos(zr-f1).dot(pos(zr-f1))
            assert -m*excess==2*Pr+m*Hs
            if n==6 or not control:assert excess>=0
            cost+=excess
            pair+=Pr
            agg+=m*Hs
            count+=1
        assert pair==(n-2)*pairing and -m*cost==2*(n-2)*pairing+agg
    # Positive erasure controls. These binary supports contain short cycles.
    for n,q,d in [(6,3,2),(8,3,3)]:
        A=sp.Matrix(interval(n,d))
        G=game(A,q)
        assert not free(np.array(A.tolist(),int),q)
        D=[j for j in range(2*n) if j%n]
        M=G.extract(D,D)
        _,w=alt(np.array(M.tolist(),object))
        w=sp.Matrix(w.tolist())
        assert min(w)>=0 and min(M*w)>0
        w=w/(1+max(w))
        assert max(w)<1 and min(M*w)>0 and min(G*sp.ones(2*n,1))>0
    print('Game checks, positive-H full games / all deletion duals',strict,count)


def stationary():
    # Stationary linear systems test identities, without asserting first failure.
    checks=0
    for q,A in [(3,graph10()),(3,interval(5)),(4,interval(7)),(5,interval(9)),
                (3,interval(4)),(4,interval(5,2)),(3,interval(7,2))]:
        n,m=len(A),q*(q-2)
        F=sp.Matrix(gap(A).tolist())
        A=sp.Matrix(A.tolist())
        o=sp.ones(n,1)
        G=F/m+A.T*A
        if not G.det():continue
        t0=G.inv()*A.T*o
        r=o-A*t0
        Y0=sum(r)
        K=sp.eye(n)+q*A-sp.ones(n)
        for J in [[0],[0,2],[1,2,3]]:
            E=[i for i in range(n) if i not in J]
            Ae,D=A[E,:],A[J,:]
            Ge=F/m+Ae.T*Ae
            if not Ge.det():continue
            t=Ge.inv()*Ae.T*sp.ones(len(E),1)
            y=o-A*t
            for j in J:y[j]=0
            s=A*t-o+y
            Y=sum(y)
            W=sum(t)
            b=W-1
            assert F*t==m*A.T*y and t+A.T*(t+m*y)==b*o+y-s
            assert 1+m*Y-b*b+2*t.dot(s)==(m+1)*y.dot(y)-(t-y).dot(t-y)
            rJ=r.extract(J,[0])
            sj=s.extract(J,[0])
            assert Ge*(t0-t)==D.T*rJ
            assert (sp.eye(len(J))+D*Ge.inv()*D.T)*rJ==-sj
            assert Y0-Y==-sj.dot(rJ)==rJ.dot(rJ)+(t0-t).dot(Ge*(t0-t))
            if min(A*o)==max(A*o):
                d=(A*o)[0]
                assert (n-1-d)*(W-sum(t0))==sum(s)-(m*d-1)*(Y0-Y)
            if K.det() and len(E)!=Y:
                H=K.inv()
                w=Ae.T*sp.ones(len(E),1)
                P=q*q*H.T*(Ge-w*w.T/(len(E)-Y))*H
                f=K*t/q
                f0=K*t0/q
                assert P*f==sp.zeros(n,1)
                assert f0.dot(P*f0)==Y0-Y-rJ.dot(rJ)-(sum(rJ)-Y0+Y)**2/(len(E)-Y)
            if Ge.is_positive_definite:
                e=sp.ones(len(J),1)
                assert (W-sum(t0))**2<=o.dot(Ge.inv()*o)*(Y0-Y-rJ.dot(rJ))
                assert sum(s)**2<=(Y0-Y)*(len(J)+e.dot(D*Ge.inv()*D.T*e))
            checks+=1
    assert checks>=10
    print('Signed stationarity and slack identities',checks)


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


def clone_relay():
    # Acyclic and mixed coupled geometry with p(X)<1 by independent duplication.
    rng=Random(4012)
    counts=Counter()
    for cyclic in (False,True):
        B=template(cyclic)
        for it in range(64):
            A=B.copy()
            if it%2:
                candidates=list(zip(*np.nonzero(1-np.eye(10,dtype=int)-A-A.T)))
                rng.shuffle(candidates)
                for i,j in candidates:
                    A[i,j]=1
                    if not free(A,3) or not crossing(A):A[i,j]=0
            assert crossing(A) and free(A,3)
            # Keep the old labels, including the common exterior r, first.
            T=np.tile(A,(2,2))
            assert free(T,3)
            x=np.array([1,1,1,0,1,1,1,1,1,1]+[0]*10,dtype=np.int64)
            v=np.array([rng.randrange(80,140) for _ in range(10)]+
                       [rng.randrange(420,750) for _ in range(10)],dtype=np.int64)
            cap=(np.eye(20,dtype=np.int64)+3*T)*v
            d=int(min(cap.sum(1)))
            assert v@x<d and max(T.sum(1))<=d
            for low in (np.zeros_like(T),T):
                M=low.copy()
                js=list(range(20))
                rng.shuffle(js)
                for j in sorted(js,key=lambda i:-int(x[i])):
                    M[:,j]+=np.minimum(d-M.sum(1),cap[:,j]-M[:,j])
                h=low@x+np.minimum(d-low.sum(1),(cap-low)@x)
                assert (h==M@x).all()
                numerator=(3*sum(v)-d)*(v@x)-((1+x)*v)@h
                assert numerator>0
                val,w=mincut(v,d,M)
                assert val==0
                counts['boxes']+=1
                if low.any():
                    audit_relay(T,v,d,x,M,counts)
                    counts['realized coupled']+=1
                    if cyclic:counts['mixed guaranteed']+=1
    assert counts['realized coupled']==128
    print('Duplicated cuts with mass below one',dict(counts))


def rigid():
    # Whole-cycle formulas on witnesses at separated cutoffs, in selector order.
    checks=0
    for q,d in [(3,1),(3,2),(3,3),(4,1),(4,2),(4,3),(5,4),(6,5),(9,3),(12,4)]:
        n=q*d+1
        order=[i*d%n for i in range(n)]
        A=interval(n,d)[np.ix_(order,order)].astype(np.int64)
        I=np.eye(n,dtype=np.int64)
        S=np.roll(I,-1,axis=0)
        assert free(A,q) and saturated(A,q)
        assert (I+q*A).sum(1).tolist()==[n]*n and (A.sum(0)==d).all()
        assert np.array_equal(np.flatnonzero(A[:,0]),np.arange(q,n,q))
        if d<=3:assert prime(A)
        assert bool(cliques(A,4))==(d>=3)
        if q==3:
            assert not cliques(A,5)
            F=gap(A)
            for i,j in zip(*np.nonzero(A)):
                U=np.flatnonzero(A[i]&A[j])
                V=np.flatnonzero(A[:,i]&A[:,j])
                assert not len(U) or min(A[np.ix_(U,U)].sum(1))==0
                assert not len(V) or not np.linalg.matrix_power(A[np.ix_(V,V)],len(V)).any()
                assert len(U)==len(V)
            assert (S@A==F).all() and (A.T==S@A@S).all()
        for a in {q//2,(q+1)//2}:
            b=q-a
            X=sum(np.linalg.matrix_power(S,j)@A for j in range(a))
            Y=sum(np.linalg.matrix_power(S.T,j)@A.T for j in range(b))
            assert (X+Y==1-I).all()
            if a==b:
                assert (X==Y.T).all()
                vals=[sum(int(A[i,(i+j)%n]) for i in range(n)) for j in range(n)]
                c=[vals[j]+vals[(-(a-1)-j)%n] for j in range(n)]
                assert all(sum(c[(j-u)%n] for u in range(a))==n*(j!=0) for j in range(n))
                assert [j for j in range(n) if c[j]]==list(range(1,n,a))
                assert (S@A==A@S).all()
                L=(n-1)//a
                D={(j-1)//a for j in range(n) if A[0,j]}
                assert D==set(range(0,L,2)) and all((i+j)%L in D for i in D for j in D)
            if q==4:
                assert (X==(I+S)@A).all() and (X==A@(I+S)).all()
                assert (A@A.T==A.T@A).all() and (X+X.T==1-I).all()
                assert all(not (A[i]&A[(i+1)%n]).any() and
                           not (A[:,i]&A[:,(i+1)%n]).any() for i in range(n))
                for i in range(n):
                    O=np.flatnonzero(A[i])
                    P=np.flatnonzero(A[:,i])
                    assert list(O[A[np.ix_(O,O)].sum(1)==0])==[(i+1)%n]
                    assert list(P[A[np.ix_(P,P)].sum(0)==0])==[(i-1)%n]
        # First d+1 consecutive sites minimize interval growth.
        assert len({(i+j)%n for i in range(d+1) for j in range((q-2)*d+1)})==n-d
        checks+=1
    for C,p in [(interval(4),[1]*4),(interval(7,2),[1]*7),
                (lex(interval(4),[interval(4),interval(1),interval(4),interval(1)]),
                 [1]*4+[4]+[1]*4+[4])]:
        A=np.array(C,dtype=int)
        p=np.array(p,object)
        assert free(A,3) and not cliques(A,4) and (p+3*A@p==sum(p)).all()
        for a in (A,A.T):
            F=gap(a)
            g=p+3*a.T@p-sum(p)
            assert (g==0).all()
            for c in np.flatnonzero(p==max(p)):
                T=set(np.flatnonzero(a[:,c]))
                for b in T:
                    U=set(np.flatnonzero(a[b]&a[c]))
                    V=T&set(np.flatnonzero(a[:,b]))
                    mass=lambda S:sum(p[j] for j in S)
                    D=2*(p[c]-p[b])+3*(mass(U)-mass(V))+g[b]+g[c]
                    rb=p[c]-p[b]-D
                    assert rb>=0
                    if not V:assert -g[b]-g[c]==p[c]-p[b]+3*mass(U)+rb
                    for i in V:
                        up=(set(np.flatnonzero(a[:,b]))-T)|(set(np.flatnonzero(F[b]))-set(np.flatnonzero(a[c])))
                        inc=set(np.flatnonzero(a[:,i]))
                        assert inc<=up and p[i]-p[b]==g[i]+g[b]+g[c]+rb+3*mass(up-inc)
    print('Cycle partition witnesses',checks,'and maximum-source identities')


def formal():
    # Polynomial and algebraic-number calculations used in the proofs.
    B=(14+4*sp.sqrt(55))/27
    a,p,x,u,z,m,e,c,w,t,Y,b,r,s,q=sp.symbols('a p x u z m e c w t Y b r s q',positive=True)
    def zero(f):
        assert sp.simplify(f)==0,f
    assert R(3,2)<B<R(13,8) and 1+4/B<R(3474,1000)
    assert 4-B**2>R(4,3)
    assert 3*(1-R(2,9))>B+R(2,9)
    tail=(R(2,3)-a)/3
    zero(2*(1-a)/3+R(1,9)+tail-(1-a))
    env=4*(a**2+4*(1-a)**2/9+R(1,81)+tail**2)
    zero(env.subs(a,R(1,3))-R(4,3))
    f=4-B**2-env+(4*a-B)**2
    zero(f-R(8,81)*(99*a**2+(42-81*B)*a+20))
    zero(sp.discriminant(f,a))
    zero(4*a*a-(4*a-B)**2-(-12*a*a+8*B*a-B*B))
    zero((2+a)/3-(1-a)-(4*a-1)/3)
    root=sp.sqrt(m*m+m)-m
    zero(2*(1-root)*p*(t+m*p)-(t-root*p)**2-(m*p**2+2*t*p-t*t))
    zero((m+1)*p*p-(t-p)**2-(m*p*p+2*t*p-t*t))
    phi=sp.sqrt(1-z)/sp.sqrt(z)
    zero(sp.diff(phi,z,2)-(3-4*z)/(4*z**R(5,2)*(1-z)**R(3,2)))
    zero(phi+sp.diff(phi,z)*(1-z)-phi*(1-1/(2*z)))
    L=R(31,5)
    assert 4/(L-1)==R(10,13) and R(10,13)*L/(L-1)/sp.sqrt(L-2)<R(9,20)
    assert 2*(4-sp.sqrt(12))<R(27,25)
    assert 4-R(100,169)>R(27,25)*(1+R(9,20))*(R(10,13)+3*R(9,20))
    # Concentration and the second threshold.
    d,W,n,v,eps,alpha,rho=sp.symbols('d W n v eps alpha rho',positive=True)
    zero((1-a+u)**2-2*u*Y-n*u*u-
         ((1-a)**2+2*(1-a-Y)*u-(n-1)*u*u))
    # Optimize the upward shift on the retained support.
    zero((2*(1-a-Y)*u-(n-1)*u*u).subs(u,(1-a-Y)/(n-1))-(1-a-Y)**2/(n-1))
    zero(b*b+(m+1)*(1-b/m)**2-(m+1)-b*((1+(m+1)/m**2)*b-2*(m+1)/m))
    assert 2*4*Q(3,13)==Q(24,13)
    zero(n*W-(n-Y-s)-(n*(W-1)+Y+s))
    zero((n-1-d)*(W-1)-(1+m*Y)*d-(1-Y)-s-
         ((n-1-d)*W-n-(m*d-1)*Y-s))
    zero((n-1-d-v)*(n-1)-m*d*v-((n-1)*(n-1-d)-(n-1+m*d)*v))
    # Fiber price mixing, terminal SCC bounds, and the exact layer square.
    zero(R(2,3)*(p+R(3,2)*m)+R(1,3)*3*x-(2*p/3+m+x))
    zero((p*p-(v-p)**2)/2-(v*p-v*v/2))
    zero(R(5,6)*(p/2+3*e)-e-(5*p/12+3*e/2))
    # The cap's e_i and gap differences after eliminating the threshold.
    g,h=sp.symbols('g h')
    gap_form=-c*(2+m*c*u)+m*g-2*m*rho*(h-c*a)+m*(e-c)*rho**2
    zero(gap_form.subs(rho,(h-c*a)/(e-c))-
         (-c*(2+m*c*u)+m*g-m*(h-c*a)**2/(e-c)))
    zero((1-c-m*c*c+2*m*c*rho+m*(e-c)*rho**2).subs(rho,-c/(e-c))-
         (1-c-m*c*c-m*c*c/(e-c)))
    zero((3-2*c-3/(2-c))*(2-c)-(1-2*c)*(3-c))
    # At a terminal block, sum of upper-cap differences.
    zero(2*c*b*W-c*(W**2-w-t)-c*c*w-c*b*b+(t+(1-c)*w)/m-
         ((1+m*c)*(t+(1-c)*w)/m-c*(b-W)**2))
    # The defect form and partial source equality.
    pa,pb,pc,ga,gb,gc,U,V=sp.symbols('pa pb pc ga gb gc U V')
    Ia=(1-pa+ga)/3
    Ib=(1-pb+gb)/3
    Fc=(1-pc-gc)/3
    Fb=(1-pb-gb)/3
    D=pc-pb+3*(U-(Fc-Ib+V))
    zero(D-(2*(pc-pb)+3*(U-V)+gb+gc))
    delta=Ib-V+Fb-(1-pc)/3+U-Ia
    zero(pa-pb-(ga+gb+gc+pc-pb-D+3*delta))
    print('Exact scalar identities, density roots, variational and contact coefficients')


def cap_paths():
    # A selector path on the shortest permitted cycle realizes the contact
    # signature geometry. This is not a Phi zero.
    for q in [3,4,6,11]:
        A=interval(q+1)
        E=list(range(q-1))
        i,j=q-1,q
        assert free(A,q) and A[i,j] and list(np.flatnonzero(A[E,i]))==[q-2]
        assert list(np.flatnonzero(A[j,E]))==[0]
        for B in [A,A.T]:
            for u in range(q+1):
                for v in range(u):
                    if not B[u,v]+B[v,u]:
                        assert not (B[E,u]==B[E,v]).all()
    print('Shortest-cycle equality geometry checked independently of cap stationarity')


if __name__=='__main__':
    formal()
    rigid()
    relay()
    clone_relay()
    stationary()
    games()
    cap_paths()
    cap()
    print('Turn 40 exact replay passed.')

