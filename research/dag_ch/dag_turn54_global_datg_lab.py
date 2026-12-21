"""Turn 54. Standalone exact certificates. Run with Python -B and assertions on."""
from fractions import Fraction as Q
from itertools import combinations, product, islice, permutations
from collections import Counter, defaultdict, deque
from math import comb
from random import Random
import numpy as np
import sympy as sp


def cyc(n,S):
    return np.array([[int((j-i)%n in S) for j in range(n)] for i in range(n)],dtype=np.int64)


def interval(n,d):
    return cyc(n,range(1,d+1))


def lex(A,B):
    return np.kron(A,np.ones_like(B))+np.kron(np.eye(len(A),dtype=np.int64),B)


def audit(A):
    n=len(A)
    assert n<=500 and 20*n**4<2**63
    assert A.dtype==np.int64 and A.min()>=0 and (A+A.T).max()<=1
    d=int(A[0].sum())
    assert (A.sum(1)==d).all()
    J=np.ones_like(A)
    F=J-A-A.T-np.eye(n,dtype=np.int64)
    M=A@A.T+A.T@A
    D8=16*int(np.trace(A@A@A))+2*n-2*n*(6*d+3-2*n)**2
    # 8 n^3 times D is 16 tr A^3 + 2n - 2n*(6d+3-2n)^2.
    Z=int(np.trace(F@F@F))
    var=sum(int(i-d)**2 for i in A.sum(0))
    assert D8==4*(3*int((F*M).sum())-2*Z+3*var)
    return d,F,M,Q(D8,8*n**3)


def circle_game(A,halfprice):
    """Uniform price (twice price per label = halfprice), transitive input.
    Check every endpoint with half coordinate 0. Scores in 1/(8n^2)."""
    n=len(A)
    d,F,M,D=audit(A)
    assert n<=32
    h=Q(halfprice)
    assert h.denominator==1 or 0<=h<=1
    H,L=h.numerator,h.denominator
    assert 50*(1+abs(H)+L)*n**2<2**63
    # No use of transitivity in this routine beyond fixed half coordinate.
    best=-1
    win=None
    it=combinations(range(1,n),d)
    checked=0
    while True:
        batch=list(islice(it,8192))
        if not batch: break
        checked+=len(batch)
        r=np.zeros((len(batch),n),np.int64)
        r[np.arange(len(batch))[:,None],np.array(batch,dtype=int)]=2
        r[:,0]=1
        k=2*H-L*(2*(r@A)+r)
        sc=(np.maximum(k,0)*(2-r)).sum(axis=1)
        i=int(sc.argmax())
        if sc[i]>best:
            best=int(sc[i])
            win=(r[i].copy(),np.where(k[i]>0,2-r[i],0))
    assert checked==comb(n-1,d)
    r,s=win
    C=2*A+np.eye(n,dtype=np.int64)
    t=int((C@C@C)[0,0])
    assert ((C@C@C).diagonal()==t).all()
    assert Q(best,L)==2*h*int(s.sum())-int(r@C@s)
    assert (r+s<=2).all() and r.sum()==2*d+1
    base=2*h*(2*d+1)-t
    assert Q(best,L)>=base
    return Q(best,L)-base,win,Q(best,L)


def orbit_primal(A,perms,h,answer):
    """Verify transitivity, invariance, and equal entrance payoff versus all prices."""
    gain,(r,s),obj=answer
    n=len(A)
    C=2*A+np.eye(n,dtype=np.int64)
    sr=np.zeros(n,dtype=np.int64)
    for p in perms:
        assert sorted(p)==list(range(n)) and (A[np.ix_(p,p)]==A).all()
        assert int(r[p]@C@s[p])==int(r@C@s)
        sr+=s[p]
    assert (sr==sr[0]).all() and int(sr[0])*n==int(s.sum())*len(perms)
    assert 2*h*int(s.sum())-int(r@C@s)==obj
    return gain


def shifts(n):
    return [(np.arange(n)+i)%n for i in range(n)]


def pair_game(A,h):
    """All mixtures of any pair (first fixed at 0 by transitivity). h=2*price."""
    n=len(A)
    C=2*A+np.eye(n,dtype=np.int64)
    P=C@C
    r=list(map(int,C[0]))
    E=[2*h-int(v) for v in P[0]]
    base=sum((2-u)*max(0,v) for u,v in zip(r,E))
    best=base
    for j in range(n):
        y=list(map(int,C[j]))
        z=[2*h-int(v) for v in P[j]]
        cuts=sorted({Q(0),Q(1)}|{Q(f,f-g) for f,g in zip(E,z) if f*g<0})
        for l,u in zip(cuts,cuts[1:]):
            a=b=c=0
            for X,Y,F,G in zip(r,y,E,z):
                I,J,K,L=2-X,X-Y,F,G-F
                if 2*K+(l+u)*L>0:
                    a+=I*K
                    b+=J*K+I*L
                    c+=J*L
            for t in [l,u]+([Q(-b,2*c)] if c<0 and l*2*c>-b>u*2*c else []):
                val=a+t*(b+c*t)
                assert val==sum((2-X-t*(Y-X))*max(0,F+t*(G-F)) for X,Y,F,G in zip(r,y,E,z))
                best=max(best,val)
    return best-base


TRAP=(1,2,3,5,7,10)


def local_game_tests():
    for n,d in [(4,1),(7,2),(11,4),(12,5),(13,5),(14,6),(16,5),(17,7)]:
        A=interval(n,d)
        h=6*d+3-2*n
        ans=circle_game(A,h)
        assert orbit_primal(A,shifts(n),h,ans)==0
        assert audit(A)[-1]==0
    A=lex(interval(4,1),interval(4,1))
    perms=[np.array([4*((i//4+s)%4)+(i+t)%4 for i in range(16)])
           for s,t in product(range(4),repeat=2)]
    assert orbit_primal(A,perms,1,circle_game(A,1))==0
    for m in (3,5):
        # Sharp slope b=a=1/2 at the inner tournament endpoint.
        A=lex(interval(4,1),interval(m,(m-1)//2))
        perms=[np.array([m*((i//m+j)%4)+(i+t)%m for i in range(4*m)])
               for j,t in product(range(4),range(m))]
        assert orbit_primal(A,perms,m,circle_game(A,m))==0
    data=[(16,TRAP),(17,(1,2,3,4,8,10)),(19,(1,2,5,6,7,9,15)),
          (20,(1,2,3,5,8,11,13)),(22,(1,3,4,7,8,9,16,17)),
          (24,(1,2,3,6,8,9,11,17,19))]
    rng=Random(540017)
    for n in (15,17,19,21):
        d=n//3+1
        S=tuple(j if rng.randrange(2) else n-j for j in rng.sample(range(1,(n+1)//2),d))
        data.append((n,S))
    for n,S in data:
        A=cyc(n,S)
        d=len(S)
        h=6*d+3-2*n
        ans=circle_game(A,h)
        gain=orbit_primal(A,shifts(n),h,ans)
        pair=pair_game(A,h)
        assert pair<=gain
        D=audit(A)[-1]
        if S==TRAP:
            assert gain==12 and pair==0 and D==Q(3,64) and ans[-1]==97
            assert circle_game(A.T,h)[0]==gain
            assert pair_game(A.T,h)==0
        print('Cayley',n,S,'8n^2*(D, gain, pair gain)',str(D*8*n*n),str(gain),str(pair))
    print('interval and transitive game audits passed')

def unordered_gap_data(A):
    d,F,M,D=audit(A)
    assert (A.sum(0)==d).all()
    n=len(A)
    E={(i,j):int(M[i,j]) for i,j in combinations(range(n),2) if F[i,j]}
    T=[((i,j),(i,k),(j,k)) for i,j,k in combinations(range(n),3)
       if F[i,j] and F[j,k] and F[i,k]]
    assert 3*(sum(E.values())-2*len(T))==D*n**3
    return E,T


def maxflow(E,T):
    """Integral flow on the incidence network. Check both the flow and its min cut."""
    L=len(E)
    src=L+len(T)
    sink=src+1
    edges=list(E)
    num={a:i for i,a in enumerate(edges)}
    res=[{} for i in range(sink+1)]
    orig={}
    def add(i,j,c):
        assert j not in res[i]
        res[i][j]=c
        res[j][i]=0
        orig[i,j]=c
    for i,e in enumerate(edges):
        add(src,i,E[e])
    for k,t in enumerate(T):
        for e in t: add(num[e],L+k,2*len(T)+1)
        add(L+k,sink,2)
    adj=[list(u) for u in res]
    total=0
    while True:
        lev=[-1]*len(res)
        lev[src]=0
        queue=deque([src])
        while queue:
            v=queue.popleft()
            for u,c in res[v].items():
                if c>0 and lev[u]<0:
                    lev[u]=lev[v]+1
                    queue.append(u)
        if lev[sink]<0:break
        it=[0]*len(res)
        def augment(v,f):
            if v==sink:return f
            while it[v]<len(adj[v]):
                u=adj[v][it[v]]
                if res[v][u]>0 and lev[u]==lev[v]+1:
                    z=augment(u,min(f,res[v][u]))
                    if z:
                        res[v][u]-=z
                        res[u][v]+=z
                        return z
                it[v]+=1
            return 0
        while True:
            z=augment(src,2*len(T))
            if not z:break
            total+=z
    bal=[0]*len(res)
    for (v,u),cap in orig.items():
        val=res[u][v]
        assert 0<=val<=cap and cap-val==res[v][u]
        bal[v]-=val
        bal[u]+=val
    assert bal[:src]==[0]*src and bal[src:]==[-total,total]
    assert total==sum(c for (v,u),c in orig.items() if lev[v]>=0 and lev[u]<0)
    cut=[t for k,t in enumerate(T) if lev[L+k]<0]
    assert 2*len(T)-total==2*len(cut)-sum(E[e] for e in set().union(*cut))
    return 2*len(T)-total


def tower(ns):
    B=np.zeros((1,1),np.int64)
    for m in reversed(ns):
        assert m%3==1
        B=lex(interval(m,(m-1)//3),B)
    return B


def check_tower(ns):
    A=tower(ns)
    n=len(A)
    d,F,M,D=audit(A)
    assert D==0 and 3*d+1==n
    E,T=unordered_gap_data(A)
    z=Counter()
    W=defaultdict(Q)
    flat=Counter()
    dist={}
    for i,j in E:
        size=n
        for m in ns:
            size//=m
            if i//size!=j//size:break
        dist[i,j]=size
    for tri in T:
        a,b,c=sorted(tri,key=dist.get)
        assert dist[a]<dist[b]==dist[c]
        z[a]+=2
        tot=sum(E[e] for e in tri)
        assert tot>0
        for e in tri:
            W[e]+=Q(1,tot)
            flat[e]+=1
    assert all(z[e]==val for e,val in E.items())
    profile=Counter()
    for tri in T:
        tot=sum(E[e] for e in tri)
        profile[sum(Q(E[e],tot)/W[e] for e in tri)]+=1
    assert sum(k*v for k,v in profile.items())==2*len(T)
    assert maxflow(E,T)==0
    if ns==(4,4,4):
        assert (len(T),E[0,8],E[0,2],E[0,32])==(2688,32,40,0)
        assert W[0,8]==Q(16,32)+Q(2,104)
        assert min(profile)<2
    print('tower',ns,'triple count',len(T),'inverse-sum profile',dict(profile))
    return profile


def alternating(L,S,d):
    sizes=(L,S,L,S)
    n=sum(sizes)
    A=np.zeros((n,n),np.int64)
    blocks=[list(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(4)]
    for i,B in enumerate(blocks):
        K=blocks[(i+1)%4]
        A[np.ix_(B,K)]=1
        A[np.ix_(B,B)]=interval(len(B),d-len(K))
    return A,blocks


def charging_tests():
    for ns in [(4,4),(4,4,4),(7,4),(4,7),(7,7),(4,4,7)]:
        check_tower(ns)
    for L,S,d in [(8,7,10),(11,10,14),(14,13,19),(17,16,23),(24,22,32),(26,24,35)]:
        A,blocks=alternating(L,S,d)
        n=len(A)
        E,T=unordered_gap_data(A)
        assert n<=3*d and 2*(d-S)<L
        f=L-1-2*(d-S)
        g=S-1-2*(d-L)
        assert f>0 and g>0
        for i,m,opp,inner,other in [(0,L,S,f,g),(1,S,L,g,f)]:
            V=set(blocks[i]+blocks[i+2])
            cut=[tri for tri in T if all(u in V and v in V for u,v in tri)]
            NE=set().union(*cut)
            assert len(cut)==m*m*inner and sum(E[e] for e in NE)==2*opp*m*inner
        fail=2*(L-S)*L*f
        assert maxflow(E,T)==fail
        assert 6*(L-S)*(S*g-L*f)==audit(A)[-1]*n**3
        assert S*g-L*f==(L-S)*(2*d+1-L-S)
        # Same obstruction before the half diagonal is added.
        G=np.ones_like(A)-A-A.T
        K=A@A.T+A.T@A
        assert (G.sum(1)==n-2*d).all()
        assert all(K[i,j]==v for (i,j),v in E.items())
        print('alternating L S d, Hall shortage, n^3 D',L,S,d,fail,str(audit(A)[-1]*n**3))


def price_tests():
    rng=Random(541022)
    for it in range(36):
        n=8
        a=interval(n,3)
        if it%2:
            a[0,1]=0
            a[0,4]=1
        C=sp.Matrix(a.tolist())+sp.eye(n)/2
        x=sp.Matrix([rng.randint(1,10) for i in range(n)])
        x=x/sum(x)
        X=sp.diag(*x)
        p=sp.Matrix([sp.Rational(rng.randint(1,30),100) for i in range(n)])
        G=sp.ones(n)-C-C.T
        P=C*X*C
        left=right=0
        for j in range(n):
            earn=opt=err=0
            for i in range(n):
                v=p[i]-P[j,i]
                earn+=x[i]*C[i,j]*v
                opt+=x[i]*(1-C[j,i])*max(0,v)
                err+=x[i]*(C[i,j]*max(0,-v)+G[i,j]*max(0,v))
            assert opt-earn==err
            left+=x[j]*opt
            right+=x[j]*err
        assert left-right==p.dot(X*C*x)-sp.trace((C*X)**3)
    # Check the single exceptional quadratic on arbitrary incidence subsets.
    t=sp.Symbol('t')
    for it in range(40):
        n=9
        C=sp.Matrix(cyc(n,(1,2,4)).tolist())+sp.eye(n)/2
        b=sp.Rational(rng.choice((1,3)),2)
        i,j=1,0
        R=[int(rng.randrange(2)) for _ in range(n)]
        R[i],R[j]=t,b-t
        S=[k for k in range(2,n) if R[k]==0 and rng.randrange(2)]
        p=sp.Rational(rng.randint(1,27),7)
        H=C.T*sp.Matrix(R)
        pol=sp.Poly(sp.expand((1-t)*(p-H[i])+sum(p-H[k] for k in S)),t)
        N=sum(C[k,i] for k in range(2,n) if R[k])+b+sp.Rational(1,2)+sum(C[j,k]-C[i,k] for k in S)
        assert N.is_integer and pol.nth(1)==N-p and pol.nth(2)==-sp.Rational(1,2)
        l,u=max(0,b-1),min(1,b)
        assert pol.eval(N-p)==pol.eval(0)+(N-p)**2/2
        assert (u-l)**2/8==sp.Rational(1,32)
    print('copied-row identity and exceptional quadratic passed')


def cut_tests():
    # Integer interval cut bound, all disjoint pairs at each of these test inputs.
    for n,d in [(7,2),(9,4),(10,4)]:
        C=interval(n,d)
        for coloring in product((0,1,2),repeat=n):
            U=[i for i,z in enumerate(coloring) if z==1]
            V=[i for i,z in enumerate(coloring) if z==2]
            z=d+len(U)+len(V)-n
            if z<=0 or min(len(U),len(V))<z:continue
            J=[i for i,v in enumerate(coloring) if v]
            l=len(J)
            arcs=sum(int(C[i,j]) for i in U for j in V)
            edges=sum(coloring[J[i]]==1 and coloring[J[(i+w)%l]]==2
                      for i in range(l) for w in range(1,z+1))
            assert arcs>=edges>=z*(z+1)//2
    # Exact pricing on the low-price interval, with a direct closed-set maximization.
    for A in (interval(11,4),cyc(16,TRAP),lex(interval(4,1),interval(4,1))):
        n=len(A)
        d=int(A[0].sum())
        masks=[sum(1<<j for j in range(n) if i==j or A[i,j]) for i in range(n)]
        best=defaultdict(int)
        for S in combinations(range(1,n),d):
            R=(0,)+S
            Z=masks[0]
            for i in S: Z|=masks[i]
            q=n-Z.bit_count()
            free=not any(A[j,0] for j in S)
            best[free]=max(best[free],q)
        for h in (Q(1,4),Q(3,4),Q(1),Q(1,10**12)):
            value=max(4*h*z+max(0,2*h-1)*free for free,z in best.items())
            assert value==circle_game(A,h)[2]
    print('directed cut and low-price profile tests passed')


def envelope_check(R,S,d,a,b):
    """Outer interval lemma, units one per cell. S are the active entrance masses."""
    m=3*d+1
    assert len(R)==len(S)==m and sum(R)==d+a
    assert all(0<=u<=1-v<=1 for u,v in zip(R,S))
    P=[sum(R[(i-k)%m] for k in range(1,d+1)) for i in range(m)]
    I=[i for i in range(m) if S[i]>0]
    assert all(P[i]<b for i in I)
    loss=[b*(1-S[i])+P[i]*S[i] for i in range(m)]
    assert all(loss[i]>=max(b*R[i],P[i]) for i in I)
    excess=sum((b-P[i])*S[i] for i in I)-d*b
    if len(I)<=d: assert excess<=0; return 'few'
    gaps={v:(v-I[k-1]-1)%m for k,v in enumerate(I)}
    ends=[i for i in I if R[i]>1-b]
    e=sum(v>=d for v in gaps.values())
    assert len(ends)<=e<=2
    k=len(I)
    if e==0:
        assert sum(P[i] for i in I)>=d+a
        assert excess<=0
        return 'no break'
    free=sum(max(0,g-d) for g in gaps.values())
    assert sum(loss[i] for i in I)>=b*(d+a-free-len(ends)*b)
    if e==2 or k+max(gaps.values())<m:
        assert excess<=0
        return 'scattered'
    start=max(gaps,key=gaps.get)
    I=[(start+j)%m for j in range(k)]
    if k>=d+3:
        assert sum(P[i] for i in I)>=k-d-2+a and excess<=0
        return 'long'
    j=I[d]
    v=R[j]
    u=0 if k==d+1 else 1-R[I[-1]]
    E=P[I[0]]+sum(R[i] for i in I[:d])
    assert E>=a-v+u
    t=b+min(a,S[j])
    assert b<=t<=1-a+b and b<=1-a
    # Retain the row-sum lower bound on the first internal return cost.
    i=I[0]
    r,q=R[i],P[i]
    add=r*max(0,a+S[i]-1)
    assert loss[i]+add>=b*r+q*(1-r)+min(r,b-q)*(a-r)
    assert loss[i]+add>=b*r+(1-a+b)*q-b*max(0,q+r-a)
    paid=sum(loss[i] for i in I[:d])+P[j]*S[j]+add
    special=max(0,r+q-a)
    assert paid>=t*E+(1-a+b-t)*q-b*special
    assert paid>=t*(E-special)+(1-a)*special
    assert paid>=t*max(0,a-v)+b*u
    return 'anchor'


def test_outer():
    rng=Random(541412)
    cases=Counter()
    for d in (1,2,3,5):
        n=3*d+1
        for a,b in [(Q(13,32),Q(7,32)),(Q(3,8),Q(1,8)),(Q(1,3),Q(1,3)),
                    (Q(1,2),Q(1,4)),(Q(7,17),Q(1,17)),(Q(1,2),Q(1,2)),
                    (Q(49,100),Q(47,100)),(Q(4,9),Q(4,9))]:
            for rep in range(160):
                R=[a]+[Q(1)]*d+[Q(0)]*(2*d)
                if rep%3==0:rng.shuffle(R)
                for _ in range(rep%7):
                    i,j=rng.sample(range(n),2)
                    v=min(R[i],1-R[j])*Q(rng.randint(0,8),8)
                    R[i]-=v
                    R[j]+=v
                P=[sum(R[(i-k)%n] for k in range(1,d+1)) for i in range(n)]
                S=[(1-R[i]) if P[i]<b and rng.randrange(7) else 0 for i in range(n)]
                cases[envelope_check(R,S,d,a,b)]+=1
    for d in (1,2):
        m=3*d+1
        for r in product(range(4),repeat=m):
            if sum(r)!=3*d+1: continue
            R=[Q(v,3) for v in r]
            S=[(1-u) if not any(R[i-j] for j in range(1,d+1)) else 0 for i,u in enumerate(R)]
            cases[envelope_check(R,S,d,Q(1,3),Q(1,3))]+=1
    for aa in (4,5,6):
        a=Q(aa,12)
        for bb in range(1,aa+1):
            b=Q(bb,12)
            for t,q in product(range(bb+1),repeat=2):
                r,Q0=Q(t,12),Q(q,12)
                for k in range(13-t):
                    s=Q(k,12)
                    v=b*(1-s)+Q0*s+r*max(0,a+s-1)
                    assert v>=b*r+Q0*(1-r)+min(r,b-Q0)*(a-r)
                    assert v>=b*r+(1-a+b)*Q0-b*max(0,Q0+r-a)
    print('outer compression rational checks',dict(cases))


def check_exposure():
    A=cyc(16,TRAP)
    C=2*A+np.eye(16,dtype=np.int64)
    L=(2-C)@np.maximum(0,14-C@C).T
    assert all(L[i,i]==85 for i in range(16))
    assert max(L[i,j]+L[j,i] for i,j in combinations(range(16),2))==162
    print('Jensen symmetrized row',(L+L.T)[0].tolist())
    # Orbit certificate for an optimal non-copied insertion on every tested lift.
    gain,(r,s),obj=circle_game(A,7)
    assert r[0]==s[0]==1 and set(np.flatnonzero(r==2))=={1,3,8,10,13,15}
    assert set(np.flatnonzero(s==2))=={5,6,7,9,11,12,14}
    for d in (0,1,2,4):
        B=lex(interval(3*d+1,d),A)
        n=len(B)
        D=audit(B)[-1]
        assert D*n*n==12
        C=2*B+np.eye(n,dtype=np.int64)
        P=C@C
        assert int(P[0,0])==1 and (np.diag(P@C)==97).all()
        assert all(P[j,i]<min(14,P[i,j]) for i,j in zip(*np.nonzero(B)))
        assert all(P[i,j]>14 for i,j in combinations(range(n),2) if not B[i,j]+B[j,i])
        R=np.concatenate([r,2*np.ones(16*d,np.int64),np.zeros(32*d,np.int64)])
        S=np.concatenate([s,np.zeros(32*d,np.int64),2*np.ones(16*d,np.int64)])
        assert R.sum()==C[0].sum() and (R+S<=2).all()
        assert 14*int(S.sum())-int(R@C@S)==8*56*d+97
        copy=14*int(C[0].sum())-int((P@C)[0,0])
        assert copy==8*56*d+85
        if d<=1: assert pair_game(B,7)==0
    print('exposed orbit and tower witnesses passed')


def weighted_accounting():
    rng=Random(5482)
    for run in range(8):
        n=6
        x=sp.Matrix([rng.randrange(1,8) for i in range(n)])
        x=x/sum(x)
        X=sp.diag(*x)
        C=sp.Matrix(n,n,lambda i,j:sp.Rational(rng.randrange(1,9),16) if i!=j else 0)
        y=C*x
        C=sp.diag(*[min(y)/v for v in y])*C
        G=sp.ones(n)-C-C.T
        M=C*X*C.T+C.T*X*C
        t=G*X*G
        d=G*x
        g=d.dot(x)
        b=[(v-g)**2/v for v in d]
        B=sp.Matrix(n,n,lambda i,j:M[i,j]+(b[i]+b[j])/2)
        D=2*sp.trace((C*X)**3)-(3*min(y)-1)**2
        Z=sp.trace((G*X)**3)
        J=sp.Matrix(n,n,lambda i,j:x[i]*x[j]*G[i,j]*B[i,j])
        assert 2*D==3*sum(J)-2*Z
        psi={}
        W=sp.zeros(n)
        for i,j,k in product(range(n),repeat=3):
            u=G[i,j]*G[j,k]*G[k,i]
            if u:
                P,Q0,R=sorted((t[i,j],t[i,k],t[j,k]),reverse=True)
                assert M[i,j]+M[j,k]+M[k,i]>=1-d[i]-d[j]-d[k]+P+Q0
            f=(rng.randrange(5) if i<=j else psi[j,i,k]) if i+j else 0
            psi[i,j,k]=f
            W[i,j]+=x[k]*G[i,k]*G[j,k]*f
        v=0
        for i,j,k in product(range(n),repeat=3):
            wt=x[i]*x[j]*x[k]*G[i,j]*G[j,k]*G[k,i]
            v+=wt*sum(psi[u,vv,w]*B[u,vv]/W[u,vv] for u,vv,w in
                       ((i,j,k),(j,k,i),(k,i,j)) if W[u,vv])
        assert v==3*sum(J[i,j] for i,j in product(range(n),repeat=2) if W[i,j])
        assert v<3*sum(J)
    print('weighted charging, zero denominators and fourth-site capacity passed')


def symbolic_tests():
    L,S,d,n,t,h,k,r,u,p,a,b,e,m,z=sp.symbols('L S d n t h k r u p a b e m z')
    f=L-1-2*(d-S)
    g=S-1-2*(d-L)
    assert sp.expand(S*g-L*f-(L-S)*(2*d+1-L-S))==0
    assert sp.expand((3*(d+sp.Rational(1,2))-2*(L+S))**2
        - (3*d-2*(L+S))**2-sp.Rational(1,4)-(3*(3*d-2*(L+S))+2))==0
    # Convolution of an endpoint cut, l = |V| + (0 or 1/2).
    assert sp.expand((z*(z+1)+(z+1)*(z+2))/4-(z+1)**2/2)==0
    assert sp.expand((z+1)*(z+2)/2+sp.Rational(1,8)-(z+sp.Rational(3,2))**2/2)==0
    assert sp.expand(h*r-(r+h-k)**2/2-(h*k-h*h/2)+(r-k)**2/2)==0
    # Lexicographic scaling and the defect-growth polynomials.
    assert sp.cancel(3*(d+a)/(3*d+1)-1-(3*a-1)/(3*d+1))==0
    assert sp.expand((d+a)*h-t-(d*h+(a*h-t)))==0
    assert sp.expand(b*r+t*(1-r)+(b-t)*(a-r)-a*b-(1-a)*t)==0
    assert sp.expand(a*b+(1-a)*t-b*r-(1-a+b)*t+b*(t+r-a))==0
    assert sp.expand((t+e)**2-t**2-2*t*e-e**2)==0
    for f in ((3*a-1)**2,2*((a-sp.Rational(1,3))/4)**6/25):
        H=sp.diff(f,a)/6
        assert sp.simplify(f/(2*H)-(3*a-1)/(2 if sp.degree(f,a)==2 else 6))==0
    assert sp.expand((1-e)*(a+2*e*(1-a))-(a+e*(1-a)-2*e**2)-e*(1-2*a)-2*e**2*a)==0
    cost=(1-e)**3*t+3*e*(1-e)**2*(r+2*e)+3*e**2
    assert sp.expand(t+3*e*(r-t)+12*e**2-cost-e**2*(3*(1-t)+e*t+3*(2-e)*(r+2*e)))==0
    assert sp.expand((-6*e*z+30*e**2).subs(e,z/10)+3*z**2/10)==0
    # Batch formula with old mass 1-b.  z is the old average of C z.
    ell,alpha,s=sp.symbols('ell alpha s')
    vv=(ell+alpha+b*(a-s))/(1-b)-z
    assert sp.cancel(vv-alpha-ell-b*(a-s)-b*(ell+alpha+b*(a-s))/(1-b)+z)==0
    assert sp.expand((1-b)**3*t+3*b*(1-b)**2*r+3*b**2*(1-b)*k+b**3*m
                     -t-3*b*(r-t)-3*b**2*(t-2*r+k)-b**3*(-t+3*r-3*k+m))==0
    print('symbolic cut, growth and block identities passed')


def refinements():
    # Tests complete trace expansion on nonuniform refinements with a skew term,
    # capacity loss, row surplus, perturbed label masses, and multiple outsiders.
    rng=Random(5499)
    for rep in range(5):
        n=4
        A=interval(n,1)
        C=sp.Matrix(A.tolist())+sp.eye(n)/2
        x=sp.ones(n,1)/n
        a=(C*x)[0]
        h=3*a-1
        P=C*C/n
        N=2*n
        U=sp.Matrix(N,n,lambda i,j:int(i//2==j))
        W=U*C*U.T
        y=sp.Matrix([rng.randint(997,1003) for _ in range(N)])
        y=y/sum(y)
        v=U.T*y
        z=v-x
        Y=sp.diag(*y)
        V=sp.zeros(N)
        for i,j in combinations(range(N),2):
            if i//2==j//2:
                V[i,j]=sp.Rational(1,800)
                V[j,i]=-sp.Rational(2,800)
            elif W[i,j]==1:
                V[i,j]=-sp.Rational(3,1000)
                V[j,i]=sp.Rational(1,1000)
            elif W[j,i]==1:
                V[j,i]=-sp.Rational(2,1000)
            else: V[i,j]=sp.Rational(1,1000)
        R=W+V
        def tr(B,w):return sp.trace((B*sp.diag(*w))**3)
        def av(B):return (y.T*B*y)[0]
        def dot(B,D):return av(B.multiply_elementwise(D))
        mass=sum(y[i]*y[j]*(abs(V[i,j]) if i//2!=j//2 else -V[i,j])
                 for i,j in product(range(N),repeat=2))
        K=sp.Matrix(N,N,lambda i,j: (V[i,j]-V[j,i])/2 if i//2==j//2 else 0)
        assert av(abs(V-K))==mass and tr(K,y)==0
        assert tr(W,y)==tr(C,v)
        P0=U*P*U.T
        assert dot(V,P0.T-sp.ones(N)*h)>=mass/16
        assert tr(R,y)==tr(W,y)+3*dot(V,(W*Y*W).T)+3*sp.trace(W*Y*V*Y*V*Y)+tr(V,y)
        assert dot(V,(W*Y*W-P0).T)==dot(V-K,(W*Y*W-P0).T)
        eta=max(max(abs(V)*y),max(abs(V.T)*y))
        assert abs(tr(V,y))<=3*eta*mass
        off=sp.Matrix(N,N,lambda i,j:abs(V[i,j]) if i//2!=j//2 else 0)
        quad=(abs(V.T)*y).dot(Y*(abs(V*y)+off*y))
        assert abs(sp.trace(W*Y*V*Y*V*Y))<=quad<=eta*(y.dot(abs(V*y))+mass)
        b=sp.Rational(1,2000)
        r=sp.Matrix(3,N,lambda i,j:sp.Rational(rng.randint(0,4),10))
        s=sp.Matrix(N,3,lambda i,j:sp.Rational(rng.randint(0,5),10))
        E=sp.Matrix(interval(3,1).tolist())+sp.eye(3)/2
        nu=sp.Matrix([1,2,3])/6
        X=sp.diag(*nu)
        B=R.row_join(s).col_join(r.row_join(E))
        weights=((1-b)*y).col_join(b*nu)
        t1=sp.trace(r*Y*R*Y*s*X)
        t2=sp.trace(E*X*r*Y*s*X)
        assert tr(B,weights)==(1-b)**3*tr(R,y)+3*b*(1-b)**2*t1+3*b*b*(1-b)*t2+b**3*tr(E,nu)
        alpha=min((1-b)*R*y+b*s*nu)-a
        slack=(1-b)*R*y+b*s*nu-sp.ones(N,1)*(a+alpha)
        assert min(slack)==0
        assert av(V)==(y.dot(slack)+alpha+b*(a-y.dot(s*nu)))/(1-b)-z.dot(C*z)
        # Exact copy refinements by regular tournament cells attain equality.
        m=3
        T=sp.Matrix(lex(A,interval(m,1)).tolist())+sp.eye(n*m)/2
        assert tr(T,sp.ones(n*m,1)/(n*m))==tr(C,x)
    print('simultaneous arbitrary new-to-new arc and refinement tests passed')


def check_reverse_and_prices():
    # Dual normalization and the exact forced price vector when gain is zero.
    for A in (interval(7,2),tower((4,4)),cyc(16,TRAP),interval(13,5)):
        n=len(A)
        d=int(A[0].sum())
        p=sp.Rational(6*d+3-2*n,2)
        for B in (A,A.T):
            C=sp.Matrix(B.tolist())+sp.eye(n)/2
            t=sp.Matrix((C**3).diagonal()).T
            k=d+sp.Rational(1,2)
            T=sum(t)/n
            v=C.T.inv()*(t+sp.ones(n,1)*(p*k-T))
            assert v==p*sp.ones(n,1)
            assert (2*C).det()%2==1
    # Direct weak-objective pricing on the base, compared to the closed cut.
    for A in (interval(11,4),cyc(16,TRAP),tower((4,4))):
        n=len(A)
        d=int(A[0].sum())
        h=6*d+3-2*n
        p=Q(2*n,25*4**6)*Q(h,6*n)**5
        assert 0<p<Q(1,4)
        # At such prices 1/4 is the smallest positive two-step cost.
        # Multiply the pure exterior size by the exact price, avoiding
        # enormous machine denominators in the integer array search.
        C=2*A+np.eye(n,dtype=np.int64)
        best=0
        for U in combinations(range(1,n),d):
            r=np.zeros(n,np.int64)
            r[list(U)]=2
            r[0]=1
            b=r@C
            exterior=int((b==0).sum())
            assert not np.any((b==0)&(r>0))
            best=max(best,exterior)
        assert Q(best)==circle_game(A,Q(1,4))[2]
        t=Q(int((C@C@C)[0,0]),8)
        assert p*best-p*(d+Q(1,2))+t>=0
        print('weak game n, exterior, n^2 gain',n,best,str(p*(best-d-Q(1,2))+t))


def pure_cut_games():
    """Equation (27). Translation fixes a full exit at 0, then enumerate
    every subset of d-1 other exits and optimize the entrances exactly."""
    for n,S in [(11,(1,2,3,4)),(16,TRAP),(15,(1,2,4,5,7,9)),
                (19,(1,2,5,6,7,9,15))]:
        d=len(S)
        A=cyc(n,S)
        R=np.zeros((comb(n-1,d-1),n),np.int64)
        R[:,0]=1
        R[np.arange(len(R))[:,None],np.array(list(combinations(range(1,n),d-1)))]=1
        X=R@A
        assert (R.sum(1)==d).all()
        outside=int(((X==0)*(1-R)).sum(1).max())
        t=int((A@A@A)[0,0])
        assert all(int(A[j]@A@A[:,j])==t for j in range(n))
        if n!=11: assert outside*5<n
        for p in [Q(3*d-n),Q(2*n,25*4**6)*(Q(d,n)-Q(1,3))**5]:
            H,L=p.numerator,p.denominator
            assert 100*n*n*L<2**63
            b=(H-L*X)*(1-R)
            score=np.maximum(0,b).sum(1)
            for positive in (False,True):
                if positive:
                    # Force one positive-cost entrance, paying its opportunity cost.
                    q=np.where((X>0)&(R==0),np.minimum(0,b),-10*n*n*L)
                    value=score+q.max(1)
                else: value=score
                i=int(value.argmax())
                r=R[i]
                s=(b[i]>0).astype(np.int64)
                if positive:s[int(q[i].argmax())]=1
                cost=int(r@A@s)
                assert not positive or cost>0
                assert (r+s<=1).all()
                assert p*int(s.sum())-cost==Q(int(value[i]),L)
                baseline=p*d-t
                gain=Q(int(value[i]),L)-baseline
                assert gain>=0
                all_s=np.array([np.roll(s,j) for j in range(n)])
                assert (all_s.sum(0)==s.sum()).all()
                assert all(int(np.roll(r,j)@A@np.roll(s,j))==cost for j in range(n))
                if n==16 and not positive and p==2:assert gain==5
                # Verify the actual mixed finite extension for that dual value.
                if n==16 and positive and p==2:
                    assert all((A@A)[j,0]>0 for j in S)
                    print('positive-cost pure game, n=16, n^2 gain',str(gain))
                    eps=sp.Rational(gain.numerator,10*gain.denominator*n*n)
                    old=sp.Matrix(A.tolist())
                    new=sp.Matrix([np.roll(r,j).tolist() for j in range(n)])
                    ent=sp.Matrix(all_s.tolist()).T
                    B=old.row_join((1-2*eps)*ent).col_join(
                        ((1-2*eps)*new+2*eps*sp.ones(n)).row_join(sp.zeros(n)))
                    assert min(B)>=0 and max(B+B.T)<=1 and not any(B.diagonal())
                    y=((1-eps)*sp.ones(n,1)/n).col_join(eps*sp.ones(n,1)/n)
                    a=min(B*y)
                    oldD=sp.Rational(2*t-(3*d-n)**2,n*n)
                    assert 2*sp.trace((B*sp.diag(*y))**3)-max(3*a-1,0)**2<=oldD-30*eps**2
        print('pure game n, max zero-cost entrance size',n,outside)


def perturbation_bounds():
    rho=sp.symbols('rho')
    for n in range(1,8):
        moment=sum(comb(n,k)*rho**k*(1-rho)**(n-k)*(k-n*rho)**4 for k in range(n+1))
        v=rho*(1-rho)
        assert sp.expand(moment-n*v*(1-3*v)-3*n*(n-1)*v**2)==0
    # Check the incidence-cut formulas and a symbolic threshold family.
    t=sp.symbols('t')
    L,S,d=3*t+2,3*t+1,4*t+3
    assert sp.expand(L-1-2*(d-S)-(t-3))==0
    assert sp.expand(2*d+1-L-S-(2*t+4))==0
    assert sp.expand(3*d-2*(L+S)-3)==0
    assert sp.expand(S-1-2*(d-L)-(t-2))==0


def main():
    if not __debug__:
        raise RuntimeError('Exact assertions require Python without -O')
    symbolic_tests()
    weighted_accounting()
    charging_tests()
    price_tests()
    cut_tests()
    test_outer()
    local_game_tests()
    check_reverse_and_prices()
    check_exposure()
    refinements()
    pure_cut_games()
    perturbation_bounds()
    print('PASS')


if __name__=='__main__':
    main()
