"""Turn 16. Run with -B. No file or network I/O, no imports of other labs."""
from fractions import Fraction as Q
from collections import Counter
from math import lcm
import numpy as np
from sympy.polys.matrices import DomainMatrix as DM
import sympy as sp
from scipy.optimize import linprog
from dag_controls import controls, interval, lex, masks


def solve(M, b):
    a = DM.from_list(M.tolist(), sp.ZZ)
    y, den = a.solve_den(DM.from_list([[int(v)] for v in b], sp.ZZ))
    return [Q(int(t[0]), int(den)) for t in y.to_list()]


def mv(A, x):
    return [sum((int(a)*v for a, v in zip(row, x) if a), Q()) for row in A]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), Q())


def equalizers(A, q):
    n = len(A)
    B = q*A + np.eye(n, dtype=int)
    p, r = (solve(M, [1]*n) for M in (B, B.T))
    assert min(p+r) > 0 and sum(p) == sum(r)
    assert mv(B, p) == mv(B.T, r) == [1]*n
    return p, r


def reach(A, q):
    assert not A.trace() and not (A*A.T).any() and np.array_equal(A, A.astype(bool))
    R = [np.zeros_like(A)]
    for _ in range(q):
        R.append(((R[-1] @ A + A) > 0).astype(int))
    return R


def fixtures():
    one = interval(1)
    base = masks((48,5,128,70,544,524,19,337,75,270))
    I = np.eye(5, dtype=int)
    Z = 0*I
    C = lex(base, [one, np.block([[Z, I], [1-I, Z]])]+[one]*8)
    W = lex(interval(4), [lex(interval(7, 2), [C]+[one]*6)]+[one]*3)
    return controls()+[
        ('Prime10', 3, masks((800,837,33,327,650,16,36,332,96,448))),
        ('Best14', 3, masks((14848,13317,10241,4119,8198,29,186,52,744,208,928,1856,3712,7424))),
        ('base10[1<-S5]', 3, C), ('C1(C2(C))', 3, W),
        ('C31(1..10)', 3, interval(31,10)), ('C15(1..2)', 7, interval(15,2)),
        ('Marked13', 3, masks((1218,2372,4737,1232,2400,4744,3108,4626,2061,4115,294,525,1283)))]


def prime(A):
    n = len(A)
    colors = A-A.T
    for i in range(n):
        for j in range(i):
            seen = {i, j}
            stack = [j]
            while stack and len(seen) < n:
                for k in np.flatnonzero(colors[i] != colors[stack.pop()]):
                    if k not in seen:
                        seen.add(k)
                        stack.append(k)
            if len(seen) != n:
                return False
    return True


def annealed():
    # Recorded proposals, never floating-point tests of a sign in this replay.
    # Best14 seed 162910, Z31binary seeds 121605 and 2004.
    rows = [
        (3, (14848,13317,10241,4119,8198,29,186,52,232,464,928,1856,3712,7424)),
        (3, (14848,13313,10243,4119,8198,29,186,52,232,464,928,1856,3712,7424)),
        (4, (65814,131084,262232,524336,1053024,8896,4212096,8424192,
             16848384,33696768,67393536,134787074,269574144,539148288,
             1078296576,8978435,18219010,36438020,72876040,143654928,
             291504160,1656750144,1166016640,184549633,369099266,738198532,
             1476397064,805310481,1610620962,1073758277,32905)),
        (4, (65810,131620,263256,559776,1053024,2106048,4212096,8424192,
             16848384,142336,284672,134782976,269574144,540196864,1078296576,
             9109505,18219010,36438016,72876032,145752080,23068672,583008320,
             1166016640,184549633,369098754,738198532,1476397064,536875025,
             1610612778,1073758277,32907))]
    for i,(q,row) in enumerate(rows):
        A = masks(row)
        R = reach(A,q)
        p,r = equalizers(A,q)
        assert prime(A) and p != r and not R[q].trace()
        assert (R[q-1].T + A + np.eye(len(A),dtype=int) > 0).all()
        assert (reach(A,len(A))[-1] > 0).all()
        yield f'SA{q}-{1+i%2}',q,A


def dual_snc(D):
    """All weights at once. Find a nonzero integer combination of rows >= 0."""
    if min(D.sum(0)) >= 0:
        return [1]*len(D)
    n = len(D)
    sol = linprog(np.zeros(n), A_ub=-D.T, b_ub=np.zeros(n), A_eq=np.ones((1,n)),
                  b_eq=[1], method='highs')
    assert sol.success
    for lim in (10000, 10000000, 1000000000):
        y = [Q(float(t)).limit_denominator(lim) for t in sol.x]
        den = lcm(*(v.denominator for v in y))
        z = [int(v*den) for v in y]
        if min(z) >= 0 and sum(z) and min(mv(D.T,z)) >= 0:
            return z
    raise AssertionError("rational reconstruction failed")


def snc_batch(batch):
    hits = Counter()
    for name,q,A in batch:
        p,r = equalizers(A,q)
        R = reach(A,q)
        ok = int(R[-1].trace()) == 0
        group = 'SA' if name.startswith('SA') else 'free' if ok else 'forbidden'
        hits[group] += 1
        D = R[2]-2*A
        assert not R[2].trace()
        vals = []
        for G in [D,D.T]:
            y = dual_snc(G)
            assert min(mv(G.T,y)) >= 0 and min(y)>=0 and sum(y)>0
            for w in [p,r,[1]*len(A),[1+((19*i+5)**3 % 271) for i in range(len(A))],
                      [10**i for i in range(len(A))]]:
                margins = mv(G,w)
                assert max(margins)>=0, (name,w,margins)
                vals.append(max(margins))
        print('SNC',group,name,'p,r / reverse p,r',*(str(vals[i]) for i in [0,1,5,6]))
        hits[group,'p=0'] += vals[0]==0
        hits[group,'r=0'] += vals[1]==0
    print('SNC exact totals',dict(hits))
    return hits


def stationary(A, q, p):
    n = len(A)
    den = lcm(*(v.denominator for v in p))
    B = np.eye(n,dtype=object) + q*A
    C = B*np.array([int(v*den) for v in p],dtype=object)
    M = (C.T-den*np.eye(n,dtype=object)).copy()
    M[-1,:] = 1
    pi = solve(M,[0]*(n-1)+[1])
    assert min(pi)>0 and sum(pi)==1 and mv(C.T,pi)==[den*v for v in pi]
    return pi


def hall(w, D, allowed, capped=True):
    """Clear denominators, route negative rows to positive rows, return min cut."""
    n=len(w)
    a=[x*y for x,y in zip(w,D)]
    den=lcm(*(v.denominator for v in a+w))**2
    src,sink=n,n+1
    residual=[[0]*(n+2) for _ in range(n+2)]
    demand=0
    for i,v in enumerate(a):
        if v<0:
            residual[src][i]=int(-den*v)
            demand+=residual[src][i]
        if v>0:
            residual[i][sink]=int(den*v)
    for i in range(n):
        if a[i]<0:
            for j in range(n):
                if a[j]>0 and allowed[i,j]:
                    residual[i][j]=int(w[i]*w[j]*den) if capped else demand+1
    value=0
    while True:
        parent={src:None}
        queue=[src]
        for i in queue:
            for j,cap in enumerate(residual[i]):
                if cap>0 and j not in parent:
                    parent[j]=i
                    queue.append(j)
        if sink not in parent:
            break
        edges=[]
        j=sink
        while j!=src:
            i=parent[j]
            edges.append((i,j))
            j=i
        d=min(residual[i][j] for i,j in edges)
        for i,j in edges:
            residual[i][j]-=d
            residual[j][i]+=d
        value+=d
    S=[i for i in range(n) if a[i]<0 and i in parent]
    credit=sum((a[j] for j in range(n) if a[j]>0 and any(allowed[i,j] for i in S)),Q())
    if capped:
        credit=sum((w[j]*min(D[j],sum(w[i] for i in S if allowed[i,j]))
                    for j in range(n) if D[j]>0),Q())
    debt=-sum((a[i] for i in S),Q())
    assert Q(demand-value,den)==debt-credit>=0
    return S,debt,credit


def local_snc(A,p,r):
    # Both orientations. Recompute second neighborhoods *inside* each set.
    n=len(A)
    I=np.eye(n,dtype=int)
    sets={tuple(np.flatnonzero(row)) for C in (A,A.T,1-I-A-A.T) for row in C}
    sets.update(tuple(np.flatnonzero(v)) for v in
                (A.sum(0)>min(A.sum(1)), [n*x>=sum(r) for x in r],
                 [n*x<sum(r) for x in r]))
    checked=0
    for S in sets:
        if not S:
            continue
        G=A[np.ix_(S,S)]
        D=reach(G,2)[2]-2*G
        for X in (D,D.T):
            for w in (p,r):
                assert max(mv(X,[w[i] for i in S]))>=0
        checked+=1
    return checked


def profiles(batch):
    totals=Counter()
    for name,q,A in batch:
        n=len(A)
        p,r=equalizers(A,q)
        pi=stationary(A,q,p)
        m=q//2
        l=q-m
        R=reach(A,q)
        free=not R[q].trace()
        R=[M-np.diag(M.diagonal()) for M in R]
        I=np.eye(n,dtype=int)
        d=int(min(A.sum(1)))
        zone=('above' if q>d else 'on' if q==d else 'below') if free else 'forbidden'
        totals[zone]+=1
        W=1-I-R[l]-R[m].T
        print('BALL',name,'q,d,zone',q,d,zone,'P',sum(p))
        for label,w in [('p',p),('left',r),('pi',pi)]:
            forward=[mv(I+R[k],w) for k in range(l+1)]
            reverse=mv(I+R[m].T,w)
            slack=[sum(w)+w[i]-forward[l][i]-reverse[i] for i in range(n)]
            assert slack==mv(W,w)
            for u in (p,r,pi):
                assert dot(u,reverse)==dot(w,mv(I+R[m],u))
            if free:
                assert min(slack)>=0 and W.min()>=0
            if label!='pi':
                print(' ',label,'closed [min,max]',*(f'{min(v)}..{max(v)}' for v in forward),
                      'pair slack min/weighted',min(slack),dot(w,slack))
        E=R[m]+R[l]-q*A
        net=mv(E+W,p)
        assert dot(p,net)==sum(p)*(sum(p)-1)
        assert net==[sum(p)-1+x for x in mv(R[m]-R[m].T,p)]
        F=1-I-A-A.T
        z=[(q-2)*v+q*g for v,g in zip(p,mv(F,p))]
        M=dot(pi,mv(F-(q-2)*A,p))
        A3=1-(q-2)*sum(v/u for v,u in zip(p,z))
        V=dot(p,p)+Q(q,q-2)*dot(p,mv(F,p))
        assert M==sum(p)-1+dot(pi,mv(A-A.T,p))<=sum(p)-1
        assert dot(p,mv(F-(q-2)*A,p))==sum(p)*(sum(p)-1)
        assert 1-A3>=(q-2)*sum(p)/(q-2+q*(sum(p)-1))
        if p==r:
            # Check the full coefficient matrix of the scaled A2 sum of squares.
            X=np.array(p,dtype=object)
            adj=(A+A.T)*X[:,None]*X[None,:]
            left=np.diag(X*mv(F,p))-Q(q-2,2)*adj
            right=Q(q-2,2)*(np.diag(adj.sum(1))-adj)+(sum(p)-1)*np.diag(X)
            assert np.array_equal(left,right)
        assert V-1==(sum(p)-1)*(sum(p)+1+2*sum(p)/(q-2))
        print('  min E_m,E_l',min(mv(R[m]-m*A,p)),min(mv(R[l]-l*A,p)),
              'aggregate',dot(p,mv(E,p)),'floor(1e9 × [M,A3 margin,V-1])',*(v*10**9//1 for v in (M,A3,V-1)))
        if not free:
            continue
        if name=='Best14':
            assert d==q==3 and min(mv(E,p))==-Q(219097,285679790)
        if name=='C6[C7,1,1,1,1,1]':
            assert min(mv(R[m]-m*A,p))==-Q(625,109369)
        assert min(M,A3,V-1)>=0
        totals['local']+=local_snc(A,p,r)
        for k in range(1,m+1):
            assert np.array_equal(reach(R[k],2)[2],R[2*k])
            for D in (R[2*k]-2*R[k],(R[2*k]-2*R[k]).T):
                y=dual_snc(D)
                assert min(mv(D.T,y))>=0
                for w in (p,r,pi):
                    assert max(mv(D,w))>=0
        K=I+q*A-1
        delta=q-2*m
        U=1-I-delta*A.T-R[2*m]
        assert U.min()>=0
        assert np.array_equal(q*(R[2*m]-2*R[m]),
              -(q-delta)*K-delta*K.T-q*U-2*q*(R[m]-m*A))
        if q==3:
            assert net==mv(F-A,p)
            assert max(net)>=0
            cubic_and_snc(A,p,net)
        for orient,law,adj,T in [('fwd',p,A,R),('rev',r,A.T,[v.T for v in R])]:
            target=[sum(law)-1+x for x in mv(T[m]-T[m].T,law)]
            S,debt,credit=hall(law,target,T[l-1])
            totals['Hall '+orient+' fail']+=bool(S)
            totals['Hall '+orient+' active']+=min(target)<0
            if S:
                print('Hall cut',name,orient,S,debt,credit)
        raw=hall(p,mv(E,p),R[l-1],False)
        if raw[0]:
            print('uncredited cut',name,*raw)
        if name=='C5[C5,C5,1,1,1]-e':
            assert mv(E,p)[2]*p[2]==-Q(39526259,63627432992)
            assert all(mv(E,p)[i]<=0 for i in np.flatnonzero(A[2]))
    print('PROFILE totals',dict(totals))
    return totals


def proof_arithmetic():
    """Identities in free variables and coefficientwise positivity on full tails."""
    v,u=sp.symbols('v u')
    def pos(poly,*vs):
        p=sp.Poly(sp.expand(poly),*vs)
        assert p.TC()>0 and all(c>=0 for c in p.coeffs()), p
    r=2+u
    q=2*r-2+v
    pos(2*q*(r-1)-(q-3)*r-2*(r-1)**2,u,v)
    q=4096+v
    # q is now an indeterminate over the entire crossing range.
    pos((q/4-1)**2-q-q**2/20,v)
    pos((q/4-1)*3*q/4-q-(q+1)*(q/8+2),v)
    pos((q/4-1)**2-(q/4+q+1),v)
    pos(5*q**2-q*(7*q/2+4)-3*(q/2+2)**2,v)
    pos(q**3/800-5*q**2,v)
    pos(q/4-2,v)
    L=sp.symbols('L')
    u=q/20
    assert sp.expand(2*L*u-L*(L-1)-(u**2+L-(L-u)**2))==0
    d,e,x,k,s,t,M,g=sp.symbols('d e x k s t M g')
    assert sp.expand((s+1)**2*(k+2)**2-s**2*(k**2-3*k)
                     -s**2*(7*k+4)-(2*s+1)*(k+2)**2)==0
    assert sp.expand(M+x+(g+x)*(t-1-x)-(M+g*(t-1)-x*(g-t+x)))==0
    assert sp.expand(x+(d+e-x)*(d-e)+e**2+x*(d-e-1)-d**2)==0
    # Verify the projection cost and Abel identity for all possible splits symbolically.
    N=sp.symbols('N')
    assert sp.expand((s*k+x)*(s*k+x-1)-s**2*k*(k-1)-2*(s*k+x)*(s-N)
             -s*k*(s-1+2*(x+N-s))-x*(x-1)-2*(N-s)*x)==0
    print('SYMBOLIC Shen and q>=4096, all nonnegative-coefficient checks passed')
    for q in (4096,4097,4098,4099,8191,10007,65537):
        d=q//4
        a=q//2
        H=d*(a-d)-q
        assert 20*H>=q*q and a+d-2<=q and d*d>=d+q+1
        assert q*d-d*d-q>(q+1)*Q(q+16,8)
        k=q//8+1
        val=sum(max(H-q*t,0) for t in range(k))
        L=(q+19)//20
        lower=q*(L*Q(q,20)-Q(L*(L-1),2))
        assert L<=k and val>=lower>=Q(q**3,800)
        assert 800*val>=q**3 and val>5*q*q
        for r in (q//2+2,q,q+1):
            # The two possible shifted costs, for every legal excess.
            for e in range(r-1):
                assert (d+e)*max(1,d-e)+q<=d*d+q
            for j in (q//2,(q+1)//2):
                if r==q+1:
                    assert q*r-r-q*(q-j+1)==r*(j-1)-j
        print('TAIL q,d,a,H,triangle',q,d,a,H,val)
    levels=[(q,r) for r in range(10,90) for q in range(r,min(r+12,2*r-6)+1)
            if q**3<=89*r*r]
    assert len(levels)==722
    def deep(q,r):
        m=min(r-1,(q+1)//2)
        K=min((q+1)//2,2+m*(q-m)//r) if 2<=m<r and 2*r-1<=m*m else 0
        return (q+1)//2-K
    assert sum(deep(q,r) for q,r in levels)==6405
    print('UHP box index only: 722 pairs, 6405 deep levels')


def cubic_and_snc(A,p,net):
    n=len(A)
    O=[set(np.flatnonzero(row)) for row in A]
    I=[set(np.flatnonzero(row)) for row in A.T]
    F=[set(range(n))-O[i]-I[i]-{i} for i in range(n)]
    mass=lambda S:sum((p[i] for i in S),Q())
    for policy in (min,max):
        sigma=[int(policy(v)) for v in O]
        pushed=[Q() for i in p]
        U=E=D=Q()
        for i,j in enumerate(sigma):
            overlap=mass(O[i]&O[j])
            unused=mass(F[i]-O[j])
            assert -net[i]==overlap-unused+(p[j]-p[i])/3
            U+=p[i]*overlap
            E+=p[i]*unused
            D+=p[i]*pushed[j]
            pushed[j]+=p[i]
        V=sum((a-b)**2 for a,b in zip(p,pushed))/2
        assert -dot(p,net)==U-E+(D-V)/3<=2*U-V/3
        assert 3*(E+U)>=D
    # Repeated internal SNC witnesses among outstanding debtors, equation (37).
    X={i for i,t in enumerate(net) if t<0}
    while X:
        for i in sorted(X):
            through=set().union(*(O[j] for j in O[i]&X))
            missed=mass((F[i]&X)-through)
            if mass(through&F[i]&X)>=mass(O[i]&X):
                assert -net[i]<=mass(O[i]-X)-mass(F[i]-X)-missed
                X.remove(i)
                break
        else:
            raise AssertionError("no induced SNC witness")


def alternating(q):
    r=q+1
    b=2*(q//2+1)
    blocks=[interval(r),interval(q,0)]*(b//2)
    A=lex(interval(b),blocks)
    n=len(A)
    D=reach(A,q)
    assert not D[q].trace() and min(A.sum(1))==max(A.sum(1))==r
    layers=[]
    offset=0
    for B in blocks:
        layers.append(set(range(offset,offset+len(B))))
        offset+=len(B)
    cycles=layers[::2]
    inside=set.union(*cycles)
    J=(q+1)//2+1
    flow=np.zeros_like(A)
    for j in range(1,J+1):
        charged=Counter()
        charge=np.zeros_like(A)
        for v in range(n):
            R=set(np.flatnonzero(D[j][v]))
            assert len(R)==r*j+(1 if v in inside else -1)*(j//2)
            seen=set(np.flatnonzero(D[j-1][v]))
            debit=0
            for c,W in enumerate(cycles):
                if W<=seen:
                    assert v not in W
                    charged[c]+=1
                    debit+=1
                    charge[v,list(W)]+=1
            assert len(R)==r*j+(j-1)*(v in inside)-debit
        assert all(t<=r*(j-1) for t in charged.values())
        assert (charge<=D[j-1]).all()
        assert (charge.sum(0)-charge.sum(1)<=r*(D[j].sum(1)-r*j)).all()
        flow+=((j==q//2)+(j==(q+1)//2))*charge
        assert int(D[j].sum())>=n*r*j
        for W in cycles:
            external=set(np.flatnonzero(D[j][next(iter(W))]))-W
            assert len(external)==r*j-(j+1)//2
            assert all(set(np.flatnonzero(D[j][v]))-W==external for v in W)
            if j in (q//2,(q+1)//2) and j>=2:
                reachers={v for v in range(n) if v not in W and D[j-1][v,list(W)].any()}
                far=set(np.flatnonzero(D[q-j+1][next(iter(W))]))-W
                assert reachers.isdisjoint(far)
        if j in (q//2,(q+1)//2):
            print('PACKET q,r,j,T error,W error,summed error',
                  q,r,j,-(j//2),j//2,int(D[j].sum())-n*r*j)
    m=q//2
    assert (flow<=2*D[q-m-1]).all()
    assert (flow.sum(0)-flow.sum(1)<=r*(D[m]+D[q-m]-q*A).sum(1)).all()


def strict_wrap():
    # Strict forbidden seeds exercise the conditional algebra, never girth evidence.
    for name,q,G in fixtures()[:5]:
        p,r=equalizers(G,q)
        P=sum(p)
        assert Q(1,q)<P<1
        for d in sorted({1,q//2,q}):
            N=q*d+1
            A=lex(interval(N,d),[G]+[interval(1)]*(N-1))
            u,v=equalizers(A,q)
            assert min(A.sum(1))==d
            assert N*(1-sum(u))==(1/P-1)*sum(u[:len(G)])>0
            assert N*(1-sum(v))==(1/P-1)*sum(v[:len(G)])
            assert reach(A,q)[q].trace()>0
            assert not (A*A.T).any()
            F=1-np.eye(len(A),dtype=int)-A-A.T
            assert dot(u,mv(F-(q-2)*A,u))==sum(u)*(sum(u)-1)<0
            assert dot(u,u)+Q(q,q-2)*dot(u,mv(F,u))<1
            z=[(q-2)*x+q*g for x,g in zip(u,mv(F,u))]
            assert (q-2)*sum(x/y for x,y in zip(u,z))>1
            pi=stationary(A,q,u)
            assert dot(pi,mv(F-(q-2)*A,u))<0
    print('WRAP conditional algebra on five forbidden seeds passed')


def weighted_completion(A,q,w,U,N,T,rho,d):
    """Score units w_i/q + w(O_i). Keep whole atoms until the target is reached."""
    O=[set(np.flatnonzero(row)) for row in A]
    mass=lambda S:sum((w[i] for i in S),Q())
    S=set()
    while mass(N-S)>rho-d:
        R=N-S
        i=min(R,key=lambda v:(w[v]+q*mass(O[v]&R),v))
        assert w[i]+q*mass(O[i]&R)<=mass(R)
        S.add(i)
    X=U|S
    assert X
    x=[Q() for _ in w]
    bill=Q()
    for i in X:
        a=max(Q(),d-w[i]/q-mass(O[i]&X))
        if i in U:
            assert not a
        else:
            assert a<=max(Q(),d-rho+mass(T)+mass(O[i]&(N-S)))
        if a:
            if O[i]&X:
                x[min(O[i]&X)]+=a
                bill+=a
            else:
                x[i]+=q*a
                bill+=q*a
    y=[w[i]+x[i] if i in X else Q() for i in range(len(w))]
    assert sum(y)==mass(X)+bill>=q*d
    assert min(y[i]+q*sum(y[j] for j in O[i]) for i in X)>=q*d
    return sorted(X),y,S


def weighted_cases():
    tests=0
    for q in (5,6,7,8):
        # A substitution with positive, nonconstant equalizers. Its base and all
        # factors obey the threshold law, which also holds on induced subsets.
        one=interval(1)
        A=lex(interval(q+1),[interval(q+1)]+[one]*q)
        n=len(A)
        w,_=equalizers(A,q)
        rho=Q(1,q)
        R=reach(A,q)
        assert not R[q].trace()
        for root in (0,n-1):
            L=[set(np.flatnonzero(R[j][root]-R[j-1][root])) for j in range(1,q+1)]
            for k in range(1,q//2+1):
                U=set.union(*L[:k])
                N,T=L[k:k+2]
                for d in (rho/2,rho):
                    X,y,S=weighted_completion(A,q,w,U,N,T,rho,d)
                    RX=reach(A[np.ix_(X,X)],q)
                    total=Q()
                    b=k
                    a=q-b
                    mass=lambda V:sum((w[i] for i in V),Q())
                    charge=sum(y)-mass(U)
                    for j,Z in enumerate(L[:k],1):
                        t=k-j
                        for z in Z:
                            i=X.index(z)
                            balls=[{X[v] for v in np.flatnonzero(M[i])} for M in RX]
                            cum=[sum((y[v] for v in V),Q()) for V in balls]
                            assert cum[1]>=d-y[z]/q
                            original=[mass(set(np.flatnonzero(M[z]))) for M in R]
                            assert all(cum[c]>=original[c] for c in range(t+1))
                            assert cum[t+1]>=original[t+1]-mass(N-S)
                            for c in range(1,q):
                                P=balls[c]
                                if not P:
                                    continue
                                shell=P-balls[c-1]
                                C=sum(1 if any(A[v,u] for u in P) else q for v in shell)
                                M=cum[c]
                                assert cum[c+1]-M>=max(0,d-M/q,(q*d-M)/max(1,C))
                            out=mass(U&set(np.flatnonzero(R[b][z])))
                            inc=mass(U&set(np.flatnonzero(R[b][:,z])))
                            assert out+inc+w[z]<=mass(U)
                            assert inc+w[z]+cum[a]<=sum(y)
                            lo=max([Q()]+[original[c]-mass(set.union(*L[k:j+c]) if j+c>k else set())
                                           for c in range(1,min(b,t+2)+1)])
                            assert out>=lo
                            total+=w[z]*(lo+max(lo,cum[a]-charge))
                            tests+=1
                    assert total<=mass(U)**2-sum(w[i]**2 for i in U)
    print('WEIGHTED peeling, sink charges, jumps, DP and master rows',tests)


def more_checks():
    # Exact small integral lift, including punctured-ball correction.
    A=lex(interval(4),[interval(4)]+[interval(1)]*3)
    for G,q in [(A,3),(interval(5),4),(interval(7,2),3)]:
        p,_=equalizers(G,q)
        t=lcm(*(v.denominator for v in p))
        t*=pow(t,-1,q)
        t*=q+1
        w=[int(t*x) for x in p]
        assert all(u%q==1 for u in w)
        D=lex(G,[interval(u,(u-1)//q) for u in w])
        assert (D.sum(1)==(t-1)//q).all()
        start=np.cumsum([0]+w[:-1])
        for j,(B,C) in enumerate(zip(reach(G,q),reach(D,q))):
            assert not C.trace()
            for i,x in enumerate(start):
                assert int(C[x].sum())-j*((t-1)//q)==t*mv(B-j*G,p)[i]
    # Two-price identities at three, including the reversed-core inequality.
    for K in (1,4,7):
        for J in (1,2,5):
            W=J*(3*K+1)
            for z in range(-10,11):
                c=W*(1+3*z)
                size=30000
                v=size//3+1
                E=1+3*v-size
                deg=Q(size-1,3)+(1+Q(1,3*W))*c
                assert deg.denominator==1
                for a in range(3):
                    if deg+a<=size-1-2*(v+a):
                        assert c<=-Q((2*E+9*a)*W,3*W+1) and c<=-2*W
    # Verify the inverse identity on strict forbidden controls where K is invertible.
    for name,q,A in fixtures()[:5]:
        n=len(A)
        R=reach(A,q)
        m=q//2
        I=np.eye(n,dtype=int)
        K=sp.Matrix(I+q*A-1)
        H=K.inv()
        eps=1-sum(equalizers(A,q)[0])
        assert H*sp.ones(n,1)==sp.Matrix(equalizers(A,q)[0])/eps
        delta=q-2*m
        U=sp.Matrix(1-I-delta*A.T-R[2*m])
        E=sp.Matrix(R[m]-m*A)
        y=sp.ones(n,1)
        assert q*H.T*sp.Matrix(R[2*m]-2*R[m]).T*y==(
            -(q-delta)*y-delta*H.T*K*y-q*H.T*(U+2*E).T*y)
    print('LIFT, two-price congruences and inverse identities passed')


def main():
    batch=fixtures()+list(annealed())
    hits=snc_batch(batch)
    assert (hits['free'],hits['forbidden'],hits['SA'])==(26,6,4)
    assert hits['free','p=0']==hits['free','r=0']==9
    stats=profiles(batch)
    assert stats['Hall fwd fail']==stats['Hall rev fail']==0
    proof_arithmetic()
    for q in (3,4,5,6,7,10,11):
        alternating(q)
    strict_wrap()
    weighted_cases()
    more_checks()
    print('PASS Turn 16')


if __name__=='__main__':
    main()
