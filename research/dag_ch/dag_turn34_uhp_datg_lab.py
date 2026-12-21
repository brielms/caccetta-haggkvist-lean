"""Turn 34. Deterministic offline exact replay. No output files.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn34_uhp_datg_lab.py
"""
from collections import Counter
from itertools import combinations, permutations, product, combinations_with_replacement
from math import lcm
from random import Random
from dag_turn32_uhp_datg_lab import (Q, np, eye, inv, interval, lex, masks,
    maskrows, bits, classify, tree, prime, free, saturate, saturated, pack, gap)
from dag_turn14_trackA_lab import is_pd

PAIRS = list(combinations(range(4), 2))
TRIPLES = [(i,j,k) for i,j,k in permutations(range(4),3) if i < min(j,k)]


def degree_patterns(m):
    """Regular quotient up to simultaneous permutation and reversal."""
    d = (4*m-1)//3
    for diag in combinations_with_replacement(range((m-1)//3+1),4):
        a,b,c,e = diag
        r,s,t,u = [d-v for v in diag]
        def pair(i,j,x,y):
            return (0 <= min(x,y) and x+y <= m and
                    (m==4 or min(x,y)==0 or x+y <= m-max(diag[i],diag[j])))
        def triple(x,y,z):
            return min(x,y,z)==0 or x+y+z <= (m+1 if m==7 else 6)

        for x,y in product(range(m+1),repeat=2):
            if x>y or not pair(0,1,x,y):
                continue
            for z,w in product(range(m+1),repeat=2):
                if not pair(0,2,z,w) or not pair(0,3,r-x-z,r-y-w):
                    continue
                for f in range(m+1):
                    g = r+s+t-u-x-y-z-w-f
                    if not (pair(1,2,f,g) and pair(1,3,s-y-f,s-x-g)
                            and pair(2,3,t-w-g,t-z-f)):
                        continue
                    D = ((a,x,z,r-x-z),(y,b,f,s-y-f),(w,g,c,t-w-g),
                         (r-y-w,s-x-g,t-z-f,e))
                    if not all(triple(D[i][j],D[j][k],D[k][i]) for i,j,k in TRIPLES):
                        continue
                    if any(tuple(tuple(D[i][j] if not rev else D[j][i] for j in p)
                            for i in p) < D for p in permutations(range(4))
                            if tuple(diag[i] for i in p)==diag for rev in (0,1)):
                        continue
                    yield D


def orbits(m, klein=False):
    # All subsets as bit sets of shifts. No floating point relaxation.
    M = range(1<<m)
    by = [[x for x in M if x.bit_count()==k] for k in range(m+1)]
    plus = (lambda i,j:i^j) if klein else (lambda i,j:(i+j)%m)
    neg = [sum(1<<(i if klein else (-i)%m) for i in bits(x)) for x in M]
    sums = [[sum(1<<j for j in {plus(a,b) for a in bits(x) for b in bits(y)})
             for y in M] for x in M]
    local = [[x for x in row if not ((x|sums[x][x])&neg[x] or x&1)] for row in by]
    # Also verify the coarse bounds by subset arithmetic.
    assert all(3*x.bit_count() < m for row in local for x in row)
    for x in range(1,1<<m):
        for y in range(1,1<<m):
            z = m - sums[x][y].bit_count()
            assert not z or x.bit_count()+y.bit_count()+z <= (m+1 if m==7 else 6)
            if m==7:
                assert sums[x][y].bit_count()>=min(m,x.bit_count()+y.bit_count()-1)
    from functools import lru_cache
    @lru_cache(None)
    def choices(a,b,forbidden):
        return [(x,y) for x in by[a] for y in by[b] if not sums[x][y]&forbidden]

    count = Counter()
    V = range(4)
    for D in degree_patterns(m):
        assert all(sum(row)==(4*m-1)//3 for mat in (D,zip(*D)) for row in mat)
        count['patterns'] += 1
        for diag in product(*(local[D[i][i]] for i in V)):
            pool = {(i,j):choices(D[i][j],D[j][i],1|neg[diag[i]|diag[j]])
                    for i,j in PAIRS}
            if not all(pool.values()):
                continue
            # Order edges to close triangles early. Each new orbit can be
            # translated to put zero in one incident nonempty step set.
            C = [[0]*4 for _ in V]
            for i in V:
                C[i][i] = diag[i]
            order, seen = [], set()
            while len(order)<6:
                avail = [e for e in PAIRS if e not in order and
                         (not seen or seen.intersection(e))]
                i,j = min(avail,key=lambda e:(-len(seen.intersection(e)),len(pool[e])))
                if not {i,j}<=seen and D[i][j]+D[j][i]:
                    pool[i,j] = [(x,y) for x,y in pool[i,j] if (x or y)&1]
                order.append((i,j))
                seen.update([i,j])
            def visit(t):
                if t==6:
                    count['lifts'] += 1
                    if any( (C[i][j]|neg[C[j][i]]|(1 if i==j else 0)|
                            neg[sums[C[j][0]][C[0][i]]|sums[C[j][1]][C[1][i]]|
                                sums[C[j][2]][C[2][i]]|sums[C[j][3]][C[3][i]]])
                            != (1<<m)-1 for i in V for j in V):
                        return
                    count['saturated'] += 1
                    A = np.array([[int(C[i//m][j//m]>>((i^j)%m if klein else (j-i)%m)&1)
                                   for j in range(4*m)] for i in range(4*m)],int)
                    assert free(A,3) and saturated(A,3)
                    if prime(A):
                        count['prime'] += 1
                        assert classify(A,3), C
                    return
                i,j = order[t]
                outside = [k for k in V if k!=i and k!=j]
                a,b = (neg[sums[C[v][outside[0]]][C[outside[0]][u]]|
                           sums[C[v][outside[1]]][C[outside[1]][u]]] for u,v in ((i,j),(j,i)))
                for x,y in pool[i,j]:
                    if x&a or y&b:
                        continue
                    C[i][j],C[j][i] = x,y
                    visit(t+1)
                C[i][j]=C[j][i]=0
            visit(0)
    print('four orbits', m, 'Klein' if klein else 'cyclic',dict(count),flush=True)


def graph10():
    return masks([30,44,96,100,46,192,384,769,515,7])


def binary25():
    sizes = [1,1,1,1,1,4,4,1,1,10]
    A=lex(graph10(),[interval(b) if i in (5,6) else np.zeros((b,b),int)
                     for i,b in enumerate(sizes)])
    cells = [np.flatnonzero(np.repeat(range(10),sizes)==i) for i in range(10)]
    for a,b,t in [(3,6,1),(4,5,1),(7,9,6)]:
        A[np.ix_(cells[a],cells[b][t:])] = 0
    v = [282732,464163,1205007,203505,16026]+[104928]*4+[290391]*4
    v = np.array(v+[681477,914280]+[93129]*10,object)
    assert (v+3*A@v==3*1982945).all() and free(A,3)
    return A,v


def relay_flow(A,u,d):
    # Integer flow in units 1/(3d^2), with 3d L_ij p_j = rows[i,j].
    n=len(A)
    rows = (eye(n)+3*A)*u
    for i in range(n):
        spare = sum(rows[i])-d
        for j in reversed(range(n)):
            c = min(spare,rows[i,j])
            rows[i,j]-=c
            spare-=c
        assert not spare and min(rows[i])>=0 and sum(rows[i])==d
    f = rows*u[:,None]
    beta = u*(3*sum(u)-2*d)-f.sum(0)
    R=np.zeros((n+2,n+2),object)
    R[:n,:n]=f
    R[n,:n]=np.maximum(-beta,0)
    R[:n,n+1]=np.maximum(beta,0)
    debt=sum(R[n])
    while sum(R[n]):
        path={n:None}
        stack=[n]
        while stack and n+1 not in path:
            i=stack.pop()
            for j,c in enumerate(R[i]):
                if c>0 and j not in path:
                    path[j]=i
                    stack.append(j)
        assert n+1 in path, (list(path),u,d)
        arc=[]
        j=n+1
        while j!=n:
            i=path[j]
            arc.append((i,j))
            j=i
        t=min(R[i,j] for i,j in arc)
        for i,j in arc:
            R[i,j]-=t
            R[j,i]+=t
    return int(sum(beta<0)),debt,maskrows((rows>0).astype(int)-np.diag(np.diag(rows>0)).astype(int))


def relay():
    rng=Random(341)
    A=graph10()
    V=np.array([135,351,414,21,69,348,414,370,392,360],object)
    B25,U=binary25()
    for mask in range(1,1024):
        J=list(bits(mask))
        B=eye(len(J))+3*A[np.ix_(J,J)]
        for T in (B,B.T):
            z=pack(T)
            assert z is not None and sum(z)>0 and min(z)>=0 and max(T@z)<=sum(z)
    assert free(A,3)
    # Hold an outer gadget fixed, insert gadgets or competing copies
    # inside selected cells, including the finite downstream recipient.
    stats=Counter()
    def check(base,v,sub):
        blocks=[sub.get(i,(interval(1),np.array([1],object))) for i in range(len(v))]
        C=lex(base,[b for b,_ in blocks])
        assert free(C,3)
        n=len(C)
        l=lcm(*(sum(w) for b,w in blocks))
        u=np.hstack([w*(l//sum(w))*v[i] for i,(b,w) in enumerate(blocks)])
        B=eye(n)+3*C
        rows=maskrows(C)
        first=np.cumsum([0]+[len(b) for b,_ in blocks]).tolist()
        for rep in range(6):
            z=u.copy()
            if rep:
                for _ in range(rep):
                    i=rng.randrange(n)
                    z[i]+=z[i]*rng.randrange(-80,81)//1000
            d=min(B@z)
            assert d>0 and sum(z)>=d
            num,debt,support=relay_flow(C,z,d)
            stats['realizations']+=1
            stats['multiple debtors']+=num>=2
            # For each cut, make the incoming and internal rates as
            # adverse as possible, independently at every source row.
            def cut(mask):
                J=list(bits(mask))
                if not J:
                    return 0
                vals=np.minimum(d,B[:,J]@z[J])
                a=(3*sum(z)-d)*sum(z[J])-z@vals-z[J]@vals[J]
                assert a>=0,(mask,z,d,a)
                local=all(not (r:=rows[i]&mask) or
                          any(not (r&rows[j]) for j in bits(r)) for i in J)
                stats['local template' if local else 'nonlocal template']+=1
                actual=all(not (r:=support[i]&mask) or
                           any(not (r&support[j]) for j in bits(r)) for i in J)
                stats['local realized' if actual else 'nonlocal realized']+=1
                return a
            # All quotient cuts of the ten-label gadget in every lift.
            if len(v)==10:
                for k in range(1,1024):
                    cut(sum((1<<first[i+1])-(1<<first[i]) for i in bits(k)))
            for t in range(6):
                mask=(1<<n)-1 if t==0 else rng.getrandbits(n) or 1
                val=cut(mask)
                order=list(range(n))
                for _ in range(2):
                    rng.shuffle(order)
                    for j in order:
                        new=mask^(1<<j)
                        if new:
                            c=cut(new)
                            if c<val:
                                val,mask=c,new
    single=(A,V)
    cycle=(interval(4),np.ones(4,object))
    copies=(np.zeros((3,3),int),np.array([2,3,5],object))
    for sub in ({},{0:copies},{2:single},{6:single},{0:copies,2:cycle,6:single},
                {0:single,2:single,6:single},{0:copies,2:single,6:(B25,U)}):
        check(A,V,sub)
    for sub in ({},{0:copies,10:single},{0:single,2:cycle,10:single}):
        check(B25,U,sub)
    assert stats['multiple debtors'] and stats['nonlocal template']
    print('relay',dict(stats),flush=True)


def competition():
    A,v=binary25()
    d=3*1982945
    # All debt can use the same downstream edge, even if 0 is split.
    margins=3*sum(v)-2*d-(eye(len(v))+3*A.T)@v
    assert min(margins[1:])>0 and margins[0]<0
    assert A[0,2] and A[2,10]
    assert -v[0]*margins[0]<min(3*v[0]*v[2],3*v[2]*v[10],v[10]*margins[10])
    assert v[0]*(margins[0]+3*(v[3]+v[4]))+v[1]*margins[1]+v[2]*margins[2]<0
    for j in (1,3,7):
        m=3*j+1
        for both in (False,True):
            cells=[interval(m,j) if i==0 or (i==2 and both) else interval(1)
                   for i in range(25)]
            C=lex(A,cells)
            u=np.hstack([np.full(len(R),v[i]*(m//len(R)),object) for i,R in enumerate(cells)])
            assert free(C,3) and (u+3*C@u==d*m).all()
            num,_,supp=relay_flow(C,u,d*m)
            assert num==m
            if both:
                assert all(supp[r]&supp[0] for r in bits(supp[0]))
    print('shared edge and sinkless debtor lifts passed',flush=True)


def stress_pair(A,q,I,O):
    n,h,k=len(A),q-2,q-1
    U,l=inv(eye(n)+q*A)
    U=U*Q(1,l)
    nu=U.sum(1)
    assert (nu==U.sum(0)).all() and sum(nu)==1
    ans=[]
    for M,V,J,T in ((A,U,I,O),(A.T,U.T,O,I)):
        a,b=q*sum(nu[J])-1,q*sum(nu[T])-1
        u=q*V[:,J].sum(1)
        L,c=max(u/nu),q*sum(u[T])
        z=L*nu-u
        G=[i for i in range(n) if z[i]>0]
        w=c-1-a-b*L
        ell=L-1-a
        root=1+a+w
        t=w/len(G)
        E0=-2*k*a*ell+2*(k+h*a)*w+h*w*w
        def at(rho,t):
            return (h*(sum(max(0,z[i]-t-q*rho*(i in J))**2 for i in G)
                   +max(0,root-t)**2-(L-t)**2)
                   +q*(z@gap(M)@z+2*(1+rho)*sum(z[i] for i in G if i not in J+T)))
        if not (0<w<=ell):
            return []
        val=at(0,t)
        assert at(0,0)==E0
        assert val==E0-h*w*t-h*sum(max(0,t-z[i])**2 for i in G)
        if val<0:
            return []
        R19=[]
        for i in range(n):
            E=(q*q*int(sum(M[:,i]))-1)*nu[i]**2+max(0,q*nu[i]*(i in T)-b)**2
            C=(b+k*a)/h+q*nu[i]*(q*int(sum(M[J,i]))-(i in J)+Q(i not in J+T,h))
            R19.append(q*q*(len(J)-(i in J))*E-max(0,C)**2)
        m=len(G)
        r=sum(i in J for i in G)
        D=q*sum(z[i] for i in G if i not in J+T)-h*q*sum(z[J])
        assert D==w-k*(1+a+a*L)+k*q*sum(u[J])
        trial=[(0,t),(0,0)]
        if 0<r<m:
            t1=(w+D/(h*q))/(m-r)
            rho=-(D+h*q*r*t1)/(h*q*q*r)
            trial.append((max(-1,rho),min(L,t1)))
        for t0 in (0,t):
            if r:
                trial.append((max(-1,-(D+h*q*r*t0)/(h*q*q*r)),t0))
        best=min((at(y,x),y,x) for y,x in trial)
        ans.append((a,b,c,L,len(G)+1,w,val,min(R19),best))
    return ans


def deletions():
    A=interval(13,4)
    I,O=[1,2,5,7,10],[0,3,4,9,11]
    f,r=stress_pair(A,3,I,O)
    assert A[0,1] and min(f[6],r[6],f[7],r[7])>0
    assert f[-1]==(-Q(423638521632,220581026575),Q(380089,1242605),-Q(23526,248521))
    assert (f[6],r[6])==(Q(4075769553,5041852036),Q(4754336685,387834772))
    assert f[7]==r[7]==Q(63,13)
    n=len(A)
    R=np.zeros((n+1,n+1),int)
    R[:n,:n],R[I,-1],R[-1,O]=A,1,1
    assert not free(R,3)
    a,b,c=f[:3]
    U,l=inv(eye(n)+3*A)
    U=U*Q(1,l)
    nu=U.sum(1)
    u,up=3*U[:,I].sum(1),3*U[O,:].sum(0)
    H=np.zeros((n+1,n+1),object)
    H[:n,:n]=U-np.outer(u,nu)/a-np.outer(nu,up)/b+(c-1)*np.outer(nu,nu)/(a*b)
    H[:n,n],H[n,:n]=nu/b,nu/a
    assert ((eye(n+1)+3*R-1)@H==eye(n+1)).all()
    assert (1+sum(H.flat))*a*b==c-1
    print('unseparated two-variable test',f,r,flush=True)


def hunt():
    # Include a forced common four-cycle as well as unbalanced edits
    # of near-tight intervals and nonuniform balanced substitutions.
    from dag_turn32_uhp_datg_lab import maximal_pairs, reach
    rng=np.random.default_rng(34002)
    stats=Counter()
    seen=set()
    for n in (10,13,16,19,22,25,28):
        d=(n-1)//3
        for t in range(96 if n<=16 else 36):
            A=tree(3,d,t%3)
            if t>=3 and t%4==3:
                A=interval(n)
                A[5,6]=0
                A[5,2]=1
                A[0:2,2:6]=1
                A[6:, :2]=0
                A[n-1,0]=1
            elif t>=3:
                loc=np.flatnonzero(A)
                A.flat[rng.choice(loc,size=1+t%(len(loc)//2),replace=False)]=0
            assert free(A,3)
            A=saturate(A,3,rng)
            if not reach(A,n-1).all() or A.tobytes() in seen:
                continue
            seen.add(A.tobytes())
            stats['strong saturated']+=1
            W0,b0=inv(eye(n)+3*A)
            if sum(W0.flat)==b0 and min(min(W0.sum(1)),min(W0.sum(0)))>0:
                stats['tight seeds']+=1
                assert (W0.sum(0)==W0.sum(1)).all()
                if prime(A):
                    assert classify(A,3)
            if t>=3 and t%4==3:
                assert A[0,1] and A[:2,2:6].all()
                stats['forced cycle seeds']+=1
            if n<=16:
                w=int(rng.integers(n)) if t%4!=3 else int(rng.integers(6,n))
                C=np.delete(np.delete(A,w,0),w,1)
                Z,l=inv(eye(n-1)+3*C)
                p,lam=Z.sum(1),Z.sum(0)
                for O,I in maximal_pairs(C,3):
                    stats['attachments']+=1
                    s=l-9*Z[np.ix_(O,I)].sum()
                    x,y=l-3*sum(p[O]),l-3*sum(lam[I])
                    assert s
                    if (l-sum(p))*s != x*y or min(x*s,y*s)<=0:
                        continue
                    D=np.zeros((n,n),int)
                    D[:-1,:-1],D[I,-1],D[-1,O]=C,1,1
                    assert free(D,3)
                    W,b=inv(eye(n)+3*D)
                    assert sum(W.sum(1))==b
                    if min(min(W.sum(0)),min(W.sum(1)))>0 and saturated(D,3) and reach(D,n-1).all():
                        stats['positive tight']+=1
                        assert (W.sum(0)==W.sum(1)).all()
                        if min(W.sum(1))!=max(W.sum(1)):
                            stats['irregular tight']+=1
                        if prime(D):
                            assert classify(D,3)
            for R in (A,A.T):
                F=gap(R).astype(object)
                D=F+3*(R.T@R)
                if not is_pd(D)[0]:
                    continue
                stats['D positive']+=1
                Z,l=inv(D)
                v=R.sum(0).astype(object)
                a=Z@v
                S=(n-1)*l-3*v@a
                if S<0:
                    stats['negative S']+=1
                    pp,qq=pack(eye(n)+3*R),pack(eye(n)+3*R.T)
                    assert pp is not None and qq is not None
                    assert min(a)<=0, (maskrows(R),a,l,S)
                elif S>0:
                    stats['positive S']+=1
                    r0=l-3*R@a
                    rdiag=l-3*np.diag(R@Z@R.T)
                    if any((r0<0)&(rdiag>0)):
                        stats['row Schur sign']+=1
    assert stats['irregular tight'] and stats['forced cycle seeds']
    print('tight and signed hunt',dict(stats),flush=True)


def abelian():
    """One orbit. Extend subsets in increasing order, pruning forbidden sums."""
    st=Counter()
    for n,square in ((19,False),(22,False),(25,False),(25,True)):
        def add(i,j):
            if square:
                return 5*((i//5+j//5)%5)+(i+j)%5
            return (i+j)%n
        neg=[next(j for j in range(n) if add(i,j)==0) for i in range(n)]
        def visit(S,rest):
            if len(S)==(n-1)//3:
                A=np.zeros((n,n),int)
                for i in range(n):
                    A[i,[add(i,j) for j in S]]=1
                assert free(A,3)
                st['legal']+=1
                if saturated(A,3) and prime(A):
                    st['prime saturated']+=1
                    assert classify(A,3)
                return
            for j,x in enumerate(rest):
                if len(S)+len(rest)-j<(n-1)//3:
                    return
                V=S+[x]
                ban={neg[x],neg[add(x,x)]}
                ban.update(neg[add(x,y)] for y in S)
                ban.update(y for y in rest[j+1:] if neg[add(y,y)]==x)
                visit(V,[y for y in rest[j+1:] if y not in ban])
        visit([],[i for i in range(1,n) if neg[i]!=i])
    print('one-orbit hunt',dict(st),flush=True)


def algebra():
    # Synthetic stationary points exercise identities even when signs fail.
    # The short cycles below are algebra controls only, outside the girth class.
    cases=Counter()
    for q,A in [(3,graph10()),(3,interval(5)),(4,interval(7)),(3,interval(3)),(4,interval(4))]:
        n,h,k=len(A),q-2,q-1
        N,alpha=n-1,Q(k,h)
        I=eye(n)
        K=I+q*A-1
        F=gap(A).astype(object)
        U,l=inv(K)
        H=U*Q(1,l)
        M=I-Q(1,N)-alpha*(H+H.T)
        C=1-I
        game=np.block([[A-C,k*A],[k*A.T,A.T-C]])
        v=A.sum(0).astype(object)
        L=Q(q,h)*F+q*q*(A.T@A)
        assert (L-Q(q*q,N)*np.outer(v,v)==K.T@M@K).all()
        if is_pd(F+q*h*A.T@A)[0]:
            if is_pd(N*(F+q*h*A.T@A)-q*h*np.outer(v,v))[0] or n==q:
                def T(R):
                    W,l=inv((R.T@M@R)*h*N)
                    return -W*Q(h*N,l)
                a=np.arange(1,n+1,dtype=object)
                b=a[::-1].copy()
                u=T(K)@(K.T@(sum(a)*Q(1,N)-a)+alpha*(a+b))
                v1=T(K.T)@(K@(sum(b)*Q(1,N)-b)+alpha*(a+b))
                sol=np.hstack([k*v1-u,k*u-v1])*Q(1,q*h)
                assert (game@sol==np.hstack([a,b])*Q(1,q)).all()
                assert (game.T@np.hstack([v1,u])==np.hstack([k*a+b,a+k*b])*Q(1,q)).all()
                if n==q:
                    assert min(H.flat)>=0 and min(T(K).flat)>=0
                    cases['inverse game control']+=1
        for omit in ([],[0],[1]):
            active=np.ones(n,object)
            active[omit]=0
            D=F+q*h*A.T@(active[:,None]*A)
            from sympy import Matrix
            if Matrix(D.tolist()).det()==0:
                continue
            W,d=inv(D)
            x=(W@(A.T@active))*Q(h,d)
            y=(1-q*A@x)*active
            s=y-1+q*A@x
            Y=sum(y)
            delta=1-Y
            X=sum(x)
            U0=sum(s)
            assert (F@x==h*A.T@y).all() and s@y==0
            f=K@x
            fm,fp=np.maximum(-f,0),np.maximum(f,0)
            def cost(g):
                return sum(H@g)+sum(g)*Q(1,N)
            assert cost(f)==1+(delta+U0)*Q(1,N)
            assert f@M@f==s@s-delta-(delta+U0)**2*Q(1,N)
            for d0 in (fm,-fp):
                g=f+d0
                diff=d0@M@d0-2*delta*cost(d0)-delta-delta**2*Q(1,N)
                assert diff==g@M@g-2*g@((I-H.T-Q(1,N))@s)+s@s-U0**2*Q(1,N)
            assert sum(j@M@j-2*delta*cost(j)-delta-delta**2*Q(1,N) for j in (fm,-fp))==(
                2*fm@M@fp+s@s-delta-(delta**2+U0**2)*Q(1,N))
            u=x+h*y
            b=q*X-1
            rev=b-q*A.T@u
            assert (rev==q*x-y+s).all()
            assert rev@rev+Q(q,h)*(u@F@u)-b*b==s@s-delta*(1+q*h*Y)
            ell=s+delta
            assert (game@np.hstack([y,(q*x-y)*Q(1,k)])==np.hstack([ell,-ell*Q(1,k)])).all()
            if min(A.sum(1))==max(A.sum(1)):
                r=int(A.sum(1)[0])
                c=v-r
                Z=sum(u)
                Lr=Q(q,h)*F+q*q*A@A.T
                assert q*r*Z==N*b-delta-U0
                assert ((q*r*Z)**2-(N+delta)*(u@Lr@u)==
                        q*Z*delta*(q*(c@x)-U0)+U0*(b*delta+delta+U0)-(N+delta)*(s@s))
                g=N-2*r
                Delta=(N-q*r)*(N+h*r)
                T0=g+q*h*r*r
                assert q*(N-r)*(c@x)==Delta+T0*delta+g*U0
                assert ((q*r*Z)**2-(N+delta)*(u@Lr@u)==U0**2-(N+delta)*(s@s)+
                        delta*(q*Z*(Delta+T0*delta)+q*U0*(c@x))/(N-r))
                cases['outregular']+=1
            cases['stationary']+=1
            cases['nonzero slack']+=int(any(s))
    assert cases['nonzero slack'] and cases['inverse game control']
    print('algebra',dict(cases),flush=True)


def curvature():
    # Directional curvature identities, including nonzero imbalance on
    # deliberately short-cycle controls. No sign assumption on their W.
    for q in (3,4):
        n=2*q+1
        A=interval(n,2)
        A[0,1],A[0,4]=0,1
        assert not free(A,q)
        for R in (A,A.T):
            I=eye(n)
            B=I+q*R
            U,l=inv(B)
            U=U*Q(1,l)
            p,lam=U.sum(1),U.sum(0)
            assert min(p)>0 and min(lam)>0 and sum(p)==1
            g=B.T@p-1
            z=p*g
            E=z@g
            assert E>0 and not sum(z)
            Z=U-np.outer(p,lam)
            v=R.sum(0).astype(object)
            D=Q(q,q-2)*gap(R).astype(object)+q*q*R.T@R-Q(q*q,n-1)*np.outer(v,v)
            W=Z.T@D@Z
            d=(I-Q(1,n))@B@z
            assert (Z@d==z).all() and (p-lam)@d==E and d@W@d==z@D@z
            for i in range(n):
                w=z-g[i]*p
                assert w[i]==0 and w@D@w==z@D@z+2*Q(q-1,q-2)*g[i]*E
            if (R.sum(1)==2).all():
                c=v-2
                assert (z==Q(q,n*n)*c).all()
    print('directional curvature identities passed',flush=True)


def cycles():
    # Independent checks of the resolvent, column approximation and
    # exact group-difference formula including its mean term.
    rng=Random(342)
    for d in (1,2,3,4,5,8,13):
        n=3*d+1
        A=interval(n,d)
        I=eye(n)
        S=np.roll(I,d,axis=1)
        U,l=inv(I+3*A)
        U=U*Q(1,l)
        W,l=inv(S+2*I)
        W=W*Q(1,l)
        osc=lambda v:max(v)-min(v)
        assert osc(U[:,0])<=Q(17,15) and osc((U-I)[:,0])<=Q(23,15)
        for R,b in ((3*W-Q(3,2)*I,Q(2,5)),(2*I-S-3*W,Q(3,4)),(I-S-3*W,Q(1,4))):
            if b==Q(2,5):
                assert max(R.flat)<=b
            else:
                assert sum(max(0,t) for t in R[0])<=b
        t,V,W0=[np.array([rng.randrange(-6,8) for j in range(n)],object)
                for _ in range(3)]
        p=U@(1-3*A@t-3*V-3*W0)
        assert ((S-I)@p+3*W0==3*W@t+3*(2*I-S-3*W)@W0+3*(I-S-3*W)@V+
                Q(-sum(t)+3*sum(V+W0),n)).all()
        if d<=5:
            cols=maskrows(A.T)
            full=(1<<n)-1
            for U0 in range(1,1<<n):
                k=U0.bit_count()
                if k>d or U0&((U0<<d)|(U0>>(n-d))):
                    continue
                forbidden=U0
                for _ in range(d):
                    forbidden|=(forbidden>>1)|((forbidden&1)<<(n-1))
                gaps=forbidden.bit_count()-k
                assert min((u^U0).bit_count() for u in cols)<=2*(gaps-k)
    assert 11**2 < 4*23*3  # 30 times terminal-free debt bound minus one
    print('cycle resolvent and subset tests passed',flush=True)


if __name__=='__main__':
    relay()
    competition()
    cycles()
    for m,klein in ((4,False),(4,True),(7,False)):
        orbits(m,klein)
    abelian()
    hunt()
    algebra()
    curvature()
    deletions()
    print('Turn 34 exact replay passed')

