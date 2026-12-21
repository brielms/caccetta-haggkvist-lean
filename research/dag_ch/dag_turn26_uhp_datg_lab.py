"""Turn 26. Offline integer/rational verification. No files written.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn26_uhp_datg_lab.py
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm
import numpy as np
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
from dag_controls import controls, lex, interval, circulant, masks
import dag_turn14_trackA_lab as t14
import dag_turn17_trackA_lab as t17
import dag_turn19_uhp_datg_lab as t19
import dag_turn22_uhp_datg_lab as t22
import dag_turn24_uhp_datg_lab as t24
from dag_turn14_trackA_lab import free, prime, saturated, saturate, gap, is_pd, reach


def eye(n):
    return np.eye(n, dtype=object)


def inv(M):
    """Integer numerator and positive denominator, with product certificate."""
    T = DomainMatrix.from_list(M.tolist(), ZZ)
    W, d = T.inv_den()
    Z = np.array([[int(t) for t in r] for r in W.to_list()], object)
    d = int(d)
    if d < 0:
        Z, d = -Z, -d
    assert d > 0 and np.array_equal(M @ Z, d*eye(len(M)))
    return Z, d


def order_six():
    """Direct repayment on all continuous triangle-free systems of order six."""
    from itertools import combinations, permutations, product
    from math import gcd
    from collections import Counter
    n = 6
    V = range(n)
    FULL = (1 << n) - 1

    def bits(mask):
        return [i for i in V if mask >> i & 1]

    def templates():
        # Fix a shortest cycle, enumerate all pairs outside that cycle.
        seen = set()
        for k in range(4, 7):
            pairs = [(i, j) for i, j in combinations(V, 2) if j >= k]
            for states in product(range(3), repeat=len(pairs)):
                A = [1 << ((i+1) % k) for i in range(k)] + [0]*(n-k)
                for (i, j), s in zip(pairs, states):
                    if s == 1:
                        A[i] |= 1 << j
                    elif s == 2:
                        A[j] |= 1 << i
                if tuple(A) in seen:
                    continue
                for i in V:
                    back = sum(1 << j for j in V if A[j] >> i & 1)
                    miss = FULL ^ (1 << i) ^ back ^ A[i]
                    two = 0
                    for j in bits(A[i]):
                        two |= A[j]
                    if two & back or miss & ~two:
                        break
                    reach = A[i] | two
                    for _ in range(n-2):
                        for j in bits(reach):
                            reach |= A[j]
                    if reach != FULL:
                        break
                else:
                    for pi in permutations(V):
                        B = [0]*n
                        for i in V:
                            B[pi[i]] = sum(1 << pi[j] for j in bits(A[i]))
                        seen.add(tuple(B))
                    yield tuple(A)

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    def mix(a, b, x, y):
        u = tuple(x*t+y*v for t, v in zip(a, b))
        d = gcd(*u)
        return tuple(e//d for e in u)

    def clip(rays, norm):
        # Exact double description. Two rays are adjacent iff no third ray
        # contains all their common tight constraints among its own tight ones.
        vals = [dot(a, norm) for a, _ in rays]
        if min(vals) >= 0:
            return rays
        # A fresh incidence bit for the halfspace, including in lower dimension.
        bit = 1 << max(m.bit_length() for _, m in rays)
        out = [(a, m | (bit if t == 0 else 0)) for (a, m), t in zip(rays, vals) if t >= 0]
        for i, t in enumerate(vals):
            if t <= 0:
                continue
            a, ma = rays[i]
            for j, s in enumerate(vals):
                if s >= 0:
                    continue
                b, mb = rays[j]
                common = ma & mb
                if any((mc & common) == common for k, (_, mc) in enumerate(rays) if k not in (i, j)):
                    continue
                out.append((mix(a, b, -s, t), common | bit))
        return out

    orth = [(tuple(int(i == j) for i in range(n+1)), (1 << (n+1))-1-(1 << j)) for j in range(n+1)]
    summary = {}
    polarized = []
    for A in templates():
        C = [[3*((A[i] >> j) & 1)+int(i == j) for j in V] for i in V]
        R = [[3-C[i][j] for i in V]+[-6] for j in V]
        cone = orth
        for row in C:
            cone = clip(cone, row+[-3])
        counts = Counter()
        cases = []
        for X in range(1, FULL+1):
            rays = cone
            succ = 0
            for i in bits(X):
                rays = clip(rays, [-t for t in R[i]])
                succ |= A[i]
                if not rays:
                    break
            if not rays or any(all(dot(a, R[i]) == 0 for a, _ in rays) for i in bits(X)):
                continue
            counts[len(bits(X))] += 1
            Y = succ & ~X
            while True:
                cases.append((X, Y, rays))
                if not Y:
                    break
                Y = (Y-1) & succ & ~X
        stats = Counter()

        def verify(X, Y, rays):
            # XX ranges through subsets Y' of the putative recipient set Y.
            # The scaled payoff lower bound is w dot row(w,tau). Each linear
            # branch chosen below is valid on the entire current cone.
            H = bits(Y)
            B = bits(X)
            g = [a for a, _ in rays]
            cand = []
            extra = {i: [0]*len(g) for i in V}
            for i in B:
                u = tuple(-C[i][j]*((X|Y) >> j & 1) for j in V)+(3,)
                vals = [dot(a, u) for a in g]
                if min(vals) < 0 < max(vals):
                    cand.append(u)
                if min(vals) >= 0:
                    extra[i] = vals
            XX = Y
            while True:
                J = X|XX
                Z = bits(J)
                Cj = []
                for i in V:
                    u = tuple(C[i][j]*(J >> j & 1) for j in V)+(-3,)
                    vals = [dot(a, u) for a in g]
                    if min(vals) < 0 < max(vals):
                        cand.append(u)
                    use_total = min(vals) >= 0
                    Cj.append([3*a[n] + (0 if use_total else v) for v, a in zip(vals, g)])
                row = [[(3*(sum(a[:n])-2*a[n]) if i in Z else 0)-Cj[i][k]+extra[i][k]
                        for i in V] for k, a in enumerate(g)]
                if all(dot(a[:n], row[ib])+dot(b[:n], row[ia]) >= 0
                       for ia, a in enumerate(g) for ib, b in enumerate(g[:ia+1])):
                    stats["leaves"] += 1
                    stats["pairs"] += len(g)*(len(g)+1)//2
                    return
                if not XX:
                    break
                XX = (XX-1) & Y
            if not cand:
                probes = [R[i] for i in H]
                probes += [[int(k == i)-int(k == j) for k in range(n+1)]
                           for i, j in combinations(V, 2)]
                probes += [[4*int(k == i) for k in V]+[-3] for i in V]
                for u in probes:
                    signs = [dot(a, u) for a in g]
                    if min(signs) < 0 < max(signs):
                        cand.append(u)
                        break
            assert cand, (A, X, Y)
            u = cand[0]
            verify(X, Y, clip(rays, u))
            verify(X, Y, clip(rays, [-t for t in u]))

        for X, Y, rays in cases:
            verify(X, Y, rays)
        assert max(counts) <= 3
        summary[A] = len(cone), tuple(counts[i] for i in (1, 2, 3)), len(cases), stats["leaves"]
        polarized.append(stats["pairs"])
        print("order6", A, summary[A], "polarized pairs", stats["pairs"], flush=True)
    assert polarized==[4058,1016,4954,3400,7200] and sum(polarized)==20628
    assert summary == {
        (2,52,56,1,40,8): (19, (6,5,2), 54, 54),
        (34,52,56,1,8,16): (16, (5,2,0), 26, 26),
        (34,52,24,1,8,20): (21, (6,5,0), 50, 68),
        (34,20,24,33,8,2): (20, (6,3,0), 28, 28),
        (34,4,40,1,10,16): (24, (3,3,1), 26, 26),
    }



def badrows(A):
    return int(np.count_nonzero((A.sum(1)>0)&((A*(A@A.T==0)).sum(1)==0)))


def centered(A,q):
    """Optimize out the threshold, then restrict to nonconstant contrasts.
    All matrices below have integral scale. The projected test also runs
    in reverse as a consistency check on its singular values."""
    n=len(A)
    m=q*(q-2)
    I=np.eye(n,dtype=int)
    J=np.vstack((I[:-1,:-1],-np.ones(n-1,dtype=int)))
    C=(m*A-I)@J
    H=m*J.T@(gap(A)+m*(A.T@A))@J
    assert np.array_equal(H,C.T@C-(m+1)*(J.T@J))
    d=C.sum(0)
    assert np.array_equal(d,m*A.sum(0)@J)
    if not is_pd(H)[0]: return 'center'
    X=n*H-np.outer(d,d)
    P=n*I-1
    assert np.array_equal(X,C.T@P@C-n*(m+1)*(J.T@J))
    pd=is_pd(X)[0]
    D=(m*A.T-I)@J
    assert pd==is_pd(D.T@P@D-n*(m+1)*(J.T@J))[0]
    if not pd: return 'project'
    assert is_pd((A@J).T@P@(A@J)*(q*q)-n*(J.T@J))[0]
    return 'passes' if is_pd((n-1)*H-np.outer(d,d))[0] else 'optimize'


def face_search(A, q, Z, den, R, a, S):
    """R, a, S are numerators over den. Enumerate PD principal sets."""
    n=len(A)
    r=R.sum(1)
    assert np.array_equal(r, den-q*A@a) and sum(r)-den==S
    pos=[i for i in range(n) if R[i,i]>0]
    neg=[i for i in pos if r[i]<0]
    if S<0 and min(a)>0:
        return 'witness',0
    if not neg:
        return 'row',0
    count=0
    def descend(J, candidates, W, d):
        nonlocal count
        if J:
            count+=1
            assert np.array_equal(R[np.ix_(J,J)]@W,d*eye(len(J)))
            u=-W@r[J]
            if min(u)>0 and d*S+r[J]@u<0:
                y=d*r+R[:,J]@u
                if min(y)>=0:
                    x=d*a+(q-2)*Z@A[J].T@u
                    if min(x)>0:
                        b=den*d
                        assert np.array_equal(y,np.maximum(b-q*A@x,0))
                        assert (q-2)*(y@y-b*b)+q*(x@gap(A)@x)<0
                        return 'witness'
        for l,i in enumerate(candidates):
            if not J and r[i]>=0: break
            u=W@R[J,i]
            e=d*R[i,i]-R[i,J]@u
            if e<=0: continue
            W2=np.empty((len(J)+1,)*2,object)
            D=e*W+np.outer(u,u)
            assert not (D%d).any()
            W2[:-1,:-1]=D//d
            W2[-1,:-1]=W2[:-1,-1]=-u
            W2[-1,-1]=d
            out=descend(J+[i],candidates[l+1:],W2,e)
            if out: return out
    outcome=descend([],neg+[i for i in pos if r[i]>=0],eye(0),1)
    return outcome or 'faces',count


def spectrum(A,q):
    n=len(A)
    h=q-2
    m=q*h
    H=gap(A)+m*(A.T@A)
    I=np.eye(n,dtype=int)
    C=m*A-I
    assert np.array_equal(C.T@C+m-(m+1)*I,m*H)
    assert free(A,q)
    D=I.copy()
    for _ in range(q):
        D=D@A
        assert D.trace()==0
    pd,piv=is_pd(H)
    if not pd:
        J=np.vstack((I[:-1,:-1],-np.ones(n-1,dtype=int)))
        return ('full' if is_pd(J.T@H@J)[0] else 'center'),'-',0
    if np.all(A.sum(0)==A.sum(0)[0]) and (A.sum(1)==A.sum(0)[0]).all():
        k=int(A.sum(0)[0])
        g=n-1-2*k
        assert g+m*k*k>0 and (H.sum(1)==g+m*k*k).all()
        s=(n-1)*g-m*k*k
        assert s==(n-1-q*k)*(n-1+(q-2)*k)
        if s>=0: return 'zero' if not s else 'plus','row',0
    Z,den=inv(H)
    v=A.sum(0).astype(object)
    a=h*(Z@v)
    S=(n-1)*den-q*(v@a)
    if S<0:
        diag=h*S*Z.diagonal()+q*a*a
        if min(diag)<0: return 'minor','-',0
        if min(a)<=0: return 'sign','-',0
        assert (h*S*Z+q*np.outer(a,a)>=0).all()
    R=den*eye(n)-m*(A@Z@A.T)
    kind='minus' if S<0 else 'plus' if S else 'zero'
    new,steps=face_search(A,q,Z,den,R,a,S)
    assert new!='witness'
    return kind,new,steps


def fixtures():
    yield from controls()[5:]
    for name,A in t17.fixtures():
        yield name,3,A
    for name,A in t24.hard():
        yield name,3,A
    for q in (3,4,5):
        yield 'Paley43',q,t14.paley(q)
    for d in (1,2,6):
        yield 'C4[H%d]'%d,3,lex(interval(4),[interval(3*d+1,d)]*4)
    for r in (5,7):
        B=t22.block_graph([r-1,r,r,r,r-1],[0,0,0,1,1])
        yield 'nested%d'%(4*len(B)),3,lex(interval(4),[B]*4)


def samples():
    rng=np.random.default_rng(260903)
    seen=set()
    for q in (3,4,5):
        for n in range(10,41):
            ok=hard=0
            for _ in range(55):
                A=saturate(interval(n),q,rng)
                if A.tobytes() in seen or not prime(A): continue
                if ok>=8 and not badrows(A): continue
                seen.add(A.tobytes())
                assert reach(A,n-1).all() and free(A,q) and saturated(A,q)
                yield q,A
                ok+=1
                hard+=int(badrows(A)>0)
                if ok>=8 and (hard>=4 or ok>=12): break


def sweep():
    st=Counter()
    two=Counter()
    for name,q,A in fixtures():
        data=spectrum(A,q)
        cmp=centered(A,q)
        print('named',name,q,len(A),badrows(A),data,cmp,flush=True)
        two['named',cmp]+=1
        st[data[:2]]+=1
    print('fixtures',st,flush=True)
    assert st==Counter({('plus','row'):17, ('zero','row'):12,
                        ('center','-'):11, ('minor','-'):2})
    st=Counter()
    size=Counter()
    biggest=number=0
    survivors=[]
    for q,A in samples():
        b=badrows(A)
        old,new,k=spectrum(A,q)
        cmp=centered(A,q)
        assert (old=='center')==(cmp=='center')
        two[q,b>0,cmp]+=1
        biggest=max(biggest,k)
        number+=k
        st[q,b>0,old,new]+=1
        size[q,len(A)]+=1
        if b and new!='-':
            survivors.append((q,len(A),b,old,new,k))
    print('random',st,'PD faces',number,biggest,'counts',min(size.values()),len(size),flush=True)
    print('projected and optimized',two,flush=True)
    print("sample sizes",sum(size.values()),[(k,v) for k,v in size.items() if v!=8],flush=True)
    assert len(size)==93 and min(size.values())==8 and sum(size.values())==747
    assert (number,biggest,len(survivors))==(137,12,49)
    assert all(n<30 and old=='plus' for q,n,b,old,new,k in survivors)
    for q,target in [(3,(222,1,9,1,4,2)),(4,(179,3,16,0,3,15)),(5,(122,6,23,0,2,23))]:
        assert tuple(st[q,True,a,b] for a,b in [('center','-'),('full','-'),
            ('minor','-'),('sign','-'),('plus','row'),('plus','faces')])==target
    assert sum(v for k,v in st.items() if k[-1]=='row')==27
    assert sum(v for k,v in st.items() if k[-1]=='faces')==70
    print('sinkless survivors',len(survivors),Counter((q,n//10) for q,n,*_ in survivors),
          survivors[:12],flush=True)



def sets(A):
    return [set(map(int,np.flatnonzero(row))) for row in A]


def match_loss(O,I,F):
    ans=0
    for j,heads in enumerate(O):
        owner={}
        def augment(k,used):
            for y in sorted(O[k]&F[j]):
                if y in used: continue
                used.add(y)
                if y not in owner or augment(owner[y],used):
                    owner[y]=k
                    return True
            return False
        for k in sorted(heads,key=lambda k:(-len(I[j]&I[k]),k)):
            if not augment(k,set()): ans+=len(I[j]&I[k])
        assert len(set(owner.values()))==len(owner)
        assert all(y in F[j]&O[k] for y,k in owner.items())
    return ans


def returns(k0,U,E,W,O,t,counts,I):
    W0=W[k0]
    M=len(W0)
    D={y:(O[y]|set().union(*(O[z] for z in O[y]&U)))&U for y in E}
    assert all(not (O[y]&U) or len(D[y])>=t+1 for y in E)
    assert all(not any(y in O[k] for k in D[y]) for y in E)
    need={k:max(0,sum(k in D[y] for y in W0)-M+len(W[k])) for k in U}
    assert all(len(W[k]-W0)>=need[k] for k in U)
    omega=len(set().union(*W.values()))-M
    for p in ({k:1 for k in U},{k:1+len(I[k]) for k in U}):
        cap=sorted((sum(p[k] for k in U-D[y]-{k0}) for y in E-W0),reverse=True)
        assert sum(cap[:omega])>=sum(p[k]*need[k] for k in U)
    counts['sinkless']+=1
    counts['positive']+=int(sum(need.values())>0)
    counts['common']+=int(omega==0)


def arc(A,detail=False):
    n=len(A)
    O,I,F=map(sets,(A,A.T,gap(A)))
    dp=list(map(len,O))
    dm=list(map(len,I))
    N=sum(dp)
    r=min(dp)
    c=[x-r for x in dm]
    V=sum(x*x for x in c)
    var=sum(c[i]*(dp[i]+dm[i]) for i in range(n))
    G=sum(sum(len(F[j]&O[i]) for j in O[i]) for i in range(n))//2
    H=om=ga=Z=B=su=0
    prof=Counter()
    counts=Counter()
    for i,row in enumerate(O):
        for j in row:
            U=row&O[j]
            u=len(U)
            su+=u
            E=F[j]-I[i]
            W={k:O[k]-O[j] for k in U}
            Y=set().union(*W.values())
            assert Y<=E
            M=max(map(len,W.values()),default=0)
            w=len(O[j]-row)
            prof[w]+=1
            prof[M]-=1
            H+=w-M
            B+=r+u-dp[j]-w
            om+=len(Y)-M
            ga+=len(E)-len(Y)
            Z+=r+u-dp[j]-len(Y)
            assert r+u-dp[j]-len(E)==u-len(I[i]&I[j])+3*r+1-n+c[i]+c[j]
            if U:
                t=min(len(O[k]&U) for k in U)
                assert len(Y)-M>=u+r-dp[j]-M-t
                if detail and t:
                    k0=min(k for k in U if len(W[k])==M)
                    returns(k0,U,E,W,O,t,counts,I)
    assert H==sum(sum(v for a,v in prof.items() if a>=t) for t in range(1,n+1))
    assert Z==B+H-om and Z-ga==N*(3*r+1-n)+var
    assert 2*su==sum(d*(d-1) for d in dp)-2*G
    T=2*N+2*G+V
    Ttrue=N+var-B
    if max(dp)==r:
        assert T==Ttrue and T+om-H==N+V-Z
    loss=match_loss(O,I,F)
    assert Z<=loss-sum(dm[i]*(dp[i]-r) for i in range(n))
    return (N,r,H,T,om,ga,Z,Ttrue+om-H,loss),counts


def binary_square(t):
    m=2**t-1
    n=m*m
    C=circulant(m,[2**i for i in range(t)])
    assert free(C,3)
    D={(i,j) for i in range(m) for j in range(m) if C[0,i] or (i==0 and C[0,j])}
    assert {((2*i)%m,(2*j)%m) for i,j in D}==D
    r=len(D)
    def tr(X,d): return {((i+d[0])%m,(j+d[1])%m) for i,j in X}
    I={(-a%m,-b%m) for a,b in D}
    assert not D&I
    U={d:D&tr(D,d) for d in D}
    W={d:tr(D,d)-D for d in D}
    F=set(product(range(m),repeat=2))-D-I-{(0,0)}
    H=om=ga=Z=0
    for d in D:
        deltas=[((a-d[0])%m,(b-d[1])%m) for a,b in U[d]]
        M=max(len(W[k]) for k in deltas)
        Y=tr(set().union(*(W[k] for k in deltas)),d)
        E=tr(F,d)-I
        assert Y<=E
        H+=len(W[d])-M
        om+=len(Y)-M
        ga+=len(E)-len(Y)
        Z+=len(U[d])-len(Y)
    T=2*r+r*(r-1)-2*sum(map(len,U.values()))
    assert H<=0 and Z-ga==r*(3*r+1-n) and T+om-H==r-Z
    mI=np.eye(m,dtype=int)
    V=np.vstack((mI[:-1,:-1],-np.ones(m-1,dtype=int)))
    def contrast(B):
        T=3*B-mI
        return is_pd(V.T@(T.T@T-4*mI)@V)[0]
    pd=contrast(C) and contrast(t*mI+m*C)
    print('binary square',t,n,r,'H,T,omega,gamma,Z,slack',tuple(n*x for x in
          (H,T,om,ga,Z,r-Z)),'spectral',('plus row' if pd else 'center'),flush=True)
    if t==4:
        z,_=arc(lex(C,[C]*m))
        assert z[2:8]==tuple(n*x for x in (H,T,om,ga,Z,r-Z))


def arc_tests():
    total=Counter()
    for name,q,A in fixtures():
        if q!=3: continue
        z,cnt=arc(A,True)
        print('arc',name,z,dict(cnt),flush=True)
        if name.startswith('C4[H'): assert z[-1]==0 and z[6]==0
        if name in ('nested92','nested132'): assert z[-2]==z[0]-4
    for q,A in samples():
        if q!=3: continue
        z,cnt=arc(A,True)
        cat=badrows(A)>0
        total[cat,'trials']+=1
        for key,val in zip(('N','r','H','T','omega','gamma','Z','slack','loss'),z):
            total[cat,key]+=val
        total[cat,'raw']+=int(z[3]+z[4]>z[2])
        total[cat,'corrected']+=int(z[7]>0)
        for k,v in cnt.items(): total[cat,k]+=v
    print('arc random',total,flush=True)
    for t in (4,5,6): binary_square(t)



def prime_kill():
    A=dict((name,A) for name,q,A in fixtures())['nested92']
    n=len(A)
    O=sets(A)
    order=[a+23*b for a in range(23) for b in range(4)]
    pi=dict(zip(order,order[1:]+order[:1]))
    assert len(pi)==n and all(pi[i] in O[i] for i in pi)
    r=28
    assert (A.sum(1)==r).all()
    var=int(((A.sum(0)-r)**2).sum())
    # coefficients highest power first, Z' - variance' - N'
    coeff=[-var,-n*r,n]
    for i,Oi in enumerate(O):
        for j in Oi:
            U=Oi&O[j]
            assert U
            B=set().union(*(O[k] for k in U))
            b=len(U)-len(B-O[j])
            loss=int(pi[i] in U)+int(pi[j] in U)+int(pi[j] in B)
            hit=int(pi[i]==j)
            coeff[0]+=b
            coeff[1]-=loss+hit*b
            coeff[2]+=hit*loss
    def polynomial(t):
        a,b,c=coeff
        return t*((a*t+b)*t+c)
    print('prime polynomial',coeff,polynomial(1633),polynomial(1634),flush=True)
    assert coeff==[4,-6536,184] and var==72
    assert polynomial(1633)<0<polynomial(1634)==300656
    # Direct check at a small parameter, all arc types including holes.
    t=4
    L=np.kron(A,np.ones((t,t),dtype=int))
    for i in pi:
        for a in range(t): L[i*t+a,pi[i]*t+a]=0
    assert free(L,3) and badrows(L)==len(L) and reach(L,12).all()
    # Independent module-closure check on a representative of each
    # color-pair orbit. It suffices to check the least module per pair.
    rows=[int.from_bytes(np.packbits(row,bitorder='little'),'little') for B in (L,L.T) for row in B]
    m=len(L)
    allbits=(1<<m)-1
    for i in range(0,m,t):
        for j in range(i+1,m):
            if j%t>1: continue
            known=1<<i
            todo=1<<j
            while todo and known!=allbits:
                bit=todo&-todo
                k=bit.bit_length()-1
                known|=bit
                todo=(todo|(rows[i]^rows[k])|(rows[m+i]^rows[m+k]))&~known
            assert known==allbits
    rows=rows[:m]
    z=0
    for i in range(0,m,t):
        for j in np.flatnonzero(L[i]):
            u=rows[i]&rows[j]
            y=0
            for k in t22.bits(u): y|=rows[k]
            z+=t*(u.bit_count()-(y&~rows[j]).bit_count())
    assert z-int(((L.sum(0)-(r*t-1))**2).sum())-int(L.sum())==polynomial(t)
    assert 4*644==2576 and 4*645>2576



def crossing():
    """Favor a cycle j -> z -> k -> y -> j inside an out-neighborhood.
    Maximize K by retaining all of T_i except the forced exterior overlap."""
    rng=np.random.default_rng(260935)
    stats=Counter()
    record={}
    best={}
    def trial(A):
        n=len(A)
        assert free(A,3)
        B=eye(n)+3*A
        Z,b=inv(B)
        p=Z.sum(1)
        if min(p)<=0: return
        left=Z.sum(0)
        tag='+' if min(left)>0 else '-'
        assert 0 not in left and (B@p==b).all() and (B.T@left==b).all()
        stats[tag,'law']+=1
        O=sets(A)
        F=sets(gap(A))
        g=gap(A)@p
        debt=g-A@p
        if min(debt)<0: stats[tag,'debt']+=1
        direct=t19.cut(p,debt,A,True)
        relay=t19.cut(p,debt,A,False)
        assert direct[0]==relay[0]==0
        def mass(X): return sum(p[i] for i in X)
        for i in range(n):
            for j in O[i]:
                U=O[i]&O[j]
                if not U: continue
                K=O[i]&F[j]&set().union(*(O[z] for z in U))
                if not K or 6*mass(K)<=p[i]+3*mass(U): continue
                stats[tag,'large']+=1
                X0={i}|(O[i]-U)
                for X in [X0,set(range(n))-U]:
                    if not all(not O[k]&X or any(not (O[l]&O[k]&X)
                                  for l in O[k]&X) for k in X): continue
                    y=np.array([p[l] if l in X else 0 for l in range(n)],object)
                    row=g-A@y
                    assert y@row>=0 and 6*row[i]>=2*p[i]+3*mass(U)-6*mass(K)
                    if 6*row[i]<p[i]:
                        stats[tag,'unpaid']+=1
                        fiber_check(A,p,X,stats)
                        if row[i]<0: stats[tag,'negative']+=1
                    stats[tag,'cuts']+=1
                    score=Q(row[i],p[i])
                    if tag not in best or score<best[tag]:
                        best[tag]=score
                        record[tag]=([sum(1<<j for j in r) for r in O],p.tolist(),b,
                            i,j,sorted(U),sorted(K),sorted(X),Q(y@row,b*b))
    one=interval(1)
    for _ in range(720):
        cells=[]
        for k in range(4):
            u=int(rng.integers(4))
            cells.append(interval(1+int(rng.integers(3)),0) if u==1 else one)
        C=lex(interval(4),cells)
        blocks=[C]+[one]*3
        k=int(rng.integers(1,4))
        blocks[k]=[interval(4),interval(5),interval(7,2),interval(6,0),
                   lex(interval(4),[interval(4),one,one,one])][int(rng.integers(5))]
        A=lex(interval(4),blocks)
        # Keep the marked head block intact, vary only joins from the outside.
        for _ in range(int(rng.integers(4))):
            i,j=map(int,rng.integers(len(A),size=2))
            if i>=len(C): A[i,j]=0
        trial(A)
        if len(A)<=24:
            D=np.pad(A,((0,1),(0,1)))
            D[-1,len(A)-1]=1
            trial(D)
    for size in (4,7,10,13):
        for f in range(1,10):
            for holes in range(1,min(6,size)):
                D=interval(size,(size-1)//3)
                A=lex(interval(4),[interval(f,0),one,interval(4),D])
                A[f+4,f+5:f+5+holes]=0
                trial(A)
                T=np.pad(A,((0,1),(0,1)))
                T[-1,f]=1
                trial(T)
    assert best=={'+':Q(25399,153976),'-':Q(95,728)}
    for tag,expected in [('+',(623,426,11642,1)),('-',(851,201,19824,10))]:
        assert tuple(stats[tag,k] for k in ('law','debt','cuts','unpaid'))==expected
    assert record['+'][-1]==Q(29432154789,378584245264)
    assert record['-'][-1]==Q(665781,8271376)
    print('crossings',stats,best,record,flush=True)



def fiber_check(A,p,X,st):
    """Return-set inequalities for all unpaid rows and every eligible sink."""
    O=sets(A)
    F=sets(gap(A))
    def m(S): return sum(p[i] for i in S)
    T=[r&X for r in O]
    ext=[r-X for r in O]
    w=[m(F[i])-m(T[i]) for i in range(len(A))]
    if not all(O): return
    unpaid=[i for i in sorted(X) if 6*w[i]<p[i]]
    fam={}
    for i in unpaid:
        fam[i]=[j for j in T[i] if not O[j]&T[i]]
        if not fam[i]: return
        for l in range(1,len(ext[i])+1):
            for R in combinations(sorted(ext[i]),l):
                K=T[i]&set().union(*(O[z] for z in R))
                assert 6*w[i]>=2*p[i]+3*m(R)-6*m(K)
                assert 6*m(K)>p[i]+3*m(R)
                st['R']+=1
    for heads in product(*(fam[i] for i in unpaid)):
        v=[0]*len(A)
        passed=True
        for j in set(heads):
            S={i for i,h in zip(unpaid,heads) if j==h}
            v[j]=m(S)
            for i in S:
                f=m(F[i]&S)
                u=m((F[i]&X)-O[j])
                c=m(ext[i])+m(F[i]-X)-m(ext[j])
                a=p[i]+3*m(O[i]&S)
                assert c>=0 and u>=f and 3*w[i]==p[i]-p[j]+3*(u+c)
                good=not O[i]&S
                for k in O[i]&S:
                    R=(O[k]&O[j])-O[i]
                    D=T[i]&T[k]&F[j]
                    t=m(O[i]&O[k]&S)
                    assert a-p[k]-3*m(O[k]&S)<=3*(u-f+c+m(R))
                    if R:
                        st['crossed']+=1
                        K=T[k]&set().union(*(O[z] for z in R))
                        assert K<=D|(((F[i]&X)-O[j])-S)
                        assert 6*(u-f+m(D))>=6*m(K)>p[k]+3*m(R)
                    if 3*t+6*m(D)<=p[i]+3*f:
                        good=True
                if good: assert 6*(u+c)>=2*m(O[i]&S)+f
                passed &= good
        if passed:
            cost=sum(p[i]*w[i] for i in X)
            assert 6*cost>=sum((p[i]-v[i])**2 for i in X)
            st['passes']+=1
            if unpaid: st['nonempty']+=1


def fiber_tests():
    st=Counter()
    for name,q,A in fixtures():
        if q!=3 or len(A)>14: continue
        Z,b=inv(eye(len(A))+q*A)
        p=Z.sum(1)
        if min(p)<=0 or min(A.sum(1))==0: continue
        O,F=sets(A),sets(gap(A))
        # Only vertex sets that could contain unpaid rows.
        for mask in range(1,1<<len(A)):
            X=set(t22.bits(mask))
            if any(6*(sum(p[k] for k in F[i])-sum(p[k] for k in O[i]&X))<p[i]
                   for i in X):
                fiber_check(A,p,X,st)
    print('fiber tests',st,flush=True)


def parabola():
    for p in (5,11,17,23,29,41,47,53):
        n=p*p
        D={(x,x*x%p) for x in range(1,p)}
        D0=D|{(0,0)}
        diff=Counter(((a-c)%p,(b-d)%p) for a,b in D0 for c,d in D0)
        assert diff[0,0]==p and all(diff[i,j]==int(i!=0)
                     for i,j in product(range(p),repeat=2) if i or j)
        assert all(((a+c)%p,(b+d)%p) not in D0 and
                   ((-a-c)%p,(-b-d)%p) not in D for a,b in D for c,d in D)
        d=p-1
        assert 9*p>36 and n>3*d+1 and n*n>3*(n+1)*d+1
        assert 3*n-3*d-1>2
        if p==5:
            labels=list(product(range(p),repeat=2))
            C=np.array([[int(((c-a)%p,(d-b)%p) in D) for c,d in labels]
                        for a,b in labels])
            assert free(C,3) and spectrum(C,3)==('plus','row',0)
            L=lex(C,[C]*n)
            assert (L.sum(1)==(n+1)*(p-1)).all()
            assert badrows(L)==len(L) and free(L,3)
    print('parabola: 8 difference tables and first square checked',flush=True)


def algebra():
    """Check full-space identities, the two QP Schur complements, face
    inertia tests, and the inverse/deletion transformations, including
    forbidden fixtures to exercise the negative branch."""
    st=Counter()
    for name,q,A in list(controls()[:5])+list(fixtures()):
        n=len(A)
        if n>43: continue
        B=eye(n)+q*A
        F=gap(A).astype(object)
        h=q-2
        alpha=Q(q-1,h)
        m=q*h
        L=q*q*(A.T@A).astype(object)+Q(q,h)*F
        v=A.sum(0).astype(object)
        one=np.ones(n,dtype=object)
        Z,d=inv(B)
        assert gcd(d,q)==1
        U=Q(1,d)*Z
        p=U@one
        lam=U.T@one
        P=sum(p)
        e=1-P
        assert sum(lam)==P
        T=U.T@(eye(n)+Q(q,h)*F)@U
        assert np.array_equal(h*T,q*np.outer(lam,lam)-U-U.T)
        assert np.array_equal(h*T.sum(1),(q*P-1)*lam-p)
        assert h*T.sum()==q*P*P-2*P
        # Every principal submatrix is the identity modulo q/gcd(q,h).
        f=q//gcd(q,h)
        assert all(Q(x).numerator%f==0 and gcd(Q(x).denominator,f)==1
                   for x in (T-eye(n)).flat)
        for i,j in zip(*F.nonzero()):
            assert (eye(n)[i]-eye(n)[j])@(eye(n)+Q(q,h)*F)@(eye(n)[i]-eye(n)[j])==2-2*Q(q,h)
            break
        H=F+m*(A.T@A)
        st['graphs']+=1
        if is_pd(H)[0]:
            C,d0=inv(H)
            R=d0*eye(n)-m*A@C@A.T
            W=h*C@A.T
            for k in (1,2):
                u=np.array([1+(i*k)%4 for i in range(n)],object)
                x=one+np.arange(n,dtype=object)%3
                dx=d0*x-W@u
                assert d0*d0*((u-q*A@x)@(u-q*A@x)+Q(q,h)*(x@F@x))==dx@L@dx+d0*(u@R@u)
            st['Schur']+=1
        if free(A,q):
            pd=is_pd(H)[0]
            for k in range(1,n):
                z=n*(np.arange(n)<k).astype(object)-k
                y=m*A@z-z
                assert y@y-(m+1)*n*k*(n-k)==h*h*(z@L@z)
                if pd: assert y@y>(m+1)*n*k*(n-k)
                st['cuts']+=1
        if e==0:
            X=np.diag(p)
            if min(p)>0 and (lam==p).all() and (B@X@B.T==B.T@X@B).all():
                assert DomainMatrix.from_list((2*B+B.T).tolist(),ZZ).det()!=0
                st['normal']+=1
            continue
        K=B-1
        Hk=U+np.outer(p,lam)/e
        assert np.array_equal(K@Hk,eye(n))
        Rk=eye(n)-Q(1,n-1)-alpha*(Hk+Hk.T)
        L0=L-Q(q*q,n-1)*np.outer(v,v)
        assert np.array_equal(K.T@Rk@K,L0)
        D=e*(1+q*P/h)+e**2/(n-1)
        assert D==2*alpha*e*P+n*e**2/(n-1)==-p@L0@p
        if min(p)<=0: continue
        if e>0: st['strict illegal']+=1
        for j in range(n):
            w=Hk[:,j]
            sig=sum(w)
            assert sig==lam[j]/e
            assert np.array_equal(B@w,sig*one+eye(n)[j])
            res=sig-q*A@w
            assert res@res+Q(q,h)*(w@F@w)-sig**2==1-2*alpha*w[j]
            if min(w)>=0:
                assert np.maximum(res,0)@np.maximum(res,0)+Q(q,h)*(w@F@w)-sig**2==1-2*alpha*w[j]-max(0,1-w[j])**2
        if P<=0: continue
        for u in [p-lam]+[Hk[:,j]-lam[j]/(e*P)*p for j in range(n)]+[eye(n)[0]-eye(n)[1]]:
            if not any(u): continue
            assert sum(u)==0
            Bu=B@u
            a,b=-min(u/p),max(u/p)
            C=alpha*(p@Bu)+e*sum(Bu)/(n-1)
            Q0=u@L0@u
            assert a>0 and b>0 and a*b*P>=sum(u*u/p)
            vals=[]
            for t in (-a,b):
                z=u-t*p
                j=list(z).index(0)
                mask=np.arange(n)!=j
                c0=q*(v@z)/(n-1)
                bj=q*sum((A@z)[mask])/(n-2)
                diff=Q0+2*t*C-t*t*D
                assert z@L0@z==diff
                res=(bj-q*A@z)[mask]
                cost=res@res+Q(q,h)*(z@F@z)-bj*bj
                correction=Q(n-1,n-2)*((sum(Bu)-t*e)/(n-1)-Bu[j])**2
                assert diff==cost+correction
                assert (1 if t<0 else -1)*bj>=0
                vals.append(diff)
            assert b*vals[0]+a*vals[1]==(a+b)*(Q0-a*b*D)
            st['two faces']+=1
    print('algebra',st,flush=True)



def attachment_tests():
    count=0
    for q in range(3,12):
        for d in range(1,5):
            n=q*d+1
            h=q-2
            L=h*d
            O=sets(interval(n,d))
            # Open intervals of lengths L from s distinct starts have
            # size sum min(gap,L), including repeated spacing one.
            for s in range(1,n+1):
                assert min(n,L+s-1)>=min(n,L+d) or s<=d
                assert min(n,L+s)>=min(n,L+d+1) or s<=d
            if n>15: continue
            for mask in range(1,1<<n):
                S=set(t22.bits(mask))
                T=set()
                R=S
                for _ in range(h):
                    R=set().union(*(O[k] for k in R))
                    T|=R
                assert len(T)>=min(n,L+len(S)-1)
                assert len(S|T)>=min(n,L+len(S))
                if len(S)>d and n-len(T)>d:
                    I=set(range(n))-T
                    assert len(I)==len(S)==d+1 and I&S
                    if len(I&S)>1: assert q*len(I|S)<2*n
                count+=1
    print('cyclic attachment support checks',count,flush=True)


def stationary_checks():
    count=0
    for name,q,A in controls()[:5]:
        n=len(A)
        h=q-2
        F=gap(A)
        B=eye(n)+q*A
        K=B-1
        Z,d=inv(K)
        H=Q(1,d)*Z
        a=int(A.sum(1)[0])
        g=n-1-2*a
        x=np.full(n,Q(h*a,g+q*h*a*a),object)
        y=1-q*A@x
        delta=1-sum(y)
        assert delta>0 and min(y)>=0 and (F@x==h*A.T@y).all()
        p=np.full(n,Q(1,1+q*a),object)
        assert (B@p==1).all() and n<=q*a and not free(A,q)
        for z in [p]+[H[:,j] for j in range(n)]:
            for sign in (1,-1):
                u=sign*z
                rho=max(0,max(-u/x))
                if not rho and min(u)>0: continue
                w=rho*x+u
                j=list(w).index(0)
                for b in (0,1):
                    t=b-q*A@u
                    raw=rho*y+t
                    cost=t@t+Q(q,h)*(u@F@u)-b*b
                    D=cost-delta*(rho*rho+2*rho*b)-raw[j]**2
                    assert D==sum(np.delete(raw,j)**2)+Q(q,h)*(w@F@w)-(rho+b)**2
                    assert (w>=0).all() and (raw==rho+b-q*A@w).all()
                    count+=1
    print('signed stationary expansions on forbidden controls',count,flush=True)


def identities():
    counts=Counter()
    for name,q,A in fixtures():
        n=len(A)
        if n>43: continue
        h=q-2
        m=q*h
        F=gap(A)
        Z,d=inv(eye(n)+q*A)
        p=Z.sum(1)
        # T_A is evaluated on (sqrt(q/h) x,b) by keeping the
        # common sqrt(q/h) factor on the first n output coordinates.
        x=np.arange(1,n+1,dtype=object)
        b=n+3
        v=x-m*A@x+h*b
        t=q*sum(x)-b
        raw=b-q*A@x
        assert q*(v@v)+h*t*t-(q-1)**2*(q*(x@x)+h*b*b)==m*(h*(raw@raw-b*b)+q*(x@F@x))
        if min(p)<=0: continue
        O=sets(A)
        def mass(S): return sum(p[i] for i in S)
        for i in range(n):
            for j in O[i]:
                U=O[i]&O[j]
                if len(U)<2: continue
                E=(O[j]|set().union(*(O[k] for k in U)))-U
                S=d-q*mass(E)
                miss={k:p[k]+q*mass(O[k]&U)-S for k in U}
                assert all(miss[k]==q*mass(E-O[k]) for k in U)
                for C in (U,set(sorted(U)[:2])):
                    common=set.intersection(*(O[k] for k in C))
                    assert mass(C)+q*mass(common)>=mass(C)+d-S-sum(miss[k] for k in C)
                    # Check the contraction on each actual admissible host.
                    Y=sorted(set(range(n))-C)
                    D=np.pad(A[np.ix_(Y,Y)],((0,1),(0,1)))
                    D[:-1,-1]=[int(bool(O[k]&C)) for k in Y]
                    D[-1,:-1]=[int(k in common) for k in Y]
                    w=np.append(p[Y],mass(C))
                    assert free(D,q) and sum(w)==sum(p)
                    assert min((w+q*D@w)[:-1])>=d
                    counts['contractions']+=1
        # Exact linear form behind (16), including stationarity errors,
        # for arbitrary columns with K w=e_j and K^T w=t e_j+r.
        if sum(p)==d: continue
        K=eye(n)+q*A-1
        Z,d=inv(K)
        x=np.arange(n,dtype=object)+1
        b=n*n//2
        y=np.maximum(b-q*A@x,0)
        s=np.maximum(q*A@x-b,0)
        err=F@x-h*A.T@y
        for j in range(n):
            w=Z[:,j]
            u=K.T@w
            assert h*(sum(w)*(b-sum(y))+w@s)==d*(x[j]+h*y[j])+(h+1)*(u@x)+q*(w@err)
            counts['paired']+=1
    print('contractions and column identities',counts,flush=True)


if __name__=='__main__':
    identities()
    sweep()
    arc_tests()
    prime_kill()
    order_six()
    crossing()
    fiber_tests()
    attachment_tests()
    stationary_checks()
    algebra()
    parabola()
    print('Turn 26 exact checks passed.')

