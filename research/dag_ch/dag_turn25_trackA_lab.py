"""Turn 25 Track A. Run with -B and OPENBLAS_NUM_THREADS=1 in the offline venv."""
from collections import Counter, defaultdict
from fractions import Fraction as R
from itertools import combinations
from math import gcd
import numpy as np
import sympy as sp
from scipy.sparse import csc_matrix
from dag_controls import masks,interval,controls,lex
import dag_turn23_trackA_lab as a23
from dag_turn23_trackA_lab import lp,system,rational_ray,cert
import dag_turn14_trackA_lab as a14
from dag_turn14_trackA_lab import gap,free,saturate,mutate,prime,reach
from dag_turn17_trackA_lab import fixtures

def codes(A):
    return tuple(sum(int(x)<<j for j,x in enumerate(row)) for row in A)

def cone(A,q,kind):
    g=system(A,q,kind)
    L=np.vstack([g[k] for k in ('b','t','y','c','s','d')])
    return g,L,g['f']

def optimize(g,L,E):
    return lp(
        -g['d'][0][1:],-L[:,1:],L[:,0],E[:,1:],-E[:,0])

def TT(k):
    return np.triu(np.ones((k,k),dtype=np.int64),1)

def blocks():
    rng=np.random.default_rng(255)
    for q in (3,4,5):
        for d in (1,2,3,4):
            n=q*d+1
            for sample in range(100):
                B=interval(n,d)
                hs=rng.choice([1,1,1,2,3,q+1],n)
                states=[TT(i) if i<=3 else interval(q+1) for i in hs]
                A=lex(B,states)
                yield q,A
    base=dict(fixtures())['Relax14']
    for q in (3,4,5):
        for n in range(q+1,15):
            for rep in range(20):
                H=saturate(interval(n),q,rng)
                for k in (1,2):
                    blocks=[interval(1)]*(q+1)
                    for i in range(k):
                        blocks[2*i]=H
                    yield q,lex(interval(q+1),blocks)
    for _ in range(200):
        sizes=rng.choice([1,1,1,1,2,4],14)
        yield 3,lex(base,[interval(k,0 if k==1 else 1) if k!=2 else TT(2) for k in sizes])

def mix():
    rng=np.random.default_rng(25009)
    rel=dict(fixtures())['Relax14']
    for q in (3,4,5):
        for d in (1,2,3,4,5,6,8):
            k=q*d+1
            H=interval(k,d); C=interval(q+1)
            for b in (TT(2),TT(3),TT(5),H):
                for n in range(1,q+2):
                    yield q,lex(C,[b]*n+[H]*(q+1-n))
            for m in range(1,4):
                Z=lex(H,[TT(m+1)]+[interval(1)]*(k-1))
                if q==3 and d<=3:
                    for X in (lex(rel,[Z]*14),lex(Z,[rel]*len(Z)),lex(C,[rel]*4)):
                        yield q,X
            for _ in range(30):
                i=rng.integers(k)
                J=H.copy()
                J[i,(i+d)%k]=0
                H1=lex(J,[TT(2) if rng.random()<.25 else interval(1) for i in range(k)])
                yield q,H1
    for _ in range(400):
        k=rng.integers(2,6)
        A=lex(interval(4),[rel if j<k else interval(1) for j in range(4)])
        for _ in range(1+rng.integers(4)):
            A=mutate(A,3,rng,rng.random(len(A)))
        yield 3,A


def targets(A):
    out=[]
    for i,row in enumerate(A):
        J=np.flatnonzero(row)
        if not len(J):
            out.append([(i,)]); continue
        M=reach(A[np.ix_(J,J)],len(J))
        out.append(sorted({tuple(map(int,J[r])) for r in M if (M[r]==r).all()}))
    return out

def tests():
    yield from (controls()[i] for i in (7,5,6,15,21,22))
    yield 'Best14',3,dict(fixtures())['Best14']
    yield 'Relax14',3,dict(fixtures())['Relax14']
    for q in (3,4,5):
        yield 'Paley',q,a14.paley(q)
        yield 'product',q,lex(interval(q+1),[interval(q+1)]*(q+1))
    yield '4x7',3,lex(interval(4),[interval(7,2)]*4)

def get_profile(A):
    T=targets(A)
    distinct=set(C for row in T for C in row)
    mult=Counter(v for C in distinct for v in C)
    gaps=gap(A)
    return [Counter(map(len,T)),Counter(map(len,distinct)),Counter(mult.get(i,0) for i in range(len(A))),
            sum(gaps[np.ix_(C,C)].sum()//2 for C in distinct)]

def spare(g,L,E):
    r=optimize(g,L,E)
    if not r.success or r.fun>=1-1.e-8: return None
    a=np.r_[1,r.x]; p=(g['s']@a)*(g['y']@a)
    # find alternate low stationary columns with each problematic s_i=0
    costs=[]
    for i in np.flatnonzero(p>1.e-8):
        v=g['s'][i]
        s=lp(v[1:],-L[:,1:],L[:,0],E[:,1:],-E[:,0])
        costs.append((p[i],s.fun+v[0]))
    crit=sum(w*e for w,e in costs)/sum(w for w,e in costs)
    return float(crit),float(r.fun),a

def evolve():
    rng=np.random.default_rng(25251)
    base=dict(fixtures())['Relax14']
    for kind in ('Q','V'):
        for q in (3,4,5):
            seeds=[]
            if q==3: seeds=[base,base.copy()]
            for n in (8,10,13,16,20):
                m=n-q
                C=lex(interval(q+1),[TT(m)]+[interval(1)]*q)
                seeds.append(C)
            pool={}
            for origin in seeds:
                A=origin; n=len(A); best_here=1e9
                for _ in range(320):
                    C=A.copy()
                    if _==0: pass
                    elif rng.random()<.35:
                        i,j=rng.choice(np.argwhere(C))
                        C[i,j]=0
                    elif rng.random()<.30:
                        C=saturate(A.copy(),q,rng)
                    else:
                        C=mutate(A,q,rng,rng.random(n))
                    if C.tobytes() in pool: continue
                    pool[C.tobytes()]=1
                    s=spare(*cone(C,q,kind))
                    yield q,C,kind
                    if s is None: continue
                    score=s[0]
                    if score<best_here or rng.random()<.04:
                        A=C; best_here=score


def check_column(A,q,k):
    g,L,E=cone(A,q,k)
    d=g['d'][0]
    # A floating proposal must pass the integer Farkas check.
    for it in range(2*len(A)+1):
        r=optimize(g,L,E)
        if not r.success or r.fun>=1-1.e-8:
            assert safe_cert(L,E) or safe_cert(L,E,d)
            return it
        x=rational_ray(L,E,np.r_[1,r.x])
        assert d@x>0
        p=(g['s']@x)*(g['y']@x)
        for i in sorted(range(len(p)),key=lambda i:-p[i]):
            for a,b in ('sy','ys'):
                if not g[a][i]@x or (g[b][i]==E).all(1).any(): continue
                G=np.vstack((E,g[a][i]))
                if not optimize(g,L,G).success:
                    assert safe_cert(L,G)
                    E=np.vstack((E,g[b][i]))
                    break
            else: continue
            break
        else:
            print('STALLED',q,k,codes(A),it,flush=True)
            raise AssertionError
    raise AssertionError

def replay():
    for tag,src in [('blocks',blocks()),('mix',mix()),('adapt',evolve())]:
        stats=defaultdict(Counter)
        for j,item in enumerate(src):
            q,A=item[:2]
            if len(A)>72: continue
            assert free(A,q)
            for k in (item[2:] or ('Q','V')):
                try:
                    t=check_column(A,q,k)
                except Exception:
                    print('error',tag,j,q,k,len(A),codes(A),flush=True)
                    raise
                stats[k,q][t]+=1
        for (k,q),s in stats.items():
            print(tag,k,q,sum(s.values()),sum(s.values())-s[0],max(s),flush=True)


def safe_cert(L,E,d=None):
    try:
        if cert(L,E,d): return True
    except (AssertionError, sp.polys.matrices.exceptions.DMError,ValueError):
        pass
    H=np.vstack([L,E])
    if d is None: return False
    for seed in range(4):
        sol=lp(np.r_[np.random.default_rng(seed).uniform(1,2,len(L)),np.zeros(len(E))],
               A_eq=csc_matrix(H.T),b_eq=-d,
               bounds=[(0,None)]*len(L)+[(None,None)]*len(E))
        if not sol.success: continue
        for tol in [1.e-11,1.e-8,1.e-6]:
            J=np.flatnonzero(abs(sol.x)>tol)
            try:
                w,r=sp.Matrix(H[J].T).to_DM().solve_den(sp.Matrix(-d).to_DM())
            except (sp.polys.matrices.exceptions.DMError, ValueError):
                continue
            z=np.zeros(len(H),dtype=object)
            z[J]=[int(u)*(1 if int(r)>0 else -1) for u in w.to_Matrix()]
            if min(z[:len(L)])>=0 and (z@H==-abs(int(r))*d.astype(object)).all(): return True
    return False

def acyclic(A):
    return not (A & reach(A,len(A)).T).any()

def easy(A):
    return all(acyclic(A[np.ix_(J,J)]) for J in map(np.flatnonzero,A))

def cactus(q,k):
    a=list(range(k))
    b=[0]+list(range(k,2*k-1))
    c=[b[1]]+list(range(2*k-1,3*k-2))
    m=3*k-2
    u,v,w,g=m,m+1,m+2,m+3
    n=g+q-1
    A=np.zeros((n,n),dtype=np.int64)
    for j,C in zip((u,v,w),(a,b,c)):
        A[j,C]=1
        A[C,C[1:]+C[:1]]=1
    A[a[1],c[1]]=A[u,w]=A[w,a[1]]=1
    A[:m,g]=1
    for j in range(g,n-1): A[j,j+1]=1
    A[-1,[u,v,w]]=1
    f=[(g,)]*m+[tuple(a),tuple(b),tuple(c)]+[(j+1,) for j in range(g,n-1)]+[(v,)]
    assert reach(A,n).all() and prime(A)
    assert [row for row in targets(A) if min(map(len,row))>1]==[[tuple(C)] for C in (a,b,c)]
    return A,f

def overlap(A,q,f,seed=0):
    n=len(A); V=set(range(n))
    assert free(A,q) and len(f)==n
    O=[set(map(int,np.flatnonzero(row))) for row in A]
    C=list(dict.fromkeys(f))
    groups=[{i for i in V if f[i]==T} for T in C]
    assert len(C)>1
    T=[set(c) for c in C]
    for D in T+groups:
        J=sorted(D)
        assert easy(A[np.ix_(J,J)])
    gapA=gap(A)
    ext=lambda D:set.union(*(O[k] for k in D))-D
    idx=[C.index(j) for j in f]
    X=[ext(D) for D in T]
    U=[set.union(*(O[k] for k in (O[i]|{i})&groups[idx[i]]))-groups[idx[i]] for i in V]
    charged=[U[i]|X[idx[i]] for i in V]
    for i,j in enumerate(idx):
        assert (T[j]<=O[i] or not O[i] and T[j]=={i}) and not X[j]&O[i]
        assert not U[i]&X[j] and not charged[i]&groups[j]
        assert all(gapA[i,k] for k in X[j])
    unused=set()
    for i,k in combinations(range(n),2):
        if f[i]==f[k]: continue
        if k not in charged[i] and i not in charged[k]:
            assert gapA[i,k]
            unused.add((i,k))
        else:
            assert not T[idx[i]]&T[idx[k]]
            assert not gapA[i,k] or all(i not in D or k not in D for D in T)
            if k in charged[i] and i in charged[k]: assert q==3 and gapA[i,k]
    rng=np.random.default_rng(seed)
    for trial in range(10):
        x=rng.integers(trial%2,20,n); v=rng.integers(0,15,n)
        if trial==0: x[:n//2]=0
        def mass(D): return sum(int(x[i]) for i in D)
        def gaps(D): return sum(int(x[i]*x[k]) for i,k in combinations(D,2) if gapA[i,k])
        p=list(map(mass,groups))
        N=mass(V); m=sum(r*r for r in p); K=(N*N-m)//2
        TS=sum(map(gaps,groups)); delta=gaps(V)-TS
        cost=sum(int(x[i]*x[k]) for i,k in unused)
        theta=[R(r,sum(p[k] for k,D in enumerate(T) if D&T[j])) if r else 0 for j,r in enumerate(p)]
        assert max(sum(w for w,D in zip(theta,T) if i in D) for i in V)<=1
        assert sum(r*r/w for r,w in zip(p,theta) if r)<=m+2*cost
        assert sum(w*gaps(D) for w,D in zip(theta,T))<=TS+cost
        M=sum(int(x[i])*mass(U[i]) for i in V)
        H=sum(r*mass(E) for r,E in zip(p,X))
        sig=5-q
        assert H<=sig*(delta-cost) and M+H<=K-cost+(sig-1)*(delta-cost)
        assert q*(q-2)*min(M,H)**2<=4*(K-cost)*(delta-cost)
        a=A@x+v
        W=sum(int(x[i])*min(int(a[j]) for j in O[i]|{i}) for i in V)
        assert q*(q-2)*W*W<=N*N*(q*(q-2)*int(v@v)+2*gaps(V))
    return len(unused)

def profiles():
    for name,q,A in tests():
        assert free(A,q)
        Z=targets(A)
        T=set(C for row in Z for C in row)
        n=len(A)
        inter=[len(set(a)&set(b)) for a,b in combinations(T,2)]
        print(name,q,*(dict(d) for d in get_profile(A)[:3]),int(get_profile(A)[3]),
              sum(t>0 for t in inter),max(inter,default=0),flush=True)
        if q>4: continue
        if name=='SplitCrown18':
            f=[(6,7,8,12,13,14),(9,10,11,15,16,17),(4,),(5,),(0,),(1,)]+[(2,)]*12
        elif name=='Paley':
            offset=Z[0][0][0]
            f=[((i+offset)%n,) for i in range(n)]
        elif name in ('Best14','product','4x7'):
            f=[r[0] for r in Z]
        else: continue
        assert all(j in row for j,row in zip(f,Z))
        assert all(not set(a)&set(b) for a,b in combinations(set(f),2))
        assert all(len({f[i] for i in j})==1 for j in f)
        overlap(A,q,f)
    for q in (3,4):
        for k in range(q+1,q+10):
            A,f=cactus(q,k)
            assert overlap(A,q,f,k)>0
    print('overlap replays passed',flush=True)

def token(A,q,N,x,y,both=True):
    h=q-2
    x=np.array(x,dtype=np.int64); y=np.array(y,dtype=np.int64)
    assert min(x)>=0 and min(y)>=0 and sum(y)==N and free(A,q)
    for kind in (('V','Q') if both else ('Q',)):
        g=system(A,q,kind)
        assert max(h*y@g['s']-x@g['f']+N*h*g['d'][0])<=0
    if both:
        assert max(q*A@x+y)<=N and min(gap(A)@x-h*A.T@y)>=0

def root_case(k):
    # Two cycle roots. Predecessors of r contain a cycle.
    n=3*k+8; A=np.zeros((n,n),dtype=np.int64)
    r,u,t,w=range(3*k,3*k+4)
    z=3*k+4
    A[r,:2*k]=A[t,:2*k]=1
    A[r,u]=A[u,0]=A[t,z]=1
    A[z:z+4,z:z+4]=interval(4)
    A[z:z+4,r]=A[z,0]=1
    A[:2*k,:2*k]=interval(2*k)
    for j in range(k):
        A[2*j:2*j+2,2*k+j]=1
        A[2*k+j,z+2]=1
    A[2*k,w]=A[w,t]=1
    assert free(A,3) and reach(A,n).all()
    a=np.zeros(n,dtype=np.int64); a[:2*k]=1
    D=A.T@a; H=A@a
    assert max(4*D+H+a)<=2*k and max(H+a)<=2*k
    g=system(A,3,'V')
    assert max(3*a@g['s']-a@g['f']+6*k*g['d'][0])<=0
    assert [i for i,J in enumerate(map(np.flatnonzero,A)) if not acyclic(A[np.ix_(J,J)])]==[r,t]
    for i in (r,t):
        assert tuple(range(2*k)) in targets(A)[i]
    return A

def prices():
    mirror=dict(fixtures())['Mirror14']
    x=[4,1,0,1,1,0,2,1,0,1,0,0,1,4]
    y=[4,1,0,0,1,1,0,1,0,1,1,1,1,4]
    token(mirror,3,16,x,y)
    assert not a23.double_packing(mirror,3)
    for d in (1,2,3,4):
        counts=[3*d+1 if i in (2,8) else 1 for i in range(14)]
        A=lex(mirror,[interval(n,d) if n>1 else interval(1) for n in counts])
        token(A,3,16,np.repeat(x,counts),np.repeat(y,counts))
        assert not a23.double_packing(A,3) and reach(A,len(A)).all()
    token(controls()[15][2],3,4,[0,0,1,0,1,1]+[0]*12,[1]*4+[0]*14)
    for k in range(4,15): root_case(k)
    print('token and root checks passed',flush=True)



def support_filter(A,q,report=False):
    g=system(A,q,'V'); b,t,y,d,s,f=[g[j] for j in ('b','t','y','d','s','f')]
    L=np.vstack((b,t,y,d,t-y,s,-f-s,-f.sum(0)-s.sum(0)-d,2*(q-1)*(q*b-t.sum(0))-q*(q-2)*d))
    E=np.zeros((0,L.shape[1]),dtype=np.int64)
    return safe_cert(L,E) or safe_cert(L,E,d[0])

def paired_suite():
    stats=Counter()
    for name,q,A in a23.named():
        assert free(A,q)
        assert a23.paired_screen(A,q) and a23.paired_screen(A.T,q)
        passed=support_filter(A,q) and support_filter(A.T,q)
        stats[q,passed]+=1
        assert passed
    print('support filter',stats,flush=True)
    for name,q,A in tests():
        assert support_filter(A,q) and support_filter(A.T,q)


def more_supports():
    counts=Counter(); rng=np.random.default_rng(2507)
    for q in (3,4,5):
        for n in range(q+1,23):
            for j in range(12):
                if j==0: A=lex(interval(q+1),[TT(n-q)]+[interval(1)]*q)
                elif j==1: A=interval(n,(n-1)//q)
                else: A=saturate(interval(n),q,rng)
                assert free(A,q)
                assert support_filter(A,q) and support_filter(A.T,q)
                counts[q]+=1
    print('extra paired supports',counts,flush=True)


def arc_check(A,q,x,binary):
    n=len(x); x=x.astype(object)
    o=A@x; i=A.T@x; d=i-o; m=q*o+x-sum(x)
    F=gap(A)
    val=cor=0
    for j in range(n):
        row=0
        N=list(np.flatnonzero(A[j]))
        for k in N:
            U=A[k]@(A[j]*x)
            E=(F[k]*(1-A[:,j]))@x
            assert E==F[k]@x-i[j]+(A[:,j]*A[:,k])@x
            z=o[j]+(q-4)*o[k]+U-E
            row+=A[j,k]*x[k]*z
            cor+=A[j,k]*x[j]*x[k]*(m[j]-m[k])
        if q==3 and binary:
            y=A[j]*x
            assert row==y@y+3*(y@A@y)-y@o-y@F@(F[j]*x)
        val+=row*x[j]
    assert val==x@(d*d+i*m)
    assert val+cor==x@(d*d+o*m)
    assert 4*val==x@((2*d+m)**2+m*(4*o-m))

def symbolic_pair():
    # Reduced polynomial identities, with D = Q-P, a = P+Q and ell = k-1.
    t,k,h,f,P,Q,c=sp.symbols('t k h f P Q c')
    X=P+t*Q; Y=Q+t*P
    a=P+Q; D=Q-P; K=1+k; ell=k-1
    q=h+2; e=q-1-t; g=(1+t)/h
    def eq(x,y):
        assert sp.cancel(x-y)==0,(x,y)
    eq(X*(1+f*P)-Y*(k+f*Q),(t-1-f*a)*D-ell*Y)
    m=e*(1+g*P)+t*(D-ell); n=e*(k+g*Q)-t*(D-ell)
    eq(m,q*(1-(t*t-1)/(q*h)*P)+X-1-t*k)
    eq(n,q*(k-(t*t-1)/(q*h)*Q)+Y-k-t)
    eq(X*m+Y*n,e*(X*(1+g*P)+Y*(k+g*Q))+t*(t-1)*D*(D-ell))
    norm,mix=sp.symbols('norm mix')
    # Summation uses sum D = ell, c sum aD = K ell, sum Y = k+t.
    raw=(t-1)*(norm-ell**2)-f*(mix-K*ell**2/c)-ell*((1+t)*K*ell/c-(t-1)*norm)/2+ell**2*(k+t)
    red=K*(t-1)*norm/2-f*mix+K*(1+(f-(t+1)/2)/c)*ell**2
    eq(raw,red)
    eq(red.subs(f,-c),(t-1)*(K*norm-c*mix)/2+(1+t)*(c*c*mix-K*ell**2)/(2*c))
    c3=(t*t-1)/3; f3=(t-1)/3; z=(t+5)/6-c3
    eq(4*(1-c3*P)-m.subs(h,1),t*(K-a)+(2-t)*(1+f3*P))
    eq(4*(k-c3*Q)-n.subs(h,1),t*(K-a)+(2-t)*(k+f3*Q))
    eq(2/(t+1)-z,(t-1)**2*(2*t+5)/(6*(t+1)))
    eq(z,(7+t-2*t*t)/6)
    eq(red.subs({c:c3,f:f3}),K*(t-1)*norm/2-(f3+c3*z)*mix+z*(c3**2*mix-K*ell**2)/c3)
    # Ball difference and support deficits.
    a,b,r,N,u=sp.symbols('a b r N u')
    eq((1-c*b)**2-(1-r)*(c*(1-c*a)-(1-c)*N),
       (1-c*b)**2-(1-r)*(1-c*c*a)+(1-r)*(1-c)*(1+N))

def paired_math():
    symbolic_pair()
    rng=np.random.default_rng(25213)
    for _,q,A in tests():
        x=rng.integers(1,15,len(A))
        arc_check(A.astype(object),q,x,True)
        M=A.astype(object)*rng.integers(1,6,A.shape)*R(1,5)
        arc_check(M,q,x,False)
    A=interval(3); H=R(37,44)*A.astype(object)
    c=R(11,16); t=R(7,4); h=1; q=3
    p=np.array([R(1,3)]*3,dtype=object); u=(1+t)*p
    assert not free(A,q) and t*t==1+3*c
    assert (H@u+c*p==1).all() and (H.T@u+c*p==1).all()
    G=u@gap(H)@u
    assert c*c*(p@p)+G/3==c-(1-c)*(u@u)/3<1
    s=(A-H)@u
    f=gap(A)@u-3*A.T@(c*p)
    assert (f+s+t*(A-H).T@u==-(1-c)*u).all()
    assert not support_filter(A,3)
    assert (A@u>=H@u).all() and u@gap(A)@u<=G
    print('paired algebra and fractional arc scores passed',flush=True)



def inv(M):
    T=sp.Matrix(M).inv()
    return np.array([[R(int(z.p),int(z.q)) for z in row] for row in T.tolist()],dtype=object)

def q_checks():
    A=masks((14,28,16,16,32,1))
    rng=np.random.default_rng(2508)
    for q in range(3,9):
        for j in range(5):
            C=A if (q,j)==(3,0) else saturate(interval(q+j+2),q,rng)
            n=len(C); h=q-2; I=np.eye(n,dtype=np.int64); B=I+q*C; L=I+R(q,h)*gap(C)
            assert free(C,q)
            i=(1+j)%n
            U=inv(B); T=U.T@L@U
            z,mu,s=a23.q_face(C,q,[i])
            assert T[i,i] and not mu[i]
            a=z+h*mu; gam=q*sum(z)-1; m=sum(mu); c=L@a; t=s[i]
            p=U.sum(1); lam=U.sum(0); m0=p@L@p; v=T.sum(1)
            assert m==m0-v[i]**2/T[i,i] and t*T[i,i]==-v[i]
            assert (B.T@a==gam-s).all() and (c==q*m-B@mu).all()
            assert (L@z==B.T@mu).all()
            assert (m.numerator-(n-1)*m.denominator)%(q//gcd(q,h))==0
            def num(r):
                return r@L@r+2*(c@r)-2*q*m*(z@s)
            assert num(s)==t*(t+2*c[i]-2*q*m*z[i])
            assert num(U.T@s)==gam**2*(m0-m)
            for j0 in range(n):
                w=rng.integers(-5,6,n).astype(object); w[j0]=0
                u=z+w; u[j0]=0
                assert u@L@u-1==m-1+z[j0]**2-2*z[j0]*(L@z)[j0]+2*mu@B@w-2*R(q,h)*z[j0]*(gap(C)[j0]@w)+w@L@w
                assert (B@u==1+s+B@w-z[j0]*B[:,j0]).all()
                r=U.T@(s+I[j0]*R(2,7))
                assert num(r)==gam**2*(m0-m)+2*gam*R(2,7)*(U@L@lam)[j0]+R(4,49)*(U@L@U.T)[j0,j0]
            eta=rng.integers(1,8,n).astype(object); eta=eta*R(1,int(sum(eta)))
            xi=U@B.T@eta; r=(L-B)@xi; u=(L-B.T)@eta
            w=((q-1)*xi+eta)*R(1,q)
            assert (1-B@w==R(h,q)*u).all() and (L@w-B.T@eta==((q-1)*r+u)*R(1,q)).all()
            assert ((q-1)*r+u)@z+h*(u@mu)+q*(s@eta)==q*(m-1)
            if q!=3 or j: continue
            assert m==R(64,59) and T[i,i]==R(9971,7442)
            assert min(z)>0 and min(mu)>=0 and t>0
            J=[i]+list(map(int,np.flatnonzero(C[:,i])))
            costs=[]
            for size in range(1,len(J)+1):
                for H in combinations(J,size):
                    if any(gap(C)[j1,j2] for j1,j2 in combinations(H,2)): continue
                    b=B[:,i].astype(object)
                    d=sum(b[j1]**2 for j1 in H)
                    rho=(t+sum(b[j1]*c[j1] for j1 in H))/d
                    r=np.zeros(n,dtype=object)
                    for j1 in H: r[j1]=rho*b[j1]-c[j1]
                    if min(r)<0: continue
                    assert b@r==t and min(B.T@r-s)>=0
                    assert num(r)==rho*rho*d-sum(c[j1]**2 for j1 in H)-2*q*m*z[i]*t
                    costs.append((num(r),H))
            print('six labels self, signed, nonnegative',num(s),num(U.T@s),min(costs),flush=True)
    # Inequalities in the universal estimates.
    t=sp.symbols('t')
    q=t+3; h=q-2
    assert min(sp.Poly(4*q*h-4*(q-1)-(q-1)**2,t).all_coeffs())>=0
    assert sp.expand((q-1)**2-q*h)==1
    print('30 signed faces, reversal, deletion, dual checks passed',flush=True)


def overlap_barriers():
    for name,q,A in tests():
        if name not in ('Mirror14','Z31','Z31edit','Z31binary','Z63extra'): continue
        z=targets(A)
        O=[set(map(int,np.flatnonzero(row))) for row in A]
        assert all(len(row)==1 for row in z)
        f=[r[0] for r in z]
        def charges(i):
            S={j for j,F in enumerate(f) if F==f[i]}
            X=set.union(*(O[j] for j in f[i]))-set(f[i])
            U=set.union(*(O[j] for j in S&(O[i]|{i})))-S
            return X|U
        pairs=[(i,j) for i,j in combinations(range(len(A)),2)
               if f[i]!=f[j] and set(f[i])&set(f[j]) and (i in charges(j) or j in charges(i))]
        print(name,'charged overlaps',len(pairs),pairs[:1],flush=True)
        assert pairs
    # Direct expansion of the conditioning and symmetric-column identities.
    for A in [dict(fixtures())['Relax14'],TT(3),interval(4)]:
        for k in ['V','Q']:
            q=3; n=len(A)
            g,L,E=cone(A,q,k)
            t,y,s,b=(sp.Matrix(g[j]) for j in ('t','y','s','b'))
            J=sp.ones(n,1)
            M=s+J*b
            D=t.T*sp.Matrix(E)+q*M.T*y if k=='V' else t.T*sp.Matrix(E)+M.T*y
            assert D==D.T
            if k=='Q' and (A==TT(len(A))).all():
                for i in range(n-1):
                    assert (E[i]-E[i+1]==g['t'][i]-g['t'][i+1]+(q-1)*g['y'][i]+g['y'][i+1]).all()
                    assert s[i,:]-s[i+1,:]==t[i,:]+(q-1)*t[i+1,:]
    print('structural conditioning checks passed',flush=True)

if __name__=="__main__":
    profiles()
    overlap_barriers()
    prices()
    q_checks()
    paired_math()
    paired_suite()
    more_supports()
    replay()
    print('Turn 25 checks complete',flush=True)

