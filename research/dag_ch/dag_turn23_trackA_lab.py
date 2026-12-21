"""Turn 23 Track A. Offline discovery with exact integer/rational replay.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn23_trackA_lab.py
"""
from collections import Counter
from fractions import Fraction as R
from math import gcd, lcm, isqrt
import warnings
import numpy as np
import sympy as sp
from scipy.optimize import linprog, OptimizeWarning
from scipy.linalg import qr
from scipy.sparse import csc_matrix
from dag_controls import controls, interval, masks, lex, circulant
import dag_turn14_trackA_lab as a14
import dag_turn17_trackA_lab as a17
import dag_turn20_trackA_lab as a20
from dag_turn14_trackA_lab import gap, free, saturate, saturated, mutate, prime, reach
from dag_turn20_trackA_lab import badrows, optimal

def lp(*args,**kw):
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', OptimizeWarning)
        return linprog(*args,**kw,options={'threads':1,'parallel':False})

def system(A,q,kind):
    g=a17.forms(A,q)
    if kind=='Q':
        n=len(A); h=q-2
        I=np.eye(n,dtype=np.int64); B=I+q*A
        z,u=g['t'],g['y']
        g['s']=B@z-g['b']
        g['f']=(h*I+q*gap(A))@z-h*B.T@u
    return g

def cert(L,E,target=None):
    """Nonnegative L and signed E. Prove triviality or target <= 0."""
    V=np.vstack((L,E)); k=len(L)
    rhs=-np.ones(V.shape[1],dtype=np.int64) if target is None else -target
    sol=lp([1]*k+[0]*len(E),csc_matrix(V.T),rhs,
           bounds=[(0,None)]*k+[(None,None)]*len(E))
    if not sol.success:
        return False
    for scale in (10**8,10**12):
        w=np.array([int(round(scale*v)) for v in sol.x],dtype=object)
        coeff=w@V
        if min(w[:k])>=0 and (max(coeff)<0 if target is None else
                              max(coeff-scale*rhs.astype(object))<=0):
            return True
    w,m=a17.recover_dual(V,rhs,sol.x,k)
    assert min(w[:k])>=0 and max(w@V-m*rhs.astype(object))<=0
    return True

def rational_ray(L,E,x):
    """Recover the exposed ray from tight rows and replay every sign."""
    idx=np.flatnonzero(abs(x)>1.e-8)
    M=np.vstack((E,L[abs(L@x)<1.e-8]))[:,idx]
    piv=qr(M.T,pivoting=True,mode='economic')[2][:len(idx)-1]
    C=np.vstack((np.eye(1,len(idx),dtype=np.int64),M[piv]))
    sol,den=sp.Matrix(C).to_DM().solve_den(sp.eye(len(idx))[:,0].to_DM())
    w=np.zeros(len(x),dtype=object)
    w[idx]=[int(v)*(1 if den>0 else -1) for v in sol.to_Matrix()]
    w=w//gcd(*map(int,w))
    assert w[0]>0 and min(L@w)>=0 and max(abs(E@w))==0
    return w

def column(A,q,kind):
    n=len(A); g=system(A,q,kind)
    d=g['d'][0]; E=g['f']; b=g['b'][0]
    L=np.vstack((g['b'],g['t'],g['y'],g['s'],d))
    def optimize():
        sol=lp(-d,-L,np.zeros(len(L)),np.vstack((E,b)),np.r_[np.zeros(len(E)),1])
        if sol.success and sol.fun < -1.e-8:
            return rational_ray(L,E,sol.x)
    if cert(L,E): return 'bare'
    if cert(L,E,d): return 'weak'
    L=np.vstack((L,g['c']))
    for it in range(2*n+1):
        if cert(L,E) or cert(L,E,d):
            return 'cap' if it==0 else 'cond'+str(it)
        x=optimize()
        if x is None:
            return 'unknown'
        assert d@x>0
        prod=(g['y']@x)*(g['s']@x)
        for i in sorted(range(n),key=lambda i:-prod[i]):
            if prod[i]==0: return 'open'
            u,v=g['y'][i],g['s'][i]
            if cert(L,np.vstack((E,v))):
                E=np.vstack((E,u))
                break
            if cert(L,np.vstack((E,u))):
                E=np.vstack((E,v))
                break
        else:
            return 'open'
    raise AssertionError

def named():
    yield from controls()[5:]
    yield from a20.cases()
    for i,A in enumerate(a17.small_primes()):
        yield 'small'+str(i),3,A
    for r in (8,9,10,12,16):
        yield 'prime'+str(r),3,a20.prime17(r)
    for name,q,K in a20.supports():
        yield name+str(q),q,a20.support(K)

def mutations():
    rng=np.random.default_rng(2020)
    seen=set()
    Z=dict(a17.fixtures())['Relax14']
    for _ in range(240):
        A=mutate(Z,3,rng,np.ones(14))
        if not prime(A) or not reach(A,13).all() or A.tobytes() in seen:
            continue
        seen.add(A.tobytes())
        assert saturated(A,3)
        yield 'mut'+str(len(seen)),3,A
    assert len(seen)==35

def old():
    rng=np.random.default_rng(200314)
    for q in (3,4):
        for n in range(15,41):
            for j in range(3):
                yield 'T20_%d_%d'%(n,j),q,a20.random_prime(n,q,rng,False)
    rng=np.random.default_rng(20311)
    for _,q,A in a20.cases():
        for _ in sorted({(3,1),(q,q-2),(q,1)}):
            list(a20.digs(A,rng))
    for q in (3,4):
        for n in range(12,29):
            for j in range(3):
                A=a20.random_prime(n,q,rng,q==3)
                yield 'D20_%d_%d'%(n,j),q,A
                list(a20.digs(A,rng))

def screen(tag,graphs,detail=False):
    stats={'V':Counter(),'Q':Counter()}
    seen=set()
    for name,q,A in graphs:
        key=q,A.tobytes()
        if key in seen: continue
        seen.add(key)
        assert free(A,q)
        out=[]
        for kind in stats:
            result=analytic_sink(A,q,kind) if tag=='extra20' and not min(A.sum(1)) else column(A,q,kind)
            stats[kind][result]+=1
            out.append(result)
        if detail or {'open','unknown'}.intersection(out):
            print(name,q,len(A),badrows(A),*out,flush=True)
    assert all(not c['open'] and not c['unknown'] for c in stats.values())
    print('moment screens',tag,len(seen),stats,flush=True)


def has_transfer(A):
    F=gap(A)
    return any(np.all(A[:,i]<=A[:,j]) and np.all(F[j]<=F[i]) for i,j in zip(*A.nonzero()))

def fresh():
    rng=np.random.default_rng(23073)
    for q in (3,4,5):
        for n in (15,19,23,27,31,35,39):
            cand=[]
            for _ in range(54):
                A=saturate(interval(n),q,rng)
                if prime(A) and not has_transfer(A):
                    cand.append(A)
            cand.sort(key=lambda A:(badrows(A)>0,a17.triangle_count(A)),reverse=True)
            for j,A in enumerate(cand[:4]):
                assert reach(A,n-1).all() and saturated(A,q)
                yield 'trans%d.%d'%(n,j),q,A
    for name,q,A in list(controls()[5:7])+[controls()[22]]+[
            ('paley',k,a14.paley(k)) for k in (3,4,5)]+[
            ('4x7',3,lex(interval(4),[interval(7,2)]*4)),
            ('Relax',3,dict(a17.fixtures())['Relax14'])]:
        for i in range(15):
            C=mutate(A,q,rng,rng.exponential(1/len(A),len(A)))
            if reach(C,len(C)-1).all():
                yield name+str(i),q,C

def exact_dual(A,q,kind):
    n=len(A); g=system(A,q,kind)
    L=np.vstack((g['t'],g['y'],g['s'],g['b'])); E=g['f']
    cost=g['y'].sum(0)
    r=lp(cost,-L,np.zeros(len(L)),np.vstack((E,g['b'])),np.r_[np.zeros(n),1])
    assert r.success
    x=rational_ray(L,E,r.x)
    Y=R(cost@x,x[0])
    target=Y.denominator*cost-Y.numerator*g['b'][0]
    V=np.vstack((g['s'],E))
    s=lp([1]*n+[0]*n,V.T,target,bounds=[(0,None)]*n+[(None,None)]*n)
    assert s.success
    w,m=a17.recover_dual(V,target,s.x,n)
    assert max(w@V-m*target)<=0 and min(w[:n])>=0
    assert sum(w[:n])==m*Y.numerator
    # Also verify the fixed solutions printed in the note, independently
    # of which optimal LP basis the solver happens to return.
    b=3 if kind=='V' else 69072
    e=np.eye(n,dtype=np.int64)
    if kind=='V':
        t=b*e[[3,8,9,10,11,12,13]].sum(0)
        y=e[5]+e[7]
        beta=2*e[9]; alpha=-e[8]+e[10]-e[12]
    else:
        t=[0,6300,0,7872,5572,1596,3256,0,18312,19617,16485,19617,16485,14136]
        y=[0,0,5880,0,6832,0,6376,21204,0,0,0,0,0,10962]
        beta=28328*e[9]+22926*e[13]
        alpha=[-31752,-66528,48384,-27216,-18144,54432,-63504,104328,
               -14112,23593,21207,9429,-21285,-26736]
    z=np.r_[b,t,y].astype(object)
    assert min(L@z)>=0 and not any(E@z) and min(g['c']@z)>=0
    assert sum(beta)==sum(y)==Y*b and min(beta)>=0
    assert max(np.r_[beta,alpha].astype(object)@V+sum(y)*g['b'][0]-b*cost)<=0
    assert y[7]>0 and g['s'][7]@z>0
    print('dual',kind,Y,'den',m*Y.denominator,'beta,alpha',w.tolist(),'primal',x.tolist(),flush=True)


def adversaries():
    rng=np.random.default_rng(23017)
    base=dict(a17.fixtures())['Relax14']
    for q in (3,4,5):
        for n in range(q+2,q+15):
            H=np.triu(np.ones((n-q,n-q),dtype=np.int64),1)
            for J in (H,interval(n-q,(n-q-1)//q)):
                A=lex(interval(q+1),[J]+[interval(1)]*q)
                yield 'block'+str(n),q,A
                for _ in range(5):
                    T=mutate(A,q,rng,rng.random(n))
                    if reach(T,n-1).all():
                        yield 'change'+str(n),q,T
    for A in (base,base.T,lex(base,[interval(4) if i in (0,7) else interval(1) for i in range(14)])):
        for _ in range(190):
            Z=mutate(A,3,rng,rng.exponential(.1,len(A)))
            if reach(Z,len(Z)-1).all():
                yield 'adv',3,Z
    for _ in range(90):
        choices=rng.choice([1,1,1,2,4,7],4)
        Z=lex(interval(4),[a20.path(k) if k<3 else interval(k,(k-1)//3) for k in choices])
        T=mutate(Z,3,rng,rng.exponential(.15,len(Z)))
        if reach(T,len(T)-1).all():
            yield 'multi',3,T


def sign(v):
    return int(v>0)-int(v<0)

def surd_sign(a,b,t):
    # sign(a+b sqrt(t))
    assert t>=0
    if not t or not b: return sign(a)
    if not a or sign(a)==sign(b): return sign(b)
    return sign(a)*sign(a*a-b*b*t)

def ball(A,z,capped):
    """Exact q-free-independent support function (a - sqrt(d))/m, in raw units.
    The returned m still needs the factor sum(z)^2 for probability units."""
    n=len(z); N=sum(map(int,z)); D=sum(int(w)**2 for w in z)
    a=list(map(int,A.astype(object)@np.asarray(z,dtype=object)))
    h=[N-int(w) if capped else N for w in z]
    order=sorted([i for i in range(n) if h[i]],key=a.__getitem__)
    assert n>=2 and sum(h)>=N
    if n*D==N*N:
        assert all(n*v>=N for v in h)
        return N*sum(a),0,n
    # Minimum norm on the face of linear minimizers.
    M=N; cost=0; used=0
    for level in sorted(set(a[i] for i in order)):
        J=sorted([i for i in order if a[i]==level],key=h.__getitem__)
        while J and len(J)*h[J[0]]<M:
            j=J.pop(0)
            M-=h[j]; cost+=level*h[j]; used+=h[j]**2
        if J:
            if M*M<=len(J)*(D-used):
                return cost+level*M,0,1
            break
    # An active sphere. Outside the greedy case at most one positive cap
    # can bind. Check all affine KKT inequalities in the quadratic field.
    for j in [None]+[i for i in order if h[i]**2<D]:
        W=0 if j is None else h[j]
        M=N-W; V=D-W*W
        fixed=0 if j is None else W*a[j]
        free=[i for i in order if i!=j]
        S=T=0
        for m,i in enumerate(free,1):
            S+=a[i]; T+=a[i]**2
            L=m*V-M*M; H=m*T-S*S
            if L<=0 or H<=0: continue
            def cmp(k,u):
                return surd_sign((M-m*u)*H,S-m*a[k],L*H)
            if cmp(i,0)<0 or (m<len(free) and cmp(free[m],0)>0): continue
            if j is not None and cmp(j,W)<0: continue
            if any(cmp(k,h[k])>0 for k in free[:m]): continue
            assert L*H<=(m*fixed+M*S)**2
            return m*fixed+M*S,L*H,m
    raise AssertionError((z,a,h,capped))

def ball_checks():
    rng=np.random.default_rng(23033)
    stats=Counter()
    for name,q,A in named():
        if badrows(A)==0: continue
        n=len(A)
        for z in [*a20.digs(A,rng),np.r_[1000,np.ones(n-1,dtype=int)]]:
            z=np.asarray(z,dtype=object)
            N=sum(z); D=z@z; G=z@gap(A)@z; h=q-2
            assert min(z)>0
            stats['profiles']+=1
            for cap in (True,False):
                a,d,m=ball(A,z,cap)
                cmp=surd_sign(h*a-m*G,-h,d)
                tag='cap' if cap else 'free'
                stats[tag,cmp]+=1
                sharp=surd_sign(q*h*(a*a+d)-m*m*G*(N*N-D),-2*q*h*a,d)
                if sharp<=0: stats[tag,'sharp']+=1
                if not cap and cmp<=0:
                    assert sharp<=0
            if q*G>=h*(N*N-D):
                assert sharp<=0
    for n in range(2,15):
        for _ in range(20):
            A=np.triu(rng.integers(0,2,(n,n)),1)
            z=rng.integers(0,12,n)
            if not sum(z): z[0]=1
            ball(A,z,True); ball(A,z,False)
    print('ball',dict(stats),flush=True)

def paired_screen(A,q):
    # Test one orientation as the one of smaller mass. No PSD assumption.
    g=system(A,q,'V'); t,y,s,f,d=[g[k] for k in ('t','y','s','f','d')]
    b=g['b']; h=q-2
    L=np.vstack((b,t,y,d,t-y,-f,
                 q*d+f.sum(0),2*(q-1)*(q*b-t.sum(0))-q*h*d))
    if min(A.sum(0))>0:
        L=np.vstack((L,b-t,d+f))
    return cert(L,s) or cert(L,s,d[0])

def paired_checks():
    stats=Counter()
    for name,q,A in named():
        ok=paired_screen(A,q) and paired_screen(A.T,q)
        stats['all' if ok else 'open']+=1
        if not ok: print('paired unresolved',name,q,flush=True)
    assert stats==Counter({'all':97})
    print('paired screens',stats,flush=True)



def marked():
    A=masks((1218,2372,4737,1232,2400,4744,3108,4626,2061,4115,294,525,1283))
    n=len(A); q=3
    assert not free(A,q) and (A.sum(1)==4).all()
    H=sp.Matrix(gap(A)+3*A.T@A)
    k=sp.Matrix(A.sum(0))
    J=(H.row_join(-3*k)).col_join((-k.T).row_join(sp.Matrix([[n-1]])))
    t=sp.Symbol('t')
    def poly(M):
        return sp.Poly(M.charpoly(t).as_expr().subs(t,-t)*(-1)**M.rows,t)
    f=poly(J); g=poly(H)
    l,r=sp.Rational(576,1000),sp.Rational(577,1000)
    assert f.count_roots(0,1)==f.count_roots(l,r)==1 and f.eval(l)*f.eval(r)<0
    assert not g.count_roots(l,r)
    # Vector of numerators for the equations (H+tI)u=3k.
    W=(H+t*sp.eye(n)).to_DM()
    N,d=W.solve_den((3*k).to_DM())
    for i,z in enumerate(sp.ones(n,1)*sp.sympify(W.domain.to_sympy(d))-sp.Matrix(A)*N.to_Matrix()):
        p=sp.Poly(z,t); v=sp.Poly(W.domain.to_sympy(d),t)
        if p.eval(l)*v.eval(l)<0 and not p.count_roots(l,r) and not v.count_roots(l,r):
            print('Marked13 unique root',l,r,'negative y index',i,flush=True)
            return
    raise AssertionError


def continuous(A,q,z,K=None):
    n=len(A); h=q-2
    z=np.array([int(a) for a in z],dtype=object); N=sum(z)
    assert min(z)>=0 and N>0
    if K is None:
        d=q; M=(q*A+np.eye(n,dtype=np.int64)).astype(object)
    else:
        d=lcm(*(R(u).denominator for u in K.flat))
        M=np.array([[int(R(u)*d) for u in row] for row in K],dtype=object)
        assert min(M.flat)>=0 and max((q*M-d*(q*A.astype(object)+np.eye(n,dtype=int))).flat)<=0
        assert np.array_equal(A,a20.support(M))
    levels=M@z
    L=[min(levels[j] for j in np.flatnonzero(row)) for row in A+np.eye(n,dtype=int)]
    cost=R(q*(N*N*d-2*(z@levels)),h*d*N*N)
    W=R(q*(z@L),d*N*N)
    cover=R(q*min(levels),d*N)
    assert W>=cover>=0
    if K is None:
        assert cost==R(h*(z@z)+q*(z@gap(A)@z),h*N*N)
    if W*W>cost:
        print('strict continuous witness',A.tolist(),q,z.tolist(),K,flush=True)
        raise AssertionError('negative type value')
    return cost-W*W

def D_checks():
    rng=np.random.default_rng(23031)
    counts=Counter(); zeros=Counter(); sink=Counter()
    def record(tag,q,A,z,v):
        counts[tag,q]+=1
        zeros[tag,q]+=int(v==0)
        sink[tag,q]+=int(badrows(A)>0)
        if v<0:
            print('radius one negative',A.tolist(),q,z.tolist(),optimal(A,q,z),flush=True)
            raise AssertionError
    def inputs():
        for name,q,A in named():
            if name.startswith('prime') and len(A)>103: continue
            yield name,q,A
        for q in (3,4):
            for k in (1,2,3,5):
                H=interval(q*k+1,k)
                yield 'cyclic',q,lex(interval(q+1),[H]*(q+1))
            for n in range(13,30,2):
                A=a20.random_prime(n,q,rng,True)
                yield 'sp',q,A
    seen=set()
    for name,Q,A in inputs():
        for q in (3,4):
            if (q,A.tobytes()) in seen or not free(A,q): continue
            seen.add((q,A.tobytes()))
            n=len(A)
            zlist=list(a20.digs(A,rng))
            zlist.append(np.where(np.arange(n)<n//3,10**5,1).astype(np.int64))
            for z in zlist:
                record('limit',q,A,z,continuous(A,q,z))
                w,result=a20.descend(A,q,z,steps=3 if n>42 else 9)
                record('descent',q,A,w,result[0])
                w=w+1
                record('positive',q,A,w,optimal(A,q,w)[0])
    for name,Q,K in a20.supports():
        A=a20.support(K)
        for q in (3,4):
            if q>Q: continue
            assert free(A,q)
            for z in a20.digs(A,rng):
                c=continuous(A,q,z,K)
                assert c>=continuous(A,q,z)
                record('partial',q,A,z,c)
    print('D deterministic',dict(counts),'zeros',dict(zeros),'sinkless',dict(sink),flush=True)
    for q in (3,4):
        for trial in range(26):
            n=13+trial%14
            if trial%4==0:
                A=lex(interval(q+1),[interval(q+1)]*(q+1))
            elif trial%4==1:
                A=a20.random_prime(n,q,rng,True)
            elif trial%4==2:
                A=controls()[5 if q==3 else 21][2]
            else:
                A=saturate(interval(n),q,rng)
            n=len(A)
            z=rng.integers(1,200,n)
            score=1.e9
            for step in range(58):
                H=mutate(A,q,rng,z/sum(z)) if step%3==0 else A
                assert free(H,q)
                x=z.astype(float)
                if step%11==0:
                    x=rng.exponential(1,n)**3
                elif step%4==1:
                    x*=np.exp(rng.normal(0,.9,n))
                else:
                    i,j=map(int,rng.choice(n,2,replace=False))
                    x[i],x[j]=x[i]*(1-(a:=rng.random())),x[j]+a*x[i]
                w=np.maximum(1,np.rint(10**6*x/sum(x))).astype(np.int64)
                if trial%2:
                    v=continuous(H,q,w); mode='anneal limit'
                else:
                    v=optimal(H,q,w)[0]; mode='anneal D'
                record(mode,q,H,w,v)
                value=float(v)
                temp=.012*(.0001**(step/58))
                if value<=score or rng.random()<np.exp(max(-500,(score-value)/temp)):
                    A,z,score=H,w,value
    print('D combined',dict(counts),'zeros',dict(zeros),'sinkless',dict(sink),flush=True)


def solve(M,b):
    H=sp.Matrix(M); f=sp.Matrix(b)
    sol,d=H.to_DM().solve_den(f.to_DM())
    x=np.array([R(int(z),int(d)) for z in sol.to_Matrix()],dtype=object)
    assert (M@x==b).all()
    return x

def q_face(A,q,S):
    n=len(A); h=q-2
    I=np.eye(n,dtype=np.int64); B=I+q*A; L=h*I+q*gap(A)
    active=[i for i in range(n) if i not in S]
    C=B[active]
    block=np.block([[L,-h*C.T],[C,np.zeros((len(C),len(C)),dtype=np.int64)]])
    sol=solve(block,np.r_[np.zeros(n,dtype=int),np.ones(len(C),dtype=int)])
    z=sol[:n]; u=np.zeros(n,dtype=object); u[active]=sol[n:]
    s=B@z-1
    m=sum(u); Z=sum(z); a=z+h*u; B0=q*Z-1
    assert all(u*s==0) and z@L@z==h*m
    assert (B.T@a==B0-s).all() and (L@a==h*(q*m-B@u)).all()
    assert B0**2==1+q*h*m+2*q*(z@s)
    assert a@L@a==h*m*(1+q*h*m)
    w=q//gcd(h,q)
    for i in range(n):
        for v in (z[i],R(u[i])):
            assert gcd(v.denominator,w)==1 and (v.numerator-(i in active)*v.denominator)%w==0
        assert bool(s[i])==(i in S) and bool(u[i])==(i in active)
    return z,u,s


def fractional_screen(A,q,D):
    # A/D is fractional and has zero diagonal.
    n=len(A)
    g=system(A,q,'V')
    b,t,y,d=[g[k] for k in ('b','t','y','d')]
    h=q-2; F=D*(1-np.eye(n,dtype=np.int64))-A-A.T
    f=F@t-q*h*A.T@y
    E=A@t+D*(y-b)
    L=np.vstack((b,t,y,d,t-y,-f,q*D*d+f.sum(0),
                 2*(q-1)*(q*b-t.sum(0))-q*h*d))
    return cert(L,E) or cert(L,E,d[0])

def fractions_and_controls():
    stats=Counter()
    rng=np.random.default_rng(23116)
    for name,q,A in named():
        if len(A)>44: continue
        for C in (A*19,A*rng.integers(13,21,A.shape)):
            assert free((C>0).astype(int),q) and max(C.flat)<=20
            ok=fractional_screen(C,q,20) and fractional_screen(C.T,q,20)
            stats['pass' if ok else 'open']+=1
    assert stats==Counter({'pass':168})
    print('fractional paired',stats,flush=True)
    X=sp.Symbol('X')
    f=X**2-7*X+3
    assert f.subs(X,0)>0>f.subs(X,1)
    assert sp.rem((2-X)**2-1-3*X,f,X)==0
    assert sp.expand(1+(2-X)+X-3)==0
    for fractional in (True,False):
        if fractional:
            a=sp.Rational(37,44); c=sp.Rational(11,16); b=sp.Rational(7,4)
        else:
            a=sp.Integer(1); c=(7-sp.sqrt(37))/2; b=2-c
        assert 0<c<1 and sp.simplify(3-a*(1+b)-c)==0
        assert sp.simplify(b*b-1-3*c)==0
        assert 1+3*a+9*a*a>4 and (3*a+b)**2>4
        C=sp.Matrix(interval(3))*a; e=sp.ones(3,1)
        T=(sp.eye(3)-3*C).row_join(sp.sqrt(3)*e).col_join(
            (sp.sqrt(3)*e.T).row_join(sp.Matrix([[-1]])))
        z=((1+b)*e/(3*sp.sqrt(3))).col_join(sp.ones(1,1))
        for U in (T,T.T):
            assert (U*z-b*z).applyfunc(sp.simplify)==sp.zeros(4,1)
        assert not free(interval(3),3)
    print('both forbidden triangles verified',flush=True)

def face_checks():
    A=masks((14,28,16,16,32,1)); S=[1]
    assert free(A,3) and reach(A,5).all()
    z,u,s=q_face(A,3,S)
    assert list(767*z)==[197,90,50,50,239,176]
    assert list(767*u)==[206,0,110,110,170,236] and list(767*s)==[0,340,0,0,0,0]
    assert sum(u)==R(64,59)
    inv=(sp.eye(6)+3*sp.Matrix(A)).inv()
    T=inv.T*(sp.eye(6)+3*sp.Matrix(gap(A)))*inv
    assert T[1,1]==sp.Rational(9971,7442)>0
    print('slack face curvature',T[1,1],flush=True)
    rng=np.random.default_rng(23009)
    count=0
    for q in range(3,9):
        for n in range(q+1,q+6):
            C=saturate(interval(n),q,rng)
            for m in (0,1,2,n-1):
                q_face(C,q,list(map(int,rng.choice(n,m,replace=False))))
                count+=1
    print('signed Q faces',count,flush=True)


def terminal(A,q,C,f,z,v):
    """Integer charge checks. Each target is contained in a source fiber."""
    n=len(A); V=set(range(n))
    O=[set(map(int,np.flatnonzero(row))) for row in A]
    labels=set(f)
    assert free(A,q) and labels==set(C)
    S={j:{i for i in V if f[i]==j} for j in labels}
    assert sum(map(len,C.values()))==len(set.union(*C.values()))
    assert all(T and len({f[i] for i in T})==1 for T in C.values())
    P=0; R0=M=0; I=0; W=0
    a=A@z+v
    T=int(z@gap(A)@z)//2
    for j in labels:
        X=set.union(*(O[k] for k in C[j]))-C[j]
        p=sum(int(z[k]) for k in S[j]); P+=p*p
        I+=sum(int(z[i]*z[k]) for i in S[j] for k in S[j] if i<k and gap(A)[i,k])
        for i in S[j]:
            assert C[j]<=O[i] or (not O[i] and C[j]=={i})
            assert not X & O[i]
            U=set.union(*(O[k] for k in (O[i]|{i}) & S[j]))-S[j]
            assert not U & X and not X & S[j]
            R0+=sum(int(z[i]*z[k]) for k in X)
            M+=sum(int(z[i]*z[k]) for k in U)
            W+=int(z[i])*min(int(a[k]) for k in O[i]|{i})
    N=int(sum(z)); K=(N*N-P)//2; delta=T-I
    assert delta<=K and R0<=(2 if q==3 else 1)*delta
    assert R0+M<=K+(q==3)*delta
    c=q*(q-2)
    assert c*min(M,R0)**2<=4*K*delta
    assert c*W*W<=N*N*(c*int(v@v)+2*T)

def block_graph(q,k):
    # root, cycle, three labels, two labels, then extra singleton if q=4
    n=1+k+5+q-3
    A=np.zeros((n,n),dtype=np.int64)
    g=k+1; h=g+3
    A[0,1:k+1]=1; A[1:k+1,1:k+1]=interval(k)
    A[1:k+1,g]=1
    for i in range(1,k+1): A[i,g+1+i%2]=1
    A[g,h:h+2]=1; A[g+1,h]=A[g+2,h+1]=1
    A[h:h+2,(h+2)%n]=1
    if q==4: A[-1,0]=1
    f=[1]+[g]*k+[h,h,h+1]+[(h+2)%n]*2+([0] if q==4 else [])
    C={j:{j} for j in f}; C[1]=set(range(1,k+1))
    assert free(A,q) and reach(A,n-1).all() and badrows(A)==1
    return A,C,f

def fibers():
    rng=np.random.default_rng(23018)
    c=Counter()
    for q in (3,4):
        for k in range(q+1,q+9):
            A,C,f=block_graph(q,k)
            c[q,'prime']+=int(prime(A))
            for _ in range(5):
                z,v=rng.integers(1,35,(2,len(A)))
                terminal(A,q,C,f,z,v); c[q,'block']+=1
        for n in range(5,30):
            A=np.triu(rng.integers(0,2,(n,n)),1)
            for H in (A,interval(n,(n-1)//q)):
                H=H.astype(np.int64)
                B=H*(H@H.T==0)
                f=[int(np.flatnonzero(row)[0]) if row.any() else i for i,row in enumerate(B)]
                C={i:{i} for i in f}
                terminal(H,q,C,f,*rng.integers(0,30,(2,n))); c[q,'ordinary']+=1
    for k in range(4,22,2):
        A=np.zeros((k+4,k+4),dtype=np.int64)
        A[0,1:k+1]=1; A[1:k+1,1:k+1]=interval(k)
        for i in range(1,k+1): A[i,k+1+i%2]=1
        A[k+1:k+3,-1]=1; A[-1,0]=1
        assert free(A,3) and reach(A,k+3).all() and badrows(A)==1
        assert all(not A[np.ix_(row>0,row>0)].any() for row in A[1:])
        # Independent integer dual of the cycle-root inequality.
        g=system(A,3,'V')
        L=np.vstack([g[t] for t in ('b','t','y','s')])
        assert cert(L,g['f'],g['d'][0])
        c['cycle root']+=1
    print('fiber and cycle checks',c,flush=True)


def replay17():
    # Local function with a copied global dictionary. Capture every annealer
    # score, including repeats, without changing the imported module.
    from types import FunctionType
    series=[]
    def capture(A,F,q,x):
        series.append(('anneal17',q,A.copy()))
        return a14.exact_score(A,F,q,x)
    def finalists(graphs,q):
        assert len(graphs)==22
        series.extend(('final17',q,A.copy()) for A in graphs.values())
    fn=a17.adversary
    FunctionType(fn.__code__,dict(fn.__globals__,exact_score=capture,interior_trials=finalists))()
    yield from series

def replay20():
    rng=np.random.default_rng(171)
    for k in range(600):
        n=int(rng.integers(4,16))
        A=np.triu((rng.random((n,n))<rng.uniform(.2,1)).astype(np.int64),1)
        if not A.sum(): continue
        if k%2:
            A=saturate(interval(n),4,rng) if n>4 else A
            A=A*(rng.random((n,n))<rng.uniform(.55,1))
        if not A.sum(): continue
        yield 'extra20',4,A
        list(a20.digs(A,rng))
    for name,q,A in a20.cases():
        if badrows(A): yield 'also3',3,A
        yield 'D3',3,A
    yield 'chain',4,masks([30,4,8,16,32,66,128,1])

def analytic_sink(A,q,kind):
    i=int(np.argmin(A.sum(1)))
    assert not A[i].any()
    g=system(A,q,kind)
    if kind=='Q':
        assert (g['s'][i]+g['c'][i]==0).all() and gap(A).min()>=0
    else:
        assert (g['s'][i]==g['y'][i]-g['b'][0]).all()
    return 'sink'


def control_moments():
    for name,q,A in controls()[:5]:
        n=len(A); h=q-2; d=int(A[0].sum()); g=n-1-2*d
        assert min(A.sum(0))==max(A.sum(0))==min(A.sum(1))==max(A.sum(1))==d
        assert not free(A,q) and n<1+q*d
        for kind in ('V','Q'):
            if kind=='Q':
                b=h*(1+q*d)**2; t=h*(1+q*d); y=h+q*g
            else:
                b=g+q*h*d*d; t=q*h*d; y=g
            v=np.array([b]+[t]*n+[y]*n,dtype=object)
            G=system(A,q,kind)
            assert not any(G['f']@v) and not any(G['s']@v)
            L=np.vstack([G[key] for key in ('b','t','y','s','c','d')])
            assert min(L@v)>=0 and n*y<b
            M=np.outer(v,v)
            assert M[0,0]==b*b and sum(M[0,n+1:])<b*b
            assert (G['f']@M==0).all() and min(np.outer(L@v,L@v).flat)>=0
    print('10 forbidden rank-one controls',flush=True)

def diagnostics():
    # Check both symmetric response matrices including their price identities.
    count=Counter()
    for name,A in a17.fixtures():
        q=3; n=len(A)
        a=sp.Matrix(A); e=sp.ones(n,1); I=sp.eye(n)
        B=I+q*a; F=sp.Matrix(gap(A)); K=B.inv(method='DM')
        p=K*e; lam=K.T*e; P=sum(p)
        T=K.T*(I+q*F)*K
        assert T==q*lam*lam.T-K-K.T
        assert T*e==(q*P-1)*lam-p
        assert sum(T*e)==q*P**2-2*P
        H=F+q*a.T*a
        if not H.det(method='domain-ge'): continue
        W=q*H.inv(method='DM')*a.T
        C=I-a*W
        assert C==C.T and F*W==q*a.T*C
        alpha=-W*e/q; beta=C*e
        assert F*alpha+a.T*beta==sp.zeros(n,1) and beta-q*a*alpha==e
        count['response']+=1
    print('exact price matrices',dict(count),flush=True)
    for kind in ('V','Q'):
        exact_dual(dict(a17.fixtures())['Relax14'],3,kind)

def main():
    diagnostics()
    control_moments()
    face_checks()
    fibers()
    marked()
    paired_checks()
    fractions_and_controls()
    ball_checks()
    for tag,source in [('named',named),('mutations',mutations),('old',old),
                       ('fresh',fresh),('adv',adversaries),('extra20',replay20),('anneal17',replay17)]:
        screen(tag,source())
    D_checks()
    print('All Turn 23 Track A checks passed.',flush=True)


def double_packing(A,q):
    n=len(A); h=q-2
    B=np.eye(n,dtype=np.int64)+q*A
    C=np.vstack((B,B.T))
    sol=lp(-np.ones(n),C,np.ones(2*n))
    assert sol.success
    I=np.eye(n+1,dtype=np.int64)
    L=np.vstack((I,I[0]-C@I[1:]))
    w=rational_ray(L,np.zeros((1,n+1),dtype=np.int64),np.r_[1,sol.x])
    den=w[0]; w=w[1:]
    if sum(w)>=den:
        assert min(w)>=0 and max(C@w)<=sum(w)
        assert min((gap(A)-h*A.T)@w)>=0
        for kind in ('V','Q'):
            g=system(A,q,kind)
            chk=h*w@g['s']-w@g['f']+h*sum(w)*g['d'][0]
            assert max(chk)<=0
        return True
    s=lp(np.ones(2*n),-C.T,-np.ones(n))
    assert s.success
    t=np.eye(2*n+1,dtype=np.int64)
    U=np.vstack((t,C.T@t[1:]-t[0]))
    z=rational_ray(U,np.zeros((1,len(t)),dtype=np.int64),np.r_[1,s.x])
    assert sum(z[1:])<z[0] and sum(z[1:])*den==sum(w)*z[0]
    return False

def pack_tests():
    c=Counter()
    for name,q,A in named():
        if len(A)>44: continue
        ok=double_packing(A,q)
        if not ok and c[False]<10: print('double packing fails',name,q,flush=True)
        c[ok]+=1
    print('double packing',dict(c),flush=True)
    assert c==Counter({True:40,False:44})
    q,b,t=sp.symbols('q b t')
    u=q*t-1; P=1+q*(q-2)*t
    assert sp.expand(P-u*u-q*q*t*(1-t))==0
    assert sp.expand(P-b*(q-1)+u*(b+1-q)-q*(1-t)*(1-b))==0

if __name__=='__main__':
    pack_tests()
    main()
