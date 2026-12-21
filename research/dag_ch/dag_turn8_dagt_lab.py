"""Turn 8. Guided search plus exact arithmetic replay. No writes or remote services.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn8_dagt_lab.py
"""
import math
from random import Random
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize, linprog
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM
from dag_controls import masks, interval, lex, controls, circulant
from dag_turn7_dagt_lab import (enc, reach, prime, saturated, mutate, exact, solve,
                               hard, wrap, perron_bounds, two_sided, boundary)

ONE = interval(1)
BEST = masks((14848,13317,10241,4119,8198,29,186,52,744,208,928,1856,3712,7424))
PRIME = masks((800,837,33,327,650,16,36,332,96,448))
CROWN = next(a for name,q,a in hard() if name=='crown5')
KILLER = wrap(wrap(CROWN,3,2),3)

def free(a,q):
    b = enc(a)
    return np.array_equal(a,masks(b)) and all(not reach(b,i,q)>>i&1 for i in range(len(a)))

def named():
    yield from controls()[5:]
    for name,a in [('Best14',BEST),('Prime10',PRIME),('crown',CROWN),('killer28',KILLER)]:
        yield name,3,a

def allowed(a,k=1):
    c = np.eye(len(a),dtype=bool)
    for _ in range(k):
        c |= c@a.astype(bool)
    return c

def score(a,q,x,k=1):
    """Return unnormalized J and the exact winning rows for any rational vector."""
    x = np.array([Q(u) for u in x],object)
    assert min(x)>=0
    t = x+q*(a.astype(object)@x)
    m = np.array([min(t[row]) for row in allowed(a,k)],object)
    return x@(t+(q-2)*m)-(q-1)*sum(x)**2,t,m

def gram_value(a,q,U):
    """Worst common-P trace pairing on a Gram matrix UU^t, allowing signed columns."""
    U = np.array(U,object)
    G = U@U.T
    C = G+q*(G@a.T)
    return C.trace()+(q-2)*sum(min(row[mask]) for row,mask in zip(C,allowed(a)))-(q-1)*G.sum()

def smooth_step(a,q,x,k=1,steps=25):
    n = len(x)
    b = np.eye(n)+q*a
    mask = allowed(a,k)
    h = q-2
    best = -1e100
    for j in range(steps):
        t = b@x
        arg = np.where(mask,t,np.inf).argmin(axis=1)
        val = x@(t+h*t[arg])-(q-1)
        if val>best:
            best,save = val,x
        grad = t+h*t[arg]+b.T@(x+h*np.bincount(arg,weights=x,minlength=n))
        z = x+(.12/(q*h*(j+1)**.75))*(grad-grad.mean())
        y = np.sort(z)[::-1]
        z -= max((y.cumsum()-1)/np.arange(1,n+1))
        x = np.maximum(z,0)
        x /= x.sum()
    return best,save

def qp(a,q,x,k=1):
    """Auxiliary m coordinates turn the nonsmooth search into a linearly constrained QP."""
    n,h = len(x),q-2
    b = np.eye(n)+q*a
    rows,cols = np.nonzero(allowed(a,k))
    G = np.column_stack((b[cols],-np.eye(n)[rows]))
    c = np.r_[np.ones(n),np.zeros(n)]
    def obj(w):
        u,v = w[:n],w[n:]
        return -u@(b@u+h*v),-np.r_[(b+b.T)@u+h*v,h*u]
    z = np.r_[x,np.where(allowed(a,k),b@x,np.inf).min(axis=1)]
    cons = [dict(type='eq',fun=lambda w:c@w-1,jac=lambda w:c),
            dict(type='ineq',fun=lambda w:G@w,jac=lambda w:G)]
    res = minimize(obj,z,jac=True,method='SLSQP',constraints=cons,bounds=[(0,None)]*(2*n),
                   options=dict(ftol=1.e-11,maxiter=120))
    u = np.maximum(res.x[:n],0)
    u /= sum(u)
    return u

def gram_search(a,q,rng,rank=3,steps=90):
    """Search PSD trace separators for fixed NSD by optimizing a Gram factor."""
    n,h = len(a),q-2
    b = np.eye(n)+q*a
    mask = allowed(a)
    u = rng.normal(size=(n,rank))
    u -= u.mean(axis=0)
    u /= np.linalg.norm(u)
    best = -1e99
    for j in range(steps):
        v = b@u
        mat = u@v.T
        arg = np.where(mask,mat,np.inf).argmin(axis=1)
        J = v+h*v[arg]-(q-1)*u.sum(axis=0)
        val = (u*J).sum()
        if val>best:
            best,save = val,u
        w = u.copy()
        np.add.at(w,arg,h*u)
        grad = J+b.T@w-(q-1)*u.sum(axis=0)
        u = u+.18*(grad-2*val*u)/(q*(j+1)**.6)
        u /= np.linalg.norm(u)
    return best,save

def try_x(a,q,u,k=1):
    w = [int(max(0,round(t*10**8))) for t in u]
    if not sum(w):
        return None
    return score(a,q,w,k)[0]/sum(w)**2,w

def global_guide(a,q,obj):
    n,h = len(a),q-2
    b = np.eye(n)+q*a
    u = np.ones(n)
    p,r = np.linalg.solve(b,u),np.linalg.solve(b.T,u)
    if min(min(p),min(r))<1e-10:
        return -1.-min(10,np.maximum(-p,0).sum()+np.maximum(-r,0).sum()),None
    z,zs = q*p.sum()-1-b.T@p,q*p.sum()-1-b@r
    N = np.diag(z)-h*b*p
    W = (b*p)*r[:,None]
    L = np.block([[np.diag(r*zs),-h*W],[-h*W.T,np.diag(p*z)]])
    if obj==0:
        v = -n*np.linalg.eigvalsh((p[:,None]*N+N.T*p)/2)[0]
    elif obj==1:
        v = -n*np.linalg.eigvalsh(L)[0]
    elif obj==2:
        U = np.r_[zs,z]>h
        if U.all():
            v = -min(z.min(),zs.min())+h-.1
        else:
            d = L.sum(1)[U]
            v = -L.sum()+(d@np.linalg.solve(L[U][:,U],d) if U.any() else 0)
    elif obj==3:
        C = b*(h*p/z)
        v = max(C@(C@(C@u)))-1
    elif obj==4:
        v = h*(p@(1/z))-1
    else:
        v = max(np.linalg.eigvals(b*(h*p/z)).real)-1
    return float(v),bool(max(abs(p-r))>1.e-9)

def global_sa(q,steps):
    """Uphill proposals break short returns and resaturate. Keep positive skew primes."""
    out = set()
    for n in ([10,11,14,17,20] if q==3 else [11,15,19,23,27]):
        for obj in range(6):
            g = Random(842601*q+n*100+obj)
            k = (n-1)//q
            a = enc(circulant(n,[*range(1,k),k+1]) if n%q==q-1 else PRIME)
            if q==3 and n==14:
                a = enc(BEST)
            val = -.5
            for it in range(steps):
                b = mutate(a,q,g)
                s,skew = global_guide(masks(b),q,obj)
                if skew and prime(b):
                    out.add(b)
                elif skew is not None:
                    s -= .4
                temp = .38*(.012/.38)**((it%240)/240)
                if s>=val or g.random()<math.exp((s-val)/temp):
                    a,val = b,s
    return sorted(out)

def joint_sa(q,steps):
    rng = np.random.default_rng(81272+q)
    py = Random(8390+q)
    hits = {}
    def add(a,value,w):
        key = enc(a)
        if key not in hits or hits[key][0]<value:
            hits[key] = value,w
    for n in ([7,10,11,13,14,16,17,19,22] if q==3 else [9,11,13,15,17,19,21,23,25]):
        k = (n-1)//q
        base = circulant(n,[*range(1,k),k+1]) if n%q==q-1 else interval(n,k)
        if q==3 and n==10:
            base = PRIME
        if q==3 and n==14:
            base = BEST
        for it in range(steps):
            if it%100==0:
                a = base
                u = rng.dirichlet(np.ones(n))
                val = -99.
            b = masks(mutate(enc(a),q,py))
            if it%7==0:
                start = rng.dirichlet(np.full(n,.6))
            else:
                start = u*rng.lognormal(0,.25,n)+rng.random(n)*.01
                start /= start.sum()
            s,x = smooth_step(b,q,start,steps=9)
            if it%50==0 or s>1.e-8:
                x=qp(b,q,x)
                s,_ = smooth_step(b,q,x,steps=1)
            if it%20==0 or s>1.e-8:
                add(b,s,x)
            temp=.11*(.002/.11)**((it%100)/100)
            if s>=val or py.random()<math.exp((s-val)/temp):
                a,u,val=b,x,s
    return hits

def subgraphs(q,steps,pool):
    rng = Random(848888+q)
    core = [interval(q+1),interval(q+2),interval(2*q+1,2),interval(q+1,0)]
    core += [masks(a) for a in pool if len(a)<=16]
    if q==3:
        core += [PRIME,BEST,CROWN,KILLER]
    roots = [interval(q*k+1,k) for k in (1,2,3)]+[interval(q+2)]
    leaves = [ONE]*5+[interval(j,0) for j in (2,5,9)]+[interval(q+1),interval(q+2),interval(2*q+3,2)]
    keep = {}
    for obj in range(6):
        for it in range(steps):
            if it%24==0:
                a,val = rng.choice(core),-10.
            base = rng.choice(roots) if rng.random()<.78 else rng.choice(core)
            blocks = [ONE]*len(base)
            for _ in range(rng.randrange(4)):
                blocks[rng.randrange(len(base))] = rng.choice(leaves)
            blocks[rng.randrange(len(base))] = rng.choice(core) if len(a)>34 or rng.random()<.38 else a
            b = lex(base,blocks)
            if len(b)>58:
                continue
            s,skew = global_guide(b,q,obj)
            if skew is None:
                continue
            if s>=val or rng.random()<math.exp((s-val)/(.01*(.0001**((it%24)/24)))):
                a,val=b,s
            if not skew and abs(s)<1.e-10:
                continue
            key = obj,len(b)//10
            if key not in keep or s>keep[key][0]:
                keep[key]=(s,enc(b))
            if it%47==0 or s>1.e-9:
                keep[obj,it,'test']=(s,enc(b))
    return sorted(set(b for s,b in keep.values()))


def a2(B,p,z,h):
    """Rational diagonal dominance certificate after scaling N+N* by a positive vector."""
    n=len(p)
    N = np.diag(z)-h*B*p
    M = N*p[:,None]+N.T*p
    if all(z==h):
        assert all(M.sum(1)==0)
        return Q(0)
    # Perron vector proposal, followed by exact comparisons.
    d = M.diagonal()
    assert min(d)>0
    T = np.eye(n)-np.asarray(M/d[:,None],float)
    ev,w = np.linalg.eig(T)
    v = np.array([max(1,int(x*2**55)) for x in abs(w[:,ev.real.argmax()].real)],object)
    if min(M@v)<=0:
        v=solve(M,[1]*n)
    assert min(v)>0 and min(M@v)>0
    return min((M@v)/(d*v))

def schur(B,p,r,z,zs,h):
    v = np.r_[r*zs,p*z]
    W = (B*p)*r[:,None]
    D = np.block([[np.diag(r*zs),-h*W],[-h*W.T,np.diag(p*z)]])
    upper = np.r_[zs,z]>h
    if upper.all():
        return None
    w = np.array([Q(1)]*len(v),object)
    if upper.any():
        E = D[upper]/np.r_[r,p][upper,None]
        w[upper] = solve(E[:,upper],-E[:,~upper].sum(1))
    assert min(w)>=0 and max(w)<=1 and all((D@w)[upper]==0)
    t = w@D@w
    assert t==2*sum(p)*(h+2)*(sum(p)-1)-(1-w)@D.sum(1)
    return t

def global_check(a,q,deep=False,negative=False):
    assert free(a,q)!=negative
    B,p,r,z,zs = exact(a,q)
    h = q-2
    C = B*(h*p/z)
    ex = 1-max(C@(C@C.sum(1)))
    b0=C.sum(1)-1
    assert all(C@(C@C.sum(1))-1==b0+C@b0+C@(C@b0))
    if sum(p)>1:
        # Exact bracket in the persistent-row limit (25), seed units t=1.
        m=q+1
        d=sum(p)-1
        u=(-q)**m
        k=Q(m*u,u-1)
        coeff=[Q(u-(-q)**(m-j),u-1) for j in range(1,h+1)]
        Dinf=d+k*d*d/(m*(1-Q(1,m*m)))
        cost=sum(coeff)*coeff[0]*d*d/(1-Q(1,m*m))+Q(q**3,m*m-1)*Dinf
        assert min(B@(p*(z-h)))+cost>0 and min(B.T@(r*(zs-h)))+cost>0
    _,scalar = boundary(B,p,z,h)
    a3 = 1-h*(p@(1/z))
    joint = schur(B,p,r,z,zs,h) if deep else None
    lo,hi = perron_bounds(B,p,z,h)
    if negative:
        assert lo>1 and ex<0 and scalar<0 and joint<0 and a3<0 and sum(p)<1
        return
    norm = 1-two_sided(B,p,r,z,zs,h)
    m,mr = a2(B,p,z,h),a2(B.T,r,zs,h)
    out = (ex,m,mr,norm,scalar,joint,a3,1-hi)
    assert all(s is None or s>=0 for s in out),(q,enc(a),out)
    return out

def summarize(tag,items,deep=False,sa=False):
    least = [None]*8
    count=ties=inactive=0
    for name,q,a in items:
        if sa:
            assert prime(enc(a)) and saturated(enc(a),q)
            b,p,r,z,zs = exact(a,q)
            assert any(p!=r)
        vals=global_check(a,q,deep)
        count+=1
        ties+=vals[0]==0
        inactive+=vals[4] is None
        for j,s in enumerate(vals):
            if s is not None and (least[j] is None or s<least[j][0]):
                least[j]=(s,name)
    print(tag,'count,T3 ties,empty L',count,ties,inactive,'minima floors 1e18',
          [(int(v[0]*10**18//1),v[1]) if v else None for v in least],flush=True)

def gram_replay(a,q,rng,steps=250):
    best=None
    for rank in (1,2,4):
        val,u=gram_search(a,q,rng,rank,steps)
        if val<=1e-8:
            continue
        w=np.rint(u*10**6).astype(int)
        v=gram_value(a,q,w)
        if v>0:
            return rank,v
    return best

def replay_j(a,q,x,k=1):
    assert free(a,q)
    val,w=try_x(a,q,x,k)
    assert val<=0,(enc(a),q,w,k,val)
    return val

def fixed_examples():
    for q,w in [(3,[1,0,-1,0,1,0,-1,0]),(4,[0,2,-2,-1,2,1,-2,0,2,0,-2])]:
        a=circulant(len(w),(1,3))
        assert free(a,q) and saturated(enc(a),q) and prime(enc(a))
        assert gram_value(a,q,np.array(w)[:,None])==(4 if q==3 else 6)
        global_check(a,q,True)
    z=np.array([[1,1],[2,3],[-2,-3],[-2,4],[0,-6],[0,-1],[0,-1],[0,-4],[-1,-2],
                [2,-1],[0,0],[-3,-1],[1,0],[0,-3]])
    assert gram_value(BEST,3,z)==1 and free(BEST,3) and prime(enc(BEST)) and saturated(enc(BEST),3)
    for q,w in [(3,[4,-1,1,-1,2,-1,0,-3,2,-1,-1,-1,1,0,1,0,0,1,0,1,-1,-1,-1,2,-3,0,-1,2,-1,1,-1]),
                (4,[1,0,1,0,1,-1,0,0,1,-1,-1,-1,0,-1,0,1,1,0,-1,0,-1,-1,-1,1,0,0,-1,1,0,1,1])]:
        a=next(a for name,k,a in named() if k==q and name.startswith('Z31'))
        assert gram_value(a,q,np.column_stack([np.roll(w,j) for j in range(31)]))>0
    print('fixed-P signed and Gram certificates passed',flush=True)

def j_replays(tag,items,seed,reps):
    rng=np.random.default_rng(seed)
    gram_hits=[]
    jcount=zero=0
    vals=[]
    for name,q,a in items:
        n=len(a)
        hit=gram_replay(a,q,rng,220 if reps>1 else 65)
        if hit is not None:
            gram_hits.append(name)
        for j in range(reps):
            v = rng.dirichlet(np.full(n,[.35,1.,3.][j%3]))
            _,u = smooth_step(a,q,v,steps=24)
            if n<=36:
                u = qp(a,q,u)
            val=replay_j(a,q,u)
            vals.append(val)
            zero+=val==0
            jcount+=1
    print(tag,'J tests/zeros',jcount,zero,'best floor 1e12',int(max(vals)*10**12//1),
          'fixed-P exact obstructions',len(gram_hits),gram_hits if reps>1 else '',flush=True)


def directed_path(n):
    return np.eye(n,k=1,dtype=int)

def interval_and_path_tests():
    # Polynomial identities in q for the three-point witnesses.
    z=sp.Symbol('q')
    assert sp.expand(2*(z+1)+1+(z-2)*(z+3)-9*(z-1))==z*z-6*z+6
    assert sp.expand(2*(z+1)+1+(z-2)*(z+2)-9*(z-1))==z*z-7*z+8
    for q in range(3,17):
        h=q-2
        s=(q-1)//2
        path=directed_path(3)
        assert score(path,q,[1]*3)[0]==q*q-6*q+6
        assert score(path,q,[1]*3,2)[0]<0
        assert q==3 or score(interval(q+1),q,[1]*3+[0]*(q-2))[0]==q*q-7*q+8
        if q>=4:
            for k in range(1,h+1):
                base=interval(q+1)
                a=np.zeros((q+2,q+2),int)
                a[:-1,:-1]=base
                a[k,-1]=1
                M=2*(q-1)*k
                x=[M]+[1]*k+[0]*(q-k)
                excess=score(a,q,x+[1],k)[0]-score(base,q,x,k)[0]
                assert free(a,q) and excess==(h*q-2*(q-1))*M+q-2*(q-1)*k>0
        for r in (1,2,3,6):
            n=q*r+1
            # Avoid fractions by multiplying the shift operator by q.
            coeff=[(q-1)*(2 if 2*j<q-1 else 1 if 2*j==q-1 else 0) for j in range(q)]
            assert sum(coeff)==q*(q-1) and coeff[0]>=q
            for length in (n,n+3):
                I=np.eye(length,dtype=np.int64)
                a=interval(length,r)
                M=sum(c*np.roll(I,j*r,axis=1) for j,c in enumerate(coeff))
                P=M-q*I
                assert P.min()>=0 and all(P.sum(1)==q*h)
                assert not (P*(~allowed(a,s))).any()
                T=M@(I+q*a)-q*(q-1)
                diff=T+T.T-(M+M.T-2*q*(q-1)*I)
                assert diff.max()<=0 and (length!=n or not diff.any())
    a=interval(26,5)
    w=[8,9,4,4,4,4,0,5,4,4,4,1]+[0]*14
    assert score(a,5,w)[0]==7 and score(a,5,w,2)[0]<=0
    assert free(a,5) and prime(enc(a)) and saturated(enc(a),5)
    a=lex(masks([2,0]),[ONE,interval(5)])
    a[0,2:]=0
    assert free(a,4)
    x=[1,3,2,0,0,0]
    assert score(a,4,x)[0]==-24 and score(a[1:,1:],4,x[1:])[0]==-26
    # Algebraic bound on the shortest ball radius used in the SCC proof.
    for q in range(3,100):
        assert Q(1,1)/(1-Q(q-1,q)**(q-2))<=Q(2*(q-1),q-2)
    print('interval shifts, q>=5 kills, q=4 SCC kill passed',flush=True)

def state_matrix(a,q,k=1):
    roots,heads=np.nonzero(allowed(a,k))
    B=np.eye(len(a),dtype=int)+q*a
    G=(B[roots]+(q-2)*B[heads])[:,roots]
    return roots,heads,G+G.T

def state_tests():
    a=masks([4,17,8,2,5])
    i,j,G=state_matrix(a,3)
    w=np.array([3,40,0,0,43,4,39,32,11,0,0,0],object)
    assert free(a,3) and sum(w)==172 and min(G@w)==698 and any((G@w)[w>0]>698)
    # Every nonsingular full-tail state support on the three-vertex path.
    for q in range(3,10):
        a=directed_path(3)
        i,j,G=state_matrix(a,q)
        vals=[]
        for mask in range(1,1<<len(i)):
            S=[k for k in range(len(i)) if mask>>k&1]
            if len(set(i[S]))!=3:
                continue
            block=G[np.ix_(S,S)]
            if sp.Matrix(block).det()==0:
                continue
            y=solve(block,[1]*len(S))
            if min(y)<=0 or min(G[:,S]@y)<1:
                continue
            x=np.zeros(3,object)
            np.add.at(x,i[S],y/sum(y))
            v=score(a,q,x)[0]
            assert v==1/(2*sum(y))-(q-1)
            vals.append(v)
        if q==5:
            print('path q5 nonsingular state values',vals,flush=True)
    # Known balanced and irregular stationary tests, with exact perturbation formulas.
    for q in (3,4):
        n=q*5+1
        for edited in (False,True):
            a=interval(n,5)
            if edited:
                a[0,2]=0
                a[0,8]=1
            B,p,r,z,zs=exact(a,q)
            if edited:
                t=((q-1)*r-p)/(q-2)
                i,j=np.nonzero(allowed(a))
                E=np.vstack((np.eye(n,dtype=int)[i].T,np.eye(n,dtype=int)[j].T))
                sol=linprog(np.zeros(len(i)),A_eq=E,b_eq=np.r_[p,t].astype(float),bounds=(1/2000,None))
                T=math.lcm(2000,*[x.denominator for x in t])
                assert T=={3:486734000,4:6067040574000}[q] and sol.success
                y=np.array([Q(round(float(x)*T),T) for x in sol.x],object)
                assert min(y)>=Q(1,2000) and all(E.astype(object)@y==np.r_[p,t])
                assert all(a.sum(0)-5==np.eye(n,dtype=int)[8]-np.eye(n,dtype=int)[2])
                assert np.linalg.matrix_power(a,q).trace()>0
            u=np.array([Q((j*7)%11-5) for j in range(n)],object)
            u-=sum(u)/n
            Bu=B@u
            g=np.array([min(Bu[v]) for v in allowed(a)],object)
            c=a.sum(0).astype(object)-5
            f=q*(c@u)+(q-2)*sum(g)
            assert f==sum(Bu+(q-2)*g)
            for eps in (Q(1,50),Q(1,100)):
                assert n*n*score(a,q,(1+eps*u)/n)[0]==eps*f+eps**2*(u@(Bu+(q-2)*g))
            assert free(a,q)!=edited
            if edited:
                verify_power(a,q,B,p,r)
    print('state LP, perturbation tests passed',flush=True)

def verify_power(a,q,B,p,r):
    """Short-cycle controls. A strict local maximum turns into an ascent after squaring."""
    n=len(a)
    j=int(np.argmin(r))
    assert n*r[j]=={3:Q(128680,243367),4:Q(185952809,433360041)}[q]
    assert (q-1)*n*r[j]>1 and (q-1)*(n*r[j])**2<1
    I=np.eye(n,dtype=object)
    c=solve(B,I[j])
    # Inverse of the substitution on one column, without a large linear solve.
    w=np.kron(I[j],c)+np.kron(c-I[j],p*r[j])
    g=lex(a,[a]*n)
    k=(n+1)*j
    pp,rr=np.kron(p,p),np.kron(r,r)
    assert all(rr+q*(g.T@rr)==1) and all(pp+q*(g@pp)==1)
    assert all(w+q*(g@w)==np.eye(n*n,dtype=object)[k])
    u=w-rr[k]*pp
    assert sum(u)==0
    linear=pp[k]-(q-1)*rr[k]
    eps=min(Q(1),min(pp)/max(abs(u)),linear/(1+abs(u[k])))/2
    val,t,m=score(g,q,pp+eps*u)
    assert val==eps*linear+eps**2*u[k]>0
    assert min(m)==max(m)==1-eps*rr[k]
    # A regular additional support, purely an algebraic test (the seed is forbidden).
    # Compress the perturbed transpose solve into two small factors.
    E=circulant(n,[6])
    assert not (a*E).any()
    tau=Q(n*n,q*10**8+1)
    alpha=1/(1+q*tau/(n*n))
    V=B+q*tau*E
    inner=solve(V.T,[1+q*tau/n]*n)
    outer=solve(B.T+q*tau/n*I,[1/alpha]*n)
    y=np.kron(outer,inner)
    assert min(y)>0 and sum(y)==1 and (q-1)*n*n*y[k]<1
    assert math.gcd(alpha.denominator*(tau*alpha).denominator,q)==1
    assert all(alpha*(y+q*(g.T@y)+q*tau*np.kron(outer,E.T@inner))==1)
    print('forbidden power',q,'n',n*n,'special head',k,'J',val,flush=True)

def algebra(a,q,negative=False):
    B,p,r,z,zs=exact(a,q)
    h=q-2
    n=len(p)
    A=a.astype(object)
    I=np.eye(n,dtype=object)
    F=1-I-A-A.T
    # Coupled L and A2 in common mass coordinates.
    gp,gr=(F@p)/p,(F@r)/r
    gb,e=(gr+gp)/2,(gr-gp)/2
    D=np.diag(gb)
    S,K=A+A.T,A-A.T
    Q0=D-Q(h,2)*S
    C=np.diag(e)-Q(h,2)*K
    H=D+Q(h,2)*S+Q(2*h,q)*I
    U=np.block([[I,I],[I,-I]])
    L=np.block([[np.diag(zs/r),-h*B],[-h*B.T,np.diag(z/p)]])
    assert np.array_equal(U.T@L@U,2*q*np.block([[Q0,C.T],[C,H]]))
    assert np.array_equal(Q0-np.diag(e),np.diag(gp)-Q(h,2)*S)
    assert np.array_equal(Q0+np.diag(e),np.diag(gr)-Q(h,2)*S)
    v=np.array([Q((5*i+2)%13,7) for i in range(n)],object)
    x=p*v
    J,t,m=score(a,q,x)
    R=B*p
    delta=q*(sum(p)-1)
    a2v=x@(z*v-h*t)
    assert a2v==q*(x@(gp*x-Q(h,2)*(S@x)))
    assert 2*a2v==h*((p[:,None]*R)*(v[:,None]-v)**2).sum()+(p*(q*(z-h)-h*delta))@(v*v)
    assert h*J+a2v==(p*z)@(v*v)+h*h*(x@m)-h*(q-1)*sum(x)**2
    if not negative:
        assert np.array_equal(A*(C.T@C),A*(-Q(h,2)*(e[:,None]-e)+Q(h*h,4)*(A@A.T+A.T@A-A@A)))
    # Global adjugate covariance, kept integral even at singularity.
    M=DM.from_list(B.tolist(),sp.ZZ)
    det=int(M.det())
    T=abs(det)
    num,d0=M.inv_den()
    U=np.array([[T*int(w)//int(d0) for w in row] for row in num.to_list()],object)
    d=int(T*(1-sum(p)))
    x,y=U.sum(1),U.sum(0)
    Z=(d*U+np.outer(x,y))//T
    K=B-1
    assert np.array_equal(T*Z,d*U+np.outer(x,y)) and np.array_equal(K@Z,d*I)
    assert np.array_equal(Z@K,d*I)
    assert not ((Z-(1 if det>0 else -1)*((1-n)*I+1))%q).any()
    assert np.array_equal(B@Z@B,d*B+T)
    multiplicity=B@A@B
    assert np.array_equal(multiplicity,A+2*q*A@A+q*q*A@A@A)
    assert (multiplicity.T*U).sum()==T*q*(A@A).trace()
    assert (multiplicity.T*Z).sum()==T*A.sum()+d*(B@A).trace()
    if not negative:
        assert not (A*(A@A).T).any()
        assert (multiplicity.T*U).sum()==0
        check_residuals(B,A,U,Z,x,y,d,T,q)
        transport=0
        power=np.linalg.matrix_power(A,q-2)
        digits=0
        for i,j in zip(*np.nonzero(A)):
            idx=np.flatnonzero(B[j])
            jdx=np.flatnonzero(B[:,i])
            mat=B[j,idx,None]*U[np.ix_(idx,jdx)]*B[jdx,i]
            assert not (mat%(q**q)).any()
            assert not mat.sum(0).any() and not mat.sum(1).any()
            tab=B[j,idx,None]*Z[np.ix_(idx,jdx)]*B[jdx,i]
            assert np.array_equal(T*tab-np.outer(tab.sum(1),tab.sum(0)),d*mat)
            assert tab.sum()==T
            transport+=abs(mat).sum()
            interior=power[np.ix_(np.flatnonzero(A[j]),np.flatnonzero(A[:,i]))]
            sel=mat[np.ix_(idx!=j,jdx!=i)]
            assert not ((sel//(q**q)-(1 if det>0 else -1)*(-1)**q*interior)%q).any()
            digits+=sum(min(k%q,(-k)%q) for k in interior.flat)
        assert transport==(multiplicity.T*abs(U)).sum() and transport>=q**q*digits
        if q==3:
            assert digits==np.linalg.matrix_power(A,4).trace()
    if q==3 and not negative:
        theorem_s(B,Z,d)

def check_residuals(B,A,U,Z,x,y,d,T,q):
    """All path costs, shared residues, and signed dual identities in (26)-(29)."""
    n=len(A)
    I=np.eye(n,dtype=object)
    F=1-I-A-A.T
    L=q**(q+1)
    series=I.copy()
    for _ in range(q):
        series=(I-q*(series@A))%L
    assert not ((U-T*series)%L).any()
    z0=(pow(T,-1,L)*(d*T*series+np.outer(x,y)))%L
    assert not ((Z-z0)%L).any()
    Y0=(Z-z0)//L
    u,v=(x-z0.sum(1))//L,(y-z0.sum(0))//L
    assert all(Y0.sum(1)==u) and all(Y0.sum(0)==v)
    assert (F.T*Z).sum()==sum(x)-Z.trace()-(A.T*Z).sum()-(A*Z).sum()
    phi=np.array([i-1 for i in range(n)],object)
    psi=np.array([1-i%5 for i in range(n)],object)
    mat=phi[:,None]+psi
    dual=phi@u+psi@v
    power=I
    for s in range(1,q):
        power=power@A
        M=B@power@B
        assert (M.T*U).sum()==0 and (M.T*Z).sum()==T*power.sum()
        assert (power.T*F).sum()==power.sum()-(power*A).sum()
        f=(T*power.sum()-(M.T*z0).sum())//L
        assert (M.T*Y0).sum()==f
        mat+=(-1)**s*M.T
        dual+=(-1)**s*f
        if min(Z.flat)>=0:
            # Coupling TV collision budget on all nonnegative adjugate controls.
            right=0
            for i,j in zip(*np.nonzero(power)):
                alpha,beta=B[j]*x,B[:,i]*y
                right+=2*power[i,j]*(T*T-max(alpha@alpha,beta@beta))
            assert abs(d)*(M.T*abs(U)).sum()<=right
    assert dual==(mat*Y0).sum()
    if min(Z.flat)>=0:
        assert min(Y0.flat)>=0 and dual-min(mat.flat)*sum(u)>=0


def lp_majorant(a,q,u=None):
    """Certify nonpositivity on the whole orthant by a scaled sum of squares."""
    n,h=len(a),q-2
    if u is None:
        u=np.ones(n,object)
    u=np.array([Q(t) for t in u],object)
    u=u/min(u)
    b=np.eye(n,dtype=int)+q*a
    rr,cc=np.nonzero(allowed(a))
    m=len(rr)
    i,j=np.triu_indices(n,1)
    e=len(i)
    from scipy.sparse import coo_matrix
    R,C,V=[],[],[]
    def add(row,col,val):
        R.append(int(row));C.append(int(col));V.append(float(val))
    for k,(v,w) in enumerate(zip(i,j)):
        for l in np.flatnonzero(rr==v):
            if b[cc[l],w]:
                add(k,l,h*b[cc[l],w])
        for l in np.flatnonzero(rr==w):
            if b[cc[l],v]:
                add(k,l,h*b[cc[l],v])
        add(k,m+k,-1)
        add(e+v,m+k,u[w]/u[v])
        add(e+w,m+k,u[v]/u[w])
    for l in np.flatnonzero(rr==cc):
        add(e+rr[l],l,2*h)
    mat=coo_matrix((V,(R,C)),shape=(e+n,m+e)).tocsr()
    E=coo_matrix((np.ones(m),(rr,np.arange(m))),shape=(n,m+e)).tocsr()
    D=b+b.T-2*(q-1)
    res=linprog(np.r_[np.zeros(m),np.ones(e)],A_ub=mat,b_ub=np.r_[-D[i,j],np.full(n,2*h)],
                A_eq=E,b_eq=np.ones(n),method='highs')
    if not res.success:
        return False
    P=np.zeros((n,n),object)
    for v,w,t in zip(rr,cc,res.x[:m]):
        P[v,w]=Q(float(t)).limit_denominator(10**6)
    if min(P.flat)<0 or not all(P.sum(1)==1):
        return False
    M=b+h*(P@b.astype(object))-(q-1)
    L=M+M.T
    L[i,j]=L[j,i]=np.maximum(0,L[i,j])
    return bool(max(L@u)<=0)


def theorem_s(B,Z,d):
    """Turn 6 (101) as an exact factorization. Singleton internal graph, all gaps hit."""
    n=len(B)
    K=B-1
    A=B==3
    for k in range(n):
        O,I=set(np.flatnonzero(A[k])),set(np.flatnonzero(A[:,k]))
        gap=set(range(n))-{k}-O-I
        if len(I)<2 or not gap:
            continue
        adj={v for v in O if any(A[v,j] for j in gap)}
        ext=[k]+sorted(O|gap)
        # Replacement row, column and retained block.
        new=np.zeros((len(ext)+1,len(ext)+1),object)
        new[:-1,:-1]=B[np.ix_(ext,ext)]
        new[-1,-1]=1
        for j,u in enumerate(ext):
            new[j,-1]=3*int(u in gap)
            new[-1,j]=3*int(u==k or u in O-adj)
        # The identity holds for arbitrary prices. Also replay a feasible dual if found.
        prices=[np.array([Q(1,len(new))]*len(new),object)]
        tmp=linprog(np.r_[np.zeros(len(ext)),-1.],A_ub=np.asarray(new.T,float),
                    b_ub=np.ones(len(new)),A_eq=np.ones((1,len(new))),b_eq=[1])
        if tmp.success and tmp.x[-1]>1.e-8:
            t=np.array([Q(float(w)).limit_denominator(10**6) for w in tmp.x],object)
            if sum(t)==1 and min(t)>=0 and max(new.T@t)<=1:
                prices.append(t)
        for rho in prices:
            beta=rho[-1]
            slack=1-new.T@rho
            r=dict(zip(ext,rho))
            s=max(r[k]/(3*beta),sum(r[v] for v in gap)/beta-Q(2,3))
            c=np.array([Q(0)]*n,object)
            f=c.copy()
            e=c.copy()
            for j,v in enumerate(ext):
                c[v]=rho[j]/(3*beta)
                e[v]=slack[j]/(3*beta)
            c[k]+=Q(1,3)
            f[k]=-Q(2,3)
            for v in adj:
                f[v]=1
            for v in I:
                f[v]=sum(r[u] for u in gap if A[u,v])/beta-1-s
                e[v]=min(slack[0],slack[-1])/(3*beta)
            assert all(f==K.T@c+e) and all(f@Z==d*c+e@Z)
            u=np.roll(c,1)
            v=np.roll(e,1)
            assert f@Z@(K@u+v)==d*(c@K@u+c@v+e@u)+e@Z@v
            if min(slack)>=0:
                assert min(e)>=0

def analytic_checks():
    a=interval(4).astype(object)
    s=np.array([2,1,0,1],object)
    assert s@(2*s-(a+a.T)@s)==4 and ((a-a.T)@s)@((a-a.T)@s)==8
    for q in range(3,40):
        m=q+1
        h=q-2
        A=(-q)**m
        k=Q(m*A,A-1)
        l=[Q(A-(-q)**(m-j),A-1) for j in range(m)]
        lam=[Q(1)]+l[1:]
        assert all(l[i]+q*lam[(i+1)%m]==k for i in range(m))
        assert sum(lam)-k==Q(1,m)
        a=[h*l[j]-sum(l[(j+i)%m] for i in range(1,h+1)) for j in range(m)]
        u=-a[0]
        assert 0<u<q and sum(a)==0
        assert all(a[j+1]+a[j]/q==int(j>=2) for j in range(q))
        assert all(0<v<=1+Q(2,q) for v in l[1:])
        assert sum(v*v for v in a[1:])<=(1+Q(1,q*q))**2*u
        assert -2*q*u+sum(v*v for v in a)<0
        assert -2*q*u+sum(w*v*v for w,v in zip(lam,a))<0
        for t,d in ((Q(1),Q(7,23)),(Q(2),Q(11,100))):
            x=[t+c*d for c in lam]
            assert t*a[0]*d+q*x[1]*a[1]*d==u*l[1]*d*d
            assert min(x)/(m*t+k*d)>Q(1,2*m)
            assert t+u*l[1]*d*d+u*l[1]*(d/m)**2/(1-Q(1,m*m))==t+u*l[1]*d*d/(1-Q(1,m*m))
    assert 4**6000>27*8*1024*3500*8**3578
    # Directed crown fixed kernel, coefficientwise polynomial identity.
    for m in (4,5,6,8):
        eye=np.eye(m,dtype=object)
        zero=np.zeros_like(eye)
        d=Q(1,m-1)
        a=np.block([[zero,eye],[1-eye,zero]])
        P=np.block([[eye*Q(1,2),eye*Q(1,2)],[(1-eye)*d,zero]])
        M=(np.eye(2*m,dtype=object)+P)@(np.eye(2*m,dtype=object)+3*a)-2
        cross=d-1+(2-d)*eye
        N=np.block([[-np.ones_like(eye),cross],[cross,2*((1-3*d)*eye+3*d-2)]])
        assert np.array_equal(M+M.T,N)
        assert free(a.astype(int),3) and prime(enc(a)) and saturated(enc(a),3)
    print('wrap invariants, crown decompositions passed',flush=True)

def substitution_and_wrap_tests():
    rng=Random(971271)
    for q in range(3,10):
        h=q-2
        for _ in range(64):
            a=np.triu(np.array([[rng.randrange(2) for _ in range(9)] for _ in range(9)]),1)
            x=[rng.randrange(12) for i in range(9)]
            assert score(a,q,x,h)[0]<=0
            assert score(a,q,x,q//2)[0]<=0
            if q<5:
                assert score(a,q,x)[0]<=0
        for base in (directed_path(2),interval(q+1),interval(2*q+1,2)):
            blocks=[directed_path(2),ONE]+[interval(q+2)]+[ONE]*len(base)
            blocks=blocks[:len(base)]
            x=[np.array([Q(1) if len(base)==2 else Q(rng.randrange(1,17),7) for _ in b],object) for b in blocks]
            w=np.array(list(map(sum,x)),object)
            vals=[score(b,q,v) for b,v in zip(blocks,x)]
            c=q*base.astype(object)@w
            clip=0
            for i,row in enumerate(base):
                if row.any():
                    bound=min(c[j]+min(vals[j][1]) for j in np.flatnonzero(row))
                    clip+=x[i]@np.maximum(c[i]+vals[i][2]-bound,0)
            J=score(lex(base,blocks),q,np.concatenate(x))[0]
            assert J==sum(v[0] for v in vals)+(q-1)*(w@c+w@w-sum(w)**2)-h*clip
            if q==3 and len(base)==2:
                assert J-sum(v[0] for v in vals)-score(base,q,w)[0]==2
        m=q+1
        a=(-q)**m
        k=Q(m*a,a-1)
        l=[Q(a-(-q)**(m-j),a-1) for j in range(m)]
        coeff=[h*l[j]-sum(l[(j+i)%m] for i in range(1,h+1)) for j in range(m)]
        u=-coeff[0]
        base=CROWN if q==3 else interval(q+2)
        t=Q(1)
        for _ in range(3):
            B,p,r,z,zs=exact(base,q)
            d=t*(sum(p)-1)
            assert d>0
            tn=m*t+k*d
            new=wrap(base,q)
            G,pn,rn,zn,zsn=exact(new,q)
            assert tn*(sum(pn)-1)==d/m
            for b,w,D,g,wn,Dn,rev in [(B,p,z,G,pn,zn,False),(B.T,r,zs,G.T,rn,zsn,True)]:
                w,w1=t*w,tn*wn
                D,D1=t*(D-h),tn*(Dn-h)
                assert all(w1[:len(w)]==w) and all(D1[:len(w)]==D-u*d)
                ind=[len(w)+(q-j if rev else j-1) for j in range(1,m)]
                assert all(w1[ind]==np.array([t+d*c for c in l[1:]],object))
                assert all(D1[ind]==np.array([d*c for c in coeff[1:]],object))
                f,fn=b@(w*D),g@(w1*D1)
                assert all(fn[:len(w)]==f+u*l[1]*d*d)
                assert fn[ind[0]]==u*(l[1]-l[2])*d*d/q
                assert fn[ind[1]]==q*t*d+(l[2]*coeff[2]+q*l[3]*coeff[3])*d*d
                assert w1@(D1*D1)<w@(D*D)
            t,base=tn,new
    print('substitution, DAG and two-orientation cycle checks passed',flush=True)

def lp_price(a,q):
    """Uniform upper expansion bound for every interior stationary value."""
    i,j,G=state_matrix(a,q)
    m=len(i)
    res=linprog(np.r_[np.zeros(m),-1],A_ub=np.column_stack((G,np.ones(m))),
                b_ub=np.full(m,2*(q-1)),A_eq=np.array([np.r_[np.ones(m),0]]),b_eq=[1],
                bounds=[(0,None)]*m+[(None,None)])
    assert res.success
    u=np.array([max(0,int(round(v*10**10))) for v in res.x[:-1]],object)
    if max(G.astype(object)@u)<2*(q-1)*sum(u):
        return True
    # Exact fallback for balanced controls.
    b,p,r,z,zs=exact(a,q)
    if all(p==r) and sum(p)>=1:
        return True
    return False

def chains(q,seed):
    for k in (1,2,3):
        a=seed
        for depth in range(1,6):
            a=wrap(a,q,k)
            yield (k,depth),q,a
    if q==3:
        for j in range(1,6):
            yield ('T2',j),q,wrap(KILLER,q,j)

def driver():
    fixed_examples()
    interval_and_path_tests()
    state_tests()
    analytic_checks()
    substitution_and_wrap_tests()
    for i,(name,q,a) in enumerate(controls()[:5]):
        global_check(a,q,True,True)
        algebra(a,q,True)
        assert score(a,q,[1]*len(a))[0]>0
    orthant=[]
    price=[]
    for name,q,a in named():
        algebra(a,q)
        if lp_majorant(a,q):
            orthant.append(name)
        if lp_price(a,q):
            price.append(name)
    print('all-weight fixed orthant',orthant,flush=True)
    print('stationary prices',price,flush=True)
    summarize('controls',named(),True)
    j_replays('named',named(),807020,8)
    for q in (3,4):
        pool=global_sa(q,720)
        assert pool
        subs=subgraphs(q,430,pool)
        print('SA',q,'proposed 21600 energy and 2580 substitution moves',flush=True)
        p=[(i,q,masks(a)) for i,a in enumerate(pool)]
        sub=[(i,q,masks(a)) for i,a in enumerate(subs)]
        summarize('primes'+str(q),p,True,True)
        summarize('subs'+str(q),sub,True)
        summarize('chains'+str(q),chains(q,CROWN if q==3 else p[0][2]),False)
        j_replays('primes'+str(q),p,8329,1)
        j_replays('subs'+str(q),sub,8329,1)
        states=joint_sa(q,700)
        results=[replay_j(masks(b),q,u) for b,(s,u) in states.items()]
        print('joint SA',q,'6300 moves, exact states',len(states),'zeros',results.count(0),
              'best floor 1e12',int(max(results)*10**12//1),flush=True)
    print('Turn 8 complete.',flush=True)

if __name__=='__main__':
    driver()

