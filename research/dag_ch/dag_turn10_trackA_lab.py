"""Turn 10 Track A. Exact certificates and reproducible search, no output files.
Run OPENBLAS_NUM_THREADS=1 python3 -B dag_turn10_trackA_lab.py
"""
import math
from random import Random
from fractions import Fraction as Q
from itertools import product
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM
from scipy.optimize import linprog
from dag_turn8_dagt_lab import (masks,interval,lex,circulant,enc,prime,saturated,mutate,
    free,named,exact,solve,score,smooth_step,qp,try_x,state_matrix,allowed,wrap,
    CROWN,KILLER,BEST,PRIME,ONE,directed_path)

FIVE=masks([4,17,8,2,5])
NAMES=['Mirror14','Best14','Prime10','Z31','crown','killer28']

def price_guide(a,q,k=1):
    i,j,G=state_matrix(a,q,k)
    m=len(i)
    res=linprog(np.r_[np.zeros(m),1],A_ub=np.column_stack([G,-np.ones(m)]),
        b_ub=np.zeros(m),A_eq=np.array([np.r_[np.ones(m),0]]),b_eq=[1])
    assert res.success
    return res.fun,res.x[:-1],-res.ineqlin.marginals

def basis(G,v,objective):
    sel=np.flatnonzero(v>1e-9)
    rows=np.flatnonzero(np.abs(G@v-objective)<1e-7)
    H=G[np.ix_(rows,sel)]
    piv=DM.from_list(H.T.tolist(),sp.ZZ).rref_den()[2]
    assert len(piv)==len(sel)
    sol=solve(H[list(piv)],[1]*len(sel))
    assert min(sol)>0
    z=np.zeros(len(v),object)
    z[sel]=sol/sum(sol)
    return z

def marginal(n,idx,y):
    v=np.array([Q(0)]*n,object)
    np.add.at(v,idx,y)
    return v

def integers(v):
    d=math.lcm(*(Q(x).denominator for x in v))
    return d,[int(d*x) for x in v]


def prices(name,a,q,k=1,display=True):
    assert free(a,q)
    n=len(a)
    i,j,G=state_matrix(a,q,k)
    v,t,b=price_guide(a,q,k)
    y,w=basis(G,t,v),basis(G,b,v)
    gy,gw=G@y,G@w
    value=max(gy)
    assert value==min(gw) and min(y)>=0 and min(w)>=0 and sum(y)==sum(w)==1
    assert all(gy[w>0]==value) and all(gw[y>0]==value)
    x,z=marginal(n,i,y),marginal(n,j,y)
    B=np.eye(n,dtype=int)+q*a
    T=B@x
    U=B.T@(x+(q-2)*z)
    high=np.array([max(T[row]) for row in allowed(a,k)],object)
    assert all(gy==T[i]+(q-2)*T[j]+U[i])
    assert max(T+(q-2)*high+U)==value
    assert all(high[i[w>0]]==T[j[w>0]])
    X=marginal(n,i,w)
    J,t,m=score(a,q,X,k)
    charge=(q-2)*sum(w*(t[j]-m[i]))
    gap=w@(gw-value)
    assert 2*J==value-2*(q-1)+gap-2*charge and J<=0
    if display:
        den,V=integers(y)
        print(name,'opt',value,'tails',sum(x>0),'heads',sum(z>0),'top',sum(T==max(T)),
              'maxT',max(T),'maxU',max(U),'dual J',J,flush=True)
        print(' y /',den,[(int(u),int(v),s) for u,v,s in zip(i,j,V) if s])
        if value>2*(q-1):
            den,V=integers(w)
            print(' lower /',den,[(int(u),int(v),s) for u,v,s in zip(i,j,V) if s],
                  'gap',gap,'charge',charge,flush=True)
    return value,y,w

def price_tests():
    assert prices('five',FIVE,3)[0]==Q(349,86)
    for name,q,a in named():
        if name not in NAMES:
            continue
        B,p,r,z,zs=exact(a,q)
        val,y,w=prices(name,a,q)
        assert val<4
        if name=='Z31':
            assert all(p==r) and val==4/sum(p)
        else:
            assert max(p/r)>2
        i,j,G=state_matrix(a,q)
        x=marginal(len(a),i,y)
        f=marginal(len(a),j,y)
        t=B@x
        u=B.T@(x+f)
        mx=np.array([max(t[row]) for row in allowed(a)],object)
        assert p@(t+mx+u)==p@(t+mx)+2
        assert sum(p)*val==2+p@(t+mx)+p@(val-t-mx-u)
        print(' bad targets',list(map(int,np.flatnonzero(p>2*r))),'max p/r',max(p/r),
              'max/flat tail',max(t)*sum(p),flush=True)


P6=masks([2,8,11,16,33,7])

def price_obstructions():
    assert prime(enc(P6)) and saturated(enc(P6),3)
    assert prices('P6',P6,3)[0]==Q(381,94)
    for q in range(3,10):
        g=lex(interval(q+1),[directed_path(2)]+[ONE]*q)
        k=(q-1)//2
        assert free(g,q) and saturated(enc(g),q)
        i,j,G=state_matrix(g,q,k)
        u=np.array([int(t!=0 and (v==t or v==1+(t%(q+1)))) for t,v in zip(i,j)],object)
        val=G@u-2*(q-1)*sum(u)
        assert min(val)>=0 and min(val[j==0])>0
        if q<=6:
            print('arc blowup LP',q,prices('arc',g,q,k,False)[0],flush=True)

def j_hunt(q,steps=300):
    k=(q-1)//2
    rng=np.random.default_rng(11707+q)
    rnd=Random(521+q)
    counts=[0,0,0,0]
    retained=[]
    def replay(a,x,kind):
        assert free(a,q)
        v,w=try_x(a,q,x,k)
        assert v<=0,(q,k,enc(a),w,v)
        counts[kind]+=1
        retained.append(v)
    for r in (1,2,3,4):
        n=q*r+1
        for a in (directed_path(n),interval(n,r),interval(n+1,r),np.triu(np.ones((n,n),int),1)):
            for _ in range(3):
                _,x=smooth_step(a,q,rng.dirichlet(np.full(len(a),.6)),k,60)
                replay(a,qp(a,q,x,k),0)
    pool=[interval(q+1),interval(q+2),interval(2*q+1,2),directed_path(3),interval(4,0),
          np.triu(np.ones((4,4),int),1)]
    if q==3:
        pool.extend([P6,PRIME,BEST,CROWN,KILLER])
    for _ in range(100):
        r=rnd.choice([1,1,2,3])
        base=interval(q*r+1,r)
        blocks=[ONE]*len(base)
        for j in rnd.sample(range(len(base)),rnd.randint(1,3)):
            blocks[j]=rnd.choice(pool)
        a=lex(base,blocks)
        _,x=smooth_step(a,q,rng.dirichlet(np.full(len(a),.4)),k,54)
        if len(a)<=30:
            x=qp(a,q,x,k)
        replay(a,x,1)
    # Joint Metropolis moves with both nonsaturated and resaturated proposals.
    for off in (0,1,2):
        for d in (1,2,3,4):
            n=q*d+1+off
            for it in range(steps):
                if it%75==0:
                    a=interval(n,d)
                    u=rng.dirichlet(np.full(n,.55))
                    val=-1e3
                b=masks(mutate(enc(a),q,rnd))
                if it%3==0:
                    b[rng.random(b.shape)<.14]=0
                y=u*rng.lognormal(0,.26,n)+rng.random(n)*.004
                if it%7==0:
                    y=rng.dirichlet(np.full(n,rnd.choice([.15,.4,1,4])))
                s,x=smooth_step(b,q,y/y.sum(),k,steps=9)
                if it%49==0 or s>1e-8:
                    x=qp(b,q,x,k)
                    s,_=smooth_step(b,q,x,k,1)
                if it%11==0 or s>1e-8 or it%49==0:
                    sat=saturated(enc(b),q)
                    replay(b,x,2 if sat else 3)
                temp=.16*(.001/.16)**((it%75)/75)
                if s>=val or rnd.random()<math.exp((s-val)/temp):
                    a,u,val=b,x,s
    print('J',q,'radius',k,'joint moves',12*steps,'structured/sub/sat/partial',counts,
          'zeros',retained.count(0),'best',max(retained),'best negative',max(t for t in retained if t<0),flush=True)



def near_model(q,t,M,k,build=False):
    """Integer block degrees. Expand only the small cases."""
    N=q*k+1
    s=2*q*t
    l=M*s
    W=s+l
    n=N*W
    v=t
    e=M*v
    dL=t+e
    E=W-(M+1)
    d=k*E+dL
    T=q*d+1
    R=1+q*dL
    low=Q(M+1)/(M+R)
    high=R*low
    assert (q*t+1)*high+q*k*E==T
    assert (1+q*dL)*low+q*v*high+q*k*E==T
    assert high+M*low==M+1 and s*e==l*v
    assert q*dL<l and s>q and T<n
    assert n-T==q*k*(M+1)+q*(M+1)*t-1
    ov=(1+M*low)/(1+M)
    for heavy,c,hcount in [(1,-e,t+k*(s-1)),(0,v,t+k*(s-1))]:
        assert q*hcount+heavy-N*s==-Q(n-T,M+1)-q*low*c/(high-low)
    if build:
        packets=np.r_[np.arange(s),np.repeat(np.arange(s),M)]
        ext=(packets[:,None]!=packets).astype(int)
        inside=np.zeros((W,W),int)
        inside[:s,:s]=interval(s,t)
        inside[s:,s:]=interval(l,dL)
        inside[:s,s:]=((packets[s:][None,:]-np.arange(s)[:,None])%s<v)
        a=np.kron(interval(N,k),ext)+np.kron(np.eye(N,dtype=int),inside)
        assert free(a,q) and prime(enc(a)) and allowed(a,2*N+4).all()
        assert all(a.sum(1)==d)
        heavy=np.tile(np.arange(W)<s,N)
        assert all(a.sum(0)-d==np.where(heavy,-e,v))
        tensor_checks(a,heavy,q)
        nu=np.where(heavy,high,low)
        assert all(nu+q*(a.T@nu)==T)
        full=lex(interval(N,k),[inside]*N)
        assert free(full,q) and all((full-a).sum(0)==k*(M+1)) and all((full-a).sum(1)==k*(M+1))
        assert sum(np.minimum(1,nu))/n==ov
    return n,d,n-T,ov,low,high

def core_test(q):
    # A deliberately forbidden strict seed, used only for testing the lift algebra.
    # Choose m=2q+1 with three outgoing steps, then perturb one row.
    m=2*q+1
    seed=interval(m,3)
    if q>3:
        seed[0,2]=0
        seed[0,4]=1
    assert not free(seed,q)
    D=3
    K=q*7+1
    f=Q(1,q*K+1)
    g=1-f
    low=Q(1,q*50+1)
    b=g*low
    high=(1-b)/f
    # Explicit density inside an open interval, in q times the localized ring.
    def density(target,d):
        lower=(target-1)/(q*d)
        upper=min(Q(1),target/(q*d))
        for j in range(1,10000):
            u=Q(q*(1+int(lower*(q*j+1)/q)),q*j+1)
            if lower<u<upper:
                return u
        raise AssertionError
    aH=density(m/(1-b),D)
    aL=density(q*m/g,q*D)
    h0=m/(1-b)-q*aH*D
    l0=q*m/g-q*aL*q*D
    A=np.kron(seed,np.ones((q,q),int))
    C1=h0*np.eye(m,dtype=object)+q*aH*seed.T.astype(object)
    C2=l0*np.eye(q*m,dtype=object)+q*aL*A.astype(object)
    u=C1.sum(1)*((1-b)/m)
    v=C2.sum(0)*(g/(q*m))
    Z=(1-f*u[:,None]-b*v[None,:])/(q*g*(1-b))
    C=np.block([[C1,q*Z],[np.zeros((m*q,m),object),C2]])
    w=np.array([f/m]*m+[g/(m*q)]*(m*q),object)
    y=np.array([(1-b)/m]*m+[b/(m*q)]*(m*q),object)
    assert sum(w)==sum(y)==1 and all(C@w==1) and all(C.T@y==1)
    assert min(Z.flat)>0 and max(Z.flat)<1
    assert 0<h0<1 and 0<l0<1
    assert all(math.gcd(t.denominator,q)==1 for t in [*w,aH,aL,*Z.flat])
    N=q*31+1
    eta=1-Q(1,q*10**8+1)
    lam=N-(N-1)*eta
    assert lam*max(h0,l0,aH,aL,max(Z.flat))<1
    assert all(lam*(C@w)+(N-1)*eta==N) and all(lam*(C.T@y)+(N-1)*eta==N)
    c=(lam/(q*N))*(C.T@w-1)
    assert all(c[:m]<0) and w@c==0
    rev=(lam/(1-b)+(N-1)*eta)/N
    out=(lam/g+(N-1)*eta)/N
    assert min(rev,out)>1
    assert all((high-low)*(f*rev-f)==-q*low*c[:m])
    assert all(y[:m]==w[:m]*high) and all(y[m:]==w[m:]*low)
    assert sum(np.minimum(w,y))==f+b
    assert (high-low)/(q*low)==50*(q*K+1)
    for z in [aH,aL,*Z.flat,h0,l0]:
        assert math.gcd((lam*z).denominator,q)==1
    print('forbidden type lift',q,'overlap',f+b,'heavy/low',high,low,flush=True)

def overlap_tests():
    for q in range(3,9):
        core_test(q)
        if q<=4:
            print('near small',q,near_model(q,2,2,1,True))
        n,d,delta,ov,l,h=near_model(q,1000,1000,1000)
        assert ov<Q(1,200) and Q(delta,n)<Q(1,1000) and Q(1000**2,d)<Q(1,1000)
        print('near large',q,n,d,delta,ov,l,h,flush=True)
    for q in (3,4):
        n=q*5+1
        a=interval(n,5)
        a[0,2]=0
        a[0,8]=1
        assert not free(a,q)
        B,p,r,z,zs=exact(a,q)
        ov=sum(np.minimum(r,p))
        # Direct tensor convolution up to depth 3, then a rational affinity bound.
        y=r
        for step in range(2):
            y=np.kron(y,r)
        ov3=sum(np.minimum(y,Q(1,len(y))))
        assert ov3<ov<1
        # sqrt(pr) <= rational upper round with denominator 10^8
        D=10**8
        omega=sum(Q(1+math.isqrt(int(D*D*x/n)),D) for x in r)
        assert omega<1
        print('forbidden powers',q,'overlap 1,3',ov,ov3,'affinity below',omega,
              'depth 1000 upper ceil *1e12',math.ceil(10**12*omega**1000),flush=True)


def tight_scan(q,d):
    """A covering enumeration, with multiple descriptions allowed. BFS label order."""
    from itertools import combinations
    from dag_turn7_dagt_lab import reach
    n=q*d+1
    rows=[0]*n
    indeg=[0]*n
    count=[0,0,0]
    best=Q(1)
    def visit(i,known):
        nonlocal best
        if i==n:
            if min(indeg)==0 or any(reach(rows,j,n)!=(1<<n)-1 for j in range(n)):
                return
            count[0]+=1
            if all(x==d for x in indeg):
                count[1]+=1
                return
            a=masks(rows)
            r=solve((np.eye(n,dtype=int)+q*a).T,[1]*n)
            if min(r)>0:
                count[2]+=1
                best=min(best,sum(np.minimum(r,Q(1,n))))
            return
        if i==known:return
        can=[j for j in range(known) if j!=i and not (reach(rows,j,q-1)>>i&1)]
        for fresh in range(min(d,n-known)+1):
            new=tuple(range(known,known+fresh))
            for old in combinations(can,d-fresh):
                row=new+old
                rows[i]=sum(1<<j for j in row)
                for j in row:indeg[j]+=1
                visit(i+1,known+fresh)
                for j in row:indeg[j]-=1
                rows[i]=0
    visit(0,1)
    print('tight strong BFS',q,d,'strong,balanced,skew+left',count,'min overlap',best,flush=True)
    return count,best


def coefficients(q):
    m=q+1
    a=(-q)**m
    kap=Q(m*a,a-1)
    la=[Q(a-(-q)**(m-j),a-1) for j in range(m)]
    c=Q(q*q,q+2)
    b=(sum(la[1:q-1])*la[1]+c*kap/m)/(1-Q(1,m*m))
    assert b>c/2
    return c,b

def bracket(q,a):
    B,p,r,z,zs=exact(a,q)
    c,b=coefficients(q)
    d=sum(p)-1
    assert d>0 and free(a,q)
    F=B@(p*(z-(q-2)))
    v=min(F)
    C=B*((q-2)*p/z)
    gap=1-max(C@(C@C.sum(1)))
    return v+c*d+b*d*d,v/d,v+c*(d+d*d/2),gap

def bracket_hunt(q):
    c,b=map(float,coefficients(q))
    rng=Random(7037+q)
    def guide(g):
        a=masks(g)
        B=np.eye(len(a))+q*a
        p=np.linalg.solve(B,np.ones(len(a)))
        d=p.sum()-1
        if min(p)<1e-9 or d<1e-11 or min(np.linalg.solve(B.T,np.ones(len(a))))<1e-9:
            return 100.,False
        F=B@(p*(q*d+1-B.T@p))
        return min(F)/d+c+b*d,True
    pool={enc(a) for name,k,a in named() if k==q and sum(exact(a,q)[1])>1}
    best={}
    def keep(g,tag):
        s,ok=guide(g)
        if ok and (tag not in best or s<best[tag][0]):
            best[tag]=s,g
        if ok and s<1.e-5:pool.add(g)
        return s
    for n in ([10,11,14,17,20] if q==3 else [11,15,19,23,27]):
        seed=enc(PRIME if n==10 else circulant(n,[*range(1,(n-1)//q),(n-1)//q+1]))
        for j in range(650):
            if j%130==0:
                a=seed
                val=100.
            g=mutate(a,q,rng)
            s=keep(g,('move',n,j//130))
            temp=.4*(.002/.4)**((j%130)/130)
            if s<=val or rng.random()<math.exp((val-s)/temp):
                a,val=g,s
    pool.update(g for _,g in best.values())
    blocks=[masks(g) for g in sorted(pool) if len(g)<30]+[interval(q+2),interval(3,0)]
    for j in range(420):
        k=rng.randrange(1,4)
        root=interval(q*k+1+rng.randrange(2),k) if j%3 else rng.choice(blocks)
        vals=[ONE]*len(root)
        for u in rng.sample(range(len(root)),min(len(root),rng.randrange(1,4))):
            vals[u]=rng.choice(blocks)
        a=lex(root,vals)
        keep(enc(a),('sub',j//35))
    pool.update(g for _,g in best.values())
    if q==3:
        for k in (1,2):
            a=CROWN
            for _ in range(5):
                a=wrap(a,q,k)
                pool.add(enc(a))
    out=[bracket(q,masks(g)) for g in sorted(pool)]
    print('bracket SA',q,3250,420,'retained',len(pool),'minima',*[min(s) for s in list(zip(*out))[:3]],'T3 floor e18',min(v[3] for v in out)*10**18//1,flush=True)
    assert all(min(s[0],s[2],s[3])>0 for s in out)
    if q==3:print('crown',bracket(3,CROWN)[:3],flush=True)

def interval_energy():
    for q in range(3,10):
        for k in (1,2,3):
            for excess in (0,1,3):
                n=q*k+1+excess
                L=np.array([1+Q((i*i+7*i+q)%6,7) for i in range(n)],object)
                a=interval(n,k).astype(object)
                t=Q(1)
                x=solve(q*a+np.diag(1/L),[1]*n)
                y=x/L
                d=x-y
                dp=sum(x)-t
                assert min(y)>0 and min(d)>=0 and dp>=0
                J=np.array([sum(x[i-u] for u in range(1,excess+1)) for i in range(n)],object)
                assert all(x+J==dp+sum(np.roll(y,-l*k) for l in range(q))/q)
                energy=sum(sum((y-np.roll(y,-l*k))**2) for l in range(1,q))/(2*q)
                assert t*dp==y@d+energy+y@J+dp*(sum(d)-dp)
                assert all(t*dp+dp**2/2>=y*d+d*d/2)
                # The common row correction in Theorem B, with the other leftover window.
                rem=np.array([sum(x[(i+l)%n] for l in range((q-1)*k+1,n-k)) for i in range(n)],object)
                al=(q-2)*y-sum(np.roll(y,-l*k) for l in range(1,q-1))+q*rem
                assert min(y*al+q*a@(x*(al+q*d)))>=0
    print('interval dissipation and F corrections passed',flush=True)


def tree_bound(a,q,k=1,faces=True):
    """Split complementarity. Every terminal node is certified using a rational dual."""
    i,j,G=state_matrix(a,q,k)
    n=len(a)
    threshold=Q(1,2*(q-1))
    counts=[0,0,0,0]
    def prove(rows,cols,fixed,depth):
        counts[0]+=1
        counts[1]=max(counts[1],depth)
        if not len(cols):
            counts[2]+=1
            return
        C=G[np.ix_(rows,cols)]
        free_rows=np.isin(rows,fixed)
        E=free_rows
        # Dual of min sum(v), C v >= 1, selected equalities, v >= 0.
        m=len(rows)
        dual=linprog(-np.ones(m),A_ub=np.vstack((C.T,np.ones(m))),
            b_ub=np.r_[np.ones(len(cols)),float(threshold)],
            bounds=[(None if f else 0,None) for f in E])
        assert dual.success
        if -dual.fun>=float(threshold)-1.e-9:
            u=np.array([Q(float(x)).limit_denominator(10**7) for x in dual.x],object)
            if not (sum(u)>=threshold and all(u[~E]>=0) and max(C.T@u)<=1):
                S=np.flatnonzero((np.abs(dual.x)>1e-10)|E)
                Aeq=np.vstack((np.full(len(S),2*(q-1)),C.T[abs(C.T@dual.x-1)<1e-7][:,S]))
                piv=DM.from_list(Aeq.T.tolist(),sp.ZZ).rref_den()[2]
                assert len(piv)==len(S)
                u=np.zeros(len(E),object)
                u[S]=solve(Aeq[list(piv)],[1]*len(S))
            assert sum(u)>=threshold and all(u[~E]>=0) and max(C.T@u)<=1
            counts[2]+=1
            counts[3]+=int(min(u)<0)
            return
        lp=linprog(np.ones(len(cols)),A_ub=-C[~E],b_ub=-np.ones(sum(~E)),
            A_eq=C[E] if E.any() else None,b_eq=np.ones(sum(E)) if E.any() else None)
        assert lp.success
        loss=(G[np.ix_(cols,cols)]@lp.x-1)*lp.x
        e=cols[loss.argmax()]
        assert e not in fixed and max(loss)>1e-10,(rows,cols,fixed,lp.fun)
        prove(rows,cols[cols!=e],fixed,depth+1)
        prove(rows,cols,fixed+[e],depth+1)
    for mask in (range(1,2**n) if faces else [2**n-1]):
        rows=np.flatnonzero([(mask>>int(v))&1 for v in i])
        prove(rows,rows,[],0)
    print('tree bound',enc(a),'faces',faces,'nodes depth leaves signed',counts,flush=True)
    return counts


def tensor_checks(a,heavy,q):
    A=a[np.ix_(heavy,heavy)].astype(object)
    C=a[np.ix_(heavy,~heavy)].astype(object)
    D=a[np.ix_(~heavy,heavy)].astype(object)
    B=a[np.ix_(~heavy,~heavy)].astype(object)
    s,l=len(A),len(B)
    u,v=int(A.sum(0)[0]),int(B.sum(1)[0])
    assert all(A.sum(0)==u) and all(B.sum(1)==v)
    rho,mu=Q(int(D.sum()),s*l),Q(int(C.sum()),s*l)
    assert all(D.sum(1)==rho*s) and all(D.sum(0)==rho*l)
    H=D.T-rho
    assert 0<mu<1 and 0<rho<1
    Z=0
    count=0
    for r in range(q-1):
        for t in range(q-1-r):
            M=np.linalg.matrix_power(A,r)@C@np.linalg.matrix_power(B,t)
            assert not (D.T*M).any() and M.sum()==C.sum()*u**r*v**t
            Z=Z+M*Q(1,u**r*v**t)
            count+=1
    centered=Z-Z.sum(0)*Q(1,s)-Z.sum(1)[:,None]*Q(1,l)+count*mu
    assert (H*centered).sum()==-count*rho*mu*s*l
    assert (centered**2).sum()>=s*l*(count*mu)**2*rho/(1-rho)
    # Exact Frobenius pairings from which the two operator estimates follow.
    for L,R in [(A*Q(1,u),C-C.sum(1)[:,None]*Q(1,l)),
                (C-C.sum(0)*Q(1,s),B*Q(1,v))]:
        assert (H*(L@R)).sum()==-rho*mu*s*l
        assert (L**2).sum()*(R**2).sum()<=s*l*mu*(1-mu)*max(Q(s,u),Q(l,v))

def gamma_tests():
    rng=Random(21981)
    for q in range(3,10):
        h=q-2
        k=(q-1)//2
        for width in (1,2,3):
            n=q*width+1
            a=interval(n,width)
            coeff=[Q(q-1,q)*(2 if 2*j<q-1 else 1) for j in range(k+1)]
            blocks=[np.triu(np.array([[rng.randrange(2) for j in range(4)] for i in range(4)]),1)
                    for _ in range(n)]
            x=[np.array([Q(rng.randrange(1,30),7) for j in range(4)],object) for _ in range(n)]
            weights=list(map(sum,x))
            inner=[score(g,q,y,k) for g,y in zip(blocks,x)]
            mins=[min(t) for _,t,_ in inner]
            upper=Q(0)
            for (J,t,m),y,W,g in zip(inner,x,weights,blocks):
                a0=min(t)
                gaps=sum(y[i]*y[j] for i in range(len(y)) for j in range(i+1,len(y)) if not g[i,j])
                Gamma=y@t-W*W+Q(h,q)*(y@m-W*W)-Q(h*(q-1),2*q)*(W*W-a0*a0)
                assert 2*q*Gamma==h*(2*(y@m)+(q-1)*a0*a0-W*W-q*(y@y))-2*q*q*gaps
                assert Gamma<=0
                upper+=Gamma
            penalty=sum(coeff[j]*(weights[(i-j*width)%n]-mins[i])**2
                       for i in range(n) for j in range(1,k+1))/2
            full=score(lex(a,blocks),q,np.concatenate(x),k)[0]
            assert full<=upper-penalty
    print('DAG block penalties passed',flush=True)

def deletion_tests():
    for a in (P6,FIVE,PRIME,BEST,CROWN,KILLER):
        n=len(a)
        x=np.array([Q((j*7+5)%11+1) for j in range(n)],object)
        x/=sum(x)
        J,t,m=score(a,3,x)
        A=allowed(a)
        for v in range(n):
            S=np.arange(n)!=v
            J0=score(a[np.ix_(S,S)],3,x[S])[0]
            I=a[:,v].astype(bool)
            change=Q(0)
            for u in np.flatnonzero(S):
                loss=min(t[j]-3*x[v]*int(I[j]) for j in np.flatnonzero(A[u]&S))-m[u]
                change+=x[u]*loss
            assert J0==J-x[v]*(t[v]+m[v])-3*x[v]*sum(x[I])+change+4*x[v]-2*x[v]**2
            missed=S&(~I)&(~a[v].astype(bool))&((a@a)[:,v]==0)
            assert J0>=J+x[v]*(1-m[v]-3*sum(x[I])+3*sum(x[missed]))
    print('deletion and missed gaps passed',flush=True)


def main():
    price_tests()
    price_obstructions()
    gamma_tests()
    deletion_tests()
    interval_energy()
    overlap_tests()
    for q,d in ((3,2),(4,2),(5,2),(3,3)):
        count,w=tight_scan(q,d)
        assert count[0]==count[1]>0 and w==1
    for q in (3,4):
        bracket_hunt(q)
    for q in (5,6,3,4):
        j_hunt(q)
    for a in (FIVE,P6,PRIME,next(a for name,q,a in named() if name=='Mirror14')):
        tree_bound(a,3)
    print('Turn 10 Track A complete.',flush=True)

if __name__=='__main__':
    main()

