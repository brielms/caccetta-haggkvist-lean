"""Turn 12 Track A. Deterministic searches and exact replays. No file output.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn12_trackA_lab.py
"""
import math
from fractions import Fraction as Q
from random import Random
from itertools import combinations,product
import numpy as np
from scipy.optimize import minimize,linprog
from dag_turn10_trackA_lab import (masks,interval,lex,circulant,enc,prime,saturated,mutate,
    free,named,exact,solve,score,allowed,wrap,CROWN,KILLER,BEST,PRIME,ONE,directed_path,
    P6,FIVE,coefficients,near_model,tree_bound)
from dag_turn7_dagt_lab import crown,hard
BASE=next(a for name,q,a in hard() if name=='base10')
MIRROR=next(a for name,q,a in named() if name=='Mirror14')

def gamma(a,q,w):
    k=(q-1)//2
    h=q-2
    x=np.array([Q(v) for v in w],object)
    W=sum(x)
    J,t,m=score(a,q,x,k)
    G=x@t-W**2+Q(h,q)*(x@m-W**2)-Q(h*(q-1),2*q)*(W**2-min(t)**2)
    assert G-J==Q(h*(q-1),2*q)*(W**2+min(t)**2-2*(x@m))
    return G/W**2,J/W**2

def gprobe(a,q,x,steps=28,refine=False):
    n=len(x)
    B=np.eye(n)+q*a
    S=allowed(a,(q-1)//2)
    h=q-2
    l=h/q
    c=h*(q-1)/(2*q)
    val=-1e100
    for it in range(steps):
        t=B@x
        j=np.argmin(np.where(S,t,np.inf),axis=1)
        s=x@(t+l*t[j])+c*min(t)**2-1-l-c
        if s>val:
            save,val=x,s
        grad=t+l*t[j]+B.T@(x+l*np.bincount(j,weights=x,minlength=n))+2*c*min(t)*B[t.argmin()]
        z=x+.12*grad/(q*(it+1)**.65)
        y=np.sort(z)[::-1]
        x=np.maximum(z-max((y.cumsum()-1)/np.arange(1,n+1)),0)
        x=x/x.sum()
    if not refine:
        return val,save
    x=save
    t=B@x
    i,j=np.nonzero(S)
    C=np.vstack([np.column_stack([B[j],-np.eye(n)[i],np.zeros(len(i))]),
                 np.column_stack([B,np.zeros((n,n)),-np.ones(n)])])
    u=np.r_[np.ones(n),np.zeros(n+1)]
    def obj(z):
        v,m,b=z[:n],z[n:2*n],z[-1]
        return -v@(B@v+l*m)-c*b*b,-np.r_[(B+B.T)@v+l*m,l*v,2*c*b]
    z=np.r_[x,np.min(np.where(S,t,np.inf),axis=1),min(t)]
    res=minimize(obj,z,jac=True,method='SLSQP',bounds=[(0,None)]*len(z),
        constraints=[dict(type='eq',fun=lambda w:u@w-1,jac=lambda w:u),
                     dict(type='ineq',fun=lambda w:C@w,jac=lambda w:C)],
        options=dict(ftol=1e-11,maxiter=160))
    x=np.maximum(res.x[:n],0)
    p=gprobe(a,q,x/x.sum(),steps=1)
    return p if p[0]>val else (val,save)

def gsearch(q,steps=320):
    rng=np.random.default_rng(51200+q)
    rr=Random(4582+q)
    values=[]
    def test(a,x):
        assert free(a,q) and min(a.sum(1))>0
        w=[int(max(0,round(v*10**8))) for v in x]
        z,J=gamma(a,q,w)
        if z>0 or J>0:
            print('positive',q,enc(a),w,z,J,flush=True)
            raise AssertionError
        values.append(z)
    hardlist=[(name,a) for name,k,a in named() if k==q]
    if q==3:hardlist.extend([('base',BASE),('P6',P6)])
    for name,a in hardlist+[(str(j),interval(q*j+1,j)) for j in (1,2,3,5,8,11)]:
        if min(a.sum(1))==0:continue
        for j in range(5):
            x=rng.dirichlet(np.full(len(a),(.2,.5,1,3,10)[j]))
            val,y=gprobe(a,q,x,50,refine=len(a)<=36)
            test(a,y)
    for r in range(1,5):
        for off in (0,1,2):
            n=q*r+1+off
            for it in range(steps):
                if it%80==0:
                    a=interval(n,r)
                    x=rng.dirichlet(np.full(n,.55))
                    best=-1.e10
                b=masks(mutate(enc(a),q,rr))
                if min(b.sum(1))==0:continue
                z=x*rng.lognormal(0,.35,n)+.01*rng.random(n)
                if it%7==0:z=rng.dirichlet(np.full(n,.6))
                s,y=gprobe(b,q,z/z.sum(),12,refine=it%43==0)
                if s>1e-9 or it%13==0 or it%43==0:test(b,y)
                temp=.12*(.001/.12)**((it%80)/80)
                if s>=best or rr.random()<math.exp((s-best)/temp):
                    a,x,best=b,y,s
    print('Gamma',q,len(values),'zeros',values.count(0),'max',max(values),'negative',max(t for t in values if t<0),flush=True)


def leaf(q,a):
    B,p,r,z,zs=exact(a,q)
    assert free(a,q)
    return sum(p),min(B@(p*(z-(q-2))))

def sub(a,q,values,rational):
    dtype=object if rational else float
    n=len(a)
    one=np.ones(n,dtype=dtype)
    L,U=np.asarray(values,dtype=dtype).T
    b=a.astype(dtype)
    mat=q*b+np.diag(one/L)
    if rational:
        assert free(a,q)
        x,w=solve(mat,one),solve(mat.T,one)
        assert min(x)>0 and min(w)>0 and sum(x)==sum(w)
    else:
        try:
            x=np.linalg.solve(mat,one)
            w=np.linalg.solve(mat.T,one)
        except np.linalg.LinAlgError:
            return None
        if min(x)<1.e-10 or min(w)<1.e-10:return None
    y=x/L
    e=x-y
    d=sum(x)-1
    M=mat*x
    drift=q*((b-b.T)@x)
    beta=q*d+drift
    H=M@beta
    change=H-q*y*e
    values=change+y*y*U
    if rational:
        assert all(M.sum(1)==1)
        assert all(q*(sum(x)-1)+1-mat.T@x==beta)
        assert all(q*((1-np.eye(n,dtype=object)-b-b.T)@x)+(q-2)*(y-1)==beta-q*e)
        assert all(values==y*y*U+y*(beta-q*e)+q*b@(x*beta))
        assert x@beta==q*sum(x)*d
    return 1+d,min(values),int(np.argmin(values)),x,w,change

def metrics(L,U):
    d=L-1
    return U/d,U/(d+d*d/2)

def sa_roots(q):
    rng=Random(731+q)
    out={}
    fixed=[(n,a) for n,k,a in named() if k==q]
    if q==3:
        fixed.extend([('base',BASE),('cr5',crown(5))])
    for name,a in fixed:
        if sum(exact(a,q)[1])>1:out[enc(a)]=a
    best=[{},{}]
    for obj in range(2):
        for n in ([10,11,13,14,15,17,19,22,25] if q==3 else [11,13,15,17,19,21,23,27,31]):
            k=(n-1)//q
            seed=BASE if n==10 else MIRROR if n==14 else interval(n,k)
            if n%q==q-1:
                seed=circulant(n,[*range(1,k),k+1])
            for it in range(800):
                if it%200==0:
                    a=enc(seed)
                    score0=50.
                g=mutate(a,q,rng)
                m=masks(g)
                b=np.eye(n)+q*m
                p=np.linalg.solve(b,np.ones(n))
                r=np.linalg.solve(b.T,np.ones(n))
                d=p.sum()-1.
                if min(p)>1.e-9 and min(r)>1.e-9 and d>1.e-10:
                    E=b@(p*(q*d+1-b.T@p))
                    val=metrics(1+d,min(E))[obj]
                    if prime(g):out[g]=m
                    key=n,it//200
                    if key not in best[obj] or val<best[obj][key][0]:
                        best[obj][key]=val,g
                    if val<0:out[g]=m
                else:
                    val=6.+min(3.,np.maximum(0,-p).sum()+np.maximum(0,-r).sum())
                temp=.6*(.01/.6)**((it%200)/200)
                if val<=score0 or rng.random()<math.exp((score0-val)/temp):
                    a,score0=g,val
    for m in best:
        for val,g in m.values():out[g]=masks(g)
    return list(out.values())


def subhunt(q):
    rng=Random(95281+q)
    seeds=sa_roots(q)
    vals=[leaf(q,a) for a in seeds]
    assert all(v[0]>1 for v in vals)
    raw=[metrics(*v) for v in vals]
    print('SA',q,14400,'exact seeds',len(seeds),'prime',sum(prime(enc(a)) for a in seeds),
          'min ratios',*map(min,zip(*raw)),flush=True)
    leaves=[(interval(q+1),(Q(1),Q(0)))]
    for m in (2,3,5,10,30,100):
        leaves.append((interval(m,0),(Q(m),Q(q*(m-1)))))
    if q==3:
        for m in [3,4,5,6,7,10,15,25]:
            a=crown(m)
            leaves.append((a,leaf(q,a)))
    for k in [1,2,5,10,30]:
        leaves.append((interval(q*k+2,k),(1+Q(1,q*k+1),Q(q,q*k+1))))
    leaves.extend(zip(seeds,vals))
    stock=[(tuple(map(float,l)),i) for i,(_,l) in enumerate(leaves)]
    sizes={i:1 for i in range(len(leaves))}
    roots=[a for a in seeds if len(a)<=31]+[interval(q+2)]
    if q==3:roots.extend([BASE]*6+[MIRROR,BEST,PRIME,crown(5)])
    keep={}
    valid=0
    for obj in (0,1):
        for it in range(4500):
            if it%30==0:
                root=rng.randrange(len(roots))
                n=len(roots[root])
                b=[stock[0]]*n
                val=100.
            trial=b.copy()
            for _ in range(1+(it%8==0)):
                trial[rng.randrange(n)]=rng.choice(stock) if rng.random()>.22 else stock[0]
            cost=sum(sizes[c[1]] for c in trial)
            if cost>100:continue
            u=sub(roots[root],q,[c[0] for c in trial],False)
            if u is None or u[0]<1+1e-10:continue
            valid+=1
            z=metrics(*u[:2])[obj]
            v=tuple(u[:2]),(root,tuple(c[1] for c in trial))
            key=obj,root
            if key not in keep or z<keep[key][0]:
                keep[key]=z,v[1]
            if z<-.30:keep[obj,it,'bad']=z,v[1]
            if it%121==0:keep[obj,it,'rnd']=z,v[1]
            temp=.3*(.002/.3)**((it%30)/30)
            if z<=val or rng.random()<math.exp((val-z)/temp):
                b,val=trial,z
                if it%50==0 and len(stock)<len(leaves)+75:
                    sizes[v[1]]=cost
                    stock.append(v)

    cache={}
    def replay(tree):
        if type(tree)==int:return leaves[tree][1]
        if tree not in cache:
            i,kids=tree
            cache[tree]=sub(roots[i],q,[replay(x) for x in kids],True)[:2]
        return cache[tree]
    ret=[]
    for tree in set(t for _,t in keep.values()):
        L,U=replay(tree)
        assert L>1
        ret.append((*metrics(L,U),tree))
    c,b=coefficients(q)
    print('sub',q,'9000 moves','eligible',valid,'replayed',len(ret),'layers',len(cache),flush=True)
    for j in range(2):
        v=min(ret,key=lambda u:u[j])
        print('minimum sub',q,j,v[j],'outer',enc(roots[v[2][0]]),'inner refs',str(v[2][1])[:520],flush=True)
    assert all(s[1]>=-c for s in raw+ret)
    return seeds


def independent_family():
    """Polynomial certificates for all block sizes via exact interpolation identities."""
    import sympy as sp
    a=sp.Matrix(BASE)
    m=sp.Symbol("m")
    one=sp.ones(10,1)
    C=3*a+sp.diag(1,1/m,*[1]*8)
    den=467451*m-12070
    X=(C.inv()*one*den).applyfunc(sp.cancel)
    W=(C.T.inv()*one*den).applyfunc(sp.cancel)
    def positive(expr,base=1):
        p=sp.Poly(sp.cancel(expr).subs(m,m+base),m)
        assert all(c>=0 for c in p.all_coeffs()) and p.eval(0)>0
    for v in [*X,*W,den]:positive(v)
    d=sum(X)-den
    assert sp.expand(d-2*(32773*m-961))==0
    E=(C*sp.diag(*X)*(3*d*one+den*one-C.T*X)).applyfunc(sp.cancel)
    for i in range(10):
        if i!=1:positive(E[i]-E[1])
    assert sp.expand(E[1]+3*(6923709333*m**2-9350543266*m+1885547673))==0
    positive(-E[1],2)
    for v,lim in [(den,sp.Rational(-256433679,378265966)),
                  (den+d/2,sp.Rational(-20771127999,32787682304))]:
        f=E[1]/(d*v)
        assert sp.limit(f,m,sp.oo)==lim
        positive(-sp.diff(f,m)*(d*v)**2)
    for k in (1,2,3,5,13):
        blocks=[ONE,interval(k,0)]+[ONE]*8
        L,U=leaf(3,lex(BASE,blocks))
        assert (L-1)==Q(int(d.subs(m,k)),int(den.subs(m,k)))
        assert U==Q(int(E[1].subs(m,k)),int(den.subs(m,k))**2)
    print('BASE[1 <- independent m] infima',-Q(256433679,378265966),-Q(20771127999,32787682304),flush=True)

def prescribed():
    c,b=coefficients(3)
    for outer in [BASE,MIRROR,BEST,PRIME,crown(5),interval(5)]:
        count=0
        results=[]
        for a in [ONE,interval(4),interval(2,0),interval(37,0),crown(3),crown(5),crown(11),BASE,CROWN,KILLER]:
            val=leaf(3,a)
            for i in range(len(outer)):
                V=[(Q(1),Q(0))]*len(outer)
                V[i]=val
                if sub(outer,3,V,False) is None: continue
                L,U,j,x,w,H=sub(outer,3,V,True)
                if L<=1:continue
                d=L-1
                assert U+c*(d+d*d/2)>=0 and U+c*d+b*d*d>0
                if i==1 and len(a)<=10:
                    blocks=[ONE]*len(outer)
                    blocks[i]=a
                    assert (L,U)==leaf(3,lex(outer,blocks))
                results.append(metrics(L,U))
                count+=1
        print('single placements',len(outer),enc(outer)[0],count,'minima',*map(min,zip(*results)),flush=True)
    for init in (leaf(3,CROWN),leaf(3,crown(5)),(Q(2000),Q(5997))):
        for it in range(24):
            u=sub(BASE,3,[(Q(1),Q(0)),init]+[(Q(1),Q(0))]*8,True)
            init=u[:2]
            assert init[0]>1 and metrics(*init)[1]>=-c
    print('three repeated BASE chains of depth 24 checked',flush=True)

def lift(a,q,s):
    t=s+1
    out=np.kron(a,1-np.eye(t,dtype=int))+np.kron(np.eye(len(a),dtype=int),interval(t,(s-1)//q))
    B,p,r,z,zs=exact(a,q)
    N=np.eye(len(out),dtype=int)+q*out
    u=np.repeat(p/s,t)
    v=np.repeat(r/s,t)
    assert all(N@u==1) and all(N.T@v==1)
    assert sum(u)==sum(p)*Q(t,s)
    E=B@(p*(z-q+2))
    D=q*(sum(u)-1)+1-N.T@u
    assert all(N@(u*D)==np.repeat(E+q*sum(p)/s,t))
    assert prime(enc(out)) and free(out,q)==free(a,q)
    return min(E)

def boundary():
    for q in (3,4):
        a=interval(5*q+1,5)
        assert lift(a,q,q+1)==0
        a[0,2]=0
        a[0,8]=1
        u=lift(a,q,q+1)
        assert u==-Q(q*q,len(a)**2) and not free(a,q)
        s=100*q+1
        c,b=coefficients(q)
        assert u+(q+c)/s+b/(s*s)<0
        print('short cycle',q,'s',s,'ratio',q+s*u,'bracket',u+(q+c)/s+b/(s*s),flush=True)
    for q in range(3,11):
        for t,M,k in product((2,3,100,10**8),(2,10,10**7),(1,4,10**6)):
            n,d,delta,*_=near_model(q,t,M,k)
            T=1+q*d
            a=q*(M+1)
            b=1+2*q*k
            R=1+a*t
            assert T==b*a*t+1-a*k and delta==a*(t+k)-1
            assert T*delta-b*a*t*R==a*t*(b*(a*k-2)+1-a*k)-(a*k-1)**2>0
            ext=k*(M+1)*(2*q*t-1)
            closed=np.array([[1+q*t+q*ext//(M+1),q*M*t+q*M*ext//(M+1)],
                             [q*ext//(M+1),R+q*M*ext//(M+1)]],object)
            assert all(closed.sum(1)==T) and list(closed@np.array([-M*t,t],object))==[-M*t,R*t]
            ratio=q-Q(q*R*t,T*delta)
            assert ratio>q-Q(1,(M+1)*b)>=q-Q(1,3*(1+2*q))
    print('near model 288 exact parameter triples including independent extremes',flush=True)


def gap(a):
    return 1-np.eye(len(a),dtype=int)-a-a.T

def threshold(a,q,x,b):
    y=np.maximum(0,b-q*(a@x))
    return y@y+Q(q,q-2)*(x@gap(a)@x),y

def threshold_checks():
    rr=Random(995)
    for q in range(3,10):
        h=q-2
        for r in (1,2,4):
            for extra in (0,1,2):
                a=interval(q*r+1+extra,r)
                n=len(a)
                for _ in range(4):
                    x=np.array([Q(rr.randrange(15)) for i in range(n)],object)
                    W=sum(x)
                    b=Q(rr.randrange(1,2*int(W)+1))
                    V,y=threshold(a,q,x,b)
                    assert V>=b*b and V-b*b>=(W-b)*(b-sum(y))
                    u=sorted(q*a@x)
                    if u[0]>0:
                        for j in range(2,n+1):
                            t=sum(u[:j])/(j-1)
                            if j==n or t<=u[j]:break
                        V,y=threshold(a,q,x,t)
                        nu=y/t
                        assert sum(nu)==1 and nu@nu<1
                        assert t*t-y@y==(nu@(q*a@x))**2/(1-nu@nu)
                    G,J=gamma(a,q,x)
                    _,t,m=score(a,q,x,(q-1)//2)
                    c=min(t)
                    w0=Q(2*(q-1),q)
                    D=sum(Q(q-1,2*q)*(2 if 2*j<q-1 else 1)*sum((x-np.roll(x,j*r))**2)
                          for j in range(1,(q-1)//2+1))
                    assert G*W**2<=-D/w0-Q(h,2*q)*(W-c)*(W+(q-1)*c)
                    V,y=threshold(a,q,x,c)
                    k=x@t-W*W-Q(h,2)*(W**2-c*c)
                    assert k<=-Q(h,2)*(x@x-y@y)
                    assert q*G*W**2==J*W**2+(q-1)*k
        for _ in range(6):
            outer=interval(q+1)
            blocks=[directed_path(2),interval(q+2),interval(q+1)]+[ONE]*(q-2)
            g=lex(outer,blocks)
            xs=[np.array([Q(rr.randrange(10)) for _ in range(len(a))],object) for a in blocks]
            W=np.array(list(map(sum,xs)),object)
            b=Q(rr.randrange(1,2*int(sum(W))))
            bs=np.maximum(0,b-q*outer@W)
            x=np.concatenate(xs)
            V,y=threshold(g,q,x,b)
            assert V==sum(threshold(a,q,v,u)[0] for a,v,u in zip(blocks,xs,bs))+Q(q,h)*W@gap(outer)@W
            assert V>=b*b and max(gamma(g,q,x))<=0
    assert gamma(interval(4),3,[8,3,1,3])==(-Q(227,675),-Q(26,75))
    assert gamma(interval(4),3,[8,6,5,3])==(-Q(123,484),-Q(83,484))
    for q in (3,4):
        a=interval(5*q+1,5)
        a[0,2]=0
        a[0,8]=1
        B,p,r,z,zs=exact(a,q)
        V,_=threshold(a,q,p-(1-B.T@p)/10000,Q(1))
        assert V<1
        print('short cycle V-1',q,V-1,flush=True)
    for name,q,a in named():
        B,p,r,z,zs=exact(a,q)
        h=q-2
        R=B*p
        d=sum(p)-1
        g=1-B.T@p
        E=R@(z-h)
        assert p@(E-q*d)==-p@(g*g)
        V,y=threshold(a,q,p,Q(1))
        grad=Q(2*q,h)*(gap(a)@p-h*a.T@y)
        assert V-1==d*(sum(p)+1+Q(2,h)*sum(p))
        assert all(R@grad==Q(2*(q-1),h)*E-2*q*d)
        assert all(y==p)
        for i in [0,int(np.argmin(E))]:
            u=R[i]
            T=Q(1,127)
            z1,_=threshold(a,q,p+T*u,Q(1))
            assert z1<=V+T*(grad@u)+T*T*(q*q*sum((a@u)**2)+Q(q,h)*u@gap(a)@u)
    print('threshold, composition, interval, gradient checks passed',flush=True)

def threshold_hunt():
    rng=np.random.default_rng(1234567)
    for q in range(3,7):
        rr=Random(8871+q)
        count=0
        todo=[a for name,j,a in named() if j==q]
        for r in (1,2,3,4):
            g=enc(interval(q*r+1,r))
            for i in range(50):
                g=mutate(g,q,rr)
                todo.append(masks(g))
        for a in todo:
            F=gap(a)
            n=len(a)
            assert free(a,q)
            def obj(x):
                y=(1-q*a@x).clip(0)
                return y@y+q/(q-2)*x@F@x,2*q*(F@x/(q-2)-a.T@y)
            for j in range(3):
                r=minimize(obj,rng.exponential(size=n)/n,bounds=[(0,None)]*n,
                           jac=True,method='L-BFGS-B',options={'maxiter':100})
                x=np.array([Q(round(v*10**9),10**9) for v in r.x],object)
                V,_=threshold(a,q,x,Q(1))
                if V<1:
                    print('negative V-1',q,enc(a),x,V-1,flush=True)
                    raise AssertionError
                count+=1
        print('threshold search',q,count,'exact replays',flush=True)

def curvature_check(a,x):
    n=len(a)
    B=np.eye(n,dtype=int)+3*a
    p=solve(B,[1]*n)
    r=solve(B.T,[1]*n)
    P=sum(p)
    assert P
    delta,t,m=score(a,3,x)
    S=allowed(a,1)
    C=S&(t[None,:]==m[:,None])
    sets=[{i} for i in range(n)]
    for row in C:
        heads=set(np.flatnonzero(row))
        joined=set.union(*(s for s in sets if s&heads))
        sets=[s for s in sets if not s&heads]+[joined]
    sets.sort(key=lambda s:(t[min(s)],min(s)))
    b=len(sets)
    L=set()
    Z=[]
    D=[]
    steps=[]
    Y=[]
    for i in range(b-1):
        L.update(sets[i])
        mask=np.array([j in L for j in range(n)])
        phi=(~mask).astype(int)
        psi=(~S[:,mask].any(axis=1)).astype(int)
        assert np.all(phi[None,:][0][np.nonzero(C)[1]]==psi[np.nonzero(C)[0]])
        z=solve(B,phi)-sum(r[~mask])*p/P
        assert sum(z)==0 and all(B@z==phi-sum(r[~mask])/P)
        Z.append(z)
        Y.append(phi+psi)
        steps.append(t[min(sets[i+1])]-t[min(sets[i])])
        D.append(2*sum(r[mask])-2*sum(p[mask])-sum(p[(phi-psi)>0]))
    if not steps:
        assert all(x==p/P) and delta+2==2/P
        return
    Z=np.array(Z,object).T
    Y=np.array(Y,object).T
    D=np.array(D,object)
    steps=np.array(steps,object)
    Qm=-(Z.T@Y+Y.T@Z)*Q(1,2)
    assert all(p/P+Z@steps==x)
    assert delta+2==2/P+D@steps/P-steps@Qm@steps
    if len(steps)<=8:
        # Check the polynomial gradient in every basis direction.
        j=np.argmax(C,axis=1)
        H=B+B[j]
        assert all(Z.T@((H+H.T)@x)==D/P-2*Qm@steps)
        try:opt=solve(Qm,D)/(2*P)
        except Exception:return
        v=p/P+Z@opt
        assert v@H@v-2==(D@solve(Qm,D)-8*P*(P-1))/(4*P*P)
        assert all(Z.T@((H+H.T)@v)==0)

def deletions():
    rr=Random(58031)
    count=0
    for a in (FIVE,P6,interval(4),interval(7,2),BASE,PRIME,MIRROR,BEST,CROWN,KILLER):
        n=len(a)
        assert free(a,3)
        for it in range(3):
            x=np.array([Q(rr.randrange(1,9) if it else 1) for _ in range(n)],object)
            x=x/sum(x)
            curvature_check(a,x)
            d,t,m=score(a,3,x)
            e=x*(m+3*a.T@x-1)
            assert sum(e)==1-x@x+d
            S=allowed(a,1)
            masks0=range(1,2**n-1) if n<=7 else [rr.randrange(1,2**n-1) for _ in range(22)]
            for mask in masks0:
                U=np.array([bool(mask>>j&1) for j in range(n)])
                T=~U
                z=sum(x[U])
                R=Q(0)
                for i in np.flatnonzero(T):
                    Pk=min(t[j]-m[i]+3*sum(x[U&(a[:,i]==0)&(a[j]==0)]) for j in np.flatnonzero(T&S[i]))
                    assert Pk>=0
                    R+=x[i]*Pk
                left=score(a[np.ix_(T,T)],3,x[T])[0]
                assert left==d-sum(e[U])+z*z-x[U]@x[U]+R
                count+=1
    print('ordered class identities and subset deletions',count,flush=True)


def two_price():
    # A concrete oriented short-cycle control for every cutoff.
    for q in range(3,9):
        K=1
        J=1
        G=J*(q*K+1)
        z=1+q*G
        k=G+1
        s=1+q*k
        l=q*K*s
        n=s+l
        u=k+K
        v=l//q+G
        A=np.zeros((n,n),int)
        A[:s,:s]=interval(s,u)
        A[s:,s:]=interval(l,v)
        for j in range(l):
            i=j%s
            A[(i+np.arange(k))%s,s+j]=1
            A[s+j,(i+k)%s]=1
        assert not (A*A.T).any() and not free(A,q)
        B=np.eye(n,dtype=int)+q*A
        assert all(B.sum(1)==n)
        r=np.array([z]*(s)+[1]*l,object)*Q(1,(q*J+1)*n)
        assert sum(r)==1 and all(B.T@r==1)
        h=s-B[:s].sum(0)
        c=A.sum(0)-(n-1)//q
        alpha=1+q*u-s
        beta=1+q*v-l
        g0=math.gcd(K,1+q*J)
        assert alpha>0 and beta>0 and z*alpha==q*K*beta
        assert beta%(z//g0)==alpha%(q*K//g0)==0
        assert all(c==G*h) and all(B[s:].sum(0)==l+z*h)
        b=A[s:,s:].sum(0)
        assert all((b-l//q-G)%z==0)
        E=-Q(q,n*n)*(B@c).astype(object)
        val=Q(q*G*int(h@h),n*n)
        assert sum(E[:s])==val and sum(E[s:])==-z*val
        assert min(E[s:])<=-Q(q*z*G*(s*alpha**2+l),l*n*n)
        print('forbidden exact cut',q,s,l,alpha,beta,'light mean E',sum(E[s:])/l,flush=True)
    for q in range(3,10):
        for K,J in product((1,q+1,2*q+1,13*q+1),(1,2,4,13)):
            z=1+q*J*(q*K+1)
            g0=math.gcd(K,1+q*J)
            assert g0==math.gcd(z,q*K)
            for t in range(1,9):
                beta=z*t//g0
                alpha=q*K*t//g0
                assert z*alpha==q*K*beta
                avg=Q(beta,z)
                a=1+q*((avg-1)//q)
                for h in range(1-3*q,1+9*q,q):
                    assert (h-a)*(h-a-q)>=0

def commutator():
    for q in (3,4):
        # The first digit includes a cross term on unequal tight blocks.
        unequal=lex(interval(q+1),[interval(q+1)]+[ONE]*q)
        B,p,r,_,_=exact(unequal,q)
        assert all(p==r) and sum(p)==1 and min(p)<max(p)
        U=unequal-unequal.T
        Z=np.diag((p-1)/q)
        N=(B*p)@B.T-(B.T*p)@B
        rhs=(unequal*p)@unequal.T-(unequal.T*p)@unequal+U@Z-Z@U
        assert (N==q*q*rhs).all()
        C=np.array([solve(B.T,row) for row in rhs],object)
        deg=unequal.sum(1)
        cross=U*(deg[:,None]-deg[None,:])
        assert (cross%q).any()
        digit=unequal@unequal.T-unequal.T@unequal+cross
        for f,k in zip(C.flat,digit.flat):
            assert (f.numerator-f.denominator*int(k))%q==0
        n=3*q+1
        for edit in (False,True):
            a=interval(n,3)
            if edit:
                a[0,1]=a[5,6]=0
                a[0,6]=a[5,1]=1
            assert free(a,q)==(not edit)
            B,p,r,z,zs=exact(a,q)
            assert all(p==r) and sum(p)==1
            R=B*p
            N=R@B.T-(B.T*p)@B
            C=np.array([solve(B.T,row) for row in N],object)
            assert not any(np.diag(N)) and (C@B==N).all()
            assert all((C*B.T).sum(1)==0)
            for i,j in np.ndindex(a.shape):
                f=C[i,j]/(q*q)
                assert (f.numerator-f.denominator*int((a@a.T-a.T@a)[i,j]))%q==0
            m,i,j=max((C[i,j]/p[j],int(i),int(j)) for j,i in zip(*np.nonzero(a)))
            if edit:
                assert (m,i,j)==({3:(Q(1269,224),9,6),4:(Q(6623488,855385),12,9)}[q])
            else:
                assert not C.any()
            L=1+Q(1,1+q*1000)
            ids=np.eye(n,dtype=int)
            u=ids[j].astype(object)
            v=solve(B,u)
            x0=solve(B,[1]*n)
            diag=np.array([Q(1)]*n,object)
            diag[j]=1/L
            G=q*a+np.diag(diag)
            x,w=solve(G,[1]*n),solve(G.T,[1]*n)
            assert min(x)>0 and min(w)>0
            d=sum(x)-1
            tau=d/p[j]
            assert all(x==x0+tau*v)
            beta=q*d+1-G.T@x
            E=(G*x)@beta
            f=q*p[j]+u-B.T@v
            slope=q*p[j]+(B-B.T)[:,j]*p[j]-C[:,j]
            assert all(E==tau*slope+tau*tau*((B*v-np.diag(u))@f))
            assert slope[i]/p[j]==-m
            if edit:
                c,b=coefficients(q)
                assert E[i]+c*d+b*d*d<0
                print('short reverse commutator',q,i,j,m,'ratio',E[i]/d,flush=True)

def pd_negative(H,v,n,q,h,rows):
    # Fraction-free elimination of the bordered Hessian and Schur complement.
    a=[line+[b] for line,b in zip(H,v)]+[[q*h*b for b in v]+[rows-1]]
    den=1
    for k in range(n):
        p=a[k][k]
        if p<=0:return False
        for i in range(k+1,n+1):
            z=a[i][k]
            for j in range(k+1,n+1):
                a[i][j]=(a[i][j]*p-z*a[k][j])//den
        den=p
    return a[n][n]<0

def all_threshold(a,q):
    n=len(a)
    h=q-2
    outs=enc(a)
    ins=enc(a.T)
    def strong(U):
        for arcs in (outs,ins):
            seen=todo=U&-U
            while todo:
                t=todo&-todo
                todo^=t
                new=arcs[t.bit_length()-1]&U&~seen
                todo|=new
                seen|=new
            if seen!=U:return False
        return True
    nt=nc=ns=0
    for U in range(1,1<<n):
        if U&(U-1)==0 or not strong(U):continue
        nt+=1
        ids=[i for i in range(n) if U>>i&1]
        m=len(ids)
        inc=[ins[i]&U for i in ids]
        gaps=gap(a[np.ix_(ids,ids)]).tolist()
        S=U
        while S:
            if all(S&row for row in inc):
                nc+=1
                w=[row&S for row in inc]
                v=[i.bit_count() for i in w]
                H=[[f+q*h*(i&j).bit_count() for j,f in zip(w,line)] for i,line in zip(w,gaps)]
                if pd_negative(H,v,m,q,h,S.bit_count()):
                    ns+=1
                    b=a[np.ix_(ids,ids)]
                    x=h*solve(H,v)
                    y=1-q*b@x
                    assert sum(y[k] for k,i in enumerate(ids) if S>>i&1)<1
                    if min(x)>0 and all((e>=0 if S>>i&1 else e<0) for i,e in zip(ids,y)):
                        assert threshold(b,q,x,Q(1))[0]<1
                        print('threshold violation',q,enc(b),x,flush=True)
                        raise AssertionError
            S=(S-1)&U
    return nt,nc,ns

def main():
    commutator()
    independent_family()
    boundary()
    prescribed()
    for q in (3,4):
        subhunt(q)
    for q in (3,4,5,6):
        gsearch(q)
    threshold_checks()
    threshold_hunt()
    deletions()
    two_price()
    for a,counts in [(FIVE,(3,5,0)),(P6,(6,15,0)),(PRIME,(213,3691,22)),
                     (BASE,(174,2363,55)),(MIRROR,(3749,375557,242)),(BEST,(7468,809765,783))]:
        assert free(a,3) and all_threshold(a,3)==counts
        print('all induced threshold systems',enc(a),counts,flush=True)
    for a in (BASE,BEST):
        tree_bound(a,3)
    print('Turn 12 Track A exact checks passed.',flush=True)

if __name__=='__main__':
    main()
