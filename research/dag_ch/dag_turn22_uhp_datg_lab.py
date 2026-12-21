"""Turn 22. Offline, single-threaded. Only rational/integer tests certify results."""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter
from math import lcm
import numpy as np
import dag_turn19_uhp_datg_lab as old
import dag_turn14_trackA_lab as ta
from dag_controls import interval, lex
from dag_turn19_uhp_datg_lab import eye, ones, tb

def brief(v):
    return str(v) if len(str(v))<60 else str(int(v*10**12//1))+' e-12 (floor)'

def named():
    yield from ta.named()
    yield 'Best14',3,tb.BEST
    yield 'Base10',3,tb.BASE
    for n,d,s in [(4,1,7),(4,2,7),(7,1,4)]:
        yield f'C{n}[C{s},{d}]',3,lex(interval(n,2 if n==7 else 1),[interval(s,d)]*n)
    yield 'C4^3',3,np.kron(interval(4),np.ones((16,16),int))+np.kron(
        np.eye(4,dtype=int),lex(interval(4),[interval(4)]*4))

def graph_checks():
    stats=Counter()
    for name,q,A in named():
        n=len(A)
        A=np.asarray(A,dtype=int)
        if n<100: assert ta.free(A,q)
        if n>=100 and np.ptp(A.sum(1))==0:
            raw,v0=regular(A,q)
            margin=Q(q*(raw-v0),(q*int(A[0].sum())+1)**3)
            stats["graphs"]+=1
            stats["positive" if margin>0 else "zero" if margin==0 else "negative"]+=1
            print(name,q,n,"S-V/q",brief(margin))
            continue
        p=tb.solve(eye(n)+q*A,ones(n))
        if min(p)<=0:
            print('no positive law',name,q)
            continue
        total,S=old.arc_test(A,q)
        v=q*(p@((A.T@p-A@p)**2))
        margin=S-v
        assert margin==(1-sum(p))*(sum(p)-p@p)+S-total
        stats['graphs']+=1
        stats['positive' if margin>0 else 'zero' if margin==0 else 'negative']+=1
        print(name,q,n,'S-V/q',brief(margin),flush=True)
    print(stats)

def block_law(N,d,q):
    k=len(N)
    C=interval(k).astype(object)
    E=eye(k)
    B=(E+q*(C*N+E*d))
    p=tb.solve(B,ones(k))
    a=N*p
    x=lambda t:np.roll(a,-t)
    y=lambda t:np.roll(p,-t)
    P=sum(a)
    var=q*(a@((x(-1)-x(1))**2))
    # Internal/cross deficits from closed offset unions.
    h=q-2
    z=sum(x(t) for t in range(2,q))
    din=q*(h*x(1)-z)
    dc=y(1)-p+q*(h*x(2)-z)
    S=a@(d*p*din+x(1)*dc)
    return p,P,S,var

def block_graph(N,d):
    return lex(interval(len(N)),[interval(t,r) if r else np.zeros((t,t),int)
                                   for t,r in zip(N,d)])

def find_block():
    for k in [4,5,6]:
        for size in range(k,24):
            for N in product(range(1,9),repeat=k):
                if N[0]!=max(N) or sum(N)!=size: continue
                N=np.array(N,object)
                for d in product(*(range((t-1)//3+1) for t in N)):
                    d=np.array(d,object)
                    p,P,S,var=block_law(N,d,3)
                    if min(p)>0 and S>var:
                        A=block_graph(N,d)
                        assert old.arc_test(A,3)[1]==S
                        print('block search hit',N,d,p,P,S,var,min(tb.solve(eye(size)+3*A.T,ones(size))))
                        return

def q4_matrix():
    L=np.zeros((6,6),object)
    vals='''.24999975051223872 .8397607624317834 .2498536171344745 .99999999995
    .2467982 .9999591736498745 .00016911703165345 .00022815519319435191
    .17065448394951185 1.3981303592946383e-05 .22107735897552294
    .22106769005001492 .02646441787894605 .09989840375763628'''
    for ij,v in zip([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4),
                     (4,0),(4,4),(4,5),(5,0),(5,1),(5,5)],vals.split(),strict=True):
        L[ij]=Q(v)
    return L

def limits(L,q):
    n=len(L)
    assert min(L.flat)>=0 and max(L.flat)<=1 and max(L.diagonal())<=Q(1,q)
    A=((L>0)&(eye(n)==0)).astype(int)
    assert tb.free_strong(A,q)
    D=L.copy()
    D[(D==0)&(eye(n)==0)]=-3
    R=[D]
    for _ in range(q-3):
        z=np.maximum.reduce([np.where((R[-1][:,i,None]>=0)&(D[i,:]>=0),
                           R[-1][:,i,None]+D[i,:],-3) for i in range(n)])
        R.append(np.minimum(1,z))
    return [np.maximum(0,Z) for Z in R]

def law(L,q):
    w=tb.solve(L,ones(len(L)))
    y=tb.solve(L.T,ones(len(L)))
    return w,y

def terms(w,R,q):
    M,T=R[q//2-1],R[q-q//2-2]
    b=sum(w)-q+(M-M.T)@w
    assert w@b==sum(w)*(sum(w)-q)
    return b,T

def all63(w,b,T):
    rows=[]
    for mask in range(1,64):
        x=np.array([(mask>>i)&1 for i in range(6)],object)*w
        val=x@(b+T@(w-x))
        rows.append((val,val/sum(x)/(sum(w)-4),mask))
    return min(rows),min(rows,key=lambda t:t[1])
def near():
    L=q4_matrix()
    w,y=law(L,4)
    b,T=terms(w,limits(L,4),4)
    lo,ratio=all63(w,b,T)
    assert lo==ratio and lo[2]==2 and 5<lo[0]*10**12<6 and 115490632<lo[1]*10**12<115490633
    assert min(y)>0 and list(np.flatnonzero(b<0))==[1]
    print('decimal w,y',w.astype(float),y.astype(float),'beta',b.astype(float))
    print('minima',[(brief(u),brief(v),k) for u,v,k in all63(w,b,T)])
    H=np.linalg.inv(L.astype(float)[None])
    x=H.sum(2)[0]
    M,U=old.continuous(L.astype(float)[None],4)
    U=U[0]
    np.fill_diagonal(U,0.)
    delta=x.sum()-4
    beta=delta+(M[0]-M[0].T)@x
    links=(U+U.T)*x
    rows=beta+U@x
    m=rows-links.sum(1)
    retained=np.ones(6)
    val=delta*x.sum()
    for _ in range(5):
        j=np.argmax(np.where(retained,m,-np.inf))
        retained[j]=0
        val-=x[j]*m[j]
        m+=links[:,j]
        mass=retained@x
        recompute=(retained*x)@(beta+U@((1-retained)*x))
        print('drop',j,mass,val,recompute,val/mass/delta)
    stats=Counter()
    for i,j in zip(*np.where(L)):
        for e,sign in product((5,10,15,20,30),(-1,1)):
            K=L.copy()
            K[i,j]+=Q(sign,10**e)
            if K[i,j]<=0 or K[i,j]>(Q(1,4) if i==j else 1): continue
            w,y=law(K,4)
            if min(w)<=0: continue
            b,T=terms(w,limits(K,4),4)
            v,h=all63(w,b,T)
            assert v[0]>0
            stats['perturb']+=1
            stats['two']+=int(min(y)>0)
    for e in (10,15,20,25,30):
        N=10**e+1
        J=tb.round_types(L,4,N)
        w,y=law(J*Q(1,4*N),4)
        if min(w)<=0: continue
        b,T=terms(w,old.reach_counts(J,4,N,2),4)
        assert all63(w,b,T)[0][0]>0
        stats['finite']+=1
    print(stats,flush=True)


def seeds(q):
    for name,t,L in tb.seeds():
        if t==q: yield name,np.asarray(L,float)
    for d in (1,2,3):
        n=q*d+1
        L=.999*(interval(n,d)+np.eye(n)/q)
        yield f'circ{d}',L
    for d in (1,2,3):
        n=q+1
        A=interval(n)
        # Replace last vertex by a chain of detours, all parallel to last.
        B=lex(A,[np.zeros((1,1),int)]*q+[np.triu(np.ones((d+1,d+1),int),1)])
        L=.997*(B+np.eye(len(B))/q)
        L[-d-1:,-d-1:]=.95*np.eye(d+1)/q+.01*np.triu(np.ones((d+1,d+1)),1)
        yield f'detour{d}',L
    if q==4: yield 'history',q4_matrix().astype(float)
    for name,t,N,J in old.fixtures():
        if t==q and ('heavy' in name or 'small' in name or 'compact' in name):
            yield name,np.asarray(J,float)/(q*N)

def objective(K,q,mode,both):
    count,n,_=K.shape
    out=np.full(count,np.inf)
    try: inv=np.linalg.inv(K)
    except np.linalg.LinAlgError: return out
    w,y=inv.sum(2),inv.sum(1)
    good=(w.min(1)>1.e-8)
    if both: good&=y.min(1)>1.e-8
    if not good.any(): return out
    M,T=old.continuous(K[good],q)
    w=w[good]
    delta=w.sum(1)-q
    beta=delta[:,None]+((M-M.transpose(0,2,1))@w[:,:,None])[:,:,0]
    a=w*beta
    np.einsum('ijj->ij',T)[:]=0
    # Minimize the normalized slack on a sequence of genuine cuts.
    if mode=='direct':
        credit=np.maximum(0,beta)
        caps=T*w[:,:,None]
        v=a+(np.minimum(credit[:,None,:],caps)*w[:,None,:]).sum(2)
        ratio=v/w
        active=(a<0).astype(float)
        res=ratio.min(1)
        for _ in range(min(n,5)):
            reach=(active[:,None,:]@caps)[:,0,:]
            score=(active*a+np.minimum(reach,credit)*w).sum(1)
            mass=(active*w).sum(1)
            res=np.minimum(res,np.where(mass>0,score/np.maximum(1e-14,mass),np.inf))
            extra=np.minimum(np.maximum(reach-credit,0)[:,None,:],caps)
            loss=v-(np.minimum(caps,credit[:,None,:])*w[:,None,:]).sum(2)+(
                (caps-extra)*w[:,None,:]).sum(2)
            idx=np.argmax(np.where(active>0,loss/w,-np.inf),1)
            active[np.arange(len(w)),idx]=0
    else:
        active=np.ones_like(w)
        res=np.full(len(w),np.inf)
        for _ in range(n-1):
            outer=(T@((1-active)*w)[:,:,None])[:,:,0]
            inner=(T.transpose(0,2,1)@(active*w)[:,:,None])[:,:,0]
            marginal=beta+outer-inner
            idx=np.argmax(np.where(active>0,marginal,-np.inf),1)
            active[np.arange(len(w)),idx]=0
            val=(active*w*(beta+(T@((1-active)*w)[:,:,None])[:,:,0])).sum(1)
            res=np.minimum(res,val/(active*w).sum(1))
    out[good]=res/np.maximum(.00001,np.minimum(1,delta))
    return out

def descend(K,q,mode,both,rng,steps):
    K=K.copy()
    n=len(K)
    up=1-np.eye(n)*(1-1/q)
    pos=np.argwhere(K>0)
    v=best=objective(K[None],q,mode,both)[0]
    if not np.isfinite(v): return None
    record=K
    r=np.arange(15)
    for t in range(steps):
        cand=np.repeat(K[None],len(r),axis=0)
        i,j=pos[rng.integers(len(pos),size=len(r))].T
        sign=rng.choice([-1,1],size=len(r))
        room=np.where(sign>0,up[i,j]-K[i,j],K[i,j])
        H=np.linalg.inv(K)
        w,y=H.sum(1),H.sum(0)
        rates=(H[:,i].T*w[j,None]/w-H[j,i,None])*sign[:,None]
        if both: rates=np.maximum(rates,(H[j]*y[i,None]/y-H[j,i,None])*sign[:,None])
        size=np.minimum(room,1/np.maximum(1e-12,rates.max(1)))
        cand[r,i,j]+=sign*size*rng.choice([.01,.3,.8,.99,.9999],len(r))
        # Move the weights directly with simultaneous rebalancing of all rows.
        z=rng.uniform(-1,1,(4,n))*10**rng.uniform(-4,-.15,(4,1))
        altered=w*(1+z)
        scale=K@altered.T
        cand[-4:]=K/scale.T[:,:,None]
        cand=np.where(K>0,np.clip(cand,1e-11,up-1e-11),0.)
        costs=objective(cand,q,mode,both)
        k=np.argmin(costs)
        if costs[k]<v+.012*(1-t/steps)**2*rng.exponential():
            v,K=costs[k],cand[k]
            if v<best: best,record=v,K
    return best,record

def search(steps):
    rng=np.random.default_rng(220323)
    allstats=Counter()
    for q in range(3,9):
        for mode in (['direct','relay'] if q==3 else ['relay']):
            for both in [False,True]:
                stats=Counter()
                low=(np.inf,'')
                for name,L in seeds(q):
                    hit=descend(L,q,mode,both,rng,steps)
                    if hit is None: continue
                    val,K=hit
                    low=min(low,(val,name))
                    # Exact rational test of decimal and finite rounding.
                    H=np.array([[min(Q(str(t)),Q(1,q) if i==j else 1)
                                 for j,t in enumerate(row)] for i,row in enumerate(K)],object)
                    N=10**18+1
                    J=tb.round_types(H,q,N)
                    for finite,M in enumerate([H,J*Q(1,q*N)]):
                        w,y=law(M,q)
                        if min(w)<=0 or (both and min(y)<=0):
                            stats['skipped law']+=1
                            continue
                        stats['finite' if finite else 'limit']+=1
                        stats['strict one']+=int(min(y)<=0)
                        R=old.reach_counts(J,q,N,q//2) if finite else limits(M,q)
                        b,T=terms(w,R,q)
                        stats['debt']+=int(min(b)<0)
                        for direct in (True,False):
                            value,X,_=old.cut(w,b,T,direct)
                            if value<0:
                                stats['direct fails' if direct else 'relay fails']+=1
                                if not direct or q==3:
                                    print('KILL',q,mode,name,both,direct,X,brief(value),K.tolist(),flush=True)
                                    raise AssertionError("new negative cut")
                print('scan',q,mode,both,low,stats,flush=True)
                allstats+=stats
    print('combined',allstats)
    assert allstats["relay fails"]==0

def arc_integral(J,q,N,finite):
    """Compressed interval union. Evaluate affine cells on the offset circle."""
    J=J.astype(object)
    n=len(J)
    w,y=law(J*Q(1,q*N),q)
    assert min(w)>0
    p=w/q
    if finite:
        size=N
        R=old.reach_counts(J,q,N,q-2)
        widths=(J-eye(n))//q
        reach=R[-1]*N+eye(n)-1
        atom=p/N
    else:
        size=q*N
        R=limits(J*Q(1,q*N),q)
        widths=J
        reach=R[-1]*size
        reach[(reach==0)&(eye(n)==0)]=-1
        atom=p*0
    reach=np.array([[int(t) for t in row] for row in reach],object)
    out=[[(k,int(reach[i,k])) for k in range(n) if reach[i,k]>=0] for i in range(n)]
    f=int(finite)
    total=Q()
    for i,j in zip(*np.where(widths>0)):
        start=f*int(i==j)
        stop=start+int(widths[i,j])-f
        common=[]
        static={0}
        moving={0}
        moving.update(t for h,t in out[j])
        for k in np.flatnonzero((widths[i]>0)&(widths[j]>0)):
            a=f*int(i==k)
            c=f*int(j==k)
            b=a+int(widths[i,k])-f
            d=c+int(widths[j,k])-f
            common.append((int(k),a,b,c,d))
            static.update([a,b])
            moving.update([c,d])
            for h,t in out[k]:
                static.add(b+t)
                moving.add(d+t)
        cuts={start,stop}
        for u in static:
            for v in moving:
                z=(u-v)%size
                if start<=z<=stop: cuts.add(z)
        cuts=sorted(cuts)
        def sample(theta):
            # Twice the coordinate of the sample. Lattice points use even theta.
            W=2*size
            slots=[[] for _ in range(n)]
            remove=[0]*n
            remove[j]=2*f  # The closed start j is excluded from punctured Z.
            def add(h,x,y):
                if y-x+2*f>=W:
                    slots[h]=[(0,W-2*f)]
                    return
                x,y=x%W,y%W
                if x<=y: slots[h].append((x,y))
                else: slots[h].extend([(x,W-2*f),(0,y)])
            for h,t in out[j]: add(h,theta,theta+2*t)
            for k,a,b,c,d in common:
                for shift in [theta,theta-W]:
                    u,v=max(2*a,shift+2*c),min(2*b,shift+2*d)
                    if v<u or (not f and u==v): continue
                    remove[k]+=v-u+2*f
                    for h,t in out[k]: add(h,u,v+2*t)
            counts=[]
            for r,span in enumerate(slots):
                length=-remove[r]
                last=-2*f
                for a,b in sorted(span):
                    length+=max(0,b-max(last,a-2*f))
                    last=max(last,b)
                assert 0<=length<=W
                counts.append(length)
            return sum(p[h]*int(t) for h,t in enumerate(counts) if t)/W
        area=Q()
        if finite: area=sum(sample(2*z) for z in cuts)
        for a,b in zip(cuts,cuts[1:]):
            if not finite: area+=(b-a)*sample(a+b)
            elif b-a>1: area+=(b-a-1)*(sample(2*(a+1))+sample(2*(b-1)))/2
        total+=p[i]*p[j]*((q-2-atom[i]-(q-3)*atom[j])*int(widths[i,j])-q*area)/size
    var=p@((1-(J.T@w)*Q(1,q*N))**2)/q
    true=(1-sum(p))*(sum(p)-p@atom)+var
    assert total>=true
    return total-var

def type_arcs():
    stats=Counter()
    for name,q,N,J in old.fixtures():
        if name.startswith('alt') and (name.endswith('graph') or name.endswith('.1')): continue
        for rev,K in enumerate([J,J.T]):
            pair=[arc_integral(K,q,N,f) for f in (True,False)]
            print('integral',name,rev,*map(brief,pair),flush=True)
            for j,t in enumerate(pair):
                stats[j,'pos' if t>0 else 'neg' if t<0 else 'zero']+=1
    print(stats)

def bits(s):
    while s:
        t=s&-s
        yield t.bit_length()-1
        s-=t

def regular(A,q):
    n=len(A)
    r=int(A[0].sum())
    assert (A.sum(1)==r).all() and np.isin(A,[0,1]).all()
    O=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in A]
    I=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in A.T]
    R=O[:]
    for s in range(1,q+1):
        if s==q-2: B=R[:]
        assert all(not ((t>>i)&1) for i,t in enumerate(R))
        if s==q: break
        for i,t in enumerate(R[:]):
            for j in bits(t): R[i]|=O[j]
    raw=full=0
    for i,row in enumerate(O):
        for j in bits(row):
            U=row&O[j]
            Z=B[j]
            for k in bits(U): Z|=B[k]
            Z&=~U
            F=((1<<n)-1)&~(I[j]|O[j]|(1<<j))
            W=(O[j]&~U)|(F&~I[i])
            assert Z&~W==0
            raw+=(q-2)*r-Z.bit_count()
            full+=(q-2)*r-W.bit_count()
    v=sum((u.bit_count()-r)**2 for u in I)
    assert full==n*r*(q*r+1-n)+v<=raw
    return raw,v

def killers():
    for N,d,goal in [([5,1,1,1],[1,0,0,0],Q(78240,401**3)),
                     ([5,5,5,9],[1,1,1,2],Q(16472965755-4172064270,90677**3))]:
        N,d=np.array(N,object),np.array(d,object)
        A=block_graph(N,d)
        p,P,S,v=block_law(N,d,3)
        assert P>1 and min(p)>0 and tb.free_strong(A,3)
        assert min(old.graph_law(A.T,3))>0
        assert S-v==goal and old.arc_test(A,3)[1]==S
        if min(d)>0: assert all((A@row)[row>0].min()>0 for row in A)
        print('weighted kill',list(N),list(d),P,S,v,S-v)
    for q in range(3,9):
        k=q+2
        for r in (q+2,2*q+5,10007):
            t=q-2
            d=np.array([0]*q+[1,1],object)
            N=r-np.roll(d,1)
            b=sum(N)
            assert b==k*r-2
            p,P,S,v=block_law(N,d,q)
            assert min(p)==max(p)==Q(1,1+q*r)
            assert S*(1+q*r)**3==q*t*(1-r) and v*(1+q*r)**3==q*(4*r-2)
            assert N@(sum(np.roll(d,-i) for i in range(1,q-1))-t*d)==t
            raw=(q+1)*t*((k-1)*r-1)
            vv=(q+1)*(4*r-2)
            D=r+b
            assert raw>vv and (q+1)*b>1+q*D
            if r==q+2:
                outer=interval(q+1)
                inner=block_graph(N,d)
                A=lex(outer,[inner]*(q+1))
                assert regular(A,q)==(raw,vv)
                L=lex(outer,[interval(k)]*(q+1)).astype(object)
                diag=np.array([Q(a,c) for a,c in zip(np.tile(d,q+1),np.tile(N,q+1))],object)
                L+=eye(len(L))*diag
                w=np.tile(N,q+1)*Q(1,D)
                assert (L@w==1).all()
                scale=lcm(*(t0.denominator for t0 in diag))
                if q in (3,4):
                    excess=arc_integral(L*(q*scale),q,scale,False)
                    assert excess==Q(q*(raw-vv),(q*D)**3)
                print('regular kill',q,r,len(A),D,raw,vv,raw-vv,flush=True)
    r=38
    n=116
    c=np.array([-6,6]*(n//2),object)
    p=ones(n)/115
    z=(118-3*c)*Q(1,115)
    mu=Q(118,115)
    V=p@((z-mu)**2)
    tau=mu+V/(sum(p)*(mu-min(z)))
    assert c@c==4176<4408==n*r and tau==max(z)
    assert 1-sum(p/z)==(2*(sum(p)-1)-V/(min(z)*tau))/mu<0

def six():
    A=np.zeros((6,6),int)
    for i,S in enumerate([[1,3],[2,3,4],[3,4,5],[4],[5],[0]]): A[i,S]=1
    return A

def obstruction():
    for A,d,u,v in [
        (six(),[-1,9,10,-10,-3,1],[2,0,0,0,0,0],[0,0,0,0,0,2]),
        (next(A for name,q,A in named() if name=='overlap6'),
         [15,-19,15,-20,16,1,20,-18,-20,-2,18,0],[0]*10+[4,4],[0]*6+[2]+[0]*5)]:
        assert tb.free_strong(A,3) and ta.saturated(A,3)
        F=ta.gap(A)
        d,u,v=map(np.array,(d,u,v))
        assert min(A.T@d-(F-A.T)@u)>0 and min(-A@d-(F-A)@v)>0
        if len(A)==12:
            assert ta.prime(A) and min(old.graph_law(A,3))>0
        print('SNC image separator',len(A),A.T@d-(F-A.T)@u,-A@d-(F-A)@v)

def deletion(A,q,x):
    n=len(A)
    K=eye(n)+q*A-1
    F=ta.gap(A)
    h=q-2
    a=sum(x)
    u=K@x
    for mask in range(1,2**n-1):
        z=np.array([x[i]*((mask>>i)&1) for i in range(n)],object)
        Y=[i for i in range(n) if not (mask>>i)&1]
        w=x-z
        t=w+q*A@z
        price=sum(t[Y]**2-np.maximum(0,(t-u)[Y])**2)
        G=q*q*sum((A@z)[Y]**2)-z@z+Q(q,h)*(z@F@z)-2*q*(z@A@z)
        actual=sum(np.maximum(0,(a-q*A@w)[Y])**2)+Q(q,h)*(w@F@w)-a*a
        assert actual==G+Q(2*(q-1),h)*(x@K@z)-Q(2,h)*(w@u)-price
        if len(Y)==n-1:
            v=next(bits(mask))
            assert G==(q*q*int(A[:,v].sum())-1)*x[v]**2
        if len(Y)==n-2:
            i,j=bits(mask)
            if A[j,i]: i,j=j,i
            if A[i,j]:
                singles=sum((q*q*int(A[:,s].sum())-1)*x[s]**2 for s in [i,j])
                assert G-singles==2*q*q*x[i]*x[j]*int(A[:,i]@A[:,j])-q*q*x[j]**2-2*q*x[i]*x[j]

def thresholds():
    obstruction()
    for A,q in [(six(),3),(interval(4),3),(interval(5),4),(interval(7,2),3),
                (lex(interval(4),[interval(4)]+[np.zeros((1,1),int)]*3),3)]:
        n=len(A)
        deletion(A,q,ones(n) if n==6 else old.graph_law(A,q))
        deletion(A,q,np.array([Q(i*i+2,11) for i in range(n)],object))
        if q==3:
            # All minimal genuine price supports on both orientations.
            for B in (A,A.T):
                M=old.balls(B,2)[2]-2*B
                supports=[]
                for k in range(1,n+1):
                    for ids in combinations(range(n),k):
                        if any(S<=set(ids) for S in supports): continue
                        if any(max(col)<=0 and min(col)<0 for col in M[list(ids)].T): continue
                        C=old.exact_matrix((-M[list(ids)]).T).col_join(-old.sp.eye(k))
                        for T in combinations(range(n),k-1):
                            H=C[list(T),:].col_join(old.sp.ones(1,k))
                            if not H.det(): continue
                            y=H.inv()[:,-1]
                            if max(C*y)<=0:
                                assert min(y)>0 and sum(y)==1
                                supports.append(set(ids))
                                break
                assert supports
                print('price support sizes',n,[len(S) for S in supports])
    for r in range(2,101):
        for q in [3,4]:
            h=q-2
            n=q*r
            avg=lambda u:q*q*r+Q(q,h)*(u-2)*(u-1-2*r)-q*q*r*r
            assert avg(n)==Q(q,h)*((h*h-q)*r+2)
            assert (avg(n)<0 if q==3 else avg(n)==4 and avg(n-1)<0)
    for r,k in [(4,1),(5,2),(6,2),(7,2),(8,3)]:
        assert (8*k-2*r+1)**2<=16*r<(8*k+8-2*r+1)**2
        assert 2*r**4>(4*r-1)*(r*r+k*r*(r-1))
    assert 3*108-2*66>180 and 6**2>16*2 and 5**2>16
    r=old.sp.symbols('r')
    assert old.sp.expand((2*r*r-11*r-3).subs(r,r+9))==2*r*r+25*r+60
    assert old.sp.expand(r**3/2-r*r-(5*r/12-Q(1,8))*r*(r-1)-r*(2*r*r-11*r-3)/24)==0

def general_arcs(A,q,p):
    n=len(A)
    P=sum(p)
    J=1-eye(n)
    eps=1-P
    o=A@p
    inc=A.T@p
    F=J-A-A.T
    assert (p+q*o==1).all()
    U=(A*p)@A.T
    E=(1-A.T)*p@F.T
    D=p[None,:]-p[:,None]+(q-3)*(1-p)[None,:]+q*(U-E)
    M=A*p*p[:,None]
    lhs=eps*(P-p@p)+q*(p@((inc-o)**2))
    defect=(M*(A.T*p+((A*p)@A).T)).sum()
    assert (M*D).sum()==lhs-q*defect
    integral=np.isin(A,[0,1]).all()
    if not integral: return defect
    assert defect==0
    R=old.balls(A,q)[q//2]
    a,c=R@p,R.T@p
    g=(J-R-R.T)@p
    b=P-1+a-c
    U=(R*p)@R.T
    E=(1-R.T)*p@(J-R-R.T).T
    X=((R*p)@R).T
    H=q*(U-E+X+(g-a-b)[None,:]+a[:,None]-a[None,:])
    assert (H*R*p*p[:,None]).sum()==q*(eps*(p@a)+p@((a-c)**2))
    if q==3:
        assert ((H-D)*A==0).all()
        for i in range(n):
            S=A[i]*p
            assert S@D[i]==4*(S@S)+9*(S@A@S)-o[i]-3*(S@F@(p*F[i]))
    lam=tb.solve(eye(n)+q*A.T,ones(n))
    C=(eye(n)+q*A)*p
    Y=C.T-eye(n)
    Y[-1]=ones(n)
    pi=tb.solve(Y,eye(n)[-1])
    assert (pi@C==pi).all()
    for f in [ones(n)[:,None]*(lam/p)[:,None]+np.zeros_like(A),
              (pi/p)[:,None]+np.zeros_like(A),p[:,None]+inc[None,:]]:
        ff=M*f
        trans=sum(p[i]*p[j]*p[k]*(f[i,j]-f[j,k])
                  for i,j in zip(*np.where(A)) for k in np.flatnonzero(A[i]*A[j]))
        delta=inc-o
        assert (ff*D).sum()==q*((ff*(eps+delta[:,None]+delta[None,:]+2*(o[:,None]-o[None,:]))).sum()+trans)
    return defect

def arc_identities():
    for A,q in [(tb.BASE,3),(tb.BEST,3),(interval(4),3),(interval(5),4),(interval(7),6)]:
        general_arcs(A,q,old.graph_law(A,q))
    K=np.array([[0,2,-5],[-5,0,8],[8,-5,0]],object)*Q(1,5)
    A=(K+1-eye(3))*Q(1,3)
    defect=general_arcs(A,3,np.array([135,215,85],object)*Q(1,436))
    assert defect>0
    print('fractional defect',defect)

def local(A,p,ids):
    X=list(ids)
    F=ta.gap(A)
    x=p*0
    x[X]=p[X]
    s=sum(x)
    d,n=A@x,A.T@x
    ext=F@(p-x)
    z=p+2*d-ext
    w=F@p-d
    C=x@w
    avg=x@n/s
    moment=(x*(n-avg))@(n+z)
    U=(A*x)@A.T
    E=F@p-((A.T*x)@F.T)
    assert avg*C==moment+((x[:,None]*x*A)*(E-U)).sum()
    for i,j in zip(*np.where(A*x[:,None]*x)):
        sub=np.flatnonzero(A[i]*A[j]*x)
        if len(sub):
            kappa=min(p[k]+3*A[k,sub]@p[sub] for k in sub)
            assert 3*(E[i,j]-U[i,j])>=p[j]-kappa
    a=A@(p-x)
    c=A.T@(p-x)
    eps=1-sum(p)
    assert (1-3*eps)*C==x@(3*w*w+p*(2*a-c-eps)-3*(a-c)*w)-(
        x[:,None]*x*A*(p[None,:]-p[:,None]+3*(U-E))).sum()
    rho=np.zeros_like(F,dtype=object)
    for i in X:
        if d[i]: rho[i]=A[i]*x/d[i]
        else: rho[i,i]=Q(1)
    col=rho.T@x
    pair=rho@rho.T
    inside=x[:,None]*x
    overlap=(x[:,None]*rho*U).sum()
    loss=sum(x[h]*x[k]*rho[h,i]*pair[i,k] for h,i in zip(*np.where(A*inside))
             for k in np.flatnonzero(A[h]*A[i]*x))
    assert 0<=loss<=overlap
    bound=Q(sum((x-col)**2)+sum(x*x*(1-pair.diagonal())))/2+Q(5,2)*(F*inside*pair).sum()
    bound+=(A*pair*(3*col-x)[:,None]*x).sum()-3*(overlap+loss)
    assert 3*C>=bound
    return C

def cut_checks():
    Z=old.circulant(31,[1,2,4,8,16])
    assert ta.free(Z,3) and (Z.sum(0)==5).all()
    for i in range(len(Z)):
        ids=np.flatnonzero(Z[i])
        S=Z[np.ix_(ids,ids)]
        assert (S.sum(0)==1).all() and (S.sum(1)==1).all() and tb.free_strong(S,3)
    assert local(Z,old.graph_law(Z,3),range(31))>0
    ntests=0
    for A in [interval(4),interval(7,2),lex(interval(4),[interval(4)]+[np.zeros((1,1),int)]*3),
              block_graph([5,1,1,1],[1,0,0,0])]:
        p=old.graph_law(A,3)
        for mask in range(1,1<<len(A)):
            assert local(A,p,bits(mask))>=0
            ntests+=1
    A=lex(interval(4),[interval(4)]*4)
    assert local(A,old.graph_law(A,3),range(16))==0
    print('centered and selector tests',ntests+2)

def cycle_checks():
    rng=np.random.default_rng(222)
    runs=0
    for q in range(3,12):
        om=Q(q,q+1)
        for n in (q+1,q+2,2*q+1):
            for _ in range(4):
                L=interval(n).astype(object)
                for i in range(n):
                    L[i,i]=Q(int(rng.integers(1,100)),100*q)
                    L[i,(i+1)%n]=Q(int(rng.integers(60,101)),100)
                w,y=law(L,q)
                assert min(w)>0
                b,T=terms(w,limits(L,q),q)
                m=q//2
                B=0
                for j in reversed(range(n-m)):
                    B=1-Q(int(j<m),q)-Q(B,q)
                    assert 0<B<=1
                assert all(b>=(n-q-1)*om+B*(w-om))
                assert old.cut(w,b,T,False)[0]==0
                if q==3:
                    assert old.cut(w,b,T,True)[0]==0
                    for i in np.flatnonzero(b<0):
                        assert n==4 and w[i]<om and b[(i+1)%n]>=-7*b[i]
                runs+=1
    print('cycle checks',runs)

def contrast():
    # Independent exact parameter scan with positive laws on both sides.
    stats=Counter()
    for q in range(3,9):
        for low,e in product((True,False),(2,4,6)):
            L=tb.paired(q,Q(1,10**e),low)
            w,y=law(L,q)
            assert min(w)>0 and min(y)>0 and max(w)>10**7*min(w) and max(y)>10**7*min(y)
            b,T=terms(w,limits(L,q),q)
            assert old.cut(w,b,T,False)[0]==0
            bad=old.cut(w,b,T,True)[0]<0
            assert not bad or q>=4
            stats['tested']+=1
            stats['direct fail']+=int(bad)
            stats['debt']+=int(min(b)<0)
    print('contrast',stats,flush=True)

def integral_check():
    for q in (3,4,5):
        n=q+1
        N=2*q+1
        D=interval(n).astype(object)*(N-1)+eye(n)
        D[0,0]=2
        D[1,2]=N
        J=q*D+eye(n)
        A=np.zeros((n*N,n*N),int)
        for i,j in zip(*np.where(D)):
            for a in range(N):
                for t in range(int(D[i,j])):
                    A[i*N+a,j*N+(a+t+int(i==j))%N]=1
        p=old.graph_law(A,q)
        S=old.arc_test(A,q)[1]
        print("literal comparison at",q,flush=True)
        assert arc_integral(J,q,N,True)==S-q*(p@((A.T@p-A@p)**2))
        w=tb.solve(J,ones(n)*q*N)
        b,T=terms(w,old.reach_counts(J,q,N,q//2),q)
        assert old.cut(w,b,T,False)[0]==0

def classification():
    # Verify the selector and both identities of the cell payment.
    for d in range(1,7):
        k=3*d+1
        C=interval(k,d)
        for n in (1,2,4):
            A=lex(C,[np.triu(np.ones((n,n),int),1)]*k)
            P=np.zeros_like(A)
            for i in range(k):
                for t in range(n):
                    P[n*i+t,n*((i+d)%k)+n-1]=1
            assert (P@A==ta.gap(A)).all()
            assert np.all(P<=A)
            Qmat=np.linalg.matrix_power(interval(k),d)
            assert (C+Qmat@C+Qmat@Qmat@C==1-eye(k)).all()
            mass=np.array([Q(j+1,10*k*n*n) for j in range(n)],object)
            M=sum(mass)
            later=np.triu(np.ones((n,n),int),1)@mass
            a=Q(1,3)-mass/3-d*M-later
            assert min(a)>=0
            t=a[-1]-a
            H2=(mass@mass)/M**2
            Di,Ti=mass@later,mass@t
            assert Di-Ti==M*M*(mass[-1]/M-H2)/3
            assert mass@a==M*(Q(1,3)-d*M-M/3)-Di/3>=5*(Di-Ti)
    assert Q(25+4,22)<Q(3,2)
    # Nonzero off-diagonal coefficient check is algebraic in the note.
    print('selector classification checks passed',flush=True)

def local_bounds():
    for A in (tb.BASE,tb.BEST,block_graph([5,1,1,1],[1,0,0,0]),
              lex(interval(4),[interval(4)]*4)):
        p=old.graph_law(A,3)
        F=ta.gap(A)
        U=(A*p)@A.T
        for i,j in zip(*np.where(A)):
            S=np.flatnonzero(A[i]*A[j])
            if not len(S): continue
            N=F[j]*np.any(A[S],axis=0)
            top=p[j]-p[i]+3*(U[i,j]-N@p)
            for k in S:
                a=A[k,S]@p[S]
                assert top<=p[k]-p[i]+3*a
                T=np.flatnonzero(A[j]*A[k])
                for v in (T if len(T) else [k]):
                    c=A[v,T]@p[T]
                    assert top<=U[i,j]-U[j,v]-p[i]+2*a+c
    # Signed cost identity and simultaneous price covers on genuine examples.
    for A in (interval(4),interval(7,2),lex(interval(4),[interval(4)]*4)):
        n=len(A)
        F=ta.gap(A)
        U=F-(old.balls(A,2)[2]-A)
        K=eye(n)+3*A-1
        x=old.graph_law(A,3)
        y=np.maximum(1-3*A@x,0)
        assert (F@x==A.T@y).all() and sum(y)==1
        eta=ones(n)/n
        assert ((F-A.T-U.T)@eta>=0).all()
        for v in (x,np.array([Q(j+1,13) for j in range(n)],object)):
            impulse=K@v
            assert v@K@eta<=-2*eta@impulse-3*eta@U@v
            assert sum((eta[j]/v[j])*(v@K[:,j])*v[j] for j in range(n))==v@K@eta
        for i,j in zip(*np.where(A)):
            for D in ([i],[i,j]):
                Y=[k for k in range(n) if k not in D]
                z=x*0
                z[D]=x[D]
                w=x-z
                a=3*(A@z)
                tau=np.maximum(0,a-np.maximum(0,3*A@x-1))
                delta=1-sum(y)
                slack=sum(np.maximum(0,1-3*(A@w)[Y])**2)+3*(w@F@w)-1
                assert slack==3*(z@F@z)+tau[Y]@tau[Y]-sum((y*y+2*y*a)[D])-delta
                L=(F@z)[Y]+A[np.ix_(Y,Y)].T@tau[Y]-A[np.ix_(D,Y)].T@y[D]
                v=ones(len(Y))
                assert max(0,L@v)**2<=slack*(sum((A[np.ix_(Y,Y)]@v)**2)+v@F[np.ix_(Y,Y)]@v/3)
                assert (sum((y+tau)[Y])-1)**2<=(len(Y)-1)*slack
    print('weighted two-step, cover and KKT checks passed',flush=True)

if __name__=='__main__':
    local_bounds()
    contrast()
    classification()
    integral_check()
    arc_identities()
    cut_checks()
    cycle_checks()
    thresholds()
    find_block()
    killers()
    graph_checks()
    near()
    type_arcs()
    search(65)
    print('Turn 22 verification complete.')
