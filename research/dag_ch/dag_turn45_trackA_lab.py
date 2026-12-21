"""Turn 45 Track A. Offline exact replay with read-only research helpers."""
from fractions import Fraction as Q
from itertools import combinations, product
import numpy as np
import sympy as sp
import dag_turn39_trackA_lab as t39
import dag_turn41_trackA_lab as t41
import dag_turn43_trackA_lab as t43


# §3. Exit conflicts and direct kernels on punctured joins.
def rad_layers(m,s):
    n = m*s
    A = np.zeros((n,n),dtype=np.int64)
    P = np.zeros_like(A)
    for i in range(m):
        j = (i+1)%m
        for x in range(s):
            u = i*s+x
            A[u,i*s+(x+1)%s] = 1
            A[u,j*s:(j+1)*s] = 1
            A[u,j*s+x] = 0
            P[u,j*s+(x-1)%s] = 1
    return A,P

def rad_kernel(A,q,M):
    n,h = len(A),q-2
    C = M@A
    assert t39.free(A,q) and t39.easy(A) and t39.reach(A,n).all()
    assert (M.sum(0)==h).all() and (M.sum(1)==h).all() and M.min()>=0
    assert (t39.reach(A,h)[M>0]).all()
    assert (C+C.T<=2*t39.gap(A)).all()

def rad_program(A,q,M,rng):
    h,n = q-2,len(A)
    # Uniform data. The identity shipment minimizes both terms separately.
    assert max(A.sum(1))==min(A.sum(1))
    c = Q(int(sum(A[0])),n)
    g = Q(int(t39.gap(A).sum()),n*n)
    assert q*h*c**2<=g*(1-Q(1,n))
    for pop in (3,5,7,10):
        masses = np.zeros(n,dtype=np.int64)
        masses[rng.choice(n,pop,replace=False)] = rng.integers(1,12,pop)**3
        x = sp.Matrix(masses)/int(sum(masses))
        g = x.dot(sp.Matrix(t39.gap(A))*x)
        p = x if q*g>=h*(1-x.dot(x)) else sp.Matrix(M).T*x/h
        slack = g*(1-p.dot(p))/(q*h)-p.dot(sp.Matrix(A)*x)**2
        assert t39.qp(A,q,masses)>=slack>=0

def rad_check():
    rng = np.random.default_rng(452614)
    for q,m,s in ((4,5,6),(5,7,7),(6,8,11),(9,13,10)):
        A,P = rad_layers(m,s)
        n,h = m*s,q-2
        M = sum(np.linalg.matrix_power(P,j) for j in range(1,h+1))
        rad_kernel(A,q,M)
        assert (M@A<=t39.gap(A)).all()
        assert t39.free(A,min(m,s)-1) and not t39.free(A,min(m,s))
        assert 2*m<3*q
        layer = np.arange(n)//s
        D = (layer[:,None]-layer[None,:])%m
        assert (A@A.T)[D==0].min()>0
        meet = A@(np.eye(n,dtype=np.int64)+A+A.T)@A.T
        assert meet[np.minimum(D,m-D)<=2].min()>0
        if q in (4,5):
            rad_program(A,q,M,rng)
    # A different obstruction of actual girth six, at both cutoffs.
    n = 39
    A = t39.circulant(n,[1,11,20,24])
    assert t39.free(A,5) and not t39.free(A,6)
    assert np.min(A@(np.eye(n,dtype=np.int64)+A+A.T)@A.T)>0
    assert not t39.free(A[1:,1:],n-1)
    for q in (4,5):
        M = t39.circulant(n,[1,11,12][:q-2])
        rad_kernel(A,q,M)
        rad_program(A,q,M,rng)
    # Cyclic interval hosts, including the case with wraparound slack N-qd.
    for q,d,r in ((4,1,1),(5,7,3),(8,4,16)):
        N = q*d+r
        X = t39.interval(N,d)
        for x,y in combinations(range(q),2):
            I,J = X[x*d],X[y*d]
            assert I@J==0
            if min(y-x,q-y+x)>=2:
                assert I@(X+X.T)@J==0
    print("No interval projection, direct kernels, 20 exact marginal programs OK",flush=True)


# Section 7. Exact local identities, coupled witness and noncore annealing.
def pr_window(q,radius):
    k,h=q-1,q-2
    n=2*radius+1
    I=np.eye(5*n+2,dtype=np.int64)
    a,b,u,v,e=I[:-2].reshape(5,n,-1)
    F,G=I[-2:]
    f=e+b
    g=e+k*b+h*k*v
    W=a+b+h*(u+v)
    A=np.array([q*(a+b)[i]-(a-e)[i:i+q].sum(0)-q*F for i in range(n-k)])
    C=np.array([q*W[i+k]-(W+g)[i:i+q].sum(0)+q*G for i in range(n-k)])
    if q==3:
        H=2*a-3*v
        c=np.array([0,0,0,4,0,19,0,84,172],dtype=np.int64)
        l=np.array([1,-1,0,-5,-2,-22,-12,-172],dtype=np.int64)
        m=np.array([2,-2,6,-10,23,-42,88,-172],dtype=np.int64)
        left=l@A[:8]+m@C[:8]+c@H[:9]+320*(G-2*F)
        assert max(left+F+G-876*a[8]-516*b[8]-348*u[8])<=0
    else:
        rows=np.vstack([a-b-k*v,G-k*F])
        zeros=np.array([a[radius],b[radius],u[radius],v[radius],e[radius]])
        eq=np.vstack([A,C,zeros])
        z,t=t39.dual(rows,eq,F)
        assert t>0 and min(z[:len(rows)])>=0
        assert max(z@np.vstack([rows,eq])+t*F)<=0

def pr_seed():
    return t39.masks((34826,104860,637944,32784,557216,629185,769929,524544,526856,629785,784539,4104,41096,639385,1018299,65664,657536,792985,564159,2049))

def pr_pair():
    # Exact weak-face and double-trigger exclusions, valid throughout the box.
    A=pr_seed()
    n=len(A)
    assert t41.pr_admissible(A) and pr_noncore(A)==2772871 and A[0,1]==1
    A0=A.copy()
    A0[0,1]=0
    assert t39.reach(A0,n).all()
    for i,j in combinations(range(n),2):
        H={i,j}
        while True:
            before=len(H)
            for v in range(n):
                if v in H:continue
                signs={int(A[v,x]-A[x,v]) for x in H if {v,x}!={0,1}}
                if len(signs)>1:H.add(v)
            if len(H)==before:break
        assert len(H)==n
    L,E,d,b,x,y,s=t41.pr_model(A)
    shift=A-A0
    S1=s-3*shift@x
    E1=E+3*((shift+shift.T)@x+shift.T@y)
    L0=np.vstack((s,d))
    L1=np.vstack((S1,d))
    H=np.hstack((L0,L1))
    for f in ([s[2]],[s[6]],[y[2],y[6]]):
        F=np.hstack((np.vstack([E,f]),np.vstack([E1,f])))
        m,D=t39.dual(H,F,np.r_[b,b])
        assert min(m[:n+1])>=0 and D>0
        assert max(m@np.vstack((H,F))+D*np.r_[b,b])<=0
    # The same witnesses with both replaced inputs and prices zero lift
    # unchanged even with every join incidence in the box chosen independently.
    fixed=np.vstack([E,x[:2],y[:2]])
    need=set(range(n))
    while need:
        j=min(need)
        v=t39.solve(L,np.vstack((fixed,y[j])),d)
        assert v is not None and min(v)>=0 and d@v>0 and min(L@v)>=0
        assert not any(fixed@v) and not y[j]@v
        assert not any((E-E1)@v) and not any((s-S1)@v)
        need={i for i in need if y[i]@v}
    for width in (1,3):
        m=3*width+1
        G=t39.lex(A,[t39.interval(m,width)]*2+[t39.interval(1)]*18)
        G[np.arange(m),np.arange(m)+m]=0
        assert t41.pr_admissible(G)
        C=sp.eye(m)+3*sp.Matrix(G[:m,:m])
        assert C*sp.ones(m,1)==C.T*sp.ones(m,1)==m*sp.ones(m,1)

def pr_algebra():
    q,a,b,u,v,e,mi,mo,p,w,y,x=sp.symbols('q a b u v e mi mo p w y x')
    k,h=q-1,q-2
    assert sp.expand((e+k*a+x+q*w-q*mo)-
          (e+a+k*x+h*(u+k*y)+q*w+q*mi+h*q*p)-
          h*(a-u-k*y-x-q*(mi+mo)/h-q*p)).cancel()==0
    assert sp.expand((e+k*b+h*k*v)-k*(e+b)-h*(k*v-e))==0
    assert sp.expand(q*v**2-q*(v**2-y)/2-y-(q*v**2+h*y)/2)==0
    assert sp.expand((a+b-u-v)-(b+h*v/2)-(a-u-q*v/2))==0
    # Verify the exact arc partition underlying the two window identities.
    for qc,d in ((3,1),(3,9),(4,5),(5,7),(9,4)):
        N=qc*d+1
        A=t39.interval(N,d)
        X=np.eye(N,dtype=np.int64)
        J=sum(np.roll(X,-i*d,axis=0) for i in range(qc))
        assert (J@A+X==1).all()
        assert (J@A.T+np.roll(X,-(qc-1)*d,axis=0)==1).all()
    pr_window(3,8)
    pr_window(4,8)
    pr_window(5,15)
def pr_noncore(A):
    # A diagonal weak point must solve (I + A + 2A^T - J)t=0.
    M=np.eye(len(A),dtype=np.int64)+A+2*A.T-1
    return int(sp.Matrix(M).to_DM().det())

def pr_faces(A,model,w):
    L,E,d,b,x,y,s=model
    n=len(A)
    points=[w]
    empty=[]
    for j,f in enumerate(np.vstack([s,y])):
        if any(f@u==0 for u in points): continue
        z=t39.solve(L,np.vstack([E,f]),d,True)
        if z is None:
            empty.append(j)
        else:
            points.append(z)
    batch=np.vstack([y,s])[empty]
    assert len(batch)>0 and t39.solve(L,np.vstack([E,batch]),d) is None,t39.codes(A)
    singles=[]
    for j,f in zip(empty,batch):
        if any(f@u==0 and d@u>0 for u in points): continue
        z=t39.solve(L,np.vstack([E,f]),d)
        if z is None:
            singles.append(j)
        else:
            points.append(z)
    return len(empty),len(singles),sum(j+n in empty for j in empty)

def pr_hunt():
    from collections import Counter
    rng=np.random.default_rng(450453)
    score=Counter()
    seen=set()
    outputs=[]
    def evaluate(A,kind):
        if not t41.pr_admissible(A):return
        key=t39.codes(A)
        if key in seen: return
        seen.add(key)
        if not pr_noncore(A):return
        score[kind]+=1
        model=t41.pr_model(A)
        w=t39.solve(*model[:3])
        if w is None:return
        m,n,p=pr_faces(A,model,w)
        score['strict']+=1
        score['collective']+=int(n==0)
        score['doubles']+=int(p>0)
        outputs.append((m,n,p))
        return (n,p,m)
    fixtures=dict(t39.fixtures())
    base=pr_seed()
    starts=[]
    for label,G in [('coupled',base),('relax',fixtures['Relax14']),('mirror',fixtures['Mirror14'])]:
        z=evaluate(G,label)
        if z is not None: starts.append((G,z))
        if label=='coupled':continue
        for pair in rng.permutation(len(G)**2):
            i,j=divmod(int(pair),len(G))
            if not G[i,j]:continue
            A=G.copy()
            A[i,j]=0
            evaluate(A,label)
            if score[label]>=14:break
    for n,p in ((10,2),(12,3),(14,2),(15,3),(16,2),(18,3),(20,4),(21,3)):
        for _ in range(16):
            evaluate(t39.orbits(n,p,3,rng),'orbits')
    for G,z in starts:
        n=len(G)
        for j in range(9):
            count=0
            for pair in rng.permutation(n*n)[:95]:
                i,k=divmod(int(pair),n)
                if i==k:continue
                A=G.copy()
                A[i,k]^=1
                if j%3==1:
                    r,l=rng.choice(n,2,replace=False)
                    A[r,l]^=1
                prev=score['edit']
                w=evaluate(A,'edit')
                count+=score['edit']-prev
                if w is not None:
                    cost=lambda u: u[0]*(2*n+1)**2+u[1]*(2*n+1)+u[2]
                    delta=cost(w)-cost(z)
                    temp=9-j
                    if delta<=0 or int(rng.integers(10**6))*(temp+delta)<10**6*temp:
                        G,z=A,w
                    break
                if count>=6:break
    print("Noncore prime trials",score,Counter(outputs),flush=True)
    return score,outputs

def pr_check():
    pr_algebra()
    pr_pair()
    score,outputs=pr_hunt()
    assert [score[k] for k in ('mirror','relax','coupled','orbits','edit')]==[14,14,1,95,43]
    assert [score[k] for k in ('strict','collective','doubles')]==[23,3,20]
    assert sum(1 for m,n,p in outputs if m==15 and n==p==0)==3
    print("Interval windows and noncore collective conditioning verified",flush=True)



# Section 2. Selector packing at three.
def sel_seed(kind,r):
    # S is bipartite. Its private and common predecessors are two steps
    # downstream from 2, with no repeated predecessor sets in a fiber.
    if kind=='square':
        ne,nu = 2,2
    else:
        ne,nu = r,r-1
    v = ne+nu
    P = np.zeros((v,v),dtype=np.int64)
    if kind=='square':
        P[[0,2,1,3],[2,1,3,0]]=1
    else:
        for i in range(nu):
            P[i,ne+i]=1
            P[ne+i,i+1:ne]=1
    arcs = [(i,j) for i,j in enumerate(np.argmax(P,axis=1)) if P[i,j]]
    # Mark all e->u shared. For a square mark all four edges.
    arrows = arcs if kind=='square' else arcs[:nu]
    rows = [(list(range(ne)),ne-1), (list(range(ne,v)),ne)]
    rows += [([i,j],j) for i,j in arrows]
    s0 = 3
    ns = len(rows)
    R = s0+v
    D = R+ns
    n = D+ns
    A = np.zeros((n,n),dtype=np.int64)
    A[0,1]=A[1,2]=1
    A[s0:R,s0:R]=P
    A[s0:R,0]=1
    A[2,D:]=1
    target = np.zeros(n,dtype=np.int64)
    target[:3]=[1,2,D]
    for j,(heads,l) in enumerate(rows):
        A[R+j,[s0+i for i in heads]]=1
        A[D+j,R+j]=1
        target[R+j]=s0+l
        target[D+j]=R+j
    return A,target,np.arange(s0,R),ne

def sel_four(A):
    C=A+A.T
    for i,j in zip(*np.nonzero(A)):
        D=np.flatnonzero(C[i]&C[j])
        if C[np.ix_(D,D)].any():
            return True
    return False

def sel_pattern(A,t,S,m,kind):
    I=np.eye(len(A),dtype=np.int64)
    P=I[t]
    assert t39.free(A,3) and t39.easy(A) and t39.reach(A,len(A)).all()
    assert (P<=A).all() and (P@A<=t39.gap(A)).all()
    assert np.array_equal(np.flatnonzero(t==0),S)
    D=A[np.ix_(S,S)]
    assert not (D[:m,:m].any() or D[m:,m:].any())
    h=len(D)
    q=list(range(m)) if kind=='ordered' else list(range(h))
    V=D.copy()
    for i in q[:m-1] if kind=='ordered' else q:
        (j,)=np.flatnonzero(D[i])
        assert np.any((t==S[j]) & (A[:,S[i]]>0))
        V[i]+=D[j]
    assert all(V[i,j]+V[j,i]>=1 for i,j in combinations(q,2))
    x=np.zeros(h,dtype=np.int64)
    x[q]=1
    assert sum(x)**2-3*x@V@x<0
    if kind=='ordered':
        assert not np.any(D&t39.reach(D,h).T)
    else:
        assert (D@D==V-D).all() and x@V@x==8
    return int(any(
        not ((A[:,i]>A[:,j]).any() and (A[:,j]>A[:,i]).any())
        for g in set(t) for i,j in combinations(np.flatnonzero(t==g),2)
    ) or any(
        A[:,i]@A[:,j]+A[:,i]@A[:,k]+A[:,k]@A[:,j]==0
        for g in set(t) for i,j,k in combinations(np.flatnonzero(t==g),3)
    ))

def sel_hunt():
    rng=np.random.default_rng(450433)
    seen=set()
    data=[0]*6
    best=[Q(100)]*4
    for kind,r in [('square',4),('ordered',4),('ordered',6),('ordered',8)]:
        A0,t,S,m=sel_seed(kind,r)
        assert not sel_four(A0) and not sel_pattern(A0,t,S,m,kind)
        assert t39.prime(A0)
        n=len(t)
        lock=np.zeros_like(A0,dtype=bool)
        lock[np.ix_(S,S)]=True
        for unrestricted in [0,1]:
            G,score=A0.copy(),Q(100)
            for trial in range(28):
                A=G.copy()
                if trial:
                    drop=(rng.integers(100,size=G.shape)<rng.integers(8,30))&(A0==0)
                    A[drop]=0
                    for ij in rng.permutation(n*n):
                        i,j=divmod(int(ij),n)
                        if i==j or A[i,j] or A[j,i] or lock[i,j] or A[j]@A[:,i]:continue
                        if A[t[i],j] or (A[t==i,j]).any():continue
                        if not unrestricted:
                            N=np.flatnonzero((A[:,i]+A[i])&(A[:,j]+A[j]))
                            if len(N)>1 and A[np.ix_(N,N)].any():continue
                        A[i,j]=1
                        ok=True
                        for u in [i,*np.flatnonzero(A[:,i]&A[:,j])]:
                            U=np.flatnonzero(A[u])
                            D=A[np.ix_(U,U)]
                            if (D&t39.reach(D,len(U)).T).any():
                                ok=False
                                break
                        if not ok: A[i,j]=0
                key=t39.codes(A)
                if key in seen:continue
                seen.add(key)
                obstruction=sel_pattern(A,t,S,m,kind)
                free=not sel_four(A)
                assert unrestricted or free
                prime=t39.prime(A)
                data[0]+=free
                data[1]+=prime
                data[2]+=(not obstruction)
                data[3]+=(not obstruction) and prime
                data[4]+=int(kind=='ordered')
                data[5]+=int((not obstruction) and free and prime)
                value,_=t43.sel_value(A,t)
                raw=t43.sel_price(A)
                assert min(value,raw)>=1
                k=0 if free else 2
                best[k]=min(best[k],value)
                best[k+1]=min(best[k+1],raw)
                e=value+raw/10
                if e<=score or (e-score)*int(rng.integers(1,401))<=Q(28-trial,8):
                    G,score=A,e
    return len(seen),data,best

def sel_intervals():
    rng=np.random.default_rng(452912)
    stats=[0]*6
    seen=set()
    low=Q(100)
    for d,r in ((2,4),(3,6),(4,7)):
        A,t,S,m=sel_seed('ordered',r)
        V=A[np.ix_(S,S)]
        n=len(V)
        N=3*d+1
        H=t39.lex(t39.interval(N,d),[V]+[np.zeros((1,1),dtype=int)]*(N-1))
        C=np.r_[0,np.arange(n,len(H))]
        T=C.copy(); T[0]=r-1
        u=np.r_[np.full(n,C[d]),np.roll(T,-d)[1:]]
        for k in range(20):
            G=H.copy()
            if k:
                drop=rng.integers(0,100,size=G.shape)<rng.integers(10,72)
                drop[:n,:n]=False
                drop[np.ix_(C,C)]=False
                drop[C[-d],:n]=False
                if k%2:
                    drop[n:,:n]=False
                    drop[r-1,n:]=False
                drop[np.arange(len(G)),u]=False
                G[drop]=0
            key=t39.codes(G)
            if key in seen: continue
            seen.add(key)
            assert t39.free(G,3) and t39.easy(G) and t39.reach(G,len(G)).all()
            assert np.array_equal(np.flatnonzero(u==C[d]),np.arange(n))
            assert (G[C[-d],:n]==1).all() and u[C[-d]]==r-1
            assert t43.sel_law(G,u)[1]
            V2=V+V@V
            assert (V2[:r,:r]==np.triu(np.ones((r,r),int),1)).all()
            M=3*G+np.eye(len(G),dtype=np.int64)[u].T
            assert (M[:,C].sum(1)<=N).all()
            score,_=t43.sel_value(G,u)
            raw=t43.sel_price(G)
            assert score>=1 and raw>=1
            low=min(low,raw)
            if not k or k%2:
                assert min(M[T,:].sum(0))>=N and score==1
                assert ((G&(G@G.T==0)).sum(1)==1).all()
                if not np.array_equal(H,G):
                    assert t39.prime(G)
            prime=t39.prime(G)
            stats[0]+=1
            stats[1]+=prime
            stats[2]+=score==1
            stats[3]+=raw==1
            stats[4]+=prime and score==1
            stats[5]+=prime and raw==1
    return stats,low
def sel_prefix(colors,weights):
    # Exact prefix potential. Prefixes are in reverse topological order.
    X=Y=G=H=R=0
    pref=[(X,Y,G,H)]
    for c,z in zip(colors,weights):
        R += z*(G if c else H)
        X+=z*c
        Y+=z*(1-c)
        gains=[0,*[min(Y-y,x-y) for x,y,_,_ in pref]]
        fees=[0,*[min(X-x,y-x) for x,y,_,_ in pref]]
        G,H=max(gains),max(fees)
        assert min(X,Y)>=G+H
        if G+H:
            a=max((i for i,v in enumerate(gains[1:]) if v==G),default=-1) if G else -1
            b=max((i for i,v in enumerate(fees[1:]) if v==H),default=-1) if H else -1
            assert a!=b
            x,y,g,h=pref[max(a,b)]
            if a>b:
                assert h==H and x>=G+g+H
            else:
                assert g==G and y>=H+h+G
        assert R<=X*G+Y*H-G*G-H*H-G*H
        assert 3*(X*Y+R)<=(X+Y)**2
        pref.append((X,Y,G,H))
    return pref

def sel_check():
    X,Y,G,H,g,h,u,z,d,r=sp.symbols('X Y G H g h u z d r')
    V=lambda x,y,a,b:x*a+y*b-a*a-a*b-b*b
    assert sp.expand(V(X,Y,G,H)-V(u,z,g,H)-(X-u)*G-(Y-z)*H-
                     (G-g)*(u-G-g-H))==0
    A=2*X-Y-3*G
    B=2*Y-X-3*H
    assert sp.expand(3*((X+Y)**2-3*(X*Y+V(X,Y,G,H)))-(A*A+A*B+B*B))==0
    assert sp.expand((u+z)**2-3*(u*u/4+u*z-d)-(u/2-z)**2-3*d)==0
    assert sp.expand((u-3*r)**2-(u-3*z)**2-3*(z-r)*(2*u-3*r-3*z))==0
    assert sp.expand((z-r/2)**2-(z-u/2)**2-(u-r)*(z-(u+r)/4))==0
    rng=np.random.default_rng(450181)
    for _ in range(90):
        n=int(rng.integers(5,65))
        w=list(map(int,rng.integers(1,37,size=n)))
        c=list(map(int,rng.integers(2,size=n)))
        pref=sel_prefix(c,w)
        m=[]
        for i in range(n):
            J=[j for j in range(i) if c[j]!=c[i] and rng.integers(2)]
            m.append(sum(w[j] for j in J))
            if J:
                X,Y,G,H=pref[i]
                assert m[i]+min(m[i],m[min(J)])<=(Y+G if c[i] else X+H)
    data=sel_hunt()
    assert data==(208,[106,208,187,187,158,102],[Q(13,12),Q(1036,561),Q(13,12),Q(16,9)])
    alt=sel_intervals()
    assert alt==([57,54,30,0,27,0],Q(144300,143959))
    print("Selector prefix proof, forced cliques and exact searches",data,alt,flush=True)


# Section 6. D-only packing with opposing initial and terminal prices.
def ap_masks(n):
    C = range(n)
    for k in range(3):
        for P in combinations(C,k):
            yield frozenset(P)

def ap_envelope(n,marks,spectators):
    # Formal rows for an arbitrary graph. No ambient-order parameter.
    m = len(marks)
    I = np.eye(2*(n+m+1),dtype=np.int64)
    x,z = np.vsplit(I,2)
    u,d,a = x[:n],x[n],x[n+1:]
    v,e,b = z[:n],z[n],z[n+1:]
    X,Z = x.sum(0),z.sum(0)
    Qs = lambda P: [l for l in range(n) if l not in P and (l+1)%n not in P]
    weight = lambda V,J: sum((V[i] for i in J),start=0*d)
    R = [X-d-2*v.sum(0)]
    for j in range(n):
        U = d+u[(j-1)%n]+weight(a,[r for r,P in enumerate(marks) if j in Qs(P)])
        V = v[(j+1)%n]+weight(b,[r for r,P in enumerate(marks) if j in P])
        R += [X-u[j]-U-2*V,Z-v[j]-V-2*U]
    for J in product((0,1),repeat=n):
        H = {j for j in range(n) if J[j]}
        U = weight(a,[r for r,P in enumerate(marks) if not P&H])
        V = e+weight(v,H)
        R += [X-U-2*V,Z-2*U-V]
    for P in spectators:
        U,V = weight(u,P),weight(v,Qs(P))
        R += [X-U-2*V,Z-2*U-V]
    for r,P in enumerate(marks):
        U,V = weight(u,P),weight(v,Qs(P))
        G,L = X-U-2*V,Z-2*U-V
        R += [G-a[r],L-b[r],3*G-a[r]-2*b[r],3*L-b[r]-2*a[r]]
    return np.array(R)

def ap_theorem():
    # Complete set of intrinsic cycle signatures up to rotation. Tuples
    # encode (u,d,a,v,e,b). Every row is checked as an integer inequality.
    certs = [
        (4,['01','12'],'all',[1,1,1,1,0,1,1,1,1,0,0,1,1,1]),
        (4,['01','23'],'all',[3,1,3,1,0,4,0,2,0,0,0,4,4,2]),
        (4,['01','02'],'all',[0,2,2,0,0,0,4,3,0,1,0,0,2,2]),
        (4,['01','13'],'all',[1,1,1,1,0,1,1,1,1,0,0,1,1,1]),
        (4,['02','13'],'all',[1,1,1,1,0,1,1,0,1,1,1,0,1,1]),
        (4,['01'],'sole',[0,1,2,1,0,1,0,0,0,0,2,2]),
        (4,['02','0'],'sole',[0,1,1,0,0,0,0,0,0,0,0,1,0,1]),
        (4,['02','1'],'sole',[0,0,1,1,0,0,0,0,0,0,0,1,0,1]),
        (5,['01'],'all',[0,1,1,1,1,0,1,0,0,0,0,0,2,2]),
        (5,['02'],'all',[0,0,0,1,0,0,1,0,0,1,0,0,0,1])]
    hit = set()
    for n,types,mode,c in certs:
        J = [frozenset(map(int,p)) for p in types]
        T = [P for P in ap_masks(n) if mode=='all' or len(P)<2 or P==J[0]]
        assert min(c)>=0 and sum(c)>0 and min(ap_envelope(n,J,T)@c)>=0
        for k in range(n):
            rot = lambda P:frozenset((i+k)%n for i in P)
            hit.add((n,mode,frozenset(map(rot,J))))
    for n in (4,5):
        pairs = [P for P in ap_masks(n) if len(P)==2]
        for K in combinations(pairs,6-n):
            assert (n,'all',frozenset(K)) in hit
    for P in (H for H in ap_masks(4) if len(H)==2):
        if any((j+1)%4 in P for j in P):
            assert (4,'sole',frozenset([P])) in hit
        else:
            for i in range(4):
                assert (4,'sole',frozenset([P,frozenset([i])])) in hit
    # Opposite-only square, and the simultaneous balanced-block formula.
    assert 3+5+4<=16 and 2+2*5==12 and 2*(4+Q(8,2))==16 and 4*3==12
    for n in (4,5):
        c = [1]*n+[0,0]+[0]*n+[0,4]
        assert min(ap_envelope(n,[frozenset()],list(ap_masks(n)))@c)>=0
        c = [1]*n+[0]+[0]*n+[2]
        assert min(ap_envelope(n,[],[P for P in ap_masks(n) if len(P)<=1])@c)>=0
    c = [3,4,4,4,2,3,0,0,0,2,0,0,8,6]
    assert min(ap_envelope(5,[frozenset([0])],list(ap_masks(5)))@c)>=0
    assert 4+2*(2+2)<=20 and 2*4+2+6<=16
    # Every possible opposite-only interior row and exterior contact.
    u,v = [3,5,3,5],[2,0,2,0]
    for j in range(4):
        assert u[j]+u[j-1]+2*v[(j+1)%4]<=16
        assert v[j]+2*u[j-1]+v[(j+1)%4]<=12
    for H in product((0,1),repeat=4):
        W = sum(e*f for e,f in zip(H,v))
        assert 2*(W+(4 if W else 8))<=16
    A,B,r = sp.symbols('A B r')
    assert sp.expand(A*r+(A+2*B)*(1-r)/3-(A+2*B+2*r*(A-B))/3)==0
    assert sp.expand(A*r+A*(1-r)/3+2*B*(1-r)/3-(A*r+(1-r)*(A+2*B)/3))==0

def ap_margin(A,w):
    # Maximise the minimum of the 2N game rows with the packing multipliers.
    # Equality of rational primal/dual objectives is included in the replay.
    N = len(A)
    R = np.eye(N-w,dtype=np.int64)+3*A[w:,w:].T-1
    G = np.column_stack((t41.matrix_game(A,3),np.pad(R,((N+w,0),(0,0)))))
    h,j = G.shape
    scale = np.r_[np.ones(h,dtype=np.int64),np.zeros(j-h,dtype=np.int64)]
    sol = t39.lp(-np.r_[np.zeros(j),1],np.column_stack((-G,np.ones(h))),
                 np.zeros(h),[np.r_[scale,0]],[1],
                 bounds=[(0,None)]*j+[(None,None)])
    assert sol.success
    gap = sol.x[-1]
    I = np.eye(1+j+h+2,dtype=np.int64)
    y,dual,m = I[1:1+j],I[1+j:-2],I[-2]-I[-1]
    L = np.vstack((G@y-m,scale[:,None]*m-G.T@dual))
    E = np.array([scale@y-I[0],dual.sum(0)-I[0]])
    u = t39.vertex(L,E,np.r_[1,sol.x[:-1],-sol.ineqlin.marginals,max(0,gap),max(0,-gap)])
    a,b,g = y@u,dual@u,m@u
    assert min(G@a)==g==max((G.T@b)[:h]) and max((G.T@b)[h:])<=0
    assert g<=0 and sum(a[:h])==sum(b)==u[0]>0
    return Q(int(g),int(u[0]))

def ap_engine(n,typ):
    # D contains multiple opposing exterior cells. In type 0 every
    # D-packing lives on the initial substituted square with prescribed ratios.
    w = n+5
    sizes = [4,1,4,1] if typ<2 else [2,2,2,2]
    N = w+sum(sizes)+4
    G = np.zeros((N,N),dtype=np.int64)
    G[:n,:n],G[n:w-1,n:w-1] = t39.interval(n),t39.interval(4)
    G[n:w-1,w-1],G[w-1,:n] = 1,1
    K = np.cumsum([w]+sizes)
    blocks = [np.arange(a,b) for a,b in zip(K,K[1:])]
    tail = np.arange(K[-1],N)
    for j,B in enumerate(blocks):
        if len(B)==4:
            G[np.ix_(B,B)] = t39.interval(4)
        if j<3 or typ!=2:
            G[np.ix_(B,blocks[(j+1)%4])] = 1
        if typ!=1 or j%2==0:
            G[np.ix_(B,tail)] = 1
    if typ<2:
        G[np.ix_(tail,tail)] = t39.interval(4)
    if typ==0:
        H = np.eye(sum(sizes),dtype=np.int64)+3*G[w:K[-1],w:K[-1]]
        beta = np.repeat([4//s for s in sizes],sizes)
        assert sum(beta)==16 and (H@beta==16).all() and (H.T@beta==16).all()
        assert G[w:K[-1],K[-1]:].all()
    G[0:2,blocks[0]] = 1
    G[K[-1]:,n:w-1] = 1
    if typ==1:
        G[blocks[3],n:w-1] = 1
    if typ==2:
        G[blocks[3],n:w-1] = 1
    assert t43.ap_valid(G,n,w)
    return G,w

def ap_hunt45():
    rng = np.random.default_rng(454561)
    seen,counts = set(),[0]*3
    forbidden = 0
    peak = Q(-1)
    for n,typ in product((4,5),range(3)):
        G,w = ap_engine(n,typ)
        N = len(G)
        change = np.zeros_like(G)
        change[:w-1,w:] = change[w:,:w-1] = change[n:w-1,:n] = 1
        A,score = G,ap_margin(G,w)
        for k in range(72):
            if k%18==0:
                A,score = G,ap_margin(G,w)
            B = A*(1-(change&(rng.integers(100,size=G.shape)<(6+3*(k%7)))))
            avail = change*(1-B)*(1-B.T)*(B@B==0).T
            for r,s in rng.permutation(np.argwhere(avail)):
                if B[s,r] or B[s]@B[:,r] or (r<n and s>=w and sum(B[:n,s])>=2):
                    continue
                B[r,s] = 1
            key = (n,w,t39.codes(B))
            if key in seen or not t39.reach(B,N).all():
                continue
            assert t43.ap_valid(B,n,w) and np.array_equal(G[w:,w:],B[w:,w:])
            seen.add(key)
            g = ap_margin(B,w)
            peak = max(peak,g)
            counts[typ] += 1
            forbidden += int(B[n:w-1,w:].any() and B[w:,n:w-1].any())
            if g>=score or int(rng.integers(10))==0:
                A,score = B,g
    assert (counts,forbidden,peak)==([107,117,100],103,Q(-124403,1681645))
    print("Apex stress",counts,"two-way I/D contacts",forbidden,"maximum margin",peak)

def ap_check():
    ap_theorem()
    ap_hunt45()


# Section 5. Signed reverse optimality and the full joint LP.
def price_sieve():
    rng = np.random.default_rng(453613)
    # Fixed separating weights, applied to all proposals in integer arithmetic.
    a,b,d,f,g=2781,1380,3990,1965,890
    for batch in range(4):
        B=np.tile(10*np.eye(3,dtype=np.int64),(12000,1,1))
        for i,j in combinations(range(3),2):
            R=np.sort(rng.integers(0,31,(12000,2)),axis=1)
            B[:,i,j],B[:,j,i]=R[:,0],30-R[:,1]
        L=30-B-B.transpose(0,2,1)
        X=b*B[:,1]+d*B[:,2]-f*B[:,0]-(f+3*g)*L[:,0]+20*f*np.eye(3,dtype=np.int64)[0]
        y=(f+3*g)*B[:,:,0]-10*a-20*(f+g)*np.eye(3,dtype=np.int64)[0]
        dense=(B[:,0,1]+B[:,0,2]>=45)&(L.max((1,2))<=10)&(L.sum((1,2))<=72)
        for T in B[dense&(X.max(1)<=0)&(y.max(1)<=0)]:
            yield sp.Matrix(T)/10


def price_candidates():
    o=sp.ones(3,1)
    for B in price_sieve():
        L=3*o*o.T-B-B.T
        if not B.det() or any(L[:j,:j].det()<=0 for j in range(1,4)):
            continue
        U=B.inv()
        T=U.T*L*U
        t=-sum(T[0,:])/T[0,0]
        z=U*o+t*U[:,0]
        mu=U.T*L*z
        if not (min(z)>0 and min(mu[1:])>0 and sum(mu)<1 and sum(z)>1
                and 3*z[0]<1 and t>2*z[0] and min(3*z-mu)>0
                and T[0,0]*t*t>1-sum(mu)):
            continue
        col=B[:,0]
        w=L.inv()*col
        w=w/col.dot(w)
        if min(B.T*w)>=1 and w.dot(L*w)>sum(mu):
            yield B,z,mu,w


def price_check():
    o=sp.ones(3,1)
    target=sp.Matrix([[10,27,20],[2,10,13],[6,11,10]])/10
    choices=list(price_candidates())
    B,z,mu,w=next(g for g in choices if g[0]==target)
    I=sp.eye(3)
    L=3*o*o.T-B-B.T
    U=B.inv()
    T=U.T*L*U
    Tr=U*L*U.T
    s=B*z-o
    t=s[0]
    m=sum(mu)
    assert [L[:j,:j].det() for j in range(1,4)]==[1,sp.Rational(99,100),sp.Rational(259,500)]
    assert (24103*z,24103*mu)==(sp.Matrix([3615,11940,8800]),sp.Matrix([0,3650,12665]))
    assert 24103*s==29350*I[:,0] and 24103*m==16315
    assert T[0,0]*35344==120515 and T[0,0]*t*t*212974108==1076778125
    assert B.T*mu==L*z and m==z.dot(L*z) and not mu.dot(s)
    eta=1295*I[:,0]/1359
    assert 1359*w==sp.Matrix([1160,-70,355])
    assert L*w==B*eta and min(B.T*w)>=1 and not eta.dot(B.T*w-o)
    assert w.dot(L*w)==sum(eta)>m
    v=z+mu
    gamma=3*sum(z)-1
    assert B.T*v==gamma*o-s and L*v==3*m*o-B*mu
    assert gamma**2==1+3*m+6*z.dot(s)
    u=U[:,0]
    C=T[0,0]
    assert C==3*sum(u)**2-2*u[0] and t*u[0]==gamma*sum(u)-z[0]
    r=sp.Symbol('r')
    assert sp.expand((z+r*u).dot(L*(z+r*u))-m-C*r**2)==0
    yp=mu-r*(T[:,0]-C*I[:,0])
    assert sp.expand(sum(yp)-m-r*(1+t)*C)==0 and yp[0]==0
    assert (B.T*yp-L*(z-r*u)-r*C*B.T[:,0]).applyfunc(sp.expand)==sp.zeros(3,1)
    d=sp.Matrix(sp.symbols('d0:3'))
    a=v+d
    E=U*(L*d-3*m*s)
    assert (U*L*a+mu-3*m*z-E).applyfunc(sp.expand)==sp.zeros(3,1)
    for j in range(3):
        g=a+r*U.T[:,j]
        assert sp.expand(g.dot(L*g)-a.dot(L*a)+2*r*(mu[j]-3*m*z[j]-E[j])-r*r*Tr[j,j])==0
    J=sp.eye(7)
    b,X,y=J[0,:],J[1:4,:],J[4:,:]
    sigma=B*X-o*b
    W=B.T*y-L*X
    rows=sp.Matrix.vstack(3*X-y,b-o.T*y,sigma,W-sigma+2*sp.diag(1,0,0)*(X-y),
                          3*W[0,:]-2*y[0,:])
    price=sp.Matrix([[0,0,0,2781,0,1380,3990,1965,0,0,890]])
    assert min(price)>=0 and 10*price*rows==sp.Matrix([[-6240,0,0,0,-38560,-18540,0]])
    # Transitive-block cost (P8), and its two specializations.
    x,b,q,l,w,s0,a=sp.symbols("x b q l w s0 a")
    h=q-2
    Y=x+b
    ss=w*w+(Y-w)**2/l
    gain=2*(Y*(1+s0-x)+q*Y**2/2-h*ss/2-Y-x*s0+q*a)
    assert sp.cancel(gain-2*b*s0+2*x*Y-q*Y**2+h*ss-2*q*a)==0
    assert sp.cancel(gain.subs(w,x)-2*b*((q-1)*x+s0)-(q-h/l)*b*b-2*q*a)==0
    for last,dif in [(Y/2,0),(x-s0,x-b-2*s0)]:
        val=(gain.subs(w,last)-gain.subs(w,x)).subs(l,1)
        assert sp.expand(val-h*((x-b)**2-dif**2)/2)==0
    assert sp.cancel(ss-Y**2/(l+1)-(l+1)/l*(w-Y/(l+1))**2)==0
    # Direct gap calculation for deletion and optimal two-copy splitting.
    A=sp.zeros(6)
    for i in range(6):
        A[i,(i+1)%6]=1
    A[0,2]=1
    for q in (3,4):
        F=sp.ones(6)-sp.eye(6)-A-A.T
        L=sp.eye(6)+sp.Rational(q,q-2)*F
        x=sp.Matrix([7,3,9,5,2,1])/11
        for l in range(6):
            V=[i for i in range(6) if i!=l]
            G=x[l]**2+sp.Rational(2*q,q-2)*x[l]*(F*x)[l]
            R=A.T.extract(V,V)
            a=x[V,:]
            assert a.dot(L.extract(V,V)*a)==x.dot(L*x)-G
            scores=a+q*R*a
            for j in range(5):
                c=min(a[j]/2,scores[j]-min(scores))
                ids=list(range(5))+[j]
                T=R.extract(ids,ids)
                T[5,j]=1
                y=a.col_join(sp.Matrix([c]))
                y[j]-=c
                E=sp.eye(6)+sp.Rational(q,q-2)*(sp.ones(6)-sp.eye(6)-T-T.T)
                assert min(y+q*T*y)>=min(scores)
                assert y.dot(E*y)==x.dot(L*x)-G-2*c*(a[j]-c)
    print("Signed repair barrier, universal dual and block surgery verified",flush=True)


# Section 4. The deletion excess and its polynomial and matrix identities.
def inv_defect(A,x,b,q,deletion=None):
    o=sp.ones(A.rows,1)
    g=b*o-q*A*x
    F=o*o.T-sp.eye(A.rows)-A-A.T
    cost=sp.Rational(q,q-2)*x.dot(F*x)-b*b
    ordinary=g.dot(g)+cost
    loss=sum(a*a for i,a in enumerate(g) if i==deletion or a<0)
    return ordinary,ordinary-loss,loss


def inv_opt(A,r,i,q):
    J=[j for j in range(A.rows) if j!=i]
    a=A.extract(J,J)
    x=r[J,:]
    c=sorted(q*a*x)
    cand={sp.Integer(0),*c}
    for m in range(2,len(c)+1):
        b=sum(c[:m])/(m-1)
        if c[m-1]<=b and (m==len(c) or b<=c[m]):
            cand.add(b)
    return min(inv_defect(a,x,b,q)[1] for b in cand)


def inv_redist(A,p,e,q):
    n=A.rows
    one=sp.S.One
    P=sum(p)
    h,k=q-2,q-1
    o=sp.ones(n,1)
    F=o*o.T-sp.eye(n)-A-A.T
    assert P==1-e and p+q*A*p==o
    deficit=e*(1+q*P/h)
    assert inv_defect(A,p,one,q)[:2]==(-deficit,-deficit)
    C=P*sum(1/a for a in p)/n**2-1
    assert C>=0 and sum(abs(x-P/n) for x in p)**2<=P**2*C
    grad=-q*A.T*p+sp.Rational(q,h)*F*p
    assert h*grad==-q*e*o-k*(p+q*A.T*p-o)
    D=q*A*o/n
    m=(o-p)/P
    V=sp.Matrix([sum(p[i]*(q*A[j,i]-m[j])**2 for i in range(n))/P for j in range(n)])
    U=C*V-(D-m).applyfunc(lambda x:x*x)
    assert min(U)>=0
    assert P*sum(V)<=q*(n-P)-(n-2*P+p.dot(p))/P
    G=sp.Rational(q,h*(n-1)**2)*(P*sum(F)-2*n*sum(F*p))
    assert G<=q*P*n/(h*(n-1))
    J=rhs=excess=old=0
    base=sp.zeros(n,1)
    for i in range(n):
        f=sp.eye(n)[:,i]
        d=(o-n*f)/(n-1)
        base+=d
        x=p+p[i]*d
        assert min(x)==x[i]==0 and sum(x)==P
        a,b,c=inv_defect(A,x,one,q,i)
        assert a==b+c
        assert b>=0
        J+=c/p[i]
        excess+=b/p[i]
        v=q*A*d
        assert v==sp.Rational(n,n-1)*(D-q*A[:,i])
        rhs+=p[i]*(v.dot(v)+sp.Rational(q,h)*d.dot(F*d))
        old+=inv_defect(A,p-p[i]*f,1-p[i],q,i)[0]/p[i]
        assert inv_opt(A,p,i,q)>=0
    cn=sp.Rational(n,n-1)
    assert not any(base)
    assert rhs==excess+J+deficit*n*n*(1+C)/P
    assert rhs==cn**2*P*((1+C)*sum(V)-sum(U))+G
    assert n*e*(1/P+sp.Rational(q,h))<=cn**2*(q-1/P+(2-q*P-p.dot(p)/P)/n)+q*P/(h*(n-1)*(1+C))
    second=(n-1)*P-2*(n-P)+q*q*sum(p[i]*A[:,i].dot(A[:,i]) for i in range(n))
    assert old==-deficit*n*n*(1+C)/P-2*sum(grad)+2*n*e+second
    assert second<=(n-1)*P+h*(n-P)
    for i,j in combinations(range(n),2):
        w=A[:,i]-A[:,j]
        R=q*q*w.dot(w)-sp.Rational(2*q,h)*F[i,j]
        assert p[i]*p[j]*R>=deficit
        c=-q*sum(w)/(n-1)
        if 1+p[i]*c>=0 and 1-p[j]*c>=0:
            assert p[i]*p[j]*(R-(n-1)*c**2)>=deficit
    # A nonuniform gradient cancellation with a moving threshold.
    w=sp.Matrix(range(1,n+1))/(n*(n+1)//2)
    first=sp.zeros(n,1)
    tot=energy=lin=0
    for i in range(n):
        d=(w-sp.eye(n)[:,i])/(1-w[i])
        c=q*sum(A*d)/(n-1)
        x=p+p[i]*d
        u=1+p[i]*c
        assert u>=0 and min(x)==0
        weight=w[i]*(1-w[i])/p[i]
        first+=weight*p[i]*d
        lin+=weight*p[i]*c
        tot+=weight*(inv_defect(A,x,u,q,i)[0]+deficit)
        g=c*o-q*A*d
        energy+=weight*p[i]**2*(g.dot(g)-c*c+sp.Rational(q,h)*d.dot(F*d))
    assert tot==energy and not any(first) and lin==0


def inv_check():
    t43.inv_check()
    I,o=sp.eye(6),sp.ones(6,1)
    B=I.copy()
    for i,j,rate in [(0,1,2999),(1,2,2999),(2,3,2999),(3,0,2999),
                     (4,0,3000),(3,4,3000),(5,2,3000),(1,5,3000),
                     (4,1,1067),(0,5,1067),(2,4,1056),(5,3,1056),(4,5,600)]:
        B[i,j]=sp.Rational(rate,1000)
    A,K=(B-I)/3,B-o*o.T
    H=K.inv()
    e=1/(1+sum(H))
    p,la=e*H*o,e*H.T*o
    assert min(H)>0 and min(p)>e/2 and min(la)>e/2
    assert t43.inv_aggregate(A,3,p,la)<=0
    for L,X,r in [(A,H,p),(A.T,H.T,la)]:
        inv_redist(L,r,e,3)
        F=o*o.T-I-L-L.T
        for j in range(6):
            d=X[j,j]
            phi=4*d-1+max(0,1-d)**2
            c=X[:,j]
            assert inv_defect(L,c,sum(c),3)[1]==-phi and phi>2*d
            for i,l in combinations(range(6),2):
                v=L[:,i]-L[:,l]
                dist=9*v.dot(v)-6*F[i,l]
                assert c[i]*c[l]*dist>=phi>0
    x,z=H.T*(I[:,4]-2*I[:,5]),H*(I[:,5]-2*I[:,4])
    x,z=x/sum(x),z/sum(z)
    N,Np=-H.T*K,-H*K.T
    assert N*Np==I and N+I==(H-H.T)*K and Np+I==(H.T-H)*K.T
    assert min(N*z-2*x)>=0 and min(Np*x-2*z)>=0
    assert (p-la).dot(p-la)>8*e**2
    a=(K.T*x).applyfunc(lambda u:max(u,0))
    b=(K*z).applyfunc(lambda u:max(u,0))
    for t in [0,1]+[v for i in range(6) for v in (2*la[i]/p[i],la[i]/(2*p[i]))]:
        diff=t*p-2*la
        rev=la-2*t*p
        rhs=sum(max(v,0) for v in list(diff)+list(rev))
        assert rhs>=2*(a.dot(diff)+b.dot(rev))>=2*(1+t)*e
    assert sum(p)>2*e
    assert (H-H.T).norm()**2==2*H.norm()**2-2*(H*H).trace()
    for c in [0,1,sp.Rational(35,19)]:
        f,g=(N+c*I)*z,(Np+c*I)*x
        assert f.dot(f)*g.dot(g)>=(4+c**2)**2*x.dot(x)*z.dot(z)
    # Algebra with no graph-order restrictions.
    n,q,k,a,b,c,u,v=sp.symbols("n q k a b c u v",positive=True)
    assert sp.expand((k*k*u+c*c*v)*(k*k*v+c*c*u)-(k*k+c*c)**2*u*v-k*k*c*c*(u-v)**2)==0
    assert sp.expand((n-1)**2-4*n/3-(n-2)*(n-3)-5*(n-3)/3)==0
    reg=(n-1)**2-n*(q-1)**2/q-q*(n-2)*(n-1-2*n/q)/(q-2)
    assert sp.cancel(reg.subs(q,4)+(n+12)/4)==0
    assert sp.cancel((q-1)/(1+q/(q-2))-(q-2)/2)==0
    assert sp.expand(a*a-4*b*(a-b)-(a-2*b)**2)==0
    assert sp.expand((a-c)**2-(a-b)**2-(b-c)**2-2*(a-b)*(b-c))==0
    assert sp.cancel((n-1)*c*c-2*q*c*a-((n-1)*(c-q*a/(n-1))**2-q*q*a*a/(n-1)))==0
    print("Redistribution, variance, signed aggregate and inverse bounds verified",flush=True)




def inv_balanced_check():
    # The exact balanced specialization of H9, on a regular incidence
    # control and a nonuniform balanced substitution. No girth assumption
    # is made for the positive-e regular control.
    G=sp.Matrix(t39.circulant(9,[1,2,4]))
    C=sp.Matrix(t39.lex(t39.interval(4),[t39.interval(4)]+[t39.interval(1)]*3))
    for A in (G,C):
        n=A.rows
        o=sp.ones(n,1)
        p=(sp.eye(n)+3*A).inv()*o
        e=1-sum(p)
        assert min(p)>e/2 and (sp.eye(n)+3*A.T)*p==o
        d=(A+A.T)*o
        lhs=sum(d[i]*(5*p[i]**2-6*e*p[i]+e**2) for i in range(n))
        lhs+=8*(sum(p)-p.dot(p))/3
        lhs+=sum((2-A[i,j]-A[j,i])*max(0,p[j]-e-p[i])**2
                 for i in range(n) for j in range(n) if i!=j)
        rhs=2*(n-1)*p.dot(p)+4*(n-2)*e*sum(p)
        assert t43.inv_aggregate(A,3,p,p)==3*(rhs-lhs)
        if A==G:
            # The regular orientation control contains triangles and is cut.
            assert rhs>lhs and (A**3).trace()>0
        else:
            assert lhs>=rhs and len(set(p))>1


def inv_projection_check():
    # Symbolic parts of the triangle and density estimates (B12)-(B14).
    r,u,b,c,d,f,g=sp.symbols('r u b c d f g')
    S=sp.Matrix([[r,b,c],[d,u,f],[g,c,d]])
    t=S[0,1:]; v=S[1:,0]; M=S[1:,1:]
    assert sp.expand((S**3).trace()-r**3-3*r*(t*v)[0]-3*(t*M*v)[0]-(M**3).trace())==0
    assert sp.expand((1-2*u**2)**2-(1-4*u**2)-4*u**4)==0
    poly=3*(1+u)*(1-2*u**2)/4+u**3
    assert sp.expand(sp.Rational(27,32)-poly-sp.Rational(3,2)*(u-sp.Rational(1,4))**2-u**3/2)==0
    assert Q(47,48)*Q(23,24)**2/4-Q(1,32)>Q(3,16)
    assert Q(1,2)/(1+Q(1,2560*4*9))==Q(46080,92161)<Q(1,2)
    q=sp.Symbol("q",positive=True)
    k,h=q-1,q-2
    assert sp.cancel(k*(2+h)-q*q+q)==0
    assert sp.cancel(h/(8*k**2*5)*(1/(8*q))**2-h/(2560*k**2*q**2))==0
    # Prove the elementary estimates with q >= 3 by nonnegative coefficients.
    def nn(P):
        return all(x>=0 for x in sp.Poly(sp.cancel(P.subs(q,u+3)),u).all_coeffs())
    assert nn(5*h*(16*q-1)-32*k*q)
    assert nn(2560*k**2*q**2-h*(16*q-1))
    assert sp.expand(1-(1-d)*(1-b)**2-(d+2*b)+b**2+d*b*(2-b))==0
    # A rational singular projector with a removed label and nonuniform mass.
    # Y is a blowup of a directed square. On each retained cell the rows
    # are constant. The row-space projector retains every nonzero mode.
    n=12
    o=sp.ones(n,1)
    I=sp.eye(n)
    A=sp.Matrix(n,n,lambda i,j:int(((int(j)//3-int(i)//3)%4)==1))
    Y=3*A
    assert not (Y**3).trace()
    Pi=o*o.T/n
    T=Y*(I-Pi)
    keep=o-I[:,0]
    J=sp.diag(*list(keep))-keep*keep.T/sum(keep)
    cols=sp.Matrix.hstack(*[sp.Matrix([int(i//3==j and i!=0) for i in range(n)]) for j in range(4)])
    P=cols*(cols.T*cols).inv()*cols.T-keep*keep.T/sum(keep)
    assert P==P.T==P*P and P*J==P and T*J==T*P and not any(P[:,0])
    # Also retain just one singular direction, leaving a nonzero tail.
    v=cols[:,1]-cols[:,2]
    assert (T*J).T*T*J*v==81*v
    r=sp.Matrix([7,2,3,2,3,2,2,3,2,3,2,3])/34
    for Q0 in (P,v*v.T/v.dot(v)):
        H=T*Q0
        E=T*(I-J)
        W=Pi+Q0
        assert W*o==o and W==W.T==W*W
        assert H.T*T==H.T*H+H.T*E
        assert (Y*Pi+H).norm()**2<=Y.norm()**2
        energy=mass=0
        total=sp.zeros(n,1)
        F=o*o.T-I-A-A.T
        for i in range(n):
            R=1-W[i,i]
            assert R>0
            m=W[:,i]-I[:,i]
            x=r+r[i]*m/R
            assert x[i]==0 and min(x)>=0
            total+=m
            assert Y*m==-T[:,i]+H[:,i]
            energy+=r[i]/R*((Y*m).dot(Y*m)+3*m.dot(F*m))
            mass+=R/r[i]*(inv_defect(A,x,sp.S.One,3,i)[0]-inv_defect(A,r,sp.S.One,3)[0])
        assert not any(total) and mass==energy
    print("Spectral redistribution, trace expansion and strict ceiling verified",flush=True)



if __name__=="__main__":
    sel_check()
    rad_check()
    inv_check()
    inv_projection_check()
    inv_balanced_check()
    price_check()
    ap_check()
    pr_check()
    print("Turn 45 Track A exact replay passed.")
