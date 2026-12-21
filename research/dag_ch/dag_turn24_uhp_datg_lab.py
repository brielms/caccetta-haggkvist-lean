"""Turn 24. Offline integer/rational checks. No file outputs. Use -B."""
from fractions import Fraction as Q
from math import lcm
from collections import Counter
from itertools import combinations, product
import numpy as np
import dag_turn22_uhp_datg_lab as t22
import dag_turn17_trackA_lab as t17
from dag_turn19_uhp_datg_lab import eye, ones, tb, balls, cut, reach_counts
from dag_controls import interval, lex, controls, circulant
from dag_turn14_trackA_lab import free, gap, saturated

def hard():
    for name,A in t17.fixtures():
        if name in ('Mirror14','Best14','Relax14'): yield name,A
    yield 'Z31',controls()[5][2]
    yield 'H76',t17.planted(6,False)[0]
    A=t17.planted(8,True)[0]
    for i in (0,1): A[50*i+9:50*i+25,100+i]=1
    assert int(A.sum())==3416 and saturated(A,3)
    yield 'H102',A

def cycle_max(edges,weights):
    """Refine by available successor colors. Verify both extrema on the original graph."""
    n=len(edges)
    color=[0]*n
    while True:
        groups={}
        labels=[]
        for i,row in enumerate(edges):
            k=(color[i],weights[i],tuple(sorted({color[j] for j in row})))
            labels.append(groups.setdefault(k,len(groups)))
        if labels==color: break
        color=labels
    k=len(groups)
    rep=[color.index(i) for i in range(k)]
    arcs=[sorted({color[j] for j in edges[i]}) for i in rep]
    v=[int(weights[i]) for i in rep]
    M=[{i:0 for i in range(k)}]
    for t in range(k):
        row={}
        for i in range(k):
            cand=[M[-1][j] for j in arcs[i] if j in M[-1]]
            if cand: row[i]=v[i]+max(cand)
        M.append(row)
        if not row: return None
    val=max(min(Q(a-M[t][i],k-t) for t in range(k) if i in M[t]) for i,a in M[k].items())
    V=[u*val.denominator-val.numerator for u in v]
    P=[0]*k
    for _ in range(k):
        P=[max([0]+[V[i]+P[j] for j in arcs[i]]) for i in range(k)]
    tight=[[] for _ in range(n)]
    for i,L in enumerate(edges):
        for j in L:
            s=P[color[i]]-V[color[i]]-P[color[j]]
            assert s>=0
            if not s: tight[i].append(j)
    live=set(range(n))
    while live:
        left={i for i in live if any(j in live for j in tight[i])}
        if live==left: break
        live=left
    assert live
    i=min(live)
    path=[]
    while i not in path:
        path.append(i)
        i=next(j for j in tight[i] if j in live)
    cyc=path[path.index(i):]
    assert sum(weights[i] for i in cyc)==val*len(cyc)
    return val

def t_data(A,q=3,extrema=True):
    A=np.asarray(A,int)
    n=len(A)
    assert free(A,q)
    out=list(map(int,A.sum(1)))
    inc=list(map(int,A.sum(0)))
    r=min(out)
    extra=[z-r for z in out]
    c=[z-r for z in inc]
    F=gap(A)
    E=[(int(i),int(j)) for i,j in zip(*np.where(A))]
    lookup={e:u for u,e in enumerate(E)}
    O=[set(map(int,np.flatnonzero(row))) for row in A]
    I=[set(map(int,np.flatnonzero(row))) for row in A.T]
    U=[O[i]&O[j] for i,j in E]
    links=[[lookup[j,k] for k in row] for (i,j),row in zip(E,U)]
    u=list(map(len,U))
    v=[len(I[i]&I[j]) for i,j in E]
    assert sum(u)==sum(v)
    assert list(np.bincount([j for row in links for j in row],minlength=len(E)))==v
    metrics=Counter()
    s=[]; bound=[]; cost=[]; union=[]; profile=[]
    for e,(i,j) in enumerate(E):
        X=U[e]
        unused=set(np.flatnonzero(F[j]))-I[i]
        z=(q-3)*r+u[e]-len(unused)-extra[j]
        assert z==u[e]-v[e]+q*r+1-n+c[i]+c[j]
        s.append(z)
        Y=X|{j}
        losses=[]
        for h in range(q-2):
            Z=set.union(*(O[k] for k in Y))-Y
            losses.append(r-len(Z))
            Y=Y|Z
            if not h:
                assert O[j]-X<=Z<=(O[j]-X)|unused
                if X:
                    for k in X:
                        assert O[k]-O[j]<=unused
                    UB=u[e]+min(u[f]-extra[E[f][1]] for f in links[e])-out[j]
                    delta=min(len(O[k]&X)-extra[k] for k in X)
                else:
                    UB=delta=-extra[j]
                assert losses[0]<=min(UB,delta)
                bound.append(UB)
                cost.append(delta)
                union.append(losses[0])
        assert Y-X-{j}<=(O[j]-X)|unused
        gam=len(unused)+out[j]-u[e]-len(Y-X-{j})
        assert gam==sum(losses)-z>=0
        metrics['gamma']+=gam
        metrics['later']+=sum(losses[1:])
        profile.append(tuple(losses))
    # Reach differences and superlevel coverage for arbitrary cutoff.
    R=balls(A,q-2)[q-2]
    R=[set(map(int,np.flatnonzero(row))) for row in R]
    weight=[len(R[j]-R[i]) for i,j in E]
    demand=[max([0]+[weight[j] for j in L]) for L in links]
    base=sum((q-2)*r+u[e]-len(R[j]) for e,(i,j) in enumerate(E))
    spread=sum(len(set().union(*(R[E[f][1]]-R[j] for f in links[e])))-demand[e] for e,(i,j) in enumerate(E))
    assert spread>=0 and sum(s)==base-sum(demand)-spread-metrics["gamma"]
    levels=sum(sum(x>=t for x in weight)-sum(x>=t for x in demand) for t in range(1,n+1))
    assert levels==sum(weight)-sum(demand)
    if q==3: assert base-sum(demand)==sum(bound)
    H=sum(sum(1 for j,k in combinations(row,2) if F[j,k]) for row in O)
    assert 2*sum(u)==sum(z*(z-1) for z in out)-2*H
    assert sum(s)==len(E)*(q*r+1-n)+sum(t*(a+b) for t,a,b in zip(c,out,inc))
    assert sum(s)==sum(union)+metrics['later']-metrics['gamma']
    assert sum(t*(a+b) for t,a,b in zip(c,out,inc))>=r*sum(extra)+sum(t*t for t in c)
    if max(cost)<=1 and metrics['later']<=0: assert n>q*r
    if extrema:
        b=[2*u[e]-r for e in range(len(E))]
        diff=[s[e]-b[e] for e in range(len(E))]
        spans=[]
        for vec in [s,b,diff]:
            top=cycle_max(links,vec)
            bottom=cycle_max(links,[-x for x in vec])
            spans.append('-' if top is None else f'{-bottom}:{top}')
        if max(out)==r: assert top is None or top<=0
        print('T',n,r,len(E),sum(u),sum(s),sum(union),sum(bound),
              metrics['gamma'],spans,'sinks',u.count(0),flush=True)
    return (sum(s),sum(union),sum(bound),metrics,profile)

def arc_tests():
    H=lex(interval(4),[interval(4)]*4)
    for name,A in [('I7',interval(7,2)),('I13',interval(13,4)),('C4[C4]',H),
                   ('C4[H2]',lex(interval(4),[interval(7,2)]*4))]:
        print(name,end=" ")
        t_data(A)
    for name,A in hard():
        print(name,end=" ")
        t_data(A,extrema=name!="H102")
        if name=="H102": print("arc count verified")
    for r in (5,7):
        D=t22.block_graph([r-1,r,r,r,r-1],[0,0,0,1,1])
        A=lex(interval(4),[D]*4)
        print('nested',r,end=' ')
        z,g,b,_,_=t_data(A)
        assert g==4*(4*r-1) and z<g<=b
    for q in (4,5,6,7):
        for A in [interval(4*q+1,4),lex(interval(q+1),[interval(2*q+1,2)]*(q+1))]:
            t_data(A,q,False)

def split_check(L,q,w,R,stats):
    A,B,*reg=w
    om=Q(q,q+1)
    assert min(w)>0 and sum(w)>=q and (L@w==1).all()
    M,T=R[q//2-1],R[q-q//2-2]
    b=sum(w)-q+(M-M.T)@w
    X=A+B
    C=0
    for j in reversed(range(q-q//2+1)):
        C=1-Q(int(j<q//2),q)-Q(C,q)
    assert 0<C<=1
    assert min(b-C*(np.array([X,B]+reg,object)-om))>=0
    stats['cases']+=1
    stats['debt']+=int(min(b)<0)
    assert cut(w,b,T,False)[0]==0
    if 4<=q<=7:
        # Test the proof's weaker costs and first-link bounds on every proper cut.
        t=w/om
        H=1+(1-t)/q
        f=t*(t-1)
        f[0]+=t[0]*t[1]
        support=(L>0).astype(int)
        np.fill_diagonal(support,0)
        for mask in range(1,(1<<len(w))-1):
            selected=list(t22.bits(mask))
            value=sum(f[i]+t[i]*max(0,H[i]-sum(t[j] for j in selected if support[i,j]))
                      for i in selected)
            assert value>=0
            stats['weaker cuts']+=1
    if q==3:
        U,V,P=reg
        assert cut(w,b,T,True)[0]==0
        if b[0]<0:
            assert X<Q(1,2) and b[2]>Q(1,2)
        if b[4]<0:
            assert B>P and b[1]>=-b[4]
        mat=np.zeros_like(L)
        for i,j in [(0,2),(1,2),(2,3),(3,4),(4,1)]:
            if b[i]<0: mat[i,j]=-w[i]*b[i]
        assert (mat<=L*w*w[:,None]).all()
        assert (mat.sum(0)-mat.sum(1)<=w*b).all()
    elif cut(w,b,T,True)[0]<0: stats['direct fail']+=1

def branching():
    stats=Counter()
    rng=np.random.default_rng(24012)
    for q in range(3,13):
        n=q+2
        for ab,a1,qb in product((0,1),repeat=3):
            if not (ab or (a1 and qb)) or not (a1 or qb): continue
            S=np.zeros((n,n),int)
            S[0,1],S[0,2],S[-1,1]=ab,a1,qb
            S[-1,0]=S[1,2]=1
            for i in range(2,n-1): S[i,i+1]=1
            assert tb.free_strong(S,q)
            for trial in range(12):
                w=np.array([Q(int(t),1000) for t in rng.integers(300,1290,n)],object)
                if trial%2==0:
                    w[1:]=Q(q,q+1)
                    w[0]=Q(1,100000)
                for i in range(n-1):
                    dest=np.flatnonzero(S[i])
                    j=int(dest[-1])
                    w[j]+=max(0,1-w[i]/q-sum(w[dest]))
                w[0]+=max(0,1-w[-1]/q-S[-1]@w)
                L=(S+eye(n)*Q(1,q))
                L=L/(L@w)[:,None]
                split_check(L,q,w,t22.limits(L,q),stats)
        for e in (2,4,8):
            base=interval(q+1).astype(object)+eye(q+1)*Q(1,q)
            mass=Q(1,10**e)
            w=tb.solve(base,ones(q+1)-mass*eye(q+1)[q-1])
            K=np.zeros((n,n),object)
            K[:-1,:-1]=base
            K[q-1,-1]=K[-1,q]=1
            K[-1,-1]=Q(1,q)
            K[-1,0]=(1-w[q]-mass/q)/w[0]
            order=[q+1,q]+list(range(q))
            L=K[np.ix_(order,order)]
            w=np.append(w,mass)[order]
            split_check(L,q,w,t22.limits(L,q),stats)
            N=10**14+1
            J=tb.round_types(L,q,N)
            w=tb.solve(J,ones(n)*q*N)
            split_check(J*Q(1,q*N),q,w,reach_counts(J,q,N,q//2),stats)
    print('branching',stats,flush=True)

def search():
    rng=np.random.default_rng(240304)
    stats=Counter()
    for n in [6,7,8]:
        st=Counter()
        for it in range(24):
            U=t22.ta.saturate(interval(n),3,rng)
            rho=(.003,.05,.25,.75)[it%4]
            L=.999*(interval(n)*(1-rho)+rho*U+np.eye(n)/3)
            for _ in range(12):
                if min(np.linalg.solve(L,np.ones(n)))>1e-7: break
                L=.5*(L+.999*(interval(n)+np.eye(n)/3))
            if it%2: L=L.T
            H=t22.descend(L,3,'direct',False,rng,90)
            if H is None: continue
            R=np.array([[min(Q(str(z)),Q(1,3) if i==j else 1)
                    for j,z in enumerate(row)] for i,row in enumerate(H[1])],object)
            N=10**18+1
            J=tb.round_types(R,3,N)
            for finite,K in enumerate((R,J*Q(1,3*N))):
                w,y=t22.law(K,3)
                if min(w)<=0:
                    st['infeasible']+=1
                    continue
                M=reach_counts(J,3,N,1) if finite else t22.limits(K,3)
                b,T=t22.terms(w,M,3)
                st['finite' if finite else 'continuous']+=1
                st['strict one']+=int(min(y)<=0)
                st['debt']+=int(min(b)<0)
                for direct in [True,False]:
                    val,X,_=cut(w,b,T,direct)
                    if val<0:
                        print('NEGATIVE',direct,n,it,finite,X,val,K)
                        raise AssertionError
        stats+=st
        print('direct search',n,st,flush=True)
    print('direct total',stats,flush=True)

def opt_signed(A,q=3):
    """Exact support-free quadratic and an attained face test."""
    n=len(A)
    F=gap(A)
    h=q-2
    H=F+q*h*(A.T@A)
    pd,pivots=t22.ta.is_pd(H)
    if not pd: return ('nonPD',len(pivots))
    T=tb.DomainMatrix.from_list(H.tolist(),tb.ZZ)
    Z,den=T.inv_den()
    Z=np.array([[int(v) for v in row] for row in Z.to_list()],object)
    den=int(den)
    if den<0: Z,den=-Z,-den
    assert (H@Z==eye(n)*den).all()
    v=A.sum(0).astype(object)
    a=h*(Z@v)
    S=(n-1)*den-q*(a@v)
    assert (H@a==h*den*v).all()
    diag=Z.diagonal()
    i=min(range(n),key=lambda j:Q(int(a[j]**2),int(diag[j])))
    row=[int(h*S*diag[j]+q*a[j]**2) for j in range(n)]
    assert (row[i]<0)==(min(row)<0)
    r=den-q*A@a
    result=(int(np.sign(S)),sum(a<=0),sum(r<0),sum(t<0 for t in row))
    if min(a)>0:
        x=a*diag[i]-a[i]*Z[:,i]
        b=den*diag[i]
        assert x[i]==0 and min(np.delete(x,i))>0
        y=b-q*A@x
        slack=h*(y@y-b*b)+q*(x@F@x)
        assert slack==row[i]*b
        exact=slack-h*(y[i]**2+sum(min(0,y[j])**2 for j in range(n) if j!=i))
        result+=('face',int(np.sign(exact)))
    return result

def deltest(A,q=3):
    # Universal identities at a positive input. Integer scale with x=ones.
    n=len(A)
    h=q-2
    F=gap(A)
    x=np.ones(n,dtype=np.int64)
    b=int(q*min(A.sum(1))+1)
    t=b-q*A@x
    y,s=np.maximum(t,0),np.maximum(-t,0)
    R=F@x-h*A.T@y
    full=h*(int(y@y)-b*b)+q*int(x@F@x)
    assert full==h*(int(b*sum(y))-b*b)+q*int(x@R)
    assert (h*A@(q*x-y)==F@(x+h*y)+h*(b-sum(y)+s)-R).all()
    stat=Counter()
    val={}
    def evaluate(D,kind):
        D=np.asarray(D,int)
        out=x.copy()
        out[D]=0
        ids=np.flatnonzero(out)
        z=x-out
        inc=q*A[:,D].sum(1)
        tau=np.maximum(0,inc-s)
        new=(y+tau)*out
        change=q*int(z@F@z)-2*q*int(z@R)+h*(int(tau[ids]@tau[ids])-int((y*y+2*y*inc)[D].sum()))
        exact=h*(int(new@new)-b*b)+q*int(out@F@out)
        assert full+change==exact
        L=F@z+h*(A.T@(tau*out)-A.T@(y*z))-R
        assert np.array_equal(L[ids],(h*A.T@new-F@out)[ids])
        assert exact>=0
        err=int(sum(new))-b
        if len(ids)>1: assert h*err**2<=(len(ids)-1)*exact
        degrees=A.T@out
        assert (np.maximum(L[ids],0)**2<=h*exact*degrees[ids]).all()
        assert max(int(out@L),0)**2*q<=exact*(q*h*int((out*(A@out))@(A@out))+int(out@F@out))
        if kind=='O': assert max(new)==b
        stat[kind]+=1
        val[kind]=min(val.get(kind,exact),exact)
        return change
    singles=[evaluate([i],'s') for i in range(n)]
    for i,j in combinations(range(n),2):
        a=A[i,j]
        d=A[j,i]
        kind='gap' if not a+d else 'arc'
        value=evaluate([i,j],kind)
        t1=np.maximum(0,q*A[:,i]-s)
        t2=np.maximum(0,q*A[:,j]-s)
        cross=np.maximum(0,q*(A[:,i]+A[:,j])-s)**2-t1**2-t2**2
        assert value-singles[i]-singles[j]==2*q*int(F[i,j])+h*(int(sum(cross))-
               int(t2[i]**2+t1[j]**2)-2*q*int(y[i]*a+y[j]*d))
    for i in range(n):
        evaluate(np.flatnonzero(A[i]),'O')
        evaluate(np.flatnonzero(A[:,i]),'I')
    assert sum(stat.values())==3*n+n*(n-1)//2
    return b,full,[val[k] for k in ['s','arc','gap','O','I']],int(min(R)),int(max(R))

def hard_tests():
    for name,A in hard():
        print('deletions',name,opt_signed(A),deltest(A),flush=True)

def supplementary_arcs():
    for q in range(4,11):
        r=2*q+3
        d=[0]*q+[1,1]
        N=[r-d[i-1] for i in range(q+2)]
        A=t22.block_graph(N,d)
        data=t_data(A,q,False)
        O=[set(np.flatnonzero(row)) for row in A]
        assert all(min([len(O[k]&X) for k in X],default=0)<=1
                   for i,j in zip(*np.where(A)) for X in [O[i]&O[j]])
        assert sum(map(sum,data[-1]))==(q-2)*(1-r)
    for t in [4,5,6]:
        n=2**t-1
        C=circulant(n,[2**i for i in range(t)])
        assert free(C,t-1)
        S=set(map(tuple,np.argwhere(C)))
        assert {(j,(2*j-i)%n) for i,j in S}==S
        # Double a product-group difference. Every doubled step remains allowed.
        steps={(i,j) for i in range(n) for j in range(n)
               if C[0,i] or (i==0 and C[0,j])}
        assert {((2*i)%n,(2*j)%n) for i,j in steps}==steps
        for i,j in steps:
            if i:
                assert all(((2*i)%n,a) in steps and (i,(a-j)%n) in steps for a in range(n))
    for q in range(3,9):
        A=interval(q+1)
        assert t_data(A,q,False)[0]==0
    # Nonconstant degrees on manually pruned tight and sparse hosts.
    for d in (2,3,5):
        A=interval(3*d+1,d)
        A[0,1]=0
        t_data(A,3,False)

def weighted_deletion(A,q):
    n=len(A)
    h=q-2
    B=eye(n)+q*A
    p=tb.solve(B,ones(n))
    if min(p)<=0: return None
    F=gap(A)
    P=sum(p)
    e=1-P
    D0=e*(1+Q(q,h)*P)
    assert p@p+Q(q,h)*(p@F@p)==1-D0
    o,i=A@p,A.T@p
    d=A.sum(0).astype(object)
    D=(q*q*d-1)*p*p-D0+Q(2*q,h)*p*((q-1)*(i-o)+e)
    R=(q*d-1)*p-e
    assert sum(R)==(n-2)*P
    assert sum(D)==q*q*(d@(p*p))-p@p+Q(2*q,h)*e*P-n*D0
    for j in range(n):
        z=p.copy()
        z[j]=Q()
        t=1-q*(A@z)
        t[j]=Q()
        assert t@t+Q(q,h)*(z@F@z)-1==D[j] and sum(t)-1==R[j]
        for b in [Q(1),1-R[j]/(n-2)]:
            assert b>=0
            y=b-q*A@z
            y[j]=Q()
            assert y@y+Q(q,h)*(z@F@z)-b*b==D[j]+2*(b-1)*R[j]+(n-2)*(b-1)**2
    return D,D-R*R/(n-2)

def cone_tests():
    for name,A in hard():
        val=weighted_deletion(A,3)
        if val is not None:
            print('law',name,'nonpositive slack counts',sum(val[0]<=0),sum(val[1]<=0))
    A=interval(8,3)
    D,_=weighted_deletion(A,3)
    assert np.all(D==Q(-30,100))
    # Algebra only. These forbidden controls do not satisfy the path hypothesis.
    for A,q in [(interval(3),3),(interval(4),4),(interval(8,3),3)]:
        n=len(A)
        K=eye(n)+q*A-1
        H=np.array([tb.solve(K,col) for col in eye(n)],object).T
        F=gap(A)
        for j in range(n):
            w=H[:,j]
            if min(w)<0: continue
            p=tb.solve(K+1,ones(n))
            if min(p)<=0: continue
            m=min(w/p)
            z=w-m*p
            a,b=sum(z),sum(w)-m
            assert min(z)==0 and b>=0 and ((K+1)@z==b+eye(n)[j]).all()
            h=q-2
            excess=sum(np.maximum(0,b-q*A@z)**2)+Q(q,h)*(z@F@z)-b*b
            assert excess==m*(1-sum(p))*(q*a+h*b)/h+1-Q(2*(q-1),h)*z[j]-max(0,1-z[j])**2

def late_spikes():
    for q in range(4,10):
        k=q+2
        for d in (2,3):
            r=q*d+1
            deg=[0]*k
            deg[2]=d
            N=[r-deg[i-1] for i in range(k)]
            A=t22.block_graph(N,deg)
            E=list(zip(*np.where(A)))
            O=[set(np.flatnonzero(row)) for row in A]
            for i,j in E:
                U=O[i]&O[j]
                assert not U or any(not (O[y]&U) for y in U)
            data=t_data(A,q,False)
            assert sum(data[-1][E.index((0,r))])==d
            assert data[-1][E.index((0,r))][0]==0
    print('later loss and sink checks passed')

def fibers(A,p,X):
    # Use exact p-masses. Verify both the omission and the cubic proof.
    F=gap(A)
    n=len(A)
    x=p*0
    x[X]=p[X]
    C=x@(F@p-A@x)
    groups=[[] for _ in range(n)]
    omit=[]
    uncovered=False
    for i in X:
        T=np.flatnonzero(A[i]*x)
        paid=F[i]@p-A[i]@x>=p[i]/6
        if paid: omit.append(i)
        if not len(T):
            assert paid
            continue
        good=False
        for j in T:
            if A[j,T].any(): continue
            Z=np.flatnonzero(A[i]*A[j])
            if not len(Z):
                if not paid: groups[j].append(i)
                good=True
                break
            H=x@(A[i]*F[j]*np.any(A[Z],axis=0))
            assert F[i]@p-A[i]@x>=p[i]/3+sum(p[Z])/2-H
            if not F[j,T].any(): assert paid
        if not good and not paid: uncovered=True
    if uncovered: return False
    v=ones(n)*0
    amount=Q()
    for j,S in enumerate(groups):
        if not S: continue
        w=p*0
        w[S]=p[S]
        t=sum(w)
        v[j]=t
        f=w@F@w/2
        pairs=(t*t-w@w)/2
        a=p+3*A@w
        D=0
        for i in S:
            u=F[i]@(p*(1-A[j]))
            amount+=w[i]*(3*(u+A[i]@(p-x))+p[i]-p[j])
            D+=3*w[i]*u
            for r in S:
                if A[i,r]: assert 3*u>=3*(F[i]@w)+a[i]-a[r]
        H=6*t*f-t*pairs+sum(w[i]*w[r]*(a[i]-a[r]) for i in S for r in S if A[i,r])
        assert t*(D-pairs)>=H>=sum(w[i]*w[r]**2 for i in S for r in S if A[i,r])
    assert 3*C==amount+sum(3*p[i]*(F[i]@p-A[i]@x) for i in omit)
    assert 3*C>=sum((x-v)**2)/2>=0
    return True

def cut_checks():
    count=0
    for d in (1,2,3,5):
        k=3*d+1
        A=lex(interval(k,d),[interval(10,3)]*k)
        p=ones(len(A))/(10*k)
        assert (p+3*A@p==1).all()
        for index in range(4):
            X=[10*i+j for i in range(k) for j in range(1+(i+index)%4)]
            assert fibers(A,p,X)
            count+=1
    for A in (interval(7,2),t22.block_graph([5,1,1,1],[1,0,0,0]),tb.BASE):
        p=t22.old.graph_law(A,3)
        tested=0
        for mask in range(1,1<<len(A)):
            X=list(t22.bits(mask))
            ok=fibers(A,p,X)
            S=A[np.ix_(X,X)]
            if all(not row.any() or any(F0 for F0 in
                (int(S[row>0,j].sum())==sum(row)-1 for j in np.flatnonzero(row))) for row in S):
                assert ok
            tested+=int(ok)
        count+=tested
    print('fiber certificates',count,flush=True)

def exact_price(B):
    """Positive rational solution of the induced SNC inequalities, checked exactly."""
    import warnings
    P=balls(B,2)[2]-2*B
    n=len(P)
    for i in range(n):
        if min(P[i])>=0: return eye(n)[i]
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        trial=t17.linprog(np.arange(n),A_ub=-P.T,b_ub=np.zeros(n),
                         A_eq=np.ones((1,n)),b_eq=np.ones(1),method="highs",
                         options={"threads":1})
    assert trial.success
    row=np.array([Q(float(t)).limit_denominator(10**6) for t in trial.x],object)
    if sum(row)!=1 or min(row@P)<0:
        S=np.flatnonzero(trial.x>1.e-8)
        tight=np.flatnonzero(abs(trial.x@P)<1.e-8)
        B0=t17.sp.Matrix(P[np.ix_(S,tight)].T.tolist())
        V=B0.col_join(t17.sp.ones(1,len(S)))
        idx=V.T.rref()[1]
        assert len(idx)==len(S)
        vec=V[list(idx),:].inv()[:,-1]
        row=np.zeros(n,object)
        row[S]=[Q(a) for a in vec]
    assert min(row)>=0 and sum(row)==1 and min(row@P)>=0
    return row

def prices():
    stats=Counter()
    for name,A in hard():
        n=len(A)
        F=gap(A)
        xx=np.array([1+(i*7+i*i)%5 for i in range(n)],object)
        for b in sorted(set([int(t) for t in [sorted(3*A@xx)[n//2]+2, min(3*A@xx)+1]])):
            y=np.maximum(0,b-3*A@xx)
            s=np.maximum(0,3*A@xx-b)
            z=xx+y
            e=Q(1,13)
            d=y-xx
            R=F@xx+e*xx-A.T@y
            delta=b-sum(y)
            assert not (y*s).any()
            for mask in [y>xx,y<=xx,y<xx,y>0,s>0,y==0,np.ones(n,bool)]:
                S=np.flatnonzero(mask)
                if not len(S): continue
                B=A[np.ix_(S,S)]
                W=gap(B)
                for rev in [True,False]:
                    C=B.T if rev else B
                    v=exact_price(C)
                    missed=W-(balls(C,2)[2]-C)
                    gain=W-C-missed
                    assert min(missed.flat)>=0 and min(v@gain)>=0
                    if rev:
                        law=xx
                        cost=A.T@(y*(~mask))-F@(xx*(~mask))-e*xx+A.T@(d*mask)
                    else:
                        law=z
                        cost=A@((3*xx-y)*(~mask))-F@(z*(~mask))-e*xx-delta-s-2*A@(d*mask)
                    exact=cost[S]-missed@law[S]
                    assert (exact==-R[S]+gain@law[S]).all()
                    assert v@exact>=-v@R[S]
                    stats['tests']+=1
                    stats['nontrivial']+=int(sum(v>0)>1)
    print('hereditary price tests',stats,flush=True)

def sign_checks():
    # Ordinary KKT on tight intervals. Includes inactive-majorant identities.
    for q in range(3,9):
        h=q-2
        for k in [1,2,3]:
            A=interval(q*k+1,k)
            n=len(A)
            F=gap(A)
            x=ones(n)/n
            y=1-q*A@x
            assert (F@x==h*A.T@y).all() and sum(y)==1
            for i in range(n):
                z=np.array([Q((i+7*t)%13-6,n) for t in range(n)],object)
                b=Q(i+1,n)
                rho=max(-z/x)
                if rho<=0: continue
                d=b-q*A@z
                w=rho*x+z
                U=rho+b
                r=U-q*A@w
                major=d@d+Q(q,h)*(z@F@z)-b*b
                assert major==r@r+Q(q,h)*(w@F@w)-U*U
                assert major>=sum(r[w==0]**2)
                assert max(w)>0
    # Check the homogeneous signed reversal modulo the regular stationarity equation.
    c=t17.sp.symbols('c')
    for q in (3,4,5,6):
        h=q-2
        for n0,r in [(q*3+1,3),(q*3+2,3),(q*3,3)]:
            y=c/n0
            x=(1-y)/(q*r)
            g=n0-1-2*r
            eq=(g+1-c)*x-h*r*y
            a=x+h*y
            b=q*n0*x-1
            rev=n0*(b-q*r*a)**2+t17.sp.Rational(q,h)*n0*(g+1-c)*a*a-c*b*b
            assert t17.sp.rem(rev,eq,c)==0
        # Sum-of-squares bound used at an inactive row.
        for m in range(1,18):
            a=[Q(j+3,7) for j in range(m)]
            t=sum(a)-1
            if t>0:
                assert sum(u*u-max(0,u-t)**2 for u in a)*m>=t*t

def triple_coefficients():
    for x,y,z in product([-1,0,1],repeat=3):
        A=np.zeros((3,3),int)
        for (i,j),a in zip(combinations(range(3),2),[x,y,z]):
            if a==1: A[i,j]=1
            if a==-1: A[j,i]=1
        if not free(A,3): continue
        u,v,w=t17.sp.symbols('u v w')
        p=np.array([u,v,w],object)
        T=sum(p)
        f=sum(p[i]*p[j] for i,j in combinations(range(3),2) if not A[i,j]+A[j,i])
        a=p+3*A@p
        R=6*T*f-T*(u*v+u*w+v*w)+sum(p[i]*p[j]*(a[i]-a[j]) for i,j in zip(*np.where(A)))
        R-=sum(p[i]*p[j]**2 for i,j in zip(*np.where(A)))
        R-=sum(5*p[i]*p[j]*(p[i]+p[j]) for i,j in combinations(range(3),2) if not A[i,j]+A[j,i])
        score=t17.sp.expand(R)
        val={0:15,1:9,3:0}.get(int(A.sum()),9 if max(A.sum(1))==2 else 3 if max(A.sum(0))==2 else 0)
        assert score==val*u*v*w

if __name__=='__main__':
    triple_coefficients()
    sign_checks()
    cone_tests()
    arc_tests()
    supplementary_arcs()
    late_spikes()
    cut_checks()
    hard_tests()
    prices()
    branching()
    search()
    print('Turn 24 exact replay complete.')
