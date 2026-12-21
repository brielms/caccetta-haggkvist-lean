"""Turn 13. Exact certificates for scalar, edge and coalescence tests.
Run with -B. --certificates displays rational witnesses. No output files.
"""
import sys
import math
from fractions import Fraction as Q
from collections import defaultdict, Counter
from random import Random
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import null_space
from dag_controls import interval, lex, masks, circulant
from dag_turn9_datg_lab import Graph, cases, integral, solve, box

DETAIL = '--certificates' in sys.argv


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def fmt(x,digits=9):
    return box((x,x),digits)


def scalar(g):
    """Exact capped minimum, then minima for two and three closed transitions."""
    p,q=g.p,g.q
    P=sum(p)
    b=[x+q*sum(p[i] for i in g.I[j])-1 for j,x in enumerate(p)]
    m=[P-1-x/q for x in b]
    assert m==[x-(q-2)*y for x,y in zip(g.gap,g.o)]
    R=g.B.astype(object)*p
    e=R@m
    two=R@e
    three=R@two
    left=Q(1)
    w=[Q(0)]*g.n
    for i in sorted(range(g.n),key=e.__getitem__):
        w[i]=min(left,q*p[i])
        left-=w[i]
        if not left:
            price=e[i]
            break
    assert left==0 and sum(w)==1 and all(0<=a<=q*x for a,x in zip(w,p))
    tail=dot(w,e)
    assert tail==price-q*sum(x*max(0,price-y) for x,y in zip(p,e))
    assert tail<=min(two)<=min(three)
    assert dot(g.r,two)==dot(p,e)==P*(P-1)-sum(x*y*y for x,y in zip(p,b))/q
    if g.free:
        rr=R@R
        assert all(rr[i,j]==0 for j,i in g.E)
    if DETAIL:
        print('scalar certificate',g.name,'w',w,'lambda',price,'two',two,'three',three)
    return tail,min(two),min(three),price


def powers(a,q):
    t=a.copy()
    reach=a.copy()
    for _ in range(2,q):
        t=t@a
        reach=reach|t
    return reach


def prime(a):
    """Close each pair under vertices distinguishing the current module."""
    n=len(a)
    sep=[[sum(1<<int(k) for k in np.flatnonzero((a[i]!=a[j])|(a[:,i]!=a[:,j])))
          for j in range(n)] for i in range(n)]
    full=(1<<n)-1
    for i in range(n):
        for j in range(i):
            known=1<<i
            todo=1<<j
            while todo and known!=full:
                z=todo&-todo
                known|=z
                todo=(todo|sep[i][z.bit_length()-1])&~known
            if known!=full:
                return False
    return True


def saturated(a,q):
    return (powers(a.astype(bool),q).T|a.astype(bool)|np.eye(len(a),dtype=bool)).all()


def fill(a,q,rng):
    a=a.astype(bool)
    n=len(a)
    ban=np.eye(n,dtype=bool)
    while True:
        options=np.argwhere(~(powers(a,q).T|a|ban))
        if not len(options):
            return a.astype(int)
        i,j=options[rng.randrange(len(options))]
        a[i,j]=True


def scout(a,q):
    # Floating point ranks search proposals only.
    n=len(a)
    B=np.eye(n)+q*a
    inv=np.linalg.inv(B)
    p=inv.sum(axis=1)
    r=inv.sum(axis=0)
    if min(p.min(),r.min())<=1e-8:
        return None
    excess=p.sum()-1
    R=B*p
    e=R@(excess+(1-B.T@p)/q)
    order=e.argsort()
    caps=np.minimum(1,np.cumsum(q*p[order]))
    scores=np.array([e[order]@np.diff(caps,prepend=0.),(R@e).min(),(R@(R@e)).min()])
    return scores/max(abs(excess),1e-9),excess


def stress(q,budget):
    """Asymmetric deletion, random maximal completion, and block substitution annealing."""
    rng=Random(130031+q)
    one=interval(1,0)
    starts=[interval(q*k+1,k) for k in (2,3,4,5)]
    starts+=[interval(q*k+2,k) for k in (2,3)]
    if q==3:
        starts+=[z[2] for z in cases() if z[0] in ('Prime10','Best14','Mirror14','base10[1<-S5]')]
    else:
        starts+=[circulant(31,(1,2,4,8,16)),circulant(15,(1,2,4)),
                 masks((20,45,88,176,352,704,1408,2560,5760,11264,22528,12289,24578,16389,11))]
    pool=[]
    records={}
    counts=Counter()
    seen=set()

    def consider(a,kind):
        f=scout(a,q)
        if f is None:
            return
        costs,ex=f
        if abs(ex)<1e-7 and min(costs)>-0.00001:
            return costs
        if kind=='sat':
            tag=encode(a)
            if tag in seen:
                return costs
            seen.add(tag)
            if not prime(a):
                kind='module'
            elif len(pool)<90:
                pool.append(a)
        counts[kind]+=1
        for j,y in enumerate(costs):
            if (kind,j) not in records or y<records[kind,j][0]:
                records[kind,j]=(y,a.copy())
        if min(costs)<-1.e-6:
            test=Graph('candidate',q,a)
            if min(scalar(test)[:3])<0:
                print('NEGATIVE',q,kind,encode(a),scalar(test))
                raise AssertionError('Exact new negative graph')
        return costs

    for base in starts:
        consider(fill(base.copy(),q,rng),'sat')
    for phase in range(3):
        a=None
        for step in range(budget):
            if a is None or step%100==0:
                a=fill(rng.choice(starts).copy(),q,rng)
                cur=consider(a,'sat')
            b=a.copy()
            edges=np.argwhere(b)
            for j in rng.sample(range(len(edges)),rng.randint(1,min(7,len(edges)))):
                b[tuple(edges[j])]=0
            b=fill(b,q,rng)
            f=consider(b,'sat')
            temp=0.01+0.4*(1-(step%100)/100)**2
            if f is not None and (cur is None or f[phase]-cur[phase]<=-temp*math.log(1-rng.random())):
                a,cur=b,f

    leaves=starts+pool+[interval(q+2),interval(q+1)]
    for kind in ('interval','other'):
        for phase in range(3):
            for step in range(budget//3):
                if step%30==0:
                    if kind=='interval':
                        k=rng.randint(1,5)
                        base=interval(q*k+1+rng.choice([0,0,1,2]),k)
                    else:
                        base=rng.choice(pool or [starts[-1]])
                    blocks=[one]*len(base)
                    cur=None
                new=blocks[:]
                j=rng.randrange(len(base))
                new[j]=rng.choice(leaves) if len(new[j])==1 or rng.random()<0.67 else one
                if sum(map(len,new))>82 or all(len(x)==1 for x in new):
                    continue
                f=consider(lex(base,new),kind)
                if f is not None and (cur is None or f[phase]-cur[phase]<=-0.1*math.log(1-rng.random())):
                    cur,blocks=f,new
    assert all(counts[k] for k in ('sat','interval','other')),counts
    print('Search proposals retained',q,dict(counts))
    for (kind,j),(_,a) in sorted(records.items()):
        g=Graph('record',q,a)
        assert g.free and min(g.p+g.r)>0
        if kind in ('sat','module'):
            assert saturated(a,q) and prime(a)==(kind=='sat')
        vals=scalar(g)
        assert min(vals[:3])>=0
        print('PROVED record',q,kind,j,g.n,'ratio',fmt(vals[j]/(sum(g.p)-1)))
        if DETAIL:
            print('masks',encode(a))




def h_exact_face(rows,rhs,x):
    """Rebuild a proposed basic point by sparse rational elimination."""
    nz=[v>1e-10 for v in x]
    piv={}
    ret=[Q(0)]*len(x)
    for row,b in sorted(zip(rows,rhs),key=lambda pair:len(pair[0])):
        if abs(sum(float(v)*x[j] for j,v in row.items())-float(b))>1e-9:
            continue
        d={j:Q(v) for j,v in row.items() if nz[j]}
        b=Q(b)
        while d:
            j=min(d)
            if j not in piv:
                a=d.pop(j)
                piv[j]=({k:v/a for k,v in d.items()},b/a)
                break
            r,t=piv[j]
            a=d.pop(j)
            b-=a*t
            for k,v in r.items():
                d[k]=d.get(k,0)-a*v
                if not d[k]:
                    del d[k]
        else:
            assert not b
    assert len(piv)==sum(nz)
    for j in sorted(piv,reverse=True):
        row,b=piv[j]
        ret[j]=b-sum(v*ret[k] for k,v in row.items())
    assert min(ret)>=0
    return ret


def coalescence(g):
    """Turn 11 (26). Recover both optima and check the original unscaled programs."""
    from scipy.sparse import csr_matrix
    assert g.q==3
    E,n,p=g.E,g.n,g.p
    m=len(E)
    idx={e:i for i,e in enumerate(E)}
    T=[(i,j,k) for i,j in E for k in g.O[j] if g.A[i,k]]
    # x_e=l_e-1, s_ijk >= signed defect, z_i >= each row cost with n*p.
    a=[{m+len(T)+i:1} for i,j in E]
    b=[0]*m+[1]*len(T)
    c=[0]*(m+len(T))+[n*v for v in p]
    for h,(i,j,k) in enumerate(T):
        a[idx[i,j]][m+h]=-n*p[k]
        a.append({idx[i,j]:-1,idx[j,k]:-1,idx[i,k]:1,m+h:1})
    at=[{} for _ in c]
    for i,row in enumerate(a):
        for j,v in row.items():
            at[j][i]=v
    ri,ci,vals=zip(*[(i,j,float(v)) for i,row in enumerate(a) for j,v in row.items()])
    A=csr_matrix((vals,(ri,ci)),shape=(len(a),len(c)))
    fit=linprog(np.array(c,float),A_ub=-A,b_ub=-np.array(b,float),method='highs-ds',
                options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    assert fit.success
    x=h_exact_face(a,b,fit.x)
    y=h_exact_face(at,c,-fit.ineqlin.marginals)
    assert all(sum(v*x[j] for j,v in row.items())>=u for row,u in zip(a,b))
    assert all(sum(v*y[j] for j,v in row.items())<=u for row,u in zip(at,c))
    ell={e:1+x[j] for j,e in enumerate(E)}
    arc={e:y[j]/n for j,e in enumerate(E)}
    triple=[v/n**2 for v in y[m:]]
    for i,O in enumerate(g.O):
        # The epigraph z_i is nonnegative, so the solver may leave unused row budget.
        arc[i,O[0]]+=p[i]-sum(arc[i,j] for j in O)
        assert sum(arc[i,j] for j in O)==p[i]
    assert min(ell.values())>=1 and min(arc.values())>=0
    boundary=defaultdict(Q)
    cost=defaultdict(Q)
    overlap=defaultdict(Q)
    for (i,j,k),v in zip(T,triple):
        assert 0<=v<=p[k]*arc[i,j]
        boundary[i,j]+=v
        boundary[j,k]+=v
        boundary[i,k]-=v
        cost[i,j]+=p[k]*max(0,ell[i,j]+ell[j,k]-ell[i,k])
        overlap[i,j]+=p[k]
    assert all(boundary[e]>=0 for e in E)
    H=sum(p[i]*max(cost[i,j] for j in O) for i,O in enumerate(g.O))
    U=sum(p[i]*min(overlap[i,j] for j in O) for i,O in enumerate(g.O))
    assert U<=H==sum(triple)==dot(c,x)/n**2==dot(b,y)/n**2
    P=sum(p)
    threshold=Q(4,13)*P*(1-P)
    if g.name in ('C8(1..3)','C29(1..10)'):
        assert H==U==0<threshold
    if g.name=='C7[C4^7]':
        assert H==Q(2,7) and U==Q(1,28)
    if g.name=='Marked13':
        assert H==Q(125,1859) and U==Q(3,169)
    values=(H,U,3*P*(P-1),threshold)
    print('PROVED H, min U, net, threshold',g.name,*values,'floors9',*[v*10**9//1 for v in values])
    if DETAIL:
        print('ell in arc order',*[ell[e] for e in E])
        print('dual y in arc order',*[arc[e] for e in E])
        print('dual t in transitive path order',*triple)
    return values


def encode(a):
    return tuple(sum(1<<int(j) for j in np.flatnonzero(row)) for row in a)



def layers():
    """9578 layers. Exact symbolic recurrences and certified rational enclosures.
    No graph expansion. All unnormalized quantities use the crown seed score 1.
    """
    import sympy as sp
    N,m=3578,6000
    t,d,u=sp.symbols('t d u')
    v=[sp.Rational(a,2107) for a in (1,-27,729,-720,477,-237,78)]
    c=t+(1-v[0])*d-v[2]*u
    x=[sp.expand(c+v[j-2]*d+v[j]*u) for j in range(7)]
    y=x[:]
    y[0]-=u
    y[2]-=d
    assert all(sp.expand(y[j]+3*x[(j+1)%7]+3*x[(j+2)%7]-7*c)==0 for j in range(7))
    D=[sp.expand(y[j]-y[(j+2)%7]+3*(x[j]-y[j])) for j in range(7)]
    # In block 2 this temporary formula uses only its mean inner deviation.
    F=[sp.expand(y[j]*D[j]+sum(3*x[(j+a)%7]*D[(j+a)%7] for a in (1,2)))
       for j in range(7)]
    Phi=sp.expand(((x[4]-t)**2+(x[3]-t)**2+(x[4]-x[3])**2)/2)
    assert sp.expand(F[2]-3*t*d-Phi)==0
    assert sp.expand(90601*(F[3]-F[4])+4536*d*d-1890*d*u-14364*u*u)==0
    slope=(6*d+3*u,6*d,3*d,3*u,3*u,3*d+6*u,3*d+6*u)
    # Absolute coefficient majorants on |d|,|u|<=1/100.
    def major(f):
        return sum(abs(Q(coeff))*Q(1,100)**sum(powers)
                   for powers,coeff in sp.Poly(f,d,u).terms())
    for j in range(7):
        assert major(x[j]-t)<1 and major(F[j]-t*slope[j])<1
    assert major(7*(c-t))<1 and major(Phi)<1

    # The C4 step and its contributions to G=M^2 D.
    X1,X2,X3=[t+sp.Rational(a,20)*d for a in (27,18,21)]
    tp,dp=4*t+81*d/20,d/4
    F1,F2,F3=[sp.expand(z) for z in (
        (9*X1-9*X2)*d/20,(-3*X2+63*X3)*d/20,
        21*X3*d/20+3*(t+d)*(3*d-27*d/20))]
    C=sp.Rational(243,125)
    inc=C*(d*d-dp*dp)
    assert sp.expand(inc-(-27*t+27*X1)*d/20)==0
    assert sp.expand(F1+C*dp*dp-81*d*d/250)==0
    assert sp.expand(F2-3*t*d)==sp.Rational(1269,400)*d*d
    assert sp.expand(F3-6*t*d).coeff(d,2)>0
    assert sp.expand(t*inc+3*X1*F1-(729*t+243*X1)*d*d/400)==0
    assert sp.expand(tp+27*dp/25-4*(t+27*d/25))==0
    assert sp.expand(X1-(tp-t)/3)==0

    # Rounding prefix plus the geometric remainder certifies T / 7^(N-1).
    seed=Graph(*next(a for a in cases() if a[0]=='base10[1<-S5]'))
    T,d0=Q(1),sum(seed.p)-1
    assert d0==Q(838644,5992373)
    seed_D=[z-1 for z in seed.z]
    assert max(map(abs,seed_D))<1
    assert sum(int(seed.B[6,i])*seed.p[i]*seed_D[i] for i in range(seed.n))==Q(
        -38292804145698,897713354278225)
    v=list(map(Q,v))
    a,b=1-v[0]+v[5],1-v[0]+v[2]
    for _ in range(65):
        top=500*(T+a*d0)-b
        W=1+3*((top-1)//3)
        U=(T+a*d0)/(W+b)
        assert W<=top<W+3 and Q(1,500)<=U<Q(1,500)+Q(13,10**6)/T
        T,d0=7*(T+(1-v[0])*d0-v[2]*U),(d0+U)/7
    rho=T/7**65
    rho_err=Q(7,6*7**65)
    assert (1-v[0])*Q(14,100)+v[2]*Q(4,1000)<1
    assert 1<rho-rho_err<rho+rho_err<2

    # Turn 3 (37): at j>=200, u is 1/500 plus <1e-80.
    # After another 100 contractions d is within 1e-70 of 1/3000.
    assert N-31>=300 and 6**200>10**80
    assert Q(1,7**100)+Q(1,6*10**80)<Q(1,10**70)
    eps=Q(1,10**60)
    D0,U0=Q(1,3000),Q(1,500)
    assert Q(10,10**70)+Q(1,10**80)<eps
    slopes=[Q(f.subs({d:sp.Rational(1,3000),u:sp.Rational(1,500)})) for f in slope]
    # For all the last 31 transitions, with incoming height T,
    # |x_j/T-1|, |7c/T-7|, |F_j/T-slopes[j]| and Phi/T are < eps.
    lo=[z-eps for z in slopes]
    hi=[z+eps for z in slopes]
    assert U0-eps>D0+eps and hi[1]<lo[4] and hi[4]<min(lo[j] for j in (0,5,6))
    # F_3>F_4 by their polynomial difference and u>d>0.
    # Freeze eight levels before the last input T, where |D|<900.
    assert max(Q(900,6**8),max(hi)/6)+10*eps<lo[4]
    assert hi[4]+eps<3*(7-eps)*(D0-eps)
    # Weight taken at the last 7-block 4, in units of T.
    slo,shi=Q(1,3)-3*eps,Q(1,3)+3*eps
    assert 0<slo<shi<1-eps
    # With B=t0+27*d0/25, Z=B d0^2 L_1 and W=d0^3 L_3,
    # L_r=sum_{j<m}4^{-rj}, we have Z/T<16/10^6 and W/T<2/10^9.
    Z,W=Q(16,10**6),Q(2,10**9)
    assert (8+Q(27,25000))*Q(4,3)<16
    assert Q(243,400)*4*Z<1
    assert Q(81,250)*(Z+Q(27,100)*W)+Q(8,3)*Q(243,125)*Q(1,10**6)<1

    # A(Rm) times t_m^3/T^2. Bound V_prev by 900^2(T+d).
    tail_lo=(3*(D0-eps)-900**2*eps*(1+eps)+(1-eps)*lo[1]+slo*lo[4])
    tail_hi=(3*(D0+eps)*(1+3*eps)*(1+eps)+eps*(1+eps)+
             (1+eps)*hi[1]+shi*hi[4]+eps)
    # Track G_a/t^2 via its fixed point and the last thirty contractions.
    h0=Q(3,4000)
    incr_lo=3*(1-eps)*(lo[3]+lo[4])
    incr_hi=3*(1+eps)*(hi[3]+hi[4])+eps
    err=max(abs((h0+incr_lo)/(7+eps)**2-h0),abs((h0+incr_hi)/(7-eps)**2-h0))
    old_err=Q(901,36**30)+Q(36,35)*err
    two_lo=(h0-old_err+incr_lo)/3
    two_hi=(h0+old_err+incr_hi+eps)/3
    for l,r,target in ((tail_lo,tail_hi,Q(1,200)),(two_lo,two_hi,Q(49,4000))):
        assert 0<target-Q(1,10**40)<l<r<target+Q(1,10**40)
    # t_m/(4^m T) differs from 7 by at most 2 eps.
    assert m>0 and Q(27,25)*Q(1,1000)<1
    dlo=(rho-rho_err)*(7-2*eps)**3
    dhi=(rho+rho_err)*(7+2*eps)**3
    print('PROVED layers, T / 7^3577',box((rho-rho_err,rho+rho_err),20))
    print('PROVED layers, multiply by 7^3577 * 4^18000:',
          'A(Rm)',box((tail_lo/dhi,tail_hi/dlo),20),
          'R^2m[6]',box((two_lo/dhi,two_hi/dlo),20))
    if DETAIL:
        print('scaled by t_m^3/T^2, tail',tail_lo,tail_hi,'R^2m[6]',two_lo,two_hi)



def form_data(g,bip):
    p,r,q,n=g.p,g.r,g.q,g.n
    h=q-2
    xi=[1-p[i]-q*sum(p[j] for j in g.I[i]) for i in range(n)]
    if bip:
        xs=[1-r[i]-q*sum(r[j] for j in g.O[i]) for i in range(n)]
        m=r+p
        b=[x*y for x,y in zip(m,xs+xi)]
        edges=[(i,n+j) for i,j in g.E+[(i,i) for i in range(n)]]
        c=[h*r[i]*int(g.B[i,j-n])*p[j-n] for i,j in edges]
    else:
        m=p
        b=[x*y*q/2 for x,y in zip(m,xi)]
        edges=g.E
        c=[h*q*p[i]*p[j]/2 for i,j in edges]
    assert not sum(b) and min(c)>0
    return m,b,edges,c


def propose_flow(m,b,edges,c):
    """Interior Newton proposals in cycle coordinates. Only exact certificates count."""
    n=len(m)
    M=np.array(m,float)
    D=np.zeros((n,len(edges)))
    for e,(i,j) in enumerate(edges):
        D[i,e],D[j,e]=1,-1
    K=np.sqrt(2*np.array(c,float))
    Z=D[:-1]*K
    N=null_space(Z)
    assert N.shape[1]==len(edges)+1-n
    A=abs(D)/M[:,None]
    x=np.linalg.lstsq(Z,np.array(b[:-1],float),rcond=None)[0]
    scale=np.sqrt(max(A@(x*x)))
    x/=scale
    t=2.
    alpha=np.ones(n)/n
    for it in range(150):
        slack=t-A@(x*x)
        mu=max(1.e-13/n,alpha@slack/(n*6))
        J=np.column_stack([(2*A*x)@N,-np.ones(n)])
        H=J.T@((alpha/slack)[:,None]*J)
        H[:-1,:-1]+=N.T@((2*alpha@A)[:,None]*N)
        rhs=-J.T@(mu/slack)
        rhs[-1]-=1
        step=np.linalg.solve(H,rhs)
        dx=N@step[:-1]
        da=mu/slack-alpha+(alpha/slack)*(J@step)
        f=1.
        while f>1.e-12:
            new=x+f*dx
            sn=t+f*step[-1]-A@(new*new)
            if min(sn-.001*slack)>0 and min(alpha+f*da-.001*alpha)>0:
                break
            f*=.65
        if f<=1.e-12:
            break
        x,t,alpha=new,t+f*step[-1],alpha+f*da
        if alpha@sn<1.e-11:
            break
    y=x*K*scale
    alpha/=sum(alpha)
    lam=alpha/M
    w=(abs(D.T)@lam)/np.array(c,float)
    pot=np.linalg.lstsq(D[:-1].T/np.sqrt(w[:,None]),np.sqrt(w)*y,rcond=None)[0]
    return y,alpha,np.r_[pot,0.]


def repair(n,b,edges,approx):
    """Round off-tree edges, then solve divergence exactly by leaf elimination."""
    adj=[[] for _ in b]
    for e,(i,j) in enumerate(edges):
        adj[i].append((j,e,1))
        adj[j].append((i,e,-1))
    order=[0]
    parent={0:None}
    for i in order:
        for j,e,s in adj[i]:
            if j not in parent:
                parent[j]=i,e,-s
                order.append(j)
    assert len(order)==n
    y=[Q(round(float(x)*10**19),10**19) for x in approx]
    for i in reversed(order[1:]):
        _,e,s=parent[i]
        y[e]+=s*(b[i]-sum(w*y[k] for _,k,w in adj[i]))
    assert all(sum(w*y[k] for _,k,w in adj[i])==b[i] for i in order)
    return y


def local_certificate(m,b,E,c,Y):
    # A single sharp vertex fixes all its incident residuals by Cauchy.
    deg=[sum(w for e,w in zip(E,c) if i in e) for i in range(len(b))]
    lower=[a*a/(2*z*h) for a,z,h in zip(b,m,deg)]
    bound=max(lower)
    fixed={i for i,x in enumerate(lower) if x==bound}
    y=[None]*len(E)
    rhs=b[:]
    adj=[[] for _ in m]
    for k,((i,j),w) in enumerate(zip(E,c)):
        if i in fixed or j in fixed:
            y[k]=w*b[i]/deg[i] if i in fixed else -w*b[j]/deg[j]
            if j in fixed and y[k]!=-w*b[j]/deg[j]:
                return None
            rhs[i]-=y[k]
            rhs[j]+=y[k]
        else:
            adj[i].append((j,k,1))
            adj[j].append((i,k,-1))
            y[k]=Q(round(Y[k]*1.e16),10**16)
    seen=set()
    for i in range(len(b)):
        if i in seen:
            continue
        order=[i]
        seen.add(i)
        par={}
        for v in order:
            for j,k,s in adj[v]:
                if j not in seen:
                    seen.add(j)
                    order.append(j)
                    par[j]=(k,-s)
        if sum(rhs[j] for j in order):
            return None
        for j in reversed(order[1:]):
            k,s=par[j]
            y[k]+=s*(rhs[j]-sum(sign*y[t] for _,t,sign in adj[j]))
    costs=[Q(0)]*len(b)
    check=[Q(0)]*len(b)
    for (i,j),w,v in zip(E,c,y):
        costs[i]+=v*v/(2*w)
        costs[j]+=v*v/(2*w)
        check[i]+=v
        check[j]-=v
    assert check==b
    if max(x/z for x,z in zip(costs,m))==bound:
        if DETAIL:
            print('exact local optimum',bound,'active',sorted(fixed),'residual',*y)
        return bound
    return None


def quadratic(g,bip):
    m,b,edges,c=form_data(g,bip)
    if not any(b):
        return Q(0),Q(0)
    apr,al,po=propose_flow(m,b,edges,c)
    direct=local_certificate(m,b,edges,c,apr)
    if direct is not None:
        return direct,direct
    y=repair(len(m),b,edges,apr)
    losses=[Q(0)]*len(m)
    for (i,j),v,t in zip(edges,y,c):
        losses[i]+=v*v/(2*t)
        losses[j]+=v*v/(2*t)
    hi=max(x/z for x,z in zip(losses,m))
    weights=[max(1,round(float(x)*10**18)) for x in al]
    lam=[Q(x,sum(weights))/z for x,z in zip(weights,m)]
    phi=[Q(round(float(x)*10**18),10**18) for x in po]
    assert dot(lam,m)==1 and min(lam)>0
    penalty=sum(t*(phi[i]-phi[j])**2/(2*(lam[i]+lam[j])) for (i,j),t in zip(edges,c))
    lo=dot(b,phi)-penalty
    if DETAIL:
        print('quadratic witness',g.name,bip,'residual',*y)
        print('dual lambda',*lam,'potential',*phi)
    assert lo<=hi
    zl,zh=algebraic_certificate(m,b,edges,c,apr,al,po)
    assert max(lo,zl)<=min(hi,zh)
    return max(lo,zl),min(hi,zh)


def alternate_proposal(m,b,edges,c,fixed):
    """Keep the divergence and use exact edge costs, or free it and keep quadratic costs."""
    n=len(m)
    M=np.array(m,float)
    C=np.array(c,float)
    D=np.zeros((n,len(edges)))
    for e,(i,j) in enumerate(edges):
        D[i,e],D[j,e]=1,-1
    K=np.sqrt(2*C)
    Z=D[:-1]*K
    N=null_space(Z) if fixed else np.eye(len(c))
    x=np.linalg.lstsq(Z,np.array(b[:-1],float),rcond=None)[0]
    scale=np.sqrt(max((abs(D)@(x*x))/M))
    x/=scale
    t=2.
    alpha=np.ones(n)/n
    def data(v):
        y=K*v*scale
        if fixed:
            u=np.hypot(y,C)
            cost=y*y/(u+C)
            grad=abs(D)*(y/u)
            diag=C*C/u**3
            val=abs(D)@cost
        else:
            val=abs(D)@(y*y/(2*C))+D@y-np.array(b,float)
            grad=abs(D)*(y/C)+D
            diag=1/C
        return val/M/scale**2,grad*K/M[:,None]/scale,diag*K**2
    for it in range(150):
        val,grad,diag=data(x)
        slack=t-val
        mu=max(1.e-11/n,alpha@slack/(n*6))
        J=np.column_stack([grad@N,-np.ones(n)])
        H=J.T@((alpha/slack)[:,None]*J)
        H[:-1,:-1]+=N.T@((((alpha/M)@abs(D))*diag)[:,None]*N)
        rhs=-J.T@(mu/slack)
        rhs[-1]-=1
        step=np.linalg.solve(H,rhs)
        dx=N@step[:-1]
        da=mu/slack-alpha+(alpha/slack)*(J@step)
        f=1.
        while f>1.e-12:
            new=x+f*dx
            sn=t+f*step[-1]-data(new)[0]
            if min(sn-.001*slack)>0 and min(alpha+f*da-.001*alpha)>0:
                break
            f*=.65
        if f<=1.e-12:
            break
        x,t,alpha=new,t+f*step[-1],alpha+f*da
        if alpha@sn<1.e-9:
            break
    y=x*K*scale
    lam=alpha/M
    w=abs(D.T)@lam
    pot=np.linalg.lstsq(D[:-1].T,w*y/np.hypot(y,C),rcond=None)[0]
    return y,lam,np.r_[pot,0.]


def root_lower(x):
    assert x>=0
    return Q(math.isqrt(x.numerator*10**50//x.denominator),10**25)


def variant(g,bip,fixed):
    """Independent rational primal and dual decisions for the two intermediate problems."""
    m,b,E,c=form_data(g,bip)
    d=g.q*(sum(g.p)-1)
    Y,L,H=alternate_proposal(m,b,E,c,fixed)
    if fixed:
        y=repair(len(m),b,E,Y)
        loss=[Q(0)]*len(m)
    else:
        y=[Q(round(float(x)*10**18),10**18) for x in Y]
        loss=[-x for x in b]
    for (i,j),t,v in zip(E,c,y):
        if fixed:
            cost=root_lower(t*t+v*v)+Q(1,10**25)-t
            loss[i]+=cost
            loss[j]+=cost
        else:
            loss[i]+=v+v*v/(2*t)
            loss[j]+=-v+v*v/(2*t)
    hi=max(x/w for x,w in zip(loss,m))
    if hi<=d:
        if DETAIL:
            print('variant pass fixed=',fixed,'flow',*y)
        return True
    l=[Q(round(float(v)*10**14)+10**7,10**14) for v in L]
    assert min(l)>0
    if fixed:
        pot=[Q(round(float(v)*10**14),10**14) for v in H]
        lo=dot(b,pot)
        for (i,j),t in zip(E,c):
            w=l[i]+l[j]
            lo-=t*(w-root_lower(w*w-(pot[i]-pot[j])**2))
    else:
        pot=[]
        lo=-dot(b,l)-sum(t*(l[i]-l[j])**2/(2*(l[i]+l[j])) for (i,j),t in zip(E,c))
    assert lo>d*dot(m,l),(g.name,bip,fixed)
    if DETAIL:
        print('variant fail fixed=',fixed,'prices',*l,'potential',*pot)
    return False


def form_tests(g,bip):
    from dag_turn11_trackB_lab import ground_sign
    m,b,E,c=form_data(g,bip)
    n=len(m)
    L=[[Q(0)]*n for _ in m]
    for (i,j),t in zip(E,c):
        L[i][i]+=t
        L[j][j]+=t
        L[i][j]-=t
        L[j][i]-=t
    d=g.q*(sum(g.p)-1)
    val,_=ground_sign(L,b,m,d)
    assert val>=0
    lo,hi=quadratic(g,bip)
    if d==0 or not any(b):
        assert lo==hi==0
        return (1,1,1,1)
    assert 0<lo<=hi and (hi-lo)*10**18<d
    assert (lo/d)*10**6//1==(hi/d)*10**6//1
    assert hi<=d or lo>d
    passes=hi<=d
    fix=passes or variant(g,bip,True)
    free=passes or variant(g,bip,False)
    print('PROVED quadratic/delta',g.name,'L' if bip else 'A2',box((lo/d,hi/d)), 'exact' if lo==hi else 'enclosed',
          'fixed quad, fixed sqrt, free quad',passes,fix,free)
    return tuple(map(int,(passes,fix,free,True)))


def type_matrix(q):
    if q==3:
        a=masks((48,5,128,70,544,524,19,337,75,270))
        D=133*np.eye(10,dtype=int)+396*a
        for i,j,v in [(1,1,4),(3,1,219),(4,5,378),(6,1,117),
                      (8,0,3),(8,3,333),(8,6,255),(9,1,174)]:
            D[i,j]=v
        return 133,D
    return 393,np.array([[5,0,0,0,1568,1568,0,0,0,0,0],[1568,5,0,0,0,0,0,0,0,0,0],[0,0,393,0,0,0,0,1568,0,0,0],[0,1552,388,245,0,0,0,1568,0,0,0],[0,0,0,0,393,1564,0,0,0,1252,1568],[0,0,1384,0,0,393,0,0,0,1564,0],[444,4,0,0,1568,0,393,0,0,0,0],[0,1164,0,0,0,0,1568,393,0,0,0],[0,784,388,396,0,0,0,1568,393,0,0],[0,0,1568,1568,0,0,0,0,1568,393,0],[0,0,656,92,0,1568,0,0,1568,712,393]],dtype=int)


def type_checks(q):
    N,D=type_matrix(q)
    n=len(D)
    a=(D>0).astype(int)-np.eye(n,dtype=int)
    I=np.eye(n,dtype=int)
    assert N%q==1 and ((D-I)%q==0).all()
    k=(D.diagonal()-1)//q
    assert min(k)>=1 and max(k)*q<N
    assert all(0<D[i,j]//q<N for i,j in zip(*np.where(a)))
    assert np.linalg.matrix_power((a+I).astype(object),n-1).min()>0
    assert all(not np.linalg.matrix_power(a.astype(object),s).trace() for s in range(1,q+1))
    p=solve(D.tolist(),[N]*n)
    r=solve(D.T.tolist(),[N]*n)
    P=sum(p)
    assert P==sum(r)>1 and min(p+r)>0
    M=D.astype(object)/Q(N)
    assert np.array_equal(M@p,np.ones(n)) and np.array_equal(M.T@r,np.ones(n))
    R=M*p
    m=P-1+(1-M.T@p)/q
    e=R@m
    left=Q(1)
    w=[Q(0)]*n
    for i in sorted(range(n),key=e.__getitem__):
        w[i]=min(q*p[i],left)
        left-=w[i]
        if left==0:
            price=e[i]
            break
    assert sum(w)==1
    tail=dot(w,e)
    assert tail==price-q*sum(x*max(0,price-y) for x,y in zip(p,e))
    v=R@e
    z=R@v
    root=8 if q==3 else 1
    assert tail<=min(v)==v[root]<0<min(z)
    assert [i for i,x in enumerate(w) if x]==([1,7] if q==3 else [0])
    assert q!=3 or w[1]==q*p[1]
    print('BARRIER / KILLED prime',q,N*n,'P',P,'min(p,r)',fmt(min(p+r)),
          'tail, two, three',*(fmt(t,12) for t in (tail,min(v),min(z))))
    print('type masks',encode(a),'tail active',[(i,fmt(t)) for i,t in enumerate(w) if t])
    if DETAIL:
        print('type exact',D.tolist(),p,r,'tail',tail,w,price,'two',v,'three',z)
    return a


def split_witness(q,digits=22):
    """Paired type construction. The new type is last. Its distances label the transport."""
    n=q+1
    s=Q(1,q)
    a=Q(1,1000)
    J=np.eye(n,dtype=int)+q*interval(n)
    h=np.array(solve(J.tolist(),[-q*int(i==q-1) for i in range(n)]),object)
    w=list(Q(q,q+1)+a*h)+[a]
    K=np.full((n+1,n+1),Q(0),dtype=object)
    K[:n,:n]=J.astype(object)*s
    K[q-1,n]=1
    K[n,n]=s
    K[n,q]=1
    K[n,0]=(1-w[q]-s*a)/w[0]
    assert all(K@w==1) and 0<K[n,0]<1 and min(w)>0
    assert sum(w)==q+a/(q+1)
    u=np.eye(n,dtype=object)[:,q-1]
    v=K[n,:n].copy()
    v[0]=s  # outgoing row at the perturbation origin
    L=K[:n,:n]
    b=Q(1,q+1)
    f=b-L.T@h-v
    assert all(L@h==-u)
    derivative=L@f/(1+s)+b*u
    for t in range(1,q+1):
        if t>1:
            derivative=L@derivative/(1+s)
        target=b-(1-2*s)/(1+s)**t
        if t==q:
            target-=s**(q+1)/(1+s)**q
        assert derivative[q-t]==target<0
    eps,rho,eta,delta=Q(1,10**8),Q(1,10**7),Q(1,10**10),Q(1,1000)
    z=np.array([(1+rho)*x for x in w],object)
    G=np.full_like(K,Q(0))
    G[n,n]=delta
    Y=K+eta*np.eye(n+1,dtype=object)
    Y=Y*((1-eps*G.sum(axis=1))/(Y@z))[:,None]
    M=1-eps*Y.sum(axis=0)
    # Regular vertices indexed by distance 1..n to the extra type.
    order=[q-j for j in range(1,q+1)]+[q]
    D=np.full_like(Y,Q(0))
    for i,x in enumerate(order,1):
        for j,y in enumerate(order,1):
            if (i+j)%n in (0,1):
                D[x,y]=(1+s)/2
    for i in order[-2:]:
        D[n,i]=D[i,n]=M[n]/sum(z[j] for j in order[-2:])
    # Alter a symmetric array of transported masses along a tree and its root loop.
    root=order[-1]
    bfs=[root]
    tree={root:None}
    for i in bfs:
        for j in order:
            if D[i,j] and j not in tree:
                bfs.append(j)
                tree[j]=i
    assert len(bfs)==n and D[root,root]>0
    for i in reversed(bfs[1:]):
        j=tree[i]
        D[i,j]+=(M[i]-dot(D[i],z))/z[j]
        D[j,i]=D[i,j]
    D[root,root]+=(M[root]-dot(D[root],z))/z[root]
    assert all(D@z==M)
    T=np.block([[Y,G],[D,Y.T]])
    wt=np.array(list(z)+[eps]*(n+1),object)
    rt=np.r_[wt[n+1:],wt[:n+1]]
    assert all(T@wt==1) and all(T.T@rt==1)
    assert min(T.flat)>=0 and max(T.flat)<1 and 0<min(T.diagonal())<=max(T.diagonal())<s
    # Exact integer realization. Use floor for off-diagonal and internal widths.
    N=1+q*10**digits
    C=[[1+q*((T[i,j]*q*N-1)//q) if i==j else q*(T[i,j]*N//1)
        for j in range(len(T))] for i in range(len(T))]
    C=[[int(t) for t in row] for row in C]
    B=np.array(C,dtype=object)
    assert (B>0).tolist()==(T>0).tolist()
    assert min(B.diagonal())>=q+1 and max(B.diagonal())<=N
    assert max(B.flat)<q*N
    support=(B>0).astype(int)-np.eye(len(B),dtype=int)
    assert all(not np.linalg.matrix_power(support.astype(object),k).trace() for k in range(1,q+1))
    assert np.linalg.matrix_power((B>0).astype(object),len(B)-1).min()>0
    p=solve(C,[N]*len(B))
    r=solve(B.T.tolist(),[N]*len(B))
    assert min(p+r)>0 and sum(p)==sum(r)>1
    R=B*p/Q(N)
    cost=sum(p)-1+(1-B.T@p/Q(N))/q
    values=[]
    for t in range(1,q+1):
        cost=R@cost
        assert cost[q-t]<0
        values.append(cost[q-t])
    print('BARRIER / KILLED paired prime',q,'N',N,'witness rows',*[fmt(v,12) for v in values])
    if DETAIL:
        print('integer matrix',C,'p',p,'r',r,'entries',values)


def near_tight(q,k,t,M):
    N=q*k+1
    s=2*q*t
    n=N*s*(M+1)
    E=(M+1)*(s-1)
    d=k*E+(M+1)*t
    T=1+q*d
    Delta=n-T
    assert Delta==q*(M+1)*(k+t)-1
    beta=Q(q*k*(s-1),T)
    alpha=Q(1+q*t,T)
    # Rows are heavy and light. Columns of the quotient count transitions by target class.
    R=np.array([[alpha+beta,1-alpha-beta],[beta,1-beta]],object)
    m=np.array([Q(Delta+M*t,T),Q(Delta-t,T)],object)
    assert Q(q*n*M,(M+1)*T)>1
    values=[]
    for power in range(4):
        lower=Q(Delta-t,T)+Q((M+1)*t,T)*beta*sum(alpha**j for j in range(power))
        assert 0<lower==m[1]<m[0] and m[0]-m[1]==Q((M+1)*t,T)*alpha**power
        values.append(lower)
        m=R@m
    if DETAIL:
        print('two-price',q,k,t,M,*values)
    return values


def derivative_range(q):
    # Exact numerators of g_t with common denominator q*(q+1)^t.
    z=[q]*(q+1)
    z[q-1]-=q*(q-2)
    z[q]+=q*(q-2)
    z[0]-=1
    for t in range(1,max(q,q*q//128)+1):
        assert min(z)<0
        if t<=q:
            assert z[q-t]==q*(q+1)**(t-1)-(q-2)*q**t-int(t==q)
        z=[v+q*w for v,w in zip(z,z[1:]+z[:1])]


def fiber(g,sigma):
    """All-q triangle expansion. sigma is a deterministic successor map."""
    from itertools import combinations
    p,q=g.p,g.q
    fibers=defaultdict(list)
    for i,j in enumerate(sigma):
        assert g.A[i,j]
        fibers[j].append(i)
    E=U=D=0
    for j,S in fibers.items():
        T=set()
        v=j
        for _ in range(q-2):
            T.update(g.O[v])
            v=sigma[v]
        assert not T.intersection(S)
        s=sum(p[i] for i in S)
        e={i:sum(p[k] for k in range(g.n) if g.F[i,k] and k not in T) for i in S}
        G={i:sum(p[k] for k in S if g.F[i,k]) for i in S}
        m={i:sum(p[k] for k in S if g.A[i,k]) for i in S}
        h={i:sum(p[k] for k in S if g.A[k,i]) for i in S}
        mu={i:sum(p[k] for k in T if g.A[i,k]) for i in S}
        price={i:p[i]+q*(m[i]+mu[i]) for i in S}
        Es=sum(p[i]*e[i] for i in S)
        Us=sum(p[i]*mu[i] for i in S)
        Ds=sum(p[i]*p[k] for i,k in combinations(S,2))
        Dg=sum(p[i]*G[i] for i in S)/2
        T0=pair=slack=trip=0
        for i in S:
            assert e[i]>=G[i]
            for k in S:
                if g.A[i,k]:
                    T0+=p[i]*p[k]*(p[i]-p[k]+q*(m[i]-m[k]))
                    pair+=(q-2)*p[i]*p[k]**2
                    r=q*(e[i]-G[i])-price[i]+price[k]
                    assert r>=0
                    slack+=p[i]*p[k]*r
                if i<k and g.F[i,k]:
                    pair+=(2*q-1)*p[i]*p[k]*(p[i]+p[k])
        for V in combinations(S,3):
            out=[sum(int(g.A[i,j]) for j in V) for i in V]
            inc=[sum(int(g.A[j,i]) for j in V) for i in V]
            gaps=3-sum(out)
            forks=out.count(2)
            paths=dot(out,inc)
            coeff=2*q*gaps-3+2*q*forks-q*paths
            assert coeff>=0
            trip+=coeff*math.prod(p[i] for i in V)
        assert 2*q*s*Dg+T0-s*Ds==pair+trip>=0
        remainder=q*sum(p[i]*((e[i]-G[i])*(s-m[i])+mu[i]*(s+m[i]-h[i])) for i in S)
        assert q*s*(Es+Us)-s*Ds==pair+trip+slack+remainder>=0
        E+=Es
        U+=Us
        D+=Ds
    assert q*(E+U)>=D
    if q==3:
        V=sum((p[j]-sum(p[i] for i in fibers[j]))**2 for j in range(g.n))/2
        P=sum(p)
        assert 6*U-3*P*(1-P)-V==3*(E+U)-D>=0
    return U


def test_fibers(g):
    rng=Random(8113)
    p=g.p
    best=[min(O,key=lambda j:sum(p[k] for k in g.O[j] if g.A[i,k]))
          for i,O in enumerate(g.O)]
    minimum=fiber(g,best)
    for _ in range(4):
        grade=[rng.random() for i in range(g.n)]
        fiber(g,[max(O,key=grade.__getitem__) for O in g.O])
    return minimum


def main():
    print('Turn 13. PROVED denotes exact finite checks. Search rankings are heuristic.')
    for q in (3,4):
        type_checks(q)
    for q in (4,5,6,7,10):
        split_witness(q)
    for q in (*range(4,51),128,192,257):
        derivative_range(q)
    print('PROVED power derivative range, integer checks at 50 cutoffs')
    layers()
    for q in (3,4,5,7,15,100):
        for k,t,M in ((1,2,2),(2,10,3),(17,3,199),(1000,1000,1000)):
            near_tight(q,k,t,M)
    print('PROVED two-price formulas, 24 parameter choices')
    hset={'Z31','Mirror14','Best14','Prime10','base10[1<-S5]','C1(C2(C))','C7[C4^7]',
          'C8(1..3)','C29(1..10)','Marked13'}
    totals=np.zeros((2,4),int)
    free=0
    for item in cases():
        g=Graph(*item)
        tail,two,three,price=scalar(g)
        print('PROVED scalar',g.name,'free',g.free,fmt(tail),fmt(two),fmt(three))
        assert (tail>=0)==g.free
        if g.free:
            assert price<=sum(g.p)-1
            free+=1
            u=test_fibers(g)
            for side in (0,1):
                totals[side]+=form_tests(g,side)
        if g.name in hset:
            _,v,_,_=coalescence(g)
            if g.free:
                assert v==u
            hset.remove(g.name)
    assert not hset and free==26
    assert totals.tolist()==[[17,20,24,26],[21,21,26,26]]
    print('PROVED fixed quadratic / fixed sqrt / free quadratic / free sqrt',totals.tolist())
    for q in (3,4):
        stress(q,3600)
    print('PROVED all exact certificate checks passed')



def active_system(m,b,E,c,al,phi):
    active=[i for i,x in enumerate(al) if x>1e-6]
    a=len(active)
    bins=[[i] for i in active]
    left=set(range(len(m)))-set(active)
    while left:
        z=[min(left)]
        left.remove(z[0])
        for v in z:
            for i,j in E:
                if i==v and j in left:left.remove(j);z.append(j)
                if j==v and i in left:left.remove(i);z.append(i)
        bins.append(z)
    k=len(bins)-1
    idx={v:i for i,s in enumerate(bins) for v in s}
    keep=[e for e,(i,j) in enumerate(E) if idx[i]!=idx[j]]
    D=np.zeros((k+1,len(keep)))
    for t,e in enumerate(keep):
        i,j=E[e]
        D[idx[i],t]=1;D[idx[j],t]=-1
    F=abs(D[:a])
    mu=np.array([m[j] for j in active],float)
    P=np.array([phi[s[0]] for s in bins])
    P=P[:-1]-P[-1]
    D=D[:-1]
    B=np.array([sum(b[v] for v in s) for s in bins[:-1]],float)
    lam=np.array(al)[active]/mu
    T=np.array(c,float)[keep]
    z=np.r_[P,lam,0.]
    def fun(z):
        x=z[:k];pr=z[k:-1];t=z[-1]
        r=F.T@pr
        u=D.T@x/r
        w=T/r
        f=np.r_[D@(T*u)-B,F@(T*u**2)/2-t*mu,pr@mu-1]
        H=np.zeros((a+k+1,a+k+1))
        H[:k,:k]=(D*w)@D.T
        H[:k,k:-1]=-(D*(w*u))@F.T
        H[k:-1,:k]=-H[:k,k:-1].T
        H[k:-1,k:-1]=-(F*(w*u**2))@F.T
        H[k:-1,-1]=-mu
        H[-1,k:-1]=mu
        return f,H
    return active,bins,keep,z,fun


def algebraic_certificate(m,b,E,c,Y,al,phi):
    """Exact root isolation by a rational contraction on the active KKT system."""
    active,bins,keep,z,fun=active_system(m,b,E,c,al,phi)
    a=len(active)
    k=len(bins)-1
    dim=len(z)
    index={v:i for i,S in enumerate(bins) for v in S}
    assert dim==k+a+1 and a<=k
    for _ in range(5):
        f,H=fun(z)
        z-=np.linalg.solve(H,f)
    def rounded(x,digits):
        return Q(round(x*10**digits),10**digits)
    B=[[rounded(float(x),25) for x in row] for row in np.linalg.inv(fun(z)[1])]
    z=[rounded(float(x),28) for x in z]
    rad=Q(1,10**22)
    def evaluate(z):
        f=[-sum(b[i] for i in S) for S in bins[:-1]]
        f+=[-z[-1]*m[i] for i in active]+[sum(z[k+j]*m[i] for j,i in enumerate(active))-1]
        H=[[Q(0)]*dim for _ in z]
        for j,i in enumerate(active):
            H[k+j][-1]=-m[i]
            H[-1][k+j]=m[i]
        pot=z[:k]+[Q(0)]
        price=z[k:-1]+[Q(0)]*(k+1-a)
        assert min(z[k:-1])>2*rad
        flow=[Q(round(float(y)*10**18),10**18) for y in Y]
        change=Q(0)
        flow_error=Q(0)
        for e in keep:
            i,j=map(index.__getitem__,E[e])
            r=price[i]+price[j]
            v=(pot[i]-pot[j])/r
            w=c[e]/r
            flow[e]=c[e]*v
            dv=2*rad*(1+abs(v))/(r-2*rad)
            flow_error+=c[e]*dv
            change+=(c[e]/(r-2*rad)-w)*(1+abs(v)+dv)**2+w*(2+2*abs(v)+dv)*dv
            cols=[(i,1),(j,-1)]
            for l,sg in cols:
                if l<k:
                    f[l]+=sg*c[e]*v
                if l<a:
                    f[k+l]+=c[e]*v*v/2
                for t,st in cols:
                    if l<k and t<k:
                        H[l][t]+=sg*st*w
                    if l<k and t<a:
                        H[l][k+t]-=sg*w*v
                    if l<a and t<k:
                        H[k+l][t]+=st*w*v
                    if l<a and t<a:
                        H[k+l][k+t]-=w*v*v
        return f,H,change,flow,flow_error
    for _ in range(3):
        f=evaluate(z)[0]
        z=[rounded(x-dot(row,f),42) for row,x in zip(B,z)]
    f,H,change,flow,err=evaluate(z)
    # Norm bounds are entirely rational. B is a fixed approximate inverse.
    assert max(abs(dot(row,f)) for row in B)<rad/2
    for i,row in enumerate(B):
        defect=sum(abs(int(i==j)-dot(row,col)) for j,col in enumerate(zip(*H)))
        assert defect+sum(map(abs,row))*dim*change<Q(1,2)
    # Extend the exact root through each inactive component by tree repair.
    # On every tree edge the error is bounded by the sum of boundary errors.
    adj=[[] for _ in m]
    for e,(i,j) in enumerate(E):
        adj[i].append((j,e,1))
        adj[j].append((i,e,-1))
    for S in bins[a:]:
        order=[S[0]]
        seen={S[0]}
        par={}
        for i in order:
            for j,e,s in adj[i]:
                if j in S and j not in seen:
                    seen.add(j)
                    order.append(j)
                    par[j]=e,-s
        assert seen==set(S)
        for i in reversed(order[1:]):
            e,s=par[i]
            flow[e]+=s*(b[i]-sum(sg*flow[t] for _,t,sg in adj[i]))
        for i in S:
            upper=sum((abs(flow[e])+2*err)**2/(2*c[e]) for _,e,_ in adj[i])
            assert upper<(z[-1]-rad)*m[i]
    if DETAIL:
        print('isolated KKT root, bins',bins,'radius',rad,'center',z)
        print('contraction matrix',B)
        print('inactive extension center',flow)
    return z[-1]-rad,z[-1]+rad


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Exact checks require assertions.')
    if DETAIL and hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(100000)
    main()

