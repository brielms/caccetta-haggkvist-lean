"""Turn 11. Exact rational checks. No files written. --certificates prints witnesses.

Floating point only proposes active faces, comparison vectors and routing prices.
Run without -O so that all exact certificate checks are enabled.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import lcm
import sys
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM
from scipy.optimize import minimize
from scipy.sparse import csr_matrix
from dag_turn9_datg_lab import Graph, cases, integral, solve, det, stationary, box, network

HARD = {'Best14','Prime10','Mirror14','Z31','base10[1<-S5]','C1(C2(C))','C7[C4^7]'}


def arcs(g):
    return [(i,j,k) for (i,k), mids in g.paths.items() if g.A[i,k] for j in mids]


def linear_face(a, b, target):
    """Exact point on a rational affine face. Use the proposal only on free coordinates."""
    if len(target)==0:
        return []
    rows = []
    for row,c in zip(a,b):
        t,w = integral(list(row)+[c])
        if any(w):
            rows.append(w)
    x = [Q(round(v*10**7),10**7) for v in target]
    if rows:
        m, d, pivots = DM.from_list(rows,sp.ZZ).rref_den()
        assert len(x) not in pivots
        free = set(range(len(x)))-set(pivots)
        for j,row in zip(pivots,m.to_list()):
            x[j] = (Q(int(row[-1]))-sum(int(row[k])*x[k] for k in free))/int(d)
    return x


def optimized_lengths(g,tri):
    """Minimize the p,p,p positive-part energy. Exact KKT verification is mandatory."""
    ids = {e:i for i,e in enumerate(g.E)}
    m = len(ids)
    rows = [(ids[i,j],ids[j,k],ids[i,k]) for i,j,k in tri]
    den,p = integral(g.p)
    W = [p[i]*p[j]*p[k] for i,j,k in tri]
    if g.name=='Z31':
        z = dict(zip([1,2,3,4,8,9,16,17],[1431,1496,1942,1800,1431,1495,1431,1559]))
        x = [Q(z[(j-i)%31],1431) for i,j in g.E]
    elif g.name=='C7[C4^7]':
        x = [Q(1+int((j//4-i//4)%7==2)) for i,j in g.E]
    elif g.name=='Best14':
        x = [Q(1)]*m
        for _ in range(m):
            for a,b,c in rows:
                x[c] = max(x[c],x[a]+x[b])
        assert all(x[c]>=x[a]+x[b] for a,b,c in rows)
    else:
        D = csr_matrix((np.tile([1,1,-1],len(rows)),np.ravel(rows),
                        np.arange(len(rows)+1)*3),shape=(len(rows),m))
        w = np.array(W,dtype=float)
        w /= w.mean()

        def fun(v):
            s = (D@v).clip(min=0)
            return s@(w*s), 2*(D.T@(w*s))

        fit = minimize(fun,np.ones(m),jac=True,method='L-BFGS-B',bounds=[(1,None)]*m,
                       options=dict(maxiter=10000,ftol=1e-15,gtol=1e-12,maxcor=80))
        floating = fit.x
        free = [k for k,v in enumerate(floating) if v>1.000001]
        pos = {k:i for i,k in enumerate(free)}
        n = len(free)
        H, rhs = [[0]*n for _ in free], [0]*n
        for (a,b,c),weight,v in zip(rows,W,D@floating):
            if v<=1e-6:
                continue
            part = [(pos[k],s) for k,s in [(a,1),(b,1),(c,-1)] if k in pos]
            fixed = 1-sum(s for _,s in part)
            for j,s in part:
                rhs[j] -= weight*s*fixed
                for k,t in part:
                    H[j][k] += weight*s*t
        exact = linear_face(H,rhs,floating[free])
        x = [Q(1)]*m
        for k,v in zip(free,exact):
            x[k] = v
    assert min(x)>=1
    dual = [Q(0)]*m
    energy = Q(0)
    for (a,b,c),weight in zip(rows,W):
        y = max(0,x[a]+x[b]-x[c])
        t = weight*y/den**3 if y else Q(0)
        dual[a] += t
        dual[b] += t
        dual[c] -= t
        energy += t*y
    assert min(dual)>=0 and all(v*(l-1)==0 for v,l in zip(dual,x)), (g.name,min(dual))
    assert sum(dual)==energy
    if '--certificates' in sys.argv:
        print('lengths in row order',*x)
        print('boundary in row order',*dual)
    return dict(zip(g.E,x)), energy, dict(zip(g.E,dual))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def stack(g,sigma):
    """General q stack identity, with predecessor correction on forbidden inputs."""
    p,q,P = g.p,g.q,sum(g.p)
    E=L=U=bad=D=var=0
    rows=[]
    for i in range(g.n):
        v=i
        blocks=[]
        for _ in range(q-1):
            blocks.append(set(g.O[v]))
            v=sigma[v]
        union=set.union(*blocks)
        avoid=set(g.I[i])|{i}
        missing=set(range(g.n))-union-avoid
        mass=lambda S:sum(p[k] for k in S)
        mu=mass(blocks[0]&set.union(*blocks[1:]))
        e=mass(missing)
        U+=p[i]*mu
        E+=p[i]*e
        L+=p[i]*(sum(mass(B) for B in blocks)-mass(union))
        bad+=p[i]*mass(union&avoid)
        rows.append((mu,e))
    b=p[:]
    for s in range(1,q-1):
        y=[Q(0)]*g.n
        for i,j in enumerate(sigma):
            y[j]+=b[i]
        b=y
        D+=(dot(b,b)-dot(p,p))/2
        var+=sum((x-y)**2 for x,y in zip(b,p))/2
        if s==1:
            D1=D
            V1=var
    assert q*(E-L-bad)-D+var==q*P*(P-1)
    assert L>=U and (not g.free or bad==0)
    if g.free:
        # Prefix inequality for the unconditional choice c=q/2.
        c=Q(q,2)
        gamma=2*q/(2*q+c)
        credit=sum(x*min(mu,e) for x,(mu,e) in zip(p,rows))
        for alpha in (Q(1,4),Q(2,3),Q(1)):
            assert q*E>=gamma*((c-alpha)*D1-q*c*U/alpha+q*credit)
        check_fibers(g,sigma,rows,E,D1)
    return E,L,D,var,U,bad


def check_fibers(g,sigma,rows,E,D1):
    q,p=g.q,g.p
    S=defaultdict(set)
    for i,j in enumerate(sigma):
        S[j].add(i)
    detail=dg=da=0
    for i,j in enumerate(sigma):
        mu,e=rows[i]
        W=S[j]
        Gi=sum(p[k] for k in W if g.F[i,k])
        Z=set(g.O[i])&W
        def price(k):
            return p[k]+q*(sum(p[a] for a in W if g.A[k,a])+rows[k][0])
        lower=q*Gi+price(i)-min(price(k) for k in Z|{i})
        assert q*e>=lower
        detail+=p[i]*lower
        dg+=p[i]*Gi/2
        da+=p[i]*sum(p[k] for k in Z)
    assert da+dg==D1 and E>=2*dg
    assert q*E>=detail


def ordered_bound(g,sigma,ell):
    p=g.p
    H=defaultdict(list)
    for i,j in enumerate(sigma):
        H[j].append(i)
    charged=0
    for j,S in H.items():
        S.sort(key=lambda i:(-ell[i,j],i))
        mu={i:sum(p[k] for k in g.O[i] if g.A[j,k]) for i in S}
        back={i:sum(p[k] for k in S[:a] if g.A[i,k]) for a,i in enumerate(S)}
        for a,i in enumerate(S):
            charged+=p[i]*p[j]*back[i]
            e=sum(p[k] for k in range(g.n) if g.F[i,k] and not g.A[j,k])
            gaps=sum(p[k] for k in S[:a] if g.F[i,k])
            forward=[k for k in S[a+1:] if g.A[i,k]]
            assert e>=gaps
            if forward:
                k=forward[-1]
                assert 3*(e-gaps)>=2*sum(p[u] for u in forward)+p[i]+3*(
                            mu[i]-back[k]-mu[k])
    return charged


def random_policy(g):
    # Independent row draws with the canonical jump probabilities, q=3.
    p=g.p
    b=[Q(0)]*g.n
    e=u=variance=0
    for i in range(g.n):
        v=0
        for j in g.O[i]:
            y=p[j]/g.o[i]
            b[j]+=p[i]*y
            v+=y*y
            u+=p[i]*y*sum(p[k] for k in g.O[j] if g.A[i,k])
            e+=p[i]*y*sum(p[k] for k in range(g.n) if g.F[i,k] and not g.A[j,k])
        variance+=p[i]**2*(1-v)
    D=(dot(b,b)-dot(p,p)+variance)/2
    norm=sum((x-y)**2 for x,y in zip(b,p))
    assert 3*(e-u)-D+(norm+variance)/2==3*sum(p)*(sum(p)-1)


def shortcuts(g):
    p=g.p
    if g.free:
        sigma=[min(O,key=lambda j: (sum(p[k] for k in g.O[j] if g.A[i,k]),j))
               for i,O in enumerate(g.O)]
        stack(g,sigma)
        if g.q==3:
            random_policy(g)
    if g.name not in HARD:
        return
    tri=arcs(g)
    ell,en,bound=optimized_lengths(g,tri)
    sigma=[max(O,key=lambda j:(ell[i,j],-j)) for i,O in enumerate(g.O)]
    E,L,D,V,U,_=stack(g,sigma)
    assert L==U and E-L==sum(p[i]*(g.gap[i]-g.o[j]) for i,j in enumerate(sigma))
    charged=sum(p[i]*p[j]*p[k]*ell[j,k]**2 for i,j,k in tri if j==sigma[i])
    assert charged+ordered_bound(g,sigma,ell)<=en
    occupation=[sum(bound[i,j] for j in g.O[i]) for i in range(g.n)]
    assert all(occupation[i]==sum(bound[j,i] for j in g.I[i]) for i in range(g.n))
    assert L<=sum(t/x for t,x in zip(occupation,p))
    assert 3*E>=2*D and 3*sum(p)*(sum(p)-1)==3*(E-L)-D+V
    if g.name=='C7[C4^7]':
        assert en==Q(1,49) and 3*L==Q(3,28) and 3*E==2*D
        assert all(t==Q(16,28**3)*int(i//4==j//4) for (i,j),t in bound.items())
    if g.name=='C1(C2(C))':
        assert 0<3*(E-L)-D+V<en
    if g.name=='Z31':
        assert all((j-i)%31==3 for i,j in enumerate(sigma))
        assert 3*L==Q(93,625) and 3*E-D+V==Q(651,625)
    weighted=sum(t/x for t,x in zip(occupation,p))
    print('table after M',*(a*10**9//1 for a in
          [en,3*L,3*E-D+V,3*E-2*D,3*(E-L)-D+V,weighted]))
    print('Hodge',box((en,en)), 'selected',box((charged,charged)), 'sigma',*sigma)
    print('stack: 3L, surplus, 3E-2D, net, net-energy',3*L,3*E-D+V,3*E-2*D,
          3*(E-L)-D+V,box((3*(E-L)-D+V-en,)*2))


def sign(x):
    return (x>0)-(x<0)


def inv_int(a):
    mat,t=DM.from_list(a.tolist(),sp.ZZ).inv_den()
    return np.array([[Q(int(x),int(t)) for x in row] for row in mat.to_list()],dtype=object)


def cycles(g,c):
    """Return a potential or a strictly negative cycle in forward order."""
    d=[Q(0)]*g.n
    prev=[None]*g.n
    for _ in d:
        v=None
        for i,j in g.E:
            if d[i]+c[i]<d[j]:
                prev[j]=i
                d[j]=d[i]+c[i]
                v=j
        if v is None:
            assert all(c[i]+d[i]-d[j]>=0 for i,j in g.E)
            return [],d
    for _ in d:
        v=prev[v]
    C=[v]
    while prev[C[-1]]!=v:
        C.append(prev[C[-1]])
    C=C[::-1]
    assert all(g.A[i,j] for i,j in zip(C,C[1:]+C[:1])) and sum(c[i] for i in C)<0
    return C,[]


def tree_test(g,pi,M):
    p,q,n=g.p,g.q,g.n
    m=[u-(q-2)*v for u,v in zip(g.gap,g.o)]
    scale,_=integral(g.o+p+m)
    L=[[int(scale*((g.o[i] if i==j else 0)-int(g.A[i,j])*p[j]))
        for j in range(n)] for i in range(n)]
    tau=det([[x+1 for x in row] for row in L])
    assert tau>0
    assert det([[x+int(scale*m[i]) for x in row] for i,row in enumerate(L)])==tau*scale*M
    minor=det([row[1:] for row in L[1:]])
    assert n*minor==tau*pi[0]
    initial=c=[u/v for u,v in zip(m,g.o)]
    if g.name=='nested':
        assert all(g.A[i,j] for i,j in [(19,20),(20,21),(21,22),(22,19)])
        assert sum(c[i] for i in range(19,23))==-Q(164,65233)
    acc=[0]*n
    for t in range(1,10):
        acc=[a+b for a,b in zip(acc,c)]
        assert sum(pi[i]*g.o[i]*acc[i] for i in range(n))==t*M
        C,pot=cycles(g,acc)
        if t==1 and C:
            print('negative cycle',C,'sum',sum(initial[i] for i in C))
        if not C:
            if '--certificates' in sys.argv:
                print('cycle potential',t,*pot)
            return t
        if M<0:
            return None
        c=[sum(p[j]*c[j] for j in g.O[i])/g.o[i] for i in range(n)]
    return None


def inverse_test(g,pi,M,inv):
    n,q,p,r=g.n,g.q,np.array(g.p,object),np.array(g.r,object)
    v=np.array(pi,object)
    P=sum(p)
    eps=1-P
    R=g.B.astype(object)*p
    Y=eps*inv/p[:,None]+r
    I=np.eye(n,dtype=object)
    assert all(Y.sum(axis=1)==1) and all((R@Y==eps*I+r).flat) and all((Y@R==eps*I+p).flat)
    assert all(p@Y==r) and all(r@R==p) and all(v@Y==eps*v+r)
    assert all(v@R==v)
    T=p[:,None]*Y
    A=g.A.astype(object)
    assert np.array_equal(q*q*A@T@A,1-p[:,None]-r+T+eps*(q*A-I))
    W=R
    for s in range(1,q):
        if g.free:
            assert not (W*A.T).any()
            assert not (((W@Y)-r)*A.T).any()
        W=W@R
    # Conditional chi-squared residuals, algebraically valid for signed entries.
    a=v/p
    b=v/r
    chi_p=P*dot(v,a)-1
    chi_r=P*dot(v,b)-1
    assert chi_r-chi_p==P*sum(r[i]*R[i,j]*(b[i]-a[j])**2
                               for i,j in g.E+[(k,k) for k in range(n)])>=0
    assert chi_p-eps**2*chi_r==P*sum(p[i]*Y[i,j]*(a[i]-1-eps*b[j])**2
                                     for i,j in product(range(n),repeat=2))
    if Y.min()>=0:
        assert chi_p>=eps**2*chi_r
    b=g.B.T.astype(object)@p-1
    loss=P-1-M
    assert dot(v,b)==q*loss
    assert 2*q*loss>=sum(pi[i]*b[i]**2/max(1-p[i],1-p[i]+b[i]) for i in range(n))
    # Rational coordinates for the two resolvent identities.
    u=p/P
    assert all((v-u)@(I-R)==u*b) and all((r/P-u)@R==-u*b)
    if P==1 and len(set(p))==1:
        d=len(g.O[0])
        c=[len(J)-d for J in g.I]
        x=v-u
        assert M==-dot(v,c)/n
        assert 2*dot(x,c)==n*(sum((x[i]-x[j])**2 for i,j in g.E)-dot(c,x*x))
        assert all((r-v)@R==u-v)
    return Y


def tensor_test(g,pi,M):
    n,q,p,o=g.n,g.q,g.p,g.o
    d=[x*y for x,y in zip(pi,o)]
    vs=[integral(s)[1] for s in [pi,p,g.r,d,[1/z for z in g.z]]]
    # The three endpoint masks exhaust the paths on all oriented inputs.
    masks=[g.A,g.F,g.A.T]
    for v in vs:
        K=(g.A.astype(object)*np.array(v,object))@g.A.astype(object)
        assert not K.trace()
        assert np.array_equal(K,sum(K*mask for mask in masks))
        if g.free:
            assert not np.any(K*g.A.T)
        Z=np.array(vs,object)
        total=(Z@g.A.astype(object)*np.array(v,object))@(g.A.astype(object)@Z.T)
        assert np.array_equal(total,sum(Z@(K*mask)@Z.T for mask in masks))
    tri=arcs(g)
    delta=sum(pi[i]*p[j]*p[k] for i,j,k in tri)
    gamma=sum(pi[i]*p[k]*sum(p[j] for j in mids)
              for (i,k),mids in g.paths.items() if g.F[i,k])
    rev=sum(pi[i]*p[k]*sum(p[j] for j in mids)
              for (i,k),mids in g.paths.items() if g.A[k,i])
    assert delta+gamma+rev==sum(d[i]*o[i] for i in range(n))
    assert gamma+rev==sum(pi[i]*((o[i]**2+sum(p[k]**2 for k in g.O[i]))/2+
                         sum(p[j]*p[k] for j in g.O[i] for k in g.O[i] if j<k and g.F[j,k]))
                         for i in range(n))
    if g.free:
        assert rev==0
        As=g.A.astype(object)
        B=g.B.astype(object)
        for s in range(1,q-1):
            W=B@As@B
            assert not W.trace()
            if s<=q-3:
                assert not (W*g.A.T).any()
            As=As@g.A.astype(object)
    if q==3:
        jump=sum(pi[i]*p[j]*(o[j]/o[i]-1) for i,j in g.E)
        diff=sum(pi[i]*p[j]*(g.gap[i]-o[j])/o[i] for i,j in g.E)
        assert jump>=0 and jump+diff==M
        if g.free:
            miss=sum(pi[i]*p[j]*sum(p[k] for k in range(n) if g.F[i,k] and not g.A[j,k])/o[i]
                     for i,j in g.E)
            assert M==miss+jump-sum(pi[i]*p[j]*p[k]/o[i] for i,j,k in tri)
    return rev


def mat_solve(A,b):
    aug=[integral(row+[t])[1] for row,t in zip(A,b)]
    return solve([row[:-1] for row in aug],[row[-1] for row in aug])


def divergence(N,ends,F):
    d=[Q(0)]*N
    for (i,j),x in zip(ends,F):
        d[i]+=x
        d[j]-=x
    return d


def ground_sign(L,b,m,delta):
    """Nonnegative residual at a positive vector, or an explicitly negative form."""
    n=len(b)
    S=[row[:] for row in L]
    for i in range(n):
        S[i][i]+=delta*m[i]+b[i]
    if not any(b) or delta<0:
        w=[1]*n
        value=sign(delta)
    elif delta==0:
        y=[dot(row,b) for row in S]
        t=dot(b,b)/(1+abs(dot(b,y)))
        w=[1-t*x for x in b]
        value=-1
    else:
        fl=np.array(S,float)
        proposal=np.linalg.solve(fl,np.ones(n))
        w=[int(round(t*10**11)) for t in proposal]
        value=1
    Sw=[dot(row,w) for row in S]
    if value>0:
        assert min(w)>0 and min(Sw)>0
    elif value<0:
        assert dot(w,Sw)<0
    else:
        assert not any(Sw) and min(w)>0
    if '--certificates' in sys.argv:
        print('form witness',*w)
    return value,w


def gap_sos(g,w):
    """A2, with a given positive comparison vector, routed along both orientations."""
    if min(w)<=0:
        return False
    q,p,n=g.q,g.p,g.n
    A=g.A.astype(object)
    reach=sum(np.linalg.matrix_power(A,s) for s in range(1,q-1))
    for i in range(n):
        neighbors=g.O[i]+g.I[i]
        gaps=[k for k in range(n) if g.F[i,k]]
        demand=[(q-2)*p[j]*int(w[j])/(2*int(w[i])) for j in neighbors]
        scale,_=integral(demand+[p[k] for k in gaps])
        edges=[(2*n,j,int(scale*a)) for j,a in zip(neighbors,demand)]
        edges.extend((n+k,2*n+1,int(scale*p[k])) for k in gaps)
        total=int(sum(demand)*scale)
        edges.extend((j,n+k,total+1) for j in neighbors for k in gaps
                     if (reach[j,k] if g.A[i,j] else reach[k,j]))
        value,S,primal=network(2*n+2,edges,2*n,2*n+1)
        assert value<=total
        if value<total:
            assert sum(a for j,a in zip(neighbors,demand) if j in S)>sum(
                   p[k] for k in gaps if n+k in S)
            if '--certificates' in sys.argv:
                print('routing cut',i,sorted(S))
            return False
        if '--certificates' in sys.argv:
            print('routing',i,scale,primal)
    return True


def gap_choice(g):
    """Find a different comparison vector or a dual separating ALL positive vectors."""
    from scipy.optimize import linprog
    n,q,p=g.n,g.q,g.p
    A=g.A.astype(object)
    reach=sum(np.linalg.matrix_power(A,s) for s in range(1,q-1))
    pairs=[(i,j) for i in range(n) for j in g.O[i]+g.I[i]]
    gaps=[(i,k) for i in range(n) for k in range(n) if g.F[i,k]]
    allowed={(i,k):[(i,j) for j in g.O[i]+g.I[i] if (
                    reach[j,k] if g.A[i,j] else reach[k,j])] for i,k in gaps}
    if g.name=='Prime10':
        assert [k for i,k in gaps if i==7 and (7,3) in allowed[i,k]]==[0,1]
        assert [k for i,k in gaps if i==3 and (3,7) in allowed[i,k]]==[9]
        assert 4*(p[0]+p[1])*p[9]/(p[3]*p[7])==Q(365692100,423984949)<1
    # Rows demand incoming price minus the gap budget at the same vertex.
    NP=len(pairs)
    index={key:t for t,key in enumerate(pairs+gaps)}
    rows=[]
    def add(coeffs):
        rows.append(coeffs)
    for i in range(n):
        add({**{index[j,i]:-float((q-2)*p[i]/2) for j in g.O[i]+g.I[i]},
             **{index[i,k]:float(p[k]) for k in range(n) if g.F[i,k]}})
    for ik in gaps:
        for ij in allowed[ik]:
            add({index[ij]:1,index[ik]:-1})
    a,b,v=zip(*[(i,j,t) for i,row in enumerate(rows) for j,t in row.items()])
    M=csr_matrix((v,(a,b)),shape=(len(rows),len(index)))
    rhs=np.r_[-np.ones(n),np.zeros(len(rows)-n)]
    dual=linprog(np.ones(len(index)),A_ub=M,b_ub=rhs,method='highs')
    if dual.success:
        prices={ij:max(0,round(dual.x[t]*10**9)) for t,ij in enumerate(pairs)}
        for i in range(n):
            incoming=(q-2)*p[i]*sum(prices[j,i] for j in g.I[i]+g.O[i])/2
            budget=sum(p[k]*max([0]+[prices[ij] for ij in allowed[i,k]])
                       for k in range(n) if g.F[i,k])
            assert incoming>budget
        if '--certificates' in sys.argv:
            print('all-vector obstruction',prices)
        return False
    # A nonnegative row combination of M gives a nonnegative vector.
    # Maximize a shared slack for all vertex budgets except empty columns.
    objective=np.r_[np.ones(n),np.zeros(len(rows)-n)]
    rhs=np.r_[np.zeros(NP),[-1 if allowed[ik] else 0 for ik in gaps]]
    primal=linprog(objective,A_ub=-M.T,b_ub=rhs,bounds=[(1,None)]*n+
                   [(0,None)]*(len(rows)-n),method='highs')
    assert primal.success,g.name
    w=[int(round(v*10**10)) for v in primal.x[:n]]
    assert gap_sos(g,w),g.name
    if '--certificates' in sys.argv:
        print('alternate routed vector',w)
    return True


def green(g,inv,pi,bip):
    n,p,r,q=g.n,g.p,g.r,g.q
    P=sum(p)
    h=q-2
    delta=q*(P-1)
    xi=[1-p[i]-q*sum(p[j] for j in g.I[i]) for i in range(n)]
    star=[1-r[i]-q*sum(r[j] for j in g.O[i]) for i in range(n)]
    if bip:
        ends=[(i,n+j) for i,j in g.E+[(i,i) for i in range(n)]]
        m=r+p
        b=[x*y for x,y in zip(m,star+xi)]
    else:
        ends=g.E
        m=p
        b=[x*y*q/2 for x,y in zip(m,xi)]
    N=len(m)
    L=[[Q(0)]*N for _ in m]
    c,F,J,U=[],[],[],[]
    for i,k in ends:
        j=k%n
        Bij=int(g.B[i,j])
        J.append(Bij*inv[j,i]-int(i==j))
        if bip:
            F.append(Bij*(p[i]*p[j]-r[i]*r[j])+int(i==j)*(r[i]-p[i]))
            c.append(h*r[i]*Bij*p[j])
            U.append(Bij*P*pi[i]*p[j]-int(i==j)*P*pi[i])
        else:
            F.append(q*q*p[i]*p[j]/2)
            c.append(h*q*p[i]*p[j]/2)
            U.append(q*q*P*pi[i]*p[j]/2)
        L[i][i]+=c[-1]
        L[k][k]+=c[-1]
        L[i][k]-=c[-1]
        L[k][i]-=c[-1]
    assert divergence(N,ends,F)==b and not any(divergence(N,ends,J))
    assert not any(divergence(N,ends,U))
    assert not sum(b)
    w=[Q((i*7+2)%11-4,5) for i in range(N)]
    form=sum(ci*(w[i]-w[j])**2 for (i,j),ci in zip(ends,c))
    form+=sum((delta*x+y)*v**2 for x,y,v in zip(m,b,w))
    if bip:
        zstar=[h*x+q*sum(r[j] for j in range(n) if g.F[i,j]) for i,x in enumerate(r)]
        orig=sum(x*y*t*t for x,y,t in zip(m,zstar+g.z,w))
        orig-=2*sum(cc*w[i]*w[k] for cc,(i,k) in zip(c,ends))
    else:
        orig=q*(sum(x*y*t*t for x,y,t in zip(p,g.gap,w))
                -h*sum(p[i]*p[j]*w[i]*w[j] for i,j in g.E))
    assert orig==form
    val,witness=ground_sign(L,b,m,delta)
    routed=not bip and val>=0 and gap_sos(g,witness)
    v=[Q(0)]*N
    if any(b):
        v=[Q(0)]+mat_solve([row[1:] for row in L[1:]],b[1:])
    y=[cc*(v[i]-v[k]) for cc,(i,k) in zip(c,ends)]
    assert divergence(N,ends,y)==b
    inner=lambda x,z:sum(a*d/t for a,d,t in zip(x,z,c))
    E=dot(b,v)
    assert E==inner(y,y)>=0 and not inner(y,J) and not inner(y,U)
    cross=inner(F,J)
    expected=sum((r[i]-p[i])*(inv[i,i]-1)/(r[i]*p[i]) for i in range(n))/h if bip else (
             q*(n-sum(inv[i,i] for i in range(n)))/h)
    assert cross==expected
    def sufficient(y):
        loss=[Q(0)]*N
        assert divergence(N,ends,y)==b
        for (i,j),x,cc in zip(ends,y,c):
            loss[i]+=x*x/(2*cc)
            loss[j]+=x*x/(2*cc)
        return all(delta*t>=a for t,a in zip(m,loss))
    results=[sufficient(y)]
    for flow in (J,U):
        den=inner(flow,flow)
        alpha=inner(F,flow)/den if den else 0
        z=[a-alpha*t for a,t in zip(F,flow)]
        assert inner(z,z)==inner(F,F)-alpha*inner(F,flow)>=E
        results.append(sufficient(z))
    assert val>=0 or not any(results)
    if '--certificates' in sys.argv:
        print('grounded potential',*v,'energy',E)
    return val,''.join('y' if z else '-' for z in results),box((E,E)),routed


def closed_cycle_test(g,M):
    R=g.B.astype(object)*g.p
    m=np.array([x-(g.q-2)*y for x,y in zip(g.gap,g.o)],object)
    passes=[]
    for t in range(3):
        cost=[a/o for a,o in zip(m,g.o)]
        C,pot=cycles(g,cost)
        passes.append(not C)
        if '--certificates' in sys.argv:
            print('R power',t,'cycle',C,'potential',pot)
        m=R@m
    assert passes[2]==g.free and (M>=0)==g.free
    return ''.join('y' if z else '-' for z in passes)


def lower_tail(g,pi,M):
    """The capped-simplex optimum with primal and scalar dual at the last breakpoint."""
    p=np.array(g.p,object)
    q=g.q
    cap=q*p
    P=sum(p)
    R=g.B.astype(object)*p
    b=g.B.T.astype(object)@p-1
    m=P-1-b/q
    assert all(np.array(pi,object)<=cap)
    assert dot(p,R@m)==dot(g.r,R@(R@m))==P*(P-1)-dot(p,b*b)/q
    results=[]
    for v in [m,R@m]:
        w=[Q(0)]*g.n
        left=Q(1)
        for i in sorted(range(g.n),key=v.__getitem__):
            w[i]=min(cap[i],left)
            left-=w[i]
            if not left:
                price=v[i]
                break
        assert left==0 and sum(w)==1
        lower=dot(w,v)
        assert lower==price-sum(c*max(price-x,0) for c,x in zip(cap,v))
        assert lower<=min(R@v)<=M
        if '--certificates' in sys.argv:
            print('tail',lower,'breakpoint',price,'primal',*w)
        results.append(lower)
    assert sign(results[1])==sign(M)
    return results


def green_stationary(g,pi,M):
    # Bound the square-root term with integers, using only a rational entropy remainder.
    from math import isqrt
    a=[x/y for x,y in zip(pi,g.p)]
    if len(set(a))==1:
        assert sum(g.p)-1==M
        return '0'
    scale=10**40
    lo=hi=0
    for i,j in g.E:
        x=a[j]/a[i]
        s=isqrt(x.numerator*scale**2//x.denominator)
        assert Q(s*s,scale**2)<=x<Q((s+1)**2,scale**2)
        lo+=pi[i]*g.p[j]*(Q(s,scale)-1)
        hi+=pi[i]*g.p[j]*(Q(s+1,scale)-1)
    assert 0<lo<=hi<(sum(g.p)-1-M)/2
    return box((lo,hi))


def row_circulations(g,pi,M):
    """A stationary distribution on a terminal class of each induced exit generator."""
    p=g.p
    beta=[Q(0)]*g.n
    out=[Q(0)]*g.n
    flow=defaultdict(Q)
    mass=gap=drift=hodge=minimum=0
    for i,O in enumerate(g.O):
        W=set(O)
        mu={j:sum((p[k] for k in g.O[j] if k in W),Q(0)) for j in O}
        minimum+=pi[i]*min(mu.values())
        def reach(j):
            S={j}
            todo=[j]
            while todo:
                for v in g.O[todo.pop()]:
                    if v in W and v not in S:
                        S.add(v)
                        todo.append(v)
            return sorted(S)
        S=min(map(reach,O),key=len)
        K=[[int(j==k)*mu[k]-int(g.A[k,j])*p[j] for k in S] for j in S]
        y=mat_solve([[1]*len(S)]+K[1:],[1]+[0]*(len(S)-1))
        assert min(y)>0 and sum(y)==1 and not any(dot(row,y) for row in K)
        if '--certificates' in sys.argv:
            print('exit law',i,S,y)
        B=N=0
        for j,x in zip(S,y):
            B+=x*mu[j]
            N+=x*x*mu[j]/p[j]
            beta[j]+=pi[i]*x*mu[j]
            for k in g.O[j]:
                if k in W:
                    flow[j,k]+=pi[i]*x*p[k]
                    out[k]+=pi[i]*x*p[k]
            gap+=pi[i]*x*sum(p[k] for k in range(g.n) if g.F[i,k] and not g.A[j,k])
            drift+=pi[i]*x*(g.o[j]-g.o[i])
        if N:
            hodge+=pi[i]*B*B/N
        mass+=pi[i]*B
    assert beta==out and mass==sum(beta)>=minimum
    assert all(beta[j]<=pi[j]*g.o[j] for j in range(g.n))
    assert hodge<=sum(pi[i]*p[j]*p[k] for i,j,k in arcs(g))
    if g.q==3 and g.free:
        assert M==gap+drift-mass
    if '--certificates' in sys.argv:
        print('row-circulation lower bounds',minimum,mass,hodge)
    return box((mass,mass))


def main():
    from collections import Counter
    counts=Counter()
    for item in cases():
        g=Graph(*item)
        f,M,_=stationary(g)
        pi=[sum(f[i,j] for j in g.O[i])/g.o[i] for i in range(g.n)]
        inv=inv_int(g.B)
        Y=inverse_test(g,pi,M,inv)
        print('PROVED',g.name,'q',g.q,'free',g.free,'P',sum(g.p),'M',box((M,M)),
              'Y>=0',Y.min()>=0)
        if '--certificates' in sys.argv:
            print('pi',*pi,'exact M',M)
        t=tree_test(g,pi,M)
        closed=closed_cycle_test(g,M)
        raw,smoothed=lower_tail(g,pi,M)
        counts['raw tail']+=int(raw>=0)
        counts['one-step tail']+=int(smoothed>=0)
        print('capped minima',box((raw,raw)),box((smoothed,smoothed)))
        rev=tensor_test(g,pi,M)
        correction=green_stationary(g,pi,M)
        bound=row_circulations(g,pi,M)
        print('cycles jumps',t,'closed',closed,'reverse tensor',bool(rev),
              'root correction',correction,'row boundary',bound)
        shortcuts(g)
        if not g.free:
            stack(g,[O[0] for O in g.O])
        counts['free']+=int(g.free)
        counts['total']+=1
        counts['corrected by two closed steps']+=int(closed[2]=='y')
        counts['free positive']+=int(M>0 and g.free)
        counts['free raw cycles']+=int(closed[0]=='y')
        counts['free one step']+=int(closed[1]=='y')
        counts['free jump t='+str(t)]+=int(g.free)
        for bip in [False,True]:
            label='two-sided' if bip else 'A2'
            value,passes,energy,routed=green(g,inv,pi,bip)
            print(label,'sign',value,'Thomson/zeta/stationary',passes,'energy',energy)
            if not bip:
                print('routed A2',routed)
                counts['routed A2']+=int(routed)
                possible=routed or (g.free and gap_choice(g))
                print('any routed vector',possible)
                counts['any routed A2']+=int(possible)
            assert value==sign(M)
            if g.free:
                for tag,y in zip(['Thomson','zeta','stationary'],passes):
                    counts[label+' '+tag]+=int(y=='y')
    assert counts['total']==32 and counts['free']==26
    assert counts['any routed A2']==19 and counts['free raw cycles']==24
    assert counts['raw tail']==16 and counts['one-step tail']==26
    assert counts['routed A2']==16
    assert [counts[name+' '+direction] for name in ('A2','two-sided')
            for direction in ('Thomson','zeta','stationary')]==[17,3,16,19,13,13]
    assert counts['free positive']==17 and counts['free one step']==24
    assert counts['free jump t=2']==counts['free jump t=9']==1
    print('PROVED all exact checks passed',dict(counts))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    if '--certificates' in sys.argv and hasattr(sys,'set_int_max_str_digits'):
        # Exact sums of independent rational face contributions can exceed 4300 digits.
        sys.set_int_max_str_digits(100000)
    main()
