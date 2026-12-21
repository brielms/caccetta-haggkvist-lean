"""Turn 17. Exact certificate checks plus deterministic discovery probes.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn17_trackA_lab.py
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import exp, gcd, lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from dag_controls import masks, controls, lex, interval, circulant
from dag_turn14_trackA_lab import (gap, reach, free, prime, saturated, is_pd, base,
                                   saturate, mutate, optimize, exact_score, comm)


def fixtures():
    yield "Five", masks((4, 17, 8, 2, 5))
    yield "D6", masks((2, 8, 11, 16, 33, 7))
    yield "Prime10", masks((800, 837, 33, 327, 650, 16, 36, 332, 96, 448))
    yield "base10", base
    yield "Arc12", controls()[9][2]
    yield "Mirror14", controls()[7][2]
    yield "Best14", masks((14848, 13317, 10241, 4119, 8198, 29, 186, 52,
                           744, 208, 928, 1856, 3712, 7424))
    yield "Relax14", masks((7686, 15884, 15896, 16176, 16224, 16321, 16259, 16135,
                            2561, 1024, 10240, 4096, 8704, 256))


def forms(A, q=3):
    n = len(A)
    I = np.eye(2*n+1, dtype=np.int64)
    b, t, y = I[:1], I[1:n+1], I[n+1:]
    return dict(b=b, t=t, y=y, s=A@t+y-b, f=gap(A)@t-q*(q-2)*A.T@y,
                c=b-t, d=b-y.sum(0))


def moment_data(A,q=3,rich=True):
    n=len(A); g=forms(A,q)
    i,j=np.triu_indices(2*n+1)
    def prod(B,C):
        p=B[:,i]*C[:,j]+B[:,j]*C[:,i]
        p[:,i==j]//=2
        return p
    L=np.vstack(list(g.values()))
    if rich:
        a,b=np.triu_indices(len(L))
        P=prod(L[a],L[b])
    else:
        P=[]
        for u,v in ('bs','bd','td','yd','ts','ys','cs','yf','sd'):
            P.extend(prod(np.repeat(g[u],len(g[v]),axis=0),np.tile(g[v],(len(g[u]),1))))
        P.extend(prod(g['t'],g['c']))
        for k in range(1,n//2+1):
            r=np.rint(100*np.cos(2*np.pi*k*np.arange(n)/n)).astype(np.int64)
            T=r[(np.arange(n)[:,None]+np.arange(n)[None,:])%n]@g['t']
            P.append(prod(T,T).sum(0))
        P=np.array(P)
    E=np.vstack((prod(g['t'],g['f']),prod(g['y'],g['s'])))
    return P,E,i,j


def proof(A, mode='full', limit=24, q=3):
    """A strict integer certificate, or the exact b(Y-b) certificate.
    Search cuts are rank-one squares in all variables. No SDP oracle.
    """
    P,E,i,j=moment_data(A,q,True)
    n=len(A)
    a,b=np.triu_indices(len(np.vstack(list(forms(A,q).values()))))
    types=[k for k,G in forms(A,q).items() for _ in G]
    labels=[types[u]+types[v] for u,v in zip(a,b)]
    target=np.zeros(len(i),dtype=np.int64)
    target[0]=-1
    target[1+n:1+2*n]=1
    if mode=='weak':
        V=np.vstack((P,E))
        r=linprog([1]*len(P)+[0]*len(E),csc_matrix(V.T),target,
                  bounds=[(0,None)]*len(P)+[(None,None)]*len(E))
        assert r.success
        z,den=recover_dual(V,target,r.x,len(P))
        return report(z,labels,n,0,den)
    obj=target.astype(float)
    obj[0]=0
    for step in range(limit+1):
        scale=np.maximum(abs(P).max(1),1)
        lp=linprog(obj,csc_matrix(-P/scale[:,None]),np.zeros(len(P)),E,np.zeros(len(E)),
                   bounds=[(1,1)]+[(0,None)]*(len(i)-1))
        if not lp.success:
            V=np.vstack((P,E))
            norm=np.maximum(abs(V).max(1),1)
            r=linprog([1]*len(P)+[0]*len(E),csc_matrix((V/norm[:,None]).T),
                      -np.ones(len(i)),bounds=[(0,None)]*len(P)+[(None,None)]*len(E))
            assert r.success,r.message
            z=np.array([int(round(10**12*u/v)) for u,v in zip(r.x,norm)],dtype=object)
            assert min(z[:len(P)])>=0
            rem=max(z@V.astype(object))
            assert rem<0
            return report(z,labels,n,step,rem)
        M=np.zeros((2*n+1,2*n+1))
        M[i,j]=M[j,i]=lp.x
        vals,U=np.linalg.eigh(M)
        if vals[0]>-1e-8 or step==limit:
            return ('unresolved',step,lp.fun,vals[0])
        cuts=np.rint(U[:,vals < -1.e-8].T*10000).astype(np.int64)
        P=np.vstack((P,cuts[:,i]*cuts[:,j]*(1+(i!=j))))
        labels+=['sq']*len(cuts)


def report(z,labels,n,step,margin):
    kinds=Counter(k for k,w in zip(labels+['TF']*n+['YS']*n,z) if w)
    return step, sum(kinds.values()), margin, dict(kinds)


def group(p, a, b, twist, u, v):
    """(Z/p) semidirect (C_a by C_b) with action u^j v^k.
    twist=0 for direct factors, 1 for dihedral and 2 for quaternion.
    """
    H = [(i,j,k) for k in range(b) for j in range(a) for i in range(p)]
    def mul(x,y):
        i,j,k=x
        l,m,n=y
        i=(i+l*pow(u,j,p)*pow(v,k,p))%p
        j=(j+(-m if k and twist else m)+(2*k*n if twist==2 else 0))%a
        return i+p*(j+a*((k+n)%b))
    T=np.array([[mul(x,y) for y in H] for x in H])
    n=len(T)
    assert (T[0]==np.arange(n)).all() and (T[:,0]==np.arange(n)).all()
    assert (np.sort(T,axis=1)==np.arange(n)).all()
    assert (T[T[:,:,None],np.arange(n)]==T[np.arange(n)[:,None,None],T]).all()
    return T


def groups():
    yield 'F21',group(7,3,1,0,2,1),[4,5]
    yield 'C21',group(7,3,1,0,1,1),[4,5]
    for a,b in ((4,1),(2,2)):
        for u in (1,6):
            yield f'28/C{a}x{b}/{u}',group(7,a,b,0,u,1),[3]
    for a in (1,5):
        yield f'25/{a}',(group(25,1,1,0,1,1) if a==1 else group(5,5,1,0,1,1)),[4]
    yield '29',group(29,1,1,0,1,1),[4]
    for a,b,tw,acts in (
        (8,1,0,[(1,1),(4,1),(2,1)]),
        (4,2,0,[(1,1),(4,1),(1,4),(2,1)]),
        (4,2,1,[(1,1),(4,1),(1,4)]),
        (4,2,2,[(1,1),(4,1)])):
        for u,v in acts:
            yield f'40/{a}/{tw}/{u}/{v}',group(5,a,b,tw,u,v),[3]
    for u in (1,4):
        # C2^3 represented by a 4-bit-free XOR table on indices 0..7.
        T=np.array([[(i%5+pow(u,i//5%2,5)*(j%5))%5+5*((i//5)^(j//5))
                     for j in range(40)] for i in range(40)])
        assert (T[T[:,:,None],np.arange(40)]==T[np.arange(40)[:,None,None],T]).all()
        yield f'40/elementary/{u}',T,[3]


def cayley_scan(T,q):
    n=len(T)
    d=(n-1)//q
    assert n==1+q*d
    tab=T.tolist()
    inv=[row.index(0) for row in tab]
    bad=[[0]*n for _ in range(n)]
    block=[1 | (1<<inv[i]) | (1<<i) for i in range(n)]
    full=(1<<n)-2
    for i in range(1,n):
        if inv[i]==i or tab[i][i]==inv[i]:
            full &= ~(1<<i)
        for j in range(1,n):
            bad[i][j]=(1<<inv[tab[i][j]]) | (1<<inv[tab[j][i]])
            if bad[i][j] & ((1<<i)|(1<<j)):
                block[i]|=1<<j
    def higher(S):
        pool={0}
        for _ in range(q):
            pool={tab[i][j] for i in pool for j in S}
            if 0 in pool:
                return False
        return True
    counts=Counter()
    def dfs(S,pool):
        k=d-len(S)
        if k==0:
            A=np.zeros_like(T)
            A[np.arange(n)[:,None],T[:,S]]=1
            assert free(A,q) and (A.sum(0)==d).all() and (A.sum(1)==d).all()
            counts['sets']+=1
            counts['sink']+=int((A@A[0])[A[0]>0].min()==0)
            if not np.array_equal(A.T@A,A@A.T):
                counts['nonnormal']+=1
                p,R=comm(A,q)
                print('NONNORMAL',n,q,S,R[0,0],max(R[j,0] for j in S),flush=True)
            return
        while pool.bit_count()>=k:
            x=pool & -pool
            pool^=x
            j=x.bit_length()-1
            nxt=pool & ~block[j]
            for i in S:
                nxt &= ~bad[i][j]
            if nxt.bit_count()>=k-1 and (q==3 or higher(S+[j])):
                dfs(S+[j],nxt)
    dfs([],full)
    return counts


def cayley():
    for key,T,qs in groups():
        for q in qs:
            c=cayley_scan(T,q)
            assert c['nonnormal']==0
            print("group",key,q,dict(c),flush=True)


def exact_lp_point(P,E,i,j,n,zero=False):
    """Recover an LP basic solution. Only its exact feasibility is used."""
    from scipy.linalg import qr
    V=E
    if zero:
        V=np.vstack([E,np.ones_like(i)])
    obj=((i==0)&(j>n)).astype(float)
    scale=np.maximum(abs(P).max(1),1)
    lp=linprog(obj if not zero else obj*0, csc_matrix(-P/scale[:,None]),
               np.zeros(len(P)), V, np.r_[np.zeros(len(E)),1] if zero else np.zeros(len(E)),
               bounds=([(0,0)] if zero else [(1,1)])+[(0,None)]*(len(i)-1))
    assert lp.success
    idx=np.flatnonzero(lp.x>1.e-9)
    active=P[abs(P@lp.x)/scale<1.e-8]
    M=np.vstack([E,active])[:,idx]
    C=M/np.maximum(1,abs(M).max(1))[:,None]
    piv=qr(C.T,pivoting=True,mode='economic')[2][:len(idx)-1]
    first=np.ones(len(idx),dtype=np.int64) if zero else (idx==0).astype(np.int64)
    Z=sp.Matrix(np.vstack([first,M[piv]]))
    N,d=Z.to_DM().solve_den(sp.eye(len(idx))[:,0].to_DM())
    sol=N.to_Matrix()/int(d)
    den=lcm(*(int(v.q) for v in sol))
    w=np.zeros(len(i),dtype=object)
    w[idx]=[int(v*den) for v in sol]
    assert min(w)>=0 and (E@w==0).all() and min(P@w)>=0
    if zero:
        assert w[0]==0 and sum(w)==den
    else:
        assert w[0]==den and sum(w[n+1:2*n+1])<den
    return w,den


def narrow_cases():
    for name,A in fixtures():
        n=len(A)
        P,E,i,j=moment_data(A,rich=False)
        if name=='Relax14':
            w,den=exact_lp_point(P,E,i,j,n,True)
            V=np.vstack((P,E))
            norm=np.maximum(abs(V).max(1),1)
            r=linprog([1]*len(P)+[0]*len(E),csc_matrix((V/norm[:,None]).T),
                      -np.eye(len(i))[0],bounds=[(0,None)]*len(P)+[(None,None)]*len(E))
            assert r.success
            z=np.rint(6*r.x/norm).astype(np.int64)
            assert min(z[:len(P)])>=0 and max(z@V)<=0 and (z@V)[0]<=-6
            print("narrow",name,"zero-b obstruction, b^2 proof",int(sum(z!=0)),flush=True)
        else:
            w,den=exact_lp_point(P,E,i,j,n)
            print("narrow",name,Q(sum(w[1+n:1+2*n]),den),flush=True)


def switch_tests():
    C,B=interval(4),interval(7,2)
    for name,A in [('I25',interval(25,8)),('I28',interval(28,9)),
                   ('4[7]',lex(C,[B]*4)),('7[4]',lex(B,[C]*7)),
                   ('I40',interval(40,13))]:
        assert saturated(A,3)
        n=len(A)
        e=[(int(i),int(j)) for i,j in zip(*np.nonzero(A))]
        c=Counter()
        for (u,a),(v,b) in combinations(e,2):
            if len({u,a,v,b})<4 or A[u,b] or A[v,a]:
                continue
            c['switches']+=1
            # An opposite arc or a retained reverse two-walk forbids the swap.
            assert A[b,u] or A[b]@A[:,u]
            assert A[a,v] or A[a]@A[:,v]
        for i in range(n):
            for j in np.flatnonzero(A[i]):
                for k in np.flatnonzero(A[j]):
                    if i>=min(j,k):
                        continue
                    for l in np.flatnonzero(A[k]*A[:,i]):
                        if i>=l:
                            continue
                        c['squares']+=1
                        Z=A.copy()
                        U=[i,j,k,l]
                        V=[j,k,l,i]
                        Z[U,V]=0
                        Z[V,U]=1
                        if not free(Z,3):
                            continue
                        c['legal']+=1
                        assert (Z.sum(0)==(n-1)//3).all() and (Z.sum(1)==(n-1)//3).all()
                        if not (Z.T@Z==Z@Z.T).all():
                            c['nonnormal']+=1
                            print("NONNORMAL",name,U,comm(Z,3)[1],flush=True)
        assert c['nonnormal']==0 and c['legal']==(7 if name=='7[4]' else 0)
        print('edits',name,dict(c),flush=True)


def triangle_count(A):
    return int(((A@A)*A).sum())


def interior_trials(graphs,q):
    """Hold every mass positive. Test both clipped and all-active points."""
    from scipy.optimize import minimize
    rng=np.random.default_rng(17600+q)
    c=Counter()
    for n,A in sorted(graphs.items()):
        F=gap(A)
        h=q-2
        def fun(x):
            y=np.maximum(1-q*(A@x),0)
            g=F@x
            return float(y@y+(q/h)*(x@g)),2*q*(g/h-A.T@y)
        for j in range(12):
            floor=(.01,.1,.4)[j%3]/n
            x=rng.exponential(1/n,n)
            x=np.clip(x,floor,1/q)
            z=minimize(fun,x,jac=True,method='L-BFGS-B',
                       bounds=[(floor,1/q)]*n,options={'maxiter':125}).x
            value,_,positive=exact_score(A,F,q,z)
            assert positive
            c['positive']+=1
            c['equalities']+=int(value==1)
            # Increase only the exact denominator until all rows are active.
            N=100_000_000//n
            w=np.rint(np.clip(z,0,1/q)*N).astype(np.int64)
            den=max(N,q*int((A@w).max()))
            y=den-q*(A@w)
            assert min(w)>0 and min(y)>=0 and den<=100_000_000
            score=Q(h*int(y@y)+q*int(w@(F@w)),h*den*den)
            assert score>=1,(A.tolist(),w.tolist(),den,score)
            c['all-active']+=1
            c['active equalities']+=int(score==1)
            c['rescaled']+=int(den>N)
    assert len(graphs)==22 and c['all-active']==c['positive']==264
    print("interior",q,dict(c),flush=True)


def adversary():
    rng=np.random.default_rng(170316)
    for q in (3,4):
        c=Counter()
        per_order=[]
        best={}
        graphs={}
        for n in range(15,37):
            count=0
            for mode in range(3):
                if mode==0:
                    A=interval(n,(n-1)//q)
                elif mode==1:
                    T=np.triu(np.ones((n-q,n-q),dtype=np.int64),1)
                    A=lex(interval(q+1),[T]+[interval(1)]*q)
                elif n==31 and q==3:
                    A=controls()[5][2]
                else:
                    A=interval(n)
                A=saturate(A.copy(),q,rng)
                x=rng.exponential(1/n,n)
                cost=1.e6
                for step in range(44):
                    if step==0:
                        Z=A
                    elif step%9==0:
                        Z=saturate(interval(n),q,rng)
                    else:
                        Z=mutate(A,q,rng,x)
                    if not reach(Z,n-1).all():
                        continue
                    assert saturated(Z,q)
                    high=triangle_count(Z)
                    if not high:
                        continue
                    pr=prime(Z)
                    if pr:
                        count+=1
                        if high>best.get(n,0):
                            best[n]=high
                            graphs[n]=Z.copy()
                    # The second score favors a high absolute number of
                    # transitive triangles. Low temperatures emphasize V.
                    if step%7==0:
                        trial=rng.random(n)/q*(rng.random(n)<.4)
                    else:
                        trial=x*np.exp(rng.normal(0,.36,n))
                    F=gap(Z)
                    z=optimize(Z,F,q,trial,24)
                    value,active,positive=exact_score(Z,F,q,z)
                    c['scored']+=1
                    c['clipped']+=int(active<n)
                    c['equality']+=int(value==1)
                    c['positive']+=int(positive)
                    c['prime']+=int(pr)
                    new=float(value)-.28*high/(n*(n-1)*(n-2)/6)-.035*pr
                    temp=.18*(.01**(step/44))
                    if new<=cost or rng.random()<exp((cost-new)/temp):
                        A,x,cost=Z,z,new
            per_order.append(count)
        assert min(per_order)>0
        print("anneal",q,dict(c),per_order,best[36],flush=True)
        interior_trials(graphs,q)


def planted(r, extend=True):
    k=3*r+1
    n=4*k
    H=interval(k,r)
    B=lex(interval(4),[H]*4)
    A=np.zeros((n+2,n+2),dtype=np.int64)
    A[:n,:n]=B
    idx=np.arange(n)
    d=abs(idx[:,None]%k-idx[None,:]%k)
    local=np.maximum(0,r+1-np.minimum(d,k-d))*(idx[:,None]//k==idx[None,:]//k)
    K=2*k*local+(r+1)**2*((idx[:,None]//k-idx[None,:]//k)%2)
    D=2*k*(r+1)
    if not extend:
        return B,K,D
    K=4*K+D*np.eye(n,dtype=np.int64)
    for h in range(2):
        i,j,z=2*h*k,(2*h+1)*k,n+h
        A[i,j]=0
        K[i,j]=K[j,i]=0
        A[j,z]=A[z,i]=1
        A[z,j+1:j+k-r]=1
        l=(j+k)%n
        A[z,l:l+k]=1
    assert free(A,3)
    return A,np.pad(K,((0,2),(0,2))),5*D

def enlarged_moment(r,extend):
    A,K,D=planted(r,extend)
    if extend:
        for i,j in zip(*np.where(~reach(A,2).T & (A==0))):
            if not A[j,i] and not A[j]@A[:,i]:
                A[i,j]=1
        assert prime(A) and int(A.sum())==4*(3*r+1)*(4*r+1)-2+2*(7*r+3)
        explicit=planted(r,True)[0]
        k=3*r+1
        for h in (0,1):
            explicit[2*h*k+r+1:(2*h+1)*k,4*k+h]=1
        assert np.array_equal(A,explicit)
        B=lex(interval(4),[interval(k,r)]*4)
        P=np.eye(4*k,dtype=np.int64)[list(range(4*k))+[k+r,3*k+r]]
        assert (B@P.T>=A[:4*k]).all() and (gap(A)>=P@gap(B)@P.T).all()
    n=len(A)
    assert saturated(A,3) and free(A,3) and reach(A,n-1).all()
    M=np.zeros((2*n+1,2*n+1),dtype=np.int64)
    M[0,0]=2*r*D
    M[1:n+1,0]=M[0,1:n+1]=np.diag(K)
    M[1:n+1,1:n+1]=K
    G=forms(A)
    L=np.vstack(list(G.values()))
    assert int(abs(M).max())*int(abs(L).sum(1).max())**2<2**63
    assert (L@M@L.T).min()==0
    for u,v in [('t','f'),('y','s')]:
        assert not np.diag(G[u]@M@G[v].T).any()
    assert not (G['y']@M).any() and (G['d']@M)[0,0]==M[0,0]
    # Exact Gram proof of PSD. Center a moving-sum Gram matrix in each
    # block, then add the four-cycle Gram part and the isolated b direction.
    k=3*r+1
    W=interval(k,r)+np.eye(k,dtype=np.int64)
    J=np.ones((k,k),dtype=np.int64)
    H=interval(4)+np.eye(4,dtype=np.int64)
    S=k*W-(r+1)*J
    gram=2*(S@S.T)
    K0=np.kron(np.eye(4,dtype=np.int64),gram//k)+(r+1)**2*np.kron(H@H.T,J)
    assert not (gram%k).any()
    D0=2*k*(r+1)
    assert 2*r*(r+1)>=2*k   # row sum of K0 exceeds 4k D0/(2r)
    assert (K0.sum(0)==2*(r+1)*D0).all()
    if extend:
        B=K[:-2,:-2]-4*K0
        assert (np.diag(B)==D0).all() and (abs(B).sum(1)<2*D0).all()
        # The extra diagonal must also cover its part of the mean.
        assert 4*2*(r+1)*2*r >= 5*4*k
    else:
        assert (K==K0).all()
        assert is_pd(gap(A)+3*A.T@A)[0]
        assert int((K@A.T).min())==294 and int((A@K@A.T).min())==11172
    # One cubic obstruction on the old labels.
    i,j,l=0,k,k+r
    assert K[i,j]>0 or extend
    if extend:
        i=1
    assert K[i,j]>0
    # The new labels have zero t moment and don't affect the cubic test.
    assert not ((A[l,:4*k]>0)&(gap(A)[i,:4*k]==0)&(gap(A)[j,:4*k]==0)).any()
    print("Shor obstruction",n,"b2",M[0,0],"tt",K[i,j],"arcs",int(A.sum()),flush=True)
    if r in (6,8):
        rng=np.random.default_rng(421)
        F=gap(A)
        probes=[exact_score(A,F,3,optimize(A,F,3,rng.exponential(1/n,n),500))[0]
                for _ in range(12)]
        print("actual threshold probes",n,len(probes),min(probes),flush=True)


def family_inequalities():
    a=sp.Symbol('a')
    r=8+a
    k=3*r+1
    D=10*k*(r+1)
    # Coefficientwise nonnegative after r = 8+a, including a=0.
    for f in (4*(r-1)*(r+1)**2-D, 12*r*(r+1)**2-D,
              4*(6*r**2-2)*(r+1)**2-(6*r+4)*D,
              4*(9*r**2-2)*(r+1)**2-(8*r+4)*D,
              4*2*(r+1)*2*r-5*4*k, 5*(2*r+1)-(8*r+9),
              2*k*(r+1)-4*(r+1)**2, 2*k*r-(k-1)*(r+1)):
        assert min(sp.Poly(f,a).all_coeffs())>=0
    print("symbolic prime family r >= 8 checked",flush=True)


def recover_dual(V,target,vals,positive):
    from scipy.linalg import qr
    columns=np.flatnonzero(np.abs(vals)>1.e-8)
    active=np.flatnonzero(abs(vals@V-target)<1.e-8)
    cand=V[np.ix_(columns,active)]
    piv=qr(cand,pivoting=True,mode='economic')[2][:len(columns)]
    C=sp.Matrix(cand[:,piv].T)
    N,d=C.to_DM().solve_den(sp.Matrix(target[active[piv]]).to_DM())
    z=np.zeros(len(vals),dtype=object)
    z[columns]=[int(v)*(1 if int(d)>0 else -1) for v in N.to_Matrix()]
    den=abs(int(d))
    mult=gcd(den,*(int(v) for v in z))
    den//=mult
    z=z//mult
    assert min(z[:positive])>=0 and (z@V.astype(object)<=den*target.astype(object)).all()
    return z,den

def small_primes():
    rng=np.random.default_rng(1719)
    for n in range(7,13):
        seen=set()
        for _ in range(100):
            A=saturate(interval(n),3,rng)
            if not prime(A) or (A.sum(1)==A.sum(1)[0]).all():
                continue
            key=(tuple(sorted(A.sum(0))),tuple(sorted(A.sum(1))))
            if key in seen:
                continue
            seen.add(key)
            yield A
            if len(seen)>=2:
                break

def certify():
    for name,A in fixtures():
        assert free(A,3)
        out=proof(A,'weak' if len(A)<7 else 'full')
        assert out[0]!='unresolved'
        print("certificate",name,out,flush=True)
    count=0
    for k,A in enumerate(small_primes()):
        assert saturated(A,3) and prime(A) and reach(A,len(A)-1).all()
        mode='full' if k in (2,5,8,9) else 'weak'
        out=proof(A,mode)
        assert out[0]!='unresolved'
        print("small",k,len(A),mode,out[:2],flush=True)
        count+=1
    assert count==12



def orbit_structure(A, q):
    """Sum each polynomial over rotations before checking coefficients."""
    from scipy.optimize import linprog
    n = len(A)
    assert (np.roll(A, (1, 1), axis=(0, 1)) == A).all() and free(A, q)
    m = 1+2*n
    I = np.eye(m, dtype=np.int64)
    e, x, y = I[:1], I[1:1+n], I[1+n:]
    s, f = A@x+y-e, gap(A)@x-q*(q-2)*A.T@y
    G = dict(e=e, x=x, y=y, s=s, f=f, t=e-x, d=e-y.sum(axis=0))
    # Each coefficient bin is ONE monomial orbit (unordered).
    idx = np.zeros((m, m), dtype=int)
    idx[0, 1:n+1] = 1
    idx[0, n+1:] = 2
    idx[:, 0] = idx[0]
    k = (np.arange(n)[None, :]-np.arange(n)[:, None]) % n
    D = np.minimum(k, (-k) % n)
    idx[1:n+1, 1:n+1] = 3+D
    idx[1:n+1, n+1:] = 4+n//2+k
    idx[n+1:, 1:n+1] = idx[1:n+1, n+1:].T
    idx[n+1:, n+1:] = 4+n//2+n+D
    def coeff(a, b):
        # Signed integer sums, including both orders of off-diagonals.
        z = np.zeros(int(idx.max())+1, dtype=np.int64)
        np.add.at(z, idx, np.outer(a, b))
        return z
    rows = []
    labels = []
    for t in ['es', 'ed', 'xd', 'yd', 'xs', 'ys', 'ts', 'yf', 'sd']:
        U, W = G[t[0]], G[t[1]]
        for j,b in enumerate(W if len(U) > 1 else W[:1]):
            labels.append(t+str(j))
            rows.append(coeff(U[0], b))
    labels.append("xc0")
    rows.append(coeff(x[0], e[0]-x[0]))
    for k in range(1, n//2+1):
        r = np.rint(100*np.cos(2*np.pi*k*np.arange(n)/n)).astype(np.int64)@x
        labels.append("sq"+str(k))
        rows.append(coeff(r, r))
    rows.extend([coeff(x[0], f[0]), coeff(y[0], s[0])])
    V = np.stack(rows, axis=1)
    L = V.shape[1]-2
    scale = np.maximum(V.max(axis=0), 1)
    lp = linprog(np.r_[np.ones(L), 0., 0.], V/scale, -np.ones(len(V)),
                 bounds=[(0, None)]*L+[(None, None)]*2)
    assert lp.success, lp.message
    w = np.rint(10**10*lp.x/scale).astype(np.int64)
    assert min(w[:L]) >= 0
    assert sum(int(a)*abs(int(b)) for a, b in zip(abs(V).max(0), w)) < 2**63
    assert max(V@w) < 0
    print("orbit",n,[(a,int(b)) for a,b in zip(labels+["TF","YS"],w) if b],flush=True)



def tied_obstruction():
    A=masks((2,4,8,81,227,199,131,7))
    assert saturated(A,3) and prime(A) and reach(A,7).all()
    z=np.r_[1,[1,1,0,0,1,1,1,1],np.zeros(8,dtype=np.int64)]
    G=forms(A)
    L=np.vstack([np.broadcast_to(U@z,(8,)) for U in G.values()])
    assert (L[3]==[0,-1,-1,2,4,3,2,1]).all()
    for R in (np.eye(8,dtype=np.int64),A,A.T,gap(A),np.ones_like(A)):
        assert (L@R@L.T).min()>=0
    assert not (L[1]*L[4]).any() and not (L[2]*L[3]).any()
    print("relation-summed obstruction",L[3].tolist())


def active_checks():
    for name,A0 in fixtures():
        n=len(A0)
        if not is_pd(gap(A0)+3*A0.T@A0)[0]:
            print("all-active",name,"not PD")
            continue
        A,F=sp.Matrix(A0),sp.Matrix(gap(A0))
        e=sp.ones(n,1)
        H=F+3*A.T*A
        x=H.inv(method='DM')*A.T*e
        y=e-3*A*x
        assert F*x==A.T*y and 3*x.dot(H*x)==n-sum(y)
        print("all-active",name,min(x),min(y),sum(y))
        B=3*sum(x)-1
        u=3*x-y
        a=x+y
        delta=1-sum(y)
        assert B*e-3*A.T*a==u and F*a-A*u==-delta*e
        assert u.dot(u)+3*a.dot(F*a)-B**2==-delta*(1+3*sum(y))
        Hp=F+3*A*A.T
        if Hp.det(method='domain-ge'):
            G=Hp.inv(method='DM')
            xp=G*A*e
            dp=1-n+3*sum(A.T*xp)
            bp=3*sum(xp)-1
            assert B*xp==a+delta*G*e and dp*B==delta*bp
            if delta:
                assert B*bp==1+3*sum(y)+3*delta*sum(G*e)
    for name,x in (('Five',[1,3,3,3,2]),('D6',[1,3,0,3,3,2])):
        A=dict(fixtures())[name]
        x=np.array(x)
        y=np.maximum(12-3*A@x,0)
        assert y@y+3*x@gap(A)@x==144


def fiber_check(A):
    # In arbitrary integer mass units the weighted minimum has denominator W.
    n=len(A)
    x=np.arange(1,n+1,dtype=np.int64)%5+1
    y=(np.arange(n,dtype=np.int64)*7+4)%11
    W=int(sum(x))
    r=3*A@x+y
    F=gap(A)
    sigma=[]
    for i in range(n):
        J=np.flatnonzero(A[i]*(A@A[i]==0))
        assert len(J) or not A[i].any()
        sigma.append(int(J[0]) if len(J) else i)
    P=np.eye(n,dtype=np.int64)[sigma]
    assert max(Counter(sigma).values())<=3
    l=np.array([min(r[(A+np.eye(n,dtype=np.int64))[i]>0]) for i in range(n)])
    b=Q(int(x@l),W)
    v=P.T@x
    G=int(x@F@x)
    E=G-int(v@A@x)
    K=int(v@r)-W*b
    fiber=P@P.T
    G0=int(x@(F*fiber)@x)
    R=W*b-3*int(x@(A*(1-fiber))@x)
    assert 0<=G0<=E<=G and K>=0
    assert 3*G+int(y@y)-b*b==b*(W-b)+int(y@y-v@y)+K+3*E
    assert 3*W*(W-b)==3*int(v@v)-2*R-3*G0-int(v@y)+K+3*E
    print("fiber test",n,sigma,flush=True)
    for i in range(n):
        W_i=A[i]*(1-fiber[i])
        outside=(F[i]-A[sigma[i]])*(1-fiber[i])
        for k in np.flatnonzero(fiber[i]*A[i]):
            assert (A[k]*(1-fiber[i])<=W_i+outside).all()


def equality_checks():
    for k in range(1,8):
        n=3*k+1
        blocks=[np.triu(np.ones((1+i%3,1+i%3),dtype=np.int64),1)
                for i in range(n)]
        A=lex(interval(n,k),blocks)
        x=np.concatenate([np.array([[6],[4,2],[1,3,2]][i%3]) for i in range(n)])
        y=np.maximum(6*n-3*A@x,0)
        assert free(A,3) and int(y@y+3*x@gap(A)@x)==(6*n)**2
    print("positive equality substitutions verified",flush=True)


def regular_checks():
    for q in range(3,11):
        m=q//2
        for d in range(1,9):
            n=q*d+1
            A=interval(n,d)
            P=circulant(n,(d,))
            U=np.eye(n,dtype=np.int64)
            V=0*A
            for j in range(1,q+1):
                V+=U@A
                assert V.max()<=1
                assert (V+np.eye(n,dtype=np.int64)==reach(A,j)).all()
                if j==m:
                    T=V.copy()
                U=U@P
            assert (V==1-np.eye(n,dtype=np.int64)).all()
            if q%2==0:
                assert (T+T.T==V).all()
                assert set(np.flatnonzero(A[0,d*np.arange(n)%n]))==set(range(1,n,q))
            else:
                Z=np.linalg.matrix_power(P,m)@A
                assert (Z==Z.T).all()
            assert (A@A.T==A.T@A).all()
    print("regular interval recurrences verified",flush=True)


def main():
    narrow_cases()
    certify()
    orbit_structure(circulant(15,(1,2,4,8)),3)
    orbit_structure(controls()[5][2],3)
    tied_obstruction()
    enlarged_moment(6,False)
    family_inequalities()
    for r in (8,9,12,16):
        enlarged_moment(r,True)
    active_checks()
    for name,A in fixtures():
        has_sinks=bool((A*(A@A.T==0)).sum(1).min())
        assert has_sinks==(name in ('Five','D6','base10','Arc12','Best14'))
        if has_sinks:
            fiber_check(A)
    equality_checks()
    regular_checks()
    cayley()
    switch_tests()
    adversary()
    print("All Turn 17 checks passed.",flush=True)


if __name__=='__main__':
    main()
