"""Turn 4. HiGHS searches, rational certificates for reported optima."""
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from dag_controls import controls, interval, masks, lex
from dag_lab import equalizers, encode, free, solve
from dag_search import prime, saturated, search


def rooted(A,k):
    v=[i for i in range(len(A)) if i!=k]
    G=A[np.ix_(v,v)].astype(np.int64)
    O=A[k,v].astype(bool)
    I=A[v,k].astype(bool)
    return G,O,I


def certify(c,L,b,E,d,res,force=False):
    # Integral input. Recover independent primal and dual vectors, with
    # exact basis solves when componentwise rational reconstruction fails.
    L,b,E,d,c=(a.astype(np.int64) for a in (L,b,E,d,c))
    def reconstruct(M,rhs,f,ok):
        for limit in (() if force else (10000,1000000,100000000)):
            a=np.array([Q(float(v)).limit_denominator(limit) for v in f],object)
            if ok(a) and max(abs(float(x)-v) for x,v in zip(a,f))<1e-11:return a
        # Determine a nonsingular submatrix of the active equations.
        from scipy.linalg import qr
        J=np.flatnonzero(abs(f)>1e-10)
        II=np.flatnonzero(abs(M@f-rhs)<1e-7)
        _,_,piv=qr(M[np.ix_(II,J)].T,pivoting=True,mode='economic')
        S=II[piv[:len(J)]]
        a=np.full(len(f),Q(0),object)
        a[J]=solve(M[np.ix_(S,J)].tolist(),rhs[S].tolist())
        assert ok(a)
        return a
    M=np.vstack([L,E])
    r=np.r_[b,d]
    def valid_x(x):
        return min(x)>=0 and (E@x==d).all() and (L@x<=b).all()
    def valid_y(y):
        return max(y[:len(b)],default=0)<=0 and (M.T@y<=c).all()
    x=reconstruct(M,r,res.x,valid_x)
    y=reconstruct(M.T,c,np.r_[res.ineqlin.marginals,res.eqlin.marginals],valid_y)
    if c@x!=r@y and not force: return certify(c,L,b,E,d,res,True)
    assert c@x==r@y,(c@x,r@y,res.fun)
    return c@x,x,y


def lp(c,L,b,E,d,exact):
    c,L,b,E,d=map(np.array,(c,L,b,E,d))
    res=linprog(c,L,b,E,d,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,
                   'primal_feasibility_tolerance':1e-9})
    assert res.success,res.message
    if not exact:return res.fun,res.x,None
    return certify(c,L,b,E,d,res)


def hard(G,O,I,exact=True):
    n=len(G)
    B=3*G+np.eye(n,dtype=int)
    return lp(I,B.T,np.ones(n),[np.ones(n)],[1],exact)


def price(G,O,I,family=None,exact=True,fixed=False):
    """family gives the supports of CH price simplices to mix freely."""
    n=len(G)
    B=3*G+np.eye(n,dtype=int)
    Z=~(O|I)
    cuts={'G':np.ones(n,bool),'O':O,'I':I,'Z':Z,'OZ':~I,'IZ':~O,'OI':~Z}
    parts=family or ['G']
    sets=[np.flatnonzero(cuts['G' if f.startswith('@') else f]) for f in parts]
    idx=np.concatenate(sets)
    N=len(idx)+3
    L=[]; E=[]
    c=np.zeros(N,dtype=int);c[-3:]=1
    one=np.zeros(N,dtype=int);one[:-3]=1
    E.append(one)
    cap=np.zeros(N,dtype=int);cap[:-3]=3*I[idx]
    (E if fixed else L).append(cap)
    b=[] if fixed else [1]
    if family:
        offset=0
        for f,V in zip(parts,sets):
            if f.startswith('@'):
                # @O/@I permits any lift. With + require a CH law inside.
                # 'R' means take the reverse contraction, then transpose.
                X=cuts[f[1]]
                R=np.flatnonzero(~X)
                L0=G.T if 'R' in f else G
                A0=np.zeros((1+len(R),)*2,int)
                A0[1:,1:]=L0[np.ix_(R,R)]
                A0[0,1:]=L0[X][:,R].all(0)
                A0[1:,0]=L0[R][:,X].any(1)
                if 'R' in f:A0=A0.T
                assert free(A0,3)
                proj=np.vstack((X,np.eye(n,dtype=int)[R]))
                mat=(3*A0.T+np.eye(len(A0),dtype=int)-1)@proj
                if '+' in f:
                    mat=np.vstack([mat,(B[np.ix_(X,X)].T-1)@np.eye(n,dtype=int)[X]])
            else:
                mat=B[np.ix_(V,V)].T-1
            block=np.zeros((len(mat),N),dtype=int)
            block[:,offset:offset+len(V)]=mat
            L.extend(block)
            b.extend([0]*len(mat))
            offset+=len(V)
    for i,X in enumerate((O,I,~O)):
        block=np.zeros((sum(X),N),dtype=int)
        block[:,:-3]=B[idx][:,X].T
        block[:,i-3]=-1
        L.extend(block);b.extend([0]*len(block))
    val,x,y=lp(c,L,b,E,np.ones(len(E)),exact)
    sigma=np.zeros(n,dtype=object if exact else float)
    np.add.at(sigma,idx,x[:-3])
    return val,sigma,x[-3:]


def profile(A,k,fams=()):
    G,O,I=rooted(A,k)
    h,r,_=hard(G,O,I)
    d,s,p=price(G,O,I)
    print('root',k,'h',h,'D',d,'OZI',*[sum(s[C]) for C in (O,~(O|I),I)],'max O,I,N',*p)
    for family in fams:
        z,_,_=price(G,O,I,family)
        print(','.join(family),z)
    return h,d


FAMS=[('G','O'),('G','Z'),('G','OZ'),('G','O','Z','I','OZ','IZ'),
      ('G','O','Z','I','OZ','IZ','OI')]


LIFT=FAMS[-1]+('@O+','@I+','@OR+','@IR+')
FREE=FAMS[-1]+('@O','@I','@OR','@IR')
PRIME10=(800,837,33,327,650,16,36,332,96,448)
BEST14=(14848,13317,10241,4119,8198,29,186,52,744,208,928,1856,3712,7424)


def anneal(steps=1800):
    collected={}
    scores={}
    def rank(A,p,r):
        key=encode(A)
        if key in scores:
            return scores[key]
        order=np.argsort(-r)
        best=-1.
        for k in order[:3]:
            if r[k] <= sum(r)-1-1e-8:
                continue
            G,O,I=rooted(A,k)
            cost,_,_=price(G,O,I,exact=False)
            if cost>3.000001:
                print('ALERT',key,k,cost)
            pressure,_,_=hard(G,O,I,False)
            if pressure>1/3+1e-8:
                best=max(best,cost)
                collected[(key,int(k))]=(pressure,cost)
            else:
                best=max(best,cost-1+pressure)
        scores[key]=best
        return best
    for n in (10,11,12,14,15,16,17,19,22,25,31):
        search(3,n,39071+n,steps,rank,lambda *_:None)
    print('SA',len(scores),'distinct','hard',len(collected))
    checked=[]
    for (key,k),(_,rough) in sorted(collected.items(),key=lambda item:-item[1][1]):
        A=masks(key)
        p,r=equalizers(A,3)
        assert p!=r and saturated(A,3) and prime(A)
        G,O,I=rooted(A,k)
        h=hard(G,O,I)[0]
        opt,sigma,M=price(G,O,I)
        assert h>Q(1,3) and opt<=3
        mix=price(G,O,I,('G','O'))[0]
        if mix>3:
            big=price(G,O,I,FAMS[-1])[0]
        else:
            big=None
        checked.append((opt,key,k,h,mix,big))
    best=max(checked)
    print('SA hard certified',len(checked),'GO failures',sum(c[4]>3 for c in checked),
          'hull failures',sum(c[5] is not None and c[5]>3 for c in checked))
    print('best',best)
    if any(c[4]>3 for c in checked):
        print('GO kill',max(checked,key=lambda c:c[4]))
    if any(c[5] and c[5]>3 for c in checked):
        print('hull kill',max((c for c in checked if c[5]),key=lambda c:c[5]))
    return checked


def flat_ceiling(G,O,I,exact=True):
    """How large can the sum be under the three price equations alone?"""
    n=len(G)
    Z=~(O|I)
    c=[0]*n+[-1]*3
    eq=np.c_[np.eye(n)+3*G.T,-O.astype(int),-I.astype(int),-Z.astype(int)]
    eq=np.vstack([eq,np.r_[np.ones(n),0,0,0],np.r_[3*I,0,0,0]])
    L=[np.r_[np.zeros(n),0,1,-1],np.r_[np.zeros(n),1,0,-1]]
    res=linprog(c,L,[0,0],eq,[0]*n+[1,1])
    if not res.success:return None
    val,x,_=lp(c,L,[0,0],eq,[0]*n+[1,1],exact)
    return -val,x


def small_certificates():
    A=interval(4)
    O=np.array([0,1,0,0],bool)
    I=np.array([1,0,0,1],bool)
    B=np.eye(4,dtype=int)+3*A
    assert hard(A,O,I)[0]==Q(1,2) and price(A,O,I)[0]==3
    assert flat_ceiling(A,O,I)[0]==Q(11,3)
    for weights,total in (([0,4,2,3],Q(3)),([3,9,3,3],Q(10,3))):
        b=B.T@weights
        assert sum(np.array(weights)[I])*3==sum(weights)
        assert b[0]==b[3] and b[2]>=max(b)
        assert Q(int(sum(b[1:])),sum(weights))==total
    C=lex(A,[A]+[interval(1,0)]*3)
    G,O,I=rooted(C,0)
    assert free(C,3)
    B=3*G+np.eye(6,dtype=int)
    # The separating functional for the seven induced families.
    w=np.array([0,0,28,177,177,149])
    d=B@w+161*I
    assert sum(w[O])==sum(w[I])==177 and sum(w)==531
    assert d.tolist()==[531,615,720,708,624,394]
    parts=[np.ones(6,bool),O,~(O|I),I,~I,~O,O|I]
    for V,a in zip(parts,([0,74,33,0,15,38],[0,31],[0,0],[Q(199,2),0],
                            [0,31,0,0],[0,Q(199,2),0,Q(137,4)],[115,0,31,0])):
        assert min(d[V]+(B[np.ix_(V,V)]-1)@a)>=593
    assert (593-Q(161,3))/177==Q(1618,531)
    assert (28*I+(B-1)@np.array([0,12,8,27,30,29])==11).all()
    # Attainment. Each list holds unnormalized sub-law numerators.
    blocks=([15,0,45,66,63,72],[0,0],[0,0],[0,0],
            [20,0,0,40],[0,0,0,0],[30,0,120,60])
    total=np.zeros(6,dtype=int)
    for V,a in zip(parts,blocks):
        assert max((B[np.ix_(V,V)].T-1)@a)<=0
        total[V]+=a
    assert total.sum()==531 and sum(total[I])==177
    levels=B.T@total
    assert sum(max(levels[V]) for V in (O,I,~O))==1618
    print('six-vertex barrier')
    profile(C,0,FAMS+[LIFT,FREE])
    assert price(G,O,I,LIFT)[0]==Q(1618,531)
    print('C4 flat price ceiling',Q(11,3),'positive example',Q(10,3))


def named():
    from dag_turn3_lab import negative_cuts
    negative_cuts()
    for n in range(4,23,3):
        h,d=profile(interval(n,(n-1)//3),0,FAMS[:1])
        assert h>Q(1,3) and d==3
    for name,q,A in controls()[5:18]:
        if q!=3:continue
        assert free(A,q)
        cases=[rooted(A,k) for k in range(len(A))]
        hs=[hard(*g)[0] for g in cases]
        hard_roots=[k for k,h in enumerate(hs) if h>Q(1,3)]
        ds=[price(*g)[0] for g in cases]
        assert max(ds)<=3
        print(name,'roots',len(A),'max h',max(hs),'hard',len(hard_roots),'max price',max(ds))
        if hard_roots:profile(A,hs.index(max(hs)),FAMS[:1])
    for code,k in ((PRIME10,2),(BEST14,13)):
        A=masks(code)
        assert saturated(A,3) and prime(A)
        p,r=equalizers(A,3)
        assert p!=r
        profile(A,k,FAMS+[LIFT,FREE])
        print('fixed I',price(*rooted(A,k),fixed=True)[0])


def ordered_test(A,k,x,T=None,adaptive=False):
    """Exact minimization in (76) at all demand breakpoints."""
    O=[j for j in range(len(A)) if A[k,j]]
    I=[j for j in range(len(A)) if A[j,k]]
    Z=set(range(len(A)))-set(O)-set(I)-{k}
    if T is None:T=I
    r={z:sum((x[j] for j in T if A[z,j]),Q(0)) for z in Z}
    if adaptive:
        shift=sum(x[j] for j in T)-max(r.values(),default=Q(0))
        for v in set(I)-set(T):
            r[v]=max(Q(0),sum(x[j] for j in T if A[v,j])-shift)
    knots=sorted(set(r.values())|{Q(0)})
    assert len(knots)>1
    F=[sum((x[v] for v in O if any(A[v,z] and r[z]>a for z in Z)),Q(0))
       for a in knots]
    if adaptive:
        F=[f-sum((x[v] for v in r if not r[v] and not any(
            A[v,z] and r[z]>a for z in r)),Q(0)) for f,a in zip(F,knots)]
    threshold=sum(x[j] for j in T)+2*x[k]/3
    # best cost among paths from zero using at most d intervals
    dp={0:(Q(-2),())}
    for _ in range(len(T)):
        new=dp.copy()
        for h,(cost,path) in dp.items():
            for j in range(h+1,len(knots)):
                val=max(cost,F[h]+(knots[h]+2*knots[j])/3)
                if j not in new or val<new[j][0]:
                    new[j]=(val,path+(knots[j],))
        dp=new
    val,path=dp[len(knots)-1]
    return val-threshold,path


def scalar_barrier():
    G=masks((2,12,8,0))
    O=np.array([1,0,0,0],bool)
    I=O[::-1]
    B=np.eye(4,dtype=int)+3*G
    assert free(G,3) and hard(G,O,I)[0]==Q(1,2) and hard(G.T,I,O)[0]==Q(4,7)
    for C,V,Y,b,u in ((B,I,O,Q(5,18),[2,2,-1,3]),(B.T,O,I,Q(17,45),[9,16,-5,10])):
        w=np.array([Q(t,sum(u)) for t in u],object)
        assert min(w)==-Q(1,6) and sum(w[Y])==Q(1,3)
        assert (C@w==1+Q(1,18)+b-3*b*V.astype(int)).all()
    assert price(G,O,I)[0]==Q(49,18)
    print('signed laws, hard both ways, true value',Q(49,18))


def ordered_controls():
    for d in range(1,12):
        n=3*d+1
        A=interval(n,d)
        val,path=ordered_test(A,0,[Q(1,n)]*n)
        assert val==0 and path==tuple(Q(j,n) for j in range(1,d+1))
    print('ordered equality through d=11')
    for A in (lex(interval(4),[interval(4)]*4),lex(interval(7,2),[interval(4)]*7)):
        p,r=equalizers(A,3)
        assert p==r and sum(p)==1 and free(A,3)
        gaps=set(ordered_test(A,k,p)[0] for k in range(len(A)))
        print('full incoming set, tight product',len(A),'gaps',*sorted(gaps))
        from itertools import combinations
        I=np.flatnonzero(A[:,0])
        scores=[]
        for d in range(2,len(I)+1):
            for T in combinations(I,d):
                old=ordered_test(A,0,p,T)[0]
                new,path=ordered_test(A,0,p,T,True)
                assert new<=old
                scores.append((old,new))
        b=Q(1,len(A))
        block=tuple(range(len(A)-4,len(A)))
        assert min(a for a,_ in scores)==4*b/3
        assert min(a for _,a in scores)==0
        assert ordered_test(A,0,p,block,True)==(0,(4*b,))
        print('all nonsingletons',len(scores),'min old',4*b/3,'min adaptive',0)


def signed_checks():
    """Check polynomial identities without assuming a positive solution."""
    import sympy as sp
    count=0
    nonsingular=0
    for name,q,A in controls()[5:]:
        n=len(A)
        if n>32:continue
        assert free(A,q)
        K=sp.eye(n)+q*sp.Matrix(A)-sp.ones(n,n)
        det=int(K.det(method="domain-ge"))
        if det==0:continue
        adj=np.array((det*K.inv(method="DM")).tolist(),dtype=object)
        assert all(int(v)==v for v in adj.flat)
        adj=np.array([int(v) for v in adj.flat],object).reshape(n,n)
        m=n-1
        for k in range(n):
            G,O,I=rooted(A,k)
            o,i=int(O.sum()),int(I.sum())
            keep=np.arange(n)!=k
            a=adj[np.ix_(keep,keep)]
            s=a.sum(0)
            h=a.sum(1)
            t=q*a[I].sum(0)-s
            assert (s==q*a[O].sum(0)).all()
            assert all((int(v)-q*(o-m*int(y)))%q**2==0 for v,y in zip(s,O))
            assert all((int(v)-q*(i-m*int(y)))%q**2==0 for v,y in zip(h,I))
            assert all((int(v)-q*(i-o-m*(int(y)-int(x))))%q**2==0
                       for v,x,y in zip(t,O,I))
            assert (sum(s)-q*q*o*i)%q**3==0
            assert (sum(t)+q*q*i*(o+m-i))%q**3==0
            assert q*sum(s[I])==sum(s) and q*sum(t[I])==sum(t)
            count+=1
            if k!=0:continue
            B=sp.eye(m)+q*sp.Matrix(G)
            R=B.inv(method="DM")
            U=sp.Matrix([int(v) for v in O]); V=sp.Matrix([int(v) for v in I])
            e=sp.ones(m,1)
            P=sum(R); a0=q*(U.T*R*e)[0]; d0=q*(e.T*R*V)[0]
            C=q*q*(U.T*R*V)[0]
            assert int(C.as_numer_denom()[0])%q**(q+1)==0
            L=a0*d0-P*C
            F=(P-1)*(C-1)-(a0-1)*(d0-1)
            assert B.det(method="domain-ge")*F==det and F*sum(s)==det*L
            if L:
                assert R*((d0-C)*e-q*(P-a0)*V)/L==sp.Matrix(h)/sum(s)
                assert R.T*((a0-C)*e-q*(P-d0)*U)/L==sp.Matrix(s)/sum(s)
                nonsingular+=1
    print('signed identities, roots',count,'two-level systems',nonsingular)


if __name__=='__main__':
    small_certificates()
    signed_checks()
    scalar_barrier()
    ordered_controls()
    named()
    anneal()
