"""Turn 6. Scores and cover weights are rational. Floating LPs locate bases only."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import combinations, product, permutations
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr
from dag_lab import equalizers, solve, encode, free
from dag_search import prime, saturated, search
from dag_controls import controls, interval, masks, lex
from dag_turn4_lab import BEST14, PRIME10
from dag_turn5_lab import integers, knots, test_path


def bits(mask):
    while mask:
        j=mask & -mask
        yield j.bit_length()-1
        mask-=j


def edf(items):
    """Finite transitive layers: pairs (g, length)."""
    s=F(0)
    ans=F(-10)
    for g,l in sorted(items,key=lambda item:item[0]-item[1]/3,reverse=True):
        if l:
            ans=max(ans,g+s+2*l/3)
            s+=l
    return ans


class Cut:
    def __init__(self,A,k,x):
        self.k=k
        self.A=A
        self.O=O=list(map(int,np.flatnonzero(A[k])))
        self.I=I=list(map(int,np.flatnonzero(A[:,k])))
        self.Z=Z=sorted(set(range(len(A)))-set(O+I+[k]))
        self.x=x
        self.L=sum(x[j] for j in I)
        self.Q=self.L+2*x[k]/3
        self.high=len(I)>min(len(O),len(Z))
        self.h=tuple(sum((x[j] for j in I if A[v,j]),F(0)) for v in Z)
        self.neigh=P=[sum(1<<j for j,u in enumerate(O) if A[u,v]) for v in Z]
        unions={0}
        for a in P:
            unions|={q|a for q in unions}
        # One representative per Galois closure, even for a zero demand.
        self.cols=tuple(sorted((sum((x[O[j]] for j in bits(U)),F(0)),
                    sum(1<<i for i,a in enumerate(P) if a&U==a)) for U in unions))
        self.canon=[(sum(1<<i for i,v in enumerate(Z) if A[v,j]),x[j]) for j in I]
        assert all(sum((l for m,l in self.canon if m>>v&1),F(0))==h
                   for v,h in enumerate(self.h))
        assert all(self.cost(H)<=sum((x[u] for u in O if not A[j,u]),F(0))
                   for j,(H,l) in zip(I,self.canon))

    def cost(self,H):
        U=0
        for j in bits(H):U|=self.neigh[j]
        return sum((self.x[self.O[j]] for j in bits(U)),F(0))

    def canonical(self,replay=False):
        items=self.canon
        def score(J):return edf([(self.cost(H),l) for H,l in J])
        def merge(i,j):
            return [t for k,t in enumerate(items) if k not in (i,j)]+[
                    (items[i][0]|items[j][0],items[i][1]+items[j][1])]
        can=score(items)
        best=min(((score(a),a) for i,j in combinations(range(len(items)),2)
                  for a in [merge(i,j)]),default=(None,None))
        if replay:
            for val,part in [(can,items),best]:
                if not part:continue
                part=sorted(part,key=lambda a:self.cost(a[0])-a[1]/3)
                verify(self,part,intern("tr",len(part)),val)
            # Internal induced graph with all canonical hits.
            R=self.A[np.ix_(self.I,self.I)]
            cost=self.Q+max(sum((self.x[z] for z in self.Z if self.A[w,z]),F(0))
                            for w in self.I)
            verify(self,items,R,cost)
        return can,best[0]

    def prefix(self):
        x=integers(self.x)
        t,F0,C=knots(self.A,self.k,self.I,x)
        if len(t)<2:return None
        return self.Q+F(test_path(t,F0,C,len(self.I))[0],3*sum(x))

    def integral(self,alpha,M):
        return integral(self.cols,alpha,M,self.L)

    def continuous(self):
        return cont_lp(self.cols,self.h,self.L)


def integral(cols,alpha,M,L):
    # support function integral on [M-L,M]
    best=F(0)
    ans=F(0)
    last=M-L
    for g,H in cols:
        if g>=M:break
        if g>last:
            ans+=best*(g-last)
            last=g
        best=max(best,sum((alpha[j] for j in bits(H)),F(0)))
    return ans+best*(M-last)


def reconstruct(M,rhs,f):
    # Integer coefficient matrix, exact Fraction RHS. Recover the active
    # basis in rational arithmetic. Callers verify every inequality.
    J=np.flatnonzero(abs(f)>1.e-10)
    out=np.full(len(f),F(0),object)
    if not len(J):return out
    I=np.flatnonzero(abs(M@f-np.array(rhs,float))<1.e-8)
    _,_,p=qr(M[np.ix_(I,J)].T,pivoting=True,mode='economic')
    T=I[p[:len(J)]]
    out[J]=solve(M[np.ix_(T,J)].tolist(),[rhs[j] for j in T])
    return out


@lru_cache(None)
def cont_lp(cols,h,L,idle=False):
    """Minimize M for the full L horizon, including empty slots, g>=0.
    Between consecutive g values, columns at or above the next value
    cannot have positive mass, and every remaining tail bound is linear."""
    assert L>0 and cols[0][0]==0 and max(h,default=0)<=L
    levels=sorted(set(g for g,_ in cols))
    levels=[g for g in levels if g>(0 if idle else L)]
    @lru_cache(None)
    def region(i):
        hi=levels[i] if i<len(levels) else None
        chosen=[(g,H) for g,H in cols if hi is None or g<hi]
        t=sorted(set(g for g,H in chosen if g or not idle))
        n=len(chosen)
        mat=[[-(H>>j&1) for _,H in chosen]+[0] for j in range(len(h))]
        mat.extend([[int(g>=z) for g,_ in chosen]+[-1] for z in t])
        mat.append([1]*n+[0])
        M=np.array(mat,dtype=int)
        b=[-v for v in h]+[-v for v in t]+[L]
        c=np.array([0]*n+[1])
        res=linprog(c,M[:-1],np.array(b[:-1],float),M[-1:],np.array(b[-1:],float),
                    method='highs-ds',options={'dual_feasibility_tolerance':1e-9,
                    'primal_feasibility_tolerance':1e-9})
        return hi,chosen,M,b,c,res
    lo,hi=0,len(levels)
    while lo<hi:
        i=(lo+hi)//2
        g,_,_,_,_,res=region(i)
        if res.success and res.fun<=float(g)+1e-9:hi=i
        else:lo=i+1
    for i in sorted(range(len(levels)+1),key=lambda a:abs(a-lo)):
        upper,chosen,M,b,c,res=region(i)
        if not res.success:continue
        if upper is not None and res.fun>float(upper)+1e-7:continue
        try:
            x=reconstruct(M,b,res.x)
        except Exception:
            continue
        if min(x)<0 or M[-1]@x!=L or any(a>v for a,v in zip(M[:-1]@x,b)):continue
        m=x[-1]
        if (upper is not None and m>upper) or (i and m<=levels[i-1]):continue
        yf=np.r_[res.ineqlin.marginals,res.eqlin.marginals]
        y=np.array([F(float(v)).limit_denominator(1000000) for v in yf],object)
        def valid(y):
            return max(y[:-1])<=0 and all(M.T@y<=c) and y@b==m
        if not valid(y):y=reconstruct(M.T,list(map(F,c.tolist())),yf)
        assert valid(y)
        mu=tuple((H,a) for (_,H),a in zip(chosen,x) if a)
        alpha=tuple(-a for a in y[:len(h)])
        if sum(alpha)>0:alpha=tuple(v/sum(alpha) for v in alpha)
        assert sum(alpha)>0 or m==L
        assert sum(a*v for a,v in zip(alpha,h))==integral(cols,alpha,m,L)
        if idle or m>L:
            # Left slope of the integral is strictly positive.
            def left(t):
                return max([F(0)]+[sum(alpha[j] for j in bits(H)) for g,H in cols if g<t])
            assert left(m)>left(m-L)
        return m,mu,alpha
    raise ArithmeticError(('no exact certificate',len(cols),h,L))


def graphs():
    data={n:A for n,q,A in controls()[5:] if q==3}
    return [('Mirror14',data['Mirror14']),('Best14',masks(BEST14)),
            ('Prime10',masks(PRIME10)),('Arc12',data['Arc12']),
            ('Z31',data['Z31']),('Edited31',data['Z31edit']),
            ('C7[C4]',data['C7[C4^7]']),('Mirror10',data['Mirror10'])]+[
            ('interval'+str(d),interval(3*d+1,d)) for d in range(2,9)]


def cuts(A):
    assert free(A,3)
    p,r=equalizers(A,3)
    for rev,(B,w) in enumerate(((A,p),(A.T,r))):
        x=[a/sum(w) for a in w]
        for k in range(len(A)):
            yield rev,Cut(B,k,x)


def first():
    for name,A in graphs():
        vals=Counter()
        sample=None
        gaps=[]
        for rev,C in cuts(A):
            e,mu,alpha=C.continuous()
            can,mg=C.canonical()
            pref=prefix(C)
            vals['all']+=1
            for label,val in [('can',can),('merge',mg),('prefix',pref),('EDF',e)]:
                if val is None:continue
                vals[label]+=int(val<=C.Q)
                vals[label+'<prefix']+=int(val<pref)
            vals['high']+=int(C.high)
            vals['dual1']+=int(e>C.Q and sum(a>0 for a in alpha)==1)
            vals['lift']+=int(len(mu)<len(C.I) and e<=C.Q)
            gaps.append(e-C.Q)
            if e>C.Q and (sample is None or sum(a>0 for a in alpha)>sample[0]):
                sample=(sum(a>0 for a in alpha),rev,C.k,e,C.Q,C.Z,alpha)
        print(name,dict(vals),'range',min(gaps),max(gaps),'witness',sample,flush=True)


def prefix(C):
    x=integers(C.x)
    t,f,c=knots(C.A,C.k,C.I,x)
    if len(t)==1:return None
    val=max(min(3*f[a]+t[a] for a in range(j))+2*t[j] for j in range(1,len(t)))
    cost=F(val,3*sum(x))
    assert cost<=C.prefix()
    return cost


def outdegrees(mode,d):
    if mode=='tr':return tuple(range(d))
    if mode=='cy':
        assert d%3==1
        return ((d-1)//3,)*d
    assert d==5
    return (1,1,1,1,4) if mode=='head' else (0,2,2,2,2)


def intern(mode,d):
    if mode=='tr':return np.tril(np.ones((d,d),int),-1)
    if mode=='cy':return interval(d,(d-1)//3)
    R=np.zeros((5,5),int)
    if mode=='head':
        R[:4,:4]=interval(4)
        R[4,:4]=1
    else:
        R[1:,1:]=interval(4)
        R[1:,0]=1
    return R


def verify(C,parts,R,value):
    L=sum(t for _,t in parts)
    assert L<=C.L and min(t for _,t in parts)>0
    V=[j for j in range(len(C.x)) if j not in C.I]
    d=len(R)
    n=len(V)
    A=np.zeros((n+d,n+d),int)
    A[:n,:n]=C.A[np.ix_(V,V)]
    A[n:,n:]=R
    w=[C.x[j] for j in V]+[l for H,l in parts]
    w[V.index(C.k)]+=C.L-L
    for j,(H,l) in enumerate(parts,n):
        A[j,V.index(C.k)]=1
        for v in bits(H):
            A[V.index(C.Z[v]),j]=1
        for u in C.O:
            if not any(C.A[u,C.Z[v]] for v in bits(H)):A[j,V.index(u)]=1
    assert sum(w)==1 and free(A,3)
    scores=[w[j]+3*sum(w[i] for i in np.flatnonzero(row)) for j,row in enumerate(A)]
    lam=C.x[C.k]+3*sum(C.x[j] for j in C.O)
    assert min(scores[:n])>=lam and min(scores[n:])==lam+3*(C.Q-value)
    return encode(A)


@lru_cache(None)
def discrete(cols,h,L,out):
    """Exact fixed uniform slots. Threshold feasibility by exhaustive memoized recursion."""
    d=len(out)
    def ceil(x):return -(-x.numerator//x.denominator)
    demand=tuple(ceil(d*a/L) for a in h)
    off=tuple(L*(3*d-1-3*r)/(3*d) for r in out)
    costs=sorted({g+c for g,H in cols for c in off})
    def hit(M):
        choices=[]
        for c in off:
            poss=[]
            for g,H in reversed(cols):
                if g+c<=M and not any(H|J==J for J in poss):
                    poss.append(H)
            if not poss:return None
            choices.append(tuple(poss))
        avail=[0]*(d+1)
        for j in range(d-1,-1,-1):
            mask=0
            for a in choices[j]:mask|=a
            avail[j]=tuple((mask>>v&1)+(avail[j+1][v] if j+1<d else 0) for v in range(len(h)))
        @lru_cache(None)
        def dfs(j,b):
            if j==d:return () if not any(b) else None
            if any(a>c for a,c in zip(b,avail[j])):return None
            forced=sum(1<<v for v,a in enumerate(b) if a==d-j)
            active=sum(1<<v for v,a in enumerate(b) if a)
            options={H&active:H for H in choices[j] if H&forced==forced}
            for mask,H in sorted(options.items(),key=lambda t:-t[0].bit_count()):
                result=dfs(j+1,tuple(a-(mask>>v&1) for v,a in enumerate(b)))
                if result is not None:return (H,)+result
            return None
        return dfs(0,demand)
    lo,hi=0,len(costs)-1
    while lo<hi:
        mid=(lo+hi)//2
        if hit(costs[mid]) is None:lo=mid+1
        else:hi=mid
    ans=hit(costs[lo])
    assert ans is not None and (not lo or hit(costs[lo-1]) is None)
    return costs[lo],ans


def uni(C,mode,d,vary=False):
    out=outdegrees(mode,d)
    assert tuple(intern(mode,d).sum(1))==out
    ls={C.L}
    if vary:
        ls.update(a*d/j for a in C.h for j in range(1,d+1) if max(C.h)<=a*d/j<=C.L)
    return min((v,L,J) for L in ls for v,J in [discrete(C.cols,C.h,L,out)])


def compare(C,vary=False):
    modes=[('cy',4),('cy',7),('head',5),('tail',5)]
    tr=min((uni(C,'tr',d,vary),d) for d in range(1,max(2,len(C.I))))
    data={f'{mode}{d}':uni(C,mode,d,vary) for mode,d in modes}
    for mode,d in modes:
        v,L,J=data[f'{mode}{d}']
        verify(C,[(H,L/d) for H in J],intern(mode,d),v)
    (v,L,J),d=tr
    verify(C,[(H,L/d) for H in J],intern('tr',d),v)
    return tr,data


def anneal(steps=650):
    """Rank freely mutated two-sided primes by high-root degree advantage and game value."""
    for n in (10,11,12,13,14,15,16,17):
        def score(A,p,r):
            i=A.sum(0)
            o=A.sum(1)
            z=n-1-i-o
            return 1/sum(p)+0.012*max(np.max(i-np.minimum(o,z)),np.max(o-np.minimum(i,z)))
        def visit(A,p,r):
            i=A.sum(0)
            o=A.sum(1)
            if np.any((i>np.minimum(o,n-1-i-o))|(o>np.minimum(i,n-1-i-o))):
                pool.append((score(A,p,r),encode(A)))
        pool=[]
        search(3,n,8730+n,steps,score,visit)
        used=set()
        for _,rows in sorted(pool,reverse=True):
            A=masks(rows)
            p,r=equalizers(A,3)
            if sum(p) in used:continue
            assert p!=r and prime(A) and saturated(A,3)
            used.add(sum(p))
            yield 'SA'+str(n)+'-'+str(len(used)),A
            if len(used)==2:break


def summary(seq,high=False,vary=False):
    total=Counter()
    examples={}
    for name,A in seq:
        counts=Counter()
        for rev,C in cuts(A):
            if high and not C.high:continue
            counts['all']+=1
            counts['high']+=C.high
            can,mg=C.canonical(True)
            B=prefix(C)
            E,mu,alpha=C.continuous()
            counts['a'+str(sum(a>0 for a in alpha))]+=1
            if E<=C.Q:
                atoms=sorted(((a,b) for a,b in mu if a),key=lambda a:C.cost(a[0])-a[1]/3)
                finite=edf([(C.cost(H),l) for H,l in atoms])
                assert finite<E
                verify(C,atoms,intern("tr",len(atoms)),finite)
            (tr,d),data=compare(C,vary)
            counts['merge_tests']+=int(mg is not None)
            for key,v in [('can',can),('merge',mg),('edf',E),('prefix',B),('tr',tr[0])]:
                if v is None or (key=="tr" and len(C.I)==1):continue
                counts[key+'Q']+=int(v<=C.Q)
                counts[key+'P']+=int(v<B)
            for key,(v,L,H) in data.items():
                counts[key+'P']+=int(v<B)
                counts[key+'E']+=int(v<E)
                counts[key+'T']+=int(v<tr[0])
                if len(H)>=len(C.I):continue
                counts[key+'s']+=1
                counts[key+'sP']+=int(v<B)
                counts[key+'sT']+=int(v<tr[0])
                counts[key+'sQ']+=int(v<=C.Q)
                for tag,test in [('P',v<B),('T',v<tr[0]),('both',v<min(B,tr[0]))]:
                    if test and (key,tag) not in examples:
                        examples[key,tag]=(name,rev,C.k,encode(A),C.I,C.O,C.Z,v,L,H,C.Q,B,E,tr[0])
        print(name,dict(+counts),flush=True)
        total+=counts
    print('Total',dict(+total))
    for k,v in examples.items():print('Saving',k,v)


def residual_bases(m):
    """Fix a shortest induced cycle. Enumerate remaining pairs and quotient by relabeling."""
    seen=set()
    P=np.array(list(permutations(range(m))))
    for length in range(4,m+1):
        mat=np.zeros((m,m),int)
        mat[:length,:length]=interval(length)
        pairs=[(u,v) for u,v in combinations(range(m),2) if v>=length]
        for a in product(range(3),repeat=len(pairs)):
            for (u,v),b in zip(pairs,a):
                mat[u,v]=int(b==1)
                mat[v,u]=int(b==2)
            if not saturated(mat,3):continue
            if encode(mat) in seen:continue
            for rows in mat[P[:,:,None],P[:,None,:]]@(1<<np.arange(m)):
                seen.add(tuple(map(int,rows)))
            yield mat.copy()


def assemble(B,d,labels):
    n=2*d+1+len(B)
    D=np.zeros((n,n),int)
    for i in range(2*d+1):D[i,i+1:min(2*d+1,i+1+d)]=1
    D[2*d+1:,2*d+1:]=B
    for i,j in enumerate(labels,2*d+1):
        D[i,:j]=1
        D[d+j:2*d+1,i]=1
    return D


def residual(limit=6):
    for m in range(4,limit+1):
        bases=list(residual_bases(m))
        for d in (2,3):
            best=None
            row=Counter()
            for B in bases:
                # Factor once on the B block, or directly solve the parent.
                for labels in product(range(1,d+1),repeat=m):
                    if len(set(labels))!=d:continue
                    D=assemble(B,d,labels)
                    row['all']+=1
                    assert saturated(D,3)
                    if not prime(D):continue
                    row['prime']+=1
                    n=len(D)
                    W=np.eye(n,dtype=int)+3*D
                    p=solve(W.tolist(),[1]*n)
                    if min(p)<=0:continue
                    r=solve(W.T.tolist(),[1]*n)
                    if min(r)<=0:continue
                    assert sum(p)==sum(r)
                    row['positive']+=1
                    val=1/sum(p)
                    assert val<1
                    if best is None or val>best[0]:best=(val,encode(B),labels,encode(D))
            print('B',m,d,len(bases),dict(row),best,flush=True)


def identities(A):
    p,r=equalizers(A,3)
    assert saturated(A,3)
    for B,x,y in [(A,p,r),(A.T,r,p)]:
        x=[v/sum(x) for v in x]
        y=[v/sum(y) for v in y]
        n=len(A)
        def weight(U):return sum((x[j] for j in U),F(0))
        def gaps(U):return sum((x[j]*x[k] for j,k in combinations(U,2)
                                if not B[j,k] and not B[k,j]),F(0))
        balance=F(0)
        for k in range(n):
            C=Cut(B,k,x)
            I,O,Z=C.I,C.O,C.Z
            f,g=gaps(I),gaps(O)
            delta=C.L-weight(O)
            e=F(0)
            for w,(H,a) in zip(I,C.canon):
                s=weight(u for u in I+Z if B[w,u])
                assert C.cost(H)==(2*x[k]+a)/3+s
                assert C.cost(H)==weight(u for u in O if not B[w,u])
                assert (3*sum(y[Z[j]] for j in bits(H))+y[w]+3*sum(y[u] for u in I if B[u,w])
                        ==x[k]+3*weight(O))
                e+=x[w]*weight(u for u in Z if B[w,u])
            balance+=x[k]*(e-f-g+delta**2/2+x[k]*delta/6)
        assert not balance


def check_barriers():
    # Exact small incidence tests (cost,mask).
    pairs=[set(p) for p in combinations(range(6),2)]
    assert len(pairs)==15 and all(sum(q<=p for q in pairs)==1 for p in pairs)
    cols=((F(0),0),(F(1,4),1),(F(2,5),2),(F(13,20),3))
    assert integral(cols,(F(2,5),F(3,5)),F(1),F(1))==F(14,25)
    for m in range(1,8):
        L=F(2**m-1)
        cols=tuple((F(j),j) for j in range(int(L)+1))
        alpha=tuple(F(2**k) for k in range(m))
        assert integral(cols,alpha,L+F(1,2),L)==L*L/2
        for v in range(m):
            assert sum(F(1,2) if j in (0,int(L)) else F(1)
                       for _,j in cols if j>>v&1)==L/2
    cols=tuple((F(g),m) for m,g in enumerate((0,26,44,70)))
    h=(F(50),F(58))
    M,mu,alpha=cont_lp(cols,h,F(100))
    # Feasible at 102. No transitive cover with two positive layers.
    assert M<=102
    layers=[(3,32),(2,26),(1,18),(0,24)]
    assert all(sum(a for H,a in layers if H>>j&1)>=b for j,b in enumerate(h))
    assert max(cols[H][0]+sum(a for _,a in layers[:j+1])
               for j,(H,_) in enumerate(layers))==102
    assert min(70+2*h[0]/3,26+h[1]+2*h[0]/3,44+h[0]+2*h[1]/3)>102
    assert 3*(26+100-102)>100-h[1] and 3*(44+100-102)>100
    assert 2*12<30 and 36>32
    for d in range(1,100,3):assert 3*((d+2)//3)>d
    # Matching example, four demands. Optima at fixed d for uniform slots.
    cols=tuple(sorted((F(H.bit_count()),H) for H in range(16)))
    h=(F(1,4),)*4
    assert discrete(cols,h,F(1),outdegrees('cy',4))[0]==F(5,3)
    assert discrete(cols,h,F(1),outdegrees('tr',4))[0]==F(23,12)
    assert cont_lp(cols,h,F(1))[0]==2
    # The two-vertex interior is acyclic, while the mixed cycle has length four.
    R=np.zeros((4,4),int)
    R[0,1]=R[1,2]=R[2,3]=R[3,0]=1
    assert free(R,3) and not free(R,4)
    for name,q,A in controls()[:5]:assert not free(A,q)


def fourier():
    import sympy as sp
    t,c=sp.symbols('t c')
    P=(7*t**3+3*t**6+12/t+6/t**4+2/t**7)/30
    U=(1+P)*(1-t)*(1+2*t)/(1+t+t**2)
    f=64*c**6-32*c**5-120*c**4+72*c**3+52*c**2-44*c+9
    assert not sp.factor((U+U.subs(t,1/t))/2+((1-c)*f/15).subs(c,(t+1/t)/2))
    assert sp.count_roots(f,-1,1)==0 and f.subs(c,0)>0
    ends=[-1,0,sp.Rational(1,2),sp.Rational(3,4),1]
    for a,b in zip(ends,ends[1:]):
        coeff=sp.Poly(sp.cancel((1+t)**6*f.subs(c,(a+b*t)/(1+t))),t)
        assert min(coeff.all_coeffs())>0
    Z=sp.Matrix(interval(7).tolist())
    B=sp.eye(7)+3*(Z+Z**2)
    T=(2*sp.eye(7)+Z+Z**2)*B
    D=8*sp.ones(7)-T-T.T
    assert [D[:j,:j].det() for j in range(1,8)]==[4,15,36,84,52,7,0]
    a=sp.Matrix(sp.symbols('x0:4'))
    Z=sp.Matrix(interval(4).tolist())
    assert sp.expand((a.T*(sp.eye(4)+Z)*(sp.eye(4)+3*Z)*a)[0]-2*sum(a)**2+
                     (a[0]-a[2])**2+(a[1]-a[3])**2)==0


def j_screen(seq):
    rng=np.random.default_rng(291)
    total=0
    for name,A in seq:
        for D in (A,A.T):
            n=len(D)
            B=np.eye(n,dtype=np.int64)+3*D
            weights=rng.integers(1,1001,(100,n))
            weights[0]=1
            t=weights@B.T
            m=np.column_stack([t[:,row>0].min(axis=1) for row in B])
            J=(weights*(t+m)).sum(1)-2*weights.sum(1)**2
            # Raw screen on a finite sample. No universal J inequality assumed.
            assert J.max()<=0,(name,weights[J.argmax()],J.max())
            total+=len(J)
    print('J sample',total)
    for name,q,D in controls()[:5]:
        if q==3:
            s=1+3*D.sum(1)
            assert 2*s.sum()>2*len(D)**2


def focused(sa):
    for name,A in graphs()+sa:identities(A)
    name,A=next(p for p in sa if p[0]=='SA17-1')
    print('SA17-1',encode(A))
    p,_=equalizers(A,3)
    C=Cut(A,10,[x/sum(p) for x in p])
    v,L,J=uni(C,'cy',4,True)
    tr,d=min((uni(C,'tr',d,True),d) for d in range(1,len(C.I)))
    assert tr[0]<v<prefix(C)
    print('C4 separation',C.I,C.Z,C.Q,prefix(C),v,L,J,tr,d)
    print('cy surgery',verify(C,[(H,L/4) for H in J],intern('cy',4),v))
    print('tr surgery',verify(C,[(H,tr[1]/d) for H in tr[2]],intern('tr',d),tr[0]))
    C=next(C for j,C in cuts(A) if not j and C.k==8)
    v,L,J=uni(C,'tail',5)
    assert len(set(J[1:]))==1
    verify(C,[(J[0],L/5),(J[1],4*L/5)],intern('tr',2),v)
    print('tail collapse',C.Q,v,L,J)
    # Optimizing the common slot length on every named and sampled saving cut.
    tally=Counter()
    for name,A in graphs()+sa:
        for rev,C in cuts(A):
            if name.startswith('SA') and not C.high:continue
            if len(C.I)<=4:continue
            B=prefix(C)
            # Upper bound on the best transitive value, used for early stopping.
            tr=min(uni(C,'tr',j)[0] for j in range(1,len(C.I)))
            for mode,d in [('cy',4),('cy',7),('head',5),('tail',5)]:
                if d>=len(C.I):continue
                cost,L,H=uni(C,mode,d,True)
                verify(C,[(J,L/d) for J in H],intern(mode,d),cost)
                tally['comparisons']+=1
                if cost<B:tally['improve prefix']+=1
                if cost<tr:
                    best,j=min((uni(C,'tr',j,True),j) for j in range(1,len(C.I)))
                    verify(C,[(J,best[1]/j) for J in best[2]],intern('tr',j),best[0])
                    if cost<best[0]:tally['improve tr']+=1
    print('vary uniform mass',dict(tally))



@lru_cache(None)
def deficit(cols,h,L,Q):
    """Largest normalized separating deficit at Q, when strictly positive."""
    sel=tuple((g,H) for g,H in cols if g<Q)
    t=sorted({g for g,H in sel})
    M=[[-(H>>j&1) for _,H in sel]+[-1] for j in range(len(h))]
    M+=[[int(g>=v) for g,H in sel]+[0] for v in t]
    M=np.array(M+[[1]*len(sel)+[0]],int)
    b=[-v for v in h]+[Q-v for v in t]+[L]
    c=[0]*len(sel)+[1]
    res=linprog(c,M[:-1],np.array(b[:-1],float),M[-1:],np.array(b[-1:],float),
                method='highs-ds',options={'dual_feasibility_tolerance':1e-9,
                                          'primal_feasibility_tolerance':1e-9})
    assert res.success
    w=reconstruct(M,b,res.x)
    assert min(w)>=0 and all(M[:-1]@w<=b[:-1]) and M[-1]@w==L
    a=tuple(F(-float(q)).limit_denominator(10**6) for q in res.ineqlin.marginals[:len(h)])
    assert min(a)>=0 and sum(a)==1 and w[-1]>0
    assert sum(x*y for x,y in zip(a,h))-integral(cols,a,Q,L)==w[-1]
    return w[-1],a


def separating(seq,high=False):
    counts=Counter()
    for name,A in seq:
        first=True
        for rev,C in cuts(A):
            if high and not C.high:continue
            m,mu,alpha=C.continuous()
            assert all(C.neigh)
            if m==C.L:
                alt=cont_lp(C.cols,C.h,C.L,True)[0]
                assert alt<=m
                counts['idle_improves']+=int(alt<m)
            if m<=C.Q:
                counts['pass']+=1
                counts['small_support']+=int(sum(H!=0 for H,a in mu)<len(C.I))
                continue
            gap,a=deficit(C.cols,C.h,C.L,C.Q)
            counts[sum(x>0 for x in a)]+=1
            if first:
                print('max deficit',name,rev,C.k,gap,[(z,str(t)) for z,t in zip(C.Z,a) if t])
                first=False
    print('Deficits',dict(counts))



def reweight(C,R,J):
    """Fixed incidence. The variable-total version of (100), with exact dual."""
    d=len(J)
    B=np.eye(d,dtype=int)+3*R
    g=[C.cost(a) for a in J]
    mat=[[-(H>>v&1) for H in J]+[0] for v in range(len(C.h))]
    mat += [[1]*d+[0]]
    mat += [list(3-row)+[-3] for row in B]
    M=np.array(mat,int)
    b=[-a for a in C.h]+[C.L]+[-3*a for a in g]
    c=[0]*d+[1]
    res=linprog(c,M,np.array(b,float),method='highs-ds')
    assert res.success
    x=reconstruct(M,b,res.x)
    assert min(x)>=0 and all(M@x<=b)
    y=np.array([F(float(a)).limit_denominator(10**7) for a in res.ineqlin.marginals],object)
    if not (max(y)<=0 and all(M.T@y<=c) and y@b==x[-1]):
        y=reconstruct(M.T,list(map(F,c)),res.ineqlin.marginals)
    assert max(y)<=0 and all(M.T@y<=c) and y@b==x[-1]
    alpha,pi=-y[:len(C.h)],-3*y[-d:]
    assert sum(pi)==1
    penalty=max([F(0)]+[sum(alpha[j] for j in bits(H))+(B.T@pi)[k]/3-1
                         for k,H in enumerate(J)])
    assert alpha@C.h+pi@g-C.L*penalty==x[-1]
    active=np.flatnonzero(x[:-1]>0)
    # A dropped row was constrained in this LP. Record actual value separately.
    val=max(g[k]+sum(x[:-1])-(B@x[:-1])[k]/3 for k in active)
    verify(C,[(J[k],x[k]) for k in active],R[np.ix_(active,active)],val)
    return x[-1],val,tuple(x[:-1]),tuple(alpha),tuple(pi)


def priced():
    A=dict(graphs())['Z31']
    C=next(cuts(A))[1]
    print('Z31 fixed',C.Q,prefix(C),C.continuous()[0],C.canonical())
    for mode,d in [('tr',5),('cy',4),('cy',7),('head',5),('tail',5)]:
        val,L,J=uni(C,mode,d,True)
        print('Z31 pricing',mode,d,val,J,reweight(C,intern(mode,d),J))
    R=A[np.ix_(C.I,C.I)]
    base=tuple(H for H,l in C.canon)
    print('Z31 induced',reweight(C,R,base))
    cases=[]
    for i,j in combinations(range(len(R)),2):
        keep=[a for a in range(len(R)) if a not in (i,j)]
        T=np.zeros((len(R)-1,len(R)-1),int)
        T[:-1,:-1]=R[np.ix_(keep,keep)]
        T[-1,:-1]=R[i,keep]&R[j,keep]
        T[:-1,-1]=R[keep,i]|R[keep,j]
        assert free(T,3)
        bits0=tuple(base[k] for k in keep)+(base[i]|base[j],)
        cases.append((reweight(C,T,bits0)[0],i,j))
    print('Z31 best constrained merge',min(cases))


if __name__=='__main__':
    check_barriers()
    fourier()
    priced()
    sample=list(anneal())
    print('SA parents',len(sample))
    summary(graphs())
    summary(sample,True)
    first()
    separating(graphs())
    separating(sample,True)
    j_screen(graphs()+sample+[(n,A) for n,q,A in controls() if n in ('nested','C5[C5,C5,1,1,1]-e')])
    residual()
    focused(sample)
    print('Exact checks complete')
