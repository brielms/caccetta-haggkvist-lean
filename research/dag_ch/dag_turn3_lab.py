"""Turn 3 exact checks."""
from fractions import Fraction as F
from math import lcm
import numpy as np
from dag_controls import masks, interval, lex
from dag_lab import equalizers, saturated, solve

V = [F(t,2107) for t in (1,-27,729,-720,477,-237,78)]
CYCLE = interval(7,2)


def seed():
    a = masks((48,5,128,70,544,524,19,337,75,270))
    S = np.zeros((10,10),dtype=int)
    S[:5,5:] = np.eye(5)
    S[5:,:5] = 1-np.eye(5)
    A = lex(a,[interval(1,0),S]+[interval(1,0)]*8)
    assert saturated(A,3)
    p,r = equalizers(A,3)
    w = np.array(p, dtype=object)
    assert sum(w) == F(6831017,5992373)
    M = (np.eye(19,dtype=int)+3*A)*w
    D = 3*sum(w)-2-(M.T@w)/w
    assert D[6]+1 == F(58965727,29961865)
    assert (M@D)[6] == -F(38292804145698,897713354278225)
    assert (M@D)[6]+F(3,2)*(sum(w)-1)**2==-F(11918163193098,897713354278225)
    return F(1), w, w.copy(), M, D


def wrap(state):
    t,w,atom,M,D = state
    d = sum(w)-t
    W = 3*((500*(t+(1-V[0]+V[5])*d)-(1-V[0]+V[2])-1)//3)+1
    u = (t+(1-V[0]+V[5])*d)/(W+1-V[0]+V[2])
    c = t+(1-V[0])*d-V[2]*u
    x = [c+V[i-2]*d+V[i]*u for i in range(7)]
    assert x[2]==t+d and x[0]==(W+1)*u
    y = x.copy()
    y[2]=t
    y[0]=W*u
    I = [0,1,3,4,5,6]
    n = len(w)
    mass = np.append(w,[x[i] for i in I])
    sizes = np.append(atom,[u]+[x[i] for i in I[1:]])
    R = np.full((n+6,n+6),F(0),dtype=object)
    R[:n,:n]=M
    for b,i in enumerate(I,n):
        R[b,b]=y[i]
        if CYCLE[i,2]:
            R[b,:n]=3*w
        if CYCLE[2,i]:
            R[:n,b]=3*x[i]
        for j,k in enumerate(I,n):
            if CYCLE[i,k]:
                R[b,j]=3*x[k]
    assert all(v==7*c for v in R.sum(1))
    DD=np.append(D+t-x[4],[y[i]-y[(i+2)%7]+(3*u if not i else 0) for i in I])
    assert all(DD==3*sum(mass)-14*c-(R.T@mass)/mass)
    return 7*c, mass, sizes, R, DD


def metrics(state):
    t,w,atom,M,D=state
    z=t+D
    b=M@(D*D/z)-M@D
    T=(M-np.diag(atom))/(z-atom)[:,None]
    g=b+T@b
    L,H=np.where(D<=0)[0],np.where(D>0)[0]
    N=np.diag(z[H])-M[np.ix_(H,H)]
    den=lcm(*(v.denominator for v in N.flat))
    inv=solve([[int(v*den) for v in row] for row in N],list(b[H]*den))
    r=b[L]+M[np.ix_(L,H)]@inv
    a3=(1-sum(w/z))*t*t
    return g.max(),r.max(),a3,b.max(),b[6],D[6]


def crossing():
    t,w,a,M,D = seed()
    d = sum(w)-t
    f = (M@D)[6]
    end = 3578
    # For all the specified W choices, u is between 1/500 and 21/10000,
    # and after five levels it is at most 1/500 + 10^-8.
    U = F(21,10000)
    assert (d/7**end + U/6/7**(end-5)
            + (F(1,500)+F(1,10**8))/6 < F(1,3000)+F(1,10**6))
    drop = (F(945,2)*(d-F(1,3000)-F(1,10**6))+F(63,2)*end/500)/301
    fmax = f+F(146,100)*(d*d*F(49,48)+2*d*U/6*F(7,6)+end*(U/6)**2)
    fmax += F(406,1000)*end*U**2
    assert D[6]-drop < -F(24,10**6) and fmax < -F(6,1000)
    extra=F(63,2)*22/(301*500)
    assert 4*(drop+extra-D[6])>38*(F(1,3000)+F(1,10**6))
    print('layer 3578 root bounds: Z-t < -24/10^6, F < -6/1000')


def prefix():
    state=seed()
    for k in range(9):
        g,r,a3,b,b6,d6=metrics(state)
        assert g<0 and r<0 and a3>0
        print('layer',k,'integer lower bounds on 1000 times scaled margins',
              *[v*1000//1 for v in (-g,-r,a3)])
        if k < 8:
            state=wrap(state)
    crossing()


def separation(A,q,w,O,I):
    n=len(w)
    J=[i for i in range(n) if i not in I]
    W=sum(w)
    assert min(w)>0 and set(I).isdisjoint(O)
    assert q*sum(w[i] for i in O)==W and q*sum(w[i] for i in I)>W
    front=set(O)
    for _ in range(q-2):
        front={int(j) for i in front for j in np.flatnonzero(A[i])}
        assert front.isdisjoint(I)
    score=[w[i]+q*sum(w[j] for j in np.flatnonzero(row)) for i,row in enumerate(A)]
    return q*W-min(score)-(q-1)*min(score[i] for i in J)


def negative_cuts():
    from dag_controls import controls
    from dag_lab import free
    for name,q,A in controls()[:5]:
        n=len(A)
        eps=F(1+q*int(A[0].sum()),n)-1
        assert eps>0
        if q==3:
            rest=[1-eps/5,1+eps/5]
        else:
            rest=[1-7*eps/41,1+5*eps/41,1+2*eps/41]
        G=lex(interval(q,1)-np.eye(q,dtype=int,k=1-q),
              [A]+[interval(1,0)]*(q-1))
        assert not free(G,q)
        gap=separation(G,q,[F(1,n)]*n+rest,list(range(n)),[len(G)-1])
        assert gap==-eps
        print('forbidden control',name,'separator margin',gap)


def trial(A,q,p,k):
    # Remove a root and put exactly 1/q on its old successors.
    keep=[j for j in range(len(A)) if j!=k]
    O=[i for i,j in enumerate(keep) if A[k,j]]
    I=[i for i,j in enumerate(keep) if A[j,k]]
    Z=[i for i in range(len(keep)) if i not in O and i not in I]
    if not O or not I:
        return None
    P=sum(p)
    massI=sum(p[keep[i]] for i in I)/(P-p[k])
    one=F(1,q)
    if Z:
        massI=max(one+(1-2*one)/100,min(1-one-(1-2*one)/100,massI))
    else:
        massI=1-one
    w=[F(0) for i in keep]
    for part,total in [(O,one),(I,massI),(Z,1-one-massI)]:
        if part:
            scale=total/sum(p[keep[i]] for i in part)
            for i in part:
                w[i]=scale*p[keep[i]]
    return separation(A[np.ix_(keep,keep)],q,w,O,I)


def cut_stress():
    from dag_controls import controls
    from dag_lab import free
    from dag_search import search, prime
    import json
    from pathlib import Path
    from collections import Counter
    counts=Counter()
    seen=set()
    def check(A,q,label):
        p,r=equalizers(A,q)
        if label!='named':
            assert saturated(A,q) and prime(A) and p!=r
        assert free(A,q)
        counts[label,'graphs']+=1
        # Choose the root with largest predecessor excess, using integer ties.
        inc=A.T @ np.array(p,dtype=object)
        roots=range(len(A)) if label=='named' else [max(range(len(A)),key=lambda i:q*inc[i]+p[i])]
        for k in roots:
            gap=trial(A,q,p,k)
            if gap is not None:
                counts[label,'cuts']+=1
                assert gap>0, (label,A.tolist(),gap)
    for name,q,A in controls()[5:]:
        check(A,q,'named')
    for q,rows in json.loads(Path('dag_search.json').read_text())['keys']:
        A=masks(rows)
        seen.add((q,len(A),np.packbits(A).tobytes()))
        check(A,q,'archive')

    def score(A,p,r):
        k=int(np.argmax(3*(A.T@p)+p))
        I,O=A[:,k].astype(bool),A[k].astype(bool)
        Z=~(I|O)
        Z[k]=False
        if not I.any() or not O.any() or not Z.any():
            return -5.
        b=max(1/3+1/300,min(2/3-1/300,p[I].sum()/(p.sum()-p[k])))
        w=np.zeros(len(p))
        for a,v in ((O,1/3),(I,b),(Z,2/3-b)):
            w[a]=p[a]*v/p[a].sum()
        B=w+3*A@w
        return min(B[I|O|Z])+2*min(B[O|Z])-3

    def visit(A,p,r):
        key=(3,len(A),np.packbits(A).tobytes())
        if key not in seen:
            seen.add(key)
            check(A,3,'fresh')
    for n in (10,11,12,14,15,16,17,19,22,25,31):
        search(3,n,59137+n,1800,score,visit)
    print('separator checks',sorted(counts.items()))


def energy_check():
    import sympy as sp
    # The one-arc formulas on a deliberately forbidden triangle.
    A=sp.Matrix(interval(3))
    K=sp.eye(3)+3*A-sp.ones(3)
    H=K.inv()
    loss=1/H[1,0]
    C=K+sp.ones(3)
    C[0,1]-=loss
    x=H[:,0]/sum(H[:,0])
    y=H[1,:].T/sum(H[1,:])
    assert min(x)>0 and min(y)>0 and x!=y and C*x==C.T*y==sp.ones(3,1)
    X=sp.diag(*x)
    a=(C-sp.eye(3))/3
    Fg=sp.ones(3)-sp.eye(3)-a-a.T
    g=Fg*x
    z=x+3*g
    D=z-sp.ones(3,1)
    U=[i for i in range(3) if D[i]>0]
    N=sp.diag(*z)-C*X
    u=sp.zeros(3,1)
    for i,v in zip(U,N.extract(U,U).inv()*D.extract(U,[0])):
        u[i]=v
    v=sp.ones(3,1)-u
    energy=(v.T*X*N*v)[0]
    def variation(M):
        return sum(M[i,j]*x[i]*x[j]*(v[i]-v[j])**2 for i in range(3) for j in range(3))
    gap=variation(Fg)/2
    assert 2*energy/3==sum(x[i]*z[i]*v[i]**2 for i in range(3))-(x.dot(v))**2-gap
    assert variation(a)==sum(x[i]*D[i]*u[i]*(sp.Rational(2,3)-u[i]) for i in U)
    assert energy==-2*sum(x[i]*D[i]*u[i] for i in U)<0
    clock=sum(x[i]/z[i] for i in range(3))
    assert clock==1+sum(x[i]*D[i]**2/z[i] for i in range(3))>1
    print('triangle loss',loss,'A3',clock,'Green',energy)


def fixed_mass_barrier():
    from dag_lab import free, prime
    G=masks((24,228,192,18,38,68,129,1))
    I=[1,6]
    O=[0,7]
    w=np.array([450,171,59,30,300,150,370,90])
    W=sum(w)
    assert free(G,3) and prime(G)
    v=w+3*(G@w)
    every=separation(G,3,w,O,I)
    fixed=3*W-min(v[I])-2*min(np.delete(v,I))
    assert every==549 and fixed==-4
    law=np.array([1,0,1,0,1,0,0,1])
    assert sum(law)==4 and not sum(law[I]) and max(law+3*G.T@law)<=4
    print('fixed dual mass barrier',v.tolist(),'correct slack',every,'fixed slack',fixed)


def discrete_clock():
    g=lex(interval(4),[interval(4)]+[interval(1,0)]*3)
    p,r=equalizers(g,3)
    assert p==r and sum(p)==1
    gap=[(1-x)/3 for x in p]
    cond=[1/(1+2*gap[i])+sum(p[j]/(1+2*gap[j]) for j in range(len(p))
            if g[i,j]+g[j,i]) for i in range(len(p))]
    assert cond[0]==F(40,39) and sum(x*c for x,c in zip(p,cond))==1
    print('conditional clock',cond[0])


def run_checks():
    fixed_mass_barrier()
    discrete_clock()
    prefix()
    energy_check()
    negative_cuts()
    cut_stress()


class Box:
    """Closed rational intervals. Only the small prefix needs interval arithmetic."""
    def __init__(self,l,r=None):
        self.l=F(l)
        self.r=F(l if r is None else r)
        assert self.l <= self.r

    def __add__(self,b):
        if not isinstance(b,Box): b=Box(b)
        return Box(self.l+b.l,self.r+b.r)
    __radd__=__add__

    def __neg__(self):
        return Box(-self.r,-self.l)

    def __sub__(self,b):
        return self+(-b)

    def __rsub__(self,b):
        return -self+b

    def __mul__(self,b):
        if not isinstance(b,Box): b=Box(b)
        p=[self.l*b.l,self.l*b.r,self.r*b.l,self.r*b.r]
        return Box(min(p),max(p))
    __rmul__=__mul__

    def sq(self):
        a,b=self.l**2,self.r**2
        return Box(0 if self.l<=0<=self.r else min(a,b),max(a,b))


def boxwrap(state,u):
    t,d,w,atom,M,D,Flo=state
    xdev=[(1-V[0]+V[i-2])*d+(V[i]-V[2])*u for i in range(7)]
    x=[t+b for b in xdev]
    eps=[u,Box(0),d]+[Box(0)]*4
    ydev=[a-b for a,b in zip(xdev,eps)]
    y=[t+b for b in ydev]
    tnew=7*(t+(1-V[0])*d-V[2]*u)
    I=[0,1,3,4,5,6]
    w2=w+[x[i] for i in I]
    at2=atom+[u]+[x[i] for i in I[1:]]
    M2=[row+[3*x[i] if CYCLE[2,i] else Box(0) for i in I] for row in M]
    for i in I:
        M2.append([3*a if CYCLE[i,2] else Box(0) for a in w]+
                  [y[i] if i==j else 3*x[j] if CYCLE[i,j] else Box(0) for j in I])
    def deviation(i):
        j=(i+2)%7
        return ((V[i-2]-V[j-2]+2*(i==2)+(j==2))*d+
                (V[i]-V[j]+2*(i==0)+(j==0))*u)
    D2=[h-xdev[4] for h in D]+[deviation(i) for i in I]

    def correction(i):
        a,b,c=ydev[i],xdev[(i+1)%7],xdev[(i+2)%7]
        # Formula (39), with invariant weights 1,3,3.
        sq=((a-b).sq()+(b-c).sq()+(a-c).sq())*F(1,2)
        U,V1,W1,X1=[eps[(i+l)%7] for l in (1,2,3,4)]
        return (sq+(t+a)*V1+(t+b)*(5*U+3*W1)+(t+c)*(5*V1+U+3*X1)).l

    F2=[b+correction(2) for b in Flo]+[correction(i)+(3*y[i]*eps[i]).l for i in I]
    return tnew,(d+u)*F(1,7),w2,at2,M2,D2,F2


def box_check(state):
    t,d,w,atom,M,D,Flo=state
    n=len(D)
    Z=[t+b for b in D]
    sq=[a.sq().r/z.l for a,z in zip(D,Z)]
    a3=(2*t.l+3*d.l)*d.l-sum(b.r*s for b,s in zip(w,sq))
    b=[sum(m.r*s for m,s in zip(row,sq))-a for row,a in zip(M,Flo)]
    T=[]
    for i,row in enumerate(M):
        g=Z[i]-atom[i]
        assert g.l>0
        val=b[i]
        for j,m in enumerate(row):
            if i==j:
                m=Box(max(0,m.l-atom[i].r),max(0,m.r-atom[i].l))
            val+=b[j]*(m.l/g.r if b[j]<0 else m.r/g.l)
        T.append(val)
    # A negative correction only on labels known to be high. Use a
    # monotone upper enclosure for the signed Green residual.
    Y=[F(0)]*n
    for _ in range(4):
        sup=[b[i]+sum(m.l*Y[j] for j,m in enumerate(row) if i!=j)
             for i,row in enumerate(M)]
        if max(sup)<0:break
        Y=[min(F(0),sup[i]/(Z[i].r-M[i][i].l)) if D[i].l>0 else F(0)
           for i in range(n)]
    return max(T),max(sup),a3


def uniform_prefix():
    t,w,atom,M,D=seed()
    state=(Box(t),Box(sum(w)-t),list(map(Box,w)),list(map(Box,atom)),
           [list(map(Box,row)) for row in M],list(map(Box,D)), list(M@D))
    canonical=seed()
    degenerate=state
    for k in range(1,9):
        canonical=wrap(canonical)
        degenerate=boxwrap(degenerate,Box(canonical[2][-6]))
        assert degenerate[0].l==canonical[0]==degenerate[0].r
        assert degenerate[-1]==(canonical[3]@canonical[4]).tolist()
        assert [x.l for x in degenerate[-2]]==canonical[4].tolist()
        state=boxwrap(state,Box(F(1,500),F(1,250)))
        T,G,a=box_check(state)
        print('uniform',k,*[v*10000//1 for v in (-T,-G,a)])
        assert T<0 and G<0 and a>0


if __name__=='__main__':
    uniform_prefix()
    run_checks()
