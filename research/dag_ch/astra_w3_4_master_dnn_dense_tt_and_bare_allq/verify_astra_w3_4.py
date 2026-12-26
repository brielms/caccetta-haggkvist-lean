"""Exact rational checks for the companion report. No files or third-party imports."""
from math import lcm
from fractions import Fraction as F
from itertools import product


def set_case(n):
    # W stores the thresholds l_i. At ten W[6] is only a summand.
    global q,y,p,W,j,r
    q=n
    y=F(1,q)
    p=1-y
    j=(q+1)//2
    r=q+1-j
    W=[F(0),y,2*y-y*y,3*y-2*y*y+y**3]+{
      6:[F(14,25)],7:[F(101,200)],8:[F(451,1000),F(55,100)],
      9:[F(407,1000),F(5001,10000)],
      10:[F(37050,100000),F(45830,100000),F(54180,100000)]}.get(n,[])


def cap(t,z):
    """The upper bound C_t in (8), with z_i the variable prefix masses."""
    x,u,w=z[t-2],z[t-1],z[t-3]
    m=1-q*(u-x)
    a=F(1) if t==3 else 2-p**(j+3-t)-p**(r+3-t)
    k=sum((z[i]-z[i-1])*W[t-2-i] for i in range(1,t-2))
    return 2*y/a*(x*x-(x-(1-a)*w)*m-(2-a)*k)


def values(t,z,tau):
    """The three tests in section 3.2 use tau = 0, -1, and >0 respectively."""
    x,u,w=z[t-2],z[t-1],z[t-3]
    V=u-x
    m=1-q*V
    d=1-q*(W[t]-u-(u-W[5] if t==6 else 0))
    T=x-w
    B=cap(t,z)
    if tau==0:return [V*(d-V)-B]
    if tau==-1:return [V*(d-V)+a*(2*y-d)-B for a in (V,(p**(1-j)-1)*(d-V))]
    C=2*y*(T*(T-m)+cap(t-1,z))
    return [V*(d-V)-B]+[V*(h-(1+tau)*V)-(1+tau)*C-B for h in
        (2*W[2],2*y+(1+tau)*2*W[3]*d,y+(1+tau)*2*W[4]*d,(1+tau*2*W[5])*d)]


def bernstein_minima(t,lo,hi,tau):
    """Recover each total-degree-two polynomial and bound it on the entire box."""
    a=W[:t]
    a[-1]=lo
    b=[F(0)]+[1-(1-W[t])/p**(t-i) for i in range(1,t-1)]+[hi]
    assert all(l<=r for l,r in zip(a,b))
    def ev(*ii):
        z=a[:]
        for i in ii:z[i]+=(b[i]-a[i])/2
        return values(t,z,tau)
    inds=range(1,t)
    c=ev()
    mid={i:ev(i) for i in inds}
    corner={(i,j):ev(i,j) for i in inds for j in range(i,t)}
    def mn(k):
        lin={i:4*mid[i][k]-3*c[k]-corner[i,i][k] for i in inds}
        sq={i:corner[i,i][k]-c[k]-lin[i] for i in inds}
        xy={(i,j):4*(v[k]-mid[i][k]-mid[j][k]+c[k]) for (i,j),v in corner.items() if i<j}
        return min(c[k]+sum(lin[i]*u[i-1]/2+sq[i]*(u[i-1]==2) for i in inds)+
            sum(v*u[i-1]*u[j-1]/4 for (i,j),v in xy.items()) for u in product(range(3),repeat=t-1))
    return [mn(i) for i in (range(len(c)) if tau<=0 else range(1,5))]


def finite():
    tau_table = {4:[265,240,210],5:[218,190,165,145,130,117,105,93,85,77,67,60],
                 6:[135,106,86,70,54,40]}
    for n in range(3,11):
        set_case(n)
        assert W[j]+W[r]>=F(10001,10000)
        if q==3:
            continue
        assert 2*y+(2-4*y)*y >= (q*W[3]-1)/(q-1)
        assert (q-1)*(y-y*y)>=2*y
        assert (q*W[3]-1)/(q-1)<1
        if q<6:
            continue
        margins=[]
        for t in range(4,r+1):
            a,b=W[t-1],(q*W[t]-1)/(q-1)
            assert a<=b<1 and 1-q*(W[t]-a)>=a-W[t-2]
            s=t-3
            lam=2-p**(j-s)-p**(r-s)
            assert 0<lam<1 and (2-lam)*W[s]+lam<=1
            if q<10:
                mid=max(a,min(b,W[t]-y*(1-2*y)))
                if a<mid:
                    margins+=bernstein_minima(t,a,mid,-1)
                if mid<b:
                    margins+=bernstein_minima(t,mid,b,0)
            else:
                for tau in tau_table[t]:
                    end=a+F(1,1000)
                    margins+=bernstein_minima(t,a,end,F(tau,100))
                    a=end
                margins+=bernstein_minima(t,a,b,0)
        assert min(margins)>0
        print("q",q,"polynomials",len(margins),"minimum coefficient",min(margins))
    # W2's illustrative scalar profile violates the new t=4 cut.
    z=[F(i,10000) for i in (0,1000,1900,2810,3704,4570,5400)]
    assert z[5]+z[6]==F(997,1000) and min(values(4,z,F(265,100))[1:])>0


def width_three():
    for n in range(11,40):
        rho=F(n-1,n)
        j0=(n+1)//2
        assert rho**(1-j0)>=F(3,2)
        assert 2-rho**(j0-1)-rho**(n-j0)>=F(3,4)
    a=F(19,40)
    assert 1+a+a*a/2+a**3/6>F(8,5)
    for n in (11,12,13):
        j0=(n+1)//2
        r0=n+1-j0
        z=F(1,n)
        rho=1-z
        delta=(2-(-z)**j0-(-z)**r0)/(n+1)**2
        b=F(1)
        if n<13:
            den=1-(1+b)*z
            gain=rho-(4+b)*z/den
            assert gain>0
            reduced=(2*z*z*(2*(r0-3)+4*b+b*b)/den-delta*n/2)/gain
            b=F(1,2)
            assert 0<reduced<b
        K=F(8,3)*((F(7,4)+b)*z+(F(5,4)*(1+b)+z/2+2+b)*z*z)/(1-(2+b)*z)
        assert K<rho
        print("width three, q",n,"K",K)
    assert F(3,4)*(F(3,2)-F(3,20))>=1
    assert F(10,11)**12>F(1,4)


def check_mask(adj, q0, strong=False):
    """Return doubled plus-mask, checking girth by positive walks."""
    n=len(adj)
    h=(q0+1)//2
    B=[[0]*n for _ in adj]
    for i in range(n):
        assert adj[i]
        prev={i}
        seen=set()
        for k in range(1,q0+1):
            prev=set().union(*(adj[v] for v in prev))
            assert i not in prev
            if k<=h:
                for v in prev-seen:
                    B[i][v]+=2 if 2*k<=q0 else 1
                    B[v][i]+=2 if 2*k<=q0 else 1
            seen.update(prev)
        if strong:
            seen.add(i)
            for _ in range(n):
                if len(seen)==n:
                    break
                seen.update(set().union(*(adj[v] for v in seen)))
            assert len(seen)==n
        for j0 in range(i+1):
            if adj[i]&adj[j0]:
                assert B[i][j0]<=2
                B[i][j0]=B[j0][i]=2
    assert all(x in (0,1,2) for row in B for x in row)
    return B


def primal(adj,q0,Q,squares,strong=False):
    # A sparse integer check of W + W^t + 2P.
    B=check_mask(adj,q0,strong)
    n=len(adj)
    cost=[[0]*n for _ in adj]
    mult=lcm(*(F(v).denominator for row in Q for v in row.values()),
             *(F(c*x*y0).denominator for c,f in squares
               for x in f.values() for y0 in f.values()))
    for i,row in enumerate(Q):
        assert sum(row.values())==1 and min(row.values())>=0
        for j0,w in row.items():
            a=int(mult*w)
            cost[i][j0]+=a
            cost[j0][i]+=a
            for k in adj[j0]:
                cost[i][k]+=a*q0
                cost[k][i]+=a*q0
    for c,f in squares:
        assert c>=0
        for i,x in f.items():
            for k,z in f.items():
                cost[i][k]+=int(2*mult*c*x*z)
    for i in range(n):
        for k in range(n):
            assert cost[i][k]<=mult*B[i][k],(q0,i,k,cost[i][k],mult*B[i][k])


def mixed(q0):
    m=6
    L=3
    def hub(t,a):
        return (t%L)*9+a
    def ring(t,k):
        return (t%L)*9+3+k%m
    adj=[set() for _ in range(9*L)]
    for t in range(L):
        for a in range(3):
            adj[hub(t,a)]={ring(t,k) for k in range(m)}
        for k in range(m):
            adj[ring(t,k)]={ring(t,k+1),hub(t+1,k//2)}
    a=F(2,q0)
    g=1-a
    beta=2*g/q0
    Q=[{} for _ in adj]
    factors=[{i:1} for i in range(len(adj))]
    for t in range(L):
        for l in range(3):
            i=hub(t,l)
            Q[i]={i:1-2*g,**{v:2*g/m for v in adj[i]}}
        for k in range(m):
            i,j0=ring(t,k),hub(t+1,k//2)
            factors[j0][i]=-1
            Q[i]={i:a,j0:g}
            if k%2==0:
                Q[i][i]-=beta
                Q[i][ring(t,k+1)]=beta
    primal(adj,q0,Q,[(g/2,f) for f in factors],True)


def short_walk(q0):
    # A source and a branching vertex, with disjoint private cycles.
    L=q0+2
    adj=[{(i//L)*L+(i+1)%L} for i in range(3*L)]+[{0,L}]
    adj[2*L].add(L+2)
    h=(q0+1)//2
    w=[F(0)]*(h+1)
    for k in range(h,1,-1):
        w[k-1]=((1 if 2*k>q0 else 2)-w[k])/q0
    g=sum(w)
    delta=1-g-F(2,q0)
    assert 0<delta==(g-w[1])/q0
    Q=[]
    f=[{i:1} for i in range(len(adj))]
    for i,row in enumerate(adj):
        branch=len(row)>1
        u=max(row) if i==2*L else min(row)
        z={i:1-g-(delta if branch else 0)}
        f[u][i]=-(w[1]/g if branch else 1)
        if branch:
            b,=row-{u}
            f[b][i]=-delta/g
            z[b]=delta
        for k in range(1,h):
            z[u]=w[k]
            u=max(adj[u]) if u==2*L else min(adj[u])
        Q.append(z)
    primal(adj,q0,Q,[(g/2,v) for v in f])
    # Positive grand-fiber collision at a genuinely missing pair.
    a=[{(i+1)%L} for i in range(L)]+[{0},{L},{0},{L+2}]
    B=check_mask(a,q0)
    left,right=L+1,L+3
    assert B[left][right]==0 and all(not ({left,right}<=row) for row in a)
    successor=[next(iter(row)) for row in a]
    assert successor[successor[left]]==successor[successor[right]]
    assert h>=3 and F(1 if 6>q0 else 2,q0)>0


def cage(q0,d,full):
    N=q0*d+1
    h=(q0+1)//2
    m=q0+1
    groups=[list(range(N+j0*m,N+(j0+1)*m)) for j0 in range(N)]
    adj=[{(i+k)%N for k in range(1,d+1)} for i in range(N)]
    adj.extend(set() for _ in range(m*N))
    Q=[]
    squares=[]
    weights=[F(1 if 2*(k+1)>q0 else 2,q0) for k in range(h)]
    g=1-weights[0]
    for i in range(N):
        Q.append({(i+k*d)%N:w for k,w in enumerate(weights)})
        for k,w in enumerate(weights[1:],1):
            u=(i+k*d)%N
            squares.append((w*(2-g)/4,{i:1,u:-1}))
    for j0,G in enumerate(groups):
        p0=(j0-d)%N
        adj[(j0-2*d)%N].update(G)
        D={p0:g/2}
        for k,w in enumerate(weights[1:],1):
            D[(p0+k*d)%N]=-w/2
        squares.append((F(1),{**D,**{v:1 for v in G}}))
        # weighted variance completes the Schur complement exactly
        for k,w in enumerate(weights[1:],1):
            for l in range(1,k):
                squares.append((w*weights[l]/4,{(p0+k*d)%N:1,(p0+l*d)%N:-1}))
        for b,v in enumerate(G):
            adj[v].add(G[(b+1)%m])
            adj[v].update((j0-l)%N for l in range(d+1 if full else 1))
            for l in range(1,d+1):
                adj[v].update(groups[(j0+l)%N])
            Q.append(Q[p0])
    primal(adj,q0,Q,squares,True)
    assert all(any(adj[v]&row for v in row) for row in adj)
    if full:
        assert min(int(i<N)+q0*sum(v<N for v in row) for i,row in enumerate(adj))==N


def twisted(q0,shift,wide):
    # Two ears containing directed cycles and a transitive triangle.
    d=2
    N=q0*d+1
    adj=[{(i+1)%N,(i+2)%N} for i in range(N)]
    for j0 in (0,shift):
        s=len(adj)
        t=s+q0+1
        adj[(j0-4)%N].update(range(s,t))
        adj.extend({j0,s+(i+1)%(q0+1)} for i in range(q0+1))
        adj[s].add(t)
        if wide:
            for u in range(s,t):
                adj[u].update({(j0-1)%N,(j0-2)%N})
        adj.append({j0,(j0+1)%N,(j0+2)%N})
    return adj


def dual_lines(adj,q0,B,b,a):
    # X=bb^t+t aa^t on its whole entrywise nonnegative half-interval.
    n=len(adj)
    assert min(b)>0 and min(a)<0<max(a)
    stop=min(F(-b[i]*b[k],a[i]*a[k]) for i in range(n)
             for k in range(n) if a[i]*a[k]<0)
    pts={F(0),stop}
    cols={(b[i]+q0*sum(b[v] for v in row),a[i]+q0*sum(a[v] for v in row))
          for i,row in enumerate(adj)}
    rows=set(zip(b,a))
    for c,s in rows:
        for x,u in cols:
            for z,v in cols:
                if s*(u-v) and (z-x)*s*(u-v)>0:
                    point=F(c*(z-x),s*(u-v))
                    if point<stop:
                        pts.add(point)
    def norm(w):
        return sum(w[i]*w[k]*B[i][k] for i in range(n) for k in range(n))
    E,H=norm(b),norm(a)
    freq={r:list(zip(b,a)).count(r) for r in rows}
    best=None
    for point in sorted(pts):
        den,num=point.denominator,point.numerator
        Y=sum(m*min(c*x*den+s*u*num for x,u in cols) for (c,s),m in freq.items())
        C=den*E+num*H
        assert C>=2*Y>=0
        if Y:
            ratio=F(C,2*Y)
            best=ratio if best is None else min(best,ratio)
    return len(pts),best


def hunt():
    count=tests=0
    for q0 in (3,4):
        N=2*q0+1
        best=None
        for shift,wide in product(range(1,N),(False,True)):
            adj=twisted(q0,shift,wide)
            B=check_mask(adj,q0,True)
            for scale,foot in ((1,1),(q0,1),(q0*q0,1),(q0*q0,q0),(q0**5,1)):
                b=[scale]*N+([foot]*(q0+1)+[1])*2
                for k in range(N):
                    for sign in (-1,1):
                        a=[0]*N
                        a[k]=q0
                        a[(k+1)%N]=-q0
                        a+=([sign*q0]+[sign]*q0+[-sign])*2
                        size,val=dual_lines(adj,q0,B,b,a)
                        count+=1
                        tests+=size
                        best=val if best is None else min(best,val)
        print("twisted q",q0,"minimum ratio",best)
        assert best=={3:F(975677,970137),4:F(42575939,42522624)}[q0]
    assert (count,tests)==(2280,22216)
    print("Gram rays",count,"breakpoint and endpoint tests",tests)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert (F(25,2)-5)**2>55  # block test in section 7.1
    finite()
    width_three()
    for q0 in (3,4):
        mixed(q0)
    for q0 in range(5,16):
        short_walk(q0)
    for q0 in range(3,9):
        for full in (False,True):
            cage(q0,2,full)
    hunt()
    print("All exact checks passed.")

