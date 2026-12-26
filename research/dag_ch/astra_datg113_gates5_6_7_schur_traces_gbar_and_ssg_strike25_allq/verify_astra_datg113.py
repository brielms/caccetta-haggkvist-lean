"""Pure DATG 113. Exact finite certificates and independent finite controls.
Run with assertions enabled. No input files and no non-rational arithmetic.
"""
from fractions import Fraction as F
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Assertions required")

def lin(A,b):
    B=[row+[x] for row,x in zip(A,b)]
    for i in range(len(B)):
        k=next(k for k in range(i,len(B)) if B[k][i])
        B[i],B[k]=B[k],B[i]
        p=B[i][i];B[i]=[F(x,p) for x in B[i]]
        for k,r in enumerate(B):
            if k!=i and r[i]:
                v=r[i]
                B[k]=[x-v*y if y else x for x,y in zip(r,B[i])]
    return [r[-1] for r in B]


def choose(n,k):
    p=1
    for i in range(1,k+1):p=p*(n+1-i)//i
    return p


def Bmat(n):
    return [[F(choose(n,k)*j**k*(n-j)**(n-k),n**n) for k in range(n+1)] for j in range(n+1)]


def inv(n):
    B=Bmat(n)
    return list(zip(*[lin(B,[int(j==k) for j in range(n+1)]) for k in range(n+1)]))


def mv(A,v):
    return [sum(a*b for a,b in zip(r,v)) for r in A]


def bern(C,T):
    return list(zip(*[mv(C,v) for v in zip(*T)]))
U=inv(5)

def positive(fn,n,l,r):
    # Caller supplies the polynomial degree bound.
    b=mv(inv(n), [fn(l+F(i,n)*(r-l)) for i in range(n+1)])
    assert min(b)>=0, (l,r,b)

# The 27 possible votes, including ties of underlying sampled labels.
VOTES=[
    (10000, 2500000, 4100000, 2500000, -10000000, 0, 5000000, 4000000, 5000000),
    (16000, 0, 6000000, 6000000, -10000000, 0, 6222222, 6222222, 9784615),
    (18000, 820000, 6524000, 7344000, -9180000, 0, 7454545, 6644444, 12600000),
    (18500, 687500, 5956250, 6643750, -8625000, 0, 7125000, 7125000, 13031667),
    (19000, 2180000, 3195500, 5375500, -6945000, 0, 7250000, 5800000, 14546667),
    (20000, 2500000, 2500000, 5000000, -6250000, 0, 7500000, 6111111, 15800000),
    (22000, 2375000, 2375000, 4750000, -5625000, 0, 8000000, 7583333, 17773529),
    (24000, 1360000, 1360000, 2720000, -4733333, 1390000, 8712121, 8500000, 19200000),
    (26000, 640000, 640000, 1280000, -4092308, 2860000, 9993007, 9000000, 20800000),
    (28000, 0, 0, 0, -3571429, 2178571, 9500000, 11383117, 22447059),
    (32000, 0, 0, 0, -3125000, 3440000, 12603846, 12600000, 26494118),
    (40000, 0, 0, 0, -2500000, 2750000, 15961538, 17500000, 34588235),
    (50000, 0, 0, 0, -2000000, 2700000, 21000000, 22733333, 44705882),
    (55000, 0, 0, 0, -1818182, 1700000, 22812121, 26000000, 49736842),
    (60000, 0, 0, 0, 0, 12600000, 24800000, 28000000, 54736842),
]
A0=F(49,125)

def votes():
    last=None
    for I,*coeff in VOTES:
        r=F(I,10000)
        v=[F(t,10**7) for t in coeff]
        assert min(v[:3]+v[4:])>=0
        weights=[(1+r)/2]*2+[r]
        assert all(t<=w for t,w in zip(v[5:],weights))
        values=[]
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    p=int(i==j==0)
                    q=int(j==k==0)
                    e=int(i==k==0)
                    d=int(i==j!=0)+r*((i==k!=0)+(j==k!=0))-2*p
                    d-=v[3]*(p-r*q)+v[4]*(q-e)
                    for x,h,t,w in zip((i,j,k),v[:3],v[5:],weights):
                        d-=h*((x==1)-A0)
                        d+=(w-t*t/w)*(x==0)-2*(w-t)*(1-2*A0)
                    assert d>=0
                    values.append((d,q))
        if last:
            r0,z,L=last
            assert r0<r
            for (a,q),(b,_) in zip(L,values):
                assert a+b-(r-r0)*(v[3]-z)*q>=0
        else:
            assert r==1
        last=r,v[3],values
    assert v[3]==0
    print("Cubic vote certificate:",len(VOTES)-1,"panels plus ray")

def real_powers(u,y):
    t=u*u
    return (u*(t-3*y),t*t-6*t*y+y*y,u*(t*t-10*t*y+5*y*y),
            t**3-15*t*t*y+15*t*y*y-y**3,
            u*(t**3-21*t*t*y+35*t*y*y-7*y**3))

def spectral(u,y):
    a,b,c,d,e=real_powers(u,y)
    return (c+F(3,5)*a+u*u+F(3,10)*y,
            d+F(3,4)*b+u*u,
            e+F(9,10)*c+F(1,4)*a+F(11,5)*u*u+F(1,4)*y)

def schur():
    # Tensor Bernstein degree (7,3), rectangle [-1/2,1/2] x [0,3/4].
    I,J=inv(7),inv(3)
    count=0
    def visit(l,r,s,t,depth):
        nonlocal count
        a=[[spectral(l+F(i,7)*(r-l),s+F(j,3)*(t-s)) for j in range(4)] for i in range(8)]
        for h in range(3):
            T=bern(I,[mv(J,[p[h] for p in row]) for row in a])
            if min(map(min,T))<0:
                assert depth<8,(l,r,s,t,h,min(map(min,T)))
                x,y=(l+r)/2,(s+t)/2
                for u,v in [(l,x),(x,r)]:
                    for w,z in [(s,y),(y,t)]:
                        visit(u,v,w,z,depth+1)
                return
        count+=1
    visit(F(-1,2),F(1,2),F(0),F(3,4),0)
    # Isolated real eigenvalues have u^2 <= 1/2.
    assert F(1,2)*(F(1,2)+F(3,5))**2<=1
    assert F(1,2)*(F(1,4)+F(9,20)+F(1,4))**2<=F(11,5)**2
    for i in range(-4,5):
        for j in range(5):
            u,w=F(i,5),F(j,6)
            a,b=1,0
            tab=[]
            for _ in range(7):
                a,b=a*u-b*w,b*u+a*w
                tab.append(a)
            assert tuple(tab[2:])==real_powers(u,w*w)
            assert tab[3]==(w*w-3*u*u)**2-8*u**4
    print("Schur bivariate Bernstein leaves:",count)


# Four-site oriented outcomes and conditional square rows.
def perms(s):
    if not s:yield ()
    for i in s:
        for t in perms([j for j in s if j!=i]):yield (i,)+t


def gs(n):
    pairs=[(i,j) for i in range(n) for j in range(i)]
    seen=set()
    for mask in range(3**len(pairs)):
        if mask in seen: continue
        A=[[0]*n for i in range(n)]
        for k,(i,j) in enumerate(pairs):
            c=mask//3**k%3
            if c:A[i if c==1 else j][j if c==1 else i]=1
        for p in perms(range(n)):
            seen.add(sum(3**k*(A[p[i]][p[j]]+2*A[p[j]][p[i]]) for k,(i,j) in enumerate(pairs)))
        yield A


def f(A,i,j):
    return A[i][j]+2*A[j][i]


def data(A):
    r=[0]*15
    s=[0]*15
    t=v=0
    mats=[[[0]*9 for _ in range(9)] for g in range(2)]
    for i,j,k,l in perms(range(4)):
        a,b,c=f(A,i,j),f(A,i,k),f(A,j,k)
        z=min(9*a+3*b+c,9*b+3*a+(-c)%3)
        if z not in zs:zs.append(z)
        r[zs.index(z)]+=1;s[zs.index(z)]+=A[i][l]
        t+=A[i][j]*A[j][k]*A[k][i]
        v+=A[i][j]*A[j][k]*A[k][l]*A[l][i]
        if a!=2:mats[a][3*b+c][3*f(A,i,l)+f(A,j,l)]+=1
    return r,s,t,v,mats
zs=[]
D=[data(A) for A in gs(4)]


def cons(a):
    eq=[[24]*len(D)]
    for i in range(len(zs)-1):
        eq.append([s[i]-a*r[i] for r,s,t,v,m in D])
    return eq


def pair(g,v):
    return [sum(v[i]*v[j]*m[g][i][j] for i in range(9) for j in range(9)) for _,_,_,_,m in D]


def cost(a,q):
    h=q*a-1
    return [q*(q-1)*(q-2)*(4*h*t+3*(q-3)*v)-288*h**3 for _,_,t,v,m in D]


def fac(q,j):
    z=1
    for i in range(j):z*=q-i
    return z//j


def diff(a,q,c=F(3,5),p=F(1),b=F(3,10)):
    h=q*a-1
    L=a**5*(1+c)-(p*a**3*(1-2*a)*a/2+b*a**4/2)
    return [(fac(q,3)*h**2-fac(q,5)*c*a*a)*t+fac(q,4)*h*v+24*(fac(q,5)*L-h**4) for r,s,t,v,m in D]


cuts=[
    (0,[608,-609,-576,-609,-735,1000,-576,1000,-485]),
    (1,[1000,-171,-326,-327,-233,624,-259,468,-578]),
    (0,[7,-368,-368,-368,-1000,555,-368,555,0]),
    (1,[1000,48,13,0,-450,79,46,31,-444]),
    (1,[1000,-177,-350,-272,-425,840,-230,737,-740]),
    (0,[1000,-678,-468,-678,-217,626,-468,626,0]),
    (1,[66,-498,20,0,62,-483,1000,15,-104]),
    (1,[2,0,0,0,-1,2,0,2,-2]),
    (1,[1000,-182,-409,-315,-313,708,-224,576,-601]),
    (0,[1000,-500,-364,-500,-193,527,-364,527,-144]),
    (1,[995,-165,-292,-224,-575,1000,-226,932,-912]),
    (0,[1000,-920,-824,-920,-827,932,-824,932,-644]),
    (1,[1000,-155,-179,-127,-197,555,-131,583,-666]),
    (1,[1000,53,-41,0,-414,60,54,6,-415]),
    (0,[-1000,355,355,355,978,-503,355,-503,0]),
    (1,[-587,59,-145,0,-462,-333,167,-388,1000]),
]


PANELS=[
    (4,[0,1,2,3,8,9,13,14,15], [
        (F(350), "1356789afhkpuxzACDFGHKLM"),
        (F(2809,8), "35678afhkpsuxzACDFGHKLMO"),
        (F(1409,4), "15689afhkpsuxzACDFGHIKLM"),
        (F(5645,16), "02568afhkpruxzACDFGHIKLM"),
        (F(2827,8), "02568afhkpruxzACDFGHIKLM"),
        (F(5663,16), "02568afhkpruxzACDFGHIJLM"),
        (F(11335,32), "235689afhkpuxzACDFGHIJLM"),
        (F(709,2), "235689afhkpuxzACDFGHIJLM"),
        (F(1427,4), "235689afhkpuxzACDFGHIJMO"),
        (F(359), "35689afhkpquxzACDFGHIJMN"),
    ]),
    (4,[4,5,6,8,9,10,11,12], [
        (F(359), "35689afhkpquxzACDFGHLMN"),
        (F(363), "35689afhkpquxzACDFGHLMN"),
        (F(367), "235689afhkpuxzACDFHJKLN"),
        (F(371), "235689afhkpuxzACDFHJKLN"),
        (F(375), "235689ahkpuxyzACDFHJKLN"),
    ]),
    (4,[4,5,6,7,10,11,12], [
        (F(375), "235689ahkpuxyzACDFHJKM"),
        (F(410), "25689ahkpuxyzACDFGHJKL"),
    ]),
    (5,[0,1,2,3,7,8,9], [
        (F(350), "568afghkpsuxzACDFGHKLM"),
        (F(360), "1568afhkqrsuxACDFGHIJK"),
    ]),
    (6,[0,1,2,3,7,8,9], [
        (F(350), "567adfghkpsuxzACDFGHKM"),
        (F(360), "1568afhkqrsuxACDFGHIJK"),
    ]),
]
def obj(a,q):
    return cost(a,4) if q==4 else diff(a,q,p=F(1),b=F(3,10))

def flags():
    assert len(zs)==15 and len(D)==42
    end={4:350,5:350,6:350}
    count=0
    for q,grp,nodes in PANELS:
        assert nodes[0][0]==end[q]
        ineq=[pair(*cuts[i]) for i in grp]
        last=None
        for mil,ids in nodes:
            a=mil/1000
            ids=['0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUV'.index(c) for c in ids]
            C=cons(a)+ineq
            assert len(ids)==len(C) and max(ids)<42+len(ineq)
            H=[[row[j] if j<42 else -int(i==j-42+15) for i,row in enumerate(C)] for j in ids]
            c=obj(a,q)+[0]*len(ineq)
            y=lin(H,[c[i] for i in ids])
            assert y[0]>0 and min(y[15:])>=0
            if last:
                l,z,L=last
                assert l<a
                B=bern(U,[obj(l+(a-l)*j/5,q) for j in range(6)])
                for k in range(6):
                    for j in range(42):
                        # Bernstein product of linear multiplier and linear column
                        v=20*B[k][j]
                        for Y,M,w in ((z,L,(5-k)*(4-k)),(z,C,k*(5-k)),
                                      (y,L,k*(5-k)),(y,C,k*(k-1))):
                            if w:
                                v-=w*sum(Y[i]*M[i][j] for i in range(1,len(Y)) if Y[i] and M[i][j])
                        assert v>0,(l,a,q,k,j,v)
                count+=1
            last=a,y,C
        end[q]=nodes[-1][0]
    assert end=={4:410,5:360,6:360}
    print("Four-site panels:",count,"graphs:",len(D),"positive controls:",count*42*6)


def quart(a):
    return a**4-a*a*(1-2*a)**2

def fifth(a):
    return F(8,5)*a**5-a**4*(1-2*a+F(3,10))/2

def polys(a,q):
    h=q*a-1
    t=4*a-1
    X=fac(q,3)*h*h-F(3,5)*fac(q,5)*a*a
    Y=fac(q,4)*h
    Z=fac(q,5)*fifth(a)-h**4
    return X,8*t*Y-6*X,8*t*Z+X*t**3+(8*t*Y-6*X)*quart(a)

def bench(a,j):
    return -(j*a-1)*sum((-1)**i*choose(j,i)*(1-i*a)**(j-2) for i in range(3))

def analytic():
    for q in (5,6,7):
        for i in range(3):
            positive(lambda a:polys(a,q)[i],6,F(35 if q==7 else 36,100),F(1,2))
    positive(lambda a:4*(4*a-1)*(3*a-1)**2+6*quart(a)-(4*a-1)**3,4,F(41,100),F(1,2))
    # Five distinct nodes determine either benchmark polynomial.
    for i in range(5):
        a=A0+F(i,4)*(F(1,2)-A0)
        assert bench(a,3)==(3*a-1)**2
        assert bench(a,4)==(4*a-1)**3-4*(4*a-1)*(3*a-1)**2
    E=lambda a:bench(a,4)-6*quart(a)
    positive(lambda a:-E(a),4,F(101,250),F(1,2))
    for fn in [lambda a:F(17,1000)-E(a),
               lambda a:F(14,1000)-bench(a,5)/2,
               lambda a:-bench(a,6)/6-F(4,100),
               lambda a:12*(fifth(a)-F(3,10)*a*a*((3*a-1)**2+F(1,25)))-bench(a,5)/2-F(17,1000)*(4*a-1)]:
        positive(fn,6,A0,F(101,250))
    # Sharp q=3 equality control
    assert F(1,2)**3*2==(3*F(1,2)-1)**2
    print("Fredholm propagation and L09 benchmark certificates passed")

def cascade(d,b,c,e):
    # charge saving compared with a+c*(b-1)
    u=min(c,d-1)
    best=0
    for r in range(1,u+1):
        if r==1 or r==u:
            best=max(best,r*b-e*(r-1))
        else:
            R=r-1
            w=(R+1)**(u-r)
            # weighted erased r+R - R*tail where tail=R**(u-r)/w
            # cost saving = erased*(b-1) + 1+(u-1)*tail -eR
            best=max(best,(r+R)*(b-1)+1-e*R+((u-1-R*(b-1))*R**(u-r)+w-1)//w)
    return best

def price(d,E,t):
    D=d-1
    u=F(t-1,t)
    M=max(2,F(1)/(1-u**E))
    z=min(d-1,t)
    return F(M*D,t),max((z-1)*u**z,M*D*u**d)

def boxes(K,d,prices):
    D=d-1
    h=(K+1)//2
    for v in range(1,d):
        b=d-v
        a=h*d-1-b
        if (2*v>=d or (d,K)==(7,8)) and a<=K*v:continue
        for c in range(1,d+v):
            e=2*d+v-1-c
            if a+c*(b-1)<=K*D:continue
            if d<=40 and c<=K and a+c*(b-1)-cascade(d,b,c,e)<=K*D:continue
            ok=False
            for t in (12,14,16,10,8,6,5,4,3,2):
                key=d,v-(c-1)//K,t
                if key not in prices:prices[key]=price(*key)
                p,w=prices[key]
                if a-c+c*p+e*w<K*D+1:
                    ok=True;break
            if ok:continue
            for S in [11,9,7,6,5,4,3,12,14,16,8,10]:
                if S>d:continue
                m=max(0,c-d+S)
                for t in (11,9,12,14,16,8,7,6,5,4,3):
                    key=d,S-(e-1)//K,t
                    if key not in prices:prices[key]=price(*key)
                    p,w=prices[key]
                    if a-c-e+m*(1+p*t)+e*p+d*w<K*D+1 and p-1>=w:
                        ok=True;break
                if ok:break
            if not ok and d>40 and c<=K and a+c*(b-1)-cascade(d,b,c,e)<=K*D:continue
            if not ok:yield d,v,c,e,a


def order_floor(d):
    if d<=2:return 2
    if d==6:return 7
    if d==7:return 8
    return min((4*d+2)//3,max(d,62))

def ball_checks():
    prices={}
    n=0
    for d in range(3,150):
        for k in range(order_floor(d),order_floor(d)+2+(d==7)):
            assert (k+1)//2*d-1<=k*(d-1)
            assert not list(boxes(k,d,prices)),(k,d)
            n+=sum(d+v-1 for v in range(1,d))
    for t,E,P,W0 in [(16,5,F(23,100),6),(16,10,F(14,100),6),(12,9,F(18,100),5)]:
        u=F(t-1,t)
        M=max(F(2),1/(1-u**E))
        assert M<=P*t and (t-1)*u**t<=W0 and M*150*u**150<=W0
        assert 151*u<=150 and (t-1)*u**(t-1)<=W0
    for d in (150,600):
        bounds=[F(23,100)*(d+9)*d+18*d,F(28,100)*d*d+18*d,
                15*(1+F(216,100)*d)+F(18,100)*(d+10)*d+10*d+70,
                F(18,100)*(2*d+4 if d==150 else F(5,3)*d+4)*d+5*(3*d+4)]
        assert max(bounds)<(F(d-3,2)*d if d==150 else F(34,100)*d*d)
    assert n==3285801
    print("Ball bridge, unpruned (K,d,v,c) count:",n)

def recurrence(k,d,t,alpha):
    x=t
    for _ in range(k-1):
        x=alpha+((k-1)*x+(k-2)*d+2+k-1)//k
    return x

def subset_checks():
    count=0
    for k in range(3,81):
        for d in range(1,1+max(5*k//8,(k+4)//2 if k>=10 else 0)):
            assert order_floor(d)<=k-1
            alpha=k+1-d
            assert recurrence(k,d,d,alpha)>k*(d-1)+alpha,(k,d)
            count+=1
        beta=F(k-1,k)**(k-1)
        assert beta<F(3*k,8*(k-1))
        assert 21*k*k-8*k-64>0
        # Check the profile algebra at the lower required clean mass
        d=F(5*k,8)
        T=k+1-d
        R=beta*d+(1-beta)*(k*T+(k-2)*d+2)-k*(d-1)-T
        assert R==(1-beta)*(k*k+k+2)-1-(k+1-3*beta)*d
        assert R>0
    for L in range(24,2000):
        j=L//2
        assert j-2-F(L,32)>=F(L,3)
        assert F(L,3)*(F(L,2)-1)-F(L*L,32)>=F(L*L,16)
    assert 3*512<5**5
    print("SSG integer recurrence exclusions:",count)


def rev(A):
    R=[set() for _ in A]
    for i,row in enumerate(A):
        for j in row:R[j].add(i)
    return R

def balls(A,k):
    X=[set() for _ in A]
    H=[X]
    for _ in range(k):
        X=[O.union(*(X[j] for j in O)) for O in A]
        H.append(X)
    return H

def free(A,q):
    return all(i not in row for i,row in enumerate(balls(A,q)[-1]))

def strong(A):
    for G in (A,rev(A)):
        S={0}
        for _ in G:
            T=S.union(*(G[i] for i in S))
            if T==S:break
            S=T
        if len(S)<len(A):return False
    return True

def prime(A):
    # The least module containing a pair is closed under outside distinguishers.
    n=len(A)
    R=rev(A)
    a=[sum(1<<v for v in S) for S in A]
    b=[sum(1<<v for v in S) for S in R]
    full=(1<<n)-1
    for i in range(n):
        dif=[(a[i]^a[j])|(b[i]^b[j]) for j in range(n)]
        for j in range(i):
            new=1<<j
            used=(1<<i)|new
            while new and used!=full:
                # Any pair with smaller maximum index is already certified.
                if (used & ((1<<i)-1)).bit_count()>=2:
                    used=full
                    break
                z=new&-new
                new^=z
                x=dif[z.bit_length()-1]&~used
                new|=x
                used|=x
            if used!=full:return False
    return True

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def strict(L):
    # Primal simplex with positive packing matrix. Verify with the final dual.
    n=len(L)
    t=1+max(map(max,L))
    A=[[t-x for x in r]+[int(i==j) for j in range(n)]+[1] for i,r in enumerate(L)]
    obj=[-1]*n+[0]*(n+1)
    b=list(range(n,2*n))
    p=1
    while min(obj[:-1])<0:
        j=next(j for j,x in enumerate(obj) if x<0)
        i=min((F(r[-1],r[j]),b[i],i) for i,r in enumerate(A) if r[j]>0)[-1]
        row=A[i]
        w=row[j]
        def pivot(r):
            y=r[j]
            return [(w*x-y*z)//p for x,z in zip(r,row)]
        obj=pivot(obj)
        A=[pivot(r) if i!=k else r for k,r in enumerate(A)]
        p=w
        b[i]=j
    if t*obj[-1]>p:
        x=[0]*n
        for i,j in enumerate(b):
            if j<n:x[j]=A[i][-1]
        assert min(x)>=0 and min(mv(L,x))>0
        return x
    y=obj[n:2*n]
    assert sum(y)>0 and min(y)>=0 and max(mv(zip(*L),y))<=0
    return None

def power(n,d):
    return [{(i+j)%n for j in range(1,d+1)} for i in range(n)]

def score(A,H,q,a,sym):
    b=q-a
    return [[2*q*(j in row)-((j in H[a][i])+(i in H[b][j])+
             (i in H[a][j])+(j in H[b][i]) if sym else
             2*((j in H[a][i])+(i in H[b][j]))) for j in range(len(A))]
            for i,row in enumerate(A)]

hits=[]

def gate5_host(A,q):
    n=len(A)
    H=balls(A,q)
    R=rev(A)
    assert all(i not in H[q][i] for i in range(n))
    d=min(map(len,A))
    cnt=0
    for a in range(1,q):
        b=q-a
        for sym in (False,True):
            if sym and a>b:continue
            L=score(A,H,q,a,sym)
            r=list(map(sum,L))
            assert sum(r)==2*(q*sum(map(len,A))-sum(map(len,H[a]))-sum(map(len,H[b])))
            assert not (min(r)>=0 and max(r)>0)
            x=strict(L)
            if x:
                assert not sym and a==q-1 and q in (7,8,9)
                hits.append((q,a))
            if sym:
                tr2=sum(L[i][j]*L[j][i] for i in range(n) for j in range(n))
                assert tr2<=-4*q*sum(map(len,A))-2*sum(r)
                assert all(sum(col)==r[i]+2*q*(len(R[i])-len(A[i])) for i,col in enumerate(zip(*L)))
                assert all(t%2==0 for t in [sum(r),sum(x%2 for x in r)])
            if order_floor(d)<=q and max(a,b)<=(q+1)//2:
                E=sum(len(row)-d for row in A)
                assert all(len(row)>=j*d for j in (a,b) for row in H[j])
                assert sum(r)<=2*(q-1*(a==1)-1*(b==1))*E
            if n<=6:
                for bits in range(1,1<<n):
                    S={i for i in range(n) if bits>>i&1}
                    inner=sum(L[i][j] for i in S for j in S)
                    assert inner==2*sum(q*len(A[i]&S)-len(H[a][i]&S)-len(H[b][i]&S) for i in S)
                    assert sum(r[i] for i in S)==inner+sum(L[i][j] for i in S for j in range(n) if j not in S)
            cnt+=1
    return cnt

def controls5():
    assert strict([[0,1],[1,0]]) and strict([[0,-1],[1,0]]) is None
    # Generate every labelled orientation on five vertices including absent edges.
    pairs=[(i,j) for i in range(5) for j in range(i)]
    T=B=N=0
    for z in range(3**10):
        A=[set() for _ in range(5)]
        for i,j in pairs:
            z,h=divmod(z,3)
            if h:A[i if h==1 else j].add(j if h==1 else i)
        if min(map(len,A))==0 or not strong(A):continue
        for q in (3,4):
            if not free(A,q):break
            T+=1; B+=gate5_host(A,q)
    for q in range(3,10):
        for d in (2,3):
            n=q*d+1
            for seed in range(3):
                A=power(n,d)
                for i in range(n):
                    for j in range(2,d+1):
                        if (i*i+7*j+seed*i+3*seed)%5<2:A[i].discard((i+j)%n)
                # Greedy saturation in a deterministic order.
                for i in range(n):
                    for j in range(i%3,n,3):
                        if i==j or j in A[i]:continue
                        if i not in balls(A,q-1)[-1][j]:A[i].add(j)
                assert strong(A)
                B+=gate5_host(A,q);N+=1
    for n in range(2,12):
        for q in range(3,10):
            for a in range(1,1+q//2):
                kappa=q-(a==1)
                t=1
                for _ in range(q-a):
                    u=t+1
                    while q*(q+1)*(n-1)**u>=kappa*n**(u-t):u+=1
                    assert u>t and q*(q+1)*(n-1)**u<kappa*n**(u-t)
                    t=u
                    if t>80:break
                for d in range(2,(q+1)//2+1):
                    for m in range(1,6):
                        assert 0<q*m-2*(d-1)<=q*m-2
                        assert not any(q*m-2*(d-1)<=h<=q*m-2 for h in [q,q-1])
    assert (T,N,B)==(348,42,1416)
    assert hits==[(7,6),(8,7),(9,8)]
    A=[{1,2,3},{2,4},{3,4,5},{4,5,6},{5,7},{6,7},{7},{8},{9},{10},{11},{0}]
    x=[49,23,16,10,37,7,8,44,50,49,49,49]
    assert strong(A) and prime(A) and free(A,7)
    H=balls(A,7)
    assert mv(score(A,H,7,6,False),x)==[2,6,6,12,6,6,2,6,4,2,2,2]
    for a in range(1,7):
        assert strict(score(A,H,7,a,True)) is None
        assert bool(strict(score(A,H,7,a,False)))==(a==6)
    print("Gate 5: labelled free strong cases",T,"larger hosts",N,"game checks",B)


def internal_impulse(q,e,N):
    # Solve (I+q A_V^T)z = N e_0 - 1, in the order 0,e,2e,... .
    # The small system enforces periodicity. The original equations are
    # checked directly, so the recurrence is only a construction.
    d=q-1
    zero=F(0)
    rows=[[F(i==j) for j in range(d+1)] for i in range(d)]
    for i in range(d,N):
        z=list(map(sum,zip(*rows[-d:])))
        z[-1]+=q-N*(i<q)
        rows.append([F(x,d) for x in z])
    eq=[list(map(sum,zip(*rows)))]
    for i in range(d-1):
        r=[sum(rows[i-j][k] for j in range(q))-q*rows[i][k] for k in range(d+1)]
        r[-1]+=q-N
        eq.append(r)
    x=lin([r[:-1] for r in eq],[-r[-1] for r in eq])+[F(1)]
    z=[zero]*N
    for i,r in enumerate(rows):
        z[(i*e)%N]=dot(r,x)
    den=lcm(*(a.denominator for a in z))
    y=[int(a*den) for a in z]
    assert sum(y)==0
    for i in range(N):
        assert y[i]+q*sum(y[i-j] for j in range(1,e+1))==den*(N*(i==0)-1)
    return z

def strict_labels(q,e,sizes,R,y,good):
    m,N=sizes[:2]
    g=q+1
    z=internal_impulse(q,e,N)
    # Per-vertex contribution from a vector uniform on each block.
    P=[[int(i==j)+q*int((j+1)%g==i) for j in range(g)] for i in range(g)]
    totals=lin(P,[F(i==1,N)-F(1,g*N) for i in range(g)])
    v=[F(t,s) for t,s in zip(totals,sizes) for _ in range(s)]
    for i,w in enumerate(z):
        v[m+i]+=w/N
    assert sum(v)==0
    den=lcm(*(a.denominator for a in v))
    v=[int(a*den) for a in v]
    # Halve the perturbation as integers until all loads and ratios are strict.
    for power2 in range(3000):
        p=[(a*den<<power2)+b for a,b in zip(y,v)]
        if min(p)<=0:continue
        C={}
        for k,a in zip(good,p):C.setdefault(k,[]).append(a)
        if any(q*max(S)>=g*min(S) for S in C.values()):continue
        s=sum(p)
        if all(p[i]+q*sum(p[j] for j in O)<s for i,O in enumerate(R)):
            return
    raise AssertionError("No strict label witness")

def family(q,d,failC):
    g=q+1
    if q==2:
        e,t=(2*d-1,2) if failC else (2*d-2,3)
    else:
        e,t=(q*d if failC else q*d//(q-1)),1
    m,N=q*d+1,q*e+1
    sizes=[m,N]+[1]*(q-1)
    n=sum(sizes)
    V=[list(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(g)]
    A=[]
    for i,cell in enumerate(V):
        for j in range(len(cell)):
            inside={cell[(j+r)%len(cell)] for r in range(1,1+([d,e]+[0]*(q-1))[i])}
            A.append(inside|set(V[(i+1)%g]))
    for i in range(t):A[i].remove(m)
    R=rev(A)
    assert strong(A) and prime(A) and free(A,q)
    assert len(set(map(len,A)))>1 and len(set(map(len,R)))>1
    assert len(A[0])!=len(R[0]) and 1+q*max(map(len,R))>n
    H=balls(A,q-1)
    a=q//2;b=q-a
    Ha,Hb=rev(H[a]),rev(H[b])
    C=[2*q*len(A[i])+2*(n-1)-sum(len(X[i]) for X in [H[a],H[b],Ha,Hb]) for i in range(n)]
    B=[q*len(R[i])+n-1-len(H[-1][i]) for i in range(n)]
    W=lcm(*sizes)
    y=[W//s for s in sizes for _ in range(s)]
    for i in range(n):
        w=2*(q==2)+(q==3)
        assert C[i]==(2*q*(d+N)-(2*q-w)*(i<t) if i<m else
                     2*q*(e+1)+w*t*(i==m) if i<m+N else 2*q*(m if i==n-1 else 1))
        assert B[i]==(g*(d+1)+(q==2 and i<t) if i<m else g*(e+m)-q*t*(i==m) if i<m+N else g*(N if i==m+N else 1))
        assert y[i]+q*sum(y[j] for j in R[i])==sum(y)-q*t*y[0]*(i==m)
    good,bad=(B,C) if failC else (C,B)
    assert all(len({y[i] for i in range(n) if good[i]==u})==1 for u in set(good))
    strict_labels(q,e,sizes,R,y,good)
    assert set(bad[m:m+N])&set(bad[m+N:])
    assert N>20*g and t*(N-q)>=m
    assert F(q,g)*(F(1,g)-F(2,N))>F(1,g*q)+F(2,N)
    assert gcd(e,N)==1 and (-q*e)%N==1
    # All coefficients in the cyclic-operator factorization.
    K=[int(1<=j<=e)-int(j>=N-e) for j in range(N)]
    for j in range(N):
        assert K[j]-K[j-1]==(j==0)-(j==(-e)%N)-(j==(-e*(q-1))%N)+(j==1)
    return n

def separations():
    print("Strong prime separation orders:",
          [family(q,max(16,10*(q-1)),f) for q in range(2,5) for f in (True,False)])
    for q in range(2,16):
        A=power(2*q+1,2)
        H=balls(A,q-1)
        for a in range(1,q):
            assert all(sum(r)==0 for r in score(A,H,q,a,True))
        assert all(len(S)==2*q-2 for S in H[q-1])


def fact(k):
    z=1
    for j in range(2,k+1):z*=j
    return z

def margin(T,q,a):
    h=max(0,q*a-1)
    return sum(fac(q,j)*T[j]*h**(q-j) for j in range(3,q+1))-h**(q-1)

def traces(M,k):
    n=len(M)
    rows=[[(j,t) for j,t in enumerate(r) if t] for r in M]
    T=[n]
    P=[[int(i==j) for j in range(n)] for i in range(n)]
    root=[1]
    for _ in range(k):
        P=[[sum(t*P[j][l] for j,t in row) for l in range(n)] for row in rows]
        T.append(sum(row[i] for i,row in enumerate(P)))
        root.append(P[0][0])
    return T,root

def soft():
    # Rational real Schur blocks. Off-block entries change the departure
    # from normality while the trace powers and both energy ledgers agree.
    for i in range(1,8):
        M=[[4,i,2,1],[0,1,-2,3],[0,2,1,-i],[0,0,0,-1]]
        h=sum((M[j][k]+M[k][j])**2 for j in range(4) for k in range(4))
        w=sum((M[j][k]-M[k][j])**2 for j in range(4) for k in range(4))
        off=2*i*i+14
        assert h==4*(16+2+1)+2*off and w==4*8+2*off
        T,_=traces(M,7)
        for j,r in enumerate(real_powers(1,4),3):
            assert T[j]==4**j+2*r+(-1)**j
        assert T[2]==16+3-8
    count=tight=0
    for n in range(2,10):
        for seed in range(32):
            Q=6
            A=[[0]*n for _ in range(n)]
            x=[1+(i*i+seed*i+seed)%4 for i in range(n)]
            if seed%4==0:x=[1]*n
            for i in range(n):
                A[i][i]=(seed+i)%4
                for j in range(i):
                    h=(seed*23+i*31+j*17+i*j*13)%7
                    A[i][j]=h
                    A[j][i]=6-h-((i+j+seed)%3 if seed%5==0 and h<=4 else 0)
            M=[[z*t for z,t in zip(row,x)] for row in A]
            u=min(map(sum,M));W=Q*sum(x)
            if not u:continue
            T,_=traces(M,8)
            for q in range(3,9):
                h=q*u-W
                if h<=0:continue
                delta=sum(fac(q,j)*T[j]*h**(q-j) for j in range(3,q+1))-W*h**(q-1)
                assert delta>=0
                count+=1;tight+=delta==0
            if seed%8:continue
            C=[[F(t*u,Q*sum(m)) for t in row] for row,m in zip(A,M)]
            x=[F(v,sum(x)) for v in x]
            a=F(u,W)
            assert mv(C,x)==[a]*n
            G=[[1-C[i][j]-C[j][i] for j in range(n)] for i in range(n)]
            assert min(map(min,G))>=0
            g=1-2*a
            var=sum(x[i]*(v-g)**2 for i,v in enumerate(mv(G,x)))
            Y=Z=U0=0
            for i in range(n):
                for j in range(n):
                    for k in range(n):
                        t=x[i]*x[j]*x[k]*G[i][j]
                        Y+=t*C[i][k]*C[j][k]
                        U0+=t*C[k][i]*C[k][j]
                        Z+=t*G[j][k]*G[k][i]
            P,_=traces([[v*t for v,t in zip(row,x)] for row in C],7)
            assert Y-U0==var and 2*P[3]-(3*a-1)**2==3*Y-Z
            assert P[4]>=quart(a)
            if a>=F(1,3):
                assert P[5]+F(3,5)*a*a*P[3]>=fifth(a)
                assert P[6]+F(3,4)*a*a*P[4]>=F(7,4)*a**6-a**5*g/2
                assert P[7]+F(9,10)*a*a*P[5]+F(1,4)*a**4*P[3]>=F(43,20)*a**7-a**6*(F(11,5)*g+F(1,4))/2
    assert margin([1,F(1,2),F(1,4),F(1,8)],3,F(1,2))==0
    assert (count,tight)==(1095,0)
    print("Active scalar-kernel tests:",count,"ties:",tight)

def ham(q,d,s):
    n=q*d-s
    A=power(n,d)
    for i in range(n-d,n-1):
        A[i].remove(0)
        A[i].add((i+d+1)%n)
    return A

def graph_margin(A,q):
    n=len(A);d=len(A[0]);h=q*d-n
    assert h>0 and all(len(r)==d and (i+1)%n in r for i,r in enumerate(A))
    assert rev(A)[0]=={n-1} and free(A,2)
    T,r=traces([[int(j in S) for j in range(n)] for S in A],q)
    z=sum(fac(q,j)*T[j]*h**(q-j) for j in range(3,q+1))-n*h**(q-1)
    assert z>=0
    return z,T,r

def sparse():
    count=0
    for q in range(3,9):
        for d in (4,6,8):
            for s in range(1,d-2):
                A=ham(q,d,s)
                n=len(A)
                # Change the exceptional row, preserving primeness.
                A[0].remove(2);A[0].add(d+1)
                assert prime(A)
                z,T,r=graph_margin(A,q)
                assert not any(r[1:]) and not any(T[1:q])
                C=choose(s+q-1,q-1)
                loss=sum(choose(s-h+q-2,q-2)*sum((i+d-h)%n not in A[i] for i in range(n))
                         for h in range(s+1))
                assert T[q]>=n*C-q*loss
                count+=1
    trials=improvements=0
    for q,d in [(3,4),(4,3),(4,4),(5,3),(6,3),(7,3),(8,3)]:
        A=ham(q,d,1)
        n=len(A)
        best=graph_margin(A,q)[0]
        for step in range(2*n):
            i=(step*7+step//n)%n
            v=next(t for t in sorted(A[i]) if t!=(i+1)%n)
            for u in range(1,n):
                if u==i or u in A[i] or i in A[u]:continue
                A[i].remove(v);A[i].add(u)
                z=graph_margin(A,q)[0]
                trials+=1
                if z<best:
                    best=z;improvements+=1;break
                A[i].remove(u);A[i].add(v)
                if trials%3==0:break
    # Certify the cyclic deficit convolution, including an arbitrary
    # extra deletion in the normal step range.
    for q in range(3,9):
        for s in range(1,12):
            d=s+3
            n=q*d-s
            C=choose(s+q-1,q-1)
            assert sum(choose(s-h+q-2,q-2) for h in range(s+1))==C
            assert (n-q)*C*fact(q-1)>=n*s**(q-1)
    for q in range(3,46):
        for d in range(2,q+1):
            for s in range(1,min(d,9)):
                n=q*d-s
                W=[fact(q)//fact(q-j)*s**(q-j) for j in range(3,q+1)]
                assert min(W)==min(W[0],W[-1])
                if s==1 and q>=4:assert min(W)>=n
    print("Sparse prime families:",count,"Hamiltonian swaps:",trials,"improving:",improvements)


if __name__=="__main__":
    votes()
    schur()
    flags()
    analytic()
    soft()
    sparse()
    ball_checks()
    subset_checks()
    controls5()
    separations()
    print("PASS")

