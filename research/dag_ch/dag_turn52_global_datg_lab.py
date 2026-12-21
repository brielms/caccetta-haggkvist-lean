"""Turn 52. Exact integer lab. No imports from earlier turns. Run with -B."""
from fractions import Fraction as Q
from math import comb, factorial, prod
from itertools import combinations, product
from random import Random
from collections import Counter
import numpy as np

MIR = (1638,7612,4440,12320,8320,6480,4752,10504,13312,6554,6232,12292,8208,1)
REL = (7686,15884,15896,16176,16224,16321,16259,16135,2561,1024,10240,4096,8704,256)
Z = (1,2,3,4,8,9,16,17)


def rows(ms):
    return np.array([[m >> i & 1 for i in range(len(ms))] for m in ms], dtype=np.int64)


def cay(n, steps):
    return np.array([[int((j-i) % n in steps) for j in range(n)] for i in range(n)], dtype=np.int64)


def interval(d, n=None):
    return cay(n or (3*d+1), range(1, d+1))


def lex(a, b):
    return np.kron(a, np.ones_like(b))+np.kron(np.eye(len(a), dtype=np.int64), b)


def gaps(a):
    return 1-np.eye(len(a), dtype=np.int64)-a-a.T


def masks(a):
    return [sum(1 << int(i) for i in np.flatnonzero(r)) for r in a]


def strong(a):
    def visit(g):
        old, s = 0, 1
        while old != s:
            old = s
            for i, m in enumerate(g):
                if s >> i & 1:
                    s |= m
        return s == (1 << len(g))-1
    return visit(masks(a)) and visit(masks(a.T))


def prime(a):
    # Close every pair under all outsiders distinguishing it from its first member.
    n = len(a)
    full = (1 << n)-1
    out, inc = masks(a), masks(a.T)
    for i in range(n-1):
        diff = [(out[i]^o) | (inc[i]^p) for o,p in zip(out,inc)]
        for j in range(i+1,n):
            s = (1 << i) | (1 << j)
            new = 1 << j
            while new and s != full:
                bit = new & -new
                add = diff[bit.bit_length()-1] & ~s
                new = (new ^ bit) | add
                s |= add
            if s != full:
                return False
    return True


def properties(a):
    assert a.dtype == np.int64 and len(a) <= 512
    f, aa = gaps(a), a@a
    assert (a>=0).all() and (f>=0).all()
    arc = a.astype(bool)
    legal = not (aa[arc.T]).any()
    sat = legal and not ((f==1) & (aa==0)).any()
    out = (a@a.T)[arc].all() and a.sum(1).min()>0
    inn = aa[arc].all() and a.sum(0).min()>0
    rev = (a.T@a)[arc].all() and a.sum(0).min()>0
    k4 = any((a[np.ix_(ids,ids)]).any() for i,j in zip(*a.nonzero())
             if len(ids := np.flatnonzero(a[i]*a[j]))>=2)
    return tuple(map(bool, (legal,sat,out,inn,rev,k4)))


def cubic(a):
    f = gaps(a)
    c = a@a.T
    y = int((f*c).sum())//2
    z = int((f*(f@f)).sum())//6
    t = int((a.T*(a@a)).sum())
    d = int(a[0].sum())
    n = len(a)
    if (a.sum(1)==d).all():
        h = 1+3*d-n
        assert 2*t == n*h*(h+1)+6*(y-z)
    return y,z,t


def minima(a,w,check=False):
    # 3 Phi and 3 V, with x=w/3. A hinge-square sweep in integer coefficients.
    W = sum(w)
    assert len(a)<=512 and min(w)>=0 and 0<W<=10**7 and a.dtype==np.int64
    o = (a@w).tolist()
    g = W*W - sum(x*(x+2*y) for x,y in zip(w,o))
    starts = Counter(o)
    ends = Counter(x+y for x,y in zip(w,o))
    knots = sorted(starts.keys() | ends.keys() | {0,W})
    ans = []
    for caps in (True,False):
        m, l, k = -3,0,g
        best, denom, at = g,1,(0,1)
        for j,x in enumerate(knots):
            v = (m*x-2*l)*x+k
            if v*denom < best:
                best,denom,at = v,1,(x,1)
            r = 3*(starts[x] - (ends[x] if caps else 0))
            m += r
            l += x*r
            k += x*x*r
            if m>0 and j+1<len(knots) and m*x<l<m*knots[j+1]:
                v = m*k-l*l
                if v*denom < best*m:
                    best,denom,at = v,m,(l,m)
        if not caps:
            assert m*W>=l
        if check:
            b,q = at
            z = sum(max(0,b-q*u)**2 - caps*max(0,b-q*(u+x))**2 for x,u in zip(w,o))
            assert (3*(z-b*b)+q*q*g)*denom==q*q*best
        ans.append((Q(best,denom*3*W*W),Q(*at)))
    assert ans[0][0] <= ans[1][0]
    return ans


def saturate(a,rng):
    a = a.copy()
    holes = list(zip(*gaps(a).nonzero()))
    rng.shuffle(holes)
    for i,j in holes:
        if not a[j,i] and not (a[j]@a[:,i]):
            a[i,j]=1
    return a


def insert(a,i,j,rng):
    a = a.copy()
    a[j,i]=0
    for k in np.flatnonzero(a[j]*a[:,i]):
        if rng.randrange(2):
            a[j,k]=0
        else:
            a[k,i]=0
    a[i,j]=1
    return saturate(a,rng)


def regular_walk(seed=5203,steps=18000):
    # Swap one outgoing arc, or reverse one directed triangle. All moves preserve outdegrees.
    rng=Random(seed)
    counts=Counter()
    for d in [4,7,10,15,21]:
        for h in sorted({1, (d+1)//3, (2*d+1)//3}):
            n=3*d+1-h
            a=interval(d,n)
            assert cubic(a)[:2]==(0,0)
            best=None
            for j in range(steps//15):
                i=rng.randrange(n)
                k=rng.choice(np.flatnonzero(a[i]).tolist())
                if rng.randrange(7)==0:
                    cand=np.flatnonzero(a[k]*a[:,i]).tolist()
                    if not cand:
                        continue
                    l=rng.choice(cand)
                    rem=[(i,k),(k,l),(l,i)]
                    add=[(k,i),(l,k),(i,l)]
                    change=sum(int(a[v]@a[:,u]-a[u]@a[:,v]) for u,v in add)+3
                else:
                    cand=np.flatnonzero((a[i]+a[:,i])==0).tolist()
                    cand.remove(i)
                    if not cand:
                        continue
                    l=rng.choice(cand)
                    rem=[(i,k)]
                    add=[(i,l)]
                    change=int((a[l]-a[k])@a[:,i])
                # Number of cyclic triangles changes by change. Audit even rejected proposals.
                b=a.copy()
                for u,v in rem: b[u,v]=0
                for u,v in add: b[u,v]=1
                assert not (b+b.T>1).any() and (b.sum(1)==d).all()
                y,z,t=cubic(b)
                if best is None: best=n*h*(h+1)//2
                assert t==best+3*change
                counts["trials"]+=1
                counts["sharp"]+=y==z
                counts["both"]+=y==z and z>0
                counts["nonregular_in"]+=int((b.sum(0)!=d).any())
                if y<z:
                    raise AssertionError((masks(b),y,z))
                if change<=0 or rng.randrange(1+change*(1+j%100//5))==0:
                    a,best=b,t
                if j%300==299:
                    a=interval(d,n)
                    best=n*h*(h+1)//2
    return counts


def cubic_sweep(a,w,t=None):
    # Exact minimization over H>=0 of the extended cubic.  Work in z=2H.
    W=sum(w)
    assert W<=10**7 and min(w)>=0
    s=[x+3*y-W for x,y in zip(w,(a@w).tolist())]
    if t is None:
        b=a.astype(object)*np.array(w,dtype=object)
        t=int(((b@b)*b.T).sum())
    m,l,k=-W,0,8*t
    changes={}
    for x,u in zip(w,s):
        if x:
            # coefficients of m z^2 + l z + k
            changes.setdefault(max(0,2*u),[]).append((x,-4*x*u,4*x*u*u))
            changes.setdefault(max(0,2*u+x),[]).append((2*x,-2*x*(2*u+x),0))
    best,den,at=8*t+sum(4*x*min(u,0)**2 for x,u in zip(w,s)),1,(0,1)
    knots=sorted({0}|changes.keys())
    for j,z in enumerate(knots):
        for r,p,c in changes.get(z,()):
            m+=r
            l+=p
            k+=c
        v=(m*z+l)*z+k
        if v*den<best:
            best,den,at=v,1,(z,1)
        if m>0 and 2*m*z < -l and (j==len(knots)-1 or -l<2*m*knots[j+1]):
            v=4*m*k-l*l
            if v*den<4*m*best:
                best,den,at=v,4*m,(-l,2*m)
    assert m==2*W
    z,q=at
    test=8*t*q*q+sum(x*(max(0,z-2*u*q)**2-z*z+2*z*max(0,z-(2*u+x)*q))
                     for x,u in zip(w,s))
    assert test*den==q*q*best
    # Check 2H times the one-site Phi comparison in the same units.
    f=sum(max(0,x-u)**2-max(0,-u)**2-x*x-2*x*u for x,u in zip(w,s))
    assert test>=8*t*q*q+z*q*f
    return Q(best,4*den*W**3),Q(z,2*q),min(2*u+x for x,u in zip(w,s) if x)


def cyclic_seeds():
    for n in (31,63,127):
        s=[1<<j for j in range(n.bit_length())]
        for i in range(1,n):
            if (n-i in s or i in s or (-2*i)%n in s or 3*i%n==0 or
                    any((-i-k)%n in s for k in s)): continue
            s.append(i)
        yield cay(n,s)


def irregular_primes(rng,count):
    seed=cay(31,Z)
    a=seed
    seen=set()
    for j in range(3500):
        if j%37==0: a=seed
        i,k=rng.choice(list(zip(*gaps(a).nonzero())))
        b=insert(a,i,k,rng)
        if b.tobytes() in seen: continue
        seen.add(b.tobytes())
        if all(properties(b)) and prime(b) and strong(b):
            a=b
            if min(b.sum(1))==max(b.sum(1)): continue
            yield b
            count-=1
            if count==0: return
    raise AssertionError("prime generator stalled")


def twist(rng,d):
    # A partial join with independent missing permutations between consecutive cells.
    a=lex(interval(d),interval(2))
    for j in range(3*d+1):
        perm=list(range(7))
        rng.shuffle(perm)
        for i,k in enumerate(perm): a[7*j+i,7*((j+1)%(3*d+1))+k]=0
    return a


def fixtures(rng):
    a,b=interval(1),interval(2)
    for name,g in [('Mirror14',rows(MIR)),('Relax14',rows(REL)),('Z31',cay(31,Z)),
                   ('4^2',lex(a,a)),('4^3',lex(a,lex(a,a))),
                   ('7^2',lex(b,b)),('7[4]',lex(b,a)),('4[7]',lex(a,b)),
                   ('twist1',twist(rng,1)),('twist2',twist(rng,2))]:
        yield name,g
    for i,g in enumerate(cyclic_seeds()): yield 'binary'+str(i),g
    for i,g in enumerate(irregular_primes(rng,36)): yield 'mut'+str(i),g
    for i in range(8):
        g=lex(b,a)
        for j in range(3):
            u,v=rng.choice(list(zip(*gaps(g).nonzero())))
            g=insert(g,u,v,rng)
        yield 'edit'+str(i),g


def unequal(rng,n):
    return [rng.randrange(1,256) for _ in range(n)]


def near_face(rng,a):
    n=len(a)
    i=rng.randrange(n)
    f=gaps(a)
    ids=[i]
    for j in rng.sample(range(n),n):
        if j!=i and not f[j,ids].any(): ids.append(j)
    return [rng.randrange(64,513) if i in ids else rng.randrange(1,4) for i in range(n)]


def mutate(rng,w):
    v=w.copy()
    for _ in range(1+rng.randrange(1+len(w)//7)):
        i,j=rng.sample(range(len(w)),2)
        amount=rng.randrange(1,v[i]+1)
        if v[i]>amount:
            v[i]-=amount
            v[j]+=amount
        elif v[j]>1:
            v[j]-=1
            v[i]+=1
    return v


def search_legal():
    rng=Random(520019)
    stats=Counter()
    record=[None]*3
    labels=set()
    for name,a in fixtures(rng):
        n=len(a)
        legal,sat,out,inn,rev,k4=properties(a)
        assert legal
        f=gaps(a)
        aa=a@a
        assert np.array_equal(aa,aa*(a+f))
        assert cubic(a)[2]==0
        isprime=prime(a) and strong(a)
        hard=out and inn and rev and k4 and isprime and sat
        if name.startswith('mut'): assert hard
        if name in ('Mirror14','Relax14','4^2','4^3','Z31','twist1','twist2') or name.startswith('binary'):
            print(name,'sat O I rev K4 strong-prime',tuple(map(int,(sat,out,inn,rev,k4,isprime))))
        stats['graphs']+=1
        labels.add(a.tobytes())
        stats['hard']+=int(hard)
        for obj in range(3):
            for start in range(3):
                w=([128]*n if start==0 else unequal(rng,n) if start==1 else near_face(rng,a))
                current=None
                for j in range(28):
                    v=mutate(rng,w) if j else w
                    (ph,bp),(vv,bv)=minima(a,v,True)
                    cu,h,cap=cubic_sweep(a,v,0)
                    values=(ph,vv,cu)
                    if min(values)<0: raise AssertionError((name,masks(a),v,values,bp,bv,h))
                    stats['weights']+=1
                    stats['hard weights']+=int(hard)
                    stats['upper changes optimum']+=int(ph<vv)
                    stats['positive H cap']+=int(cap>0)
                    stats['hard positive H cap']+=int(hard and cap>0)
                    stats['positive cubic min']+=int(cu>0)
                    for k,val in enumerate(values):
                        if hard and (record[k] is None or val<record[k][0]):
                            record[k]=(val,name)
                    if current is None or values[obj]<=current or rng.randrange(40)==0:
                        w,current=v,values[obj]
    stats['distinct labeled']=len(labels)
    print('legal search',dict(stats),'hard minima',record)


def illegal_search():
    rng=Random(52525)
    stats=Counter()
    cases=[interval(d,n) for d in (1,3,8,13) for n in sorted({2*d+1,3*d,3*d-1}) if n>2*d]
    cases += [lex(interval(1,3),interval(1)),lex(interval(2),interval(1,3)),
              lex(interval(1,3),interval(1,3)),lex(interval(1),interval(3,9))]
    for a in cases:
        n=len(a)
        d=int(a.sum(1)[0])
        assert (a.sum(1)==d).all() and (a.sum(0)==d).all() and n<=3*d
        assert cubic(a)[2]>0
        p=Q(n,1+3*d)
        assert p<1
        for k in range(3):
            v=[128]*n
            best=None
            for j in range(120):
                w=mutate(rng,v) if j else v
                (ph,_),(vv,_)=minima(a,w,True)
                cu,h,cap=cubic_sweep(a,w)
                if not j:
                    assert ph<0 and vv<0
                    assert cap>0
                    stats['sharp uniform']+=int(cu==0)
                if cu<0:
                    raise AssertionError((masks(a),w,cu,h,cap))
                stats['tests']+=1
                stats['negative Phi']+=int(ph<0)
                stats['negative V']+=int(vv<0)
                score=(ph,vv,cu)[k]
                if best is None or score<=best or rng.randrange(35)==0:
                    best,v=score,w
    print('illegal search',len(cases),dict(stats))


def trace_walk(a,w,q):
    b=a.astype(object)*np.array(w,dtype=object)
    return int(np.trace(np.linalg.matrix_power(b,q)))


def tensor(a,w,h2,q):
    # h2 = twice H.  The value is multiplied by 2^(q-1).
    r=q-1
    W=sum(w)
    s=[x+q*y-W for x,y in zip(w,(a@w).tolist())]
    t=trace_walk(a,w,q)
    val=(2**r)*factorial(r)*t+sum(x*(max(0,h2-2*u)**r-h2**r) for x,u in zip(w,s))
    return val,s


def algebra():
    # Symbolic coefficient identities and instance checks use integers or rationals.
    import sympy as sy
    x,s,H,n,d,t,v,y,z=sy.symbols('x s H n d t v y z')
    r=sy.Symbol('r')
    # Contractions for U=J-A-A^t, v=||A^t 1||^2, t=tr(A^2 A^t).
    u3=n**3-6*n*n*d+3*(3*n*d*d+v)-2*x-6*t
    uaa=v-2*t
    assert sy.expand(3*uaa-u3-2*x+n*(n-3*d)**2)==0
    h=1+3*d-n
    assert sy.expand(n*(n-3*d)**2+3*(2*y+n*d)-(6*z+3*n*(n-1-2*d)+n)
                     -6*(y-z)-n*h*(h+1))==0
    assert sy.expand((h+sy.Rational(1,2))**2-sy.Rational(1,4)-h*(h+1))==0
    assert sy.cancel((x-s)**2-x*x-2*x*s/(r-1)-s*s+2*x*s*r/(r-1))==0
    assert sy.expand((1-s)*(1-(r-1)*s)-(1-r*s+(r-1)*s*s))==0
    assert sy.expand(1-r*s+(r-1)*s/2-(1-(r+1)*s/2))==0
    # Uncapped comparison on the three Phi pieces.
    assert sy.expand(x*((H-s)**2-H**2)-H*(-4*x*s)/2-x*s**2)==0
    assert sy.expand(x*((H-s)**2-H**2)-H*(s**2-4*x*s)/2-(x-H/2)*s**2)==0
    assert sy.expand(-x*H**2-H*(-x**2-2*x*s)/2-x*H*(s+x/2-H))==0
    # Fourth moment for a sum of independent centered Bernoulli variables.
    p,m=sy.symbols('p m')
    coef=sy.expand(((1-p)*sy.exp(-p*x)+p*sy.exp((1-p)*x)).series(x,0,5).removeO())
    assert sy.expand(24*(m*coef.coeff(x,4)+m*(m-1)*coef.coeff(x,2)**2/2)
                     -m*p*(1-p)*(1-3*p*(1-p))-3*m*(m-1)*(p*(1-p))**2)==0
    rng=Random(5222)
    for q in range(3,12):
        for _ in range(30):
            a=interval(rng.randrange(1,6),None) if q==3 else cay(q*3+1,[1,2,3])
            w=unequal(rng,len(a))
            W=sum(w)
            o=(a@w).tolist()
            g=(gaps(a)@w).tolist()
            s=[x+q*u-W for x,u in zip(w,o)]
            v=[W-q*u for u in o]
            step=int(a[0].sum())
            def shifted(i,k): return v[(i+step*k)%len(a)]
            for i in range(len(a)):
                assert q*w[i]==sum(shifted(i,k) for k in range(q))
                assert q*g[i]==(q-2)*W-sum(shifted(i,k) for k in range(1,q-1))
            lhs=(q-2)*(sum(max(0,u)**2 for u in v)-W*W)+q*sum(x*y for x,y in zip(w,g))
            rhs=sum((q-2)*(max(0,x-u)**2-x*x)-2*x*u for x,u in zip(w,s))
            assert lhs==rhs and lhs>=0
            r=q-1
            for i in range(80):
                x=rng.randrange(1,600)
                u=rng.randrange(-x//r+1,2*x+1)
                H=rng.randrange(1,2*(r*u+x)+1)
                # Actual scalar threshold H/(2r)
                b=2*r
                assert 2*x*(max(0,H-b*u)**r-H**r)>=b*H**(r-1)*(
                    (r-1)*(max(0,x-u)**2-x*x)-2*x*u)
        d=6
        for diff in (0,1,3,5):
            n=q*d-diff
            a=interval(d,n)
            assert all(trace_walk(a,[1]*n,k)==0 for k in range(1,q))
            assert trace_walk(a,[1]*n,q)==n*comb(diff+q-1,q-1)
            assert factorial(q-1)*comb(diff+q-1,q-1)>=diff**(q-1)
        # strict finite lift of an equality-order hypothetical failure, degree count only
        assert (q+1)*q*d < q*((q+1)*d+1)
    print('symbolic, interval and all-cutoff transfer checks passed')


def regular_gap(a):
    d=int(a[0].sum())
    assert (a.sum(1)==d).all()
    y,z,t=cubic(a)
    g=gaps(a)+np.eye(len(a),dtype=np.int64)
    assert 3*int((g*(a@a.T)).sum())-int((g*(g@g)).sum())==2*t-len(a)*(len(a)-3*d)**2
    return y,z,t


def hall_test():
    for r in (3,5,9):
        m=3*r+1
        d=m+3
        n=3*d
        c=m+2-r
        a=np.zeros((n,n),dtype=np.int64)
        l=m+2
        a[0,l:l+d]=1
        a[1,l+d-c:l+2*d-c]=1
        a[2:l,2:l]=interval(r)
        a[2:l,l+2*d-c:]=1
        a[l:,l:]=interval(d,n-l)
        y,z,t=regular_gap(a)
        assert y>z and t>0 and (gaps(a)>=0).all()
        s=[(0,1)]+[(i,k) for i in (0,1) for k in range(2,l)]
        assert all(gaps(a)[i,j] for i,j in s)
        assert sum(int(a[i]@a[j]) for i,j in s)==c<m
        if r==3: print('Hall obstruction',n,m,c,(y,z,t))
    for t in (4,10,20):
        d=t*t
        n=3*d+1-t
        assert n>2*d and 2*comb(t+1,2)==t*(t+1)
        if t<=10:
            assert regular_gap(interval(d,n))==(0,0,n*t*(t+1)//2)


def sampling():
    # Exact enumeration of the ordered simple cycles in a sample with repeated types.
    c=np.array([[0,3,1],[1,0,4],[4,1,0]],dtype=np.int64)
    w=[1,2,4]
    D=5
    assert (c+c.T<=D).all()
    N=4
    from itertools import permutations
    for k in (3,4):
        total=0
        for lbl in product(range(3),repeat=N):
            prob=prod(w[i] for i in lbl)
            for walk in permutations(range(N),k):
                total+=prob*prod(int(c[lbl[u],lbl[v]]) for u,v in zip(walk,walk[1:]+walk[:1]))
        assert total==prod(range(N-k+1,N+1))*trace_walk(c,w,k)*sum(w)**(N-k)
        assert Q(total,D**k*sum(w)**N)==Q(factorial(N)*trace_walk(c,w,k),
                                                  factorial(N-k)*(D*sum(w))**k)
    # A Markov realization of fractional rows with reciprocation.
    p=[[Q(0),Q(2,3),Q(1,3)],[Q(1,4),Q(0),Q(3,4)],[Q(3,4),Q(1,4),Q(0)]]
    u=[Q(5,4),Q(1),Q(3,2)]
    assert all(sum(row)==1 for row in p)
    assert all(p[i][j]/u[j]+p[j][i]/u[i]<=1 for i,j in product(range(3),repeat=2))
    U=sum(u)
    C=np.array([[p[i][j]/u[j] for j in range(3)] for i in range(3)],dtype=object)
    K=C*np.array([v/U for v in u],dtype=object)
    assert np.trace(K@K@K)*U**3==np.trace(np.linalg.matrix_power(np.array(p,dtype=object),3))
    # Random cyclic rounding at all shifts, with a doubly represented 2-way pair.
    orders=(2,4,2)
    out=np.array([[0,2,1],[1,0,1],[1,2,0]],dtype=np.int64)
    counts=[]
    for shifts in product(range(2),repeat=3):
        a=np.zeros((sum(orders),sum(orders)),dtype=np.int64)
        start=np.cumsum((0,)+orders)
        for shift,(i,j) in zip(shifts,combinations(range(3),2)):
            for x in range(start[i],start[i+1]):
                for y in range(start[j],start[j+1]):
                    if (x-y+shift)%2: a[x,y]=1
                    else: a[y,x]=1
        assert (gaps(a)>=0).all() and (a.sum(1)==[3,3,2,2,2,2,3,3]).all()
        counts.append(cubic(a)[2])
    assert sum(counts)==len(counts)*int(np.trace(out@out@out))
    print('finite sample and coupled orientation checks passed')


def variable_lex(a,blocks):
    return np.block([[blocks[i] if i==j else np.full((len(u),len(v)),a[i,j],dtype=np.int64)
                     for j,v in enumerate(blocks)] for i,u in enumerate(blocks)])


def substitution_checks():
    rng=Random(5217)
    for q in range(3,9):
        for _ in range(12):
            n=q+1
            a=interval(1,n) if rng.randrange(2) else interval(1,q)
            cells=[interval(1,rng.choice([q,q+1])) for _ in range(len(a))]
            b=variable_lex(a,cells)
            ws=[unequal(rng,len(t)) for t in cells]
            weights=sum(ws,[])
            masses=list(map(sum,ws))
            H=rng.randrange(0,sum(weights))
            outer,s=tensor(a,masses,H,q)
            actual,v=tensor(b,weights,H,q)
            pieces=0
            for u,g,x in zip(s,cells,ws):
                hi=H-2*u
                inner,_=tensor(g,x,hi,q)
                pieces+=inner+sum(x)*(hi**(q-1)-max(0,hi)**(q-1))
            assert actual==outer+pieces
            assert trace_walk(b,weights,q)==trace_walk(a,masses,q)+sum(
                trace_walk(g,x,q) for g,x in zip(cells,ws))
            assert all(trace_walk(b,weights,k)==0 for k in range(2,q))
        for d in (1,2,3):
            a=interval(d,q*d+1)
            b=lex(a,interval(1,q+1))
            assert tensor(b,[1]*len(b),0,q)[0]==0
            assert tensor(b,[1]*(len(b)),2,q)[0]==0
    for n in (3,4,5,6,7,9,10,13):
        a=interval((n+1)//3,n)
        for j in (3,5,9):
            g=interval((j-1)//2,j)
            b=lex(a,g)
            y,z,t=regular_gap(b)
            assert y==z
            assert 2*t==2*j**3*cubic(a)[2]+n*j*(j*j-1)//4
    print('heterogeneous substitution and tournament corrections passed')


def active_search():
    # Evolve the graph and the mass vector together, keeping all neighborhood filters.
    rng=Random(520030)
    records=[]
    counts=Counter()
    for goal in range(3):
        base=cay(31,Z)
        parent=base
        best=None
        for i in range(800):
            if i%80==0:
                parent=base
                w=near_face(rng,parent)
                old=None
            p,q=rng.choice(list(zip(*gaps(parent).nonzero())))
            b=insert(parent,p,q,rng)
            if not all(properties(b)) or not strong(b) or not prime(b): continue
            counts['accepted filter']+=1
            trial=None
            for step in range(14):
                v=w if step==0 else mutate(rng,trial[1])
                (ph,_),(vv,_)=minima(b,v,True)
                cu=cubic_sweep(b,v,0)[0]
                counts['trials']+=1
                score=(ph,vv,cu)[goal]
                if min(ph,vv,cu)<0:
                    raise AssertionError((masks(b),v,ph,vv,cu))
                if trial is None or score<trial[0]:
                    trial=(score,v)
            if old is None or trial[0]<=old or rng.randrange(5)==0:
                old,w=trial
                parent=b
            if best is None or trial[0]<best: best=trial[0]
        records.append(best)
    print('joint evolution',dict(counts),records)


def extension_tests():
    n=103
    s=sorted({j*j%n for j in range(1,n)})
    for k in (0,4,7):
        a=cay(n,s[k:])
        m,i=masks(a),masks(a.T)
        # Translation places the first label of any triple at zero.
        level=min((u&v&w).bit_count() for j,l in combinations(range(1,n),2)
                  for u,v,w in product([i[0],m[0]],[i[j],m[j]],[i[l],m[l]]))
        assert level>0 and prime(a) and strong(a)
        y,z,t=regular_gap(a)
        d=len(s)-k
        assert y>=z and 2*t>=n*(3*d-n)**2>0
        assert Q(t,n**3)>=Q(3*d-n,12*n)**6/25
        assert cubic_sweep(a,[1]*n)[0]>=0
        print('triple extension',n,k,level,(y,z,t))
    # Exact overlay and row trimming. Verify the witness preservation and walk edit cost.
    rng=Random(520036)
    base=interval(2,5)
    a=np.kron(base,np.ones((48,48),dtype=np.int64))
    n=len(a)
    noise=np.zeros_like(a)
    for i,j in combinations(range(n),2):
        u=rng.randrange(100)
        if u<18: noise[i,j]=1
        if 18<=u<36: noise[j,i]=1
    b=noise+a*(1-noise-noise.T)
    d=int(b.sum(1).min())
    assert d>int(noise.sum(1).max())
    for i in range(n):
        cut=rng.sample(np.flatnonzero(b[i]-noise[i]).tolist(),int(b[i].sum())-d)
        b[i,cut]=0
    assert (b>=noise).all() and (gaps(b)>=0).all() and (b.sum(1)==d).all()
    edits=int(np.abs(b-a).sum())
    assert abs(cubic(b)[2]-cubic(a)[2])<=3*edits*n
    assert regular_gap(b)[0]>=regular_gap(b)[1]
    print('overlay',n,d,edits)


def equalizer_audit():
    import sympy as sy
    for tag,a,expected in [('Mirror',rows(MIR),Q(4630537,4477292)),
                           ('Relax',rows(REL),Q(-484757,363443)),
                           ('Z31',cay(31,Z),Q(31,25)),
                           ('triangle',interval(1,3),Q(3,4)),
                           ('triangle[4]',lex(interval(1,3),interval(1)),Q(3,4)),
                           ('4[7]',lex(interval(1),interval(2)),Q(1))]:
        n=len(a)
        B=sy.eye(n)+3*sy.Matrix(a)
        inv=B.inv()
        ones=sy.ones(n,1)
        p,lam=inv*ones,inv.T*ones
        assert B*p==B.T*lam==ones and sum(p)==sum(lam)==expected
        assert ((min(p)>0 and min(lam)>0)==(tag!='Relax'))
        if tag=='Relax': continue
        # Work in denominator units for the weighted path decomposition and trace.
        scale=int(sy.ilcm(*[v.q for v in p]))
        w=[int(v*scale) for v in p]
        z=a.astype(object)
        paths=(z*np.array(w,dtype=object))@z
        assert np.array_equal(paths,paths*a+paths*a.T+paths*gaps(a))
        t=trace_walk(a,w,3)
        assert t==sum(w[i]*w[j]*paths[i,j]*a[j,i] for i,j in product(range(n),repeat=2))
        e=scale-sum(w)
        if e>=0:
            val,s=tensor(a,w,2*e,3)
            assert s==[e]*n and val==4*(2*t-sum(w)*e**2)
            if e:
                assert t>0 and val>=0
        if tag=='triangle':
            assert Q(2*t,scale**3)==Q(6,64) and Q(sum(w)*e*e,scale**3)==Q(3,64)
            assert tensor(a,w,3,3)[0]==0
    print('equalizers and weighted backward paths passed')


def filling_audit():
    # Check the finite integer realization of (13) on nonconstant block sizes.
    rng=Random(52111)
    trials=0
    for a in [interval(1,3),interval(2,5),interval(2,6),interval(3,8)]:
        for _ in range(8):
            x=[rng.randrange(5,8) for _ in a]
            W=sum(x)
            s=[u+3*v-W for u,v in zip(x,(a@x).tolist())]
            H=min(u+v//2 for u,v in zip(s,x))
            if H<=0: continue
            M=6
            cells=[interval(max(0,M*(v+H-u)//3-1),M*v) for u,v in zip(s,x)]
            b=variable_lex(a,cells)
            assert len(b)==M*W and (gaps(b)>=0).all()
            assert min(b.sum(1))>=M*(W+H)//3-1
            val,_=tensor(a,x,2*H,3)
            actual=2*cubic(b)[2]
            assert actual==2*M**3*trace_walk(a,x,3)+2*sum(cubic(c)[2] for c in cells)
            assert M*W*(M*H-3)**2<=actual<=M**3*(val//4+W*H**2)
            trials+=1
    assert trials>0
    print('finite interval fillings',trials)


def main():
    algebra()
    equalizer_audit()
    filling_audit()
    hall_test()
    sampling()
    substitution_checks()
    extension_tests()
    print('outregular mutations',dict(regular_walk()))
    illegal_search()
    search_legal()
    active_search()
    print('PASS')


if __name__=='__main__':
    main()
