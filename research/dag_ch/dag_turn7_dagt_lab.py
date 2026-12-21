"""Turn 7. Deterministic discovery, exact replay. No file I/O or network.
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn7_dagt_lab.py
"""
from fractions import Fraction as Q
from math import gcd, lcm, exp
from random import Random
from collections import Counter
import sys
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM
from dag_controls import interval, lex, masks, controls, circulant
from dag_identities import extra_fixtures

def enc(a):
    return tuple(sum(1 << int(j) for j in np.flatnonzero(row)) for row in a)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def reach(a,i,k):
    s = a[i]
    for _ in range(1,k):
        t = s
        for j in bits(s):
            t |= a[j]
        s = t
    return s

def prime(a):
    n = len(a)
    allv = (1 << n)-1
    back = [sum(1 << i for i in range(n) if a[i] >> j & 1) for j in range(n)]
    for i in range(n-1):
        for j in range(i+1,n):
            seen, todo = 1 << i, 1 << j
            while todo and seen != allv:
                bit = todo & -todo
                seen |= bit
                k = bit.bit_length()-1
                todo = (todo | (a[i]^a[k]) | (back[i]^back[k])) & ~seen
            if seen != allv:
                return False
    return True

def saturated(a,q):
    return all(i == j or a[i] >> j & 1 or reach(a,j,q-1) >> i & 1
               for i in range(len(a)) for j in range(len(a)))

def mutate(old,q,rng):
    n = len(old)
    a = list(old)
    while True:
        i,j = rng.randrange(n),rng.randrange(n)
        if i != j and not a[i] >> j & 1:
            break
    a[j] &= ~(1 << i)
    while reach(a,j,q-1) >> i & 1:
        path = [j]
        while path[-1] != i:
            u = path[-1]
            if a[u] >> i & 1:
                path.append(i)
            else:
                c = [v for v in bits(a[u]) if reach(a,v,q-1-len(path)) >> i & 1]
                path.append(rng.choice(c))
        k = rng.randrange(len(path)-1)
        a[path[k]] &= ~(1 << path[k+1])
    a[i] |= 1 << j
    todo = [(v,u) for u in range(n) for v in bits(((1<<n)-1) & ~(reach(a,u,q-1) | (1<<u)))
            if not a[v] >> u & 1]
    rng.shuffle(todo)
    for v,u in todo:
        if not reach(a,u,q-1) >> v & 1:
            a[v] |= 1 << u
    return tuple(a)

def guide(a,q):
    h = q-2
    B = np.eye(len(a))+q*a
    p,r = np.linalg.solve(B,np.ones(len(a))),np.linalg.solve(B.T,np.ones(len(a)))
    if min(p.min(),r.min()) <= 1.e-11:
        return None
    R = B*p
    z = q*p.sum()-1-B.T@p
    f = h/z
    t2 = (R@(f*(R@f))).max()-1
    L = z <= h+1.e-10
    U = ~L
    m,g = -0.5,-0.5
    if L.any():
        M = R[L][:,L]
        if U.any():
            M = M+h*R[L][:,U]@np.linalg.solve(np.diag(z[U])-h*R[U][:,U],R[U][:,L])
        m = max(M@f[L])-1
        g = p[L]@(h*M.sum(1)-z[L])
    T = f[:,None]*R
    v = f
    for _ in range(30):
        v = T@v
    a1 = (T@v).sum()/v.sum()-1
    return np.array((t2,m,g,a1,p@f-1)),np.max(abs(p-r))>1.e-10

def anneal(q,steps):
    """Keep every distinct eligible labelled prime, even on a rejected proposal."""
    pool, cache = set(), {}
    for n in ([10,11,12,13,14,15,16,17,19,22] if q==3 else [11,13,15,17,18,19,21,23,25,27]):
        for obj in range(5):
            rng = Random(710009*q+100*n+obj)
            k = (n-1)//q
            a = enc(circulant(n,[*range(1,k),k+1]) if n%q==q-1 else interval(n,k))
            val = -.55
            for it in range(steps):
                b = mutate(a,q,rng)
                if b not in cache:
                    t = guide(masks(b),q)
                    if t is None:
                        c = np.eye(n)+q*masks(b)
                        x = np.linalg.solve(c,np.ones(n))
                        y = np.linalg.solve(c.T,np.ones(n))
                        loss = sum(np.maximum(0,-x))+sum(np.maximum(0,-y))
                        cache[b] = np.full(5,-.57-min(5.,2*loss))
                    else:
                        metrics, skew = t
                        ok = skew and prime(b)
                        if ok:
                            pool.add(b)
                        cache[b] = np.maximum(metrics,-.45)-(0 if ok else .10)
                s = cache[b]
                score = -0.85 if s is None else s[obj]
                temp = .16*(.012/.16)**((it%400)/400)
                if score >= val or rng.random() < exp((score-val)/temp):
                    a,val = b,score
    return sorted(pool)

def crown(n):
    a = np.zeros((2*n,2*n),dtype=np.int64)
    a[:n,n:] = np.eye(n)
    a[n:,:n] = 1-np.eye(n)
    return a

def hard():
    one = interval(1)
    base = masks((48,5,128,70,544,524,19,337,75,270))
    yield 'base10',3,base
    yield 'crown5',3,lex(base,[one,crown(5)]+[one]*8)
    yield 'prime14',3,masks((1060,92,176,8565,736,1472,2944,5888,11776,7169,4098,13317,10,1045))
    yield 'cut8',3,masks((24,228,192,18,38,68,129,1))
    for q in (3,4):
        yield 'flat-prime',q,interval(10*q+1,10)
        yield 'nested-flat',q,lex(interval(2*q+1,2),[interval(q+1)]*(2*q+1))

def nest(q,pool,steps):
    """Anneal heterogeneous interval substitutions and noninterval cores."""
    rng = Random(710531+q)
    one = interval(1)
    bases = [interval(q*k+1,k) for k in (1,2,3,4)]
    cores = [masks(a) for a in pool if len(a)<=16]
    cores.extend(interval(q*k+2,k) for k in (2,3))
    cores += [a for _,k,a in hard() if k==q and len(a)<=21]
    if q==3:
        cores += [a for _,k,a in controls()[5:] if k==3 and len(a)<=18]
    leaves = [one]*5+[interval(n,0) for n in (2,4,9,21)]+[interval(q+2),interval(2*q+2,2)]
    if q==3:
        leaves += [crown(5)]
    keep = {}
    def layer(a):
        outer = rng.choice(bases if rng.random()<.70 else cores)
        blocks = [one]*len(outer)
        i = rng.randrange(len(outer))
        for _ in range(rng.randrange(3)):
            blocks[rng.randrange(len(outer))] = rng.choice(leaves)
        blocks[i] = a
        return lex(outer,blocks)
    count = 0
    for obj in range(5):
        a,score = rng.choice(cores),-2
        for it in range(steps):
            if it%40 == 0:
                a,score = rng.choice(cores),-2
            b = layer(rng.choice(cores)) if rng.random()<.43 or len(a)>48 else layer(a)
            if len(b)>68:
                continue
            t = guide(b,q)
            if t is None:
                continue
            count += 1
            s = t[0]
            if s[obj] >= score or rng.random()<exp((s[obj]-score)/(.01*(.001**((it%40)/40)))):
                a,score = b,s[obj]
            for j in range(5):
                key = (j,len(b)//8)
                if key not in keep or s[j]>keep[key][0]:
                    keep[key] = s[j],enc(b)
                if s[j]>1.e-10:
                    keep[enc(b)] = s[j],enc(b)
            if it%38==0:
                keep['sample',obj,it] = 0,enc(b)
    return count,sorted(set(b for _,b in keep.values()))

def solve(M,b):
    """Rational RHS, integer or rational square matrix. Clear denominators by row."""
    if not len(b):
        return np.array([],object)
    a,c = [],[]
    factor = lcm(*(Q(v).denominator for v in b))
    for row,v in zip(M,b):
        t = lcm(*(Q(x).denominator for x in row))
        a.append([int(t*x) for x in row])
        c.append([int(t*v*factor)])
    y,t = DM.from_list(a,sp.ZZ).solve_den(DM.from_list(c,sp.ZZ))
    return np.array([Q(int(x[0]),int(t)*factor) for x in y.to_list()],object)

def exact(a,q):
    n = len(a)
    B = np.eye(n,dtype=np.int64)+q*a
    p,r = [solve(b.tolist(),[1]*n) for b in (B,B.T)]
    assert min(p)>0 and min(r)>0 and sum(p)==sum(r)
    B = B.astype(object)
    assert all(B@p==1) and all(B.T@r==1)
    z,zs = q*sum(p)-1-B.T@p,q*sum(p)-1-B@r
    assert min(z)>0 and min(zs)>0
    for v in (p,r):
        assert all(gcd(x.denominator,q)==1 and (x.numerator-x.denominator)%q==0 for x in v)
    assert p@(z-q+2)==q*sum(p)*(sum(p)-1)==r@(zs-q+2)
    return B,p,r,z,zs

def refine(B,p,z,h,w,alternate=None):
    """Round exact power steps to a common lattice, certify the final vector only."""
    def step(b,x,y):
        den = lcm(*(a.denominator for a in x),*(a.denominator for a in y))
        ww = [int(a*den) for a in x]
        yy = [int(a*den) for a in y]
        assert all(a*den==b0 for a,b0 in zip(y,yy))
        edges = [[(int(v)*ww[j],j) for j,v in enumerate(row) if v] for row in b]
        return lambda v:[h*sum(a*v[j] for a,j in row)//yy[i] for i,row in enumerate(edges)]
    v = [int(x)*10**28 for x in w]
    first = step(B,p,z) if alternate is None else None
    if alternate is not None:
        r,zs = alternate
        first = step(B,p,zs)
        second = step(B.T,r,z)
    for _ in range(100):
        v = first(second(v) if alternate is not None else v)
    assert min(v)>0
    return np.array(v,object)

def perron_bounds(B,p,z,h):
    """Only propose a positive vector numerically. Enclose rho by rational row ratios."""
    if min(z)==max(z):
        return h/z[0],h/z[0]
    T = np.asarray((B*p).T*(h/z),float).T
    ev,v = np.linalg.eig(T)
    w = abs(v[:,ev.real.argmax()].real)
    w = np.array([max(1,int(x*2**60)) for x in w],object)
    ratios = (h*(B@(p*w)))/(z*w)
    if 0 < 1-min(ratios) < Q(1,10**6):
        w = refine(B,p,z,h,w)
        ratios = (h*(B@(p*w)))/(z*w)
    return min(ratios),max(ratios)

def two_sided(B,p,r,z,zs,h):
    """Return an exact Collatz upper bound on the squared singular norm."""
    if min(z)==max(z) and min(zs)==max(zs):
        return h*h/(z[0]*zs[0])
    C = (B*p).astype(float)*np.array(h/zs,float)[:,None]
    E = (B.T*r).astype(float)*np.array(h/z,float)[:,None]
    ev,v = np.linalg.eig(C@E)
    w = np.array([max(1,int(x*2**60)) for x in abs(v[:,ev.real.argmax()].real)],object)
    if 0 < 1-ev.real.max() < 1e-6 or ev.real.max()>=1:
        w = refine(B,p,z,h,w,(r,zs))
    return max(h*h*(B@(p*(B.T@(r*w))/z))/(zs*w))

def boundary(B,p,z,h):
    L,U = z<=h,z>h
    if not any(L):
        return None,None
    R = B*p
    N = np.diag(z)-h*R
    v = h/z
    if any(U):
        NU = N[U][:,U]
        v[U] = solve(NU,h*R[U][:,L]@v[L])
        assert all((N@v)[U]==0)
    margin = 1-max(R[L]@v)
    u = np.array([Q(0)]*len(p),object)
    if any(U):
        u[U] = solve(NU,z[U]-h)
    assert all((N@(1-u))[U]==0)
    assert min(u)>=0 and max(u)<=1
    energy = p@(N@(1-u))
    delta = (h+2)*(sum(p)-1)
    assert energy == delta*(sum(p)+h*(p@u))-(h+1)*((p*(z-h))@u)
    return margin,energy

def audit(a,q,negative=False,sa=False,deep=False):
    n,h = len(a),q-2
    b = enc(a)
    assert np.array_equal(masks(b),a) and not a.trace() and not (a*a.T).any()
    assert any(reach(b,i,q)>>i&1 for i in range(n)) == negative
    B,p,r,z,zs = exact(a,q)
    if sa:
        assert p.tolist()!=r.tolist() and prime(b) and saturated(b,q)
    R,f = B*p,h/z
    v = R@(f*(R@f))
    m,s = boundary(B,p,z,h)
    lo,hi = perron_bounds(B,p,z,h)
    two = two_sided(B,p,r,z,zs,h)
    out = (1-max(v),m,s,1-hi,1-p@f,1-p@(1/z),1-two,1-max(R@(f*v)))
    if negative:
        assert lo>1 and max(out[:5])<0 and 2*h*sum(p)*(q*sum(p)-q)<0
    else:
        assert hi<=1, ('A1 unresolved',q,b,lo,hi)
        if any(x is not None and x<0 for x in out[1:]):
            print('additional hit or unresolved norm',q,b,out,flush=True)
    if deep:
        algebra(a,q,B,p,r,z,zs,negative)
    return out,1-lo,bool(min(z)<h),sorted(p)!=sorted(r),int(np.argmax(v))

def wrap(a,q,k=1):
    return lex(interval(q*k+1,k),[a]+[interval(1)]*(q*k))

def named():
    yield from controls()
    yield from extra_fixtures()
    for name,q,a in hard():
        if name!='cut8':
            yield name,q,a
    yield 'C4-forbidden',4,interval(4)
    yield 'C5-forbidden',5,interval(5)

def batch(tag,records,sa=False,deep=False):
    mins = [None]*8
    low = skew = size = 0
    fails = Counter()
    upper = None
    for label,q,a in records:
        size += 1
        out,top,l,s,i = audit(a,q,sa=sa,deep=deep)
        low += l
        skew += s
        for j,x in enumerate(out):
            if x is None:
                continue
            if x<0:
                fails[j]+=1
            if mins[j] is None or x<mins[j][0]:
                mins[j]=(x,label,i)
        upper = top if upper is None else min(top,upper)
    def cert(x):
        if x is None:
            return '-'
        t,k,i=x
        return (str(t) if t.denominator<10**13 else 'floor18='+str(t*10**18//1))+f'@{k}/{i}'
    print(tag,'count/strict-low/skew',size,low,skew,'violations',dict(fails),flush=True)
    print('  T2, M, S, A1(lo), A3, raw, dual, T3',*[cert(x) for x in mins],
          'A1(hi)',cert((upper,0,0)),flush=True)
    if '--fractions' in sys.argv:
        print('rational minima',[(str(x[0]),x[1]) if x else None for x in mins],
              'A1 upper endpoint',str(upper),flush=True)
    return mins

def algebra(a,q,B,p,r,z,zs,negative):
    """Adjugate transport, path digits, two-sided energy and tensor support."""
    n,h = len(p),q-2
    I = np.eye(n,dtype=object)
    J = np.ones((n,n),object)
    A = a.astype(object)
    D = DM.from_list(B.tolist(),sp.ZZ)
    det = int(D.det())
    assert (det-1)%q==0
    Q0,sig = abs(det),1 if det>0 else -1
    inv,den = D.inv_den()
    W = np.array([[int(x)*Q0//int(den) for x in row] for row in inv.to_list()],object)
    assert np.array_equal(B@W,Q0*I)
    d = int(Q0*(1-sum(p)))
    u,v = W.sum(1),W.sum(0)
    assert all(Q0*p==u) and all(Q0*r==v)
    Z = (d*W+np.outer(u,v))//Q0
    assert np.array_equal(Q0*Z,d*W+np.outer(u,v))
    K = B-J
    assert np.array_equal(K@Z,d*I) and np.array_equal(Z@K,d*I)
    assert not ((Z-sig*((1-n)*I+J))%q).any()
    assert np.array_equal(Z@B,d*I+u[:,None]) and np.array_equal(B@Z,d*I+v)
    assert np.array_equal(q*q*Z@A@A@Z,(d*I-Z+u[:,None])@(d*I-Z+v))
    # Independence conditioned on both coordinates avoiding i, in signed units.
    rem = Z.sum()-u-v+Z.diagonal()
    assert all(q*q*(A@Z@A).diagonal()==rem)
    assert all(q*(A@(u)- (A@Z).diagonal())==rem)
    assert all(q*(A.T@v-(Z@A).diagonal())==rem)
    powers = [I,A]
    for _ in range(q):
        powers.append(powers[-1]@A)
    assert any((powers[k]*A.T).any() for k in range(1,q))==negative
    bad_digit = False
    arc_gap = B.T.astype(bool)
    for t in range(1,q):
        for x,y in zip(*np.nonzero(powers[t])):
            x,y = int(x),int(y)
            if B[y,x]:
                assert negative
                continue
            rows,cols = np.flatnonzero(B[y]),np.flatnonzero(B[:,x])
            left,right = B[y,rows],B[cols,x]
            alpha,beta = left*u[rows],right*v[cols]
            C = left[:,None]*Z[np.ix_(rows,cols)]*right
            diff = left[:,None]*W[np.ix_(rows,cols)]*right
            assert all(C.sum(1)==alpha) and all(C.sum(0)==beta)
            assert np.array_equal(Q0*C-np.outer(alpha,beta),d*diff)
            if t==1 and W[y,x]%(q**q):
                bad_digit = True
            if negative or t>q-2:
                continue
            e = (rows!=y).astype(int)[:,None]+(cols!=x).astype(int)
            for j in (0,1,2):
                k = q+1-t-j
                digit = sig*(-1)**k*powers[k][np.ix_(rows,cols)]
                assert not ((diff[e==j]-q**(q+1-t)*digit[e==j])%q**(q+2-t)).any()
            if t==1:
                mod = q**(q+1)
                res = (pow(Q0,-1,mod)*(np.outer(alpha,beta)+d*diff))%mod
                assert np.array_equal(res,C%mod)
                if Z.min()>=0:
                    assert all(res.sum(1)<=alpha) and all(res.sum(0)<=beta)
    if np.array_equal(a,interval(q)):
        assert d>0 and Z.min()>0 and bad_digit
        assert W[1,0]==q**(q-1)
    # Independent coupling and the forbidden rectangle.
    flow = (B*p)*r[:,None]
    assert all(flow.sum(1)==r) and all(flow.sum(0)==p)
    m = q*sum(p)-2
    for t in range(max(1,q-2)):
        for i,j in zip(*np.nonzero(powers[t])):
            C,E = B[j]!=0,arc_gap[i]
            joint = flow[C][:,E].sum()
            if not negative:
                assert joint==(p[i]*r[i] if t==0 else 0)
            assert z[i]+zs[j]==m+(q-1)*(p[i]+r[j])+q*(flow[~C][:,~E].sum()-joint)
    f,g = np.arange(n,dtype=object)%5-2,np.arange(n,dtype=object)%7-3
    assert ((r*zs)@(f*f)+(p*z)@(g*g)-2*h*(f@flow@g)
            ==h*(flow*(f[:,None]-g)**2).sum()+(r*(zs-h))@(f*f)+(p*(z-h))@(g*g))
    # Two-sided Dirichlet problem, with an actual unrestricted harmonic solve.
    mat = np.block([[np.diag(r*zs),-h*flow],[-h*flow.T,np.diag(p*z)]])
    defect = np.concatenate((r*(zs-h),p*(z-h)))
    assert all(mat.sum(1)==defect)
    upper = defect>0
    ext = np.array([Q(1)]*(2*n),object)
    if any(upper):
        ext[upper] -= solve(mat[upper][:,upper],defect[upper])
    assert all((mat@ext)[upper]==0) and min(ext)>=0 and max(ext)<=1
    energy = ext@mat@ext
    assert energy==2*sum(p)*q*(sum(p)-1)-defect@(1-ext)
    assert (energy<0)==negative
    if not negative and saturated(enc(a),q):
        gap = J-I-A-A.T
        paths = sum(powers[2:q])
        suffix = sum(powers[1:q-1])
        assert not (gap*(paths==0)).any()
        # First-step disintegration in (23), prior to the logarithm.
        for i in range(n):
            g = sum(p[k] for k in np.flatnonzero(gap[i]))
            c = {}
            for j in np.flatnonzero(A[i]):
                c[j] = sum(p[k]*suffix[j,k]/paths[i,k] for k in np.flatnonzero(gap[i]))
            assert sum(c.values())==g
            if c and min(c.values())>0:
                assert sum(x/g for x in c.values())==1
                assert all((h*p[j]/x)*(x/g)==h*p[j]/g for j,x in c.items())
    if not negative:
        assert ((W-np.array(sum((-q)**k*powers[k] for k in range(q+1)),object)*Q0)
                %q**(q+1)).max()==0

def finite_caps():
    """Apply Turn 3 section 1 as an input lemma. Verify the new finite inequalities."""
    tmax = 8**3578
    dmax,dmin = Q(1,2900),Q(1,3500)
    N = 6000
    growth = 4**N
    K = 1000*tmax
    err = 2*K/growth
    # All three scaled lower bounds exceed 1/200.
    bmin = Q(6,1000)-Q(243,125)*dmax**2
    assert bmin-err-8*(3*dmax**2+err)>Q(1,200)
    assert bmin-2*(err+3*dmax**2)>Q(1,200)
    assert Q(1,4)*growth>901
    assert Q(3)*dmin*growth > 10**6 * 10000
    assert Q(901,growth)<Q(1,100)
    # Verify coefficients by polynomial identities, including the second moment.
    t,d,F,D,P = sp.symbols('t d F D P')
    w = [t+d]+[t+sp.Rational(c,20)*d for c in (27,18,21)]
    y = [t]+w[1:]
    T = 4*t+sp.Rational(81,20)*d
    assert all(sp.expand(y[i]+3*w[(i+1)%4]-T)==0 for i in range(4))
    assert sp.expand(sum(w)-T-d/4)==0
    s = [sp.expand(y[i]-y[(i+1)%4]) for i in range(4)]
    assert s==[sp.Rational(c,20)*d for c in (-27,9,-3,21)]
    Fnew = F+t*s[0]+3*w[1]*s[1]
    assert sp.expand(Fnew+sp.Rational(243,125)*(d/4)**2-F-sp.Rational(243,125)*d*d)==0
    assert sp.expand(w[1]*s[1]+3*w[2]*s[2]-sp.Rational(81,400)*d*d)==0
    varinc = sp.expand(2*s[0]*3*(t+d)*d+sum(w[i]*s[i]**2 for i in range(4)))
    assert all(k<0 for k in sp.Poly(varinc,t,d).coeffs())
    assert sp.expand(varinc-sp.Rational(33,5)*((T+d/4)*(d/4)**2-(t+d)*d**2))==0
    F2 = w[2]*s[2]+3*w[3]*s[3]
    F3 = w[3]*s[3]+3*(t+d)*(3*d+s[0])
    for value in (F2,F3):
        assert min(sp.Poly(sp.expand(value-3*t*d),t,d).coeffs())>=0
    assert 7*(1+2*901**2)<3*6**3578*dmin/16
    # One extra seven-block round restores the unit needed in the prime lift.
    upper = Q(21,10000)
    assert 405*dmin>36*upper
    assert Q(146,100)*dmax**2+Q(406,1000)*upper**2<Q(1,100000)
    assert dmin <= (dmin+Q(1,500))/7 <= (dmax+upper)/7 < Q(1,2800)
    assert Q(599,100000)-Q(243,125*2800**2)-8*err-8*(Q(3,2800**2)+8*err)>Q(1,200)
    print('caps',N,'M,T2 and open T2 scaled excess > 1/200, A2 strict, V decreased by',-varinc)

def jets(a,q,negative):
    """Taylor coefficients at frozen R. Check Poisson, path and Green recurrences."""
    n,h = len(a),q-2
    B,p,r,z,zs = exact(a,q)
    assert sum(p)==1 and all(n*p==1)
    assert any(reach(enc(a),i,q)>>i&1 for i in range(n))==negative
    c = a.sum(0).astype(object)-int(a[0].sum())
    x = (h-z)/h
    R = B*p
    I = np.eye(n,dtype=object)
    one = np.array([Q(1)]*n,object)
    assert all(x*n*h==q*c) and all(R.sum(0)==1+h*x)
    pi = solve(I-R.T+np.outer(p,one),p)
    assert min(pi)>0 and sum(pi)==1 and all(pi@R==pi)
    alpha = pi@x
    g = solve(I-R+np.outer(one,p),x-alpha)
    g -= pi@g
    beta = pi@(x*x+x*(R@g))
    assert pi@g==0 and all(g-R@g==x-alpha)
    assert beta==alpha**2+(pi@(g*g-(R@g)**2+(x-alpha)**2))/2
    w = solve(I-R+np.outer(one,p),x*x+x*(R@g)-alpha*g-beta)
    w -= pi@w
    assert all(R@w+x*(R@g)+x*x==w+alpha*g+beta)
    L,U = x>=0,x<0
    a1 = R@(x+R@x)
    a2 = R@(x*x+x*(R@x)+R@(x*x))
    assert all(a1*(n**3*h)==q*((n+1)*c+q*(n+2)*(a.astype(object)@c)+q*q*(a.astype(object)@a.astype(object)@c)))
    assert pi@a1==2*alpha and min(a2)>=0
    assert all(R@((1/(1-x))*(R@(1/(1-x))))>=1+a1)
    assert p@(1/(1-x))-1==p@(x*x/(1-x))
    if not any(U):
        assert alpha==beta==max(a1)==max(a2)==0 and all(x==0)
        assert boundary(B,p,z,h)==(0,0) and prime(enc(a))==prime(enc(a.T))
        return
    rr,ru,ur,uu = R[L][:,L],R[L][:,U],R[U][:,L],R[U][:,U]
    V = (I-R)[U][:,U]
    u1 = solve(V,x[U])
    u2 = solve(V,x[U]*u1)
    y0 = solve(V,ur@x[L])
    m1 = rr@x[L]+ru@(y0+u1)
    m2 = rr@(x[L]**2)+ru@solve(V,ur@(x[L]**2)+x[U]*(y0+u1))
    s1 = -h*(p[L]@(x[L]+ru@u1))
    s2 = -h*(p[L]@(ru@u2))
    assert pi[L]@m1==alpha and min(m2)>=0
    assert s1==-h*h*((p[U]*x[U])@u1) and s1<0 and s2<0
    assert alpha>0 and beta>0 and max(a1)>0 and max(m1)>0 and p@(x*x)>0
    M,S = boundary(B,p,z,h)
    assert M<=-max(m1) and S<0
    assert min(R.sum(0))>0 and prime(enc(a))
    print('jets',q,n,'max first T2,M',max(a1),max(m1),'S1,S2',s1,s2,
          'alpha,beta floors18',int(alpha*10**18),int(beta*10**18),'sharp A3 second',p@(x*x),flush=True)

def lifts():
    """Check block scalings and the two-sided substitution formula on actual graphs."""
    for q in (3,4):
        outer = interval(q+1)
        one = interval(1)
        for blocks in ([interval(q+2),interval(q+3)]+[one]*(q-1),
                       [interval(q+1),interval(2*q+1,2)]+[one]*(q-1)):
            A = lex(outer,blocks)
            B,p,r,z,zs = exact(A,q)
            h = q-2
            data = [exact(a,q) for a in blocks]
            sizes = [len(a) for a in blocks]
            P = np.array([sum(t[1]) for t in data],object)
            C = np.diag(1/P)+q*outer.astype(object)
            x,y = [solve(b,[1]*len(blocks)) for b in (C,C.T)]
            F = 1-np.eye(len(outer),dtype=object)-outer-outer.T
            f = np.arange(len(A),dtype=object)%5-2
            g = np.arange(len(A),dtype=object)%7-3
            def form(B,p,r,z,zs,f,g):
                return (r*zs)@(f*f)+(p*z)@(g*g)-2*h*((r*f)@B@(p*g))
            rhs = 0
            U,V = [],[]
            start = 0
            for i,(b,w,v,l,s) in enumerate(data):
                t = slice(start,start+sizes[i])
                start += sizes[i]
                assert all(p[t]==w*x[i]/P[i]) and all(r[t]==v*y[i]/P[i])
                assert all(z[t]==l*x[i]/P[i]+q*(F@x)[i])
                assert all(zs[t]==s*y[i]/P[i]+q*(F@y)[i])
                rhs += form(b,w,v,l,s,f[t]*y[i]/P[i],g[t]*x[i]/P[i])
                rhs += q*((F@y)[i]*(r[t]@(f[t]**2))+(F@x)[i]*(p[t]@(g[t]**2)))
                U.append(r[t]@f[t])
                V.append(p[t]@g[t])
            rhs -= 2*h*q*(np.array(U,object)@outer@np.array(V,object))
            assert rhs==form(B,p,r,z,zs,f,g)
        # Nonconstant base. The balanced inner intervals pull back all return data.
        base = lex(outer,[interval(q+2)]+[one]*q)
        full = lex(base,[interval(q+1) if i%2 else one for i in range(len(base))])
        b,w,v,l,s = exact(base,q)
        B,p,r,z,zs = exact(full,q)
        H = np.repeat(np.eye(len(base),dtype=object),[q+1 if i%2 else 1 for i in range(len(base))],axis=0)
        assert all(H@l==z) and all(H@s==zs)
        assert np.array_equal((B*p)@H,H@(b*w)) and np.array_equal((B.T*r)@H,H@(b.T*v))
        assert boundary(B,p,z,h)==boundary(b,w,l,h)

def witnesses():
    core = next(a for name,q,a in hard() if name=='crown5')
    small = next(a for name,q,a in extra_fixtures() if name=='split-11')
    for a,k,j in [(small,2,2),(core,2,1),(core,3,1)]:
        A = wrap(wrap(a,3,k),3,j)
        out,_,_,_,i = audit(A,3,deep=True)
        print('witness',len(A),k,j,i,'sat',saturated(enc(A),3),
              'floors18',[int(x*10**18//1) for x in out],flush=True)
        assert out[0]<0 and min(out[1:])>0
        if a is core:
            assert saturated(enc(A),3)
        if len(A)==28:
            B,p,r,z,zs=exact(A,3)
            print('P, height, exact T2 violation',sum(p),z[i],-out[0],flush=True)
            assert -out[0]>Q(8,10**7)
    return core

def run():
    named_cases = list(named())
    positives = named_cases[5:-2]
    for name,q,a in named_cases[:5]+named_cases[-2:]:
        out,_,_,_,_ = audit(a,q,negative=True,deep=True)
        print('negative',name,'sharp/raw A3 margins',out[4],out[5],flush=True)
    batch('controls',positives,deep=True)
    # This cut fixture has signed equalizers. Test the tensor only.
    cut = next(a for s,q,a in hard() if s=='cut8')
    assert prime(enc(cut)) and not any(reach(enc(cut),i,3)>>i&1 for i in range(len(cut)))
    assert guide(cut,3) is None
    assert min(solve((np.eye(8,dtype=int)+3*cut).tolist(),[1]*8))<0 or min(
        solve((np.eye(8,dtype=int)+3*cut.T).tolist(),[1]*8))<0
    lifts()
    core = witnesses()
    finite_caps()
    for name,q,a in positives:
        if name in ('C7[C4^7]','nested-flat','flat-prime'):
            jets(a,q,False)
        if name=='Z31':
            assert a.shape==(31,31) and all(a.sum(1)==8)
    for q in (3,4):
        for k in (5,10,20):
            a = interval(q*k+1,k)
            jets(a,q,False)
            a[0,2],a[0,k+3] = 0,1
            jets(a,q,True)
        pool = anneal(q,1600)
        assert pool
        print('SA',q,80000,'proposals',Counter(map(len,pool)),flush=True)
        batch('primes'+str(q),((i,q,masks(b)) for i,b in enumerate(pool)),sa=True)
        count,nested = nest(q,pool,800)
        print('subs',q,'4000 proposals, scored',count,flush=True)
        batch('subs'+str(q),((i,q,masks(b)) for i,b in enumerate(nested)))
        def chains():
            a = core if q==3 else masks(pool[0])
            b = a
            for j in range(1,8):
                a = wrap(a,q)
                b = wrap(b,q,1+j%2)
                yield 'cycle'+str(j),q,a
                yield 'mixed'+str(j),q,b
        batch('wraps'+str(q),chains())
    print('Exact checks complete.',flush=True)

def amplification(q):
    """Two finite rounds of the marked-row calculation on a forbidden q-cycle."""
    a = Q(q,q+1)*interval(q).astype(object)
    w = np.array([Q(1,q)]*q,object)
    w[0] += Q(1,1000)
    w[-1] -= Q(1,1000)
    C = np.diag((1-q*(a@w))/w)+q*a
    marks = []
    for turn in range(2):
        n = len(w)
        R = C*w
        t = ((C.T-C)@w)/q
        assert all(R.sum(1)==1) and w@t==0 and w@(R@t)==q*(w@(t*t))>0
        e = Q(1,10**(5+12*turn))
        L,H = (1-(q-1)*e)/(q+1),(1+2*e)/(q+1)
        lam,tau = 1-e*e,e**3
        b = (1-q*lam*L)/H
        m = [L if j in (0,2) else H for j in range(q+1)]
        W = np.concatenate([np.array([L],object) if v==L else H*w for v in m])
        ids = []
        off = 0
        for v in m:
            ids.append(slice(off,off+(1 if v==L else n)))
            off = ids[-1].stop
        A = np.zeros((off,off),object)
        new = []
        for j,v in enumerate(m):
            k = (j+1)%(q+1)
            u = ids[j]
            if v==L:
                A[u,u] = (1-q*lam*H)/L
                A[u,ids[k]] = q*(lam+tau*t)
                new.append(u.start)
            else:
                A[u,u] = b*C
                A[u,ids[k]] = q*lam*L/m[k]
                new.extend(u.start+i for i in marks)
        r = solve(A.T,[1]*off)
        assert min(r)>0 and all(A@W==1) and all((A.diagonal()>0)&(A.diagonal()<1))
        assert max((A-np.diag(A.diagonal())).flat)<q
        t1 = ((A.T-A)@W)/q
        a1 = (A*W)@t1
        a2 = (A*W)@a1
        for i in new:
            assert r[i]==W[i] and t1[i]==0 and a1[i]>0 and a2[i]>0
        w,C,marks = W,A,new
    print('marked amplification',q,len(w),len(marks),'positive first and second means',flush=True)

def prime_perturbation(core):
    """A finite rational prime realization of a small T2 kill, evaluated on types."""
    a = wrap(wrap(core,3,2),3)
    B,p,r,z,zs = exact(a,3)
    P = sum(p)
    w = p/P
    e = Q(3,10**16)
    beta = 1/P-e
    c = (1-e*e)*a.astype(object)
    alpha = (beta-3*(c@w))/w
    assert min(alpha)>0 and max(alpha)<1
    C = np.diag(alpha)+3*c
    y = solve(C.T,[beta]*len(w))
    assert min(y)>0 and sum(y)==1 and all(C@w==beta)
    R = (C*w)/beta
    Z = 3/beta-1-C.T@w/beta
    assert min(Z)>0 and max(R@((1/Z)*(R@(1/Z))))>1+Q(8,10**7)
    m = lcm(*(u.denominator for u in w))*(1-e*e).denominator*beta.denominator
    assert gcd(m,3)==1 and gcd(beta.numerator,3)==1
    n = m*pow(int(m*beta),-1,3)
    sizes = w*n
    assert all(v.denominator==1 and v%(1-e*e).denominator==0 for v in sizes)
    deg = (n*beta-1)/3
    width = (sizes*alpha-1)/3
    assert deg.denominator==1 and all(v.denominator==1 and v>=1 for v in width)
    assert all(width+c@sizes==deg) and min(sizes-3*width)>3
    print('prime lift T2 > 1+8/10^7 at order',n,flush=True)

if __name__=='__main__':
    if '--fractions' in sys.argv and hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    for q0 in (3,4):
        amplification(q0)
    prime_perturbation(next(a for s,q,a in hard() if s=='crown5'))
    run()
