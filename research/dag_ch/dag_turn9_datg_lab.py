"""Turn 9 exact certificates. No output files. --spectra prints every eigenvalue enclosure."""
from collections import defaultdict, deque
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt, lcm
import sys
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix as DM
from dag_controls import controls, interval, lex, masks


def cases():
    s = interval(1, 0)
    a = masks((48,5,128,70,544,524,19,337,75,270))
    e = np.eye(5, dtype=np.int64)
    c = lex(a, [s, np.block([[0*e,e],[1-e,0*e]])]+[s]*8)
    wrap = lex(interval(4), [lex(interval(7,2), [c]+[s]*6)]+[s]*3)
    yield 'Best14', 3, masks((14848,13317,10241,4119,8198,29,186,52,744,208,928,1856,3712,7424))
    yield 'Prime10', 3, masks((800,837,33,327,650,16,36,332,96,448))
    yield 'base10[1<-S5]', 3, c
    yield 'C1(C2(C))', 3, wrap
    yield 'C31(1..10)', 3, interval(31, 10)
    yield 'C15(1..2)', 7, interval(15, 2)
    # Outdegree 4, five marks, forbidden triangles invisible in all three residues.
    yield 'Marked13', 3, masks((1218,2372,4737,1232,2400,4744,3108,4626,2061,4115,294,525,1283))
    yield from controls()


def solve(a, b):
    y, t = DM.from_list(a, sp.ZZ).solve_den(DM.from_list([[v] for v in b], sp.ZZ))
    return [Q(int(v[0]), int(t)) for v in y.to_list()]


def integral(v):
    t = lcm(*(x.denominator for x in v))
    return t, [int(t*x) for x in v]


def det(m):
    return int(DM.from_list(m, sp.ZZ).det())


def network(n, edges, source, sink):
    """Integer Dinic. Return value, residual cut and primal."""
    adj = [[] for _ in range(n)]
    res, to = [], []
    for i, j, cap in edges:
        assert cap >= 0
        adj[i].append(len(res))
        adj[j].append(len(res)+1)
        res.extend((cap, 0))
        to.extend((j, i))
    total = 0
    while True:
        level = [-1]*n
        level[source] = 0
        todo = deque([source])
        while todo:
            i = todo.popleft()
            for e in adj[i]:
                if res[e] and level[to[e]] < 0:
                    level[to[e]] = level[i]+1
                    todo.append(to[e])
        if level[sink] < 0:
            break
        cur = [0]*n

        def send(i, amount):
            if i == sink:
                return amount
            while cur[i] < len(adj[i]):
                e = adj[i][cur[i]]
                if res[e] and level[to[e]] == level[i]+1:
                    v = send(to[e], min(amount, res[e]))
                    if v:
                        res[e] -= v
                        res[e ^ 1] += v
                        return v
                cur[i] += 1
            return 0

        inf = sum(res)
        while (v := send(source, inf)):
            total += v
    reach = {i for i in range(n) if level[i] >= 0}
    assert total == sum(c for i, j, c in edges if i in reach and j not in reach)
    return total, reach, res[1::2]


def minimize(n, edges, label):
    """Minimize t >= 0. Edge data (tail,head,lower,constant,slope), upper = constant+t*slope."""
    t = Q(0)
    witness = ('nonnegative',)
    def certificate(primal):
        if '--certificates' in sys.argv:
            print('certificate', label, 'dual', witness)
            if primal is not None:
                scale, integers = integral(primal)
                print('primal denominator', scale, 'numerators in network order', integers)
    for index,(i,j,l,c,s) in enumerate(edges):
        if l > c and not s:
            witness = ('edge',index)
            certificate(None)
            return None, None
        if s and Q(l-c,s) > t:
            witness = ('edge',index)
            t = Q(l-c,s)
    while True:
        upper = [c+t*s for i,j,l,c,s in edges]
        den = lcm(*(x.denominator for x in upper), *(e[2].denominator for e in edges))
        b, graph = [0]*n, []
        for (i, j, l, c, s), u in zip(edges, upper):
            low = int(den*l)
            graph.append((i, j, int(den*u)-low))
            b[i] -= low
            b[j] += low
        supply = sum(v for v in b if v > 0)
        graph += [(n, i, v) if v > 0 else (i, n+1, -v) for i, v in enumerate(b) if v]
        value, reach, sent = network(n+2, graph, n, n+1)
        if value == supply:
            f, check = [], [0]*n
            for (i,j,l,c,s), v in zip(edges, sent):
                x = l+Q(v, den)
                assert l <= x <= c+t*s
                check[i] -= x
                check[j] += x
                f.append(x)
            assert not any(check)
            certificate(f)
            return t, f
        demand = sum(l for i,j,l,c,s in edges if j in reach and i not in reach)
        cost = slope = 0
        for i,j,l,c,s in edges:
            if i in reach and j not in reach:
                cost += c
                slope += s
        assert (demand-cost-t*slope)*den == supply-value > 0
        witness = ('cut',sorted(reach-{n,n+1}),'net lower',str(demand-cost),'slope',str(slope))
        if not slope:
            certificate(None)
            return None, None
        t = Q(demand-cost, slope)


def optimize(g, kind):
    n, p, r, q, k = g.n, g.p, g.r, g.q, g.k
    edges, nv = [], 2*n
    inf = 2*sum(p)
    for i in range(n):
        if kind == 'occupancy':
            edges.append((i, n+i, p[i], 0, p[i]))
        elif kind == 'both-d':
            edges.append((i, n+i, max(p[i], r[i]), 0, min(p[i], r[i])))
        else:
            edges.append((i, n+i, p[i], inf if kind.endswith('-free') else k*p[i], 0))
    if kind == 'gap':
        for (i, v), mids in g.paths.items():
            if g.F[i, v]:
                edges.append((i+n, nv, 0, 0, p[v]))
                edges.extend((nv, j, 0, inf, 0) for j in mids)
                nv += 1
    else:
        for i, j in g.E:
            if kind in ('occupancy', 'both-d'):
                edges.append((n+i, j, 0, inf, 0))
            else:
                c = min(p[j], r[i]) if kind.startswith('two') else p[j]
                edges.append((n+i, j, 0, 0, q*c))
    t, values = minimize(nv, edges, (g.name,kind))
    if t is None or kind == 'gap':
        return t, None
    return t, dict(zip(g.E, values[n:]))


def masses(g, f):
    d = [sum(f[i, j] for j in g.O[i]) for i in range(g.n)]
    assert d == [sum(f[i, j] for i in g.I[j]) for j in range(g.n)]
    return d


def strict_flow(g, opt, f):
    """Keep strict slack and add a short return cycle through each arc."""
    d = masses(g, f)
    assert max(x/y for x, y in zip(d, g.p)) == opt
    a = (1+g.k/opt)/2
    counts = dict.fromkeys(g.E, 0)
    for i, j in g.E:
        counts[i, j] += 1
        queue, pred = deque([j]), {j: None}
        while i not in pred:
            v = queue.popleft()
            for w in g.O[v]:
                if w not in pred:
                    pred[w] = v
                    queue.append(w)
        v = i
        while v != j:
            counts[pred[v], v] += 1
            v = pred[v]
    deg = masses(g, counts)
    eps = min((g.k*y-a*x)/m for x, y, m in zip(d, g.p, deg))/2
    f = {e: a*f[e]+eps*counts[e] for e in g.E}
    assert all(y < x < g.k*y for x, y in zip(masses(g, f), g.p))
    return f


@lru_cache(maxsize=8192)
def log_bounds(x):
    """Outward rational bounds using log y = 2 atanh((y-1)/(y+1))."""
    assert x > 0
    if x == 1:
        return Q(0), Q(0)
    if x < 1:
        a, b = log_bounds(1/x)
        return -b, -a
    if x > 2:
        j = x.numerator.bit_length()-x.denominator.bit_length()
        j -= int(x < (1 << j))
        a, b = log_bounds(Q(2))
        c, d = log_bounds(x/(1 << j))
        return j*a+c, j*b+d
    scale = 1 << 108
    w = int(scale*(x-1)/(x+1))
    prod, s = w, 0
    for j in range(32):
        s += prod//(2*j+1)
        prod = (prod*w*w)//(scale*scale)
    # Each product error in scale units is < 4 by induction (v<=1/3).
    return Q(2*s,scale), Q(2*s+320,scale)+Q(3,3**65)


def logarithms(terms):
    low = high = Q(0)
    for w, x in terms:
        assert w >= 0
        a, b = log_bounds(x)
        low += w*a
        high += w*b
    return low, high


def box(x, digits=9):
    a, b = x
    scale = 10**digits
    if a == b == 0:
        return '0'
    return f'[{a*scale//1},{-((-b*scale)//1)}]e-{digits}'


def pressure(g, f):
    p, h, gap = g.p, g.q-2, g.gap
    if not min(gap):
        return 'undefined'
    d = masses(g, f)
    D = sum(d)
    terms = [(f[i,j]/D, h*p[j]*d[i]/(gap[i]*f[i,j])) for i,j in g.E if f[i,j]]
    result = logarithms(terms)
    if g.split:
        lhs = logarithms((f[i,j]/D, h*p[j]/g.c[i,j]) for i,j in g.E if f[i,j])
        rhs = logarithms((f[i,j]/D, f[i,j]*gap[i]/(d[i]*g.c[i,j])) for i,j in g.E if f[i,j])
        assert lhs[0]-rhs[1] <= result[1] and result[0] <= lhs[1]-rhs[0]
    a = [d[i]/(p[i]*g.o[i]) for i in range(g.n)]
    diff = sum(p[i]*p[j]*(a[j]-a[i]) for i,j in g.E)
    assert sum(d[i]*(h-gap[i]/g.o[i]) for i in range(g.n)) == (
        (1-sum(p))*sum(d[i]/g.o[i] for i in range(g.n))+diff)
    return box(result)


def stationary(g):
    t, w = integral(g.p)
    m = [[int(i == j)*(t-w[i])-g.q*int(g.A[j, i])*w[i] for j in range(g.n)]
         for i in range(g.n)]
    m[0] = [1]*g.n
    pi = solve(m, [1]+[0]*(g.n-1))
    assert min(pi) > 0 and sum(pi) == 1
    f = {(i, j): pi[i]*g.p[j] for i, j in g.E}
    d = masses(g, f)
    a = [pi[i]/g.p[i] for i in range(g.n)]
    loss = sum(g.p[i]*g.p[j]*(a[j]-a[i]) for i, j in g.E)
    assert loss >= 0 and (loss == 0) == (g.p == g.r)
    margin = sum(pi[i]*(g.gap[i]-(g.q-2)*g.o[i]) for i in range(g.n))
    assert margin == sum(g.p)-1-loss
    ratios = [x/y for x,y in zip(d,g.p)]
    return f, margin, max(ratios)/min(ratios)


class Graph:
    def __init__(self, name, q, a):
        n = len(a)
        self.name, self.q, self.A, self.n = name, q, a, n
        self.F = 1-np.eye(n,dtype=int)-a-a.T
        assert self.F.min() >= 0 and not a.trace()
        self.O = [list(map(int,np.flatnonzero(row))) for row in a]
        self.I = [list(map(int,np.flatnonzero(row))) for row in a.T]
        self.E = [(i,j) for i in range(n) for j in self.O[i]]
        self.paths = defaultdict(list)
        for i,j in self.E:
            for k in self.O[j]:
                self.paths[i,k].append(j)
        self.B = np.eye(n,dtype=int)+q*a
        self.p = p = solve(self.B.tolist(),[1]*n)
        self.r = solve(self.B.T.tolist(),[1]*n)
        assert min(p+self.r)>0 and sum(p)==sum(self.r)
        self.k = q*sum(p)-1
        self.o = [(1-x)/q for x in p]
        self.gap = [sum((p[j] for j in range(n) if row[j]),Q(0)) for row in self.F]
        self.z = [(q-2)*u+q*v for u,v in zip(p,self.gap)]
        self.free = all(not np.trace(np.linalg.matrix_power(a.astype(object),k)) for k in range(1,q+1))
        b = sum(np.linalg.matrix_power(a.astype(object),k) for k in range(1,q-1))
        counts = a@b
        self.c = {(i,j):sum(p[k]*b[j,k]/counts[i,k] for k in range(n)
                            if self.F[i,k] and b[j,k]) for i,j in self.E}
        self.split = min(self.c.values())>0 and all(
            sum(self.c[i,j] for j in self.O[i]) == self.gap[i] for i in range(n))


def consecutive(g, f):
    """Count middle labels without a gap-only coupling of both arc marginals."""
    d = masses(g,f)
    t, w = integral(list(f.values()))
    failures = []
    for j in range(g.n):
        arcs = [(g.n,i,int(t*f[i,j])) for i in g.I[j]]
        arcs += [(k,g.n+1,int(t*f[j,k])) for k in g.O[j]]
        arcs += [(i,k,sum(w)) for i in g.I[j] for k in g.O[j] if g.F[i,k]]
        val, cut, _ = network(g.n+2,arcs,g.n,g.n+1)
        if val < t*d[j]:
            U = [i for i in g.I[j] if i in cut]
            V = [k for k in g.O[j] if k not in cut]
            assert all(not g.F[i,k] for i in U for k in V)
            assert sum(f[i,j] for i in U)+sum(f[j,k] for k in V)>d[j]
            failures.append((j,U,V))
    return failures


def flows(g):
    t, f = optimize(g, 'occupancy')
    vals = [optimize(g, k)[0] for k in ('edge-free','edge','two-free','two','both-d','gap')]
    v, margin, spread = stationary(g)
    blocked = consecutive(g,v)
    print('jump gap failures', len(blocked), 'first witness', blocked[:1])
    print('flows',g.name,'P',sum(g.p),'free',g.free,'split',g.split,'opt',t,*vals)
    if t < g.k:
        f = strict_flow(g,t,f)
        assert all(0 < f[i,j] < g.q*g.p[j] for i,j in g.E)
        print('DV', pressure(g,f),'cap',max(f[i,j]/(g.q*g.p[j]) for i,j in g.E),
              'jump',pressure(g,v),'spread',box((spread,spread)), 'linear',box((margin,margin)))
    else:
        print('no strict box, DV at occupancy optimum',pressure(g,f),'jump',pressure(g,v))
    d = masses(g,f)
    two = defaultdict(int)
    for i,j in g.E:
        for k in g.O[j]:
            two[i,k] += f[i,j]*f[j,k]/d[j]
    for i in range(g.n):
        assert sum(two[i,j] for j in range(g.n)) == sum(two[j,i] for j in range(g.n)) == d[i]
    if g.free:
        assert all(not x or g.A[i,j] or g.F[i,j] for (i,j),x in two.items())
    if g.name == 'Prime10':
        assert vals[3] == g.p[8]/(g.q*len(g.O[8])*g.r[8]) == Q(3595,2238)
    if g.name == 'C1(C2(C))':
        assert sum(g.p) == Q(288617609878,288572532763)
    if g.name == 'Marked13':
        assert margin == -Q(2,169) and spread == g.k == 2 and len(blocked)==13
    # Integral cycle subtraction after clearing denominators.
    den, units = integral(list(f.values()))
    left = dict(zip(f,units))
    total, visits = 0,[0]*g.n
    while any(left.values()):
        i = next(i for (i,j),x in left.items() if x)
        path = []
        while i not in path:
            path.append(i)
            i = next(j for j in g.O[i] if left[i,j])
        cycle = path[path.index(i):]
        assert len(cycle)>g.q or not g.free
        arcs = list(zip(cycle,cycle[1:]+cycle[:1]))
        amount = min(left[e] for e in arcs)
        total += amount
        for i,j in arcs:
            left[i,j] -= amount
            visits[i] += amount
    assert visits == [x*den for x in d] and max(visits)<=total
    assert (g.q+1)*total<=sum(visits) or not g.free


def zeta(g):
    n, q, a, p, r = g.n, g.q, g.A.astype(object), g.p, g.r
    eye = np.eye(n,dtype=object)
    B = eye+q*a
    K = B-1
    D = det(B.tolist())
    inv, denom = DM.from_list(B.tolist(),sp.ZZ).inv_den()
    L = np.array([[int(x)*D//int(denom) for x in row] for row in inv.to_list()],dtype=object)
    assert np.array_equal(B@L,D*eye) and D%q == 1
    b, c = L.sum(1), L.sum(0)
    assert list(b)==[D*x for x in p] and list(c)==[D*x for x in r]
    d = D-sum(b)
    assert d == det(K.tolist())
    adj = (d*L+np.outer(b,c))//D
    assert np.array_equal(D*adj,d*L+np.outer(b,c))
    assert np.array_equal(K@adj,d*eye)
    assert not ((adj-(1-n)*eye-1)%q).any()
    mod = q**(q+2)
    signed = q*a*L.T
    assert list(signed.sum(0))==list(signed.sum(1))==list(D-np.diag(L))
    if g.name=='C7(1..2)':
        assert signed.min()<0<signed.max()
    if g.free:
        leading = (-1)**q*q**(q+1)*a*np.linalg.matrix_power(a,q).T
        assert not ((signed-D*leading)%mod).any()
    residuals = []
    for label, weights in [('unit',[Q(1)]*n),('p',p),('r',r)]:
        t,w = integral(weights)
        assert gcd(t,q)==1
        U = a*np.array(w,dtype=object)
        R = B*np.array(w,dtype=object)
        detw = det((t*eye+q*U).tolist())
        power, St = eye, eye
        short = False
        for k in range(1,q+1):
            power, St = power@U, St@R
            short |= bool(power.trace())
            assert (St.trace() > sum(x**k for x in w)) == short
            if g.free:
                assert not power.trace() and St.trace()==sum(x**k for x in w)
                assert not (power*a.T).any() or k==q
        assert short != g.free
        count = (power@U).trace()
        # On negative fixtures this is a formal trace term, without a girth assumption.
        assert count%(q+1)==0
        N = Q(count//(q+1), t**(q+1))
        err = Q(detw,t**n)-1-(-1)**q*q**(q+1)*N
        residuals.append(err.numerator*pow(err.denominator,-1,mod)%mod)
        if label == 'unit':
            N0 = N
            if g.free:
                # Check all vertex-deleted shortest-cycle digits and the whole adjugate.
                cyc = np.diag(power@a)
                assert all((L[i,i]-1-(-1)**q*q**(q+1)*(int(N)-cyc[i]))%mod==0
                           for i in range(n))
                walk, geom = eye, eye
                for k in range(1,q+2):
                    walk = walk@(-q*a)
                    geom = geom+walk
                assert not ((L-D*geom)%mod).any()
        if g.name=='Marked13':
            triangles = Q(power.trace(),3*t**3)
            assert triangles == {'unit': Q(27), 'p': Q(27,2197), 'r': Q(531,35152)}[label]
    if g.free:
        assert not any(residuals)
        s2,s3 = sum(x*x for x in p),sum(x**3 for x in p)
        C, T = 1-s2, 1-s3
        V = sum(p[i]*(p[i]+q*sum(p[j] for j in g.I[i])-1)**2 for i in range(n))/sum(p)
        M = q*sum(p)-2-(q-2)*s2-V
        if C>=Q(2,3):
            assert M*(3*C+M)**2>4*T*T
        if len(set(map(len,g.O)))==1:
            k = len(g.O[0])
            var = Q(sum((len(s)-k)**2 for s in g.I),n*k*k)
            E = Q(n,k)-2-var
            assert E*(3+E)**2>4
    elif g.name=='Marked13':
        assert not any(residuals) and N0==85 and D==-55047356
        dev = a.sum(0)-4
        assert list(dev)==[1]*3+[-1]*3+[0]*7 and list(a.T@dev)==list(dev)
        assert g.r==[Q(4-3*x,52) for x in dev] and g.p==[Q(1,13)]*13
        M = [i for i in range(n) if not dev[i] and p[i]==r[i] and (a@dev)[i]>0]
        assert M==[8,9,10,11,12] and D%n**2==0
        z = D//n**2
        w = np.array([(n*z*x-z)/q for x in r],dtype=object)
        assert all(x.denominator==1 for x in w) and sum(w)==0
        assert list(B.T@w)==list(-z*dev) and not (a[:,M].T@w).any()
    else:
        assert all(residuals)  # rejection on the original five negative fixtures
    print('zeta',int(N0),'Bmod',D%mod,'residues',*residuals)


def barriers():
    for q in range(3,9):
        n = 2*q
        A = 2*sp.Matrix(interval(n))
        B = sp.eye(n)+q*A
        H = (B-sp.ones(n)).inv()
        assert min(H)>0 and B.det()==1-(2*q)**n
        assert all((A**k).trace()==0 for k in range(1,q+1))
    t = sp.Matrix([[0,20,19],[0,0,20],[0,0,0]])/100
    one = sp.ones(3,1)
    u = (one-t*one)*(one-t.T*one).T/(3-sum(t))
    s = sp.kronecker_product(sp.eye(4),t)+sp.kronecker_product(sp.Matrix(interval(4)),u)
    a = sp.Rational(59,16)*s
    b = sp.eye(12)+3*a
    assert s*sp.ones(12,1)==s.T*sp.ones(12,1)==sp.ones(12,1)
    assert max(a)==sp.Rational(1475,964)
    assert all((a**k).trace()==0 for k in range(1,4))
    H = (b-sp.ones(12)).inv()
    assert min(H)==sp.Rational(5586291435357910486016,13086934816964801655473)
    assert (b.det()-1+3**4*(a**4).trace()/4).p%3**5==0
    cost = 0
    for root, G in zip([1,-1,sp.I,-sp.I],[(1,1,1),(1,3,11),(3,5,7),(3,5,7)]):
        m = t+root*u
        cost += (m*sp.diag(*G)*m.H*sp.diag(*G).inv()).trace()
    assert sp.expand(cost)==sp.Rational(4930545442,1677088875)<3
    print('spectral barriers verified')


def rank_step(basis, col):
    """Sparse exact integer column elimination over Q."""
    col = dict(col)
    while col:
        j = max(col)
        if j not in basis:
            basis[j] = col
            return
        v = basis[j]
        a, b = col[j], v[j]
        if b != 1:
            col = {k:b*x for k,x in col.items()}
        for k,x in v.items():
            y = col.get(k,0)-a*x
            if y:
                col[k] = y
            else:
                col.pop(k,None)
        if abs(b)>1 and col:
            d = gcd(*col.values())
            col = {k:x//d for k,x in col.items()}


def spectra(g, mass, form, beta):
    """Sorted eigenvalue enclosures from an integer residual and exact Gram bound."""
    m, scale, unit = len(mass), 1<<24, 1<<23
    S = np.zeros((m,m),dtype=np.float64)
    nnz = [0]*m
    for (i,j), x in form.items():
        if x:
            y = x*x*scale**2/(mass[i]*mass[j])
            z = isqrt(y.numerator//y.denominator)
            assert z < 2**52
            S[i,j] = z if x>0 else -z
            nnz[i] += 1
    assert np.array_equal(S,S.T)
    while max(sum(abs(int(x)) for x in row) for row in S)*unit >= 2**50:
        S = np.trunc(S/2)
        scale //= 2
        assert scale > 0
    vals, vec = np.linalg.eigh(S/scale)
    U = np.rint(unit*vec)
    lam = np.rint(np.maximum(0,vals)*scale)
    # Binary64 products below are integer-exact. Bound every partial sum by
    # an absolute row sum, or Cauchy on the two columns for the Gram matrix.
    assert abs(U).max() <= unit
    assert max(sum(int(x)**2 for x in col) for col in U.T) < 2**51
    assert max(sum(abs(int(x)) for x in row) for row in S)*unit < 2**51
    assert max(lam)*unit < 2**51
    gram, res = U.T@U-unit**2*np.eye(m), S@U-U*lam

    def row_norm(M):
        return max(sum(abs(int(x)) for x in row) for row in M)
    eta = Q(row_norm(gram),unit**2)
    assert eta < Q(1,100)
    err = Q(max(row_norm(res),row_norm(res.T)),scale*unit)+(1+eta)*Q(max(nnz),scale)
    bounds = []
    for i,v in enumerate(lam):
        x = Q(int(v),scale)
        lo = max(0,((1-eta)*x-err)/(1+eta))
        hi = ((1+eta)*x+err)/(1-eta)
        if i < beta:
            assert lo == 0
            hi = 0
        bounds.append((lo,hi))
    return bounds


def hodge(g):
    n,p = g.n,g.p
    ids = {e:i for i,e in enumerate(g.E)}
    mass = [p[i]*p[j] for i,j in g.E]
    m = len(mass)
    form = defaultdict(int)
    basis = {}
    count = 0

    def add(col, w):
        for i,a in col:
            for j,b in col:
                form[i,j] += a*b*w

    for i in range(n):
        col = [(ids[i,j],-mass[ids[i,j]]) for j in g.O[i]]
        col += [(ids[j,i],mass[ids[j,i]]) for j in g.I[i]]
        add(col,1/p[i])
    lower = dict(form)
    for transitive in (True,False):
        for (i,k), mids in g.paths.items():
            if bool(g.A[i,k]) != transitive:
                continue
            for j in (mids if transitive else mids[1:]):
                col = [(ids[i,j],1),(ids[j,k],1)]
                if transitive:
                    col.append((ids[i,k],-1))
                else:
                    a = mids[0]
                    col += [(ids[i,a],-1),(ids[a,k],-1)]
                rank_step(basis,col)
                add(col,p[i]*p[j]*p[k])
                count += 1
        beta = m-n+1-len(basis)
        if transitive:
            bt = beta
        # Nonzero eigenvalues of the 2-chain Laplacian are those of
        # the upper 1-cochain operator. Avoid a huge matrix on triples.
        if '--spectra' in sys.argv or (transitive and n<=31):
            upper = {k:x-lower.get(k,0) for k,x in form.items()}
            positive = spectra(g,mass,upper,m-len(basis))[m-len(basis):] if basis else []
            which = 'transitive' if transitive else 'path'
            print(which,'degree 2, zeros',count-len(basis),'first positive',
                  box(positive[0],6) if positive else 'none')
            if '--spectra' in sys.argv:
                print(which,'degree 2 positive spectrum',*(box(x,6) for x in positive))
    bounds = spectra(g,mass,form,beta)
    if '--spectra' in sys.argv:
        print('path degree 1',*(box(x,6) for x in bounds))
    return bt,beta,count-len(basis),box(bounds[beta],6),box(bounds[-1],6)


def tensor(g):
    p,r,n = g.p,g.r,g.n
    jump, _, _ = stationary(g)
    d = masses(g,jump)
    tri, gap, back = [],[],[]
    for (i,k), mids in g.paths.items():
        out = tri if g.A[i,k] else gap if g.F[i,k] else back
        out.extend((i,j,k) for j in mids)
    if g.free:
        assert not back
        if g.q==3 and g.split:
            assert np.array_equal((g.A@g.A>0)*g.F,g.F)
    for u,v,w in [(p,p,p),(r,p,[1/z for z in g.z]),(r,r,p),(d,r,p)]:
        total = sum(sum(u[i] for i in g.I[j])*v[j]*sum(w[k] for k in g.O[j]) for j in range(n))
        assert total == sum(u[i]*v[j]*w[k] for i,j,k in tri+gap+back)
    # Exact KKT pair for the unit-weight transitive hinge problem on Z31.
    ell = dict.fromkeys(g.E,Q(1))
    if g.name=='Z31':
        length = dict(zip([1,2,3,4,8,9,16,17],[1431,1496,1942,1800,1431,1495,1431,1559]))
        ell = {(i,j):Q(length[(j-i)%31],1431) for i,j in g.E}
        div = dict.fromkeys(g.E,Q(0))
        E = Q(0)
        for i,j,k in tri:
            t = max(0,ell[i,j]+ell[j,k]-ell[i,k])
            div[i,j] += t
            div[j,k] += t
            div[i,k] -= t
            E += t*t
        assert min(ell.values())==1 and min(div.values())==0
        assert all(x==0 or ell[e]==1 for e,x in div.items())
        assert E==sum(div.values())==Q(31*24943,1431)
        masses(g,div)
    if not back:
        t,w = integral(p)
        deficits = []
        for i in range(n):
            arcs = [(n,j,w[j]) for j in g.O[i]]+[(k,n+1,w[k]) for k in range(n) if g.F[i,k]]
            arcs += [(j,k,sum(w)) for j in g.O[i] for k in g.O[j] if g.F[i,k]]
            flow = network(n+2,arcs,n,n+1)[0]
            deficits.append(g.o[i]-Q(flow,t))
        eta = [max([Q(0)]+[(p[j]-p[i])/g.q for j in g.O[i]]) for i in range(n)]
        for v in (p,r,d):
            energy = sum(v[i]*p[j]*p[k]*max(0,ell[i,j]+ell[j,k]-ell[i,k])**2 for i,j,k in tri)
            assert sum(v[i]*max(0,deficits[i]-eta[i])**2 for i in range(n))<=2*energy
        if len(set(p))==1:
            delta = [x/p[0] for x in deficits]
            assert all(x.denominator==1 for x in delta)
            assert sum(x*(x+1)/2 for x in delta)<=sum(
                max(0,ell[i,j]+ell[j,k]-ell[i,k])**2 for i,j,k in tri)
    print('paths',len(tri),len(gap),len(back),'Betti / first positive / last',*hodge(g))


def main():
    barriers()
    print('opt order: occupancy edge-free edge two-free two both-d gap')
    for h in cases():
        g = Graph(*h)
        flows(g)
        tensor(g)
        zeta(g)
        print(flush=True)


if __name__ == '__main__':
    main()

