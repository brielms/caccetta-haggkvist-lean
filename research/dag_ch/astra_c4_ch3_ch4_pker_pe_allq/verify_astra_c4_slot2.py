"""Exact finite checks for Closure Strike 2. Run with python3 -B -W error."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def positive_ray(rows, cols):
    """Positive generator of a one-dimensional kernel on cols, else None."""
    n = len(cols)
    a = [[r[i] for i in cols] for r in rows]
    pivots = []
    for j in range(n):
        k = len(pivots)
        u = next((i for i in range(k, len(a)) if a[i][j]), None)
        if u is None:
            continue
        a[k], a[u] = a[u], a[k]
        for i in range(k+1, len(a)):
            if a[i][j]:
                d, e = a[k][j], a[i][j]
                a[i] = [d*x-e*y for x, y in zip(a[i], a[k])]
        pivots.append(j)
    if len(pivots) != n-1:
        return None
    x = [0]*n
    x[next(j for j in range(n) if j not in pivots)] = 1
    for i in reversed(range(n-1)):
        j = pivots[i]
        v = -sum(r*t for r, t in zip(a[i], x))
        d = a[i][j]
        if v*d <= 0:
            return None
        x = [abs(d)*t for t in x]
        x[j] = abs(v)
    g = gcd(*x)
    y = [0]*len(rows[0])
    for j, v in zip(cols, x):
        y[j] = v//g
    assert all(sum(u*v for u, v in zip(row, y)) == 0 for row in rows)
    return y


def singular(a):
    if len(a) == 2:
        return a[0][0]*a[1][1] == a[0][1]*a[1][0]
    if len(a) == 3:
        (a,b,c),(d,e,f),(g,h,i) = a
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g) == 0
    (a,b,c,d),(e,f,g,h),(i,j,k,l),(m,n,o,p) = a
    return ((a*f-b*e)*(k*p-l*o) - (a*g-c*e)*(j*p-l*n)
            + (a*h-d*e)*(j*o-k*n) + (b*g-c*f)*(i*p-l*m)
            - (b*h-d*f)*(i*o-k*m) + (c*h-d*g)*(i*n-j*m)) == 0


# Polynomials are tuples of integer coefficients, constant term first.
def trim(a):
    while a and a[-1]==0:
        a.pop()
    return tuple(a)


def primitive(p):
    if not p:
        return ()
    d=gcd(*p)*(1 if p[-1]>0 else -1)
    return tuple(x//d for x in p)


def polynomial_gcd(p,q):
    p,q=primitive(p),primitive(q)
    while q:
        if len(p)<len(q):
            p,q=q,p
            continue
        a=[x*q[-1] for x in p]
        for i,v in enumerate(q,len(p)-len(q)):
            a[i]-=p[-1]*v
        p=primitive(trim(a))
    return p


def determinant(rows):
    if len(rows)==1:
        return rows[0][0]
    out=[]
    for j,v in enumerate(rows[0]):
        if not v:
            continue
        u=determinant([row[:j]+row[j+1:] for row in rows[1:]])
        if not u:
            continue
        out.extend([0]*(len(v)+len(u)-1-len(out)))
        for a,x in enumerate(v):
            if x:
                for b,y in enumerate(u):
                    out[a+b]+=(-1)**j*x*y
    return trim(out)


def divisor(rows,k):
    d=()
    for I in combinations(range(len(rows)),k):
        for J in combinations(range(len(rows[0])),k):
            p=determinant([[rows[i][j] for j in J] for i in I])
            if p:
                d=polynomial_gcd(d,p)
                if len(d)==1:
                    return d
    return d


def shift_test(n,arcs,h,t,ct):
    # z^(2d) clears negative exponents in both Laurent symbols.
    offset=2*max((a[2] for a in arcs),default=0)
    m=[[[0]*(2*offset+1) for _ in range(n)] for _ in range(n)]
    u=[[[0]*(2*offset+1) for _ in range(n)] for _ in range(n)]
    for i,j,k in arcs:
        m[i][j][offset+k]+=2+t
        m[j][i][offset-k]+=2-t
        u[i][j][offset+k]+=1
        u[j][i][offset-k]-=1
    for i,j,k in h:
        m[i][j][offset+k]-=1
        m[j][i][offset-k]-=1
    m=[[trim(p) for p in row] for row in m]
    u=[[trim(p) for p in row] for row in u]
    for k in range(1,n+1):
        a=divisor(m,k)
        if not a:
            assert not divisor(m+u,k),(arcs,t,k,"generic")
            ct["zero"]+=1
            continue
        rev=trim(list(reversed(a)))
        g=polynomial_gcd(a,rev)
        if len(g)==1:
            ct["coprime"]+=1
            continue
        b=divisor(m+u,k)
        assert b
        # Repeated gcd removes all multiplicities of roots shared with b.
        while len(g)>1:
            v=polynomial_gcd(g,b)
            assert len(v)>1,(arcs,t,k,a,g,b)
            r=list(g)
            for i in range(len(g)-len(v),-1,-1):
                assert r[i+len(v)-1]%v[-1]==0
                f=r[i+len(v)-1]//v[-1]
                for j,c in enumerate(v):
                    r[i+j]-=f*c
                r[i+len(v)-1]=f
            assert not any(r[:len(v)-1])
            g=tuple(r[len(v)-1:])
        ct["shared"]+=1


def check_quotient(n, arcs, counts, modes):
    """Two-step shifts do not wrap. Test the zero mode before all other modes."""
    a = [[0]*n for _ in range(n)]
    h = set(arcs)
    for i, j, t in arcs:
        a[i][j] += 1
        for k, l, u in arcs:
            if j == k:
                h.add((i,l,t+u))
    b = [[0]*n for _ in range(n)]
    for i, j, t in h:
        b[i][j] += 1
    skew = [[a[i][j]-a[j][i] for j in range(n)] for i in range(n)]
    for t in (2,3):
        mat = [[2*(a[i][j]+a[j][i])+t*skew[i][j]-b[i][j]-b[j][i]
                for j in range(n)] for i in range(n)]
        ct = counts[t]
        ct["patterns"] += 1
        if not singular(mat):
            continue
        ct["singular"] += 1
        rays = [x for k in range(1,n+1) for J in combinations(range(n),k)
                if (x := positive_ray(mat,J)) is not None]
        if not all(any(x[i] for x in rays) for i in range(n)):
            continue
        shift_test(n,arcs,h,t,modes[t])
        ct["positive"] += 1
        ct["rays"] += len(rays)
        ct["multiple"] += int(len(rays)>1)
        for x in rays:
            assert all(sum(u*v for u,v in zip(r,x)) == 0 for r in skew), (arcs,t,x)


def kernel_gate():
    counts = {2: Counter(), 3: Counter()}
    modes = {2: Counter(), 3: Counter()}
    for n, length in [(2,3),(3,1),(4,1)]:
        fixed = list((i,j,0) for i,j in combinations(range(n),2)) if n==4 else []
        choices = [(i,j,t) for t in range(length+1) for i in range(n)
                   for j in range(n) if t or (i<j and n!=4)]
        for mask in range(1 << len(choices)):
            arcs = fixed + [e for i,e in enumerate(choices) if mask >> i & 1]
            check_quotient(n,arcs,counts,modes)
    for t, ct in counts.items():
        assert ct=={"patterns":77824,"singular":8173 if t==2 else 4780,
                    "positive":119,"multiple":96,"rays":241}
        assert modes[t]=={"zero":61,"shared":180,"coprime":50}
        print("2c =", t, dict(ct), "non-Eulerian positive kernels 0")
        print("mode ranks",dict(modes[t]))


def block_moments(sizes, t, inner=0):
    rows = []
    n = len(sizes)
    for i, count in enumerate(sizes):
        p, q = sizes[(i+1)%n], sizes[i-1]
        r = sizes[(i+2)%n]+sizes[i-2]-(1+t)*p+(t-1)*q
        extra = inner if i == 0 else 0
        rows.append((count,p+extra,q+extra,r))
    return rows


def moments(rows):
    return tuple(sum(n*r*(1,p,q)[j] for n,p,q,r in rows) for j in range(3))


def test_moments():
    for t, d, b in [(2,F(8985152,15),F(644698,375)),
                    (3,F(1175801,10),F(874099,250))]:
        weights = [750,750*2000**2*63604,750*2000**2*d,750*2000**2*b]
        assert all(int(w)==w and w>0 for w in weights)
        blocks = [block_moments([2000*x for x in [2,144,2,156,3,144]],t),
                  block_moments([2,2,2,3,3],t),block_moments([2,3,2,2,2],t),
                  block_moments([50,51,50,50,50],t,10)]
        rows = [(int(w)*n,p,q,r) for w,block in zip(weights,blocks) for n,p,q,r in block]
        assert moments(rows)==(0,0,0), [moments(block) for block in blocks]
        cell = sum(n for n,_,_,_ in rows)
        joined = [(5*n,p+cell,q+cell,r) for n,p,q,r in rows]
        assert 5*cell=={2:116758163302500000,3:44013370822500000}[t]
        assert moments(joined)==(0,0,0) and any(p!=q for _,p,q,_ in joined)
        assert any(r!=0 for _,_,_,r in joined)
        print("2c =",t,"moment obstruction vertices",5*cell,"moments",moments(joined))


def upsets(V, E):
    V = tuple(sorted(V))
    for bits in range(1 << len(V)):
        U = {x for j,x in enumerate(V) if bits >> j & 1}
        if all(y not in U or x in U for x,y in E if x in V and y in V):
            yield U


def check_push(w, p, E, s):
    n = len(w)
    V = range(n)
    assert all(0 <= x <= 1 for x in p)
    assert all(not p[i] or p[j]==1 for i,j in E)
    m = [(s+1)*x*y for x,y in zip(w,p)]
    Z = [x-y for x,y in zip(w,m)]
    for U in upsets(V,E):
        assert sum(m[i] for i in U)*sum(w) <= sum(w[i] for i in U)*sum(m)
    q = sum(m[j]*w[i]-s*m[i]*w[j]-w[i]*w[j] for i,j in E)
    gap = q + F(1,2)*(sum(Z)**2-sum(x*x for x in Z))
    assert gap >= 0
    assert gap == sum(Z[i]*Z[j] for i,j in combinations(V,2)
                      if (i,j) not in E and (j,i) not in E)
    return sum(m),gap


def interval_test(intervals,w,k,t,s):
    n = len(w)
    V = range(n)
    E = {(i,j) for i in V for j in V if intervals[i][0]>intervals[j][1]}

    def meet(I,J):
        return max(I[0],J[0]),min(I[1],J[1])

    @lru_cache(None)
    def H(I):
        proper = [(j,J) for j in V if (J:=meet(I,intervals[j]))!=I and J[0]<=J[1]]
        if proper:
            return sum(w[j]*H(J) for j,J in proper)/sum(w[j] for j,_ in proper)
        return t if I[0]==k else F(I[0]<k)

    p = [H(I) for I in intervals]
    mass,gap = check_push(w,p,E,s)
    lower = 0
    for i in V:
        N = [j for j in V if i!=j and (i,j) not in E and (j,i) not in E]
        alpha = {j:p[i]+p[j]-H(meet(intervals[i],intervals[j])) for j in N}
        assert all(alpha[x]<=alpha[y] for x,y in E if x in N and y in N)
        row = {j:w[j]*(p[j]-alpha[j]) for j in N}
        assert sum(row.values())==0
        for U in upsets(N,E):
            assert sum(row[j] for j in U)<=0
        lower += sum(w[i]*w[j]*(1-(1+s)*alpha[j])**2 for j in N)
    assert 2*gap >= lower
    return mass


def interval_checks():
    trials = 0
    for n in range(1,6):
        I = [(i,n) for i in range(1,n+1)] + [(0,i-1) for i in range(1,n+1)]
        for seed in range(5):
            w = [1+((13*i+3*seed)**3%53) for i in range(2*n)]
            s = (F(1),F(2),F(3),F(5,4),F(186))[seed]
            end = 0
            for k in range(n+1):
                lo,mid,hi = [interval_test(I,w,k,t,s) for t in (F(0),F(2,7),F(1))]
                assert lo==end and lo<=hi and 7*mid==5*lo+2*hi
                end=hi
                trials += 3
            assert end==(s+1)*sum(w)
    fixed=trials
    for seed in range(60):
        n = 5+seed%5
        I = [tuple(sorted(((3*i*i+seed)%7,(7*i+seed*i+1)%9))) for i in range(n)]
        w = [1+(seed*11+i*i)%23 for i in range(n)]
        for k in range(9):
            interval_test(I,w,k,F(1,3),F(1+seed%9))
            trials+=1
    assert (trials,fixed)==(840,300)
    print("interval checks",trials,"including Ferrers",fixed)


def induced(P,S):
    return tuple(sum(1<<j for j,y in enumerate(S) if P[x]>>y & 1) for x in S)


@lru_cache(None)
def recognize(P):
    """0 for interval orders generated without F3, 1 with F3, 2 if uncovered."""
    n=len(P)
    # Row inclusion characterizes interval orders. Rank rows by inclusion,
    # using each column's first appearance to recover right endpoints.
    chain = sorted(P,key=int.bit_count)
    if all(x & ~y == 0 for x,y in zip(chain,chain[1:])):
        if n==6 and sorted(x.bit_count() for x in P)==[0,0,0,1,2,3]:
            cols = [sum(r>>j & 1 for r in P) for j in range(n)]
            if sorted(cols)==[0,0,0,1,2,3] and all(not (P[i] and cols[i]) for i in range(n)):
                return 1
        return 0
    V = range(n)
    for size in range(2,n):
        for S in combinations(V,size):
            T = [x for x in V if x not in S]
            if all(((P[x]>>z)&1,(P[z]>>x)&1)==((P[S[0]]>>z)&1,(P[z]>>S[0])&1)
                   for x in S[1:] for z in T):
                return max(recognize(induced(P,S)),recognize(induced(P,T+[S[0]])))
    return 2


def tournaments():
    for n in range(1,7):
        V = range(n)
        pairs = list(combinations(V,2))
        counts=Counter()
        for bits in range(1 << len(pairs)):
            O = [0]*n
            for k,(i,j) in enumerate(pairs):
                if bits >> k & 1:
                    i,j=j,i
                O[i] |= 1<<j
            P=tuple(sum(1<<j for j in V if o>>j & 1 and not O[j]&~o) for o in O)
            assert all(not P[j]&~P[i] for i in V for j in V if P[i]>>j & 1)
            counts[recognize(P)]+=1
        assert counts[2]==0 and counts[1]==(720 if n==6 else 0)
        print("tournaments n =",n,"covered",sum(counts.values()),"F3",counts[1])


def crown_checks():
    counts = Counter()
    for n in (3,4,5):
        V=range(n)
        E={(i,j+n) for i in V for j in V if i!=j}
        for seed in range(10):
            u=[1+(i*i+5*seed)%9 for i in V]
            v=[1+(i*3+7*seed)%8 for i in V]
            if seed%2==0:
                u[0]=v[0]=100
            j=max(V,key=lambda i:u[i]*v[i])
            u[j],u[0]=u[0],u[j]
            v[j],v[0]=v[0],v[j]
            A,B=sum(u[1:]),sum(v[1:])
            a,b,c=u[0]*A,v[0]*B,u[0]*v[0]
            d=sum(u[i]*v[i] for i in range(1,n))
            knots = [(0,0,0,0)]
            if c>d:
                knots += [(0,0,F(b+d,b+c),1),(0,F(c-d,a+c),1,1)]
            else:
                knots += [(0,0,1,1)]
            knots += [(1,1,1,1)]
            s=F(1+seed)
            last=0
            for left,right in zip(knots,knots[1:]):
                for h in (F(0), F(2,5), F(1)):
                    p,x,y,q=[r*(1-h)+t*h for r,t in zip(left,right)]
                    assert p<=x<=y<=q
                    m,gap=check_push(u+v,[x]+[p]*(n-1)+[y]+[q]*(n-1),E,s)
                    assert m>=last
                    last=m
                    if c>d:
                        assert c*(y-x)==a*(x-p)+b*(q-y)+d*(q-p)
                        L,X,Y,R=[t-1/(1+s) for t in (p,x,y,q)]
                        inside=a*X*L+b*Y*R+c*X*Y+d*L*R
                        assert inside*(a+b+c+d)==((a+d)*L+(b+c)*Y)**2+(a*b-c*d)*(q-x)*(y-p)
                        assert 0<=inside*(1+s)**2<=gap
                    else:
                        assert 2*max(u[i]*v[i] for i in V)<=c+d
                        assert 4*sum(u[i]*u[j] for i,j in combinations(V,2))*sum(
                            v[i]*v[j] for i,j in combinations(V,2)) >= (c+d)**2
                    counts["heavy" if c>d else "balanced"]+=1
            assert last==(1+s)*sum(u+v)
    assert counts=={"heavy":198,"balanced":48}
    print("crown checks",dict(counts))


def best_upper(nodes, order, benefit):
    """Maximum-weight upper set by integral or rational augmenting paths."""
    source,sink = -1,-2
    graph = {v:{} for v in [source,sink]+list(nodes)}

    def add(x,y,c):
        graph[x][y]=graph[x].get(y,0)+c
        graph[y].setdefault(x,0)

    big=1+sum(abs(x) for x in benefit.values())
    for v,c in benefit.items():
        if c>0:
            add(source,v,c)
        elif c<0:
            add(v,sink,-c)
    for x,y in order:
        add(y,x,big)
    while True:
        prev={source:None}
        queue=[source]
        for v in queue:
            for u,c in graph[v].items():
                if c>0 and u not in prev:
                    prev[u]=v
                    queue.append(u)
            if sink in prev:
                break
        if sink not in prev:
            U=set(prev)-{source}
            assert all(x in U or y not in U for x,y in order)
            return U
        u=sink
        flow=big
        while u!=source:
            v=prev[u]
            flow=min(flow,graph[v][u])
            u=v
        u=sink
        while u!=source:
            v=prev[u]
            graph[v][u]-=flow
            graph[u][v]+=flow
            u=v


def maximize(cost,constraints):
    """Primal simplex with a feasible origin, Bland's rule, exact rationals."""
    n=len(cost)
    cost=list(map(F,cost))
    free=list(range(n))
    basic=list(range(n,n+len(constraints)))
    tab=[list(map(F,row))+[F(b)] for row,b in constraints]
    while True:
        entering=[j for j,v in enumerate(cost) if v>0]
        if not entering:
            out=[F(0)]*n
            for i,v in enumerate(basic):
                if v<n:
                    out[v]=tab[i][-1]
            return out
        j=min(entering,key=free.__getitem__)
        _,_,i=min((r[-1]/r[j],basic[i],i) for i,r in enumerate(tab) if r[j]>0)
        old=tab[i][j]
        tab[i][j]=F(1)
        row=tab[i]=[x/old for x in tab[i]]
        for h,r in enumerate(tab+[cost]):
            if h!=i and r[j]:
                c=r[j]
                r[j]=F(0)
                for a in range(len(r)):
                    if row[a]:
                        r[a]-=c*row[a]
        basic[i],free[j]=free[j],basic[i]


def probe_poset(n,E,w,s,mu):
    """Optimize Q by separation, then certify the actual nonlinear bound."""
    V=range(n)
    E=sorted(E)
    nodes=[(i,j) for i in V for j in V if i!=j and (i,j) not in E and (j,i) not in E]
    order=[((a,z),(b,z)) for a,b in E for z in V if (a,z) in nodes and (b,z) in nodes]
    order += [((j,i),(l,k)) for (k,l),(i,j) in order]
    score=[sum(w[a] for a,b in E if b==i)-s*sum(w[b] for a,b in E if a==i) for i in V]
    change=[[int(b==i)-int(a==i) for a,b in E] for i in V]
    constraints=[(r,w[i]*(1-mu)) for i,r in enumerate(change)]
    constraints += [([-x for x in r],w[i]*mu) for i,r in enumerate(change)]
    cuts=0
    while True:
        flow=maximize([score[b]-score[a] for a,b in E],constraints)
        assert all(v>=0 for v in flow)
        x=[mu*w[i]+sum(v*d for v,d in zip(flow,r)) for i,r in enumerate(change)]
        assert all(0<=v<=u for v,u in zip(x,w)) and sum(x)==mu*sum(w)
        val={(i,j):x[i]*w[j]-x[j]*w[i] for i,j in nodes}
        U=best_upper(nodes,order,val)
        if sum(val[z] for z in U)<=0:
            break
        coeff=[sum((i==v)*w[j]-(j==v)*w[i] for i,j in U) for v in V]
        constraints.append(([coeff[b]-coeff[a] for a,b in E],0))
        cuts+=1
    m=[(1+s)*v for v in x]
    z=[v-u for v,u in zip(w,m)]
    q=sum(m[j]*w[i]-s*m[i]*w[j]-w[i]*w[j] for i,j in E)
    slack=2*q+sum(z)**2-sum(v*v for v in z)
    assert slack>=0,(n,E,w,s,mu,slack)
    return cuts


def probe_checks():
    from random import Random
    rng=Random(314159)
    cases=[]
    for n in (6,7,8):
        cases.append(("fence",n,{(i+i%2,i+1-i%2) for i in range(n-1)}))
    for n in range(7,13):
        for two in (False,True):
            while True:
                E={(i,j) for i,j in combinations(range(n),2)
                   if (not two or i<n//2<=j) and rng.randrange(10)<(5 if two else 3)}
                for k in range(n):
                    E.update((i,j) for i in range(k) for j in range(k+1,n)
                             if (i,k) in E and (k,j) in E)
                if all(any(len({((i,z) in E,(z,i) in E) for i in S})>1
                           for z in range(n) if z not in S)
                       for r in range(2,n) for S in combinations(range(n),r)):
                    cases.append(("two-level" if two else "random",n,E))
                    break
    counts=Counter()
    cuts=0
    for name,n,E in cases:
        for s,mu in [(1,F(1,2)),(2,F(1,3)),(3,F(1,4)),(7,F(5,9))]:
            w=[rng.randrange(1,24) for _ in range(n)]
            cuts+=probe_poset(n,E,w,s,mu)
            counts[name]+=1
    assert counts=={"fence":12,"random":24,"two-level":24} and cuts==273
    print("exact cone and quadratic LP witnesses",dict(counts),"separating cuts",cuts)


def sumset_gate():
    """All ordered B,C with B disjoint from -C and b>=c on small groups."""
    totals=Counter()
    for dims in [(2,),(3,),(4,),(2,2),(5,),(6,),(7,),(8,),(2,4),(2,2,2)]:
        el=list(product(*(range(m) for m in dims)))
        n=len(el)
        add=[[el.index(tuple((u+v)%m for u,v,m in zip(a,b,dims))) for b in el] for a in el]
        inv=[row.index(0) for row in add]
        mask=range(1<<n)
        size=[i.bit_count() for i in mask]
        members=[[i for i in range(n) if x>>i&1] for x in mask]
        neg=[sum(1<<inv[i] for i in v) for v in members]
        tr=[[sum(1<<add[i][j] for j in v) for v in members] for i in range(n)]
        stab=[sum(1<<i for i,row in enumerate(tr) if row[x]==x) for x in mask]
        def plus(x,y):
            z=0
            for i in members[x]:
                z|=tr[i][y]
            return z
        pairs=[]
        for B in mask[1:]:
            for C in mask[1:]:
                if B&neg[C] or size[B]<size[C]:
                    continue
                BC=plus(B,C)
                L=stab[BC]
                X,Y=plus(B,L),plus(C,L)
                assert size[BC]>=size[X]+size[Y]-size[L] and BC&L==0
                pairs.append((B,C,BC,L,size[X]-size[B],size[Y]-size[C]))
        for S in mask:
            if S&neg[S]:
                continue
            A=S|1
            im=[plus(A,x) for x in mask]
            aa=im[A]&~1
            assert size[aa]>=2*size[S]
            totals["triples"]+=len(pairs)
            for B,C,BC,L,hb,hc in pairs:
                b,c=size[B],size[C]
                ab,ac=size[im[B]],size[im[C]]
                if ab+ac>=b+3*c:
                    continue
                totals["hyp"]+=1
                totals["mixed"]+=int((ab>=2*b)!=(ac>=2*c))
                totals["nonperiodic"]+=int(hb+hc>0)
                assert ab+ac+2*(hb+hc)>=4*size[S&~L]+2*size[L]
                assert 2*size[aa|BC]+ab+ac>=4*size[S]+2*b+2*c
    assert totals=={"triples":168299,"hyp":31611,"mixed":6370,"nonperiodic":6228}
    print("Abelian groups 10",dict(totals))


def graph_checks():
    def balls(rows):
        return [s.union(*(rows[j] for j in s)) for s in rows]
    def euler_test(rows,t):
        n=len(rows)
        rev=[{i for i,s in enumerate(rows) if j in s} for j in range(n)]
        h=balls(rows)
        g=balls(rev)
        return all(len(h[i])+len(g[i]) <= (t+2)*len(rows[i])+(2-t)*len(rev[i])
                   for i in range(n))
    tests=0
    for n,k in [(5,1),(6,1),(7,2),(8,2),(9,3)]:
        base=[{(i+j)%n for j in range(1,k+1)} for i in range(n)]
        # Slots outside the prescribed power and its reverse.
        opt=[(i,j) for i,j in combinations(range(n),2) if j not in base[i] and i not in base[j]]
        for digits in product(range(3),repeat=len(opt)):
            rows=[x.copy() for x in base]
            for (i,j),a in zip(opt,digits):
                if a:
                    if a==2:
                        i,j=j,i
                    rows[i].add(j)
            if min(map(len,rows))==k:
                for t in (2,3):
                    assert euler_test(rows,t)==(rows==base)
                    tests+=1
    assert tests==1116370
    print("cycle-power row tests",tests)


def mixed_groups():
    counts=Counter()
    for l,v,j in product((8,9,10,12,15,16), (4,5,7), (1,2,3)):
        G=set(product(range(l),range(3),range(v),range(j)))
        def add(x,y):
            return ((x[0]+y[0])%l,(x[1]+y[1])%3,(x[2]+y[2])%v,(x[3]+y[3])%j)
        def plus(X,Y):
            return {add(x,y) for x in X for y in Y}
        def per(X):
            return {g for g in G if all(add(g,x) in X for x in X)}
        O=(0,0,0,0)
        S={x for x in G if x[:3] in ((0,1,0),(1,1,0),(1,2,0))}
        A=S|{O}
        B={x for x in G if x[2]==0 and ((x[1]==0 and x[0]!=0)
                                      or (x[1]==1 and x[0]!=l-1))}
        C={x for x in G if x[0] and (x[2]==1 or (x[1],x[2])==(0,2))}
        L={x for x in G if x[1:3]==(0,0)}
        K={x for x in G if x[:3]==(0,0,0)}
        AB,AC,BC=plus(A,B),plus(A,C),plus(B,C)
        assert O not in BC and O not in plus(S,S)
        assert per(BC)==L and per(AB)==K and K<L
        X,Y=plus(B,L),plus(C,L)
        assert len(X)==2*len(L) and len(plus(A,L))==3*len(L)
        assert B<X and C<Y
        assert (len(AB),len(AC))==((3*l-1)*j,(6*l-2)*j)
        b,c=len(B),len(C)
        assert len(AB)<2*b and len(AB)+len(AC)<b+c+2*min(b,c)
        assert len(AB)+len(AC)+2*(len(X)-b+len(Y)-c)>=4*len(S-L)+2*len(L)
        assert 2*len((plus(A,A)|BC)-{O})+len(AB)+len(AC)>=4*len(S)+2*b+2*c
        counts["nontrivial K" if j>1 else "trivial K"]+=1
    assert counts=={"trivial K":18,"nontrivial K":36}
    print("mixed product groups",dict(counts))


def reverse_graph(rows):
    rev=[set() for _ in rows]
    for i,row in enumerate(rows):
        for j in row:
            rev[j].add(i)
    return rev


def cyclic_pe_checks():
    counts=Counter()
    for h in (5,6,7):
        for sizes in ([3]*h,[3+i%3 for i in range(h)]):
            blocks=[]
            n=0
            for k in sizes:
                blocks.append(list(range(n,n+k)))
                n+=k
            full=[set() for _ in range(n)]
            for a,I in enumerate(blocks):
                for i in I:
                    full[i].update(j for j in I if j>i)
                    full[i].update(blocks[(a+1)%h])
            def balls(rows):
                return [s.union(*(rows[j] for j in s)) for s in rows]
            H=balls(full)
            for mask in range(1<<h):
                rows=[s.copy() for s in full]
                for i,I in enumerate(blocks):
                    if mask>>i&1:
                        rows[I[0]].remove(blocks[(i+1)%h][-1])
                assert balls(rows)==H
                rev,back=reverse_graph(rows),reverse_graph(H)
                for equal in (False,True):
                    w=[F(i+1) for i in range(n)]
                    if equal:
                        for I in blocks:
                            mass=sum(w[i] for i in I)
                            for i in I:
                                w[i]/=mass
                    U,E2=[],[]
                    for a,b,d,e in zip(rows,rev,H,back):
                        x,y=sum(w[i] for i in a),sum(w[i] for i in b)
                        U.append(x-y)
                        E2.append(2*(x+y)-sum(w[i] for i in d)-sum(w[i] for i in e))
                    # Every block contains a comparison, ruling out the kernel.
                    assert any(e+2*u<0 for e,u in zip(E2,U))
                    counts["negative row"]+=1
                    if equal:
                        energy2=sum(x*y for x,y in zip(w,E2))
                        for theta in map(F,(-2,-1,F(-2,3),0,F(2,3),1,2)):
                            lhs=sum(x*abs(2*u+theta*e) for x,u,e in zip(w,U,E2))
                            assert lhs>=(1+theta**2/4)*energy2
                            counts["PE"]+=1
    assert counts=={"negative row":896,"PE":3136}
    print("cyclic layers",dict(counts))


def power_ball_checks():
    counts=Counter()
    def check(rows,k,cuts):
        n=len(rows)
        V=set(range(n))
        for adj in (rows,reverse_graph(rows)):
            assert all(len(s)==3 for s in adj)
            good=0
            for u in V:
                seen=set()
                layer={u}
                for _ in range(k):
                    layer=set().union(*(adj[i] for i in layer))-seen
                    assert u not in layer
                    seen.update(layer)
                counts["roots"]+=1
                if len(seen)>=3*k:
                    good+=1
                else:
                    counts["deficient"]+=1
            assert good>0
            counts["directions"]+=1
            for S in cuts:
                b=len(set().union(*(adj[i] for i in S))-S)
                ext=n-len(S)-b
                if 1<=b<=2 and ext:
                    assert ext>2*k-b
                    counts["exterior"]+=1
    for k in range(2,21):
        m=3*k+1
        # Each arc has offset in {1,2,3} modulo m, including switched arcs.
        for switched in (1,2,3):
            rows=[{i//m*m+(i+j)%m for j in (1,2,3)} for i in range(2*m)]
            for i in range(switched):
                for a in (0,m):
                    rows[i+a].remove(i+a+1)
                    rows[i+a].add(i+(m-a)+1)
            check(rows,k,[set(range(m)),set(range(m,2*m))])
    # A 3-cycle followed by an independent pair, repeated three times.
    rows=[set() for _ in range(15)]
    for i in (0,5,10):
        for j in range(3):
            rows[i+j]={i+(j+1)%3,i+3,i+4}
        for j in (3,4):
            rows[i+j]={(i+5+t)%15 for t in range(3)}
    check(rows,2,[])
    assert counts=={"directions":116,"roots":7782,"exterior":152,"deficient":12}
    print("3-regular power balls",dict(counts))


if __name__=="__main__":
    kernel_gate()
    test_moments()
    graph_checks()
    interval_checks()
    crown_checks()
    tournaments()
    probe_checks()
    sumset_gate()
    mixed_groups()
    cyclic_pe_checks()
    power_ball_checks()
    print("PASS")
