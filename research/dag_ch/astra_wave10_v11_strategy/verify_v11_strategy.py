#!/usr/bin/env python3
"""Wave 11. Exact standalone checks. Run python3 -B -W error verify_v11_strategy.py.

Only the Python standard library is used. Universal results are proved in
report.md. Here we check instances, exhaust the specified finite families,
and replay the finite L02 proofs, including every infeasible branch.
"""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as Q
from random import Random


def graph(n, edges):
    a = [set() for _ in range(n)]
    for i, j in edges:
        assert i != j and i not in a[j]
        a[i].add(j)
    return a


def arcs(a):
    return [(i, j) for i, r in enumerate(a) for j in sorted(r)]


def rev(a):
    b = [set() for _ in a]
    for i,row in enumerate(a):
        for j in row:
            b[j].add(i)
    return b


def size(a):
    return sum(map(len, a))


def union(a, b):
    return [u | v for u, v in zip(a, b)]


def minus(a, b):
    return [u - v for u, v in zip(a, b)]


def ball(a, k):
    b = a
    for _ in range(1, k):
        b = [r.union(*(a[j] for j in r)) for r in b]
    return b


def free(a, k):
    return all(i not in r for i, r in enumerate(ball(a, k)))


def circ(n, steps):
    return graph(n, ((i, (i+s) % n) for i in range(n) for s in steps))


def blow(a, w):
    layers = [list(range(sum(w[:i]), sum(w[:i+1]))) for i in range(len(a))]
    return graph(sum(w), ((u, v) for i,j in arcs(a) for u in layers[i] for v in layers[j]))


def d21(k, h, d=1, wrap=True):
    def links():
        for i in range(3*h):
            a, u = divmod(i, 3)
            if u < 2:
                yield i, i+1
            for j in range(1, k+1):
                if wrap or a+j < h:
                    for v in range(3):
                        if (u,v) != (0,2):
                            yield i, 3*((a+j) % h)+v
    a = graph(3*h, links())
    return a if d == 1 else blow(a, [1,d,1]*h)


def mono(m, di, de, r=1):
    def coord(v):
        return (v//(m*r), v//r % m, v % r)
    def adjacent(i, j):
        z, u, x = coord(i)
        w, v, y = coord(j)
        return (w == z and 0 < v-u <= di) or (
            (w-z) % 4 == 1 and v-u <= de and (r == 1 or (u,x) != (v,y)))
    n = 4*m*r
    return graph(n, ((i,j) for i in range(n) for j in range(n) if adjacent(i,j)))


A9 = graph(9, [(0,8),(1,4),(2,1),(2,4),(3,2),(3,4),(4,0),(5,6),(5,7),
               (6,2),(7,2),(8,1),(8,2),(8,3),(8,5),(8,6)])
T9 = graph(9, arcs(circ(3,[1])) + [(3,4),(5,6),(5,7),(6,7)] +
           [(i,j) for s,t in [((0,1,2),(3,4)),((3,4),(5,6,7)),((5,6,7),(0,1,2))]
            for i in s for j in t] + [(i,8) for i in range(8)])
T5_SEP = graph(5,[(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(3,0),(3,2),(4,0),(4,3)])
ZOO = [
    ("HR9", A9, 3), ("Dom9", T9, 2), ("D28", d21(2,7,2), 3),
    ("D36", d21(2,9,2), 4), ("C5[3]", blow(circ(5,[1]), [3]*5), 4),
    ("T5", circ(5,[1,2]), 2), ("T5sep", T5_SEP, 2), ("C7", circ(7,[1,2]), 3),
    ("4mono", mono(5,2,2), 3), ("144", mono(12,8,5,3), 3),
    ("D15", circ(15,[1,2,4,8]), 3), ("D31", circ(31,[1,2,4,8,16]), 4),
]


def mat(a):
    return [[int(j in r) for j in range(len(a))] for r in a]


def tr(m):
    return list(zip(*m))


def lin(*terms):
    cs = [c for c,_ in terms]
    return [[sum(c*z for c,z in zip(cs, vals)) for vals in zip(*rows)]
            for rows in zip(*(m for _,m in terms))]


def mv(m, v):
    return [sum(x*y for x,y in zip(r,v)) for r in m]


def mul(m, t):
    return [mv(tr(t), r) for r in m]


def dual_ok(m, y):
    return min(y) >= 0 and sum(y) > 0 and max(mv(tr(m),y)) <= 0


def game(a, s):
    """2 M(s/2), with s integral."""
    h, b = mat(ball(a,2)), mat(a)
    return lin((s+2,b),(2-s,tr(b)),(-1,h),(-1,tr(h)))


def stencil(a, q, f, b, den):
    """den times the asymmetric one-way penalty game, full cost on overlaps."""
    n = len(a)
    r = minus(ball(a,q-1),a)
    return [[den*((q-1)*(j in a[i]) - (i in a[j])) -
             (den if j in r[i] and i in r[j] else f*(j in r[i])+b*(i in r[j]))
             for j in range(n)] for i in range(n)]


def split(a,q,i):
    return lin((q,mat(a)),(-1,mat(ball(a,i))),(-1,tr(mat(ball(a,q-i)))))


def centered(a,q):
    # Twice the equal mixture. At q=3 this is exactly twice M(3/2).
    return lin((1,split(a,q,q//2)),(1,split(a,q,q-q//2)))


def exact_dual(m):
    """Feasibility dictionary for y>=0, sum y>=1, y^T m<=0. Bland pivots."""
    n = len(m)
    rows = [[-x for x in r]+[0] for r in tr(m)] + [[1]*n+[-1]]
    basic, freevars = list(range(n,2*n+1)), list(range(n))
    h = 1
    for _ in range(10000):
        i = min((j for j,r in enumerate(rows) if r[-1] < 0),
                key=basic.__getitem__, default=None)
        if i is None:
            y = [0]*n
            for j,v in enumerate(basic):
                if v < n:
                    y[v] = rows[j][-1]
            assert dual_ok(m,y)
            return y
        r = rows[i]
        k = min((j for j,x in enumerate(r[:-1]) if x>0),
                key=freevars.__getitem__, default=None)
        if k is None:
            return None
        z = r[k]
        for j,t in enumerate(rows):
            if i == j:
                w = [-x for x in r]
                w[k] = h
            else:
                w = [(x*z - t[k]*y)//h for x,y in zip(t,r)]
                w[k] = t[k]
            rows[j] = w
        basic[i],freevars[k] = freevars[k],basic[i]
        h = z
    raise AssertionError("pivot limit")


def quotient_dual(m, labels):
    """Lift and verify on the entire original matrix, including all columns."""
    groups = [[i for i,t in enumerate(labels) if t==s] for s in sorted(set(labels))]
    b = [[sum(m[i][col[0]] for i in row) for col in groups] for row in groups]
    v = exact_dual(b)
    assert v is not None
    y = [0]*len(m)
    for g,w in zip(groups,v):
        for i in g:
            y[i] = w
    assert dual_ok(m,y)
    return y


def measures(a, w=None):
    n = len(a)
    if w is None:
        w = [1]*n
    ia, h = rev(a), ball(a,2)
    def wt(s):
        return sum(w[i] for i in s)
    t = [wt(o)-wt(i) for o,i in zip(a,ia)]
    m, b = [sum(w[i]*wt(s) for i,s in enumerate(r)) for r in (a,h)]
    norm = sum(w[i]*abs(t[i]) for i in range(n))
    assert b-2*m+norm == b-2*sum(w[i]*min(wt(o),wt(l)) for i,(o,l) in enumerate(zip(a,ia)))
    return m,b,norm,b-2*m+norm


def peel(a,w,center=0):
    """Arcs with both inclusions only. Scores stay fixed throughout."""
    n = len(a)
    ia = rev(a)
    p = [set(j for j in a[i] if a[j]<=a[i] and ia[i]<=ia[j]) for i in range(n)]
    ip = rev(p)
    t = [sum(w[v] for v in o)-sum(w[v] for v in i)-center for o,i in zip(a,ia)]
    remaining = set(i for i in range(n) if w[i])
    paid = 0
    while remaining:
        for i in sorted(remaining):
            lo,hi = p[i]&remaining,ip[i]&remaining
            need = sum(w[j] for j in lo|hi)
            if (not hi and t[i]>=need) or (not lo and -t[i]>=need):
                paid += w[i]*need
                remaining.remove(i)
                break
        else:
            raise AssertionError("no extreme covers its incident cost")
    assert paid == sum(w[i]*w[j] for i,j in arcs(p))
    assert paid <= sum(w[i]*abs(t[i]) for i in range(n))
    return p


def flag_values(edges, n):
    """Ranks of successive moment maps mod 1009. Columns are allowed cells."""
    basis = {}
    result = [0,0]
    for s in range(n):
        for axis in range(2):
            for i in range(n):
                z = {j:pow(e[1-axis]+1,s,1009) for j,e in enumerate(edges) if e[axis]==i}
                while z:
                    j = min(z)
                    if j not in basis:
                        a = pow(z[j],-1,1009)
                        basis[j] = {k:a*v % 1009 for k,v in z.items()}
                        result[axis] += 1
                        break
                    c = z[j]
                    for k,v in basis[j].items():
                        t = (z.get(k,0)-c*v) % 1009
                        if t:
                            z[k] = t
                        else:
                            z.pop(k,None)
    assert sum(result)==len(edges)
    return result


def flags(a):
    n = len(a)
    h, ia = ball(a,2),rev(a)
    assert all(i<j for i,j in arcs(a))
    prev = [0,0]
    for i in range(n):
        old = [(u,v) for u,v in arcs(h) if u<i<v]
        mid = flag_values(old,n)
        new = flag_values(old+[(i,j) for j in h[i]],n)
        k = min(len(a[i]),len(ia[i]))
        assert prev[1]-mid[1]>=k and new[0]-mid[0]>=k
        assert prev[1]-new[1]>=2*k-len(h[i])
        prev = new
    assert prev==[0,0]


def jacobian(a, mode):
    """Column rank of P'Y+XQ' on the actual H2 cells at one specialization."""
    ia, h = rev(a), ball(a,2)
    n, prime = len(a), 1000003
    rng = Random(8792+n)
    k = [min(len(u),len(v)) for u,v in zip(a,ia)]
    incoming = [set(sorted(r)[:d]) for r,d in zip(ia,k)]
    outgoing = [set(sorted(r)[:d]) for r,d in zip(a,k)]
    if mode == "euler":
        assert a == outgoing and ia == incoming
    elif mode == "layers":
        q = (n-2)//4
        I, J = set(range(q,2*q+1)), set(range(2*q+1,3*q+2))
        for i in I:
            outgoing[i] = J
        for j in J:
            incoming[j] = I
    else:
        assert mode == "dag" and all(i<j for i,j in arcs(a))
    basis = {}

    def add(col):
        assert all(v in h[u] for u,v in col)
        while col:
            j = min(col)
            if j not in basis:
                a0 = pow(col[j],-1,prime)
                basis[j] = {i:v*a0 % prime for i,v in col.items()}
                return
            c = col[j]
            for i,v in basis[j].items():
                w = (col.get(i,0)-c*v) % prime
                if w:
                    col[i] = w
                else:
                    col.pop(i,None)

    for i,(u,v) in enumerate(zip(incoming,outgoing)):
        assert len(u)==len(v)==k[i] and u<=ia[i] and v<=a[i]
        x = {j:rng.randrange(1,prime) for j in sorted(u|{i})}
        y = {j:rng.randrange(1,prime) for j in sorted(v|{i})}
        for j in sorted(u):
            add({(j,t):z for t,z in y.items()})
        for j in sorted(v):
            add({(t,j):z for t,z in x.items()})
    if mode == "layers":
        assert len(basis)<2*sum(k)
    else:
        assert len(basis)==2*sum(k), (n,len(basis),2*sum(k))
    return 2*sum(k)-len(basis)


def prefix_check(a,q,w):
    """Detect the first prefix with a terminal component larger than one."""
    assert q >= 3 and min(w)>0 and free(a,q)
    if not all(a):
        return
    ia = rev(a)
    order = sorted(range(len(a)),key=lambda i:(-w[i],i))
    def closure(b,seeds):
        seen = set(seeds)
        stack = list(seeds)
        while stack:
            for v in (b[stack.pop()] & B) - seen:
                seen.add(v)
                stack.append(v)
        return seen
    B = set()
    for k,r in enumerate(order,1):
        B.add(r)
        sinks = [i for i in B if not a[i]&B]
        if closure(ia,sinks)==B:
            continue
        S = closure(a,[r])
        assert len(S)>q and S<=closure(ia,[r])
        y = min(i for i in S-{r} if a[i]&B=={r})
        d,l = [sum(w[i] for i in row) for row in [a[y],ia[y]]]
        g = sum(w)-w[y]-d-l
        assert d<=sum(w[i] for i in order[k-1:])
        assert l>=w[order[k-2]] and g>=(q-2)*w[order[k-2]]
        assert d<=(len(a)-q)*l and (q-2)*d<=(len(a)-q)*g
        return
    raise AssertionError("missing terminal component")


def coefficients(s):
    symmetric = (1,1,2) if s==2 else (s*(s-1),s*(s-1),s*s+1)
    return [symmetric,(s,s*s-s-1,s*s-1)]


def finite_checks():
    n = 6
    pairs = list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        dag, tour = [0]*n,[0]*n
        for k,(i,j) in enumerate(pairs):
            if mask>>k & 1:
                dag[i] |= 1<<j
                tour[i] |= 1<<j
            else:
                tour[j] |= 1<<i
        h = total = no3 = 0
        for i in range(n):
            r = dag[i]
            for j in range(n):
                if dag[i]>>j & 1:
                    r |= dag[j]
                if tour[i]>>j & 1 and not tour[j]&~tour[i]:
                    no3 += 1
            h += r.bit_count()
            total += min(dag[i].bit_count(),sum(r>>i & 1 for r in dag))
        assert 2*total<=h
        assert no3<=sum(abs(2*r.bit_count()+1-n) for r in tour)
    rng = Random(11023)
    for t in range(48):
        n = 7+t%8
        tour = graph(n, ((i,j) if rng.randrange(2) else (j,i) for i,j in combinations(range(n),2)))
        dag = graph(n, ((i,j) for i,j in combinations(range(n),2)
                        if (i,j) in [(0,1),(1,2)] or ((i,j)!=(0,2) and rng.randrange(3)==0)))
        assert size(ball(dag,2))>size(dag)
        w = [rng.randint(1,15) for _ in range(n)]
        for a in [dag,tour]:
            assert measures(a,w)[3]>=0
            peel(a,w)
            peel(a,w,center=t-24)
            for s in [1,2,3,6]:
                m = game(a,s)
                assert exact_dual(m) is not None
                clipped(m,w,s)
        for j in range(3,7):
            assert exact_dual(centered(dag,j)) is not None
            for f,b,d in coefficients(j-1):
                matrix = stencil(dag,j,f,b,d)
                assert exact_dual(matrix) is not None
                pos,neg = clipped(matrix,w,0)
                assert (d-b)*pos <= ((j-1)*d+f)*neg
        if t<16:
            flags(dag)
            jacobian(dag,"dag")
    h5 = mat(ball(T5_SEP,2))
    assert mv(lin((1,game(T5_SEP,1)),(-2,h5),(2,tr(h5))),[10,3,9,3,8])==[1,1,1,8,1]
    p = peel(T9,[1]*9)
    assert (size(p),measures(T9)[2],measures(p)[2])==(12,16,18)
    a = d21(2,28,2,False)
    assert measures(a) == (907,1772,90,48)
    assert sum(max([0]+[len(a[j]-o) for j in o]) for o in a)==816
    print("n=6 exhaustive 32768+32768, random weighted 48+48, 16 rank sweeps, DAG112 OK")


def clipped(m,w,s):
    r = mv(m,w)
    pos = sum(t*max(x,0) for t,x in zip(w,r))
    neg = sum(t*max(-x,0) for t,x in zip(w,r))
    if s>2:
        assert (s-2)*pos <= (s+2)*neg
    return pos,neg


def coherent(a, length):
    for i,o in enumerate(a):
        seen = {j:length(i,j) for j in o}
        assert all(v>0 for v in seen.values())
        for j in o:
            for k in a[j]:
                v = length(i,j)+length(j,k)
                assert seen.setdefault(k,v)==v


def lifts():
    for h in (7,9):
        a = d21(2,h,2)
        coherent(a, lambda i,j: 3*((j//4-i//4)%h)+(0,1,1,2)[j%4]-(0,1,1,2)[i%4])
        # W26. Internal arcs have just 3h adjacent strict second pairs.
        candidates = {(i,k) for i,o in enumerate(a) for j in o for k in a[j]
                      if k not in o and (i//4==j//4 or j//4==k//4)}
        assert len(candidates)==3*h
    for q in (3,4,5):
        n = 2**(q+1)-1
        s = [2**j for j in range(q+1)]
        assert free(circ(n,s),q) and sorted(2*t%n for t in s)==s
    # Check the deletion obstruction on C5[3] and regular T5.
    a = blow(circ(5,[1]),[3]*5)
    for v in range(15):
        assert measures([r-{v} if i!=v else set() for i,r in enumerate(a)])[3]==6
    for d in (1,2,3):
        cycle = [3*i+j for j in range(d) for i in range(5)]
        removed = graph(15,zip(cycle,cycle[1:]+cycle[:1]))
        assert measures(minus(a,removed))[3]==len(cycle)
    a = circ(5,[1,2])
    assert measures([r-{0} if i else set() for i,r in enumerate(a)])[3]==3
    assert measures(minus(a,graph(5,[(0,1),(1,3),(3,0)])))[3]==2
    # General Jacobian need not be injective for arbitrary selected arms.
    for q in range(2,7):
        m = q+1
        a = graph(2*m+2*q, [(i,j) for i in range(q) for j in range(q,q+m)] +
                  [(i,j) for i in range(q,q+m) for j in range(q+m,q+2*m)] +
                  [(i,j) for i in range(q+m,q+2*m) for j in range(q+2*m,2*q+2*m)] +
                  [(r+i,r+(i+1)%m) for r in (q,q+m) for i in range(m)])
        assert free(a,q)
        jacobian(a,"layers")
        assert all(min(len(a[i]),len(rev(a)[i]))==m for i in range(q,q+2*m))
    # PB's single deleted entry costs exactly k. With multiple arcs it can cost less.
    for k in range(2,9):
        a = circ(k+1,[1])
        assert 0 in ball(minus(a,graph(k+1,[(0,1)])),k)[1]
        assert 0 not in ball(minus(a,graph(k+1,[(0,1),(1,2)])),k)[1]
    # Wrong large-c pointwise limit on D21(1,4). Check saddle reduction.
    a = d21(1,4)
    e,u = game(a,0),lin((1,mat(a)),(-1,tr(mat(a))))
    assert mv(u,[1]*12)==[0]*12 and mv(e,[1]*12)==[-2,2,-2]*4
    assert [[sum(u[i][j::3]) for j in range(3)] for i in range(3)]==[[0,1,-1],[-1,0,1],[1,-1,0]]
    # Test the exact outgoing cost and incoming rebate at c=3/2.
    k,h = 2,9
    a = graph(3*h,[(3*z,3*z+1) for z in range(h)]+
              [(3*z+i,3*((z+t)%h)+j) for z in range(h) for t in (1,2)
               for i in range(3) for j in range(3) if (i,j)!=(0,1)])
    assert free(a,4)
    assert mv(game(a,3),[1]*len(a))==[-6,0,0]*h
    # Actual degree-one holes in 4 by 4 joins, with the deleted arc restored
    # in the ball by the internal successor. Check both transfer laws.
    for q in range(3,7):
        k,h = 2,2*q+1
        n = 12*h
        def links():
            for i in range(n):
                z,t = divmod(i,12)
                if t<4:
                    for r in range(4,8):
                        yield i,12*z+r
                for step in range(1,k+1):
                    for r in range(12):
                        if not (t<4 and r==8+t):
                            yield i,12*((z+step)%h)+r
        a = graph(n,links())
        block = blow(graph(3,[(0,1)]),[4,4,4])
        assert free(a,q)
        for c in (3,6):
            base = mv(game(block,c),[1]*12)
            shift = [-(c+2)*k]*4+[0]*4+[(c-2)*k]*4
            assert mv(game(a,c),[1]*n)==[x+y for x,y in zip(base,shift)]*h
        for f,b,d in coefficients(q-1):
            base = mv(stencil(block,q,f,b,d),[1]*12)
            shift = [-((q-1)*d+f)*k]*4+[0]*4+[(d-b)*k]*4
            assert mv(stencil(a,q,f,b,d),[1]*n)==[x+y for x,y in zip(base,shift)]*h
    print("coherence, W26, Jacobian obstruction, skew limit, cyclic transfers OK")


def subset_checks(a,q,rng):
    n = len(a)
    ed = arcs(a)
    pos = {v:i for i,v in enumerate(rng.sample(range(n),n))}
    subsets = [
        [(u,v) for u,v in ed if pos[u]>pos[v]],
        [(u,v) for u,v in ed if pos[u]<pos[v]],
        [(u,v) for u,v in ed if pos[u]<n//2<=pos[v]],
        [e for e in ed if rng.randrange(4)==0],
        [(u,v) for u,v in ed if v==ed[0][1]]]
    used = set()
    matching = []
    for i,j in ed:
        if i not in used and j not in used:
            matching.append((i,j))
            used.update((i,j))
    subsets.append(matching)
    for es in subsets:
        f = graph(n,es)
        b = minus(a,f)
        for k in range(2,q+1):
            h,g = ball(a,k),ball(b,k)
            assert all(t<=s for s,t in zip(h,g))
            # PB difference k F - (H-H')^T. Check the signed support law.
            delta = minus(h,g)
            pb = lin((k,mat(a)),(-1,tr(mat(h))))
            pb2 = lin((k,mat(b)),(-1,tr(mat(g))))
            assert all(pb[i][j]-pb2[i][j]==k*(j in f[i])-(i in delta[j])<=k*(j in f[i])
                       for i in range(n) for j in range(n))
            if k<q or len(es)==1:
                assert all(i not in delta[j] for i,j in es)
            if k==2:
                for s in [2,3]:
                    l = lin((1,game(a,s)),(-1,game(b,s)))
                    assert all(z<=(s+2)*(j in f[i]) for i,r in enumerate(l) for j,z in enumerate(r))
            if k<q:
                old, new = union(h,rev(h)),union(g,rev(g))
                assert all(t<=s for s,t in zip(old,new))
                assert lin((k+1,mat(a)),(-1,mat(old)))==stencil(a,k+1,1,1,1)
                assert lin((k+1,mat(b)),(-1,mat(new)))==stencil(b,k+1,1,1,1)
                center,center2 = centered(a,k+1),centered(b,k+1)
                assert all(center[i][j]-center2[i][j]<=2*(k+1)*(j in f[i])
                           for i in range(n) for j in range(n))
                for u,v,d in [(1,1,1)]+coefficients(k):
                    sc,sc2 = stencil(a,k+1,u,v,d),stencil(b,k+1,u,v,d)
                    assert all(sc[i][j]-sc2[i][j]<=(d*k+u)*(j in f[i])
                               for i in range(n) for j in range(n))


def optimal_sets(a):
    """Minimum feedback set by ordering DP and maximum vertex-disjoint matching."""
    n = len(a)
    @lru_cache(None)
    def order(t):
        if not t:
            return (0,())
        return min((c+len(a[i]&set(u)),u+(i,)) for i in t
                   for c,u in [order(tuple(j for j in t if i!=j))])

    @lru_cache(None)
    def matching(t):
        if not t:
            return ()
        i = t[0]
        return max([matching(t[1:])] + [((i,j) if j in a[i] else (j,i),) +
                    matching(tuple(z for z in t[1:] if z!=j)) for j in t[1:]
                    if j in a[i] or i in a[j]],key=len)
    c,p = order(tuple(range(n)))
    es = [(i,j) for i,j in arcs(a) if p.index(i)>p.index(j)]
    assert len(es)==c
    return es,p,list(matching(tuple(range(n))))


def inverse(m):
    n = len(m)
    a = [list(map(Q,r))+[Q(i==j) for j in range(n)] for i,r in enumerate(m)]
    for i in range(n):
        u = next(j for j in range(i,n) if a[j][i])
        a[i],a[u] = a[u],a[i]
        a[i] = [z/a[i][i] for z in a[i]]
        for j in range(n):
            if i!=j:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [r[n:] for r in a]


def deletion():
    a = A9
    h,ma = mat(ball(a,2)),mat(a)
    o,u = lin((2,ma),(-1,h)),lin((1,ma),(-1,tr(ma)))
    for s,v,y,certs in [
            (1,1,[2,0,1,0,1,0,0,2,0],
             [([114,0,0,0,0,0,33,0,112],[0,7,63,0,116,14,0,0,0]),
              ([10,4,0,0,0,0,4,0,0],[0,0,4,0,1,0,0,0,5])]),
            (3,2,[2,1,0,0,1,0,2,0,0],
             [([461,0,101,0,0,0,0,0,408],[0,6,16,0,254,0,56,0,0]),
              ([96,24,3,0,0,0,55,0,0],[0,0,28,0,36,0,0,0,35])])]:
        m = game(a,s)
        for z,(x,w) in zip([o,u],certs):
            minimum = min(2*i+j for i,j in zip(mv(z,x),mv(m,w)))
            assert minimum>0 and min(x+w)>=0
            if s==1 and z is o:
                assert minimum==2
        assert dual_ok(m,y) and not dual_ok(o,y) and not dual_ok(u,y)
        assert y[v]==0 and dual_ok(game([r-{v} for r in a],s),y)
        print("HR9 2c",s,"head",v,"2 yM",mv(tr(m),y))
    m = game(a,3)
    fas,p,matching = optimal_sets(a)
    cut = [(i,j) for i,j in arcs(a) if i in p[:4] and j not in p[:4]]
    assert free(minus(a,graph(9,fas)),9)
    assert p==(0,8,3,5,6,7,2,1,4) and fas==[(4,0)] and len(matching)==4
    for s,expect in [(2,Q(59,6)),(3,Q(15,2))]:
        weights = []
        for i,j in arcs(a):
            ml = game(minus(a,graph(9,[(i,j)])),s)
            weights.append(Q(2,game(a,s)[i][j]-ml[i][j]))
        assert sum(weights)==expect
    for name,es in [('FAS',fas),('forward',sorted(set(arcs(a))-set(fas))),
                    ('cut',cut),('matching',matching)]:
        f = graph(9,es)
        b = minus(a,f)
        l = lin((1,m),(-1,game(b,3)))
        assert max(x-5*y for r,t in zip(l,mat(f)) for x,y in zip(r,t))<=0
        values = (len(es),max(map(len,f)),max(map(len,rev(f))),max(map(sum,l)),max(map(sum,tr(l))))
        assert values=={"FAS":(1,1,1,3,1),"forward":(15,5,4,15,9),
                        "cut":(7,3,2,10,7),"matching":(4,1,1,4,5)}[name]
        print("HR9",name,es,"size, max out/in, signed row/column",values)
    # Exact inverse identities on an invertible control, no CE assumption.
    a = d21(1,4)
    m,ma,h = game(a,3),mat(a),mat(ball(a,2))
    o = lin((2,ma),(-1,h))
    t = lin((1,m),(-2,o))
    inv = inverse(m)
    y,z = exact_dual(o),exact_dual(tr(o))
    for b,k,r,w in [(o,t,inv,y),(tr(o),tr(t),tr(inv),z)]:
        assert dual_ok(b,w)
        assert mv(tr(mul(k,r)),w)==[x-2*v for x,v in zip(w,mv(tr(mul(b,r)),w))]
    # Construct R by principal deletions on a tight and a slack example.
    # On C5 every proper deletion has a sink. Its restored residual is explicit.
    a = circ(5,[1])
    m = game(a,3)
    ys = [[int(i==(v-1)%5) for i in range(5)] for v in range(5)]
    t = mul(ys,m)
    r = [[Q(i==j)-Q(z,4) for j,z in enumerate(row)] for i,row in enumerate(t)]
    assert all(t[i][i]==4 and min(r[i])>=0 and sum(r[i])==1 for i in range(5))
    assert dual_ok(m,[sum(z) for z in tr(ys)])
    # HR-T4 fails outside c>=1 on a deleted shortcut.
    a = graph(3,[(0,1),(1,2),(0,2)])
    assert game(a,1)[2][0]-game([{1},{2},set()],1)[2][0]==1
    print("deletion, OAI inverse identities and residual mixing OK")


def mix(a,s):
    n = len(a)
    m = game(a,s)
    restored,rows = [],[]
    for v in range(n):
        remain = [i for i in range(n) if i!=v]
        b = graph(n-1,((remain.index(i),remain.index(j)) for i,j in arcs(a) if i!=v and j!=v))
        y = exact_dual(game(b,s))
        assert y
        y.insert(v,0)
        row = mv(tr(m),y)
        assert max(row[:v]+row[v+1:])<=0
        if row[v]<=0:
            return v
        restored.append(row)
        rows.append(y)
    coeff = exact_dual(restored)
    assert coeff is not None and dual_ok(m,mv(tr(rows),coeff))
    return -1


def large_star(a,s):
    m = game(a,s)
    label = [i//3%12 for i in range(144)]
    z = [[sum(m[i][3*j] for i in range(144) if label[i]==t)
          for j in range(12)] for t in range(12)]
    # Exclude a whole orbit from row support, then check both matrices in full.
    t = 0 if s==1 else 1
    z[t] = [1+max(abs(x) for row in z for x in row)]*12
    y = exact_dual(z)
    assert y and y[t]==0
    w = [y[i] for i in label]
    v = 3*t
    assert dual_ok(m,w)
    b = [r-{v} if i!=v else set() for i,r in enumerate(a)]
    assert dual_ok(game(b,s),w)


def zoo():
    rng = Random(11263)
    for tag,a,q in ZOO:
        n = len(a)
        assert free(a,q)
        m,h,t,slack = measures(a)
        assert (m,h,t,slack)=={
            "HR9":(16,33,12,13),"Dom9":(36,60,16,4),"D28":(238,483,0,7),
            "D36":(306,621,0,9),"C5[3]":(45,90,0,0),"T5":(10,20,0,0),
            "T5sep":(10,19,4,3),"C7":(14,28,0,0),"4mono":(116,240,0,8),
            "144":(6444,12708,648,468),"D15":(60,150,0,30),"D31":(155,465,0,155)
        }[tag]
        if t==0:
            jacobian(a,"euler")
        labels = list(range(n))
        if tag in ('D28','D36'):
            labels = [i%4 for i in labels]
        elif tag=='4mono':
            labels = [i%5 for i in labels]
        elif tag=='144':
            labels = [i//3%12 for i in labels]
        elif tag in ('C5[3]','C7','T5','D15','D31'):
            labels = [0]*n
        weights = [[1]*n]+[[rng.randrange(1,100) for _ in range(n)] for _ in range(12)]
        for w in weights:
            assert measures(a,w)[-1]>=0
            peel(a,w)
            peel(a,w,center=sum(w)//10)
            if q>=3:
                prefix_check(a,q,w)
        for s in (1,2,3,6):
            matrix = game(a,s)
            quotient_dual(matrix,labels)
            for w in weights:
                clipped(matrix,w,s)
        for k in range(2,q+1):
            quotient_dual(lin((k,mat(a)),(-1,tr(mat(ball(a,k))))),labels)
        for j in range(3,q+1):
            l = j-1
            m2 = centered(a,j)
            if j==3:
                assert m2==game(a,3)
            if j==4:
                assert m2==lin((2,game(a,2)))
            quotient_dual(m2,labels)
            for f,b,d in [(1,1,1)]+coefficients(l):
                matrix = stencil(a,j,f,b,d)
                quotient_dual(matrix,labels)
                for w in weights:
                    pos,neg = clipped(matrix,w,0)
                    assert (d-b)*pos <= (l*d+f)*neg
        for s in (1,2,3):
            if n<50:
                assert (mix(a,s)==-1)==(tag in ("T5","C7"))
            else:
                large_star(a,s)
        subset_checks(a,q,rng)
        print("zoo",tag,n,"m,H2,L1,slack",m,h,t,slack,flush=True)


def raised_games():
    counter = 0
    for q in range(3,13):
        l = q-1
        for k in (1,2,3,6):
            h = q*k+1
            a = d21(k,h)
            assert free(a,q)
            if q==3:
                assert centered(a,q)==game(a,3)
            else:
                # Aggregate the orbit rows without constructing q full dense games.
                H = [None]+[ball(a,i) for i in range(1,q)]
                def counts(o):
                    return [sum(j%3==u for j in o) for u in range(3)]
                for i in range(2,q-1):
                    back = {j for j,o in enumerate(H[q-i]) if 2 in o}
                    row = [q*x-y-z for x,y,z in zip(counts(a[2]),counts(H[i][2]),counts(back))]
                    assert row==[-1,-1,0]
                assert dual_ok(centered(a,q),[0,0,1]*h)
            for r in range(2,q+1):
                m = mat(ball(a,r))
                v = [1,k,1]*h
                assert sum(x*y for x,y in zip(v,mv(lin((r,mat(a)),(-1,m)),v)))==h*((r-2)*k-1)
            for f,b,d in [(1,1,2),(1,1,1),(0,1,1)]+coefficients(l):
                # Work with orbit rows. Uniform lifting on the transitive layer index.
                m = stencil(a,q,f,b,d)
                o = [[sum(row[i::3]) for i in range(3)] for row in m[:3]]
                expected = [[0,l*d,-l*k*d-f*(k+1)],[-d,0,l*d],[k*d-b*(k+1),-d,0]]
                assert o==expected
                bad = (l*l*(d-b)-l*d-f)*k > l*l*b+f
                assert (exact_dual(o) is None)==bad
                if bad:
                    assert (f,b,d)==(1,1,2)
                    # Strict positive rational primal, independent of dictionary.
                    lo = Q(l*k*d+f*(k+1),l*l*d)
                    hi = Q(k*d-b*(k+1),d)
                    mid = (lo+hi)/2
                    end = (Q(1,l)+mid*l*d/(l*k*d+f*(k+1)))/2
                    assert min(mv(o,[1,mid,end]))>0
                    counter += 1
                else:
                    assert dual_ok(o,exact_dual(o))
            if q==5 and k==3:
                assert sum(x*y for x,y in zip(v,mv(lin((5,mat(a)),(-1,mat(ball(a,2))),
                                                          (-1,mat(ball(a,3)))),v)))==h
    assert counter==24
    print("D21 40 instances, five stencils each, average strict violations",counter)


def composition():
    for q,m in [(4,2),(6,2),(6,3),(8,2),(8,4),(9,3),(12,2),(12,3),(12,4),(12,6)]:
        t,h = q//m,q+1
        if m==2:
            r = 3
            e = [(0,4),(1,0),(1,3),(1,5),(2,0),(2,3),(2,5)]
        else:
            r = m
            e = [(0,m+1),(m-1,m),(m-1,2*m-1)]+[(i,0) for i in range(1,m)]
            e += [(i,m+i+1) for i in range(1,m-1)]
        a = graph(h*r,((z*r+i,(z*r+j)%(h*r)) for z in range(h) for i,j in e))
        b = ball(a,m)
        assert free(a,q) and free(b,t) and ball(b,t)==ball(a,q)
        L = lin((m,mat(a)),(-1,mat(b)))
        K = [[t*int(j in row)+int(i==j)-1 for j in range(h*r)] for i,row in enumerate(b)]
        orig = [[q*int(j in row)+int(i==j)-1 for j in range(h*r)] for i,row in enumerate(a)]
        assert lin((1,K),(t,L))==orig
        y0 = [1]+[0]*(r-1)
        y1 = [0,1]+[0]*(r-2)
        assert dual_ok(K,y0*h)
        for i in range(1,t):
            P = split(b,t,i)
            G = split(a,q,i*m)
            assert all(z>=v for row,low in zip(P,K) for z,v in zip(row,low))
            assert lin((1,P),(t,L))==G
            assert dual_ok(P,y0*h) and dual_ok(G,y0*h)
        assert dual_ok(centered(a,q),y0*h)
        assert dual_ok(L,([1,1,0] if m==2 else [int(i==m-2) for i in range(m)])*h)
        assert mv(K,y0*h)==([0]+[t-1]*(r-1))*h
        assert min((m+1)*x+y for x,y in zip(mv(K,y0*h),mv(L,y1*h)))>0
        assert mv(L,y1*h)[0]==1
        quotient_dual(orig,[i%r for i in range(h*r)])
    print("common-dual obstruction on 10 composite factorizations OK")


def polygon_barrier():
    for r in [3,5,11]:
        m = (r-1)**2
        a = graph(2*r,[(i,i+r) for i in range(r)] +
                  [(i+r,j) for i in range(r) for j in range(r) if i!=j])
        assert free(a,3)
        p = [1]*r+[m]*r
        d,l = mv(mat(a),p),mv(tr(mat(a)),p)
        g = [sum(p)-x-y-z for x,y,z in zip(p,d,l)]
        assert list(zip(d,l,g))==[(m,(r-1)*m,r-1)]*r+[(r-1,1,(r-1)*m)]*r
        assert all(2*x>3*min(y,z) for x,y,z in zip(d,l,g))
        assert max(Q(y*z,x*x) for x,y,z in zip(d,l,g))==r-1
    a = circ(4,[1])
    assert all(13*len(r)>6*(len(r)+1) for r in a)
    # On a long directed cycle, underpricing both one-way gaps fails.
    for q in range(3,13):
        a = circ(2*q+1,[1])
        assert min(mv(stencil(a,q,2,2,5),[1]*len(a)))==q-2
    print("fixed slopes, tight diagonal, one-way lower bound OK")


def abel_tree(n, steps, q, a=3, b=2):
    """Exact L02 proof by three lower bounds on the weighted geometric mean.

    A strict counterexample can be scaled so that all p_i >= 1 and one
    integer linear form per vertex is >= 1. Rotate a maximum to p_0.
    The simplex dictionaries below store basic variables in the form
        (constant + coefficients * nonbasic variables) / h.
    Every variable is nonnegative. Every internal node exhausts three
    possibilities, and every leaf exhibits an impossible dictionary row.
    """
    from math import gcd
    assert a > b > 0 and q >= 3
    S = set(steps)
    # Every nontrivial module can be translated to contain 0 and some i.
    def typ(u,v):
        return int((v-u)%n in S)-int((u-v)%n in S)
    for i in range(1,n):
        B = {0,i}
        while len(B)<n:
            distinguishers = {z for z in range(n) if z not in B and
                              any(typ(z,u)!=typ(z,0) for u in B)}
            assert distinguishers
            B.update(distinguishers)
    reached = {0}
    for _ in range(q):
        reached = {(v + s) % n for v in reached for s in S}
        assert 0 not in reached
    assert n > q * len(S) + 1
    assert all({(t-s) % n for s in S} != S for t in range(n))
    m = q - 2
    D = a**(2*m+2) - b**(2*m+2)
    X = (a*a - b*b) * (a*b)**m
    Y = (a**(2*m) - b**(2*m)) * (a*b)
    # The central chord on x = l/(g/m) joins x=(a/b)^{+-(m+1)}.
    for u, v in ((a,b), (b,a)):
        assert X*u**(m+1) + Y*v**(m+1) == D*u*v**m
    coeffs = [(b**m,a**m,0), (m*b,0,a), (m*D,m*X,Y)]
    coeffs = [tuple(x // gcd(*t) for x in t) for t in coeffs]
    forms = []
    for i in range(n):
        out = [int((j-i) % n in S) for j in range(n)]
        inc = [int((i-j) % n in S) for j in range(n)]
        gap = [int(i != j) - out[j] - inc[j] for j in range(n)]
        forms.append([[c*u - x*v - y*w for u,v,w in zip(out,inc,gap)]
                      for c,x,y in coeffs])
    nodes = leaves = pivots = depth = 0

    def visit(basic, free, rows, h, used):
        nonlocal nodes, leaves, pivots, depth
        nodes += 1
        depth = max(depth, len(used))
        attempts = 0
        while True:
            i = min((j for j,r in enumerate(rows) if r[-1] < 0),
                    key=basic.__getitem__ if attempts > 35 else lambda j: rows[j][-1], default=None)
            if i is None:
                break
            r = rows[i]
            k = min((j for j,x in enumerate(r[:-1]) if x > 0),
                    key=free.__getitem__ if attempts > 35 else lambda j: -r[j], default=None)
            if k is None:
                assert h > 0 and r[-1] < 0 and max(r[:-1]) <= 0
                leaves += 1
                return
            # Solve row i for free[k] and substitute, checking exact division.
            pivots += 1
            attempts += 1
            z = r[k]
            changed = []
            for j, s in enumerate(rows):
                if j == i:
                    new = [-x for x in r]
                    new[k] = h
                else:
                    f = s[k]
                    num = [z*x - f*y for x,y in zip(s,r)]
                    new = [x // h for x in num]
                    assert all(x == h*y for x,y in zip(num,new))
                    new[k] = f
                changed.append(new)
            rows, h = changed, z
            basic[i], free[k] = free[k], basic[i]
        # Recover dictionary rows for x_j = p_j - 1. Take free variables zero.
        P = [[0]*(n+1) for _ in range(n)]
        for j,v in enumerate(free):
            if v < n:
                P[v][j] = h
        for j,v in enumerate(basic):
            if v < n:
                P[v] = rows[j]
        p = [r[-1] + h for r in P]
        assert p[0] == max(p) and min(p) >= h > 0

        def score(i):
            return max(sum(x*y for x,y in zip(r,p)) * (m*D*b**m // t[0])
                       for r,t in zip(forms[i],coeffs))
        i = min(range(n), key=score)
        assert score(i) <= 0 and i not in used
        for r in forms[i]:
            # Introduce the new nonnegative slack r*p - 1.
            s = [sum(x*y for x,y in zip(r,col)) for col in zip(*P)]
            s[-1] += h*(sum(r)-1)
            visit(basic+[len(basic)+n], free[:], rows+[s], h, used | {i})

    rows = [[int(j == 0) - int(j == i) for j in range(n)] + [0]
            for i in range(1,n)]
    visit(list(range(n,2*n-1)), list(range(n)), rows, 1, set())
    assert 3*leaves == 2*nodes+1
    return nodes, leaves, pivots, depth


def abel_checks():
    expected = iter([(484,323,892,8),(1306,871,3432,10),(1819,1213,6558,11),
                     (1024,683,2567,10),(5737,3825,18229,15)])
    for n, S, q in [(11,(1,2,4),3), (15,(1,2,4,8),3),
                    (19,(3,4,5,6,18),3), (15,(1,2,4),4), (19,(1,2,4),5)]:
        stats = abel_tree(n,S,q)
        assert stats == next(expected)
        print("L02 tree", n, S, q, stats, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This checker requires assertions enabled")
    finite_checks()
    lifts()
    deletion()
    zoo()
    raised_games()
    composition()
    polygon_barrier()
    abel_checks()
    print("ALL CHECKS PASSED")
