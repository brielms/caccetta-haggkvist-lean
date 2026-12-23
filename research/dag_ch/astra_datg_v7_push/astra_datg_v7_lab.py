#!/usr/bin/env python3
"""DATG v7. Exact rational checks, no external inputs or solver dependencies.

Run with assertions enabled. The report supplies the universal arguments.
"""

def transport_certificate():
    from fractions import Fraction as F
    from math import isqrt
    a,A=F('.3424699'),F('.342702')
    b,B=1-A,1-a
    p=F('.000907')
    m,k,L,C,H=F('.348'),16,F('-1.097'),F('17.5'),F('.1322')
    assert 3*a < F('1.02741') == 3*F('.34247')
    assert F('.342701893')-F('.34247') == F('.000231893')
    assert F('.023880349')-F('.023') == F('.000880349')
    assert F('.34247') - F(1,3) > F('.009')
    poly = lambda x: 2-8*x+7*x*x-2*x**3
    assert poly(F('.342')) > F('.00274') and poly(A) < 0
    assert (1+B**2)*(1-2*a)-2*B*a < p
    f=a-B*(1-2*a)
    assert 1/(2*b*(1+b)) < F('.46') and A<b*b and A<m
    assert L*f+C*p+H < -F('.0003607')
    assert L+25*B*B <= C*b and b*L+25*B**3 <= C*(1+b*b)
    assert L+C*F('.08')>0 and H>m*m
    def quad(l,q,v,V):
        if q<0 and -2*q*v<l<-2*q*V:
            return l*l/(-4*q)
        return max((l+q*v)*v,(l+q*V)*V)
    # Each box bounds the normalized incoming mass by B^3+q*s.
    # In each of the two branches the average of h on S is >= r+t*s.
    boxes=0
    stack=[(F(0),F('.08'),F(0),A,0)]
    while stack:
        z,Z,v,V,depth=stack.pop()
        t,T=a-Z,A-z
        M=F('.46')*p+F('1.92')*Z
        R=M/t
        u=t/B
        r=u*u+2*M
        K=F(isqrt((r.numerator*10**18)//r.denominator)+1,10**9)-u
        assert u*K+K*K/2>=M
        ok=1-T-R>0 and B+T/(1-T-R)<=b/T and k>T/b+K
        if ok:
            Q=-(1+b)*z+M+B*R
            q=(1+b)*min(0,Q-b*b)
            y=max(0,1-k*Z)
            mid=(v+V)/2
            for r,t0 in [(m,-(T+R)),(m-A,max(0,k*(t-K)))]:
                den=B**3+q*mid
                w=min(5,max(0,(r+t0*mid)/den)) if den>0 else 5
                l=-2*m*y-L-C*z+w*w*B**3-2*w*r
                j=y*y+w*w*q-2*w*t0
                if m*m+quad(l,j,v,V)>H:
                    ok=False
                    break
        if ok:
            boxes+=1
            continue
        assert depth < 32, (z, Z, v, V)
        if (Z-z)*10> (V-v)**2:
            d=(z+Z)/2
            stack.extend([(z,d,v,V,depth+1),(d,Z,v,V,depth+1)])
        else:
            d=(v+V)/2
            stack.extend([(z,Z,v,d,depth+1),(z,Z,d,V,depth+1)])
    assert boxes == 222
    print('transport:',boxes,'rational boxes, final bound',L*f+C*p+H)


def transport_barrier():
    from fractions import Fraction as F
    a = F('.34218')
    b = 1-a
    p = (1+b*b)*(1-2*a)-2*b*a
    f = a-b*(1-2*a)
    s = (F('.219'), F('.018'))
    l = (f-s[1])/(s[0]-s[1])
    mass = (l, 1-l)
    z1 = F('.0152')
    z = (z1, (p-l*s[0]*z1)/(mass[1]*s[1]))
    rho = (F('.391'), F(1))
    kappa = (F('.0572'), F('.0549'))
    y = tuple(s[i]*(b+z[i]) for i in range(2))
    def average(v):
        return sum(m*x for m,x in zip(mass,v,strict=True))
    def row(i,v):
        return rho[i]*v[0]+(1-rho[i])*v[1]
    select = [(s[i]*rho[i], s[i]*(1-rho[i])) for i in range(2)]
    ff = [average([r[j] for r in select])/mass[j] for j in range(2)]
    q = [(v+b*b)/(1+b) for v in ff]
    g = [b-v for v in q]
    hh = [b*b-v for v in q]
    assert 0<l<1 and average(s)==f and average(q)==a
    assert average(y)==average(hh)==p+b*f
    assert all(0<=ff[j]<=q[j] and ff[j]==q[j]-b*g[j] and
               0<hh[j]==g[j]-b*a for j in range(2))
    for i in range(2):
        for j in range(2):
            cover=y[i]*mass[j]*hh[j]/average(y)
            assert 0<=select[i][j]+cover<=mass[j]
        t,A,K=s[i],a-z[i],kappa[i]
        assert 0<z[i]<F('.08') and 0<K<A
        missing=A*K/b+K*K/2
        assert missing<z[i]+(p+2*z[i])/(2*b*(1+b))
        assert t*K/b < a-A*t
        # Incoming bound before the final estimates on returning columns.
        Q=-(1+b)*z[i]+missing+K+K*K/(2*b)
        assert Q<b*b and row(i,q)<b*b+(Q-b*b)*t
        U=t*(A+K/b)
        assert 0<U<a
        for k,cap in [(0,a),((a-U)/(t*(A-K)),U)]:
            assert row(i,[s[j]*max(0,1-k*z[j]) for j in range(2)])<cap
    print("Projected two-type transport barrier at",a)


def verify_goal2():
    """Rational coefficient checks for the minimal-counterexample moment argument."""
    from fractions import Fraction as Q
    m, M = Q(".0115"), Q(".0119405")
    L, L1 = (1+m)/3, (1+M)/3
    g, G = Q(2,3)+m/(1+m), Q(2,3)+M/(1+M)
    D0 = ((1-g)**2*(1-m)-4*(1+g+g*g)*m)/3
    k = (1-G)**2/3
    b = L-G*(1-m-2*L)-(1-g)*D0/(3*k)
    assert b > 0 and D0 > 0
    s = Q(2,3)
    K = 2*(1+s+s*s)
    assert (1+s*s-K/3)/(K-2) == Q(1,60)
    assert K/(K-2) == Q(19,10) and 2/(K-2) == Q(9,10)
    assert s+Q(2,60)/s == Q(43,60)
    assert 1+2*Q(19,10)/s == Q(67,10) < 7
    assert s-Q(43,420) == Q(79,140)
    # The coefficient in the induced estimate of incoming mass.
    J = Q(".374")
    for i in range(4675):
        z, Z = Q(i,100000), Q(i+1,100000)
        A = Q(1,3)-z
        N = Q(1,60)+Q(19,10)*Z
        r = N/(Q(1,3)-Z)
        assert 1-A-r > 0
        assert (-Q(4,9)-5*z/3+5*N/3+2*r/3+A*N/(1-A-r)) <= -J+8*z
    assert 8*Q(4675,100000) == J
    tau, u, v, theta = map(Q, (".2194", ".08", ".7005", ".578"))
    lam = 1+2*m
    c = J*(1+g)
    r0 = 1-5*lam/9-2*g*lam/9-(1-G)*m/3-c*(2*tau-tau*tau/L)
    B = 3*c*tau*tau/m
    C = Q("4.6")
    assert C > 8*(1+G)*L1 and C*g > 1 and r0 > 0
    n = 1-Q(43,120)-7*(G-s)/2
    w = Q(7,2)/b
    base = v*v+(u*u-v*v)*b/L1+theta*(r0/b-1)+1/(16*theta)-n
    costs = (
        (1-v)**2/(m*k),
        (u*u-v*v)*3/M + theta*B/b**2 + w,
        ((1-u)**2-(1-v)**2)*3/m + w,
        theta*C/b**2 + w,
    )
    assert max(costs) > 0 and base + D0*max(costs) < -Q(".001")
    print("Goal 2: rational cardinality and variance bounds exclude delta >= 0.023")


def verify_prime():
    # Base adjacency and cyclic losses in the report's order.
    O = [[1,2,3,4],
         [2,5,6,7],
         [3,5,6,7],
         [4,5,6,7],
         [1,5,6,7],
         [13,14,20,21],
         [10,12,21,22],
         [10,12,13,15],
         [16,18,19,20],
         [2,14,15,19],
         [0,8,11,17],
         [3,8,17,19],
         [8,14,18,22],
         [10,12,18,21],
         [8,11,16,20],
         [0,10,16,19],
         [2,4,17,21],
         [1,9,12,20],
         [4,9,16,22],
         [0,1,3,13],
         [0,13,15,18],
         [9,11,17,22],
         [9,11,14,15]]
    from fractions import Fraction as Q
    from itertools import combinations
    L = ['8834','0788','7880','5288','8708','7088','2885','8825',
         '8078','8861','0878','6818','0887','7088','8681','0788',
         '8870','0887','7808','0887','1868','8384','0887']
    m, n = 69, len(O)
    N = m*n
    V = set(range(n))
    assert n == len(L) == 23 and N == 1587
    I = [{j for j in V if i in O[j]} for i in V]
    G = [V - set(O[i]) - I[i] - {i} for i in V]
    W = [[0]*n for _ in range(n)]
    for i in V:
        assert len(O[i]) == len(set(O[i])) == len(I[i]) == len(L[i]) == 4
        assert not set(O[i]) & (I[i] | {i})
        assert all(not set(O[j]) & I[i] for j in O[i])
        assert len(G[i]) == 14
        for j, d in zip(O[i], map(int, L[i])):
            assert 0 <= d <= 8
            W[i][j] = m-d
        assert sum(W[i]) == 253
        for r in range(1, 5):
            assert (r+1)*(m-8) > r*m
            for T in combinations(I[i], r):
                assert len(G[i] & set.union(*(I[j] for j in T))) > r
            if i == 8:
                for T in combinations(O[i], r):
                    assert len(G[i] & set.union(*(set(O[j]) for j in T))) > r
    assert [sum(row) for row in zip(*W)] == [275] + [252]*22
    assert set.union(*(set(O[i]) for i in O[0])) == set(range(1, 8))
    assert 253 - (3*m+23) == 23 and 23-22 == 1
    assert 1+3*253-N == -827
    for root in V:
        seen = {root}
        for _ in V:
            seen |= set().union(*(O[i] for i in seen))
        assert seen == V
    # Close base pairs under all vertices distinguishing any two members.
    for i, j in combinations(V, 2):
        T = {i, j}
        while T != V:
            R = {k for k in V-T if len({(h in O[k])-(h in I[k]) for h in T}) > 1}
            assert R
            T |= R
    assert m-8 > 8
    out = [set() for _ in range(N)]
    inc = [set() for _ in range(N)]
    for i in V:
        for j in O[i]:
            for a in range(m):
                for offset in range(m-W[i][j], m):
                    u, v = m*i+a, m*j+(a+offset) % m
                    out[u].add(v)
                    inc[v].add(u)
    for i in V:
        k = m*i
        two = set.union(*(out[j] for j in out[k]))
        assert len(out[k]) == 253 and len(inc[k]) == (275 if i == 0 else 252)
        assert not (two & inc[k]) and not (out[k] & inc[k]) and k not in out[k]
        assert k+1 not in two and k+1 not in out[k] | inc[k]
        assert all(not (out[k] <= out[j] or inc[k] <= inc[j] or inc[j] <= inc[k])
                   for j in range(N) if j != k)
    # Solve the transposed equalizer in block masses at time one.
    R = [[Q(3*W[j][i]+int(i == j)) for j in range(n)]+[Q(760, n)] for i in range(n)]
    for k in range(n):
        h = next(i for i in range(k, n) if R[i][k])
        R[h], R[k] = R[k], R[h]
        R[k] = [z/R[k][k] for z in R[k]]
        for i in range(n):
            if i != k:
                R[i] = [v-R[i][k]*z for v,z in zip(R[i], R[k])]
    p = [row[-1] for row in R]
    assert min(p) > 0 and sum(p) == 1
    assert all(p[i]+3*sum(p[j]*W[j][i] for j in I[i]) == Q(760, n) for i in V)
    rise = (1-n*p[0])/N
    assert Q('.0000606126') < rise < Q('.0000606127')
    print("Prime lift", N, "Phi =", Q(1, N), "delta =", Q(-827, N), "slope =", rise)

    # Interior time. Solve and then directly check both equalizers on labels.
    t = Q(999, 1000)
    mat = [[int(i == j)+(2+t)*W[i][j]+(1-t)*W[j][i] for j in range(n)]
           for i in range(n)]

    def normalized(matrix):
        rows = [list(row)+[Q(1)] for row in matrix]
        for k in range(n):
            h = next(i for i in range(k, n) if rows[i][k])
            rows[h], rows[k] = rows[k], rows[h]
            rows[k] = [z/rows[k][k] for z in rows[k]]
            for i in range(k+1, n):
                rows[i] = [v-rows[i][k]*z for v,z in zip(rows[i], rows[k])]
        w = [Q(0)]*n
        for i in reversed(range(n)):
            w[i] = rows[i][-1]-sum(rows[i][j]*w[j] for j in range(i+1, n))
        scale = sum(w)
        law = [v/scale for v in w]
        assert min(law) > 0 and sum(law) == 1
        assert all(sum(v*a for v,a in zip(law,row)) == 1/scale for row in matrix)
        return law, 1/(m*scale)

    x, value = normalized(mat)
    p, dual = normalized(list(zip(*mat)))
    assert value == dual < 1
    assert all((r+1)*61*min(x) > r*m*max(x) for r in range(1, 5))
    u = [sum((W[i][j]-W[j][i])*x[j] for j in V)/m for i in range(n)]
    score = min(t*min(u[1:]), (sum((2*W[0][j]-m)*x[j] for j in O[0])-m*sum(x[5:8]))/m+t*u[0])
    rise = sum(v*w for v,w in zip(p, u))
    assert score > Q('.00058') and rise > Q('.000056')
    print("Interior prime lift at t = 999/1000 has Phi > 0.00058 and slope > 0.000056")


def verify_coffee():
    """Exact Hall, structural, equalizer and pure row checks for the coffee-drop section."""
    from fractions import Fraction as R

    def stars(O):
        V = set(range(len(O)))
        I = [{i for i in V if j in O[i]} for j in V]
        G = [V - O[i] - I[i] - {i} for i in V]
        return I, G

    def family_check(O, X, P, t, delta, rise, phi, connected):
        I, G = stars(O)
        V = set(range(len(O)))
        x = [R(y) / sum(X) for y in X]
        p = [R(y) / sum(P) for y in P]
        assert min(x + p) > 0
        mass = lambda w, T: sum((w[j] for j in T), R(0))
        two = [set().union(*(O[j] for j in S)) for S in O]
        for i in V:
            assert not (O[i] & (I[i] | {i})) and not (two[i] & I[i])
            assert G[i] <= two[i]
            assert all(two[j] & I[i] for j in O[i])
            assert x[i] + (2+t)*mass(x, O[i]) + (1-t)*mass(x, I[i]) == 1+delta
            assert p[i] + (2+t)*mass(p, I[i]) + (1-t)*mass(p, O[i]) == 1+delta
            for H in (O, I):
                # All nonempty Hall cuts have nonnegative expansion.
                cuts = [(R(0), set())]
                for j in H[i]:
                    new = [(u+x[j], W | (H[j] & G[i])) for u, W in cuts]
                    assert all(u <= mass(x, W) for u, W in new)
                    cuts.extend(new)
            for j in range(i):
                S = {i, j}
                while S != V:
                    T = {h for h in V-S if (0 < len(S & O[h]) < len(S)
                                           or 0 < len(S & I[h]) < len(S))}
                    assert T
                    S |= T
                if connected:
                    assert (I[i]-I[j]) and (I[j]-I[i]) and (O[i]-O[j]) and (O[j]-O[i])
        reached = {0}
        for _ in V:
            reached |= set().union(*(G[j] for j in reached))
        assert (reached == V) == connected
        u = [mass(x, O[i])-mass(x, I[i]) for i in range(len(O))]
        assert sum(a*b for a, b in zip(p, u)) == rise > 0
        assert delta < t*min(u) == phi <= 0

    for m in (2, 4, 6):
        O = [{(i+j) % (4*m) for j in range(1, 2*m, 2)} for i in range(4*m)]
        O.append(set(range(3, 4*m, 4)))
        for i in range(1, 4*m, 4):
            O[i].add(4*m)
        for t in (R(0), R(1, 3), R(1)):
            K, c = 1+2*t, R(3, 2*(3*m-1))
            L = 1 + m*K*K/2
            b, d = L+c-K/2, L+c+K/2
            Z = 4*m*L + 2*m*c + 1
            assert (m-1)*L-m*(c+K/2) >= (2*m-1)*b-m*L-1 >= R(2, 5)
            delta = -((m-1)*L+1-m*c)/Z
            family_check(O, [L, b, L, d]*m+[1], [L, d, L, b]*m+[1], t,
                         delta, 2*m*K/Z**2, -t/Z, False)
            if m == 2 and t == 1:
                assert (delta, -t/Z) == (R(-52, 411), R(-5, 411))

    # End13 from the earlier directed coffee-drop suite, 0-based output masks.
    rows = (2058, 276, 552, 5200, 160, 321, 4738, 1029, 6792, 5137, 2082, 84, 1168)
    O = [{j for j in range(13) if r >> j & 1} for r in rows]
    X = (1583986, 1687099, 1168789, 1549000, 1626649, 1829488, 1163989,
         1685389, 699289, 289009, 742522, 292999, 7600)
    P = (349969, 658444, 629851, 484330, 126250, 905296, 488416,
         684037, 633715, 68989, 717112, 222547, 298585)
    family_check(O, X, P, R(1), R(-134658, 895363), R(598717435203, 89787588998128),
                 R(-155415, 7162904), True)

    # Pure-row certificate for both twisted C7 examples from v6.
    for sizes, pairs, k in [([8, 8, 8, 8, 1, 1, 1], (0, 2), 32),
                            ([1, 1, 12, 12, 1, 1, 1], (2,), 26)]:
        labels = [i for i, d in enumerate(sizes) for _ in range(d)]
        O = [{j for j, b in enumerate(labels) if (b-a) % 7 in (1, 2)} for a in labels]
        for a in pairs:
            for i in range(sizes[a]):
                v, w = labels.index(a)+i, labels.index(a+1)+i
                O[v].remove(w)
                O[w].add(v)
        I, G = stars(O)
        assert all(not (I[i] & O[j]) for i in range(len(O)) for j in O[i])
        for s, a in enumerate(labels):
            if a == 2:
                assert s in I[k] and G[k] <= I[s]
                assert all(I[j] & G[s] == I[j] & O[k] for j in G[k])
    print("Coffee drop: two pure-row certificates, rising family and End13 checked.")


def verify_l01_identities():
    """The geometric-series and inverse identities, in ascending powers of S."""
    def mul(a, b):
        return [sum(a[i]*b[k-i] for i in range(len(a)) if 0 <= k-i < len(b))
                for k in range(len(a)+len(b)-1)]
    assert mul([1, -2, 1], [1, 2]) == [1, 0, -3, 2]
    coeffs = zip(mul([1, -1], [1, 2]), [1, 2, 0], [1, -1, 0])
    assert [-a + 2*b + c for a, b, c in coeffs] == [2, 2, 2]


def verify_twin_examples():
    """Independent full inversions, including the 40-label outer graph."""
    from fractions import Fraction as Q
    for r in (1, 2, 13):
        K = 3*r+1
        labels = [0]+list(range(K))
        n, V = len(labels), range(len(labels))
        C = [[1-int(i == j)-3*int(1 <= (labels[j]-labels[i]) % K <= r)
              for j in V] for i in V]
        rows = [[Q(v) for v in C[i]]+[Q(i == j) for j in V] for i in V]
        for i in V:
            j = next(j for j in range(i, n) if rows[j][i])
            rows[i], rows[j] = rows[j], rows[i]
            rows[i] = [v/rows[i][i] for v in rows[i]]
            for j in V:
                if i != j and rows[j][i]:
                    rows[j] = [v-rows[j][i]*w for v, w in zip(rows[j], rows[i])]
        N = [row[n:] for row in rows]
        assert all(sum(C[i][k]*N[k][j] for k in V) == int(i == j) for i in V for j in V)
        assert N[0][0] == N[1][1] == 0 and all(N[i][j] > 0 for i in V for j in V if i != j or i > 1)
        Z = sum(map(sum, N))
        delta = -1/Z
        assert 1+n*delta > 0 and delta < 0
        a, b = [v/K for v in N[0]], [row[1]/K for row in N]
        assert sum(a) == sum(b) == 1
        assert sum((v-w)**2 for v,w in zip(a,b))/6 == Q(1, 3*K*K)
        for law in (a, b):
            assert all(sum(law[j] for j in V if labels[j] == i) == Q(1,K) for i in range(K))
        assert all(r < s+r <= 2*r for s in range(1, r+1))
        if r == 2:
            assert delta == Q(-43, 4256)
    print("Full interval twin couplings and unsigned corner certificates passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification")
    transport_certificate()
    transport_barrier()
    verify_goal2()
    verify_prime()
    verify_coffee()
    verify_l01_identities()
    verify_twin_examples()
    print("All DATG v7 certificates passed.")
