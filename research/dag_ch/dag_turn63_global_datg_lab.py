"""Turn 63. Exact certificates only. Run with the requested Python -B."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
import sympy as sp

half = F(1, 2)


def mat(n, fn):
    return [[fn(i, j) for j in range(n)] for i in range(n)]


def mean(x, a):
    return sum(x[i]*a[i] for i in range(len(x)))


def raw(C, x):
    n = len(x)
    M = sp.Matrix(C)*sp.diag(*x)
    return F(2*sp.trace(M**3))


def parameters(C, x):
    n = len(x)
    assert sum(x) == 1 and min(x) > 0
    assert min(min(row) for row in C) >= 0
    W = mat(n, lambda i, j: C[i][j]+C[j][i])
    U = mat(n, lambda i, j: C[i][j]-C[j][i])
    G = mat(n, lambda i, j: 1-W[i][j])
    assert min(min(row) for row in G) >= 0
    a = mean(x, C[0])
    assert all(mean(x, row) == a for row in C)
    return a, G, W, U


def inside(G, W, U, x, A):
    p = sum(x[i] for i in A)
    y = {i: x[i]/p for i in A}
    d = {i: sum(y[j]*G[i][j] for j in A) for i in A}
    r = {i: sum(y[j]*U[i][j] for j in A) for i in A}
    g = sum(y[i]*d[i] for i in A)
    var = sum(y[i]*(d[i]-g)**2 for i in A)
    Z = wedge = 0
    for l, i, j in product(A, repeat=3):
        t = y[l]*y[i]*y[j]*G[i][j]
        Z += t*G[l][i]*G[l][j]
        wedge += t*(W[l][i]*W[l][j]+U[l][i]*U[l][j])
    return p, y, d, r, g, var, Z, F(3, 4)*wedge-Z


def triangle(C, i, j, k):
    return C[i][j]*C[j][k]*C[k][i]+C[i][k]*C[k][j]*C[j][i]


def local_identities():
    # Nonuniform, unequal column scores, nonconstant exterior incidences.
    x = [F(i, 21) for i in range(1, 7)]
    V = list(range(6))
    def rate(i, j):
        perturb = int(j == (i+1) % 6)-int(j == (i+3) % 6)
        return F(7, 20)+F(i+1, 1400)*perturb/x[j]
    C = mat(6, rate)
    a, G, W, U = parameters(C, x)
    h = 3*a-1
    _, _, d, r, g, var, Z, J = inside(G, W, U, x, V)
    assert var > 0 and all(r[i] == d[i]-g for i in V)
    obj = raw(C, x)
    assert obj == h*h+F(3, 2)*var+J
    diag = 2*sum(x[i]**3*C[i][i]**3 for i in V)
    boxes = 6*sum(x[i]*x[j]*(x[i]*C[i][i]+x[j]*C[j][j])*C[i][j]*C[j][i]
                  for i, j in combinations(V, 2))
    triples = 6*sum(x[i]*x[j]*x[k]*triangle(C, i, j, k)
                    for i, j, k in combinations(V, 3))
    assert obj == diag+boxes+triples
    q = const = cuts = 0
    for l, i, j in product(V, repeat=3):
        theta = F(1+i+j+l, 4) if len({i, j, l}) == 3 else 0
        t = x[l]*x[i]*x[j]
        cuts += t*theta*triangle(C, l, i, j)
        const += t*(3*G[i][j]-theta*W[i][j])*W[l][i]*W[l][j]/4
        q += F(3, 4)*t*(G[i][j]+theta*W[i][j])*U[l][i]*U[l][j]
    assert obj-h*h-cuts == F(3, 2)*var-Z+const+q
    A = [0, 1, 4]
    B = [i for i in V if i not in A]
    p, y, d, r, g, var, _, J = inside(G, W, U, x, A)
    b = {i: sum(x[l]*G[i][l] for l in B) for i in A}
    b0 = sum(y[i]*b[i] for i in A)
    f = {i: d[i]-g+(b[i]-b0)/p for i in A}
    L = H = boundary = 0
    for i, j, l in product(A, A, B):
        t = y[i]*y[j]*x[l]
        L += t*W[i][j]*(W[i][l]*W[j][l]-U[i][l]*U[j][l])
        H += t*G[j][l]*(W[i][j]*W[i][l]+U[i][j]*U[i][l])
        boundary += t*G[j][l]*W[i][j]*W[i][l]
    assert min(L, H, boundary) > 0
    local = sum(x[i]*x[j]*x[k]*triangle(C, i, j, k)
                for i, j, k in product(V, repeat=3)
                if sum(v in A for v in (i, j, k)) >= 2)
    square = sum(y[i]*((r[i]-f[i])**2-f[i]**2) for i in A)
    rhs = p**3*((1-3*g)**2/4+J+F(9, 4)*var+F(3, 4)*square)
    assert local == rhs+F(3, 4)*p*p*(L+2*H-2*boundary)
    print("PROVED  Triple reweighting and local identity with a nonzero boundary term")


def rook(i, j):
    a, r = divmod(i, 3)
    b, s = divmod(j, 3)
    if i == j:
        return half
    if a == b or r == s:
        return 0
    sign = (-1 if a ^ b == 3 else 1)*(1 if (s-r) % 3 == 1 else -1)
    return (1+sign)//2


def four_cell(i, j):
    k = (j//2-i//2) % 4
    return half if not k else int(k == 1)


def lifted_stars(G, W, rook_gap):
    # Test (12b) even without the row restriction, by exact Schur pivots.
    n = len(G)
    for a in range(n):
        active = [i for i in range(n) if W[a][i]]
        H = sp.zeros(len(active))
        for k, i in enumerate(active):
            for t, j in enumerate(active):
                theta = int(rook_gap and len({a, i, j}) == 3)
                H[k, t] = F(3, 4*n**3)*(G[i][j]+theta*W[i][j])
            if i != a:
                if rook_gap:
                    H[k, k] += F(6, 4*n**3)
                elif a//2 % 2 != i//2 % 2:
                    H[k, k] += F(12, 4*n**3)
        assert H == H.T
        while H.rows:
            assert H[0, 0] >= 0
            if H[0, 0] == 0:
                assert not any(H[0, :])
                H = H[1:, 1:]
            else:
                H = H[1:, 1:]-H[1:, :1]*H[:1, 1:]/H[0, 0]


def named_certificates():
    C = mat(12, rook)
    x = [F(1, 12)]*12
    a, G, W, U = parameters(C, x)
    assert a == F(7, 24) and raw(C, x) == F(1, 576)
    lifted_stars(G, W, True)
    triangles = [(i, j, k) for i, j, k in combinations(range(12), 3)
                 if W[i][j]*W[j][k]*W[k][i]]
    assert len(triangles) == 24 and all(triangle(C, *s) == 0 for s in triangles)
    assert all(C[i][j]*C[j][i] == 0 for i, j in combinations(range(12), 2))
    assert raw([[z/2 if isinstance(z, F) else F(z, 2) for z in row] for row in W], x) == F(31, 576)
    assert F(31, 576)-raw(C, x) == F(5, 96)
    C = mat(8, four_cell)
    x = [F(1, 8)]*8
    a, G, W, U = parameters(C, x)
    assert a == F(3, 8)
    lifted_stars(G, W, False)
    assert raw(C, x) == (3*a-1)**2
    # The four cells numbered 0,1,2,3 correspond to {0,4},{1,5},{2,6},{3,7}.
    perm = [0, 4, 1, 5, 2, 6, 3, 7]
    assert all(G[i][j] == int((perm[i]-perm[j]) % 8 in (2, 6))
               for i, j in product(range(8), repeat=2))
    assert raw([[F(z, 2) for z in row] for row in W], x)-(3*a-1)**2 == F(3, 32)
    occurrences = {}
    for l, i, j in product(range(8), repeat=3):
        if G[i][j]*W[l][i]*W[l][j]:
            assert U[l][i]+U[l][j] == 0
            for t in (i, j):
                key = tuple(sorted((l, t)))
                occurrences[key] = occurrences.get(key, 0)+1
    assert len(occurrences) == 16 and set(occurrences.values()) == {8}
    assert F(3, 2)*8/8**3 == F(12, 8**3)
    print("PROVED  Exact dual values and scalar attainments on both named gaps")


def lift():
    sizes = [12, 10, 10, 10]
    p = [F(v, 141957) for v in (35022, 37185, 34385, 35365)]
    labels = [(g, i) for g in range(4) for i in range(sizes[g])]
    x = [p[g]/sizes[g] for g, i in labels]
    def rate(u, v):
        g, i = labels[u]
        h, j = labels[v]
        if g != h:
            return int((h-g) % 4 == 1)
        if not g:
            return rook(i, j)
        return half if i == j else int(1 <= (j-i) % 10 <= 3)
    C = mat(42, rate)
    a, G, W, U = parameters(C, x)
    assert a == F(189599, 567828)
    floor = p[0]**3/576
    for i in range(1, 4):
        A = [k for k, v in enumerate(labels) if v[0] == i]
        assert all(len({G[j][l] for j in A}) == 1 for l in range(42) if l not in A)
        _, _, _, _, g, var, Z, J = inside(G, W, U, x, A)
        assert g == F(3, 10) and var == Z == J == 0
        floor += p[i]**3*((1-3*g)/2)**2
    assert raw(C, x) == floor
    assert floor-(3*a-1)**2 == F(135666294247, 953562543864831)
    print("PROVED  Exact 42-site optimum", floor-(3*a-1)**2)



def split_identity():
    # Unequal splittings, nonuniform orientations and no row hypothesis.
    # The total of each old label is still 1/12. Cross pairs need not be clones.
    x = [F(k, 36) for _ in range(12) for k in (1, 2)]
    W = mat(24, lambda i, j: int(rook(i//2, j//2)+rook(j//2, i//2)))
    U = mat(24, lambda i, j: W[i][j]*F(((7*i+3*j) % 11)-((7*j+3*i) % 11), 10))
    C = mat(24, lambda i, j: (W[i][j]+U[i][j])/2)
    V = list(range(24))
    r = [mean(x, u) for u in U]
    assert len(set(r)) > 1
    left = raw(C, x)+F(3, 4)*mean(x, [v*v for v in r])
    separated = sum(6*x[i]*x[j]*x[k]*triangle(C, i, j, k)
                    for i, j, k in combinations(V, 3) if len({i//2, j//2, k//2}) == 3)
    p = F(1, 12)
    bound = separated
    for a in range(12):
        A = [2*a, 2*a+1]
        B = [i for i in V if i//2 != a]
        external = sum(x[i]*sum(x[l]*U[i][l] for l in B)**2 for i in A)
        loss = sum(x[i]*x[j]*x[l]*(W[i][l]*W[j][l]-U[i][l]*U[j][l])
                   for i, j, l in product(A, A, B))
        assert min(loss, external) >= 0
        bound += p**3/4+F(3, 4)*(external+loss)
    assert left == bound and left >= separated+F(1, 576)
    print("PROVED  Row-free partition identity with unequal split masses and varying rates")


def pentagon():
    # Rational Gram rather than numerical coordinates of a regular simplex.
    Y = (5*sp.eye(5)-sp.ones(5))/4
    assert Y*Y == 5*Y/4 and Y.rank() == 4
    assert 2+sum(Y[i, j] for i, j in combinations(range(5), 2)) == -half
    # Every four-label face comes from a probability on whole sign assignments.
    signs = list(product((-1, 1), repeat=4))
    law = [F(1, 64)+(F(1, 8) if sum(s) == 0 else 0) for s in signs]
    assert sum(law) == 1
    for i, j in product(range(4), repeat=2):
        assert sum(q*u[i]*u[j] for q, u in zip(law, signs)) == Y[i, j]
    # Verify all signed cuts, allowing repeated directions and zero coordinates.
    Y0 = sp.diag(Y, sp.zeros(1))
    for i, j, k in product(range(6), repeat=3):
        for e, f in product((-1, 1), repeat=2):
            assert 1+e*Y0[i, j]+f*Y0[j, k]+e*f*Y0[k, i] >= 0
    def rate(i, j):
        if i//8 == j//8:
            return four_cell(i % 8, j % 8)
        return int((j//8-i//8) % 4 == 1)
    C = mat(32, rate)
    x = [F(1, 32)]*32
    a, G, W, U = parameters(C, x)
    assert a == F(11, 32) and raw(C, x) == (3*a-1)**2 == F(1, 1024)
    assert sp.trace(sp.Matrix(G)**3)/32**3 == F(3, 64)
    # Sum the entire vector trace using the direction-coordinate matrices.
    parts = [sp.zeros(32) for _ in range(5)]
    for i, j in product(range(32), repeat=2):
        color = 1+i//8 if i//8 == j//8 else 0
        parts[color][i, j] = U[i][j]
    assert all(A.T == -A and A*sp.ones(32, 1) == sp.zeros(32, 1) for A in parts)
    assert all(1 in A for A in parts)
    W = sp.Matrix(W)
    quadratic = sum(Y[i, j]*sp.trace(W*parts[i]*parts[j])
                    for i, j in product(range(5), repeat=2))
    assert (sp.trace(W**3)+3*quadratic)/(4*32**3) == F(1, 1024)
    # The outer gap has b_i = c_ai = p_i and each inside gap has zero cube.
    for g in range(4):
        A = list(range(g*8, (g+1)*8))
        assert sp.trace(sp.Matrix(G).extract(A, A)**3) == 0
        assert sum(x[i] for i in A) == F(1, 4)
    m = sp.Symbol("m", integer=True, positive=True)
    assert sp.cancel((m-2)/(m-1)*(-1/(m-2))+1/(m-1)) == 0
    assert sp.cancel((m-1)/2-m*(m-1)/2/(m-1)) == -half
    print("KILLED  Bounded local scalar reconstruction, even at exact equality")


def real_polynomials():
    a = sp.Symbol("a")
    k = sp.Symbol("k", integer=True, positive=True)
    # Multiplication by 1-aR in each of the three pieces, symbolically for all k.
    assert sp.expand(-k*(1-a)+a*k*(k-1)+k*(1-k*a)) == 0
    assert sp.expand((1-2*a)-a*(k-2)-(1-k*a)) == 0
    b3 = (1-3*a)*(1-3*(1-a)+3*(1-2*a))
    assert sp.expand(b3-(3*a-1)**2) == 0
    br = 1-6*(1-a)**4+15*(1-2*a)**4
    assert br.subs(a, sp.Rational(1, 3)) == 0
    assert sp.expand(sp.diff(br, a)-24*(1-a)**3+120*(1-2*a)**3) == 0
    assert 7*F(2, 3)**5 < 1
    a = F(3, 8)
    def b(k):
        return (1-k*a)*(1-k*(1-a)**(k-2)+comb(k, 2)*(1-2*a)**(k-2))
    cert = {
        F(0): F(70976098121, 5696417664000),
        half: F(4221203621, 5696417664000),
        F(3, 4): F(14333642461, 3038089420800),
        F(1): F(81, 243200),
    }
    for t, expected in cert.items():
        T4 = 4*F(1, 4)**4*max(0, 2*t-1)
        T5 = 20*F(1, 4)**5*max(0, 2*t-F(3, 2))
        c = [F(3, 64)*(1-t*t), F(3, 2)*T4/a, F(6, 5)*T5/a**2]+[F(0)]*5
        for j in range(4, 11):
            c[j-3] -= 6*b(j)/(a**(j-3)*factorial(j))
        bc = [sum(c[j]*F(comb(i, j), comb(20, j))
                  for j in range(min(i, 7)+1)) for i in range(21)]
        assert min(bc) >= 0
        if t == 1:
            assert bc[:2] == [0, 0]
        assert min(bc[2:] if t == 1 else bc) == expected > 0
        # Convert back to the power basis to certify the entire polynomial.
        for k in range(21):
            assert sum(bc[i]*comb(20, i)*comb(20-i, k-i)*(-1)**(k-i)
                       for i in range(k+1)) == (c[k] if k <= 7 else 0)
    print("PROVED  Real-axis sign certificate over the full positive branch of the named gap")



def release():
    a, m, s, T, z1, z2, z3 = sp.symbols("a m s T z1 z2 z3")
    h, g = 3*a-1, 1-2*a
    D, tau = 2*T-h**2, a*h-T
    c0 = 1-2*h-3*a*(1-a)
    b = a-m/2
    cap = m/4+(a-m)*(1-b/(1-m))
    assert sp.cancel(1-2*h-3*cap-3*m/4-c0-3*m*(1-a)*(1-2*a)/(2*(1-m))) == 0
    assert c0.subs(a, sp.Rational(3, 8)) == F(3, 64)
    assert sp.expand(c0+3*D-3*a*(3-8*a)-6*T) == 0
    assert sp.expand(1-2*h+3*D+6*tau-(1-h*h)) == 0
    assert sp.expand(1-2*h-3*g/2-3*g/2) == 0
    assert 3*(F(2, 5)+F(1, 3))/4 < 3*F(2, 9)
    total = z1+z2+z3
    s2, s3 = z1**2+z2**2+z3**2, z1**3+z2**3+z3**3
    assert sp.expand(3*total*(total**2-s2)/2-(total**3-s3)-3*z1*z2*z3) == 0
    assert sp.expand((1-3*m)-(1-m)**3-m**3+3*m**2) == 0
    assert sp.expand(2*T+6*m*tau-(1-m)*(h+m)**2-
                     ((1-3*m)*D-(1-2*h)*m**2+m**3)) == 0
    def poly(r):
        return (1-3*r)*D-(1-2*h)*r**2+r**3
    assert sp.expand(poly(m+s)-poly(m)-poly(s)+D+m*s*(2*(1-2*h)-3*(m+s))) == 0
    # Direct overlapping-head expansion. No optimality assumed on this test matrix.
    C = sp.Matrix([[5, 2, 3, 4], [1, 5, 2, 3], [2, 2, 5, 1], [2, 3, 1, 5]])/10
    x, z = sp.Matrix([2, 3, 4, 5])/14, sp.Matrix([1, 3, 2, 0])/6
    X, Z = sp.diag(*x), sp.diag(*z)
    L = sp.zeros(4)
    for i, j in enumerate([1, 2, 0, 2]):
        L[i, j] = (C*z)[i]
    assert L*sp.ones(4, 1) == C*z and L**2 != sp.zeros(4)
    e = sp.Symbol("epsilon")
    N = C*(X-e*Z)
    P = C*X*C
    discount = C*Z*C
    linear = 6*e*sum((x[i]-e*z[i])*L[i, j]*(P[j, i]-e*discount[j, i])
                     for i, j in product(range(4), repeat=2))
    delta = sp.expand(2*sp.trace((N+e*L)**3-N**3))
    assert sp.expand(delta-linear-6*e**2*sp.trace(N*L**2)-2*e**3*sp.trace(L**3)) == 0
    first = 6*e*sum((x[i]-e*z[i])*L[i, j]*P[j, i] for i, j in product(range(4), repeat=2))
    overlap = 6*sum(x[i]*L[i, j]*(L[j, k]*C[k, i]-C[j, k]*z[k]*C[k, i])
                    for i, j, k in product(range(4), repeat=3))
    assert sp.expand(delta-first).coeff(e, 2) == overlap != 0
    assert sp.trace(C*X*L**2) != 0
    print("PROVED  Price cap, simultaneous cross term, overlapping-head second variation")


def shared_capacity():
    # A parcel problem with a tie, then a conflict and a loss of eligibility.
    def cost(d, levels):
        total = 0
        for price, cap in sorted(levels):
            amount = min(d, cap)
            total += price*amount
            d -= amount
        assert not d
        return total
    p = F(1, 7)
    common = [(p, F(1, 5)), (p, F(1, 10)), (2*p, F(2, 5))]
    extra = [(p, F(1, 4))]
    a, b = F(1, 10), F(1, 5)
    assert cost(a+b, common) == cost(a, common+extra)+cost(b, common)
    assert cost(2*b, common)-cost(b, common+extra)-cost(b, common) == p/10
    assert cost(a+b, common)-cost(a, common+[(0, a)])-cost(b, common) == p*a
    print("PROVED  Exact shared-capacity examples, including a tied cheapest level")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    local_identities()
    named_certificates()
    lift()
    split_identity()
    pentagon()
    real_polynomials()
    release()
    shared_capacity()
    print("PASS  Turn 63 exact certificates. OPEN  Unrestricted sharp cubic and triangle-cut sign.")

