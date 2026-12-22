"""Exact certificates for Turn 62. No external data or numerical optimization."""
from math import comb, factorial
import sympy as S

Q = S.Rational
half = Q(1, 2)


def mat(n, f):
    return S.Matrix([[f(i, j) for j in range(n)] for i in range(n)])


def interval(n, d, f=0, diag=half):
    def rate(i, j):
        k = (j-i) % n
        return diag if k == 0 else 1 if k <= d else f if k == d+1 else 0
    return mat(n, rate)


def groups(lengths, degrees, f=0):
    labels = [(g, j) for g, l in enumerate(lengths) for j in range(l)]
    cells = [interval(n, k, f) for n, k in zip(lengths, degrees)]
    def rate(i, j):
        g, k = labels[i]
        h, l = labels[j]
        return cells[g][k, l] if g == h else int((h-g) % 4 == 1)
    return mat(sum(lengths), rate), labels


def check_rates(C, x, a):
    assert min(x) > 0 and min(C) >= 0 and max(C+C.T) <= 1
    assert min(C*x) >= a


def defect(M, mass, a):
    return 2*S.trace(M**3)-mass*max(0, 3*a-mass)**2


def audit_scaling():
    # No small CH failure is assumed. Test the bypass on an irregular law
    # with a genuinely positive fourth return and no shorter return.
    A = interval(7, 2, diag=0)
    x = S.Matrix([5, 6, 7, 8, 9, 10, 11])/56
    a = min(A*x)
    C = S.diag(*[a/r for r in A*x])*A
    M = C*S.diag(*x)
    check_rates(C, x, a)
    assert S.trace(M**3) == S.trace(M**2) == S.trace(M) == 0
    v = 4
    L = [i for i in range(7) if i != v]
    N = M.extract(L, L)
    w, u = M.extract(L, [v]), M.extract([v], L)
    assert (M**4)[v, v] == (u*N**2*w)[0] > 0
    O = [j for j, z in enumerate(u) if z]
    for pi in [u/a, S.eye(6)[O[0], :]]:
        y = x.extract(L, [0])+x[v]*pi.T
        U = N+w*pi
        assert sum(y) == 1 and U*S.ones(6, 1) == S.ones(6, 1)*a
        check_rates(U*S.diag(*[1/z for z in y]), y, a)
        assert S.trace(U**3) == 3*(pi*N**2*w)[0]
    # Clone splitting damages the local lower bound by exactly the splitting factor.
    k = 3
    V = S.kronecker_product(M, S.ones(k)/k)
    assert S.trace(V**4) == S.trace(M**4)
    assert (V**4)[k*v, k*v] == (M**4)[v, v]/k
    # Diagonal-only compensation on a least-mass vertex.
    m = x[0]
    N = M[1:, 1:]
    bumps = [max(0, z-m/2) for z in M[1:, 0]]
    U = N+S.diag(*bumps)
    check_rates(U*S.diag(*[1/z for z in x[1:]]), x[1:, :], a-m/2)
    assert S.trace(U**3) == sum(z**3 for z in bumps)
    # Normalization in (2a). Test symbolic coefficients independently
    # of any proposed counterexample, including the j=q term.
    t, m, s = S.symbols("t m s", positive=True)
    for q in (3, 4):
        normal = sum((m*t/s)**(q-j)*(m/(2*s))**j/(j*factorial(q-j))
                     for j in range(3, q+1))
        scalar = sum(Q(factorial(q), j*factorial(q-j)*2**j)*t**(q-j)
                     for j in range(3, q+1))
        scaled = factorial(q)*s**q/m**(q-1)
        assert S.cancel(scaled*normal-m*scalar) == 0
        assert S.cancel(scaled*(m*t/s)**(q-1)/factorial(q)-s*t**(q-1)) == 0
        assert scalar == (Q(1, 4) if q == 3 else t+Q(3, 8))
    print("PROVED  bypass, clone scaling and diagonal compensation")


def symbolic_repair():
    m, r, h, D, B, T, E, t, k, price = S.symbols("m r h D B T E t k price")
    a = (h+1)/3
    tau = a*h-(D+h*h)/2
    mu = m-r
    # B is the deleted pair-price sum. T is the cubic trace on the removed mass.
    shifted = D+h*h+6*m*tau-6*B-2*T-6*k+6*E-(1-mu)*(h+mu)**2
    reduced = ((1-3*mu)*D-(1-2*h)*mu**2+mu**3-6*B-2*T+6*(E+r*tau-k))
    assert S.expand(shifted-reduced) == 0
    singleton = reduced.subs({B:m*m*price/2, T:m**3/8, r:0, k:0})
    assert S.expand(singleton-((1-3*m)*D-m*m*(1-2*h+3*price-3*m/4)+6*E)) == 0
    assert S.expand((1-3*m)-(1-m)**3) == m**3-3*m**2
    # Lighter leaf. The rational replacement sqrt(2)<3/2 gives a strict bound.
    assert Q(3, 2)**2 > 2
    assert (Q(3, 4)**3)*Q(15, 16) < Q(47, 64)**3
    assert Q(1, 32) < Q(1, 27)
    # Moment identities for the combined sorted surcharge.
    C = interval(11, 4)
    x = S.ones(11, 1)/11
    X = S.diag(*x)
    P, M = C*X*C, C*X
    h = Q(5, 22)
    a = Q(9, 22)
    pi = S.ones(11, 1)*h
    T3 = S.trace(M**3)
    assert C.T*X*pi-(C*X*C*X*C).diagonal().T == S.ones(11, 1)*(a*h-T3)
    for i in range(11):
        for j in range(11):
            if C[i, j]:
                assert P[j, i] <= pi[i]
            elif C[j, i] == 0:
                assert P[j, i] >= pi[i]
    t = S.Matrix([Q(1, 44)]+[0]*10)
    y = x-t
    E = S.zeros(11)
    for i in (0, 7, 8, 9, 10):
        E[i, (i+5) % 11] = (C*t)[i]
    U = C*S.diag(*y)+E
    assert E**2 == S.zeros(11)
    assert U*S.ones(11, 1) == S.ones(11, 1)*a
    check_rates(U*S.diag(*[1/z for z in y]), y, a)
    cost = sum(y[i]*E[i, j]*(P[j, i]-pi[i]) for i in range(11) for j in range(11))
    m = t[0]
    assert defect(U, 1-m, a) == 6*cost-m**2*(1-2*h+3*(pi[0]-P[0, 0])-3*m/4)
    print("PROVED  KKT cancellation for shared mass and partial deletion")


def full_release(C, x, a, v):
    # Cell units. Canonical tails are the deficient rows. This computes the
    # exact sorted LP and a matching threshold for every one of those rows.
    M = C*S.diag(*x)
    check_rates(C, x, a)
    L = [i for i in range(C.rows) if i != v]
    N = M.extract(L, L)
    y = x.extract(L, [0])
    I = [i for i in range(len(L)) if sum(N.row(i)) < a]
    B = [j for j in range(len(L)) if j not in I]
    U, prices = N.copy(), N**2
    old = new = 0
    for i in I:
        l = a-sum(N[i, k] for k in I)
        caps = {j:y[j]*(1-C[L[j], L[i]]) for j in B}
        rem, cutoff = l, S.Integer(0)
        for j in sorted(B, key=lambda j: prices[j, i]):
            z = min(caps[j], rem)
            if z:
                cutoff = prices[j, i]
            U[i, j] = z
            rem -= z
        assert rem == 0
        primal = sum(U[i, j]*prices[j, i] for j in B)
        dual = l*cutoff-sum(caps[j]*max(0, cutoff-prices[j, i]) for j in B)
        assert dual == primal
        new += primal
        old += sum(N[i, j]*prices[j, i] for j in B)
    assert S.trace(U**3)-S.trace(N**3) == 3*(new-old)
    assert (U-N)**2 == S.zeros(len(L))
    check_rates(U*S.diag(*[1/z for z in y]), y, a)
    return new-old, defect(U, sum(y), a)-defect(M, sum(x), a), U


def tight_obstruction():
    B, labels = groups([4]*4, [1]*4)
    d = Q(11, 2)
    x = S.ones(16, 1)
    assert defect(B, 16, d) == 0
    P = B**2
    # Full KKT, including weights, with constant price in cell units.
    assert B.T*x == d*x and B*x == d*x
    assert (B**3).diagonal().T == x/8
    for i in range(16):
        for j in range(16):
            if B[i, j] == 1:
                assert P[j, i] == 0 < P[i, j]
            elif B[i, j]+B[j, i] == 0:
                assert P[j, i] > half
    N = B[1:, 1:]
    Q2 = N**2
    assert 2*S.trace(N**3) == Q(15, 4)
    assert S.trace(N**2) == Q(15, 4)
    # Frozen heads for b > 9/2 lie in {1,2,4,...,11} in original labels.
    for i in (3, 12, 13, 14, 15):
        for j in [1, 2]+list(range(4, 12)):
            c = 1-B[j, i]
            if not c:
                continue
            if i == 3 and j//4 != 1:
                assert Q2[j-1, i-1] >= 1
            if i != 3 and j//4 != 0:
                assert Q2[j-1, i-1] >= 4
    assert min(N*x[1:, :]) == Q(9, 2)
    assert defect(N, 15, Q(9, 2)) == Q(15, 4)
    assert full_release(B, x, d, 0)[:2] == (17, 72)
    W = N.copy()
    for i in range(12, 16):
        W[i-1, 0] += 1
    W[2, 0] = 1
    added = S.Matrix([2]+[1]*14)
    check_rates(W*S.diag(*[1/z for z in added]), added, d)
    assert defect(W, 16, d) == Q(23, 4)
    # If each enlarged head retains rate 1/2, split the extra mass equally.
    U = N.copy()
    y2 = S.Matrix([1+half, 1+half]+[1]*13)
    for j in (0, 1):
        U[j, j] += Q(1, 4)
        for i in range(12, 16):
            U[i-1, j] += half
    U[2, 0] = 1
    rates = U*S.diag(*[1/z for z in y2])
    check_rates(rates, y2, d)
    assert list(rates.diagonal()) == [half]*15
    assert defect(U, 16, d) == Q(111, 16)
    p, r0 = S.symbols("p r0")
    loop_gain = ((1+r0/2)**3-1)/2
    assert S.factor(loop_gain-Q(19, 16)+Q(27, 16)*(1-r0)) == (r0-1)**2*(r0+8)/16
    assert 3*(1+3*Q(1, 4)) == Q(21, 4)
    assert (1+Q(1, 4))*(2+Q(1, 4))/(1-Q(1, 4)) <= Q(21, 4)
    assert S.expand(96*(p+1)-21*(12*p+16)/4) == 33*p+12
    assert defect(B.extract([0, 4, 8, 12], [0, 4, 8, 12]), 4, Q(3, 2)) == 0
    # Sharper multi-deletion. Remove one in each cell, retain 12 sites.
    keep = [i for i in range(16) if i % 4]
    V = B.extract(keep, keep)
    for i in range(0, 12, 3):
        V[i+2, i] = 1
    check_rates(V, S.ones(12, 1), Q(9, 2))
    assert defect(V, 12, Q(9, 2)) == 0
    # Symbolic estimates for arbitrary k and for both signs of L-r.
    k, t, y, z = S.symbols("k t y z", nonnegative=True)
    n = 12*k+4
    assert S.expand(half**2+2*y-t-(half+y-2*t)**2
                    -y*(1-y)-t*(1+4*y-4*t)) == 0
    assert S.expand(half**2-z/2-(half-z)**2-z*(half-z)) == 0
    assert S.expand(6*(16*k+1)+(n-1)/4-(n-1)*Q(9, 4)-(72*k)) == 0
    assert S.expand(96*k-2*n) == 72*k-8
    assert S.expand((n-1)/4+6-n/4) == Q(23, 4)
    assert S.expand(3*(3*k+3*half)-3*(3*k+1)) == 3*half
    print("PROVED  tight obstruction for all single deletions and simultaneous repair")


def controls():
    for n, d in [(7, 2), (11, 4)]:
        cost, diff, U = full_release(interval(n, d), S.ones(n, 1), d+half, 0)
        assert cost == d*(3*d-n+2) and diff == 0 and U == interval(n-1, d)
    x = S.Matrix([Q(5, 4)]+[1]*6)
    assert full_release(interval(7, 2), x, Q(5, 2), 0)[:2] == (2, -Q(393, 256))
    for f in (Q(9, 50), Q(21, 50)):
        x = S.ones(16, 1)
        d = Q(11, 2)+f
        P, B = interval(16, 5, f), groups([4]*4, [1]*4, f)[0]
        price, diff, U = full_release(P, x, d, 0)
        assert U == interval(15, 5, f) and diff == -3*f*(1-f)
        cost, gap, V = full_release(B, x, d, 0)
        assert cost == 16+(1-2*f)*(1+f)+12*f and gap == 72-39*f-9*f*f
        assert defect(B, 16, d) == 48*f*(1-2*f)
        assert defect(B.extract([0, 4, 8, 12], [0, 4, 8, 12]), 4, Q(3, 2)) == 0
        print("PROVED  P and B, boundary", f, "full release changes", diff, gap)
    C, labels = groups([12, 11, 12, 11], [5, 4, 5, 4])
    x = S.ones(46, 1)
    assert defect(C, 46, Q(33, 2)) == 60
    assert full_release(C, x, Q(33, 2), 0)[:2] == (157, 534)
    assert full_release(C, x, Q(33, 2), 12)[:2] == (144, 498)
    L = [i for i, v in enumerate(labels) if v not in [(0, 0), (2, 0)]]
    N = C.extract(L, L)
    V = N.copy()
    vlist = [labels[i] for i in L]
    for g in (0, 2):
        for i in range(1, 6):
            V[vlist.index((g, i)), vlist.index((g, i+5))] = 0
    assert (V-N)**2 == S.zeros(44)
    check_rates(V, S.ones(44, 1), Q(31, 2))
    assert defect(V, 44, Q(31, 2)) == 36
    print("PROVED  unequal seven-site law and alternating two-site repair")


def split():
    # Uniform measure permits rational orthogonal projectors in ambient coordinates.
    C = S.Matrix([[10, 9, 2], [4, 10, 7], [6, 5, 10]])/20
    a = Q(7, 20)
    check_rates(C, S.ones(3, 1)/3, a)
    M = C/3
    I, V = S.eye(3), S.ones(3)/3
    P = I-V
    S0, K = (M+M.T)/2, (M-M.T)/2
    B, L = P*S0*P, P*K*P
    D0 = a*V+B
    assert M*V == a*V and P*M*V == S.zeros(3)
    assert S.trace(S0**3-D0**3) == Q(113, 288000)
    assert S.trace(M**3-D0**3) == -Q(121, 96000)
    assert S.trace(M**3-D0**3) == 3*S.trace(B*L**2)
    R = S.Symbol("R")
    H = I-R*B
    A0 = H.inv()*L
    assert S.cancel((I-R*M).det()-(1-a*R)*(H-R*L).det()) == 0
    assert S.cancel((H-R*L).det()**2-H.det()**2*(I-R**2*A0**2).det()) == 0
    cross = S.trace(V*S0*P*H.inv()*P*S0*V)
    assert S.cancel((I-R*S0).det()-H.det()*(1-a*R-R**2*cross)) == 0
    assert S.trace(S0**2-D0**2) == 2*Q(7, 21600)
    assert S.trace(M**2-D0**2) == -S.trace(L.T*L)
    # Exact coefficient inequalities on the compressed symmetric term.
    v = S.Symbol("v")
    assert S.expand(2*(1-3*v/4)-(2+2*v)*(1-2*v)**2) == 9*v/2-8*v**3
    assert Q(1, 2) < Q(3, 4)**2 and Q(5, 8)+Q(3, 8) == 1
    for q in (4, 5):
        assert 2*comb(q, 3) >= 2*(q-2)**2
    s = S.Symbol("s", nonnegative=True)
    assert S.expand(9*(s+5)*(s+4)-4*(s+6)**2) == 5*s*s+33*s+36
    print("KILLED  uncompressed symmetric identity. PROVED  corrected split")


def log_repair():
    # The rational resolvent is used under the logarithm. No floating log.
    A = interval(11, 4)
    N, U = A[1:, 1:]/11, interval(10, 4)/11
    R, a = Q(3, 2), Q(9, 22)
    E = U-N
    W = E[6:, :6]
    I = S.eye(10)
    Z = R*((I-R*N).inv())[:6, 6:]*W
    assert min(W) >= 0 and min(Z) >= 0 and E**2 == S.zeros(10)
    assert (I-R*U).det() == (I-R*N).det()*(S.eye(6)-Z).det()
    assert sum(Z[i, j] for i in range(6) for j in range(6)) > 0
    w = E*S.ones(10, 1)
    assert Z*S.ones(6, 1) == (R*(I-R*N).inv()*w)[:6, :]
    eta = max(Z*S.ones(6, 1))
    assert eta <= (a*R)**2 < 1
    first = S.trace(Z)-R**2*S.trace(N*E)
    assert first == R**3*S.trace(N**2*(I-R*N).inv()*E)
    # Arbitrary loop increments together with a rectangular change. Include
    # a reverse edge to ensure that the mixed term is not identically zero.
    i, j = S.symbols("i j")
    B = S.Matrix([[2, 3, 1, 0], [2, 1, 0, 1], [3, 1, 2, 1], [0, 2, 0, 2]])/20
    H = S.zeros(4)
    H[:2, 2:] = S.Matrix([[1, 2], [1, -1]])/20
    L = S.diag(i, j, 0, 0)
    part = 3*S.trace(B**2*L+B*L**2)+S.trace(L**3)
    mixed = 3*sum((B**2)[y, x]*H[x, y]+L[x, x]*B[y, x]*H[x, y]
                  for x in (0, 1) for y in (2, 3))
    assert mixed.coeff(i) != 0
    assert S.expand(S.trace((B+H+L)**3-B**3)-part-mixed) == 0
    # Check analytic upper and lower bounds at this witness using powers
    # and an independent positive trace tail, without numerical logarithms.
    partial = sum(S.trace(Z**k)/k for k in range(2, 9))
    ub = eta*sum(max(Z.col(j)) for j in range(6))/(2*(1-eta))
    assert 0 <= partial and partial+6*eta**9/(9*(1-eta)) < ub
    print("PROVED  determinant update and certified real repair bound")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    audit_scaling()
    symbolic_repair()
    tight_obstruction()
    controls()
    split()
    log_repair()
    print("PASS  Turn 62 exact certificates. OPEN  unrestricted sharp inequality.")
