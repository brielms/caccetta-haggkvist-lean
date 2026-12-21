"""Exact checks for Turn 58. No graph search, numerical eigensolvers, or external data."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
import sympy as sp


def phase_separator():
    # Enclose pi by alternating series, pi/4 = 4 atan(1/5) - atan(1/239).
    def atan_sum(n, k):
        return sum(F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(k))
    lo = 16*atan_sum(5, 12) - 4*atan_sum(239, 13)
    hi = 16*atan_sum(5, 13) - 4*atan_sum(239, 12)
    assert F(31415, 10000) < lo < hi
    pl, pu = F(41421, 100000), F(41422, 100000)
    assert (1+pl)**2 < 2 < (1+pu)**2
    a, l, r = F(5, 14), F(281, 1000), F(282, 1000)
    g = 1-2*a

    def beta(c):
        return (1+2*c)/32

    def y2(c):
        return c*c+(1+32*beta(c)**2)/2

    def cubic(c):
        return 1+2*(c**3-3*c*y2(c))-32*beta(c)**3

    assert cubic(l) > 0 > cubic(r)
    assert 2*(r*r+y2(r))**2+32*beta(r)**4 < 1
    assert 1+2*(r*r+y2(r))+32*beta(r)**2 < 1/a
    rem = (g-g*g-4*a*a*(2*l*l+32*beta(l)**2))/2
    assert 0 < rem < F(43, 1000)
    mu = F(226, 1000)
    assert (2*mu)**2 > g-g*g
    left = F(321, 1000)
    assert a*a*y2(l) > (left-pl*l*a)**2
    A = 1/lo-pl*F(3, 8)+pu*a
    assert A < F(311, 1000) and pu*mu < F(94, 1000)
    assert (left-A)*(left-pu*mu) > pu**2*rem/4
    assert (left-F(311, 1000))*(left-F(94, 1000)) > pu**2*F(43, 1000)/4
    print("Phase separator: Turn 57 list lies strictly above 321/1000.")
    # New list at 1/a = 299/100. A tangent supports the phase upper
    # envelope even for every real p in [0,1] at this formal list.
    a = F(100, 299)
    l, r = F(2894, 10000), F(2895, 10000)
    def b64(c):
        return (1+2*c)/64
    def cubic64(c):
        return 1-4*c**3-3*c*(1+64*b64(c)**2)-64*b64(c)**3
    assert cubic64(l) > 0 > cubic64(r)
    ysq = r*r+(1+64*b64(r)**2)/2
    assert ysq < F(777, 1000)**2
    assert 2*(r*r+ysq)**2+64*b64(r)**4 < 1
    assert 1+2*(r*r+ysq)+64*b64(r)**2 < 1/a
    assert 2*r*r+64*b64(r)**2 < (1/a-2)/2
    assert 2*r < 1/a-2
    p = F(47, 100)
    atan = sum((-1)**i*p**(2*i+1)/(2*i+1) for i in range(12))
    K = a*F(71, 100)-F(1, 2)
    value = (1+p*atan)/hi+p*K-a*F(777, 1000)
    slope = (atan+p/(1+p*p))/hi+K
    assert value-p*slope > 0 and value+(1-p)*slope > 0
    print("Residual list: rational tangent is positive on [0,1].")
    return lo, hi


def bernstein(poly, x):
    p = sp.Poly(sp.cancel(poly), x, domain=sp.QQ)
    d = p.degree()
    return [sum(p.nth(j)*sp.Rational(comb(i, j), comb(d, j)) for j in range(i+1))
            for i in range(d+1)]


def schur_certificate():
    x, c, d, g, y = sp.symbols("x c d g y")
    assert sp.expand(4*d*(1-6*g)+8*g*g+(d-g)**2
                     -(d-3*g)**2-4*(1-5*g)*d) == 0
    assert sp.expand(c**4-6*c*c*y+y*y - (y-3*c*c)**2+8*c**4) == 0
    assert F(3, 2)**3 < 4 and F(5, 4)/(8+4*F(3, 2)) < F(1, 10)
    assert 1-16*(F(1, 10)**2+F(1, 40)**2) == F(83, 100)
    assert 1-16*F(1, 10)**2 == F(21, 25)
    B = 2+x/2
    a, var, T = 1/B, sp.Symbol("var"), sp.Symbol("T")
    D = 2*T-(3*a-1)**2
    assert sp.cancel(T/a**3-(B*(3-B)**2/2 + D/(2*a**3))) == 0
    loss = (3*var/8)/2/(2*a**3)
    small = sp.cancel(loss.subs(var, a*a/10))
    large = sp.cancel(loss.subs(var, (1-2*a)**2/2))
    assert sp.cancel(small-3*B/320) == sp.cancel(large-3*B*(B-2)**2/64) == 0
    gap = 1-2*a
    budget = (gap-gap**2-2*var)/(8*a**2)
    assert sp.cancel(budget-(B-2)/4+var/(4*a**2)) == 0
    assert budget.subs({var: a*a/10}).subs(x, 1) == sp.Rational(1, 10)
    for q in (4, 5, 6):
        lam0 = 3*(q-3)/(4*(q-B))
        r = 3*B*(q-B)**2/(q*(q-1)*(q-2))
        for e, v, expected in [(small, sp.Rational(83, 100), F([9, 93, 1277][q-4], 6400)),
                               (large, sp.Rational(21, 25), F([3, 381, 5159][q-4], 25600))]:
            coeff = bernstein((q-B)*(B*(3-B)**2/2-e+lam0*v-r), x)
            assert len(coeff) == 5 and min(coeff) == expected > 0
            print("Density proof, q =", q, "S4 floor", v, "Bernstein minimum", min(coeff))
        lower_lambda = F(15, 32) if q == 4 else F(15, 26)
        b = F(12, 5)
        need = 3*b*(q-b)**2/(q*(q-1)*(q-2))
        assert F(6324, 1000)**2 < 40 and F(1414, 1000)**2 < 2
        assert 1-F(15, 4)/F(6324, 1000)-F(1, 8)/F(1414, 1000)+F(99, 100)*lower_lambda > need
    assert F(98, 135) < F(3, 120)*F(5, 2)*F(7, 2)**2
    # Middle range of the soft tournament argument.
    s, k = F(23, 32), F(3, 16)
    assert s**2 > F(33, 64)
    assert F(3, 2) - F(33, 64)*(s-s*s/2)-9*k*k*(1+k)**2 > F(4, 5)
    y = sp.symbols("y")
    # Four-trace square for a positive-real-part pair, y denotes Im^2.
    f = c**3-3*c*y+(c**4-6*c*c*y+y*y)/2
    assert sp.expand(f-c**3-c**4/2-((y-3*c-3*c*c)**2-9*c*c*(1+c)**2)/2) == 0


def flow_certificate():
    m, W, r, t, lam = sp.symbols("m W r t lam", positive=True)
    theta = sp.Rational(4, 5)
    assert sp.expand(m*W-m*m/2-(1-theta)*W-theta*m
                     - ((W-1)**2-(1-theta**2)-(m-W+theta)**2)/2) == 0
    # Maximizing r/(4 lambda) - theta^2*r/(2*(W-r)) with t = W-r.
    expr = r/(4*lam)-theta**2*r/(2*(W-r))
    bound = (sp.sqrt(W)-theta*sp.sqrt(2*lam))**2/(4*lam)
    assert sp.simplify(bound-expr.subs(r, W-t)
                       - (t-theta*sp.sqrt(2*lam*W))**2/(4*lam*t)) == 0
    # Use exact rational lower bounds for sqrt(2 lambda / W).
    W0, th = F(8, 5), F(4, 5)
    for l, root, goal in [(F(3, 5), F(866, 1000), F(2, 3)),
                          (F(2, 3), F(9128, 10000), F(8, 11))]:
        assert root**2 < 2*l/W0
        assert W0/2-W0**2/(4*l)*(1-th*root)**2 > goal
    def need(q, B):
        return 3*B*(q-B)**2/(q*(q-1)*(q-2))
    assert need(4, F(11, 4)) < F(2, 3)
    assert max(need(5, F(11, 4)), need(6, F(11, 4)), F(98, 135)) < F(8, 11)
    assert max(need(q, F(5, 2)) for q in (4, 5, 6)) < F(4, 5)
    print("Capped flow: square and all endpoint comparisons passed.")


def check_rooted_identity():
    # One asymmetric, unequal-mass soft tournament and one genuine off-diagonal gap.
    for e in (F(1), F(3, 4)):
        C = sp.Matrix([[0, F(1, 3), e, F(2, 5)], [F(2, 3), 0, F(2, 7), 1],
                       [0, F(5, 7), 0, F(1, 6)], [F(3, 5), 0, F(5, 6), 0]])
        m = sp.Matrix([2, 3, 5, 7])
        m = m/min(C*m)
        P = C*sp.diag(*m)
        G = sp.ones(4)-C-C.T
        d = C*m
        for i in range(4):
            row = P.row(i)
            lhs = (P**3)[i, i]/m[i]
            rhs = (row*d)[0]-d[i]**2/2+(row*G*row.T)[0]/2-(P**2*G)[i, i]
            assert lhs == rhs
    print("Rooted identity: unequal scores, reciprocal pairs and missing pairs passed.")


def entry_examples():
    e, f = sp.Matrix([1, -1, 0]), sp.Matrix([1, 1, -2])
    C = sp.Rational(2, 5)*sp.ones(3)+(3*e*e.T-f*f.T+2*(e*f.T-f*e.T))/100
    G = sp.ones(3)-C-C.T
    assert min(C) >= 0 and min(G) >= 0 and (e.T*G*e)[0] < 0
    t = sp.Symbol("t")
    assert sp.expand((C/3).charpoly(t).as_expr()-(t-sp.Rational(2, 5))*(t*t+sp.Rational(1, 7500))) == 0
    print("Nonconverse: indefinite gap compression with imaginary nonprincipal pair.")


def trace_data(rows, mode, name):
    # rows = 2C, all cell masses equal. All matrix operations here are integral.
    n = len(rows)
    A = sp.Matrix(rows)
    Fg = sp.ones(n)-(A+A.T)/2
    K4 = A-A.T
    assert min(A) >= 0 and min(Fg) >= 0
    one = sp.ones(n, 1)
    a = sum(rows[0])/sp.Integer(2*n)
    assert A*one == A.T*one == 2*n*a*one
    g = 1-2*a
    T, Z = (A**3).trace()/(8*n**3), (Fg**3).trace()/n**3
    L = (Fg*K4.T*K4).trace()/(16*n**3)
    D = 2*T-(3*a-1)**2
    assert 4*D == 12*L-Z+3*g*(1-2*g)
    v = sp.Matrix(mode)
    assert sum(v) == 0
    mu = -(v.T*Fg*v)[0]/(n*(v.T*v)[0])
    assert mu > 0 and Fg*v == -n*mu*v
    print(name, "a, mu, T3, Z, L, cubic =", a, mu, T, Z, L, D)
    return a, mu, T, Z, L, D


def structured_examples():
    labels = list(product(range(4), repeat=3))
    def arc(i, j):
        for u, v in zip(i, j):
            if u != v:
                return 2*int((v-u) % 4 == 1)
        return 1
    A = [[arc(i, j) for j in labels] for i in labels]
    data = trace_data(A, [1 if i[0] < 2 else -1 for i in labels], "C4^3")
    assert data[1] == F(11, 64) and data[-1] == 0
    labs = [(i, j) for i, size in enumerate([11, 9, 11, 9]) for j in range(size)]
    def alt(i, j):
        u, v = i
        w, z = j
        if u != w:
            return 2*int((w-u) % 4 == 1)
        m = 9 if u % 2 else 11
        return 1 if v == z else 2*int((z-v) % m <= m//2-(u % 2))
    A = [[alt(i, j) for j in labs] for i in labs]
    data = trace_data(A, [[1, 0, -1, 0][i] for i, j in labs], "alternating")
    assert data[1] == F(11, 40) and data[-1] == F(27, 8000)


def cayley_cuts(pi_lo, pi_hi):
    # Taylor at rational interval center, with derivative bound 1 for argument error.
    def cos_bounds(j, n):
        j %= n
        j = min(j, n-j)
        x = F(j, n)*(pi_hi+pi_lo)
        val = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(15))
        err = x**30/factorial(30) + (pi_hi-pi_lo)/2
        return val-err, val+err
    steps = {17: (1, 2, 3, 4, 8, 10), 19: (1, 2, 5, 6, 7, 9, 15),
             22: (1, 3, 4, 7, 8, 9, 16, 17)}
    for n, k, bal, free in [(17, 2, 4, 5), (19, 4, 6, 6), (22, 5, 3, 4), (22, 1, -2, -1)]:
        S = steps[n]
        def ev(l):
            return tuple(sum(v) for v in zip(*(cos_bounds(l*j, n) for j in S)))
        assert ev(k)[0] > 0
        if k != 1:
            assert all(ev(k)[0] > ev(l)[1] for l in range(1, n//2+1) if l != k)
        d = len(S)
        h = 3*d-n
        T = sum((-i-j) % n in S for i in S for j in S)
        R = [i for i in range(n) if k*i % n < d]
        cost = sorted(sum((j-i) % n in S for i in R) for j in range(n) if j not in R)
        assert T-sum(cost[:d]) == bal and sum(max(h-p, 0) for p in cost)-h*d+T == free
        print("Cayley", n, k, "balanced and free gains", bal, free)


def four_cycle_balance():
    u, w = sp.symbols("u w")
    # u >= w, u+w <= 1. Worst w is 0 up to u=1/2, then 1-u.
    loss = u+w-2*u*w-2*u/3
    assert sp.expand(loss.subs(w, 0)-u/3) == 0
    assert sp.expand(loss.subs(w, 1-u)-2*(u-sp.Rational(2, 3))**2-sp.Rational(1, 9)) == 0
    print("Four-cycle balance: repair inequalities passed.")


def insertion_and_interval():
    a, b, c, k = sp.symbols("a b c k")
    g, h = 1-2*a, 3*a-1
    B = sp.Matrix([[b, 2*a-b], [2*a-c, c]])/2
    eta = (b+c)/2-a
    assert sp.expand((B**3).trace()-a**3-eta**3) == 0
    assert sp.expand(a**3-a*a*g/2-h*h/2-(2*a-1)*(2*a*a-4*a+1)/2) == 0
    assert sp.expand(a**3-(g/2)**3-h*h/2-(2*a-1)*(8*a*a-20*a+5)/8) == 0
    # Exact convolution price integrated over the circular successor arc.
    t = sp.symbols("t")
    assert sp.simplify(sp.integrate(t-g, (t, g, a))-h*h/2) == 0
    assert sp.expand((k+2)*(k+1)+sp.Rational(1, 4)-(k+sp.Rational(3, 2))**2) == 0
    print("Insertion: mixed-cost factors, convolution and interval equality passed.")


if __name__ == "__main__":
    bounds = phase_separator()
    schur_certificate()
    flow_certificate()
    check_rooted_identity()
    entry_examples()
    structured_examples()
    cayley_cuts(*bounds)
    insertion_and_interval()
    four_cycle_balance()
    print("Turn 58 exact certificates passed.")
