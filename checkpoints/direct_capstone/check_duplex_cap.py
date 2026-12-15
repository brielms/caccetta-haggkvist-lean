"""Rational checks for DuplexDegree.md. The graph inequalities are proved in Lean."""
from fractions import Fraction as F


def check():
    beta = F(171351, 500000)
    c = 1-beta
    goal = F(342699, 10**6)
    old = F(34270185, 10**8)
    e = F(15, 1000)
    u = c+e
    a = F(277, 1000)
    lo, hi = F(194, 1000), F(253, 1000)
    r, h = F(29, 1000), F(89, 1000)
    # Local surplus and missing exterior mass.
    assert (1+1/(c*(1+c)))*e < r
    assert 1-u+r < F(357, 1000)
    assert 1-u > F(327, 1000) and F(327, 1000)*h > r
    assert (1-c)*(1-u)-c*h > F(535, 10000)
    assert e*beta < F(535, 10000)*a
    assert e*a < F(535, 10000)*F(78, 1000)
    # Cost of raising prices on the well-covered exterior.
    gap = (1+c*c)*(1-2*goal)-2*c*goal
    assert (gap+e*e*hi*hi)/(2*e) < F(9, 10000)
    assert goal-(beta+h)*beta > lo
    assert beta-(1-u)*a < hi
    for s in [a, beta]:
        q = (1+c)*s-c*(1-goal)
        assert q > 0 and q*lo-(1+c)*r*s*s > F(9, 10000)
    # The two endpoints suffice by concavity.
    for s in [F(78, 1000), a]:
        assert (a-F(446, 1000)*s)*s > F(211, 1000)*(s-F(78, 1000))
    L = F(213, 1000)
    assert 1-(1+c)*goal < F(433, 1000)
    assert F(211, 1000)*(L-F(78, 1000)) > F(433, 1000)*(a-L)
    assert e/u > F(22, 1000)
    margin = F(22, 1000)**2*(1-2*goal-2*u*L)-gap
    assert margin > 0
    print("positive margin", margin)
    # Smallest order that distinguishes these two coefficient tests.
    for m in range(1, 100000):
        degree = int(goal*m)+1
        if degree <= old*m:
            print("first (n,r) separating tests", m+1, degree)
            print("products", float(goal*m), float(old*m))
            return
    raise AssertionError("example missing")


def full_row():
    # Paper variant for one high-indegree vertex.
    beta, base = F(342702, 10**6), F(342, 1000)
    t, u = 1-beta, F(674, 1000)
    theta, f = F(68, 1000), 1-u
    eta, tau = F(322, 10000), F(325, 1000)
    assert (1 + 1/(t*(1+t)))*(u-t) < eta
    assert f > tau
    slope = beta*f-t*eta/tau
    assert slope > theta*u
    def coef(d):
        return (1+t)*d-t*(1-d)
    assert coef(base) > 0 and coef(beta) < (1+t)*tau*base
    lhs = coef(base)*t*base - (1+t)*eta*beta*beta
    rhs = ((1+t*t)*(1-2*base)-2*t*base)/(2*theta)+theta*(u*beta)**2/2
    print("full-row margin", lhs-rhs, "max indegree", float(1-base*(1+u)))
    assert lhs-rhs > F(5, 10000)
    assert 1-base*(1+u) == F(427492,10**6)


if __name__ == "__main__":
    assert __debug__
    check()
    full_row()
