"""Exact checks for the period-four obstruction to Target C. Run on Colab."""
from fractions import Fraction

import numpy as np
import sympy as sp


def ring(n, k):
    step = (np.arange(n)[None,:] - np.arange(n)[:,None]) % n
    return ((0 < step) & (step <= k)).astype(np.int64)


def instance(t):
    z, deg = [8,7,6,7], [1,2,1,0]
    count, step = 12*t+4, 4*t+1
    blocks = np.repeat(np.arange(count), z*(3*t+1))
    a = ring(count, step)[np.ix_(blocks,blocks)].copy()
    for i in range(count):
        rows = np.flatnonzero(blocks == i)
        a[np.ix_(rows,rows)] = ring(z[i%4], deg[i%4])
    return a, blocks % 4


def formulas(t):
    z = sp.Matrix([8,7,6,7])
    internal = sp.diag(1,2,1,0)
    r = 28*t+8
    adj = t*sp.ones(4) + sp.Matrix(4,4,lambda i,j: int((int(i)+1)%4 == j))
    incoming = adj.T * sp.diag(*z) + internal
    assert adj*z + internal*sp.ones(4,1) == r*sp.ones(4,1)
    h = sp.Matrix([784*t**3 + 784*t**2 + 279*t + 42,
                   784*t**3 + 840*t**2 + 337*t + 56,
                   784*t**3 + 784*t**2 + 307*t + 56,
                   784*t**3 + 728*t**2 + 253*t + 42])
    assert (incoming*h - r*h).applyfunc(sp.expand) == sp.zeros(4,1)
    b = (3*t+1)*sum(z)*sp.ones(4,1) - z - adj*z + 2*internal*sp.ones(4,1)
    assert b-2*r*sp.ones(4,1) == sp.Matrix([-1,3,1,-3])
    excess = sum(z[i]*h[i]*(b[i]-2*r) for i in range(4))
    assert sp.expand(excess+2*(784*t**3-392*t**2-687*t-147)) == 0
    return z, r, h, b, incoming


def check(t):
    z, r, h, b, incoming = formulas(t)
    a, colors = instance(t)
    n = len(a)
    assert n == 3*r+4
    assert not np.diag(a).any() and not (a*a.T).any()
    paths = a @ a
    assert not (paths*a.T).any()
    assert (a.sum(axis=1) == r).all()
    reach = a.astype(bool)
    for k in range(n):
        reach |= reach[:,k,None] & reach[k,None,:]
    assert reach.all()
    second = (paths > 0) & (a == 0)
    assert np.array_equal(second.sum(axis=0),second.sum(axis=1))
    both = second.sum(axis=1) + a.sum(axis=0)
    assert np.array_equal(both,np.array(list(b),dtype=np.int64)[colors])
    w = np.array(list(h),dtype=np.int64)[colors]
    assert (w > 0).all() and np.array_equal(a.T @ w, r*w)
    excess = Fraction(int(w @ (both-2*r)), int(sum(w)))
    assert (excess < 0) == (t >= 2)
    if t == 2:
        assert excess == -Fraction(1061,46865)
    if t == 3:
        # The optimized backward quadratic test fails in every direction.
        m = sp.diag(*b) - 2*incoming
        q = 2*sp.diag(*(z[i]*(b[i]-2*r) for i in range(4)))
        q -= m.T * sp.diag(*(z[i]/b[i] for i in range(4))) * m
        assert all((-q[:k,:k]).det() > 0 for k in range(1,5))
        assert n == 280 and min(b) == 181 and max(b) == 187
        assert (n-1-r-a.sum(axis=0)).max() == 97
        assert 2*(max(b)-2*r)*max(b) < (min(b)-96)**2
        print("all four exact leading principal minors of -Q are positive")
    print("n",n,"r",r,"Target C excess",excess)


if __name__ == "__main__":
    formulas(sp.Symbol("t"))
    for t in (1,2,3,4):
        check(t)
