"""Exact stress tests of the stationary-level rule. Run on Colab."""
from itertools import product

import numpy as np
import sympy as sp

from check_period_four import ring
from check_prime_period import check as prime_check


def four_sizes():
    # For each size vector take the external degree maximum as the
    # desired regular degree and fill smaller rows inside their blocks.
    # No numerical linear solve is used, including in the tie cases.
    count = old_fail = max_fail = 0
    for m in range(1,36):
        for z in product(range(2*m//3+1,m+1),repeat=4):
            if max(z) != m or any(z[i] <= 3*(m-z[(i+1)%4]) for i in range(4)):
                continue
            a,b,c,d = z
            f = [sum(z)-z[i]-3*z[(i+1)%4] for i in range(4)]
            for t in (0,1,2,3,4,10,100):
                x = sum(z)*t
                den = (a*b*c+a*b*d+a*c*d+b*c*d +
                       x*(a*b+a*c+a*d+b*c+b*d+c*d)+sum(z)*x*x+x**3)
                h = [den+(c+d+x)*(c*d-a*b+x*(d-b)),
                     den+(a+d+x)*(a*d-b*c+x*(a-c)),
                     den+(a+b+x)*(a*b-c*d+x*(b-d)),
                     den+(b+c+x)*(b*c-a*d+x*(c-a))]
                assert min(h)>0 and sum(n*y for n,y in zip(z,h)) == den*sum(z)
                assert all((x+z[(i+1)%4])*h[i] == x*den+z[i-1]*h[i-1]
                           for i in range(4))
                ballot = [int(y >= den)+int(y > den) for y in h]
                assert ballot[0]+ballot[2] == ballot[1]+ballot[3] == 2
                assert sum(n*v*e for n,v,e in zip(z,ballot,f)) >= 0
                old_fail += sum(n*y*e for n,y,e in zip(z,h,f)) < 0
                max_fail += sum(n*e for n,y,e in zip(z,h,f) if y == max(h)) < 0
                count += 1
    print('four types',count,'stationary failures',old_fail,'maximum failures',max_fail)


def other_threshold():
    # This graph uses a different template and separates the fixed
    # mean threshold from the existence of a successful threshold.
    rows = [6,12,24,336,480,67,129,259,33]
    D = np.array([[mask >> j & 1 for j in range(9)] for mask in rows])
    z = np.array([19,1,23,4,17,7,5,7,5])
    cells = np.repeat(np.arange(9),z)
    a = D[np.ix_(cells,cells)].copy()
    for i,degree in enumerate(27-D@z):
        ix = np.flatnonzero(cells == i)
        a[np.ix_(ix,ix)] = ring(z[i],degree)
    assert len(a) == 88 and (a.sum(axis=1) == 27).all()
    paths = a @ a
    assert not np.diag(a).any() and not (a*a.T).any() and not (paths*a.T).any()
    M = sp.diag(*map(int,D@z))-sp.Matrix(D.T)*sp.diag(*map(int,z))
    basis = M.nullspace()
    assert len(basis) == 1
    h = basis[0]/basis[0].dot(sp.Matrix(z))
    p = sp.Matrix([h[i] for i in cells])
    assert min(p)>0 and sum(p)==1 and sp.Matrix(a).T*p == 27*p
    f = a.sum(axis=0)+((paths>0)&(a==0)).sum(axis=1)-54
    def margin(t):
        return sum(int(v) for v,x in zip(f,p) if x >= t)
    assert all(88*y != 1 for y in p)
    assert margin(sp.Rational(1,88)) == -18
    assert margin(max(p)) == 6
    print('n=88 mean -18, highest level +6')


if __name__ == '__main__':
    four_sizes()
    other_threshold()
    prime_check()
