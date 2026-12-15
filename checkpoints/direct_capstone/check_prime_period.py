"""Exact prime 3-free counterexamples to Target C. Run with NumPy on Colab."""
from fractions import Fraction

import numpy as np

from check_period_four import ring


def masks(a):
    return [int.from_bytes(x, 'little') for x in np.packbits(a, axis=1, bitorder='little')]


def prime(a, period):
    """A simultaneous rotation reduces the first vertex to one period."""
    n = len(a)
    assert np.array_equal(a, np.roll(a, (period,period), axis=(0,1)))
    full = (1 << n)-1
    out, inc = masks(a), masks(a.T)
    for i in range(period):
        diff = [(out[i]^x) | (inc[i]^y) for x,y in zip(out,inc)]
        for j in range(i+1,n):
            seen = (1 << i) | (1 << j)
            todo = 1 << j
            while todo and seen != full:
                bit = todo & -todo
                new = diff[bit.bit_length()-1] & ~seen
                seen |= new
                todo = (todo ^ bit) | new
            if seen != full:
                return False
    return True


def check(t=2):
    z, d = [33,29,25,29], [5,9,5,1]
    m, r = 12*t+4, 116*t+34
    n = (3*t+1)*sum(z)
    slots = np.repeat(np.arange(m),z*(3*t+1))
    a = ring(m,4*t+1)[np.ix_(slots,slots)].copy()
    start = np.cumsum([0]+z*(3*t+1))
    for i in range(m):
        v = start[i]
        k = i%4
        rows = slice(v,v+z[k])
        a[rows,rows] = ring(z[k],d[k])
        a[v,v+d[k]+1] = 1
        a[v,start[(i+4)%m]+d[k]+1] = 0
    assert n == 3*r+14 and (a.sum(axis=1) == r).all()
    paths = a @ a
    assert not (a*a.T).any() and not (paths*a.T).any()
    assert all(a[q,(q+1)%n] for q in range(n))
    assert prime(a,sum(z))
    h = [13456*t**3+13456*t**2+4798*t+725,
         13456*t**3+14384*t**2+5758*t+957,
         13456*t**3+13456*t**2+5262*t+957,
         13456*t**3+12528*t**2+4366*t+725]
    weights = np.array(h,dtype=np.int64)[slots%4]
    assert (a.T @ weights == r*weights).all() and int(weights.min()) > 0
    actual = a.sum(axis=0)+((paths>0)&(a==0)).sum(axis=1)-2*r
    expected = np.array([-4,12,4,-12])[slots%4]
    for i in range(m):
        expected[start[i]] += 1
        expected[start[i+1]-d[i%4]] += 1
    assert np.array_equal(actual,expected)
    excess = Fraction(int(weights @ actual),int(sum(weights)))
    exact = -8*(40368*t**3-40368*t**2-52206*t-10933)
    assert excess == Fraction(exact, sum(x*y for x,y in zip(h,z))) < 0
    level = weights*n >= sum(weights)
    assert int(actual[level].sum()) > 0
    print('prime',n,'outdegree',r,'excess',excess)


if __name__ == '__main__':
    check()
