"""Exact arithmetic accompanying the Lean lower-tail and rounded row results."""

from fractions import Fraction as F


BETA = F(171351, 500000)
DUPLEX = F(34270185, 100000000)
ALPHA = F(13, 25)


def compare_ranges():
    def ratio(r, reuse):
        def floor(m):
            if reuse and m <= 47:
                return (m-1)//3
            return int(BETA * (m-1))
        return min(1-F(floor(m), m) for m in range(1, r+1))

    for j, end, old, t in [(0, 15, 12, F(9, 13)),
                           (1, 28, 24, F(19, 28)),
                           (2, 41, 36, F(27, 40))]:
        assert ratio(end, j == 2) == t
        for r in range(1, end+2):
            n = 3*r-j
            assert (r > DUPLEX*(n-1)) == (r <= old)
            assert (2*t*r > (1+t*t)*(n-1-2*r)) == (r <= end)
        print("n = 3r -", j, "through", 3*end-j, "ratio", t)
    t = ratio(16, False)
    assert 2*t*16 < (1+t*t)*(48-1-2*16)


def profile():
    # A degree list at n=3r. Compare scalar tests of the list only.
    n, r, k = 7500, 2500, 2600
    d = [r]*(3*n//20) + [k]*(17*n//20)
    c = 1-BETA
    factor = 1+1/(c*(1+c))
    assert ALPHA * factor < 1
    assert F(sum(d), n) + F(1, 2) <= r + factor*(BETA*n-r)
    assert all(d[i]-i <= DUPLEX*(n-i-1) for i in range(n))
    paid = 12500000*sum(max(0, 2*(k-x)-1) for x in d)
    required = 26*n*(500000*k-171351*n)
    assert paid < required
    print("Degree list, paid", paid, "required", required)


def sharpness():
    # Take a tight circulant with steps 1,...,r pointing to one sink.
    # Three steps inside have total displacement strictly below m.
    r = 2000
    m = 3*r+1
    s = F(1, 100)
    x = (1-s)/m
    d = s+r*x
    best = (ALPHA-s)*d/ALPHA
    assert 3*r < m and best == F(612003, 1835600) and best > F(1, 3)
    # Even the uncorrected cost is too large for the sharp coefficient.
    print("Bottom 52 percent on the sink example", best)


if __name__ == "__main__":
    compare_ranges()
    profile()
    sharpness()
