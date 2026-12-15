"""Exact coefficient checks for FocusBounds.md. Run on Colab, without -O."""
from fractions import Fraction as F


BETA = F(171351, 500000)
T = 1-BETA
ALPHA = F(13, 25)
END = F(83, 1000)


def values(v):
    f = F(133, 400) - v/2
    loss = F(192, 100)*(BETA-f)
    bound = F(59, 1000) + F(7, 2)*v
    a = BETA + T*v
    err = (1+T**2)*(3-v)*(1-v)-2*T*(3-v)
    k = (1+T)/ALPHA
    p0 = 2*f*((a+T**3)*T-k*loss)-err*T
    p1 = -2*T*((a+T**3)*T-k*loss)+2*f*(-a-2*T**3+k*f)+err
    p2 = 2*(f*T*T + T*(a+2*T**3-k*f))
    return (f, bound*f-loss, T-bound, f-T*bound,
            2*(f-T*bound)*(a+2*T*T*(T-bound))-err,
            p0, p0+bound*p1, p2-2*T**3*bound)


def bernstein(row):
    """Convert four equally spaced samples of a cubic to Bernstein form."""
    left, u, v, right = row
    a = (27*u-8*left-right)/6
    b = (27*v-left-8*right)/6
    return left, (2*a-b)/3, (2*b-a)/3, right


def check():
    assert 1/BETA > 3-END
    assert 1+1/(T*(1+T)) < F(192, 100)
    for i, data in enumerate(zip(*(values(END*k/3) for k in range(4)))):
        controls = bernstein(data)
        assert min(controls) > 0
        print(i+1, "minimum Bernstein coefficient", min(controls))

    # The integer threshold includes the vertex itself.
    n, r = 3000, 1000
    assert 400*(1331+1)+1267*r < 600*n <= 400*(1332+1)+1267*r
    assert 400*667+200*n < 867*r <= 400*668+200*n

    # The previous high-indegree case follows with room to spare.
    assert 1267*F(342, 1000) + 400*F(427492, 10**6) > 600


if __name__ == "__main__":
    assert __debug__
    check()
