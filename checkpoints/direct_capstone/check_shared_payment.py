"""Exact checks for SharedPayment.md. Run on Colab with assertions enabled."""
from fractions import Fraction as F
from sympy import Matrix, eye

# Out-neighbors of vertices 15 through 35 in the seed.
TARGETS = [
    (2,3,9,12,14), (3,6,7,10,11), (1,8,11,12,13), (5,10,12,13,14),
    (1,10,11,13,14), (0,8,9,12,14), (0,8,9,10,12),
    (2,10,12,13,14), (3,10,11,13,14), (1,4,5,8,13), (5,8,9,13,14),
    (6,7,8,9,11), (4,7,8,9,14), (0,1,4,10,12), (2,4,6,9,12),
    (3,4,5,6,7), (4,5,6,7,11), (2,5,6,7,13), (1,2,3,6,7),
    (0,1,2,3,4), (0,1,2,3,5),
]


def seed():
    # 0 is the hub. The two five-cycles are 1..5 and 6..10.
    out = [set() for _ in range(15)]
    for j in range(5):
        a, b = 1+j, 6+j
        out[0].add(a)
        out[a].add(1+(j+1)%5)
        out[b].update([0, 6+(j+1)%5])
        path = [a] + ([11] if j < 3 else [12] if j == 3 else [13, 14]) + [b]
        for u, v in zip(path, path[1:]):
            out[u].add(v)
    labels = [i for d in range(4) for i, row in enumerate(out) if len(row)+d < 5]
    assert len(labels) == 44 and len(TARGETS) == 21
    for j, targets in enumerate(TARGETS):
        out.append(set(targets))
        for i in labels[j::21]:
            out[i].add(15+j)
    A = Matrix([[int(j in row) for j in range(36)] for row in out])
    assert all(sum(A.row(i)) == 5 for i in range(36))
    assert [sum(A.col(i)) for i in range(36)] == [10]+[9]*14+[3]*2+[2]*19
    assert min((A + eye(36))**35) > 0
    assert all((A**j).trace() == 0 for j in (1,2,3))
    core = A[:15,:15]
    assert (core-core.T).rank() == 14 and (core-core.T)*Matrix.ones(15,1) == Matrix.zeros(15,1)
    p = Matrix([1]*15+[0]*21)
    assert (A-A.T)*p == Matrix([0]*15+[2]*2+[3]*19)
    assert p[0] + 3*(A.T*p)[0] == 16
    b = (A**2).applyfunc(lambda a: 1 if a else 0).multiply_elementwise(
        Matrix.ones(36) - A)
    assert sum(max(0,v) for v in (A-b).row(0)) == 5
    return [int(sum(b.row(i)))-5 for i in range(36)]


def verify(u, f):
    # Only slot masses, the seed and four height types are needed.
    assert u >= 0 and u % 2 == 0
    L = 3*u+1
    M = 36*L-5
    t = 4*M
    N = 12*t+4
    z = [M+5, M, M-5, M]
    d = [36*u+5, 36*u+10, 36*u+5, 36*u]
    assert all(3*y < x for x,y in zip(z,d))
    R = 4*t*M+M+5+36*u
    n = (3*t+1)*sum(z)
    assert n == 3*R+16
    assert all(4*t*M+z[(i+1)%4]+d[i] == R for i in range(4))
    price = [F(v,c) for v,c in zip([M-15,M-5,M-5,M-20],z)]
    assert min(price) >= 1-F(20,M) and max(price) <= 1
    drift = [z[i-1]-z[(i+1)%4] for i in range(4)]
    ext = [drift[i]+z[(i+2)%4]*price[(i+2)%4]-z[(i+1)%4]*price[(i+1)%4]
           for i in range(4)]
    assert ext == [0,-5,5,0]
    assert max(abs(price[0]*a+b-5) for a,b in zip(f,[10]+[9]*14+[3]*2+[2]*19)) <= 50
    # Type 1 is always at the top. All subsets containing it are allowed.
    upper = -25*t+10*M+50*(M+5)
    assert upper <= -100
    for mask in range(16):
        if mask & 2:
            assert sum(z[i]*ext[i] for i in range(4) if (mask>>i)&1) <= -25
    k = (R+100)**2
    s = 3*k+1
    assert s > 90*L*N
    assert s*((s-1)*upper+55*k)+((s-1)*(R+10)+k)*(2*R+10) < 0
    assert 5*(s-2) < 5*(s-1)
    # The highest type dominates the exceptional slot, whose inner
    # indegrees can exceed its internal outdegree by at most 5.
    heights = Matrix([[4*t*M+z[(i+1)%4], -z[i-1], 4*t*M] for i in range(4)])
    B = Matrix.zeros(4)
    for i in range(4):
        B[i,i], B[i,(i-1)%4] = heights[i,0], heights[i,1]
    h = B.inv() * heights[:,2]
    assert h[3] == min(h) and h[1] == max(h)
    assert (4*t+1)*M*h[0] < ((4*t+1)*M-5)*h[1]
    assert sum(z[i]*h[i] for i in range(4)) == sum(z)
    print("u", u, "n", n, "R", R, "prime order", s*n, "prefix upper", upper)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    f = seed()
    for u in (0, 2, 10, 100, 10000):
        verify(u, f)
