"""Exact controls for RectangleLiteral and RectangleDeletion. Run on Colab."""

from itertools import combinations


def decode(rows):
    return [{i for i in range(len(rows)) if r >> i & 1} for r in rows]


def step(A, S):
    return set().union(*(A[i] for i in S))


def reach(A, S):
    return S | step(A, S) | step(A, step(A, S))


def check_graph(A):
    V = set(range(len(A)))
    for i, out in enumerate(A):
        assert i not in reach(A, out)
        assert reach(A, {i}) == V - {j for j in V if i in A[j]}
        seen = {i}
        for _ in V:
            seen |= step(A, seen)
        assert seen == V


def mass(p, S):
    return sum(p[i] for i in S)


def check_pack(A, p):
    V = set(range(len(p)))
    assert min(p) >= 0 and sum(p) > 0
    for out in A:
        for k in range(len(out)+1):
            for heads in combinations(out, k):
                T = set(heads)
                S = {i for i in V if T <= A[i]}
                assert V - S == reach(A, T)
                assert mass(p, S) + 3*mass(p, T) <= sum(p)
                assert 3*mass(p, T) <= mass(p, reach(A, T))


def six():
    A = decode([2, 48, 17, 33, 8, 4])
    check_graph(A)
    p = [2, 1, 3, 3, 0, 0]
    assert all(3*mass(p, S) <= mass(p, reach(A, S)) for S in A)
    assert all({0} <= A[i] for i in (2, 3))
    assert 3*p[0] - mass(p, reach(A, {0})) == 3
    assert p[2] + p[3] + 3*p[0] == sum(p) + 3
    check_pack(A, [0, 1, 1, 1, 0, 0])
    print("n=6 full rows pass, a subset loses three")


def nine():
    A = decode([386, 324, 392, 257, 42, 269, 428, 16, 128])
    check_graph(A)
    p = [3, 0, 0, 0, 1, 0, 3, 2, 0]
    assert all(p[i] + 3*mass(p, S) <= sum(p) for i, S in enumerate(A))
    assert 3*mass(p, A[8]) - mass(p, reach(A, A[8])) == 3
    check_pack(A, [1, 0, 0, 0, 1, 0, 1, 0, 0])
    print("n=9 shifted rows pass, the positive ball loses three")


def triangle_control():
    A = decode([130816, 433921, 290689, 233221, 240449, 30477, 355105,
                317201, 261632, 523264, 116817920, 116477952, 116556800,
                116721664, 83006464, 116793344, 116413440, 133439488,
                133695488, 511, 34078974, 72876154, 43516028, 35127518,
                67633279, 17301758, 5243134])
    assert all(len(S) == 9 for S in A)
    assert any(i in step(A, step(A, S)) for i, S in enumerate(A))
    U = set(range(len(A))) - {7, 9, 21}
    P = {j: {i for i in U if j in A[i]} for j in U}
    old = [1 + 3*len(A[i] & U) for i in U]
    new = [sum(P[j] <= P[i] for j in U) + 3*len(A[i] & U) for i in U]
    assert min(old) == 22 and len(U) == 24 and min(new) == 25
    print("triangle control on 24 retained vertices", min(old), min(new))


if __name__ == "__main__":
    six()
    nine()
    triangle_control()
