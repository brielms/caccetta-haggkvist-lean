"""Check a maximal prime obstruction to a sparse square list and a full PSD repair.

Run this Python 3 file with assertions enabled. Only integer arithmetic is used.
Rows are bit masks. The least significant bit corresponds to vertex 0.
"""

from itertools import combinations

N = 27
Q = 3
V = range(N)
PAIRS = list(combinations(V, 2))
REPAIR = {(0, 20), (0, 22), (0, 24), (20, 25), (20, 26), (22, 26), (24, 26)}
ROWS = [102236286,68681980,68682232,68682736,68683744,68685760,68689792,1588992,1605120,1637376,1701888,1830912,2088960,2080769,2064387,2031623,1966095,1835039,1572927,3145728,6291456,12582912,58720256,117964799,1048574,17309568,35135360]
G = [
 [265,663,554,472,456,495,172,649,584,485,451,507,283,456,638,518,459,472,424,2516,0,9343,0,9065,0,74,0],
 [663,3835,4086,3873,3786,2981,786,2924,4157,3938,3793,3423,1524,1710,4101,3999,3831,3679,2448,53187,50498,59541,50857,59470,50638,20,0],
 [554,4086,4527,4455,4428,3572,925,2960,4538,4479,4431,3996,1915,1649,4398,4502,4444,4272,3010,60362,58324,66587,58914,66836,58418,0,0],
 [472,3873,4455,4511,4524,3692,1031,2706,4408,4509,4527,4086,2094,1476,4196,4489,4520,4369,3187,60064,58419,66247,59174,66629,58475,0,0],
 [456,3786,4428,4524,4542,3739,1094,2619,4356,4513,4544,4120,2179,1420,4123,4477,4534,4390,3276,59811,58433,66117,59226,66544,58469,0,0],
 [495,2981,3572,3692,3739,3040,970,2056,3551,3642,3737,3373,1825,1124,3345,3605,3718,3604,2649,47265,45839,54106,46321,54341,45858,0,0],
 [172,786,925,1031,1094,970,343,548,923,980,1084,1033,623,319,857,960,1059,1071,866,8226,6482,15763,6546,15566,6539,12,0],
 [649,2924,2960,2706,2619,2056,548,2384,3046,2774,2623,2390,1006,1481,3059,2859,2658,2554,1648,36391,33957,42835,34277,42990,34052,83,0],
 [584,4157,4538,4408,4356,3551,923,3046,4569,4449,4354,3977,1885,1706,4468,4487,4381,4226,2988,60410,58170,66682,58679,66828,58280,0,0],
 [485,3938,4479,4509,4513,3642,980,2774,4449,4511,4522,4050,2022,1524,4250,4501,4516,4349,3106,60144,58402,66290,59144,66655,58471,0,0],
 [451,3793,4431,4527,4544,3737,1084,2623,4354,4522,4547,4120,2168,1424,4117,4486,4538,4391,3268,59890,58444,66135,59239,66561,58484,0,0],
 [507,3423,3996,4086,4120,3373,1033,2390,3977,4050,4120,3728,1996,1316,3770,4022,4102,3980,2947,53511,52178,60062,52858,60419,52207,0,0],
 [283,1524,1915,2094,2179,1825,623,1006,1885,2022,2168,1996,1142,539,1744,1975,2137,2110,1604,23278,21726,30498,21953,30574,21733,0,0],
 [456,1710,1649,1476,1420,1124,319,1481,1706,1524,1424,1316,539,973,1745,1578,1443,1389,907,18206,15106,24811,15075,24338,15138,99,0],
 [638,4101,4398,4196,4123,3345,857,3059,4468,4250,4117,3770,1744,1745,4389,4319,4157,4016,2763,57866,55536,64167,55990,64317,55673,0,0],
 [518,3999,4502,4489,4477,3605,960,2859,4487,4501,4486,4022,1975,1578,4319,4504,4489,4312,3067,60285,58377,66471,59041,66764,58459,0,0],
 [459,3831,4444,4520,4534,3718,1059,2658,4381,4516,4538,4102,2137,1443,4157,4489,4531,4381,3229,59975,58437,66188,59213,66595,58483,0,0],
 [472,3679,4272,4369,4390,3604,1071,2554,4226,4349,4391,3980,2110,1389,4016,4312,4381,4242,3158,57590,56253,63991,57013,64398,56286,0,0],
 [424,2448,3010,3187,3276,2649,866,1648,2988,3106,3268,2947,1604,907,2763,3067,3229,3158,2296,39350,37873,46427,38197,46571,37878,0,0],
 [2516,53187,60362,60064,59811,47265,8226,36391,60410,60144,59890,53511,23278,18206,57866,60285,59975,57590,39350,745491,715404,869293,727675,870262,716908,102,782],
 [0,50498,58324,58419,58433,45839,6482,33957,58170,58402,58444,52178,21726,15106,55536,58377,58437,56253,37873,715404,702498,830273,723208,826573,705816,473,85],
 [9343,59541,66587,66247,66117,54106,15763,42835,66682,66290,66135,60062,30498,24811,64167,66471,66188,63991,46427,869293,830273,993097,839702,996444,830973,0,283],
 [0,50857,58914,59174,59226,46321,6546,34277,58679,59144,59239,52858,21953,15075,55990,59041,59213,57013,38197,727675,723208,839702,744437,835794,726752,512,0],
 [9065,59470,66836,66629,66544,54341,15566,42990,66828,66655,66561,60419,30574,24338,64317,66764,66595,64398,46571,870262,826573,996444,835794,1000001,827627,317,4],
 [0,50638,58418,58475,58469,45858,6539,34052,58280,58471,58484,52207,21733,15138,55673,58459,58483,56286,37878,716908,705816,830973,726752,827627,709136,470,26],
 [74,20,0,0,0,0,12,83,0,0,0,0,0,99,0,0,0,0,0,102,473,0,512,317,470,37,4],
 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,782,85,283,0,4,26,4,1]]


def graph():
    # Replace vertex 0 of the seven-vertex circulant with a 19-vertex
    # circulant. The outer vertices 1 through 6 have labels 19 through 24.
    def host(i):
        return 18 + i

    def outer(i):
        j = i % 7
        return {host(j)} if j else set(range(19))

    out = [{(i + t) % 19 for t in range(1, 7)} | {host(1), host(2)}
           for i in range(19)]
    out += [outer(i + 1) | outer(i + 2) for i in range(1, 7)]
    out[host(6)].remove(0)
    z, y = 25, 26
    block = set(range(7, 13))
    out += [block | {host(1), host(6)}, block | {host(1), host(2), z}]
    for i in {0, host(4), host(5)}:
        out[i].add(z)
    for i in set(range(7)) | {host(5)}:
        out[i].add(y)
    assert [sum(1 << j for j in S) for S in out] == ROWS
    return out


def check_graph(out):
    incoming = [{i for i in V if j in out[i]} for j in V]
    for i in V:
        first = out[i]
        second = set().union(*(out[j] for j in first))
        assert i not in first and first.isdisjoint(incoming[i])
        assert second.isdisjoint(incoming[i])
        # Either an arc is already present or adding its reverse creates
        # a directed cycle of length at most three.
        assert {i} | first | second | incoming[i] == set(V)
        seen = {i}
        while len(seen) != N:
            enlarged = seen | set().union(*(out[j] for j in seen))
            assert seen < enlarged
            seen = enlarged

    for i, j in PAIRS:
        for family in (out, incoming):
            assert family[i] - family[j] and family[j] - family[i]
        # A module containing i and j must also contain every label that
        # distinguishes any two of its members, in either direction.
        forced = {i, j}
        todo = [j]
        while todo:
            k = todo.pop()
            new = ((out[i] ^ out[k]) | (incoming[i] ^ incoming[k])) - forced
            forced.update(new)
            todo.extend(new)
        assert len(forced) == N


def combine(v, w, a=1, b=-1):
    return tuple(a * x + b * y for x, y in zip(v, w))


def square_rows(A):
    E = [tuple(int(i == j) for j in V) for i in V]
    for i in V:
        yield E[i]
        yield A[i]
        for k in V:
            yield combine(A[i], E[k], Q, 1)
            yield combine(A[i], E[k], Q, -1)
    for i, j in PAIRS:
        d = combine(A[i], A[j])
        e = combine(E[i], E[j])
        yield d
        yield e
        yield combine(d, e, Q, 1)
        for k in V:
            yield combine(d, E[k], Q, 1)
            yield combine(d, E[k], Q, -1)


def scaled_matrix(A):
    # This is (N - 1) times the target matrix.
    col = list(zip(*A))
    deg = [sum(c) for c in col]
    return [[Q**2 * ((N - 1) * sum(x * y for x, y in zip(col[i], col[j]))
                    - deg[i] * deg[j]) + (N - 1) * (i != j)
             for j in V] for i in V]


def check_separator(A, M):
    assert len(G) == N and all(len(r) == N for r in G)
    assert all(type(v) is int and v >= 0 for row in G for v in row)
    assert all(G[i][j] == G[j][i] for i, j in PAIRS)

    def value(v):
        support = [(i, a) for i, a in enumerate(v) if a]
        return sum(a * b * G[i][j] for i, a in support for j, b in support)

    low = min(value(v) for v in square_rows(A))
    gap = sum(M[i][j] * G[i][j] for i in V for j in V)
    positive = sum(G[i][j] for i in V for j in V if i != j)
    load = value(tuple(map(sum, zip(*A)))) - (N - 1) * sum(map(value, A))
    assert (low, positive, load, gap) == (1, 35887696, 103684521, -80593)
    assert gap == (N - 1) * positive - Q**2 * load
    # Every listed square and every nonnegative matrix pairs nonnegatively
    # with G. Their nonnegative sums cannot equal the target.
    # G is not PSD, so this separation applies only to the listed squares.
    assert min(G[i][i] * G[j][j] - G[i][j]**2 for i, j in PAIRS) == -15325444222
    print("Sparse square minimum", low, "and scaled target pairing", gap)


def check_repair(M):
    # Subtract a symmetric binary correction on seven unordered pairs.
    assert REPAIR <= set(PAIRS)
    H = [row[:] for row in M]
    for i, j in REPAIR:
        H[i][j] -= N - 1
        H[j][i] -= N - 1

    # Fraction-free elimination without row exchanges. Successive pivots
    # are leading principal minors. Their strict signs certify positive
    # definiteness by Sylvester's criterion.
    prev = 1
    for k in V:
        pivot = H[k][k]
        assert pivot > 0
        for i in range(k + 1, N):
            for j in range(k + 1, N):
                num = H[i][j] * pivot - H[i][k] * H[k][j]
                H[i][j], remainder = divmod(num, prev)
                assert remainder == 0
        prev = pivot
    print("Binary repair verified on", len(REPAIR), "pairs")
    assert prev == 798633187987909622290722860818933950629751699603837681664
    print("Scaled residual determinant", prev)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificate")
    out = graph()
    check_graph(out)
    print("Maximal, prime, strong, 3-free and both antichains verified")
    A = [tuple(int(j in row) for j in V) for row in out]
    target = scaled_matrix(A)
    check_separator(A, target)
    check_repair(target)
