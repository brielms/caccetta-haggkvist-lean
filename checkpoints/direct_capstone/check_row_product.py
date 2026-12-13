"""Exact row-product checks using only Python integers. Run on Colab."""

MASKS = (106510, 111108, 46592, 102406, 69643, 31, 2465, 65593, 176,
         19904, 2512, 440, 57920, 20224, 3424, 26368, 61444)
N = len(MASKS)
X = (59, 33, 1, 1, 65, 41, 17, 7, 64, 5, 24, 9, 26, 19, 24, 90, 2)
D = (29, 10, 18, 15, 120, 10, 10, 15, 45, 37, 11, 10, 40, 21, 19, 30, 10)
# Upper triangle of a symmetric nonnegative matrix in coordinates
# (x_0, ..., x_16, t, t-(Fx)_0, ..., t-(Fx)_16).
ENTRIES = ((2, 4, 94), (2, 15, 47), (3, 15, 14), (4, 17, 138),
           (4, 34, 3), (11, 26, 6), (15, 17, 56), (15, 21, 10),
           (15, 34, 2))


def arc(i, j):
    return (MASKS[i] >> j) & 1


def graph_checks():
    V = range(N)
    for i in V:
        assert not arc(i, i)
        for j in V:
            if i == j:
                continue
            walk = any(arc(j, k) and arc(k, i) for k in V)
            if arc(i, j):
                assert not arc(j, i) and not walk
            else:
                assert arc(j, i) or walk
        reached = {i}
        for _ in V:
            reached |= {j for j in V if any(arc(k, j) for k in reached)}
        assert len(reached) == N
        # Close every pair under vertices distinguishing two members.
        for j in range(i):
            block = {i, j}
            while True:
                new = {k for k in V if k not in block and
                       any((arc(k, i), arc(i, k)) != (arc(k, l), arc(l, k))
                           for l in block)}
                if not new:
                    break
                block |= new
            assert len(block) == N


def slacks(x, t):
    b, c = [], []
    for i in range(N):
        out = sum(x[j] for j in range(N) if arc(i, j))
        inc = sum(x[j] for j in range(N) if arc(j, i))
        b.append(t + sum(x) - x[i] - 2*out - inc)
        c.append(t + sum(x) - x[i] - 3*out)
    return b, c


def residual(v):
    x, t = v[:-1], v[-1]
    b, c = slacks(x, t)
    z = list(v) + b
    # Certificate uses d = 2D, W symmetric, gap multipliers zero.
    return (2 * sum(d*i*j for d, i, j in zip(D, b, c))
            - 2 * sum(w*z[i]*z[j] for i, j, w in ENTRIES))


def positive_definite():
    # Polarization gives twice the residual matrix. Fraction-free
    # elimination gives its leading principal minors without pivoting.
    m = N + 1
    unit = [[int(i == j) for j in range(m)] for i in range(m)]
    A = [[residual([x+y for x, y in zip(u, v)]) - residual(u) - residual(v)
          for v in unit] for u in unit]
    old = 1
    for k in range(m):
        pivot = A[k][k]
        assert pivot > 0
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                A[i][j], rem = divmod(pivot*A[i][j] - A[i][k]*A[k][j], old)
                assert rem == 0
        old = pivot
    return old


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    graph_checks()
    assert len(X) == len(D) == N and min(X) > 0 and min(D) > 0
    assert all(0 <= i < j < 2*N+1 and w > 0 for i, j, w in ENTRIES)
    b, c = slacks(X, 1)
    assert min(b) >= 1 and sum(X) == 487
    assert sum(i*j for i, j in zip(b, c)) == -464
    assert any(i*j > 0 for i, j in zip(b, c))
    print("Unweighted score -464. Positive leading minors", N+1)
    print("Determinant of twice the residual", positive_definite())


if __name__ == "__main__":
    main()
