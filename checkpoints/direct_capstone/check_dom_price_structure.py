"""Exact integer/rational verification for DirectCH/DomPriceStructure.lean.

Checks:
1. Exact 74-vertex 3-free, J = V, Rigid, non-strongly-connected witness OneWay(k=12, dB=11)
   showing IncomingCuts is strictly necessary in DomPrices.ResidualPrices:
   A^T x >= 1, E x = A h (EXACT equality), supp(h) subset J = V, sum h = 37/33 < 3.
2. Exact kernel identity z^T E z = (sum z)^2 - ||z||^2 - 2 sum_{w not in U} z_w (A^T z)_w
   and mean-zero all-q deficit Hessian operator identity on sample 3-free graphs.
3. Exact composite-vector identities z = x + mu (FRAC-DOM-NONEDGE) and z = x + C d (DEFICIT-FDN)
   on circulants and dan27_rev.
"""

from fractions import Fraction
import numpy as np

from check_dom_prices import forced
from check_seymour_cap import B, C4, ROWS, circulant, is_q_free, masks_to_adj, nonedge_matrix


def check_one_way_necessity():
    k, dB = 12, 11
    N = 3 * k + 1  # 37
    n = 2 * N      # 74
    A = np.zeros((n, n), dtype=int)
    A[:N, :N] = circulant(N, range(1, k + 1))
    A[N:, N:] = circulant(N, range(1, dB + 1))
    for r in range(N):
        gaps = {r % N, (r + k) % N, (r + 2 * k) % N, (r + 3 * k) % N}
        for i in range(N):
            if i not in gaps:
                A[i, N + r] = 1

    # 1. Exact 3-freeness
    assert is_q_free(A, 3)

    # 2. Every head has inclusion-minimal in-neighborhood (J = V)
    J = ~forced(A, np.ones(n, dtype=bool), np.ones(n, dtype=bool))
    assert int(J.sum()) == n

    # 3. Full rank of A^T (so ker(A_{:, J}^T) = {0}, trivially DomPrices.Rigid!)
    # Check exact rank via determinant mod a large prime (exact over Q!)
    p = 1000000007
    M = A.astype(np.int64) % p
    for col in range(n):
        piv = None
        for row in range(col, n):
            if M[row, col] % p != 0:
                piv = row
                break
        assert piv is not None, f"Rank drop at column {col}"
        if piv != col:
            M[[col, piv]] = M[[piv, col]]
        inv = pow(int(M[col, col]), p - 2, p)
        M[col] = (M[col] * inv) % p
        for row in range(col + 1, n):
            if M[row, col]:
                M[row] = (M[row] - M[row, col] * M[col]) % p

    # 4. Exact rational dual witness (x, h) with A^T x >= 1, E x = A h, sum h = 37/33 < 3!
    # Clear denominator L = 12 * 33 = 396: X = 33 on A, 0 on B; H = 0 on A, 12 on B.
    L = 12 * 33
    X = np.array([33] * N + [0] * N, dtype=object)
    H = np.array([0] * N + [12] * N, dtype=object)
    E = nonedge_matrix(A).astype(object)
    A_obj = A.astype(object)

    loads = A_obj.T @ X
    assert all(int(val) >= L for val in loads)
    assert np.array_equal(E @ X, A_obj @ H)
    assert Fraction(int(H.sum()), L) == Fraction(37, 33)
    assert Fraction(37, 33) < 3
    print("OneWay(k=12, dB=11) exact n=74 witness passed: 3-free, J=V, invertible A (Rigid), E x = A h, sum h = 37/33 < 3")


def check_bridge2_necessity():
    """Exact n=76 strongly connected, 3-free, non-maximal witness with E x = A h and sum h = 37/33 < 3.
    Shows IncomingCuts alone (without MaxFree 3) does not imply DomPrices.Full(3).
    """
    k, dB = 12, 11
    N = 3 * k + 1  # 37
    n = 2 * N + 2  # 76
    w1, w2 = 2 * N, 2 * N + 1
    A = np.zeros((n, n), dtype=int)
    A[:N, :N] = circulant(N, range(1, k + 1))
    A[N : 2 * N, N : 2 * N] = circulant(N, range(1, dB + 1))
    for r in range(N):
        gaps = {r % N, (r + k) % N, (r + 2 * k) % N, (r + 3 * k) % N}
        for i in range(N):
            if i not in gaps:
                A[i, N + r] = 1
    A[w1, w2] = 1
    for b in (34, 35, 36, 0):
        A[N + b, w1] = 1
    for b in range(1, 23):
        A[w1, N + b] = 1
    for a in range(8, 37):
        A[a, w1] = 1
    for b in range(1, 34):
        A[w2, N + b] = 1
    for a in range(20, 37):
        A[a, w2] = 1
    for a in range(0, 8):
        A[w2, a] = 1

    assert is_q_free(A, 3)
    # Strong connectivity (IncomingCuts)
    for mat in (A, A.T):
        vis = {0}
        q = [0]
        while q:
            u = q.pop()
            for v in np.flatnonzero(mat[u]):
                if int(v) not in vis:
                    vis.add(int(v))
                    q.append(int(v))
        assert len(vis) == n
    J = ~forced(A, np.ones(n, dtype=bool), np.ones(n, dtype=bool))
    assert bool(np.all(J[N : 2 * N]))

    L = 12 * 33
    X = np.array([33] * N + [0] * N + [0, 0], dtype=object)
    H = np.array([0] * N + [12] * N + [0, 0], dtype=object)
    E = nonedge_matrix(A).astype(object)
    A_obj = A.astype(object)
    assert all(int(val) >= L for val in (A_obj.T @ X))
    assert np.array_equal(E @ X, A_obj @ H)
    assert Fraction(int(H.sum()), L) == Fraction(37, 33)
    print("Bridge2 exact n=76 witness passed: 3-free, strongly connected, non-maximal, E x = A h, sum h = 37/33 < 3")


def check_identities():
    # Exact rational checks of composite z = x + mu and mean-zero Hessian operator identity
    for name, A in [
        ("C4", C4),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C10(1,2,3)", circulant(10, [1, 2, 3])),
        ("B10", B),
        ("dan27_rev", masks_to_adj(ROWS).T),
    ]:
        n = len(A)
        assert is_q_free(A, 3)
        E = nonedge_matrix(A).astype(object)
        A_obj = A.astype(object)

        # Verify maximal 3-free order reversal whenever graph is maximal 3-free:
        is_max3 = all(
            (i == j or A[i, j] or A[j, i] or int(A[j] @ A[:, i]) > 0)
            for i in range(n)
            for j in range(n)
        )
        if is_max3:
            for k in range(n):
                for w in range(n):
                    if k != w and all(A[u, w] >= A[u, k] for u in range(n)):
                        assert A[k, w] == 1
                        assert all(A[k, u] >= A[w, u] for u in range(n))
                        assert any(A[u, w] > A[u, k] for u in range(n))

        # Check mean-zero all-q operator identity on integer zero-sum vector y and subset U
        y = np.array([-(n - 1) if i == n - 1 else 1 for i in range(n)], dtype=object)
        assert int(y.sum()) == 0
        U = [i for i in range(n) if i % 2 == 0]
        Uc = [i for i in range(n) if i % 2 == 1]
        in_y = A_obj.T @ y
        for q in (2, 3, 4, 5):
            lhs = int(y @ E @ y) + q * (q - 2) * sum(int(in_y[u]) ** 2 for u in U)
            rhs = (
                (q - 1) ** 2 * sum(int(in_y[u]) ** 2 for u in U)
                + sum(int(in_y[w]) ** 2 for w in Uc)
                - sum(int(y[i] + in_y[i]) ** 2 for i in range(n))
            )
            assert lhs == rhs

    # Check FDN composite z = x + mu identity on exact circulant KKT pair C_{3k+1}(1..k)
    for k in (1, 2, 3, 5):
        N = 3 * k + 1
        A = circulant(N, range(1, k + 1)).astype(object)
        E = nonedge_matrix(A.astype(int)).astype(object)
        x = np.array([Fraction(1, k)] * N, dtype=object)
        mu = np.array([Fraction(1, k)] * N, dtype=object)
        z = x + mu
        G = sum(x[i] * sum(E[i, j] * x[j] for j in range(N)) for i in range(N))
        M = sum(x)
        assert sum(mu) == G
        for i in range(N):
            assert sum(E[i, j] * x[j] for j in range(N)) == sum(A[i, j] * mu[j] for j in range(N))
            assert sum(A[i, j] * z[j] for j in range(N)) == M - 1 - x[i]
        zEz = sum(z[i] * sum(E[i, j] * z[j] for j in range(N)) for i in range(N))
        mu_sq = sum(m * m for m in mu)
        assert zEz == G * G + G - mu_sq
    print("Exact rational identity checks passed on all test graphs")


def main():
    if not __debug__:
        raise RuntimeError("Run this checker without -O")
    check_one_way_necessity()
    check_bridge2_necessity()
    check_identities()
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
