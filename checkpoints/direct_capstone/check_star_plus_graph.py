"""Exact integer/rational verification for DirectCH/StarPlusGraph.lean.

Checks (all over exact integers / Rationals, independent of floating-point solver status):
1. Exact rational `StarPlusGraph 3 D` certificates (y, p in Delta_V, M >= max_{j in J} (A^T y)_j,
   (E y)_i - (A p)_i >= M - 1/3 for all i) on all maximal 3-free flagships (C4, C7(1,2),
   C10(1,2,3), B10_max, dan27_rev_max, dan27_max, C4[C4], C4[C10,C10,C10,1]).
2. Exact rational `maxFree3_j_triangle_unlock` (J-TRIANGLE-UNLOCK) check at every b in J
   on every flagship.
3. Exact `maxFree_J_subset_of_oneWayCut` check on maximal 3-free one-way joins (C4 -> C7)
   and `maxFree_forcedSlack_delete_feasible` check on forced-slack deletions.
4. Exact `fdn_composite_gap_identity` check on C_{3k+1}(1..k).
"""

from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

from check_dom_prices import forced
from check_seymour_cap import (
    B,
    C4,
    ROWS,
    circulant,
    is_q_free,
    lex_prod,
    masks_to_adj,
    nonedge_matrix,
)
from check_star_plus import (
    build_near_three,
    complete_maximal_3free,
    is_maximal_3free,
    rationalize_prob,
)


def certify_star_plus_graph(name, A, q=3):
    """Find and EXACTLY verify a rational StarPlusGraph q D certificate (y, p in Delta_V)."""
    n = len(A)
    assert is_q_free(A, q)
    E = nonedge_matrix(A)
    Af = A.astype(float)
    Ef = E.astype(float)
    J = np.flatnonzero(~forced(A, np.ones(n, dtype=bool), np.ones(n, dtype=bool)))

    # Solve exact LP: minimize (q-2)*M - beta s.t. y, p in Delta_V, (A^T y)_J <= M, E y - (q-2) A p >= beta 1
    c = np.zeros(2 * n + 2)
    c[2 * n] = float(q - 2)
    c[2 * n + 1] = -1.0
    A_ub = np.zeros((len(J) + n, 2 * n + 2))
    for r, j in enumerate(J):
        A_ub[r, :n] = Af[:, j]
        A_ub[r, 2 * n] = -1.0
    A_ub[len(J) :, :n] = -Ef
    A_ub[len(J) :, n : 2 * n] = (q - 2) * Af
    A_ub[len(J) :, 2 * n + 1] = 1.0
    b_ub = np.zeros(len(J) + n)
    A_eq = np.zeros((2, 2 * n + 2))
    A_eq[0, :n] = 1.0
    A_eq[1, n : 2 * n] = 1.0
    res = linprog(
        c,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=[1.0, 1.0],
        bounds=[(0, None)] * (2 * n + 1) + [(None, None)],
    )
    assert res.success, f"LP failed on {name}: {res.message}"

    y_f = rationalize_prob(res.x[:n], max_den=10**5)
    p_f = rationalize_prob(res.x[n : 2 * n], max_den=10**5)
    M = max(sum(y_f[i] for i in range(n) if A[i, j]) for j in J)
    min_row = min(
        sum(y_f[j] for j in range(n) if E[i, j])
        - (q - 2) * sum(p_f[j] for j in range(n) if A[i, j])
        for i in range(n)
    )
    gap = (q - 2) * (M - Fraction(1, q))
    assert gap <= min_row, f"StarPlusGraph failed on {name}: {float(gap)} > {float(min_row)}"
    print(
        f"StarPlusGraph({q}) exact cert passed on {name:20s} (n={n:2d}, |J|={len(J):2d}): "
        f"M={float(M):.5f}, rhs-lhs={float(min_row - gap):.5f} >= 0"
    )


def check_j_triangle_unlock(name, A):
    """Exact verification of maxFree3_j_triangle_unlock for every b in J."""
    n = len(A)
    assert is_maximal_3free(A)
    E = nonedge_matrix(A)
    J = np.flatnonzero(~forced(A, np.ones(n, dtype=bool), np.ones(n, dtype=bool)))
    x = [Fraction(1, n)] * n
    c = min(sum(x[i] for i in range(n) if A[i, j]) for j in range(n))
    assert c > 0
    for b in J:
        Ib = [v for v in range(n) if A[v, b]]
        xEb = sum(x[v] for v in range(n) if E[b, v])
        found = False
        for a in range(n):
            if E[b, a]:
                for w in range(n):
                    if A[b, w] and A[w, a]:
                        xEa_Ib = sum(x[v] for v in Ib if E[a, v])
                        xEw_Ib = sum(x[v] for v in Ib if E[w, v])
                        if c <= xEb + xEa_Ib + xEw_Ib:
                            found = True
                            break
            if found:
                break
        assert found, f"J-TRIANGLE-UNLOCK failed on {name} at b={b}"
    print(f"J-TRIANGLE-UNLOCK exact check passed on {name:20s} (all {len(J)} vertices in J)")


def check_scc_collapse_and_forced_delete():
    # Maximal 3-free one-way join C4 -> C7(1,2)
    A1 = C4
    A2 = circulant(7, [1, 2])
    n1, n2 = len(A1), len(A2)
    A = np.zeros((n1 + n2, n1 + n2), dtype=int)
    A[:n1, :n1] = A1
    A[n1:, n1:] = A2
    A[:n1, n1:] = 1
    assert is_maximal_3free(A)
    J = np.flatnonzero(~forced(A, np.ones(n1 + n2, dtype=bool), np.ones(n1 + n2, dtype=bool)))
    assert set(J.tolist()) == set(range(n1)), f"Expected J = C4, got {J}"

    # Verify maxFree_forcedSlack_delete_feasible at j = n1 (in C7, forced slack by k = 0 in C4)
    x = [Fraction(1, 1)] * n1 + [Fraction(1, 2)] * n2
    assert all(sum(x[i] for i in range(n1 + n2) if A[i, w]) >= 1 for w in range(n1 + n2))
    j, k = n1, 0
    x_del = [x[i] + (x[j] if i == k else 0) for i in range(n1 + n2) if i != j]
    verts = [i for i in range(n1 + n2) if i != j]
    assert sum(x_del) == sum(x)
    for idx_w, w in enumerate(verts):
        load = sum(x_del[idx_u] for idx_u, u in enumerate(verts) if A[u, w])
        assert load >= 1
    print("All-q SCC collapse (J subset S) and forced-slack deletion checks passed")


def check_composite_gap_identity():
    for k in (1, 2, 3, 5):
        N = 3 * k + 1
        A = circulant(N, range(1, k + 1))
        E = nonedge_matrix(A)
        x = [Fraction(1, k)] * N
        mu = [Fraction(1, k)] * N
        z = [x[i] + mu[i] for i in range(N)]
        X = sum(x)
        H = sum(x[i] * sum(E[i, j] * x[j] for j in range(N)) for i in range(N))
        Sx = sum(x[i] * (sum(x[u] for u in range(N) if A[u, i]) - 1) for i in range(N))
        lhs = sum(z[i] * sum(E[i, j] * z[j] for j in range(N)) for i in range(N)) - sum(
            z[i] * sum(A[i, j] * z[j] for j in range(N)) for i in range(N)
        )
        rhs = (H + 1) * (H - X) - Sx + sum(x[i] * mu[i] for i in range(N)) - sum(
            mu[i] * mu[i] for i in range(N)
        )
        assert lhs == rhs
    print("Exact composite-vector gap identity passed on C_{3k+1}(1..k)")


def main():
    if not __debug__:
        raise RuntimeError("Run this checker without -O")
    flagships = [
        ("C4", C4),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C10(1,2,3)", circulant(10, [1, 2, 3])),
        ("B10_max", complete_maximal_3free(B)),
        ("dan27_rev_max", complete_maximal_3free(masks_to_adj(ROWS).T)),
        ("dan27_max", complete_maximal_3free(masks_to_adj(ROWS))),
        ("C4[C4]", lex_prod(C4, C4)),
        ("C4[C10,C10,C10,1]", build_near_three(k=3)),
    ]
    for name, A in flagships:
        certify_star_plus_graph(name, A, 3)
        check_j_triangle_unlock(name, A)
    for N, k in [(5, 1), (9, 2), (13, 3)]:
        certify_star_plus_graph(f"C{N}(1..{k})", circulant(N, range(1, k + 1)), 4)
    check_scc_collapse_and_forced_delete()
    check_composite_gap_identity()
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
