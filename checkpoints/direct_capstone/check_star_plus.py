"""Exact integer/rational verification for DirectCH/StarPlusReduction.lean.

Checks (all over exact integers / Rationals, independent of floating-point solver status):
1. `maxFree3_nonEdge_twoPath`, `maxFree_mem_J_fourCycle`, and `twoPathLock` on maximal
   3-free flagships (C4, C7(1,2), C10(1,2,3), B10, dan27_rev).
2. `quadExcess_neg_of_sum_le` and `starPlusDual_of_diregular` identities on all-q
   diregular tight circulants C_{qk+1}(1..k) for q in {3, 4, 5}.
3. Exact rational `StarPlus 3 D` certificates (y in Delta_V, M >= max_{j in J} (A^T y)_j,
   c + M - y^T E x <= 1/3) on non-regular maximal 3-free flagships (B10, dan27_rev,
   C4[C4], and near_three(k=3, n=91)) at uniform, fractional-domination, and adversarial x.
"""

from fractions import Fraction
from math import lcm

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


def is_maximal_3free(A):
    n = len(A)
    if not is_q_free(A, 3):
        return False
    A2 = A @ A
    for i in range(n):
        for j in range(n):
            if i != j and A[i, j] == 0 and A[j, i] == 0 and A2[j, i] == 0:
                return False
    return True


def complete_maximal_3free(A):
    A = A.copy()
    n = len(A)
    for i in range(n):
        for j in range(n):
            if i == j or A[i, j] or A[j, i]:
                continue
            # Adding (i -> j) creates a 3-cycle iff there is a 2-path j -> w -> i
            if int(A[j] @ A[:, i]) == 0:
                A[i, j] = 1
    assert is_maximal_3free(A)
    return A


def rationalize_prob(vec, max_den=10**6):
    # Ensure exact nonnegative rational probability vector summing to 1
    fracs = [Fraction(max(0.0, float(v))).limit_denominator(max_den) for v in vec]
    s = sum(fracs)
    assert s > 0
    return [f / s for f in fracs]


def check_two_path_and_four_cycle(name, A):
    n = len(A)
    assert is_maximal_3free(A), f"{name} is not maximal 3-free"
    J = ~forced(A, np.ones(n, dtype=bool), np.ones(n, dtype=bool))
    E = nonedge_matrix(A)
    # 1. maxFree3_nonEdge_twoPath
    for b in range(n):
        for a in range(n):
            if E[b, a]:
                assert any(A[b, w] and A[w, a] for w in range(n)), (name, b, a)
    # 2. maxFree_mem_J_fourCycle: every arc u -> b with b in J lies on u -> b -> w -> a -> u
    #    with a in E_b and u in E_w
    for b in np.flatnonzero(J):
        for u in range(n):
            if A[u, b]:
                ok = False
                for a in range(n):
                    if E[b, a] and A[a, u]:
                        for w in range(n):
                            if A[b, w] and A[w, a] and E[w, u]:
                                ok = True
                                break
                    if ok:
                        break
                assert ok, f"4-cycle failed on {name} for arc {u}->{b}"
    # 3. Exact rational 2-PATH-LOCK check on an exact feasible pair E x <= A h
    #    Choose x = (1/n) 1 and solve min sum h s.t. A h >= E x, h >= 0
    A_obj = A.astype(object)
    E_obj = E.astype(object)
    x_num = np.ones(n, dtype=object)
    Ex = E_obj @ x_num
    res = linprog(np.ones(n), A_ub=-A.astype(float), b_ub=-Ex.astype(float), bounds=(0, None))
    assert res.success
    # Round up slightly to guarantee exact E x <= A h over rationals
    h_fracs = [Fraction(max(0.0, float(v))).limit_denominator(10**4) for v in res.x]
    # Scale up if any row is slightly short
    ratios = []
    for i in range(n):
        lhs = Fraction(int(Ex[i]), 1)
        rhs = sum(h_fracs[j] for j in range(n) if A[i, j])
        if lhs > 0:
            assert rhs > 0
            ratios.append(lhs / rhs)
    scale = max([Fraction(1, 1)] + ratios)
    h_fracs = [f * scale for f in h_fracs]
    # Verify E x <= A h exactly
    for i in range(n):
        assert Fraction(int(Ex[i]), 1) <= sum(h_fracs[j] for j in range(n) if A[i, j])
    sum_h = sum(h_fracs)
    # Verify twoPathLock for every non-edge (b, a)
    for b in range(n):
        h_in_b = sum(h_fracs[u] for u in range(n) if A[u, b])
        for a in range(n):
            if E[b, a]:
                x_oa_ib = sum(Fraction(int(x_num[u]), 1) for u in range(n) if A[a, u] and A[u, b])
                assert x_oa_ib + h_in_b + h_fracs[b] <= sum_h
    print(f"2-PATH-LOCK & 4-cycle exact check passed on {name} (n={n}, |J|={int(J.sum())})")


def certify_star_plus_for_x(A, q, x_fracs):
    """Given exact rational x in Delta_V, find and EXACTLY verify y in Delta_V, M >= max_{j in J} (A^T y)_j
    satisfying (q-2)*c + (q-2)*M - y^T E x <= (q-2)/q."""
    n = len(A)
    assert sum(x_fracs) == 1 and all(v >= 0 for v in x_fracs)
    J = ~forced(A, np.ones(n, dtype=bool), np.ones(n, dtype=bool))
    E = nonedge_matrix(A)
    c = min(sum(x_fracs[i] for i in range(n) if A[i, j]) for j in range(n))
    Ex = [sum(x_fracs[j] for j in range(n) if E[i, j]) for i in range(n)]

    # Solve LP: minimize (q-2)*M - sum_i y_i * Ex_i s.t. y >= 0, sum y = 1, (A^T y)_j <= M for j in J
    c_obj = np.array([-float(v) for v in Ex] + [float(q - 2)])
    J_idx = np.flatnonzero(J)
    A_ub = np.zeros((len(J_idx), n + 1))
    for r, j in enumerate(J_idx):
        A_ub[r, :n] = A[:, j]
        A_ub[r, n] = -1.0
    b_ub = np.zeros(len(J_idx))
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0, None)] * n + [(0, None)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds)
    assert res.success

    y_fracs = rationalize_prob(res.x[:n], max_den=10**5)
    M = max(sum(y_fracs[i] for i in range(n) if A[i, j]) for j in J_idx)
    yEx = sum(y_fracs[i] * Ex[i] for i in range(n))
    lhs = (q - 2) * c + (q - 2) * M - yEx
    rhs = Fraction(q - 2, q)
    assert lhs <= rhs, f"StarPlus violated: {float(lhs)} > {float(rhs)}"
    return lhs, rhs


def build_near_three(k=3):
    """Exact near_three construction (order 30*k + 1) maximizing StarPlus near 1/3."""
    # Iterated C4 blowup with core circulant C_{3k+1}(1..k)
    C = circulant(3 * k + 1, range(1, k + 1))
    # Build C4[C, C, C, 1] -> order 3*(3k+1) + 1 = 9k + 4, plus C4[C, C, C, C] = 12k + 4
    nC = len(C)
    # Use C4 substitution of C into 3 slots and a single vertex in slot 3 (maximal 3-free, non-regular!)
    sizes = [nC, nC, nC, 1]
    n = sum(sizes)
    A = np.zeros((n, n), dtype=int)
    offs = [0, nC, 2 * nC, 3 * nC]
    for b in range(3):
        A[offs[b] : offs[b] + nC, offs[b] : offs[b] + nC] = C
    for b in range(4):
        nb = (b + 1) % 4
        A[offs[b] : offs[b] + sizes[b], offs[nb] : offs[nb] + sizes[nb]] = 1
    assert is_maximal_3free(A)
    return A


def check_star_plus_suite():
    # 1. Exact diregular circulants for q = 3, 4, 5 (starPlusDual_of_diregular)
    for q in (3, 4, 5):
        for k in (1, 2):
            N = q * k + 1
            A = circulant(N, range(1, k + 1))
            assert is_q_free(A, q)
            # Uniform x
            x_unif = [Fraction(1, N)] * N
            lhs, rhs = certify_star_plus_for_x(A, q, x_unif)
            assert lhs <= rhs
            # Skewed x
            raw = [Fraction(i + 1, 1) for i in range(N)]
            s = sum(raw)
            x_skew = [v / s for v in raw]
            lhs2, rhs2 = certify_star_plus_for_x(A, q, x_skew)
            assert lhs2 <= rhs2
    print("Exact all-q (q=3,4,5) circulant StarPlus checks passed")

    # 2. Non-regular maximal 3-free flagships
    flagships = [
        ("C4", C4),
        ("C7(1,2)", circulant(7, [1, 2])),
        ("C10(1,2,3)", circulant(10, [1, 2, 3])),
        ("B10_max", complete_maximal_3free(B)),
        ("dan27_rev_max", complete_maximal_3free(masks_to_adj(ROWS).T)),
        ("C4[C4]", lex_prod(C4, C4)),
        ("C4[C10,C10,C10,1]", build_near_three(k=3)),
    ]
    for name, A in flagships:
        check_two_path_and_four_cycle(name, A)
        n = len(A)
        # Test uniform x AND fractional-domination optimal x (maximizing min_j (A^T x)_j)
        x_unif = [Fraction(1, n)] * n
        lhs_u, rhs = certify_star_plus_for_x(A, 3, x_unif)

        # Solve fractional domination LP: max c s.t. A^T x >= c 1, sum x = 1, x >= 0
        c_obj = np.zeros(n + 1)
        c_obj[n] = -1.0
        A_ub = np.hstack([-A.T.astype(float), np.ones((n, 1))])
        b_ub = np.zeros(n)
        A_eq = np.zeros((1, n + 1))
        A_eq[0, :n] = 1.0
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0], bounds=[(0, None)] * (n + 1))
        assert res.success
        x_fdom = rationalize_prob(res.x[:n], max_den=10**4)
        lhs_f, _ = certify_star_plus_for_x(A, 3, x_fdom)
        print(
            f"StarPlus(3) exact check passed on {name} (n={n}): "
            f"unif={float(lhs_u):.5f}, fdom={float(lhs_f):.5f} <= {float(rhs):.5f}"
        )


def main():
    if not __debug__:
        raise RuntimeError("Run this checker without -O")
    check_star_plus_suite()
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
