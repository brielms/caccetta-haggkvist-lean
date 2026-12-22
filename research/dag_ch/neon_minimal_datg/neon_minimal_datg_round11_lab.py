"""
Neon XHigh Finite-Minimal CH3 Closer — Round 11 Verification Lab.

Standalone, deterministic, exact rational / LP / MILP / exhaustive-Pfaffian verification of:
  Section 1: Theorem R11-1 — lambda-Weighted Zero-Blowup Shell-Difference Theorem
             (Theorem R10-2 plugged into Neon #1's Theorem 54A r^+ reflexive pruning) + exact 0 on C_{3k+1}^{1..k}.
  Section 2: Theorem R11-2 & Barrier R11-2 — 3-Set (P, M, Q) Factor-2 Gain Formula for Theorem R10-3
             on ((r^+)^2, r) with (alpha=1, beta=2) AND exact seed-collapse / intertwining impossibility.
  Section 3: Theorem R11-3 — Exact alpha -> infinity Perturbation Law for alpha-DD-SNC
             (lim_{alpha->inf} val(alpha(A-A^T) + (A-N2)) == x_inf^T(A-N2)x_inf),
             Fisher-Balanced King Theorem on tournaments, Weighted Tournament alpha-DD-SNC,
             D_alt(k, m_a, m_b) exact k(m_a-m_b)^2 law, and k-regular TF Staircase C_4[T_k].
  Section 4: Theorem R11-4 & Barrier R11-1 — Exact 4-Cycle AM-GM Preservation (n = 4) vs
             Exact 5-Vertex K_3-Free Integer Kill of Abstract Hereditary-OAI => DD-SNC on C_5
             (a=[4,2,2,2,4], b+2=[0,0,0,0,4], b+3=[4,1,2,0,1]: hereditary val(A-B)=0, val(2A-A^T-B)=+4/45 > 0!).
  Section 5: Conjecture EM-SNC (Weighted Fisher Mean-SNC / Eulerian Mean-SNC) — Exhaustive
             Pfaffian audit of all 3^10 = 59,049 5-vertex oriented graphs (508 full-support Fisher graphs)
             plus non-convex interior alpha-bulge audit on A12.
"""

from fractions import Fraction
from itertools import combinations
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds


def game_val(M):
    n = M.shape[0]
    c = np.zeros(n + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-M, np.ones((n, 1))])
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success, res.message
    return float(res.x[-1]), res.x[:n]


def N2_mat(A):
    n = A.shape[0]
    A2 = ((A @ A) > 0).astype(float)
    return A2 * (1.0 - A) * (1.0 - np.eye(n))


def circulant(n, S):
    A = np.zeros((n, n), dtype=int)
    for i in range(n):
        for s in S:
            A[i, (i + s) % n] = 1
    return A


def is_tf(A):
    B = (A > 1e-12).astype(int)
    return int(np.sum(B * (B @ B).T)) == 0 and int(np.sum(B * B.T)) == 0


def left_img(r, P, n):
    return {(i, j) for (p, j) in P for i in range(n) if r[p, i]}


def right_img(r, Q, n):
    return {(i, j) for (i, s) in Q for j in range(n) if r[s, j]}


def weighted_prune_tu(r1, r2, R_set, C_set, n, alpha, beta):
    """Exact integral (alpha, beta)-weighted pruning via TU bipartite vertex cover (Theorem R10-2)."""
    R = sorted(R_set)
    C = sorted(C_set)
    Z = sorted({(i, j) for (p, j) in R for (i, s) in C if r1[p, i] and r2[s, j]})
    H = sorted({(p, s) for (p, j) in R for (i, s) in C if r1[p, i] and r2[s, j]})
    if not Z:
        return set(R), set(C), Z, H
    z_i = {z: k for k, z in enumerate(Z)}
    conf = [(ir, ic) for ir, (p, j) in enumerate(R) for ic, (i, s) in enumerate(C) if r1[p, i] and r2[s, j]]
    lcov = [(ir, z_i[(i, j)]) for ir, (p, j) in enumerate(R) for i in range(n) if r1[p, i] and (i, j) in z_i]
    rcov = [(z_i[(i, j)], ic) for ic, (i, s) in enumerate(C) for j in range(n) if r2[s, j] and (i, j) in z_i]
    nR, nC, nZ = len(R), len(C), len(Z)
    nV = nR + nC + 2 * nZ
    w = np.concatenate([alpha * np.ones(nR), beta * np.ones(nC), alpha * np.ones(nZ), alpha * np.ones(nZ)])
    nE = len(conf) + len(lcov) + len(rcov)
    M_inc = np.zeros((nE, nV))
    row_k = 0
    for ir, ic in conf:
        M_inc[row_k, ir] = 1.0
        M_inc[row_k, nR + ic] = 1.0
        row_k += 1
    for ir, iz in lcov:
        M_inc[row_k, ir] = 1.0
        M_inc[row_k, nR + nC + iz] = 1.0
        row_k += 1
    for iz, ic in rcov:
        M_inc[row_k, nR + nC + nZ + iz] = 1.0
        M_inc[row_k, nR + ic] = 1.0
        row_k += 1
    res = milp(c=w, integrality=np.ones(nV), bounds=Bounds(0, 1), constraints=LinearConstraint(M_inc, 1.0, np.inf))
    assert res.success and res.fun <= alpha * nZ + beta * len(H) + 1e-7
    y = np.round(res.x).astype(int)
    Rp = {R[ir] for ir in range(nR) if y[ir] == 0}
    Cp = {C[ic] for ic in range(nC) if y[nR + ic] == 0}
    return Rp, Cp, Z, H


# =============================================================================
# SECTION 1: Theorem R11-1 — lambda-Weighted Zero-Blowup Shell-Difference Theorem
# =============================================================================
def section1_lambda_reflexive_pruning():
    print("=== SECTION 1: THEOREM R11-1 (lambda-WEIGHTED ZERO-BLOWUP SHELL-DIFFERENCE THEOREM) ===")
    rng = np.random.default_rng(1101)

    # 1A: Exact fixed point and exact 0 shell-difference on C_{3k+1}^{1..k} for k = 1, 2, 3 and lambda = 1/2, 1, 2, 3
    for k in [1, 2, 3]:
        n = 3 * k + 1
        A = circulant(n, list(range(1, k + 1)))
        rp = np.maximum(A, np.eye(n, dtype=int))
        Delta = {(i, i) for i in range(n)}
        E_set = {(i, j) for i in range(n) for j in range(n) if A[i, j] == 1}
        for lam in [0.5, 1.0, 2.0, 3.0]:
            s_diff = 0.0
            for j in range(n):
                Sj = {j}
                N1 = {i for p in Sj for i in range(n) if rp[p, i]}
                N2 = {i for p in N1 for i in range(n) if rp[p, i]}
                s_diff += len(N2 - N1) - lam * len(N1 - Sj)
            t_diff = 0.0
            for i in range(n):
                Ti = {s for s in range(n) if A[i, s] == 1}
                N1 = {j for s in Ti for j in range(n) if rp[s, j]}
                N2 = {j for s in N1 for j in range(n) if rp[s, j]}
                t_diff += lam * len(N2 - N1) - len(N1 - Ti)
            assert abs(s_diff - (1.0 - lam) * k * n) < 1e-12
            assert abs(t_diff - (lam - 1.0) * k * n) < 1e-12
            assert abs(s_diff + t_diff) < 1e-12

    # 1B: Verify exact Theorem R11-1 preservation and exact gain identity on 20 random enlarged Admissible^+ TF pairs
    n_ok = 0
    for _ in range(20):
        n = int(rng.integers(5, 8))
        A = np.zeros((n, n), dtype=int)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < 0.5:
                i, j = j, i
            A[i, j] = 1
            if int(np.trace(A @ A @ A)) > 0:
                A[i, j] = 0
        rp = np.maximum(A, np.eye(n, dtype=int))
        univ = {(i, j) for i in range(n) for j in range(n)}
        Delta = {(i, i) for i in range(n)}
        E_set = {(i, j) for i in range(n) for j in range(n) if A[i, j] == 1}
        P, Q = set(Delta), set(E_set)
        for _step in range(n):
            z = (int(rng.integers(0, n)), int(rng.integers(0, n)))
            if rng.random() < 0.5:
                if left_img(rp, P | {z}, n).isdisjoint(right_img(rp, Q, n)):
                    P.add(z)
            else:
                if left_img(rp, P, n).isdisjoint(right_img(rp, Q | {z}, n)):
                    Q.add(z)
        LP = left_img(rp, P, n)
        RQ = right_img(rp, Q, n)
        U_old = univ - (LP | RQ)
        R_cand = univ - right_img(rp, RQ, n)
        C_cand = univ - left_img(rp, LP, n)
        for (alpha, beta) in [(2, 1), (1, 2), (3, 1)]:
            Pp, Qp, Z_rc, H_rc = weighted_prune_tu(rp, rp, R_cand, C_cand, n, alpha, beta)
            assert Delta <= Pp and E_set <= Qp
            assert left_img(rp, Pp, n).isdisjoint(right_img(rp, Qp, n))
            assert set(H_rc) <= U_old
            U_new = univ - (left_img(rp, Pp, n) | right_img(rp, Qp, n))
            obj_old = alpha * len(P) + beta * len(Q) + alpha * len(U_old)
            obj_new = alpha * len(Pp) + beta * len(Qp) + alpha * len(U_new)
            # Exact fiberwise shell-difference lower bound!
            lhs_shell = 0
            for j in range(n):
                Sj = {p for (p, jj) in P if jj == j}
                N1 = {i for p in Sj for i in range(n) if rp[p, i]}
                N2 = {i for p in N1 for i in range(n) if rp[p, i]}
                lhs_shell += alpha * len(N1 - Sj) - beta * len(N2 - N1)
            for i in range(n):
                Ti = {s for (ii, s) in Q if ii == i}
                N1 = {j for s in Ti for j in range(n) if rp[s, j]}
                N2 = {j for s in N1 for j in range(n) if rp[s, j]}
                lhs_shell += beta * len(N1 - Ti) - alpha * len(N2 - N1)
            assert obj_new - obj_old >= lhs_shell
            n_ok += 1

    print(f"  [PASS] Exact 0 shell-difference on C_4, C_7^(1,2), C_10^(1,2,3) for all lambda in {{0.5, 1, 2, 3}}")
    print(f"  [PASS] Admissible^+ retention & exact (alpha, beta) shell-difference gain verified on {n_ok} TF pairs")


# =============================================================================
# SECTION 2: Theorem R11-2 & Barrier R11-2 — Factor-2 3-Set Gain & Seed Collapse
# =============================================================================
def section2_three_set_factor2_and_collapse():
    print("\n=== SECTION 2: THEOREM R11-2 & BARRIER R11-2 (3-SET FACTOR-2 GAIN & SEED COLLAPSE) ===")

    # 2A: Verify ((r^+)^2, r) has ConflictFree(Delta, Delta) <=> T_2 = T_3 = 0 AND |U(Delta, Delta)| = 0 on C_{3k+1}^{1..k}
    for k in [1, 2, 3]:
        n = 3 * k + 1
        A = circulant(n, list(range(1, k + 1)))
        rp = np.maximum(A, np.eye(n, dtype=int))
        rp2 = ((rp @ rp) > 0).astype(int)
        univ = {(i, j) for i in range(n) for j in range(n)}
        Delta = {(i, i) for i in range(n)}
        LP = left_img(rp2, Delta, n)
        RQ = right_img(A, Delta, n)
        assert LP.isdisjoint(RQ)
        assert len(LP) + len(RQ) == n * n, "Must cover 100% of V x V!"
        # Verify exact (alpha=1, beta=2) gain brackets at (Delta, Delta):
        # First bracket: 1*(|L(P)| - |P|) - 2*(|L^2(P)| - |L(P)|) == 0!
        # Second bracket: 2*(|R(Q)| - |Q|) - 1*(|R^2(Q)| - |R(Q)|) == +(k - 1)*n!
        L2P = left_img(rp2, LP, n)
        R2Q = right_img(A, RQ, n)
        b1 = 1 * (len(LP) - len(Delta)) - 2 * (len(L2P) - len(LP))
        b2 = 2 * (len(RQ) - len(Delta)) - 1 * (len(R2Q) - len(RQ))
        assert b1 == 0 and b2 == (k - 1) * n
        # Barrier R11-2: L_{(r^+)^2}^2(Delta) == V^2 so C_cand == empty (drops Delta!)
        C_cand = univ - L2P
        assert len(C_cand) == 0, "C_cand collapses to empty on C_{3k+1}^{1..k}!"

    # 2B: Verify exact intertwining impossibility on strongly connected non-transitive digraphs:
    # No nonempty proper B_R satisfies (r^+)^2 @ B_R <= B_R @ r^+!
    for name, A in [("C4", circulant(4, [1])), ("Cyc(7,2)", circulant(7, [1, 2]))]:
        n = A.shape[0]
        rp = np.maximum(A, np.eye(n, dtype=int))
        rp2 = ((rp @ rp) > 0).astype(int)
        # Check for EVERY proper nonempty subset S of V: can S be closed under r^+ (needed for a row of B_R)?
        # Wait: (rp2 @ B_R <= B_R @ rp) means if i in N^+[N^+[j]] and (j, k) in B_R then exists m: (i, m) in B_R and k in N^+[m].
        # Specifically for circulant B_R commuting with rp, rp2 @ B_R = B_R @ rp2 <= B_R @ rp => every row T of B_R has N^2[T] <= N[T],
        # impossible for any nonempty proper T on strongly connected D!
        for r_sz in range(1, n):
            for T in combinations(range(n), r_sz):
                Tset = set(T)
                N1 = {j for s in Tset for j in range(n) if rp[s, j]}
                N2 = {j for s in N1 for j in range(n) if rp[s, j]}
                if len(N1) < n:
                    assert N2 != N1, "Strongly connected graph cannot stall before V!"

    print("  [PASS] ((r^+)^2, r) with (alpha=1, beta=2): |U(Delta,Delta)| = 0 and exact factor-2 bracket b1 = 0, b2 = (k-1)n on C_4, C_7^(1,2), C_10^(1,2,3)")
    print("  [BARRIER R11-2] C_cand = V^2 \\ L_{(r^+)^2}^2(Delta) == empty on all C_{3k+1}^{1..k} (drops Delta, collapses to (V^2, empty))")


# =============================================================================
# SECTION 3: Theorem R11-3 — Exact alpha->inf Perturbation Law & Tournament Closures
# =============================================================================
def section3_alpha_perturbation_and_tournaments():
    print("\n=== SECTION 3: THEOREM R11-3 (alpha->inf PERTURBATION LAW, FISHER KING THM, D_alt, C_4[T_k]) ===")
    rng = np.random.default_rng(1103)

    # 3A: Verify exact perturbation law lim_{alpha->inf} val(alpha(A-A^T) + (A-N2)) == x_inf^T(A-N2)x_inf
    # on a non-degenerate full-support Fisher graph (and on C_5 + arbitrary B where limit != 0!)
    # Check 1: Exact weighted C_5 with a=[4,2,2,2,4], b2=[0,0,0,0,4], b3=[4,1,2,0,1] (non-zero positive limit!)
    A5 = np.zeros((5, 5))
    B5 = np.zeros((5, 5))
    a5 = [4, 2, 2, 2, 4]
    b2_5 = [0, 0, 0, 0, 4]
    b3_5 = [4, 1, 2, 0, 1]
    for i in range(5):
        A5[i, (i + 1) % 5] = a5[i]
        B5[i, (i + 2) % 5] = b2_5[i]
        B5[i, (i + 3) % 5] = b3_5[i]
    # Exact Fisher kernel vector x_inf of A5 - A5^T: x_i proportional to a_{i+1} * a_{i+3}!
    x_raw = [Fraction(a5[(i + 1) % 5] * a5[(i + 3) % 5], 1) for i in range(5)]
    x_sum = sum(x_raw)
    x_inf = [xi / x_sum for xi in x_raw]
    # Verify (A5 - A5^T) x_inf == 0 exactly!
    for i in range(5):
        lhs = a5[i] * x_inf[(i + 1) % 5] - a5[(i - 1) % 5] * x_inf[(i - 1) % 5]
        assert lhs == 0
    # Exact quadratic limit x_inf^T (A5 - B5) x_inf!
    quad_exact = sum(
        x_inf[i] * (Fraction(int(A5[i, j] - B5[i, j]), 1)) * x_inf[j]
        for i in range(5) for j in range(5)
    )
    v_1e5 = game_val(100001.0 * A5 - 100000.0 * A5.T - B5)[0]
    assert abs(v_1e5 - float(quad_exact)) < 1e-4
    print(f"  [PASS] Perturbation law on C_5(A5, B5): exact x_inf^T(A-B)x_inf = {quad_exact} ({float(quad_exact):+.6f}), val(alpha=1e5) = {v_1e5:+.6f}")

    # Check 2: On a real 7v non-degenerate full-support Eulerian binary oriented graph (T_7 minus 4-cycle 0->1->2->4->0):
    T7 = circulant(7, [1, 2, 3]).astype(float)
    T7_del = T7.copy()
    for u, v in [(0, 1), (1, 2), (2, 4), (4, 0)]:
        T7_del[u, v] = 0.0
    assert np.all(T7_del.sum(1) == T7_del.sum(0)) and np.linalg.matrix_rank(T7_del - T7_del.T) == 6
    N2_7d = N2_mat(T7_del)
    x7 = np.ones(7) / 7.0
    q7 = float(x7 @ (T7_del - N2_7d) @ x7)
    v7_1e4 = game_val(10001.0 * T7_del - 10000.0 * T7_del.T - N2_7d)[0]
    assert abs(q7 - (-4.0 / 49.0)) < 1e-12 and abs(v7_1e4 - q7) < 1e-4
    print(f"  [PASS] Perturbation law on 7v Eulerian T_7\\C_4 (nullity=1): exact x_inf^T(A-N2)x_inf = -4/49 ({q7:+.6f}), val(alpha=1e4) = {v7_1e4:+.6f}")

    # 3B: Verify Fisher-Balanced King Theorem (N2 == A^T on every tournament with full-support Fisher x > 0)
    n_tourn_checked = 0
    for n in [5, 7, 9]:
        for _ in range(150):
            T = np.zeros((n, n))
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5:
                        T[i, j] = 1.0
                    else:
                        T[j, i] = 1.0
            _, s, Vt = np.linalg.svd(T - T.T)
            if int(np.sum(s > 1e-9)) != n - 1:
                continue
            v = Vt[-1]
            if np.all(v > 1e-9) or np.all(v < -1e-9):
                N2_T = N2_mat(T)
                assert np.array_equal(N2_T, T.T), "Fisher-Balanced King Theorem violated!"
                n_tourn_checked += 1
    print(f"  [PASS] Fisher-Balanced King Theorem (N2 == A^T identically): verified on {n_tourn_checked}/{n_tourn_checked} full-support Fisher tournaments")

    # 3C: Verify D_alt(k, m_a, m_b) exact k*(m_a - m_b)^2 law AND k-regular TF Staircase C_4[T_k] exact 0 law
    for (k_blk, ma, mb) in [(2, 3, 2), (2, 3, 5), (3, 4, 2)]:
        n = k_blk * (ma + mb)
        A = np.zeros((n, n), dtype=int)
        # Internal A_r: C_3 for ma=3, C_4 for ma=4 (exact n_2 == d^+ inside A_r!)
        for r in range(k_blk):
            a0 = r * (ma + mb)
            b0 = a0 + ma
            na0 = ((r + 1) % k_blk) * (ma + mb)
            A[a0:a0 + ma, b0:b0 + mb] = 1
            A[b0:b0 + mb, na0:na0 + ma] = 1
            for i in range(ma):
                A[a0 + i, a0 + (i + 1) % ma] = 1
        assert np.all(A.sum(1) == A.sum(0))
        N2_A = N2_mat(A.astype(float))
        assert int(round(N2_A.sum() - A.sum())) == k_blk * (ma - mb) ** 2
    for k in [2, 3, 4, 5]:
        n = 4 * k
        As = np.zeros((n, n), dtype=int)
        for r in range(4):
            for i in range(k):
                for j in range(i + 1, k):
                    As[r * k + i, r * k + j] = 1
                for j in range(i + 1):
                    As[r * k + i, ((r + 1) % 4) * k + j] = 1
        assert is_tf(As) and np.all(As.sum(1) == k) and np.all(As.sum(0) == k)
        N2_s = N2_mat(As.astype(float))
        assert np.all(N2_s.sum(1) == k)
    print("  [PASS] D_alt(k, m_a, m_b) exact sum(n2 - d^+) = k(m_a - m_b)^2 and k-regular TF Staircase C_4[T_k] (n2 == d^+ == k) verified")


# =============================================================================
# SECTION 4: Theorem R11-4 & Barrier R11-1 — 4-Cycle AM-GM vs 5-Cycle Exact Kill
# =============================================================================
def section4_c4_theorem_and_c5_barrier():
    print("\n=== SECTION 4: THEOREM R11-4 (4-CYCLE AM-GM) & BARRIER R11-1 (EXACT 5-CYCLE KILL) ===")
    rng = np.random.default_rng(1104)

    # 4A: Verify Theorem R11-4 on 100 tight weighted 4-cycles across alpha in {0.25, 0.5, 1, 2, 5}
    max_v4 = -1e9
    for _ in range(100):
        a = np.exp(rng.uniform(-2.0, 2.0, 4))
        b = np.exp(rng.uniform(-2.0, 2.0, 4))
        # Exact tight scaling: prod(b) == prod(a)!
        b *= (np.prod(a) / np.prod(b)) ** 0.25
        A = np.zeros((4, 4))
        for i in range(4):
            A[i, (i + 1) % 4] = a[i]
        B = np.zeros((4, 4))
        B[0, 2], B[2, 0], B[1, 3], B[3, 1] = b
        assert abs(game_val(A - B)[0]) < 1e-9
        for al in [0.25, 0.5, 1.0, 2.0, 5.0]:
            v = game_val((1.0 + al) * A - al * A.T - B)[0]
            assert v <= 1e-9
            max_v4 = max(max_v4, v)
    print(f"  [PASS] Theorem R11-4 (100 tight 4-cycles x 5 alphas): max val((1+a)A - a A^T - B) = {max_v4:+.8f} <= 0")

    # 4B: Barrier R11-1 — Exact 5-vertex K_3-free integer witness on C_5!
    # A_{i,i+1} = [4, 2, 2, 2, 4], B_{i,i+2} = [0, 0, 0, 0, 4], B_{i,i+3} = [4, 1, 2, 0, 1]
    A5 = np.zeros((5, 5), dtype=float)
    B5 = np.zeros((5, 5), dtype=float)
    a5 = [4, 2, 2, 2, 4]
    b2 = [0, 0, 0, 0, 4]
    b3 = [4, 1, 2, 0, 1]
    for i in range(5):
        A5[i, (i + 1) % 5] = a5[i]
        B5[i, (i + 2) % 5] = b2[i]
        B5[i, (i + 3) % 5] = b3[i]
    # Verify pairwise disjointness of A5, A5^T, B5, I and K_3-freeness of A5!
    assert is_tf(A5)
    assert np.all(A5 * A5.T == 0) and np.all(A5 * B5 == 0) and np.all(A5.T * B5 == 0)
    # Verify HEREDITARY val((A5 - B5)|_U) <= 0 on ALL 31 nonempty subsets!
    max_hered = -1e9
    for r in range(1, 6):
        for U in combinations(range(5), r):
            idx = list(U)
            v = game_val((A5 - B5)[np.ix_(idx, idx)])[0]
            max_hered = max(max_hered, v)
    assert abs(max_hered) < 1e-12
    # Verify exact rational value val(2 A5 - A5^T - B5) == +4/45!
    v1, x1 = game_val(2.0 * A5 - A5.T - B5)
    exact_v1 = Fraction(4, 45)
    assert abs(v1 - float(exact_v1)) < 1e-12
    # Exact primal witness verification in Fraction arithmetic!
    # Check x1 rounded to denominator 45:
    x1_frac = [Fraction(int(round(xi * 45)), 45) for xi in x1]
    if sum(x1_frac) == 1 and all(xi >= 0 for xi in x1_frac):
        M1 = 2 * A5.astype(int) - A5.T.astype(int) - B5.astype(int)
        row_scores = [sum(int(M1[i, j]) * x1_frac[j] for j in range(5)) for i in range(5)]
        assert min(row_scores) == exact_v1
        primal_str = f"exact x* = {[str(z) for z in x1_frac]}, min row score = {min(row_scores)}"
    else:
        primal_str = f"x* = {np.round(x1, 6)}"
    print(f"  [BARRIER R11-1] 5v K_3-free C_5 integer witness: max_U val((A-B)|_U) = {max_hered:+.12f},")
    print(f"                  YET val(2A - A^T - B) = +{exact_v1} ({v1:+.8f} > 0); {primal_str}")


# =============================================================================
# SECTION 5: Conjecture EM-SNC Exhaustive 5-Vertex Pfaffian Audit & A12 Bulge
# =============================================================================
def section5_emsnc_exhaustive_and_bulge():
    print("\n=== SECTION 5: CONJECTURE EM-SNC EXHAUSTIVE 5v PFAFFIAN AUDIT & A12 NON-CONVEX BULGE ===")

    def pf4(M):
        return M[0, 1] * M[2, 3] - M[0, 2] * M[1, 3] + M[0, 3] * M[1, 2]

    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    n_fisher_full = 0
    max_q5 = -1e9
    for code in range(3 ** 10):
        A = np.zeros((5, 5), dtype=np.int8)
        c = code
        for (i, j) in pairs5:
            d = c % 3
            c //= 3
            if d == 1:
                A[i, j] = 1
            elif d == 2:
                A[j, i] = 1
        U = A - A.T
        v = np.empty(5, dtype=np.int64)
        for k in range(5):
            idx = [t for t in range(5) if t != k]
            v[k] = ((-1) ** k) * pf4(U[np.ix_(idx, idx)])
        if np.all(v > 0):
            x = v.astype(float) / float(v.sum())
        elif np.all(v < 0):
            x = (-v).astype(float) / float((-v).sum())
        else:
            continue
        n_fisher_full += 1
        Af = A.astype(float)
        N2 = ((Af @ Af > 0) & (Af == 0) & (~np.eye(5, dtype=bool))).astype(float)
        q = float(x @ (Af - N2) @ x)
        if q > max_q5:
            max_q5 = q
    assert n_fisher_full == 508 and max_q5 <= 1e-12
    print(f"  [PASS] Exhaustive 3^10 = 59,049 5v oriented graphs: {n_fisher_full} non-deg full-support Fisher graphs, max x^T(A-N2)x = {max_q5:+.8f}")

    # Verify non-convex interior alpha-bulge of f(alpha) = val(alpha(A-A^T) + (A-N2)) on A12!
    A12 = np.array([
        [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
        [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ], dtype=float)
    N2_12 = N2_mat(A12)
    f0 = game_val(A12 - N2_12)[0]
    f05 = game_val(1.5 * A12 - 0.5 * A12.T - N2_12)[0]
    f1 = game_val(2.0 * A12 - A12.T - N2_12)[0]
    f100 = game_val(101.0 * A12 - 100.0 * A12.T - N2_12)[0]
    assert f05 > f0 and f05 > f100 and f05 < 0.0
    print(f"  [PASS] A12 non-convex interior bulge: f(0)={f0:+.6f}, f(0.5)={f05:+.6f} (peak > max(f(0),f(100))), f(1)={f1:+.6f}, f(100)={f100:+.6f}")


if __name__ == "__main__":
    section1_lambda_reflexive_pruning()
    section2_three_set_factor2_and_collapse()
    section3_alpha_perturbation_and_tournaments()
    section4_c4_theorem_and_c5_barrier()
    section5_emsnc_exhaustive_and_bulge()
    print("\nALL ROUND 11 ASSERTIONS PASSED (EXIT=0).")
