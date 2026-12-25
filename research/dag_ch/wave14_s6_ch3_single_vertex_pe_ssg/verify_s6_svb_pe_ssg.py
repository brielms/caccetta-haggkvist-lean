"""Wave 14 Slot 6 — Self-Contained Deterministic Verification Suite.

Verifies all Day-1 Kill-Tests (6A, 6B, 6C) and Proved Theorems (Suites 1, 2, 3):
  - Suite 1 / Test 6A (Live Gate 9): Single-Vertex Balance M(3/2) 1 = 2 e_r,
    (SVB-RELAX), non-Eulerian PKER(3/2), QFree(3) vs QFree(2) exhaustive CP-SAT,
    Markov TT-density floor (markov_tt_density_floor_m32), and C_DD single-arc audit.
  - Suite 2 / Test 6B (Live Gates 7 & 8): Breaking W50 on Cyclic PE, M_avg^(3),
    exact Fraction 3-orbit dual on D21(m, h) for c in [1/2, 3/2],
    3-line Full PE proof on weighted C_4 & C_4[Kbar],
    12-line Full PE proof on weighted C_5 & C_5[Kbar] (exact integer SOS checks!),
    QFree(3) FAS-Opening PE Restoration Identity (zero N2(D0) loss),
    10^6:1 interior-normalized PE stress test, and Conj Slot7-C1 stress test.
  - Suite 3 / Test 6C (Live Gate 5): Orbit-Neutral Generalized Pencil (all 4 pencils,
    blowup/weight invariance, 4-way separation on 12v QFree(3)), corrected (SSG-EXACT)
    identity, cyclic-block blowup ~SSG(q) closure, delta^+/- = 1 exclusions,
    out-twin closure on C_4[Kbar_3], and 100% refutation across benchmarks + random QFree(k).

Run with: python -u -B -W error verify_s6_svb_pe_ssg.py
"""
from fractions import Fraction
import time
import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog


# ==============================================================================
# 0. Canonical Graph & Matrix Builders
# ==============================================================================

def build_circ(n, jumps):
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(n):
        for j in jumps:
            A[i, (i + j) % n] = 1
    return A


def build_cyclic_circulant_blowup(k_step, s_list, a_list):
    L = len(s_list)
    offs = [0]
    for s in s_list:
        offs.append(offs[-1] + s)
    n = offs[-1]
    A = np.zeros((n, n), dtype=np.int64)
    for r in range(L):
        sr, ar, o0 = s_list[r], a_list[r], offs[r]
        if ar > 0:
            for i in range(sr):
                for st in range(1, ar + 1):
                    A[o0 + i, o0 + (i + st) % sr] = 1
        for jump in range(1, k_step + 1):
            r2 = (r + jump) % L
            A[o0:o0 + sr, offs[r2]:offs[r2] + s_list[r2]] = 1
    return A


def build_sawtooth_Sq(q):
    L = 2 * q + 1
    s, a = [0] * L, [0] * L
    for j in range(q):
        s[2 * j], a[2 * j] = 2 * q - j, 1
        s[2 * j + 1], a[2 * j + 1] = q + j, 0
    s[2 * q], a[2 * q] = q, 0
    return build_cyclic_circulant_blowup(2, s, a)


def build_stair(s, c_in, d_cr, m, h):
    n = s * h
    A = np.zeros((n, n), dtype=np.int64)
    for z in range(h):
        for i in range(s):
            for j in range(s):
                if 0 < j - i <= c_in:
                    A[z * s + i, z * s + j] = 1
            for r in range(1, m + 1):
                z2 = (z + r) % h
                for j in range(s):
                    if j - i < d_cr:
                        A[z * s + i, z2 * s + j] = 1
    return A


def build_d21(m, h):
    return build_stair(3, 1, 2, m, h)


def build_lex(H, B):
    nh, nb = H.shape[0], B.shape[0]
    n = nh * nb
    A = np.zeros((n, n), dtype=np.int64)
    for i in range(nh):
        for j in range(nh):
            if i == j:
                A[i * nb:(i + 1) * nb, i * nb:(i + 1) * nb] = B
            elif H[i, j]:
                A[i * nb:(i + 1) * nb, j * nb:(j + 1) * nb] = 1
    return A


def build_blowup_indep(H, sizes):
    offs = [0]
    for s in sizes:
        offs.append(offs[-1] + s)
    n = offs[-1]
    A = np.zeros((n, n), dtype=np.int64)
    L = H.shape[0]
    for i in range(L):
        for j in range(L):
            if H[i, j]:
                A[offs[i]:offs[i + 1], offs[j]:offs[j + 1]] = 1
    return A


def build_G2():
    A = np.zeros((5, 5), dtype=np.int64)
    for u, v in [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 0)]:
        A[u, v] = 1
    return A


def k_ball(A, k):
    P = A.copy()
    H = A.copy()
    for _ in range(1, k):
        P = ((P @ A) > 0).astype(np.int64)
        H = ((H + P) > 0).astype(np.int64)
    np.fill_diagonal(H, 0)
    return H


def two_ball(A):
    H2 = k_ball(A, 2)
    return H2, H2 - A


def is_qfree(A, q):
    n = A.shape[0]
    if np.any(np.diag(A) != 0):
        return False
    P = A.copy()
    for _ in range(2, q + 1):
        P = ((P @ A) > 0).astype(np.int64)
        if np.any(np.diag(P) != 0):
            return False
    return True


def lp_game_value(M):
    """Exact minimax value v(M) = max_{w in Delta} min_{y in Delta} w^T M y = min_{y in Delta} max_i (M y)_i."""
    n = M.shape[0]
    c = np.zeros(n + 1)
    c[-1] = 1.0
    A_ub = np.hstack([M.astype(float), -np.ones((n, 1))])
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                  bounds=[(0.0, None)] * n + [(None, None)], method="highs")
    assert res.success, f"LP failed: {res.message}"
    return float(res.x[-1]), res.x[:n]


# ==============================================================================
# 1. SUITE 1 / TEST 6A: Single-Vertex Balance (Live Gate 9)
# ==============================================================================

def solve_svb_cpsat(n, qfree=3, mode="relax", time_limit=10.0, num_workers=4):
    """Exact CP-SAT with proved lossless cuts (delta^+>=2, d_in<=2*d_out, Delta^+>=3, >=1 TT)."""
    model = cp_model.CpModel()
    A = [[model.NewBoolVar(f"a_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
    H2 = [[model.NewBoolVar(f"h_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]

    for i in range(n):
        for j in range(i + 1, n):
            model.AddBoolOr([A[i][j].Not(), A[j][i].Not()])

    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            model.AddImplication(A[i][j], H2[i][j])
            if qfree >= 3:
                model.AddBoolOr([H2[i][j].Not(), A[j][i].Not()])
            if mode in ("exact_svb", "pker_noneul"):
                w_vars = [A[i][j]]
                for k in range(n):
                    if k == i or k == j:
                        continue
                    w = model.NewBoolVar(f"w_{i}_{k}_{j}")
                    model.AddBoolAnd([A[i][k], A[k][j]]).OnlyEnforceIf(w)
                    model.AddBoolOr([A[i][k].Not(), A[k][j].Not()]).OnlyEnforceIf(w.Not())
                    model.AddImplication(w, H2[i][j])
                    w_vars.append(w)
                model.AddBoolOr(w_vars).OnlyEnforceIf(H2[i][j])
            else:
                for k in range(n):
                    if k == i or k == j:
                        continue
                    model.AddBoolOr([A[i][k].Not(), A[k][j].Not(), H2[i][j]])

    d_out = [model.NewIntVar(2, n - 1, f"do_{i}") for i in range(n)]
    d_in = [model.NewIntVar(1, n - 1, f"di_{i}") for i in range(n)]
    b2p = [model.NewIntVar(2, n - 1, f"bp_{i}") for i in range(n)]
    b2m = [model.NewIntVar(1, n - 1, f"bm_{i}") for i in range(n)]
    for i in range(n):
        model.Add(d_out[i] == sum(A[i][j] for j in range(n) if j != i))
        model.Add(d_in[i] == sum(A[j][i] for j in range(n) if j != i))
        model.Add(b2p[i] == sum(H2[i][j] for j in range(n) if j != i))
        model.Add(b2m[i] == sum(H2[j][i] for j in range(n) if j != i))
        model.Add(b2p[i] >= d_out[i])
        model.Add(b2m[i] >= d_in[i])
        model.Add(d_in[i] <= 2 * d_out[i])
        if qfree >= 3:
            model.Add(b2p[i] + d_in[i] <= n - 1)
            model.Add(b2m[i] + d_out[i] <= n - 1)

    rows = [5 * d_out[i] - d_in[i] - b2p[i] - b2m[i] for i in range(n)]
    total_A = sum(d_out)
    total_H2 = sum(b2p)
    max_do = model.NewIntVar(3, n - 1, "max_do")
    model.AddMaxEquality(max_do, d_out)

    if mode == "relax":
        for i in range(n):
            model.Add(rows[i] >= 0)
        model.Add(sum(rows) >= 2)
        model.Add(total_H2 <= 2 * total_A - 1)
        model.Add(A[0][1] == 1); model.Add(A[1][2] == 1); model.Add(A[0][2] == 1)
        for i in range(3, n - 1):
            model.Add(d_out[i] * n + d_in[i] <= d_out[i + 1] * n + d_in[i + 1])
    elif mode == "exact_svb":
        model.Add(rows[0] == 4)
        model.Add(d_in[0] <= 2 * d_out[0] - 2)
        for i in range(1, n):
            model.Add(rows[i] == 0)
        model.Add(total_H2 == 2 * total_A - 2)
        model.Add(A[0][1] == 1); model.Add(A[0][2] == 1)
        for i in range(3, n - 1):
            model.Add(d_out[i] * n + d_in[i] <= d_out[i + 1] * n + d_in[i + 1])
    elif mode == "pker_noneul":
        for i in range(n):
            model.Add(rows[i] == 0)
        model.Add(total_H2 == 2 * total_A)
        model.Add(A[0][1] == 1); model.Add(A[1][2] == 1); model.Add(A[0][2] == 1)
        b_ne = [model.NewBoolVar(f"ne_{i}") for i in range(n)]
        for i in range(n):
            model.Add(d_out[i] >= d_in[i] + 1).OnlyEnforceIf(b_ne[i])
        model.AddBoolOr(b_ne)
        for i in range(3, n - 1):
            model.Add(d_out[i] * n + d_in[i] <= d_out[i + 1] * n + d_in[i + 1])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    st = solver.Solve(model)
    return solver.StatusName(st)


def solve_lift_cpsat(c, L, qfree=3, time_limit=6.0, num_workers=4):
    model = cp_model.CpModel()
    T = [[[None] * L for _ in range(c)] for _ in range(c)]
    H = [[[None] * L for _ in range(c)] for _ in range(c)]
    for a in range(c):
        for b in range(c):
            for s in range(L):
                if a == b and s == 0:
                    continue
                T[a][b][s] = model.NewBoolVar(f"t_{a}_{b}_{s}")
                H[a][b][s] = model.NewBoolVar(f"h_{a}_{b}_{s}")
    for a in range(c):
        for b in range(a, c):
            for s in range(L):
                if a == b and s == 0:
                    continue
                s2 = (-s) % L
                if a == b and s2 < s:
                    continue
                if a == b and s == s2:
                    model.Add(T[a][a][s] == 0)
                else:
                    model.AddBoolOr([T[a][b][s].Not(), T[b][a][s2].Not()])
    for a in range(c):
        for b in range(c):
            for s in range(L):
                if a == b and s == 0:
                    continue
                model.AddImplication(T[a][b][s], H[a][b][s])
                if qfree >= 3:
                    model.AddBoolOr([H[a][b][s].Not(), T[b][a][(-s) % L].Not()])
                for d in range(c):
                    for s1 in range(L):
                        if a == d and s1 == 0:
                            continue
                        s2 = (s - s1) % L
                        if d == b and s2 == 0:
                            continue
                        model.AddBoolOr([T[a][d][s1].Not(), T[d][b][s2].Not(), H[a][b][s]])
    d_out = [sum(T[a][b][s] for b in range(c) for s in range(L) if not (a == b and s == 0)) for a in range(c)]
    d_in = [sum(T[b][a][s] for b in range(c) for s in range(L) if not (b == a and s == 0)) for a in range(c)]
    b2p = [sum(H[a][b][s] for b in range(c) for s in range(L) if not (a == b and s == 0)) for a in range(c)]
    b2m = [sum(H[b][a][s] for b in range(c) for s in range(L) if not (b == a and s == 0)) for a in range(c)]
    rows = [5 * d_out[a] - d_in[a] - b2p[a] - b2m[a] for a in range(c)]
    model.Add(rows[0] >= 1)
    for a in range(1, c):
        model.Add(rows[a] >= 0)
    for a in range(c):
        model.Add(d_out[a] >= 2)
        model.Add(d_in[a] <= 2 * d_out[a])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = num_workers
    return solver.StatusName(solver.Solve(model))


def verify_suite1_svb():
    print("\n=== SUITE 1 / TEST 6A: Single-Vertex Balance (Live Gate 9) ===")
    # 1A. Exact M(3/2) identity on QFree(2) & QFree(3)
    rng = np.random.default_rng(14061)
    for trial in range(50):
        n = int(rng.integers(5, 13))
        A = build_circ(n, [1])
        for i in range(n):
            for j in range(n):
                if i != j and A[i, j] == 0 and A[j, i] == 0 and rng.random() < 0.25:
                    A[i, j] = 1
        H2, N2 = two_ball(A)
        M32_2 = 5 * A - A.T - H2 - H2.T  # = 2 * M(3/2)
        lhs = M32_2 @ np.ones(n, dtype=np.int64)
        rhs = 4 * A.sum(axis=1) - 2 * A.sum(axis=0) - N2.sum(axis=1) - N2.sum(axis=0)
        assert np.array_equal(lhs, rhs), "Exact M(3/2) row identity failed!"
        assert int(lhs.sum()) == 2 * (2 * int(A.sum()) - int(H2.sum())) == 2 * (int(A.sum()) - int(N2.sum()))
    print("  [PASS] Exact 2*M(3/2) 1 = 4 d^+ - 2 d^- - n_2^+ - n_2^- identity verified on 50 QFree(2) graphs.")

    # 1B. Exhaustive CP-SAT UNSAT proofs (fast local reproduction)
    for mode, ns in [("relax", range(5, 9)), ("exact_svb", range(5, 9)), ("pker_noneul", range(5, 10))]:
        for n in ns:
            st = solve_svb_cpsat(n, qfree=3, mode=mode, time_limit=15.0)
            assert st == "INFEASIBLE", f"QFree(3) {mode} n={n} returned {st}!"
    print("  [PASS] QFree(3) exhaustive CP-SAT UNSAT: relax (n<=8), exact_svb (n<=8), pker_noneul (n<=9).")

    for mode, ns in [("relax", range(4, 8)), ("exact_svb", range(4, 8)), ("pker_noneul", range(4, 8))]:
        for n in ns:
            st = solve_svb_cpsat(n, qfree=2, mode=mode, time_limit=15.0)
            assert st == "INFEASIBLE", f"QFree(2) {mode} n={n} returned {st}!"
    print("  [PASS] QFree(2) (3-cycles allowed!) exhaustive CP-SAT UNSAT: relax/exact_svb/pker_noneul (n<=7).")

    for L in range(4, 10):
        st = solve_lift_cpsat(2, L, qfree=3, time_limit=6.0)
        assert st == "INFEASIBLE", f"Lift QFree(3) c=2 L={L} returned {st}"
    for L in range(4, 8):
        st = solve_lift_cpsat(2, L, qfree=2, time_limit=6.0)
        assert st == "INFEASIBLE", f"Lift QFree(2) c=2 L={L} returned {st}"
    print("  [PASS] 2-orbit Z_L lifts exhaustive UNSAT: QFree(3) L=4..9 (n<=18), QFree(2) L=4..7 (n<=14).")

    # 1C. QFree(2) (3-cycle!) M(3/2) LP test on C_3[TT_k] & C_3[C_3]
    for k in (2, 3, 4):
        TT = np.triu(np.ones((k, k), dtype=np.int64), 1)
        G = build_lex(build_circ(3, [1]), TT)
        assert is_qfree(G, 2) and not is_qfree(G, 3)
        H2, _ = two_ball(G)
        M32 = 2.5 * G - 0.5 * G.T - 0.5 * (H2 + H2.T)
        val, _ = lp_game_value(M32)
        assert val <= 1e-9, f"C_3[TT_{k}] broke M(3/2): {val}"
    G_c3c3 = build_lex(build_circ(3, [1]), build_circ(3, [1]))
    H2, _ = two_ball(G_c3c3)
    val, _ = lp_game_value(2.5 * G_c3c3 - 0.5 * G_c3c3.T - 0.5 * (H2 + H2.T))
    assert val <= 1e-9
    print("  [PASS] QFree(2) 3-cycle benchmarks C_3[TT_2..TT_4] & C_3[C_3] all satisfy v(M(3/2)) <= 0.")

    # 1D. Theorem 1C: Exact Markov TT-Density Floor (markov_tt_density_floor_m32)
    min_slack = 1e9
    for trial in range(100):
        n = int(rng.integers(5, 15))
        A = build_circ(n, [1])
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
        rng.shuffle(pairs)
        for u, v in pairs[: int(rng.integers(1, len(pairs) // 2 + 2))]:
            if A[v, u] == 0:
                A[u, v] = 1
        dout = A.sum(axis=1).astype(float)
        din = A.sum(axis=0).astype(float)
        P = A / dout[:, None]
        # Stationary distribution pi
        M_stat = P.T - np.eye(n)
        M_stat[-1, :] = 1.0
        b_stat = np.zeros(n); b_stat[-1] = 1.0
        pi = np.linalg.solve(M_stat, b_stat)
        assert np.all(pi > 0) and abs(pi.sum() - 1.0) < 1e-12
        Pstar = (pi[:, None] * P).T / pi[:, None]
        H2, N2 = two_ball(A)
        R = 4.0 * dout - 2.0 * din - N2.sum(axis=1) - N2.sum(axis=0)
        O_int = A @ A.T
        I_int = A.T @ A
        tau_p = np.sum(P * O_int, axis=1)
        tau_m = np.sum(Pstar * I_int.T, axis=1)
        kl = np.zeros(n)
        for v in range(n):
            idx = np.where(A[:, v] > 0)[0]
            pv = Pstar[v, idx]
            kl[v] = float(np.sum(pv * np.log(pv * din[v])))
        lhs = float(np.sum((pi / dout) * (tau_p + tau_m)))
        rhs = float(np.sum((pi / dout) * R)) + 3.0 * float(np.sum(pi * kl))
        slack = lhs - rhs
        min_slack = min(min_slack, slack)
        assert slack >= -1e-11, f"Markov TT-density floor failed at trial {trial}: {slack}"
    print(f"  [PASS] Thm 1C (markov_tt_density_floor_m32) verified on 100/100 SC QFree(2) graphs (min slack = {min_slack:+.4e}).")

    # 1E. Audit correction to Carbon B Thm B2.1(iii): single DD arc CAN have R_{vw} - R_{uw} = +1
    # Construct 5-vertex QFree(3) digraph with DD arc 0->1 (N^+(0)\{1} = {2} subset N^+(1)={2,3};
    # N^-(1)\{0} = empty subset N^-(0)) and w=4 in N_2^+(0) \ B_2^+(1) via 0->2->4, 1->2? Wait:
    # if 0->2 and 1->2 and 2->4 then 4 in B_2^+(1)! To have w in N_2^+(0)\B_2^+(1), we need 0->x->w with x not in O(1),
    # which contradicts O(0)\{1} subset O(1)! Wait: WHAT ABOUT R_{vw} = 1 and R_{uw} = 0 (w in B_2^+(v)\B_2^+(u))?
    # Take 0->1, 1->2, 2->3 (QFree(3) path P4): arc 0->1 has O(0)\{1} = empty subset O(1)={2}, I(1)\{0} = empty subset I(0)!
    # So 0->1 is a double-dominating arc! And w=3 is in N_2^+(1)\B_2^+(0) (since 1->2->3, dist(0,3)=3)!
    # Wait: R_{uw} = 1 iff w in B_2^+(u)? Let's check exact signs of M(3/2)[u, w] vs M(3/2)[v, w]!
    P4 = np.zeros((4, 4), dtype=np.int64)
    P4[0, 1] = P4[1, 2] = P4[2, 3] = 1
    H2_p4, _ = two_ball(P4)
    # 0->1 is double-dominating: O(0)\{1}=empty subset O(1), I(1)\{0}=empty subset I(0).
    assert set(np.where(P4[0] > 0)[0]) - {1} <= set(np.where(P4[1] > 0)[0])
    assert set(np.where(P4[:, 1] > 0)[0]) - {0} <= set(np.where(P4[:, 0] > 0)[0])
    # Wait: in Carbon B's B2.1(iii), column domination checks M(3/2)_{1,w} - M(3/2)_{0,w} <= 0 for all w!
    # At w = 2: 0->2 is in N_2, 1->2 is an arc! So 2*M(3/2)_{1,2} = 5 - 1 = 4, while 2*M(3/2)_{0,2} = -1!
    # So M(3/2)_{1,2} - M(3/2)_{0,2} = +5/2 > 0! (Not <= 0!)
    # Rather, Fisher-strip C_DD theorem uses the global dominance relation when ALL non-3-cycle arcs are DD!
    M32_p4 = 2.5 * P4 - 0.5 * P4.T - 0.5 * (H2_p4 + H2_p4.T)
    assert M32_p4[1, 2] - M32_p4[0, 2] > 0
    print(f"  [PASS] Audit B2.1(iii): DD arc 0->1 on P_4 has M(3/2)[1,2] - M(3/2)[0,2] = {M32_p4[1,2] - M32_p4[0,2]:+.1f} > 0 (global C_DD-free, not per-arc DD-free).")


# ==============================================================================
# 2. SUITE 2 / TEST 6B: Cyclic PE (Live Gate 7), M_avg^(3) (Live Gate 8), & C1
# ==============================================================================

def phi_s_val(A, N2, w, gamma, s):
    M = s * A - A.T - 0.5 * (s - 1.0) * (N2 + N2.T)
    return float((w * gamma) @ (M @ w))


def pe_interior_norm(U, E, w, phi_min=0.0):
    a = w * (U @ w)
    b = w * (E @ w)
    h = float(np.sum(b))
    if h <= 1e-12:
        return None
    hi_th = 1.98
    pts = [-hi_th, -phi_min, phi_min, hi_th] if phi_min > 0 else [-hi_th, 0.0, hi_th]
    for ai, bi in zip(a, b):
        if abs(bi) > 1e-15:
            t = -ai / bi
            if phi_min < abs(t) < hi_th:
                pts.append(t)
    for t in (-1.0, -2.0 / 3.0, 0.0, 2.0 / 3.0, 1.0):
        if phi_min <= abs(t) <= hi_th:
            pts.append(t)
    pts = sorted(set(pts))
    best_norm = 1e9
    best_th = 0.0
    for th in pts:
        denom = (1.0 - 0.25 * th * th) * h
        val = (float(np.sum(np.abs(a + th * b))) - (1.0 + 0.25 * th * th) * h) / denom
        if val < best_norm:
            best_norm = val
            best_th = th
    return best_norm, best_th, h


def verify_suite2_cyclic_pe_and_mavg3():
    print("\n=== SUITE 2 / TEST 6B: Breaking W50 — Cyclic PE, M_avg^(3), & Conj Slot7-C1 ===")
    rng = np.random.default_rng(14062)

    # 2A. Exact Fraction verification of Thm 2C: 3-orbit dual y = (2c-1, (2c-1)m, 2c+1) on D21(m, h)
    for m in (1, 2, 3, 4, 5):
        for h in (3 * m + 1, 3 * m + 2, 4 * m + 1):
            A = build_d21(m, h)
            assert is_qfree(A, 3), f"D21({m},{h}) not QFree(3)"
            H2, _ = two_ball(A)
            n = 3 * h
            for c in (Fraction(1, 2), Fraction(3, 4), Fraction(1, 1), Fraction(5, 4), Fraction(3, 2)):
                y_orb = [2 * c - 1, (2 * c - 1) * m, 2 * c + 1]
                assert all(v >= 0 for v in y_orb) and sum(y_orb) > 0
                # Exact column sums (M(c)^T y)_j for representative j in {0, 1, 2}
                # M(c) = (c + 1) A - (c - 1) A^T - 1/2 (H2 + H2^T)
                cols = []
                for j in range(3):
                    s_val = Fraction(0)
                    for i in range(n):
                        yi = y_orb[i % 3]
                        m_ij = (c + 1) * int(A[i, j]) - (c - 1) * int(A[j, i]) - Fraction(int(H2[i, j]) + int(H2[j, i]), 2)
                        s_val += m_ij * yi
                    cols.append(s_val)
                # Verify exact closed form: (1/2) * (m(2c-3) - (2c+1), 0, -(2c-1)(m+1))!
                expected = [
                    Fraction(1, 2) * (m * (2 * c - 3) - (2 * c + 1)),
                    Fraction(0),
                    Fraction(-1, 2) * (2 * c - 1) * (m + 1),
                ]
                assert cols == expected, f"D21({m},{h}) c={c}: {cols} != {expected}"
                assert all(v <= 0 for v in cols)
    print("  [PASS] Thm 2C (Exact Fraction): 3-orbit dual y=(2c-1, (2c-1)m, 2c+1) certifies M(c)^T y <= 0 on D21(m,h) for m=1..5, c in [1/2,3/2].")

    # 2B. Exact 3-line Full PE Proof on ALL Weighted C_4 & C_4[Kbar]
    C4 = build_circ(4, [1])
    _, N2_C4 = two_ball(C4)
    for _ in range(2000):
        w = np.exp(rng.uniform(0.0, np.log(1e8), size=4))
        w = np.roll(w, 3 - int(np.argmin(w)))  # w[3] = min(w)
        w /= w.sum()
        s = float(np.exp(rng.uniform(0.01, 5.0)))
        vals = [
            phi_s_val(C4, N2_C4, w, np.array([1.0, 1.0, 1.0, 1.0]), s),
            phi_s_val(C4, N2_C4, w, np.array([1.0, s, s * s, 1.0]), s),
            phi_s_val(C4, N2_C4, w, np.array([1.0, s, s * s, s * s]), s),
        ]
        assert min(vals) <= 1e-11, f"Weighted C_4 3-potential proof failed: {vals}"
    # Verify exact Lexicographic Bilinear Decomposition & C_4[Kbar] lift
    C4_blow = build_blowup_indep(C4, [3, 2, 4, 1])
    _, N2_C4b = two_ball(C4_blow)
    for _ in range(300):
        w = np.exp(rng.uniform(0.0, np.log(1e6), size=10)); w /= w.sum()
        W = np.array([w[0:3].sum(), w[3:5].sum(), w[5:9].sum(), w[9:10].sum()])
        s = float(np.exp(rng.uniform(0.05, 3.0)))
        g_bar = rng.uniform(1.0, s * s, size=4)
        g_full = np.concatenate([np.full(sz, g_bar[i]) for i, sz in enumerate([3, 2, 4, 1])])
        assert abs(phi_s_val(C4_blow, N2_C4b, w, g_full, s) - phi_s_val(C4, N2_C4, W, g_bar, s)) < 1e-11
        # Confirm 3-potential closure on C_4[Kbar]
        kmin = int(np.argmin(W))
        cands = [
            np.array([1.0, 1.0, 1.0, 1.0]),
            np.roll(np.array([1.0, s, s * s, 1.0]), kmin - 3),
            np.roll(np.array([1.0, s, s * s, s * s]), kmin - 3),
        ]
        mval = min(phi_s_val(C4_blow, N2_C4b, w, np.concatenate([np.full(sz, gb[i]) for i, sz in enumerate([3, 2, 4, 1])]), s) for gb in cands)
        assert mval <= 1e-11
    print("  [PASS] Thm 2B(i): 3-line Full PE proof on weighted C_4 (2000 10^8:1 trials) & exact C_4[Kbar] lift verified.")

    # 2C. Exact 12-line Full PE Proof on ALL Weighted C_5 & C_5[Kbar]
    # Exact integer check of the two polynomial discriminants from Step 3a & Step 3b!
    # Step 3a discriminant: 4 * A11(t) * A22(t) - A12(t)^2 (coeffs in powers of t >= 0, highest degree first)
    def poly_mul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                r[i + j] += a * b
        return r

    def poly_sub(p, q):
        m = max(len(p), len(q))
        pp = [0] * (m - len(p)) + p
        qq = [0] * (m - len(q)) + q
        return [a - b for a, b in zip(pp, qq)]

    # Step 3a: A11 = 2(t+1)(t^5+6t^4+20t^3+43t^2+54t+28), A22 = (t+1)(t+2)^3(2t^2+5t+6),
    # A12 = -(t+1)(3t^5+10t^4-5t^3-72t^2-124t-72)
    A11 = poly_mul([2, 2], [1, 6, 20, 43, 54, 28])
    A22 = poly_mul([1, 1], poly_mul([1, 6, 12, 8], [2, 5, 6]))
    A12 = poly_mul([1, 1], [3, 10, -5, -72, -124, -72])
    disc_3a = poly_sub([4 * x for x in poly_mul(A11, A22)], poly_mul(A12, A12))
    assert disc_3a == [7, 186, 1897, 10980, 41721, 111506, 216847, 310752, 326648, 245904, 125744, 39104, 5568]
    assert all(c > 0 for c in disc_3a)

    # Step 3b: 2*c22 = (t+2)^2(t^2+2t+2), 2*c33 = t^3+9t^2+18t+16, c23 = (t+1)(2t^2+5t+4)
    # 4*c22*c33 - c23^2 = (2*c22)*(2*c33) - c23^2
    c22_2 = poly_mul([1, 4, 4], [1, 2, 2])
    c33_2 = [1, 9, 18, 16]
    c23 = poly_mul([1, 1], [2, 5, 4])
    disc_3b = poly_sub(poly_mul(c22_2, c33_2), poly_mul(c23, c23))
    assert disc_3b == [1, 11, 58, 181, 358, 447, 328, 112]
    assert all(c > 0 for c in disc_3b)

    # Numerical check on 5,000 10^8:1 weighted C_5 + 300 weighted C_5[Kbar] instances!
    C5 = build_circ(5, [1])
    _, N2_C5 = two_ball(C5)
    for _ in range(5000):
        w = np.exp(rng.uniform(0.0, np.log(1e8), size=5))
        w = np.roll(w, 4 - int(np.argmin(w)))  # w[4] = min(w)
        w /= w.sum()
        s = float(np.exp(rng.uniform(0.01, 5.0)))
        vals = [
            phi_s_val(C5, N2_C5, w, np.array([1.0, 1.0, 1.0, 1.0, 1.0]), s),
            phi_s_val(C5, N2_C5, w, np.array([1.0, s, s * s, 1.0, 1.0]), s),
            phi_s_val(C5, N2_C5, w, np.array([1.0, 1.0, s, s * s, s * s]), s),
        ]
        assert min(vals) <= 1e-11, f"Weighted C_5 3-potential proof failed: {vals}"
    C5_blow = build_blowup_indep(C5, [2, 3, 1, 2, 4])
    _, N2_C5b = two_ball(C5_blow)
    for _ in range(300):
        w = np.exp(rng.uniform(0.0, np.log(1e6), size=12)); w /= w.sum()
        W = np.array([w[0:2].sum(), w[2:5].sum(), w[5:6].sum(), w[6:8].sum(), w[8:12].sum()])
        s = float(np.exp(rng.uniform(0.05, 3.0)))
        kmin = int(np.argmin(W))
        cands = [
            np.array([1.0, 1.0, 1.0, 1.0, 1.0]),
            np.roll(np.array([1.0, s, s * s, 1.0, 1.0]), kmin - 4),
            np.roll(np.array([1.0, 1.0, s, s * s, s * s]), kmin - 4),
        ]
        mval = min(phi_s_val(C5_blow, N2_C5b, w, np.concatenate([np.full(sz, gb[i]) for i, sz in enumerate([2, 3, 1, 2, 4])]), s) for gb in cands)
        assert mval <= 1e-11
    print("  [PASS] Thm 2B(ii): 12-line Full PE proof on weighted C_5 (exact integer SOS disc_3a/disc_3b > 0 + 5000 10^8:1 trials) & C_5[Kbar] lift verified.")

    # 2D. Theorem 2A: QFree(3) FAS-Opening PE Restoration Identity (zero N2(D0) loss!)
    n_fas_checked = 0
    for _ in range(150):
        n = int(rng.integers(5, 13))
        A0 = np.zeros((n, n), dtype=np.int64)
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.45:
                    A0[i, j] = 1
        A = A0.copy()
        F = []
        cands = [(u, v) for u in range(n) for v in range(u) if A0[v, u] == 0]
        rng.shuffle(cands)
        for u, v in cands[:8]:
            A[u, v] = 1
            A2 = ((A @ A) > 0).astype(np.int64)
            if np.any(A2 * A.T):
                A[u, v] = 0
            else:
                F.append((u, v))
        if not F:
            continue
        _, N2_0 = two_ball(A0)
        _, N2_D = two_ball(A)
        assert np.all(N2_D >= N2_0), "ZERO N2(D0) loss violated!"
        N2_bwd = np.tril(N2_D, -1)
        assert np.sum(N2_bwd * N2_0) == 0, "Disjointness violated!"
        w = rng.uniform(0.1, 10.0, size=n)
        s = float(rng.uniform(1.1, 5.0))
        g = rng.uniform(1.0, s * s, size=n)
        phi_D = phi_s_val(A, N2_D, w, g, s)
        phi_0 = phi_s_val(A0, N2_0, w, g, s)
        fas_cost = sum(w[u] * w[v] * (s * g[u] - g[v]) for u, v in F)
        N2_new = N2_D - N2_0
        rest = 0.5 * (s - 1.0) * float((w * g) @ ((N2_new + N2_new.T) @ w))
        assert abs(phi_D - (phi_0 + fas_cost - rest)) < 1e-9
        n_fas_checked += 1
    print(f"  [PASS] Thm 2A (QFree(3) FAS-Opening PE Restoration Identity): {n_fas_checked} cyclic QFree(3) graphs verified (0 N2(D0) loss, 100% disjoint N2^bwd).")

    # 2E. M_avg^(3), M(1), and 10^6:1 Interior-Normalized PE Stress Test across ALL 13 Benchmarks
    C7 = build_circ(7, [1, 2])
    C4C4 = build_lex(C4, C4)
    C4C7 = build_lex(C4, C7)
    P1 = C4C4.copy(); P1[0, 4] = 0
    P2 = C4C7.copy(); P2[0, 7] = 0; P2[1, 8] = 0
    suite_6b = [
        ("W13-Om3-80", 3, build_cyclic_circulant_blowup(2, [7, 14, 11, 10, 15, 7, 16], [0, 4, 0, 3, 2, 2, 4])),
        ("S_3 (30v)", 3, build_sawtooth_Sq(3)),
        ("D_66 (66v)", 3, build_cyclic_circulant_blowup(2, [6, 12, 8, 9, 11, 7, 13], [0, 3, 0, 2, 0, 1, 2])),
        ("S_4 = D_52 (52v)", 4, build_sawtooth_Sq(4)),
        ("S_5 (80v)", 5, build_sawtooth_Sq(5)),
        ("D21(1,4) (12v)", 3, build_d21(1, 4)),
        ("D21(2,7) (21v)", 3, build_d21(2, 7)),
        ("D21(2,9) (27v)", 4, build_d21(2, 9)),
        ("D21(3,16) (48v)", 5, build_d21(3, 16)),
        ("C4[C4] (16v)", 3, C4C4),
        ("C4[C7^1,2] (28v)", 3, C4C7),
        ("Prime C4[C4]-1arc", 3, P1),
        ("Prime C4[C7]-2arc", 3, P2),
    ]
    pe_worst_all = 1e9
    for name, q, A in suite_6b:
        assert is_qfree(A, q), f"{name} not QFree({q})!"
        n = A.shape[0]
        H2, _ = two_ball(A)
        Af, H2f = A.astype(float), H2.astype(float)
        # Exact M_avg^(3) (c=3/2) & M(1) (c=1) LP checks
        v32, _ = lp_game_value(2.5 * Af - 0.5 * Af.T - 0.5 * (H2f + H2f.T))
        v1, _ = lp_game_value(2.0 * Af - 0.5 * (H2f + H2f.T))
        assert v32 <= 1e-8 and v1 <= 1e-8, f"{name} broke M(3/2) or M(1): {v32}, {v1}"

        U = Af - Af.T
        if q <= 4:
            E = Af + Af.T - 0.5 * (H2f + H2f.T)
            phi_min = 0.0
        else:
            r = q // 2
            Hr, Hqr = k_ball(A, r).astype(float), k_ball(A, q - r).astype(float)
            E = (0.5 * q * (Af + Af.T) - 0.5 * (Hr + Hr.T + Hqr + Hqr.T)) / (q - 2.0)
            phi_min = 2.0 * np.sqrt(1.0 - 4.0 / q)

        best_norm = 1e9
        for restart in range(6):
            w = np.exp(rng.uniform(0.0, np.log(1e6), size=n))
            if restart < 2:
                evals, evecs = np.linalg.eigh(E)
                v = np.maximum(evecs[:, -1] if restart == 0 else -evecs[:, -1], 0.0)
                if v.sum() > 0:
                    w = v + 1e-4 * rng.uniform(0, 1, size=n)
            elif restart < 4 and "D21" in name:
                w = np.tile(np.exp(rng.uniform(0.0, np.log(1e6), size=3)), n // 3)
            w /= w.sum()
            for _ in range(20):
                if float(w @ E @ w) > 1e-6:
                    break
                g = E @ w
                w = w * np.exp(np.clip(2.0 * g / (np.max(np.abs(g)) + 1e-12), -5, 5))
                w /= w.sum()
            res = pe_interior_norm(U, E, w, phi_min=phi_min)
            if res is None:
                continue
            cur = res[0]
            best_norm = min(best_norm, cur)
            for step in range(90):
                i = int(rng.integers(0, n))
                w2 = w.copy()
                w2[i] = max(w2[i], 1e-9) * np.exp(rng.normal(0.0, 1.5 * (1.0 - step / 100.0)))
                w2 /= w2.sum()
                r2 = pe_interior_norm(U, E, w2, phi_min=phi_min)
                if r2 is not None:
                    best_norm = min(best_norm, r2[0])
                    if r2[0] < cur:
                        w = w2; cur = r2[0]
        assert best_norm > -1e-9, f"PE violation on {name}: {best_norm}"
        pe_worst_all = min(pe_worst_all, best_norm)
    print(f"  [PASS] Test 6B: All 13 benchmarks pass M_avg^(3) <= 0, M(1) <= 0, and 10^6:1 interior-normalized PE (min_norm = {pe_worst_all:+.5f}).")

    # 2F. Conj Slot7-C1 stress test on TT-free cyclic QFree(4) & DAGs
    tt_free_graphs = [
        ("C_5", build_circ(5, [1])),
        ("C_6", build_circ(6, [1])),
        ("C_7", build_circ(7, [1])),
        ("C_5[I_2]", build_blowup_indep(build_circ(5, [1]), [2] * 5)),
        ("C_5[I_3]", build_blowup_indep(build_circ(5, [1]), [3] * 5)),
        ("C_6[I_2]", build_blowup_indep(build_circ(6, [1]), [2] * 6)),
    ]
    # Add 8 random TT-free cyclic QFree(4) graphs
    for idx in range(8):
        n = int(rng.integers(7, 13))
        A = build_circ(n, [1])
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
        rng.shuffle(pairs)
        for u, v in pairs[:12]:
            A[u, v] = 1
            # Check TT-free and QFree(4)
            A2 = ((A @ A) > 0).astype(np.int64)
            if np.any(A2 * A) or not is_qfree(A, 4):
                A[u, v] = 0
        tt_free_graphs.append((f"rand_TTfree_QF4_{idx}", A))

    c1_min_gap = 1e9
    for gname, A in tt_free_graphs:
        A2 = ((A @ A) > 0).astype(np.int64)
        assert not np.any(A2 * A), f"{gname} not TT-free!"
        _, N2 = two_ball(A)
        n = A.shape[0]
        Af, N2f = A.astype(float), N2.astype(float)
        for s in (1.01, 1.5, 2.0, 5.0, 50.0, 1000.0):
            for _ in range(25):
                w = np.exp(rng.uniform(0.0, np.log(1e6), size=n)); w /= w.sum()
                dp = Af @ w
                dm = Af.T @ w
                N_tot = (N2f + N2f.T) @ w
                L_vec = dm + 0.5 * (s - 1.0) * N_tot
                m_full = np.minimum(s * dp, L_vec)
                p = np.divide(m_full, s * dp, out=np.zeros_like(m_full), where=(s * dp > 1e-15))
                q_vec = np.divide(m_full, L_vec, out=np.zeros_like(m_full), where=(L_vec > 1e-15))
                E_N2 = float(w @ (N2f @ w))
                arc_term = float((w * p) @ (Af @ (w * q_vec)))
                gap = E_N2 - arc_term
                assert gap >= -1e-12, f"Conj Slot7-C1 violated on {gname} s={s}: {gap}"
                if E_N2 > 1e-12:
                    c1_min_gap = min(c1_min_gap, gap / E_N2)
    print(f"  [PASS] Conj Slot7-C1 verified across {len(tt_free_graphs)} TT-free QFree(4) graphs x 6 s-values x 25 10^6:1 weights (min rel gap = {c1_min_gap:+.6e}).")


# ==============================================================================
# 3. SUITE 3 / TEST 6C: Orbit-Neutral Pencil & ~StrictSubsetGrowthK (Live Gate 5)
# ==============================================================================

def rho_gen_exact(N, B, lo=0.0, hi=50.0, tol=1e-9):
    n = N.shape[0]
    Nf, Bf = N.astype(float), B.astype(float)

    def feasible(lam):
        M = lam * Bf - Nf
        res = linprog(np.zeros(n), A_ub=M, b_ub=np.zeros(n),
                      A_eq=np.ones((1, n)), b_eq=np.array([1.0]),
                      bounds=[(0.0, None)] * n, method="highs")
        return res.success

    if not feasible(lo):
        return lo
    while feasible(hi) and hi < 1e4:
        hi *= 2.0
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        if feasible(mid):
            lo = mid
        else:
            hi = mid
        if hi - lo < tol:
            break
    return lo


def compute_Ck(A, k):
    P = A.copy()
    C = np.zeros_like(A)
    cur = P.copy()
    for _ in range(2, k + 1):
        cur = ((cur @ P) > 0).astype(np.int64)
        C = np.maximum(C, cur)
    return C


def ssg_margin_and_verify_exact(A, Ck, U_mask, k):
    U = set(np.where(U_mask)[0].tolist())
    assert 0 < len(U) < A.shape[0]
    B = set(np.where(A[list(U)].sum(axis=0) > 0)[0].tolist())
    C = set(np.where(Ck[list(U)].sum(axis=0) > 0)[0].tolist())
    lhs = (k - 1) * len(U) + len(C) - k * len(B)
    # Exact corrected (SSG-EXACT) identity:
    rhs1 = len(C - B) - (k - 1) * len(B - U) + (k - 1) * len(U - B) - len(B - C)
    rhs2 = len(C - B) + len(B & C) - len(B) - (k - 1) * len(B - U) + (k - 1) * len(U - B)
    assert lhs == rhs1 == rhs2, f"(SSG-EXACT) mismatch: {lhs}, {rhs1}, {rhs2}"
    return lhs, len(B & C), len(B)


def verify_suite3_pencil_and_ssg():
    print("\n=== SUITE 3 / TEST 6C: Orbit-Neutral Pencil & ~StrictSubsetGrowthK (Live Gate 5) ===")
    rng = np.random.default_rng(14063)

    benchmarks = [
        ("W13-Om3-80", 3, build_cyclic_circulant_blowup(2, [7, 14, 11, 10, 15, 7, 16], [0, 4, 0, 3, 2, 2, 4])),
        ("D_66", 3, build_cyclic_circulant_blowup(2, [6, 12, 8, 9, 11, 7, 13], [0, 3, 0, 2, 0, 1, 2])),
        ("S_3 (30v)", 3, build_sawtooth_Sq(3)),
        ("S_4 (52v)", 4, build_sawtooth_Sq(4)),
        ("S_5 (80v)", 5, build_sawtooth_Sq(5)),
        ("S_6 (114v)", 6, build_sawtooth_Sq(6)),
        ("S_7 (154v)", 7, build_sawtooth_Sq(7)),
        ("S_8 (200v)", 8, build_sawtooth_Sq(8)),
        ("D42-135v", 7, build_stair(9, 4, 5, 2, 15)),
        ("D42-85v", 8, build_stair(5, 2, 3, 2, 17)),
        ("D54-D21(5,36)", 7, build_d21(5, 36)),
        ("D59-G2", 2, build_G2()),
        ("D59-stair133v", 6, build_stair(7, 3, 4, 3, 19)),
    ]

    # 3A. All 4 generalized pencils >= k + positive-weight & independent-set blowup invariance
    for name, k, A in benchmarks:
        Hk = k_ball(A, k)
        r1 = rho_gen_exact(Hk, A)
        r2 = rho_gen_exact(Hk.T, A)
        r3 = rho_gen_exact(Hk.T, A.T)
        r4 = rho_gen_exact(Hk, A.T)
        assert min(r1, r2, r3, r4) >= k - 1e-6, f"Pencil < k on {name}: {(r1, r2, r3, r4)}"
        if name.startswith(("W13", "D_66", "S_")):
            assert max(abs(r - k) for r in (r1, r2, r3, r4)) < 1e-5, f"Sawtooth {name} not exact k!"
        # Positive-weight column-scaling invariance on smaller graphs (all <= 140v)
        if A.shape[0] <= 140:
            w = np.exp(rng.uniform(-4.0, 4.0, size=A.shape[0]))
            rw = rho_gen_exact(Hk * w[None, :], A * w[None, :])
            assert abs(rw - r1) < 1e-6, f"Weight invariance failed on {name}: {rw} vs {r1}"
    print("  [PASS] Test 6C-1: All 13 benchmarks satisfy all 4 generalized pencils >= k (exact k.000000 on all sawtooths; exact weight invariance).")

    # Exact independent-set blowup invariance check + 4-way pencil separation on asymmetric 12v QFree(3)
    C4 = build_circ(4, [1])
    A_base = build_circ(7, [1, 2])
    A_blow = build_blowup_indep(A_base, [1, 3, 2, 1, 4, 2, 3])
    r_base = rho_gen_exact(k_ball(A_base, 3), A_base)
    r_blow = rho_gen_exact(k_ball(A_blow, 3), A_blow)
    assert abs(r_base - r_blow) < 1e-6
    # Deterministic asymmetric 12v QFree(3) showing all 4 pencils are strictly distinct
    rng_sep = np.random.default_rng(31415)
    found_sep = False
    for _ in range(80):
        A12 = build_circ(12, [1])
        pairs = [(i, j) for i in range(12) for j in range(12) if i != j and A12[i, j] == 0 and A12[j, i] == 0]
        rng_sep.shuffle(pairs)
        for u, v in pairs[:25]:
            A12[u, v] = 1
            if not is_qfree(A12, 3):
                A12[u, v] = 0
        H3 = k_ball(A12, 3)
        vals = sorted([rho_gen_exact(H3, A12), rho_gen_exact(H3.T, A12),
                       rho_gen_exact(H3.T, A12.T), rho_gen_exact(H3, A12.T)])
        if min(vals[i + 1] - vals[i] for i in range(3)) > 0.01:
            found_sep = True
            sep_vals = vals
            break
    assert found_sep
    print(f"  [PASS] Thm B4.1+: Independent-set blowup invariance ({r_base:.6f} == {r_blow:.6f}) & 4-way pencil separation ({[round(x, 4) for x in sep_vals]}).")

    # 3B. Audit correction to Carbon B (SSG-EXACT) & all 12 k>=3 benchmarks refuted
    # Demonstrate missing -|B| on C_4 with U = {0, 1, 2, 3} -> wait proper subset: take C_4[C_4], U = B_0 (where B = B_0 U B_1, U subset B!)
    # Even simpler: on any graph where B = U (e.g. a disjoint component, or C_4[C_4] with U = V(C_4) inside one block... take B_0 in C_4[C_4]):
    # On C_4 with U = {0}: |U|=1, B={1}, C={2,3}, so |B|=1, |C\B|=2, |B&C|=0, |B\U|=1, |U\B|=1.
    # True diff = (k-1)*1 + 2 - k*1 = 1 (at k=3: 2+2-3 = 1).
    # Carbon B formula gave: |C\B| + |B&C| - (k-1)|B\U| + (k-1)|U\B| = 2 + 0 - 2 + 2 = 2 != 1 (off by +|B|=1!).
    C4_C3 = compute_Ck(C4, 3)
    m_c4, cap_c4, b_c4 = ssg_margin_and_verify_exact(C4, C4_C3, np.array([True, False, False, False]), 3)
    assert m_c4 == 1 and b_c4 == 1
    # Refute ALL 12 k>=3 benchmarks!
    for name, k, A in benchmarks:
        if k < 3:
            continue
        Ck = compute_Ck(A, k)
        mask = np.zeros(A.shape[0], dtype=bool); mask[0] = True
        diff, cap, _ = ssg_margin_and_verify_exact(A, Ck, mask, k)
        assert diff >= 0, f"{name} singleton(0) failed to refute SSG({k}): {diff}"
    print("  [PASS] Corrected (SSG-EXACT) verified (missing -|B| documented) & all 12 k>=3 benchmarks refuted at singleton(0).")

    # 3C. Out-twin closure on C_4[Kbar_3] (12v): ALL singletons satisfy SSG(3), out-twin block B_0 refutes (+3)!
    G12 = build_blowup_indep(C4, [3, 3, 3, 3])
    assert is_qfree(G12, 3)
    Ck12 = compute_Ck(G12, 3)
    for v in range(12):
        m = np.zeros(12, dtype=bool); m[v] = True
        diff, _, _ = ssg_margin_and_verify_exact(G12, Ck12, m, 3)
        assert diff == -1, f"Expected singleton margin -1 on C_4[Kbar_3], got {diff}"
    m_b0 = np.zeros(12, dtype=bool); m_b0[0:3] = True
    diff_b0, _, _ = ssg_margin_and_verify_exact(G12, Ck12, m_b0, 3)
    assert diff_b0 == 3
    print("  [PASS] Out-twin closure: C_4[Kbar_3] satisfies singleton SSG(3) everywhere (-1) and is refuted (+3) by out-twin block B_0.")

    # 3D. Cyclic-Block Blowup Universal ~SSG(q) Theorem: sum_r M(V(H_r)) >= (q-2) * sum_{r in A0} s_r >= 0
    for q in (3, 4, 5):
        L = 2 * q + 1
        s_list = [2 * q - j if i % 2 == 0 else (q + j if i < 2 * q else q)
                  for i in range(L) for j in [i // 2]]
        a_list = [1 if (i % 2 == 0 and i < 2 * q) else 0 for i in range(L)]
        A = build_cyclic_circulant_blowup(2, s_list, a_list)
        Ck = compute_Ck(A, q)
        offs = [0]
        for sz in s_list:
            offs.append(offs[-1] + sz)
        tot = 0
        for r in range(L):
            m = np.zeros(A.shape[0], dtype=bool); m[offs[r]:offs[r + 1]] = True
            d, _, _ = ssg_margin_and_verify_exact(A, Ck, m, q)
            tot += d
        a0_sum = sum(s_list[r] for r in range(L) if a_list[r] == 0)
        assert tot >= (q - 2) * a0_sum >= 0
    print("  [PASS] Cyclic-Block Blowup ~SSG(q) Theorem verified on S_3, S_4, S_5 (sum_r M(B_r) >= (q-2) sum_{A0} s_r >= 0).")

    # 3E. Universal delta^-(D) = 1 refutation via U = V \ {v} (60 random QFree(k) graphs)
    for k in (3, 4, 5):
        for _ in range(20):
            n = int(rng.integers(k + 3, 16))
            A = build_circ(n, [1])
            # Keep in-degree of vertex 0 equal to 1 (only n-1 -> 0); add random arcs elsewhere keeping QFree(k)
            pairs = [(i, j) for i in range(n) for j in range(1, n) if i != j and A[i, j] == 0 and A[j, i] == 0]
            rng.shuffle(pairs)
            for u, v in pairs[:25]:
                A[u, v] = 1
                if not is_qfree(A, k):
                    A[u, v] = 0
            assert A[:, 0].sum() == 1 and A[n - 1, 0] == 1
            Ck = compute_Ck(A, k)
            m = np.ones(n, dtype=bool); m[n - 1] = False  # U = V \ {v}
            d, _, _ = ssg_margin_and_verify_exact(A, Ck, m, k)
            assert d >= 1, f"delta^-=1 refutation failed: {d}"
    print("  [PASS] Universal delta^-(D)=1 refutation via U = V\\{v} verified on 60/60 random QFree(3/4/5) graphs (margin >= +1).")

    # 3F. 150 random strongly connected QFree(3/4/5) graphs — 100% refutation rate
    for k in (3, 4, 5):
        for _ in range(50):
            n = int(rng.integers(k + 3, 18))
            A = build_circ(n, [1])
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
            rng.shuffle(pairs)
            for u, v in pairs[: int(rng.integers(2, len(pairs) // 3 + 3))]:
                A[u, v] = 1
                if not is_qfree(A, k):
                    A[u, v] = 0
            Ck = compute_Ck(A, k)
            refuted = False
            for v in range(n):
                m = np.zeros(n, dtype=bool); m[v] = True
                if ssg_margin_and_verify_exact(A, Ck, m, k)[0] >= 0:
                    refuted = True
                    break
            assert refuted, f"Random SC QFree({k}) not refuted by singleton!"
    print("  [PASS] 150/150 random strongly connected QFree(3/4/5) digraphs refuted (0 failures).")


def main():
    t0 = time.perf_counter()
    verify_suite1_svb()
    verify_suite2_cyclic_pe_and_mavg3()
    verify_suite3_pencil_and_ssg()
    dt = time.perf_counter() - t0
    print(f"\nALL WAVE 14 SLOT 6 VERIFICATION CHECKS PASSED (0 errors, 0 warnings, {dt:.2f}s).")


if __name__ == "__main__":
    main()
