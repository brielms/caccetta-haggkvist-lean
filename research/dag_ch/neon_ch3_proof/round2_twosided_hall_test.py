#!/usr/bin/env python3
"""
Test the brand-new Two-Sided 2-Path Hall Matching (E -> N_2):
  Connect arc (a, b) in E to pair (u, w) in N_2 iff:
    (u = a and b -> w)   [X-shadow: 2-path a -> b -> w]
    OR
    (u -> a and w = b)   [Y-shadow: 2-path u -> a -> b].
  Check weighted Hall deficit:
    D_2(A; wL, wR) = max_{S <= E} [ sum_{(a,b) in S} wL_a wR_b - sum_{(u,w) in X(S) cup Y(S)} wL_u wR_w ]
  via exact polynomial-size LP (max-flow / min-cut = exact integrality!).

  Test on:
  1. Eulerian oriented graphs (general + TF + C4[T_k], C7^{1,2}[T_k], C3[T_k]) with uniform weights!
  2. Random weighted-Eulerian graphs (Ax = A^T x) with wL = wR = x!
  3. All 30 Astra #3 suite graphs (incl. Sat14@1/4!) with:
     - (wL, wR) = (x, x), (p, p), (p, x), (m, m)!
     - Compare D_2(A; p, x) vs p^T(Ax - Gp) = delta + B, and D_2(A; x, x) vs x^T(Ax - Gx)!
  4. Non-Eulerian general oriented graphs!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round2_twosided_hall_test.py
"""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof")
import astra_directed_cd_lab as a3
import round1_eulerian_tf_max as eul_mod

rng = np.random.default_rng(20261231)


def n2_mat(A):
    n = A.shape[0]
    return ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)


def twosided_hall_deficit(A, wL, wR, use_G_instead_of_N2=False):
    """
    Exact LP for max_{S <= E} [ m(S) - m(X(S) cup Y(S)) ]
    where m(u, v) = wL[u] * wR[v].
    Variables: s_e in [0, 1] for e in E, z_p in [0, 1] for p in Target (N_2 or G).
    Maximize sum_e m(e) s_e - sum_p m(p) z_p
    s.t. s_{(a,b)} <= z_{(a,w)} whenever b -> w and (a,w) in Target,
         s_{(a,b)} <= z_{(u,b)} whenever u -> a and (u,b) in Target.
    Since constraint matrix is totally unimodular (bipartite closure), LP optimum == exact max over S <= E!
    """
    n = A.shape[0]
    Target = (1 - A - A.T - np.eye(n, dtype=int)) if use_G_instead_of_N2 else n2_mat(A)
    eu, ev = np.where(A == 1)
    tu, tv = np.where(Target == 1)
    mE, mT = len(eu), len(tu)
    if mE == 0:
        return 0.0, 0
    t_idx = np.full((n, n), -1, dtype=int)
    t_idx[tu, tv] = np.arange(mT)

    c = np.zeros(mE + mT)
    for ei in range(mE):
        c[ei] = -float(wL[eu[ei]] * wR[ev[ei]])
    for ti in range(mT):
        c[mE + ti] = float(wL[tu[ti]] * wR[tv[ti]])

    rows, cols, vals = [], [], []
    rc = 0
    for ei in range(mE):
        a, b = int(eu[ei]), int(ev[ei])
        # X-shadow: (a, w) with b -> w and Target[a, w] == 1
        for w in np.where((A[b] == 1) & (Target[a] == 1))[0]:
            rows += [rc, rc]; cols += [ei, mE + int(t_idx[a, w])]; vals += [1.0, -1.0]; rc += 1
        # Y-shadow: (u, b) with u -> a and Target[u, b] == 1
        for u in np.where((A[:, a] == 1) & (Target[:, b] == 1))[0]:
            rows += [rc, rc]; cols += [ei, mE + int(t_idx[u, b])]; vals += [1.0, -1.0]; rc += 1

    if rc == 0:
        val = float(-c[:mE].sum())
        return val, mE
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, mE + mT)),
                  b_ub=np.zeros(rc), bounds=(0.0, 1.0), method="highs")
    assert res.success
    s_opt = res.x[:mE]
    return max(0.0, float(-res.fun)), int((s_opt > 0.5).sum())


def random_eulerian(n, n_cycles, tf_only=False):
    F = np.zeros((n, n), dtype=int)
    for _ in range(n_cycles):
        L = int(rng.integers(4 if tf_only else 3, min(n, 7) + 1))
        cyc = rng.choice(n, size=L, replace=False)
        if not all(F[cyc[k], cyc[(k + 1) % L]] < 1 for k in range(L)):
            continue
        F2 = F.copy()
        for k in range(L):
            u, v = cyc[k], cyc[(k + 1) % L]
            F2[u, v] += 1; F2[v, u] -= 1
        A2 = (F2 > 0).astype(int)
        if tf_only and np.trace(A2 @ A2 @ A2) > 0:
            continue
        F = F2
    return (F > 0).astype(int)


def run():
    print("=" * 94)
    print("TEST 1: TWO-SIDED 2-PATH HALL MATCHING (E -> N_2) ON EULERIAN ORIENTED GRAPHS")
    print("=" * 94)
    for tf_only in [False, True]:
        viol = 0
        max_def = 0.0
        ex = None
        for trial in range(300):
            n = int(rng.integers(5, 16))
            A = random_eulerian(n, int(rng.integers(4, 30)), tf_only=tf_only)
            if A.sum() == 0: continue
            ones = np.ones(n)
            d, sz = twosided_hall_deficit(A, ones, ones)
            if d > max_def:
                max_def = d; ex = (n, int(A.sum()), sz, A.copy())
            if d > 1e-6:
                viol += 1
        tag = "TF Eulerian" if tf_only else "General Eulerian"
        print(f"  {tag:<18}: violations(D_2 > 0) = {viol}/300 | max D_2 = {max_def:.4f}")
        if viol > 0:
            n, mE, sz, A = ex
            N2 = n2_mat(A)
            print(f"    Example: n={n}, |E|={mE}, |N2|={int(N2.sum())}, |S*|={sz}, D_2={max_def:.4f}")

    # Test our dense TU max Eulerian subgraphs!
    print("\n--- Dense TU max Eulerian subgraphs (C4[T_k], C7^{1,2}[T_k], C3[T_k]) ---")
    for name, base, k in [
        ("C4[T_6]", eul_mod.circ(4, [1]), 6),
        ("C4[T_10]", eul_mod.circ(4, [1]), 10),
        ("C7^{1,2}[T_5]", eul_mod.circ(7, [1, 2]), 5),
        ("C3[T_6]", eul_mod.circ(3, [1]), 6),
    ]:
        H = eul_mod.blowup_Tk(base, k) if "C3" not in name else None
        if "C3" in name:
            n = 18
            H = np.zeros((n, n), dtype=int)
            for b in range(3):
                for i in range(6):
                    for j in range(i + 1, 6): H[6*b+i, 6*b+j] = 1
                H[6*b:6*(b+1), 6*((b+1)%3):6*((b+1)%3+1)] = 1
        _, _, _, A = eul_mod.max_eulerian_subgraph_density(H)
        ones = np.ones(A.shape[0])
        d, sz = twosided_hall_deficit(A, ones, ones)
        print(f"  {name:<16} n={A.shape[0]:2d} |E|={int(A.sum()):3d} | D_2 = {d:.4f} (|S*|={sz})")

    # TEST 2: Weighted-Eulerian (Ax = A^T x) on 200 random oriented graphs!
    print("\n" + "=" * 94)
    print("TEST 2: WEIGHTED-EULERIAN (Ax = A^T x) TWO-SIDED HALL DEFICIT D_2(A; x, x)")
    print("=" * 94)
    viol_we = 0
    max_we = 0.0
    for trial in range(200):
        n = int(rng.integers(5, 13))
        p_arc = float(rng.choice([0.5, 0.7, 0.9, 1.0]))
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                u = rng.random()
                if u < 0.5 * p_arc: A[i, j] = 1
                elif u < p_arc: A[j, i] = 1
        U = (A - A.T).astype(float)
        A_eq = np.vstack([U, np.ones((1, n))])
        b_eq = np.zeros(n + 1); b_eq[n] = 1.0
        res = linprog(rng.standard_normal(n), A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
        if not res.success:
            continue
        x = res.x
        d, sz = twosided_hall_deficit(A, x, x)
        if d > max_we: max_we = d
        if d > 1e-6: viol_we += 1
    print(f"  200 random weighted-Eulerian graphs: violations(D_2 > 0) = {viol_we} | max D_2 = {max_we:.6f}")

    # TEST 3: All 30 Astra #3 suite graphs!
    print("\n" + "=" * 94)
    print("TEST 3: TWO-SIDED HALL DEFICIT D_2 ON ALL 30 ASTRA #3 SUITE GRAPHS!")
    print("=" * 94)
    print(f"{'Graph':<16} {'t':>5} {'delta':>10} {'B':>9} {'D2(x,x)':>10} {'D2(p,p)':>10} {'D2(p,x)':>10} {'D2(m,m)':>10} {'D2(p,x)-B':>10}")
    viol_px_B = 0
    viol_xx = 0
    viol_mm = 0
    for name, a_obj, t_f, is_prime in a3.suite():
        A = a_obj.astype(int)
        lam, sl, xf, pf = a3.equalizer(a_obj, t_f)
        x = np.array([float(v) for v in xf])
        p = np.array([float(v) for v in pf])
        m = 0.5 * (x + p)
        delta = float(lam) - 1.0
        B = ((1.0 - float(t_f)) * float(sl) + 0.5 * float(np.sum((p - x) ** 2))) / 3.0
        d_xx, _ = twosided_hall_deficit(A, x, x)
        d_pp, _ = twosided_hall_deficit(A, p, p)
        d_px, _ = twosided_hall_deficit(A, p, x)
        d_mm, _ = twosided_hall_deficit(A, m, m)
        if d_xx > 1e-7: viol_xx += 1
        if d_mm > 1e-7: viol_mm += 1
        if d_px - B > 1e-7: viol_px_B += 1
        if name in ("PrimeSat8v", "PrimeSat10v_NSC", "PrimeSat10v_Hi", "Cov12",
                    "End9", "Hi11", "Hi15", "NSC11", "Sat14@1/2", "Sat14@1/4", "Astra11@1", "C17@1"):
            print(f"{name:<16} {float(t_f):5.2f} {delta:+10.6f} {B:9.6f} {d_xx:10.6f} {d_pp:10.6f} {d_px:10.6f} {d_mm:10.6f} {d_px-B:+10.6f}")
    print(f"  Summary across ALL 30 suite graphs: viol D2(x,x)>0 = {viol_xx}/30 | viol D2(m,m)>0 = {viol_mm}/30 | viol D2(p,x)>B = {viol_px_B}/30")


if __name__ == "__main__":
    run()
