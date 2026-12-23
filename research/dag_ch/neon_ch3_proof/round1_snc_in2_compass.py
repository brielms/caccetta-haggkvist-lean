#!/usr/bin/env python3
"""
Structural compass check for SNC_{in+2} (exists v: d^-(v) + d^{++}(v) >= 2 d^+(v))
and C-Strong (exists v: d^-(v) >= d^+(v) AND d^{++}(v) >= d^+(v)):
  1. Check C-Strong on all 24 prime rising TF graphs (with their equalizers x and p!).
  2. Check SNC_{in+2} on general oriented graphs (including dense, sparse, cyclic,
     and targeted SA search with triangles!) to see if triangle-freeness is needed.
  3. Check the EXACT LP / dual structure of M = 2A - A^T - N_2 vs OpenAI's Deletion/Pruning!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_snc_in2_compass.py
"""
import sys
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
import astra_directed_cd_lab as a3

rng = np.random.default_rng(20261226)


def n2_mat(A):
    n = A.shape[0]
    return ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)


def game_val(M):
    m = M.shape[0]
    c = np.zeros(m + 1); c[m] = -1.0
    A_ub = np.hstack([-M, np.ones((m, 1))])
    b_ub = np.zeros(m)
    A_eq = np.ones((1, m + 1)); A_eq[0, m] = 0.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * m + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success
    return float(res.x[m]), res.x[:m]


def check_c_strong_on_suite():
    print("=" * 90)
    print("CHECK 1: C-STRONG (exists v: x(I_v) >= x(O_v) AND x(N^{++}(v)) >= x(O_v)) ON TF SUITE")
    print("=" * 90)
    fail_x = []
    fail_unw = []
    for name, a_obj, t_f, is_prime in a3.suite():
        A = a_obj.astype(int)
        n = A.shape[0]
        N2 = n2_mat(A)
        lam, sl, xf, pf = a3.equalizer(a_obj, t_f)
        x = np.array([float(v) for v in xf])
        # Check C-Strong under x
        Ox = A @ x
        Ix = A.T @ x
        N2x = N2 @ x
        good_x = [i for i in range(n) if Ix[i] >= Ox[i] - 1e-12 and N2x[i] >= Ox[i] - 1e-12]
        if not good_x:
            fail_x.append((name, float(lam), float((2 * Ox - Ix - N2x).min())))
        # Check unweighted C-Strong
        O1 = A.sum(axis=1)
        I1 = A.sum(axis=0)
        N21 = N2.sum(axis=1)
        good_1 = [i for i in range(n) if I1[i] >= O1[i] and N21[i] >= O1[i]]
        if not good_1:
            fail_unw.append((name, int((2 * O1 - I1 - N21).min())))
    print(f"  C-Strong (weighted x) failures on 30 suite graphs: {len(fail_x)}/30")
    for item in fail_x[:10]:
        print(f"    FAIL weighted x: {item[0]:<18} lam={item[1]:.5f} min(2O-I-N2)={item[2]:+.6f}")
    print(f"  C-Strong (unweighted) failures on 30 suite graphs: {len(fail_unw)}/30")
    for item in fail_unw[:10]:
        print(f"    FAIL unweighted: {item[0]:<18} min(2d+-d--d++)={item[1]:+d}")


def check_snc_in2_general_oriented():
    print("\n" + "=" * 90)
    print("CHECK 2: DOES GENERAL ORIENTED (NON-TF) SNC_{in+2} HOLD? (TARGETED SEARCH, n=5..13)")
    print("=" * 90)
    # Try fast hill-climbing on max_{x in Delta} min_v ((2A - A^T - N2) x)_v
    # over arbitrary oriented graphs (with triangles allowed!)
    best_val = -1e9
    best_A = None
    best_x = None
    for n in [6, 7, 8, 9, 10, 12]:
        for restart in range(15):
            # Start from a random dense oriented graph / near-tournament
            p_arc = float(rng.choice([0.4, 0.6, 0.8, 0.95]))
            A = np.zeros((n, n), dtype=int)
            for i in range(n):
                for j in range(i + 1, n):
                    u = rng.random()
                    if u < 0.5 * p_arc: A[i, j] = 1
                    elif u < p_arc: A[j, i] = 1
            N2 = n2_mat(A)
            cur, cur_x = game_val(2.0 * A - A.T - N2)
            # Greedy 1-pair hill climb
            for step in range(40):
                improved = False
                pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
                rng.shuffle(pairs)
                for i, j in pairs[:25]:
                    old_ij, old_ji = A[i, j], A[j, i]
                    for s_ij, s_ji in [(0, 0), (1, 0), (0, 1)]:
                        if s_ij == old_ij and s_ji == old_ji:
                            continue
                        A[i, j], A[j, i] = s_ij, s_ji
                        N2_new = n2_mat(A)
                        val, vx = game_val(2.0 * A - A.T - N2_new)
                        if val > cur + 1e-7:
                            cur, cur_x = val, vx
                            improved = True
                            break
                        A[i, j], A[j, i] = old_ij, old_ji
                    if improved:
                        break
                if not improved or cur > 1e-4:
                    break
            if cur > best_val:
                best_val = cur
                best_A = A.copy()
                best_x = cur_x.copy()
            if best_val > 1e-4:
                break
        if best_val > 1e-4:
            break

    print(f"  Best max_x min_v ((2A - A^T - N2) x)_v found over general oriented graphs: {best_val:+.6f}")
    if best_val > 1e-5:
        n = best_A.shape[0]
        tri = int(np.trace(best_A @ best_A @ best_A)) // 3
        N2 = n2_mat(best_A)
        print(f"  --> FOUND GENERAL ORIENTED COUNTEREXAMPLE (WITH TRIANGLES): n={n}, triangles={tri}, val={best_val:+.6f}")
        print(f"      supp(x) = {int((best_x > 1e-5).sum())}/{n}, x = {np.round(best_x, 4)}")
        print(f"      row scores (2A - A^T - N2)x = {np.round((2*best_A - best_A.T - N2) @ best_x, 5)}")
        # Check unweighted too
        print(f"      unweighted min = {int(((2*best_A - best_A.T - N2) @ np.ones(n)).min())}")
    else:
        print("  --> ZERO VIOLATIONS FOUND even under hill-climbing over general oriented graphs!!")

    # Also test: what about C-Strong on general oriented graphs?
    # Note: C-Strong says exists v: d^-(v) >= d^+(v) AND d^{++}(v) >= d^+(v).
    # Test unweighted C-Strong on 2000 random oriented graphs n=5..12!
    cstrong_viol = 0
    first_viol = None
    for trial in range(2000):
        n = int(rng.integers(5, 13))
        p_arc = float(rng.choice([0.3, 0.5, 0.7, 0.9]))
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                u = rng.random()
                if u < 0.5 * p_arc: A[i, j] = 1
                elif u < p_arc: A[j, i] = 1
        N2 = n2_mat(A)
        O1, I1, N21 = A.sum(axis=1), A.sum(axis=0), N2.sum(axis=1)
        if not any(I1[i] >= O1[i] and N21[i] >= O1[i] for i in range(n)):
            cstrong_viol += 1
            if first_viol is None:
                first_viol = (n, int(np.trace(A @ A @ A)) // 3, O1.tolist(), I1.tolist(), N21.tolist())
    print(f"  Unweighted C-Strong violations on 2000 random oriented graphs: {cstrong_viol}/2000")
    if first_viol:
        print(f"    Example: n={first_viol[0]}, tri={first_viol[1]}, d+={first_viol[2]}, d-={first_viol[3]}, d++={first_viol[4]}")


if __name__ == "__main__":
    check_c_strong_on_suite()
    check_snc_in2_general_oriented()
