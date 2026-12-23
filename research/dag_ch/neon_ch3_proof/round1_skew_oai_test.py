#!/usr/bin/env python3
"""
Targeted check of Generalized Skew-OAI:
  v((A - N_2) + t (A - A^T)) <= 0   for t = 1, 2, 10, 100
and its t -> infinity Eulerian consequence:
  For every Eulerian (or weighted-Eulerian Ax = A^T x) oriented graph,
  is x^T (A - N_2) x <= 0? (In particular, for unweighted Eulerian, sum d^+ <= sum |N^{++}|?)

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_skew_oai_test.py
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261229)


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


def random_eulerian_oriented(n, n_cycles, tf_only=False):
    """Build an Eulerian oriented graph by superimposing random directed cycles and cancelling digons."""
    F = np.zeros((n, n), dtype=int)
    for _ in range(n_cycles):
        L = int(rng.integers(4 if tf_only else 3, min(n, 7) + 1))
        cyc = rng.choice(n, size=L, replace=False)
        # Check if adding cycle keeps entries in {-1, 0, 1}
        ok = True
        for k in range(L):
            u, v = cyc[k], cyc[(k + 1) % L]
            if F[u, v] >= 1:
                ok = False; break
        if not ok:
            continue
        F_new = F.copy()
        for k in range(L):
            u, v = cyc[k], cyc[(k + 1) % L]
            F_new[u, v] += 1
            F_new[v, u] -= 1
        A_new = (F_new > 0).astype(int)
        if tf_only and np.trace(A_new @ A_new @ A_new) > 0:
            continue
        F = F_new
    A = (F > 0).astype(int)
    assert np.all(A.sum(axis=1) == A.sum(axis=0))
    return A


def test_eulerian_avg():
    print("=" * 90)
    print("TEST 1: EULERIAN AVERAGE SNC: sum(d^+ - |N^{++}|) <= 0 ?")
    print("=" * 90)
    for tf_only in [False, True]:
        best_diff = -1e9
        best_dens = 0.0
        best_A = None
        viol = 0
        for trial in range(400):
            n = int(rng.integers(5, 16))
            A = random_eulerian_oriented(n, int(rng.integers(3, 25)), tf_only=tf_only)
            if A.sum() == 0:
                continue
            N2 = n2_mat(A)
            diff = int(A.sum() - N2.sum())
            dens = float(A.sum()) / (n * n)
            if dens > best_dens:
                best_dens = dens
            if diff > best_diff:
                best_diff = diff
                best_A = A.copy()
            if diff > 0:
                viol += 1
        tag = "TF Eulerian" if tf_only else "General Eulerian"
        print(f"  {tag:<18}: violations(sum d+ > sum d++) = {viol}/400 | max(sum d+ - sum d++) = {best_diff:+d} | max |A|/n^2 = {best_dens:.5f}")
        if best_diff > 0:
            n = best_A.shape[0]
            N2 = n2_mat(best_A)
            tri = int(np.trace(best_A @ best_A @ best_A)) // 3
            v1, _ = game_val((best_A - N2) + 1.0 * (best_A - best_A.T))
            v10, _ = game_val((best_A - N2) + 10.0 * (best_A - best_A.T))
            v100, _ = game_val((best_A - N2) + 100.0 * (best_A - best_A.T))
            print(f"    COUNTEREXAMPLE! n={n}, tri={tri}, d+={best_A.sum(axis=1).tolist()}, d++={N2.sum(axis=1).tolist()}")
            print(f"    v(M_1)={v1:+.6f}, v(M_10)={v10:+.6f}, v(M_100)={v100:+.6f}")

    # Direct construction of an unbalanced Eulerian graph (e.g. big clique / tournament + small vertex!)
    # Wait: take a regular tournament T_{2k+1} on {0..2k} and attach a vertex w? No, w must have d+=d-.
    # Take T_5 (d+=2) and subdivide? Or take TWO cliques/tournaments of different sizes glued at 1 vertex!
    # Wait: glue T_3 and T_7 at vertex 0!!
    # At vertex 0: d+ = 1 + 3 = 4, d- = 1 + 3 = 4, d++ = 1 + 3 = 4! Still equal!
    # What if we add a directed 3-cycle connecting a vertex of T_5 to two vertices... wait, let's test
    # direct hill-climbing on v(M_t) for t = 1, 2, 10, 100!
    print("\n" + "=" * 90)
    print("TEST 2: DIRECT HILL-CLIMBING ON v(M_t) FOR t = 1, 2, 10, 100 (GENERAL ORIENTED GRAPHS)")
    print("=" * 90)
    for t in [1.0, 2.0, 10.0, 100.0]:
        best_v = -1e9
        best_info = None
        for n in [6, 7, 8, 9, 10, 11]:
            for restart in range(15):
                p_arc = float(rng.choice([0.5, 0.7, 0.85, 1.0]))
                A = np.zeros((n, n), dtype=int)
                pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
                for i, j in pairs:
                    u = rng.random()
                    if u < 0.5 * p_arc: A[i, j] = 1
                    elif u < p_arc: A[j, i] = 1
                N2 = n2_mat(A)
                cur, cx = game_val((A - N2) + t * (A - A.T))
                for step in range(40):
                    improved = False
                    rng.shuffle(pairs)
                    for i, j in pairs[:25]:
                        o1, o2 = A[i, j], A[j, i]
                        for s1, s2 in [(0, 0), (1, 0), (0, 1)]:
                            if s1 == o1 and s2 == o2: continue
                            A[i, j], A[j, i] = s1, s2
                            N2n = n2_mat(A)
                            val, vx = game_val((A - N2n) + t * (A - A.T))
                            if val > cur + 1e-7:
                                cur, cx = val, vx
                                improved = True
                                break
                            A[i, j], A[j, i] = o1, o2
                        if improved: break
                    if not improved or cur > 1e-4: break
                if cur > best_v:
                    best_v = cur
                    best_info = (n, int(np.trace(A @ A @ A)) // 3, A.copy(), cx.copy())
                if best_v > 1e-4:
                    break
            if best_v > 1e-4:
                break
        n, tri, A, x = best_info
        print(f"  t={t:5.1f}: best v(M_t) = {best_v:+.6f} (n={n}, tri={tri}, supp={int((x>1e-5).sum())}/{n})")
        if best_v > 1e-5:
            N2 = n2_mat(A)
            v1, _ = game_val((A - N2) + 1.0 * (A - A.T))
            v0, _ = game_val((A - N2))
            print(f"    !! FOUND v(M_{t}) > 0 !! v(M_0)={v0:+.6f}, v(M_1)={v1:+.6f}, x={np.round(x, 4)}")
            print(f"    d+={A.sum(axis=1).tolist()}, d-={A.sum(axis=0).tolist()}, d++={N2.sum(axis=1).tolist()}")


if __name__ == "__main__":
    test_eulerian_avg()
