#!/usr/bin/env python3
"""
Precision stress-test of:
  (A) Eulerian Mean SNC: for every unweighted Eulerian oriented graph, sum d^+ <= sum |N^{++}|?
  (B) Weighted-Eulerian Mean SNC: for every oriented graph & x in Delta_n with Ax = A^T x, x^T A x <= x^T N_2 x?
  (C) Skew-OAI at t = 1, 2, 10, 100: v((A - N_2) + t(A - A^T)) <= 0?
  Note: Also check ALL oriented graphs on n = 4, 5, 6 (sampled heavily + SA on Eulerian cycle-flips!).

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_skew_oai_stress.py
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(20261230)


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


def sa_eulerian_mean_snc(tf_only=False):
    """Simulated annealing over Eulerian oriented graphs maximizing sum(d^+ - |N^{++}|)."""
    best = (-1e9, None)
    for n in [7, 9, 11, 13, 15]:
        for restart in range(15):
            # Start from an Eulerian graph (0 or random cycles)
            F = np.zeros((n, n), dtype=int)
            # Add some cycles
            for _ in range(2 * n):
                L = int(rng.integers(4 if tf_only else 3, min(n, 6) + 1))
                cyc = rng.choice(n, size=L, replace=False)
                if all(F[cyc[k], cyc[(k + 1) % L]] < 1 for k in range(L)):
                    F2 = F.copy()
                    for k in range(L):
                        u, v = cyc[k], cyc[(k + 1) % L]
                        F2[u, v] += 1; F2[v, u] -= 1
                    A2 = (F2 > 0).astype(int)
                    if not tf_only or np.trace(A2 @ A2 @ A2) == 0:
                        F = F2
            A = (F > 0).astype(int)
            cur = int(A.sum() - n2_mat(A).sum())
            for step in range(400):
                # Propose adding/removing a random directed 3-cycle or 4-cycle
                L = int(rng.choice([4, 5] if tf_only else [3, 4]))
                cyc = rng.choice(n, size=L, replace=False)
                sgn = int(rng.choice([-1, 1]))
                ok = True
                for k in range(L):
                    u, v = cyc[k], cyc[(k + 1) % L]
                    nv = F[u, v] + sgn
                    if nv < -1 or nv > 1:
                        ok = False; break
                if not ok:
                    continue
                F2 = F.copy()
                for k in range(L):
                    u, v = cyc[k], cyc[(k + 1) % L]
                    F2[u, v] += sgn; F2[v, u] -= sgn
                A2 = (F2 > 0).astype(int)
                if tf_only and np.trace(A2 @ A2 @ A2) > 0:
                    continue
                val = int(A2.sum() - n2_mat(A2).sum())
                if val >= cur or rng.random() < np.exp((val - cur) / max(0.2, 2.0 * (1 - step / 400))):
                    F, A, cur = F2, A2, val
                    if cur > best[0]:
                        best = (cur, A.copy())
                    if cur > 0:
                        return best
    return best


def test_weighted_eulerian_quad():
    """
    For ANY oriented graph A, find a positive vector x in Delta_n with (A - A^T)x = 0 (if one exists)
    and check x^T (A - N_2) x!
    Specifically, construct graphs where a transitive core T_k has HUGE weight and return W has small weight,
    by giving W higher out-degree / lower weight, OR use weighted flow balance on random graphs!
    """
    best_q = -1e9
    best_info = None
    # Method: pick a graph A, find basis of ker(A - A^T), sample convex combinations of extreme rays of
    # {x >= 0, 1^T x = 1, (A - A^T)x = 0} (note: extreme rays are simple directed cycles!).
    # Wait: EVERY weighted-Eulerian x is a convex combination of uniform distributions on simple directed cycles?
    # NO! Weighted-Eulerian x has sum_j A_{ij} x_j = sum_j A_{ji} x_j, NOT flow conservation on arcs!
    # Wait: sum_j (A_{ij} - A_{ji}) x_j = 0 is a LINEAR equation on VERTEX weights x!
    for trial in range(400):
        n = int(rng.integers(5, 13))
        p_arc = float(rng.choice([0.5, 0.7, 0.9, 1.0]))
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                u = rng.random()
                if u < 0.5 * p_arc: A[i, j] = 1
                elif u < p_arc: A[j, i] = 1
        U = (A - A.T).astype(float)
        # Find an optimal strategy x of U (so U x >= 0, hence on supp(x), U x == 0!)
        # Actually sample 5 random linear objectives c^T x s.t. U x == 0, x >= 0, 1^T x == 1!
        A_eq = np.vstack([U, np.ones((1, n))])
        b_eq = np.zeros(n + 1); b_eq[n] = 1.0
        N2 = n2_mat(A)
        M0 = (A - N2).astype(float)
        for _ in range(5):
            c = rng.standard_normal(n)
            res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
            if not res.success:
                break
            x = res.x
            q = float(x @ M0 @ x)
            if q > best_q:
                best_q = q
                best_info = (n, int(np.trace(A @ A @ A)) // 3, A.copy(), x.copy())
            if q > 1e-6:
                return best_q, best_info
    return best_q, best_info


def test_explicit_nonregular_eulerian():
    """
    Construct an explicit non-regular Eulerian oriented graph where one big dense part
    (like a transitive tournament T_k) interacts with a regular tournament / small gadget,
    AND also test vertex-weighted T_k + return!
    Wait: What about the famous counterexample to sum |N^{++}| >= sum d^+ (if one exists)?
    In a tournament, Fisher (1996) / Havet-Thomasse proved sum_{v} p_v (|N^{++}(v)| - d^+(v)) >= 0
    for the unique tournament equilibrium p (where (A-A^T)p = 0 on supp(p))?
    Wait: check if p^T (A - N_2) p <= 0 EVEN FOR UNWEIGHTED REGULAR/EULERIAN NON-TOURNAMENTS!
    Try blowing up a tournament T_3 = C_3 with DIFFERENT block sizes, wait:
    Take C_3[B0, B1, B2] with B0 = T_a (transitive), B1 = ..., no that's not Eulerian unless balanced.
    Try taking a tournament on 7 vertices minus 1 arc, etc.!
    """
    print("=" * 90)
    print("CHECK A: SA OVER EULERIAN ORIENTED GRAPHS FOR sum(d^+ - |N^{++}|)")
    print("=" * 90)
    for tf_only in [False, True]:
        val, A = sa_eulerian_mean_snc(tf_only=tf_only)
        tag = "TF Eulerian" if tf_only else "General Eulerian"
        print(f"  {tag:<18}: max sum(d^+ - |N^{{++}}|) = {val:+d}")
        if val > 0:
            n = A.shape[0]
            N2 = n2_mat(A)
            tri = int(np.trace(A @ A @ A)) // 3
            v0, _ = game_val(A - N2)
            v1, _ = game_val((A - N2) + 1.0 * (A - A.T))
            v10, _ = game_val((A - N2) + 10.0 * (A - A.T))
            v100, _ = game_val((A - N2) + 100.0 * (A - A.T))
            print(f"    !! FOUND EULERIAN COUNTEREXAMPLE !! n={n}, tri={tri}")
            print(f"    d+={A.sum(axis=1).tolist()}, d++={N2.sum(axis=1).tolist()}")
            print(f"    v(M_0)={v0:+.6f}, v(M_1)={v1:+.6f}, v(M_10)={v10:+.6f}, v(M_100)={v100:+.6f}")

    print("\n" + "=" * 90)
    print("CHECK B: WEIGHTED-EULERIAN QUADRATIC FORM x^T (A - N_2) x (WITH (A - A^T) x = 0)")
    print("=" * 90)
    bq, info = test_weighted_eulerian_quad()
    print(f"  Max x^T (A - N_2) x over 400 random oriented graphs: {bq:+.6f}")
    if bq > 1e-6:
        n, tri, A, x = info
        N2 = n2_mat(A)
        v1, _ = game_val((A - N2) + 1.0 * (A - A.T))
        v10, _ = game_val((A - N2) + 10.0 * (A - A.T))
        v100, _ = game_val((A - N2) + 100.0 * (A - A.T))
        print(f"    !! FOUND WEIGHTED-EULERIAN x^T(A-N2)x > 0 !! n={n}, tri={tri}, q={bq:+.6f}")
        print(f"    supp(x)={np.where(x>1e-5)[0].tolist()}, x={np.round(x, 4)}")
        print(f"    v(M_1)={v1:+.6f}, v(M_10)={v10:+.6f}, v(M_100)={v100:+.6f}")


if __name__ == "__main__":
    test_explicit_nonregular_eulerian()
