#!/usr/bin/env python3
"""
Test the astonishing discovery from Test 2:
  1. Does there ALWAYS exist p in Delta_n such that (A - N_2)^T p <= 0 AND (A - A^T) p >= 0?
     (If true, it would prove v((A - N_2) + t(A - A^T)) <= 0 for ALL t >= 0, hence CH(3)!)
  2. Does v((A - N_2) + t(A - A^T)) <= 0 hold for ALL t >= 0 on ALL oriented graphs,
     OR can we build an Eulerian / non-Eulerian oriented graph (with or without triangles)
     where v((A - N_2) + t(A - A^T)) > 0 for some t > 1 (or t = 1)?
  3. Check the EXACT Eulerian quadratic form x_0^T (A - N_2) x_0 when (A - A^T) x_0 = 0!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_Mt_discovery.py
"""
import sys
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
import astra_directed_cd_lab as a3

rng = np.random.default_rng(20261228)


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


def test_single_p(A):
    """
    Check feasibility of:
      p >= 0, 1^T p = 1, (A - N2)^T p <= eps * 1, -(A - A^T) p <= eps * 1
    Minimize eps! If eps <= 0, then SINGLE p works for ALL t >= 0!
    """
    n = A.shape[0]
    N2 = n2_mat(A)
    M0T = (A - N2).T.astype(float)
    U = (A - A.T).astype(float)
    # Vars: p (n), eps (1)
    c = np.zeros(n + 1); c[n] = 1.0
    A_ub = np.vstack([
        np.hstack([M0T, -np.ones((n, 1))]),
        np.hstack([-U, -np.ones((n, 1))]),
    ])
    b_ub = np.zeros(2 * n)
    A_eq = np.ones((1, n + 1)); A_eq[0, n] = 0.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success
    return float(res.x[n]), res.x[:n]


def run_all():
    print("=" * 92)
    print("CHECK 1: SINGLE-p DUALITY: exists p in Delta_n with (A-N2)^T p <= 0 AND (A-A^T) p >= 0?")
    print("=" * 92)
    viol_suite = 0
    for name, a_obj, t_f, is_prime in a3.suite():
        A = a_obj.astype(int)
        eps, p = test_single_p(A)
        if eps > 1e-7 or name in ("PrimeSat8v", "Cov12", "End9", "Sat14@1/4", "Hi11", "NSC11"):
            supp = np.where(p > 1e-6)[0].tolist()
            print(f"  {name:<16} | min_eps = {eps:+.7f} | supp(p)={supp}")
        if eps > 1e-7:
            viol_suite += 1
    print(f"  Suite (30 graphs) single-p violations: {viol_suite}/30")

    # Test 500 random oriented graphs (with triangles) AND 500 random TF oriented graphs!
    for label, tf_only in [("500 random oriented (incl. tri)", False), ("500 random TF oriented", True)]:
        viol = 0
        worst = (-1e9, None)
        for trial in range(500):
            n = int(rng.integers(5, 14))
            A = np.zeros((n, n), dtype=int)
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            rng.shuffle(pairs)
            p_arc = float(rng.choice([0.4, 0.6, 0.8, 1.0]))
            for i, j in pairs:
                u = rng.random()
                if u < 0.5 * p_arc:
                    A[i, j] = 1
                    if tf_only and np.trace(A @ A @ A) > 0:
                        A[i, j] = 0
                elif u < p_arc:
                    A[j, i] = 1
                    if tf_only and np.trace(A @ A @ A) > 0:
                        A[j, i] = 0
            eps, p = test_single_p(A)
            if eps > worst[0]:
                worst = (eps, (n, A.copy(), p.copy()))
            if eps > 1e-6:
                viol += 1
        print(f"  {label}: single-p violations = {viol}/500, worst eps = {worst[0]:+.6f}")
        if viol > 0:
            n, A, p = worst[1]
            tri = int(np.trace(A @ A @ A)) // 3
            N2 = n2_mat(A)
            v1, _ = game_val((A - N2) + 1.0 * (A - A.T))
            v10, _ = game_val((A - N2) + 10.0 * (A - A.T))
            v100, _ = game_val((A - N2) + 100.0 * (A - A.T))
            print(f"    Worst example: n={n}, tri={tri}, eps={worst[0]:+.6f} | v(M_1)={v1:+.6f}, v(M_10)={v10:+.6f}, v(M_100)={v100:+.6f}")

    # CHECK 2: Build explicit dense Eulerian TF digraph (transitive tournament V0 + return V1->V2->V3)
    # and check x0^T (A - G) x0 and v(M_t) for t = 1, 2, 10, 100!
    print("\n" + "=" * 92)
    print("CHECK 2: EXPLICIT EULERIAN TF DIGRAPHS & LARGE-t M_t TEST")
    print("=" * 92)
    # Construct a balanced Eulerian TF digraph from a transitive tournament T_k + return!
    # Also test Astra #2's A12 and A17 with single_p and M_t for t = 1, 2, 10, 100!
    def circ(n, steps):
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for s in steps: A[i, (i + s) % n] = 1
        return A
    A12 = circ(12, [1, 2, 4, 5, 9]); A12[0, 4] = 0; A12[2, 6] = 0
    A17 = circ(17, [1, 2, 3, 5, 6, 7, 13]); A17[2, 5] = 0; A17[15, 1] = 0
    for nm, A in [("A12", A12), ("A17", A17)]:
        eps, _ = test_single_p(A)
        N2 = n2_mat(A)
        vals = [game_val((A - N2) + t * (A - A.T))[0] for t in (0, 1, 2, 10, 100)]
        print(f"  {nm:<6} | single-p eps={eps:+.6f} | v(M_t) for t=0,1,2,10,100: {[round(v, 5) for v in vals]}")

    # Try hill-climbing on single-p eps AND on v(M_10) over general oriented & TF graphs!
    for tf_only in [False, True]:
        best_eps = -1e9
        best_v10 = -1e9
        best_v1 = -1e9
        best_G = None
        for n in [7, 8, 9, 10]:
            for restart in range(12):
                A = np.zeros((n, n), dtype=int)
                pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
                rng.shuffle(pairs)
                p_arc = float(rng.choice([0.5, 0.7, 0.9]))
                for i, j in pairs:
                    u = rng.random()
                    if u < 0.5 * p_arc:
                        A[i, j] = 1
                        if tf_only and np.trace(A @ A @ A) > 0: A[i, j] = 0
                    elif u < p_arc:
                        A[j, i] = 1
                        if tf_only and np.trace(A @ A @ A) > 0: A[j, i] = 0
                cur, _ = test_single_p(A)
                for step in range(30):
                    improved = False
                    rng.shuffle(pairs)
                    for i, j in pairs[:20]:
                        o1, o2 = A[i, j], A[j, i]
                        for s1, s2 in [(0, 0), (1, 0), (0, 1)]:
                            if s1 == o1 and s2 == o2: continue
                            A[i, j], A[j, i] = s1, s2
                            if tf_only and np.trace(A @ A @ A) > 0:
                                A[i, j], A[j, i] = o1, o2
                                continue
                            val, _ = test_single_p(A)
                            if val > cur + 1e-7:
                                cur = val
                                improved = True
                                break
                            A[i, j], A[j, i] = o1, o2
                        if improved: break
                    if not improved or cur > 1e-3: break
                N2 = n2_mat(A)
                v1, _ = game_val((A - N2) + 1.0 * (A - A.T))
                v10, _ = game_val((A - N2) + 10.0 * (A - A.T))
                if cur > best_eps:
                    best_eps = cur; best_G = (n, int(np.trace(A @ A @ A)) // 3, A.copy(), v1, v10)
                best_v1 = max(best_v1, v1)
                best_v10 = max(best_v10, v10)
        tag = "TF-only" if tf_only else "General oriented"
        print(f"  Hill-climb ({tag}): best single-p eps={best_eps:+.6f}, best v(M_1)={best_v1:+.6f}, best v(M_10)={best_v10:+.6f}")
        if best_eps > 1e-6:
            n, tri, A, v1, v10 = best_G
            print(f"    Best single-p viol: n={n}, tri={tri}, eps={best_eps:+.6f}, v(M_1)={v1:+.6f}, v(M_10)={v10:+.6f}")


if __name__ == "__main__":
    run_all()
