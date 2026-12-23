#!/usr/bin/env python3
"""
Fast 5-second test of:
  1. Weighted C-Strong: does EVERY oriented graph D and EVERY x in Delta_n have a vertex v
     with x(I_v) >= x(O_v) AND x(N^{++}(v)) >= x(O_v)?
     Note: Weighted C-Strong FAILS for (D, x) iff for EVERY v in supp(x),
       min(x(I_v) - x(O_v), x(N^{++}(v)) - x(O_v)) < 0!
     We test this on PrimeSat8v, End9, C7^{1,2}, and random oriented graphs!
  2. Large-t interpolation M_t = (A - N_2) + t (A - A^T) for t in {0, 0.5, 1, 2, 5, 20, 100}!
     Wait: if v(M_t) > 0 for t = 2 or t = 10 on ANY TF or oriented graph, we learn
     EXACTLY why t = 1 is special!
  3. Maximum x^T A x for weighted-Eulerian (A x = A^T x) TF digraphs!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_sharp_tests.py
"""
import sys
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
import astra_directed_cd_lab as a3

rng = np.random.default_rng(20261227)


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


def test_cstrong_arbitrary_weights():
    print("=" * 90)
    print("TEST 1: WEIGHTED C-STRONG WITH ARBITRARY WEIGHTS x in Delta_n")
    print("=" * 90)
    # For a given graph A, a subset S <= V can be assigned "fail via I_v < O_v"
    # and V \ S assigned "fail via N2_v < O_v".
    # By LP, there exists x in Delta_n violating C-Strong with choice S iff
    # max_{x in Delta_n} min( min_{i in S} ((A - A^T)x)_i, min_{j notin S} ((A - N2)x)_j ) > 0!
    # Wait: that's an EXACT test for EVERY sign pattern S <= V on small n <= 12!!
    graphs = []
    for name, a_obj, t_f, is_prime in a3.suite():
        if a_obj.shape[0] <= 10:
            graphs.append((name, a_obj.astype(int)))
    # Also add C4, C7^{1,2}, and 20 random oriented graphs (n=6..8)
    def circ(n, steps):
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for s in steps: A[i, (i + s) % n] = 1
        return A
    graphs.append(("C4", circ(4, [1])))
    graphs.append(("C7^{1,2}", circ(7, [1, 2])))
    graphs.append(("C5_dir", circ(5, [1])))
    for k in range(30):
        n = int(rng.integers(5, 9))
        p_arc = float(rng.choice([0.5, 0.7, 0.9]))
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for j in range(i + 1, n):
                u = rng.random()
                if u < 0.5 * p_arc: A[i, j] = 1
                elif u < p_arc: A[j, i] = 1
        graphs.append((f"rand{k}_n{n}", A))

    found = []
    for name, A in graphs:
        n = A.shape[0]
        N2 = n2_mat(A)
        U = (A - A.T).astype(float)
        M0 = (A - N2).astype(float)
        best = -1e9
        best_info = None
        # Exact enumeration over all 2^n subsets S (for n <= 10, <= 1024 LPs, super fast if we skip S=empty, V)
        # Wait: for n=10, 1024 LPs takes ~0.5s. Let's do exact for n<=9, random 200 subsets for n=10.
        masks = range(1, (1 << n) - 1) if n <= 9 else rng.integers(1, (1 << n) - 1, size=250)
        for mask in masks:
            M = np.empty((n, n))
            for i in range(n):
                M[i] = U[i] if (mask >> i) & 1 else M0[i]
            val, x = game_val(M)
            if val > best:
                best = val
                best_info = (mask, x)
            if val > 1e-6:
                break
        if best > 1e-6:
            mask, x = best_info
            # Verify strictly positive on supp(x)!
            supp = np.where(x > 1e-8)[0]
            Ox, Ix, N2x = A @ x, A.T @ x, N2 @ x
            ok = all((Ix[i] < Ox[i] - 1e-7) or (N2x[i] < Ox[i] - 1e-7) for i in supp)
            found.append((name, n, best, ok, supp.tolist(), x, A))
            print(f"  !! C-STRONG VIOLATED on {name} (n={n}): margin={best:+.6f}, verified={ok}, supp={supp.tolist()}")
            if len(found) >= 5:
                break
    if not found:
        print("  ZERO C-Strong violations found across ALL tested graphs & subsets!!")


def test_large_t_Mt():
    print("\n" + "=" * 90)
    print("TEST 2: M_t = (A - N_2) + t (A - A^T) FOR t in {0, 1, 2, 5, 20, 100}")
    print("=" * 90)
    for name, a_obj, t_f, is_prime in a3.suite():
        if name not in ("PrimeSat8v", "End9", "PrimeSat10v_NSC", "Cov12", "Sat14@1/4"):
            continue
        A = a_obj.astype(int)
        N2 = n2_mat(A)
        vals = []
        for t in [0.0, 1.0, 2.0, 5.0, 20.0, 100.0]:
            v, _ = game_val((A - N2) + t * (A - A.T))
            vals.append(f"t={t:g}:{v:+.5f}")
        print(f"  {name:<16} | " + "  ".join(vals))

    # Also test 100 random oriented graphs + 50 random TF graphs at t=2, 10, 100!
    for label, tf_only in [("100 random oriented (incl. tri)", False), ("100 random TF oriented", True)]:
        max_by_t = {1.0: -1e9, 2.0: -1e9, 10.0: -1e9, 100.0: -1e9}
        viol_by_t = {1.0: 0, 2.0: 0, 10.0: 0, 100.0: 0}
        ex = None
        for trial in range(100):
            n = int(rng.integers(5, 13))
            A = np.zeros((n, n), dtype=int)
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            rng.shuffle(pairs)
            p_arc = float(rng.choice([0.5, 0.7, 0.9]))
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
            N2 = n2_mat(A)
            for t in [1.0, 2.0, 10.0, 100.0]:
                v, x = game_val((A - N2) + t * (A - A.T))
                if v > max_by_t[t]:
                    max_by_t[t] = v
                if v > 1e-6:
                    viol_by_t[t] += 1
                    if ex is None:
                        ex = (n, t, v, int(np.trace(A @ A @ A)) // 3, A.copy(), x.copy())
        print(f"  {label}:")
        print(f"    viol = {viol_by_t} | max = { {k: round(v, 5) for k, v in max_by_t.items()} }")
        if ex is not None:
            n, t, v, tri, A, x = ex
            print(f"    First >0 example: n={n}, t={t}, v={v:+.6f}, tri={tri}, supp={int((x>1e-5).sum())}/{n}")


if __name__ == "__main__":
    test_cstrong_arbitrary_weights()
    test_large_t_Mt()
