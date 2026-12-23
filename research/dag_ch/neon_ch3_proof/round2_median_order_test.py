#!/usr/bin/env python3
"""
Test whether the last vertex v_n of a (weighted or unweighted) MEDIAN ORDER
always satisfies SNC_{in+2}:
    x(I_{v_n}) + x(N^{++}(v_n)) >= 2 x(O_{v_n})!
Wait: For EVERY tournament, we just proved in 3 lines that v_n ALWAYS satisfies
    d^-(v_n) >= d^+(v_n)  AND  |N^{++}(v_n)| >= d^+(v_n)  ==>  d^-(v_n) + |N^{++}(v_n)| >= 2 d^+(v_n)!
Does v_n satisfy d^-(v_n) + |N^{++}(v_n)| >= 2 d^+(v_n) on ALL oriented graphs (or all TF graphs)?!

Also test:
  1. Exact global median order (via Held-Karp DP for n <= 12!) on PrimeSat8v, End9, Cov12,
     and 200 random oriented + 200 random TF graphs!
  2. Weighted median order on PrimeSat8v with its equalizer x AND with the C-Strong-violating x!
  3. Also test the exact gap-weighted / skew-weighted median orders!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round2_median_order_test.py
"""
import sys
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
import astra_directed_cd_lab as a3

rng = np.random.default_rng(20261231)


def n2_mat(A):
    n = A.shape[0]
    return ((A @ A > 0) & (A == 0) & (np.eye(n, dtype=int) == 0)).astype(int)


def exact_median_order(W):
    """
    Find exact permutation sigma maximizing sum_{i < j} W[sigma[i], sigma[j]]
    using Held-Karp bitmask DP (exact for n <= 14!).
    Returns (best_score, order_list) where order_list[-1] is the last vertex v_n!
    """
    n = W.shape[0]
    # dp[mask] = max score of ordering the vertices in mask
    # When adding v to mask as the new last vertex, gain = sum_{u in mask} W[u, v]!
    N = 1 << n
    dp = np.full(N, -1e18)
    parent = np.full(N, -1, dtype=int)
    dp[0] = 0.0
    # Precompute incoming weight from mask to v
    for mask in range(1, N):
        # Iterate over bits v in mask
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            prev = mask ^ lsb
            # gain = sum_{u in prev} W[u, v]
            gain = 0.0
            p = prev
            while p:
                b = p & -p
                u = b.bit_length() - 1
                gain += W[u, v]
                p ^= b
            val = dp[prev] + gain
            if val > dp[mask] + 1e-12:
                dp[mask] = val
                parent[mask] = v
            m ^= lsb
    order = []
    cur = N - 1
    while cur:
        v = int(parent[cur])
        order.append(v)
        cur ^= (1 << v)
    order.reverse()
    return float(dp[N - 1]), order


def all_exact_median_last_vertices(W):
    """Return ALL vertices v that can appear LAST in SOME exact median order of W!"""
    n = W.shape[0]
    N = 1 << n
    dp = np.full(N, -1e18)
    dp[0] = 0.0
    # Faster precomputed row sums: in_sum[mask, v] = sum_{u in mask} W[u, v]
    in_sum = np.zeros((N, n))
    for mask in range(1, N):
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        in_sum[mask] = in_sum[mask ^ lsb] + W[u]
    for mask in range(1, N):
        m = mask
        best = -1e18
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            prev = mask ^ lsb
            val = dp[prev] + in_sum[prev, v]
            if val > best:
                best = val
            m ^= lsb
        dp[mask] = best
    full = N - 1
    opt = dp[full]
    last_vs = []
    for v in range(n):
        prev = full ^ (1 << v)
        if abs(dp[prev] + in_sum[prev, v] - opt) < 1e-9:
            last_vs.append(v)
    return opt, last_vs


def check_median_order():
    print("=" * 92)
    print("TEST 1: EXACT MEDIAN ORDER LAST VERTEX v_n FOR SNC_{in+2}: d^-(v_n) + d^{++}(v_n) >= 2 d^+(v_n)?")
    print("=" * 92)

    # 1A. Suite graphs (n <= 12) unweighted AND weighted by equalizer x!
    for name, a_obj, t_f, is_prime in a3.suite():
        if a_obj.shape[0] > 12:
            continue
        A = a_obj.astype(int)
        n = A.shape[0]
        N2 = n2_mat(A)
        # Unweighted
        _, lasts = all_exact_median_last_vertices(A.astype(float))
        scores_unw = [int(A[:, v].sum() + N2[v].sum() - 2 * A[v].sum()) for v in lasts]
        snc_unw = [int(N2[v].sum() - A[v].sum()) for v in lasts]
        # Weighted by equalizer x: W[u, v] = x_u x_v A[u, v]
        lam, _, xf, _ = a3.equalizer(a_obj, t_f)
        x = np.array([float(v) for v in xf])
        W = np.outer(x, x) * A
        _, lasts_w = all_exact_median_last_vertices(W)
        scores_w = [float((A.T @ x)[v] + (N2 @ x)[v] - 2 * (A @ x)[v]) for v in lasts_w]
        snc_w = [float((N2 @ x)[v] - (A @ x)[v]) for v in lasts_w]
        print(f"  {name:<16} n={n:2d} | unw lasts={lasts} in+2={scores_unw} snc={snc_unw} "
              f"| wt lasts={lasts_w} min(in+2)={min(scores_w):+.5f} min(snc)={min(snc_w):+.5f}")

    # 1B. Check 300 random oriented graphs AND 300 random TF graphs (n = 5..10)!
    print("\n--- 300 random oriented + 300 random TF graphs (EXACT all median-order last vertices!) ---")
    for tf_only in [False, True]:
        viol_any_last = 0
        viol_all_last = 0
        viol_snc_any = 0
        viol_snc_all = 0
        worst_ex = None
        for trial in range(300):
            n = int(rng.integers(5, 11))
            A = np.zeros((n, n), dtype=int)
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            rng.shuffle(pairs)
            p_arc = float(rng.choice([0.4, 0.6, 0.8, 0.95]))
            for i, j in pairs:
                u = rng.random()
                if u < 0.5 * p_arc:
                    A[i, j] = 1
                    if tf_only and np.trace(A @ A @ A) > 0: A[i, j] = 0
                elif u < p_arc:
                    A[j, i] = 1
                    if tf_only and np.trace(A @ A @ A) > 0: A[j, i] = 0
            N2 = n2_mat(A)
            _, lasts = all_exact_median_last_vertices(A.astype(float))
            sc_in2 = [int(A[:, v].sum() + N2[v].sum() - 2 * A[v].sum()) for v in lasts]
            sc_snc = [int(N2[v].sum() - A[v].sum()) for v in lasts]
            if min(sc_in2) < 0:
                viol_any_last += 1
                if worst_ex is None or min(sc_in2) < worst_ex[0]:
                    worst_ex = (min(sc_in2), max(sc_in2), n, lasts, sc_in2, sc_snc, A.copy())
            if max(sc_in2) < 0:
                viol_all_last += 1
            if min(sc_snc) < 0:
                viol_snc_any += 1
            if max(sc_snc) < 0:
                viol_snc_all += 1
        tag = "TF oriented" if tf_only else "General oriented"
        print(f"  {tag:<18} (300 graphs):")
        print(f"    SNC_{{in+2}} fail at SOME last v_n: {viol_any_last}/300 | fail at ALL last v_n: {viol_all_last}/300")
        print(f"    Plain SNC  fail at SOME last v_n: {viol_snc_any}/300 | fail at ALL last v_n: {viol_snc_all}/300")
        if worst_ex is not None:
            mn, mx, n, lasts, sc_in2, sc_snc, A = worst_ex
            print(f"    Worst in+2 example: n={n}, lasts={lasts}, in+2={sc_in2}, snc={sc_snc}, "
                  f"d+={[int(A[v].sum()) for v in lasts]}, d-={[int(A[:,v].sum()) for v in lasts]}")

    # 1C. Also test WEIGHTED median order on PrimeSat8v with random weights x in Delta_8!
    print("\n--- Testing 300 random positive weights x on PrimeSat8v (weighted median order!) ---")
    P8 = a3.graph(a3.P8, 8).astype(int)
    N2_8 = n2_mat(P8)
    viol_w_any = 0
    viol_w_all = 0
    min_all = 1e9
    for trial in range(300):
        x = rng.exponential(1.0, size=8)
        x /= x.sum()
        W = np.outer(x, x) * P8
        _, lasts = all_exact_median_last_vertices(W)
        sc = [float((P8.T @ x)[v] + (N2_8 @ x)[v] - 2 * (P8 @ x)[v]) for v in lasts]
        if min(sc) < -1e-9: viol_w_any += 1
        if max(sc) < -1e-9: viol_w_all += 1
        if max(sc) < min_all: min_all = max(sc)
    print(f"  PrimeSat8v x300 random weights: fail SOME last={viol_w_any}/300 | fail ALL last={viol_w_all}/300 | min(max_last)={min_all:+.6f}")


if __name__ == "__main__":
    check_median_order()
