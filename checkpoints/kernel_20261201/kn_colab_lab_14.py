#!/usr/bin/env python3
"""
kn_colab_lab_14.py — FAST Analytic-Gradient Boundary-Bleed Pincer + Diagonal T=3!

Part 1: UNCONDITIONAL Boundary-Bleed B_K Inequality (100% provable from Lean Sec 10 + Sec 11!):
  For ANY cut K in [1..M], inside W = B_K(a):
    - x in L_j (j < K) has outdeg_W(x) >= f(j)
    - x in L_K has outdeg_W(x) >= d_K := max(0, f(K) - L[K])   (where L[K] = |L_{K+1}|/q!)
  Therefore, EVERY vertex x in L_j (j <= K) satisfies the 1-Lipschitz graded profile inside W:
    g_W(j, K, d_K; s) = min(f(j+s), d_K + max(0, K - (j+s)))   for s in 0..half_M-1!
  By `graded_lipschitz_of_T_le_half_q_sub_sqrt` (Lean Sec 10) + `two_free_ball_sum_le` (Lean Sec 11):
    2 * sum_{j=0}^{K-1} (L[j]*dt) * (sum_{s=0}^{half_M-1} g_W(j+1, K, d_K; s) * dt) <= A[K]^2 !!
  Combined with Section 15 Pincer (`two_free_layer_restricted_bound`) + Section 16 ODE!
  Tests BOTH:
    (a) Linear Section 2 (f(t) = 1 - t)
    (b) Constant Open Ball (f(t) = v)
    (c) Multi-Exit flat & two-level profiles!

Part 2: Diagonal f_0 = f_1 = q at T = 3 for d = 2, 3, 4 (exact min |W'| for closing (10,10)!).
"""
import time
import numpy as np
from scipy.optimize import minimize
from ortools.sat.python import cp_model


# ==============================================================================
# PART 1: BOUNDARY-BLEED B_K INEQUALITY + SECTION 15 PINCER + SECTION 16 ODE
# ==============================================================================

def solve_bleed_pincer(f_arr, M=60, use_pincer=True, use_bleed=True, use_ode=True,
                       use_const_bleed_only=False):
    """
    Variables: L[0..M-1] >= 0 where L[j] = |L_{j+1}| / q, A[k] = dt * sum_{j < k} L[j] (k = 0..M).
    Note:
      - L_1 has size L[0]*q, and every x in L_1 has outdeg >= f[1] (Wait: a is L_0 with outdeg >= f[0],
        so L[0] >= f[0]!).
      - For cut W = B_K(a) (K = 1..M):
        W consists of {a} u L_1 u ... u L_K, size A[K] * q^2.
        Boundary layer is L_K (index K-1 in L), and vertices leaving W go into L_{K+1} (index K in L,
        or 0 if K == M, Wait: if K == M, L_{M+1} can be large! So Boundary-Bleed applies for K = 1..M-1
        using L[K] = |L_{K+1}|/q, while for K = M, L_{M+1} is unknown so d_M = 0!).
      - For K in 1..M-1:
        Every vertex in L_K has outdeg_W >= d_K := max(0, f[K] - L[K]).
        For x in L_j (1 <= j <= K, i.e. L[j-1]):
          Every y at dist s from x inside W is in layer <= min(K, j + s),
          so outdeg_W(y) >= f[j+s] if j+s < K, and >= d_K if j+s >= K!
        1-Lipschitz lower envelope (smoothly bounded by min):
          g_W(j, K, d_K; s) = max(0, min(f[min(M-1, j+s)], d_K + max(0, K - (j+s))*dt))
        Wait: check units! In discrete steps, 1-Lipschitz drops by 1 per step = dt per step in q-units!
        Let's verify:
          At layer j + s < K, distance to layer K is (K - (j+s)) steps.
          Going from layer K back to layer j+s, 1-Lipschitz allows degree to rise by at most (K - (j+s)) * dt!
          So min(f[j+s], d_K + (K - (j+s)) * dt) is 1-Lipschitz in s!
          Wait: at j+s = K-1, value <= d_K + dt; at j+s = K, value = d_K; at j+s > K, value = d_K!
          100% 1-LIPSCHITZ AND 100% SOUND!!
      - Even simpler (and ALREADY 1-line in Lean via `graded_const_of_T_le_half_q_sub_sqrt`!):
        `use_const_bleed_only`: inside W = B_K(a), EVERY vertex has outdeg_W >= d_K = max(0, f[K] - L[K]),
        so |B_W(x, q/2)| >= 0.5 * d_K, giving:
          2 * A[K] * (0.5 * d_K) <= A[K]^2  <=>  d_K <= A[K]  <=>  f[K] - L[K] <= A[K]!!
        WAIT A SECOND!! Look at that:
          `const_bleed_only` gives `f(t) - L(t) <= A(t)` — WHICH IS LITERALLY `A'(t) + A(t) >= f(t)`!!
          WHEREAS THE **GRADED** 1-LIPSCHITZ ENVELOPE `g_W(j, K, d_K; s)` USES `f(j + s)` (WHICH IS MUCH BIGGER THAN `d_K`!) FOR ALL `s` BEFORE HITTING THE BOUNDARY `K`!!
          THAT'S WHY `use_bleed=True` (FULL GRADED BOUNDARY-BLEED!) IS STRICTLY STRONGER THAN BOTH `const_bleed_only` AND `Section 16 ODE`!!
    """
    dt = 1.0 / M
    half_M = M // 2

    # Precompute Section 15 Pincer pairs (subset of K, m for speed + full verification)
    # Wait: use EVERY K in 1..M and EVERY m in 1..half_M, with FAST vectorized NumPy evaluation
    # AND analytic/subgradient Jacobian!
    pincer_pairs = [(K, m) for K in range(1, M + 1) for m in range(1, half_M + 1, 2)]
    if half_M % 2 == 0:
        pincer_pairs += [(K, half_M) for K in range(1, M + 1)]
    pincer_pairs = sorted(set(pincer_pairs))

    # Build sparse-like matrices for Pincer:
    # LHS(pi) = 2 * dt * (G_pincer[pi] @ L)
    # RHS(pi) = A[K]^2 + 2 * dt^2 * sum_{j=max(0,K-m)}^{K-1} L[j] * sum_{r=K}^{min(M,j+1+m)-1} L[r]
    n_p = len(pincer_pairs)
    G_p = np.zeros((n_p, M))
    P_K = np.zeros(n_p, dtype=int)
    # Also precompute quadratic matrix Q_p for overflow:
    # Actually vectorized: for each pi, A_K = A[K], overflow = 2 * dt * sum_{j=j0}^{K-1} L[j] * (A[S_j] - A[K])
    pincer_meta = []
    for pi, (K, m) in enumerate(pincer_pairs):
        P_K[pi] = K
        for j in range(K):
            m_eff = min(m, M - (j + 1))
            if m_eff > 0:
                G_p[pi, j] = np.sum(f_arr[j + 1:min(M, j + 1 + m_eff)]) * dt
        j0 = max(0, K - m)
        js = np.arange(j0, K)
        S = np.minimum(M, js + 1 + m)
        pincer_meta.append((K, js, S))

    # Precompute Bleed matrices for K = 1..M-1:
    # For each K in 1..M-1, we have j in 0..K-1 (layer j+1), s in 0..half_M-1:
    #   layer_step = j + 1 + s
    #   f_cap[K][j, s] = f_arr[min(M-1, j+1+s)] if j+1+s < K else 1e9  (Wait: for j+1+s >= K, cap is d_K!)
    #   slope_add[K][j, s] = max(0, K - (j + 1 + s)) * dt
    #   g_W(j, s) = min(f_cap, d_K + slope_add)   (when d_K >= 0; Wait: if d_K = max(0, f[K] - L[K]),
    #   then for j+1+s < K, min(f[j+1+s], d_K + (K-(j+1+s))*dt) >= 0; for j+1+s >= K, d_K >= 0!)
    # EVEN BETTER: notice that `g_W` is EXACTLY:
    #   f_val = f_arr[min(K, j+1+s)]   (since for j+1+s >= K, f[K] >= d_K!)
    #   g_W(j, s) = min(f_val, d_K + max(0, K - (j+1+s))*dt) !!
    # Check: if j+1+s >= K, f_val = f[K] >= max(0, f[K] - L[K]) = d_K, so min(f[K], d_K + 0) = d_K!
    #        if j+1+s < K, f_val = f[j+1+s], so min(f[j+1+s], d_K + (K-(j+1+s))*dt)!
    # 100% EXACT AND VECTORIZED!
    bleed_data = []
    for K in range(1, M):
        js = np.arange(K)[:, None]          # (K, 1) -> layer = j + 1
        ss = np.arange(half_M)[None, :]     # (1, half_M)
        pos = js + 1 + ss                   # (K, half_M)
        f_val = f_arr[np.minimum(K, pos)]   # (K, half_M)
        slope = np.maximum(0, K - pos) * dt # (K, half_M)
        bleed_data.append((K, f_val, slope))

    # Build fast constraint function + analytic Jacobian!
    def eval_and_jac(L, need_jac=False):
        A = np.zeros(M + 1)
        A[1:] = np.cumsum(L) * dt
        Ldt = L * dt

        vals = []
        jacs = [] if need_jac else None

        if use_pincer:
            lhs = 2.0 * dt * (G_p @ L)
            rhs = A[P_K] ** 2
            if need_jac:
                Jp = np.zeros((n_p, M))
                for pi, (K, js, S) in enumerate(pincer_meta):
                    # d(A[K]^2)/dL[r] = 2*A[K]*dt for r < K
                    Jp[pi, :K] += 2.0 * A[K] * dt
                    # d(-lhs)/dL = -2*dt*G_p[pi]
                    Jp[pi] -= 2.0 * dt * G_p[pi]
                    if len(js) > 0:
                        diffA = A[S] - A[K]
                        rhs[pi] += 2.0 * np.dot(Ldt[js], diffA)
                        # d(2*dt*sum_{j in js} L[j]*(A[S_j] - A[K])) / dL:
                        # wrt L[j]: +2*dt*(A[S_j] - A[K])
                        Jp[pi, js] += 2.0 * dt * diffA
                        # wrt L[r] (K <= r < S_j): +2*dt*L[j]*dt
                        for idx_j, j in enumerate(js):
                            sj = S[idx_j]
                            if sj > K:
                                Jp[pi, K:sj] += 2.0 * dt * Ldt[j]
                jacs.append(Jp)
            else:
                for pi, (K, js, S) in enumerate(pincer_meta):
                    if len(js) > 0:
                        rhs[pi] += 2.0 * np.dot(Ldt[js], A[S] - A[K])
            vals.append(rhs - lhs)

        if use_bleed:
            b_res = np.zeros(M - 1)
            Jb = np.zeros((M - 1, M)) if need_jac else None
            for bi, (K, f_val, slope) in enumerate(bleed_data):
                raw_dK = f_arr[K] - L[K]
                if use_const_bleed_only:
                    dK = max(0.0, raw_dK)
                    # 2 * A[K] * (half_M * dt * dK) <= A[K]^2
                    g_val = half_M * dt * dK
                    b_res[bi] = A[K] ** 2 - 2.0 * A[K] * g_val
                    if need_jac:
                        Jb[bi, :K] += (2.0 * A[K] - 2.0 * g_val) * dt
                        if raw_dK > 0.0:
                            Jb[bi, K] += 2.0 * A[K] * (half_M * dt)
                else:
                    dK = max(0.0, raw_dK)
                    cap = dK + slope
                    mask = cap < f_val  # where dK + slope is active!
                    g_mat = np.where(mask, cap, f_val)
                    g_j = np.sum(g_mat, axis=1) * dt  # (K,)
                    lhs_b = 2.0 * np.dot(Ldt[:K], g_j)
                    b_res[bi] = A[K] ** 2 - lhs_b
                    if need_jac:
                        Jb[bi, :K] += 2.0 * A[K] * dt - 2.0 * dt * g_j
                        if raw_dK > 0.0:
                            # d(g_j)/d(L[K]) = - (sum_s mask[j, s]) * dt
                            dg_dLK = -np.sum(mask, axis=1) * dt
                            Jb[bi, K] -= 2.0 * np.dot(Ldt[:K], dg_dLK)
            vals.append(b_res)
            if need_jac:
                jacs.append(Jb)

        if use_ode:
            o_res = np.zeros(M)
            Jo = np.zeros((M, M)) if need_jac else None
            for k in range(M):
                rem = max(0.0, 1.0 - k * dt)
                o_res[k] = A[k] + rem * L[k] - rem * f_arr[k]
                if need_jac:
                    Jo[k, :k] = dt
                    Jo[k, k] = rem
            vals.append(o_res)
            if need_jac:
                jacs.append(Jo)

        v = np.concatenate(vals)
        if need_jac:
            return v, np.vstack(jacs)
        return v

    bounds = [(0.0, 4.0)] * M
    bounds[0] = (f_arr[0], 4.0)
    inits = [
        f_arr.copy(),
        np.full(M, 0.5),
        np.linspace(1.0, 0.1, M),
        np.array([f_arr[j] if j < int(0.6 * M) else 0.05 for j in range(M)]),
        np.array([f_arr[j] * 0.85 for j in range(M)]),
        np.array([0.8 if j < M // 2 else 0.2 for j in range(M)]),
    ]
    c_grad = np.full(M, dt)
    best_val = 1e9
    best_L = None

    for init in inits:
        x0 = np.clip(init, 0.0, 4.0)
        x0[0] = max(x0[0], f_arr[0])
        sol = minimize(
            lambda L: float(np.sum(L) * dt),
            x0,
            jac=lambda L: c_grad,
            method="SLSQP",
            bounds=bounds,
            constraints=[{
                "type": "ineq",
                "fun": lambda L: eval_and_jac(L, False),
                "jac": lambda L: eval_and_jac(L, True)[1],
            }],
            options={"maxiter": 300, "ftol": 1e-9},
        )
        cmin = float(np.min(eval_and_jac(sol.x, False)))
        if cmin >= -1e-5:
            val = float(np.sum(sol.x) * dt)
            if val < best_val:
                best_val = val
                best_L = sol.x.copy()
    return best_val, best_L


def run_part1():
    M = 60
    dt = 1.0 / M
    print("=" * 80, flush=True)
    print(f"PART 1: UNCONDITIONAL BOUNDARY-BLEED B_K + SEC 15 PINCER + SEC 16 ODE (M={M})", flush=True)
    print("=" * 80, flush=True)

    f_lin = np.array([max(0.0, 1.0 - j * dt) for j in range(M)])
    configs = [
        ("Sec 15 Pincer ONLY (baseline)",       True,  False, False, False),
        ("Sec 15 Pincer + Sec 16 ODE",          True,  False, True,  False),
        ("Boundary-Bleed B_K ONLY (graded)",    False, True,  False, False),
        ("Sec 15 Pincer + Graded Bleed B_K",    True,  True,  False, False),
        ("ALL: Pincer + Graded Bleed + ODE",    True,  True,  True,  False),
    ]
    print("\n--- 1A. LINEAR SECTION 2: f(t) = 1 - t (target = 0.500000 q^2) ---", flush=True)
    for label, up, ub, uo, ucb in configs:
        t0 = time.time()
        val, L = solve_bleed_pincer(f_lin, M=M, use_pincer=up, use_bleed=ub, use_ode=uo, use_const_bleed_only=ucb)
        print(f"  {label:38s} | {val:.6f} q^2 ({200*val:6.2f}% of 0.5) | {time.time()-t0:4.1f}s", flush=True)
        if label.startswith("ALL") and L is not None:
            pts = [(round(k/M, 2), round(float(L[k]), 3), round(float(np.sum(L[:k+1])*dt), 4))
                   for k in range(0, M, 6)]
            print(f"     -> optimal (t, L(t), A(t)): {pts}", flush=True)

    print("\n--- 1B. OPEN CONSTANT-DEGREE BALL: f(t) = v (target = 1.000000 q*v) ---", flush=True)
    f_const = np.ones(M)
    for label, up, ub, uo, ucb in configs:
        t0 = time.time()
        val, L = solve_bleed_pincer(f_const, M=M, use_pincer=up, use_bleed=ub, use_ode=uo, use_const_bleed_only=ucb)
        print(f"  {label:38s} | {val:.6f} q*v ({100*val:6.2f}% of 1.0) | {time.time()-t0:4.1f}s", flush=True)
        if label.startswith("ALL") and L is not None:
            pts = [(round(k/M, 2), round(float(L[k]), 3), round(float(np.sum(L[:k+1])*dt), 4))
                   for k in range(0, M, 6)]
            print(f"     -> optimal (t, L(t), A(t)): {pts}", flush=True)

    print("\n--- 1C. MULTI-EXIT TWO-LEVEL PROFILES (c in 0.1..0.9, v1=1, v2=v) ---", flush=True)
    # Wait: in multi-exit, a flat shell has total exits r, and each layer k < T has f_k >= v_k.
    # For flat v = 0.50 r:
    for v_flat in [0.50, 0.35]:
        f_fl = np.full(M, v_flat)
        val, _ = solve_bleed_pincer(f_fl, M=M, use_pincer=True, use_bleed=True, use_ode=True)
        print(f"  Flat v={v_flat:.2f}: ALL (Pincer+Bleed+ODE) = {val:.6f} q*r (ratio/v = {val/v_flat:.4f})", flush=True)
    # Worst two-level multi-exit (normalized as in Lab 4 & 11: f(t)=1 on [0, c), f(t)=v on [c, 1),
    # Wait: in Lab 4, two-level was f1=v1 on [0, c), f2=v2 on [c, 1), with exit cost (1-v1) at t=c and (1-v2) at t=1,
    # Wait: in multi-exit, if we have a two-level profile where deg >= 1 - x_1 on [0, c) and >= 1 - x_1 - x_2 on [c, 1),
    # the required bound in Plan A is |B_{q-1}| >= ...; let's check the raw min |B_{q-1}| for f(t) = 1 on [0, c), 0 on [c, 1)
    # vs f(t) = 1 - t/2 etc., and specifically the Lab 4 worst two-level: v1 = 1, v2 = 0.5 at c = 0.5!)
    for c_frac, v1, v2 in [(0.5, 1.0, 0.5), (0.4, 1.0, 0.4), (0.3, 1.0, 0.5), (0.6, 1.0, 0.3)]:
        c_idx = int(round(c_frac * M))
        f_2l = np.array([v1 if j < c_idx else v2 for j in range(M)])
        val_p, _ = solve_bleed_pincer(f_2l, M=M, use_pincer=True, use_bleed=False, use_ode=False)
        val_all, _ = solve_bleed_pincer(f_2l, M=M, use_pincer=True, use_bleed=True, use_ode=True)
        area = float(np.sum(f_2l) * dt)
        print(f"  Two-level (c={c_frac}, v1={v1}, v2={v2}, area={area:.3f}): "
              f"Pincer={val_p:.5f} ({100*val_p/area:.1f}%), ALL={val_all:.5f} ({100*val_all/area:.1f}%)",
              flush=True)


# ==============================================================================
# PART 2: DIAGONAL f_0 = f_1 = q AT T = 3 FOR d = 2, 3, 4 (FOR CLOSING (10,10)!)
# ==============================================================================

def find_short_cycles(adj, max_len):
    n = adj.shape[0]
    out_lists = [list(np.where(adj[u] > 0)[0]) for u in range(n)]
    found = []
    seen = set()
    for start in range(n):
        stack = [(start, [start])]
        while stack:
            u, path = stack.pop()
            plen = len(path)
            for v in out_lists[u]:
                if v == start and plen >= 2:
                    cyc = tuple(path)
                    if cyc not in seen:
                        seen.add(cyc)
                        found.append(cyc)
                        if len(found) >= 200:
                            return found
                elif v > start and plen < max_len and v not in path:
                    stack.append((v, path + [v]))
    return found


def test_diagonal_t3(q, d, target_W_size, time_budget=15.0):
    t0 = time.time()
    for l1 in range(q, target_W_size):
        l2 = target_W_size - l1
        if l2 < 1:
            continue
        model = cp_model.CpModel()
        n = target_W_size
        e = {}
        for u in range(n):
            for v in range(n):
                if u != v:
                    e[(u, v)] = model.NewBoolVar(f"e_{u}_{v}")
        for v in range(l1, n):
            model.Add(sum(e[(u, v)] for u in range(l1)) >= 1)
        for u in range(l1):
            model.Add(sum(e[(u, v)] for v in range(n) if v != u) >= q)
        for u in range(l1, n):
            model.Add(sum(e[(u, v)] for v in range(n) if v != u) >= d)
        for u in range(n):
            for v in range(u + 1, n):
                model.Add(e[(u, v)] + e[(v, u)] <= 1)
        if q >= 3:
            for u in range(n):
                for v in range(u + 1, n):
                    for w in range(u + 1, n):
                        if v != w:
                            model.Add(e[(u, v)] + e[(v, w)] + e[(w, u)] <= 2)
        iters = 0
        while time.time() - t0 < time_budget:
            iters += 1
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = max(1.0, time_budget - (time.time() - t0))
            solver.parameters.num_search_workers = 8
            st = solver.Solve(model)
            if st == cp_model.INFEASIBLE:
                break
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                return f"TIMEOUT(split {l1}+{l2})", None
            adj = np.zeros((n, n), dtype=int)
            for (u, v), var in e.items():
                if solver.Value(var):
                    adj[u, v] = 1
            cycs = find_short_cycles(adj, q)
            if not cycs:
                return f"SAT(split {l1}+{l2}, iters={iters})", adj
            for cyc in cycs:
                L = len(cyc)
                model.Add(sum(e[(cyc[i], cyc[(i + 1) % L])] for i in range(L)) <= L - 1)
        else:
            return f"TIMEOUT(split {l1}+{l2})", None
    return "UNSAT_ALL_SPLITS", None


def run_part2():
    print("\n" + "=" * 80, flush=True)
    print("PART 2: DIAGONAL f_0 = f_1 = q AT T = 3 (EXACT MIN |W'| AS FUNCTION OF q, d)", flush=True)
    print("=" * 80, flush=True)
    tests = [
        (3, 2, 7),  # 2q+1
        (4, 2, 9),  # 2q+1
        (5, 2, 11), # 2q+1
        (6, 2, 13), # 2q+1
        (4, 3, 10), # 2q+2
        (5, 3, 12), # 2q+2
        (6, 3, 14), # 2q+2
        (4, 4, 11), # 2q+3
        (5, 4, 13), # 2q+3
    ]
    for q, d, sz in tests:
        t0 = time.time()
        st, adj = test_diagonal_t3(q, d, sz, time_budget=15.0)
        print(f"  q={q}, d={d}, test |W'|={sz} (2q+{sz-2*q}) -> {st:26s} ({time.time()-t0:4.1f}s)", flush=True)
        if adj is not None:
            print(f"     -> EXISTS! outdegs={adj.sum(axis=1).tolist()}, indegs={adj.sum(axis=0).tolist()}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    run_part1()
    run_part2()
    print(f"\nLAB 14 COMPLETE in {time.time() - t0:.1f}s", flush=True)
