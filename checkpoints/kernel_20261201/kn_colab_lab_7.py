import os, time, math
import numpy as np
from scipy.optimize import minimize

print(f"=== Colab Discovery Lab 7 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# PART 1: EXACT LAYER-RESTRICTED MULTI-CUT 2-FREE SYSTEM!!
# BREAKTHROUGH OBSERVATION:
# For ANY q-free digraph W = ball_H(a, T) and m = floor(q/2):
#   By the 1-line BFS triangle inequality, for EVERY x in L_i = B_i \ B_{i-1}:
#     B_W(x, m) subset B_{min(T, i + m)}(a)!!
#   Therefore, for EVERY cut M in 0..T, splitting B_W(x, m) into (cap B_M) and (\ B_M):
#     2 * sum_{x in B_M} |B_W(x, m)|
#       <= A(M)^2 + 2 * sum_{i=1}^M (A(i) - A(i-1)) * (A(min(T, i + m)) - A(M))!!
#   AND MOREOVER, we ALSO have for EVERY pair of layers (i, j) with i <= j <= i + m:
#     M_{i, j} + M_{j, i} <= L_i * L_j   (for i < j)
#     2 * M_{i, i} <= L_i^2              (for i == j)
#   AND for j > i + m:
#     M_{i, j} = 0!!                     (BFS triangle inequality!)
#   AND for EVERY i in 0..T:
#     sum_{j=0}^T M_{i, j} >= L_i * g(i)!!
#
# WAIT A SECOND!! STOP AND CHECK THIS!!
# Notice that M_{i, j} is LINEAR in the edge counts, and for FIXED layer sizes L_0, ..., L_T
# (with A(k) = sum_{i<=k} L_i >= A_lb(k)), the existence of M_{i,j} >= 0 satisfying:
#   M_{i,j} = 0 for j > i + m
#   M_{i,j} + M_{j,i} <= L_i * L_j  (i < j)
#   2 * M_{i,i} <= L_i^2
#   sum_j M_{i,j} >= L_i * g(i)     for all i
# IS AN EXACT QUADRATIC/LINEAR FEASIBILITY SYSTEM!!
# Even better: we can solve for the EXACT MINIMUM POSSIBLE N = sum_i L_i over ALL
# valid layer-size profiles L = (L_0, ..., L_T) with A(k) >= A_lb(k)!!
#
# LET'S CHECK THE EXACT OPTIMUM OF THIS SYSTEM RIGHT NOW FOR:
#   (A) Linear §2 (rho = q, T = q - 1), using our PROVED g(i) from T <= q/2!
#   (B) Linear §2 with PERFECT g(i) = tri(min(q/2, q - i))!
#   (C) Linear §2 with ALSO the strong-component / full-CH closed-ball constraint?
#   (D) Multi-exit worst two-level profiles (m, v)!
# ==============================================================================

def min_N_for_layer_restricted_2free(A_lb, g, m, label="", restarts=12):
    # Variables: L[0..T] >= 0 (continuous scaled by q^2), and M[i,j] >= 0 for j <= min(T, i+m)
    # Wait: for FIXED L >= 0, we can check EXACTLY in closed form (or greedy/flow!) whether
    # a valid M_{i,j} exists!
    # Look at the constraints on M_{i,j}:
    #   For each unordered pair {i, j} with i < j:
    #     - If j <= i + m: we can split the capacity L_i * L_j arbitrarily between M_{i,j} and M_{j,i}!
    #     - If j > i + m: M_{i,j} = 0, so ALL of L_i * L_j goes to M_{j,i}!
    #   For i == j: M_{i,i} = L_i^2 / 2!
    # BY HALL'S THEOREM / MAX-FLOW MIN-CUT ON THE BIPARTITE GRAPH OF PAIRS {i, j} -> VERTICES {i}:
    #   A valid M exists IFF for EVERY subset S subset {0, ..., T}:
    #     sum_{i in S} L_i * g(i) <= sum_{i in S} L_i^2 / 2
    #                              + sum_{i < j, i in S, j in S} L_i * L_j
    #                              + sum_{i in S, j not in S, j <= i + m} L_i * L_j!!
    # WHOA!! CHECK THAT HALL CONDITION!!
    # The first two terms sum to (sum_{i in S} L_i)^2 / 2!
    # The third term is sum_{i in S} L_i * sum_{j not in S, j <= i + m} L_j!
    # In particular, for S = {0, 1, ..., M}:
    #   sum_{i <= M} L_i * g(i) <= A(M)^2 / 2 + sum_{i <= M} L_i * (A(min(T, i + m)) - A(M))!!
    # AND for ANY subset S subset {0, ..., T}, we can test ALL subsets S (or exact max-flow/LP)!
    T = len(g) - 1
    # Check feasibility of L via Hall condition on prefixes S={0..M}, intervals S={a..b},
    # AND exact LP on M_{i,j}!
    from scipy.optimize import linprog

    # Wait: even simpler! Maximize the dual / solve the non-convex optimization over L
    # using SLSQP with ALL prefix cuts S={0..M} (M = 0..T) AND suffix/band cuts,
    # then verify the optimal L with an EXACT LP over M_{i,j}!
    def prefix_slacks(L):
        # Returns array of (RHS - LHS) >= 0 for all M = 0..T
        A = np.cumsum(L)
        slacks = np.zeros(T + 1)
        for M in range(T + 1):
            lhs = np.sum(L[: M + 1] * g[: M + 1])
            idx = np.minimum(T, np.arange(M + 1) + m)
            rhs = 0.5 * A[M] * A[M] + np.sum(L[: M + 1] * (A[idx] - A[M]))
            slacks[M] = rhs - lhs
        return slacks

    # Also test Hall condition on ALL intervals [a, b]
    def interval_slacks(L):
        A = np.cumsum(L)
        slacks = []
        # Sample key intervals [a, b]
        step = max(1, T // 15)
        for a in range(0, T + 1, step):
            for b in range(a, T + 1, step):
                # S = [a, b]
                size_S = A[b] - (A[a - 1] if a > 0 else 0.0)
                lhs = np.sum(L[a : b + 1] * g[a : b + 1])
                # For i in [a, b], j not in [a, b] with j <= i + m:
                # j in [0, a-1] ALWAYS satisfies j < i <= i + m -> weight A[a-1]
                # j in [b+1, min(T, i+m)] -> weight max(0, A[min(T, i+m)] - A[b])
                left_mass = A[a - 1] if a > 0 else 0.0
                idx = np.minimum(T, np.arange(a, b + 1) + m)
                right_mass = np.maximum(0.0, A[idx] - A[b])
                rhs = 0.5 * size_S * size_S + size_S * left_mass + np.sum(L[a : b + 1] * right_mass)
                slacks.append(rhs - lhs)
        return np.array(slacks)

    best_N = 1e9
    best_L = None
    rng = np.random.default_rng(42)
    # Initial guesses: Core-like, dump-at-M+1, uniform
    inits = []
    L_core = np.diff(np.concatenate([[0.0], A_lb]))
    inits.append(np.maximum(0.0, L_core) + 0.002)
    # Dump-at-m+1 guess
    L_dump = np.maximum(0.0, L_core).copy()
    L_dump[min(T, m + 1)] += 0.15
    inits.append(L_dump)
    for _ in range(restarts):
        L_r = np.maximum(0.0, L_core) + rng.uniform(0.0, 0.01, size=T + 1)
        inits.append(L_r)

    cons = [
        {"type": "ineq", "fun": lambda L: np.cumsum(L) - A_lb},
        {"type": "ineq", "fun": prefix_slacks},
        {"type": "ineq", "fun": interval_slacks},
    ]
    bounds = [(0.0, 1.0)] * (T + 1)
    for L0 in inits:
        res = minimize(lambda L: np.sum(L), L0, method="SLSQP", bounds=bounds, constraints=cons,
                       options={"maxiter": 400, "ftol": 1e-9})
        if res.success and np.min(prefix_slacks(res.x)) >= -1e-6 and np.min(np.cumsum(res.x) - A_lb) >= -1e-6:
            N_val = float(np.sum(res.x))
            if N_val < best_N:
                best_N = N_val
                best_L = res.x.copy()
    # Now verify exact LP feasibility on best_L (checking whether full M_{i,j} exists!)
    # If full M_{i,j} fails on best_L, we know even MORE subsets S tighten the bound!
    exact_ok = False
    if best_L is not None:
        # Build exact LP for M_{i,j}: maximize min_i (sum_j M_{i,j} - L_i * g_i)
        # Variables: for each pair (i, j) with i < j <= min(T, i + m), let x_{ij} = M_{i,j} in [0, L_i L_j],
        # then M_{j,i} = L_i L_j - x_{ij}!
        # For j > i + m: M_{i,j} = 0, M_{j,i} = L_i L_j (fixed!).
        # For i == j: M_{i,i} = 0.5 * L_i^2 (fixed!).
        pairs = [(i, j) for i in range(T + 1) for j in range(i + 1, min(T + 1, i + m + 1))]
        nv = len(pairs)
        # Constraint for each i: sum_{j>i, j<=i+m} x_{ij} - sum_{j<i, i<=j+m} x_{ji}
        #   >= L_i * g_i - 0.5 * L_i^2 - sum_{j<i} L_i L_j
        #Wait: sum_{j<i} M_{i,j} = sum_{j < i - m} L_i L_j + sum_{i-m <= j < i} (L_j L_i - x_{ji})
        #   = sum_{j < i} L_i L_j - sum_{i-m <= j < i} x_{ji}!
        # So total out-sum at i = 0.5*L_i^2 + sum_{j<i} L_i L_j + sum_{j>i, j<=i+m} x_{ij} - sum_{i-m<=j<i} x_{ji} >= L_i * g_i!
        A_ub = np.zeros((T + 1, nv))
        b_ub = np.zeros(T + 1)
        A_cum = np.cumsum(best_L)
        for idx_p, (i, j) in enumerate(pairs):
            A_ub[i, idx_p] = -1.0  # -x_{ij}
            A_ub[j, idx_p] = 1.0   # +x_{ji}
        for i in range(T + 1):
            left = A_cum[i - 1] if i > 0 else 0.0
            base = 0.5 * best_L[i] ** 2 + best_L[i] * left
            b_ub[i] = base - best_L[i] * g[i]
        bnds = [(0.0, float(best_L[i] * best_L[j])) for (i, j) in pairs]
        lp_res = linprog(np.zeros(nv), A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
        exact_ok = lp_res.success
    print(f"  {label:42s}: min N = {best_N:.6f} (ratio={best_N/0.5:.4f}) | exact M_ij LP feasible={exact_ok}", flush=True)
    if best_L is not None:
        A_opt = np.cumsum(best_L)
        pts = [0, T//4, T//2, (3*T)//4, T]
        print("    A(t) at t=0, 0.25, 0.50, 0.75, 1.00:", [round(float(A_opt[p]), 4) for p in pts], flush=True)
        # Where is the mass L[i] concentrated after T/2?
        after = [(i / T, round(float(best_L[i]), 4)) for i in range(m + 1, T + 1) if best_L[i] > 0.005]
        print("    Mass after T/2 (t, L_t):", after[:8], flush=True)
    return best_N, best_L

print("\n=== PART 1: EXACT LAYER-RESTRICTED 2-FREE (B_W(x, q/2) subset B_{i+q/2}) ===", flush=True)
M_grid = 40
m_half = M_grid // 2

# Case A: Linear §2 with our PROVED T <= q/2 lower bounds (A_lb up to 1/2, g(i) = tri(min(1/2, 1-i)))
A_lb_lin = np.zeros(M_grid + 1)
g_lin = np.zeros(M_grid + 1)
for i in range(M_grid + 1):
    t = i / M_grid
    effA = min(t, 0.5)
    A_lb_lin[i] = effA - 0.5 * effA * effA
    # From x in L_i, radius min(0.5, 1 - t) -> outdeg starts at 1 - t
    r = min(0.5, 1.0 - t)
    g_lin[i] = (1.0 - t) * r - 0.5 * r * r

min_N_for_layer_restricted_2free(A_lb_lin, g_lin, m_half, "Linear §2 (unconditional g, m=q/2)")

# Case B: What if we ALSO know A_lb(t) from cut-bootstrap (0.4568 at T=1)?
# Actually, let's check what happens if we iterate: compute min_N for every T in 0..M_grid!
# Wait: FIRST check multi-exit worst two-level profile (m=0.15, v=0.41)!
for (m_lvl, v_lvl) in [(0.00, 0.50), (0.15, 0.41), (0.30, 0.29)]:
    A_lb_me = np.zeros(M_grid + 1)
    g_me = np.zeros(M_grid + 1)
    f_vals = [1.0 if i / M_grid < m_lvl else v_lvl for i in range(M_grid + 1)]
    # 1-Lipschitz minorant for A_lb and g up to radius 0.5
    for i in range(M_grid + 1):
        # A_lb[i]: radius min(i, m_half) from 0
        eff = min(i, m_half)
        if eff > 0:
            cur = f_vals[eff - 1]
            s = cur
            for j in range(eff - 2, -1, -1):
                cur = min(f_vals[j], cur + 1.0 / M_grid)
                s += cur
            A_lb_me[i] = s / M_grid
        # g[i]: radius min(m_half, M_grid - i) from i
        effg = min(m_half, M_grid - i)
        if effg > 0:
            cur = f_vals[i + effg - 1]
            s = cur
            for j in range(effg - 2, -1, -1):
                cur = min(f_vals[i + j], cur + 1.0 / M_grid)
                s += cur
            g_me[i] = s / M_grid
    # Make A_lb non-decreasing and g non-increasing
    A_lb_me = np.maximum.accumulate(A_lb_me)
    for i in range(1, M_grid + 1):
        g_me[i] = min(g_me[i], g_me[i - 1])
    min_N_for_layer_restricted_2free(A_lb_me, g_me, m_half, f"Multi-exit (m={m_lvl:.2f}, v={v_lvl:.2f})")

print("\n=== PART 2: EXACT LAYER-RESTRICTED 2-FREE WITH FULL-M_ij DUALITY CHECK ===", flush=True)
# Check: on the optimal L from Case A above, why did N < 0.50 happen?
# Probably L dumped mass right at m+1 = 0.525 so A(0.525) = N!
# NOW ADD THE CONDITION: for EVERY r in 0..T, if A(r) = N (or close), wait:
# In ANY q-free digraph, B_r(a) has every vertex of deg >= 1 - r inside W,
# so EVERY vertex of L_i (i >= m+1) ALSO has ball size g_lin(i)!
# Wait: Case A ALREADY included g_lin(i) for i > m!!
# Let's check what happens if we ALSO enforce the EXACT non-empty suffix bound:
#   Wait: if L_i = 0 for all i > r (so A(r) = N), then W = B_r(a) is CLOSED with delta^+(W) >= 1 - r!
#   By Section 12 ch_pivot_contraction_bound (UNCONDITIONAL!), N >= 1 - r!
#   More generally, for EVERY r, if N - A(r) < 1 - r (O(1/q) scale, vanishes in continuum unless
#   we check finite q!), wait: at CONTINUUM scale, N - A(r) can be epsilon = 1/q -> 0 while still
#   having q*(1-r) vertices? NO! Only (1-r) vertices (O(q)) are needed to absorb all out-arcs of B_r(a)!
#   Wait: what if THOSE (1-r) vertices in L_{r+1} ALSO have outdeg >= 1 - r - 1/q?
#   Then B_{r+1}(a) = W IS CLOSED with delta^+(W) >= 1 - r, which STILL forces N >= 1 - r!!
#   HOLD EVERYTHING!! TEST THAT!!
#   IF A(r) == N (at continuum scale, i.e., |W \ B_r(a)| = o(q^2), or even < (1-r)^2/2??),
#   WAIT: CAN A(0.525) = 0.4568 AND ALL REMAINING VERTICES BE IN L_{0.525}?!
#   NO!! IF L_i = 0 FOR ALL i > 0.525, THEN EVERY VERTEX IN W = B_{0.525}(a) HAS
#   outdeg_W(x) >= 1 - 0.525 = 0.475 q!!
#   SO BY SECTION 12 ch_pivot_contraction_bound (ALREADY PROVED IN LEAN!!):
#     |W| = N >= 0.475 q^2!! (NOT 0.4568 q^2!!)
#   WAIT A SECOND!! STOP EVERYTHING!!
#   TEST WHAT HAPPENS WHEN WE ADD THE **UNCONDITIONAL** CONSTRAINT:
#     If max_r = largest i with L_i > 0, then N >= 1 - max_r / T!!
#   Even better: for EVERY r in 0..T, either A(r) < N (so W \ B_r(a) is nonempty)
#   OR A(r) == N, in which case N >= 1 - r/T!!
#   Check for EACH fixed cutoff R_max in m+1..T:
#     Set L_i = 0 for all i > R_max!
#     Then W = B_{R_max}(a) IS CLOSED, so delta^+(W) >= 1 - R_max / T!
#     Therefore by Section 12 (UNCONDITIONAL!), N >= 1 - R_max / T!!
#     AND by layer-restricted 2-free on 0..R_max, N >= min_N_restricted(R_max)!!
#   Compute max(1 - R_max / T, min_N_restricted(R_max)) for EVERY R_max in [0.50, 1.00]!!
print("  Testing CLOSED-BALL Section-12 vs Layer-Restricted 2-Free trade-off for every R_max:", flush=True)
for r_idx in range(m_half, M_grid + 1, 2):
    R_frac = r_idx / M_grid
    # On 0..r_idx, W = B_{r_idx}(a) is closed, so EVERY x in L_i (i <= r_idx) has:
    #   deg_W(x) >= 1 - i/M_grid, AND in fact for ANY t <= 0.5, x in L_i stays inside W (it's CLOSED!!),
    #   so g_closed(i) = |B_W(x, 0.5)| >= tri(min(0.5, 1 - i/M_grid))?
    #   WAIT A SECOND!! IF W = B_{r_idx}(a) IS CLOSED, THEN EVERY x in W HAS outdeg_W(x) >= 1 - R_frac!
    #   SO FOR x in L_i (i <= r_idx), ITS RADIUS-0.5 BALL INSIDE W HAS PROFILE
    #     f_x(t) = max(1 - R_frac, 1 - (i + t)/M_grid)!!
    #   (NOT DROPPING TO 0 AT t = R_frac - i — IT STAYS AT >= 1 - R_frac ALL THE WAY TO RADIUS 0.5!!)
    g_cl = np.zeros(r_idx + 1)
    for i in range(r_idx + 1):
        # 1-Lipschitz profile starting at 1 - i/M_grid, floored at 1 - R_frac, for radius 0.5!
        s = 0.0
        for step_t in range(m_half):
            s += max(1.0 - R_frac, 1.0 - (i + step_t) / M_grid)
        g_cl[i] = s / M_grid
    A_lb_cl = A_lb_lin[: r_idx + 1].copy()
    # Closed-ball Section 12 CH bound: N >= 1 - R_frac!
    ch_lb = 1.0 - R_frac
    # Quick cut-inequality lower bound on 0..r_idx with g_cl:
    best_cut = ch_lb
    S_acc = 0.0
    for cut in range(1, r_idx + 1):
        S_acc += A_lb_cl[cut - 1] * max(0.0, g_cl[cut - 1] - g_cl[cut])
        A_c = A_lb_cl[cut]
        n1_star = math.sqrt(2.0 * S_acc)
        N_lb = (0.5 * A_c + g_cl[cut] + S_acc / A_c) if A_c >= n1_star else (g_cl[cut] + n1_star)
        best_cut = max(best_cut, N_lb)
    print(f"  R_max={R_frac:4.2f} | Sec12_CH={ch_lb:6.4f} | Cut2Free(closed g)={best_cut:6.4f} | MAX={max(ch_lb, best_cut):6.4f}", flush=True)

print("=== DONE Lab 7 ===", flush=True)
