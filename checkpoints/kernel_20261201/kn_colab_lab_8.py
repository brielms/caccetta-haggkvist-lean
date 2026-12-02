import os, time, math
import numpy as np
from scipy.optimize import minimize

print(f"=== Colab Discovery Lab 8 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# PART 1: EXACT BOOTSTRAPPED LAYER-RESTRICTED 2-FREE PINCER ON ALL TWO-LEVEL
# MULTI-EXIT PROFILES (m in 0.00..0.50, v = (0.5 - m) / (1 - m))!!
# Combines:
#   - Step 1: Cut-Bootstrap LB[u][t] (gives tight g[i] AND A_lb[i] for ALL i!)
#   - Step 2: Layer-Restricted 2-Free Pincer (S = prefixes 0..M with B_W(x, q/2) subset B_{i+q/2}
#             AND S = intervals [a, b] AND S = ALL OF W keeping ACTUAL A(k)!)
# ==============================================================================

def cut_bootstrap_profile_full(f_vals, iters=10):
    M = len(f_vals)
    half = M // 2
    LB = [[0.0] * (M + 1) for _ in range(M + 1)]
    for u in range(M):
        best = 0.0
        for t in range(1, min(half, M - u) + 1):
            cur = f_vals[u + t - 1]
            s = cur
            for j in range(t - 2, -1, -1):
                cur = min(f_vals[u + j], cur + 1.0 / M)
                s += cur
            if s / M > best:
                best = s / M
            LB[u][t] = best
        for t in range(min(half, M - u) + 1, M - u + 1):
            LB[u][t] = best
    for _ in range(iters):
        new_LB = [row[:] for row in LB]
        changed = False
        for u0 in range(M):
            for t in range(1, M - u0 + 1):
                g = [LB[u0 + d][min(half, t - d)] for d in range(t + 1)]
                for d in range(1, t + 1):
                    if g[d] > g[d - 1]:
                        g[d] = g[d - 1]
                best_N = new_LB[u0][t]
                S = 0.0
                for cut in range(1, t + 1):
                    S += LB[u0][cut - 1] * (g[cut - 1] - g[cut])
                    A_c = LB[u0][cut]
                    if A_c <= 0:
                        continue
                    n1_star = math.sqrt(2.0 * S)
                    N_lb = (0.5 * A_c + g[cut] + S / A_c) if A_c >= n1_star else (g[cut] + n1_star)
                    if N_lb > best_N:
                        best_N = N_lb
                if best_N > new_LB[u0][t] + 1e-9:
                    new_LB[u0][t] = best_N
                    changed = True
        LB = new_LB
        if not changed:
            break
    return LB

def pincer_min_N(A_lb, g, m_half):
    T = len(g) - 1
    def prefix_slacks(L):
        A = np.cumsum(L)
        slacks = np.zeros(T + 1)
        for M in range(T + 1):
            lhs = np.sum(L[: M + 1] * g[: M + 1])
            idx = np.minimum(T, np.arange(M + 1) + m_half)
            rhs = 0.5 * A[M] * A[M] + np.sum(L[: M + 1] * (A[idx] - A[M]))
            slacks[M] = rhs - lhs
        return slacks

    # Also test full-W bound S = {0..T} AND suffix cuts S = {a..T}
    def extra_slacks(L):
        A = np.cumsum(L)
        slacks = []
        step = max(1, T // 10)
        for a in range(0, T + 1, step):
            size_S = A[T] - (A[a - 1] if a > 0 else 0.0)
            left_mass = A[a - 1] if a > 0 else 0.0
            lhs = np.sum(L[a : T + 1] * g[a : T + 1])
            rhs = 0.5 * size_S * size_S + size_S * left_mass
            slacks.append(rhs - lhs)
        return np.array(slacks)

    best_N = 1e9
    rng = np.random.default_rng(7)
    L_base = np.maximum(0.0, np.diff(np.concatenate([[0.0], A_lb])))
    inits = [L_base + 0.005]
    L_d = L_base.copy()
    L_d[min(T, m_half + 1)] += 0.15
    inits.append(L_d)
    for _ in range(5):
        inits.append(L_base + rng.uniform(0.0, 0.015, size=T + 1))
    cons = [
        {"type": "ineq", "fun": lambda L: np.cumsum(L) - A_lb},
        {"type": "ineq", "fun": prefix_slacks},
        {"type": "ineq", "fun": extra_slacks},
    ]
    bounds = [(0.0, 1.0)] * (T + 1)
    for L0 in inits:
        res = minimize(lambda L: np.sum(L), L0, method="SLSQP", bounds=bounds, constraints=cons,
                       options={"maxiter": 300, "ftol": 1e-8})
        if res.success and np.min(prefix_slacks(res.x)) >= -1e-5 and np.min(np.cumsum(res.x) - A_lb) >= -1e-5:
            best_N = min(best_N, float(np.sum(res.x)))
    return best_N

print("\n=== PART 1: Bootstrapped Layer-Restricted 2-Free Pincer on Multi-Exit Profiles (M=40) ===", flush=True)
M = 40
half = M // 2
worst_cut = 1.0
worst_pincer = 1.0
for mi in range(0, 21, 2):
    m = mi / M
    v = (0.5 - m) / (1.0 - m) if m < 1.0 else 0.0
    f_vals = [1.0 if i < mi else v for i in range(M)]
    LB = cut_bootstrap_profile_full(f_vals, iters=10)
    cut_val = LB[0][M]
    A_lb = np.array([LB[0][k] for k in range(M + 1)])
    g = np.array([LB[k][min(half, M - k)] if k < M else 0.0 for k in range(M + 1)])
    for k in range(1, M + 1):
        g[k] = min(g[k], g[k - 1])
    pinc_val = pincer_min_N(A_lb, g, half)
    worst_cut = min(worst_cut, cut_val)
    worst_pincer = min(worst_pincer, pinc_val)
    print(f"  m={m:4.2f}, v={v:4.2f} | Cut-Bootstrap={cut_val:.5f} | Pincer={pinc_val:.5f} (+{pinc_val - cut_val:.5f})", flush=True)
print(f"  WORST TWO-LEVEL MULTI-EXIT: Cut-Bootstrap={worst_cut:.5f} -> Pincer={worst_pincer:.5f} (vs 0.2731 ODE!)", flush=True)

# Also check Linear §2 with bootstrapped A_lb and g!
f_lin = [1.0 - i / M for i in range(M)]
LB_lin = cut_bootstrap_profile_full(f_lin, iters=10)
A_lb_lin = np.array([LB_lin[0][k] for k in range(M + 1)])
g_lin = np.array([LB_lin[k][min(half, M - k)] if k < M else 0.0 for k in range(M + 1)])
for k in range(1, M + 1):
    g_lin[k] = min(g_lin[k], g_lin[k - 1])
pinc_lin = pincer_min_N(A_lb_lin, g_lin, half)
print(f"  LINEAR §2 (rho=q, T=q-1): Cut-Bootstrap={LB_lin[0][M]:.6f} -> Pincer={pinc_lin:.6f} (ratio={pinc_lin/0.5:.4f})", flush=True)

print("=== DONE Lab 8 ===", flush=True)
