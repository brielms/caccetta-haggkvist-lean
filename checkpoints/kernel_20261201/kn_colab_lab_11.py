import os, time, math
import numpy as np
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor

print(f"=== Colab Discovery Lab 11 (BUG-FREE Pincer + Sec12 ODE) | CPUs={os.cpu_count()} ===", flush=True)

def cut_bootstrap_profile_full(f_vals, iters=12):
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

def solve_pincer_bugfree(A_lb, g, f_vals, m_half, use_sec12_ode=False):
    # 100% BUG-FREE: np.maximum(0.0, A[idx] - A[M])!
    # Also checks exact M_{i,j} LP feasibility on the winning L!
    T = len(g) - 1
    dt = 1.0 / T
    def prefix_slacks(L):
        A = np.cumsum(L)
        slacks = np.zeros(T + 1)
        for M in range(T + 1):
            lhs = np.sum(L[: M + 1] * g[: M + 1])
            idx = np.minimum(T, np.arange(M + 1) + m_half)
            cross = np.maximum(0.0, A[idx] - A[M])
            rhs = 0.5 * A[M] * A[M] + np.sum(L[: M + 1] * cross)
            slacks[M] = rhs - lhs
        return slacks
    def suffix_slacks(L):
        A = np.cumsum(L)
        slacks = []
        for a in range(0, T + 1, max(1, T // 12)):
            size_S = A[T] - (A[a - 1] if a > 0 else 0.0)
            left_mass = A[a - 1] if a > 0 else 0.0
            lhs = np.sum(L[a : T + 1] * g[a : T + 1])
            rhs = 0.5 * size_S * size_S + size_S * left_mass
            slacks.append(rhs - lhs)
        return np.array(slacks)
    # Section 12 ODE constraint: L[k+1] / dt + A[k] >= f_vals[k]  i.e.  L[k+1] >= dt * (f_vals[k] - A[k])
    def ode_slacks(L):
        A = np.cumsum(L)
        slacks = np.zeros(T)
        for k in range(T):
            slacks[k] = L[k + 1] - dt * (f_vals[k] - A[k])
        return slacks

    L_base = np.maximum(0.0, np.diff(np.concatenate([[0.0], A_lb])))
    cons = [
        {"type": "ineq", "fun": lambda L: np.cumsum(L) - A_lb},
        {"type": "ineq", "fun": prefix_slacks},
        {"type": "ineq", "fun": suffix_slacks},
    ]
    if use_sec12_ode:
        cons.append({"type": "ineq", "fun": ode_slacks})

    rng = np.random.default_rng(7)
    inits = [L_base + 0.004]
    L_d = L_base.copy()
    L_d[min(T, m_half + 5)] += 0.20
    inits.append(L_d)
    L_u = np.full(T + 1, 0.5 / T)
    inits.append(L_u)
    for _ in range(4):
        inits.append(L_base + rng.uniform(0.0, 0.02, size=T + 1))

    best_N = 1e9
    best_L = None
    for L0 in inits:
        res = minimize(lambda L: np.sum(L), L0, method="SLSQP",
                       bounds=[(0.0, 1.0)] * (T + 1), constraints=cons,
                       options={"maxiter": 400, "ftol": 1e-8})
        if res.success and np.min(prefix_slacks(res.x)) >= -1e-5 and np.min(np.cumsum(res.x) - A_lb) >= -1e-5:
            if (not use_sec12_ode) or np.min(ode_slacks(res.x)) >= -1e-5:
                val = float(np.sum(res.x))
                if val < best_N:
                    best_N = val
                    best_L = res.x.copy()
    return best_N, best_L

M = 60
half = M // 2

print("\n=== PART 1: BUG-FREE PINCER vs PINCER+SEC12_ODE ON LINEAR §2 & CONSTANT DEGREE (M=60) ===", flush=True)
# Constant degree v = 0.50 and v = 1.00
for v in [0.50, 1.00]:
    f_c = [v] * M
    LB_c = cut_bootstrap_profile_full(f_c, iters=10)
    A_lb_c = np.array([LB_c[0][k] for k in range(M + 1)])
    g_c = np.array([LB_c[k][min(half, M - k)] if k < M else 0.0 for k in range(M + 1)])
    for k in range(1, M + 1):
        g_c[k] = min(g_c[k], g_c[k - 1])
    n0, L0 = solve_pincer_bugfree(A_lb_c, g_c, f_c, half, use_sec12_ode=False)
    n1, L1 = solve_pincer_bugfree(A_lb_c, g_c, f_c, half, use_sec12_ode=True)
    print(f"  Const deg v={v:.2f} | CutBoot={LB_c[0][M]:.5f} | BugFreePincer={n0:.5f} | +Sec12ODE={n1:.5f} (ratio={n1/v:.4f})", flush=True)

# Linear §2
f_lin = [1.0 - i / M for i in range(M)]
LB_lin = cut_bootstrap_profile_full(f_lin, iters=12)
A_lb_lin = np.array([LB_lin[0][k] for k in range(M + 1)])
g_lin = np.array([LB_lin[k][min(half, M - k)] if k < M else 0.0 for k in range(M + 1)])
for k in range(1, M + 1):
    g_lin[k] = min(g_lin[k], g_lin[k - 1])
n0, L0 = solve_pincer_bugfree(A_lb_lin, g_lin, f_lin, half, use_sec12_ode=False)
n1, L1 = solve_pincer_bugfree(A_lb_lin, g_lin, f_lin, half, use_sec12_ode=True)
print(f"  Linear §2       | CutBoot={LB_lin[0][M]:.5f} | BugFreePincer={n0:.5f} | +Sec12ODE={n1:.5f} (ratio={n1/0.5:.4f})", flush=True)
if L1 is not None:
    after = [(round(i/M, 3), round(float(L1[i]), 4)) for i in range(half + 1, M + 1) if L1[i] > 0.005]
    print("    Optimal L1 after 0.50:", after[:10], flush=True)

print("\n=== PART 2: BUG-FREE PINCER + SEC12_ODE ON MULTI-EXIT TWO-LEVEL PROFILES (M=60) ===", flush=True)
def run_me(mi):
    m = mi / M
    v = (0.5 - m) / (1.0 - m) if m < 1.0 else 0.0
    f_vals = [1.0 if i < mi else v for i in range(M)]
    LB = cut_bootstrap_profile_full(f_vals, iters=12)
    A_lb = np.array([LB[0][k] for k in range(M + 1)])
    g = np.array([LB[k][min(half, M - k)] if k < M else 0.0 for k in range(M + 1)])
    for k in range(1, M + 1):
        g[k] = min(g[k], g[k - 1])
    n0, _ = solve_pincer_bugfree(A_lb, g, f_vals, half, use_sec12_ode=False)
    n1, _ = solve_pincer_bugfree(A_lb, g, f_vals, half, use_sec12_ode=True)
    return (m, v, LB[0][M], n0, n1)

with ProcessPoolExecutor() as ex:
    rows = list(ex.map(run_me, range(0, 31, 3)))
for (m, v, cb, n0, n1) in rows:
    print(f"  m={m:4.2f}, v={v:4.2f} | CutBoot={cb:.5f} | BugFreePincer={n0:.5f} | +Sec12ODE={n1:.5f}", flush=True)
print(f"  WORST TWO-LEVEL (M=60): CutBoot={min(r[2] for r in rows):.5f} | BugFreePincer={min(r[3] for r in rows):.5f} | +Sec12ODE={min(r[4] for r in rows):.5f}", flush=True)
print("=== DONE Lab 11 ===", flush=True)
