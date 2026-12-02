import os, time, math
from concurrent.futures import ProcessPoolExecutor
from ortools.sat.python import cp_model

print(f"=== Colab Discovery Lab 4 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# PART 1: NEW CUT-INEQUALITY BOOSTER:
# For ANY cut P = B_M(a) (size N1 >= A_lb[M]) inside W = B_T(a) (size N):
#   E(P -> W) = sum_{x in P} |B^+_W(x, q/2)| >= N1 * g[M] + sum_{k < M} A_lb[k] * (g[k] - g[k+1])
#   E(P -> P) <= N1 * (N1 - 1) / 2  (actually <= N1*(N1+1)/2 including self)
#   E(P -> W \ P) <= N1 * (N - N1)
# Therefore:
#   N1 * g[M] + S <= N1*(N1+1)/2 + N1*(N - N1) = N1 * N - N1*(N1 - 1)/2
# => N >= (N1 - 1)/2 + g[M] + S / N1   FOR ALL N1 >= A_lb[M]!
# Minimizing over N1 >= A_lb[M]:
#   critical point N1* = sqrt(2 * S); min over N1 >= A_lb[M] is attained at N1_opt = max(A_lb[M], N1*)!
#   - If A_lb[M] >= sqrt(2 * S): N >= A_lb[M]/2 + g[M] + S / A_lb[M]  (STRICTLY BETTER THAN sqrt(2*(A_lb[M]*g[M] + S))!!)
#   - If A_lb[M] < sqrt(2 * S):  N >= g[M] + sqrt(2 * S)              (ALSO STRICTLY BETTER THAN sqrt(2*(A_lb[M]*g[M] + S))!!)
# WAIT A SECOND!! CHECK THAT!!
# Compare g[M] + sqrt(2*S) vs sqrt(2*(A*g[M] + S)) when A < sqrt(2*S):
#   (g + sqrt(2*S))^2 = g^2 + 2*g*sqrt(2*S) + 2*S > 2*A*g + 2*S ALWAYS!!
# SO THE CUT INEQUALITY STRICTLY DOMINATES THE UNWEIGHTED 2-FREE BOUND FOR *EVERY* M!!
# ==============================================================================

def cut_bootstrap_linear(M=200, iters=15):
    half = M // 2
    # LB[r][t] = lower bound on |B_t(a)| / q^2 at rho = r/M, T = t/M
    LB = [[0.0] * (M + 1) for _ in range(M + 1)]
    for r in range(M + 1):
        rho = r / M
        for t in range(M + 1):
            T = t / M
            eff = min(T, rho) if rho <= 0.5 else min(T, rho, 0.5)
            LB[r][t] = rho * eff - 0.5 * eff * eff

    for it in range(1, iters + 1):
        new_LB = [row[:] for row in LB]
        max_gain = 0.0
        for r in range(1, M + 1):
            rho = r / M
            for t in range(1, M + 1):
                T = t / M
                targ = rho * min(T, rho) - 0.5 * min(T, rho) ** 2
                # Compute g[u] = LB[max(0, r - u)][min(half, t - u)] for u = 0..t
                g = [LB[max(0, r - u)][min(half, t - u)] for u in range(t + 1)]
                for u in range(1, t + 1):
                    if g[u] > g[u - 1]:
                        g[u] = g[u - 1]
                # Try EVERY cut m in 1..t!
                best_N = new_LB[r][t]
                S = 0.0
                for m in range(1, t + 1):
                    # S = sum_{k=0}^{m-1} LB[r][k] * (g[k] - g[k+1])
                    S += LB[r][m - 1] * (g[m - 1] - g[m])
                    A_m = LB[r][m]
                    if A_m <= 0:
                        continue
                    N1_star = math.sqrt(2.0 * S)
                    if A_m >= N1_star:
                        N_lb = 0.5 * A_m + g[m] + S / A_m
                    else:
                        N_lb = g[m] + N1_star
                    if N_lb > best_N:
                        best_N = N_lb
                if best_N > new_LB[r][t]:
                    best_N = min(best_N, targ)
                    max_gain = max(max_gain, best_N - new_LB[r][t])
                    new_LB[r][t] = best_N
        LB = new_LB
        exact_T = max(t for t in range(M + 1) if LB[M][t] >= (t / M) - 0.5 * (t / M) ** 2 - 1e-6)
        print(f"  Cut-Bootstrap Iter {it:2d}: LB(1.0,1.0)={LB[M][M]:.6f} (ratio={LB[M][M]/0.5:.4f}), LB(0.8,0.8)={LB[int(0.8*M)][int(0.8*M)]:.6f}, exact §2 up to T={exact_T/M:.3f}, gain={max_gain:.6f}", flush=True)
        if max_gain < 1e-7:
            break
    return LB

print("\n=== PART 1A: Cut-Inequality Bootstrap on Linear §2 (M=200) ===", flush=True)
cut_bootstrap_linear(M=200, iters=15)

def cut_bootstrap_profile(g_vals, iters=10):
    M = len(g_vals)
    half = M // 2
    LB = [[0.0] * (M + 1) for _ in range(M + 1)]
    for u in range(M):
        # 1-Lipschitz minorant up to min(half, M - u)
        best = 0.0
        for t in range(1, min(half, M - u) + 1):
            cur = g_vals[u + t - 1]
            s = cur
            for j in range(t - 2, -1, -1):
                cur = min(g_vals[u + j], cur + 1.0 / M)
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
                for m in range(1, t + 1):
                    S += LB[u0][m - 1] * (g[m - 1] - g[m])
                    A_m = LB[u0][m]
                    if A_m <= 0:
                        continue
                    N1_star = math.sqrt(2.0 * S)
                    N_lb = (0.5 * A_m + g[m] + S / A_m) if A_m >= N1_star else (g[m] + N1_star)
                    if N_lb > best_N:
                        best_N = N_lb
                if best_N > new_LB[u0][t] + 1e-9:
                    new_LB[u0][t] = best_N
                    changed = True
        LB = new_LB
        if not changed:
            break
    return LB[0][M]

print("\n=== PART 1B: Cut-Inequality Bootstrap on Multi-Exit Two-Level Profiles (M=100, q=r) ===", flush=True)
M = 100
worst = 1.0
for mi in range(0, 51, 5):
    m = mi / 100.0
    v = (0.5 - m) / (1.0 - m) if m < 1.0 else 0.0
    g_vals = [1.0 if i < mi else v for i in range(M)]
    val = cut_bootstrap_profile(g_vals, iters=12)
    worst = min(worst, val)
    print(f"  m={m:4.2f}, v={v:4.2f} -> Cut-Bootstrap = {val:.5f} q*r", flush=True)
print(f"  WORST two-level multi-exit profile (Cut-Bootstrap): {worst:.5f} q*r (vs 0.3758 old, 0.2731 ODE!)", flush=True)


# ==============================================================================
# PART 2: Fast Fixed-Shape CP-SAT Verification of Non-Lipschitz (SL_0) at t = 2!
# Does 1 + f(0) + f(1) + min(d, f(2)) <= |B_2| hold for ALL non-increasing
# f(0) >= f(1) >= f(2) with f(0) <= q (NO 1-Lipschitz)?
# Test worst case f(0) = f(1) = q, f(2) = d, |B_2| = 1 + 2*q + d - 1 = 2*q + d!
# ==============================================================================
def solve_nonlip_t2_shape(args):
    q, f0, f1, d, s1, s2 = args
    # B_2 = {0} union L_1 (size s1) union L_2 (size s2), total n = 1 + s1 + s2
    n = 1 + s1 + s2
    L1 = list(range(1, 1 + s1))
    L2 = list(range(1 + s1, n))
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{u}_{v}") if u != v else None for v in range(n)] for u in range(n)]
    # Root 0 -> L1 only, no arcs to 0
    for v in L1:
        model.Add(adj[0][v] == 1)
    for v in L2:
        model.Add(adj[0][v] == 0)
    for u in range(1, n):
        model.Add(adj[u][0] == 0)
    # Every v in L2 has at least 1 in-neighbor in L1
    for v in L2:
        model.Add(sum(adj[u][v] for u in L1) >= 1)
    # Out-degrees: L1 has >= f1, L2 has >= d
    for u in L1:
        model.Add(sum(adj[u][v] for v in range(1, n) if v != u) >= f1)
    for u in L2:
        model.Add(sum(adj[u][v] for v in range(1, n) if v != u) >= d)
    # QFree(q) on W' = 1..n-1
    W = list(range(1, n))
    reach = [[[None] * q for _ in range(n)] for _ in range(n)]
    for u in W:
        for v in W:
            if u != v:
                reach[u][v][1] = adj[u][v]
    for k in range(2, q):
        for u in W:
            for v in W:
                if u == v:
                    continue
                r = model.NewBoolVar(f"r_{u}_{v}_{k}")
                reach[u][v][k] = r
                model.AddImplication(reach[u][v][k - 1], r)
                for w in W:
                    if w != u and w != v:
                        model.AddBoolOr([adj[u][w].Not(), reach[w][v][k - 1].Not(), r])
    for u in W:
        for v in W:
            if u != v:
                model.AddBoolOr([adj[u][v].Not(), reach[v][u][q - 1].Not()])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 20.0
    solver.parameters.num_search_workers = 1
    st = solver.Solve(model)
    return (q, f0, f1, d, s1, s2, solver.StatusName(st), round(solver.WallTime(), 2))

print("\n=== PART 2: Exact Fixed-Shape CP-SAT for Non-Lipschitz t=2: [q, q], d=1,2,3 ===", flush=True)
t2_tasks = []
for q in [4, 5, 6]:
    for d in [1, 2, 3]:
        # target = 1 + q + q + d => test n = 2*q + d => s1 + s2 = 2*q + d - 1, s1 >= q, s2 >= 1
        tot = 2 * q + d - 1
        for s1 in range(q, tot):
            s2 = tot - s1
            t2_tasks.append((q, q, q, d, s1, s2))
with ProcessPoolExecutor() as ex:
    res2 = list(ex.map(solve_nonlip_t2_shape, t2_tasks))
by_qd = {}
for r in res2:
    by_qd.setdefault((r[0], r[3]), []).append(r)
for (q, d), rows in sorted(by_qd.items()):
    sats = [r for r in rows if r[6] in ("OPTIMAL", "FEASIBLE")]
    unks = [r for r in rows if r[6] == "UNKNOWN"]
    infs = [r for r in rows if r[6] == "INFEASIBLE"]
    print(f"  q={q}, [q,q], d={d} (n={2*q+d}): INFEASIBLE={len(infs)}, SAT={len(sats)}, UNKNOWN={len(unks)}" +
          (f" | SAT examples: {[(r[4],r[5]) for r in sats[:3]]}" if sats else ""), flush=True)

# ==============================================================================
# PART 3: Multi-Exit Flat-Shell Closure using CUT-INEQUALITY BOOSTER + T<=3/T<=4!
# ==============================================================================
def Rbound(q, c):
    return c * (q - 2) + (q + 1 - c) if c <= q + 1 else c * (2 * q - 1 - c)

def K_val(q, r):
    d = min(r, (q + 1) // 2)
    if r <= 3 or q <= 6 or 2 * r - 2 <= q:
        return q - q // 2
    if 2 <= d <= r and 2 * d - 5 <= q and 2 * r - 1 <= d * d:
        return min(q - q // 2, min(q, 2 + d * (q - d) // r))
    return 0

def gen_profiles(length, max_val, min_sum):
    res = []
    cur = [0] * length
    def rec(idx, hi, rem_sum):
        if idx == length:
            if rem_sum <= 0:
                res.append(tuple(cur))
            return
        left = length - idx
        if left * hi < rem_sum:
            return
        lo = max(0, (rem_sum + left - 1) // left)
        for v in range(hi, lo - 1, -1):
            cur[idx] = v
            rec(idx + 1, v, rem_sum - v)
    rec(0, max_val, min_sum)
    return res

def eval_prof_cut_exact(args):
    q, T_base, chunk = args
    T_full = q - 1
    m_rad = q // 2
    worst_b = 10**9
    worst_f = None
    for f in chunk:
        LB = [[1] * (T_full + 1) for _ in range(T_full + 1)]
        for u in range(T_full + 1):
            for t in range(1, T_full - u + 1):
                best = LB[u][t - 1]
                eff = min(t, T_base)
                best = max(best, 1 + sum(f[u : u + eff]))
                rho_max = min((q + 2) // 2, min(f[u + j] + j for j in range(t)))
                if rho_max > 0:
                    best = max(best, 1 + sum(max(0, rho_max - j) for j in range(t)))
                LB[u][t] = best
        for _ in range(8):
            new_LB = [row[:] for row in LB]
            changed = False
            for u0 in range(T_full + 1):
                for t in range(1, T_full - u0 + 1):
                    g = [LB[u0 + k][min(m_rad, t - k)] for k in range(t + 1)]
                    for k in range(1, t + 1):
                        if g[k] > g[k - 1]:
                            g[k] = g[k - 1]
                    best_N = new_LB[u0][t]
                    S = 0
                    for cut in range(1, t + 1):
                        S += LB[u0][cut - 1] * (g[cut - 1] - g[cut])
                        A_c = LB[u0][cut]
                        # Exact integer inequality: for ALL N1 >= A_c,
                        #   2 * (N1 * g[cut] + S) <= 2 * N1 * N - N1 * (N1 - 1)
                        # i.e. 2 * N1 * N >= 2 * S + N1 * (2 * g[cut] + N1 - 1)
                        # Minimize ceil((2*S + N1*(2*g[cut] + N1 - 1)) / (2*N1)) over N1 >= A_c!
                        # Critical point near isqrt(2*S)
                        n1_lo = max(A_c, math.isqrt(2 * S))
                        min_req = 10**18
                        for N1 in range(max(A_c, n1_lo - 2), max(A_c, n1_lo + 3)):
                            num = 2 * S + N1 * (2 * g[cut] + N1 - 1)
                            req_N = (num + 2 * N1 - 1) // (2 * N1)
                            if req_N < min_req:
                                min_req = req_N
                        if min_req > best_N:
                            best_N = min_req
                    if best_N > new_LB[u0][t]:
                        new_LB[u0][t] = best_N
                        changed = True
            LB = new_LB
            if not changed:
                break
        if LB[0][T_full] < worst_b:
            worst_b = LB[0][T_full]
            worst_f = f
    return (worst_b, worst_f)

print("\n=== PART 3: Multi-Exit Flat-Shell Closure with NEW Cut-Inequality Booster ===", flush=True)
for (q, r) in [(7, 7), (9, 8), (9, 9), (10, 9), (10, 10)]:
    K = K_val(q, r)
    half = q - q // 2
    ks = [k for k in range(q) if K < k + 2 <= half]
    kmax = max(ks)
    S0 = (Rbound(q, r) + 1) // 2
    profs = gen_profiles(q - 1, r, S0)
    for T_base in ([3] if q == 7 else [3, 4]):
        chunks = [profs[i::8] for i in range(8)]
        with ProcessPoolExecutor() as ex:
            res = list(ex.map(eval_prof_cut_exact, [(q, T_base, c) for c in chunks if c]))
        wb, wf = min(res, key=lambda x: x[0])
        need = kmax * r + 1
        st = "CLEARED 100% MULTI-EXIT!!" if wb >= need else f"gap {need - wb}"
        print(f"  (q={q:2d}, r={r:2d}) T_base={T_base} | worst={wb:2d} vs need>={need:2d} | {st:25s} | worst_f={wf}", flush=True)
print("=== DONE Lab 4 ===", flush=True)
