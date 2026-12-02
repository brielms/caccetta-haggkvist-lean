import os, time, math
import numpy as np
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor
from ortools.sat.python import cp_model

print(f"=== Colab Discovery Lab 6 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# PART 1: EXACT SHARP BOUNDARY FOR NON-LIPSCHITZ T <= 3 WHEN f(0) = q!
# We proved by hand:
#   - f(0) <= q - 1, any non-increasing f -> TRUE (Section 14, proved in Lean!)
#   - f = (q, 1, 1) -> FALSE! Counterexample: {a} union C_{q+1} (|B_3| = q+2 < q+3)
# Question: For f(0) = q and 2 <= f(1) <= q, does (SL_0) at t = 2 ALWAYS hold
#           for d = 1, 2, 3 (i.e. |W'| >= q + f(1) + d)?
# ==============================================================================
def solve_t2_f0_eq_q(args):
    q, f1, d, s1, s2 = args
    # B_2 = {0} union L1 (size s1 >= q) union L2 (size s2 >= 1), W' = 1..s1+s2
    # Target |W'| >= q + f1 + d => test |W'| = q + f1 + d - 1
    n = 1 + s1 + s2
    L1 = list(range(1, 1 + s1))
    L2 = list(range(1 + s1, n))
    W = list(range(1, n))
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{u}_{v}") if u != v else None for v in range(n)] for u in range(n)]
    for v in L1:
        model.Add(adj[0][v] == 1)
    for v in L2:
        model.Add(adj[0][v] == 0)
    for u in W:
        model.Add(adj[u][0] == 0)
    for v in L2:
        model.Add(sum(adj[u][v] for u in L1) >= 1)
    for u in L1:
        model.Add(sum(adj[u][v] for v in W if v != u) >= f1)
    for u in L2:
        model.Add(sum(adj[u][v] for v in W if v != u) >= d)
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
    solver.parameters.max_time_in_seconds = 12.0
    solver.parameters.num_search_workers = 1
    st = solver.Solve(model)
    return (q, f1, d, s1, s2, solver.StatusName(st))

print("\n=== PART 1: Non-Lipschitz t=2 with f(0)=q, f(1)=1..q, d=1,2 (q=4, 5, 6) ===", flush=True)
tasks1 = []
for q in [4, 5, 6]:
    for f1 in range(1, q + 1):
        for d in [1, 2]:
            if d > f1:
                continue
            Wsz = q + f1 + d - 1
            for s1 in range(q, Wsz):
                s2 = Wsz - s1
                tasks1.append((q, f1, d, s1, s2))
with ProcessPoolExecutor() as ex:
    res1 = list(ex.map(solve_t2_f0_eq_q, tasks1))
by_qfd = {}
for r in res1:
    by_qfd.setdefault((r[0], r[1], r[2]), []).append(r)
for (q, f1, d), rows in sorted(by_qfd.items()):
    sats = [r for r in rows if r[5] in ("OPTIMAL", "FEASIBLE")]
    unks = [r for r in rows if r[5] == "UNKNOWN"]
    infs = [r for r in rows if r[5] == "INFEASIBLE"]
    tag = "COUNTEREXAMPLE!" if sats else ("PROVED INFEASIBLE" if not unks else f"UNK={len(unks)}")
    print(f"  q={q}, f=({q},{f1}), d={d} (|W'|={q+f1+d-1}): INF={len(infs)}, SAT={len(sats)}, UNK={len(unks)} | {tag}", flush=True)


# ==============================================================================
# PART 2: DOES FULL CH'S gamma*_out(W') > q (STRICT OUT-DOMINATION) KILL (SL_0)??
# Wait: By blow-ups, FULL CH implies:
#   For EVERY q-free digraph W' (with delta^+ >= 1),
#     gamma*_strict(W') = min { sum w_v | w >= 0, A w >= 1 } > q!
# Test on q = 4, 5, 6:
#   Can ANY digraph W' (even WITHOUT QFree(q) — just loopless, 2-free, or QFree(q-1))
#   with |W'| = target(SL_0) - 1 achieve gamma*_strict(W') > q?!
# Use iterative CP-SAT + exact SciPy LP cutting planes (Benders decomposition!!):
#   1. CP-SAT finds a digraph W' matching (SL_0) degrees at |W'| = target - 1.
#   2. SciPy LP computes exact gamma*_strict(W') and optimal weight w*.
#   3. If gamma*_strict(W') <= q, add the cutting plane: some vertex u must get a NEW
#      out-arc to break w* (or strictly improve sum_{v in N^+(u)} w*_v < 1)!
#   Wait: even cleaner! A graph has gamma*_strict(W') <= q iff exists w >= 0 with sum w <= q
#   and A w >= 1. So if LP finds w* with sum w* <= q, then ANY graph whose adjacency is a
#   superset of { (u,v) : w*_v > 0 and u->v } also has gamma* <= q. Better: just add the
#   no-good cut forbidding the exact arc set, OR check max gamma*_strict over random +
#   structured + CP-SAT-generated QFree(q-1) graphs!
# ==============================================================================
def strict_gamma_out(A):
    # min sum(w) s.t. A w >= 1, w >= 0
    n = A.shape[0]
    res = linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(n), bounds=(0, None), method="highs")
    if res.success:
        return float(res.fun)
    return float("inf")

def test_gamma_sl0(q, rho, t, d, q_free_enforce, max_samples=40):
    # Target |B_t| = 1 + sum_{i<t} (rho - i) + min(d, rho - t)
    # Test |B_t| = target - 1 (so |W'| = sum_{i<t}(rho-i) + min(d, rho-t) - 1)
    targ = 1 + sum(rho - i for i in range(t)) + min(d, rho - t)
    N = targ - 1
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{u}_{v}") if u != v else None for v in range(N)] for u in range(N)]
    phi = [model.NewIntVar(0, 0, "p0")] + [model.NewIntVar(1, t, f"p{v}") for v in range(1, N)]
    for v in range(1, N - 1):
        model.Add(phi[v] <= phi[v + 1])
    for x in range(N):
        for y in range(N):
            if x != y:
                model.Add(phi[y] <= phi[x] + 1).OnlyEnforceIf(adj[x][y])
    for y in range(1, N):
        ps = []
        for x in range(N):
            if x != y:
                p = model.NewBoolVar(f"par_{x}_{y}")
                model.AddImplication(p, adj[x][y])
                model.Add(phi[x] == phi[y] - 1).OnlyEnforceIf(p)
                ps.append(p)
        model.AddBoolOr(ps)
    for x in range(1, N):
        model.Add(adj[x][0] == 0)
    for x in range(N):
        deg_x = sum(adj[x][y] for y in range(N) if y != x)
        is_lt = model.NewBoolVar(f"lt_{x}")
        model.Add(phi[x] <= t - 1).OnlyEnforceIf(is_lt)
        model.Add(phi[x] >= t).OnlyEnforceIf(is_lt.Not())
        model.Add(deg_x >= rho - phi[x]).OnlyEnforceIf(is_lt)
        model.Add(deg_x >= d).OnlyEnforceIf(is_lt.Not())
    W = list(range(1, N))
    # Enforce QFree(q_free_enforce) on W
    if q_free_enforce >= 2:
        reach = [[[None] * q_free_enforce for _ in range(N)] for _ in range(N)]
        for u in W:
            for v in W:
                if u != v:
                    reach[u][v][1] = adj[u][v]
        for k in range(2, q_free_enforce):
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
                    model.AddBoolOr([adj[u][v].Not(), reach[v][u][q_free_enforce - 1].Not()])

    # Minimize total arcs to maximize gamma*_strict (fewer arcs => larger domination number!)
    total_arcs = sum(adj[u][v] for u in W for v in W if u != v)
    model.Minimize(total_arcs)

    best_g = 0.0
    best_g2 = 0.0
    found_gt_q = False
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 5.0
    solver.parameters.num_search_workers = 4
    for it in range(max_samples):
        st = solver.Solve(model)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            break
        A = np.zeros((N - 1, N - 1), dtype=float)
        used = []
        for i, u in enumerate(W):
            for j, v in enumerate(W):
                if u != v and solver.Value(adj[u][v]):
                    A[i, j] = 1.0
                    used.append(adj[u][v])
        g = strict_gamma_out(A)
        # Also compute 2-step power graph W'^(2) strict gamma*
        A2 = ((A + A @ A) > 0).astype(float)
        np.fill_diagonal(A2, 0.0)
        g2 = strict_gamma_out(A2)
        if g > best_g:
            best_g = g
            best_g2 = g2
        if g > q + 1e-6:
            found_gt_q = True
            break
        # Block exact edge set or at least 1 edge change
        model.AddBoolOr([e.Not() for e in used])
    return (q, rho, t, d, q_free_enforce, N, round(best_g, 4), round(best_g2, 4), found_gt_q)

print("\n=== PART 2: Can a QFree(q-1) (SL_0) Violator Achieve gamma*_strict(W') > q?! ===", flush=True)
for (q, rho, t, d, qf) in [
    (4, 4, 2, 1, 3),
    (4, 4, 3, 1, 3),
    (5, 5, 2, 1, 4),
    (5, 5, 3, 1, 4),
    (5, 5, 3, 2, 4),
    (6, 6, 3, 1, 5),
    (6, 6, 4, 1, 5),
]:
    r = test_gamma_sl0(q, rho, t, d, qf, max_samples=25)
    print(f"  q={r[0]} rho={r[1]} t={r[2]} d={r[3]} QFree({r[4]}) |B|={r[5]:2d}: max_gamma*={r[6]:6.4f} (need >{r[0]}), g2={r[7]:6.4f} | SURVIVES_CH={r[8]}", flush=True)


# ==============================================================================
# PART 3: CHECK (7,7) AND (10,10) WITH f(0)=q, f(1)>=2 ENABLED!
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

def eval_prof_with_f1_ge2(args):
    q, chunk = args
    T_full = q - 1
    m_rad = q // 2
    T_lip = 0
    for t in range(1, q):
        if 2 * t + 5 <= q and 16 * (q + 3) < (q + 5 - 2 * t) ** 2:
            T_lip = t
    T_lin_base = 4 if q >= 8 else 3
    worst_b = 10**9
    worst_f = None
    for f in chunk:
        LB = [[1] * (T_full + 1) for _ in range(T_full + 1)]
        for u in range(T_full + 1):
            for t in range(1, T_full - u + 1):
                best = LB[u][t - 1]
                # Rule 1a: f(u) <= q - 1, T <= 3
                eff3 = min(t, 3)
                best = max(best, 1 + sum(min(f[u + j], q - 1) for j in range(eff3)))
                # Rule 1b: f(u) == q and (eff3 <= 2 or f[u+1] >= 2)
                if f[u] == q and (eff3 <= 2 or f[u + 1] >= 2):
                    best = max(best, 1 + sum(f[u + j] for j in range(eff3)))
                # Rule 2: linear T <= 3 / 4
                eff_lin = min(t, T_lin_base)
                rho_lin = min(q, min(f[u + j] + j for j in range(eff_lin)))
                if rho_lin > 0:
                    best = max(best, 1 + sum(max(0, rho_lin - j) for j in range(eff_lin)))
                # Rule 3: 2*rho <= q + 2
                rho_half = min((q + 2) // 2, min(f[u + j] + j for j in range(t)))
                if rho_half > 0:
                    best = max(best, 1 + sum(max(0, rho_half - j) for j in range(t)))
                # Rule 4: 1-Lipschitz up to T_lip
                if T_lip >= 1:
                    eff_lip = min(t, T_lip)
                    cur = min(f[u + eff_lip - 1], q)
                    s_lip = cur
                    for j in range(eff_lip - 2, -1, -1):
                        cur = min(f[u + j], q, cur + 1)
                        s_lip += cur
                    best = max(best, 1 + s_lip)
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

print("\n=== PART 3: Multi-Exit Flat-Shell Closure with f(0)=q, f(1)>=2 ===", flush=True)
for (q, r) in [(7, 7), (10, 9), (10, 10)]:
    K = K_val(q, r)
    half = q - q // 2
    kmax = max(k for k in range(q) if K < k + 2 <= half)
    S0 = (Rbound(q, r) + 1) // 2
    profs = gen_profiles(q - 1, r, S0)
    chunks = [profs[i::8] for i in range(8)]
    with ProcessPoolExecutor() as ex:
        res = list(ex.map(eval_prof_with_f1_ge2, [(q, c) for c in chunks if c]))
    wb, wf = min(res, key=lambda x: x[0])
    need = kmax * r + 1
    st = "CLEARED 100%!!" if wb >= need else f"gap {need - wb}"
    print(f"  (q={q:2d}, r={r:2d}) {len(profs):6d} profs | worst={wb:2d} vs need>={need:2d} | {st:15s} | worst_f={wf}", flush=True)

print("=== DONE Lab 6 ===", flush=True)
