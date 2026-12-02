import os, time, math
from concurrent.futures import ProcessPoolExecutor
from ortools.sat.python import cp_model

print(f"=== Colab Discovery Lab 5 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# PART 1: POTENTIAL-SHIFTED 2-FREE BALLS B^{w}_q(x)!!
# For ANY q-free digraph W = ball_H(a, T) with BFS layer phi(x) = dist_H(a, x):
#   Define integer edge weight w_a(u -> v) = D_den + N_num * (phi(u) - phi(v))
#   For alpha = N_num / D_den in [0, 1]:
#     Since phi(v) <= phi(u) + 1, w_a(u -> v) >= D_den - N_num >= 0!
#     For ANY x != y in W:
#       d_w(x, y) + d_w(y, x) = D_den * (dist_W(x, y) + dist_W(y, x)) >= D_den * (q + 1)!
#     Therefore B^w(x) = { y in W | 2 * d_w(x, y) <= D_den * q } is STRICTLY 2-FREE:
#       2 * sum_{x in W} |B^w(x)| <= |W| * (|W| + 1)!!
#   At alpha = 1/2 (D_den = 2, N_num = 1):
#     w(u -> v) = 2 + phi(u) - phi(v) >= 1, budget <= q!
#     EVERY forward path of length <= q - 1 has w-length = j - i <= q - 1 < q!
#     So on Core(q, q, q-1), B^w_q(x) = FULL reachable set => EXACT 0.500000 q^2!!
#
# TEST 1A (CP-SAT): For q = 4, 5, 6, on ALL q-free linear-graded digraphs W = B_{q-1}(a)
#   of size N = 1 + q*(q-1)/2 (and also testing whether ANY graph has smaller B^w_q(x)):
#   (i) Does POINTWISE |B^w_q(x)| >= 1 + sum_{j=i}^{q-1} (q - j) hold for alpha = 1/2?
#       Wait: at x in L_i, target remaining sum is tri(q - i) = 1 + (q-i)*(q-i+1)/2?
#       No! For T = q - 1, outdeg at L_t is q - t for t < q - 1, so from x in L_i (i <= q - 1),
#       remaining sum in Core(q, q, q-1) is 1 + sum_{j=i}^{q-2} (q - j) = 1 + (q-i)*(q-i+1)/2 - 1?
#       Let's check exact values for q = 4 (T = 3):
#         L_0={a}: deg>=4 -> |L_1|>=4 (actually B_3 has 1 + 4 + 3 + 2 = 10 vertices!)
#         In Core(4,4,3): |L_0|=1, |L_1|=4, |L_2|=3, |L_3|=2.
#         From x in L_0: reaches 1+4+3+2 = 10.
#         From x in L_1: reaches 1+3+2 = 6.
#         From x in L_2: reaches 1+2 = 3.
#         From x in L_3: reaches 1.
#         Check 2 * sum |R(x)| = 2 * (1*10 + 4*6 + 3*3 + 2*1) = 2 * 45 = 90 <= 10*11 = 110!
#         Wait: why 90 < 110? Because vertices IN THE SAME LAYER don't reach each other in Core!
#         Wait: in Core(q, q, q-1), |L_i| = q + 1 - i (for i >= 1), so sum_{i=1}^{q-1} |L_i|^2 = O(q^3) << O(q^4)!
#         Asymptotically 2 * sum |R(x)| / N^2 = 1 - O(1/q) -> 1.000000!!
#   (ii) Test via CP-SAT at q = 4, 5, 6:
#        - Can ANY q-free linear-graded W = B_{q-1}(a) have |B^w_q(x)| < Core_reach(i) at alpha = 1/2, 1/3, 2/3, 1?
#        - Can ANY q-free linear-graded W = B_{q-1}(a) of size N = 1 + sum_{i<q-1}(q-i) have
#          sum_{x in W} |B^w_q(x)| < Core_sum(q)?
#        - What is the EXACT MINIMUM of sum_{x in W} |B^w_q(x)| over ALL valid W of size N?
# ==============================================================================

def core_reach(q, i):
    # In Core(q, q, q-1) where deg(L_t) >= q - t for t < q - 1:
    # |L_0|=1, |L_t| = q - (t - 1) for t = 1..q-1.
    # From x in L_i: {x} union L_{i+1} union ... union L_{q-1}
    return 1 + sum(q - t for t in range(i, q - 1))

def core_sum(q):
    # L_0 has 1 vertex, L_t (1 <= t <= q-1) has q - (t - 1) vertices
    s = core_reach(q, 0)
    for t in range(1, q):
        s += (q - (t - 1)) * core_reach(q, t)
    return s

def check_pointwise_bw(q, alpha_num, alpha_den, target_layer, N_test, time_limit=20.0):
    # Search for a q-free digraph on N_test vertices with root 0,
    # phi(v) = dist(0, v) <= q - 1, outdeg(v) >= q - phi(v) for phi(v) < q - 1,
    # such that vertex u (with phi(u) = target_layer) has |B^w(u)| < core_reach(q, target_layer)!
    # Here w(x -> y) = alpha_den + alpha_num * (phi(x) - phi(y)), budget: 2 * d_w(u, y) <= alpha_den * q
    # i.e. 2 * alpha_den * dist(u, y) + 2 * alpha_num * (phi(u) - phi(y)) <= alpha_den * q.
    T = q - 1
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{x}_{y}") if x != y else None for y in range(N_test)] for x in range(N_test)]
    # Exact BFS layers phi[v] in 0..T, phi[0] = 0, phi[v] >= 1 for v >= 1
    phi = [model.NewIntVar(0, 0, "phi_0")] + [model.NewIntVar(1, T, f"phi_{v}") for v in range(1, N_test)]
    # Symmetry break: phi[1] <= phi[2] <= ... <= phi[N-1]
    for v in range(1, N_test - 1):
        model.Add(phi[v] <= phi[v + 1])
    # Exact BFS condition:
    # (1) if adj[x][y] then phi[y] <= phi[x] + 1
    for x in range(N_test):
        for y in range(N_test):
            if x != y:
                model.Add(phi[y] <= phi[x] + 1).OnlyEnforceIf(adj[x][y])
    # (2) for every y >= 1, exists x with adj[x][y] and phi[x] == phi[y] - 1
    for y in range(1, N_test):
        parents = []
        for x in range(N_test):
            if x != y:
                p = model.NewBoolVar(f"par_{x}_{y}")
                model.AddImplication(p, adj[x][y])
                model.Add(phi[x] == phi[y] - 1).OnlyEnforceIf(p)
                parents.append(p)
        model.AddBoolOr(parents)
    # No back-arcs to 0 (automatic from QFree(q) since phi <= q-1, enforce explicitly to help solver)
    for x in range(1, N_test):
        model.Add(adj[x][0] == 0)
    # Graded degree condition: if phi[x] < T, outdeg(x) >= q - phi[x]
    for x in range(N_test):
        deg_x = sum(adj[x][y] for y in range(N_test) if y != x)
        is_lt_T = model.NewBoolVar(f"ltT_{x}")
        model.Add(phi[x] <= T - 1).OnlyEnforceIf(is_lt_T)
        model.Add(phi[x] >= T).OnlyEnforceIf(is_lt_T.Not())
        model.Add(deg_x >= q - phi[x]).OnlyEnforceIf(is_lt_T)
    # QFree(q) on 1..N-1 (since 0 has indeg 0)
    W = list(range(1, N_test))
    reach = [[[None] * q for _ in range(N_test)] for _ in range(N_test)]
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

    # Pick vertex u0 = N_test - 1? Better: pick u0 = 1..N-1 with phi[u0] == target_layer.
    # Fix u0 = 1? No, phi is sorted! So let u0 be ANY vertex (e.g. via boolean selector, or fix u0 = 1 and relax sorting on u0).
    # Actually simplest: pick u0 = N_test - 1 and relax sorting for N_test - 1! Wait: we already sorted 1..N-1.
    # Just relax sorting on u0: let's NOT add sorting to vertex 1, set phi[1] == target_layer, and sort 2..N-1!
    # Wait: we already added sorting above; let's instead create a fresh model? No, just pick u0 via boolean is_u0[x]!
    # Better: compute exact dist_u(y) from a single fixed vertex u0 = 1 (we don't even need sorting on 1; just redo sorting cleanly!).
    return None

def solve_pointwise_bw(args):
    q, alpha_num, alpha_den, target_layer, N_test, time_limit = args
    T = q - 1
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{x}_{y}") if x != y else None for y in range(N_test)] for x in range(N_test)]
    phi = [model.NewIntVar(0, 0, "phi_0")] + [model.NewIntVar(1, T, f"phi_{v}") for v in range(1, N_test)]
    # Fix u0 = 1 at phi[1] = target_layer; sort phi[2..N-1]
    model.Add(phi[1] == target_layer)
    for v in range(2, N_test - 1):
        model.Add(phi[v] <= phi[v + 1])
    for x in range(N_test):
        for y in range(N_test):
            if x != y:
                model.Add(phi[y] <= phi[x] + 1).OnlyEnforceIf(adj[x][y])
    for y in range(1, N_test):
        parents = []
        for x in range(N_test):
            if x != y:
                p = model.NewBoolVar(f"p_{x}_{y}")
                model.AddImplication(p, adj[x][y])
                model.Add(phi[x] == phi[y] - 1).OnlyEnforceIf(p)
                parents.append(p)
        model.AddBoolOr(parents)
    for x in range(1, N_test):
        model.Add(adj[x][0] == 0)
    for x in range(N_test):
        deg_x = sum(adj[x][y] for y in range(N_test) if y != x)
        is_lt_T = model.NewBoolVar(f"ltT_{x}")
        model.Add(phi[x] <= T - 1).OnlyEnforceIf(is_lt_T)
        model.Add(phi[x] >= T).OnlyEnforceIf(is_lt_T.Not())
        model.Add(deg_x >= q - phi[x]).OnlyEnforceIf(is_lt_T)
    W = list(range(1, N_test))
    reach = [[[None] * q for _ in range(N_test)] for _ in range(N_test)]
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

    # Exact shortest distance dist1[y] from u0 = 1 in W (capped at q):
    # Actually we only need to know if y in B^w(1), i.e., exists k <= q - 1 such that
    # reach[1][y][k] AND 2 * alpha_den * k + 2 * alpha_num * (target_layer - phi[y]) <= alpha_den * q!
    # Wait: for y == 1, always in B^w(1). For y == 0, never reachable from 1.
    in_bw = []
    for y in range(2, N_test):
        b = model.NewBoolVar(f"inbw_{y}")
        in_bw.append(b)
        # If reach[1][y][k] and budget holds, then b == 1!
        for k in range(1, q):
            ok_budget = model.NewBoolVar(f"ok_{y}_{k}")
            lhs = 2 * alpha_den * k + 2 * alpha_num * (target_layer - phi[y])
            rhs = alpha_den * q
            model.Add(lhs <= rhs).OnlyEnforceIf(ok_budget)
            model.Add(lhs >= rhs + 1).OnlyEnforceIf(ok_budget.Not())
            model.AddBoolOr([reach[1][y][k].Not(), ok_budget.Not(), b])
    targ = core_reach(q, target_layer)
    # Look for VIOLATION: 1 + sum(in_bw) <= targ - 1
    model.Add(1 + sum(in_bw) <= targ - 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 1
    st = solver.Solve(model)
    info = ""
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sz = 1 + sum(solver.Value(b) for b in in_bw)
        phis = [solver.Value(phi[v]) for v in range(N_test)]
        out1 = [y for y in range(N_test) if y != 1 and solver.Value(adj[1][y])]
        info = f"VIOLATION |B^w(u)|={sz} < {targ} | phi(u)={target_layer}, out(u) layers={[phis[y] for y in out1]}"
    return (q, f"{alpha_num}/{alpha_den}", target_layer, N_test, solver.StatusName(st), round(solver.WallTime(), 2), info)

print("\n=== PART 1A: Pointwise |B^{w_alpha}(x)| >= core_reach(q, i) Test (q=4, 5) ===", flush=True)
tasks1a = []
for q in [4, 5]:
    N_core = 1 + sum(q - t for t in range(q - 1))
    for (an, ad) in [(1, 2), (2, 3), (1, 1)]:
        for i in range(1, q - 1):
            tasks1a.append((q, an, ad, i, N_core, 15.0))
with ProcessPoolExecutor() as ex:
    for r in ex.map(solve_pointwise_bw, tasks1a):
        print(f"  q={r[0]} alpha={r[1]} L_{r[2]} N={r[3]}: {r[4]:10s} ({r[5]:4.2f}s) {r[6]}", flush=True)


# ==============================================================================
# PART 1B: SUMMED 2 * sum_{x in W} |B^{w_alpha}(x)| ON ALL q-FREE GRADED GRAPHS!
# Test at q = 4 (N=10), q = 5 (N=15):
# What is the MINIMUM of sum_{x in W} |B^{w_alpha}(x)| over ALL q-free linear-graded
# W = B_{q-1}(a) of size N_core, compared to Core_sum(q) and N_core*(N_core+1)/2?!
# ==============================================================================
def solve_min_sum_bw(args):
    q, alpha_num, alpha_den, N_test, time_limit = args
    T = q - 1
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{x}_{y}") if x != y else None for y in range(N_test)] for x in range(N_test)]
    phi = [model.NewIntVar(0, 0, "phi_0")] + [model.NewIntVar(1, T, f"phi_{v}") for v in range(1, N_test)]
    for v in range(1, N_test - 1):
        model.Add(phi[v] <= phi[v + 1])
    for x in range(N_test):
        for y in range(N_test):
            if x != y:
                model.Add(phi[y] <= phi[x] + 1).OnlyEnforceIf(adj[x][y])
    for y in range(1, N_test):
        parents = []
        for x in range(N_test):
            if x != y:
                p = model.NewBoolVar(f"p_{x}_{y}")
                model.AddImplication(p, adj[x][y])
                model.Add(phi[x] == phi[y] - 1).OnlyEnforceIf(p)
                parents.append(p)
        model.AddBoolOr(parents)
    for x in range(1, N_test):
        model.Add(adj[x][0] == 0)
    for x in range(N_test):
        deg_x = sum(adj[x][y] for y in range(N_test) if y != x)
        is_lt_T = model.NewBoolVar(f"ltT_{x}")
        model.Add(phi[x] <= T - 1).OnlyEnforceIf(is_lt_T)
        model.Add(phi[x] >= T).OnlyEnforceIf(is_lt_T.Not())
        model.Add(deg_x >= q - phi[x]).OnlyEnforceIf(is_lt_T)
    W = list(range(1, N_test))
    reach = [[[None] * q for _ in range(N_test)] for _ in range(N_test)]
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

    # Count pairs (x, y) with y in B^w(x):
    # For x = 0: dist(0, y) = phi(y), so 2*ad*phi(y) + 2*an*(0 - phi(y)) = 2*(ad - an)*phi(y) <= ad * q.
    # For x >= 1, y >= 1, x != y: exists k <= q-1 with reach[x][y][k] and 2*ad*k + 2*an*(phi[x] - phi[y]) <= ad*q.
    pair_vars = []
    for y in range(1, N_test):
        b = model.NewBoolVar(f"bw_0_{y}")
        pair_vars.append(b)
        lhs = 2 * (alpha_den - alpha_num) * phi[y]
        model.Add(lhs <= alpha_den * q).OnlyEnforceIf(b)
        model.Add(lhs >= alpha_den * q + 1).OnlyEnforceIf(b.Not())
    for x in W:
        for y in W:
            if x == y:
                continue
            b = model.NewBoolVar(f"bw_{x}_{y}")
            pair_vars.append(b)
            for k in range(1, q):
                ok = model.NewBoolVar(f"ok_{x}_{y}_{k}")
                lhs = 2 * alpha_den * k + 2 * alpha_num * (phi[x] - phi[y])
                model.Add(lhs <= alpha_den * q).OnlyEnforceIf(ok)
                model.Add(lhs >= alpha_den * q + 1).OnlyEnforceIf(ok.Not())
                model.AddBoolOr([reach[x][y][k].Not(), ok.Not(), b])
    total_bw = N_test + sum(pair_vars)
    model.Minimize(total_bw)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 1
    st = solver.Solve(model)
    val = int(solver.ObjectiveValue()) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else -1
    lb = int(math.ceil(solver.BestObjectiveBound())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.UNKNOWN) else -1
    phis = [solver.Value(phi[v]) for v in range(N_test)] if val >= 0 else []
    # Check if cyclic
    cyc = False
    if val >= 0:
        for x in W:
            for y in W:
                if x != y and solver.Value(adj[x][y]) and phis[y] <= phis[x]:
                    cyc = True
    return (q, f"{alpha_num}/{alpha_den}", N_test, solver.StatusName(st), val, lb, core_sum(q), N_test*(N_test+1)//2, cyc, round(solver.WallTime(), 2))

print("\n=== PART 1B: Minimum Possible sum_{x in W} |B^{w_alpha}(x)| (q=4, N=10 & q=5, N=15) ===", flush=True)
tasks1b = []
for q, N_core, tl in [(4, 10, 20.0), (5, 15, 25.0)]:
    for (an, ad) in [(0, 1), (1, 2), (2, 3), (1, 1)]:
        tasks1b.append((q, an, ad, N_core, tl))
with ProcessPoolExecutor() as ex:
    for r in ex.map(solve_min_sum_bw, tasks1b):
        print(f"  q={r[0]} alpha={r[1]:3s} N={r[2]:2d}: {r[3]:8s} min_sum={r[4]:3d} (LB={r[5]:3d}) | Core_sum={r[6]:3d} | N(N+1)/2={r[7]:3d} | back_arc={r[8]} ({r[9]:.1f}s)", flush=True)


# ==============================================================================
# PART 2: STRICTLY SOUND Multi-Exit Flat-Shell Closure Sweep (q=7..12)!!
# Uses ONLY strictly proved / Lean-sound rules (NO false non-Lipschitz f=(q,1,1)!):
#   - graded_noninc_T_le_3_lt_q: ANY non-increasing f with f(0) <= q - 1, T <= 3
#   - graded_linear_T_le_3: linear f(i) = rho - i with rho <= q, T <= 3
#   - graded_lipschitz_of_T_le_half_q_sub_sqrt: 1-Lipschitz non-increasing f up to T_lip
#   - graded_linear_of_two_rho_le: linear f with 2*rho <= q + 2, ALL T
#   - two_free_cut_lower_bound: exact integer cut-inequality bootstrap!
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

def eval_prof_strictly_sound(args):
    q, chunk = args
    T_full = q - 1
    m_rad = q // 2
    # Max T for graded_lipschitz_of_T_le_half_q_sub_sqrt
    T_lip = 0
    for t in range(1, q):
        if 2 * t + 5 <= q and 16 * (q + 3) < (q + 5 - 2 * t) ** 2:
            T_lip = t
    # Max T for graded_linear_T_le_4_of_q_ge_8
    T_lin_base = 4 if q >= 8 else 3
    worst_b = 10**9
    worst_f = None
    for f in chunk:
        LB = [[1] * (T_full + 1) for _ in range(T_full + 1)]
        for u in range(T_full + 1):
            for t in range(1, T_full - u + 1):
                best = LB[u][t - 1]
                # Rule 1 (PROVED, 30 lines): non-increasing T <= 3 with f_capped(j) = min(f[u+j], q - 1)
                eff3 = min(t, 3)
                best = max(best, 1 + sum(min(f[u + j], q - 1) for j in range(eff3)))
                # Rule 2 (PROVED): graded_linear_T_le_3 (and T_le_4 for q >= 8) with rho <= q
                eff_lin = min(t, T_lin_base)
                rho_lin = min(q, min(f[u + j] + j for j in range(eff_lin)))
                if rho_lin > 0:
                    best = max(best, 1 + sum(max(0, rho_lin - j) for j in range(eff_lin)))
                # Rule 3 (PROVED): graded_linear_of_two_rho_le (2*rho <= q + 2), ALL t
                rho_half = min((q + 2) // 2, min(f[u + j] + j for j in range(t)))
                if rho_half > 0:
                    best = max(best, 1 + sum(max(0, rho_half - j) for j in range(t)))
                # Rule 4 (PROVED): graded_lipschitz_of_T_le_half_q_sub_sqrt up to T_lip
                if T_lip >= 1:
                    eff_lip = min(t, T_lip)
                    # Best 1-Lipschitz minorant of f[u : u + eff_lip]
                    cur = min(f[u + eff_lip - 1], q)
                    s_lip = cur
                    for j in range(eff_lip - 2, -1, -1):
                        cur = min(f[u + j], q, cur + 1)
                        s_lip += cur
                    best = max(best, 1 + s_lip)
                # Rule 5 (PROVED): T <= 2 ALWAYS holds for ANY non-increasing f with f(0) <= q!
                eff2 = min(t, 2)
                best = max(best, 1 + sum(min(f[u + j], q) for j in range(eff2)))
                LB[u][t] = best
        # Rule 6 (PROVED / Section 13): Exact integer two_free_cut_lower_bound bootstrap!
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

print("\n=== PART 2: STRICTLY SOUND Multi-Exit Flat-Shell Closure (NO false f=(q,1,1)!) ===", flush=True)
for (q, r) in [(7, 7), (9, 8), (9, 9), (10, 9), (10, 10), (11, 9), (11, 10), (12, 10), (12, 11)]:
    K = K_val(q, r)
    half = q - q // 2
    ks = [k for k in range(q) if K < k + 2 <= half]
    if not ks:
        continue
    kmax = max(ks)
    S0 = (Rbound(q, r) + 1) // 2
    t0 = time.time()
    profs = gen_profiles(q - 1, r, S0)
    if len(profs) > 120000:
        print(f"  (q={q:2d}, r={r:2d}) {len(profs)} profiles (skipping exhaustive, >120k)", flush=True)
        continue
    chunks = [profs[i::8] for i in range(8)]
    with ProcessPoolExecutor() as ex:
        res = list(ex.map(eval_prof_strictly_sound, [(q, c) for c in chunks if c]))
    wb, wf = min(res, key=lambda x: x[0])
    need = kmax * r + 1
    st = "CLEARED 100% SOUND!!" if wb >= need else f"gap {need - wb}"
    print(f"  (q={q:2d}, r={r:2d}) {len(profs):6d} profs ({time.time()-t0:4.1f}s) | worst={wb:2d} vs need>={need:2d} | {st:20s} | worst_f={wf}", flush=True)

print("=== DONE Lab 5 ===", flush=True)
