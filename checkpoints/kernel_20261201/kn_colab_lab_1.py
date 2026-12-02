import os, sys, time, math, random
from collections import deque
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from ortools.sat.python import cp_model

print(f"=== Colab Discovery Lab 1 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# PART B (FASTEST HIGH-IMPACT CHECK): Exact multi-exit flat-shell closure at q=7..12
# using ONLY T<=3 (all q) / T<=4 (q>=8) 1-Lipschitz + our verified 2-free booster!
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

def lip_minorant(f, T):
    # Largest non-increasing 1-Lipschitz minorant of f on 0..T-1
    if T == 0:
        return []
    gt = [0] * T
    gt[T - 1] = f[T - 1]
    for i in range(T - 2, -1, -1):
        gt[i] = min(f[i], gt[i + 1] + 1)
    return gt

def gen_profiles(length, max_val, min_sum):
    # Generate all non-increasing tuples of length `length` in [0..max_val] with sum >= min_sum
    res = []
    cur = [0] * length
    def rec(idx, hi, rem_sum):
        if idx == length:
            if rem_sum <= 0:
                res.append(tuple(cur))
            return
        left = length - idx
        # max possible sum from remaining positions is left * hi
        if left * hi < rem_sum:
            return
        # min value at cur[idx] to possibly reach rem_sum
        lo = max(0, (rem_sum + left - 1) // left)
        for v in range(hi, lo - 1, -1):
            cur[idx] = v
            rec(idx + 1, v, rem_sum - v)
    rec(0, max_val, min_sum)
    return res

def eval_profile_2free_exact(q, f, T_base, iters=5):
    # f has length q - 1 (f[0..q-2]).
    # Using ONLY:
    #  - 1-Lipschitz graded ball law up to T_base (3 for q<=7, 4 for q>=8)
    #  - 2*f(u) <= q + 2 => full 1-Lipschitz minorant works up to t = q - 1 - u?
    #    Careful! graded_linear_of_two_rho_le only holds when f drops by 1 each step (so hits 0 by q/2+1).
    #    For general 1-Lipschitz f, we ONLY assume the exact T <= T_base bound (plus linear ρ-t if 2*ρ<=q+2)!
    #  - Exact two_free_layered_lower_bound (verified in Lean!) iterated `iters` times.
    T_full = q - 1
    m = q // 2
    LB = [[1] * (T_full + 1) for _ in range(T_full + 1)]
    for u in range(T_full + 1):
        for t in range(1, T_full - u + 1):
            best = LB[u][t - 1]
            # Base bound 1: 1-Lipschitz minorant up to min(t, T_base)
            eff = min(t, T_base)
            if eff > 0:
                gt = lip_minorant(f[u : u + eff], eff)
                best = max(best, 1 + sum(gt))
            # Base bound 2: linear minorant rho - j with 2*rho <= q + 2 (verified graded_linear_of_two_rho_le!)
            # Largest rho <= (q + 2) // 2 such that rho - j <= f[u + j] for all j < t
            rho_max = min((q + 2) // 2, min(f[u + j] + j for j in range(t)))
            if rho_max > 0:
                lin_val = 1 + sum(max(0, rho_max - j) for j in range(t))
                best = max(best, lin_val)
            LB[u][t] = best

    for _ in range(iters):
        new_LB = [row[:] for row in LB]
        changed = False
        for u0 in range(T_full + 1):
            for t in range(1, T_full - u0 + 1):
                A = [LB[u0][k] for k in range(t + 1)]
                g = [LB[u0 + k][min(m, t - k)] for k in range(t + 1)]
                for k in range(1, t + 1):
                    if g[k] > g[k - 1]:
                        g[k] = g[k - 1]
                lhs2 = 2 * (A[t] * g[t] + sum(A[k] * (g[k] - g[k + 1]) for k in range(t)))
                N = math.isqrt(lhs2)
                while N * (N + 1) < lhs2:
                    N += 1
                if N > new_LB[u0][t]:
                    new_LB[u0][t] = N
                    changed = True
        LB = new_LB
        if not changed:
            break
    return LB[0][T_full]

print("\n=== PART B: Exact Multi-Exit Flat-Shell Closure Check at Small (q, r) ===", flush=True)
for (q, r) in [(7, 7), (9, 8), (9, 9), (10, 9), (10, 10), (11, 9), (11, 10), (11, 11), (12, 10), (12, 11), (12, 12)]:
    K = K_val(q, r)
    half = q - q // 2
    ks = [k for k in range(q) if K < k + 2 <= half]
    if not ks:
        continue
    kmax = max(ks)
    T_base = 4 if q >= 8 else 3
    # Check p = 0 (binding case) AND all p in 0..r-1!
    S0 = (Rbound(q, r) + 1) // 2
    profs = gen_profiles(q - 1, r, S0)
    worst_b = 10**9
    worst_p = None
    for f in profs:
        b = eval_profile_2free_exact(q, f, T_base, iters=6)
        if b < worst_b:
            worst_b = b
            worst_p = f
    # Also check with T_base = 4 even at q=7? No, keep honest T_base=3 at q=7
    need = kmax * r + 1
    status = "CLEARED ALL MULTI-EXIT!!" if worst_b >= need else f"gap {need - worst_b}"
    print(f"(q={q:2d}, r={r:2d}) ks={ks} #profs={len(profs):5d} | worst_LB={worst_b:3d} vs need>={need:3d} | {status} | worst_f={worst_p}", flush=True)


# ==============================================================================
# PART A: Adversarial SA & Pivot-Contraction Test on Psi(W) = sum 1/d^+(x)
# ==============================================================================
def bfs_dist(adj, start):
    dist = {start: 0}
    q = deque([start])
    while q:
        u = q.popleft()
        du = dist[u]
        for w in adj[u]:
            if w not in dist:
                dist[w] = du + 1
                q.append(w)
    return dist

def reverse_adj(adj):
    radj = {u: set() for u in adj}
    for u, ns in adj.items():
        for w in ns:
            radj[w].add(u)
    return radj

def girth(adj):
    best = 10**9
    for s in adj:
        dist = {s: 0}
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if du + 1 >= best:
                continue
            for w in adj[u]:
                if w == s:
                    if du + 1 < best:
                        best = du + 1
                elif w not in dist:
                    dist[w] = du + 1
                    q.append(w)
    return best

def psi_val(adj, alpha=0.0):
    return sum(1.0 / (len(adj[u]) + alpha) for u in adj)

def make_psi_minimal(adj):
    # Greedily delete vertices that strictly decrease (or don't increase) Psi without creating sinks!
    adj = {u: set(ns) for u, ns in adj.items()}
    while True:
        radj = reverse_adj(adj)
        p0 = psi_val(adj)
        deleted = False
        for v in list(adj.keys()):
            # Check if deleting v creates a sink
            if any(len(adj[u]) == 1 for u in radj[v]):
                continue
            # Compute change in Psi
            gain = 1.0 / len(adj[v])
            loss = sum(1.0 / (len(adj[u]) - 1) - 1.0 / len(adj[u]) for u in radj[v])
            if gain >= loss - 1e-12:
                # delete v
                del adj[v]
                for u in radj[v]:
                    adj[u].remove(v)
                deleted = True
                break
        if not deleted:
            break
    return adj

def pivot_contract(adj, radj, v, k):
    in_dist = bfs_dist(radj, v)
    Ak = {u for u, d in in_dist.items() if d <= k}
    B = adj[v]
    if Ak & B:
        return None
    U = set(adj.keys()) - Ak
    if not U:
        return {}
    new_adj = {}
    for x in U:
        ns = adj[x]
        if ns & Ak:
            new_adj[x] = (ns & U) | (B - {x})
        else:
            new_adj[x] = ns & U
    if any(len(ns) == 0 for ns in new_adj.values()):
        return None
    return new_adj

def eval_pivot_zoo_worker(args):
    seed, q, n = args
    rng = random.Random(seed)
    # Generate random skewed maximal q-free digraph
    adj = {u: set() for u in range(n)}
    for i in range(q + 1):
        adj[i].add((i + 1) % (q + 1))
    for u in range(q + 1, n):
        adj[u].add(rng.randrange(q + 1))
    # Give vertices random priority weights to bias skewed degrees
    prio = [rng.random() ** 3 for _ in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    pairs.sort(key=lambda uv: -(prio[uv[0]] + 0.3 * rng.random()))
    for u, v in pairs:
        if v in adj[u]:
            continue
        d = bfs_dist(adj, v)
        if d.get(u, 10**9) >= q:
            adj[u].add(v)
    # Reduce to Psi-minimal
    adj = make_psi_minimal(adj)
    if not adj:
        return None
    g = girth(adj)
    if g <= q:
        return None
    p0 = psi_val(adj)
    radj = reverse_adj(adj)
    max_d = max(len(adj[u]) for u in adj)
    max_vs = [u for u in adj if len(adj[u]) == max_d]
    best_all = -1e9
    best_maxd = -1e9
    best_k1_maxd = -1e9
    for v in adj:
        in_dist = bfs_dist(radj, v)
        max_k = min(g - 2, max(in_dist.values()))
        for k in range(1, max_k + 1):
            na = pivot_contract(adj, radj, v, k)
            if na is None or len(na) == 0:
                continue
            ratio = (p0 - psi_val(na)) / (k + 1)
            if ratio > best_all:
                best_all = ratio
            if v in max_vs:
                if ratio > best_maxd:
                    best_maxd = ratio
                if k == 1 and ratio > best_k1_maxd:
                    best_k1_maxd = ratio
    return (p0 / q, best_all, best_maxd, len(adj), g, max_d, min(len(adj[u]) for u in adj))

print("\n=== PART A: 400 Skewed Psi-Minimal q-Free Digraphs (Multi-Core Pivot Test) ===", flush=True)
tasks = [(s, q, n) for q in [5, 7, 9] for n in [3 * q + 5, 5 * q] for s in range(65)]
t0 = time.time()
with ProcessPoolExecutor() as ex:
    outs = [r for r in ex.map(eval_pivot_zoo_worker, tasks) if r is not None]
print(f"Evaluated {len(outs)} Psi-minimal graphs in {time.time()-t0:.1f}s", flush=True)
min_psi_q = min(outs, key=lambda x: x[0])
min_all_r = min(outs, key=lambda x: x[1])
min_maxd_r = min(outs, key=lambda x: x[2])
print(f"  min(Psi / q)             = {min_psi_q[0]:.4f}  (n={min_psi_q[3]}, g={min_psi_q[4]}, d in [{min_psi_q[6]},{min_psi_q[5]}])", flush=True)
print(f"  min(best_all gain/(k+1)) = {min_all_r[1]:.4f}  (n={min_all_r[3]}, g={min_all_r[4]}, d in [{min_all_r[6]},{min_all_r[5]}])", flush=True)
print(f"  min(MAXD gain/(k+1))     = {min_maxd_r[2]:.4f}  (n={min_maxd_r[3]}, g={min_maxd_r[4]}, d in [{min_maxd_r[6]},{min_maxd_r[5]}])", flush=True)


# ==============================================================================
# PART C: Exact CP-SAT Ablation of (SL_0) at (q=5, rho=5, t=3, d=1, n=13)
# Drop constraints one by one to see the EXACT minimal obstruction!
# ==============================================================================
def solve_sl0_ablation(args):
    label, q_cyc, rho, t, d, n, drop_deg_layers, allow_back_to_0, free_sizes = args
    # Fixed or free layer sizes for L_1, L_2, L_3 summing to n-1
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{u}_{v}") if u != v else None for v in range(n)] for u in range(n)]
    lay = [model.NewIntVar(0, 0, "l_0")] + [model.NewIntVar(1, t, f"l_{u}") for u in range(1, n)]
    for u in range(1, n - 1):
        model.Add(lay[u] <= lay[u + 1])
    isL = [[model.NewBoolVar(f"isL_{u}_{i}") for i in range(t + 1)] for u in range(n)]
    for u in range(n):
        model.Add(sum(isL[u]) == 1)
        model.Add(sum(i * isL[u][i] for i in range(t + 1)) == lay[u])
    # Forward jump <= 1
    for u in range(n):
        for v in range(n):
            if u != v:
                model.Add(lay[v] <= lay[u] + 1).OnlyEnforceIf(adj[u][v])
                if not allow_back_to_0 and v == 0:
                    model.Add(adj[u][0] == 0)
    # BFS parent
    for u in range(1, n):
        for i in range(1, t + 1):
            preds = []
            for v in range(n):
                if v != u:
                    p = model.NewBoolVar(f"p_{v}_{u}_{i}")
                    model.AddBoolAnd([isL[v][i - 1], adj[v][u]]).OnlyEnforceIf(p)
                    model.AddBoolOr([isL[v][i - 1].Not(), adj[v][u].Not()]).OnlyEnforceIf(p.Not())
                    preds.append(p)
            model.AddBoolOr(preds).OnlyEnforceIf(isL[u][i])
    # Out-degrees
    for u in range(n):
        out_u = sum(adj[u][v] for v in range(n) if v != u)
        for i in range(t):
            req = rho - i - drop_deg_layers.get(i, 0)
            if req > 0:
                model.Add(out_u >= req).OnlyEnforceIf(isL[u][i])
        model.Add(out_u >= d).OnlyEnforceIf(isL[u][t])
    # QFree(q_cyc)
    reach = [[[None] * q_cyc for _ in range(n)] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                reach[u][v][1] = adj[u][v]
    for k in range(2, q_cyc):
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                r = model.NewBoolVar(f"r_{u}_{v}_{k}")
                reach[u][v][k] = r
                model.AddImplication(reach[u][v][k - 1], r)
                for w in range(n):
                    if w != u and w != v:
                        model.AddBoolOr([adj[u][w].Not(), reach[w][v][k - 1].Not(), r])
    for u in range(n):
        for v in range(n):
            if u != v:
                model.AddBoolOr([adj[u][v].Not(), reach[v][u][q_cyc - 1].Not()])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 25.0
    solver.parameters.num_search_workers = 1
    st = solver.Solve(model)
    sname = solver.StatusName(st)
    extra = ""
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lays = [solver.Value(lay[u]) for u in range(n)]
        cnts = [lays.count(i) for i in range(t + 1)]
        degs = [sum(solver.Value(adj[u][v]) for v in range(n) if v != u) for u in range(n)]
        # Compute Psi(W') on W' = 1..n-1
        psi_wp = sum(1.0 / sum(solver.Value(adj[u][v]) for v in range(1, n) if v != u) for u in range(1, n))
        extra = f"layers={cnts} Psi(W')={psi_wp:.3f}"
    return (label, sname, round(solver.WallTime(), 2), extra)

print("\n=== PART C: Parallel CP-SAT Ablation of (SL_0) at (q=5, rho=5, t=3, d=1, n=13) ===", flush=True)
abl_tasks = [
    ("BASE (q=5,n=13)",        5, 5, 3, 1, 13, {}, False, True),
    ("n=14 (tight)",           5, 5, 3, 1, 14, {}, False, True),
    ("drop QFree 5->4",        4, 5, 3, 1, 13, {}, False, True),
    ("drop QFree 5->3",        3, 5, 3, 1, 13, {}, False, True),
    ("drop L0 deg -1",         5, 5, 3, 1, 13, {0: 1}, False, True),
    ("drop L1 deg -1",         5, 5, 3, 1, 13, {1: 1}, False, True),
    ("drop L2 deg -1",         5, 5, 3, 1, 13, {2: 1}, False, True),
    ("drop L3 d=0",            5, 5, 3, 0, 13, {}, False, True),
]
with ProcessPoolExecutor() as ex:
    for res in ex.map(solve_sl0_ablation, abl_tasks):
        print(f"  {res[0]:20s} -> {res[1]:10s} ({res[2]:5.2f}s) {res[3]}", flush=True)
print("=== DONE Lab 1 ===", flush=True)
