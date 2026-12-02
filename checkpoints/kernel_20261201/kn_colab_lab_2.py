import os, sys, time, math, random
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from ortools.sat.python import cp_model

print(f"=== Colab Discovery Lab 2 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# PART 1: 400 Skewed Psi-Minimal q-Free Digraphs + Pivot Contraction Rules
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
    adj = {u: set(ns) for u, ns in adj.items()}
    while True:
        radj = reverse_adj(adj)
        deleted = False
        for v in list(adj.keys()):
            if any(len(adj[u]) == 1 for u in radj[v]):
                continue
            gain = 1.0 / len(adj[v])
            loss = sum(1.0 / (len(adj[u]) - 1) - 1.0 / len(adj[u]) for u in radj[v])
            if gain >= loss - 1e-12:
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
    adj = {u: set() for u in range(n)}
    for i in range(q + 1):
        adj[i].add((i + 1) % (q + 1))
    for u in range(q + 1, n):
        adj[u].add(rng.randrange(q + 1))
    prio = [rng.random() ** 3 for _ in range(n)]
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    pairs.sort(key=lambda uv: -(prio[uv[0]] + 0.3 * rng.random()))
    for u, v in pairs:
        if v in adj[u]:
            continue
        d = bfs_dist(adj, v)
        if d.get(u, 10**9) >= q:
            adj[u].add(v)
    adj = make_psi_minimal(adj)
    if not adj:
        return None
    g = girth(adj)
    if g <= q:
        return None
    p0 = psi_val(adj)
    p05 = psi_val(adj, 0.5)
    radj = reverse_adj(adj)
    max_d = max(len(adj[u]) for u in adj)
    max_vs = [u for u in adj if len(adj[u]) == max_d]
    best_all = -1e9
    best_maxd = -1e9
    best_maxd_gmd = -1e9
    for v in adj:
        in_dist = bfs_dist(radj, v)
        max_k = min(g - 2, max(in_dist.values()))
        for k in range(1, max_k + 1):
            na = pivot_contract(adj, radj, v, k)
            if na is None or len(na) == 0:
                continue
            gain = p0 - psi_val(na)
            ratio = gain / (k + 1)
            if ratio > best_all:
                best_all = ratio
            if v in max_vs:
                if ratio > best_maxd:
                    best_maxd = ratio
                if gain - (k + 1) > best_maxd_gmd:
                    best_maxd_gmd = gain - (k + 1)
    # Also compute sum_x 1 / (d1 + d2/2 + 1)
    b2_pot = 0.0
    for u in adj:
        b2 = set(adj[u])
        for w in adj[u]:
            b2.update(adj[w])
        b2.discard(u)
        b2_pot += 1.0 / (len(b2) + 1)
    return (p0 / q, p05 / q, b2_pot / (q / 2.0), best_all, best_maxd, best_maxd_gmd, len(adj), g, max_d, min(len(adj[u]) for u in adj))

print("\n=== PART 1: 360 Skewed Psi-Minimal q-Free Digraphs (Multi-Core) ===", flush=True)
tasks = [(s, q, n) for q in [5, 7, 9] for n in [3 * q + 5, 5 * q] for s in range(60)]
t0 = time.time()
with ProcessPoolExecutor() as ex:
    outs = [r for r in ex.map(eval_pivot_zoo_worker, tasks) if r is not None]
print(f"Evaluated {len(outs)} Psi-minimal graphs in {time.time()-t0:.1f}s", flush=True)
for idx, label in [(0, "Psi / q"), (1, "Psi(d+0.5) / q"), (2, "B2_pot / (q/2)"), (3, "best_all gain/(k+1)"), (4, "MAXD gain/(k+1)"), (5, "MAXD gain-(k+1)")]:
    m = min(outs, key=lambda x: x[idx])
    print(f"  min({label:20s}) = {m[idx]:+7.4f}  (n={m[6]:2d}, g={m[7]:2d}, d in [{m[9]},{m[8]}])", flush=True)


# ==============================================================================
# PART 2: Exact 8-Core CP-SAT Ablation of (SL_0) at q=5 & q=6 + Non-Lipschitz T=3!
# ==============================================================================
def solve_sl0_ablation(args):
    label, q_cyc, req_degs, d, n, allow_back_to_0 = args
    t = len(req_degs)
    model = cp_model.CpModel()
    adj = [[model.NewBoolVar(f"e_{u}_{v}") if u != v else None for v in range(n)] for u in range(n)]
    lay = [model.NewIntVar(0, 0, "l_0")] + [model.NewIntVar(1, t, f"l_{u}") for u in range(1, n)]
    for u in range(1, n - 1):
        model.Add(lay[u] <= lay[u + 1])
    isL = [[model.NewBoolVar(f"isL_{u}_{i}") for i in range(t + 1)] for u in range(n)]
    for u in range(n):
        model.Add(sum(isL[u]) == 1)
        model.Add(sum(i * isL[u][i] for i in range(t + 1)) == lay[u])
    for u in range(n):
        for v in range(n):
            if u != v:
                model.Add(lay[v] <= lay[u] + 1).OnlyEnforceIf(adj[u][v])
                if not allow_back_to_0 and v == 0:
                    model.Add(adj[u][0] == 0)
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
    for u in range(n):
        out_u = sum(adj[u][v] for v in range(n) if v != u)
        for i in range(t):
            if req_degs[i] > 0:
                model.Add(out_u >= req_degs[i]).OnlyEnforceIf(isL[u][i])
        if d > 0:
            model.Add(out_u >= d).OnlyEnforceIf(isL[u][t])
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
    solver.parameters.max_time_in_seconds = 30.0
    solver.parameters.num_search_workers = 1
    st = solver.Solve(model)
    sname = solver.StatusName(st)
    extra = ""
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lays = [solver.Value(lay[u]) for u in range(n)]
        cnts = [lays.count(i) for i in range(t + 1)]
        degs_in = [sum(solver.Value(adj[u][v]) for v in range(1, n) if v != u) for u in range(1, n)]
        psi_wp = sum(1.0 / x for x in degs_in if x > 0)
        harm_wp = sum(1.0 / (x + 1) for x in degs_in)
        extra = f"layers={cnts} Psi(W')={psi_wp:.3f} Harm(W')={harm_wp:.3f}"
    return (label, sname, round(solver.WallTime(), 2), extra)

print("\n=== PART 2: 8-Core CP-SAT Ablation of (SL_0) + Non-Lipschitz T=3 ===", flush=True)
abl_tasks = [
    # Ablation of (q=5, [5,4,3], d=1): target = 1 + 12 + 1 = 14 -> test n=13!
    ("BASE q=5 [5,4,3] d=1 n=13",   5, [5, 4, 3], 1, 13, False),
    ("TIGHT q=5 [5,4,3] d=1 n=14",  5, [5, 4, 3], 1, 14, False),
    ("QFree 5->4 [5,4,3] n=13",     4, [5, 4, 3], 1, 13, False),
    ("drop L0 [4,4,3] n=13",        5, [4, 4, 3], 1, 13, False),
    ("drop L1 [5,3,3] n=13",        5, [5, 3, 3], 1, 13, False),
    ("drop L2 [5,4,2] n=13",        5, [5, 4, 2], 1, 13, False),
    # Non-Lipschitz T=3 (t=2) check! Does (SL_0) hold for [q, q] with d=1,2,3 (NO Lipschitz!)?
    ("NonLip t=2 q=5 [5,5] d=1 n=11", 5, [5, 5], 1, 11, False),
    ("NonLip t=2 q=5 [5,5] d=2 n=12", 5, [5, 5], 2, 12, False),
    ("NonLip t=2 q=5 [5,5] d=3 n=13", 5, [5, 5], 3, 13, False),
    ("NonLip t=2 q=6 [6,6] d=1 n=13", 6, [6, 6], 1, 13, False),
    ("NonLip t=2 q=6 [6,6] d=2 n=14", 6, [6, 6], 2, 14, False),
    ("NonLip t=2 q=7 [7,7] d=1 n=15", 7, [7, 7], 1, 15, False),
    # Non-Lipschitz T=4 (t=3) check: e.g. [7,7,3] d=1 at q=7 -> target = 1 + 17 + 1 = 19, test n=18!
    ("NonLip t=3 q=5 [5,5,2] d=1 n=13", 5, [5, 5, 2], 1, 13, False),
    ("NonLip t=3 q=6 [6,6,2] d=1 n=15", 6, [6, 6, 2], 1, 15, False),
]
with ProcessPoolExecutor() as ex:
    for res in ex.map(solve_sl0_ablation, abl_tasks):
        print(f"  {res[0]:34s} -> {res[1]:10s} ({res[2]:5.2f}s) {res[3]}", flush=True)


# ==============================================================================
# PART 3: Multi-exit small-q check WITHOUT artificial 1-Lipschitz chop at T <= 3!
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

def eval_prof_unchopped(args):
    q, T_base, chunk = args
    T_full = q - 1
    m = q // 2
    worst_b = 10**9
    worst_f = None
    for f in chunk:
        LB = [[1] * (T_full + 1) for _ in range(T_full + 1)]
        for u in range(T_full + 1):
            for t in range(1, T_full - u + 1):
                best = LB[u][t - 1]
                # Un-chopped non-increasing bound up to T_base (NO 1-Lipschitz needed at T <= 3!)
                eff = min(t, T_base)
                best = max(best, 1 + sum(f[u : u + eff]))
                # Linear rho - j with 2*rho <= q + 2
                rho_max = min((q + 2) // 2, min(f[u + j] + j for j in range(t)))
                if rho_max > 0:
                    best = max(best, 1 + sum(max(0, rho_max - j) for j in range(t)))
                LB[u][t] = best
        for _ in range(6):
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
        if LB[0][T_full] < worst_b:
            worst_b = LB[0][T_full]
            worst_f = f
    return (worst_b, worst_f)

print("\n=== PART 3: Multi-Exit Flat-Shell Closure (Un-Chopped T <= 3 / T <= 4 + 2-Free) ===", flush=True)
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
            res = list(ex.map(eval_prof_unchopped, [(q, T_base, c) for c in chunks if c]))
        wb, wf = min(res, key=lambda x: x[0])
        need = kmax * r + 1
        st = "CLEARED 100% MULTI-EXIT!!" if wb >= need else f"gap {need - wb}"
        print(f"  (q={q:2d}, r={r:2d}) T_base={T_base} #profs={len(profs):5d} | worst={wb:2d} vs need>={need:2d} | {st:25s} | worst_f={wf}", flush=True)
print("=== DONE Lab 2 ===", flush=True)
