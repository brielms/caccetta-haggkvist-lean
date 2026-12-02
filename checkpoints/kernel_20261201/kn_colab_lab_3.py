import os, time, math, random
from collections import deque
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import linprog
from ortools.sat.python import cp_model

print(f"=== Colab Discovery Lab 3 | CPUs={os.cpu_count()} ===", flush=True)

# ==============================================================================
# TEST 1: DOES CH (gamma*_out(W') >= q on all closed subsets) ALREADY IMPLY (SL_0)?!
# Take (SL_0) candidate on W' = {1..n-1} (n = B_t_target + d - 1, i.e. 1 below bound):
#   - layers L_1..L_t (BFS valid from root 0, |L_1| >= rho)
#   - outdeg(x) >= rho - i for x in L_i (i < t), outdeg(x) >= d for x in L_t
#   - NO QFree(q) at all (only QFree(k_cyc) for k_cyc in {1, 2, 3, q-1})!
# Maximize gamma*_out(W') via LP + SA / CP-SAT callback!
# Wait: EVEN BETTER! Notice gamma*_out(W') >= q <=> EXISTS y >= 0 with sum y >= q and A^T y <= 1!
# Can we maximize gamma*_out(W') over all valid (SL_0) layered graphs on n vertices?!
# ==============================================================================
def gamma_out(adj_mat):
    # adj_mat: m x m binary (0/1) matrix, rows = out-neighbors
    m = adj_mat.shape[0]
    if np.any(adj_mat.sum(axis=1) == 0):
        return 0.0
    res = linprog(np.ones(m), A_ub=-adj_mat, b_ub=-np.ones(m), bounds=(0, None), method="highs")
    return float(res.fun) if res.success else 0.0

def gamma_out_all_closed_min(adj_mat):
    # Find minimum of gamma*_out(K) over terminal SCCs K (any nonempty closed subset)
    m = adj_mat.shape[0]
    # Compute reachability
    R = adj_mat.copy().astype(bool)
    for i in range(m):
        R[i, i] = True
    for k in range(m):
        R |= np.outer(R[:, k], R[k, :])
    # Terminal SCCs: vertices u such that {v: R[u,v]} == {v: R[u,v] and R[v,u]}
    visited = set()
    best = 1e9
    for u in range(m):
        if u in visited:
            continue
        reach_u = set(np.where(R[u])[0])
        scc_u = set(np.where(R[u] & R[:, u])[0])
        visited.update(scc_u)
        if reach_u == scc_u:
            idx = sorted(scc_u)
            sub = adj_mat[np.ix_(idx, idx)]
            g = gamma_out(sub)
            if g < best:
                best = g
    return best

def has_short_cycle(adj_mat, q_cyc):
    if q_cyc <= 1:
        return False
    m = adj_mat.shape[0]
    # BFS from each vertex up to depth q_cyc
    A = [np.where(adj_mat[i])[0].tolist() for i in range(m)]
    for s in range(m):
        dist = [-1] * m
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if du >= q_cyc:
                continue
            for v in A[u]:
                if v == s:
                    return True
                if dist[v] == -1:
                    dist[v] = du + 1
                    q.append(v)
    return False

def sa_max_gamma_sl0(args):
    q, rho, t, d, n_total, q_cyc, layer_sizes, seed, steps = args
    # W' has m = n_total - 1 vertices partitioned into layers L_1..L_t with sizes layer_sizes
    rng = random.Random(seed)
    m = n_total - 1
    assert sum(layer_sizes) == m
    lay = []
    for i, sz in enumerate(layer_sizes, 1):
        lay.extend([i] * sz)
    # Allowed targets for u in L_i: all v != u with lay[v] <= lay[u] + 1
    allowed = [[v for v in range(m) if v != u and lay[v] <= lay[u] + 1] for u in range(m)]
    req = [rho - lay[u] if lay[u] < t else d for u in range(m)]
    # Start with a random valid graph (satisfying outdeg >= req and BFS parent from L_{i-1})
    adj = np.zeros((m, m), dtype=np.int8)
    for u in range(m):
        targets = rng.sample(allowed[u], min(req[u], len(allowed[u])))
        for v in targets:
            adj[u, v] = 1
    # Fix BFS parent for L_i (i >= 2)
    layer_verts = {i: [u for u in range(m) if lay[u] == i] for i in range(1, t + 1)}
    def valid_bfs(A):
        for i in range(2, t + 1):
            prev = layer_verts[i - 1]
            for u in layer_verts[i]:
                if A[prev, u].sum() == 0:
                    return False
        return True
    for i in range(2, t + 1):
        prev = layer_verts[i - 1]
        for u in layer_verts[i]:
            if adj[prev, u].sum() == 0:
                p = rng.choice(prev)
                adj[p, u] = 1

    def score(A):
        if not valid_bfs(A):
            return -100.0
        if q_cyc >= 2 and has_short_cycle(A, q_cyc):
            # Penalize short cycles softly? No, hard reject if q_cyc == 2
            return -50.0
        return gamma_out_all_closed_min(A)

    # First ensure no q_cyc cycles if q_cyc >= 2 (just start with acyclic forward + 1 long back arc!)
    if q_cyc >= 2 and has_short_cycle(adj, q_cyc):
        adj[:] = 0
        # Build acyclic forward-only graph + return arcs from L_t -> L_1
        for u in range(m):
            cands = [v for v in allowed[u] if v > u]
            if len(cands) >= req[u]:
                for v in cands[:req[u]]:
                    adj[u, v] = 1
            else:
                for v in cands:
                    adj[u, v] = 1
                rem = [v for v in allowed[u] if adj[u, v] == 0]
                for v in rem[: req[u] - len(cands)]:
                    adj[u, v] = 1

    cur = score(adj)
    best = cur
    best_A = adj.copy()
    for step in range(steps):
        u = rng.randrange(m)
        # Try swapping an arc out of u (or adding/removing while keeping outdeg >= req[u])
        out_u = np.where(adj[u])[0].tolist()
        non_u = [v for v in allowed[u] if adj[u, v] == 0]
        if not non_u:
            continue
        A2 = adj.copy()
        op = rng.random()
        if op < 0.7 and out_u:
            # swap one edge
            v_rm = rng.choice(out_u)
            v_add = rng.choice(non_u)
            A2[u, v_rm] = 0
            A2[u, v_add] = 1
        elif op < 0.85:
            # add one edge
            A2[u, rng.choice(non_u)] = 1
        else:
            # remove one edge if above req
            if len(out_u) > req[u]:
                A2[u, rng.choice(out_u)] = 0
            else:
                continue
        sc = score(A2)
        temp = 0.05 * (1.0 - step / steps) + 0.001
        if sc >= cur or rng.random() < math.exp((sc - cur) / temp):
            adj = A2
            cur = sc
            if sc > best:
                best = sc
                best_A = A2.copy()
    psi_b = sum(1.0 / max(1, best_A[u].sum()) for u in range(m))
    return (q, rho, t, d, n_total, q_cyc, layer_sizes, best, psi_b, gamma_out(best_A))

print("\n=== TEST 1: Can ANY (SL_0) counterexample even achieve gamma*_out(terminal SCC) >= q?! ===", flush=True)
# Test (q=4, rho=4, t=3, d=1, n=10 -> |W'|=9): shapes of (L1, L2, L3) with L1>=4, L1+L2>=7
t1_tasks = []
for q_cyc in [1, 2, 3]:
    for shapes in [[4, 3, 2], [4, 4, 1], [5, 3, 1], [5, 2, 2]]:
        for seed in range(2):
            t1_tasks.append((4, 4, 3, 1, 10, q_cyc, shapes, seed, 1200))
# Test (q=5, rho=5, t=3, d=1, n=13 -> |W'|=12):
for q_cyc in [1, 2, 3, 4]:
    for shapes in [[5, 4, 3], [5, 5, 2], [5, 6, 1], [6, 4, 2], [6, 5, 1]]:
        for seed in range(2):
            t1_tasks.append((5, 5, 3, 1, 13, q_cyc, shapes, seed, 1200))

t0 = time.time()
with ProcessPoolExecutor() as ex:
    res1 = list(ex.map(sa_max_gamma_sl0, t1_tasks))
print(f"Done Test 1 ({len(res1)} SA runs) in {time.time()-t0:.1f}s", flush=True)
by_key = {}
for r in res1:
    k = (r[0], r[5])  # (q, q_cyc)
    if k not in by_key or r[7] > by_key[k][7]:
        by_key[k] = r
for (q, q_cyc), r in sorted(by_key.items()):
    print(f"  q={q} (QFree({q_cyc})): max min_term_SCC(gamma*_out) = {r[7]:.4f} (whole gamma*={r[9]:.4f}, Psi={r[8]:.3f}) at shape={r[6]}  {'< q!!' if r[7] < q else '>= q!!'}", flush=True)


# ==============================================================================
# TEST 4: WHAT IS THE TRUE INFIMUM OF Psi(W) / q ON q-FREE DIGRAPHS?!
# Run 8-core SA minimizing Psi(W) / q on q-free sink-free digraphs for q = 4..12!
# ==============================================================================
def sa_min_psi_qfree(args):
    q, n, seed, steps = args
    rng = random.Random(seed)
    # Start with a (q+1)-cycle + greedy maximal q-free completion
    adj = [set() for _ in range(n)]
    for i in range(q + 1):
        adj[i].add((i + 1) % (q + 1))
    for u in range(q + 1, n):
        adj[u].add(rng.randrange(q + 1))
    def dist_le(u, target, lim):
        # check if dist(u, target) <= lim
        if u == target:
            return True
        seen = {u}
        fr = [u]
        for _ in range(lim):
            nxt = []
            for x in fr:
                for y in adj[x]:
                    if y == target:
                        return True
                    if y not in seen:
                        seen.add(y)
                        nxt.append(y)
            fr = nxt
            if not fr:
                break
        return False

    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        if v not in adj[u] and not dist_le(v, u, q - 1):
            adj[u].add(v)

    def psi():
        return sum(1.0 / len(adj[u]) for u in range(n))

    cur = psi()
    best = cur
    best_degs = sorted(len(adj[u]) for u in range(n))
    for step in range(steps):
        # Delete a random edge (if d+(u) >= 2) and try to add new edges that were blocked!
        u = rng.randrange(n)
        if len(adj[u]) <= 1:
            continue
        v_rm = rng.choice(list(adj[u]))
        adj[u].remove(v_rm)
        # Try adding 30 random candidate edges (preferring low out-degree tails!)
        added = []
        weights = [1.0 / (len(adj[x]) ** 2) for x in range(n)]
        tot = sum(weights)
        for _ in range(25):
            r = rng.random() * tot
            acc = 0.0
            a = 0
            for idx, w in enumerate(weights):
                acc += w
                if acc >= r:
                    a = idx
                    break
            b = rng.randrange(n)
            if a != b and b not in adj[a] and not dist_le(b, a, q - 1):
                adj[a].add(b)
                added.append((a, b))
        nxt = psi()
        temp = 0.05 * (1.0 - step / steps) + 0.002
        if nxt <= cur or rng.random() < math.exp((cur - nxt) / temp):
            cur = nxt
            if nxt < best:
                best = nxt
                best_degs = sorted(len(adj[x]) for x in range(n))
        else:
            # revert
            for a, b in added:
                adj[a].remove(b)
            adj[u].add(v_rm)
    # Also compute exact gamma*_out on final best? Just return best!
    return (q, n, best, best / q, best_degs[:5], best_degs[-5:])

print("\n=== TEST 4: 8-Core SA Hunt for inf(Psi(W) / q) on q-Free Digraphs ===", flush=True)
t4_tasks = []
for q in [4, 6, 8, 10, 12]:
    for mult in [2, 3, 4]:
        for seed in range(2):
            t4_tasks.append((q, q * mult, seed, 600))
t0 = time.time()
with ProcessPoolExecutor() as ex:
    res4 = list(ex.map(sa_min_psi_qfree, t4_tasks))
print(f"Done Test 4 in {time.time()-t0:.1f}s", flush=True)
for q in [4, 6, 8, 10, 12]:
    sub = [r for r in res4 if r[0] == q]
    b = min(sub, key=lambda x: x[3])
    print(f"  q={q:2d}: min Psi = {b[2]:6.3f}, min(Psi / q) = {b[3]:.4f} (n={b[1]:2d}, degs={b[4]}..{b[5]})", flush=True)


# ==============================================================================
# TEST 2: HOW HIGH DOES 2-FREE + 3-FREE (CH: delta^+(G_3) <= N/3) + UNIFORM CH PUSH §2?!
# ==============================================================================
print("\n=== TEST 2: Bootstrapping 2-Free + 3-Free (CH: min |B^+_{q/3}(x)| <= N/3) on §2 ===", flush=True)
# WAIT A SECOND! Look at W^{(q/3)} (3-free!):
# Under CH (or Shen/HKN 0.3465), EVERY 3-free digraph on N vertices has a vertex x with |B^+_{q/3}(x)| <= N/3!
# No, wait: for x in L_T, |B^+_W(x, q/3)| can be tiny! We only know |B^+_W(x, q/3)| is LARGE for x in B_{T - q/3}(a)!
# So min_{x in W} doesn't fire directly — EXCEPT on the induced subgraph U = B_{2q/3}(a) or with CH!
# Wait: what about 2-FREE on B_T(a) PLUS CH (|B_t| >= q * d + 1)?
# Earlier we saw CH + ODE gives 0.414 on flat, 0.308 on linear, while 2-free ALREADY gives 0.4551 on linear!
# What about WEIGHTED 2-FREE: max over non-negative layer weights w(u) of
#   2 * int_0^1 w(u) * int_u^{min(1, u+0.5)} w(v) ...?
# Check numerically whether ANY layer weighting w(u) beats 0.4551 on Core(q, q, q-1)!
M = 100
# On Core(q, q, q-1), mass density is (1 - u) on [0, 1], total mass N = 0.5.
# In W^{(0.5)}, u reaches [u, min(1, u + 0.5)].
# For any weight function w(u) >= 0:
#   sum_{u->v} w(u) w(v) = int_0^1 (1-u) w(u) [int_u^{min(1,u+0.5)} (1-v) w(v) dv] du
#   capacity = 0.5 * (int_0^1 (1-u) w(u) du)^2
# Ratio R(w) = 2 * sum / (int (1-u) w(u) du)^2!
# Notice if w is supported on [0, 0.5], R(w) = 1.0000 (because EVERY pair has |v - u| <= 0.5!),
# wait: if w is supported on [0, 0.5], then capacity ONLY measures mass in [0, 0.5], NOT [0.5, 1]!
# To measure mass in ALL of [0, 1], w(u) must be >= 1 on [0.5, 1] (or we bound N >= int w(u) a(u) / max w)!
# Wait: check ratio of (total mass bound) = (int (1-u) w(u) du) / (max w) * sqrt(R(w))!
# If w(u) = 1 everywhere: 0.5 * sqrt(41/48) = 0.4621.
# If w(u) = 1 on [0.5, 1] and w(u) = c >= 1 on [0, 0.5]: then capacity <= 0.5 * (c * 0.375 + 1 * (N - 0.375))^2!
# Wait: that DOES NOT need w <= 1 on [0, 0.5]! Because we ALREADY KNOW mass on [0, 0.5] is 0.375,
# we can put SMALLER weight w(u) = alpha on [0, 0.5] and weight 1 on [0.5, 1]!!
for alpha in [0.0, 0.2, 0.5, 0.8, 1.0, 1.5, 2.0, 3.0]:
    # Suppose true graph is Core(q, q, q-1) with mass 0.375 on [0, 0.5] and 0.125 on [0.5, 1].
    # LHS = int_0^1 a(u) w(u) [int_u^{min(1, u+0.5)} a(v) w(v) dv] du
    w = [alpha if i < M // 2 else 1.0 for i in range(M)]
    a = [1.0 - (i + 0.5) / M for i in range(M)]
    du = 1.0 / M
    lhs = 0.0
    for i in range(M):
        inner = sum(a[j] * w[j] for j in range(i, min(M, i + M // 2))) * du
        lhs += a[i] * w[i] * inner * du
    # 2 * lhs <= (alpha * 0.375 + (N - 0.375))^2  (assuming N >= 0.375)
    rhs_sqrt = math.sqrt(2.0 * lhs)
    N_ceil = 0.375 + (rhs_sqrt - alpha * 0.375)
    print(f"  Weighted 2-free ceiling on Core: alpha={alpha:4.1f} -> max provable N <= {N_ceil:.5f} (vs 0.50000)", flush=True)

print("=== DONE Lab 3 ===", flush=True)
