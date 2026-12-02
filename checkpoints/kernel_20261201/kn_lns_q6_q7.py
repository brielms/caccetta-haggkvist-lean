"""
Warm-Started CP-SAT Large Neighborhood Search (LNS) for §2 (LGL) at q = 6 and q = 7:
  Unlike blind bit-flip SA (which couldn't even find score = 0 at n = bound = 21, 28),
  we warm-start from C_{q+1} + A (cyclic, tight at n = bound) and iteratively rewire
  subsets of vertices with exact CP-SAT, minimizing the number of short-cycle violations
  while enforcing exact graded out-degrees and BFS reachability!
  1. Sanity check: verify score = 0 is achieved at n = bound (q=6: n=21, q=7: n=28).
  2. Counterexample hunt: search n = bound - 1 at (6, 6, 5, n=20), (6, 6, 4, n=18), (7, 7, 6, n=27)
     across multiple seeds (C_{q+1}+A minus a vertex, TT minus a vertex, random layered seeds).
"""
import random
import time
from collections import deque
from ortools.sat.python import cp_model


def bfs_dists(adj, s):
    n = len(adj)
    dist = [-1] * n
    dist[s] = 0
    dq = deque([s])
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                dq.append(v)
    return dist


def short_cycle_violations(adj, q):
    """Count directed edges (u -> v) that lie on a cycle of length <= q (i.e. dist(v, u) <= q - 1)."""
    n = len(adj)
    D = [bfs_dists(adj, u) for u in range(n)]
    viol = []
    for u in range(n):
        for v in adj[u]:
            if u == v or (0 <= D[v][u] <= q - 1):
                viol.append((u, v))
    return viol


def build_c_plus_a(q):
    """Build tight cyclic Case-2 graph C_{q+1} + A of order q*(q+1)//2 for (q, rho=q, T=q-1)."""
    # Layers: L0={0}, L1=C_{q+1} (size q+1), L2 (q-2), L3 (q-2), L4 (q-3), ..., L_{q-1} (2)
    # Wait: sum = 1 + (q+1) + (q-2) + (q-2) + (q-3) + ... + 2
    # Check q=6: 1 + 7 + 4 + 4 + 3 + 2 = 21 = 6*7/2!
    # Check q=7: 1 + 8 + 5 + 5 + 4 + 3 + 2 = 28 = 7*8/2!
    layers = [[0], list(range(1, q + 2))]
    cur = q + 2
    sizes = [q - 2, q - 2] + list(range(q - 3, 1, -1))
    for sz in sizes:
        layers.append(list(range(cur, cur + sz)))
        cur += sz
    n = cur
    adj = [[] for _ in range(n)]
    C = layers[1]
    for c in C:
        adj[0].append(c)
    for i, c in enumerate(C):
        adj[c].append(C[(i + 1) % len(C)])
        adj[c].extend(layers[2])
    for li in range(2, len(layers) - 1):
        for u in layers[li]:
            adj[u].extend(layers[li + 1])
    return adj, layers


def verify_section2(adj, q, rho, T):
    n = len(adj)
    viol = short_cycle_violations(adj, q)
    if viol:
        return False, f"short_cycles={len(viol)}"
    dist = bfs_dists(adj, 0)
    if any(d < 0 or d > T for d in dist):
        return False, f"bad_dist={dist}"
    for u in range(n):
        if dist[u] < T and len(adj[u]) < rho - dist[u]:
            return False, f"low_deg u={u} d={dist[u]} out={len(adj[u])}"
    return True, "VALID!"


def lns_step(adj, layers, q, rho, T, free_nodes, time_limit=2.0):
    """Fix arcs leaving nodes NOT in free_nodes; let CP-SAT optimize arcs leaving free_nodes
    to minimize short-cycle violations while keeping exact layer structure / graded out-degrees."""
    n = len(adj)
    node_layer = [0] * n
    for li, vs in enumerate(layers):
        for u in vs:
            node_layer[u] = li
    free_set = set(free_nodes)

    model = cp_model.CpModel()
    e = {}
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            # Preserve layer BFS upper bound: no arc from L_i to L_j with j > i + 1
            if node_layer[v] > node_layer[u] + 1:
                e[u, v] = 0
                continue
            # No back-arc to root 0
            if v == 0:
                e[u, v] = 0
                continue
            if u in free_set:
                e[u, v] = model.NewBoolVar(f"e_{u}_{v}")
            else:
                e[u, v] = 1 if v in adj[u] else 0

    def is_zero(x):
        return isinstance(x, int) and x == 0

    # Ensure every vertex in L_i (i >= 1) has at least one in-neighbor in L_{i-1}
    for li in range(1, len(layers)):
        for v in layers[li]:
            preds = [e[u, v] for u in layers[li - 1] if not is_zero(e[u, v])]
            model.Add(sum(preds) >= 1)

    # Graded out-degrees for all u with layer < T
    for u in range(n):
        lu = node_layer[u]
        if lu < T:
            req = rho - lu
            outs = [e[u, v] for v in range(n) if v != u and not is_zero(e[u, v])]
            model.Add(sum(outs) >= req)

    # Exact reachability up to q - 1 steps (soft cycle penalty: minimize violations!)
    # Use soft slack variable z[u, v] for each arc (u -> v) when dist(v, u) <= q - 1!
    r = {}
    for u in range(n):
        for v in range(n):
            if u != v:
                r[u, v, 1] = e[u, v]
    for s in range(2, q):
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                rv = model.NewBoolVar(f"r_{u}_{v}_{s}")
                r[u, v, s] = rv
                if not is_zero(r[u, v, s - 1]):
                    model.Add(rv >= r[u, v, s - 1])
                for w in range(n):
                    if w != u and w != v and not is_zero(r[u, w, s - 1]) and not is_zero(e[w, v]):
                        if isinstance(r[u, w, s - 1], int) and isinstance(e[w, v], int):
                            model.Add(rv == 1)
                        elif isinstance(r[u, w, s - 1], int):
                            model.Add(rv >= e[w, v])
                        elif isinstance(e[w, v], int):
                            model.Add(rv >= r[u, w, s - 1])
                        else:
                            model.AddBoolOr([r[u, w, s - 1].Not(), e[w, v].Not(), rv])

    viols = []
    for u in range(n):
        for v in range(n):
            if u != v and not is_zero(e[v, u]):
                zv = model.NewBoolVar(f"viol_{v}_{u}")
                model.Add(e[v, u] + r[u, v, q - 1] - 1 <= zv)
                viols.append(zv)

    model.Minimize(sum(viols))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, 999999
    new_adj = [[] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                val = e[u, v] if isinstance(e[u, v], int) else solver.Value(e[u, v])
                if val:
                    new_adj[u].append(v)
    return new_adj, int(solver.ObjectiveValue())


def run_lns_search(q, rho, T, n_target, n_iters=12, k_free=6, seed=0):
    rng = random.Random(seed)
    t0 = time.time()
    base_adj, base_layers = build_c_plus_a(q)
    # Adjust to n_target by dropping a vertex from the last or middle layer if needed
    if n_target == len(base_adj):
        adj = base_adj
        layers = base_layers
    else:
        # Pick a layer shape of sum n_target with L0=1, L1 >= rho
        # Drop 1 vertex from layer (seed % (T - 1)) + 1 (or L_T)
        drop_li = (seed % T) + 1
        layers = [list(vs) for vs in base_layers[:T + 1]]
        while sum(len(vs) for vs in layers) > n_target:
            # drop from drop_li if > 1 else largest layer > 1
            if len(layers[drop_li]) > (rho if drop_li == 1 else 1):
                layers[drop_li].pop()
            else:
                li_max = max(range(2, len(layers)), key=lambda i: len(layers[i]))
                layers[li_max].pop()
        # Relabel densely 0..n_target-1
        cur = 0
        new_layers = []
        for vs in layers:
            new_layers.append(list(range(cur, cur + len(vs))))
            cur += len(vs)
        layers = new_layers
        # Build initial greedy layered digraph satisfying out-degrees (may have cycles)
        adj = [[] for _ in range(n_target)]
        adj[0] = list(layers[1])
        for li in range(1, T):
            req = rho - li
            pool = list(layers[li + 1]) + list(layers[li]) + [u for j in range(1, li) for u in layers[j]]
            for idx_u, u in enumerate(layers[li]):
                cand = [w for w in pool if w != u]
                # Start with next layer + cyclic shift in own layer
                chosen = list(layers[li + 1])[:req]
                if len(chosen) < req:
                    rem = [w for w in cand if w not in chosen]
                    # rotate rem by idx_u
                    if rem:
                        rot = idx_u % len(rem)
                        rem = rem[rot:] + rem[:rot]
                    chosen.extend(rem[:req - len(chosen)])
                adj[u] = chosen

    cur_v = len(short_cycle_violations(adj, q))
    best_v = cur_v
    best_adj = adj
    if cur_v == 0:
        ok, msg = verify_section2(adj, q, rho, T)
        return best_v, best_adj, [len(vs) for vs in layers], time.time() - t0, ok

    for it in range(n_iters):
        # Prioritize nodes currently involved in short-cycle violations!
        viols = short_cycle_violations(adj, q)
        if not viols:
            best_v = 0
            best_adj = adj
            break
        bad_nodes = list({u for u, _ in viols} | {v for _, v in viols})
        bad_nodes = [u for u in bad_nodes if u != 0]
        rng.shuffle(bad_nodes)
        free = bad_nodes[:k_free]
        if len(free) < k_free:
            others = [u for u in range(1, len(adj)) if u not in free]
            rng.shuffle(others)
            free.extend(others[:k_free - len(free)])
        new_adj, obj = lns_step(adj, layers, q, rho, T, free, time_limit=1.8)
        if new_adj is not None:
            actual_v = len(short_cycle_violations(new_adj, q))
            if actual_v <= cur_v:
                adj = new_adj
                cur_v = actual_v
                if actual_v < best_v:
                    best_v = actual_v
                    best_adj = new_adj
            if best_v == 0:
                break
    ok = False
    if best_v == 0:
        ok, _ = verify_section2(best_adj, q, rho, T)
    return best_v, best_adj, [len(vs) for vs in layers], time.time() - t0, ok


if __name__ == "__main__":
    print("=== 1. Sanity check: LNS at n = bound (MUST hit 0 violations!) ===")
    for (q, rho, T, n_b) in [(6, 6, 5, 21), (7, 7, 6, 28)]:
        v, adj, shp, dt, ok = run_lns_search(q, rho, T, n_b, n_iters=5, k_free=6, seed=0)
        print(f"  LGL(q={q}, rho={rho}, T={T}, n={n_b}): viol={v}, valid={ok}, shape={shp} ({dt:.2f}s)")

    print("\n=== 2. Warm-started CP-SAT LNS counterexample hunt at n = bound - 1 ===")
    for (q, rho, T, n_t) in [(6, 6, 5, 20), (7, 7, 6, 27)]:
        best_overall = 999999
        best_shape = None
        t_start = time.time()
        for seed in range(5):
            v, adj, shp, dt, ok = run_lns_search(q, rho, T, n_t, n_iters=10, k_free=6 if q == 6 else 5, seed=seed)
            print(f"  LGL(q={q}, rho={rho}, T={T}, n={n_t}) seed={seed} shape={shp}: best_viol={v}, valid={ok} ({dt:.1f}s)", flush=True)
            if v < best_overall:
                best_overall = v
                best_shape = shp
            if ok:
                print(f"  *** COUNTEREXAMPLE FOUND AND VERIFIED AT (q={q}, rho={rho}, T={T}, n={n_t})! ***")
                print(f"  adj = {adj}")
                break
        print(f"  SUMMARY (q={q}, rho={rho}, T={T}, n={n_t}): best_viol={best_overall} (shape={best_shape}) in {time.time()-t_start:.1f}s")
