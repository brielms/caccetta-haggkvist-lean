"""
Targeted high-power Colab search for Plan A (§2 linear graded ball law) at q = 6 and q = 7:
1. Exact layered CP-SAT on (q=6, rho=5) (all 3 open (SL_0) cells: t=3 d=1 n=13, t=3 d=2 n=14, t=4 d=1 n=15).
2. Exact layered CP-SAT on (q=6, rho=6, t=3, d=1) at n=16 (below sl0_bound=17).
3. Exact layered CP-SAT on (q=6, rho=6, T=5) direct §2 counterexample search at n=20 (bound=21)
   and strong multi-restart tabu/SA search on (q=6, rho=6, T=5, n=20) and (q=7, rho=7, T=6, n=27)
   allowing sinks in L_T (testing exact §2, NOT restricted to delta+ >= 1!).

Runs on Colab High-RAM multi-core CPU with live flushed progress.
"""
import os
import sys
import time
import random
from concurrent.futures import ProcessPoolExecutor, as_completed
from ortools.sat.python import cp_model


def solve_sl0_shape(args):
    q, rho, t, d, shape, time_limit, workers = args
    n = 1 + sum(shape)
    layers = [[0]]
    cur = 1
    for sz in shape:
        layers.append(list(range(cur, cur + sz)))
        cur += sz
    layer_of = {}
    for li, vs in enumerate(layers):
        for v in vs:
            layer_of[v] = li

    m = cp_model.CpModel()
    A = [[None] * n for _ in range(n)]
    for u in range(n):
        lu = layer_of[u]
        for v in range(n):
            if u == v:
                continue
            lv = layer_of[v]
            if lu == 0:
                A[u][v] = m.NewConstant(1 if lv == 1 else 0)
            elif lv == 0:
                A[u][v] = m.NewConstant(0)
            elif lv > lu + 1:
                A[u][v] = m.NewConstant(0)
            else:
                A[u][v] = m.NewBoolVar(f"a_{u}_{v}")

    for k in range(2, len(layers)):
        for v in layers[k]:
            m.AddBoolOr([A[u][v] for u in layers[k - 1]])

    for u in range(1, n):
        lu = layer_of[u]
        req = (rho - lu) if lu < t else d
        m.Add(sum(A[u][v] for v in range(1, n) if v != u) >= req)

    # QFree on W' = {1..n-1}
    P = {}
    for u in range(1, n):
        for v in range(1, n):
            if u != v:
                P[(1, u, v)] = A[u][v]
    for k in range(2, q):
        for u in range(1, n):
            for v in range(1, n):
                if u == v:
                    continue
                pv = m.NewBoolVar(f"p_{k}_{u}_{v}")
                P[(k, u, v)] = pv
                m.AddImplication(P[(k - 1, u, v)], pv)
                for w in range(1, n):
                    if w != u and w != v:
                        m.AddBoolOr([P[(k - 1, u, w)].Not(), A[w][v].Not(), pv])
    for u in range(1, n):
        for v in range(1, n):
            if u != v:
                m.AddBoolOr([P[(q - 1, u, v)].Not(), A[v][u].Not()])

    # Symmetry breaking inside each layer
    for li in range(1, len(layers)):
        vs = layers[li]
        for idx in range(len(vs) - 1):
            u, w = vs[idx], vs[idx + 1]
            du = sum(A[u][z] for z in range(1, n) if z != u)
            dw = sum(A[w][z] for z in range(1, n) if z != w)
            m.Add(du >= dw)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    t0 = time.time()
    st = solver.Solve(m)
    dt = time.time() - t0
    name = {cp_model.INFEASIBLE: "UNSAT", cp_model.OPTIMAL: "SAT", cp_model.FEASIBLE: "SAT"}.get(st, "TIMEOUT")
    adj = None
    if name == "SAT":
        adj = [[1 if (u != v and solver.Value(A[u][v])) else 0 for v in range(n)] for u in range(n)]
    return shape, name, dt, adj


def gen_shapes(rho, t, n):
    """Valid (SL_0) shapes (l_1, ..., l_t) using proved Lean bounds T <= 3."""
    rem = n - 1
    out = []
    def rec(i, left, cur):
        if i == t:
            if left == 0:
                out.append(tuple(cur))
            return
        lo = rho if i == 0 else 1
        if i == 1:
            lo = max(lo, 2 * rho - 1 - cur[0])
        if i == 2 and t >= 4:
            lo = max(lo, 3 * rho - 3 - cur[0] - cur[1])
        hi = left - (t - 1 - i)
        for v in range(lo, hi + 1):
            rec(i + 1, left - v, cur + [v])
    rec(0, rem, [])
    return out


def run_batch(label, q, rho, t, d, n, time_limit=20.0):
    shapes = gen_shapes(rho, t, n)
    ncpu = os.cpu_count() or 4
    nprocs = max(1, min(len(shapes), ncpu // 2 if ncpu >= 4 else ncpu))
    workers_each = max(1, ncpu // nprocs)
    print(f"\n=== {label}: (q={q}, rho={rho}, t={t}, d={d}, n={n}) | {len(shapes)} shapes | {nprocs}x{workers_each} CPUs ===", flush=True)
    t0 = time.time()
    counts = {"UNSAT": 0, "SAT": 0, "TIMEOUT": 0}
    timeouts = []
    tasks = [(q, rho, t, d, sh, time_limit, workers_each) for sh in shapes]
    with ProcessPoolExecutor(max_workers=nprocs) as ex:
        futs = [ex.submit(solve_sl0_shape, task) for task in tasks]
        for fut in as_completed(futs):
            sh, name, dt, adj = fut.result()
            counts[name] += 1
            if name == "SAT":
                print(f"  >>> COUNTEREXAMPLE FOUND at shape {sh} ({dt:.2f}s)!", flush=True)
                print(f"  adj = {adj}", flush=True)
            elif name == "TIMEOUT":
                timeouts.append(sh)
                print(f"  TIMEOUT shape {sh} ({dt:.2f}s)", flush=True)
    print(f"  SUMMARY ({time.time()-t0:.1f}s): {counts} timeouts={timeouts}", flush=True)
    return counts


def sa_direct_lgl(q, rho, T, n, seed, steps=80000):
    """
    Fast bitset SA searching directly for a counterexample to §2 (LGL) on n vertices
    (root 0, W' = {1..n-1}, allowing sinks in L_T!).
    Minimizes (short_cycle_count + 4 * degree_deficit).
    """
    rng = random.Random(seed)
    nW = n - 1  # vertices 0..nW-1 represent W' = H \ {v}
    # Fix X = outN(v) = {0..rho-1} (WLOG |X| >= rho, taking minimal X of size rho is easiest?
    # Wait: bigger |X| could make dist smaller? No, we can also let |X| = rho or rho+1.)
    x_sz = rho + (seed % 2)  # test both |X|=rho and |X|=rho+1
    adj = [0] * nW
    # Start near a cyclic-layered structure
    for u in range(nW):
        d_init = max(0, rho - 1 - (u * (T - 1)) // nW)
        cands = [v for v in range(nW) if v != u]
        for v in rng.sample(cands, min(d_init, len(cands))):
            adj[u] |= (1 << v)

    def eval_lgl(bits):
        # BFS from X = {0..x_sz-1}
        dist = [99] * nW
        frontier = (1 << x_sz) - 1
        visited = frontier
        for u in range(x_sz):
            dist[u] = 0
        d = 0
        while frontier and d < T - 1:
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                u = lsb.bit_length() - 1
                f ^= lsb
                nxt |= bits[u]
            nxt &= ~visited
            d += 1
            f = nxt
            while f:
                lsb = f & -f
                u = lsb.bit_length() - 1
                f ^= lsb
                dist[u] = d
            visited |= nxt
            frontier = nxt

        deg_pen = 0
        for u in range(nW):
            if dist[u] < T - 1:
                req = rho - 1 - dist[u]
                od = bits[u].bit_count()
                if od < req:
                    deg_pen += req - od

        cyc_pen = 0
        R = list(bits)
        for k in range(2, q + 1):
            R_next = [0] * nW
            for u in range(nW):
                mask = R[u]
                acc = 0
                while mask:
                    lsb = mask & -mask
                    w = lsb.bit_length() - 1
                    mask ^= lsb
                    acc |= bits[w]
                R_next[u] = acc
                if (acc >> u) & 1:
                    cyc_pen += 1
            R = R_next
        return deg_pen * 4 + cyc_pen, deg_pen, cyc_pen

    cur_sc, cur_dp, cur_cp = eval_lgl(adj)
    best = (cur_sc, cur_dp, cur_cp)
    best_adj = list(adj)
    for step in range(steps):
        temp = max(0.05, 1.5 * (1.0 - step / steps))
        u = rng.randrange(nW)
        v = rng.randrange(nW - 1)
        if v >= u:
            v += 1
        adj[u] ^= (1 << v)
        sc, dp, cp = eval_lgl(adj)
        if sc <= cur_sc or rng.random() < pow(2.718281828, (cur_sc - sc) / temp):
            cur_sc, cur_dp, cur_cp = sc, dp, cp
            if sc < best[0]:
                best = (sc, dp, cp)
                best_adj = list(adj)
                if sc == 0:
                    return best, x_sz, best_adj
        else:
            adj[u] ^= (1 << v)
    return best, x_sz, best_adj


if __name__ == "__main__":
    print(f"Host CPUs: {os.cpu_count()}", flush=True)
    # 1. Complete (q=6, rho=5) verification
    run_batch("1a. (q=6, rho=5, t=3, d=1)", 6, 5, 3, 1, 13, time_limit=20.0)
    run_batch("1b. (q=6, rho=5, t=3, d=2)", 6, 5, 3, 2, 14, time_limit=20.0)
    run_batch("1c. (q=6, rho=5, t=4, d=1)", 6, 5, 4, 1, 15, time_limit=20.0)

    # 2. (q=6, rho=6, t=3, d=1) at n=16 (below sl0_bound=17)
    run_batch("2. (q=6, rho=6, t=3, d=1)", 6, 6, 3, 1, 16, time_limit=25.0)

    # 3. Direct §2 (LGL) multi-core SA search at (6,6,5, n=20) and (7,7,6, n=27)
    # Also sanity-check at n=21 (q=6) and n=28 (q=7) to confirm SA reaches 0 when SAT!
    ncpu = os.cpu_count() or 4
    print(f"\n=== 3. Direct §2 (LGL) SA search ({ncpu} parallel restarts) ===", flush=True)
    for q, rho, T, n in [(6, 6, 5, 21), (6, 6, 5, 20), (7, 7, 6, 28), (7, 7, 6, 27)]:
        t0 = time.time()
        with ProcessPoolExecutor(max_workers=ncpu) as ex:
            futs = [ex.submit(sa_direct_lgl, q, rho, T, n, 1000 * q + 100 * n + s, 60000) for s in range(ncpu)]
            results = [f.result() for f in futs]
        best_res = min(results, key=lambda r: r[0][0])
        print(f"  LGL(q={q}, rho={rho}, T={T}, n={n}): best=(score,deg,cyc)={best_res[0]} (|X|={best_res[1]}) in {time.time()-t0:.1f}s", flush=True)
        if best_res[0][0] == 0 and n < 1 + sum(max(0, rho - i) for i in range(T)):
            print(f"  >>> COUNTEREXAMPLE TO §2 FOUND! bits={best_res[2]}", flush=True)
