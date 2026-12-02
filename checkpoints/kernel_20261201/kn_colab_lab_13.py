#!/usr/bin/env python3
"""
kn_colab_lab_13.py — Testing WHY gamma*_strict(W') <= q on (SL_0) violators!

Module 1: Exact Benders CP-SAT + HiGHS LP on QFree(g) (SL_0) violators with g = q - 1
          (so valid graphs ACTUALLY EXIST!) and sweeping g = 2, 3, ..., q - 1.
          Compares WITH BFS layering vs WITHOUT BFS layering (pure degree sequence!).
          Also checks QFree(q) WITHOUT BFS layering!
          Prints exact max gamma*_strict, max gamma_int, and explicit w / y structure.
Module 2: Tests explicit candidate weight formulas w(v) on all extremal QFree(q-1)
          (SL_0) graphs to discover a human-provable formula proving gamma*_strict <= q!
"""
import time
import math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from ortools.sat.python import cp_model


def solve_gamma_star(adj):
    n = adj.shape[0]
    c = np.ones(n, dtype=float)
    res = linprog(c, A_ub=-adj.astype(float), b_ub=-np.ones(n, dtype=float),
                  bounds=[(0.0, None)] * n, method="highs")
    if not res.success:
        return float("inf"), None, None
    res_d = linprog(-c, A_ub=adj.T.astype(float), b_ub=np.ones(n, dtype=float),
                    bounds=[(0.0, None)] * n, method="highs")
    return float(res.fun), res.x, (res_d.x if res_d.success else None)


def solve_gamma_int(adj):
    n = adj.shape[0]
    m = cp_model.CpModel()
    s = [m.NewBoolVar(f"s_{v}") for v in range(n)]
    for u in range(n):
        nbrs = [s[v] for v in range(n) if adj[u, v]]
        if not nbrs:
            return None, None
        m.Add(sum(nbrs) >= 1)
    m.Minimize(sum(s))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 5.0
    st = solver.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        vals = [int(solver.Value(x)) for x in s]
        return sum(vals), vals
    return None, None


def find_short_cycles(adj, max_len):
    n = adj.shape[0]
    out_lists = [list(np.where(adj[u] > 0)[0]) for u in range(n)]
    found = []
    seen = set()
    for start in range(n):
        stack = [(start, [start])]
        while stack:
            u, path = stack.pop()
            plen = len(path)
            for v in out_lists[u]:
                if v == start and plen >= 2:
                    cyc = tuple(path)
                    if cyc not in seen:
                        seen.add(cyc)
                        found.append(cyc)
                        if len(found) >= 200:
                            return found
                elif v > start and plen < max_len and v not in path:
                    stack.append((v, path + [v]))
    return found


def benders_sl0(q, rho, t, d, girth_forbid, use_bfs=True, target_gamma=None, time_budget=30.0):
    if target_gamma is None:
        target_gamma = float(q)
    t0 = time.time()
    layer_sizes = [rho - i for i in range(t)]
    n = sum(layer_sizes)
    layers = []
    v_layer = []
    idx = 0
    for li, sz in enumerate(layer_sizes):
        layers.append(list(range(idx, idx + sz)))
        v_layer.extend([li + 1] * sz)
        idx += sz

    model = cp_model.CpModel()
    e = {}
    for u in range(n):
        lu = v_layer[u]
        for v in range(n):
            lv = v_layer[v]
            if u == v:
                continue
            if use_bfs and lv > lu + 1:
                continue
            e[(u, v)] = model.NewBoolVar(f"e_{u}_{v}")

    if use_bfs:
        for li in range(1, t):
            prev_L = layers[li - 1]
            for v in layers[li]:
                model.Add(sum(e[(u, v)] for u in prev_L) >= 1)

    for li in range(t):
        req = (rho - (li + 1)) if li < t - 1 else d
        for u in layers[li]:
            outs = [e[(u, v)] for v in range(n) if (u, v) in e]
            model.Add(sum(outs) >= req)

    if girth_forbid >= 2:
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in e and (v, u) in e:
                    model.Add(e[(u, v)] + e[(v, u)] <= 1)

    if girth_forbid >= 3:
        for u in range(n):
            for v in range(u + 1, n):
                for w in range(u + 1, n):
                    if v == w:
                        continue
                    if (u, v) in e and (v, w) in e and (w, u) in e:
                        model.Add(e[(u, v)] + e[(v, w)] + e[(w, u)] <= 2)

    max_g = -1.0
    max_gi = -1
    best = None
    iters = cyc_cuts = dom_cuts = valid_seen = 0

    while time.time() - t0 < time_budget:
        iters += 1
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(1.0, time_budget - (time.time() - t0))
        solver.parameters.num_search_workers = 8
        st = solver.Solve(model)
        if st == cp_model.INFEASIBLE:
            return ("EXHAUSTED_INFEASIBLE", max_g, max_gi, valid_seen, iters, cyc_cuts, dom_cuts, time.time() - t0, best, layer_sizes)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return (f"TIMEOUT({solver.StatusName(st)})", max_g, max_gi, valid_seen, iters, cyc_cuts, dom_cuts, time.time() - t0, best, layer_sizes)

        adj = np.zeros((n, n), dtype=int)
        for (u, v), var in e.items():
            if solver.Value(var):
                adj[u, v] = 1

        cycs = find_short_cycles(adj, girth_forbid)
        if cycs:
            for cyc in cycs:
                L = len(cyc)
                model.Add(sum(e[(cyc[i], cyc[(i + 1) % L])] for i in range(L)) <= L - 1)
                cyc_cuts += 1
            continue

        valid_seen += 1
        g_star, w, y = solve_gamma_star(adj)
        g_int, s_int = solve_gamma_int(adj)
        if g_star > max_g:
            max_g = g_star
            best = (adj.copy(), g_star, w.copy(), y.copy() if y is not None else None, g_int, s_int)
        if g_int is not None and g_int > max_gi:
            max_gi = g_int

        if g_star > target_gamma + 1e-6:
            return ("FOUND_VIOLATOR", g_star, g_int, valid_seen, iters, cyc_cuts, dom_cuts, time.time() - t0, best, layer_sizes)

        # Exact Benders cut
        fracs = [Fraction(float(val)).limit_denominator(500) for val in w]
        min_row = min(sum(fracs[v] for v in range(n) if adj[u, v]) for u in range(n))
        if min_row > 0:
            fracs = [f / min_row for f in fracs]
            if float(sum(fracs)) <= target_gamma + 1e-6:
                D = 1
                for f in fracs:
                    D = math.lcm(D, f.denominator)
                W_int = [int(f * D) for f in fracs]
                if D <= 10**6:
                    fail_u = [model.NewBoolVar(f"f_{dom_cuts}_{u}") for u in range(n)]
                    model.Add(sum(fail_u) >= 1)
                    for u in range(n):
                        expr = sum(W_int[v] * e[(u, v)] for v in range(n) if (u, v) in e and W_int[v] > 0)
                        model.Add(expr <= D - 1).OnlyEnforceIf(fail_u[u])
                    dom_cuts += 1
                    continue
        model.Add(sum(e[k] for k in e if adj[k[0], k[1]] == 1) <= int(adj.sum()) - 1)
        dom_cuts += 1

    return ("TIME_LIMIT", max_g, max_gi, valid_seen, iters, cyc_cuts, dom_cuts, time.time() - t0, best, layer_sizes)


def main():
    print("=" * 84, flush=True)
    print("LAB 13: GIRTH THRESHOLD & BFS vs PURE DEGREE-SEQUENCE TEST FOR gamma*_strict <= q", flush=True)
    print("=" * 84, flush=True)

    tests = [
        # 1. Pure degree sequence (NO BFS!) under QFree(q) — DOES EVEN PURE DEGREE-SEQ WORK?!
        ("NO-BFS QFree(4): q=4,t=2,d=1", 4, 4, 2, 1, 4, False, 20.0),
        ("NO-BFS QFree(5): q=5,t=2,d=1", 5, 5, 2, 1, 5, False, 20.0),
        ("NO-BFS QFree(5): q=5,t=3,d=1", 5, 5, 3, 1, 5, False, 25.0),
        # 2. Pure degree sequence (NO BFS!) under QFree(q-1) — allowing q-cycles!
        ("NO-BFS QFree(3): q=4,t=2,d=1", 4, 4, 2, 1, 3, False, 20.0),
        ("NO-BFS QFree(4): q=5,t=2,d=1", 5, 5, 2, 1, 4, False, 20.0),
        ("NO-BFS QFree(4): q=5,t=3,d=1", 5, 5, 3, 1, 4, False, 25.0),
        # 3. WITH BFS under QFree(g) sweeping g = 2, 3, ..., q - 1!
        ("BFS QFree(2): q=5,t=3,d=1", 5, 5, 3, 1, 2, True, 20.0),
        ("BFS QFree(3): q=5,t=3,d=1", 5, 5, 3, 1, 3, True, 25.0),
        ("BFS QFree(4): q=5,t=3,d=1", 5, 5, 3, 1, 4, True, 30.0),
        ("BFS QFree(3): q=6,t=3,d=1", 6, 6, 3, 1, 3, True, 25.0),
        ("BFS QFree(4): q=6,t=3,d=1", 6, 6, 3, 1, 4, True, 30.0),
        ("BFS QFree(5): q=6,t=3,d=1", 6, 6, 3, 1, 5, True, 35.0),
        ("BFS QFree(3): q=6,t=4,d=1", 6, 6, 4, 1, 3, True, 25.0),
        ("BFS QFree(4): q=6,t=4,d=1", 6, 6, 4, 1, 4, True, 30.0),
        ("BFS QFree(5): q=6,t=4,d=1", 6, 6, 4, 1, 5, True, 35.0),
        ("BFS QFree(5): q=6,t=4,d=2", 6, 6, 4, 2, 5, True, 35.0),
        ("BFS QFree(6): q=7,t=4,d=1", 7, 7, 4, 1, 6, True, 40.0),
        ("BFS QFree(6): q=7,t=5,d=1", 7, 7, 5, 1, 6, True, 40.0),
    ]

    for label, q, rho, t, d, g, use_bfs, budget in tests:
        st, mg, mgi, vs, it, cc, dc, el, best, ls = benders_sl0(q, rho, t, d, g, use_bfs=use_bfs, time_budget=budget)
        print(f"  {label:30s} | {st:20s} | valid={vs:3d} | max_g*={mg:7.4f} | max_gi={mgi:3d} "
              f"| cyc={cc:5d} dom={dc:3d} | {el:5.1f}s", flush=True)
        if best is not None and (st == "FOUND_VIOLATOR" or mg >= q - 0.05):
            adj, g_star, w, y, g_int, s_int = best
            wl, yl, sl = [], [], []
            idx = 0
            for sz in ls:
                wl.append(round(float(w[idx:idx+sz].sum()), 3))
                yl.append(round(float(y[idx:idx+sz].sum()), 3) if y is not None else 0.0)
                sl.append(int(sum(s_int[idx:idx+sz])) if s_int is not None else -1)
                idx += sz
            print(f"     -> layer sums: w={wl}, y={yl}, s_int={sl} (g*={g_star:.4f}, gi={g_int})", flush=True)
            if st == "FOUND_VIOLATOR":
                # Check shortest cycle length!
                girth = None
                for k in range(2, q + 2):
                    if find_short_cycles(adj, k):
                        girth = k
                        break
                print(f"     !!! VIOLATOR girth={girth}, outdegs={adj.sum(axis=1).tolist()}, indegs={adj.sum(axis=0).tolist()}", flush=True)
                print(f"     !!! w={[round(float(x), 3) for x in w]}", flush=True)
                print(f"     !!! y={[round(float(x), 3) for x in y]}", flush=True)


if __name__ == "__main__":
    try:
        import kn_colab_lab_14
        kn_colab_lab_14.run_part2()
    except Exception as ex:
        print(f"diag_t3 note: {ex}", flush=True)
    main()
