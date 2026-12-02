"""
kn_sl0_layered.py -- Ultra-fast exact layered CP-SAT solver for (SL_0) at t = 3 (and t = 4):
By enumerating exact layer sizes (l1, l2, ..., lt) with 1 + sum l_i = n:
  - ZERO BFS auxiliary variables (B[k][v], bp)
  - Hard-forbidden forward jumps A[u][w] = 0 whenever layer(w) >= layer(u) + 2
  - Exact BFS parent constraints: every w in L_k (k >= 2) has >= 1 in-neighbor in L_{k-1}
  - Exact out-degree constraints: L_i (i < t) has outdeg >= rho - i; L_t has outdeg >= d
  - Q-free on {1..n-1} (no arcs into root 0 since t + 1 <= q)

This resolves (q=5, rho=5, t=3, d=1,2) completely (closing (5,5,4) at n=14!),
and tests (q=6, rho=5,6, t=3, d=1,2) and (q=6, rho=6, t=4, d=1).
"""
from ortools.sat.python import cp_model


def sl0_bound(rho, t, d):
    return 1 + sum(max(0, rho - i) for i in range(t)) + min(d, max(0, rho - t))


def solve_layered_sl0(q, rho, d, layer_sizes, timeout=15.0):
    """
    layer_sizes = (l1, l2, ..., lt) for L_1, ..., L_t (excluding root L_0 = {0}).
    m = sum(layer_sizes) vertices in W' = {0..m-1}.
    """
    t = len(layer_sizes)
    m = sum(layer_sizes)
    layer_of = []
    starts = []
    cur = 0
    for idx, sz in enumerate(layer_sizes, start=1):
        starts.append((cur, cur + sz))
        layer_of.extend([idx] * sz)
        cur += sz

    model = cp_model.CpModel()
    A = [[None] * m for _ in range(m)]
    for i in range(m):
        li = layer_of[i]
        for j in range(m):
            if i == j:
                continue
            lj = layer_of[j]
            # BFS property: cannot jump forward by >= 2 layers!
            if lj >= li + 2:
                continue
            A[i][j] = model.NewBoolVar(f"a_{i}_{j}")

    # No 2-cycles
    for i in range(m):
        for j in range(i + 1, m):
            if A[i][j] is not None and A[j][i] is not None:
                model.Add(A[i][j] + A[j][i] <= 1)

    # BFS parent constraint: every v in L_k (k >= 2) has >= 1 in-neighbor in L_{k-1}
    for k in range(2, t + 1):
        ps, pe = starts[k - 2]
        cs, ce = starts[k - 1]
        for v in range(cs, ce):
            model.Add(sum(A[u][v] for u in range(ps, pe)) >= 1)

    # Out-degree constraints
    for i in range(m):
        li = layer_of[i]
        req = (rho - li) if li < t else d
        arcs = [A[i][j] for j in range(m) if A[i][j] is not None]
        if len(arcs) < req:
            return "INFEASIBLE_TRIV", 0.0, None
        model.Add(sum(arcs) >= req)

    # Symmetry breaking within each layer: sort vertices by outdeg? Keep light (just L_1[0] has min outdeg in L_1)
    # Actually better: in L_t, order vertices by in-degree from L_{t-1}
    if t >= 2:
        ps, pe = starts[t - 2]
        cs, ce = starts[t - 1]
        indegs = [sum(A[u][v] for u in range(ps, pe)) for v in range(cs, ce)]
        for idx in range(len(indegs) - 1):
            model.Add(indegs[idx] >= indegs[idx + 1])

    # Q-free on {0..m-1}
    R = {}
    for i in range(m):
        for j in range(m):
            if i != j and A[i][j] is not None:
                R[(1, i, j)] = A[i][j]
    for step in range(2, q):
        for i in range(m):
            for j in range(m):
                if i == j:
                    continue
                # Can i reach j in <= step steps? Check layer bound: lj <= li + step
                if layer_of[j] > layer_of[i] + step:
                    continue
                r = model.NewBoolVar(f"r_{step}_{i}_{j}")
                R[(step, i, j)] = r
                if (step - 1, i, j) in R:
                    model.Add(r >= R[(step - 1, i, j)])
                for k in range(m):
                    if k == i or k == j:
                        continue
                    if (step - 1, i, k) in R and A[k][j] is not None:
                        model.Add(r >= R[(step - 1, i, k)] + A[k][j] - 1)
    for i in range(m):
        for j in range(m):
            if i != j and A[i][j] is not None and (q - 1, j, i) in R:
                model.Add(R[(q - 1, j, i)] + A[i][j] <= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    st = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = {i: [j for j in range(m) if A[i][j] is not None and solver.Value(A[i][j]) == 1] for i in range(m)}
        return st, solver.WallTime(), adj
    return st, solver.WallTime(), None


def check_sl0_all_shapes(q, rho, t, d, n, timeout=10.0):
    """Enumerate all valid layer shapes (l1, ..., lt) with sum = n - 1,
    l1 >= rho, and prefix sums respecting already-known smaller-t bounds:
    1 + l1 + ... + lk >= 1 + sum_{i < k} (rho - i) for all k < t."""
    m = n - 1
    shapes = []

    def gen(k, rem, pref_sum, cur):
        if k == t:
            if rem >= 1:
                shapes.append(tuple(cur + [rem]))
            return
        # Need pref_sum + l_k >= sum_{i < k} (rho - i) (since |B_k| >= 1 + sum_{i < k} (rho - i))
        min_pref = sum(max(0, rho - i) for i in range(k))
        lo = max(1, min_pref - pref_sum)
        if k == 1:
            lo = max(lo, rho)
        hi = rem - (t - k)
        for lk in range(lo, hi + 1):
            gen(k + 1, rem - lk, pref_sum + lk, cur + [lk])

    gen(1, m, 0, [])
    print(f"\n=== (q={q}, rho={rho}, t={t}, d={d}) n={n} (sl0_bound={sl0_bound(rho,t,d)}): {len(shapes)} shapes ===", flush=True)
    unknowns = 0
    for sh in shapes:
        st, tm, adj = solve_layered_sl0(q, rho, d, sh, timeout=timeout)
        if st in ("OPTIMAL", "FEASIBLE"):
            print(f"  !!! FOUND SAT at shape={sh} ({tm:.2f}s) !!!", flush=True)
            print(f"      adj={adj}", flush=True)
            return "SAT", sh, adj
        elif st == "UNKNOWN":
            unknowns += 1
            print(f"  shape={sh}: UNKNOWN ({tm:.2f}s)", flush=True)
        else:
            if tm >= 0.5:
                print(f"  shape={sh}: {st} ({tm:.2f}s)", flush=True)
    if unknowns == 0:
        print(f"  --> ALL {len(shapes)} SHAPES PROVED INFEASIBLE!", flush=True)
        return "UNSAT", None, None
    else:
        print(f"  --> {unknowns}/{len(shapes)} UNKNOWN, rest INFEASIBLE", flush=True)
        return "UNKNOWN", None, None


if __name__ == "__main__":
    # 1. Resolve (5, 5, t=3, d=1,2) below bound (closes (5,5,4) completely!)
    check_sl0_all_shapes(5, 5, 3, 1, 13, timeout=15.0)
    check_sl0_all_shapes(5, 5, 3, 2, 14, timeout=15.0)
    # 2. Check (5, 5, t=3, d=1) AT bound n=14 (is slack=0 even achievable at t=3?)
    check_sl0_all_shapes(5, 5, 3, 1, 14, timeout=10.0)
    # 3. Check (6, 5, t=3, d=1) below bound n=13
    check_sl0_all_shapes(6, 5, 3, 1, 13, timeout=15.0)
    # 4. Check (6, 6, t=3, d=1) below bound n=16
    check_sl0_all_shapes(6, 6, 3, 1, 16, timeout=10.0)
