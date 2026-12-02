"""
kn_inspect_sc.py -- Fast layered check of strongly connected core K for (q=4, rho=4, T=3)
and also check (q=5, rho=4, T=4) at |K|=10, 11.
"""
from ortools.sat.python import cp_model


def solve_layered_sc(q, rho, T, layer_sizes, timeout=15.0):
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
            if lj >= li + 2:
                continue
            A[i][j] = model.NewBoolVar(f"a_{i}_{j}")

    for i in range(m):
        for j in range(i + 1, m):
            if A[i][j] is not None and A[j][i] is not None:
                model.Add(A[i][j] + A[j][i] <= 1)

    # BFS parent constraints
    for k in range(2, t + 1):
        ps, pe = starts[k - 2]
        cs, ce = starts[k - 1]
        for v in range(cs, ce):
            model.Add(sum(A[u][v] for u in range(ps, pe)) >= 1)

    # Out-degree constraints: L_i (i < T) has outdeg >= rho - i; L_T has outdeg >= 1 (SC!)
    for i in range(m):
        li = layer_of[i]
        req = max(1, rho - li) if li < T else 1
        arcs = [A[i][j] for j in range(m) if A[i][j] is not None]
        if len(arcs) < req:
            return "INFEASIBLE_TRIV", 0.0, None
        model.Add(sum(arcs) >= req)

    # Strongly connected via in/out arborescences rooted at 0
    d_out = [model.NewConstant(0)] + [model.NewIntVar(1, m - 1, f"do_{v}") for v in range(1, m)]
    d_in = [model.NewConstant(0)] + [model.NewIntVar(1, m - 1, f"di_{v}") for v in range(1, m)]
    for v in range(1, m):
        ps = []
        for u in range(m):
            if u != v and A[u][v] is not None:
                p = model.NewBoolVar(f"po_{u}_{v}")
                model.Add(p <= A[u][v])
                model.Add(d_out[v] >= d_out[u] + 1).OnlyEnforceIf(p)
                ps.append(p)
        model.Add(sum(ps) == 1)
        cs = []
        for w in range(m):
            if w != v and A[v][w] is not None:
                c = model.NewBoolVar(f"pi_{v}_{w}")
                model.Add(c <= A[v][w])
                model.Add(d_in[v] >= d_in[w] + 1).OnlyEnforceIf(c)
                cs.append(c)
        model.Add(sum(cs) == 1)

    # Q-free
    R = {}
    for i in range(m):
        for j in range(m):
            if i != j and A[i][j] is not None:
                R[(1, i, j)] = A[i][j]
    for step in range(2, q):
        for i in range(m):
            for j in range(m):
                if i == j or layer_of[j] > layer_of[i] + step:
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


def check_sc(q, rho, T, m):
    # Enumerate shapes (l1, ..., lT) with l1 >= rho, sum = m (allowing trailing 0s by smaller t <= T)
    shapes = []
    for t in range(1, T + 1):
        def gen(k, rem, cur):
            if k == t:
                if rem >= 1:
                    shapes.append(tuple(cur + [rem]))
                return
            lo = rho if k == 1 else 1
            for lk in range(lo, rem - (t - k) + 1):
                gen(k + 1, rem - lk, cur + [lk])
        gen(1, m, [])
    print(f"\nSC Core (q={q}, rho={rho}, T={T}) |K|={m} ({len(shapes)} shapes):", flush=True)
    unk = 0
    for sh in shapes:
        st, tm, adj = solve_layered_sc(q, rho, T, sh, timeout=8.0)
        if st in ("OPTIMAL", "FEASIBLE"):
            print(f"  SAT at shape={sh} ({tm:.2f}s): adj={adj}", flush=True)
            return "SAT", sh, adj
        elif st == "UNKNOWN":
            unk += 1
            print(f"  shape={sh}: UNKNOWN ({tm:.2f}s)", flush=True)
    if unk == 0:
        print(f"  --> ALL {len(shapes)} SHAPES INFEASIBLE!", flush=True)
        return "UNSAT", None, None
    return "UNKNOWN", None, None


if __name__ == "__main__":
    for m in (9, 10, 11):
        res = check_sc(4, 4, 3, m)
        if res[0] == "SAT":
            break
    for m in (10, 11, 12):
        res = check_sc(5, 4, 4, m)
        if res[0] == "SAT":
            break
