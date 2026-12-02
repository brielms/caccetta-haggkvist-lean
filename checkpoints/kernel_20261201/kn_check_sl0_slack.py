"""
Check exact minimum order n_min of (SL_0) at:
  (4, 4, t=2, d=1): sl0_bound=9
  (5, 4, t=2, d=1): sl0_bound=9
  (5, 5, t=2, d=1): sl0_bound=11
  (5, 4, t=3, d=1): sl0_bound=11
  (5, 5, t=3, d=1): sl0_bound=14 (check n=14!)
  (6, 4, t=3, d=1): sl0_bound=11
"""
import time
from ortools.sat.python import cp_model


def solve_sl0(q, rho, t, d, n, time_limit=20.0):
    m = cp_model.CpModel()
    A = [[m.NewBoolVar(f"a_{u}_{v}") if u != v else None for v in range(n)] for u in range(n)]
    # Root 0 has no in-neighbors (t <= q - 2 < q)
    for u in range(1, n):
        m.Add(A[u][0] == 0)

    # QFree on {1..n-1}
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

    # BFS dist from 0: D[i][u] = 1 iff dist(0, u) <= i (i = 0..t)
    D = {}
    for u in range(n):
        D[(0, u)] = m.NewConstant(1 if u == 0 else 0)
    for i in range(1, t + 1):
        for u in range(n):
            if u == 0:
                D[(i, u)] = m.NewConstant(1)
            elif i == 1:
                D[(1, u)] = A[0][u]
            else:
                dv = m.NewBoolVar(f"d_{i}_{u}")
                D[(i, u)] = dv
                m.AddImplication(D[(i - 1, u)], dv)
                for w in range(1, n):
                    if w != u:
                        m.AddBoolOr([D[(i - 1, w)].Not(), A[w][u].Not(), dv])
                # Also if u is in ball(0, i) and not in ball(0, i-1), wait:
                # For soundness, we only need D[i][u] >= (dist <= i), AND everyone in ball(0, t):
                # To ensure u truly IS in ball(0, t), require a parent chain for u in {1..n-1}!
    # Actually enforce exact BFS layers L[u] in 0..t! Much faster and 100% exact!
    L = [m.NewIntVar(0 if u == 0 else 1, 0 if u == 0 else t, f"L_{u}") for u in range(n)]
    # L[v] <= L[u] + 1 whenever A[u][v]
    for u in range(n):
        for v in range(1, n):
            if u != v:
                m.Add(L[v] <= L[u] + 1).OnlyEnforceIf(A[u][v])
    # Every v >= 1 has a parent u with A[u][v] and L[u] == L[v] - 1
    for v in range(1, n):
        pars = []
        for u in range(n):
            if u != v:
                b = m.NewBoolVar(f"par_{u}_{v}")
                m.AddImplication(b, A[u][v])
                m.Add(L[v] == L[u] + 1).OnlyEnforceIf(b)
                pars.append(b)
        m.AddBoolOr(pars)

    # Symmetry breaking: L[1] <= L[2] <= ... <= L[n-1]
    for u in range(1, n - 1):
        m.Add(L[u] <= L[u + 1])

    # Out-degree constraints
    m.Add(sum(A[0][v] for v in range(1, n)) >= rho)
    for u in range(1, n):
        od = sum(A[u][v] for v in range(1, n) if v != u)
        m.Add(od >= d)
        for i in range(1, t):
            bi = m.NewBoolVar(f"isL_{u}_{i}")
            m.Add(L[u] == i).OnlyEnforceIf(bi)
            m.Add(L[u] != i).OnlyEnforceIf(bi.Not())
            m.Add(od >= rho - i).OnlyEnforceIf(bi)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    st = solver.Solve(m)
    dt = time.time() - t0
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        ls = [solver.Value(L[u]) for u in range(n)]
        counts = [ls.count(i) for i in range(t + 1)]
        return f"SAT layers={counts}", dt
    elif st == cp_model.INFEASIBLE:
        return "UNSAT", dt
    else:
        return "TIMEOUT", dt


if __name__ == "__main__":
    tests = [
        (4, 4, 2, 1, 9),
        (4, 4, 2, 1, 10),
        (5, 4, 2, 1, 9),
        (5, 4, 2, 1, 10),
        (5, 5, 2, 1, 11),
        (5, 5, 2, 1, 12),
        (5, 4, 3, 1, 11),
        (5, 4, 3, 1, 12),
        (5, 5, 3, 1, 14),
        (5, 5, 3, 1, 15),
    ]
    for q, rho, t, d, n in tests:
        bound = 1 + sum(max(0, rho - i) for i in range(t)) + min(d, max(0, rho - t))
        res, dt = solve_sl0(q, rho, t, d, n, time_limit=15.0)
        print(f"(q={q}, rho={rho}, t={t}, d={d}) n={n} (sl0_bound={bound}, slack={n-bound:+d}): {res} ({dt:.2f}s)")
