#!/usr/bin/env python3
"""
Exact CP-SAT computation of MAX in-degree variance sum_i (d_in(i) - d)^2 on
4-cycle-saturated, d-out-regular TF digraphs on n = 3d + 2 vertices (d = 2, 3, 4, 5)!
Directly probes Astra Theorem 2 §3.4 (if sup Var(d_in/n) -> 0 along any subsequence, CH(3) holds!).
"""
import time
import numpy as np
from ortools.sat.python import cp_model
from check_3d_plus_1_rigidity import analyze_witness


def max_var_3d_plus_2(d, require_sat=True, time_limit=15.0):
    n = 3 * d + 2
    t0 = time.time()
    m = cp_model.CpModel()
    a = {(i, j): (m.NewConstant(0) if i == j else m.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}
    for i in range(n):
        for j in range(i + 1, n):
            m.Add(a[i, j] + a[j, i] <= 1)
    for i in range(n):
        m.Add(sum(a[i, j] for j in range(n) if j != i) == d)
    # Require positive in-degree >= 1 (necessary for SC)
    dins = []
    for i in range(n):
        di = m.NewIntVar(1, n - 1, f"din_{i}")
        m.Add(di == sum(a[j, i] for j in range(n) if j != i))
        dins.append(di)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                if j != k:
                    m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)
    # Symmetry break: vertex 0 has max in-degree and O(0) = 1..d
    for j in range(1, d + 1):
        m.Add(a[0, j] == 1); m.Add(a[j, 0] == 0)
    for i in range(1, n):
        m.Add(dins[0] >= dins[i])

    if require_sat:
        for i in range(n):
            for j in range(n):
                if i == j: continue
                p2 = []
                for k in range(n):
                    if k == i or k == j: continue
                    w = m.NewBoolVar(f"p2_{i}_{k}_{j}")
                    m.Add(w <= a[i, k]); m.Add(w <= a[k, j])
                    p2.append(w)
                m.Add(a[i, j] + a[j, i] + sum(p2) >= 1)

    # Objective: maximize sum_i (dins[i] - d)^2 via exact integer squares
    sq_terms = []
    for i in range(n):
        diff = m.NewIntVar(-n, n, f"diff_{i}")
        m.Add(diff == dins[i] - d)
        sq = m.NewIntVar(0, n * n, f"sq_{i}")
        m.AddMultiplicationEquality(sq, [diff, diff])
        sq_terms.append(sq)
    m.Maximize(sum(sq_terms))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(m)
    st = solver.StatusName(status)
    dt = time.time() - t0
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        obj = int(round(solver.ObjectiveValue()))
        var_norm = obj / (n ** 3)
        A = np.array([[solver.Value(a[i, j]) for j in range(n)] for i in range(n)], dtype=int)
        print(f"[n=3d+2 MAX VAR: n={n}, d={d}, sat={require_sat}] {st} ({dt:.2f}s) | sum(din-d)^2={obj} | Var(l)={var_norm:.6f}", flush=True)
        analyze_witness(A, f"maxvar_n{n}_d{d}")
    else:
        print(f"[n=3d+2 MAX VAR: n={n}, d={d}, sat={require_sat}] {st} ({dt:.2f}s)", flush=True)


if __name__ == "__main__":
    for d in [2, 3, 4]:
        max_var_3d_plus_2(d, require_sat=True, time_limit=12.0)
