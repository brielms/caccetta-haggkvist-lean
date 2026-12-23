#!/usr/bin/env python3
"""Resolve the sole remaining n=19 (d=6, z=1) case: O(0) contains a 4-cycle 1->2->3->4->1."""
import time
import numpy as np
from ortools.sat.python import cp_model
from check_3d_plus_1_rigidity import analyze_witness


def solve_n19_c4(require_sat=False, forbid_balanced=False, time_limit=45.0):
    d, z, n = 6, 1, 19
    t0 = time.time()
    m = cp_model.CpModel()
    a = {(i, j): (m.NewConstant(0) if i == j else m.NewBoolVar(f"a_{i}_{j}")) for i in range(n) for j in range(n)}
    for i in range(n):
        for j in range(i + 1, n):
            m.Add(a[i, j] + a[j, i] <= 1)

    O0 = list(range(1, 7))
    I0 = list(range(7, 14))
    G0 = list(range(14, 19))

    for j in O0:
        m.Add(a[0, j] == 1); m.Add(a[j, 0] == 0)
    for j in I0:
        m.Add(a[0, j] == 0); m.Add(a[j, 0] == 1)
    for j in G0:
        m.Add(a[0, j] == 0); m.Add(a[j, 0] == 0)
    for i in O0:
        for j in I0:
            m.Add(a[i, j] == 0)

    for i in range(n):
        m.Add(sum(a[i, j] for j in range(n) if j != i) == d)
    for i in range(1, n):
        m.Add(sum(a[j, i] for j in range(n) if j != i) <= d + z)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                if j != k:
                    m.Add(a[i, j] + a[j, k] + a[k, i] <= 2)

    # Pin 4-cycle 1->2->3->4->1 and its forced non-diagonals
    m.Add(a[1, 2] == 1); m.Add(a[2, 3] == 1); m.Add(a[3, 4] == 1); m.Add(a[4, 1] == 1)
    m.Add(a[1, 3] == 0); m.Add(a[3, 1] == 0); m.Add(a[2, 4] == 0); m.Add(a[4, 2] == 0)

    # Lossless symmetry breaking on {5, 6}: out-deg of 5 inside O0 >= out-deg of 6 inside O0
    m.Add(sum(a[5, j] for j in O0 if j != 5) >= sum(a[6, j] for j in O0 if j != 6))
    # Order G0 by in-degree from O0, I0 by in-degree from G0
    for idx in range(len(G0) - 1):
        m.Add(sum(a[u, G0[idx]] for u in O0) >= sum(a[u, G0[idx + 1]] for u in O0))
    for idx in range(len(I0) - 1):
        m.Add(sum(a[g, I0[idx]] for g in G0) >= sum(a[g, I0[idx + 1]] for g in G0))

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

    if forbid_balanced:
        for i in range(1, n):
            din = sum(a[j, i] for j in range(n) if j != i)
            b = m.NewBoolVar(f"hi_{i}")
            m.Add(din >= d + 1).OnlyEnforceIf(b)
            m.Add(din <= d - 1).OnlyEnforceIf(b.Not())

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(m)
    print(f"[n=19 C4 sat={require_sat} nobal={forbid_balanced}] -> {solver.StatusName(status)} ({time.time()-t0:.2f}s)", flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A = np.array([[solver.Value(a[i, j]) for j in range(n)] for i in range(n)], dtype=int)
        return analyze_witness(A, f"n19_c4_sat{require_sat}_nobal{forbid_balanced}")
    return None


if __name__ == "__main__":
    # First test SATURATED (what Astra Thm 2 uses!), then unconstrained!
    w1 = solve_n19_c4(require_sat=True, forbid_balanced=False, time_limit=30.0)
    w2 = solve_n19_c4(require_sat=False, forbid_balanced=False, time_limit=35.0)
    if w1 is not None or w2 is not None:
        solve_n19_c4(require_sat=False, forbid_balanced=True, time_limit=25.0)
