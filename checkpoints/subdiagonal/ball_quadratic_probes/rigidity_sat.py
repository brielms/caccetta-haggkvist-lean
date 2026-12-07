"""Rigidity at n = q r + 1 (inspection only).

Asks CP-SAT for a q-free r-out-regular digraph on n = q r + 1 vertices with a pair that is not tight.
INFEASIBLE = every such digraph is pair-tight, which is the Turan form on the slice n = q r + 1.
Symmetry: vertex 0 has out-neighbours 1..r, and the non-tight pair is (0, n - 1); this is no loss, because a
non-tight pair can be renamed (0, w) and w is not an out-neighbour of 0.

Tight (balanced split a = floor(q/2), b = ceil(q/2)): one of the two reaches the other in at most a steps, or
(odd q) each reaches the other in at most b steps.

Usage: python3 rigidity_sat.py [time_limit_seconds_per_case]
"""
import json, sys, time
from ortools.sat.python import cp_model

CASES = [(3, 2), (4, 2), (3, 3), (4, 3), (3, 4), (5, 3), (3, 5), (4, 4), (6, 3), (5, 4)]

def solve(q, r, tlim):
    n = q * r + 1; a = q // 2; hi = q - a; odd = q % 2 == 1
    M = cp_model.CpModel()
    x = {(u, v): M.NewBoolVar("") for u in range(n) for v in range(n) if u != v}
    for u in range(n): M.Add(sum(x[u, v] for v in range(n) if v != u) == r)
    for v in range(1, n): M.Add(x[0, v] == (1 if v <= r else 0))
    R = {(k, u, v): M.NewBoolVar("") for k in range(1, q + 1) for u in range(n) for v in range(n)}
    for u in range(n):
        for v in range(n):
            if u != v: M.AddImplication(x[u, v], R[1, u, v])
            for k in range(1, q):
                M.AddImplication(R[k, u, v], R[k + 1, u, v])
                for w in range(n):
                    if w != u: M.AddBoolOr([x[u, w].Not(), R[k, w, v].Not(), R[k + 1, u, v]])
        M.Add(R[q, u, u] == 0)
    w = n - 1
    M.Add(R[a, 0, w] == 0); M.Add(R[a, w, 0] == 0)
    if odd: M.AddBoolOr([R[hi, 0, w].Not(), R[hi, w, 0].Not()])
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlim; s.parameters.num_search_workers = 8
    t0 = time.time(); st = s.Solve(M)
    adj = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[v for v in range(n) if v != u and s.Value(x[u, v])] for u in range(n)]
    return s.StatusName(st), adj, round(time.time() - t0, 1)

if __name__ == "__main__":
    tlim = float(sys.argv[1]) if len(sys.argv) > 1 else 600.0
    with open("/content/rigidity_sat.jsonl", "a") as f:
        for (q, r) in CASES:
            st, adj, dt = solve(q, r, tlim)
            res = dict(q=q, r=r, n=q * r + 1, status=st, seconds=dt,
                       reading="pair-tight for all" if st == "INFEASIBLE" else
                               ("NON-TIGHT DIGRAPH FOUND" if adj is not None else "undecided"))
            if adj is not None: res["adj"] = adj
            f.write(json.dumps(res) + "\n"); f.flush(); print(json.dumps(res), flush=True)
    print("DONE", flush=True)
