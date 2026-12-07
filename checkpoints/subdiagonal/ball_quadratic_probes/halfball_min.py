"""Exact minimum of the half-ball total over q-free r-out-regular digraphs on n vertices (inspection only).

T(D) = sum_u (|reach(u, a)| + |reach(u, b)|),  a = floor(q/2), b = q - a.
Pair law:  T <= n (n - 1).   Uniform criterion:  T > n (q r - 1)  =>  q r < n.
Q(1) = T / (2n) - q r / 2 and c = n - q r - 1.  The table prints  deficit = n q r - T  next to  c * n:
the compensated uniform inequality  n q r - T <= mu * c * n  (any fixed mu) still forces n >= q r + 1,
and at n = q r + 1 it says every pair is tight.

Usage: python3 halfball_min.py [time_limit_seconds_per_case]
"""
import json, sys, time
from ortools.sat.python import cp_model

# r = 2 is settled by the degree-two ball growth theorem (deficit 0 for every n); informative cases first.
CASES = [(3, 2, 7), (3, 2, 8), (4, 2, 9), (4, 2, 10), (3, 3, 10), (3, 3, 11), (3, 4, 13), (3, 4, 14), (3, 4, 15),
         (4, 3, 13), (4, 3, 14), (3, 4, 16), (4, 3, 15), (3, 3, 12), (5, 3, 16), (3, 5, 16), (3, 5, 17), (4, 4, 17),
         (5, 2, 11), (5, 2, 12), (6, 2, 13), (6, 2, 14)]

def solve(q, r, n, tlim):
    a = q // 2; b = q - a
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
    M.Minimize(sum(R[a, u, v] + R[b, u, v] for u in range(n) for v in range(n) if u != v))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlim; s.parameters.num_search_workers = 8
    t0 = time.time(); st = s.Solve(M)
    out = dict(q=q, r=r, n=n, c=n - q * r - 1, status=s.StatusName(st), seconds=round(time.time() - t0, 1))
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[v for v in range(n) if v != u and s.Value(x[u, v])] for u in range(n)]
        # recompute T from the digraph itself
        def reach(u, k):
            seen = set(); fr = {u}
            for _ in range(k):
                fr = {w for y in fr for w in adj[y]}; seen |= fr
            return seen
        T = sum(len(reach(u, a)) + len(reach(u, b)) for u in range(n))
        per = sorted(len(reach(u, a)) + len(reach(u, b)) for u in range(n))
        out.update(T=T, bound=int(round(s.BestObjectiveBound())), pair_cap=n * (n - 1), deficit=n * q * r - T,
                   c_times_n=(n - q * r - 1) * n, Q1=round(T / (2 * n) - q * r / 2, 4), per_vertex=per,
                   indeg=sorted(sum(u in A for A in adj) for u in range(n)), adj=adj)
    return out

if __name__ == "__main__":
    tlim = float(sys.argv[1]) if len(sys.argv) > 1 else 600.0
    with open("/content/halfball_min.jsonl", "a") as f:
        for (q, r, n) in CASES:
            res = solve(q, r, n, tlim); f.write(json.dumps(res) + "\n"); f.flush()
            print(json.dumps({k: v for k, v in res.items() if k != "adj"}), flush=True)
            if "adj" in res: print("   adj =", res["adj"], flush=True)
    print("DONE", flush=True)
