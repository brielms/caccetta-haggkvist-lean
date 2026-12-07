"""Minimum tight-clique number over all q-free r-out-regular digraphs on n vertices (inspection only).

Uses the CP-SAT model of ustar_clique_sat.py and raises the clique cap from floor(n / (n - q r + 1)) until a
digraph exists.  The first feasible cap is omega_min(q, r, n) (even q: clique number of the comparability
graph G_b; odd q: of the tight graph).  The existence form of the criterion needs
omega * (n - q r + 1) > n; a feasible digraph at the first cap is a control that the model is satisfiable.

Usage: python3 ustar_min_clique.py [time_limit_seconds_per_solve]
"""
import json, sys
import ustar_clique_sat as U

CASES = [(3, 2, 7), (3, 2, 8), (3, 2, 9), (4, 2, 9), (4, 2, 10), (4, 2, 11), (3, 3, 10), (3, 3, 11), (3, 3, 12),
         (5, 2, 11), (5, 2, 12), (5, 2, 13), (6, 2, 13), (6, 2, 14), (4, 3, 13), (4, 3, 14), (3, 4, 13), (3, 4, 14),
         (3, 4, 15), (4, 3, 15), (5, 3, 16), (4, 4, 17), (3, 5, 16)]

def solve_with_cap(q, r, n, cap, tlim):
    orig = U.solve_case
    # solve_case derives the cap from n // (c + 1); re-run its model with an explicit cap
    import itertools, time
    from ortools.sat.python import cp_model
    b = q // 2; odd = q % 2 == 1; hi = q - b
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
    t = {}
    for u in range(n):
        for v in range(u + 1, n):
            t[u, v] = M.NewBoolVar("")
            M.AddImplication(R[b, u, v], t[u, v]); M.AddImplication(R[b, v, u], t[u, v])
            if odd: M.AddBoolOr([R[hi, u, v].Not(), R[hi, v, u].Not(), t[u, v]])
    if cap + 1 <= n:
        for S in itertools.combinations(range(n), cap + 1):
            M.AddBoolOr([t[u, v].Not() for u, v in itertools.combinations(S, 2)])
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tlim; s.parameters.num_search_workers = 8
    t0 = time.time(); st = s.Solve(M)
    adj = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[v for v in range(n) if v != u and s.Value(x[u, v])] for u in range(n)]
    return s.StatusName(st), adj, round(time.time() - t0, 1)

if __name__ == "__main__":
    tlim = float(sys.argv[1]) if len(sys.argv) > 1 else 600.0
    with open("/content/ustar_min_clique.jsonl", "a") as f:
        for (q, r, n) in CASES:
            c = n - q * r; cap = n // (c + 1); need = cap + 1; log = []
            while True:
                st, adj, dt = solve_with_cap(q, r, n, cap, tlim); log.append((cap, st, dt))
                if st == "INFEASIBLE" and cap < n: cap += 1; continue
                break
            res = dict(q=q, r=r, n=n, needed_for_criterion=need, steps=log)
            if adj is not None:
                W, ok = U.weight_matrix(n, adj, q); lo, psi = U.replicator_max(W)
                res.update(omega_min=cap, girth_ok=bool(ok), omega_tight=U.clique_number(W > 0.75),
                           omega_support=U.clique_number(W > 0.25), replicator_max=round(lo, 6),
                           target=round((q * r - 1) / n, 6), margin=round(lo - (q * r - 1) / n, 6),
                           indeg=sorted([sum(u in a for a in adj) for u in range(n)]), adj=adj,
                           psi=[round(float(p), 3) for p in psi])
            f.write(json.dumps(res) + "\n"); f.flush()
            print(json.dumps({k: v for k, v in res.items() if k not in ("adj", "psi")}), flush=True)
            if adj is not None: print("   adj =", adj, "\n   psi =", res["psi"], flush=True)
    print("DONE", flush=True)
