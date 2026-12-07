"""Turan form of the criterion for even q = 2b (inspection only).

G_b(D) = graph on V with u ~ w when one of them reaches the other in at most b steps.  For even q the kernel of
the quadratic criterion is the adjacency matrix of G_b, so by Motzkin-Straus

    max_psi Q(psi) >= 0      <=>      omega(G_b) * (n - q r) >= n.

For q = 2 this is Turan's theorem for an oriented graph with n r arcs.  This script asks CP-SAT for a q-free
r-out-regular digraph on n vertices whose G_b has no clique of size ceil(n / (n - q r)).  INFEASIBLE = the
Turan form holds for that (q, r, n).  Out-regular is no loss: deleting arcs only removes edges of G_b.

Usage: python3 turan_form_sat.py [time_limit_seconds_per_case]
"""
import json, sys
import ustar_min_clique as M

# r <= 2 is a theorem (turan_form_degree_one / _two in BallQuadratic.lean); these are the first open rows.
# Odd q with n = q r + 1 is included as the rigidity test "all pairs tight" (need = n).
CASES = [(4, 2, 10), (4, 2, 11), (4, 3, 13), (3, 4, 13), (4, 3, 14), (4, 3, 15), (4, 3, 16), (4, 3, 17),
         (3, 5, 16), (5, 3, 16), (4, 4, 17), (6, 3, 19), (4, 4, 18), (6, 3, 20)]

if __name__ == "__main__":
    tlim = float(sys.argv[1]) if len(sys.argv) > 1 else 1200.0
    with open("/content/turan_form_sat.jsonl", "a") as f:
        for (q, r, n) in CASES:
            need = -(-n // (n - q * r))            # ceil(n / (n - q r))
            st, adj, dt = M.solve_with_cap(q, r, n, need - 1, tlim)
            res = dict(q=q, r=r, n=n, clique_needed=need, trivial_bound=q // 2 + 1, status=st, seconds=dt)
            if adj is not None: res["adj"] = adj
            f.write(json.dumps(res) + "\n"); f.flush(); print(json.dumps(res), flush=True)
    print("DONE", flush=True)
