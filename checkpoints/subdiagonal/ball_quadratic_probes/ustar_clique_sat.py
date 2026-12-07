"""Exact small-case test of the existence form of the ball-quadratic criterion (inspection only).

Existence form (U*): every q-free digraph with all out-degrees >= r on n vertices has a weight psi >= 0 with
    n * psi^T (A_sym + A_sym^T) psi > (q r - 1) (sum psi)^2 .
Even q = 2b:  A_sym + A_sym^T is the adjacency matrix of G_b (u ~ w iff one reaches the other within b steps),
so by Motzkin-Straus U* <=> omega(G_b) * (n - q r + 1) > n.
Odd q = 2b + 1: W = A_sym + A_sym^T has entries in {0, 1/2, 1}; W = 1 exactly on the 'tight' pairs
(dist(u,w) <= b one way, or dist = b + 1 both ways).  omega(tight) * (n - q r + 1) > n is sufficient for U*,
so a counterexample to U* needs omega(tight) <= n / (n - q r + 1).

For each case (q, r, n) CP-SAT decides: is there a q-free r-out-regular digraph on n vertices whose
(comparability / tight) graph has clique number <= m = floor(n / (n - q r + 1))?
INFEASIBLE  => U* holds for every q-free digraph of min out-degree >= r on n vertices (deleting arcs only
               shrinks the graph, so out-regular is the worst case).
FEASIBLE    => for even q a counterexample to U*; for odd q a candidate, whose true optimum is then bounded.

Usage: python3 ustar_clique_sat.py [time_limit_seconds_per_case]
"""
import itertools, json, sys, time
import numpy as np
from ortools.sat.python import cp_model


def dist_matrix(n, adj, cap):
    INF = cap + 1
    d = np.full((n, n), INF, dtype=np.int64)
    for s in range(n):
        seen = {s: 0}; frontier = [s]; k = 0
        while frontier and k < cap:
            k += 1; nxt = []
            for u in frontier:
                for v in adj[u]:
                    if v not in seen:
                        seen[v] = k; nxt.append(v)
                    if v == s and d[s, s] == INF: d[s, s] = k
            frontier = nxt
        for v, k in seen.items():
            if v != s: d[s, v] = k
    return d


def weight_matrix(n, adj, q):
    b = q // 2; hi = q - b
    d = dist_matrix(n, adj, q)
    A = 0.5 * ((d >= 1) & (d <= b)) + 0.5 * ((d >= 1) & (d <= hi))
    np.fill_diagonal(A, 0.0)
    girth_ok = all(d[s, s] > q for s in range(n))
    return A + A.T, girth_ok


def replicator_max(W, starts=200, iters=4000, seed=0):
    rng = np.random.default_rng(seed); n = W.shape[0]; best = 0.0; arg = None
    for s in range(starts):
        p = np.ones(n) / n if s == 0 else rng.dirichlet(np.ones(n) * rng.choice([0.2, 1.0, 5.0]))
        for _ in range(iters):
            g = W @ p; val = p @ g
            if val <= 0: break
            new = p * g / val
            if np.abs(new - p).sum() < 1e-13: p = new; break
            p = new
        val = float(p @ W @ p)
        if val > best: best, arg = val, p.copy()
    return best, arg


def clique_number(M):
    n = M.shape[0]; best = 0
    nb = [set(np.flatnonzero(M[i])) for i in range(n)]
    def bk(R, P, X):
        nonlocal best
        if not P and not X: best = max(best, len(R)); return
        if len(R) + len(P) <= best: return
        piv = max(P | X, key=lambda u: len(P & nb[u]))
        for v in list(P - nb[piv]):
            bk(R | {v}, P & nb[v], X & nb[v]); P = P - {v}; X = X | {v}
    bk(set(), set(range(n)), set())
    return best


def solve_case(q, r, n, tlim):
    c = n - q * r; assert c >= 1
    m = n // (c + 1)               # counterexample needs clique number <= m
    b = q // 2; odd = q % 2 == 1
    M = cp_model.CpModel()
    x = {(u, v): M.NewBoolVar(f"x{u}_{v}") for u in range(n) for v in range(n) if u != v}
    for u in range(n):
        M.Add(sum(x[u, v] for v in range(n) if v != u) == r)
    for v in range(1, n):          # relabel: out-neighbours of 0 are 1..r
        M.Add(x[0, v] == (1 if v <= r else 0))
    R = {}
    for k in range(1, q + 1):
        for u in range(n):
            for v in range(n):
                R[k, u, v] = M.NewBoolVar(f"R{k}_{u}_{v}")
    for u in range(n):
        for v in range(n):
            if u != v: M.AddImplication(x[u, v], R[1, u, v])
            for k in range(1, q):
                M.AddImplication(R[k, u, v], R[k + 1, u, v])
                for w in range(n):
                    if w != u:
                        M.AddBoolOr([x[u, w].Not(), R[k, w, v].Not(), R[k + 1, u, v]])
        M.Add(R[q, u, u] == 0)
    hi = q - b
    t = {}
    for u in range(n):
        for v in range(u + 1, n):
            t[u, v] = M.NewBoolVar(f"t{u}_{v}")
            M.AddImplication(R[b, u, v], t[u, v]); M.AddImplication(R[b, v, u], t[u, v])
            if odd:
                M.AddBoolOr([R[hi, u, v].Not(), R[hi, v, u].Not(), t[u, v]])
    nsub = 0
    if m + 1 <= n:
        for S in itertools.combinations(range(n), m + 1):
            M.AddBoolOr([t[u, v].Not() for u, v in itertools.combinations(S, 2)]); nsub += 1
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = tlim
    solver.parameters.num_search_workers = 8
    t0 = time.time(); st = solver.Solve(M); dt = time.time() - t0
    out = dict(q=q, r=r, n=n, clique_cap=m, subsets=nsub, status=solver.StatusName(st), seconds=round(dt, 1))
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        adj = [[v for v in range(n) if v != u and solver.Value(x[u, v])] for u in range(n)]
        W, ok = weight_matrix(n, adj, q)
        lo, psi = replicator_max(W)
        om_tight = clique_number(W > 0.75); om_supp = clique_number(W > 0.25)
        target = (q * r - 1) / n
        out.update(adj=adj, girth_ok=bool(ok), omega_tight=om_tight, omega_support=om_supp,
                   replicator_max=round(lo, 6), upper_bound=round(1 - 1 / om_supp, 6), target=round(target, 6),
                   ustar_holds=bool(lo > target + 1e-9), ustar_fails=bool(1 - 1 / om_supp <= target + 1e-12),
                   psi=[round(float(p), 4) for p in psi])
    return out


CASES = [  # (q, r, n), smallest first
    (3, 2, 7), (3, 2, 8), (4, 2, 9), (4, 2, 10), (3, 3, 10), (3, 3, 11), (3, 3, 12), (5, 2, 11), (5, 2, 12),
    (6, 2, 13), (6, 2, 14), (4, 3, 13), (4, 3, 14), (4, 3, 15), (3, 4, 13), (3, 4, 14), (3, 4, 15),
    (5, 3, 16), (5, 3, 17), (4, 4, 17), (4, 4, 18), (3, 5, 16), (3, 5, 17), (6, 3, 19),
]

if __name__ == "__main__":
    tlim = float(sys.argv[1]) if len(sys.argv) > 1 else 900.0
    with open("/content/ustar_results.jsonl", "a") as f:
        for (q, r, n) in CASES:
            res = solve_case(q, r, n, tlim)
            f.write(json.dumps(res) + "\n"); f.flush()
            short = {k: v for k, v in res.items() if k not in ("adj", "psi")}
            print(json.dumps(short), flush=True)
            if "adj" in res: print("   adj =", res["adj"], "\n   psi =", res["psi"], flush=True)
    print("DONE", flush=True)
