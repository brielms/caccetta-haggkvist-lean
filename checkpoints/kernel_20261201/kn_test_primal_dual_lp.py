"""
Test the exact primal-dual LP for §2 (no upper bound a_u <= 1, no lower bound a_u >= 1,
just a_u >= 0, a_v = 1, sum_{w in outN(u)} a_w >= rho - dist(v, u) for dist(v, u) < T)!
By strong LP duality, this LP >= 1 + sum_{i < T} (rho - i) IFF there exists a
nonnegative dual vector y on B_{T-1} with:
  (1) sum_{u in inN(w)} y(u) <= 1  for all w in B_T \ {v}
  (2) sum_{u in B_{T-1}} y(u) * (rho - dist(v, u)) >= sum_{i < T} (rho - i).
Test on:
  - C_{q+1} + A (and blow-ups)
  - Extremal strongly connected cores K at q = 3, 4, 5
  - 500 random maximal q-free digraphs & perturbed circulants at q = 4, 5, 6, 7, 8, 10
  - Circulant C_{q*d + 1}(1..d)
"""
import random
from collections import deque
from scipy.optimize import linprog
from kn_big_ideas_probe import bfs_dists, build_random_maximal_qfree, find_sc_core, girth_le_q


def solve_section2_lp(adj, root, q, rho, T):
    """Solve min sum_{u in B_T} a_u s.t. a_root = 1, a_u >= 0, A a >= b on B_{T-1}."""
    dist = bfs_dists(adj, root)
    B = [u for u in range(len(adj)) if 0 <= dist[u] <= T]
    idx = {u: i for i, u in enumerate(B)}
    k = len(B)
    A_ub = []
    b_ub = []
    for u in B:
        if dist[u] < T:
            req = max(0, rho - dist[u])
            if req == 0:
                continue
            row = [0.0] * k
            has_out = False
            for w in adj[u]:
                if w in idx:
                    row[idx[w]] = -1.0
                    has_out = True
            if not has_out:
                return None, None
            A_ub.append(row)
            b_ub.append(-float(req))
    bounds = [(1.0, 1.0) if u == root else (0.0, None) for u in B]
    res = linprog([1.0] * k, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return None, None
    target = 1 + sum(max(0, rho - i) for i in range(T))
    return res.fun, target


def test_c_q_plus_1_and_blowups():
    print("=== 1. C_{q+1} + A and blow-ups ===")
    for q in [3, 4, 5, 6]:
        # Build C_{q+1} + A:
        # root v -> c_0..c_{q-1} (q vertices of C_{q+1})
        # c_0 -> c_1 -> ... -> c_q -> c_0
        # Add acyclic tail A of layers A_2 (size q-2), A_3 (size q-3), ..., A_{q-1} (size 1)
        # Wait: c_i (i < q) needs outdeg >= q - 1: 1 in C_{q+1} + (q-2) in A_2!
        # c_q has dist 2, needs outdeg >= q - 2: 1 in C_{q+1} (c_0) + (q-3) in A_3!
        for blow in [1, 2]:
            # Build base first
            # nodes: 0 = v; 1..q+1 = c_0..c_q; then layers A_2 (q-2), A_3 (q-3), ..., A_{q-1} (1)
            layers = []
            cur = q + 2
            for j in range(2, q):
                sz = q - j
                layers.append(list(range(cur, cur + sz)))
                cur += sz
            m = cur
            adj = [[] for _ in range(m)]
            for i in range(q):
                adj[0].append(1 + i)
            for i in range(q + 1):
                adj[1 + i].append(1 + ((i + 1) % (q + 1)))
            if layers:
                for i in range(q):
                    adj[1 + i].extend(layers[0])
                if len(layers) >= 2:
                    adj[1 + q].extend(layers[1])
                for idx_l in range(len(layers) - 1):
                    for u in layers[idx_l]:
                        adj[u].extend(layers[idx_l + 1])
            # Blow up non-root vertices by `blow`
            if blow > 1:
                M = 1 + (m - 1) * blow
                adjB = [[] for _ in range(M)]
                for w in adj[0]:
                    for b in range(blow):
                        adjB[0].append(1 + (w - 1) * blow + b)
                for u in range(1, m):
                    for bu in range(blow):
                        uu = 1 + (u - 1) * blow + bu
                        for w in adj[u]:
                            if w == 0:
                                adjB[uu].append(0)
                            else:
                                for bw in range(blow):
                                    adjB[uu].append(1 + (w - 1) * blow + bw)
                adj = adjB
            assert not girth_le_q(adj, q)
            val, target = solve_section2_lp(adj, 0, q, q, q - 1)
            print(f"  C_{q+1}+A (blow={blow}): LP={val:.4f} vs target={target} (diff={val-target:+.4f})")


def test_extremal_cores():
    print("\n=== 2. Extremal strongly connected cores ===")
    for (q, rho, T, n_K) in [(3, 3, 2, 6), (4, 4, 3, 10), (5, 5, 4, 15)]:
        adj = find_sc_core(q, rho, T, n_K)
        adjH = [list(a) for a in adj] + [list(range(rho))]
        val, target = solve_section2_lp(adjH, n_K, q, rho, T)
        print(f"  Core ({q},{rho},{T},n_K={n_K}): LP={val:.4f} vs target={target} (diff={val-target:+.4f})")


def test_circulants():
    print("\n=== 3. Circulants C_{q*d+1}(1..d) ===")
    for (q, d) in [(4, 4), (5, 5), (6, 6), (7, 7), (8, 8)]:
        n = q * d + 1
        adj = [[(u + s) % n for s in range(1, d + 1)] for u in range(n)]
        assert not girth_le_q(adj, q)
        val, target = solve_section2_lp(adj, 0, q, q, q - 1)
        print(f"  C_{n}(1..{d}) (q={q}): LP={val:.4f} vs target={target} (diff={val-target:+.4f})")


def test_random_qfree():
    print("\n=== 4. Random maximal q-free & dense q-free digraphs (a_u >= 0) ===")
    rng = random.Random(42)
    for q in [3, 4, 5, 6, 7, 8]:
        min_diff = 9999.0
        min_info = None
        tested = 0
        for trial in range(120):
            m = rng.randint(q + 2, min(3 * q, 22))
            if trial % 3 == 0:
                adj = build_random_maximal_qfree(m, q, rng)
            elif trial % 3 == 1:
                # Cycle + random maximal
                adj = [[] for _ in range(m)]
                for i in range(q + 1):
                    adj[i].append((i + 1) % (q + 1))
                pairs = [(u, v) for u in range(m) for v in range(m) if u != v and v not in adj[u]]
                rng.shuffle(pairs)
                for u, v in pairs:
                    d = bfs_dists(adj, v)[u]
                    if d == -1 or d >= q:
                        adj[u].append(v)
            else:
                # Sparse cycle-rich: two cycles glued + random arcs
                adj = [[] for _ in range(m)]
                for i in range(q + 1):
                    adj[i].append((i + 1) % (q + 1))
                # add another cycle sharing 1..3 vertices if m allows
                if m >= q + 4:
                    extra = list(range(q + 1, m))
                    cyc2 = [0] + extra[:min(len(extra), q)]
                    for j in range(len(cyc2)):
                        u, v = cyc2[j], cyc2[(j + 1) % len(cyc2)]
                        if v not in adj[u]:
                            d = bfs_dists(adj, v)[u]
                            if d == -1 or d >= q:
                                adj[u].append(v)
                pairs = [(u, v) for u in range(m) for v in range(m) if u != v and v not in adj[u]]
                rng.shuffle(pairs)
                for u, v in pairs:
                    d = bfs_dists(adj, v)[u]
                    if d == -1 or d >= q:
                        adj[u].append(v)
            for root in range(min(m, 3)):
                for rho in [q, max(2, q - 1)]:
                    T = q - 1
                    val, target = solve_section2_lp(adj, root, q, rho, T)
                    if val is not None:
                        tested += 1
                        if val - target < min_diff:
                            min_diff = val - target
                            min_info = (m, rho, T, val, target)
        print(f"  q={q}: tested={tested:4d}, min(LP - target)={min_diff:+.4f} at {min_info}")


if __name__ == "__main__":
    test_c_q_plus_1_and_blowups()
    test_extremal_cores()
    test_circulants()
    test_random_qfree()
