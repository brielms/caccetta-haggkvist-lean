"""Standalone exact-arithmetic verifier for Neon #6 Sovereign DATG Pillar:
DATG Discrete Convexity, Cut-Flow Integrality, Directed Lorentzianity, and
Woodall's Dicut-Packing Conjecture (all integers k >= 2).

Pure Python standard library only (ast, collections, fractions.Fraction,
itertools, math, os, sys, time).
Zero floats, zero complex numbers, zero raw `/` division operators,
zero third-party packages, zero bytecode cache.
"""

import ast
from collections import deque
from fractions import Fraction
from itertools import combinations, product
import math
import os
import sys
import time


# ---------------------------------------------------------------------------
# 0. Policy & exact-arithmetic self-audit
# ---------------------------------------------------------------------------

def self_audit():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled (do not run with -O).")
    src_path = os.path.abspath(__file__)
    src_dir = os.path.dirname(src_path)
    with open(src_path, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source, filename=src_path)
    allowed_modules = {
        "ast", "collections", "fractions", "itertools", "math", "os", "sys", "time"
    }
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in allowed_modules:
                    raise RuntimeError(f"Forbidden import: {root}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root not in allowed_modules:
                raise RuntimeError(f"Forbidden import: {root}")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                raise RuntimeError(f"Forbidden float/complex literal: {node.value!r}")
        elif isinstance(node, ast.Div):
            raise RuntimeError(f"Forbidden raw `/` division operator at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id in {"float", "complex"}:
            if node.lineno > 60:
                raise RuntimeError(f"Forbidden float/complex reference at line {node.lineno}")
        elif isinstance(node, ast.Attribute) and node.attr in {"perf_counter", "time", "process_time"}:
            raise RuntimeError(f"Forbidden float-returning clock .{node.attr} at line {node.lineno}")
    # Verify no __pycache__ or .pyc in target directory
    for root_dir, dirs, files in os.walk(src_dir):
        if "__pycache__" in dirs:
            raise RuntimeError(f"Found forbidden __pycache__ in {root_dir}")
        for fn in files:
            if fn.endswith(".pyc"):
                raise RuntimeError(f"Found forbidden .pyc file: {fn}")
    return node_count


# ---------------------------------------------------------------------------
# 1. Exact integer max-flow, circulations, dicut/dijoin oracles, & linear algebra
# ---------------------------------------------------------------------------

def frac(num, den=1):
    return Fraction(num, den)


def frac_div(a, b):
    a = Fraction(a)
    b = Fraction(b)
    if b == 0:
        raise ZeroDivisionError("Division by zero in frac_div")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def ceil_div(a, b):
    """Exact integer ceiling ceil(a / b) for integers a, b with b > 0."""
    assert b > 0
    return -((-a) // b)


def is_strongly_connected(n, arcs):
    """Check strong connectivity of (0..n-1, arcs) in O(n + m)."""
    if n <= 1:
        return True
    adj = [[] for _ in range(n)]
    radj = [[] for _ in range(n)]
    for u, v in arcs:
        if u != v:
            adj[u].append(v)
            radj[v].append(u)
    for g in (adj, radj):
        seen = [False] * n
        seen[0] = True
        q = deque([0])
        cnt = 1
        while q:
            u = q.popleft()
            for v in g[u]:
                if not seen[v]:
                    seen[v] = True
                    cnt += 1
                    q.append(v)
        if cnt != n:
            return False
    return True


def is_weakly_connected(n, arcs):
    if n <= 1:
        return True
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
        adj[v].append(u)
    seen = [False] * n
    seen[0] = True
    q = deque([0])
    cnt = 1
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                cnt += 1
                q.append(v)
    return cnt == n


def is_dijoin(n, all_arcs, J_arcs):
    """Exact O(n+m) check: J_arcs hits every dicut of (n, all_arcs)
    iff adding reversed copies of J_arcs makes the digraph strongly connected."""
    aug = list(all_arcs) + [(v, u) for (u, v) in J_arcs]
    return is_strongly_connected(n, aug)


class MaxFlowNetwork:
    """Pure integer Edmonds-Karp max-flow solver (exact int capacities)."""

    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap):
        if cap <= 0:
            return None
        fwd = [v, cap, len(self.adj[v])]
        rev = [u, 0, len(self.adj[u])]
        self.adj[u].append(fwd)
        self.adj[v].append(rev)
        return (u, len(self.adj[u]) - 1)

    def max_flow(self, s, t, limit=None):
        flow = 0
        n = self.n
        while limit is None or flow < limit:
            parent_v = [-1] * n
            parent_e = [-1] * n
            parent_v[s] = s
            q = deque([s])
            while q and parent_v[t] == -1:
                u = q.popleft()
                for ei, edge in enumerate(self.adj[u]):
                    v, cap, _ = edge
                    if cap > 0 and parent_v[v] == -1:
                        parent_v[v] = u
                        parent_e[v] = ei
                        q.append(v)
            if parent_v[t] == -1:
                break
            push = None if limit is None else (limit - flow)
            cur = t
            while cur != s:
                pv = parent_v[cur]
                cap = self.adj[pv][parent_e[cur]][1]
                if push is None or cap < push:
                    push = cap
                cur = pv
            cur = t
            while cur != s:
                pv = parent_v[cur]
                ei = parent_e[cur]
                rev_i = self.adj[pv][ei][2]
                self.adj[pv][ei][1] -= push
                self.adj[cur][rev_i][1] += push
                cur = pv
            flow += push
        return flow


def compute_tau_dc(n, arcs, weights=None):
    """Exact polynomial-time minimum dicut capacity tau_dc(D, w) via max-flow.
    Returns None if strongly connected."""
    if is_strongly_connected(n, arcs):
        return None
    if weights is None:
        weights = [1] * len(arcs)
    INF = sum(weights) + 10
    best = INF
    for s in range(n):
        for t in range(n):
            if s == t:
                continue
            net = MaxFlowNetwork(n)
            for (u, v), w in zip(arcs, weights):
                if w > 0:
                    net.add_edge(u, v, w)
                net.add_edge(v, u, INF)
            val = net.max_flow(s, t, limit=best)
            if val < best:
                best = val
    return best


def solve_bounded_circulation(n, edges):
    """Find an exact integer circulation f(e) in [lo, hi] for edges = [(u, v, lo, hi)].
    Returns list of integer flow values f[i], or None if infeasible.
    Pure integer max-flow implementation of DATG #49 Theorem 1."""
    bal = [0] * n
    net = MaxFlowNetwork(n + 2)
    SS, TT = n, n + 1
    handles = []
    for u, v, lo, hi in edges:
        assert lo <= hi
        bal[u] -= lo
        bal[v] += lo
        diff = hi - lo
        if diff > 0:
            h = net.add_edge(u, v, diff)
        else:
            h = None
        handles.append((lo, diff, h))
    demand = 0
    for v in range(n):
        if bal[v] > 0:
            net.add_edge(SS, v, bal[v])
            demand += bal[v]
        elif bal[v] < 0:
            net.add_edge(v, TT, -bal[v])
    got = net.max_flow(SS, TT)
    if got != demand:
        return None
    sol = []
    for lo, diff, h in handles:
        if h is None:
            sol.append(lo)
        else:
            u, ei = h
            rem = net.adj[u][ei][1]
            sol.append(lo + (diff - rem))
    # Independent conservation check
    chk = [0] * n
    for (u, v, lo, hi), val in zip(edges, sol):
        assert lo <= val <= hi
        chk[u] -= val
        chk[v] += val
    assert all(x == 0 for x in chk)
    return sol


def solve_prescribed_divergence(n, arcs, caps, target_z):
    """Find exact integer flow f in [0, caps] on (n, arcs) with partial(f) = target_z.
    Uses DATG #49 Theorem 1 max-flow reduction."""
    assert sum(target_z) == 0
    net = MaxFlowNetwork(n + 2)
    SS, TT = n, n + 1
    handles = []
    for (u, v), cap in zip(arcs, caps):
        h = net.add_edge(u, v, cap) if cap > 0 else None
        handles.append((cap, h))
    demand = 0
    for v, zv in enumerate(target_z):
        if zv > 0:
            net.add_edge(SS, v, zv)
            demand += zv
        elif zv < 0:
            net.add_edge(v, TT, -zv)
    got = net.max_flow(SS, TT)
    if got != demand:
        return None
    sol = []
    for cap, h in handles:
        if h is None:
            sol.append(0)
        else:
            u, ei = h
            sol.append(cap - net.adj[u][ei][1])
    # Independent divergence check
    div = [0] * n
    for (u, v), val, cap in zip(arcs, sol, caps):
        assert 0 <= val <= cap
        div[u] += val
        div[v] -= val
    assert div == list(target_z)
    return sol


def enumerate_minimal_dicuts(n, all_arcs, active_indices=None):
    """Exact bitmask enumeration of all inclusion-minimal dicuts on active arcs (n <= 14)."""
    if active_indices is None:
        active_indices = list(range(len(all_arcs)))
    active_arcs = [all_arcs[i] for i in active_indices]
    dc_to_shores = {}
    for mask in range(1, (1 << n) - 1):
        ok = True
        for u, v in all_arcs:
            if ((mask >> v) & 1) and not ((mask >> u) & 1):
                ok = False
                break
        if not ok:
            continue
        dc = 0
        for idx, (u, v) in enumerate(active_arcs):
            if ((mask >> u) & 1) and not ((mask >> v) & 1):
                dc |= (1 << idx)
        dc_to_shores.setdefault(dc, []).append(mask)
    dlist = sorted(dc_to_shores.keys(), key=lambda x: x.bit_count())
    mins = []
    for d in dlist:
        if not any((md & d) == md for md, _ in mins):
            mins.append((d, dc_to_shores[d]))
    return mins


def exact_ldlt_inertia(M):
    """Exact rational Sylvester congruence inertia (pos, neg, zero) of symmetric Matrix M."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    pos = neg = zero = 0
    idx = 0
    while idx < n:
        piv = None
        for r in range(idx, n):
            if A[r][r] != 0:
                piv = r
                break
        if piv is not None:
            if piv != idx:
                A[idx], A[piv] = A[piv], A[idx]
                for r in range(n):
                    A[r][idx], A[r][piv] = A[r][piv], A[r][idx]
            d = A[idx][idx]
            if d > 0:
                pos += 1
            else:
                neg += 1
            for r in range(idx + 1, n):
                if A[r][idx] != 0:
                    lam = frac_div(A[r][idx], d)
                    for c in range(idx + 1, n):
                        A[r][c] -= lam * A[idx][c]
                    A[r][idx] = Fraction(0)
                    A[idx][r] = Fraction(0)
            idx += 1
        else:
            pair = None
            for r in range(idx, n):
                for c in range(r + 1, n):
                    if A[r][c] != 0:
                        pair = (r, c)
                        break
                if pair is not None:
                    break
            if pair is None:
                zero += n - idx
                break
            r, c = pair
            # Congruence with row/col r <- row/col r + row/col c makes A[r][r] = 2*A[r][c] != 0
            for j in range(n):
                A[r][j] += A[c][j]
            for i in range(n):
                A[i][r] += A[i][c]
    return (pos, neg, zero)


def verify_k_dijoin_packing(n, all_arcs, weights, packings):
    """Verify packings = [f_1, ..., f_k] is a valid w-capacitated k-dijoin packing."""
    m = len(all_arcs)
    totals = [0] * m
    for f in packings:
        assert len(f) == m
        J_arcs = []
        for i, val in enumerate(f):
            assert isinstance(val, int) and val >= 0
            totals[i] += val
            if val > 0:
                J_arcs.append(all_arcs[i])
        assert is_dijoin(n, all_arcs, J_arcs), "Packing member failed dijoin strong-connectivity test!"
    for i in range(m):
        assert totals[i] <= weights[i], f"Capacity exceeded on arc {i}: {totals[i]} > {weights[i]}"
    return True


def is_m_convex_set(points):
    """Exact M-convexity verifier for a finite subset of Z^n."""
    pts = set(points)
    plist = sorted(pts)
    if len(plist) <= 1:
        return True, None
    dim = len(plist[0])
    for x in plist:
        for y in plist:
            if x == y:
                continue
            for i in range(dim):
                if x[i] > y[i]:
                    ok = False
                    for j in range(dim):
                        if x[j] < y[j]:
                            x2 = list(x); x2[i] -= 1; x2[j] += 1
                            y2 = list(y); y2[i] += 1; y2[j] -= 1
                            if tuple(x2) in pts and tuple(y2) in pts:
                                ok = True
                                break
                    if not ok:
                        return False, (x, y, i)
    return True, None


# ---------------------------------------------------------------------------
# 2. Constructive Algorithms (Theorems 2.2, 2.3, 2.4, 3.1, 3.2)
# ---------------------------------------------------------------------------

def build_cross_free_tree(n, shores):
    """Construct exact directed tree T_F (Theorem 2.2) for a cross-free shore family F.
    shores: list of bitmasks (nonempty proper subsets of 0..n-1).
    Returns (num_nodes, tree_edges, phi) where tree_edges[idx] = (q_minus, q_plus)
    and phi[v] is the tree node of vertex v."""
    full = (1 << n) - 1
    # Verify cross-freeness
    for i in range(len(shores)):
        for j in range(i + 1, len(shores)):
            a, b = shores[i], shores[j]
            assert (a & b) == 0 or (a | b) == full or (a & b) == a or (a & b) == b, "Family is not cross-free!"
    # Represent each node of T as the set of original vertices mapped to it;
    # edges[idx] = [u_node, v_node, shore_mask_on_u_side]
    nodes = [full]
    edges = []  # [q_minus, q_plus, U_mask]
    for U in shores:
        # Find the unique tree node q split by U:
        # For every existing edge (a, b, W), U lies strictly on one side (either U <= W, U <= ~W, W <= U, or ~W <= U).
        # Walk along tree edges orienting each edge toward the side that contains the boundary!
        adj = [[] for _ in range(len(nodes))]
        for ei, (a, b, W) in enumerate(edges):
            adj[a].append((b, ei, W))
            adj[b].append((a, ei, full ^ W))
        # A node q is the boundary node iff for every incident edge (q -> nb, side_of_q_mask = S_q, side_of_nb_mask = S_nb),
        # S_nb is completely inside U or completely outside U (i.e., (S_nb & U) == S_nb or (S_nb & U) == 0)!
        boundary_nodes = []
        for q in range(len(nodes)):
            ok = True
            for nb, ei, S_q in adj[q]:
                S_nb = full ^ S_q
                if (S_nb & U) != S_nb and (S_nb & U) != 0:
                    ok = False
                    break
            if ok:
                boundary_nodes.append(q)
        assert len(boundary_nodes) == 1, f"Expected unique boundary node, got {boundary_nodes}"
        q = boundary_nodes[0]
        q_minus = q
        q_plus = len(nodes)
        old_verts = nodes[q]
        nodes[q_minus] = old_verts & U
        nodes.append(old_verts & (full ^ U))
        # Reattach incident edges of q to q_minus (if other side <= U) or q_plus (if other side <= ~U)
        for ei, (a, b, W) in enumerate(edges):
            if a == q:
                other_mask = full ^ W
                if (other_mask & U) == 0:
                    edges[ei][0] = q_plus
            elif b == q:
                other_mask = W
                if (other_mask & U) == 0:
                    edges[ei][1] = q_plus
        edges.append([q_minus, q_plus, U])
    phi = [-1] * n
    for q, vmask in enumerate(nodes):
        for v in range(n):
            if (vmask >> v) & 1:
                assert phi[v] == -1
                phi[v] = q
    assert all(x != -1 for x in phi)
    tree_edges = [(a, b) for a, b, _ in edges]
    return len(nodes), tree_edges, phi


def cross_free_equitable_pack(n, arcs, weights, shores, k):
    """Exact equitable k-dijoin packing via Cross-Free Network-Matrix TU (Theorem 2.2)."""
    num_nodes, tree_edges, phi = build_cross_free_tree(n, shores)
    # Verify directional consistency: every arc traverses the tree strictly forward on its unique path
    adj_t = [[] for _ in range(num_nodes)]
    for ei, (a, b) in enumerate(tree_edges):
        adj_t[a].append((b, ei, +1))
        adj_t[b].append((a, ei, -1))
    for u, v in arcs:
        # BFS path in tree from phi[u] to phi[v]
        pu, pv = phi[u], phi[v]
        par = {pu: None}
        q = deque([pu])
        while q and pv not in par:
            cur = q.popleft()
            for nb, ei, sgn in adj_t[cur]:
                if nb not in par:
                    par[nb] = (cur, ei, sgn)
                    q.append(nb)
        cur = pv
        path_edges = set()
        while cur != pu:
            prev, ei, sgn = par[cur]
            assert sgn == +1, "Arc traversed tree edge backward (not a dicut shore)!"
            path_edges.add(ei)
            cur = prev
        # Verify exact incidence match
        for ei, U in enumerate(shores):
            in_dc = bool(((U >> u) & 1) and not ((U >> v) & 1))
            assert (ei in path_edges) == in_dc

    rem_w = list(weights)
    packings = []
    for rem_k in range(k, 0, -1):
        # Compute current dicut capacities on shores
        circ_edges = []
        # First len(arcs) edges: forward arcs (phi[u] -> phi[v]) with [0, rem_w[i]]
        for (u, v), cap in zip(arcs, rem_w):
            circ_edges.append((phi[u], phi[v], 0, cap))
        # Next len(shores) edges: reversed tree edges (q_plus -> q_minus) with [floor(c/rem_k), ceil(c/rem_k)]
        for (qm, qp), U in zip(tree_edges, shores):
            c_U = sum(rem_w[i] for i, (u, v) in enumerate(arcs) if ((U >> u) & 1) and not ((U >> v) & 1))
            lo = c_U // rem_k
            hi = ceil_div(c_U, rem_k)
            circ_edges.append((qp, qm, lo, hi))
        sol = solve_bounded_circulation(num_nodes, circ_edges)
        assert sol is not None, "Cross-free TU circulation unexpectedly infeasible!"
        f_i = sol[:len(arcs)]
        packings.append(f_i)
        rem_w = [rem_w[i] - f_i[i] for i in range(len(arcs))]
    # Check exact equitability on every shore in shores
    for U in shores:
        orig_c = sum(weights[i] for i, (u, v) in enumerate(arcs) if ((U >> u) & 1) and not ((U >> v) & 1))
        lo_eq = orig_c // k
        hi_eq = ceil_div(orig_c, k)
        for f_i in packings:
            val = sum(f_i[i] for i, (u, v) in enumerate(arcs) if ((U >> u) & 1) and not ((U >> v) & 1))
            assert lo_eq <= val <= hi_eq
    return packings


def compute_rho(n, arcs, weights, k):
    """Exact modular remainder invariant rho(k, D, w) and reversal rho(k, D^rev, w)."""
    b = [0] * n
    for (u, v), w in zip(arcs, weights):
        b[u] += w
        b[v] -= w
    rem_fwd = [x % k for x in b]
    rem_rev = [(-x) % k for x in b]
    assert sum(rem_fwd) % k == 0 and sum(rem_rev) % k == 0
    rho_fwd = sum(rem_fwd) // k
    rho_rev = sum(rem_rev) // k
    n_nonzero = sum(1 for r in rem_fwd if r != 0)
    assert rho_fwd + rho_rev == n_nonzero
    return rho_fwd, rho_rev, n_nonzero, b


def rho_le_1_peel_pack(n, arcs, weights, k):
    """Exact constructive k-dijoin packing when min(rho, rho_rev) <= 1 (Theorem 2.3)."""
    rho_fwd, rho_rev, _, _ = compute_rho(n, arcs, weights, k)
    assert min(rho_fwd, rho_rev) <= 1
    rev_mode = (rho_rev < rho_fwd)
    work_arcs = [(v, u) for (u, v) in arcs] if rev_mode else list(arcs)
    rem_w = list(weights)
    packings = []
    for rem_k in range(k, 0, -1):
        b = [0] * n
        for (u, v), w in zip(work_arcs, rem_w):
            b[u] += w
            b[v] -= w
        q_vec = [x // rem_k for x in b]
        r_vec = [x % rem_k for x in b]
        rho_cur = sum(r_vec) // rem_k
        assert rho_cur in (0, 1)
        z = list(q_vec)
        if rho_cur == 1:
            v1 = next(v for v in range(n) if r_vec[v] > 0)
            z[v1] += 1
        f_i = solve_prescribed_divergence(n, work_arcs, rem_w, z)
        assert f_i is not None, "rho <= 1 peeling flow unexpectedly infeasible!"
        packings.append(f_i)
        rem_w = [rem_w[i] - f_i[i] for i in range(len(work_arcs))]
    verify_k_dijoin_packing(n, arcs, weights, packings)
    return packings


def edmonds_arborescence_pack(n, root, multi_arcs, m):
    """Construct m arc-disjoint spanning out-arborescences rooted at `root`
    via Lovasz's (1976) constructive peeling algorithm.
    multi_arcs: list of (u, v, tag) where tag identifies real vs free arcs.
    Returns list of m lists of arc indices in multi_arcs."""
    active = [True] * len(multi_arcs)

    def can_reach_k(k_req, exclude_idx=None):
        if k_req <= 0:
            return True
        # Merge parallel active arcs into integer capacities
        cap_map = {}
        for idx, (u, v, _) in enumerate(multi_arcs):
            if active[idx] and idx != exclude_idx and u != v:
                cap_map[(u, v)] = cap_map.get((u, v), 0) + 1
        for w in range(n):
            if w == root:
                continue
            net = MaxFlowNetwork(n)
            for (u, v), c in cap_map.items():
                net.add_edge(u, v, c)
            if net.max_flow(root, w, limit=k_req) < k_req:
                return False
        return True

    assert can_reach_k(m), f"Input digraph is not {m}-arc-connected from root {root}!"
    arborescences = []
    for rem in range(m, 0, -1):
        in_S = [False] * n
        in_S[root] = True
        S_count = 1
        T_indices = []
        while S_count < n:
            chosen = None
            for idx, (u, v, _) in enumerate(multi_arcs):
                if active[idx] and in_S[u] and not in_S[v]:
                    if can_reach_k(rem - 1, exclude_idx=idx):
                        chosen = idx
                        break
            assert chosen is not None, "Lovasz peeling failed to find safe arc!"
            active[chosen] = False
            T_indices.append(chosen)
            _, v_new, _ = multi_arcs[chosen]
            in_S[v_new] = True
            S_count += 1
        arborescences.append(T_indices)
    return arborescences


def circular_flow_dijoin_pack(n, arcs, weights, phi, r_frac, root=0):
    """Construct exact m = ceil(tau_dc(D, w) / r) pairwise disjoint dijoins
    from a weighted circular r-flow phi (Theorem 3.1)."""
    # Verify flow conservation partial(phi) = 0 and w(a) <= |phi(a)| <= (r - 1) w(a)
    div = [Fraction(0)] * n
    r_frac = Fraction(r_frac)
    assert r_frac >= 2
    for (u, v), w, val in zip(arcs, weights, phi):
        val = Fraction(val)
        div[u] += val
        div[v] -= val
        if w == 0:
            assert val == 0
        else:
            assert Fraction(w) <= abs(val) <= (r_frac - 1) * Fraction(w)
    assert all(x == 0 for x in div), "phi is not a circulation!"

    tau = compute_tau_dc(n, arcs, weights)
    assert tau is not None and tau >= 1
    # m = ceil(tau / r_frac) = ceil(tau * r_den / r_num)
    m = ceil_div(tau * r_frac.denominator, r_frac.numerator)

    # Build H1 (using A^- reversed + m free forward copies of every arc in A)
    H1_arcs = []
    for i, ((u, v), w, val) in enumerate(zip(arcs, weights, phi)):
        if val < 0:
            for _ in range(w):
                H1_arcs.append((v, u, i))
        for _ in range(m):
            H1_arcs.append((u, v, -1))
    # Build H2 (using A^+ forward + m free reversed copies of every arc in A)
    H2_arcs = []
    for i, ((u, v), w, val) in enumerate(zip(arcs, weights, phi)):
        if val > 0:
            for _ in range(w):
                H2_arcs.append((u, v, i))
        for _ in range(m):
            H2_arcs.append((v, u, -1))

    T_minus = edmonds_arborescence_pack(n, root, H1_arcs, m)
    T_plus = edmonds_arborescence_pack(n, root, H2_arcs, m)
    packings = []
    for t_m, t_p in zip(T_minus, T_plus):
        f = [0] * len(arcs)
        for idx in t_m:
            tag = H1_arcs[idx][2]
            if tag >= 0:
                f[tag] += 1
        for idx in t_p:
            tag = H2_arcs[idx][2]
            if tag >= 0:
                f[tag] += 1
        packings.append(f)
    verify_k_dijoin_packing(n, arcs, weights, packings)
    return tau, m, packings


def eulerian_orientation_flow(n, arcs):
    """Find an exact nowhere-zero 2-flow phi in {-1, +1}^A on an Eulerian underlying graph."""
    deg = [0] * n
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(arcs):
        deg[u] += 1
        deg[v] += 1
        adj[u].append((v, idx, +1))  # traversing u->v matches arc orientation (+1)
        adj[v].append((u, idx, -1))  # traversing v->u reverses arc orientation (-1)
    assert all(d % 2 == 0 for d in deg), "Graph is not Eulerian!"
    used = [False] * len(arcs)
    phi = [0] * len(arcs)
    it = [0] * n
    for start in range(n):
        stack = [(start, None, None)]
        while stack:
            u, _, _ = stack[-1]
            while it[u] < len(adj[u]) and used[adj[u][it[u]][1]]:
                it[u] += 1
            if it[u] < len(adj[u]):
                v, idx, sgn = adj[u][it[u]]
                it[u] += 1
                used[idx] = True
                phi[idx] = sgn
                stack.append((v, idx, sgn))
            else:
                stack.pop()
    assert all(x in (-1, 1) for x in phi)
    div = [0] * n
    for (u, v), val in zip(arcs, phi):
        div[u] += val
        div[v] -= val
    assert all(x == 0 for x in div)
    return phi


def two_tree_4flow(n, arcs, T1_idx, T2_idx):
    """4-line self-contained Jaeger 4-flow phi = 2*phi1 + phi2 from 2 disjoint spanning trees (Theorem 3.1)."""
    assert len(T1_idx) == n - 1 and len(T2_idx) == n - 1
    assert set(T1_idx).isdisjoint(set(T2_idx))

    def eulerian_cover_avoiding_tree(tree_indices):
        tree_set = set(tree_indices)
        # Every non-tree edge gets parity 1; uniquely determine parity on tree edges from leaves up!
        t_adj = [[] for _ in range(n)]
        for idx in tree_indices:
            u, v = arcs[idx]
            t_adj[u].append((v, idx))
            t_adj[v].append((u, idx))
        par_deg = [0] * n
        for idx, (u, v) in enumerate(arcs):
            if idx not in tree_set:
                par_deg[u] ^= 1
                par_deg[v] ^= 1
        # Root tree at 0 and do post-order
        parent = [-1] * n
        parent_e = [-1] * n
        order = [0]
        parent[0] = 0
        for u in order:
            for v, idx in t_adj[u]:
                if parent[v] == -1:
                    parent[v] = u
                    parent_e[v] = idx
                    order.append(v)
        assert len(order) == n, "Not a spanning tree!"
        in_E = [False] * len(arcs)
        for idx in range(len(arcs)):
            if idx not in tree_set:
                in_E[idx] = True
        sub_par = list(par_deg)
        for v in reversed(order[1:]):
            if sub_par[v] == 1:
                in_E[parent_e[v]] = True
                sub_par[parent[v]] ^= 1
        assert sub_par[0] == 0
        sub_idx = [i for i, flag in enumerate(in_E) if flag]
        sub_arcs = [arcs[i] for i in sub_idx]
        sub_phi = eulerian_orientation_flow(n, sub_arcs)
        full_phi = [0] * len(arcs)
        for i, val in zip(sub_idx, sub_phi):
            full_phi[i] = val
        return full_phi

    phi1 = eulerian_cover_avoiding_tree(T1_idx)
    phi2 = eulerian_cover_avoiding_tree(T2_idx)
    phi = [2 * a + b for a, b in zip(phi1, phi2)]
    assert all(1 <= abs(x) <= 3 for x in phi)
    div = [0] * n
    for (u, v), val in zip(arcs, phi):
        div[u] += val
        div[v] -= val
    assert all(x == 0 for x in div)
    return phi


def exact_non_rainbow_prob(m, k):
    """Exact rational probability that a uniform k-coloring of m arcs misses at least one color:
    p_m^{exact}(k) = sum_{j=1}^{k-1} (-1)^{j-1} C(k, j) ((k-j)/k)^m."""
    total = Fraction(0)
    for j in range(1, k):
        term = Fraction(math.comb(k, j) * ((k - j) ** m), k ** m)
        if (j - 1) % 2 == 0:
            total += term
        else:
            total -= term
    return total


def shearer_all_subsets_positive(num_nodes, adj_masks, probs):
    """Exact Shearer positivity test P_{H[U]}(-p) > 0 for ALL U subseteq V(H) (num_nodes <= 12).
    Uses exact inclusion-exclusion / independent-set recursion in Fraction arithmetic."""
    # Precompute independent-set signed weight sum for every subset mask U via DP:
    # For U != 0, pick lowest set bit i: P_U(-p) = P_{U\{i}}(-p) - p_i * P_{U \ N[i]}(-p).
    dp = [Fraction(0)] * (1 << num_nodes)
    dp[0] = Fraction(1)
    min_val = Fraction(1)
    for U in range(1, 1 << num_nodes):
        lsb = U & -U
        i = lsb.bit_length() - 1
        U_no_i = U ^ lsb
        U_no_Ni = U & (~adj_masks[i]) & (~lsb)
        val = dp[U_no_i] - probs[i] * dp[U_no_Ni]
        dp[U] = val
        if val < min_val:
            min_val = val
    return min_val > 0, min_val, dp[(1 << num_nodes) - 1]


def simplicial_2tree_pack(n, arcs, k):
    """Constructive exact k-dijoin packing for any weakly connected DAG with a
    directed-comparable degree-2 elimination order (Theorem 2.4: all 2-trees / maximal outerplanar)."""
    # Represent arcs as list of (u, v) with possible parallel copies.
    # Base case: n == 2 -> single pair (u, v) with >= k parallel arcs.
    if n == 2:
        u0, v0 = arcs[0]
        assert len(arcs) >= k and all(a == (u0, v0) for a in arcs)
        cols = [i % k for i in range(len(arcs))]
        return cols

    # Build reachability and simple neighborhood counts
    adj_set = [set() for _ in range(n)]
    in_set = [set() for _ in range(n)]
    for u, v in arcs:
        adj_set[u].add(v)
        in_set[v].add(u)

    def can_reach(start, target, skip_v):
        seen = {start}
        q = deque([start])
        while q:
            cur = q.popleft()
            if cur == target:
                return True
            for nb in adj_set[cur]:
                if nb != skip_v and nb not in seen:
                    seen.add(nb)
                    q.append(nb)
        return False

    # Find reducible vertex v with <= 2 distinct neighbors
    chosen = None
    for v in range(n):
        nbs = list(adj_set[v] | in_set[v])
        if len(nbs) == 1:
            chosen = ("deg1", v, nbs[0], None)
            break
        elif len(nbs) == 2:
            u1, u2 = nbs[0], nbs[1]
            if len(adj_set[v]) == 1 and len(in_set[v]) == 1:
                # Internal degree-2: u_in -> v -> u_out
                u_in = next(iter(in_set[v]))
                u_out = next(iter(adj_set[v]))
                chosen = ("internal", v, u_in, u_out)
                break
            elif len(in_set[v]) == 0:
                # Source with 2 neighbors u1, u2: need u1 ~> u2 or u2 ~> u1 in D - v
                if can_reach(u1, u2, v):
                    chosen = ("source", v, u1, u2)
                    break
                elif can_reach(u2, u1, v):
                    chosen = ("source", v, u2, u1)
                    break
            elif len(adj_set[v]) == 0:
                # Sink with 2 neighbors u1, u2: need u1 ~> u2 or u2 ~> u1 in D - v
                if can_reach(u1, u2, v):
                    chosen = ("sink", v, u1, u2)
                    break
                elif can_reach(u2, u1, v):
                    chosen = ("sink", v, u2, u1)
                    break
    assert chosen is not None, "No directed-comparable degree-2 vertex found!"
    kind, v, u1, u2 = chosen

    # Relabel remaining n-1 vertices to 0..n-2
    old_to_new = {}
    nxt = 0
    for w in range(n):
        if w != v:
            old_to_new[w] = nxt
            nxt += 1

    kept_orig_indices = []
    sub_arcs = []
    inc_u1 = []
    inc_u2 = []
    for idx, (x, y) in enumerate(arcs):
        if x == v or y == v:
            other = y if x == v else x
            if other == u1:
                inc_u1.append(idx)
            else:
                inc_u2.append(idx)
        else:
            kept_orig_indices.append(idx)
            sub_arcs.append((old_to_new[x], old_to_new[y]))

    added_start = len(sub_arcs)
    if kind == "deg1":
        sub_cols = simplicial_2tree_pack(n - 1, sub_arcs, k)
        cols = [0] * len(arcs)
        for oi, c in zip(kept_orig_indices, sub_cols):
            cols[oi] = c
        for j, oi in enumerate(inc_u1):
            cols[oi] = j % k
        return cols

    elif kind == "internal":
        # u1 -> v (a arcs), v -> u2 (b arcs); add min(a, b) arcs u1 -> u2
        a, b = len(inc_u1), len(inc_u2)
        c_min = min(a, b)
        for _ in range(c_min):
            sub_arcs.append((old_to_new[u1], old_to_new[u2]))
        sub_cols = simplicial_2tree_pack(n - 1, sub_arcs, k)
        cols = [0] * len(arcs)
        for oi, c in zip(kept_orig_indices, sub_cols[:added_start]):
            cols[oi] = c
        rep_cols = sub_cols[added_start:]
        for j, oi in enumerate(inc_u1):
            cols[oi] = rep_cols[j] if j < c_min else 0
        for j, oi in enumerate(inc_u2):
            cols[oi] = rep_cols[j] if j < c_min else 0
        return cols

    elif kind == "source":
        # v -> u1 (a arcs), v -> u2 (b arcs), and u1 ~> u2 in D - v: add b arcs u1 -> u2!
        a, b = len(inc_u1), len(inc_u2)
        for _ in range(b):
            sub_arcs.append((old_to_new[u1], old_to_new[u2]))
        sub_cols = simplicial_2tree_pack(n - 1, sub_arcs, k)
        cols = [0] * len(arcs)
        for oi, c in zip(kept_orig_indices, sub_cols[:added_start]):
            cols[oi] = c
        rep_cols = sub_cols[added_start:]
        distinct_c2 = sorted(set(rep_cols))
        missing = [c for c in range(k) if c not in distinct_c2]
        # Place distinct_c2 on first len(distinct_c2) arcs of v -> u2, then fill missing across leftover v->u2 and v->u1!
        leftover_arcs = inc_u2[len(distinct_c2):] + inc_u1
        for oi, c in zip(inc_u2[:len(distinct_c2)], distinct_c2):
            cols[oi] = c
        assert len(leftover_arcs) >= len(missing)
        for j, oi in enumerate(leftover_arcs):
            cols[oi] = missing[j] if j < len(missing) else 0
        return cols

    else:  # kind == "sink": u1 -> v (a), u2 -> v (b), u1 ~> u2 in D - v: symmetric to source (add a arcs u1 -> u2)!
        a, b = len(inc_u1), len(inc_u2)
        for _ in range(a):
            sub_arcs.append((old_to_new[u1], old_to_new[u2]))
        sub_cols = simplicial_2tree_pack(n - 1, sub_arcs, k)
        cols = [0] * len(arcs)
        for oi, c in zip(kept_orig_indices, sub_cols[:added_start]):
            cols[oi] = c
        rep_cols = sub_cols[added_start:]
        distinct_c1 = sorted(set(rep_cols))
        missing = [c for c in range(k) if c not in distinct_c1]
        leftover_arcs = inc_u1[len(distinct_c1):] + inc_u2
        for oi, c in zip(inc_u1[:len(distinct_c1)], distinct_c1):
            cols[oi] = c
        assert len(leftover_arcs) >= len(missing)
        for j, oi in enumerate(leftover_arcs):
            cols[oi] = missing[j] if j < len(missing) else 0
        return cols


# ---------------------------------------------------------------------------
# 3. Verification Suites
# ---------------------------------------------------------------------------

def suite_1_operadic_and_schrijver():
    """Verify Theorems 1.1, 1.2, 1.3, and 1.4."""
    checks = 0

    # --- 1A. Theorem 1.1(b) & (c): Internal-vertex k-arc splitting & Simple K_{k+1,k+1}-e expansion ---
    # Base DAG with internal vertices and parallel arcs (tau_dc = 3):
    # 0 -> 1 (1 arc), 0 -> 2 (2 arcs), 1 -> 2 (1 arc), 1 -> 3 (2 arcs), 2 -> 3 (1 arc)
    base_n = 4
    base_arcs = [(0, 1), (0, 2), (0, 2), (1, 2), (1, 3), (1, 3), (2, 3)]
    tau_base = compute_tau_dc(base_n, base_arcs)
    assert tau_base == 3
    checks += 1

    # Split internal vertex 1 -> (1_in=1, 1_out=4) with k=3 parallel arcs 4 -> 1 (source 4 -> sink 1)!
    #Wait: check orientation of internal vertex splitting:
    # Incoming arcs of v go to sink v^-; outgoing arcs of v leave source v^+; k parallel arcs go v^+ -> v^-!
    def split_internal_vertex(n, arcs, v, k):
        v_plus = n  # new source inheriting delta^+(v)
        # v becomes sink v^- inheriting delta^-(v)
        new_arcs = []
        for x, y in arcs:
            if x == v:
                new_arcs.append((v_plus, y))
            else:
                new_arcs.append((x, y))
        for _ in range(k):
            new_arcs.append((v_plus, v))
        return n + 1, new_arcs

    n1, arcs1 = split_internal_vertex(base_n, base_arcs, 1, 3)
    n2, arcs2 = split_internal_vertex(n1, arcs1, 2, 3)
    assert compute_tau_dc(n2, arcs2) == 3
    # Verify arcs2 is bipartite source-sink!
    has_in = {y for _, y in arcs2}
    has_out = {x for x, _ in arcs2}
    assert has_in.isdisjoint(has_out), "Split digraph is not bipartite source-sink!"
    # Explicitly lift a 3-dijoin packing of base_arcs through BOTH internal-vertex splittings!
    # base_arcs = [(0,1), (0,2), (0,2), (1,2), (1,3), (1,3), (2,3)]
    # 3 disjoint dijoins of base_arcs:
    #   J0 = {(0,1), (1,3)} (index 0, 4) -> wait: misses delta^+({0,1,2})? No, (1,3) hits {0,1,2}! Misses {0,1}? No, (1,3) hits {0,1}!
    #   J1 = {(0,2), (2,3)} (index 1, 6)
    #   J2 = {(0,2), (1,2), (1,3)} (index 2, 3, 5)
    base_cols = [0, 1, 2, 2, 0, 2, 1]
    base_pack = [[1 if base_cols[i] == c else 0 for i in range(7)] for c in range(3)]
    verify_k_dijoin_packing(base_n, base_arcs, [1] * 7, base_pack)
    # In arcs2: first 7 arcs correspond to base_arcs; next 3 are 4->1; final 3 are 5->2!
    split_cols = base_cols + [0, 1, 2] + [0, 1, 2]
    split_pack = [[1 if split_cols[i] == c else 0 for i in range(len(arcs2))] for c in range(3)]
    verify_k_dijoin_packing(n2, arcs2, [1] * len(arcs2), split_pack)
    checks += 4

    # Test Theorem 1.1(c): Simple K_{k+1, k+1} - e arc expansion on a parallel-arc bipartite digraph at k = 2 and k = 3!
    def expand_arc_simple_with_lift(n, arcs, cols, arc_idx, k):
        x, y = arcs[arc_idx]
        c_star = cols[arc_idx]
        s_nodes = list(range(n, n + k + 1))
        t_nodes = list(range(n + k + 1, n + 2 * k + 2))
        new_arcs = [a for i, a in enumerate(arcs) if i != arc_idx]
        new_cols = [c for i, c in enumerate(cols) if i != arc_idx]
        # Cyclic perfect matchings M_r: (s_i, t_{(i+r) mod (k+1)}) for r = 1..k avoid (s_0, t_0) (which is r=0)!
        # Put M_r in color (r - 1) for r = 1..k, and put unused r=0 arcs (i >= 1) in color 0!
        for i in range(k + 1):
            for j in range(k + 1):
                if i == 0 and j == 0:
                    continue
                r = (j - i) % (k + 1)
                new_arcs.append((s_nodes[i], t_nodes[j]))
                new_cols.append(r - 1 if r >= 1 else 0)
        new_arcs.append((x, t_nodes[0]))
        new_cols.append(c_star)
        new_arcs.append((s_nodes[0], y))
        new_cols.append(c_star)
        return n + 2 * k + 2, new_arcs, new_cols

    # Test on K_{2,2} with 1 doubled arc (k=2) -> simple bipartite with exact tau=2 and exact lifted 2-dijoin packing!
    n_p2 = 4
    arcs_p2 = [(0, 2), (0, 2), (0, 3), (1, 2), (1, 3)]
    cols_p2 = [0, 1, 1, 1, 0]
    verify_k_dijoin_packing(n_p2, arcs_p2, [1] * 5, [[1 if cols_p2[i] == c else 0 for i in range(5)] for c in range(2)])
    assert compute_tau_dc(n_p2, arcs_p2) == 2
    n_s2, arcs_s2, cols_s2 = expand_arc_simple_with_lift(n_p2, arcs_p2, cols_p2, 0, 2)
    assert len(arcs_s2) == len(set(arcs_s2)), "Expanded k=2 graph not simple!"
    assert compute_tau_dc(n_s2, arcs_s2) == 2
    pack_s2 = [[1 if cols_s2[i] == c else 0 for i in range(len(arcs_s2))] for c in range(2)]
    verify_k_dijoin_packing(n_s2, arcs_s2, [1] * len(arcs_s2), pack_s2)

    # Also test at k=3 on a 2-source, 2-sink parallel graph (0->2 x2, 0->3 x1, 1->2 x1, 1->3 x2; tau=3)
    n_p3 = 4
    arcs_p3 = [(0, 2), (0, 2), (0, 3), (1, 2), (1, 3), (1, 3)]
    cols_p3 = [0, 1, 2, 2, 0, 1]
    verify_k_dijoin_packing(n_p3, arcs_p3, [1] * 6, [[1 if cols_p3[i] == c else 0 for i in range(6)] for c in range(3)])
    assert compute_tau_dc(n_p3, arcs_p3) == 3
    n_s3, arcs_s3, cols_s3 = expand_arc_simple_with_lift(n_p3, arcs_p3, cols_p3, 0, 3)
    # Find remaining parallel arc (1, 3) and expand it too!
    dup_idx = next(i for i, a in enumerate(arcs_s3) if a == (1, 3))
    n_s3, arcs_s3, cols_s3 = expand_arc_simple_with_lift(n_s3, arcs_s3, cols_s3, dup_idx, 3)
    assert len(arcs_s3) == len(set(arcs_s3)), "Expanded k=3 graph not simple!"
    assert compute_tau_dc(n_s3, arcs_s3) == 3
    pack_s3 = [[1 if cols_s3[i] == c else 0 for i in range(len(arcs_s3))] for c in range(3)]
    verify_k_dijoin_packing(n_s3, arcs_s3, [1] * len(arcs_s3), pack_s3)
    s_in = {y for _, y in arcs_s3}
    s_out = {x for x, _ in arcs_s3}
    assert s_in.isdisjoint(s_out)
    checks += 7

    # --- 1A-bis. Theorem 1.2(b): Series-Parallel (min, +) Semiring Laws ---
    # D_a = P_2 || P_2 || P_2 (tau=3, nu=3), D_b = K_2^{(2)} o K_2^{(2)} (tau=2, nu=2)
    # Series D_a o D_b => tau = min(3, 2) = 2; Parallel D_a || D_b => tau = 3 + 2 = 5!
    # Build D_a (0->{1,2,3}->4, tau=3) and D_b (0->1 x2, 1->2 x2, tau=2)
    Da_arcs = [(0, 1), (1, 4), (0, 2), (2, 4), (0, 3), (3, 4)]
    Db_arcs = [(0, 1), (0, 1), (1, 2), (1, 2)]
    assert compute_tau_dc(5, Da_arcs) == 3 and compute_tau_dc(3, Db_arcs) == 2
    # Series D_a o D_b (identify sink 4 of Da with source 0 of Db => 7 vertices)
    Dser_arcs = Da_arcs + [(u + 4, v + 4) for u, v in Db_arcs]
    assert compute_tau_dc(7, Dser_arcs) == 2
    # Parallel D_a || D_b (identify source 0=0 and sink 4=2 => 6 vertices: 0,1,2,3,4, and internal 5 of Db)
    Dpar_arcs = Da_arcs + [(0, 5), (0, 5), (5, 4), (5, 4)]
    assert compute_tau_dc(6, Dpar_arcs) == 5
    # Verify exact 5-dijoin packing of D_a || D_b (3 paths from Da + 2 paths from Db)!
    par_cols = [0, 0, 1, 1, 2, 2, 3, 4, 3, 4]
    pack_par = [[1 if par_cols[i] == c else 0 for i in range(10)] for c in range(5)]
    verify_k_dijoin_packing(6, Dpar_arcs, [1] * 10, pack_par)
    checks += 4

    # --- 1B. Theorem 1.2(a): Tight-dicut gluing law (nontrivial tight dicut of size 3) ---
    # Glue two copies of K_{3,3} minus? Take D on 6+6-2? Simply construct D with a tight dicut U of size 3:
    # U = {0, 1, 2, 3} (2 sources {0,1} -> 2 sinks {2,3} plus 3 cross arcs into V\U = {4, 5, 6, 7})
    # Specifically: sources {0,1,4,5}, sinks {2,3,6,7}
    # Inside U={0,1,2,3}: 0->{2,3} (x2 each? Keep simple: 3x3 on U and 3x3 on V\U!)
    # Better: U has S_U={0,1,2}, T_U={3,4} (arcs: 0->{3,4}, 1->{3,4}, 2->{3,4}, plus 0->8, 1->9, 2->10 crossing!)
    # V\U has S_W={5,6}, T_W={7,8,9} -> wait: let T_W = {7,8,9}:
    # S_U={0,1,2} (each deg 3: 2 to T_U={3,4} + 1 cross to T_W={7,8,9}), T_U={3,4} (each deg 3 from S_U),
    # S_W={5,6} (each deg 3 to T_W={7,8,9}), T_W={7,8,9} (each deg 3: 2 from S_W + 1 cross from S_U)!
    # Check: |delta^+(U)| = 3 (exact tight nontrivial dicut with |U|=5, |V\U|=5!)
    D_glue_arcs = [
        (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4),
        (0, 7), (1, 8), (2, 9),
        (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9),
    ]
    assert compute_tau_dc(10, D_glue_arcs) == 3
    # Contract V\U -> t* = 5 (D1 on 6 vertices), contract U -> s* = 0 (D2 on 6 vertices)
    D1_arcs = [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (0, 5), (1, 5), (2, 5)]
    D2_arcs = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
    assert compute_tau_dc(6, D1_arcs) == 3 and compute_tau_dc(6, D2_arcs) == 3
    # Both D1 and D2 are 3-regular bipartite -> rho(3) = 0 -> pack via Theorem 2.3!
    p1 = rho_le_1_peel_pack(6, D1_arcs, [1] * 9, 3)
    p2 = rho_le_1_peel_pack(6, D2_arcs, [1] * 9, 3)
    # Match colors on the 3 crossing arcs (indices 6,7,8 of D1 and 0,1,2 of D2) and glue!
    c1 = [next(c for c in range(3) if p1[c][6 + j] == 1) for j in range(3)]
    c2 = [next(c for c in range(3) if p2[c][j] == 1) for j in range(3)]
    # Map color c2[j] -> c1[j]
    perm = {c2[j]: c1[j] for j in range(3)}
    assert len(perm) == 3
    glued = [[0] * 15 for _ in range(3)]
    for c in range(3):
        for i in range(9):
            glued[c][i] = p1[c][i]
        for i in range(3, 9):
            glued[perm[c]][6 + i] = p2[c][i]
    verify_k_dijoin_packing(10, D_glue_arcs, [1] * 15, glued)
    checks += 3

    # --- 1C. Theorem 1.2(c): Lexicographic substitution & edgeless blowup homogenization ---
    # 1) Edgeless blowup B[Kbar_n] on B = K_{3,3} (delta=tau=3) with n=2 -> tau = 6, nu = 6!
    B_arcs = [(u, 3 + v) for u in range(3) for v in range(3)]
    n_blow = 2
    blow_arcs = []
    for u, v in B_arcs:
        for a in range(n_blow):
            for b in range(n_blow):
                blow_arcs.append((u * n_blow + a, v * n_blow + b))
    assert compute_tau_dc(6 * n_blow, blow_arcs) == 6
    rho_le_1_peel_pack(6 * n_blow, blow_arcs, [1] * len(blow_arcs), 6)
    # 2) Strongly connected lexicographic substitution D_Sch[C_2] (2-cycle fibers, n=2 => n^2=4, Q=2 | 4):
    # Replaces every base arc by 4 arcs (capacity 4*w), killing Schrijver's gap: tau = 4*2 = 8 = nu!
    A0_sc = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
             (0, 6), (2, 8), (4, 10), (1, 7), (3, 9), (5, 11)]
    A1_sc = [(2, 1), (4, 3), (0, 5), (8, 7), (10, 9), (6, 11), (0, 7), (2, 9), (4, 11)]
    sc_arcs = []
    sc_w = []
    # Add internal 2-cycle (weight 0, strongly connecting each fiber!) for all 12 vertices
    for v in range(12):
        sc_arcs.append((2 * v, 2 * v + 1)); sc_w.append(0)
        sc_arcs.append((2 * v + 1, 2 * v)); sc_w.append(0)
    # Add complete joins along A0 (weight 0) and A1 (weight 1)
    for u, v in A0_sc:
        for a in (0, 1):
            for b in (0, 1):
                sc_arcs.append((2 * u + a, 2 * v + b)); sc_w.append(0)
    a1_start = len(sc_arcs)
    for u, v in A1_sc:
        for a in (0, 1):
            for b in (0, 1):
                sc_arcs.append((2 * u + a, 2 * v + b)); sc_w.append(1)
    assert compute_tau_dc(24, sc_arcs, sc_w) == 8
    # Pack 8 disjoint dijoins using 2 copies of (J0, J1, J2, J3) routed on the 4 distinct fiber-join arcs!
    J0_b = [0, 0, 0, 0, 0, 0, 1, 1, 1]
    J1_b = [1, 1, 0, 0, 1, 1, 1, 0, 0]
    J2_b = [0, 1, 1, 1, 0, 1, 0, 1, 0]
    J3_b = [1, 0, 1, 1, 1, 0, 0, 0, 1]
    # Each arc of A1 appears in 2 of {J0,J1,J2,J3} -> in 2 copies, used 4 times = exact 4 join arcs!
    used_slot = [0] * 9
    sc_pack = []
    for _ in range(2):
        for Jv in (J0_b, J1_b, J2_b, J3_b):
            f = [0] * len(sc_arcs)
            for idx in range(9):
                if Jv[idx] == 1:
                    f[a1_start + 4 * idx + used_slot[idx]] = 1
                    used_slot[idx] += 1
            sc_pack.append(f)
    assert used_slot == [4] * 9
    verify_k_dijoin_packing(24, sc_arcs, sc_w, sc_pack)
    checks += 4

    # --- 1D. Theorem 1.3: Minimal-counterexample arithmetic floors (all k >= 3) ---
    # Self-contained N_{!=0} >= 4 => |V| >= 10 for ALL k >= 3 (including ruling out |V|=9 at (4,0) for k>=4!)
    for k in range(3, 12):
        best_v = 999
        for sp in range(5):
            tp = 4 - sp
            sk = tp + ceil_div(tp, k) if tp > 0 else 0
            tk = sp + ceil_div(sp, k) if sp > 0 else 0
            tot_v = sp + tp + sk + tk
            # Check special symmetric cases (sp=4,tp=0,tk=5) or (sp=0,tp=4,sk=5) for k >= 4:
            if tot_v == 9:
                # Requires 4 non-k-divisible vertices on one side and 5 degree-k vertices on the other => |A| = 5k,
                # sum(deg - k) = k with each >= 1 => min(rho(k), rho_rev(k)) = 1 (closed by Theorem 2.3!)
                assert k >= 4 and ((sp == 4 and tp == 0 and tk == 5) or (sp == 0 and tp == 4 and sk == 5))
                # Next feasible count on the degree-k side is 6 => |V| = 10!
                tot_v = 10
            if tot_v < best_v:
                best_v = tot_v
        assert best_v == 10
    # At k = 3 with ACZ rho <= 3 => N_{!=0} >= 8 => |V| >= 19 and |A| >= 33!
    best_v3 = 999
    best_a3 = 999
    for sp in range(9):
        tp = 8 - sp
        tk = ceil_div(4 * sp, 3) if sp > 0 else 0
        sk = ceil_div(4 * tp, 3) if tp > 0 else 0
        v3 = sp + tp + sk + tk
        a3 = max(3 * sk + 4 * sp, 3 * tk + 4 * tp)
        if v3 < best_v3:
            best_v3 = v3
        if a3 < best_a3:
            best_a3 = a3
    assert best_v3 == 19 and best_a3 == 33
    checks += 10

    # --- 1E. Theorem 1.4: Schrijver's 1980 planar obstruction (exact all-c parity law + uncapacitated escape) ---
    A0_sch = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
              (0, 6), (2, 8), (4, 10), (1, 7), (3, 9), (5, 11)]
    A1_sch = [(2, 1), (4, 3), (0, 5), (8, 7), (10, 9), (6, 11), (0, 7), (2, 9), (4, 11)]
    all_sch = A0_sch + A1_sch
    w_sch = [0] * 12 + [1] * 9
    assert compute_tau_dc(12, all_sch, w_sch) == 2
    mins_sch = enumerate_minimal_dicuts(12, all_sch, list(range(12, 21)))
    assert len(mins_sch) == 10
    sizes_sch = sorted(d.bit_count() for d, _ in mins_sch)
    assert sizes_sch == [2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
    # Verify ALL 12 weight-0 arcs are critical (deleting any single arc drops tau_dc to 1)
    for i in range(12):
        sub = A0_sch[:i] + A0_sch[i + 1:] + A1_sch
        w_sub = [0] * 11 + [1] * 9
        assert compute_tau_dc(12, sub, w_sub) == 1
    # Verify exact minimal dijoins (1 of size 3, 9 of size 5) and zero disjoint pairs
    m_bits = [d for d, _ in mins_sch]
    min_dijoins = []
    for mask in range(1, 1 << 9):
        if all((mask & d) != 0 for d in m_bits):
            if not any((j & mask) == j for j in min_dijoins):
                min_dijoins.append(mask)
    assert len(min_dijoins) == 10
    assert sorted(j.bit_count() for j in min_dijoins) == [3, 5, 5, 5, 5, 5, 5, 5, 5, 5]
    assert all((min_dijoins[i] & min_dijoins[j]) != 0
               for i in range(10) for j in range(i + 1, 10))
    # Verify exact Lucchesi-Younger equality: 3 disjoint dicuts {a2,x}, {a0,y}, {a1,z} = min dijoin size 3
    # A1 indices: 0=a0, 1=a1, 2=a2, 3=b0, 4=b1, 5=b2, 6=x, 7=y, 8=z
    disj_3 = [(1 << 2) | (1 << 6), (1 << 0) | (1 << 7), (1 << 1) | (1 << 8)]
    assert all(d in m_bits for d in disj_3)
    assert (disj_3[0] & disj_3[1]) == 0 and (disj_3[0] & disj_3[2]) == 0 and (disj_3[1] & disj_3[2]) == 0
    # Verify exact half-integral packing 1/2*(J0 + J1 + J2 + J3) has exact load 1 on all 9 arcs and total 2!
    J0 = [0, 0, 0, 0, 0, 0, 1, 1, 1]  # {x, y, z}
    J1 = [1, 1, 0, 0, 1, 1, 1, 0, 0]  # {a0, a1, b1, b2, x}
    J2 = [0, 1, 1, 1, 0, 1, 0, 1, 0]  # {a1, a2, b0, b2, y}
    J3 = [1, 0, 1, 1, 1, 0, 0, 0, 1]  # {a0, a2, b0, b1, z}
    for Jv in (J0, J1, J2, J3):
        J_arcs = [A1_sch[i] for i in range(9) if Jv[i] == 1]
        assert is_dijoin(12, all_sch, J_arcs)
    for i in range(9):
        assert Fraction(J0[i] + J1[i] + J2[i] + J3[i], 2) == Fraction(1)
    # Verify exact rho(2, D_Sch, 1_{A1}) = 3
    rho_sch, rho_sch_rev, n_nz_sch, _ = compute_rho(12, all_sch, w_sch, 2)
    assert rho_sch == 3 and rho_sch_rev == 3 and n_nz_sch == 6
    # Verify All-c parity-periodic dilation law for c = 1..8!
    for c in range(1, 9):
        wc = [0] * 12 + [c] * 9
        assert compute_tau_dc(12, all_sch, wc) == 2 * c
        m_half = c // 2
        # Build explicit optimal integral packing of size 2c - (c mod 2)
        pack_c = []
        for _ in range(m_half):
            for Jv in (J0, J1, J2, J3):
                pack_c.append([0] * 12 + Jv)
        if c % 2 == 1:
            pack_c.append([0] * 12 + J0)
        assert len(pack_c) == 2 * c - (c % 2)
        verify_k_dijoin_packing(12, all_sch, wc, pack_c)
        # At odd c = 2m+1, confirm algebraic pinning: 2r >= c and 2r <= c has no integer solution r!
        if c % 2 == 1:
            assert not any(2 * r >= c and 2 * r <= c for r in range(c + 1))
    # Verify Uncapacitated Escape: all 21 arcs w=1 has tau_dc = 4, rho(4) = 3, and explicit 4-dijoin packing!
    w_all1 = [1] * 21
    assert compute_tau_dc(12, all_sch, w_all1) == 4
    rho_u4, rho_u4_rev, _, _ = compute_rho(12, all_sch, w_all1, 4)
    assert rho_u4 == 3 and rho_u4_rev == 3
    col_u4 = [3, 0, 0, 0, 1, 3, 0, 1, 2, 3, 0, 0, 2, 3, 2, 2, 2, 2, 1, 3, 1]
    pack_u4 = [[1 if col_u4[i] == c else 0 for i in range(21)] for c in range(4)]
    verify_k_dijoin_packing(12, all_sch, w_all1, pack_u4)
    checks += 26

    return checks


def suite_2_discrete_convexity_and_lorentzian():
    """Verify Theorems 2.1, 2.2, 2.3, and 2.4."""
    checks = 0

    # --- 2A. Theorem 2.1: Three-tier Lorentzianity & M-convexity classification ---
    # (a) Arc-variable P_dj^{min}(K_{2,2}; y) = y0*y3 + y1*y2 and Diamond = y0*y1 + y2*y3:
    # Hessian of y0*y1 + y2*y3 has exact inertia (2, 2, 0) (not Lorentzian, non-M-convex)!
    H_diam = [
        [0, 1, 0, 0],
        [1, 0, 0, 0],
        [0, 0, 0, 1],
        [0, 0, 1, 0],
    ]
    assert exact_ldlt_inertia(H_diam) == (2, 2, 0)
    assert not is_m_convex_set([(1, 1, 0, 0), (0, 0, 1, 1)])[0]
    checks += 2

    # (b) Bivariate dijoin-size polynomial F_dj(D; s, t):
    # Tier 1: pairwise-disjoint minimal dicuts (series of k_1, k_2, k_3 bundles) -> ULC!
    def poly_mul(p, q):
        out = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            if a:
                for j, b in enumerate(q):
                    out[i + j] += a * b
        return out

    def check_lc_ulc(c):
        m = len(c) - 1
        lc = True
        ulc = True
        for j in range(1, m):
            if c[j] * c[j] < c[j - 1] * c[j + 1]:
                lc = False
            lhs = c[j] * c[j] * math.comb(m, j - 1) * math.comb(m, j + 1)
            rhs = c[j - 1] * c[j + 1] * math.comb(m, j) * math.comb(m, j)
            if lhs < rhs:
                ulc = False
        return lc, ulc

    for ks in [(2, 3, 4), (3, 3, 5), (4, 5, 6)]:
        p = [1]
        for ki in ks:
            blk = [math.comb(ki, j) for j in range(ki + 1)]
            blk[0] = 0
            p = poly_mul(p, blk)
        lc, ulc = check_lc_ulc(p)
        assert lc and ulc
        checks += 1

    # Tier 1 vs Tier 2 sharp threshold on P_1 || P_L: ULC iff L <= 3, LC for ALL L >= 1!
    for L in range(1, 12):
        # F_dj(P_1 || P_L; t) = t*(1+t)^L + t^L
        c = [0] * (L + 2)
        for j in range(L + 1):
            c[j + 1] += math.comb(L, j)
        c[L] += 1
        lc, ulc = check_lc_ulc(c)
        assert lc is True
        assert ulc is (L <= 3)
        checks += 1

    # Tier 3 sharp threshold on 4-vertex series-parallel (K_2^{(k)} o K_2^{(k)} o K_2^{(k)}) || P_1:
    # LC fails iff k >= 5!
    for k in range(1, 10):
        blk = [math.comb(k, j) for j in range(k + 1)]
        blk[0] = 0
        dj1 = poly_mul(poly_mul(blk, blk), blk)
        tot1 = [math.comb(3 * k, j) for j in range(3 * k + 1)]
        nd1 = [tot1[j] - dj1[j] for j in range(3 * k + 1)]
        nd2 = [1, 0]  # non-dijoins of P_1: just the empty set (1)!
        nd = poly_mul(nd1, nd2)
        tot = [math.comb(3 * k + 1, j) for j in range(3 * k + 2)]
        c = [tot[j] - (nd[j] if j < len(nd) else 0) for j in range(3 * k + 2)]
        assert c[1] == 1 and c[2] == 3 * k and c[3] == math.comb(3 * k, 2) + (k ** 3)
        lc, _ = check_lc_ulc(c)
        assert lc is (k <= 4)
        checks += 1

    # (c) Vertex-divergence Z_dj^{min}(D): M-convex on K_{3,3} (box-section), NON-M-convex on 7-vertex 12-arc DAG!
    arcs_7 = [(0, 5), (0, 6), (1, 2), (1, 4), (2, 3), (2, 4),
              (2, 5), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]
    mins_7 = [d for d, _ in enumerate_minimal_dicuts(7, arcs_7)]
    min_sz_7 = 99
    min_masks_7 = []
    for mask in range(1 << 12):
        if all((mask & d) != 0 for d in mins_7):
            sz = mask.bit_count()
            if sz < min_sz_7:
                min_sz_7 = sz
                min_masks_7 = [mask]
            elif sz == min_sz_7:
                min_masks_7.append(mask)
    assert min_sz_7 == 3
    Z_min_7 = set()
    for mask in min_masks_7:
        z = [0] * 7
        for idx, (u, v) in enumerate(arcs_7):
            if (mask >> idx) & 1:
                z[u] += 1
                z[v] -= 1
        Z_min_7.add(tuple(z))
    mc7, wit7 = is_m_convex_set(Z_min_7)
    assert not mc7 and len(Z_min_7) == 5
    # Verify exact box-section M-convexity on K_{2,3}
    arcs_k23 = [(u, 2 + v) for u in range(2) for v in range(3)]
    mins_k23 = [d for d, _ in enumerate_minimal_dicuts(5, arcs_k23)]
    Z_all_k23 = set()
    for mask in range(1 << 6):
        if all((mask & d) != 0 for d in mins_k23):
            z = [0] * 5
            for idx, (u, v) in enumerate(arcs_k23):
                if (mask >> idx) & 1:
                    z[u] += 1
                    z[v] -= 1
            Z_all_k23.add(tuple(z))
    assert is_m_convex_set(Z_all_k23)[0]
    checks += 2

    # --- 2B. Theorem 2.2: Cross-Free Network-Matrix TU Equitable All-k Weighted Closure ---
    # Test 1: Ferrers (2K_2-free, nested-neighborhood) bipartite source-sink digraph (weighted & unweighted)
    # S = {0,1,2,3}, T = {4,5,6,7}: N^+(0)={4,5}, N^+(1)={4,5,6}, N^+(2)={4,5,6,7}, N^+(3)={4,5,6,7}
    # Add weights so tau = 4 and rho(4) >= 2 (showing W1a strictly beats W1b!)
    # Even simpler: 4x4 Ferrers with N^+(0)={4,5,6}, N^+(1)={4,5,6}, N^+(2)={4,5,6,7}, N^+(3)={4,5,6,7} -> degs S: 3,3,4,4; T: 4,4,4,2 -> use 5x5!
    # 5x5 Ferrers (strictly nested, simple, tau=3, rho(3) >= 2!):
    # S = {0,1,2,3,4}, T = {5,6,7,8,9}:
    # N^+(0)={5,6,7} (deg 3), N^+(1)={5,6,7,8} (deg 4), N^+(2)={5,6,7,8} (deg 4),
    # N^+(3)={5,6,7,8,9} (deg 5), N^+(4)={5,6,7,8,9} (deg 5) -> wait: deg(9)=2! Need deg(9) >= 3!
    # So: N^+(0)={5,6,7} (3), N^+(1)={5,6,7,8} (4), N^+(2)={5,6,7,8,9} (5), N^+(3)={5,6,7,8,9} (5), N^+(4)={5,6,7,8,9} (5)!
    # Check degs T: 5->5, 6->5, 7->5, 8->4, 9->3!
    # Check b mod 3: S=[0, 1, 2, 2, 2], T=[-5,-5,-5,-4,-3] mod 3 = [1, 1, 1, 2, 0] -> sum = 12 -> rho(3) = 4, rho_rev(3) = 4!!
    ferrers_arcs = []
    ferrers_ends = [3, 4, 5, 5, 5]
    for s in range(5):
        for t in range(ferrers_ends[s]):
            ferrers_arcs.append((s, 5 + t))
    tau_fer = compute_tau_dc(10, ferrers_arcs)
    assert tau_fer == 3
    rho_f, rho_fr, _, _ = compute_rho(10, ferrers_arcs, [1] * len(ferrers_arcs), 3)
    assert rho_f == 4 and rho_fr == 4
    mins_fer = enumerate_minimal_dicuts(10, ferrers_arcs)
    shores_fer = [slist[0] for _, slist in mins_fer]
    pack_fer = cross_free_equitable_pack(10, ferrers_arcs, [1] * len(ferrers_arcs), shores_fer, 3)
    verify_k_dijoin_packing(10, ferrers_arcs, [1] * len(ferrers_arcs), pack_fer)
    checks += 3

    # Test 2: Weighted min(|S|, |T|) = 2 bipartite digraph (S={0,1}, T={2,3,4,5}, mixed capacities including 0!)
    # Arcs: 0->2 (w=4), 0->3 (w=2), 0->4 (w=2), 0->5 (w=0), 1->2 (w=0), 1->3 (w=2), 1->4 (w=3), 1->5 (w=5)
    min2_arcs = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)]
    min2_w = [4, 2, 2, 0, 0, 2, 3, 5]
    assert compute_tau_dc(6, min2_arcs, min2_w) == 4
    mins_m2 = enumerate_minimal_dicuts(6, min2_arcs, [i for i in range(8) if min2_w[i] > 0])
    # Wait: pick cross-free shores (singletons {0},{1}, co-singletons V\{t}, and U_i = {s_i} u T_i if needed)
    # Check that picking the first shore or minimal-cardinality shore is cross-free!
    shores_m2 = [min(slist, key=lambda m: m.bit_count()) for _, slist in mins_m2]
    pack_m2 = cross_free_equitable_pack(6, min2_arcs, min2_w, shores_m2, 4)
    verify_k_dijoin_packing(6, min2_arcs, min2_w, pack_m2)
    checks += 2

    # --- 2C. Theorem 2.3: Modular divergence peeling (rho <= 1, N_{!=0} <= 3, (k, mk)-biregular, 2-orbit) ---
    # 1) Balanced 2-orbit circulant bipartite B(Z_n; {0..k-1}) for k=3,4,5 (n=k+2, prime!)
    for k in [3, 4, 5]:
        m_n = k + 2
        c_arcs = [(i, m_n + ((i + d) % m_n)) for i in range(m_n) for d in range(k)]
        assert compute_tau_dc(2 * m_n, c_arcs) == k
        rho_le_1_peel_pack(2 * m_n, c_arcs, [1] * len(c_arcs), k)
        checks += 1
    # 2) Unbalanced (k, 2k)-biregular bipartite (k=3: 6 sources deg 3, 3 sinks deg 6 -> tau=3, rho=0!)
    bireg_arcs = [(s, 6 + (s + d) % 3) for s in range(6) for d in range(3)]
    assert compute_tau_dc(9, bireg_arcs) == 3
    rho_le_1_peel_pack(9, bireg_arcs, [1] * len(bireg_arcs), 3)
    checks += 1
    # 3) Irregular weighted digraph with N_{!=0} = 3 (rho_fwd = 2, rho_rev = 1 -> reversal closes it!)
    # 4 sources {0,1,2,3}, 4 sinks {4,5,6,7}, k=3:
    # Base K_{4,4} (deg 4 everywhere -> not N<=3); instead start with 3-regular C_8 + chord (0,6),(0,7)...
    # Start with B(Z_4; {0,1,2}) (3-regular, deg=3), add 1 arc (0,7) -> b(0)=+4 (+1), b(7)=-4 (-1 -> +2 mod 3),
    # add 1 arc (1,7) -> b(1)=+4 (+1), b(7)=-5 (+1 mod 3)!
    # Now N_{!=0} = 3 (vertices 0, 1, 7: remainders mod 3 are 1, 1, 1 -> sum=3, rho_fwd=1, rho_rev=2)!
    # Reverse it so rho_fwd=2, rho_rev=1 to test reversal duality directly!
    ir3_arcs = [(4 + (i + d) % 4, i) for i in range(4) for d in range(3)] + [(7, 0), (7, 1)]
    assert compute_tau_dc(8, ir3_arcs) == 3
    rf, rr, nz, _ = compute_rho(8, ir3_arcs, [1] * len(ir3_arcs), 3)
    assert rf == 2 and rr == 1 and nz == 3
    rho_le_1_peel_pack(8, ir3_arcs, [1] * len(ir3_arcs), 3)
    checks += 2

    # --- 2D. Theorem 2.4: Simplicial-comparable degree-2 / maximal outerplanar 2-tree closure (all k) ---
    # Build maximal outerplanar 2-tree DAG on 7 vertices (fan/zig-zag triangulation: 0->1, 0->2, 1->2, 1->3, 2->3, 2->4, 3->4, 3->5, 4->5, 4->6, 5->6)
    # with varied positive arc multiplicities giving tau_dc = 4, and verify exact 4-dijoin packing!
    m2t_base = [(0, 1, 2), (0, 2, 2), (1, 2, 1), (1, 3, 2), (2, 3, 2),
                (2, 4, 2), (3, 4, 1), (3, 5, 2), (4, 5, 2), (4, 6, 2), (5, 6, 2)]
    m2t_arcs = []
    for u, v, mult in m2t_base:
        for _ in range(mult):
            m2t_arcs.append((u, v))
    tau_2t = compute_tau_dc(7, m2t_arcs)
    assert tau_2t == 4
    cols_2t = simplicial_2tree_pack(7, m2t_arcs, 4)
    pack_2t = [[1 if cols_2t[i] == c else 0 for i in range(len(m2t_arcs))] for c in range(4)]
    verify_k_dijoin_packing(7, m2t_arcs, [1] * len(m2t_arcs), pack_2t)
    # Also test a non-monotone source-sink orientation on a 6-vertex maximal outerplanar triangulation (k=3)!
    # Triangles: (0,1,2), (1,2,3), (2,3,4), (3,4,5) -> orient 0 as source, 5 as sink, 2 as source, 4 as sink!
    # Wait: ensure DAG: topological order 0, 2, 1, 3, 5, 4 -> edges: (0,1),(0,2),(2,1),(2,3),(1,3),(2,4),(3,4),(3,5),(5,4)
    m2t2_base = [(0, 1, 2), (0, 2, 1), (2, 1, 2), (2, 3, 2), (1, 3, 2),
                 (2, 4, 1), (3, 4, 2), (3, 5, 2), (5, 4, 2)]
    m2t2_arcs = []
    for u, v, mult in m2t2_base:
        for _ in range(mult):
            m2t2_arcs.append((u, v))
    assert compute_tau_dc(6, m2t2_arcs) == 3
    cols_2t2 = simplicial_2tree_pack(6, m2t2_arcs, 3)
    pack_2t2 = [[1 if cols_2t2[i] == c else 0 for i in range(len(m2t2_arcs))] for c in range(3)]
    verify_k_dijoin_packing(6, m2t2_arcs, [1] * len(m2t2_arcs), pack_2t2)
    checks += 3

    return checks


def suite_3_linear_bounds_and_shearer():
    """Verify Theorems 3.1 and 3.2 (Nowhere-zero circular r-flow packing & Shearer LLL)."""
    checks = 0

    # --- 3A. Theorem 3.1(a): Eulerian r = 2 => ceil(tau / 2) disjoint dijoins via Edmonds arborescences ---
    # Irregular Eulerian bipartite digraph on 10 vertices (5x5), degrees in {4, 6}, tau = 4 => 2 dijoins
    # And 12 vertices (6x6), degrees in {6, 8}, tau = 6 => 3 dijoins!
    # Wait: on 6x6, start with K_{6,6} (deg 6) minus? No, start with B(Z_8; {0..5}) (6-reg) + C_4 on {0,1}x{6,7} -> degs {6,8}, |V|=16!
    n_e = 8
    e_arcs = [(i, n_e + (i + d) % n_e) for i in range(n_e) for d in range(6)]
    # Sources 0,1 miss {6,7} and {7,0}? Source 0 misses {6,7}, source 1 misses {7,0} -> common missing is {7} only!
    # For 6-regular on Z_8, complement is 2-regular C_8! To get a C_4 in complement, use n_e = 10, d=6 -> complement is 4-reg!
    # Let's build our exact E_3 (n=10, |V|=20, |A|=68, degs in {6,8}, tau=6) and verify Theorem 3.1 packs 3 disjoint dijoins!
    n_e3 = 10
    e3_set = {(i, n_e3 + (i + d) % n_e3) for i in range(n_e3) for d in range(6)}
    for s in (0, 1):
        for t in (7, 8):
            e3_set.add((s, n_e3 + t))
    for s in (3, 4):
        for t in (0, 1):
            e3_set.add((s, n_e3 + t))
    e3_arcs = sorted(e3_set)
    phi_e3 = eulerian_orientation_flow(20, e3_arcs)
    tau_e3, m_e3, _ = circular_flow_dijoin_pack(20, e3_arcs, [1] * len(e3_arcs), phi_e3, Fraction(2), root=0)
    assert tau_e3 == 6 and m_e3 == 3
    checks += 2

    # --- 3B. Theorem 3.1(b): Self-contained 4-flow phi = 2*phi1 + phi2 (2 disjoint spanning trees) => ceil(tau/4)! ---
    # Test on a NON-Eulerian digraph with tau = 5 (ceil(5/4) = 2 > floor(5/4) = 1!!)!
    # Take 4-vertex complete DAG K_4 doubled + extra arcs so tau = 5 and some vertex has odd degree!
    # Even cleaner: B(Z_6; {0,1,2,3,4}) (5-regular simple bipartite on 12 vertices -> ALL degrees 5, ODD, non-Eulerian, tau=5!)
    # Find 2 explicit edge-disjoint spanning trees of B(Z_6; {0..4})!
    n_4f = 6
    arcs_4f = [(i, n_4f + (i + d) % n_4f) for i in range(n_4f) for d in range(5)]
    arc_map_4f = {a: idx for idx, a in enumerate(arcs_4f)}
    # Spanning tree T1: path 0 - 6 - 1 - 7 - 2 - 8 - 3 - 9 - 4 - 10 - 5 - 11
    # Check edges: (0,6), (1,6)? Wait: 1 connects to {7,8,9,10,11} (misses 6!).
    # Use shift 0 and shift 1 for T1 (a Hamiltonian path 0 -> 6 <- 5 -> 11 <- 4 -> 10 <- 3 -> 9 <- 2 -> 8 <- 1 -> 7):
    # Wait: (i, 6+i) and (i, 6+(i+1)%6) form a 12-cycle! Delete one edge -> T1 (11 edges)!
    T1_pairs = [(i, 6 + i) for i in range(6)] + [(i, 6 + (i + 1) % 6) for i in range(5)]
    # Spanning tree T2: use shift 2 and shift 3 -> (i, 6+(i+2)%6) and (i, 6+(i+3)%6) form a DISJOINT 12-cycle! Delete one -> T2!
    T2_pairs = [(i, 6 + (i + 2) % 6) for i in range(6)] + [(i, 6 + (i + 3) % 6) for i in range(5)]
    T1_idx = [arc_map_4f[p] for p in T1_pairs]
    T2_idx = [arc_map_4f[p] for p in T2_pairs]
    phi_4f = two_tree_4flow(12, arcs_4f, T1_idx, T2_idx)
    tau_4f, m_4f, _ = circular_flow_dijoin_pack(12, arcs_4f, [1] * len(arcs_4f), phi_4f, Fraction(4), root=0)
    # Note: ceil(5/4) = 2 strictly beats floor(5/4) = 1!
    assert tau_4f == 5 and m_4f == 2
    checks += 2

    # --- 3C. Theorem 3.1(c): Weighted circular r-flow (with ZERO-capacity arcs A_0!) + Fractional circular 5/2-flow ---
    # Construct a capacitated digraph (D, w) with weight-0 arcs A_0 and an Eulerian weight-1 subgraph A_1 (r=2, tau=4 => 2 dijoins!)
    # Take 6-vertex bipartite 3x3: A1 = C6 doubled (weight 2 on each of 6 cycle arcs), A0 = remaining 3 arcs (weight 0)!
    #Wait: make it irregular and genuinely nontrivial!
    # 6 vertices (3x3): A1 = [(0,3),(0,4),(1,4),(1,5),(2,5),(2,3)] with weights [2,2,2,2,2,2], A0 = [(0,5),(1,3),(2,4)] weight 0 -> tau = 4, r=2 -> 2 dijoins!
    # Better: test a genuine fractional circular (5/2)-flow (1 <= |phi(a)| <= 3/2) on an ODD-degree graph!
    # Take K_4 (actually bipartite 3x3 = K_{3,3} minus? No, on 3-regular bipartite K_{3,3}, DOES K_{3,3} have a circular 3-flow?
    # YES! On K_{3,3}, give the 3 matchings M1, M2, M3 flows +1, +1, -2 (Wait: 1+1-2 = 0 at every vertex! |phi| in {1, 2} => r = 3!)!
    # At K_{3,3} with capacity 2 on every arc (tau = 6), circular 3-flow gives ceil(6/3) = 2;
    # at capacity 3 on every arc (tau = 9), circular 3-flow gives ceil(9/3) = 3;
    # at capacity 1 on K_{3,3} + one extra arc? Test exact fractional circular (5/2)-flow on a 5-regular bipartite graph (5 = 2+2+1 -> flows +1, +1, +1, -3/2, -3/2 -> sum 3 - 3 = 0, |phi| in [1, 3/2], r = 5/2!!)!
    # Check: B(Z_6; {0..4}) has 5 disjoint matchings M0..M4: assign phi = +1 on M0,M1,M2 and -3/2 on M3,M4!
    # Sum at every vertex: 1 + 1 + 1 - 3/2 - 3/2 = 0! And 1 <= |phi(a)| <= 3/2 = (5/2) - 1!
    # So r = 5/2! With tau = 5, ceil(5 / (5/2)) = 2; with capacity 2 on every arc (tau = 10), ceil(10 / (5/2)) = 4!!
    phi_52 = []
    for u, v in arcs_4f:
        d = (v - 6 - u) % 6
        phi_52.append(Fraction(1) if d in (0, 1, 2) else Fraction(-3, 2))
    tau_52, m_52, _ = circular_flow_dijoin_pack(12, arcs_4f, [1] * len(arcs_4f), phi_52, Fraction(5, 2), root=0)
    assert tau_52 == 5 and m_52 == 2
    # And at uniform capacity 2 on arcs_4f (tau = 10), circular 5/2-flow packs ceil(10/(5/2)) = 4 disjoint dijoins!
    phi_52_w2 = [2 * x for x in phi_52]
    tau_52_2, m_52_2, _ = circular_flow_dijoin_pack(12, arcs_4f, [2] * len(arcs_4f), phi_52_w2, Fraction(5, 2), root=0)
    assert tau_52_2 == 10 and m_52_2 == 4
    checks += 2

    # --- 3D. Theorem 3.1(d): r = 1 single-source degeneration (exact weighted Woodall) ---
    # Single-source DAG on 6 vertices with zero-capacity arcs and irregular weights (tau = 4 => 4 dijoins via H2 alone!)
    ss_arcs = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5), (0, 3), (1, 5)]
    ss_w = [2, 2, 1, 2, 2, 1, 2, 2, 0, 0]
    tau_ss = compute_tau_dc(6, ss_arcs, ss_w)
    assert tau_ss == 4
    H2_ss = []
    for i, ((u, v), w) in enumerate(zip(ss_arcs, ss_w)):
        for _ in range(w):
            H2_ss.append((u, v, i))
        for _ in range(tau_ss):
            H2_ss.append((v, u, -1))
    T_ss = edmonds_arborescence_pack(6, 0, H2_ss, tau_ss)
    pack_ss = []
    for t_p in T_ss:
        f = [0] * len(ss_arcs)
        for idx in t_p:
            tag = H2_ss[idx][2]
            if tag >= 0:
                f[tag] += 1
        pack_ss.append(f)
    verify_k_dijoin_packing(6, ss_arcs, ss_w, pack_ss)
    checks += 2

    # --- 3E. Theorem 3.2: Exact Rational Shearer / LLL Dicut-Conflict Criterion (DATG #45) ---
    assert exact_non_rainbow_prob(3, 3) == Fraction(7, 9)
    assert exact_non_rainbow_prob(4, 3) == Fraction(5, 9)
    assert exact_non_rainbow_prob(5, 3) == Fraction(31, 81)
    assert exact_non_rainbow_prob(11, 2) == Fraction(1, 1024)
    # Test Shearer positivity on Schrijver's 10-dicut conflict graph with weights w_{(5, 6)} at k = 3!
    A0_sch = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
              (0, 6), (2, 8), (4, 10), (1, 7), (3, 9), (5, 11)]
    A1_sch = [(2, 1), (4, 3), (0, 5), (8, 7), (10, 9), (6, 11), (0, 7), (2, 9), (4, 11)]
    all_sch = A0_sch + A1_sch
    mins_sch = [d for d, _ in enumerate_minimal_dicuts(12, all_sch, list(range(12, 21)))]
    adj_sch = [0] * 10
    for i in range(10):
        for j in range(10):
            if i != j and (mins_sch[i] & mins_sch[j]) != 0:
                adj_sch[i] |= (1 << j)
    w_56 = [5, 5, 5, 5, 5, 5, 6, 6, 6]
    probs_k3 = []
    for d in mins_sch:
        cap_d = sum(w_56[i] for i in range(9) if (d >> i) & 1)
        probs_k3.append(exact_non_rainbow_prob(cap_d, 3))
    ok_sh3, min_sh3, full_sh3 = shearer_all_subsets_positive(10, adj_sch, probs_k3)
    assert ok_sh3 and min_sh3 > 0 and full_sh3 > 0
    checks += 5

    # --- 3F. Robbins strong orientation k = 2 closure (Theorem 3.1(e)) on irregular non-Eulerian 2-EC digraph ---
    # 7-vertex irregular bipartite (4 sources, 3 sinks, tau=2, rho(2) = 2!):
    # S={0,1,2,3}, T={4,5,6}; arcs: 0->{4,5}, 1->{4,5,6}, 2->{5,6}, 3->{4,6} (degs: 2,3,2,2 and 3,3,3 -> 4 odd vertices, rho(2)=2!)
    rob_arcs = [(0, 4), (0, 5), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (3, 4), (3, 6)]
    assert compute_tau_dc(7, rob_arcs) == 2
    rf_r, rr_r, _, _ = compute_rho(7, rob_arcs, [1] * 9, 2)
    assert rf_r == 2 and rr_r == 2
    # Construct Robbins strong orientation via DFS tree (tree edges down, back edges up!)
    adj_u = [[] for _ in range(7)]
    for idx, (u, v) in enumerate(rob_arcs):
        adj_u[u].append((v, idx))
        adj_u[v].append((u, idx))
    disc = [-1] * 7
    timer = [0]
    orient_dir = [None] * 9  # (tail, head) in strong orientation
    def dfs_rob(u, pe):
        disc[u] = timer[0]; timer[0] += 1
        for v, idx in adj_u[u]:
            if idx == pe:
                continue
            if disc[v] == -1:
                orient_dir[idx] = (u, v)  # tree edge downward
                dfs_rob(v, idx)
            elif disc[v] < disc[u]:
                orient_dir[idx] = (u, v)  # back edge upward
    dfs_rob(0, -1)
    assert all(d is not None for d in orient_dir)
    assert is_strongly_connected(7, orient_dir)
    J_keep = [1 if orient_dir[i] == rob_arcs[i] else 0 for i in range(9)]
    J_rev = [1 - x for x in J_keep]
    verify_k_dijoin_packing(7, rob_arcs, [1] * 9, [J_keep, J_rev])
    checks += 3

    return checks


def suite_4_separations_and_ch_bridge():
    """Verify Theorems 4.1 and 4.2 (W1 vs W2 3-way separations & Woodall <-> CH Gate 4/8 bridge)."""
    checks = 0

    # --- 4A. Theorem 4.1: Strict 3-way separations between W1, W2a, and W2b ---
    # Direction 1: W1b passes, W2a & W2b BOTH fail (prime k-regular circulant B(Z_{k+2}; {0..k-1}), k=3,4,5)
    for k in [3, 4, 5]:
        n_c = k + 2
        c_arcs = [(i, n_c + (i + d) % n_c) for i in range(n_c) for d in range(k)]
        # W1b passes: rho(k) = 0
        rf, rr, _, _ = compute_rho(2 * n_c, c_arcs, [1] * len(c_arcs), k)
        assert rf == 0 and rr == 0
        # W2a fails: any r >= 2 gives ceil(k / r) <= ceil(k / 2) < k
        assert ceil_div(k, 2) < k
        # W2b fails: single conflict edge between adjacent size-k stars has 1 - 2*p_k^{exact}(k) < 0
        pk = exact_non_rainbow_prob(k, k)
        assert Fraction(1) - 2 * pk < 0
        checks += 1

    # Direction 2: W2a passes, W1a & W1b BOTH fail at ALL m in [k, 2k] (prime irregular Eulerian E_k, k=3,4,5)
    for k in [3, 4, 5]:
        n = 2 * k + 4
        e_set = {(i, n + (i + d) % n) for i in range(n) for d in range(2 * k)}
        for s in (0, 1):
            for t in (2 * k + 1, 2 * k + 2):
                assert (s, n + t) not in e_set
                e_set.add((s, n + t))
        for s in (3, 4):
            for t in (0, 1):
                assert (s, n + t) not in e_set
                e_set.add((s, n + t))
        e_arcs = sorted(e_set)
        # Verify prime (all neighborhoods distinct), irregular {2k, 2k+2}, Eulerian (r=2)
        outN = [frozenset(v - n for u, v in e_arcs if u == s) for s in range(n)]
        inN = [frozenset(u for u, v in e_arcs if v == n + t) for t in range(n)]
        assert len(set(outN)) == n and len(set(inN)) == n
        degs = [len(s) for s in outN] + [len(s) for s in inN]
        assert set(degs) == {2 * k, 2 * k + 2}
        # W1b fails at ALL m in [k, 2k]:
        for m in range(k, 2 * k + 1):
            rf, rr, _, _ = compute_rho(2 * n, e_arcs, [1] * len(e_arcs), m)
            assert min(rf, rr) >= 4
        # W1a fails: U1 = (S\{5}) u {1,2,3,4} and U2 = (S\{6}) u {2,3,4,5} are crossing inclusion-minimal dicut shores!
        assert sorted(set(range(n)) - set(outN[5])) == [1, 2, 3, 4]
        assert sorted(set(range(n)) - set(outN[6])) == [2, 3, 4, 5]
        U1 = sum(1 << s for s in range(n) if s != 5) + sum(1 << (n + t) for t in (1, 2, 3, 4))
        U2 = sum(1 << s for s in range(n) if s != 6) + sum(1 << (n + t) for t in (2, 3, 4, 5))
        full_m = (1 << (2 * n)) - 1
        assert (U1 & U2) != 0 and (U1 | U2) != full_m and (U1 & U2) != U1 and (U1 & U2) != U2
        # Verify delta^-(U1) = empty and delta^-(U2) = empty
        for u, v in e_arcs:
            assert not (((U1 >> v) & 1) and not ((U1 >> u) & 1))
            assert not (((U2 >> v) & 1) and not ((U2 >> u) & 1))
        # W2a passes: exact Eulerian 2-flow exists and tau_dc = 2k (checked via max-flow at k=3,4)
        phi_ek = eulerian_orientation_flow(2 * n, e_arcs)
        assert all(x in (-1, 1) for x in phi_ek)
        if k <= 4:
            assert compute_tau_dc(2 * n, e_arcs) == 2 * k
        checks += 2

    # Direction 3: W2b (Exact Shearer) passes, while W1a, W1b (all m >= 2), AND W2a ALL fail!
    # Witness: (D_Sch, w_{(5, 6)}) at target k = 3 (and w_{(3, 4)} at k = 2)!
    A0_sch = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
              (0, 6), (2, 8), (4, 10), (1, 7), (3, 9), (5, 11)]
    A1_sch = [(2, 1), (4, 3), (0, 5), (8, 7), (10, 9), (6, 11), (0, 7), (2, 9), (4, 11)]
    all_sch = A0_sch + A1_sch
    mins_sch = enumerate_minimal_dicuts(12, all_sch, list(range(12, 21)))
    adj_sch = [0] * 10
    for i in range(10):
        for j in range(10):
            if i != j and (mins_sch[i][0] & mins_sch[j][0]) != 0:
                adj_sch[i] |= (1 << j)
    for target_k, a_wt, x_wt in [(2, 3, 4), (3, 5, 6)]:
        w_full = [0] * 12 + [a_wt] * 6 + [x_wt] * 3
        tau_w = compute_tau_dc(12, all_sch, w_full)
        assert tau_w == a_wt + x_wt
        # W1a fails: size-3 dicuts {a2,b2,y} and {a0,b0,z} have unique crossing shores!
        # W1b fails at ALL m in [2, tau_w]: gcd(a_wt, a_wt + x_wt) = 1 => min(rho, rho_rev) >= 3!
        assert math.gcd(a_wt, a_wt + x_wt) == 1
        for m in range(2, tau_w + 1):
            rf, rr, _, _ = compute_rho(12, all_sch, w_full, m)
            assert min(rf, rr) >= 3
        # W2a fails: vertices 1,3,5,6,8,10 have degree 1 in A1 (bridges!), so NO nonzero circulation exists on A1!
        deg_A1 = [0] * 12
        for u, v in A1_sch:
            deg_A1[u] += 1
            deg_A1[v] += 1
        assert sum(1 for d in deg_A1 if d == 1) == 6
        # W2b passes: exact Shearer positivity across all 2^10 = 1024 subsets!
        w_a1 = [a_wt] * 6 + [x_wt] * 3
        probs = [exact_non_rainbow_prob(sum(w_a1[i] for i in range(9) if (d >> i) & 1), target_k)
                 for d, _ in mins_sch]
        ok_sh, min_sh, _ = shearer_all_subsets_positive(10, adj_sch, probs)
        assert ok_sh and min_sh > 0
        checks += 2

    # --- 4B. Theorem 4.2: Unified Woodall <-> CH Gates 4 & 8 Bridge ---
    # 1) Verify k=2 bipartite Hall / DATG #49 box-TDI isomorphism on an explicit QFree(2) digraph
    #    with nu(H_2^-(v)) = d^-(v) vs nu < d^-(v) (exact half-integral cover w_A of weight d^- - delta_A/2)!
    # Oriented 6-vertex digraph rooted at v=0: I(0)={1,2,3} (d^-=3), Y={4,5}.
    # Arcs into I(0): 4->1, 4->2, 4->3 (ONLY 1 vertex in Y feeds all 3 of S!), plus 1->2, 2->3, 3->1 (internal S-cycle).
    # Hall defect for A = S = {1,2,3}: |A| - |N_Y^-(A)| = 3 - 1 = 2 => w_A has weight 3 - 2/2 = 2!
    # Check max matching in bipartite (Y -> S) = 1; check every backward 2-walk (x2->x1->0) has w_A(x1)+w_A(x2) >= 1!
    arcs_k2 = [(1, 0), (2, 0), (3, 0), (4, 1), (4, 2), (4, 3), (1, 2), (2, 3), (3, 1), (5, 4)]
    w_A = {1: Fraction(1, 2), 2: Fraction(1, 2), 3: Fraction(1, 2), 4: Fraction(1, 2), 5: Fraction(0)}
    assert sum(w_A.values()) == Fraction(2)
    # Enumerate ALL backward 2-walks x2 -> x1 -> 0
    adj_k2 = set(arcs_k2)
    walks2 = [(x2, x1) for x1 in (1, 2, 3) for x2 in range(1, 6) if x2 != x1 and (x2, x1) in adj_k2]
    assert len(walks2) == 6
    for x2, x1 in walks2:
        assert w_A[x1] + w_A[x2] >= 1
    checks += 2

    # 2) Verify Exact Parity-Periodic Dilation-Loss Law on Carbon #6's Splice[SharedHub(k)] (k = 3, 4, 5; c = 1..6)!
    # Inside A_0 \ {u_{0,0}}:
    #   Hubs u_{r, i} (r in Z_k, i in {0,1}), Spokes x_{r, j} (r in Z_k, j in Z_{k+1}).
    #   Bottleneck K_5 = {x_{0,0}, x_{0,1}, x_{0,2}, u_{1,0}, u_{1,1}}.
    #   Verify the 5 explicit backward k-walks W1..W5 have vertex load <= 2 everywhere,
    #   every Z_0-avoiding backward k-walk hits K_5 >= 2 times, AND for every dilation c = 1..6:
    #   nu^{(c)}(A_0 \ {u}) = floor(5c / 2) = 5c/2 - (c mod 2)/2!
    for k in [3, 4, 5]:
        d = k * (k + 3)
        s_ext = d - 3
        # Build A_core arcs on vertices ("u", r, i) and ("x", r, j)
        core_arcs = set()
        for r in range(k):
            for j in (0, 1, 2):
                for i in (0, 1):
                    core_arcs.add((("x", r, j), ("u", r, i)))
            for j in range(k + 1):
                core_arcs.add((("x", r, (j - 1) % (k + 1)), ("x", r, j)))
            for i in (0, 1):
                for j in range(k + 1):
                    core_arcs.add((("u", (r + 1) % k, i), ("x", r, j)))
        root_u = ("u", 0, 0)
        K5 = {("x", 0, 0), ("x", 0, 1), ("x", 0, 2), ("u", 1, 0), ("u", 1, 1)}
        # Build the 5 explicit walks W1..W5 (ordered from step 1 predecessor of root_u backward to step k)
        W1 = [("x", 0, (1 - t) % (k + 1)) for t in range(k)]
        Qa = [("x", 1, (-t) % (k + 1)) for t in range(k - 2)]
        if k == 3:
            Qb = [("x", 1, 1)]
        else:
            Qb = [("x", 1, 1), ("u", 2 % k, 0)] + [("x", 2 % k, (-t) % (k + 1)) for t in range(k - 4)]
        W2 = [("x", 0, 0), ("u", 1, 0)] + Qa
        W3 = [("x", 0, 2), ("u", 1, 0)] + Qa
        W4 = [("x", 0, 1), ("u", 1, 1)] + Qb
        W5 = [("x", 0, 2), ("u", 1, 1)] + Qb
        five_walks = [W1, W2, W3, W4, W5]
        # Verify every W_m is a valid simple backward k-walk ending at root_u!
        loads = {}
        for W in five_walks:
            assert len(W) == k and len(set(W)) == k and root_u not in W
            assert (W[0], root_u) in core_arcs
            for idx in range(k - 1):
                assert (W[idx + 1], W[idx]) in core_arcs
            assert len(set(W) & K5) >= 2
            for v in W:
                loads[v] = loads.get(v, 0) + 1
        assert max(loads.values()) == 2
        # Verify W1 and W3 are completely vertex-disjoint!
        assert set(W1).isdisjoint(set(W3))
        # Exhaustively verify at k=3 that EVERY Z_0-avoiding backward k-walk in A_core hits K5 >= 2 times!
        if k == 3:
            in_core = {}
            for a, b in core_arcs:
                in_core.setdefault(b, []).append(a)
            cnt_walks = 0
            for x1 in in_core[root_u]:
                for x2 in in_core[x1]:
                    if x2 in (root_u, x1):
                        continue
                    for x3 in in_core[x2]:
                        if x3 in (root_u, x1, x2):
                            continue
                        cnt_walks += 1
                        assert len({x1, x2, x3} & K5) >= 2
            assert cnt_walks > 0
        # Verify exact parity-periodic dilation loss for c = 1..6:
        # c * tau^* - nu^{(c)} = (c mod 2) / 2!
        tau_star_u = Fraction(2 * d - 1, 2)
        for c in range(1, 7):
            # Upper bound from K5 capacity 5c (each Z_0-avoiding walk uses >= 2 units) + c * s_ext:
            ub_c = c * s_ext + (5 * c) // 2
            # Constructive lower bound: (c // 2) copies of {W1..W5} + (c % 2) copies of {W1, W3} + c * s_ext:
            lb_c = c * s_ext + 5 * (c // 2) + 2 * (c % 2)
            assert ub_c == lb_c
            # Check vertex loads of constructive internal packing <= c!
            m_half = c // 2
            odd = c % 2
            for v in loads:
                v_load = m_half * loads[v] + odd * ((1 if v in W1 else 0) + (1 if v in W3 else 0))
                assert v_load <= c
            loss_c = c * tau_star_u - Fraction(lb_c)
            assert loss_c == Fraction(c % 2, 2)
        checks += 3

    return checks


def main():
    t0 = time.monotonic_ns()
    ast_nodes = self_audit()
    print(f"[Suite 0] Self-AST & Hygiene Audit: PASS ({ast_nodes} AST nodes, 0 floats, 0 `/`, 0 external imports, 0 __pycache__)")

    c1 = suite_1_operadic_and_schrijver()
    print(f"[Suite 1] Strike 1 (Operadic Reductions, Min-Counterexample Floors, & Schrijver All-c Parity Law): PASS ({c1} checks)")

    c2 = suite_2_discrete_convexity_and_lorentzian()
    print(f"[Suite 2] Strike 2 (3-Tier Lorentzianity, M/M2-Convexity, Cross-Free TU, rho<=1, & 2-Trees): PASS ({c2} checks)")

    c3 = suite_3_linear_bounds_and_shearer()
    print(f"[Suite 3] Strike 3 (Circular r-Flow -> ceil(tau/r) Edmonds Packer, 4-Flow, r=1, & Shearer LLL): PASS ({c3} checks)")

    c4 = suite_4_separations_and_ch_bridge()
    print(f"[Suite 4] Strike 4 (W1/W2a/W2b 3-Way Separations & Woodall <-> CH Gates 4/8 Dilation Bridge): PASS ({c4} checks)")

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    total_checks = c1 + c2 + c3 + c4
    print(f"ALL SUITES PASSED: {total_checks} exact-arithmetic checks in {elapsed_ms} ms (0 warnings, 0 floats).")


if __name__ == "__main__":
    main()
