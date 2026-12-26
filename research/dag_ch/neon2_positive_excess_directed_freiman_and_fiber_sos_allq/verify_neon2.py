#!/usr/bin/env python3
"""
Standalone zero-float, standard-library exact-arithmetic verifier for Neon #2:
Positive-Excess Group-Free Directed Freiman-Plunnecke Theory, Cyclic-Layer
Tower Rigidity, and Markov / Multi-Step Fiber-SOS Weighted All-q CH Certificates.

Strict policy:
- int and fractions.Fraction ONLY (zero float, zero complex, zero '/' ast.Div).
- Python standard library ONLY (no numpy, scipy, sympy, etc.).
- Zero __pycache__ (invoke with python -u -B -W error).
"""

import ast
from collections import deque
from fractions import Fraction
import math
import os
import sys
import time

CHECKS = 0


def check(cond, msg=""):
    global CHECKS
    if not cond:
        raise AssertionError("CHECK FAILED: " + str(msg))
    CHECKS += 1


def fdiv(a, b):
    """Exact Fraction division without using the '/' (ast.Div) operator."""
    if not isinstance(a, Fraction):
        a = Fraction(a)
    if not isinstance(b, Fraction):
        b = Fraction(b)
    if b.numerator == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def ceil_div(a, b):
    """Exact ceiling of integer ratio a / b for b > 0."""
    check(b > 0, "ceil_div denominator must be positive")
    return -((-a) // b)


# ==============================================================================
# Suite [0]: AST Zero-Float & Stdlib-Only Policy Audit
# ==============================================================================
def suite0_ast_audit():
    check(__debug__, "Must run without -O so assertions stay active")
    path = os.path.abspath(__file__)
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    allowed_imports = {
        "ast", "collections", "fractions", "itertools",
        "math", "os", "sys", "time",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            check(
                type(node.value).__name__ not in ("float", "complex"),
                f"Forbidden float/complex literal: {node.value!r}",
            )
        elif isinstance(node, ast.Div):
            raise AssertionError(f"Forbidden ast.Div (/) at line {node.lineno}")
        elif isinstance(node, ast.Name):
            check(
                node.id not in ("float", "complex"),
                f"Forbidden builtin name {node.id} at line {node.lineno}",
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                check(root in allowed_imports, f"Disallowed import: {root}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            check(root in allowed_imports, f"Disallowed from-import: {root}")
    print("[Suite 0] AST zero-float / zero-Div / stdlib-only audit PASSED.")


# ==============================================================================
# Core Exact Digraph Utilities
# ==============================================================================
def is_qfree(n, adj, q):
    """Check whether digraph (n, adj) has no positive closed walk of length <= q."""
    for s in range(n):
        dist = [-1] * n
        dq = deque()
        for v in adj[s]:
            if v == s:
                return False
            if dist[v] == -1:
                dist[v] = 1
                dq.append(v)
        while dq:
            u = dq.popleft()
            d = dist[u]
            if d >= q:
                continue
            for v in adj[u]:
                if v == s:
                    return False
                if dist[v] == -1:
                    dist[v] = d + 1
                    dq.append(v)
    return True


def is_strong(n, adj):
    """Check strong connectivity via forward and reverse BFS from vertex 0."""
    if n == 0:
        return False
    vis = [False] * n
    vis[0] = True
    dq = deque([0])
    cnt = 1
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                cnt += 1
                dq.append(v)
    if cnt != n:
        return False
    radj = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].append(u)
    vis = [False] * n
    vis[0] = True
    dq = deque([0])
    cnt = 1
    while dq:
        u = dq.popleft()
        for v in radj[u]:
            if not vis[v]:
                vis[v] = True
                cnt += 1
                dq.append(v)
    return cnt == n


def is_induced_acyclic(adj, subset):
    """Return (True, sinks) if D[subset] is acyclic, else (False, [])."""
    S = set(subset)
    indeg = {u: 0 for u in S}
    out_in = {u: [] for u in S}
    for u in S:
        for v in adj[u]:
            if v in S:
                out_in[u].append(v)
                indeg[v] += 1
    dq = deque([u for u in S if indeg[u] == 0])
    vis = 0
    while dq:
        u = dq.popleft()
        vis += 1
        for v in out_in[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                dq.append(v)
    if vis != len(S):
        return False, []
    sinks = [u for u in S if len(out_in[u]) == 0]
    return True, sinks


def positive_balls(n, adj, root, max_j):
    """Return list H[0..max_j] where H[j] = H_j(root) (positive reach through j steps)."""
    H = [set()]
    cur = set()
    frontier = {root}
    for _ in range(1, max_j + 1):
        nxt = set()
        for u in frontier:
            for v in adj[u]:
                if v not in cur:
                    nxt.add(v)
        cur = cur | nxt
        H.append(set(cur))
        frontier = nxt
    return H


def cayley_digraph(m, steps):
    """Build Cayley digraph on Z_m with step set `steps`."""
    adj = [set() for _ in range(m)]
    for u in range(m):
        for a in steps:
            adj[u].add((u + a) % m)
    return m, adj


def blowup_digraph(n, adj, k):
    """Build blow-up D[E_k] on n*k vertices."""
    N = n * k
    badj = [set() for _ in range(N)]
    for u in range(n):
        for v in adj[u]:
            for a in range(k):
                for b in range(k):
                    badj[u * k + a].add(v * k + b)
    return N, badj


def substitution_digraph(n_outer, adj_outer, inner_graphs):
    """Build G[H_0, ..., H_{n_outer-1}] where inner_graphs[r] = (n_r, adj_r)."""
    offsets = []
    tot = 0
    for nr, _ in inner_graphs:
        offsets.append(tot)
        tot += nr
    adj = [set() for _ in range(tot)]
    for r, (nr, adj_r) in enumerate(inner_graphs):
        off = offsets[r]
        for u in range(nr):
            for v in adj_r[u]:
                adj[off + u].add(off + v)
    for r in range(n_outer):
        nr = inner_graphs[r][0]
        off_r = offsets[r]
        for s in adj_outer[r]:
            ns = inner_graphs[s][0]
            off_s = offsets[s]
            for u in range(nr):
                for v in range(ns):
                    adj[off_r + u].add(off_s + v)
    return tot, adj


def is_prime_digraph(n, adj):
    """
    Exact primality verifier: returns True iff D has no proper module of size >= 2.
    For every pair {u, v} (u < v), computes the smallest module containing {u, v}
    by closure under distinguishing outsiders; D is prime iff every pair closes to V.
    """
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            radj[v].add(u)
    # Fast exact closure: if pair {u, v} closes to all of V, no proper module contains {u, v}.
    # To avoid O(n^4), note that if we check for each fixed anchor u0 = 0 and all v != 0,
    # Wait: a proper module might not contain 0. Instead, compute minimal modules containing
    # each pair? For n <= 400, checking all pairs naively could take a bit; let's make it fast
    # by testing any pair using bitsets (Python arbitrary-precision ints are C-speed!).
    out_bits = [0] * n
    in_bits = [0] * n
    for u in range(n):
        ob = 0
        for v in adj[u]:
            ob |= 1 << v
        out_bits[u] = ob
        ib = 0
        for v in radj[u]:
            ib |= 1 << v
        in_bits[u] = ib
    full_mask = (1 << n) - 1

    # Notice: for each vertex u, if we start with U = {u, v}, any vertex w outside U
    # that distinguishes some x in U from some y in U must be added to U.
    # In bitset form: for a newly added vertex x (compared against seed u),
    # outsiders distinguishing x from u are precisely ((out_bits[x] ^ out_bits[u]) | (in_bits[x] ^ in_bits[u])) & ~U!
    # Wait: if U already agrees on all outsiders w not in U with u, then adding x only needs
    # comparing x with u! That makes each pair closure O(n) bit-ops!
    # Even faster: cache pairs already known to lie in a pair whose closure is V?
    # Let's check: with n <= 400, 400*399/2 = 80000 pairs; actually for our F_MGF(q) graphs
    # almost every pair reaches full_mask in 2-4 iterations! Let's optimize with a visited-pairs
    # check or direct bit-closure for every pair? Let's test speed: 80000 * 5 bit-ops is ~0.08s!
    for u in range(n):
        ou = out_bits[u]
        iu = in_bits[u]
        for v in range(u + 1, n):
            U = (1 << u) | (1 << v)
            frontier = 1 << v
            while frontier:
                # Take lowest set bit x of frontier
                lsb = frontier & -frontier
                frontier ^= lsb
                x = lsb.bit_length() - 1
                diff = ((out_bits[x] ^ ou) | (in_bits[x] ^ iu)) & (~U & full_mask)
                if diff:
                    U |= diff
                    if U == full_mask:
                        break
                    frontier |= diff
            if U != full_mask:
                return False
    return True


# ==============================================================================
# Suite [1]: Positive-Excess Directed Freiman-Plunnecke & All-q Bounds (Section 1)
# ==============================================================================
def suite1_positive_excess_freiman():
    # 1A. Verify exact acyclic-layer ball-growth constants c_j and zero-gap unit-excess coverage
    def c_val(j):
        if j == 1:
            return Fraction(1)
        if j == 2:
            return Fraction(2)
        if j == 3:
            return Fraction(8, 3)
        return Fraction(j, 2) + Fraction(22, 15)

    # Verify algebraic c_3 factorization: 3(3x^2 + 2x) - 8(4x - 2) == (x - 2)(9x - 8)
    for num in range(20, 60):
        x = Fraction(num, 10)
        lhs = 3 * (3 * x * x + 2 * x) - 8 * (4 * x - 2)
        rhs = (x - 2) * (9 * x - 8)
        check(lhs == rhs and lhs >= 0, f"c_3 identity at x={x}")

    # Verify algebraic c_4 factorization: 15(13x^2 - 10x - 8) - 52(16x - 26) == (3x - 8)(65x - 154)
    for num in range(27, 60):
        x = Fraction(num, 10)
        lhs = 15 * (13 * x * x - 10 * x - 8) - 52 * (16 * x - 26)
        rhs = (3 * x - 8) * (65 * x - 154)
        check(lhs == rhs and lhs >= 0, f"c_4 identity at x={x}")

    # Verify zero-gap coverage for unit excess (t=1) across ALL 5 <= q <= 200 and ALL d >= 1:
    # Half-Radius Lemma covers q >= 2d - 4 (i.e. d <= q//2 + 2).
    # Tube bound covers d >= q//2 + 3: need (c_{floor(q/2)} + c_{ceil(q/2)})*(d - 2) + 1 >= ceil(q/2)*d - 1
    for q in range(5, 201):
        i_half = q // 2
        l_half = (q + 1) // 2
        C_q = c_val(i_half) + c_val(l_half)
        d_start = i_half + 3
        # Check at d = d_start and verify slope C_q - l_half > 0 so it holds for all d >= d_start!
        check(C_q > l_half, f"slope C_q <= l_half at q={q}")
        lhs = C_q * (d_start - 2) + 1
        rhs = l_half * d_start - 1
        check(lhs >= rhs, f"Unit-excess gap at q={q}, d={d_start}: {lhs} < {rhs}")

    # 1B. Verify Sublinear-Loss Lemma rational threshold a_q for large q
    # Need (1 - a) * r >= 2 * (R_s + 1) where R_s^2 >= (5/2)*s + 1/8, and 2*a*(1-a)*q >= 1
    for q in (100, 150, 200, 500, 1000):
        r = q // 2
        s = (q + 1) // 2
        # Exact rational upper bound R_s on sqrt((20*s + 1) / 8) using integer sqrt:
        # Take R_s = ceil(sqrt(10000 * (20*s + 1) // 8)) / 100
        # Exact check: num^2 * 8 >= (20*s + 1) * den^2
        den = 1000
        target_num_sq = ceil_div((20 * s + 1) * den * den, 8)
        num = math.isqrt(target_num_sq)
        if num * num < target_num_sq:
            num += 1
        R_s = Fraction(num, den)
        check(R_s * R_s >= Fraction(5 * s, 2) + Fraction(1, 8), "R_s bound")
        eps_q = fdiv(2 * (R_s + 1), r)
        a_q = 1 - eps_q
        check(a_q > Fraction(1, 2), f"a_q <= 1/2 at q={q}: {a_q}")
        check(2 * a_q * (1 - a_q) * q >= 1, f"t=2 condition at q={q}")
        # Check linear-in-d excess threshold c_lin = (1/2) * (1 - (q+1)/(2*q*a_q))
        if q >= 200:
            c_lin = Fraction(1, 2) * (1 - fdiv(Fraction(q + 1, 2), q * a_q))
            check(c_lin > Fraction(1, 10), f"linear excess threshold at q={q}: {c_lin}")

    # 1C. Verify two-ended average-excess squeeze inequalities at q = 5 and q = 6
    # q = 5: g(m2) = 7*m2^2 / (4*m2 - 2*d) >= 5*d <=> 7*m2^2 - 20*d*m2 + 10*d^2 >= 0
    # Check at m2 = (2 + 212/1000)*d:
    m2_q5 = Fraction(2212, 1000)
    check(7 * m2_q5 * m2_q5 - 20 * m2_q5 + 10 > 0, "q=5 high-excess end")
    # Pointwise low-excess end at q = 5: (14/3)*(d - 2t) + 1 >= 3d - 1 at t = (5/28)d
    t_q5 = Fraction(5, 28)
    check(Fraction(14, 3) * (1 - 2 * t_q5) == 3, "q=5 low-excess end")

    # q = 6: f(m2) = (3*m2^2 + 2*d*m2) / (4*m2 - 2*d) >= 3*d <=> 3*m2^2 - 10*d*m2 + 6*d^2 >= 0
    m2_q6 = Fraction(2549, 1000)
    check(3 * m2_q6 * m2_q6 - 10 * m2_q6 + 6 > 0, "q=6 high-excess end")
    t_q6 = Fraction(7, 32)
    check(Fraction(16, 3) * (1 - 2 * t_q6) == 3, "q=6 low-excess end")

    # 1D. Verify Single-Orbit Localized Zero-Excess Theorem on explicit digraphs with |B| >= 1!
    # Take I(q*d + 2, d) (so n = q*d + 2, zero excess everywhere) and add 1 extra arc from vertex 0 to d+1:
    # Vertex 0 now has |H_2(0)| = 2d + 2 > 2d (so 0 in B), while every other vertex has |H_2(u)| = 2d!
    # Wait: if we add 0 -> d+1, predecessors of 0 (namely n-d..n-1) also see d+1 in H_2!
    # Cleanest |B|=1 example: take C_{q+2}[E_d] (n = (q+2)d, zero excess) and add 1 extra arc from
    # a single vertex v0 in L_0 to a vertex in L_2? No, L_{q+1} hits v0 so L_{q+1} sees L_2 in H_2.
    # Instead, add a single EXTRA vertex z0 with I_{z0} = {a0} (a0 in L_0) and O_{z0} = L_1 union {w0} (w0 in L_2):
    # Wait: every vertex on the sink-cycle C = (L_0 -> L_1 -> ... -> L_{q+1} -> L_0) avoiding a0 has |H_2| = 2d!
    # Even simpler: C_{2q+2} (d=1) + arc (0 -> 2):
    # Here |H_2(0)| = |{1, 2, 3}| = 3 > 2, |H_2(2q+1)| = |{0, 1, 2}| = 3 > 2, so |B| = 2 on a cycle of length 2q+2,
    # leaving 2q consecutive zero-excess vertices (> q!), forcing disjoint q-shells and n >= q+1!
    for q in range(2, 8):
        n = 2 * q + 2
        adj = [{(i + 1) % n} for i in range(n)]
        adj[0].add(2)
        check(is_qfree(n, adj, q) and is_strong(n, adj), f"Single-orbit test q={q}")
        # Sink selector: f(0) = 2 (unique sink of O_0 = {1 -> 2}), f(i) = (i+1)%n for i != 0
        f = [(i + 1) % n for i in range(n)]
        f[0] = 2
        # Find B = {u : |H_2(u)| > 2}
        B = {u for u in range(n) if len(positive_balls(n, adj, u, 2)[2]) > 2}
        check(B == {0, n - 1}, f"Expected B={{0, n-1}}, got {B}")
        # Orbit starting at x0 = 2 has length q wholly outside B: 2, 3, ..., q+1
        orbit = [2]
        for _ in range(q - 1):
            orbit.append(f[orbit[-1]])
        check(all(u not in B for u in orbit), "Zero-excess q-orbit avoids B")
        # Verify q shells O_{orbit[0]}, ..., O_{orbit[q-1]} are pairwise disjoint!
        seen = set()
        for u in orbit:
            check(seen.isdisjoint(adj[u]), "Zero-excess orbit shells must be disjoint")
            seen |= adj[u]
        check(len(seen) == q and n >= q + 1, "Single-orbit lower bound")

    print("[Suite 1] Positive-excess Freiman-Plunnecke, ladder & sublinear bounds PASSED.")


# ==============================================================================
# Suite [2]: Relaxing Acyclicity of D[O_x] & Blow-Up Tower Rigidity (Section 2)
# ==============================================================================
def suite2_cyclic_first_layers_and_towers():
    # 2A. Sharpness at q = 2, d = 3: Paley tournament QR_7
    n7, adj7 = cayley_digraph(7, [1, 2, 4])
    check(is_qfree(n7, adj7, 2) and is_strong(n7, adj7) and is_prime_digraph(n7, adj7), "QR_7 basic")
    ac7, _ = is_induced_acyclic(adj7, adj7[0])
    check(not ac7, "QR_7 has cyclic D[O_0] = C_3")
    H7 = positive_balls(n7, adj7, 0, 2)
    check(len(H7[1]) == 3 and len(H7[2]) == 6, "QR_7 has |H_2| = 2d = 6")

    # 2B. Sharpness at q = 2, d = 4 = q + 2: Cay(Z_9, {1, 2, 3, 5})
    n9, adj9 = cayley_digraph(9, [1, 2, 3, 5])
    check(is_qfree(n9, adj9, 2) and is_strong(n9, adj9) and is_prime_digraph(n9, adj9), "Z9 prime")
    # Check D[O_0] is strongly connected of order 4
    O0_list = sorted(adj9[0])
    idx_map = {v: i for i, v in enumerate(O0_list)}
    sub_adj = [{idx_map[w] for w in adj9[v] if w in idx_map} for v in O0_list]
    check(is_strong(4, sub_adj), "Z9 has strong D[O_0] of size 4")
    H9 = positive_balls(n9, adj9, 0, 2)
    check(len(H9[1]) == 4 and len(H9[2]) == 8, "Z9 has |H_2| = 2d = 8")

    # 2C. Tower family C_m[C_{q+1}] for 2 <= q <= 6, q+1 <= m <= q+3
    for q in range(2, 7):
        g = q + 1
        d = q + 2
        _, cg = cayley_digraph(g, [1])
        for m in range(g, g + 3):
            _, cm = cayley_digraph(m, [1])
            N, adj = substitution_digraph(m, cm, [(g, cg) for _ in range(m)])
            check(N == m * g and N >= q * d + 1, "C_m[C_g] order")
            check(is_qfree(N, adj, q) and is_strong(N, adj), f"C_{m}[C_{g}] QFree({q})")
            # Check D[O_0] is cyclic and |H_j(0)| = j*d for all 1 <= j <= q
            ac, _ = is_induced_acyclic(adj, adj[0])
            check(not ac, "C_m[C_g] has cyclic first layer")
            H = positive_balls(N, adj, 0, q)
            for j in range(1, q + 1):
                check(len(H[j]) == j * d, f"C_{m}[C_{g}] |H_{j}| != {j*d}")

    # 2D. Higher blow-up hierarchy C_m[I(q*d0 + 1, d0)] at d0 = 2, 2 <= q <= 5
    for q in range(2, 6):
        d0 = 2
        m0 = q * d0 + 1
        d = d0 + m0
        _, h_adj = cayley_digraph(m0, [1, 2])
        m = q + 1
        _, cm = cayley_digraph(m, [1])
        N, adj = substitution_digraph(m, cm, [(m0, h_adj) for _ in range(m)])
        check(N == m * m0 and N == q * d + 1, "Higher tower order")
        check(is_qfree(N, adj, q) and is_strong(N, adj), "Higher tower QFree")
        H = positive_balls(N, adj, 0, q)
        for j in range(1, q + 1):
            check(len(H[j]) == j * d, f"Higher tower |H_{j}|")

    # 2E. Exhaustive check of ALL strong QFree(3) digraphs on 5 vertices (Theorem 2.1 Lemma):
    # Verify every strong QFree(3) digraph on 5 vertices has at least 3 vertices of outdegree 1!
    # Any oriented graph on 5 vertices has 10 pairs, 3^10 = 59049 orientations (fast!).
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    strong_q3_5 = 0
    for mask in range(3 ** 10):
        adj5 = [set() for _ in range(5)]
        tmp = mask
        for u, v in pairs5:
            st = tmp % 3
            tmp //= 3
            if st == 1:
                adj5[u].add(v)
            elif st == 2:
                adj5[v].add(u)
        # Quick min-outdeg filter before BFS
        if any(len(adj5[u]) == 0 for u in range(5)):
            continue
        if is_qfree(5, adj5, 3) and is_strong(5, adj5):
            strong_q3_5 += 1
            deg1_cnt = sum(1 for u in range(5) if len(adj5[u]) == 1)
            check(deg1_cnt >= 3, f"Strong QFree(3) on 5 verts had only {deg1_cnt} deg-1 verts")
    check(strong_q3_5 > 0, "Should find strong QFree(3) graphs on 5 vertices")
    print(f"[Suite 2] Cyclic first layers, towers & exhaustive n=5 QFree(3) ({strong_q3_5} strong) PASSED.")


# ==============================================================================
# Suite [3]: Certificate MGF Identities & Fractional Equality Rigidity (Section 3.1-3.2)
# ==============================================================================
def verify_mgf_identity_exact(n, adj, q, Q_list, blocks, D_blocks, test_w):
    """
    Verify exact matrix identities (MGF-2) and (MGF-SOS) on arbitrary rational vector test_w:
      q*(1^T w)^2 - w^T S_Q M_D w == w^T K_Q w == w^T P_{Q,D}^B w + w^T N_{Q,D}^B w.
    Q_list[t] is n x n list-of-lists of Fractions for t = 0..q-2 (Q_list[0] = I).
    """
    # Check row-stochasticity and support inside H_t
    for t in range(1, q - 1):
        Qt = Q_list[t]
        for u in range(n):
            check(sum(Qt[u]) == 1, f"Q_{t} row {u} not stochastic")
            H_t = positive_balls(n, adj, u, t)[t]
            for v in range(n):
                if Qt[u][v] != 0:
                    check(Qt[u][v] > 0 and v in H_t, f"Q_{t}[{u}][{v}] outside H_{t}")

    # Build M_D = I + qA and S_Q = I + sum_{t=0}^{q-2} Q_t
    M = [[Fraction(1 if i == j else 0) + (Fraction(q) if j in adj[i] else Fraction(0))
          for j in range(n)] for i in range(n)]
    S_Q = [[Fraction(1 if i == j else 0) + sum(Q_list[t][i][j] for t in range(q - 1))
            for j in range(n)] for i in range(n)]

    # Compute m_Q(i, j) = sum_{t=0}^{q-2} (Q_t A)_{i, j} and R^{(Q)}
    R = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if j != i and i not in adj[j]:
                mij = Fraction(0)
                for t in range(q - 1):
                    for mid in range(n):
                        if Q_list[t][i][mid] != 0 and j in adj[mid]:
                            mij += Q_list[t][i][mid]
                R[i][j] = 1 - mij

    # Build K_Q = sum_{t=1}^{q-2} Sym(I - Q_t) + q Sym(R)
    K_Q = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s_t = Fraction(0)
            for t in range(1, q - 1):
                s_t += (Fraction(1 if i == j else 0) - Fraction(1, 2) * (Q_list[t][i][j] + Q_list[t][j][i]))
            K_Q[i][j] = s_t + Fraction(q, 2) * (R[i][j] + R[j][i])

    # Verify (MGF-2) on test_w
    sum_w = sum(test_w)
    Mw = [sum(M[i][j] * test_w[j] for j in range(n)) for i in range(n)]
    S_Mw = [sum(S_Q[i][j] * Mw[j] for j in range(n)) for i in range(n)]
    lhs_mgf2 = q * sum_w * sum_w - sum(test_w[i] * S_Mw[i] for i in range(n))
    rhs_mgf2 = sum(test_w[i] * K_Q[i][j] * test_w[j] for i in range(n) for j in range(n))
    check(lhs_mgf2 == rhs_mgf2, f"(MGF-2) mismatch: {lhs_mgf2} != {rhs_mgf2}")

    # Verify weighted multi-step block Fiber-SOS:
    # P_B = sum_{B} (|B|/2) * (D_B^{-1/2} - Qbar_B D_B^{1/2})(D_B^{-1/2} - Qbar_B D_B^{1/2})^T
    # Note: w^T P_B w = sum_B (|B|/2) * sum_v (1 / d_B[v]) * (w_v - d_B[v] * sum_y Qbar_B[y][v] * w_y)^2 !
    # CHECK: (1/d) * (w_v - d * s)^2 = (1/d)*w_v^2 - 2*w_v*s + d*s^2!
    # Multiply by |B|/2: (|B|/2)*(1/d)*w_v^2 - |B|*w_v*s + (|B|/2)*d*s^2! 100% RATIONAL (no square roots)!
    P_quad = Fraction(0)
    N_mat = [[Fraction(q, 2) * (R[i][j] + R[j][i]) for j in range(n)] for i in range(n)]
    for B, d_B in zip(blocks, D_blocks):
        b_len = len(B)
        Qbar = [[fdiv(sum(Q_list[t][i][j] for t in B), b_len) for j in range(n)] for i in range(n)]
        # Exact rational SOS evaluation on test_w
        for v in range(n):
            s_v = sum(Qbar[y][v] * test_w[y] for y in range(n))
            diff = test_w[v] - d_B[v] * s_v
            term = Fraction(b_len, 2) * fdiv(diff * diff, d_B[v])
            check(term >= 0, "SOS term nonneg")
            P_quad += term
        # Add block contribution to N_mat: |B|*(I - (1/2)D_B^{-1} - (1/2)*Qbar D_B Qbar^T)
        for i in range(n):
            N_mat[i][i] += b_len * (1 - fdiv(Fraction(1, 2), d_B[i]))
            for j in range(n):
                dot = sum(Qbar[i][v] * Qbar[j][v] * d_B[v] for v in range(n))
                N_mat[i][j] -= Fraction(b_len, 2) * dot

    N_quad = sum(test_w[i] * N_mat[i][j] * test_w[j] for i in range(n) for j in range(n))
    check(P_quad + N_quad == rhs_mgf2, f"(MGF-SOS) mismatch: {P_quad + N_quad} != {rhs_mgf2}")
    return K_Q, N_mat


def suite3_mgf_identities_and_equality():
    # 3A. Test (MGF-2) and multi-step weighted (MGF-SOS) on irregular QFree(q) digraphs for 2 <= q <= 6
    for q in range(2, 7):
        n = q + 3
        adj = [{(i + 1) % n} for i in range(n)]
        adj[0].add(2)
        adj[1].add(3)
        # Non-uniform Markov kernel P
        P = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            if i == 0:
                P[0][1] = Fraction(1, 3)
                P[0][2] = Fraction(2, 3)
            elif i == 1:
                P[1][2] = Fraction(2, 5)
                P[1][3] = Fraction(3, 5)
            else:
                P[i][(i + 1) % n] = Fraction(1)
        Q_list = [[[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]]
        for _ in range(1, q - 1):
            prev = Q_list[-1]
            cur = [[sum(prev[i][k] * P[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            Q_list.append(cur)
        test_w = [Fraction(i + 2, 7) for i in range(n)]
        # Independent blocks with nontrivial rational D_B
        blocks_ind = [[t] for t in range(1, q - 1)]
        D_ind = [[Fraction(2 + (i + t) % 3, 2) for i in range(n)] for t in range(1, q - 1)]
        verify_mgf_identity_exact(n, adj, q, Q_list, blocks_ind, D_ind, test_w)
        # Full multi-step coupled block (for q >= 4)
        if q >= 4:
            blocks_full = [list(range(1, q - 1))]
            D_full = [[Fraction(3 + i % 2, 3) for i in range(n)]]
            verify_mgf_identity_exact(n, adj, q, Q_list, blocks_full, D_full, test_w)

    # 3B. Genuine fractional positive equality under DNN Certificate MGF on I(7, 2) at q = 3:
    # P_theta = (1/10)*C + (9/10)*C^2 is strictly fractional, stationary (P^T w = w),
    # and K_P admits an exact rational LDL^T PSD factorization of rank 6 with ker(K_P) = span(1)!
    n7, adj7 = cayley_digraph(7, [1, 2])
    theta = Fraction(1, 10)
    P7 = [[Fraction(0)] * 7 for _ in range(7)]
    for i in range(7):
        P7[i][(i + 1) % 7] = theta
        P7[i][(i + 2) % 7] = 1 - theta
    Q7 = [[[Fraction(1 if i == j else 0) for j in range(7)] for i in range(7)], P7]
    w7 = [Fraction(1, 7)] * 7
    for i in range(7):
        check(w7[i] + 3 * sum(w7[j] for j in adj7[i]) == 1, "I(7,2) positive tight")
        check(sum(P7[j][i] * w7[j] for j in range(7)) == w7[i], "P7 stationary")
    K7, _ = verify_mgf_identity_exact(7, adj7, 3, Q7, [[1]], [[Fraction(1)] * 7], w7)
    # Check K7 * 1 == 0
    for i in range(7):
        check(sum(K7[i]) == 0, "K7 kills 1")
    # Exact rational LDL^T factorization on the leading 6x6 principal minor (rank 6, all pivots > 0)!
    # Since K7 is symmetric 7x7 with K7 * 1 = 0, K7 >= 0 iff its leading 6x6 block is strictly PD!
    L = [[Fraction(1 if i == j else 0) for j in range(6)] for i in range(6)]
    D_piv = [Fraction(0)] * 6
    for j in range(6):
        s = K7[j][j] - sum(L[j][k] * L[j][k] * D_piv[k] for k in range(j))
        check(s > 0, f"Leading 6x6 pivot {j} not positive: {s}")
        D_piv[j] = s
        for i in range(j + 1, 6):
            num = K7[i][j] - sum(L[i][k] * L[j][k] * D_piv[k] for k in range(j))
            L[i][j] = fdiv(num, D_piv[j])
    # Reconstruct L D L^T and confirm exact equality with K7[:6, :6]
    for i in range(6):
        for j in range(6):
            rec = sum(L[i][k] * D_piv[k] * L[j][k] for k in range(6))
            check(rec == K7[i][j], f"LDL^T mismatch at ({i},{j})")

    # 3C. Uniform fractional Markov kernel + layerwise Laplacian on C_{q+1}[E_k] (3 <= q <= 6, k in {2,3,4})
    for q in range(3, 7):
        g = q + 1
        _, cg = cayley_digraph(g, [1])
        for k in (2, 3, 4):
            n, adj = blowup_digraph(g, cg, k)
            P = [[Fraction(1, k) if j in adj[i] else Fraction(0) for j in range(n)] for i in range(n)]
            Q_list = [[[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]]
            for _ in range(1, q - 1):
                prev = Q_list[-1]
                cur = [[sum(prev[i][m] * P[m][j] for m in range(n)) for j in range(n)] for i in range(n)]
                Q_list.append(cur)
            w = [Fraction(1, n)] * n
            for i in range(n):
                check(w[i] + q * sum(w[j] for j in adj[i]) == Fraction(1 + q * k, g * k), "C_g[E_k] value")
                check(sum(P[j][i] * w[j] for j in range(n)) == w[i], "P stationary on C_g[E_k]")
            blocks = [[t] for t in range(1, q - 1)]
            D_ones = [[Fraction(1)] * n for _ in range(1, q - 1)]
            _, N_ind = verify_mgf_identity_exact(n, adj, q, Q_list, blocks, D_ones, w)
            # Subtract layerwise Laplacian P^Lap = ((q-2)/(2k)) * sum_r sum_{a<b} [e_{r,a} - e_{r,b}]
            N_rem = [[N_ind[i][j] for j in range(n)] for i in range(n)]
            lap_w = Fraction(q - 2, 2 * k)
            for r in range(g):
                for a in range(k):
                    for b in range(a + 1, k):
                        u, v = r * k + a, r * k + b
                        N_rem[u][u] -= lap_w
                        N_rem[v][v] -= lap_w
                        N_rem[u][v] += lap_w
                        N_rem[v][u] += lap_w
            # Exact nonnegative remainder: 0 on diagonal and cross-layers, +q on same-layer pairs!
            for i in range(n):
                for j in range(n):
                    if i != j and (i // k) == (j // k):
                        check(N_rem[i][j] == q, f"Same-layer entry should be q, got {N_rem[i][j]}")
                    else:
                        check(N_rem[i][j] == 0, f"Other entry should be 0, got {N_rem[i][j]}")

    print("[Suite 3] (MGF-2), weighted/multi-step (MGF-SOS), & fractional equality PASSED.")


# ==============================================================================
# Suite [4]: Strict All-q Separations F_MGF(q) & Multi-Step C_n + {0->2} (Section 3.3-3.4)
# ==============================================================================
def build_F_MGF(q):
    """Build explicit separation family F_MGF(q) for all q >= 2."""
    w = 4
    K = 5 * w  # 20
    if q == 2:
        M = 20
    else:
        M = 5 * max(ceil_div(4 * q + 9, 5), ceil_div(256 * q * q, 57 * (q - 2) * (q - 2)))
    m_C = max(K + 2, (M + q * K) // (q - 1) + 2)

    x = 0
    A_start = 1
    S_start = A_start + M
    C_start = S_start + q * K
    n = C_start + m_C

    adj = [set() for _ in range(n)]
    for r in range(M):
        adj[x].add(A_start + r)
    for r in range(M):
        u = A_start + r
        for step in (1, 2, 3, 4):
            adj[u].add(A_start + ((r + step) % M))
        c = r % 5
        for b in range(w):
            adj[u].add(S_start + c * w + b)
    for j in range(q - 1):
        for idx in range(K):
            adj[S_start + j * K + idx].add(S_start + (j + 1) * K + idx)
    subsets = [{r} for r in range(K)]
    pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]
    check(len(pairs) >= m_C - K, "Enough 2-element distinguishers")
    for idx in range(m_C - K):
        subsets.append(set(pairs[idx]))
    for i, U_i in enumerate(subsets):
        ci = C_start + i
        for r in U_i:
            adj[S_start + (q - 1) * K + r].add(ci)
        adj[ci].add(x)

    return n, adj, (x, A_start, M, S_start, K, w, C_start, m_C)


def suite4_separations():
    # 4A. Strict all-q separation on F_MGF(q) for q = 2, 3, 4, 5, 6
    for q in (2, 3, 4, 5, 6):
        n, adj, info = build_F_MGF(q)
        x, A_start, M, S_start, K, w, C_start, m_C = info

        # 1. Strong, prime, QFree(q+2) (girth >= q+3), irregular, nonnormal
        check(is_qfree(n, adj, q + 2), f"F_MGF({q}) not QFree(q+2)")
        check(is_strong(n, adj), f"F_MGF({q}) not strong")
        check(is_prime_digraph(n, adj), f"F_MGF({q}) not prime")
        outdegs = [len(adj[u]) for u in range(n)]
        radj = [set() for _ in range(n)]
        for u in range(n):
            for v in adj[u]:
                radj[v].add(u)
        indegs = [len(radj[u]) for u in range(n)]
        check(len(set(outdegs)) >= 2 and len(set(indegs)) >= 2, "Two-sided irregular")
        check(outdegs[C_start + K] == 1 and indegs[C_start + K] == 2, "Nonnormal diagonal")

        # 2. Uniform dual strict failure at x
        check(indegs[x] == m_C and 1 + q * indegs[x] > n, "Uniform dual must fail")

        # 3. DATG #98 Cert A strict failure (per(A) = 0: m_C > 1 vertices share O = {x})
        shared_x = sum(1 for u in range(n) if adj[u] == {x})
        check(shared_x == m_C and m_C >= 22, "Cert A must fail")

        # 4. DATG #108 Thm 2 / §4.2 inapplicability: dense transitive triangles in A, min outdeg in A >= 8
        check(all(outdegs[A_start + r] == 4 + w for r in range(M)), "A outdegree")
        check((A_start + 1) in adj[A_start] and (A_start + 2) in adj[A_start] and (A_start + 2) in adj[A_start + 1],
              "Transitive triangle in A")

        # 5. Carbon #7 deterministic Certificate GF strict copositivity failure for ALL q >= 3
        if q >= 3:
            # Build baseline selector f0 on V \ {x}, then test ALL M choices f(x) = A_start + r!
            f_base = [0] * n
            for r in range(M):
                f_base[A_start + r] = S_start + (r % 5) * w
            for j in range(q - 1):
                for idx in range(K):
                    f_base[S_start + j * K + idx] = S_start + (j + 1) * K + idx
            for r in range(K):
                f_base[S_start + (q - 1) * K + r] = C_start + r
            for i in range(m_C):
                f_base[C_start + i] = x
            for r in range(M):
                f_base[x] = A_start + r
                # Verify f_base is a valid selector
                check(f_base[x] in adj[x], "valid f(x)")
                # Exact witness vector w = 2*e_x + sum_{step=1..4} e_{a_{r+step}}
                ys = [A_start + ((r + step) % M) for step in (1, 2, 3, 4)]
                # Compute exact quadratic form w^T K_f w = q*(sum w)^2 - w^T S_f M_D w
                # Sparse evaluation on the 5-vertex support {x} U ys:
                supp = {x: 2}
                for y in ys:
                    supp[y] = 1
                sum_w = 6
                # Compute (M_D w)_z for any z needed by S_f rows on supp:
                # Row z of S_f has 2 at z, +1 at f^t(z) for t = 1..q-2.
                sf_m_w = 0
                for u, wu in supp.items():
                    # Evaluate (S_f M_D w)_u = 2*(Mw)_u + sum_{t=1}^{q-2} (Mw)_{f^t(u)}
                    cur = u
                    row_val = 0
                    for t in range(q - 1):
                        mult = 2 if t == 0 else 1
                        mw_cur = supp.get(cur, 0) + q * sum(supp.get(z, 0) for z in adj[cur])
                        row_val += mult * mw_cur
                        cur = f_base[cur]
                    sf_m_w += wu * row_val
                qf = q * sum_w * sum_w - sf_m_w
                check(qf <= -16, f"Cert GF failed to be negative at q={q}, r={r}: {qf}")

        # 6. Constructive Certificate MGF verification across ALL n^2 entries!
        if q >= 3:
            P = [{} for _ in range(n)]
            for r in range(M):
                P[x][A_start + r] = Fraction(1, M)
                u = A_start + r
                c = r % 5
                for b in range(w):
                    P[u][S_start + c * w + b] = Fraction(1, w)
            for j in range(q - 1):
                for idx in range(K):
                    P[S_start + j * K + idx][S_start + (j + 1) * K + idx] = Fraction(1)
            for r in range(K):
                P[S_start + (q - 1) * K + r][C_start + r] = Fraction(1)
            for i in range(m_C):
                P[C_start + i][x] = Fraction(1)

            for u in range(n):
                check(sum(P[u].values()) == 1, "P stochastic")
                for v, prob in P[u].items():
                    check(prob > 0 and v in adj[u], "P supported on A")

            # Powers Q_t = P^t for t = 0..q-2
            Qs = [[{u: Fraction(1)} for u in range(n)]]
            for t in range(1, q - 1):
                prev = Qs[-1]
                cur = [{} for _ in range(n)]
                for u in range(n):
                    dc = cur[u]
                    for mid, p1 in prev[u].items():
                        for dst, p2 in P[mid].items():
                            dc[dst] = dc.get(dst, Fraction(0)) + p1 * p2
                Qs.append(cur)

            # Compute m_P(u, v) = sum_{t=0}^{q-2} (Q_t A)_{u, v}
            mP = [{} for _ in range(n)]
            for t in range(q - 1):
                Qt = Qs[t]
                for u in range(n):
                    du = mP[u]
                    for mid, prob in Qt[u].items():
                        for dst in adj[mid]:
                            du[dst] = du.get(dst, Fraction(0)) + prob

            # Diagonal of N_ind = (1/2) * sum_{t=1}^{q-2} (1 - ||(Q_t)_{u:}||_2^2)
            diag_N = [Fraction(0)] * n
            for u in range(n):
                val = Fraction(0)
                for t in range(1, q - 1):
                    val += Fraction(1, 2) * (1 - sum(p * p for p in Qs[t][u].values()))
                diag_N[u] = val
                check(val >= 0, f"diag_N[{u}] < 0")

            # Fiber collisions coll[(u, v)] = (1/2) * sum_{t=1}^{q-2} <Q_t[u], Q_t[v]>
            coll = {}
            for t in range(1, q - 1):
                by_z = {}
                for u in range(n):
                    for z, p in Qs[t][u].items():
                        by_z.setdefault(z, []).append((u, p))
                for z, lst in by_z.items():
                    L = len(lst)
                    for i in range(L):
                        u, pu = lst[i]
                        for j in range(i + 1, L):
                            v, pv = lst[j]
                            key = (u, v) if u < v else (v, u)
                            coll[key] = coll.get(key, Fraction(0)) + Fraction(1, 2) * pu * pv

            # Exact asymmetric Laplacian weight alpha = 2q / diag_N[x]
            alpha = fdiv(2 * q, diag_N[x])
            cost_x = sum(fdiv(Fraction(2 * q, M), alpha) for _ in range(M))
            cost_a = Fraction(2 * q, M) * alpha
            check(cost_x == diag_N[x], "Exact x diagonal match")
            check(cost_a <= diag_N[A_start], f"a diagonal budget exceeded at q={q}")

            # Verify EVERY SINGLE off-diagonal entry of N_MGF = N_ind - P^Lap is >= 0,
            # and simultaneously evaluate N_MGF(w_test) for the exact (MGF-2) identity!
            w_test = [Fraction(1 + (u % 5), 11) for u in range(n)]
            neg_count_before_lap = 0
            n_mgf_val = Fraction(0)
            for u in range(n):
                du = diag_N[u]
                if u == x:
                    du -= cost_x
                elif A_start <= u < A_start + M:
                    du -= cost_a
                check(du >= 0, "Final N_MGF diagonal nonneg")
                n_mgf_val += du * w_test[u] * w_test[u]

            q_half = Fraction(q, 2)
            zero_f = Fraction(0)
            one_f = Fraction(1)
            for u in range(n):
                mPu = mP[u]
                ru_in = radj[u]
                wu = w_test[u]
                for v in range(u + 1, n):
                    ruv = zero_f if v in ru_in else (one_f - mPu[v] if v in mPu else one_f)
                    mPv = mP[v]
                    rvu = zero_f if u in radj[v] else (one_f - mPv[u] if u in mPv else one_f)
                    c_uv = coll.get((u, v), zero_f)
                    entry = q_half * (ruv + rvu) - c_uv
                    if u == x and A_start <= v < A_start + M:
                        check(entry == Fraction(-2 * q, M), f"Expected -2q/M at (x,{v}), got {entry}")
                        neg_count_before_lap += 1
                        check(entry + Fraction(2 * q, M) == 0, "Laplacian cancels (x, a_s)")
                    else:
                        check(entry >= 0, f"Unexpected negative entry at ({u},{v}): {entry}")
                        if entry != 0:
                            n_mgf_val += 2 * entry * wu * w_test[v]
            check(neg_count_before_lap == M, "Exactly M negative entries before Laplacian")

            # Verify exact (MGF-2) quadratic identity on w_test!
            sum_w = sum(w_test)
            Mw = [w_test[u] + q * sum(w_test[v] for v in adj[u]) for u in range(n)]
            S_Mw = [2 * Mw[u] + sum(sum(p * Mw[v] for v, p in Qs[t][u].items()) for t in range(1, q - 1))
                    for u in range(n)]
            lhs_val = q * sum_w * sum_w - sum(w_test[u] * S_Mw[u] for u in range(n))
            p_ind_val = Fraction(0)
            for t in range(1, q - 1):
                in_sum = [Fraction(0)] * n
                for u in range(n):
                    for z, p in Qs[t][u].items():
                        in_sum[z] += p * w_test[u]
                for z in range(n):
                    diff = w_test[z] - in_sum[z]
                    p_ind_val += Fraction(1, 2) * diff * diff
            p_lap_val = Fraction(0)
            for r in range(M):
                u_a = A_start + r
                term = Fraction(2 * q, M) * (
                    fdiv(w_test[x] * w_test[x], alpha)
                    - 2 * w_test[x] * w_test[u_a]
                    + alpha * w_test[u_a] * w_test[u_a]
                )
                check(term >= 0, "Laplacian rank-1 square nonneg")
                p_lap_val += term
            check(p_ind_val + p_lap_val + n_mgf_val == lhs_val, "Exact MGF decomposition identity")
            check(lhs_val >= 0, "K_P quadratic form nonneg")

    # 4B. Pure Multi-Step Block-Coupled Fiber-SOS separation on C_n + {0 -> 2} (q = 5..9)
    for q in range(5, 10):
        for n in (q + 3, 2 * q - 1):
            adj = [{(i + 1) % n} for i in range(n)]
            adj[0].add(2)
            check(is_qfree(n, adj, q) and is_strong(n, adj) and is_prime_digraph(n, adj),
                  f"C_{n}+{{0->2}} basic q={q}")
            # Unique-sink deterministic selector f: f(0) = 2, f(i) = (i+1)%n for i != 0
            f = [(i + 1) % n for i in range(n)]
            f[0] = 2
            Q_list = [[[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]]
            for _ in range(1, q - 1):
                prev = Q_list[-1]
                cur = [[Fraction(0)] * n for _ in range(n)]
                for i in range(n):
                    for mid in range(n):
                        if prev[i][mid] == 1:
                            cur[i][f[mid]] = Fraction(1)
                Q_list.append(cur)

            # Check independent-step Fiber-SOS fails strictly: diag=0 everywhere, (0,1) = -(q-2)/2 < 0
            blocks_ind = [[t] for t in range(1, q - 1)]
            D_ind = [[Fraction(1)] * n for _ in range(1, q - 1)]
            _, N_ind = verify_mgf_identity_exact(n, adj, q, Q_list, blocks_ind, D_ind,
                                                 [Fraction(i + 1, 3) for i in range(n)])
            check(all(N_ind[i][i] == 0 for i in range(n)), "Indep-step has 0 diagonal slack")
            check(N_ind[0][1] == Fraction(-(q - 2), 2), "Indep-step negative at (0,1)")

            # Check full multi-step coupled Fiber-SOS B = {1..q-2} + Laplacian absorption PASSES!
            blocks_full = [list(range(1, q - 1))]
            D_full = [[Fraction(1)] * n]
            _, N_coup = verify_mgf_identity_exact(n, adj, q, Q_list, blocks_full, D_full,
                                                  [Fraction(i + 1, 3) for i in range(n)])
            # Subtract Laplacian squares for every negative entry (u, v) (u < v):
            # Equal weights alpha = 1 for all edges, except at q == 5 set alpha = 2 on (0, n-1)!
            diag_left = [N_coup[i][i] for i in range(n)]
            for u in range(n):
                for v in range(u + 1, n):
                    if N_coup[u][v] < 0:
                        c = -N_coup[u][v]
                        alpha = Fraction(2) if (q == 5 and u == 0 and v == n - 1) else Fraction(1)
                        diag_left[u] -= fdiv(c, alpha)
                        diag_left[v] -= c * alpha
            check(all(d >= 0 for d in diag_left), f"Multi-step coupled failed at q={q}, n={n}: {diag_left}")

    print("[Suite 4] Strict all-q separation on F_MGF(q) & multi-step C_n+{0->2} PASSED.")


# ==============================================================================
# Suite [5]: Exact Sharp Obstructions & Extremal Families (Section 4)
# ==============================================================================
def suite5_sharp_obstructions():
    # 5A. Family X(q, d, t) = Cay(Z_{q(d+t)-t}, {1..d-1, d+t}) for 3 <= q <= 8, 2 <= d <= 6, 1 <= t < d
    for q in range(3, 9):
        for d in range(2, 7):
            for t in range(1, d):
                m = q * (d + t) - t
                S = list(range(1, d)) + [d + t]
                n, adj = cayley_digraph(m, S)
                check(is_qfree(n, adj, q) and is_strong(n, adj), f"X({q},{d},{t}) QFree/strong")
                ac, sinks = is_induced_acyclic(adj, adj[0])
                check(ac and (d + t) in sinks, f"X({q},{d},{t}) acyclic/sink")
                if t <= d - 2:
                    check(sinks == [d + t], f"X({q},{d},{t}) unique sink")
                H2 = positive_balls(n, adj, 0, 2)[2]
                check(len(H2) == 2 * d + t, f"X({q},{d},{t}) |H_2| = {len(H2)} != {2*d+t}")
                # Check minimal collision gap r_min == q - 1 under f(x) = x + (d + t)
                f_step = d + t
                for r in range(1, q - 1):
                    Or = {(r * f_step + a) % m for a in S}
                    check(adj[0].isdisjoint(Or), f"Unexpected early collision at r={r}")
                O_qm1 = {((q - 1) * f_step + a) % m for a in S}
                check(adj[0] & O_qm1 == {t}, f"Expected overlap {{{t}}}, got {adj[0] & O_qm1}")

    # 5B. Exact 2t tube degree-loss sharpness: X(q, d0, 1)[E_t] (3 <= q <= 6, 2 <= d0 <= 4, 1 <= t <= 3)
    for q in range(3, 7):
        for d0 in range(2, 5):
            m0 = q * (d0 + 1) - 1
            S0 = list(range(1, d0)) + [d0 + 1]
            _, adj0 = cayley_digraph(m0, S0)
            for t in range(1, 4):
                d = d0 * t
                n, adj = blowup_digraph(m0, adj0, t)
                check(is_qfree(n, adj, q) and is_strong(n, adj), "X[E_t] QFree")
                H2 = positive_balls(n, adj, 0, 2)[2]
                check(len(H2) == 2 * d + t, f"X[E_t] |H_2| != 2d + t")
                # Tube U_{q-1}(0) under f((u, a)) = ((u + d0 + 1) % m0, a)
                U = set()
                cur = 0
                for _ in range(q):
                    U |= adj[cur]
                    cur = (((cur // t) + d0 + 1) % m0) * t
                check(len(U) == q * d - t, f"X[E_t] |U| = {len(U)} != {q*d - t}")
                min_int_deg = min(len(adj[u] & U) for u in U)
                check(min_int_deg == d - 2 * t, f"Expected exact loss 2t: got {min_int_deg} != {d - 2*t}")

    # 5C. Half-degree floor-collapse family B(q, t) = Cay(Z_{3q-1}, {1, 3})[E_t] (3 <= q <= 8, 1 <= t <= 4)
    for q in range(3, 9):
        m0 = 3 * q - 1
        _, adj0 = cayley_digraph(m0, [1, 3])
        for t in range(1, 5):
            d = 2 * t
            n, adj = blowup_digraph(m0, adj0, t)
            check(is_qfree(n, adj, q) and is_strong(n, adj), f"B({q},{t}) QFree/strong")
            ac, sinks = is_induced_acyclic(adj, adj[0])
            check(ac and len(sinks) == d, f"B({q},{t}) independent first layer")
            H2 = positive_balls(n, adj, 0, 2)[2]
            check(len(H2) == 2 * d + t, f"B({q},{t}) |H_2| = 2d + d/2")
            # Under f((u, a)) = ((u + 1) % m0, a): gap-2 collision O_0 & O_{f^2(0)} = L_3 (size t)
            O0 = adj[0]
            O1 = adj[1 * t]
            O2 = adj[2 * t]
            check(O0.isdisjoint(O1), "B(q,t) disjoint at r=1")
            check(len(O0 & O2) == t, "B(q,t) gap-2 collision size t")
            U2 = O0 | O1 | O2
            min_int_deg = min(len(adj[u] & U2) for u in U2)
            check(min_int_deg == 0, f"B({q},{t}) exact zero floor d - 2t = 0")

    # 5D. Arbitrary-gap wraparound family W(q, d, s) = Cay(Z_{(q-s+1)L - 1}, {1..d-1, L}), L = s(d-1) + 2
    # For s = 1, L = d + 1 gives X(q, d, 1) with |H_2| = 2d + 1; for s >= 2, |H_2| = 3d - 1 (excess d - 1).
    for q in range(4, 10):
        for d in range(2, 6):
            for s in range(2, (q + 1) // 2 + 1):
                L = s * (d - 1) + 2
                m = (q - s + 1) * L - 1
                S = list(range(1, d)) + [L]
                n, adj = cayley_digraph(m, S)
                check(is_qfree(n, adj, q) and is_strong(n, adj), f"W({q},{d},{s}) QFree/strong")
                ac, sinks = is_induced_acyclic(adj, adj[0])
                check(ac and L in sinks, f"W({q},{d},{s}) acyclic/sink")
                H2 = positive_balls(n, adj, 0, 2)[2]
                check(len(H2) == 2 * d + (d - 1), f"W({q},{d},{s}) |H_2| = 3d - 1")
                # Check minimal collision gap r_min == q - s under f(x) = x + L
                target_r = q - s
                for r in range(1, target_r):
                    Or = {(r * L + a) % m for a in S}
                    check(adj[0].isdisjoint(Or), f"W({q},{d},{s}) early collision at r={r}")
                O_tr = {(target_r * L + a) % m for a in S}
                check(adj[0] & O_tr == {1}, f"W({q},{d},{s}) expected overlap {{1}} at r={target_r}")

    print("[Suite 5] Sharp obstructions X(q,d,t), X[E_t], B(q,t), W(q,d,s) PASSED.")


def run_suite(label, fn):
    before = CHECKS
    fn()
    print(f"    -> {label}: {CHECKS - before} exact checks")


def main():
    t0 = time.monotonic_ns()
    run_suite("Suite 0", suite0_ast_audit)
    run_suite("Suite 1", suite1_positive_excess_freiman)
    run_suite("Suite 2", suite2_cyclic_first_layers_and_towers)
    run_suite("Suite 3", suite3_mgf_identities_and_equality)
    run_suite("Suite 4", suite4_separations)
    run_suite("Suite 5", suite5_sharp_obstructions)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print("=" * 72)
    print(f"ALL SUITES PASSED! Total exact checks: {CHECKS}, wall time: {elapsed_ms} ms")
    print("=" * 72)


if __name__ == "__main__":
    main()
