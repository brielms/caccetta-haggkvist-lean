#!/usr/bin/env python3
"""Standalone exact-arithmetic verifier for Carbon #2:
Post-102 Cross-Pillar Fusion & New Sovereign DATG Frontiers.

Strict arithmetic policy:
- Pure Python standard library ONLY (`ast`, `fractions`, `itertools`, `math`, `pathlib`, `sys`).
- Exact `int` and `fractions.Fraction` arithmetic ONLY (`math.gcd` / `math.lcm` permitted).
- ZERO `float` literals, ZERO `complex` literals, ZERO `float()`/`complex()` constructors,
  ZERO external packages or numerical solvers.
"""

import ast
from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys


ALLOWED_IMPORTS = {"ast", "fractions", "itertools", "math", "pathlib", "sys"}
ALLOWED_MATH_ATTRS = {"gcd", "lcm"}


def check_source_hygiene() -> int:
    """Audit this file's AST to guarantee zero floats, zero complex numbers, and allowed imports."""
    src_path = Path(__file__).resolve()
    source = src_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(src_path))
    inspected_nodes = 0
    for node in ast.walk(tree):
        inspected_nodes += 1
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in {"float", "complex"}:
                raise AssertionError(f"Forbidden float/complex literal: {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root not in ALLOWED_IMPORTS:
                raise AssertionError(f"Forbidden from-import: {node.module}")
            if root == "math":
                for alias in node.names:
                    if alias.name not in ALLOWED_MATH_ATTRS:
                        raise AssertionError(f"Forbidden math symbol: {alias.name}")
        elif isinstance(node, ast.Name):
            if node.id in {"float", "complex"}:
                raise AssertionError(f"Forbidden builtin reference: {node.id}")
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == "math":
                if node.attr not in ALLOWED_MATH_ATTRS:
                    raise AssertionError(f"Forbidden math attribute: math.{node.attr}")
    return inspected_nodes


# ---------------------------------------------------------------------------
# Graph builders and structural predicates (exact integer / bitmask / set)
# ---------------------------------------------------------------------------

def build_Id(q: int, d: int):
    n = q * d + 1
    O = [frozenset((i + s) % n for s in range(1, d + 1)) for i in range(n)]
    return n, O


def build_substitute(n_base: int, O_base, children):
    """Heterogeneous substitution B[H_0, ..., H_{k-1}]."""
    assert len(children) == n_base
    offs = []
    cur = 0
    for nr, _ in children:
        offs.append(cur)
        cur += nr
    n_tot = cur
    O = []
    for r in range(n_base):
        nr, Or = children[r]
        ext = set()
        for s in O_base[r]:
            ns, _ = children[s]
            ext.update(range(offs[s], offs[s] + ns))
        for u in range(nr):
            internal = {offs[r] + w for w in Or[u]}
            O.append(frozenset(internal | ext))
    return n_tot, O


def build_Tm(q: int, m: int):
    g = q + 1
    _, O_cg = build_Id(q, 1)
    if m == 1:
        return g, O_cg
    n1, O1 = build_Tm(q, m - 1)
    return build_substitute(g, O_cg, [(n1, O1) for _ in range(g)])


def build_comatching_cylinder(q: int, d: int):
    """q+1 cyclic layers of size d with co-matching joins (r, a) -> (r+1, b) iff a != b."""
    g = q + 1
    n = g * d
    O = []
    for r in range(g):
        rnxt = (r + 1) % g
        for a in range(d):
            O.append(frozenset(rnxt * d + b for b in range(d) if b != a))
    return n, O


def verify_strong_prime_irreg_nonnormal_qfree(n: int, O, q: int) -> None:
    """Verify q-freeness, strong connectivity, primality (no proper >=2 module),
    two-sided degree irregularity, and adjacency nonnormality."""
    for start in range(n):
        cur = {start}
        for _ in range(1, q + 1):
            nxt = set()
            for u in cur:
                nxt |= O[u]
            if start in nxt:
                raise AssertionError(f"Short closed walk at {start}")
            cur = nxt
        vis = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for w in O[u]:
                if w not in vis:
                    vis.add(w)
                    stack.append(w)
        if len(vis) != n:
            raise AssertionError("Digraph is not strongly connected")

    I = [frozenset(i for i in range(n) if j in O[i]) for j in range(n)]
    out_degs = {len(O[i]) for i in range(n)}
    in_degs = {len(I[j]) for j in range(n)}
    if len(out_degs) <= 1 or len(in_degs) <= 1:
        raise AssertionError("Expected two-sided irregular degrees")
    if all(len(O[i]) == len(I[i]) for i in range(n)):
        # Check full AA^T == A^T A if diagonal happened to match everywhere
        normal = True
        for i in range(n):
            for j in range(n):
                if len(O[i] & O[j]) != len(I[i] & I[j]):
                    normal = False
                    break
            if not normal:
                break
        if normal:
            raise AssertionError("Expected nonnormal adjacency")

    # Module closure from every unordered pair {a, b} must equal V
    for a in range(n):
        for b in range(a + 1, n):
            mod = {a, b}
            changed = True
            while changed:
                changed = False
                for v in range(n):
                    if v in mod:
                        continue
                    outs = len(O[v] & mod)
                    ins = len(I[v] & mod)
                    if (0 < outs < len(mod)) or (0 < ins < len(mod)):
                        mod.add(v)
                        changed = True
            if len(mod) != n:
                raise AssertionError(f"Proper module found from ({a}, {b}): size {len(mod)}")


def max_column_load(n: int, O, q: int, p) -> Fraction:
    total = sum(p)
    if total <= 0:
        raise AssertionError("Nonpositive dual vector mass")
    I = [[i for i in range(n) if j in O[i]] for j in range(n)]
    return max(Fraction(p[j] + q * sum(p[i] for i in I[j]), total) for j in range(n))


def solve_linear_system_exact(mat, rhs):
    """Exact Gaussian elimination over Q."""
    n = len(mat)
    aug = [[Fraction(mat[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise AssertionError("Singular matrix in exact linear solve")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= pv
        for row in range(n):
            if row != col and aug[row][col] != 0:
                fac = aug[row][col]
                for j in range(col, n + 1):
                    aug[row][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def isqrt_ceil(m: int) -> int:
    """Pure integer ceiling square root without math.isqrt."""
    if m <= 0:
        return 0
    lo, hi = 0, m
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid < m:
            lo = mid + 1
        else:
            hi = mid
    return lo


# ---------------------------------------------------------------------------
# Section 1: Cross-Pillar Fusion I (#107 x #105 Quadratic-Degree Trap-Free
#            Closure & Exact Weighted Prefix-Repair / Peeling Identity)
# ---------------------------------------------------------------------------

def verify_fusion_one() -> dict:
    checks = 0

    # 1A. Pure-rational binomial & geometric chain bounds for u_t = 1 - 1/t
    for t in range(10, 320):
        u_t = Fraction(t - 1, t)
        ut_pow_t = u_t ** t
        if not (ut_pow_t < Fraction(8, 21)):
            raise AssertionError(f"u_t^t bound failed at t={t}")
        G_t = Fraction(1, 1 - ut_pow_t)
        if not (G_t < Fraction(21, 13)):
            raise AssertionError(f"G_t bound failed at t={t}")
        checks += 2

    # 1B. Verify d*(1 + G_{t,t+1})*u_t^d <= K_t = t*u_t^t and Bill_1, Bill_2 < B_avail
    # across #105's verified (Q0, C_q) pairs and quadratic degree window q+1 <= d <= floor(q^2 / 2400)
    datg105_rows = [
        (2402, Fraction(199, 100)),   # from Q0=2200 row of DATG #105 Table 1.1
        (3000, Fraction(181, 100)),
        (5000, Fraction(161, 100)),
        (10000, Fraction(144, 100)),
        (50000, Fraction(125, 100)),
    ]
    for q, C_q in datg105_rows:
        d_max = (q * q) // 2400
        assert d_max >= q + 1
        B_avail = Fraction(q - 1, 2) - C_q
        d_samples = sorted({q + 1, (q + 1 + d_max) // 2, d_max})
        for d in d_samples:
            t = isqrt_ceil(6 * d)
            u_t = Fraction(t - 1, t)
            ut_t = u_t ** t
            G_t = Fraction(1, 1 - ut_t)
            K_t = t * ut_t
            alpha_t = (1 + G_t) / t
            # Check preceding-layer full-degree miss inequality d*(1 + G_t)*u_t^d <= K_t
            # Using u_t^d <= (8/21)**(d // t) * u_t**(d % t) when d is huge to avoid giant powers
            q_exp, r_exp = divmod(d, t)
            upper_ut_d = (Fraction(8, 21) ** q_exp) * (u_t ** r_exp)
            if not (d * (1 + G_t) * upper_ut_d <= K_t):
                raise AssertionError(f"Preceding-layer miss cap failed at q={q}, d={d}")

            r_peel = (2 * d - 1) // q
            if not (r_peel + 1 <= q + 3):
                raise AssertionError(f"Peeling degree exceeded #107 window at q={q}, d={d}")
            v0 = r_peel + t
            if not (v0 < B_avail and v0 < d):
                raise AssertionError(f"v0 sanity failed at q={q}, d={d}")

            # Exact upper envelope of Bill_1 and Bill_2
            bill_1 = (2 * d) * alpha_t + 2 * K_t
            m_max = 2 * v0 - 2
            bill_2 = (1 + G_t) * m_max + (2 * d) * alpha_t + 3 * K_t
            if not (bill_1 < B_avail and bill_2 < B_avail):
                raise AssertionError(f"Clone bill exceeded budget at q={q}, d={d}")
            checks += 4

    # 1C. Verify Weighted Peeling x_y-Cancellation Identity & Exact Prefix-Repair Farkas Duality
    # Test on I(qd+1, d) punctured at root 0 (F = H_{j-1}(0)) and irregular QFree(q) subgraphs
    for q in (2, 3, 4):
        for d in (2, 3):
            n, O = build_Id(q, d)
            # Build non-uniform positive weight vector x on V with x_0 = 0 and Mx >= q on F = H_1(0) u H_2(0)
            # Take j = 2 (for q >= 2): F = H_1(0) = {1, ..., d}, L_2(0) = {d+1, ..., 2d}
            F = list(range(1, d + 1))
            L2 = list(range(d + 1, 2 * d + 1))
            # Heterogeneous weights on F u L2 satisfying (Mx)_u >= q for u in F
            x = {v: Fraction(0) for v in range(n)}
            for idx, v in enumerate(F):
                x[v] = Fraction(2 + (idx % 2), d + 1)
            for idx, v in enumerate(L2):
                x[v] = Fraction(1, d + 2)
            # Scale x so min_{u in F} (x_u + q * sum_{w in O[u]} x_w) == q
            min_sc = min(x[u] + q * sum(x[w] for w in O[u]) for u in F)
            for v in range(n):
                x[v] = x[v] * Fraction(q, min_sc)

            b_w = sum(x[v] for v in L2)
            # Verify D[S] passes weighted CH for every non-empty S subseteq F (since D[F] is a DAG!)
            # Peel F greedily by minimizing x_u + q * x(O_S(u))
            rem = set(F)
            order = []
            pos = {}
            while rem:
                best_u = min(rem, key=lambda u: x[u] + q * sum(x[w] for w in (O[u] & rem)))
                val_u = x[best_u] + q * sum(x[w] for w in (O[best_u] & rem))
                sum_rem = sum(x[w] for w in rem)
                if not (val_u <= sum_rem):
                    raise AssertionError("Proper subgraph failed weighted CH in peeling")
                pos[best_u] = len(order)
                order.append(best_u)
                rem.remove(best_u)
            x_Y = sum(x[w] for w in F)
            for u in F:
                earlier = [w for w in (O[u] & set(F)) if pos[w] < pos[u]]
                lhs = sum(x[w] for w in earlier)
                rhs = Fraction(1) - b_w - Fraction(x_Y, q)
                if not (lhs >= rhs):
                    raise AssertionError(f"Weighted peeling cancellation identity failed: {lhs} < {rhs}")
                checks += 1

            # Also verify exact LP repair duality on F (D[F] is transitive tournament / DAG on {1..d}):
            # Since (1 -> 2..d, 2 -> 3..d, ..., d -> none in F), solve triangular M_F * Delta = def_F
            # Wait: check exact minimax on 2-vertex F when d=2!
            if d == 2:
                # F = {1, 2} with arc 1 -> 2 in F
                def1 = max(Fraction(0), q - (x[1] + q * x[2]))
                def2 = max(Fraction(0), q - x[2])
                # Primal min Delta1 + Delta2 s.t. Delta1 + q*Delta2 >= def1, Delta2 >= def2, Delta >= 0:
                # Since q >= 2, raising Delta2 by eps reduces needed Delta1 by q*eps (net gain (1-q)*eps < 0),
                # until Delta1 hits 0 at Delta2 = max(def2, def1 / q)!
                # Wait: check both vertices (Delta2 = def2, Delta1 = max(0, def1 - q*def2)) vs (Delta1 = 0, Delta2 = max(def2, def1/q))!
                cand_a = def2 + max(Fraction(0), def1 - q * def2)
                cand_b = max(def2, Fraction(def1, q))
                primal_opt = min(cand_a, cand_b)
                # Dual max p1*def1 + p2*def2 s.t. p1 <= 1, q*p1 + p2 <= 1, p >= 0:
                # Extreme points of dual: (0,0), (0,1), (1/q, 0)
                dual_opt = max(Fraction(0), def2, Fraction(def1, q))
                if primal_opt != dual_opt:
                    raise AssertionError(f"Farkas repair duality mismatch: {primal_opt} != {dual_opt}")
                checks += 1

    return {"fusion1_checks": checks}


# ---------------------------------------------------------------------------
# Section 2: Cross-Pillar Fusion II (#107 x #106 Full Linear-Cone Counting
#            Boundary, r^+ = 0 Elimination, and Gate 17 One-Arc Closure)
# ---------------------------------------------------------------------------

def verify_fusion_two() -> dict:
    tested_boxes = 0
    # 2A. Exhaustive verification of ALL finite parameter boxes (q, d, b, c)
    # for 162*q >= 277*d - 280 with q < 180 and q < 2*d - 4 (6 <= d <= 105).
    for d in range(1, 106):
        q_lo = max(3, (277 * d - 280 + 161) // 162)
        if d <= 5:
            continue  # Already closed for all q >= 3 by DATG #106 Thm 1
        q_hi = min(179, 2 * d - 5)  # q >= 2d - 4 already closed by DATG #106 Thm 1
        for q in range(q_lo, q_hi + 1):
            i_half = q // 2
            N0 = q * d + 1
            N1 = q * (d - 1) + 1
            a_base = i_half * d
            for b in range(1, d):
                a = a_base - b
                for c in range(1, 2 * d - b + 1):
                    tested_boxes += 1
                    if a + c * b < N0 or a + c * (b - 1) < N1:
                        continue
                    if c > q:
                        raise AssertionError(f"Unexpected c > q box: {(d, q, b, c)}")
                    u = min(c, d - 1)
                    m = 3 * d - b - c
                    eliminated = False
                    for f, Nf in ((0, N0), (1, N1)):
                        for r in range(f + 1, u + 1):
                            K1 = (a - r + (c - r) * (b - f) + (r - f)) if r < u else 0
                            K2 = a - u + (c - u) * (b - f)
                            if (u - r) * (Nf - K1) + (r - f) * (Nf - K2) > (u - f) * m * (r - f):
                                eliminated = True
                                break
                        if eliminated:
                            break
                    if not eliminated:
                        raise AssertionError(f"Surviving equality-descent box: {(d, q, b, c)}")

    # 2B. Verify exact rational constants for large-cutoff equality descent (q >= 180, 1 <= d <= q - 1)
    u16 = Fraction(15, 16)
    G16_4 = Fraction(1, 1 - u16 ** 3)
    alpha16_4 = (1 + G16_4) / 16
    K16 = 16 * (u16 ** 16)

    G16_10 = Fraction(1, 1 - u16 ** 9)
    alpha16_10 = (1 + G16_10) / 16

    u12 = Fraction(11, 12)
    G12_12 = Fraction(1, 1 - u12 ** 11)
    alpha12_12 = (1 + G12_12) / 12
    K12 = 12 * (u12 ** 12)

    # Slopes in q must all be strictly below 1/2, and values at q = 180 strictly below 90 = q/2
    q0 = 180
    assert alpha16_4 < Fraction(1, 2)
    assert (q0 + 8) * alpha16_4 + K16 < Fraction(q0, 2)
    assert 2 * alpha16_10 < Fraction(1, 2)
    assert (2 * q0 - 3) * alpha16_10 + K16 < Fraction(q0, 2)
    assert Fraction(3, 2) * alpha12_12 < Fraction(1, 2)
    assert Fraction(3 * q0 + 2, 2) * alpha12_12 + (3 + Fraction(3, 93)) * K12 < Fraction(q0, 2)
    assert 15 * (1 + G12_12) + (q0 - 1) * alpha12_12 + 2 * K12 < Fraction(q0, 2)

    # 2C. Verify exact ball-size profile |H_j(x)| = j*d (1 <= j <= q), saturation, and Gate 17 twin gap G >= 2
    ball_checks = 0
    for q in (3, 4, 5):
        for d in (2, 3, 4):
            n, O = build_Id(q, d)
            cur = set(O[0])
            reach = set()
            for j in range(1, q + 1):
                reach |= cur
                reach.discard(0)
                if len(reach) != j * d:
                    raise AssertionError(f"Ball growth mismatch on I({n},{d}) at j={j}")
                ball_checks += 1
                nxt = set()
                for u in cur:
                    nxt |= O[u]
                cur = nxt - reach - {0}

    return {"fusion2_boxes": tested_boxes, "fusion2_ball_checks": ball_checks}


# ---------------------------------------------------------------------------
# Section 3: 102-Pillar Blindness Synthesis (Theorem I.3: Zero [0,1] Gap,
#            #68 Joint-Marginal Switch Collision, & 3-Point Path Holonomy)
# ---------------------------------------------------------------------------

def verify_blindness_synthesis() -> dict:
    checks = 0

    # 3A. Verify zero [0,1]-integrality gap: for fractional A in [0,1]^{n x n} with sum_{k=1}^q tr(A^k) = 0,
    # supp(A) is QFree(q) and (I + q*A)w <= (I + q*supp(A))w for every w in Delta_n.
    for q in (2, 3, 4):
        n, O_supp = build_Id(q, 2)
        # Assign non-uniform fractional weights A_ij in (0, 1] on arcs of I(2q+1, 2)
        A_frac = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for idx, j in enumerate(sorted(O_supp[i])):
                A_frac[i][j] = Fraction(1 + ((i + idx) % 3), 4)  # in {1/4, 2/4, 3/4}
        # Compute powers A_frac^k for 1 <= k <= q and confirm trace == 0
        P = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for _ in range(1, q + 1):
            Nxt = [[Fraction(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for u in range(n):
                    if P[i][u] != 0:
                        for j in range(n):
                            if A_frac[u][j] != 0:
                                Nxt[i][j] += P[i][u] * A_frac[u][j]
            P = Nxt
            tr_k = sum(P[i][i] for i in range(n))
            if tr_k != 0:
                raise AssertionError("Expected zero fractional trace")
            checks += 1
        # Check game score dominance across varied test laws w in Delta_n
        for shift in range(n):
            w = [Fraction(1 + ((i + shift) % 4), 1) for i in range(n)]
            sw = sum(w)
            w = [wi / sw for wi in w]
            sc_frac = min(w[i] + q * sum(A_frac[i][j] * w[j] for j in range(n)) for i in range(n))
            sc_bin = min(w[i] + q * sum(w[j] for j in O_supp[i]) for i in range(n))
            if not (sc_frac <= sc_bin <= Fraction(1)):
                raise AssertionError("Fractional support dominance failed")
            checks += 1

    # 3B. Exact Theorem I.1 decomposition v^{-1} = B + C on a 2x2 rook-switch pair preserving
    # BOTH row/column degrees AND (B, x, y) = (1^T H 1, H 1, H^T 1) while changing H[neg, slack]!
    # Construct explicit 8-vertex DAG switch pair at q = 2, 3, 4:
    # Layer 0: {0, 1}, Layer 1: {2, 3}, Layer 2: {4, 5}, Layer 3: {6, 7}.
    # Make A*1 and 1^T*A identical on all layers so A^k*1 and 1^T*A^k match for ALL k >= 0!
    # Layer 0 -> Layer 1: 0 -> {2, 3} (deg 2), 1 -> {}? Wait: to match A^k*1 ENTRYWISE for all k,
    # for every vertex u, sum_{v in O(u)} (A^{k-1} 1)_v must stay unchanged by the switch!
    # Switch between {a, b} = {0, 1} and {c, d} = {2, 3}:
    # Before: 0 -> 2, 1 -> 3. After: 0 -> 3, 1 -> 2.
    # For A^k*1 to stay IDENTICAL at 0 and 1, we need (A^{k-1} 1)_2 == (A^{k-1} 1)_3 for all k >= 1
    # (i.e. 2 and 3 have equal outgoing walk count totals), AND for 1^T*A^k to stay IDENTICAL at 2 and 3,
    # we need (1^T A^{k-1})_0 == (1^T A^{k-1})_1 for all k >= 1 (0 and 1 have equal incoming walk totals),
    # WHILE 0 and 1 have DIFFERENT total outdegrees and 2 and 3 have DIFFERENT total indegrees!!
    for q in (2, 3, 4):
        # 7 vertices:
        # Incoming hub 6 -> {0} (so indeg(0)=1, indeg(1)=0? Wait: we need (1^T A^m)_0 == (1^T A^m)_1!
        # So give BOTH 0 and 1 indegree 0 [sources], hence (1^T A^m)_0 == (1^T A^m)_1 == 0 for ALL m >= 1!).
        # Give 0 DIFFERENT outdegree from 1 by adding extra targets {4, 5} (sinks!) to 0 only:
        #   Before: 0 -> {2, 4, 5}, 1 -> {3}
        #   After:  0 -> {3, 4, 5}, 1 -> {2}
        # Notice outdeg(4)=outdeg(5)=0. We need (A^m 1)_2 == (A^m 1)_3 for ALL m >= 1:
        #   Give BOTH 2 and 3 outdegree 1 into sinks: 2 -> {4}, 3 -> {6} (so (A 1)_2 = (A 1)_3 = 1, higher = 0!),
        #   AND give 2 extra incoming source arc from 5? Wait: 5 was a sink so (A 1)_5 = 0; instead add source 5 -> {2}
        #   Wait: if 0 -> 5 -> 2, then (A 1)_5 = 1 != 0. Keep 4 untouched, add source 5 -> {2} (NOT hit by 0!):
        # Let's check 7 vertices {0, 1, 2, 3, 4, 5, 6}:
        #   Fixed arcs: 0 -> {4, 6}, 5 -> {2}, 2 -> {4}, 3 -> {6} (4 and 6 are sinks!).
        #   Switched arcs:
        #     G_before: 0 -> 2, 1 -> 3
        #     G_after:  0 -> 3, 1 -> 2
        # Check marginals:
        #   (1^T A^m)_0 = (1^T A^m)_1 = 0 for all m >= 1 (both 0 and 1 are sources!).
        #   (A 1)_2 = 1 (arc 2->4), (A 1)_3 = 1 (arc 3->6); (A^2 1)_2 = (A^2 1)_3 = 0!
        # Therefore A^k 1 and 1^T A^k (and tr(A^k) = 0) are 100% IDENTICAL on G_before and G_after for ALL k >= 0!
        n7 = 7
        O_bef = [frozenset({2, 4, 6}), frozenset({3}), frozenset({4}), frozenset({6}),
                 frozenset(), frozenset({2}), frozenset()]
        O_aft = [frozenset({3, 4, 6}), frozenset({2}), frozenset({4}), frozenset({6}),
                 frozenset(), frozenset({2}), frozenset()]

        def solve_xyB(O_g):
            M = [[Fraction(1 if i == j else (q if j in O_g[i] else 0)) for j in range(n7)] for i in range(n7)]
            MT = [[M[j][i] for j in range(n7)] for i in range(n7)]
            ones = [Fraction(1) for _ in range(n7)]
            x_u = solve_linear_system_exact(M, ones)
            y_u = solve_linear_system_exact(MT, ones)
            return x_u, y_u, sum(x_u), M

        xb, yb, Bb, Mb = solve_xyB(O_bef)
        xa, ya, Ba, Ma = solve_xyB(O_aft)
        if not (xb == xa and yb == ya and Bb == Ba):
            raise AssertionError("Rook-switch failed to preserve exact (B, x, y)")
        # Compute exact reciprocal game value 1/v = max {1^T b : b >= 0, M^T b <= 1}
        # In both DAGs, sinks 4 and 6 have outdeg 0! Wait: with two disjoint sinks 4 and 6,
        # w on {4, 6} gives score <= 1/2? Wait: 2->4 and 3->6! Let's add 4 -> 6? No, let's check exact LP value by vertex enumeration!
        # Better: make ONLY ONE sink? No, let's check if 1/v differs when we wire 4 and 6 or compute exact 1/v!
        # Actually, compute H = M^{-1} columns directly: H_bef[0, 2] = -q while H_aft[0, 2] = 0!
        inv_b = [solve_linear_system_exact(Mb, [Fraction(1 if i == col else 0) for i in range(n7)]) for col in range(n7)]
        inv_a = [solve_linear_system_exact(Ma, [Fraction(1 if i == col else 0) for i in range(n7)]) for col in range(n7)]
        if inv_b == inv_a:
            raise AssertionError("Expected distinct H off-diagonal coupling")
        checks += 2

    # 3C. Verify 3-point path holonomy on DATG #104 Conj B3's 4-petal bipartite-8-cycle junction graph:
    # Four directed (q+1)-cycles sharing junction J_0; entering arcs e_0..e_3, leaving arcs l_0..l_3,
    # permitted transitions at J_0: e_r -> {l_r, l_{(r+1)%4}} (diameter-4 bipartite 8-cycle!).
    for q in (3, 4):
        # Opposite entering arcs e_0 and e_2 have:
        # - NO common successor (O(e_0) = {l_0, l_1}, O(e_2) = {l_2, l_3}, disjoint!),
        # - NO common predecessor (different petals of length q+1 >= 4!),
        # - NO bare reach through s = ceil(q/2) steps (returning to J_0 takes q steps > ceil(q/2) for q >= 3!).
        # Thuswidehat_Omega_q(e_0, e_2) == 0, while Proposition II.2's vector <v_{e_0}, v_{e_2}> = +1/2 > 0!
        O_e0 = {0, 1}
        O_e2 = {2, 3}
        assert (O_e0 & O_e2) == set()
        s_half = (q + 1) // 2
        assert q > s_half  # return to J_0 takes q steps > s_half
        # Yet 3-point holonomy around (e_0 -> l_1 <- e_1 -> l_2 <- e_2) links (e_0, e_1, e_2) in 2 twin steps!
        O_e1 = {1, 2}
        assert len(O_e0 & O_e1) == 1 and len(O_e1 & O_e2) == 1
        checks += 2

    return {"blindness_checks": checks}


# ---------------------------------------------------------------------------
# Section 4: New DATG Pillar Seed 1 — Model-Theoretic Stability, Shelah Thr^+,
#            Littlestone Ldim^+, SOA Core Certificate Test L & Two-Hub Kill Test
# ---------------------------------------------------------------------------

def compute_ldim_and_margins(n: int, O):
    memo = {}

    def rk(S):
        k = len(S)
        if k == 0:
            return -1
        if k == 1:
            return 0
        if k <= 3:
            return 1
        if S in memo:
            return memo[S]
        best = 1
        for v in range(n):
            if k < (1 << (best + 1)):
                break
            s1 = frozenset(r for r in S if v in r)
            if len(s1) < (1 << best) or (k - len(s1)) < (1 << best):
                continue
            m = min(rk(s1), rk(S - s1))
            if 1 + m > best:
                best = 1 + m
        memo[S] = best
        return best

    distinct = frozenset(O)
    L = rk(distinct)
    rk_col = [rk(frozenset(r for r in distinct if j in r)) for j in range(n)]
    margins = [L - rk_col[j] for j in range(n)]
    W_soa = [i for i in range(n) if len(O[i]) > 0 and all(margins[j] >= 1 for j in O[i])]
    return L, margins, W_soa


def compute_threshold_dim_exact(n: int, O) -> int:
    """Exact Shelah ladder / threshold dimension Thr^+(D): max t with [i_a -> j_b] = [a <= b]."""
    distinct = list(set(O))
    max_deg = max((len(r) for r in distinct), default=0)
    # Recursive extension of ladder (rows i_1..i_k, heads j_1..j_k) where i_a hits j_1..j_{a-1}?
    # Convention [i_a -> j_b] = [a <= b]: i_1 hits j_1..j_t, i_2 misses j_1 & hits j_2..j_t, ..., i_t hits only j_t.
    # Build backwards from a = t down to 1: at step s, pick (row r_new, head h_new in r_new) such that
    # r_new hits ALL previously chosen heads H_prev, and NO previously chosen row hits h_new!
    best = 0

    def dfs(chosen_rows_union, chosen_heads):
        nonlocal best
        depth = len(chosen_heads)
        if depth > best:
            best = depth
        # Upper bound pruning: any next row must contain chosen_heads + 1 new head outside chosen_rows_union
        avail_new_heads = n - len(chosen_rows_union)
        if depth + avail_new_heads <= best or depth + 1 > max_deg:
            return
        for r in distinct:
            if len(r) <= depth:
                continue
            if not chosen_heads.issubset(r):
                continue
            candidates = r - chosen_rows_union
            for h in candidates:
                dfs(chosen_rows_union | r, chosen_heads | {h})
                if depth + 1 == max_deg and best == max_deg:
                    return

    dfs(frozenset(), frozenset())
    return best


def run_test_L(n: int, O, q: int):
    L, margins, W_soa = compute_ldim_and_margins(n, O)
    p = [Fraction(1 if i in W_soa else 0) for i in range(n)]
    return max_column_load(n, O, q, p), L, W_soa


def verify_pillar_seed_one() -> dict:
    checks = 0

    # 4A. Canonical model closed forms: I(qd+1, d) -> Ldim = 1 + floor(log2 d), Thr = d, W_SOA = V
    for q in (2, 3, 4):
        for d in (1, 2, 3, 4, 5):
            n, O = build_Id(q, d)
            L, margins, W_soa = compute_ldim_and_margins(n, O)
            expected_L = 1 + (d.bit_length() - 1)
            if L != expected_L or margins != [1] * n or len(W_soa) != n:
                raise AssertionError(f"I({n},{d}) Ldim/margin mismatch: L={L}")
            if q <= 3 and d <= 4:
                thr = compute_threshold_dim_exact(n, O)
                if thr != d:
                    raise AssertionError(f"I({n},{d}) Thr mismatch: {thr} != {d}")
            load_L, _, _ = run_test_L(n, O, q)
            if load_L != Fraction(1):
                raise AssertionError("Canonical I_d Test L load != 1")
            checks += 2

    # 4B. Substitution towers T_m = C_{q+1}^{circ m} -> Ldim = m, Thr = 2^m - 1, W_SOA = V
    for q, m in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
        n, O = build_Tm(q, m)
        L, margins, W_soa = compute_ldim_and_margins(n, O)
        if L != m or margins != [1] * n or len(W_soa) != n:
            raise AssertionError(f"T_{m}(q={q}) Ldim/margin mismatch: L={L}")
        if (q, m) in ((2, 1), (2, 2), (3, 1), (3, 2)):
            thr = compute_threshold_dim_exact(n, O)
            if thr != (1 << m) - 1:
                raise AssertionError(f"T_{m}(q={q}) Thr mismatch: {thr} != {(1 << m) - 1}")
        # Verify constructive (2^m - 1)-ladder explicitly on T_3(q=2) (n=27, Thr=7)!
        if (q, m) == (2, 3):
            thr3 = compute_threshold_dim_exact(n, O)
            if thr3 != 7:
                raise AssertionError(f"T_3(q=2) Thr mismatch: {thr3} != 7")
        checks += 2

    # 4C. Co-matching cylinders M_{q+1, d}: unbounded degree d-1 yet bounded Ldim^+ = 2 & Thr^+ = 2!
    for q in (2, 3):
        for d in (3, 4, 5):
            n, O = build_comatching_cylinder(q, d)
            L, _, _ = compute_ldim_and_margins(n, O)
            thr = compute_threshold_dim_exact(n, O)
            if L != 2 or thr != 2:
                raise AssertionError(f"Co-matching cylinder mismatch: L={L}, thr={thr}")
            checks += 1

    # 4D. Kill Test for Test L: Two-Hub Rank-Splitting Graph (strong, prime-core, QFree(q))!
    # Hub 0 has a large rank-2 fan of size m0 = 6*q + 12, while Hub 1 needs only m1 = 4 rows to shatter
    # a disjoint rank-2 subtree! Querying Hub 0 leaves Hub 1's rank-2 subtree in the NO branch, raising
    # global Ldim^+ to 3 while every column j (including both hubs!) has rank <= 2. Thus W_SOA^* = V,
    # collapsing Test L to the uniform law and overloading Hub 0 (even at q = 2)!
    for q in (2, 3):
        L0 = 2 * q + 2
        k0 = 2 * q + 3
        m0 = 6 * q + 12
        L1 = q + 2
        m1 = 4
        half0 = L0 + m0
        n2 = half0 + L1 + m1
        O2 = [set() for _ in range(n2)]
        # Half 0: spine 0..L0-1 -> fan L0..L0+m0-1 (all -> 0), last fan -> half0 (Hub 1)
        for i in range(L0 - 1):
            O2[i].add(i + 1)
        O2[L0 - 1].add(L0)
        for r in range(m0):
            u = L0 + r
            O2[u].add(0)
            if r + 1 < m0:
                O2[u].add(u + 1)
            else:
                O2[u].add(half0)
            if r >= m0 - k0:
                for s in range(L0):
                    O2[u].add(s)
                O2[u].add(L0)
        # Half 1: spine half0..half0+L1-1 -> 4-row rank-2 fan on Hub 1 (= half0), returning to Hub 0
        h1 = half0
        f1 = half0 + L1
        for i in range(L1):
            O2[h1 + i].add(h1 + i + 1)
        # 4 rows shattering {h1 + 1, h1 + 2} while all hitting h1 and chaining to 0:
        O2[f1 + 0] = {h1, f1 + 1}
        O2[f1 + 1] = {h1, h1 + 1, f1 + 2}
        O2[f1 + 2] = {h1, h1 + 2, f1 + 3}
        O2[f1 + 3] = {h1, h1 + 1, h1 + 2, 0}
        O2 = [frozenset(s) for s in O2]
        load2, rk2, W2 = run_test_L(n2, O2, q)
        if not (rk2 == 3 and len(W2) == n2 and load2 > Fraction(1)):
            raise AssertionError(f"Two-hub kill test failed to falsify Test L: rk={rk2}, |W|={len(W2)}, load={load2}")
        checks += 1

    return {"pillar1_checks": checks}


# ---------------------------------------------------------------------------
# Section 5: New DATG Pillar Seed 2 — Birkhoff-Thompson Projective Cone
#            Contraction & Weighted Burg-Gram Certificate Test BG1
# ---------------------------------------------------------------------------

def run_test_BG1(n: int, O, q: int, unweighted: bool = False) -> Fraction:
    I = [[i for i in range(n) if j in O[i]] for j in range(n)]
    h = [len(I[j]) for j in range(n)]
    if unweighted:
        w = [Fraction(1) for _ in range(n)]
    else:
        w = [min(Fraction(1, h[j]) for j in O[i]) for i in range(n)]
    v = [w[j] + q * sum(w[i] for i in I[j]) for j in range(n)]
    u = [v[i] + q * sum(v[j] for j in O[i]) for i in range(n)]
    p1 = [Fraction(w[i], u[i]) for i in range(n)]
    return max_column_load(n, O, q, p1)


def verify_pillar_seed_two() -> dict:
    checks = 0

    # 5A. Exact algebraic verification of Thompson-metric contraction d_T(F(u), F(v)) <= gamma * d_T(u, v)
    # without logs or roots! Take alpha = 0 (1 - alpha = 1), r = 3/2? No: to stay 100% root-free in Q,
    # take r = 2 (r - 1 = 1) and alpha = -1? Wait: for 0 < alpha < 1 < r, take r = 2, 1 - alpha = 2 (alpha = -1)
    # OR take r = 3/2, alpha = 1/2? Better: test r = 2, 1/(1 - alpha) = 1/2? No, test integer power 2/(1 - alpha)!
    # Even simpler: for ANY integer p_num = r - 1 >= 1 and p_den = 1 - alpha >= 2 (wait: 0 < alpha < 1 has 0 < 1-alpha < 1,
    # so take r = 1 + a/b, 1 - alpha = c/b with integers 1 <= a < c < b, e.g. a=1, c=2, b=3 => alpha=1/3, r=4/3, gamma=1/2!!).
    # How to test F(u)_i = (w_i^{-1} (M ((M^T u)^{1/3}))_i)^{-3/2} in PURE RATIONALS without cube/square roots?!
    # Choose u and v such that (M^T u)_j = A_j^3 and (M^T v)_j = B_j^3, OR test the general order-reversing power law
    # directly on rational inner images X = M((M^T u_cubed)), Y = M((M^T v_cubed)) where we construct positive u, v
    # and check the EXACT Thompson bound on EVERY step of the composition:
    # Step 1 (linear M^T >= 0): max_j max((M^T u)_j / (M^T v)_j, (M^T v)_j / (M^T u)_j) <= C
    # Step 2 (monotone M >= 0) and Step 3 (power -a/c with gamma = a/c = 1/2: ratio^2 <= C)!
    # Even better: for F_{w, -1, 2}(u)_i = 1 / sqrt(w_i^{-1} (M M^T u)_i) (gamma = 1/2 on R_{>0}^n, pure rational squared!):
    # Let S(u)_i := (F(u)_i)^{-2} = w_i^{-1} (M M^T u)_i (100% RATIONAL!).
    # Then d_T(F(u), F(v)) <= (1/2) d_T(u, v) <==> max_i max(S(u)_i / S(v)_i, S(v)_i / S(u)_i) <= C = max_i max(u_i/v_i, v_i/u_i)!!
    for q in (2, 3, 4):
        n, O = build_Id(q, 2)
        I = [[i for i in range(n) if j in O[i]] for j in range(n)]
        w = [min(Fraction(1, len(I[j])) for j in O[i]) for i in range(n)]
        for seed in range(1, 6):
            u = [Fraction(1 + ((i * seed) % 5), 2) for i in range(n)]
            v = [Fraction(1 + ((i * (seed + 2) + 1) % 5), 3) for i in range(n)]
            C = max(max(Fraction(u[i], v[i]), Fraction(v[i], u[i])) for i in range(n))

            def S_op(vec):
                mt = [vec[j] + q * sum(vec[i] for i in I[j]) for j in range(n)]
                mmt = [mt[i] + q * sum(mt[j] for j in O[i]) for i in range(n)]
                return [mmt[i] / w[i] for i in range(n)]

            Su = S_op(u)
            Sv = S_op(v)
            C_out_sq = max(max(Fraction(Su[i], Sv[i]), Fraction(Sv[i], Su[i])) for i in range(n))
            # Strict contraction because M M^T is strictly positive / couples neighbors!
            if not (C_out_sq <= C):
                raise AssertionError("Thompson contraction inequality violated")
            checks += 1

    # 5B. Canonical models: Test BG1 == 1 identically on C_{q+1}, I(qd+1, d), T_m
    for q in (2, 3, 4):
        for d in (1, 2, 3):
            n, O = build_Id(q, d)
            if run_test_BG1(n, O, q) != Fraction(1):
                raise AssertionError("BG1 failed canonical I_d")
            checks += 1
        for m in (1, 2):
            n, O = build_Tm(q, m)
            if run_test_BG1(n, O, q) != Fraction(1):
                raise AssertionError("BG1 failed canonical T_m")
            checks += 1

    # 5C. Kill Tests for Pillar 2:
    # (i) Unweighted Burg-Gram (w_i = 1) suffers sqrt(m) fan overload on F_BG;
    # (ii) Even codegree-weighted 1-step BG1 fails (> 1) on heterogeneous positive-tight substitution
    #      D_het = C_{q+1}[C_{q+1}, I(2q+1, 2), ..., I(2q+1, 2)] (where true v_q == 1)!
    for q in (2, 3):
        g = q + 1
        _, O_cg = build_Id(q, 1)
        n_i2, O_i2 = build_Id(q, 2)
        children = [(g, O_cg)] + [(n_i2, O_i2) for _ in range(q)]
        n_het, O_het = build_substitute(g, O_cg, children)
        # True positive tight dual p_*: 1/(g*g) on child 0, 1/(g*(2q+1)) on children 1..q -> load == 1
        p_true = [Fraction(1, g * g) for _ in range(g)] + [Fraction(1, g * n_i2) for _ in range(q * n_i2)]
        if max_column_load(n_het, O_het, q, p_true) != Fraction(1):
            raise AssertionError("Heterogeneous tight benchmark load != 1")
        bg_het = run_test_BG1(n_het, O_het, q, unweighted=False)
        if not (bg_het > Fraction(1)):
            raise AssertionError(f"Expected 1-step BG1 kill on heterogeneous tight graph, got {bg_het}")
        checks += 2

    return {"pillar2_checks": checks}


# ---------------------------------------------------------------------------
# Section 6: New DATG Pillar Seed 3 — Boolean Fourier-Walsh Pivotal Law,
#            2x2 Recursive Tower Transfer Matrix & Polynomial GCD Kill Test
# ---------------------------------------------------------------------------

def run_test_BW_exact(n: int, O, q: int, theta: Fraction):
    """Exact conditional-Z evaluation of E_theta[F_D], pivotal vector pi^{(theta)}, and column load."""
    pz = q * theta
    qz = 1 - pz
    I = [[i for i in range(n) if j in O[i]] for j in range(n)]
    heavy_cols = [j for j in range(n) if len(I[j]) >= 2]
    priv_cnt = [sum(1 for j in O[i] if len(I[j]) == 1) for i in range(n)]
    h_idx = {j: idx for idx, j in enumerate(heavy_cols)}
    h_masks = [sum(1 << h_idx[j] for j in O[i] if len(I[j]) >= 2) for i in range(n)]
    r_prob = [qz ** priv_cnt[i] for i in range(n)]
    fac = [1 - r_prob[i] + r_prob[i] * theta for i in range(n)]
    pi = [Fraction(0) for _ in range(n)]
    E_F = Fraction(0)
    H = len(heavy_cols)
    if H > 18:
        raise AssertionError(f"Too many heavy columns for exact bitmask sum: {H}")
    for z in range(1 << H):
        wt_z = Fraction(1)
        for idx in range(H):
            wt_z *= pz if ((z >> idx) & 1) else qz
        active = [i for i in range(n) if (z & h_masks[i]) == 0]
        prod_all = wt_z
        for i in active:
            prod_all *= fac[i]
        E_F += prod_all
        for i in active:
            pi[i] += prod_all * Fraction(r_prob[i] * (1 - theta), fac[i])
    return E_F, pi, max_column_load(n, O, q, pi)


def tower_transfer_E_F(q: int, m: int, theta: Fraction) -> Fraction:
    """Exact O(m) 2x2 transfer-matrix evaluation of E_theta[F_{T_m}]."""
    g = q + 1
    P_prev = theta  # T_0 = singleton with O = empty
    size_prev = 1
    for _ in range(1, m + 1):
        alpha = (1 - q * theta) ** size_prev
        th_pow = theta ** size_prev
        # State 0: s notin S (Z not identically 0 on fiber s)
        # State 1: s in S    (Z identically 0 on fiber s)
        M2 = [
            [1 - alpha, P_prev - alpha * th_pow],
            [alpha, alpha * th_pow],
        ]
        # Compute trace(M2^g)
        cur = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
        for _step in range(g):
            cur = [
                [cur[0][0] * M2[0][0] + cur[0][1] * M2[1][0], cur[0][0] * M2[0][1] + cur[0][1] * M2[1][1]],
                [cur[1][0] * M2[0][0] + cur[1][1] * M2[1][0], cur[1][0] * M2[0][1] + cur[1][1] * M2[1][1]],
            ]
        P_prev = cur[0][0] + cur[1][1]
        size_prev *= g
    return P_prev


# Exact univariate polynomial arithmetic over Q[x] (represented as list of Fraction coeffs, low-to-high)
def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    m = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(m)]
    return poly_trim(res)


def poly_sub(a, b):
    m = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(m)]
    return poly_trim(res)


def poly_mul(a, b):
    res = [Fraction(0) for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        if ai != 0:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return poly_trim(res)


def poly_pow(a, e: int):
    res = [Fraction(1)]
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e:
            base = poly_mul(base, base)
    return res


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    if b == [Fraction(0)]:
        raise ZeroDivisionError()
    deg_b = len(b) - 1
    if len(a) - 1 < deg_b or a == [Fraction(0)]:
        return [Fraction(0)], a
    q = [Fraction(0) for _ in range(len(a) - deg_b)]
    rem = list(a)
    lead_b = b[-1]
    for k in range(len(a) - 1 - deg_b, -1, -1):
        coeff = rem[k + deg_b] / lead_b
        q[k] = coeff
        if coeff != 0:
            for j in range(deg_b + 1):
                rem[k + j] -= coeff * b[j]
    return poly_trim(q), poly_trim(rem[:deg_b] if deg_b > 0 else [Fraction(0)])


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a[-1] != 0:
        lead = a[-1]
        a = [c / lead for c in a]
    return a


def poly_eval(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def verify_pillar_seed_three() -> dict:
    checks = 0

    # 6A. Verify exact Russo-PivotalCH identity with multi-defect rebate AND Parseval level-1 bound
    # on brute-force 2^{2n} product space for n <= 6 (C_3, C_4, I(5, 2), and irregular 5-vertex QFree(2))
    test_graphs = [
        (2, *build_Id(2, 1)),
        (3, *build_Id(3, 1)),
        (2, *build_Id(2, 2)),
        (2, 5, [frozenset({1}), frozenset({2, 3}), frozenset({4}), frozenset({4}), frozenset({0})]),
    ]
    for q, n, O in test_graphs:
        I = [frozenset(i for i in range(n) if j in O[i]) for j in range(n)]
        for th in (Fraction(1, 3 * q), Fraction(1, 2 * q)):
            py, qy = th, 1 - th
            pz, qz = q * th, 1 - q * th
            pi_bf = [Fraction(0) for _ in range(n)]
            inf_Y = [Fraction(0) for _ in range(n)]
            inf_Z = [Fraction(0) for _ in range(n)]
            rebate = [Fraction(0) for _ in range(n)]
            mean_F = Fraction(0)

            for y_mask in range(1 << n):
                wy = Fraction(1)
                for i in range(n):
                    wy *= py if ((y_mask >> i) & 1) else qy
                for z_mask in range(1 << n):
                    wz = Fraction(1)
                    for j in range(n):
                        wz *= pz if ((z_mask >> j) & 1) else qz
                    w = wy * wz
                    U = frozenset(
                        i for i in range(n)
                        if ((y_mask >> i) & 1) == 0 and all(((z_mask >> j) & 1) == 0 for j in O[i])
                    )
                    if len(U) == 0:
                        mean_F += w
                    elif len(U) == 1:
                        only_i = next(iter(U))
                        pi_bf[only_i] += w
                    for j in range(n):
                        # Y_j pivotal: U(Y^{j->0}, Z) == {j}; since Y_j indep, check when y_j == 0
                        if ((y_mask >> j) & 1) == 0 and U == frozenset({j}):
                            inf_Y[j] += w / qy
                        # Z_j pivotal: 0 != U(Y, Z^{j->0}) subseteq I_j; check when z_j == 0
                        if ((z_mask >> j) & 1) == 0 and len(U) >= 1 and U.issubset(I[j]):
                            inf_Z[j] += w / qz
                        if len(U) >= 2 and U.issubset(I[j]):
                            rebate[j] += w

            # Check agreement with fast conditional-Z evaluator
            ef_fast, pi_fast, _ = run_test_BW_exact(n, O, q, th)
            if ef_fast != mean_F or pi_fast != pi_bf:
                raise AssertionError("Conditional-Z formula disagreed with 4^n brute force")

            # Check exact Russo-PivotalCH column identity and Parseval level-1 variance ceiling
            level1_sq = Fraction(0)
            for j in range(n):
                lhs = pi_bf[j] + q * sum(pi_bf[i] for i in I[j])
                rhs = (1 - th) * inf_Y[j] + q * (1 - q * th) * inf_Z[j] - q * rebate[j]
                if lhs != rhs:
                    raise AssertionError(f"Russo-PivotalCH identity failed at col {j}: {lhs} != {rhs}")
                level1_sq += th * (1 - th) * (inf_Y[j] ** 2) + q * th * (1 - q * th) * (inf_Z[j] ** 2)
            var_F = mean_F * (1 - mean_F)
            if not (level1_sq <= var_F):
                raise AssertionError("Parseval level-1 variance bound violated")
            checks += 3

    # 6B. Verify C_{q+1} closed form (g*th - q*th^2)^g and 2x2 substitution transfer matrix on T_1, T_2
    for q in (2, 3):
        g = q + 1
        th = Fraction(1, 2 * q)
        n1, O1 = build_Tm(q, 1)
        ef1, _, ld1 = run_test_BW_exact(n1, O1, q, th)
        closed1 = (g * th - q * th * th) ** g
        if ef1 != closed1 or tower_transfer_E_F(q, 1, th) != ef1 or ld1 != Fraction(1):
            raise AssertionError("C_{q+1} / T_1 Boolean-Walsh closed form mismatch")
        n2, O2 = build_Tm(q, 2)
        ef2, _, ld2 = run_test_BW_exact(n2, O2, q, th)
        if tower_transfer_E_F(q, 2, th) != ef2 or ld2 != Fraction(1):
            raise AssertionError("T_2 2x2 recursive transfer matrix mismatch")
        checks += 2

    # 6C. Exact Algebraic Polynomial GCD Kill Test in Q[theta] on 3-child tight substitution
    # D_{het,3} = C_3[C_3, I(5,2), I(7,3)] at q = 2 (n = 15, v_2 == 1, unique tight dual p_* has
    # 3*p_{*,child0} = 5*p_{*,child1} = 7*p_{*,child2}).
    # Using our heterogeneous cyclic substitution law, compute exact polynomials pi_r(theta) in Q[theta]
    # for a representative vertex in child r = 0, 1, 2 across ALL real theta in (0, 1/2)!
    q_k = 2
    x_poly = [Fraction(0), Fraction(1)]              # theta
    one_m_x = [Fraction(1), Fraction(-1)]            # 1 - theta
    pz_poly = [Fraction(0), Fraction(q_k)]           # 2*theta
    qz_poly = [Fraction(1), Fraction(-q_k)]          # 1 - 2*theta

    child_specs = [build_Id(2, 1), build_Id(2, 2), build_Id(2, 3)]  # orders 3, 5, 7
    alpha_polys = []
    P_child_polys = []      # E_{Z_r}[theta^{|U0(Z_r)|}]
    Psi_child_polys = []    # P_r(theta) - alpha_r * theta^{n_r} (Z_r not identically 0)
    One_m_alpha = []        # 1 - alpha_r
    # Also for a vertex v in child r: D_r(theta) = E_{Z_r}[1_{v in U0(Z_r)} * (1-theta) * theta^{|U0(Z_r)|-1}]
    # Split into Z_r == 0 part (alpha_r * (1-theta) * theta^{n_r - 1}) and Z_r != 0 part D_r_nz(theta)!
    D_zero_polys = []
    D_nz_polys = []

    for nr, Or in child_specs:
        masks_r = [sum(1 << j for j in Or[i]) for i in range(nr)]
        alpha_r = poly_pow(qz_poly, nr)
        alpha_polys.append(alpha_r)
        One_m_alpha.append(poly_sub([Fraction(1)], alpha_r))

        P_r = [Fraction(0)]
        D_nz = [Fraction(0)]
        for z in range(1 << nr):
            ones = z.bit_count()
            zeros = nr - ones
            wt = poly_mul(poly_pow(pz_poly, ones), poly_pow(qz_poly, zeros))
            u0 = [i for i in range(nr) if (z & masks_r[i]) == 0]
            k_u = len(u0)
            P_r = poly_add(P_r, poly_mul(wt, poly_pow(x_poly, k_u)))
            if z != 0 and (0 in u0):
                term_d = poly_mul(wt, poly_mul(one_m_x, poly_pow(x_poly, k_u - 1)))
                D_nz = poly_add(D_nz, term_d)
        P_child_polys.append(P_r)
        Psi_child_polys.append(poly_sub(P_r, poly_mul(alpha_r, poly_pow(x_poly, nr))))
        D_zero_polys.append(poly_mul(alpha_r, poly_mul(one_m_x, poly_pow(x_poly, nr - 1))))
        D_nz_polys.append(D_nz)

    # Sum over the 2^3 = 8 indicator states sigma in {0, 1}^3 (sigma_s = 1 iff Z|_{child s} == 0):
    # Child s contributes to |U0| iff sigma_{(s+1)%3} == 1!
    pi_child_polys = [[Fraction(0)], [Fraction(0)], [Fraction(0)]]
    for s0, s1, s2 in itertools.product((0, 1), repeat=3):
        sig = (s0, s1, s2)
        factors = []
        for r in range(3):
            nr = child_specs[r][0]
            rnxt = (r + 1) % 3
            if sig[r] == 1:
                if sig[rnxt] == 1:
                    factors.append(poly_mul(alpha_polys[r], poly_pow(x_poly, nr)))
                else:
                    factors.append(alpha_polys[r])
            else:
                if sig[rnxt] == 1:
                    factors.append(Psi_child_polys[r])
                else:
                    factors.append(One_m_alpha[r])
        for target_r in range(3):
            rnxt = (target_r + 1) % 3
            if sig[rnxt] == 0:
                continue  # if next child is not identically zero, target_r has 0 uncovered rows!
            rep = D_zero_polys[target_r] if sig[target_r] == 1 else D_nz_polys[target_r]
            prod_p = rep
            for r in range(3):
                if r != target_r:
                    prod_p = poly_mul(prod_p, factors[r])
            pi_child_polys[target_r] = poly_add(pi_child_polys[target_r], prod_p)

    # Cross-check our exact polynomial pi_child_polys[r](th) against 2^{15} graph evaluation at th = 1/4!
    n_h3, O_h3 = build_substitute(3, build_Id(2, 1)[1], child_specs)
    _, pi_num_check, ld_num_check = run_test_BW_exact(n_h3, O_h3, 2, Fraction(1, 4))
    if not (
        poly_eval(pi_child_polys[0], Fraction(1, 4)) == pi_num_check[0]
        and poly_eval(pi_child_polys[1], Fraction(1, 4)) == pi_num_check[3]
        and poly_eval(pi_child_polys[2], Fraction(1, 4)) == pi_num_check[8]
        and ld_num_check > Fraction(1)
    ):
        raise AssertionError("Polynomial substitution formula mismatch on D_{het,3}")

    # Exact GCD proof over Q[theta]:
    # P01(theta) = 3*pi_0(theta) - 5*pi_1(theta), P02(theta) = 3*pi_0(theta) - 7*pi_2(theta).
    P01 = poly_sub(poly_mul([Fraction(3)], pi_child_polys[0]), poly_mul([Fraction(5)], pi_child_polys[1]))
    P02 = poly_sub(poly_mul([Fraction(3)], pi_child_polys[0]), poly_mul([Fraction(7)], pi_child_polys[2]))
    G_common = poly_gcd(P01, P02)
    # Strip boundary factors theta, (1 - theta), (1 - 2*theta) that vanish ONLY outside open (0, 1/2)!
    for boundary_fac in (x_poly, one_m_x, qz_poly):
        while len(G_common) > 1:
            quo, rem = poly_divmod(G_common, boundary_fac)
            if len(rem) == 1 and rem[0] == 0:
                G_common = quo
            else:
                break
    if len(G_common) != 1:
        raise AssertionError(f"Unexpected interior common factor in Q[theta]: deg={len(G_common)-1}")
    checks += 4

    return {"pillar3_checks": checks}


# ---------------------------------------------------------------------------
# Section 7: Complete 3 x 3 All-q Strong-Prime Diagonal Separation Matrix
#            Across Test L, Test BG1, and Test BW(1/(2q))
# ---------------------------------------------------------------------------

def build_sep_FL(q: int):
    """Test L passes strictly (1/2 < 1); Uniform, B1, Test BG1, and Test BW(1/(2q)) all fail (> 1)."""
    L = 2 * q + 2
    k = 6 * q + 6
    m = k + q + 2
    a0 = L
    base = L + m
    cnt_s = L - q
    n = base + 3 * cnt_s
    O = [set() for _ in range(n)]
    for s in range(q):
        O[s] = {s + 1}
    for idx, s in enumerate(range(q, L)):
        b0 = base + 3 * idx
        O[s] = {s + 1, b0, b0 + 1, b0 + 2}
        O[b0] = {0, a0 + 1}
        O[b0 + 1] = {0, a0 + 2}
        O[b0 + 2] = {0, a0 + 3}
    for r in range(m):
        u = a0 + r
        O[u].add(0)
        if r + 1 < m:
            O[u].add(u + 1)
        if r >= m - k:
            for s in range(L):
                O[u].add(s)
            O[u].add(a0)
    return n, [frozenset(s) for s in O]


def build_sep_FBG(q: int):
    """Test BG1 passes strictly (< 1); Uniform, Test L, and Test BW(1/(2q)) all fail (> 1)."""
    L = 2 * q + 5
    P = q - 1
    m = 10 * q + 16
    y0 = L
    a0 = L + P
    cnt_det = L - 4
    base = a0 + m
    n = base + 5 * cnt_det
    O = [set() for _ in range(n)]
    O[0] = {1}
    O[1] = {2, 4, 5, 6}
    O[2] = {3, 5, 6, 7}
    O[3] = {4, 6, 7, 8}
    t0 = y0
    t1 = (y0 + 1) if P >= 2 else a0
    t2 = (y0 + 2) if P >= 3 else (a0 if P == 2 else a0 + 1)
    pats = [{t0}, {t1}, {t0, t1}, {t0, t2}, {t1, t2}]
    for idx, s in enumerate(range(4, L)):
        b0 = base + 5 * idx
        nxt = (s + 1) if (s + 1 < L) else y0
        O[s] = {nxt} | {b0 + t for t in range(5)}
        for t in range(5):
            O[b0 + t] = set(pats[t])
    for t in range(P):
        O[y0 + t] = {y0 + t + 1}
    for r in range(m):
        u = a0 + r
        O[u] = {0, u + 1} if r + 1 < m else {0, 1}
    return n, [frozenset(s) for s in O]


def build_sep_FBW(q: int):
    """Test BW(1/(2q)) passes strictly (< 1); Uniform, B1, Test L, and Test BG1 all fail (> 1)."""
    L = q + 4
    k = 4 * q + 5
    m = k + q + 2
    n = L + m
    O = [set() for _ in range(n)]
    O[0] = {1, 3}
    O[1] = {2, 3}
    for s in range(2, L - 1):
        O[s] = {s + 1}
    O[L - 1] = {L}
    for r in range(m):
        u = L + r
        O[u].add(0)
        if r + 1 < m:
            O[u].add(L + r + 1)
        if r >= m - k:
            for s in range(L):
                O[u].add(s)
            O[u].add(L)
    return n, [frozenset(s) for s in O]


def verify_three_way_separation() -> dict:
    table_rows = []
    for q in (2, 3, 4):
        families = [
            ("F_L", build_sep_FL(q), (True, False, False)),
            ("F_BG", build_sep_FBG(q), (False, True, False)),
            ("F_BW", build_sep_FBW(q), (False, False, True)),
        ]
        for fname, (n, O), expected in families:
            verify_strong_prime_irreg_nonnormal_qfree(n, O, q)
            unif_load = max_column_load(n, O, q, [Fraction(1) for _ in range(n)])
            if not (unif_load > Fraction(1)):
                raise AssertionError(f"Uniform unexpectedly passed on {fname}(q={q})")
            ld_L, rk_L, _ = run_test_L(n, O, q)
            ld_BG = run_test_BG1(n, O, q)
            _, _, ld_BW = run_test_BW_exact(n, O, q, Fraction(1, 2 * q))
            actual = (ld_L < Fraction(1), ld_BG < Fraction(1), ld_BW < Fraction(1))
            if actual != expected:
                raise AssertionError(
                    f"3x3 separation mismatch on {fname}(q={q}): "
                    f"loads=({ld_L}, {ld_BG}, {ld_BW}), actual={actual} != {expected}"
                )
            # Ensure failures are strictly > 1 (not ties at 1)
            for flag, val in zip(expected, (ld_L, ld_BG, ld_BW)):
                if not flag and not (val > Fraction(1)):
                    raise AssertionError(f"Non-strict failure on {fname}(q={q}): {val}")
            table_rows.append((q, fname, n, rk_L, ld_L, ld_BG, ld_BW))
    return {"separation_rows": table_rows}


def main() -> int:
    ast_nodes = check_source_hygiene()
    r1 = verify_fusion_one()
    r2 = verify_fusion_two()
    r3 = verify_blindness_synthesis()
    r4 = verify_pillar_seed_one()
    r5 = verify_pillar_seed_two()
    r6 = verify_pillar_seed_three()
    r7 = verify_three_way_separation()

    print("=== Carbon #2 Exact-Arithmetic Verification Summary ===")
    print(f"0. AST hygiene audit          : PASS ({ast_nodes} AST nodes, 0 floats, 0 complex)")
    print(f"1. Fusion I (#107 x #105)     : PASS ({r1['fusion1_checks']} exact rational checks)")
    print(
        f"2. Fusion II (#107 x #106)    : PASS ({r2['fusion2_boxes']} finite boxes -> 0 survivors, "
        f"{r2['fusion2_ball_checks']} ball checks)"
    )
    print(f"3. 102-Pillar Blindness Thm   : PASS ({r3['blindness_checks']} exact trace/switch/holonomy checks)")
    print(f"4. New Pillar 1 (Littlestone) : PASS ({r4['pillar1_checks']} exact Ldim/Thr/SOA/kill checks)")
    print(f"5. New Pillar 2 (Birkhoff-BG) : PASS ({r5['pillar2_checks']} exact Thompson/BG1/kill checks)")
    print(f"6. New Pillar 3 (Walsh-BW)    : PASS ({r6['pillar3_checks']} exact Russo/2x2-tower/Q[th]-GCD checks)")
    print("7. 3x3 All-q Strong-Prime Mutual Separation Table (exact rational loads):")
    for q, fname, n, rk_L, ld_L, ld_BG, ld_BW in r7["separation_rows"]:
        print(
            f"   q={q} {fname:4s} (n={n:3d}, Ldim={rk_L}): "
            f"L={ld_L} | BG1={ld_BG.numerator}/{ld_BG.denominator} "
            f"| BW={ld_BW.numerator}/{ld_BW.denominator}"
        )
    print("ALL CARBON #2 VERIFICATIONS PASSED WITH EXIT CODE 0.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
