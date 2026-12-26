#!/usr/bin/env python3
"""Standalone exact-arithmetic verifier for Carbon #6:
Capstone.lean Gates 4, 6, 7, 8 & L09 Accelerator
(SSG, FredholmBinomial, UnweightedPBK, MaxTauStar, All-q).

Uses ONLY Python standard library exact arithmetic:
  int, fractions.Fraction, math.gcd, math.lcm, math.comb, math.factorial.
Zero floats, zero external libraries or solvers, zero bytecode cache.
"""

import ast
from collections import deque
from fractions import Fraction
import math
from pathlib import Path
import sys


def rdiv(a, b):
    """Exact rational division returning a Fraction, forbidding float operands."""
    assert isinstance(a, (int, Fraction)) and not isinstance(a, bool)
    assert isinstance(b, (int, Fraction)) and not isinstance(b, bool)
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    assert fb != 0
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


# ============================================================================
# Suite 0: Self-Source AST & Environment Purity Audit
# ============================================================================

def audit_self_source():
    assert __debug__, "Assertions must be active."
    here = Path(__file__).resolve()
    src = here.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(here))

    allowed_imports = {"ast", "collections", "fractions", "math", "pathlib", "sys"}
    forbidden_calls = {"float", "complex", "eval", "exec", "__import__"}
    node_count = 0

    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), (
                f"Forbidden non-exact constant: {node.value!r}"
            )
        elif isinstance(node, ast.BinOp):
            assert not isinstance(node.op, ast.Div), (
                "Raw '/' operator is forbidden; use rdiv() or Fraction(p, q)."
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in allowed_imports, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.module in allowed_imports, f"Forbidden import from: {node.module}"
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in forbidden_calls, (
                    f"Forbidden call: {node.func.id}"
                )
            elif isinstance(node.func, ast.Attribute):
                assert node.func.attr not in forbidden_calls, (
                    f"Forbidden method call: {node.func.attr}"
                )

    parent_dir = here.parent
    assert not parent_dir.joinpath("__pycache__").exists(), "__pycache__ must not exist."
    assert not list(parent_dir.glob("*.pyc")), ".pyc files must not exist."
    return node_count


# ============================================================================
# Common Exact Graph & Polynomial Primitives
# ============================================================================

def check_oriented_and_qfree(adj, q):
    """Verify loopless, digon-free (oriented), and no positive closed walk <= q."""
    n = len(adj)
    assert n > 0
    for u in range(n):
        assert u not in adj[u], f"Self-loop at {u}"
        for v in adj[u]:
            assert 0 <= v < n
            assert u not in adj[v], f"Digon between {u} and {v}"
    for start in range(n):
        cur = {start}
        for _step in range(1, q + 1):
            nxt = set()
            for u in cur:
                nxt |= adj[u]
            if start in nxt:
                return False
            cur = nxt
    return True


def is_strongly_connected(adj):
    n = len(adj)
    if n <= 1:
        return True
    rev = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            rev[v].add(u)
    for g in (adj, rev):
        seen = {0}
        q = deque([0])
        while q:
            x = q.popleft()
            for y in g[x]:
                if y not in seen:
                    seen.add(y)
                    q.append(y)
        if len(seen) != n:
            return False
    return True


def is_prime_digraph(adj):
    """Exact module-closure primeness test via all vertex pairs."""
    n = len(adj)
    if n <= 2:
        return True
    in_adj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            in_adj[v].add(u)
    for a in range(n):
        for b in range(a + 1, n):
            mod = {a, b}
            changed = True
            while changed:
                changed = False
                for z in range(n):
                    if z in mod:
                        continue
                    out_a = a in adj[z]
                    in_a = a in in_adj[z]
                    if any(((u in adj[z]) != out_a) or ((u in in_adj[z]) != in_a) for u in mod):
                        mod.add(z)
                        changed = True
                        if len(mod) == n:
                            break
                if len(mod) == n:
                    break
            if len(mod) < n:
                return False
    return True


def cumulative_out_balls(adj, k_max):
    """Return balls[v][j] = B_j^+(v) = U_{t=1}^j N^t(v) for 0 <= j <= k_max."""
    n = len(adj)
    balls = []
    for v in range(n):
        bv = [set()]
        cur = {v}
        seen = set()
        for _j in range(1, k_max + 1):
            nxt = set()
            for u in cur:
                nxt |= adj[u]
            seen = seen | nxt
            bv.append(set(seen))
            cur = nxt
        balls.append(bv)
    return balls


def bernstein_coeffs_on_interval(poly_c, left_ep, right_ep):
    """Exact Bernstein coefficients of P(x) = sum_{j=0}^m c_j x^j on [left_ep, right_ep]."""
    m = len(poly_c) - 1
    assert m >= 0
    L = left_ep if isinstance(left_ep, Fraction) else Fraction(left_ep, 1)
    R = right_ep if isinstance(right_ep, Fraction) else Fraction(right_ep, 1)
    span = R - L
    assert span > 0

    # Shift P(L + span * y) = sum_{r=0}^m d_r y^r
    shifted = [Fraction(0, 1) for _ in range(m + 1)]
    for j, cj in enumerate(poly_c):
        fc = cj if isinstance(cj, Fraction) else Fraction(cj, 1)
        if fc == 0:
            continue
        for r in range(j + 1):
            term = fc * math.comb(j, r) * (L ** (j - r)) * (span ** r)
            shifted[r] += term

    b_out = []
    for k in range(m + 1):
        acc = Fraction(0, 1)
        for r in range(k + 1):
            acc += shifted[r] * Fraction(math.comb(k, r), math.comb(m, r))
        b_out.append(acc)
    return b_out


# ============================================================================
# Suite 1: Gate 6 (StrictSubsetGrowthK) & DATG #107 Ball Growth
# ============================================================================

def in_ch_order_window(q, d):
    if d <= 7:
        return True
    if q >= 2 * d - 7:
        return True
    if 162 * q >= 277 * d - 280:
        return True
    if q >= 180 and d <= q + 3:
        return True
    h = 2 * d - q
    if h >= 5 and 17 * h * h < 81 * d:
        return True
    return False


def in_half_ball_window(q, d):
    if q == 2:
        return True
    if q >= 2 * d - 4:
        return True
    if q == 5 and d == 5:
        return True
    if d == 6 and q >= 6:
        return True
    if d == 7 and q >= 8:
        return True
    if d >= 8 and q >= 2 * d - 6:
        return True
    if d >= 10 and 162 * q >= 277 * d - 280:
        return True
    if q >= 180 and d <= q:
        return True
    return False


def g7_reset_allows(j, d, x_j, l_j):
    if not in_half_ball_window(j, d) or d < 2:
        if in_ch_order_window(j, d):
            return x_j + d >= j * d + 1
        return True
    m = x_j + d
    if m <= j * d + 1:
        return False
    return m * (m - 1 - j * d) >= d * (d - 1) + l_j * (l_j - 1)


def verify_suite1_gate6_and_ball_growth():
    # 1A. Self-contained degree-6 and degree-7 half-radius ball elimination from d <= 5
    d67_boxes_checked = 0
    for (d, q) in [(6, 6), (6, 7), (7, 8), (7, 9)]:
        l_rad = (q + 1) // 2
        for b in range(1, d):
            for c in range(1, 2 * d - 1 - b + 1):
                d67_boxes_checked += 1
                if (d, q) == (6, 6) and l_rad == 3:
                    # Covered directly by |X_3| >= 3d for K >= d >= 3 (#105 (G9))
                    continue
                a = l_rad * d - 1 - b
                m = 3 * d - 1 - b - c
                if a + c * (b - 1) < q * (d - 1) + 1:
                    continue
                d_int = d - b
                if a < q * d_int + 1:
                    continue
                assert c <= q
                u = min(c, d - 1)
                n_req = q * (d - 1) + 1
                killed = False
                for r in range(2, u + 1):
                    k1 = a - r + (c - r) * (b - 1) + (r - 1)
                    k2 = a - u + (c - u) * (b - 1)
                    if (u - r) * (n_req - k1) + (r - 1) * (n_req - k2) > (u - 1) * m * (r - 1):
                        killed = True
                        break
                assert killed, f"Box survived unexpectedly at d={d}, q={q}, b={b}, c={c}"

    # 1B. Super-half-radius exact zero-loss horizons (Theorem 2.1(ii))
    # Linear window 162 K >= 277 d - 280 at f = 0 (restoring full degree d against N = K*d + 1)
    super_half_checks = 0
    for d in range(10, 41):
        w0 = d - 1
        q0_val = Fraction(277 * w0 * w0 + 4 * w0, 324)
        ceil_gap = (q0_val.numerator + (324 * d) - 1) // (324 * d)
        # Wait: q0_val / d = Fraction(277 * w0 * w0 + 4 * w0, 324 * d)
        gap_frac = rdiv(q0_val, d)
        ceil_gap = (gap_frac.numerator + gap_frac.denominator - 1) // gap_frac.denominator
        for K in ((277 * d - 280 + 161) // 162, 3 * d):
            j_new = K - ceil_gap
            j_old = max(1, K - d + 2)
            assert K - j_new >= gap_frac
            assert j_new >= (K + 1) // 2
            assert j_new > j_old
            # Explicitly verify at d <= 20 that zero (b, c) boxes survive (B4)+(B5) at f = 0, j = j_new!
            if d <= 20:
                n_full = K * d + 1
                for b in range(1, d):
                    for c in range(1, 2 * d - 1 - b + 1):
                        a = j_new * d - 1 - b
                        m = 3 * d - 1 - b - c
                        if a + c * b < n_full:
                            continue
                        assert c <= K
                        u = min(c, d - 1)
                        r = (w0 + 1) // 3
                        assert 1 <= r <= u
                        k1 = a + (c - r) * b
                        k2 = a - u + (c - u) * b
                        assert (u - r) * (n_full - k1) + r * (n_full - k2) > u * m * r
            super_half_checks += 1

    # Sub-diagonal window K >= 180, 92 <= d <= K (exact rational sampling constants)
    def sampling_consts(t, s):
        ut = Fraction(t - 1, t)
        gts = rdiv(1, 1 - (ut ** (s - 1)))
        alpha = rdiv(1 + gts, t)
        kt = Fraction(t, 1) * (ut ** t)
        return ut, gts, alpha, kt

    ut16, g16_4, a16_4, k16 = sampling_consts(16, 4)
    _, g16_10, a16_10, _ = sampling_consts(16, 10)
    ut12, g12_12, a12_12, k12 = sampling_consts(12, 12)

    # Verify k * u_t^k <= K_t and d*(1 + G_{t,s})*u_t^d <= K_t at d = 92
    for (t_p, ut_p, g_p, k_p) in [
        (16, ut16, g16_4, k16),
        (16, ut16, g16_10, k16),
        (12, ut12, g12_12, k12),
    ]:
        assert Fraction(92, 1) * (1 + g_p) * (ut_p ** 92) <= k_p
        for kk in range(1, 93):
            assert Fraction(kk, 1) * (ut_p ** kk) <= k_p

    for K in (180, 240, 360):
        for d in (92, K // 2 + 10, K - 20, K):
            if d < 92 or d > K:
                continue
            b1 = Fraction(d + 8, 1) * a16_4 + k16
            b2 = Fraction(2 * d - 2, 1) * a16_10 + k16
            b3 = rdiv(
                Fraction(2 * d + 2, 1) * a12_12 + (Fraction(3, 1) + Fraction(2, 92)) * k12,
                Fraction(1, 1) + a12_12,
            )
            b4 = Fraction(14, 1) * (1 + g12_12) + Fraction(d, 1) * a12_12 + 2 * k12
            bill_over_d = max(b1, b2, b3, b4)
            # Restoring full degree d contradicts n >= K*d + 1 whenever K - j >= bill_over_d!
            # Leading slope is 2*alpha_{16,10} < 395/1000, strictly < K/2 for all d <= K, K >= 180!
            assert bill_over_d < Fraction(K - 3, 2)
            ceil_beta = (bill_over_d.numerator + bill_over_d.denominator - 1) // bill_over_d.denominator
            j_exact = K - ceil_beta
            assert j_exact >= (K + 1) // 2
            assert j_exact > K - d + 2
            super_half_checks += 1

    # 1C. Theorem 2.2(i) shell-margin identity & subset dichotomy + Theorem 2.2(ii)-(iii) SSG floors
    # Verify k = 2 => d >= 5 algebraically for d = 2, 3, 4:
    for d in (2, 3, 4):
        x0_max = max(1, d - 2)
        assert x0_max * (x0_max + 1) // 2 < d + 1 or (d == 2 and 2 * (d - 1) < d + 1)

    # Verify k = 8 => delta^+ >= 7 (eliminating d = 6 at K = 8 via exact box sweep!)
    K_8, d_6 = 8, 6
    L8 = {0: 0, 1: 6, 2: 12, 3: 18, 4: 24}
    ssg_boxes_checked = 0
    for j in (5, 6, 7):
        best_t = L8[j - 1]
        while not g7_reset_allows(j, d_6, best_t, 1):
            best_t += 1
        for target in range(best_t + 1, j * d_6 + 1):
            possible = False
            for a in range(L8[j - 1], target):
                if target - 1 - a >= d_6:
                    possible = True
                    break
                a_ok = False
                for b_act in range(0, target - a):
                    xj = a + b_act
                    if xj < best_t:
                        continue
                    if not g7_reset_allows(j, d_6, xj, b_act):
                        continue
                    d_int = d_6 - b_act
                    if in_ch_order_window(K_8, d_int) and a < K_8 * d_int + 1:
                        continue
                    c_max = a - L8[j - 2]
                    for c in range(1, c_max + 1):
                        ssg_boxes_checked += 1
                        if not g7_reset_allows(j - 1, d_6, a, c):
                            continue
                        m_max = a - c - L8[j - 3]
                        if m_max < 0:
                            continue
                        killed = False
                        if c <= K_8:
                            for d_star in range(d_int + 1, d_6 + 1):
                                h_seg = max(0, c - (d_6 - d_star))
                                cp = d_star - d_int
                                m_ord = (a - c) + h_seg + h_seg * cp
                                if m_ord < K_8 * d_star + 1:
                                    killed = True
                                    break
                                if in_half_ball_window(K_8, d_star):
                                    if h_seg * cp * (cp + 1) > m_ord * (m_ord - 1 - K_8 * d_star):
                                        killed = True
                                        break
                            if not killed:
                                u_lim = min(c, d_6 - 1)
                                for f in (1, 0):
                                    df = d_6 - f
                                    if b_act < f:
                                        continue
                                    base_n = K_8 * df + 1
                                    half_ok = in_half_ball_window(K_8, df)
                                    for u in range(f + 1, u_lim + 1):
                                        for r in range(f + 1, u + 1):
                                            k1 = a - r + (c - r) * (b_act - f) + (r - f)
                                            k2 = a - u + (c - u) * (b_act - f)
                                            n1, n2 = base_n, base_n
                                            if half_ok:
                                                g1 = c - r + m_max
                                                t1 = r - f
                                                while True:
                                                    cap1 = max(0, n1 - (a - r) - t1)
                                                    lhs1 = cap1 * cap1 + g1 * (cap1 + t1 * (t1 + 1)) if g1 > 0 else (1 if cap1 > 0 else 0)
                                                    rhs1 = g1 * n1 * (n1 - 1 - K_8 * df) if g1 > 0 else n1 * (n1 - 1 - K_8 * df)
                                                    if (g1 > 0 and lhs1 <= rhs1) or (g1 == 0 and cap1 == 0 and t1 * (t1 + 1) <= rhs1):
                                                        break
                                                    n1 += 1
                                                g2 = c - u + m_max
                                                while True:
                                                    cap2 = max(0, n2 - (a - u))
                                                    lhs2 = cap2 * cap2 + g2 * cap2 if g2 > 0 else (1 if cap2 > 0 else 0)
                                                    rhs2 = g2 * n2 * (n2 - 1 - K_8 * df) if g2 > 0 else 0
                                                    if (g2 > 0 and lhs2 <= rhs2) or (g2 == 0 and cap2 == 0):
                                                        break
                                                    n2 += 1
                                            if (u - r) * (n1 - k1) + (r - f) * (n2 - k2) > (u - f) * m_max * (r - f):
                                                killed = True
                                                break
                                        if killed:
                                            break
                                    if killed:
                                        break
                        if not killed:
                            a_ok = True
                            break
                    if a_ok:
                        break
                if a_ok:
                    possible = True
                    break
            if not possible:
                best_t = target
            else:
                break
        L8[j] = best_t

    # At k = 8, d = 6: |X_7(v)| >= 39 and |C_8(v)| = s + x0 <= 40 forces s = 39, x0 = 1,
    # contradicting x0 = 1 => n - s <= k - 1 = 7 < 49 - 39 = 10!
    assert L8[7] >= 39
    for s in range(L8[7], K_8 * (d_6 - 1)):
        x_max = K_8 * (d_6 - 1) - s
        assert x_max == 1 and (K_8 - 1) < K_8 * d_6 + 1 - s

    # Verify 5-fold critical-frontier rigidity for even k = 10..40 (d = (k + 4) // 2)
    frontier_checks = 0
    for k in range(10, 41, 2):
        d = (k + 4) // 2
        assert in_half_ball_window(k - 1, d)
        assert in_half_ball_window(k, d)
        s_min = (k - 2) * d + 2
        c_max_val = k * (d - 1)
        assert c_max_val - s_min == 2
        # Any (s, x0) with s >= s_min, s + x0 <= c_max_val, and (x0 >= 2 or k - 1 >= kd + 1 - s) forces s = s_min, x0 = 2
        valid_pairs = []
        for s in range(s_min, c_max_val):
            for x0 in range(1, c_max_val - s + 1):
                if x0 >= 2 or (k - 1) >= k * d + 1 - s:
                    valid_pairs.append((s, x0))
        assert valid_pairs == [(s_min, 2)]
        # (G7) at j = k - 1 forces l_{k-1}*(l_{k-1}-1) <= d^2 - 4d + 2 => l_{k-1} <= d - 2
        for l_km1 in range(d - 1, 2 * d):
            assert not g7_reset_allows(k - 1, d, s_min, l_km1)
        # (G7) at j = k with x_k = s_min + alpha + 2 forces alpha in {d - 1, d}
        valid_alphas = [al for al in range(0, d + 1) if g7_reset_allows(k, d, s_min + al + 2, al + 2)]
        assert valid_alphas == [d - 1, d]
        frontier_checks += 1

    # 1D. Theorem 2.3: Line Multigraph Weighted OAI(k), Reverse OAI(k), Shell Identity, & Surjective Line-Quotient ¬SSG(k)
    line_oai_checks = 0
    line_ssg_host_checks = 0
    for k in range(2, 9):
        # Build irregular QFree(k) multigraph F:
        # Two cycles of lengths k+1 and k+2 sharing vertex 0, plus parallel arc 0->1, source -> 0, and 2 -> sink!
        c1_len = k + 1
        c2_len = k + 2
        # vertices: 0 .. k (cycle 1), k+1 .. 2k+1 (extra k+1 vertices of cycle 2), 2k+2 (source), 2k+3 (sink)
        f_arcs = []
        for i in range(c1_len):
            f_arcs.append((i, (i + 1) % c1_len))
        f_arcs.append((0, 1))  # parallel arc!
        c2_verts = [0] + list(range(c1_len, c1_len + k + 1))
        for idx in range(c2_len):
            f_arcs.append((c2_verts[idx], c2_verts[(idx + 1) % c2_len]))
        src_v = c1_len + k + 1
        snk_v = c1_len + k + 2
        f_arcs.append((src_v, 0))
        f_arcs.append((2, snk_v))

        m_arcs = len(f_arcs)
        l_adj = [set() for _ in range(m_arcs)]
        for e1, (_, h1) in enumerate(f_arcs):
            for e2, (t2, _) in enumerate(f_arcs):
                if h1 == t2:
                    l_adj[e1].add(e2)

        assert check_oriented_and_qfree(l_adj, k)
        balls = cumulative_out_balls(l_adj, k + 1)
        in_l = [set() for _ in range(m_arcs)]
        for e1 in range(m_arcs):
            for e2 in l_adj[e1]:
                in_l[e2].add(e1)
        rev_balls = cumulative_out_balls(in_l, k)

        # Also check exact shell-margin identity of Theorem 2.2(i) at every vertex of l_adj!
        for v in range(m_arcs):
            ov = l_adj[v]
            ck_prev = set()
            acc_sum = 0
            for j in range(1, k):
                xj_set = balls[v][j]
                cj_next = set()
                for u in xj_set:
                    cj_next |= l_adj[u]
                alpha_j = len(ov - ck_prev)
                z_j = len(cj_next) - len(xj_set)
                acc_sum += alpha_j + z_j
                ck_prev = cj_next
            assert acc_sum == len(ck_prev)

        # Check weighted OAI(k) and reverse weighted OAI(k) for 4 distinct exact Fraction laws
        # including a law vanishing on the sink arc so the cyclic core is genuinely tested!
        for mode in range(4):
            raw = []
            for e_idx, (_, h_v) in enumerate(f_arcs):
                if mode == 0 and h_v == snk_v:
                    raw.append(0)
                elif mode == 1 and (h_v == snk_v or f_arcs[e_idx][0] == src_v):
                    raw.append(0)
                else:
                    raw.append(1 + ((e_idx * e_idx + (mode + 1) * e_idx + k) % 13))
            tot_w = sum(raw)
            w_vec = [Fraction(r, tot_w) for r in raw]
            # Weighted OAI(k): exists e with w_e > 0 and k * w(O(e)) <= w(B_k^+(e))
            ok_fwd = any(
                w_vec[e] > 0
                and k * sum(w_vec[f] for f in l_adj[e]) <= sum(w_vec[f] for f in balls[e][k])
                for e in range(m_arcs)
            )
            # Reverse weighted OAI(k): exists e with w_e > 0 and k * w(I(e)) <= w(B_k^-(e))
            ok_rev = any(
                w_vec[e] > 0
                and k * sum(w_vec[f] for f in in_l[e]) <= sum(w_vec[f] for f in rev_balls[e][k])
                for e in range(m_arcs)
            )
            assert ok_fwd and ok_rev
            line_oai_checks += 1

        # Build sinkless QFree(k) line quotient Q = L(F_core) (without source/sink/parallel so simple oriented Q)
        core_arcs = [arc for idx, arc in enumerate(f_arcs) if idx != c1_len and arc[0] != src_v and arc[1] != snk_v]
        mq = len(core_arcs)
        q_adj = [set() for _ in range(mq)]
        for e1, (_, h1) in enumerate(core_arcs):
            for e2, (t2, _) in enumerate(core_arcs):
                if h1 == t2:
                    q_adj[e1].add(e2)
        assert check_oriented_and_qfree(q_adj, k)

        # Build uneven cell sizes s_i in {k+1, k+2}, internal directed s_i-cycles (positive indegrees, QFree(k)),
        # and sparse NON-MODULE target-surjective cross-interfaces!
        cell_sizes = [k + 1 + (i % 2) for i in range(mq)]
        offsets = [0]
        for sz in cell_sizes:
            offsets.append(offsets[-1] + sz)
        n_host = offsets[-1]
        host_adj = [set() for _ in range(n_host)]
        for cell_i, sz in enumerate(cell_sizes):
            base = offsets[cell_i]
            for r in range(sz):
                host_adj[base + r].add(base + ((r + 1) % sz))
            for cell_j in q_adj[cell_i]:
                base_j = offsets[cell_j]
                sz_j = cell_sizes[cell_j]
                # Sparse target-surjective join (not a module!): each target r_j gets predecessor (r_j + cell_i) % sz
                for r_j in range(sz_j):
                    host_adj[base + ((r_j + cell_i) % sz)].add(base_j + r_j)

        assert check_oriented_and_qfree(host_adj, k)
        # Verify positive indegrees everywhere on host_adj
        in_counts = [0] * n_host
        for u in range(n_host):
            for v in host_adj[u]:
                in_counts[v] += 1
        assert all(c >= 1 for c in in_counts)

        # Verify ¬StrictSubsetGrowthK(k) via some single cell U_{i}: margin M_k(V_i) >= 0!
        host_balls = cumulative_out_balls(host_adj, k)
        found_nonneg_margin = False
        for cell_i, sz in enumerate(cell_sizes):
            vi = set(range(offsets[cell_i], offsets[cell_i] + sz))
            assert 0 < len(vi) < n_host
            n_vi = set()
            for u in vi:
                n_vi |= host_adj[u]
            ck_vi = set()
            for u in vi:
                # C_k(vi) = U_{t=2}^k N^t(vi) = U_{x in N(vi)} B_{k-1}^+(x)
                pass
            for x in n_vi:
                ck_vi |= host_balls[x][k - 1]
            margin = (k - 1) * len(vi) + len(ck_vi) - k * len(n_vi)
            if margin >= 0:
                found_nonneg_margin = True
                break
        assert found_nonneg_margin
        line_ssg_host_checks += 1

    return {
        "d67_boxes": d67_boxes_checked,
        "super_half": super_half_checks,
        "ssg_k8_boxes": ssg_boxes_checked,
        "frontier_even_k": frontier_checks,
        "line_oai": line_oai_checks,
        "line_ssg_hosts": line_ssg_host_checks,
    }


# ============================================================================
# Suite 2: Gate 7 (FredholmBinomialHolds) & L09 Resolvent Accelerator
# ============================================================================

def build_H_nd(n, d):
    """Prime zero-diagonal Hamiltonian d-outregular digraph with d^-(0) = 1."""
    assert d >= 3 and n >= 2 * d + 2
    adj = [set() for _ in range(n)]
    for i in range(n - d):
        for s in range(1, d + 1):
            adj[i].add(i + s)
    for i in range(n - d, n - 1):
        for j in range(i + 1, n):
            adj[i].add(j)
        b = d - (n - 1 - i)
        for j in range(1, b + 1):
            adj[i].add(j)
    for j in range(0, d):
        adj[n - 1].add(j)
    return adj


def fredholm_taylor_b(q, j, a_frac):
    acc = Fraction(0, 1)
    for k in range(q):
        term = Fraction(math.comb(j, k), 1) * ((Fraction(1, 1) - k * a_frac) ** (j - 2))
        if k % 2 == 1:
            acc -= term
        else:
            acc += term
    return -(j * a_frac - 1) * acc


def poly_mul(p1, p2):
    out = [Fraction(0, 1) for _ in range(len(p1) + len(p2) - 1)]
    for i, a in enumerate(p1):
        if a == 0:
            continue
        for j, b in enumerate(p2):
            out[i + j] += a * b
    return out


def poly_add(p1, p2, scale2=Fraction(1, 1)):
    m = max(len(p1), len(p2))
    out = [Fraction(0, 1) for _ in range(m)]
    for i, a in enumerate(p1):
        out[i] += a
    for j, b in enumerate(p2):
        out[j] += scale2 * b
    return out


def verify_suite2_gate7_and_l09():
    # 2A. Exact Goodman-Schur cubic & quartic identities on deterministic rational soft kernels
    kernel_id_checks = 0
    for trial in range(12):
        n = 4 + (trial % 3)
        raw_x = [1 + ((i * 3 + trial) % 7) for i in range(n)]
        sx = sum(raw_x)
        x = [Fraction(v, sx) for v in raw_x]
        c_mat = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            c_mat[i][i] = Fraction((i + trial) % 6, 10)
            if c_mat[i][i] > Fraction(1, 2):
                c_mat[i][i] = Fraction(1, 2)
            for j in range(i + 1, n):
                num_u = (i * 5 + j * 3 + trial) % 8
                u = Fraction(num_u, 10)
                rem = 10 - num_u
                v = Fraction((i + j * 2 + trial) % (rem + 1), 10)
                c_mat[i][j] = u
                c_mat[j][i] = v

        g_mat = [[Fraction(1, 1) - c_mat[i][j] - c_mat[j][i] for j in range(n)] for i in range(n)]
        s_vec = [sum(c_mat[i][j] * x[j] for j in range(n)) for i in range(n)]
        t_vec = [sum(c_mat[j][i] * x[j] for j in range(n)) for i in range(n)]
        a_min = min(s_vec)

        t3 = sum(
            x[i] * x[j] * x[k] * c_mat[i][j] * c_mat[j][k] * c_mat[k][i]
            for i in range(n) for j in range(n) for k in range(n)
        )
        t4 = sum(
            x[i] * x[j] * x[k] * x[l] * c_mat[i][j] * c_mat[j][k] * c_mat[k][l] * c_mat[l][i]
            for i in range(n) for j in range(n) for k in range(n) for l in range(n)
        )
        s_out_star = sum(x[i] * s_vec[i] * s_vec[i] for i in range(n))
        s_out = sum(
            x[v] * x[w] * g_mat[v][w] * sum(x[z] * c_mat[z][v] * c_mat[z][w] for z in range(n))
            for v in range(n) for w in range(n)
        )
        p_gap = sum(
            x[i] * x[j] * x[k] * g_mat[j][k] * c_mat[k][i] * c_mat[i][j]
            for i in range(n) for j in range(n) for k in range(n)
        )

        # Verify exact Goodman-type identity (Theorem 3.1(i))
        rhs_id = sum(x[i] * s_vec[i] * t_vec[i] for i in range(n)) - rdiv(s_out_star - s_out, 2) - p_gap
        assert t3 == rhs_id

        # Verify universal bounds T_3 >= a(5a - 2)/2 and T_4 >= a^2(8a - 7a^2 - 2)
        if a_min > 0:
            assert t3 >= rdiv(a_min * (5 * a_min - 2), 2)
            assert t4 >= (a_min * a_min) * (8 * a_min - 7 * a_min * a_min - 2)
        kernel_id_checks += 1

    # 2B. Exact Bernstein polynomial certificate for all-q high-density Gate 7 closure (Theorem 3.1(iii))
    # (1) Self-contained Goodman T_3 + Schur T_4 polynomial on [11/25, 1/2] for q in {4, 5, 6, 7}:
    #     P_q^{self}(a) = (q*a - 1)^{q-4}/(q-4)! * ( ((q*a - 1)/(3*(q-3))) * (a*(5a-2)/2) + a^2*(8a - 7a^2 - 2)/4 ) - (q*a - 1)^{q-1}/q!
    #     Divide out positive factor (q*a - 1)^{q-4} / q!:
    #     Q_q^{self}(a) = q*(q-1)*(q-2) * (q*a - 1) * a*(5a - 2) / 6 + q*(q-1)*(q-2)*(q-3) * a^2*(8a - 7a^2 - 2) / 4 - (q*a - 1)^3
    # (2) Hodge T_3 ((3a-1)^2/2 on [21/50, 1/2] subset [(9-sqrt(33))/8, 1/2]) + Schur T_4 for q in {3, 4, 5, 6, 7}:
    #     First check (9 - sqrt(33))/8 < 21/50 using pure integer squaring:
    #     9 - 8*(21/50) = 9 - 84/25 = 141/25; (141/25)^2 = 19881/625 < 20625/625 = 33 -> sqrt(33) > 141/25 -> (9-sqrt(33))/8 < 21/50!
    assert 141 * 141 < 33 * 625

    bernstein_density_certs = 0
    p_a = [Fraction(0, 1), Fraction(1, 1)]  # a
    for q in range(4, 8):
        p_h = [Fraction(-1, 1), Fraction(q, 1)]  # q*a - 1
        p_t3_good = [Fraction(0, 1), Fraction(-1, 1), Fraction(5, 2)]  # a*(5a-2)/2
        p_t4_schur = [Fraction(0, 1), Fraction(0, 1), Fraction(-2, 1), Fraction(8, 1), Fraction(-7, 1)]  # a^2*(8a-7a^2-2)

        c3 = Fraction(q * (q - 1) * (q - 2), 3)
        c4 = Fraction(q * (q - 1) * (q - 2) * (q - 3), 4)
        term3 = poly_mul(p_h, p_t3_good)
        term3 = [c3 * v for v in term3]
        term4 = [c4 * v for v in p_t4_schur]
        h_cubed = poly_mul(poly_mul(p_h, p_h), p_h)
        q_self = poly_add(poly_add(term3, term4), h_cubed, scale2=Fraction(-1, 1))
        b_self = bernstein_coeffs_on_interval(q_self, Fraction(11, 25), Fraction(1, 2))
        assert all(v > 0 for v in b_self), f"Self-contained Bernstein failed at q={q}: {b_self}"
        bernstein_density_certs += 1

    for q in range(3, 8):
        p_h = [Fraction(-1, 1), Fraction(q, 1)]
        # (3a - 1)^2 / 2 = 1/2 - 3a + (9/2)a^2
        p_t3_hodge = [Fraction(1, 2), Fraction(-3, 1), Fraction(9, 2)]
        p_t4_schur = [Fraction(0, 1), Fraction(0, 1), Fraction(-2, 1), Fraction(8, 1), Fraction(-7, 1)]
        if q == 3:
            # 2*T_3 >= (3a-1)^2 is identical at q=3
            b_hodge = bernstein_coeffs_on_interval(p_t3_hodge, Fraction(21, 50), Fraction(1, 2))
            assert all(v > 0 for v in b_hodge)
        else:
            c3 = Fraction(q * (q - 1) * (q - 2), 3)
            c4 = Fraction(q * (q - 1) * (q - 2) * (q - 3), 4)
            term3 = [c3 * v for v in poly_mul(p_h, p_t3_hodge)]
            term4 = [c4 * v for v in p_t4_schur]
            h_cubed = poly_mul(poly_mul(p_h, p_h), p_h)
            q_comb = poly_add(poly_add(term3, term4), h_cubed, scale2=Fraction(-1, 1))
            b_comb = bernstein_coeffs_on_interval(q_comb, Fraction(21, 50), Fraction(1, 2))
            assert all(v > 0 for v in b_comb), f"Combined Hodge+Schur Bernstein failed at q={q}: {b_comb}"
        bernstein_density_certs += 1

    # 2C. Exact Prime Hamiltonian Indegree-1 Family H_{n, d} (Theorem 3.2) & Zero-Subdivision L09 (Theorem 3.3)
    hnd_checked = 0
    l09_zero_subdiv_checked = 0
    renewal_checked = 0

    for q in range(3, 8):
        for d in range(3, 6):
            n = q * d - 1
            adj = build_H_nd(n, d)
            assert check_oriented_and_qfree(adj, 2)
            assert all(len(adj[u]) == d for u in range(n))
            for u in range(n):
                assert ((u + 1) % n) in adj[u]
            in_degs = [sum(1 for u in range(n) if v in adj[u]) for v in range(n)]
            assert in_degs[0] == 1
            assert len(set(in_degs)) > 1  # in-irregular and nonnormal (d^+(0)=d != 1=d^-(0))
            assert is_strongly_connected(adj)
            assert is_prime_digraph(adj)

            # Adaptive cutoff D_*(a) = ceil(2/a) - 1: here a = d/n, 2/a = (2qd - 2)/d = 2q - ceil(2/d) => D_* = 2q - 1!
            a_frac = Fraction(d, n)
            assert Fraction(1, q) < a_frac <= Fraction(1, q - 1)
            d_star = (2 * n + d - 1) // d - 1
            assert d_star == 2 * q - 1

            # Verify sign law of b_j through 2q + 3
            for j_test in range(3, 2 * q + 4):
                bj_val = fredholm_taylor_b(q, j_test, a_frac)
                if j_test < q:
                    assert bj_val == 0
                elif j_test == q:
                    assert bj_val == (q * a_frac - 1) ** (q - 1)
                elif j_test <= d_star:
                    assert bj_val > 0
                else:
                    assert bj_val <= 0

            # Compute exact walk powers A^1 .. A^{D_*}
            mat = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
            traces = {}
            diag_0 = [Fraction(1, 1)]
            for step in range(1, d_star + 1):
                nxt = [[0] * n for _ in range(n)]
                for r in range(n):
                    row_r = mat[r]
                    for mid in range(n):
                        val = row_r[mid]
                        if val:
                            for c in adj[mid]:
                                nxt[r][c] += val
                mat = nxt
                diag_0.append(Fraction(mat[0][0], n ** step))
                if step >= 3:
                    traces[step] = sum(mat[i][i] for i in range(n))

            # Verify exact closed-form trace theorem (Theorem 3.2):
            for j in range(3, q):
                assert traces[j] == 0
            expected_tr_q = q * (math.comb(q + 1, 2) * d - math.comb(q + 1, 2) - 1)
            assert traces[q] == expected_tr_q

            # Verify Gate 7 integer inequality (FB-Int): n * r^{q-1} <= sum ... (here r = 1)
            lhs_fb = n
            rhs_fb = math.factorial(q - 1) * traces[q]
            assert rhs_fb > lhs_fb
            hnd_checked += 1

            # Verify rooted first-return renewal identity at vertex 0: sum_{s=1}^m f_{0,s} G_{m-s} = G_m
            f0 = [Fraction(0, 1) for _ in range(d_star + 1)]
            for m_step in range(1, d_star + 1):
                f0[m_step] = diag_0[m_step] - sum(f0[s] * diag_0[m_step - s] for s in range(1, m_step))
                assert f0[m_step] >= 0
            # Since H_{qd-1, d} is QFree(q - 1) and d^-(0) = 1 (0->...->n-1->0 span qd-2 > (q-1)d for d >= 3!),
            # vertex 0 participates in ZERO q-cycles as well, so f_{0, 1} = ... = f_{0, q} = 0!
            for s in range(1, q + 1):
                assert f0[s] == 0
            renewal_checked += 1

            # Verify ZERO-SUBDIVISION (single-interval [0, 1/a]!) Bernstein positivity for L09 (Theorem 3.3)
            poly_l09 = []
            for j in range(3, d_star + 1):
                tj = Fraction(traces[j], n ** j)
                bj = fredholm_taylor_b(q, j, a_frac)
                cj = Fraction((j - 1) * (j - 2), 1) * tj - rdiv(bj, math.factorial(j - 3))
                poly_l09.append(cj)
            b_certs = bernstein_coeffs_on_interval(poly_l09, Fraction(0, 1), rdiv(1, a_frac))
            assert all(v >= 0 for v in b_certs)
            assert b_certs[-1] > 0
            l09_zero_subdiv_checked += 1

    return {
        "kernel_identities": kernel_id_checks,
        "bernstein_density_certs": bernstein_density_certs,
        "hnd_models": hnd_checked,
        "l09_zero_subdiv": l09_zero_subdiv_checked,
        "renewal_checks": renewal_checked,
    }


# ============================================================================
# Suite 3: Gates 4 & 8 — Higher-Connectivity Non-VT Rings, Bundled Transport,
#          and Complete Integrality-Gap Classification
# ============================================================================

def build_R_kdm(k, d, m):
    """Twisted m-bridge non-VT doubly d-regular QFree(k) ring of exact connectivity kappa = m."""
    assert k >= 2 and d >= 5 and 1 <= m <= d - 2
    g = max(k + 1, d + 1, m + 3)
    ell = max(k + 1, g + 2)
    m_set = {0} if m == 1 else (set(range(m - 1)) | {m})

    def vid(c, i, t):
        return (c * ell + (i % ell)) * g + (t % g)

    n = 2 * ell * g
    adj = [set() for _ in range(n)]
    for c in (0, 1):
        for i in range(ell):
            for t in range(g):
                u = vid(c, i, t)
                adj[u].add(vid(c, i, t + 1))
                for s in range(d - 1):
                    if i == 0 and s == 0 and t in m_set:
                        adj[u].add(vid(1 - c, 1, t))
                    else:
                        adj[u].add(vid(c, i + 1, t + s))
    return adj, ell, g, m_set


def min_st_vertex_cut(adj, src, dst):
    n = len(adj)
    cap = {}
    nbrs = [[] for _ in range(2 * n)]

    def add_e(a, b, c):
        if (a, b) not in cap:
            cap[(a, b)] = 0
            cap[(b, a)] = 0
            nbrs[a].append(b)
            nbrs[b].append(a)
        cap[(a, b)] += c

    inf = n + 5
    for u in range(n):
        add_e(2 * u, 2 * u + 1, inf if u in (src, dst) else 1)
    for u in range(n):
        for v in adj[u]:
            if u == src and v == dst:
                return inf
            add_e(2 * u + 1, 2 * v, inf)

    flow = 0
    s_node, t_node = 2 * src + 1, 2 * dst
    while True:
        parent = [-1] * (2 * n)
        parent[s_node] = s_node
        q = deque([s_node])
        while q and parent[t_node] == -1:
            x = q.popleft()
            for y in nbrs[x]:
                if parent[y] == -1 and cap[(x, y)] > 0:
                    parent[y] = x
                    q.append(y)
        if parent[t_node] == -1:
            break
        cur = t_node
        while cur != s_node:
            p = parent[cur]
            cap[(p, cur)] -= 1
            cap[(cur, p)] += 1
            cur = p
        flow += 1
    return flow


def exact_vertex_connectivity_up_to(adj, cap_limit):
    """Exact global strong vertex connectivity if <= cap_limit - 1, else >= cap_limit."""
    n = len(adj)
    best = cap_limit
    # Any cut Z of size <= cap_limit - 1 misses at least one root r in {0, ..., cap_limit - 1}!
    for r in range(min(n, cap_limit)):
        for v in range(n):
            if v == r:
                continue
            c1 = min_st_vertex_cut(adj, r, v)
            if c1 < best:
                best = c1
            c2 = min_st_vertex_cut(adj, v, r)
            if c2 < best:
                best = c2
    return best


def pack_backward_k_walks_flow(adj, in_adj, k, root_v):
    """Construct maximum vertex-disjoint paths from V \\ (B_{k-1}^-(v) u {v}) to v,
    extracting their final k non-root vertices as disjoint edges of H_k^-(v)."""
    n = len(adj)
    # Compute B_{k-1}^-(v)
    b_km1 = set()
    cur = {root_v}
    for _step in range(k - 1):
        nxt = set()
        for u in cur:
            nxt |= in_adj[u]
        b_km1 |= nxt
        cur = nxt

    starts = set(range(n)) - (b_km1 | {root_v})
    if not starts:
        return []

    src_super = 2 * n
    dst_node = 2 * root_v
    total_nodes = 2 * n + 1
    cap = {}
    nbrs = [[] for _ in range(total_nodes)]

    def add_e(a, b, c):
        if (a, b) not in cap:
            cap[(a, b)] = 0
            cap[(b, a)] = 0
            nbrs[a].append(b)
            nbrs[b].append(a)
        cap[(a, b)] += c

    inf = n + 5
    for u in range(n):
        if u == root_v:
            continue
        add_e(2 * u, 2 * u + 1, 1)
        if u in starts:
            add_e(src_super, 2 * u, 1)
        for w in adj[u]:
            add_e(2 * u + 1, 2 * w, inf)

    while True:
        parent = [-1] * total_nodes
        parent[src_super] = src_super
        q = deque([src_super])
        while q and parent[dst_node] == -1:
            x = q.popleft()
            for y in nbrs[x]:
                if parent[y] == -1 and cap[(x, y)] > 0:
                    parent[y] = x
                    q.append(y)
        if parent[dst_node] == -1:
            break
        cur_n = dst_node
        while cur_n != src_super:
            p = parent[cur_n]
            cap[(p, cur_n)] -= 1
            cap[(cur_n, p)] += 1
            cur_n = p

    # Extract simple vertex-disjoint paths to root_v from positive arc flows
    flow_next = {}
    for u in range(n):
        if u == root_v:
            continue
        for w in adj[u]:
            if cap.get((2 * w, 2 * u + 1), 0) > 0:
                flow_next[u] = w

    walks = []
    for u in sorted(starts):
        if cap.get((2 * u, src_super), 0) > 0:
            path = [u]
            cur_v = u
            while cur_v != root_v:
                cur_v = flow_next[cur_v]
                path.append(cur_v)
            # path ends with [..., x_k, ..., x_1, root_v], length >= k + 1
            assert len(path) >= k + 1 and path[-1] == root_v
            # backward walk vertices [x_1, x_2, ..., x_k]
            bwalk = [path[-2 - t] for t in range(k)]
            walks.append(bwalk)
    return walks


def realize_bipartite_degrees(row_deg, col_deg):
    m, n = len(row_deg), len(col_deg)
    assert sum(row_deg) == sum(col_deg)
    mat = [[0] * n for _ in range(m)]
    rem_c = list(col_deg)
    for i in range(m):
        r = row_deg[i]
        cols = sorted(range(n), key=lambda j: (-rem_c[j], j))
        for j in cols[:r]:
            assert rem_c[j] > 0
            mat[i][j] = 1
            rem_c[j] -= 1
    assert all(x == 0 for x in rem_c)
    return mat


def verify_suite3_gates4_and_8():
    # 3A. Theorem 4.1: Higher-connectivity (1 <= kappa = m <= d - 2) non-VT doubly d-regular QFree(k) rings
    rkdm_models = 0
    rkdm_root_packings = 0
    for (k, d, m) in [(2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 6, 3), (3, 5, 2), (3, 6, 3), (4, 5, 2)]:
        adj, ell, g, m_set = build_R_kdm(k, d, m)
        n = len(adj)
        assert check_oriented_and_qfree(adj, k)
        in_adj = [set() for _ in range(n)]
        for u in range(n):
            assert len(adj[u]) == d
            for v in adj[u]:
                in_adj[v].add(u)
        assert all(len(in_adj[v]) == d for v in range(n))

        # Exact global strong vertex connectivity == m
        kap = exact_vertex_connectivity_up_to(adj, m + 1)
        assert kap == m

        # Non-vertex-transitivity via induced arc counts on out-neighborhoods
        out_e_set = {sum(1 for x in adj[u] for y in adj[u] if y in adj[x]) for u in range(n)}
        assert len(out_e_set) >= 2

        # Verify nu(H_k^-(v)) = tau*(H_k^-(v)) = d at ALL roots v of representative layers (and every switched layer!)
        tested_roots = list(range(0, min(n, 3 * g))) + [ell * g + t for t in range(min(n // 2, 2 * g))]
        for rv in set(tested_roots):
            walks = pack_backward_k_walks_flow(adj, in_adj, k, rv)
            assert len(walks) == d
            used = set()
            for bw in walks:
                assert len(bw) == k
                assert rv in adj[bw[0]]
                for t in range(k - 1):
                    assert bw[t] in adj[bw[t + 1]]
                for z in bw:
                    assert z != rv and z not in used
                    used.add(z)
            rkdm_root_packings += 1
        rkdm_models += 1

    # 3B. Theorem 4.2: Window-bundled bijection-free incomplete interfaces with dense multi-chord interiors
    # Separating simultaneously from #101 Thms 2.1, 3.1, 3.2 and StrongConnThreshold (kappa >= d - 2)!
    bundled_models = 0
    for k in (2, 3, 4):
        h_width = 2
        a_int = 3
        # Make cell size s_cell = 2 * p_lane >= max(k * a_int + 1, 2 * (a_int + 2) + 4) so s_cell >= 2*d!
        d_tot = a_int + 1  # each vertex gets a_int = 3 internal arcs + 1 bundled intercell arc => d = 4!
        # Wait: let's give each vertex 2 bundled intercell arcs (one in each of two lanes? No: if each lane sends only
        # along its own jump +1 or +2 with outdeg 2 into the matching lane of size p_lane >= 3, then NO interface E(V_i, V_{i+b})
        # has edges on the other lane, so max matching in E(V_i, V_{i+b}) is p_lane = s_cell / 2 < s_cell: NO BIJECTION, NOT COMPLETE!)
        # Even better: d_ext = 2 -> d = a_int + 2 = 5! Let p_lane = max(6, (k * a_int + 2) // 2), s_cell = 2 * p_lane >= 12 > 2*d = 10!
        p_lane = max(6, (k * a_int + 3) // 2)
        s_cell = 2 * p_lane
        d_deg = a_int + 2  # 5
        l_cells = k * h_width + 2  # > k * h_width
        n_b = l_cells * s_cell
        b_adj = [set() for _ in range(n_b)]

        def b_vid(cell_i, r):
            return ((cell_i % l_cells) * s_cell) + (r % s_cell)

        for ci in range(l_cells):
            for r in range(s_cell):
                u = b_vid(ci, r)
                # Internal C_{s_cell}^{1..a_int}, EXCEPT in cell 0 break VT by shifting one chord?
                # Wait: keep doubly regular! In cell 0, swap (0->1, 2->4) if valid, or twist intercell shift by ci!
                for step in range(1, a_int + 1):
                    b_adj[u].add(b_vid(ci, r + step))
                # Bundled lane transport:
                # If r < p_lane (Lane 1): sends 2 arcs ONLY to Lane 1 of cell ci + 1 (ZERO arcs to ci + 2!)
                # If r >= p_lane (Lane 2): sends 2 arcs ONLY to Lane 2 of cell ci + 2 (ZERO arcs to ci + 1!)
                # Add cell-dependent permutation twist on cell 0 so graph is strictly non-VT!
                twist = 1 if ci == 0 else 0
                if r < p_lane:
                    b_adj[u].add(b_vid(ci + 1, (r + twist) % p_lane))
                    b_adj[u].add(b_vid(ci + 1, (r + 1 + twist) % p_lane))
                else:
                    r2 = r - p_lane
                    # At ci == 0, swap shifts on r2 in {0, 1} vs others to break VT!
                    if ci == 0:
                        # shifts {0, 2} at r2=0, {1, 2} at r2=1? Check column sums in Lane 2 of cell 2:
                        # Standard is t -> {t, t+1}: in-deg 2 everywhere.
                        # Replace (0->1, 1->2) by (0->2, 1->1): at 0: {0, 2}; at 1: {1, 1} collision!
                        # Instead 2-switch (0->0, 1->2) -> (0->2, 1->0)? 1->2 wasn't present (1->{1,2} WAS present! 2->{2,3}):
                        # Switch (0->1, 1->2) with... wait: 0->{0,1}, 1->{1,2}, 2->{2,3}:
                        # Switch 0->1 and 2->3 to 0->3 and 2->1! Check distinctness:
                        # new 0: {0, 3}; new 1: {1, 2}; new 2: {2, 1}; new 3: {3, 4} -> ALL DISTINCT, INDEGREES UNCHANGED!!
                        if r2 == 0:
                            targets = (0, 3)
                        elif r2 == 2:
                            targets = (2, 1)
                        else:
                            targets = (r2, (r2 + 1) % p_lane)
                    else:
                        targets = (r2, (r2 + 1) % p_lane)
                    for tg in targets:
                        b_adj[u].add(b_vid(ci + 2, p_lane + tg))

        assert check_oriented_and_qfree(b_adj, k)
        b_in = [set() for _ in range(n_b)]
        for u in range(n_b):
            assert len(b_adj[u]) == d_deg
            for v in b_adj[u]:
                b_in[v].add(u)
        assert all(len(b_in[v]) == d_deg for v in range(n_b))
        assert is_strongly_connected(b_adj)

        # Verify non-VT via out-neighborhood induced arc counts
        b_out_e = {sum(1 for x in b_adj[u] for y in b_adj[u] if y in b_adj[x]) for u in range(n_b)}
        assert len(b_out_e) >= 2

        # Verify separation from #101 Thm 3.1 (NO intercell interface has a bijection: half of vertices have 0 cross-arcs!)
        # and #101 Thm 3.2 (NO intercell interface is complete!)
        for ci in range(l_cells):
            for step_b in (1, 2):
                cj = (ci + step_b) % l_cells
                active_tails = sum(
                    1 for r in range(s_cell)
                    if any((v // s_cell) == cj for v in b_adj[b_vid(ci, r)])
                )
                assert active_tails == p_lane < s_cell

        # Verify separation from #101 Thm 2.1: at v = b_vid(0, s_cell - 1) (when k >= 3, B_{k-1}^-(v) contains whole previous cells
        # of size c = s_cell >= 12 > 2*d_deg = 10, where g + (c-g)(c-g+5)/2 >= d*c - d*(d-1), violating #101 (5)!)
        if k >= 3:
            c_sz = s_cell
            g_cell = (s_cell + a_int - 1) // a_int
            lhs_101 = g_cell + (c_sz - g_cell) * (c_sz - g_cell + 5) // 2
            rhs_101 = d_deg * c_sz - d_deg * (d_deg - 1)
            assert lhs_101 >= rhs_101

        # Verify exact integral packing nu(H_k^-(v)) = tau*(H_k^-(v)) = d_deg across cell 0 and cell 1 roots!
        for r_idx in range(s_cell):
            for c_test in (0, 1):
                rv = b_vid(c_test, r_idx)
                walks = pack_backward_k_walks_flow(b_adj, b_in, k, rv)
                assert len(walks) == d_deg
        bundled_models += 1

    # 3C. Theorem 4.3(i): Universal Zero-Gap Equivalence & 1/2-Spectral Gap at k = 2
    k2_gap_audits = 0
    for d_in in (3, 4, 5):
        # Build oriented neighborhoods with Hall deficit delta_hall in {0, 1, 2}
        for deficit in (0, 1, 2):
            if deficit >= d_in:
                continue
            # v = 0, I(v) = {1 .. d_in}; subset A = {1 .. d_in} has |N^-(A) \ I(v)| = d_in - deficit
            # If deficit > 0, form a transitive tournament on I(v) + outside pool of size d_in - deficit + extra vertices for non-A?
            # Specifically let A = {1 .. s_a} with s_a = deficit + 2 (if deficit + 2 <= d_in else d_in), outside Y_A of size s_a - deficit!
            s_a = min(d_in, deficit + 2)
            y_a_sz = s_a - deficit
            # Total vertices: 0 (root), 1..d_in (I(v)), d_in+1 .. d_in + y_a_sz (Y_A), plus d_in*(d_in) fresh private predecessors for S \ A
            y_start = d_in + 1
            priv_start = y_start + y_a_sz
            n_loc = priv_start + (d_in - s_a) * d_in
            loc_in = [set() for _ in range(n_loc)]
            loc_in[0] = set(range(1, d_in + 1))
            # Transitive arcs inside A: j -> i for 1 <= i < j <= s_a, plus all of Y_A -> i
            for i in range(1, s_a + 1):
                for j in range(i + 1, s_a + 1):
                    loc_in[i].add(j)
                for y in range(y_start, y_start + y_a_sz):
                    loc_in[i].add(y)
            # Private predecessors for i in s_a + 1 .. d_in
            cur_p = priv_start
            for i in range(s_a + 1, d_in + 1):
                for _ in range(d_in):
                    loc_in[i].add(cur_p)
                    cur_p += 1

            # Build H_2^-(0) edges {x_1, x_2}
            h2_edges = set()
            for x1 in loc_in[0]:
                for x2 in loc_in[x1]:
                    assert x2 != 0 and x2 != x1
                    h2_edges.add((min(x1, x2), max(x1, x2)))

            if deficit == 0:
                # Hall holds: verify matching of size d_in with second vertices outside I(0)!
                used_y = set()
                matched = 0
                for idx, x1 in enumerate(range(1, d_in + 1)):
                    outs = sorted(loc_in[x1] - loc_in[0] - used_y)
                    assert outs
                    used_y.add(outs[0])
                    matched += 1
                assert matched == d_in
            else:
                # Construct explicit half-integral transversal w_A of Theorem 4.3(i):
                a_set = set(range(1, s_a + 1))
                ny_a = set()
                for x1 in a_set:
                    ny_a |= (loc_in[x1] - loc_in[0])
                assert len(ny_a) == s_a - deficit
                w_cov = {}
                for u in range(1, n_loc):
                    if u in a_set or u in ny_a:
                        w_cov[u] = Fraction(1, 2)
                    elif u in loc_in[0]:
                        w_cov[u] = Fraction(1, 1)
                    else:
                        w_cov[u] = Fraction(0, 1)
                for (u, v_e) in h2_edges:
                    assert w_cov[u] + w_cov[v_e] >= Fraction(1, 1)
                tot_w = sum(w_cov.values())
                assert tot_w == Fraction(d_in, 1) - Fraction(deficit, 2)
                assert tot_w <= Fraction(d_in, 1) - Fraction(1, 2)
            k2_gap_audits += 1

    # 3D. Theorem 4.3(ii): All-k (k >= 3) Doubly d-Regular QFree(k) Splice[SharedHub(k)]
    # Certifying nu(hub) = d - 1 < tau*(hub) = d - 1/2 < d AND nu(spoke) = tau*(spoke) = d in pure Fraction arithmetic!
    splice_gap_models = 0
    for k in (3, 4, 5):
        h_hubs, d0 = 2, 3
        g_sp = k + 1
        l_sub = k
        bsz = h_hubs + g_sp
        m_core = l_sub * bsz  # d = m_core

        a_core = [[0] * m_core for _ in range(m_core)]

        def hub_id(r, i):
            return ((r % l_sub) * bsz) + i

        def spk_id(r, j):
            return ((r % l_sub) * bsz) + h_hubs + (j % g_sp)

        for r in range(l_sub):
            for i in range(h_hubs):
                for j in range(d0):
                    a_core[spk_id(r, j)][hub_id(r, i)] = 1
            for j in range(g_sp):
                a_core[spk_id(r, j - 1)][spk_id(r, j)] = 1
                for i in range(h_hubs):
                    a_core[hub_id(r + 1, i)][spk_id(r, j)] = 1

        d_reg = m_core
        s_cut = d_reg - d0
        b_core = [[a_core[v][u] for v in range(m_core)] for u in range(m_core)]
        out_a = [sum(a_core[i]) for i in range(m_core)]
        in_b = [sum(b_core[u][v] for u in range(m_core)) for v in range(m_core)]
        ab_join = realize_bipartite_degrees([d_reg - out_a[i] for i in range(m_core)], [d_reg - in_b[j] for j in range(m_core)])

        r_units = max(2, (k + 3) // 3)
        unit_sz = s_cut + 2 * m_core
        n_ring = r_units * unit_sz
        ring_adj = [set() for _ in range(n_ring)]

        def z_off(c):
            return (c % r_units) * unit_sz

        def a_off(c):
            return (c % r_units) * unit_sz + s_cut

        def b_off(c):
            return (c % r_units) * unit_sz + s_cut + m_core

        for c in range(r_units):
            zo, ao, bo = z_off(c), a_off(c), b_off(c)
            z_nxt = z_off(c + 1)
            # Z_c => A_c complete join
            for z in range(s_cut):
                for a_v in range(m_core):
                    ring_adj[zo + z].add(ao + a_v)
            # A_c internal + A_c -> B_c
            for u in range(m_core):
                for v in range(m_core):
                    if a_core[u][v]:
                        ring_adj[ao + u].add(ao + v)
                    if ab_join[u][v]:
                        ring_adj[ao + u].add(bo + v)
            # B_c internal + B_c => Z_{c+1} complete join
            for u in range(m_core):
                for v in range(m_core):
                    if b_core[u][v]:
                        ring_adj[bo + u].add(bo + v)
                for z in range(s_cut):
                    ring_adj[bo + u].add(z_nxt + z)

        assert check_oriented_and_qfree(ring_adj, k)
        ring_in = [set() for _ in range(n_ring)]
        for u in range(n_ring):
            assert len(ring_adj[u]) == d_reg
            for v in ring_adj[u]:
                ring_in[v].add(u)
        assert all(len(ring_in[v]) == d_reg for v in range(n_ring))
        assert is_strongly_connected(ring_adj)

        # (1) Hub root u_hub = a_off(0) + hub_id(0, 0):
        #     Certify exact tau* = d_reg - 1/2 via primal half-integral transversal w AND dual half-integral packing!
        u_hub = a_off(0) + hub_id(0, 0)
        ao0, zo0 = a_off(0), z_off(0)

        w_trans = {}
        for z in range(s_cut):
            w_trans[zo0 + z] = Fraction(1, 1)
        for j in range(3):
            w_trans[ao0 + spk_id(0, j)] = Fraction(1, 2)
        for i in range(2):
            w_trans[ao0 + hub_id(1, i)] = Fraction(1, 2)
        assert sum(w_trans.values()) == Fraction(d_reg, 1) - Fraction(1, 2)

        # Enumerate ALL backward k-walks in A_0 from u_hub (walks hitting Z_0 already hit weight 1 at step 1!)
        def check_all_internal_walks(cur_v, depth, acc_w):
            if depth == k:
                assert acc_w >= Fraction(1, 1)
                return 1
            cnt = 0
            for prv in ring_in[cur_v]:
                if zo0 <= prv < zo0 + s_cut:
                    assert acc_w + w_trans.get(prv, Fraction(0, 1)) >= Fraction(1, 1)
                    cnt += 1
                else:
                    cnt += check_all_internal_walks(prv, depth + 1, acc_w + w_trans.get(prv, Fraction(0, 1)))
            return cnt

        checked_walks = check_all_internal_walks(u_hub, 0, Fraction(0, 1))
        assert checked_walks > 0

        # Extract s_cut external disjoint backward k-walks through Z_0 (avoiding A_0 completely!)
        # Build restricted external packing plus 5 half-weight internal walks
        hub_pack = pack_backward_k_walks_flow(ring_adj, ring_in, k, u_hub)
        assert len(hub_pack) == d_reg - 1  # exact integral packing nu(u_hub) = d - 1!
        # Also verify combinatorially that NO 3 disjoint internal backward k-walks exist inside A_0 at hub_id(0, 0):
        # Construct restricted graph on A_0 + u_hub only and run max-flow!
        a0_adj = [set() for _ in range(m_core)]
        a0_in = [set() for _ in range(m_core)]
        for u in range(m_core):
            for v in range(m_core):
                if a_core[u][v]:
                    a0_adj[u].add(v)
                    a0_in[v].add(u)
        int_hub_walks = pack_backward_k_walks_flow(a0_adj, a0_in, k, hub_id(0, 0))
        assert len(int_hub_walks) == 2  # at most s_cut external + 2 internal => nu(u_hub) <= s_cut + 2 = d - 1!

        # Exhibit dual fractional packing of exact weight d_reg - 1/2:
        # s_cut external disjoint walks from Z_0 <- B_{R-1} <- A_{R-1} ... (since s_cut < m_core, pair Z_0[z] with B_{R-1}[z], A_{R-1}[z], ...)
        # Wait: let's build s_cut explicit external disjoint backward k-walks starting at Z_0[0..s_cut-1]!
        # Since B_{c} => Z_{c+1} is complete, Z_{c} => A_{c} is complete, and every vertex in B_c / A_c has indegree d_reg >= s_cut:
        #even simpler: run flow on ring_adj with A_0 \ {u_hub} deleted so ALL paths use Z_0 and stay outside A_0!
        ext_only_adj = [set(ring_adj[u]) for u in range(n_ring)]
        for u in range(m_core):
            v_idx = ao0 + u
            if v_idx != u_hub:
                ext_only_adj[v_idx].clear()
                for prv in ring_in[v_idx]:
                    ext_only_adj[prv].discard(v_idx)
        ext_only_in = [set() for _ in range(n_ring)]
        for u in range(n_ring):
            for v in ext_only_adj[u]:
                ext_only_in[v].add(u)
        ext_walks = pack_backward_k_walks_flow(ext_only_adj, ext_only_in, k, u_hub)
        assert len(ext_walks) == s_cut

        w1 = [ao0 + spk_id(0, 1 - t) for t in range(k)]
        qa = [ao0 + spk_id(1, -t) for t in range(k - 2)]
        if k == 3:
            qb = [ao0 + spk_id(1, 1)]
        else:
            qb = [ao0 + spk_id(1, 1), ao0 + hub_id(2, 0)] + [ao0 + spk_id(2, -t) for t in range(k - 4)]
        w2 = [ao0 + spk_id(0, 0), ao0 + hub_id(1, 0)] + qa
        w3 = [ao0 + spk_id(0, 2), ao0 + hub_id(1, 0)] + qa
        w4 = [ao0 + spk_id(0, 1), ao0 + hub_id(1, 1)] + qb
        w5 = [ao0 + spk_id(0, 2), ao0 + hub_id(1, 1)] + qb

        frac_loads = {}
        dual_weight = Fraction(0, 1)
        for ew in ext_walks:
            dual_weight += Fraction(1, 1)
            for z in ew:
                assert not (ao0 <= z < ao0 + m_core)
                frac_loads[z] = frac_loads.get(z, Fraction(0, 1)) + Fraction(1, 1)
        for iw in (w1, w2, w3, w4, w5):
            assert len(iw) == k and len(set(iw)) == k
            assert u_hub in ring_adj[iw[0]]
            for t in range(k - 1):
                assert iw[t] in ring_adj[iw[t + 1]]
            dual_weight += Fraction(1, 2)
            for z in iw:
                frac_loads[z] = frac_loads.get(z, Fraction(0, 1)) + Fraction(1, 2)
        assert max(frac_loads.values()) <= Fraction(1, 1)
        assert dual_weight == Fraction(d_reg, 1) - Fraction(1, 2)

        # (2) Spoke root v_spoke = a_off(0) + spk_id(0, 0): verify exact integral packing nu = tau* = d_reg!
        v_spoke = ao0 + spk_id(0, 0)
        spoke_walks = pack_backward_k_walks_flow(ring_adj, ring_in, k, v_spoke)
        assert len(spoke_walks) == d_reg
        splice_gap_models += 1

    return {
        "rkdm_models": rkdm_models,
        "rkdm_root_packings": rkdm_root_packings,
        "bundled_models": bundled_models,
        "k2_gap_audits": k2_gap_audits,
        "splice_gap_models": splice_gap_models,
    }


def main():
    ast_nodes = audit_self_source()
    s1 = verify_suite1_gate6_and_ball_growth()
    s2 = verify_suite2_gate7_and_l09()
    s3 = verify_suite3_gates4_and_8()

    # Re-check directory cleanliness at exit
    here_dir = Path(__file__).resolve().parent
    assert not here_dir.joinpath("__pycache__").exists()
    assert not list(here_dir.glob("*.pyc"))

    print("CARBON #6 EXACT ARITHMETIC VERIFIER — ALL CHECKS PASSED")
    print(f"  Suite 0 (Self-AST & Purity) : {ast_nodes} AST nodes audited, 0 floats, 0 raw '/', 0 __pycache__")
    print(
        f"  Suite 1 (Gate 6 & #107 Ball): d67_boxes={s1['d67_boxes']}, super_half={s1['super_half']}, "
        f"ssg_k8_boxes={s1['ssg_k8_boxes']}, frontier_even_k={s1['frontier_even_k']}, "
        f"line_oai={s1['line_oai']}, line_ssg_hosts={s1['line_ssg_hosts']}"
    )
    print(
        f"  Suite 2 (Gate 7 & L09)      : kernel_ids={s2['kernel_identities']}, "
        f"density_bernstein_certs={s2['bernstein_density_certs']}, hnd_models={s2['hnd_models']}, "
        f"l09_zero_subdiv={s2['l09_zero_subdiv']}, renewal_checks={s2['renewal_checks']}"
    )
    print(
        f"  Suite 3 (Gates 4 & 8)       : rkdm_models={s3['rkdm_models']} ({s3['rkdm_root_packings']} root packings), "
        f"bundled_models={s3['bundled_models']}, k2_gap_audits={s3['k2_gap_audits']}, "
        f"splice_gap_models={s3['splice_gap_models']}"
    )


if __name__ == "__main__":
    sys.exit(main())
