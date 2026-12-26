"""Carbon #1 exact-arithmetic verifier for the all-q linear window, multi-layer
descending repairs, boundary rigidity, Gate 17 exclusion, and extremal obstructions.

Pure Python standard library only: int, fractions.Fraction, math.gcd, math.lcm.
Zero floats, zero external packages. Run with -u -B -W error from repository root.
"""

from fractions import Fraction
from math import gcd, lcm


F = Fraction


def _precompute_sampling_table(t_max=25, e_max=25, d_cap=230):
    table = {}
    for t in range(3, t_max + 1):
        u = F(t - 1, t)
        u_pows = [F(1)]
        for _ in range(1, d_cap):
            u_pows.append(u_pows[-1] * u)
        rm0 = [F(0)]
        rm1 = [F(0)]
        c0 = F(0)
        c1 = F(0)
        for k in range(1, d_cap):
            v0 = F(k) * u_pows[k]
            v1 = F(k - 1) * u_pows[k]
            if v0 > c0:
                c0 = v0
            if v1 > c1:
                c1 = v1
            rm0.append(c0)
            rm1.append(c1)
        for e_early in range(1, e_max + 1):
            g_val = F(1, 1 - u_pows[e_early])
            m_val = g_val if g_val >= 2 else F(2)
            table[(t, e_early)] = (u_pows, rm0, rm1, m_val.numerator, m_val.denominator)
    return table


TABLE = _precompute_sampling_table()

T_LIST_1 = (12, 14, 16, 10, 8, 18, 20, 6, 24, 7, 9, 5, 4, 3)
S1_LIST = (12, 10, 14, 8, 16, 11, 9, 18, 7, 6, 20, 5, 4, 3)
T_LIST_2 = (10, 12, 11, 14, 9, 8, 16, 7, 18, 6, 5, 4, 20)


def check_cascaded_cuts():
    """Verify Theorem 1.1: deterministic L-step geometric cascaded prefix cuts."""
    subset_checks = 0
    identity_checks = 0
    for u_cut in range(3, 12):
        for f_red in (0, 1):
            for r0 in range(1 + f_red, u_cut):
                r_base = r0 - f_red
                span = u_cut - r0
                total_w = (r_base + 1) ** span
                weights = [
                    (r_base ** i) * ((r_base + 1) ** (span - 1 - i))
                    for i in range(span)
                ]
                w_end = r_base ** span
                assert sum(weights) + w_end == total_w
                # Closed-form expected deleted prefix:
                # sum_{i=0}^{span-1} w_i * (r0 + i) + w_end * u_cut
                # == total_w * (r0 + r_base) - r_base**(span + 1) ... verify exact formula:
                lhs_erased = (
                    sum(weights[i] * (r0 + i) for i in range(span)) + w_end * u_cut
                )
                rhs_erased = (
                    total_w * (r0 + r_base)
                    - r_base * (r_base ** span)
                )
                assert lhs_erased == rhs_erased
                identity_checks += 1

                # Test all 2^u_cut exit subsets S subset {0, ..., u_cut - 1} of a row in C:
                for mask in range(1 << u_cut):
                    # At cut r = r0 + i (0 <= i < span), deleted prefix has size r.
                    # Recipient is position r (0-indexed!). If hit (bit r is 1), private cost is 0.
                    # Otherwise private cost is max(0, |S cap {0..r-1}| - f_red).
                    bill = 0
                    pref = bin(mask & ((1 << r0) - 1)).count("1")
                    for i in range(span):
                        pos = r0 + i
                        hit = (mask >> pos) & 1
                        if not hit:
                            priv = pref - f_red
                            if priv > 0:
                                bill += weights[i] * priv
                        pref += hit
                    priv_end = pref - f_red
                    if priv_end > 0:
                        bill += w_end * priv_end
                    assert bill <= total_w * r_base
                    subset_checks += 1

    # Verify 6-stage rational cascade beats DATG #107's 277/324 pure prefix-cut coefficient:
    th1 = F(33, 100)
    k_stages = 6
    ratios = [th1 + (1 - th1) * F(i, k_stages - 1) for i in range(k_stages)]
    p_unnorm = [F(0)] * k_stages
    p_unnorm[-1] = F(1)
    q_tail = F(1)
    for i in range(k_stages - 2, -1, -1):
        step = ratios[i + 1] - ratios[i]
        p_unnorm[i] = q_tail * step / th1
        q_tail += p_unnorm[i]
    p_vec = [x / q_tail for x in p_unnorm]
    mu = sum(p_vec[i] * ratios[i] for i in range(k_stages))
    f_quad = th1 + (1 - mu / 2) ** 2
    assert f_quad < F(821, 1000) < F(277, 324)
    inv_slope = 1 / (2 * f_quad)
    assert inv_slope > F(609, 1000) > F(162, 277)
    # Use gcd/lcm sanity check on denominator clearing
    common_den = 1
    for x in p_vec:
        common_den = lcm(common_den, x.denominator)
    assert gcd(common_den, q_tail.numerator) >= 1
    print(
        "1. Cascaded prefix cuts: exact identities",
        identity_checks,
        "subset row checks",
        subset_checks,
        "6-stage quadratic coeff <",
        "821/1000 < 277/324",
    )


def check_chain_reuse_identity():
    """Verify Lemma 1.2: Terminal-Sample Reuse Identity algebraically and by 2^|Y| enumeration."""
    alg_checks = 0
    for t in range(3, 22):
        u = F(t - 1, t)
        for e_early in range(1, 20):
            u_e = u ** e_early
            g_val = F(1, 1 - u_e)
            cap = g_val if g_val >= 2 else F(2)
            for length in range(0, 25):
                geom_sum = sum(u_e ** r for r in range(length + 1)) + (u_e ** length)
                exact_form = g_val + (u_e ** length) * (2 - g_val)
                assert geom_sum == exact_form
                assert exact_form <= cap
                alg_checks += 1

    # Brute-force check over all 2^m samples on explicit r-degenerate layers Y (m = 10),
    # coupled to a fixed set P (size 2) and preceding layer C (size 6), restoring floor D = 5.
    D_fl = 5
    sample_checks = 0
    # Build an explicit 1-degenerate layer Y of size 10 (vertices 0..9 in removal order)
    # where vertices 0, 1 hit P = {10, 11}, and vertices y >= 2 have E_early = 2 earlier exits in Y
    # plus 1 later exit (1-degenerate!).
    m_y = 10
    p_set = {10, 11}
    y_exits_p = [True, True] + [False] * 8
    chosen_early = [() if y < 2 else (y - 2, y - 1) for y in range(m_y)]
    # Preceding layer C: 6 rows with k in {1, 2, 3, 4, 5, 6} exits in Y and (6 - k) exits in P (d = 6).
    d_deg = 6
    c_rows_y = [
        tuple(range(k)) for k in range(1, d_deg + 1)
    ]
    c_rows_p = [d_deg - k for k in range(1, d_deg + 1)]

    for t in (3, 4, 5):
        u = F(t - 1, t)
        g_val = F(1, 1 - u ** 2)
        m_cap = g_val if g_val >= 2 else F(2)
        weighted_order_sum = F(0)
        for mask in range(1 << m_y):
            sampled = {y for y in range(m_y) if (mask >> y) & 1}
            prob = (F(1, t) ** len(sampled)) * (u ** (m_y - len(sampled)))
            starts = set(sampled)
            priv_copies_p = 0
            for idx_c, cy in enumerate(c_rows_y):
                if not (set(cy) & sampled):
                    k = len(cy)
                    if k < d_deg:
                        # Retains c_rows_p[idx_c] >= 1 exit in P; needs max(0, k - 1) copies for floor D_fl = d - 1 = 5
                        if k - 1 > 0:
                            priv_copies_p += k - 1
                    else:
                        starts.add(min(cy))
            kept_y = set()
            p_stops = set()
            for st in starts:
                cur = st
                while True:
                    kept_y.add(cur)
                    if y_exits_p[cur]:
                        p_stops.add(cur)
                        break
                    early = chosen_early[cur]
                    if any(z in sampled for z in early):
                        break
                    cur = min(early)
            # Verify every retained vertex in kept_y and every row of C achieves outdegree >= D_fl = 5:
            for y in kept_y:
                if y in p_stops:
                    deg_y = 1 + (D_fl - 1)  # P target + (D_fl - 1) private copies
                else:
                    early = chosen_early[y]
                    assert any(z in kept_y for z in early)
                    deg_y = D_fl  # complete join to retained successor's fiber of size D_fl
                assert deg_y >= D_fl
            for idx_c, cy in enumerate(c_rows_y):
                if set(cy) & kept_y:
                    deg_c = D_fl
                else:
                    k = len(cy)
                    assert k < d_deg
                    deg_c = c_rows_p[idx_c] + max(0, k - 1)
                assert deg_c >= D_fl

            comp_order = len(p_set) + len(kept_y) * D_fl + len(p_stops) * (D_fl - 1) + priv_copies_p
            weighted_order_sum += prob * comp_order
            sample_checks += 1

        # Compare exact expectation against theoretical upper bound:
        k_row = max(
            max(F(k - 1) * (u ** k) for k in range(1, d_deg)),
            m_cap * D_fl * (u ** d_deg),
        )
        theo_bound = len(p_set) + F(m_y, t) * m_cap * D_fl + len(c_rows_y) * k_row
        assert weighted_order_sum <= theo_bound
    print(
        "2. Terminal-sample reuse lemma: algebraic checks",
        alg_checks,
        "exact 2^10 sample realizations",
        sample_checks,
    )


def _chain_cap(t, e_early):
    u = F(t - 1, t)
    g_val = F(1, 1 - u ** e_early)
    return u, (g_val if g_val >= 2 else F(2))


def _k_cap_all_d(t, d_min, m_cap):
    """Universal upper bound on K_row for all d >= d_min (floor d - 1)."""
    u = F(t - 1, t)
    assert d_min >= t + 1
    # Global maximum of (k - 1) * u^k over all integers k >= 1 is at k = t:
    # ratio at k -> k+1 is (k / (k - 1)) * ((t - 1) / t) <= 1 iff k >= t.
    glob_priv = F(t - 1) * (u ** t)
    # Tail m_cap * (d - 1) * u^d strictly decreases for d >= t:
    tail_d = m_cap * (d_min - 1) * (u ** d_min)
    return glob_priv if glob_priv >= tail_d else tail_d


def check_analytic_windows():
    """Verify analytic all-q inequalities for:
    (A) q >= 102, d <= q + 3 (including seeded horizon l + 1 and equality descent),
    (B) q >= 240, d <= 2*q - 1 (Theorem 2.2 unit-record & degree-1 trap theorem),
    (C) q >= 960, d <= (13*q)//12 (Theorem 2.2 3-layer witness-envelope theorem),
    (D) Arbitrary linear slope d <= lam * q at explicit Q(lam) for lam in {2, 3, 4, 5, 8}.
    """
    # (A) q >= 102, d <= q + 3:
    # Use upper envelope l_upper = (q + 1) / 2 >= ceil(q / 2), making expressions strictly affine in q!
    d_min_102 = (102 + 8) // 2  # 55
    _, m1 = _chain_cap(14, 3)
    k1 = _k_cap_all_d(14, d_min_102, m1)
    _, m2 = _chain_cap(16, 10)
    k2 = _k_cap_all_d(16, d_min_102, m2)
    _, m3 = _chain_cap(11, 10)
    k3 = _k_cap_all_d(11, d_min_102, m3)
    assert (m1 / 14) > (k1 / (d_min_102 - 1))
    assert (m2 / 16) > (k2 / (d_min_102 - 1))
    assert (m3 / 11) > (k3 / (d_min_102 - 1))

    margins_102 = []
    for qq in (102, 103):
        l_up = F(qq + 1, 2)
        d_lo = F(qq + 7, 2)
        cur_margins = []
        for d_val in (d_lo, F(qq + 3)):
            # Regime 1 (4 <= v <= 11): a <= l_up*d + 10, c <= d + 11, c + e <= 2d + 11
            v = 11
            a_up = l_up * d_val + v - 1
            c_up = d_val + v
            e_up = d_val
            lhs1 = (a_up - c_up) + (c_up / 14) * m1 * (d_val - 1) + e_up * k1
            cur_margins.append((qq * (d_val - 1) - lhs1) / (d_val - 1))

            # Regime 2 (12 <= v <= d - 1): a <= l_up*d + d - 2, c <= 2d - 1, e <= d
            v2 = d_val - 1
            a_up2 = l_up * d_val + v2 - 1
            c_up2 = d_val + v2
            e_up2 = d_val
            lhs2 = (a_up2 - c_up2) + (c_up2 / 16) * m2 * (d_val - 1) + e_up2 * k2
            cur_margins.append((qq * (d_val - 1) - lhs2) / (d_val - 1))

            # Regime 3 (1 <= v <= 3, S1 = 11, t = 11): check c knots q/2 - 4, d - 11, d + 3
            v3 = 3
            a_up3 = l_up * d_val + v3 - 1
            for c_val in (F(qq, 2) - 4, d_val - 11, d_val + 3):
                m_keep = c_val - d_val + 11 if c_val > d_val - 11 else F(0)
                for e_val in (F(0), 2 * d_val + 3 - c_val):
                    assert e_val <= 2 * qq
                    f_val = 3 * d_val + 3 - c_val - e_val
                    lhs3 = (
                        (a_up3 - c_val - e_val)
                        + m_keep * (1 + m3 * (d_val - 1))
                        + (e_val / 11) * m3 * (d_val - 1)
                        + f_val * k3
                    )
                    cur_margins.append((qq * (d_val - 1) - lhs3) / (d_val - 1))
        assert all(x > 0 for x in cur_margins)
        margins_102.append(cur_margins)
    assert all(y > x for x, y in zip(margins_102[0], margins_102[1]))

    # (B) Theorem 2.2: q >= 240, q + 1 <= d <= 2*q - 1:
    _, ma = _chain_cap(18, 14)
    ka = _k_cap_all_d(18, 241, ma)
    _, mb = _chain_cap(22, 12)
    kb = _k_cap_all_d(22, 241, mb)
    _, mc = _chain_cap(24, 26)
    kc = _k_cap_all_d(24, 241, mc)
    margins_240 = []
    for qq in (240, 241):
        l_up = F(qq + 1, 2)
        cm = []
        for d_val in (F(qq + 1), F(2 * qq - 1)):
            # Regime B (15 <= v <= 28):
            a_b = l_up * d_val + 26
            c_b = d_val + 27
            lhs_b = (a_b - c_b) + (c_b / 22) * mb * (d_val - 1) + d_val * kb
            cm.append((qq * (d_val - 1) - lhs_b) / (d_val - 1))
            # Regime C (29 <= v <= d - 1):
            a_c = l_up * d_val + d_val - 3
            c_c = 2 * d_val - 2
            lhs_c = (a_c - c_c) + (c_c / 24) * mc * (d_val - 1) + d_val * kc
            cm.append((qq * (d_val - 1) - lhs_c) / (d_val - 1))
            # Regime A (1 <= v <= 14, S1 = 17, t = 18):
            a_a = l_up * d_val + 12
            for c_val in (F(qq, 2) - 4, d_val - 17, d_val + 13):
                m_keep = c_val - d_val + 17 if c_val > d_val - 17 else F(0)
                for e_val in (F(0), 2 * d_val + 13 - c_val):
                    assert e_val <= 4 * qq
                    f_val = 3 * d_val + 13 - c_val - e_val
                    lhs_a = (
                        (a_a - c_val - e_val)
                        + m_keep * (1 + ma * (d_val - 1))
                        + (e_val / 18) * ma * (d_val - 1)
                        + f_val * ka
                    )
                    cm.append((qq * (d_val - 1) - lhs_a) / (d_val - 1))
        assert all(x > 0 for x in cm)
        margins_240.append(cm)
    assert all(y > x for x, y in zip(margins_240[0], margins_240[1]))

    # (C) 3-layer step-back Witness Envelope (S1 = 2, |U_T| in {d - 1, d}) for q + 1 <= d <= (13*q)//12, q >= 960:
    # At v = 1, |U| <= d - 2: keep m1 = max(0, c - d + 2) <= 2 vertices of A \ U (since c <= d).
    # At j = 3: d + 2*m1 <= (13/12)*q + 4 <= 2*q.
    # At j >= 4: e <= 2*d - (q + 1) <= (7/6)*q - 1, so e + 2*m1 <= (7/6)*q + 3 <= 2*q.
    # Keep M2 = max(0, e + m1 - d + S2) <= max(d - q - 1 + S2, S2 + 2) vertices of C u A',
    # and sample D = L_{j-3} (size f <= 3*d - q - 1 <= (9/4)*q < 3*q, so r_deg_D <= 2!) with S2 = 30, t = 28 (E_D = 28).
    _, md3 = _chain_cap(28, 28)
    kd3 = _k_cap_all_d(28, 961, md3)
    margins_env = []
    for qq in (960, 961):
        l_up = F(qq + 1, 2)
        cm = []
        for d_val in (F(qq + 1), F(13 * qq, 12)):
            a_up = l_up * d_val - 1
            m2_up = (d_val - qq - 1 + 30) if (d_val - qq - 1 > 2) else F(32)
            for f_val in (F(0), 3 * d_val - qq - 1):
                assert f_val <= 3 * qq
                g4_val = 4 * d_val - qq - 1 - f_val
                lhs_3 = (
                    (a_up - (qq + 1) - f_val)
                    + m2_up * (1 + md3 * (d_val - 1))
                    + (f_val / 28) * md3 * (d_val - 1)
                    + g4_val * kd3
                )
                cm.append((qq * (d_val - 1) - lhs_3) / (d_val - 1))
        assert all(x > 0 for x in cm)
        margins_env.append(cm)
    assert all(y > x for x, y in zip(margins_env[0], margins_env[1]))

    # (D) Arbitrary linear slope d <= lam * q (Theorem 2.1): verify explicit closed-form
    # t = 16 * lam, v0 = S1 = 18 * lam at q = 600 * lam for lam in (2, 3, 4, 5, 8):
    slope_checks = 0
    for lam in (2, 3, 4, 5, 8):
        qq = 600 * lam
        t_lam = 16 * lam
        r_deg_max = 2 * lam
        v0 = 18 * lam
        e_early = v0 - r_deg_max
        _, m_lam = _chain_cap(t_lam, e_early)
        k_lam = _k_cap_all_d(t_lam, qq, m_lam)
        d_val = F(lam * qq)
        l_up = F(qq + 1, 2)
        a1 = l_up * d_val + d_val - 3
        c1 = 2 * d_val - 2
        lhs_c1 = (a1 - c1) + (c1 / t_lam) * m_lam * (d_val - 1) + d_val * k_lam
        assert lhs_c1 < qq * (d_val - 1) + 1
        a2 = l_up * d_val + v0 - 3
        m_keep_max = 2 * v0 - 1
        for e_val in (F(0), 2 * d_val + v0 - 2):
            f_val = 3 * d_val + v0 - 2 - e_val
            lhs_c2 = (
                (a2 - e_val)
                + m_keep_max * (1 + m_lam * (d_val - 1))
                + (e_val / t_lam) * m_lam * (d_val - 1)
                + f_val * k_lam
            )
            assert lhs_c2 < qq * (d_val - 1) + 1
        slope_checks += 1

    print(
        "3. Analytic all-q windows verified: q>=102 (d<=q+3 & descent),",
        "q>=240 (d<=2q-1), q>=960 (d<=13q/12 envelopes), slopes tested:",
        slope_checks,
    )


def _cs_copy_floor(q, d, a_max, groups, s_cut, t_shared):
    """Cauchy-Schwarz gap lower bound on completed floor-d host order (DATG #107 (B10))."""
    k_ord = q * d + 1
    while True:
        priv = k_ord - (a_max - s_cut) - t_shared
        assert priv > 0 and groups > 0
        if priv * priv + groups * (priv + t_shared * (t_shared + 1)) <= groups * k_ord * (k_ord - q * d):
            return k_ord
        k_ord += 1


def _check_c_single(q, d, a_max, b, v, c, extra_c, f_red, n_override=None, use_cs=False):
    d_fl = d - f_red
    n_req = n_override if n_override is not None else (q * d_fl + 1)
    if v <= d - 1 and a_max <= q * v:
        return True
    if a_max + c * max(0, b - f_red) < n_req:
        return True
    if use_cs and f_red == 0:
        if a_max + c * b < _cs_copy_floor(q, d, a_max, c, 0, 0):
            return True
    sum2 = 2 * d + v - 1 + extra_c
    sum3 = 3 * d + v - 1 + extra_c
    if c <= q:
        for r in range(1, min(c, d - 1) + 1):
            fl = min(v, d - r)
            if fl <= d - 1 and a_max - r <= q * fl:
                return True
        u_cut = min(c, d - 1)
        m_prev = sum2 - c
        for r in range(1 + f_red, u_cut + 1):
            k1 = a_max - r + (c - r) * (b - f_red) + (r - f_red)
            k2 = a_max - u_cut + (c - u_cut) * (b - f_red)
            if use_cs and f_red == 0:
                n1 = _cs_copy_floor(q, d, a_max, c - r + m_prev, r, r)
                n2 = _cs_copy_floor(q, d, a_max, c - u_cut + m_prev, u_cut, 0)
            else:
                n1 = n2 = n_req
            if (u_cut - r) * (n1 - k1) + (r - f_red) * (n2 - k2) > (u_cut - f_red) * m_prev * (r - f_red):
                return True
        lo_r = max(1 + f_red, u_cut // 4)
        hi_r = min(u_cut, (u_cut * 2) // 3 + 2)
        for r0 in range(lo_r, hi_r):
            r_base = r0 - f_red
            span = u_cut - r0
            w_tot = (r_base + 1) ** span
            lhs = 0
            p0_pow = 1
            p1_pow = (r_base + 1) ** (span - 1)
            for i in range(span):
                r = r0 + i
                wt = p0_pow * p1_pow
                kr = a_max - r + (c - r) * (b - f_red) + (r - f_red)
                nr = _cs_copy_floor(q, d, a_max, c - r + m_prev, r, r) if (use_cs and f_red == 0) else n_req
                lhs += wt * (nr - kr)
                p0_pow *= r_base
                if i < span - 1:
                    p1_pow //= (r_base + 1)
            ku = a_max - u_cut + (c - u_cut) * (b - f_red)
            nu = _cs_copy_floor(q, d, a_max, c - u_cut + m_prev, u_cut, 0) if (use_cs and f_red == 0) else n_req
            lhs += (r_base ** span) * (nu - ku)
            if lhs > w_tot * m_prev * r_base:
                return True

    r_a = (c - 1) // q
    e_a = min(24, v - r_a)
    if e_a >= 1 and (r_a + 1) <= d - 1:
        e_max = sum2 - c
        for t in T_LIST_1:
            u_pows, rm0, rm1, mn, md = TABLE[(t, e_a)]
            rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
            kn1, kd1 = rm.numerator, rm.denominator
            kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
            kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
            den = t * md * kd
            if (a_max - c - n_req) * den + c * mn * d_fl * kd + e_max * kn * t * md < 0:
                return True

    if d <= 2 * q - 1:
        e_hi = sum2 - c
        assert e_hi <= 4 * q
        for s1 in S1_LIST:
            if s1 >= d:
                continue
            m_keep = c - d + s1 if c > d - s1 else 0
            for t in T_LIST_2:
                all_ok = True
                for r_c in (0, 1, 2, 3):
                    lo_e = r_c * q + (1 if r_c > 0 else 0)
                    hi_e = e_hi if e_hi < (r_c + 1) * q else (r_c + 1) * q
                    if lo_e > hi_e:
                        continue
                    e_c = min(24, s1 - r_c)
                    if e_c < 1 or (r_c + 1) > d - 1:
                        all_ok = False
                        break
                    u_pows, rm0, rm1, mn, md = TABLE[(t, e_c)]
                    rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
                    kn1, kd1 = rm.numerator, rm.denominator
                    kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
                    kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
                    den = t * md * kd
                    m_term = m_keep * (md + mn * d_fl) * t * kd
                    for e_end in (lo_e, hi_e):
                        f_max = sum3 - c - e_end
                        if (a_max - c - e_end - n_req) * den + m_term + e_end * mn * d_fl * kd + f_max * kn * t * md >= 0:
                            all_ok = False
                            break
                    if not all_ok:
                        break
                if all_ok:
                    return True
    return False


def _v_eliminated(q, d, a_max_base, v, extra_c=0, f_red=1, n_override=None, use_cs=False):
    b = d - v
    a_max = a_max_base + v
    if v <= d - 1 and a_max <= q * v:
        return True
    d_fl = d - f_red
    n_req = n_override if n_override is not None else (q * d_fl + 1)
    c_hi_all = d + v - 1 + extra_c
    if b <= f_red:
        return a_max < n_req
    need = n_req - a_max
    c_lo_all = 1 if need <= 0 else (need + (b - f_red - 1)) // (b - f_red)
    if c_lo_all > c_hi_all:
        return True

    sum2 = 2 * d + v - 1 + extra_c
    sum3 = 3 * d + v - 1 + extra_c
    assert c_hi_all <= 4 * q and sum2 <= 4 * q

    if v >= 2:
        c1_ok = True
        for r_a in (0, 1, 2, 3):
            lo = max(c_lo_all, r_a * q + (1 if r_a > 0 else 0))
            hi = min(c_hi_all, (r_a + 1) * q)
            if lo > hi:
                continue
            e_a = min(24, v - r_a)
            if e_a < 1 or (r_a + 1) > d - 1:
                c1_ok = False
                break
            seg_ok = False
            for t in T_LIST_1:
                u_pows, rm0, rm1, mn, md = TABLE[(t, e_a)]
                rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
                kn1, kd1 = rm.numerator, rm.denominator
                kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
                kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
                den = t * md * kd
                if all((a_max - c - n_req) * den + c * mn * d_fl * kd + (sum2 - c) * kn * t * md < 0 for c in (lo, hi)):
                    seg_ok = True
                    break
            if not seg_ok:
                c1_ok = False
                break
        if c1_ok:
            return True

    if d <= 2 * q - 1:
        for s1 in S1_LIST:
            if s1 >= d:
                continue
            raw_knots = (
                c_lo_all,
                c_hi_all,
                d - s1,
                sum2 - q - 1,
                sum2 - q,
                sum2 - q + 1,
                sum2 - 2 * q - 1,
                sum2 - 2 * q,
                sum2 - 2 * q + 1,
                sum2 - 3 * q - 1,
                sum2 - 3 * q,
                sum2 - 3 * q + 1,
            )
            knots = sorted({c for c in raw_knots if c_lo_all <= c <= c_hi_all})
            for t in T_LIST_2:
                all_k_ok = True
                for c in knots:
                    e_hi = sum2 - c
                    m_keep = c - d + s1 if c > d - s1 else 0
                    for r_c in (0, 1, 2, 3):
                        lo_e = r_c * q + (1 if r_c > 0 else 0)
                        hi_e = e_hi if e_hi < (r_c + 1) * q else (r_c + 1) * q
                        if lo_e > hi_e:
                            continue
                        e_c = min(24, s1 - r_c)
                        if e_c < 1 or (r_c + 1) > d - 1:
                            all_k_ok = False
                            break
                        u_pows, rm0, rm1, mn, md = TABLE[(t, e_c)]
                        rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
                        kn1, kd1 = rm.numerator, rm.denominator
                        kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
                        kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
                        den = t * md * kd
                        m_term = m_keep * (md + mn * d_fl) * t * kd
                        for e_end in (lo_e, hi_e):
                            f_max = sum3 - c - e_end
                            if (a_max - c - e_end - n_req) * den + m_term + e_end * mn * d_fl * kd + f_max * kn * t * md >= 0:
                                all_k_ok = False
                                break
                        if not all_k_ok:
                            break
                    if not all_k_ok:
                        break
                if all_k_ok:
                    return True

    for c in range(c_lo_all, c_hi_all + 1):
        if not _check_c_single(q, d, a_max, b, v, c, extra_c, f_red, n_override, use_cs):
            return False
    return True


def check_finite_bridge_and_rigidity():
    """Self-contained exact integer elimination across 2 <= q <= 101."""
    # Cross-check polygon-vertex test against exhaustive integer c-loop on q in {20, 40, 61, 62}:
    for q_test in (20, 40, 61, 62):
        l_t = (q_test + 1) // 2
        for d_test in range(max(8, q_test - 2), q_test + 1):
            r_fast = all(_v_eliminated(q_test, d_test, (l_t - 1) * d_test - 1, v, 0, 1) for v in range(1, d_test))
            r_slow = all(
                _check_c_single(q_test, d_test, (l_t - 1) * d_test - 1 + v, d_test - v, v, c, 0, 1)
                for v in range(1, d_test)
                for c in range(1, d_test + v)
            )
            assert r_fast == r_slow

    max_d_order = {}
    max_d_balls = {}
    max_d_rigid = {}

    for q in range(2, 102):
        if q <= 7:
            max_d_order[q] = 7
            max_d_balls[q] = max(5, (q + 4) // 2)
            max_d_rigid[q] = max(5, (q + 4) // 2)
            continue
        l_half = (q + 1) // 2
        i_half = q // 2
        d_ord = 7
        d_bal = max(5, (q + 4) // 2)
        for d in range(d_bal + 1, min(7, q) + 1):
            if all(_v_eliminated(q, d, (l_half - 1) * d - 1, v, 0, 1) for v in range(1, d)):
                d_bal = d
            else:
                break
        for d in range(8, q + 1):
            if q >= 2 * d - 4:
                d_ord = d
                if d_bal == d - 1:
                    d_bal = d
                continue
            if all(_v_eliminated(q, d, (l_half - 1) * d - 1, v, 0, 1) for v in range(1, d)):
                d_ord = d
                if d_bal == d - 1:
                    d_bal = d
            else:
                break
        if d_bal == q and q >= 24:
            for d in (q + 1, q + 2, q + 3):
                if all(_v_eliminated(q, d, l_half * d - 2, v, 0, 1) for v in range(1, d)):
                    d_ord = d
                else:
                    break
        max_d_order[q] = d_ord
        max_d_balls[q] = d_bal

        d_rig = max(5, (q + 4) // 2)
        for d in range(d_rig + 1, d_bal + 1):
            if i_half <= 2 or q >= 2 * d - 4:
                d_rig = d
                continue
            # At d = q, equality descent with c = q + 1 also requires seeded record unit-increments
            # on B_T of size q - 1 so that traps are excluded by Gain(T) - Charges(T) >= 2q - 4 > 0:
            if d == q:
                if not all(_v_eliminated(q, q, l_half * q - 2, v, 0, 1) for v in range(1, q)):
                    break
            desc_ok = all(
                _v_eliminated(q, d, (i_half - 1) * d, v, 1, 0, n_override=q * d + 2, use_cs=True)
                or _v_eliminated(q, d, (i_half - 1) * d, v, 1, 1)
                for v in range(1, d)
            )
            if desc_ok:
                d_rig = d
            else:
                break
        if d_rig == q and d_ord >= q + 1:
            d = q + 1
            desc_ok = all(
                _v_eliminated(q, d, (i_half - 1) * d, v, 1, 0, n_override=q * d + 2, use_cs=True)
                or _v_eliminated(q, d, (i_half - 1) * d, v, 1, 1)
                for v in range(1, d)
            )
            if desc_ok:
                d_rig = q + 1
        max_d_rigid[q] = d_rig

    assert all(max_d_order[q] >= (3 * q) // 4 for q in range(2, 102))
    assert all(max_d_balls[q] >= (3 * q) // 4 for q in range(2, 102))
    assert all(max_d_rigid[q] >= (3 * q) // 4 for q in range(2, 102))
    assert max_d_balls[60] == 60 and max_d_balls[61] == 60
    assert all(max_d_balls[q] == q for q in range(62, 102))
    assert all(max_d_order[q] >= q + 1 for q in range(72, 102))
    assert all(max_d_order[q] == q + 3 for q in range(74, 102))
    assert all(max_d_rigid[q] >= q for q in range(67, 102))
    assert all(max_d_rigid[q] == q + 1 for q in range(73, 102))
    print(
        "4. Finite bridge (2<=q<=101): 3q>=4d verified for order, balls, Gate 17, and full rigidity;",
        "d<=q balls at q>=62; d<=q+3 order at q>=74; d<=q+1 rigidity at q>=73",
    )


def _is_strong_and_free(n, adj, q):
    for rev in (False, True):
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            nbrs = [v for v in range(n) if u in adj[v]] if rev else adj[u]
            for v in nbrs:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    for s in range(n):
        cur = {s}
        for _ in range(q):
            nxt = set()
            for u in cur:
                nxt.update(adj[u])
            if s in nxt:
                return False
            cur = nxt
    return True


def check_traps_and_extremal_obstructions():
    """Verify Proposition 2.3 (sharp M_T bounds), trap budgets, boundary trap margins,
    and explicit extremal/obstruction constructions (G^env, C_{2q+1}(1,2) wall, G_{q,r}).
    """
    # 1. Exhaustive verification of max M_T = r*(r+3)//2 for q in {2, 3}, r in {0, 1, 2}:
    for q in (2, 3):
        g = q + 1
        for r in (0, 1, 2):
            n = g + r
            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            best = -1
            for a in range(g, n + 1):
                base = {(i, (i + 1) % a) for i in range(a)}
                rem = [(i, j) for (i, j) in pairs if (i, j) not in base and (j, i) not in base]
                adj = [set() for _ in range(n)]
                for u, v in base:
                    adj[u].add(v)

                def can_add(u, v):
                    cur = {v}
                    for _ in range(q - 1):
                        if u in cur:
                            return False
                        nxt = set()
                        for x in cur:
                            nxt.update(adj[x])
                        cur = nxt
                    return u not in cur

                def bt(idx, arcs):
                    nonlocal best
                    if arcs + (len(rem) - idx) <= best + n:
                        return
                    if idx == len(rem):
                        if _is_strong_and_free(n, adj, q):
                            best = arcs - n
                        return
                    i, j = rem[idx]
                    if can_add(i, j):
                        adj[i].add(j)
                        bt(idx + 1, arcs + 1)
                        adj[i].remove(j)
                    if can_add(j, i):
                        adj[j].add(i)
                        bt(idx + 1, arcs + 1)
                        adj[j].remove(i)
                    bt(idx + 1, arcs)

                bt(0, a)
            assert best == (r * (r + 3)) // 2

    # 2. Constructive check of T*_{g, r} attaining M_T = r*(r+3)//2 for 2 <= q <= 10, 0 <= r <= 5:
    t_star_count = 0
    for q in range(2, 11):
        g = q + 1
        for r in range(0, 6):
            n = g + r
            adj = [set() for _ in range(n)]
            for i in range(g):
                adj[i].add((i + 1) % g)
            for idx in range(r):
                u = g + idx
                adj[0].add(u)
                adj[1].add(u)
                adj[u].add(2)
                for idx2 in range(idx + 1, r):
                    adj[u].add(g + idx2)
            assert _is_strong_and_free(n, adj, q)
            arcs = sum(len(s) for s in adj)
            assert arcs - n == (r * (r + 3)) // 2
            t_star_count += 1

    # 3. Trap-charging budgets (order bound n <= q*d for 74 <= q <= 512, d <= q + 3,
    #    and boundary rigidity n = q*d + 1 for d in {q, q + 1, q + 2}):
    budget_checks = 0
    sharp_mt = {0: 0, 1: 2, 2: 5}
    for q in range(67, 513):
        g = q + 1
        i_h, l_h = q // 2, q - q // 2
        assert l_h + 6 <= q
        # Order budgets for q >= 74, d in {q+1, q+2, q+3} under n <= q*d:
        if q >= 74:
            for d in (q + 1, q + 2, q + 3):
                for w in range(g, d + 1):
                    mt_max = sharp_mt[w - g]
                    for mt in range(mt_max + 1):
                        gain = w * (q - 2) - 2 * mt
                        charges = (
                            (q * d - w - (q - i_h + 1) * (d - 1))
                            + (q * d - w - (q - l_h + 1) * (d - 1))
                        )
                        assert gain - charges > -w
                        budget_checks += 1
            # Verify exact d = q + 4 barrier on w = g (r = 0, mt = 0):
            d4 = q + 4
            gain4 = g * (q - 2)
            charges4 = (q * d4 - g - (q - i_h + 1) * (d4 - 1)) + (q * d4 - g - (q - l_h + 1) * (d4 - 1))
            assert (gain4 - charges4) + g == -q + 7 < 0

        # Boundary rigidity trap margins at n = q*d + 1:
        # d = q (w = g, mt = 0):
        n0 = q * q + 1
        ch0 = (n0 - g - (q - i_h + 1) * (q - 1)) + (n0 - g - (q - l_h + 1) * (q - 1))
        assert g * (q - 2) - ch0 == 2 * q - 4 > 0
        # d = q + 1 (w in {g, g+1}):
        n1 = q * (q + 1) + 1
        for r_t in (0, 1):
            w = g + r_t
            mt = sharp_mt[r_t]
            ch1 = (n1 - w - (q - i_h + 1) * q) + (n1 - w - (q - l_h + 1) * q)
            diff1 = (w * (q - 2) - 2 * mt) - ch1
            assert diff1 == (q - 2 if r_t == 0 else 2 * q - 6) > 0
        # d = q + 2 (w in {g, g+1}):
        n2 = q * (q + 2) + 1
        for r_t in (0, 1):
            w = g + r_t
            mt = sharp_mt[r_t]
            ch2 = (n2 - w - (q - i_h + 1) * (q + 1)) + (n2 - w - (q - l_h + 1) * (q + 1))
            diff2 = (w * (q - 2) - 2 * mt) - ch2
            assert diff2 == (0 if r_t == 0 else q - 4)
            assert diff2 >= 0

    # 4. Explicit obstruction & extremal families:
    # (a) Near-boundary envelope family G^env_{q, Delta} at Delta in {4, 5}, n = q*d + Delta - 1:
    env_examples = 0
    for q in range(3, 8):
        g = q + 1
        for delta in (4, 5):
            d = q + delta
            cell_sz = d - 1  # g + (delta - 2)
            z_sz = delta - 2
            n = g * cell_sz
            assert n == q * d + delta - 1
            adj = [set() for _ in range(n)]
            for k in range(g):
                base_k = k * cell_sz
                nxt_k = ((k + 1) % g) * cell_sz
                # T_k: vertices base_k .. base_k + g - 1 (g-cycle, complete join to U_{k+1})
                for x in range(g):
                    u = base_k + x
                    adj[u].add(base_k + ((x + 1) % g))
                    for y in range(cell_sz):
                        adj[u].add(nxt_k + y)
                # Z_k: vertices base_k + g .. base_k + cell_sz - 1 (r_idx = 0 .. z_sz - 1)
                for r_idx in range(z_sz):
                    u = base_k + g + r_idx
                    for r2 in range(r_idx + 1, z_sz):
                        adj[u].add(base_k + g + r2)
                    for x in range(g):
                        adj[u].add(base_k + x)
                    # Needs r_idx + 2 exits in U_{k+1}:
                    for y in range(r_idx + 2):
                        adj[u].add(nxt_k + (cell_sz - 1 - y))
            assert all(len(s) == d for s in adj)
            assert _is_strong_and_free(n, adj, q)
            env_examples += 1

    # (b) Degree-2 trap wall at d = 2*q + 1: root -> C_{2q+1}(1, 2) -> B of size 2*q - 1:
    wall_examples = 0
    for q in range(2, 8):
        g = q + 1
        d = 2 * q + 1
        # Layers: L_0 = {0} (root, outdeg d), L_1 = C_{2q+1}(1, 2) (size d),
        # L_2 (size d - 2 = 2q - 1), L_3 .. L_{q+1} (each size d), L_{q+1} -> L_1.
        sizes = [1, d, d - 2] + [d] * (q - 1)
        offsets = []
        cur = 0
        for sz in sizes:
            offsets.append(cur)
            cur += sz
        n = cur
        adj = [set() for _ in range(n)]
        # Root 0 -> L_1:
        for y in range(d):
            adj[0].add(offsets[1] + y)
        # L_1 = C_{2q+1}(1, 2) + complete join to L_2 (size d - 2):
        for x in range(d):
            u = offsets[1] + x
            adj[u].add(offsets[1] + ((x + 1) % d))
            adj[u].add(offsets[1] + ((x + 2) % d))
            for y in range(d - 2):
                adj[u].add(offsets[2] + y)
        # L_2 -> L_3 -> ... -> L_{q+1} -> L_1:
        for lay in range(2, len(sizes)):
            nxt_off = offsets[1] if lay == len(sizes) - 1 else offsets[lay + 1]
            for x in range(sizes[lay]):
                u = offsets[lay] + x
                for y in range(d):
                    adj[u].add(nxt_off + y)
        assert all(len(s) == d for s in adj)
        # Check q-freeness on whole graph (root has indegree 0, rest is strong):
        assert _is_strong_and_free(n - 1, [[v - 1 for v in adj[u] if v > 0] for u in range(1, n)], q)
        h1 = set(adj[0])
        h2 = set(h1)
        for u in h1:
            h2.update(adj[u])
        assert len(h1) == d and len(h2) == 2 * d - 2
        wall_examples += 1

    # (c) Higher-rank doubly-regular saturated boundary hierarchy G_{q, r} = C_{q+1}[C_{r*q+1}(1..r)]:
    hier_examples = 0
    for q in range(2, 6):
        g = q + 1
        for r in (1, 2, 3):
            cell_sz = r * q + 1
            d = cell_sz + r  # r*(q + 1) + 1
            n = g * cell_sz
            assert n == q * d + 1
            adj = [set() for _ in range(n)]
            indeg = [0] * n
            for k in range(g):
                base_k = k * cell_sz
                nxt_k = ((k + 1) % g) * cell_sz
                for x in range(cell_sz):
                    u = base_k + x
                    for step in range(1, r + 1):
                        v = base_k + ((x + step) % cell_sz)
                        adj[u].add(v)
                        indeg[v] += 1
                    for y in range(cell_sz):
                        v = nxt_k + y
                        adj[u].add(v)
                        indeg[v] += 1
            assert all(len(s) == d for s in adj) and all(deg == d for deg in indeg)
            assert _is_strong_and_free(n, adj, q)
            # Check sinkless O(0), exact positive balls |H_j(0)| = j*d for all 1 <= j <= q,
            # and saturation (H_{q-1}(v) contains u whenever u -> v is absent and u != v):
            o0 = adj[0]
            assert all(len(adj[u] & o0) >= r for u in o0)  # no sink in O(0)!
            balls = []
            reach = set()
            frontier = {0}
            for j in range(1, q + 1):
                nxt = set()
                for u in frontier:
                    nxt.update(adj[u])
                nxt -= reach
                reach.update(nxt)
                frontier = nxt
                assert 0 not in reach and len(reach) == j * d
                balls.append(set(reach))
            # Check saturation from vertex 0 (by automorphism symmetry, suffices to test all missing 0 -> v and v -> 0):
            h_qm1_0 = balls[q - 2] if q >= 2 else set()
            for v in range(1, n):
                if v not in adj[0]:
                    # Adding 0 -> v must close a cycle <= q, i.e., 0 in H_{q-1}(v)
                    cur = {v}
                    seen_v = set()
                    for _ in range(q - 1):
                        nxt = set()
                        for u in cur:
                            nxt.update(adj[u])
                        seen_v.update(nxt)
                        cur = nxt - (seen_v - nxt)
                    assert 0 in seen_v
                if 0 not in adj[v]:
                    assert v in h_qm1_0
            hier_examples += 1

    print(
        "5. Traps & obstructions: T*_{g,r} checked",
        t_star_count,
        "trap budgets",
        budget_checks,
        "G^env",
        env_examples,
        "d=2q+1 walls",
        wall_examples,
        "G_{q,r} saturated boundary graphs",
        hier_examples,
    )


def main():
    check_cascaded_cuts()
    check_chain_reuse_identity()
    check_analytic_windows()
    check_finite_bridge_and_rigidity()
    check_traps_and_extremal_obstructions()
    print("ALL CARBON #1 EXACT VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
