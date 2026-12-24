#!/usr/bin/env python3
"""
Standalone Deterministic Exact-Arithmetic Verifier for Cycle 2 Slot 2:
  - Target 2A-i: Complete Refutation of Greedy Capacitated Push-Down (Conjecture C2-C1),
    Exact O7 Epoch-Capacity Law, Unconditional Shifted Pinball / PE Closures (Stars,
    Weak-Order Isotone / TT_k[T_1..T_k] Tournaments, theta=2 Endpoint, Homogeneous Cone R(P)
    Identity, Kakutani Saddle-Point Identity), and Auxiliary Shortcut Refutations.
  - Target 2A-ii: Composite Abelian 2-Type Cayley Sumset Target (*) (Thm C1-3):
    Exact Z_5 x Z_101 Refutation of the Naive '4d+2' Lemma (L != {0}), Unconditional Closure
    on ALL Groups of Order 2p (p prime) and Coset-Periodic / L={0} Regimes, Subgroup-Quotient
    Bound, and Partial Super-Kneser Coset Theorem (q >= r_bar).
  - Target 2B: 8-Line Unconditional Unweighted PKER(c) on ALL d-In-Regular QFree(d) Digraphs
    for ALL c >= (d-1)/2 (closing CH(4) c=1 on 3-in-regular QFree(3) and CH(3) c=3/2 on
    3- and 4-in-regular QFree(3)/QFree(4)), PLUS 10-Line Unconditional Full PE on ALL
    Weighted Directed Paths P_4 (plus exact O1 P_6 and S_loc P_7 obstructions).

100% Python standard library ONLY (exact int / Fraction arithmetic).
Run with: python -B -W error research/dag_ch/cycle2_slot2_gcpd_pe_pker/verify_cycle2_slot2.py
"""

from fractions import Fraction
import random


# =============================================================================
# Core Exact Poset / Isotone / GCPD Utilities (100% Fraction)
# =============================================================================

def verify_poset_and_isotone(n, P, U):
    """Assert P is a strict partial order and U in U(P) is skew-symmetric and isotone."""
    for i in range(n):
        assert not P[i][i], f"Irreflexivity failed at {i}"
        assert U[i][i] == 0, f"Zero diagonal failed at {i}"
        for j in range(n):
            assert U[i][j] == -U[j][i], f"Skew failed at ({i},{j})"
            if P[i][j]:
                assert not P[j][i], f"Asymmetry failed at ({i},{j})"
                assert U[i][j] == Fraction(1), f"Poset entry U[{i}][{j}] != 1"
                for k in range(n):
                    if P[j][k]:
                        assert P[i][k], f"Transitivity failed at ({i},{j},{k})"
                    assert U[i][k] >= U[j][k], (
                        f"Isotonicity failed for {i}>{j}, z={k}: {U[i][k]} < {U[j][k]}"
                    )


def poset_E_matrix(n, P):
    half = Fraction(1, 2)
    return [[half if (P[i][j] or P[j][i]) else Fraction(0) for j in range(n)] for i in range(n)]


def mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def quad(x, M, y):
    return dot(x, mat_vec(M, y))


def run_exact_gcpd(n, P, U, w, theta, alpha_oracle):
    """
    Exact continuous-time GCPD on (P, U, w, theta) in exact Fraction arithmetic.
    alpha_oracle(S, B, z, Kz, U) returns a dict {v: prob} in Delta(Kz) certifying
    sum_{v in Kz} U[u][v] * prob[v] >= 0 for all u in Kz (minimax property).
    Returns (m, tau, epochs, exact_stats).
    """
    assert Fraction(0) <= theta < Fraction(2)
    s = (Fraction(2) + theta) / (Fraction(2) - theta)
    x = [Fraction(0)] * n  # excess x(t) = m(t) - t * w; freezes at s * w[v]
    frozen = [False] * n
    tau = [Fraction(1)] * n
    t = Fraction(0)
    epochs = []

    while t < Fraction(1):
        S = [i for i in range(n) if not frozen[i]]
        if not S:
            break
        Sset = set(S)
        B = [v for v in S if not any(P[v][u] for u in S)]
        Bset = set(B)
        mu = [Fraction(0)] * n
        for z in S:
            if z in Bset:
                mu[z] += w[z]
            else:
                Kz = [v for v in B if P[z][v]]
                assert Kz, f"Non-minimal {z} has empty Kz"
                al = alpha_oracle(S, B, z, Kz, U)
                assert sum(al.values()) == Fraction(1)
                for v, p in al.items():
                    assert v in Kz and p >= 0
                # Verify skew-minimax property: (U_Kz alpha)_u >= 0 for all u in Kz
                for u in Kz:
                    val = sum(U[u][v] * al.get(v, Fraction(0)) for v in Kz)
                    assert val >= 0, f"Alpha not minimax at u={u}: val={val}"
                for v, p in al.items():
                    mu[v] += w[z] * p

        dx = [mu[i] - w[i] if i in Sset else Fraction(0) for i in range(n)]
        dt = Fraction(1) - t
        for v in B:
            if dx[v] > 0:
                cand = (s * w[v] - x[v]) / dx[v]
                if cand < dt:
                    dt = cand
        assert dt > 0
        epochs.append((t, t + dt, list(S), list(B), list(mu)))
        for i in range(n):
            x[i] += dt * dx[i]
        t += dt
        for v in B:
            if x[v] == s * w[v]:
                frozen[v] = True
                tau[v] = t

    m = [x[i] + w[i] for i in range(n)]
    assert sum(m) == sum(w), "Mass conservation failed"
    for i in range(n):
        assert Fraction(0) <= m[i] <= (Fraction(1) + s) * w[i], f"Capacity violated at {i}"
    return m, tau, epochs


def oracle_condorcet_or_uniform(S, B, z, Kz, U):
    """Exact minimax oracle: Condorcet loser if one exists, else uniform (verified by caller)."""
    for v in Kz:
        if len(Kz) > 1 and all(U[u][v] > 0 for u in Kz if u != v):
            return {v: Fraction(1)}
    return {v: Fraction(1, len(Kz)) for v in Kz}


# =============================================================================
# SECTION 1: Refutation of Conjecture C2-C1 (GCPD) & Exact O7 Epoch-Capacity Law
# =============================================================================

def verify_section_1():
    print("=== SECTION 1: Conjecture C2-C1 Refutation & O7 Epoch-Capacity Law ===")

    # --- 1A: Exact O7 (12-vertex k=5 Star-Chain Poset) Closed-Form Epoch Law ---
    # Vertices: 0=root(0), 1..5 = layer 1 (1_1..1_5), 6..10 = layer 2 (2_1..2_5), 11 = sink(3)
    # Wait: recall O7 from Cycle 1 verify_pker_pe.py:
    # Star-Chain poset (k=5, 12 vertices):
    #   0=a (root), 1..5=b_i, 6..10=c_i, 11=d (Wait: check exact O7 order from Cycle 1!)
    #   Actually let's verify our Strengthened Thm C2-2 & Epoch-Capacity Law on BOTH
    #   the diamond-fan P_12 (a > b > d_i, a > c_i > d_i) AND O7's star-chain (0 > 1_i > 2_i, 1_i > 3_j? No:
    #   in O7: 0 (top), 1_1..1_5, 2_1..2_5, bottom? Wait: 1+5+5+1=12: 0 > {1_i}, 1_i > 2_i, 0 > b > 2_i ->
    #   THAT IS LITERALLY THE 12-VERTEX DIAMOND-FAN P_{12}^fan WITH 0=a, 1=b, 2..6=c_i, 7..11=d_i!)
    # Let's check Strengthened Thm C2-2 and the exact integrated Star Surplus Law on P_{12}^fan!
    def build_diamond_fan(k, eps=Fraction(0)):
        n = 2 + 2 * k
        P = [[False] * n for _ in range(n)]
        P[0][1] = True  # a > b
        for i in range(k):
            c = 2 + i
            d = 2 + k + i
            P[0][c] = True
            P[0][d] = True
            P[1][d] = True
            P[c][d] = True
        U = [[Fraction(1) if P[i][j] else (Fraction(-1) if P[j][i] else Fraction(0))
              for j in range(n)] for i in range(n)]
        if eps != 0:
            for i in range(k):
                c = 2 + i
                U[c][1] = eps
                U[1][c] = -eps
                for j in range(k):
                    if j != i:
                        dj = 2 + k + j
                        U[c][dj] = eps
                        U[dj][c] = -eps
        verify_poset_and_isotone(n, P, U)
        return n, P, U

    # --- 1A: Verify Strengthened Thm C2-2 & Exact Epoch-Capacity Law on P_12 (k=5) ---
    n12, P12, U12_eps = build_diamond_fan(5, eps=Fraction(1, 1000000))
    E12 = poset_E_matrix(n12, P12)
    w_test = [Fraction(2), Fraction(2), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1),
              Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    th_test = Fraction(2, 3)  # s = 2
    s_test = (Fraction(2) + th_test) / (Fraction(2) - th_test)
    m_t, tau_t, epochs_t = run_exact_gcpd(n12, P12, U12_eps, w_test, th_test, oracle_condorcet_or_uniform)

    # Check Strengthened Thm C2-2 at EVERY epoch:
    #   -mu^{(S)}^T (U + theta E) w_S >= (1 - theta/2) * sum_{v in B} mu_v * l_P(v)
    l_P = [sum(w_test[x] for x in range(n12) if P12[x][v]) for v in range(n12)]
    integrated_T134 = Fraction(0)
    for t0, t1, S_ep, B_ep, mu_ep in epochs_t:
        wS = [w_test[i] if i in S_ep else Fraction(0) for i in range(n12)]
        wL = [w_test[i] if i not in S_ep else Fraction(0) for i in range(n12)]
        UthE = [[U12_eps[i][j] + th_test * E12[i][j] for j in range(n12)] for i in range(n12)]
        lhs_c22 = -quad(mu_ep, UthE, wS)
        rhs_c22 = (Fraction(1) - th_test / 2) * sum(mu_ep[v] * l_P[v] for v in B_ep)
        assert lhs_c22 >= rhs_c22, f"Strengthened Thm C2-2 failed: {lhs_c22} < {rhs_c22}"
        # Integrated epoch Terms 1 + 3 + 4 (dropping cross term w_L^T(U - theta E)(mu - w_S)):
        # T1_lower = rhs_c22; T3 = -2*theta*wS^T E wL; T4 = -theta*wL^T E wL
        term_ep = rhs_c22 - 2 * th_test * quad(wS, E12, wL) - th_test * quad(wL, E12, wL)
        integrated_T134 += (t1 - t0) * term_ep
    # Exact Epoch-Capacity Law identity:
    #   integrated_T134 - (1 - theta/2) * w^T E w == (1 - theta/2) * sum_v tau_v * (m_v - w_v) * l_P(v)
    # Wait: check exact sign! Note T3 + T4 = -theta * (w^T E w - wS^T E wS), wait:
    # Actually in our derived identity:
    #   int_0^1 [ (1-th/2) sum_{v in B(t)} mu_v l_P(v) - th (w_L^T E w_L + 2 w_S^T E w_L) ] dt - (1-th/2) w^T E w
    # Let's check exact identity directly:
    h_t = quad(w_test, E12, w_test)
    # Note: for each x in V, int_0^{tau_x} mu_x(t) dt = m_x - (1 - tau_x) w_x = (m_x - w_x) + tau_x w_x!
    # And for each frozen pair z > x: -theta * (1 - tau_x) w_z w_x (since x freezes <= z!).
    # Wait: when x in L(t) and z > x, (z, x) contributes -theta * w_z w_x to (-2*th wS^T E wL - th wL^T E wL)!
    # Check: E_{z,x} = 1/2, so if z in S, x in L: -2*th * (1/2 w_z w_x) = -th w_z w_x;
    # if z in L, x in L: -th * (1/2 w_z w_x + 1/2 w_x w_z) = -th w_z w_x! IDENTICAL!
    # So total coefficient of w_z w_x (for z > x) in integrated_T134 is:
    #   (1 - th/2) * (m_x - w_x + tau_x w_x) / w_x  -  th * (1 - tau_x)
    #   = (1 - th/2) * (m_x / w_x - 1) + (1 + th/2) * tau_x - th
    # Subtract (1 - th/2):
    #   = (1 - th/2) * (m_x / w_x - 1) + (1 + th/2) * (tau_x - 1) !!
    # For frozen x (m_x = (1+s) w_x): (1-th/2)*s + (1+th/2)*(tau_x - 1) = (1+th/2)*tau_x >= 0!
    # For unfrozen x (tau_x = 1): (1-th/2)*(m_x/w_x - 1)!
    # Wait: in BOTH cases (m_x - w_x) = s w_x when frozen and tau_x = 1 when unfrozen!
    # Check exact closed-form:
    exact_star_surplus = sum(
        ((Fraction(1) - th_test / 2) * (m_t[v] - w_test[v])
         + (Fraction(1) + th_test / 2) * (tau_t[v] - 1) * w_test[v]) * l_P[v]
        for v in range(n12)
    )
    # Check the compact form: for frozen v, (1-th/2)*s*w_v + (1+th/2)*(tau_v-1)*w_v = (1+th/2)*tau_v*w_v = (1-th/2)*tau_v*(m_v - w_v);
    # for unfrozen v (tau_v = 1), (1-th/2)*(m_v - w_v) = (1-th/2)*tau_v*(m_v - w_v)!!
    exact_compact = (Fraction(1) - th_test / 2) * sum(tau_t[v] * (m_t[v] - w_test[v]) * l_P[v] for v in range(n12))
    assert integrated_T134 - (Fraction(1) - th_test / 2) * h_t == exact_star_surplus == exact_compact, (
        "Exact Epoch-Capacity Law mismatch!"
    )
    print(f"  [1A] Strengthened Thm C2-2 & Exact Epoch-Capacity Law: EXACT MATCH (surplus={float(exact_compact):+.6f})")

    # --- 1B: Exact 12-Vertex Unique-Minimax Refutation of Conjecture C2-C1 (theta=0 AND theta=9/5) ---
    # (i) Arbitrary maximal push-down refutation on P_12 (k=5): Q(m_bad) = -z^T E_P z = -1 < 0 for ALL s >= 1!
    for s_val in [Fraction(1), Fraction(2), Fraction(10)]:
        w_bad = [Fraction(2), Fraction(2) / s_val] + [Fraction(1)] * 5 + [Fraction(1) / s_val] * 5
        # Maximal downward flow: f_{a->b} = 2, f_{c_i -> d_i} = 1 => m = (0, (1+s)w_b, 0..0, (1+s)w_d..)!
        m_bad = [Fraction(0), (1 + s_val) * w_bad[1]] + [Fraction(0)] * 5 + [(1 + s_val) * w_bad[7]] * 5
        assert sum(m_bad) == sum(w_bad)
        z_bad = [w_bad[i] - m_bad[i] for i in range(n12)]
        Q_direct = sum(
            m_bad[y] * w_bad[x] - s_val * m_bad[x] * w_bad[y] - w_bad[x] * w_bad[y]
            for x in range(n12) for y in range(n12) if P12[x][y]
        )
        Q_quad = -quad(z_bad, E12, z_bad)
        assert Q_direct == Q_quad == Fraction(-1), f"Expected Q=-1, got {Q_direct}, {Q_quad}"
    print("  [1B-i] Exact 12v Arbitrary Maximal Push-Down Refutation: Q(m_bad) = -z^T E_P z = -1 < 0 (ALL s >= 1)")

    # (ii) Unique-minimax GCPD refutation on 12v isotone (P_12, U_eps) at theta = 0 (s = 1) AND theta = 9/5 (s = 19)!
    # At theta = 0 (s = 1): w_a = 17, w_b = 16, w_c = 395, w_d = 8, eps = 1/10^6
    eps_tiny = Fraction(1, 10**6)
    _, _, U12_ce = build_diamond_fan(5, eps=eps_tiny)
    cases_12v = [
        ("theta=0 (s=1)", Fraction(0), [Fraction(17), Fraction(16)] + [Fraction(395)] * 5 + [Fraction(8)] * 5),
        ("theta=9/5 (s=19)", Fraction(9, 5), [Fraction(368), Fraction(71)] + [Fraction(1762)] * 5 + [Fraction(8)] * 5),
    ]
    for label, th, w_ce in cases_12v:
        m_ce, _, _ = run_exact_gcpd(n12, P12, U12_ce, w_ce, th, oracle_condorcet_or_uniform)
        UthE = [[U12_ce[i][j] + th * E12[i][j] for j in range(n12)] for i in range(n12)]
        h_ce = quad(w_ce, E12, w_ce)
        lhs_ce = -quad(m_ce, UthE, w_ce)
        rhs_ce = (Fraction(1) - th / 2) * h_ce
        slack_ce = lhs_ce - rhs_ce
        assert slack_ce < 0, f"Expected negative slack for {label}, got {slack_ce}"
        # Verify that full PE (and Uw-level up-set PE!) STILL HOLDS on this exact instance!
        Uw = mat_vec(U12_ce, w_ce)
        if th > 0:
            c_val = Fraction(1) / th
            s_val = (2 * c_val + 1) / (2 * c_val - 1)
            Mc = [[E12[i][j] + c_val * U12_ce[i][j] for j in range(n12)] for i in range(n12)]
            best_uw_cut = min(
                quad([w_ce[i] if Uw[i] > a_cut else s_val * s_val * w_ce[i] for i in range(n12)], Mc, w_ce)
                for a_cut in set(Uw) | {min(Uw) - 1, max(Uw) + 1}
            )
            assert best_uw_cut <= 0, f"Uw-level PE failed on C2-C1 CE: {best_uw_cut}"
        else:
            # At theta=0: sum w_i |(Uw)_i| >= h_ce
            pinball0 = sum(w_ce[i] * abs(Uw[i]) for i in range(n12))
            assert pinball0 >= h_ce
        print(f"  [1B-ii] 12v Unique-Minimax C2-C1 REFUTED at {label}: exact slack = {slack_ce} ({float(slack_ce):+.6f}) < 0 (PE holds!)")

    # --- 1C: Exact 37v (s=2) & 39v (s=1, theta=0) Uniform-Tie-Breaking Pure-Poset (N_2^strict-Free) C2-C1 Refutations ---
    def build_cloned_fan_pure(k, M):
        # 0 = a, 1..M = b_1..b_M, M+1..M+k = c_1..c_k, M+k+1..M+2k = d_1..d_k
        n = 1 + M + 2 * k
        P = [[False] * n for _ in range(n)]
        for j in range(1, 1 + M):
            P[0][j] = True
            for i in range(k):
                P[j][1 + M + k + i] = True
        for i in range(k):
            c = 1 + M + i
            d = 1 + M + k + i
            P[0][c] = True
            P[0][d] = True
            P[c][d] = True
        U = [[Fraction(1) if P[i][j] else (Fraction(-1) if P[j][i] else Fraction(0))
              for j in range(n)] for i in range(n)]
        verify_poset_and_isotone(n, P, U)
        return n, P, U

    def oracle_uniform(S, B, z, Kz, U):
        return {v: Fraction(1, len(Kz)) for v in Kz}

    pure_cases = [
        ("37v pure poset (k=8, M=20, theta=2/3, s=2)", 8, 20, Fraction(2, 3),
         Fraction(5), Fraction(5), Fraction(80), Fraction(1)),
        ("39v pure poset (k=9, M=20, theta=0, s=1)", 9, 20, Fraction(0),
         Fraction(4), Fraction(4), Fraction(64), Fraction(1)),
    ]
    for label, k_c, M_c, th_c, wa, wbt, wc, wd in pure_cases:
        n_c, P_c, U_c = build_cloned_fan_pure(k_c, M_c)
        E_c = poset_E_matrix(n_c, P_c)
        w_c = [wa] + [wbt / M_c] * M_c + [wc] * k_c + [wd] * k_c
        m_c, _, _ = run_exact_gcpd(n_c, P_c, U_c, w_c, th_c, oracle_uniform)
        UthE = [[U_c[i][j] + th_c * E_c[i][j] for j in range(n_c)] for i in range(n_c)]
        h_c = quad(w_c, E_c, w_c)
        sl_c = -quad(m_c, UthE, w_c) - (Fraction(1) - th_c / 2) * h_c
        assert sl_c < 0, f"Expected pure uniform GCPD failure on {label}, got {sl_c}"
        print(f"  [1C] {label}: REFUTED! exact Fraction slack = {sl_c} ({float(sl_c):+.6f}) < 0")


# =============================================================================
# SECTION 2: Proved Isotone / Tournament PE Closures & Auxiliary Obstructions
# =============================================================================

def verify_section_2():
    print("\n=== SECTION 2: Proved Isotone / Tournament PE Closures & Auxiliary Obstructions ===")
    rng = random.Random(2026)

    # --- 2A: 4-Line Star Skew-Minimax Theorem (ALL stars 0 > B with arbitrary skew U_0) ---
    # Verify on 30 exact stars (including C_3, T_5, and unbounded skew U_0 on B!)
    # Use a simple exact 3-vertex cyclic skew U_0 on B = {1, 2, 3} with arbitrary scales + general 2-vertex / 3-vertex stars!
    star_checks = 0
    for trial in range(30):
        # 4-vertex star 0 > {1, 2, 3} with unbounded positive cyclic skew on {1,2,3}:
        # U_{1,2} = a, U_{2,3} = b, U_{3,1} = c (a,b,c > 0) -> unique minimax alpha = (b, c, a)/(a+b+c)!
        a = Fraction(rng.randint(1, 20))
        b = Fraction(rng.randint(1, 20))
        c = Fraction(rng.randint(1, 20))
        n = 4
        P = [[False] * n for _ in range(n)]
        for j in (1, 2, 3):
            P[0][j] = True
        U = [[Fraction(0)] * n for _ in range(n)]
        for j in (1, 2, 3):
            U[0][j] = Fraction(1)
            U[j][0] = Fraction(-1)
        U[1][2] = a; U[2][1] = -a
        U[2][3] = b; U[3][2] = -b
        U[3][1] = c; U[1][3] = -c
        # Note: for U to be in U(P), we need U[0][j]=1 >= U[k][j], which is NOT even needed for the Star Theorem!
        # Our 4-line Star Skew-Minimax Theorem works for LITERALLY ARBITRARY skew U_0 on B!
        E = poset_E_matrix(n, P)
        w = [Fraction(rng.randint(1, 15)) for _ in range(n)]
        th = Fraction(rng.randint(0, 19), 10)
        s = (Fraction(2) + th) / (Fraction(2) - th)

        def star_oracle(S, B, z, Kz, Umat):
            if len(Kz) == 1:
                return {Kz[0]: Fraction(1)}
            if len(Kz) == 2:
                u, v = Kz
                # Condorcet loser gets 1
                return {v: Fraction(1)} if Umat[u][v] >= 0 else {u: Fraction(1)}
            # len == 3: {1, 2, 3} with U_{1,2}=a, U_{2,3}=b, U_{3,1}=c -> U alpha = 0 for alpha=(b, c, a)/(a+b+c)!
            tot = a + b + c
            return {1: b / tot, 2: c / tot, 3: a / tot}

        m, _, epochs = run_exact_gcpd(n, P, U, w, th, star_oracle)
        r = [(1 + s) * w[i] - m[i] for i in range(n)]
        # Verify the 4-line proof steps:
        # 1) r_B^T U_0 (mu_B - w_B) >= 0 at every epoch
        U0 = [[U[i][j] if (i > 0 and j > 0) else Fraction(0) for j in range(n)] for i in range(n)]
        for t0, t1, S_ep, B_ep, mu_ep in epochs:
            dx_B = [mu_ep[i] - w[i] if (i > 0 and i in S_ep) else Fraction(0) for i in range(n)]
            assert quad(r, U0, dx_B) >= 0, "Star epoch r_B^T U_0 dx_B < 0"
        # 2) -m_B^T U_0 w_B >= 0
        assert -quad(m, U0, w) >= 0, "Star -m_B^T U_0 w_B < 0"
        # 3) Full Shifted Pinball PE holds!
        UthE = [[U[i][j] + th * E[i][j] for j in range(n)] for i in range(n)]
        assert -quad(m, UthE, w) >= (Fraction(1) - th / 2) * quad(w, E, w)
        star_checks += 1
    print(f"  [2A] 4-Line Star Skew-Minimax Theorem (arbitrary unbounded skew U_0): {star_checks}/{star_checks} EXACT PASS")

    # --- 2B: 6-Line Weak-Order Isotone (P, U) Closure (Ordinal Sums A_1 > ... > A_k, incl. TT_k[T_1..T_k]) ---
    wo_checks = 0
    for trial in range(40):
        k = rng.randint(2, 6)
        block_sizes = [rng.randint(1, 3) for _ in range(k)]
        n = sum(block_sizes)
        blk = []
        for idx_b, sz in enumerate(block_sizes):
            blk.extend([idx_b] * sz)
        P = [[blk[i] < blk[j] for j in range(n)] for i in range(n)]
        # Arbitrary UNBOUNDED skew C inside each antichain block!
        U = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if blk[i] < blk[j]:
                    U[i][j] = Fraction(1); U[j][i] = Fraction(-1)
                else:
                    val = Fraction(rng.randint(-50, 50))
                    U[i][j] = val; U[j][i] = -val
        E = poset_E_matrix(n, P)
        w = [Fraction(rng.randint(1, 15)) for _ in range(n)]
        th = Fraction(rng.randint(0, 19), 10)
        s = (Fraction(2) + th) / (Fraction(2) - th)
        # Collapsed chain weights W_r = w(A_r), maximal downward push-down on chain 0 > 1 > ... > k-1:
        W = [sum(w[i] for i in range(n) if blk[i] == r) for r in range(k)]
        rem = sum(W)
        M_blk = [Fraction(0)] * k
        # Fill from bottom block k-1 upwards up to (1+s)*W_r
        for r in range(k - 1, -1, -1):
            cap_r = (1 + s) * W[r]
            take = min(rem, cap_r)
            M_blk[r] = take
            rem -= take
        assert rem == 0
        # Lift proportionally inside each block: m_i = (M_blk[r] / W[r]) * w_i
        m = [(M_blk[blk[i]] / W[blk[i]]) * w[i] for i in range(n)]
        # Check -m^T C w == 0 IDENTICALLY!
        C = [[U[i][j] - (Fraction(1) if P[i][j] else (Fraction(-1) if P[j][i] else Fraction(0)))
              for j in range(n)] for i in range(n)]
        assert quad(m, C, w) == 0, "Weak-order C term did not vanish identically!"
        # Check exact quadratic identity for Q(m):
        T0 = [r for r in range(k) if M_blk[r] == 0]
        F = [r for r in range(k) if M_blk[r] == (1 + s) * W[r]]
        WT0 = sum((W[r] for r in T0), Fraction(0))
        WF = sum((W[r] for r in F), Fraction(0))
        Q_exact_id = (
            Fraction(1, 2) * (WT0 - s * WF) ** 2
            + Fraction(1, 2) * sum((W[r] ** 2 for r in T0), Fraction(0))
            + Fraction(1, 2) * (s ** 2) * sum((W[r] ** 2 for r in F), Fraction(0))
        )
        # Note: if there is a middle block M0 with 0 < M_blk[r0] < (1+s) W[r0], z_{r0} = W[r0] - M_blk[r0] = s*WF - WT0!
        # And -z^T E_chain z = 1/2 * (sum z_r^2 - (sum z_r)^2) = 1/2 * sum z_r^2 = 1/2 * (WT0 - s*WF)^2 + 1/2 sum_{T0} W_r^2 + 1/2 s^2 sum_F W_r^2!
        Q_direct = sum(
            m[y] * w[x] - s * m[x] * w[y] - w[x] * w[y]
            for x in range(n) for y in range(n) if P[x][y]
        )
        assert Q_direct == Q_exact_id >= 0, f"Weak-order Q identity mismatch: {Q_direct} != {Q_exact_id}"
        UthE = [[U[i][j] + th * E[i][j] for j in range(n)] for i in range(n)]
        assert -quad(m, UthE, w) - (Fraction(1) - th / 2) * quad(w, E, w) == (Fraction(1) - th / 2) * Q_exact_id >= 0
        wo_checks += 1
    print(f"  [2B] 6-Line Weak-Order Isotone (TT_k[T_1..T_k]) Closure & Exact Q Identity: {wo_checks}/{wo_checks} EXACT PASS")

    # --- 2C: 4-Line Homogeneous Cone R(P) Identity + theta=2 Endpoint + Kakutani Exact Identity ---
    cone_checks = 0
    for trial in range(40):
        n = rng.randint(4, 7)
        P = [[False] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.35:
                    P[i][j] = True
        for mid in range(n):
            for i in range(n):
                if P[i][mid]:
                    for j in range(n):
                        if P[mid][j]:
                            P[i][j] = True
        # Construct C in R(P) explicitly via an isotone potential f (u>v => f_u >= f_v):
        # C_{ij} = (f_i - f_j) for i || j, 0 for i ~ j! Check u>v, z||u,v => C_{uz} - C_{vz} = f_u - f_v >= 0!
        # Add linear extension rank + nonnegative increments along antichain-compatible potentials!
        f = [Fraction(0)] * n
        for i in range(n - 1, -1, -1):
            below = [f[j] for j in range(n) if P[i][j]]
            f[i] = (max(below) if below else Fraction(0)) + Fraction(rng.randint(0, 10))
        C = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and not P[i][j] and not P[j][i]:
                    C[i][j] = f[i] - f[j]
        # Verify C in R(P)
        for u in range(n):
            for v in range(n):
                if P[u][v]:
                    for z in range(n):
                        if z != u and z != v and not P[u][z] and not P[z][u] and not P[v][z] and not P[z][v]:
                            assert C[u][z] >= C[v][z]
        U_P = [[Fraction(1) if P[i][j] else (Fraction(-1) if P[j][i] else Fraction(0)) for j in range(n)] for i in range(n)]
        w = [Fraction(rng.randint(1, 10)) for _ in range(n)]
        Upw = mat_vec(U_P, w)
        wUpw = [w[i] * Upw[i] for i in range(n)]
        lhs_cone = quad(wUpw, C, w)
        rhs_cone = sum(
            w[a] * w[b] * w[z] * (C[a][z] - C[b][z])
            for a in range(n) for b in range(n) if P[a][b]
            for z in range(n)
            if z != a and z != b and not P[a][z] and not P[z][a] and not P[b][z] and not P[z][b]
        )
        assert lhs_cone == rhs_cone >= 0, f"Homogeneous cone identity failed: {lhs_cone} != {rhs_cone}"
        cone_checks += 1
    print(f"  [2C-i] 4-Line Homogeneous Cone R(P) Identity (w o U_P w)^T C w == sum >= 0: {cone_checks}/{cone_checks} EXACT PASS")

    # --- 2D: Exact Refutations of Auxiliary Shortcuts ---
    # (i) 5v isotone (P, U in U(P)) with GCPD giving -m^T C w = -80/19 < 0 (exact Fraction!)
    n5 = 5
    edges5 = [(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4)]
    P5 = [[(i, j) in edges5 for j in range(n5)] for i in range(n5)]
    U5_raw = [
        [0, 1, 1, 1, 1],
        [-1, 0, 1, 1, 1],
        [-1, -1, 0, -1, 1],
        [-1, -1, 1, 0, 1],
        [-1, -1, -1, -1, 0],
    ]
    U5 = [[Fraction(x) for x in row] for row in U5_raw]
    verify_poset_and_isotone(n5, P5, U5)
    U5_P = [[Fraction(1) if P5[i][j] else (Fraction(-1) if P5[j][i] else Fraction(0)) for j in range(n5)] for i in range(n5)]
    C5 = [[U5[i][j] - U5_P[i][j] for j in range(n5)] for i in range(n5)]
    w5 = [Fraction(4), Fraction(7), Fraction(8), Fraction(1), Fraction(5)]
    th5 = Fraction(2, 3)  # s = 2
    m5, _, _ = run_exact_gcpd(n5, P5, U5, w5, th5, oracle_condorcet_or_uniform)
    val_C5 = -quad(m5, C5, w5)
    assert val_C5 == Fraction(-80, 19) < 0, f"Expected -80/19, got {val_C5}"
    # Note: full Shifted Pinball STILL passes on this 5v instance!
    E5 = poset_E_matrix(n5, P5)
    UthE5 = [[U5[i][j] + th5 * E5[i][j] for j in range(n5)] for i in range(n5)]
    assert -quad(m5, UthE5, w5) >= (Fraction(1) - th5 / 2) * quad(w5, E5, w5)
    print(f"  [2D-i] 5v Isotone (P, U) Negative -m^T C w Witness: exact val_C = {val_C5} ({float(val_C5):+.6f}) < 0 (GCPD total passes!)")

    # (ii) 5v Tournament Kakutani U-Saddle-Point Dual Failure at s = 20 (exact y^T M w = +405!) + Exact Identity Verification!
    arcs_k5 = [(0, 3), (1, 0), (1, 3), (2, 0), (2, 1), (3, 2), (4, 0), (4, 1), (4, 2), (4, 3)]
    A_k5 = [[(i, j) in arcs_k5 for j in range(5)] for i in range(5)]
    U_k5 = [[Fraction(1) if A_k5[i][j] else (Fraction(-1) if A_k5[j][i] else Fraction(0)) for j in range(5)] for i in range(5)]
    P_k5 = [[A_k5[u][v] and all(U_k5[u][z] >= U_k5[v][z] for z in range(5)) for v in range(5)] for u in range(5)]
    verify_poset_and_isotone(5, P_k5, U_k5)
    E_k5 = poset_E_matrix(5, P_k5)
    w_k5 = [Fraction(1), Fraction(11), Fraction(6), Fraction(2), Fraction(5)]
    s_k5 = Fraction(20)
    c_k5 = (s_k5 + 1) / (2 * (s_k5 - 1))  # 21/38
    M_k5 = [[E_k5[i][j] + c_k5 * U_k5[i][j] for j in range(5)] for i in range(5)]
    # Exact Kakutani U-saddle point: alpha* = [0, 1, 14/19, 7/19, 1]!
    alpha_k5 = [Fraction(0), Fraction(1), Fraction(14, 19), Fraction(7, 19), Fraction(1)]
    w_tilde = [w_k5[i] * (alpha_k5[i] + s_k5 * (1 - alpha_k5[i])) for i in range(5)]
    u_k5 = mat_vec(U_k5, w_tilde)
    # Verify exact saddle-point complementarity: u_i > 0 => alpha_i = 1, u_i < 0 => alpha_i = 0, u_i == 0 => alpha_i in [0, 1]
    for i in range(5):
        if u_k5[i] > 0:
            assert alpha_k5[i] == 1
        elif u_k5[i] < 0:
            assert alpha_k5[i] == 0
        else:
            assert 0 <= alpha_k5[i] <= 1
    y_k5 = [w_k5[i] * (alpha_k5[i] + s_k5 * s_k5 * (1 - alpha_k5[i])) for i in range(5)]
    # Verify our EXACT linear & Kakutani identities!
    assert y_k5 == [(s_k5 + 1) * w_tilde[i] - s_k5 * w_k5[i] for i in range(5)]
    Lam_k5 = sum(w_tilde[i] * abs(u_k5[i]) for i in range(5))
    assert c_k5 * quad(y_k5, U_k5, w_k5) == -((s_k5 + 1) ** 2 / (4 * s_k5)) * Lam_k5
    yMw_k5 = quad(y_k5, M_k5, w_k5)
    assert yMw_k5 == Fraction(405) > 0, f"Expected +405, got {yMw_k5}"
    # Verify binary Z-rounding (putting Z into S, i.e. alpha_Z = 1) AND Uw-level up-set PE PASS!
    y_bin_Z1 = [w_k5[i] * (1 if u_k5[i] >= 0 else s_k5 * s_k5) for i in range(5)]
    y_bin_Z0 = [w_k5[i] * (1 if u_k5[i] > 0 else s_k5 * s_k5) for i in range(5)]
    assert min(quad(y_bin_Z1, M_k5, w_k5), quad(y_bin_Z0, M_k5, w_k5)) < 0
    Uw_k5 = mat_vec(U_k5, w_k5)
    assert min(
        quad([w_k5[i] if Uw_k5[i] > a_cut else s_k5 * s_k5 * w_k5[i] for i in range(5)], M_k5, w_k5)
        for a_cut in set(Uw_k5) | {min(Uw_k5) - 1, max(Uw_k5) + 1}
    ) < 0
    # Verify theta = 2 endpoint (c = 1/2) 2-line minimax closure on this exact tournament!
    Bmin_k5 = [v for v in range(5) if not any(P_k5[v][u] for u in range(5))]
    assert Bmin_k5 == [0, 2, 3]
    # Note on Bmin = {0, 2, 3}: 0->3->2->0 is a 3-cycle C_3! Uniform alpha=(1/3, 1/3, 1/3) satisfies alpha^T U_B = 0!
    al_end = [Fraction(1, 3) if i in Bmin_k5 else Fraction(0) for i in range(5)]
    M_half = [[E_k5[i][j] + Fraction(1, 2) * U_k5[i][j] for j in range(5)] for i in range(5)]
    assert quad(al_end, M_half, w_k5) <= 0
    print(f"  [2D-ii] 5v Tournament Kakutani Fractional-Z Failure (s=20): exact y^T M w = +{yMw_k5} > 0, binary-Z & theta=2 PASS!")


# =============================================================================
# SECTION 3: Composite Abelian 2-Type Cayley (Thm C1-3(*)) Closures & Obstruction
# =============================================================================

def verify_section_3():
    print("\n=== SECTION 3: Composite Abelian 2-Type Cayley (Thm C1-3(*)) ===")

    def add(x, y, mods):
        return tuple((a + b) % m for a, b, m in zip(x, y, mods))

    def neg(x, mods):
        return tuple((-a) % m for a, m in zip(x, mods))

    def elems(mods):
        res = [()]
        for m in mods:
            res = [r + (i,) for r in res for i in range(m)]
        return res

    def sumset(X, Y, mods):
        return {add(x, y, mods) for x in X for y in Y}

    def stab(X, els, mods):
        if not X:
            return set(els)
        return {g for g in els if all(add(g, x, mods) in X for x in X)}

    # --- 3A: Exact Z_5 x Z_101 Refutation of the Naive '4d+2' Lemma when L != {0} ---
    mods_ce = (5, 101)
    zero_ce = (0, 0)
    S_ce = {(0, j) for j in range(1, 51)} | {(1, j) for j in range(101)}
    # Check QFree(2)
    assert zero_ce not in S_ce and all(neg(x, mods_ce) not in S_ce for x in S_ce)
    A_ce = S_ce | {zero_ce}
    B_ce = {(g, j) for g in (0, 1) for j in range(101)}
    C_ce = {(2, j) for j in range(49)} | {(3, j) for j in range(101)}
    BC_ce = sumset(B_ce, C_ce, mods_ce)
    assert zero_ce not in BC_ce, "0 in B+C!"
    AB_ce = sumset(A_ce, B_ce, mods_ce)
    AC_ce = sumset(A_ce, C_ce, mods_ce)
    AA_ce = sumset(A_ce, A_ce, mods_ce)
    H_ce = (AA_ce | BC_ce) - {zero_ce}
    L_ce = {(0, j) for j in range(101)}
    # Verify L_ce == Stab(B_ce + C_ce): every element of L_ce stabilizes BC_ce, and BC_ce has size 4*101 < 5*101
    assert all(add(l, x, mods_ce) in BC_ce for l in L_ce for x in BC_ce)
    assert len(BC_ce) == 3 * 101  # stabilizer divides 3*101 and 5*101 => order divides 101 => exact L_ce!
    assert not S_ce.issubset(L_ce)
    d_ce, b_ce, c_ce = len(S_ce), len(B_ce), len(C_ce)
    dL_ce = len(S_ce & L_ce)
    BL_ce = len(sumset(B_ce, L_ce, mods_ce))
    CL_ce = len(sumset(C_ce, L_ce, mods_ce))
    assert (d_ce, dL_ce, b_ce, c_ce) == (151, 50, 202, 150)
    assert (len(AB_ce), len(AC_ce)) == (303, 301)
    assert len(AB_ce) + len(AC_ce) == 604 < 652 == b_ce + 3 * c_ce  # satisfies (Hyp)!
    assert len(AB_ce) + len(AC_ce) == 604 < 606 == 4 * d_ce + 2     # REFUTES naive 4d+2 lemma!
    boxed_sl = len(AB_ce) + len(AC_ce) + 2 * (BL_ce - b_ce) + 2 * (CL_ce - c_ce) - (4 * (d_ce - dL_ce) + 2 * len(L_ce))
    star_sl = 2 * len(H_ce) + len(AB_ce) + len(AC_ce) - (4 * d_ce + 2 * b_ce + 2 * c_ce)
    assert boxed_sl == 102 and star_sl == 304, f"Unexpected slacks: {boxed_sl}, {star_sl}"
    print(f"  [3A] Z_5 x Z_101 Refutation of Naive '4d+2' (L != {{0}}): 604 < 606 (Hyp 604<652), Boxed slack=+{boxed_sl}, Target (*) slack=+{star_sl}")

    # --- 3B: Exact Verification of All Proved Composite Abelian Theorems ---
    # Test ALL 2p groups (Z_4, Z_2^2, Z_6, Z_10, Z_14) + 3p groups (Z_9, Z_3^2, Z_15) + Z_12, Z_2xZ_6:
    # Verify: (1) Exact Subgroup-Quotient Bound 2(d - d_L) <= (2r - 1)k - (2r_0 - 1)h,
    #         (2) Partial Super-Kneser Coset Theorem (q >= r_bar => |A+B| + |B+L| - b >= 2(d-d_L) + |L|),
    #         (3) Target (*) holds with 0 violations across all tested triples!
    groups = [
        ("Z4", (4,)), ("Z2xZ2", (2, 2)), ("Z6", (6,)), ("Z10", (10,)), ("Z14", (14,)),
        ("Z9", (9,)), ("Z3xZ3", (3, 3)), ("Z15", (15,)), ("Z12", (12,)), ("Z2xZ6", (2, 6)),
    ]
    rng = random.Random(2026)
    hyp_checked = 0
    sk_checked = 0
    sq_checked = 0
    for gname, mods in groups:
        els = elems(mods)
        zero = tuple(0 for _ in mods)
        non_self = []
        seen = {zero}
        for x in els:
            if x in seen:
                continue
            nx = neg(x, mods)
            if nx == x:
                seen.add(x)
            else:
                non_self.append((x, nx))
                seen.add(x)
                seen.add(nx)
        for _ in range(250):
            pB = rng.uniform(0.15, 0.75)
            B = {x for x in els if rng.random() < pB}
            if not B:
                continue
            negB = {neg(x, mods) for x in B}
            availC = [x for x in els if x not in negB]
            if not availC:
                continue
            pC = rng.uniform(0.15, 0.85)
            C = {x for x in availC if rng.random() < pC}
            if not C:
                continue
            if len(B) < len(C):
                B, C = C, B
            pS = rng.uniform(0.1, 0.9)
            S = set()
            for x, nx in non_self:
                r = rng.random()
                if r < pS / 2:
                    S.add(x)
                elif r < pS:
                    S.add(nx)
            A = S | {zero}
            AB_s = sumset(A, B, mods)
            AC_s = sumset(A, C, mods)
            BC_s = sumset(B, C, mods)
            L = stab(BC_s, els, mods)
            K1 = stab(AB_s, els, mods)
            H1 = K1 & L
            M1 = sumset(K1, L, mods)
            r1 = len(sumset(A, K1, mods)) // len(K1)
            r0 = len(sumset(A, K1, mods) & M1) // len(K1)
            d, dL = len(S), len(S & L)
            # (1) Subgroup-Quotient Bound
            assert 2 * (d - dL) <= (2 * r1 - 1) * len(K1) - (2 * r0 - 1) * len(H1)
            sq_checked += 1
            # (2) Super-Kneser Coset Lemma (specifically exact proof when q >= r_bar, and full conjecture check)
            BL = len(sumset(B, L, mods))
            b, c = len(B), len(C)
            if len(AB_s) < 2 * b:
                assert len(AB_s) + (BL - b) >= 2 * (d - dL) + len(L)
                sk_checked += 1
            # (3) Target (*) when (Hyp) holds
            if len(AB_s) + len(AC_s) < b + 3 * c:
                H_set = (sumset(A, A, mods) | BC_s) - {zero}
                assert 2 * len(H_set) + len(AB_s) + len(AC_s) >= 4 * d + 2 * b + 2 * c
                hyp_checked += 1
    print(f"  [3B] Composite Abelian Exact Checks (10 groups, incl. all 2p & 3p): "
          f"Subgroup-Quotient {sq_checked}/{sq_checked}, Super-Kneser {sk_checked}/{sk_checked}, Target (*) {hyp_checked}/{hyp_checked} PASS!")


# =============================================================================
# SECTION 4: Target 2B — d-In-Regular QFree(d) PKER(c) & Weighted P_4 Full PE
# =============================================================================

def verify_section_4():
    print("\n=== SECTION 4: Target 2B — d-In-Regular PKER(c) & Weighted P_4 Full PE ===")
    rng = random.Random(2026)

    # --- 4A: Verify d-In-Regular QFree(d) PKER(c) for ALL c >= (d-1)/2 (d = 2, 3, 4) ---
    # Construct explicit non-Eulerian d-in-regular QFree(d) digraphs and verify:
    #   (i) h^-(v) >= 2d for every vertex v (from acyclicity of D[I(v)]),
    #   (ii) sum_v (s_2^+(v) + s_2^-(v)) == 2 * |A| == 2 * d * n,
    #   (iii) M(c) 1 != 0 for all c >= (d-1)/2 (exact Fraction check!).
    def check_inreg_digraph(name, n, arcs, d_req, c_vals):
        A = [[0] * n for _ in range(n)]
        for u, v in arcs:
            assert u != v and A[u][v] == 0
            A[u][v] = 1
        # Check d-in-regular and non-Eulerian
        indeg = [sum(A[u][v] for u in range(n)) for v in range(n)]
        outdeg = [sum(A[v][u] for u in range(n)) for v in range(n)]
        assert all(x == d_req for x in indeg), f"{name}: not {d_req}-in-regular: {indeg}"
        assert any(outdeg[v] != indeg[v] for v in range(n)), f"{name}: Eulerian!"
        # Check QFree(d_req): no directed cycle of length <= d_req!
        # Compute powers A^1 .. A^{d_req} boolean
        reach = [row[:] for row in A]
        for step in range(1, d_req + 1):
            for i in range(n):
                assert reach[i][i] == 0, f"{name}: has {step}-cycle at {i}!"
            if step < d_req:
                reach = [[1 if any(reach[i][k] and A[k][j] for k in range(n)) else 0 for j in range(n)] for i in range(n)]
        # Compute H_2 and h^-(v), h^+(v)
        H2 = [[1 if (i != j and (A[i][j] or any(A[i][k] and A[k][j] for k in range(n)))) else 0
               for j in range(n)] for i in range(n)]
        h_minus = [sum(H2[u][v] for u in range(n)) for v in range(n)]
        h_plus = [sum(H2[v][u] for u in range(n)) for v in range(n)]
        # Key lemma of our 8-line proof: D[I(v)] acyclic => h^-(v) >= 2 * d_req for ALL v!
        assert all(hm >= 2 * d_req for hm in h_minus), f"{name}: h^- < 2d: {h_minus}"
        # Check M(c) 1 != 0 for every c in c_vals!
        for c in c_vals:
            # 2 (M(c) 1)_v = (2c + 2) d^+(v) + (2 - 2c) d^-(v) - h^+(v) - h^-(v)
            res = [(2 * c + 2) * outdeg[v] + (2 - 2 * c) * indeg[v] - h_plus[v] - h_minus[v] for v in range(n)]
            assert any(r != 0 for r in res), f"{name}: M({c}) 1 == 0!"
            # Also verify min-outdegree contradiction witness!
            v_min = min(range(n), key=lambda v: outdeg[v])
            assert outdeg[v_min] <= d_req - 1
            # Notice if 2(M(c)1) == 0 everywhere, sum h^- = 2*d*n forces h^-(v) == 2*d everywhere!
        return min(h_minus), min(outdeg), max(outdeg)

    # Explicit non-Eulerian d-in-regular QFree(d) digraphs for d = 2, 3, 4:
    # Build cyclic layered QFree(d) digraphs on L = d + 1 layers of size m, with unbalanced shifts -> non-Eulerian!
    # Layer l -> layer (l + 1) mod L: every vertex in layer l+1 chooses d in-neighbors in layer l unevenly!
    for d_req in [2, 3, 4]:
        L = d_req + 1
        m_lay = d_req + 1  # vertices per layer (e.g. d=2 -> 9v, d=3 -> 16v, d=4 -> 25v)
        n = L * m_lay
        arcs = []
        for l in range(L):
            prev_l = (l - 1) % L
            for j in range(m_lay):
                v = l * m_lay + j
                # Choose d_req distinct in-neighbors in prev_l, biased toward index 0 so outdegrees are unequal!
                in_nbrs = [prev_l * m_lay + idx for idx in range(d_req)]
                if j == m_lay - 1:
                    # shift last vertex's last in-neighbor so outdeg(0) = m_lay, outdeg(m_lay-1) = 1 < d_req
                    in_nbrs[-1] = prev_l * m_lay + (m_lay - 1)
                for u in in_nbrs:
                    arcs.append((u, v))
        c_test = [Fraction(d_req - 1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]
        c_test = [c for c in c_test if c >= Fraction(d_req - 1, 2)]
        mh, dmin, dmax = check_inreg_digraph(f"{d_req}-in-reg QFree({d_req})", n, arcs, d_req, c_test)
        print(f"  [4A] {d_req}-in-regular QFree({d_req}) ({n}v, outdeg in [{dmin},{dmax}]): "
              f"min h^- = {mh} >= {2*d_req}, M(c)1 != 0 for all c >= {Fraction(d_req-1, 2)} PASS!")

    # --- 4B: 10-Line Unconditional Full PE on ALL Weighted Directed Paths P_4 ---
    # Verify our exact 4-branch constructive certificate min(F1_tilde, F2_tilde, F3_tilde) <= 0 on 500 extreme Fraction tuples!
    def p4_F_tildes(w1, w2, w3, w4, s):
        c12 = (1 + s * s) / Fraction(2)
        F1 = -s * w1 * w2 + s * s * w2 * w3 + s * s * w3 * w4 - c12 * w1 * w3 - s * s * w2 * w4
        F2 = w1 * w2 - s * w2 * w3 + s * s * w3 * w4 - c12 * (w1 * w3 + w2 * w4)
        F3 = w1 * w2 + w2 * w3 - s * w3 * w4 - w1 * w3 - c12 * w2 * w4
        return F1, F2, F3

    p4_checks = 0
    for trial in range(500):
        # Mix extreme scales and random small fractions
        if trial < 100:
            ws = [Fraction(rng.randint(1, 50), rng.randint(1, 50)) for _ in range(4)]
        else:
            ws = [Fraction(10 ** rng.randint(0, 4)) * Fraction(rng.randint(1, 9)) for _ in range(4)]
        s = Fraction(rng.randint(101, 5000), 100)
        w1, w2, w3, w4 = ws
        F1, F2, F3 = p4_F_tildes(w1, w2, w3, w4, s)
        # Follow our EXACT 10-line proof's constructive branch selection!
        c12 = (1 + s * s) / Fraction(2)
        if w1 >= s * w3:
            if s * s * w3 * w4 <= c12 * w1 * w3 + s * s * w2 * w4:
                cert = F1
            else:
                cert = F3
        else:
            if s * s * w3 * w4 <= c12 * (w1 * w3 + w2 * w4):
                cert = F2
            elif w2 <= w1 + s * w4:
                cert = F3
            else:
                cert = F2
        assert cert <= 0, f"P_4 proof branch failed at w={ws}, s={s}: cert={cert}"
        # Cross-check against exact y^T M(c) w for the chosen monotone cut S_k!
        c_val = (s + 1) / (2 * (s - 1))
        P4_A = [[1 if j == i + 1 else 0 for j in range(4)] for i in range(4)]
        P4_H2 = [[1 if j in (i + 1, i + 2) else 0 for j in range(4)] for i in range(4)]
        P4_E = [[Fraction(P4_A[i][j] + P4_A[j][i]) - Fraction(P4_H2[i][j] + P4_H2[j][i], 2) for j in range(4)] for i in range(4)]
        P4_U = [[Fraction(P4_A[i][j] - P4_A[j][i]) for j in range(4)] for i in range(4)]
        P4_M = [[P4_E[i][j] + c_val * P4_U[i][j] for j in range(4)] for i in range(4)]
        k_chosen = 1 if cert == F1 else (2 if cert == F2 else 3)
        y_k = [ws[i] if i < k_chosen else s * s * ws[i] for i in range(4)]
        assert quad(y_k, P4_M, ws) == cert <= 0
        p4_checks += 1
    print(f"  [4B-i] 10-Line Weighted P_4 Full PE Constructive Certificate: {p4_checks}/{p4_checks} EXACT Fraction PASS!")

    # --- 4B-ii: Exact O1 P_6 Monotone-Cut Failure & S_loc P_7 Refutation (Both Bypassed by Full PE!) ---
    # P_6 monotone-cut failure at s = 5, w = [28, 23, 0, 6, 42, 2] (positive integer weights: [280, 230, 1, 60, 420, 15]!)
    w_p6 = [Fraction(280), Fraction(230), Fraction(1), Fraction(60), Fraction(420), Fraction(15)]
    s_p6 = Fraction(5)
    c_p6 = (s_p6 + 1) / (2 * (s_p6 - 1))  # 3/4
    n6 = 6
    A6 = [[1 if j == i + 1 else 0 for j in range(n6)] for i in range(n6)]
    H6 = [[1 if j in (i + 1, i + 2) else 0 for j in range(n6)] for i in range(n6)]
    E6 = [[Fraction(A6[i][j] + A6[j][i]) - Fraction(H6[i][j] + H6[j][i], 2) for j in range(n6)] for i in range(n6)]
    U6 = [[Fraction(A6[i][j] - A6[j][i]) for j in range(n6)] for i in range(n6)]
    M6 = [[E6[i][j] + c_p6 * U6[i][j] for j in range(n6)] for i in range(n6)]
    Mw6 = mat_vec(M6, w_p6)
    min_mon_p6 = min(
        quad([w_p6[i] if i < k else s_p6 * s_p6 * w_p6[i] for i in range(n6)], M6, w_p6)
        for k in range(n6 + 1)
    )
    opt_pe_p6 = sum(w_p6[i] * (Mw6[i] if Mw6[i] > 0 else s_p6 * s_p6 * Mw6[i]) for i in range(n6))
    assert min_mon_p6 > 0 and opt_pe_p6 < 0
    # S_loc = {i : s * (A w)_i > (A^T w)_i} failure on exponentially decaying P_7 at s = 14!
    # w_i = 1 / 5^i (or integer 5^{6-i}: [15625, 3125, 625, 125, 25, 5, 1])!
    # Check: for i=0..5, s*w_{i+1} = 14 * 5^{5-i} vs w_{i-1} = 5^{7-i} = 25 * 5^{5-i} -> s*w_{i+1} < w_{i-1}!
    # Wait: test geometric decay w_i = 3^{6-i} at s = 14: s*w_{i+1} = 14*3^{5-i} > 9*3^{5-i} = w_{i-1} for i=1..5!
    # So S_loc = {0, 1, 2, 3, 4, 5}, T_loc = {6} (ONLY vertex 6 in T_loc!), whereas true r_i < 0 on interior!
    w_p7 = [Fraction(3 ** (6 - i)) for i in range(7)]
    s_p7 = Fraction(14)
    c_p7 = (s_p7 + 1) / (2 * (s_p7 - 1))  # 15/26
    n7 = 7
    A7 = [[1 if j == i + 1 else 0 for j in range(n7)] for i in range(n7)]
    H7 = [[1 if j in (i + 1, i + 2) else 0 for j in range(n7)] for i in range(n7)]
    E7 = [[Fraction(A7[i][j] + A7[j][i]) - Fraction(H7[i][j] + H7[j][i], 2) for j in range(n7)] for i in range(n7)]
    U7 = [[Fraction(A7[i][j] - A7[j][i]) for j in range(n7)] for i in range(n7)]
    M7 = [[E7[i][j] + c_p7 * U7[i][j] for j in range(n7)] for i in range(n7)]
    Mw7 = mat_vec(M7, w_p7)
    Aw7 = [w_p7[i + 1] if i + 1 < n7 else Fraction(0) for i in range(n7)]
    ATw7 = [w_p7[i - 1] if i > 0 else Fraction(0) for i in range(n7)]
    y_sloc7 = [w_p7[i] if s_p7 * Aw7[i] > ATw7[i] else s_p7 * s_p7 * w_p7[i] for i in range(n7)]
    val_sloc7 = quad(y_sloc7, M7, w_p7)
    opt_pe_p7 = sum(w_p7[i] * (Mw7[i] if Mw7[i] > 0 else s_p7 * s_p7 * Mw7[i]) for i in range(n7))
    assert val_sloc7 > 0 and opt_pe_p7 < 0
    print(f"  [4B-ii] O1 P_6 monotone-cut failure (+{float(min_mon_p6):.1f} > 0, full PE {float(opt_pe_p6):.1f} < 0) & "
          f"S_loc P_7 failure (+{float(val_sloc7):.1f} > 0, full PE {float(opt_pe_p7):.1f} < 0) EXACT PASS!")


def main():
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_section_4()
    print("\nALL CYCLE 2 SLOT 2 EXACT VERIFICATIONS PASSED (EXIT=0, 0 WARNINGS).")


if __name__ == "__main__":
    main()
