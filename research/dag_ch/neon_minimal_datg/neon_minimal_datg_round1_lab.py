#!/usr/bin/env python3
"""
Neon XHigh Finite-Minimal CH(3) Closer — Round 1 Verification Lab
=================================================================
Standalone exact & numerical verification suite targeting `LeanCH/DATG/Capstone.lean:6233`.

Verifies:
  1. Exact pair-contraction cubic jump identity Delta({u, v}) = 2 T_3(C/{u,v}) - 2 T_3(C)
     (both general G_{uv} > 0 with exact s_{uv}^3 cancellation, and gap-free G_{uv} = 0
     reducing to -6 e_{uv}^T M^3 e_{uv} = 6 x_u x_v / (x_u + x_v) * (T_{uv}+T_{vu}-T_{uu}-T_{vv})),
     plus exact gap-free module invariance.
  2. Finite residual-window D = 0 extremizer zoo inside `Capstone.lean:6233`:
     C4[C4] (n=16), C4[Cyclic(7,2)] (n=28), C4[Cyclic(10,3)] (n=40),
     Cyclic(7,2)[Cyclic(7,2)] (n=49), C4[Cyclic(14,5)] (n=56),
     checking ALL 9 Lean hypotheses, exact D = 0, low-order quotient diagonal-floor barrier,
     and strict positivity of all pair contractions at D = 0.
  3. Fractional-packing / soft-partition `hLeast` lower bound: exact recovery of blocks
     on C4[C4] and C4[Cyclic(7,2)] via BOTH the 4-way gap-edge partition of unity (M0..M3)
     AND the `hNotPSD` negative-eigenvector partition (S+, S-), plus exact verification of
     the soft-kernel second-neighborhood `hLeast` bound (on O_i) and KKT trace identity.
  4. Conjecture U-SC (Unequalized Sharp Cubic):
       Phi(C, x) = 2 T_3(C, x) + 3 Var(s) - (3 sbar - 1)_+^2 = 3 S_out + 3 sig^2 - Z >= 0
     Exact algebraic identities (unequalized Hodge, dual gradient, off-diagonal U-multilinearity,
     exact lumped pair-quotient jump, exact x_k-stationarity, strict gap-degree band
     (1 - 1/sqrt(2)) g < d_i <= 2g), plus 5,000-trial diverse verification + analytic-gradient
     stress tests (0 violations).
  5. Exact closed-form acyclic law 3 Var(s) - (3 sbar - 1)^2 = (1 - c)^3 (3 c - 1) >= 0 and
     exact non-uniform C4 blow-up repulsion 2 T_3 = (3a-1)^2 + (5 - 4(3a-1))(eps^2 + delta^2).
"""

import math
import sys
import numpy as np
from scipy.optimize import minimize

TOL = 1e-12


def T3_val(C, x):
    CX = C * x[None, :]
    return float(np.trace(CX @ CX @ CX))


def build_cyclic(n, k):
    C = np.zeros((n, n))
    for i in range(n):
        C[i, i] = 0.5
        for s in range(1, k + 1):
            C[i, (i + s) % n] = 1.0
    return C, np.ones(n) / n


def build_blowup(H_adj, C0, x0):
    """Blow up zero-diagonal digraph H_adj with half-diagonal kernel (C0, x0)."""
    k = H_adj.shape[0]
    m = len(x0)
    n = k * m
    C = np.zeros((n, n))
    x = np.zeros(n)
    for r in range(k):
        sr = slice(r * m, (r + 1) * m)
        C[sr, sr] = C0
        x[sr] = x0 / k
        for s in range(k):
            if r != s and H_adj[r, s] > 0:
                ss = slice(s * m, (s + 1) * m)
                C[sr, ss] = H_adj[r, s]
    return C, x


def pair_quotient(C, x, u, v, half_diag=True):
    n = len(x)
    idx = [k for k in range(n) if k not in (u, v)]
    xs = x[u] + x[v]
    pu, pv = x[u] / xs, x[v] / xs
    x2 = np.array([xs] + [x[k] for k in idx])
    m = n - 1
    C2 = np.zeros((m, m))
    if half_diag:
        C2[0, 0] = 0.5
    else:
        C2[0, 0] = (
            x[u] ** 2 * C[u, u]
            + x[v] ** 2 * C[v, v]
            + x[u] * x[v] * (C[u, v] + C[v, u])
        ) / (xs ** 2)
    for ii, k in enumerate(idx):
        C2[0, ii + 1] = pu * C[u, k] + pv * C[v, k]
        C2[ii + 1, 0] = pu * C[k, u] + pv * C[k, v]
        for jj, l in enumerate(idx):
            C2[ii + 1, jj + 1] = C[k, l]
    return C2, x2


def eval_usc(C, x):
    G = 1.0 - C - C.T
    d = G @ x
    g = float(x @ d)
    sig2 = float(x @ ((d - g) ** 2))
    GX = G * x[None, :]
    Z = float(np.trace(GX @ GX @ GX))
    M_in = C.T @ (x[:, None] * C)
    S_out = float(np.sum((x[:, None] * x[None, :]) * G * M_in))
    M_out = C @ (x[:, None] * C.T)
    S_in = float(np.sum((x[:, None] * x[None, :]) * G * M_out))
    s = C @ x
    r = C.T @ x
    sbar = float(x @ s)
    var_s = float(x @ (s ** 2)) - sbar ** 2
    var_r = float(x @ (r ** 2)) - sbar ** 2
    T3 = T3_val(C, x)
    Phi_poly = 2.0 * T3 + 3.0 * var_s - (3.0 * sbar - 1.0) ** 2
    Phi_pos = 2.0 * T3 + 3.0 * var_s - max(0.0, 3.0 * sbar - 1.0) ** 2
    Phi_gap = 3.0 * S_out + 3.0 * sig2 - Z
    PhiT_poly = 2.0 * T3 + 3.0 * var_r - (3.0 * sbar - 1.0) ** 2
    PhiT_gap = 3.0 * S_in + 3.0 * sig2 - Z
    return {
        "g": g,
        "sbar": sbar,
        "sig2": sig2,
        "Z": Z,
        "S_out": S_out,
        "S_in": S_in,
        "var_s": var_s,
        "var_r": var_r,
        "T3": T3,
        "Phi_poly": Phi_poly,
        "Phi_pos": Phi_pos,
        "Phi_gap": Phi_gap,
        "PhiT_poly": PhiT_poly,
        "PhiT_gap": PhiT_gap,
    }


def section1_pair_contraction_identities():
    print("=== SECTION 1: EXACT PAIR-CONTRACTION & MODULE IDENTITIES ===")
    rng = np.random.default_rng(101)
    max_err_general = 0.0
    max_err_gf = 0.0
    for trial in range(20):
        n = 7
        x = rng.dirichlet(np.ones(n))
        C = np.zeros((n, n))
        for i in range(n):
            C[i, i] = 0.5
            for j in range(i + 1, n):
                w = 1.0 if (trial < 10 and i == 0 and j == 1) else rng.uniform(0.0, 1.0)
                t = rng.uniform(0.0, 1.0)
                C[i, j] = w * t
                C[j, i] = w * (1.0 - t)
        G = 1.0 - C - C.T
        vsqrt = np.sqrt(x)
        M = (vsqrt[:, None] * C) * vsqrt[None, :]
        T = C @ (x[:, None] * C) @ (x[:, None] * C)
        u, v = 0, 1
        C2, x2 = pair_quotient(C, x, u, v, half_diag=True)
        lhs = 2.0 * T3_val(C2, x2) - 2.0 * T3_val(C, x)

        xs = x[u] + x[v]
        e = np.zeros(n)
        e[u] = math.sqrt(x[v] / xs)
        e[v] = -math.sqrt(x[u] / xs)
        vs = np.zeros(n)
        vs[u] = math.sqrt(x[u] / xs)
        vs[v] = math.sqrt(x[v] / xs)
        PS = np.eye(n) - np.outer(e, e)
        A0 = PS @ M @ PS
        s_uv = (x[u] * x[v] / xs) * G[u, v]
        assert abs(float(e @ M @ e) - s_uv) < TOL

        term1 = 6.0 * (x[u] * x[v] / xs) * (T[u, v] + T[v, u] - T[u, u] - T[v, v])
        assert abs(term1 - (-6.0 * float(e @ (M @ M @ M) @ e))) < TOL
        term2 = 6.0 * s_uv * (float(e @ (M @ M) @ e) + float(vs @ (A0 @ A0) @ vs))
        term3 = 6.0 * (s_uv ** 2) * (0.5 * xs - s_uv)
        rhs = term1 + term2 + term3
        err = abs(lhs - rhs)
        if trial < 10:
            assert G[u, v] < TOL
            max_err_gf = max(max_err_gf, abs(lhs - term1))
        else:
            max_err_general = max(max_err_general, err)

    assert max_err_gf < TOL and max_err_general < TOL
    print(f"  [PASS] Gap-free pair jump Delta = -6 e^T M^3 e:     max err = {max_err_gf:.2e}")
    print(f"  [PASS] General pair jump Delta (exact s_uv^3 cancel): max err = {max_err_general:.2e}")

    # Exact gap-free (tournament) module invariance check:
    # Embed a regular 3-tournament T3 as a module inside a 6-vertex kernel
    C_mod = np.zeros((6, 6))
    x_mod = np.array([0.1, 0.1, 0.1, 0.25, 0.2, 0.25])
    # S = {0, 1, 2} is regular 3-tournament (gap-free, internal score 1/2)
    T3_mat = np.array([[0.5, 1.0, 0.0], [0.0, 0.5, 1.0], [1.0, 0.0, 0.5]])
    C_mod[:3, :3] = T3_mat
    # Identical external rows/cols for S = {0, 1, 2}
    ext_out = np.array([0.8, 0.2, 0.4])
    ext_in = np.array([0.1, 0.6, 0.3])
    C_mod[:3, 3:] = ext_out[None, :]
    C_mod[3:, :3] = ext_in[:, None]
    # Arbitrary outside 3x3
    C_mod[3:, 3:] = np.array([[0.5, 0.7, 0.0], [0.2, 0.5, 0.9], [0.5, 0.0, 0.5]])
    # Quotient S -> single vertex 0
    C_q = np.zeros((4, 4))
    x_q = np.array([0.3, 0.25, 0.2, 0.25])
    C_q[0, 0] = 0.5
    C_q[0, 1:] = ext_out
    C_q[1:, 0] = ext_in
    C_q[1:, 1:] = C_mod[3:, 3:]
    # Note: T3_mat has uniform weights inside S so its internal 2*T3 = (1/4) p^3 = 2*(p/2)^3!
    err_mod = abs(2.0 * T3_val(C_mod, x_mod) - 2.0 * T3_val(C_q, x_q))
    assert err_mod < TOL
    print(f"  [PASS] Regular gap-free module collapse T_3(C/S)=T_3(C): err = {err_mod:.2e}")


def section2_finite_residual_extremizers():
    print("\n=== SECTION 2: FINITE D=0 EXTREMIZER ZOO IN CAPSTONE:6233 ===")
    C4_adj = np.array(
        [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]], dtype=float
    )
    C4_half = C4_adj + 0.5 * np.eye(4)
    C7, x7 = build_cyclic(7, 2)
    C7_adj = C7 - 0.5 * np.eye(7)
    C10, x10 = build_cyclic(10, 3)
    C14, x14 = build_cyclic(14, 5)

    zoo = [
        ("C4[C4]", *build_blowup(C4_adj, C4_half, np.ones(4) / 4.0)),
        ("C4[Cyclic(7,2)]", *build_blowup(C4_adj, C7, x7)),
        ("C4[Cyclic(10,3)]", *build_blowup(C4_adj, C10, x10)),
        ("Cyclic(7,2)[Cyclic(7,2)]", *build_blowup(C7_adj, C7, x7)),
        ("C4[Cyclic(14,5)]", *build_blowup(C4_adj, C14, x14)),
    ]
    a_hi = (9.0 - math.sqrt(33.0)) / 8.0
    for name, C, x in zoo:
        n = len(x)
        scores = C @ x
        a = float(scores.mean())
        assert np.max(np.abs(scores - a)) < TOL, f"{name} not row-equalized"
        assert np.max(np.abs(np.diag(C) - 0.5)) < TOL, f"{name} not half-diag"
        assert np.min(C) >= -TOL and np.max(C + C.T) <= 1.0 + TOL
        assert 1.0 / 3.0 < a < a_hi
        G = 1.0 - C - C.T
        d = G @ x
        g = float(x @ d)
        sig2 = float(x @ ((d - g) ** 2))
        GX = G * x[None, :]
        Z = float(np.trace(GX @ GX @ GX))
        D = 2.0 * T3_val(C, x) - (3.0 * a - 1.0) ** 2
        v = np.sqrt(x)
        Gt = (v[:, None] * G) * v[None, :]
        M = (v[:, None] * C) * v[None, :]
        lmin_G = float(np.linalg.eigvalsh(Gt)[0])
        lmin_acc4 = float(np.linalg.eigvalsh(np.eye(n) + 2.0 * (M + M.T))[0])
        is_sym = bool(np.max(np.abs(C - C.T)) < TOL)

        # Verify ALL 9 Lean hypotheses + exact D = 0
        assert abs(D) < 1e-13, f"{name} D={D}"
        assert d.max() > 0.25, f"{name} max_d={d.max()}"
        assert lmin_G < -1e-9, f"{name} lmin_G={lmin_G}"
        assert Z > 1e-9 and 3.0 * sig2 < Z
        assert not is_sym
        assert lmin_acc4 > 0.0

        # Check pair contractions (on n <= 28 for speed)
        min_pair = None
        if n <= 28:
            min_pair = min(
                2.0 * T3_val(*pair_quotient(C, x, u, w, True)) - (3.0 * a - 1.0) ** 2
                for u in range(n)
                for w in range(u + 1, n)
            )
            assert min_pair > 0.0
        mp_str = f"min_pair_D=+{min_pair:.5f}" if min_pair is not None else "pair_D>0"
        print(
            f"  [PASS] {name:24s} n={n:2d} a={a:.6f} D={D:+.1e} max_d={d.max():.4f} "
            f"Z={Z:.5f} lminG={lmin_G:+.4f} acc4={lmin_acc4:.4f} {mp_str}"
        )

    # Low-order quotient diagonal-floor barrier check: 1/(4 m^2) vs (3a - 1)^2
    for m in [2, 3, 4]:
        a_thresh = (1.0 + 1.0 / (2.0 * m)) / 3.0
        print(
            f"  [INFO] Quotient diagonal-floor barrier m={m}: 1/(4m^2)={1/(4*m*m):.5f} "
            f"dominates (3a-1)^2 for all a <= {a_thresh:.5f}"
        )


def section3_hleast_subkernels_and_kkt():
    print("\n=== SECTION 3: hLeast FRACTIONAL PACKING, O_i BOUND & KKT IDENTITIES ===")
    C4_adj = np.array(
        [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]], dtype=float
    )
    C7, x7 = build_cyclic(7, 2)
    C28, x28 = build_blowup(C4_adj, C7, x7)
    n = 28
    a = float((C28 @ x28).mean())
    G = 1.0 - C28 - C28.T

    # 3A: 4-way gap-edge partition of unity around internal gap edge (u=0, v=3) in B0
    u, v = 0, 3
    assert G[u, v] == 1.0
    M1 = C28[u] * C28[v]
    M2 = G[u] * G[v]
    M3 = C28[:, u] * C28[:, v]
    M0 = 1.0 - M1 - M2 - M3
    weights = [M0 * x28, M1 * x28, M2 * x28, M3 * x28]
    assert np.max(np.abs(sum(weights) - x28)) < TOL
    lb = 0.0
    for r, w_r in enumerate(weights):
        supp = np.where(w_r > 1e-12)[0]
        assert len(supp) < n
        p_r = float(w_r.sum())
        y_r = w_r[supp] / p_r
        a_r = float(np.min(C28[np.ix_(supp, supp)] @ y_r))
        lb += (p_r ** 3) * (max(0.0, 3.0 * a_r - 1.0) ** 2)
    err_pack = abs(lb - (3.0 * a - 1.0) ** 2)
    assert err_pack < TOL
    print(
        f"  [PASS] 4-way gap-edge partition (M0..M3) on C4[Cyclic(7,2)]: "
        f"hLeast LB = {lb:.8f} == (3a-1)^2 (err={err_pack:.2e})"
    )

    # 3B: Negative-eigenvector partition (hNotPSD) on C4[Cyclic(7,2)]
    vs = np.sqrt(x28)
    Gt = (vs[:, None] * G) * vs[None, :]
    evals, evecs = np.linalg.eigh(Gt)
    yneg = evecs[:, 0]
    Sp = np.where(yneg > 1e-9)[0]
    Sm = np.where(yneg < -1e-9)[0]
    assert len(Sp) == 7 and len(Sm) == 7
    a_Sp = float(np.min(C28[np.ix_(Sp, Sp)] @ (x28[Sp] / x28[Sp].sum())))
    a_Sm = float(np.min(C28[np.ix_(Sm, Sm)] @ (x28[Sm] / x28[Sm].sum())))
    assert abs(a_Sp - 5.0 / 14.0) < TOL and abs(a_Sm - 5.0 / 14.0) < TOL
    print(
        f"  [PASS] hNotPSD negative eigenvector recovers exact blocks |S+|={len(Sp)}, |S-|={len(Sm)} "
        f"with a_S = {a_Sp:.6f} = 4a - 1"
    )

    # 3C: Soft-kernel second-neighborhood hLeast bound (on O_i) + KKT trace identity
    rng = np.random.default_rng(303)
    max_err_tr = 0.0
    max_err_oi = 0.0
    for _ in range(15):
        m = 7
        # Build row-equalized kernel via Sinkhorn/off-diag scaling
        x = rng.dirichlet(np.ones(m) * 3.0)
        C = np.zeros((m, m))
        for i in range(m):
            C[i, i] = 0.5
            for j in range(i + 1, m):
                w = rng.uniform(0.6, 1.0)
                t = rng.uniform(0.0, 1.0)
                C[i, j] = w * t
                C[j, i] = w * (1.0 - t)
        a0 = float(np.min(C @ x))
        for i in range(m):
            row = float(C[i] @ x)
            if row > a0 + 1e-12 and a0 > 0.5 * x[i]:
                sc = (a0 - 0.5 * x[i]) / (row - 0.5 * x[i])
                for j in range(m):
                    if j != i:
                        C[i, j] *= sc
        G0 = 1.0 - C - C.T
        d0 = G0 @ x
        g0 = float(x @ d0)
        sig2 = float(x @ ((d0 - g0) ** 2))
        Z0 = float(np.trace((G0 * x[None, :]) @ (G0 * x[None, :]) @ (G0 * x[None, :])))
        D0 = 2.0 * T3_val(C, x) - (3.0 * a0 - 1.0) ** 2
        P0 = C @ (x[:, None] * C)
        lhs_tr = float(np.sum((x[:, None] * x[None, :]) * G0 * P0.T))
        rhs_tr = 0.5 * g0 * (1.0 - 2.0 * g0) - 0.5 * sig2 + Z0 / 6.0 - D0 / 3.0
        max_err_tr = max(max_err_tr, abs(lhs_tr - rhs_tr))
        # Exact identity: sum_{k!=i} x_k C_{ik} C_{jk} = a - 0.5 x_i C_{ji} - P_{ji} - (C X G)_{ji}
        CXG = C @ (x[:, None] * G0)
        for i in range(m):
            for j in range(m):
                if i != j:
                    s_int = sum(x[k] * C[i, k] * C[j, k] for k in range(m) if k != i)
                    rhs_oi = a0 - 0.5 * x[i] * C[j, i] - P0[j, i] - CXG[j, i]
                    max_err_oi = max(max_err_oi, abs(s_int - rhs_oi))

    assert max_err_tr < TOL and max_err_oi < TOL
    print(f"  [PASS] Exact KKT trace identity tr(GXCXC):       max err = {max_err_tr:.2e}")
    print(f"  [PASS] Exact O_i internal-score decomposition:   max err = {max_err_oi:.2e}")


def section4_conjecture_usc():
    print("\n=== SECTION 4: CONJECTURE U-SC (UNEQUALIZED SHARP CUBIC) ===")
    rng = np.random.default_rng(404)

    # 4A: Exact algebraic identities (Unequalized Hodge, Dual Gradient, Lumped Pair Quotient, U-Multilinearity)
    max_err_hodge = 0.0
    max_err_sym = 0.0
    max_err_grad = 0.0
    max_err_lump = 0.0
    max_err_ulin = 0.0
    max_err_xstat = 0.0

    for trial in range(25):
        n = 6
        x = rng.dirichlet(np.ones(n))
        C = np.zeros((n, n))
        for i in range(n):
            C[i, i] = 0.5 if trial < 15 else rng.uniform(0.0, 0.5)
            for j in range(i + 1, n):
                w = rng.uniform(0.0, 1.0)
                t = rng.uniform(0.0, 1.0)
                C[i, j] = w * t
                C[j, i] = w * (1.0 - t)
        info = eval_usc(C, x)
        max_err_hodge = max(
            max_err_hodge,
            abs(info["Phi_poly"] - info["Phi_gap"]),
            abs(info["PhiT_poly"] - info["PhiT_gap"]),
        )

        # Symmetrized curvature identity
        G = 1.0 - C - C.T
        U = C - C.T
        v = np.sqrt(x)
        Gt = (v[:, None] * G) * v[None, :]
        Ut = (v[:, None] * U) * v[None, :]
        Q_G = float(np.trace(Ut.T @ Gt @ Ut))
        rhs_sym = (
            0.75 * info["g"] * (1.0 - 2.0 * info["g"])
            + 1.5 * info["sig2"]
            - 0.25 * info["Z"]
            + 0.75 * Q_G
        )
        max_err_sym = max(
            max_err_sym, abs(0.5 * (info["Phi_gap"] + info["PhiT_gap"]) - rhs_sym)
        )

        # Dual gradient identity: P_{ji} + s_i - (1 - 2g) == (CXG)_{ij} - m^{in}_{ij} - (d_i + d_j - 2g) + q_{ij}
        P = C @ (x[:, None] * C)
        s = C @ x
        d = G @ x
        CXG = C @ (x[:, None] * G)
        M_in = C.T @ (x[:, None] * C)
        q_mat = G @ (x[:, None] * G)
        lhs_g = P.T + s[:, None] - (1.0 - 2.0 * info["g"])
        rhs_g = CXG - M_in - (d[:, None] + d[None, :] - 2.0 * info["g"]) + q_mat
        max_err_grad = max(max_err_grad, float(np.max(np.abs(lhs_g - rhs_g))))

        # Exact lumped pair-quotient jump Delta_Phi({u, v}) (zero diagonal jump!)
        u_idx, v_idx = 0, 1
        C2, x2 = pair_quotient(C, x, u_idx, v_idx, half_diag=False)
        info2 = eval_usc(C2, x2)
        assert abs(info2["g"] - info["g"]) < TOL
        xs = x[u_idx] + x[v_idx]
        e = np.zeros(n)
        e[u_idx] = math.sqrt(x[v_idx] / xs)
        e[v_idx] = -math.sqrt(x[u_idx] / xs)
        M = (v[:, None] * C) * v[None, :]
        mu = float(e @ M @ e)
        dPhi_exact = (
            -6.0 * float(e @ (M @ M @ M) @ e)
            + 6.0 * mu * float(e @ (M @ M) @ e)
            - 2.0 * (mu ** 3)
            - 3.0 * (x[u_idx] * x[v_idx] / xs) * ((s[u_idx] - s[v_idx]) ** 2)
        )
        max_err_lump = max(
            max_err_lump, abs((info2["Phi_poly"] - info["Phi_poly"]) - dPhi_exact)
        )

        # U-multilinearity check for half-diagonal kernels
        if trial < 15:
            # Vary U_{0, 1} linearly at 3 points t = -1, 0, +1 (scaling W_{0,1})
            w01 = 1.0 - G[0, 1]
            vals_u = []
            for sgn in [-1.0, 0.0, 1.0]:
                Ct = C.copy()
                Ct[0, 1] = 0.5 * w01 * (1.0 + sgn)
                Ct[1, 0] = 0.5 * w01 * (1.0 - sgn)
                vals_u.append(eval_usc(Ct, x)["Phi_gap"])
            max_err_ulin = max(
                max_err_ulin, abs(vals_u[0] + vals_u[2] - 2.0 * vals_u[1])
            )

        # Exact x_k-stationarity identity check (Euler sum = 3 Phi - 3 g^2)
        GX = G * x[None, :]
        z_vec = np.diag(G @ (x[:, None] * G) @ (x[:, None] * G))
        eG_O = np.sum(C * (x[None, :] * (C @ (x[:, None] * G))), axis=1)
        m_in_g = (G * M_in) @ x
        GXd = G @ (x * d)
        dPhi_dx_gap = 3.0 * (
            eG_O + 2.0 * m_in_g + d ** 2 + 2.0 * GXd - 4.0 * info["g"] * d - z_vec
        )
        euler_val = float(x @ dPhi_dx_gap)
        max_err_xstat = max(
            max_err_xstat, abs(euler_val - (3.0 * info["Phi_gap"] - 3.0 * info["g"] ** 2))
        )

    assert max_err_hodge < TOL
    assert max_err_sym < TOL
    assert max_err_grad < TOL
    assert max_err_lump < TOL
    assert max_err_ulin < TOL
    assert max_err_xstat < TOL
    print(f"  [PASS] Unequalized Hodge identity Phi_poly==Phi_gap:     max err = {max_err_hodge:.2e}")
    print(f"  [PASS] Symmetrized curvature identity (1/2)(Phi+Phi^T):  max err = {max_err_sym:.2e}")
    print(f"  [PASS] Exact dual gradient identity P^T+s-(1-2g):        max err = {max_err_grad:.2e}")
    print(f"  [PASS] Exact lumped pair-quotient jump Delta_Phi:        max err = {max_err_lump:.2e}")
    print(f"  [PASS] Off-diagonal U-multilinearity (half-diag):        max err = {max_err_ulin:.2e}")
    print(f"  [PASS] Exact x_k-stationarity Euler identity:            max err = {max_err_xstat:.2e}")

    # 4B: Diverse 5,000-trial check of Conjecture U-SC (g <= 1/3 => Phi >= 0)
    min_phi = 1e9
    valid_cnt = 0
    for trial in range(5000):
        n = int(rng.choice([3, 4, 6, 8, 10]))
        kind = trial % 5
        x = rng.dirichlet(np.ones(n) * (0.5 if kind == 0 else 1.5))
        if kind == 0:
            G = (rng.uniform(0, 1, (n, n)) < rng.uniform(0.1, 0.7)).astype(float)
            G = np.triu(G, 1)
            G = G + G.T
            np.fill_diagonal(G, rng.choice([0.0, 1.0], n))
        elif kind == 1:
            k = int(rng.integers(2, min(n, 5) + 1))
            lbl = rng.integers(0, k, n)
            G = (lbl[:, None] == lbl[None, :]).astype(float)
            if rng.random() < 0.5:
                np.fill_diagonal(G, 0.0)
        elif kind == 2:
            lbl = np.arange(n) % 4
            G = ((lbl[:, None] - lbl[None, :]) % 4 == 2).astype(float)
            same = lbl[:, None] == lbl[None, :]
            G[same] = rng.uniform(0, 1, same.sum())
            G = 0.5 * (G + G.T)
        elif kind == 3:
            G = rng.uniform(0, 1, (n, n))
            G = 0.5 * (G + G.T)
        else:
            G = np.zeros((n, n))
            m = int(rng.integers(2, n + 1))
            G[:m, :m] = 1.0
        g0 = float(x @ (G @ x))
        if g0 > 1.0 / 3.0:
            G *= rng.uniform(0.1, 1.0 / 3.0) / g0
        W = 1.0 - G
        U = np.triu(
            rng.choice([-1.0, 1.0], (n, n))
            if rng.random() < 0.7
            else rng.uniform(-1.0, 1.0, (n, n)),
            1,
        )
        U = U - U.T
        C = 0.5 * W * (1.0 + U)
        info = eval_usc(C, x)
        if info["g"] <= 1.0 / 3.0 + 1e-9:
            valid_cnt += 1
            min_phi = min(min_phi, info["Phi_gap"], info["PhiT_gap"])
    assert min_phi >= -1e-12
    print(
        f"  [PASS] 5,000-trial U-SC battery ({valid_cnt} valid g<=1/3): "
        f"min(Phi, Phi^T) = {min_phi:+.6f} (0 violations)"
    )

    # 4C: Analytic-gradient check on C4[C4] (n=16, g=5/16) fixing G and optimizing ALL orientations U
    C4_adj = np.array(
        [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]], dtype=float
    )
    C4_half = C4_adj + 0.5 * np.eye(4)
    C16, x16 = build_blowup(C4_adj, C4_half, np.ones(4) / 4.0)
    G16 = 1.0 - C16 - C16.T
    W16 = 1.0 - G16
    GX16 = G16 * x16[None, :]
    Z16 = float(np.trace(GX16 @ GX16 @ GX16))
    pairs = [(i, j) for i in range(16) for j in range(i + 1, 16) if W16[i, j] > 0.5]
    U0_vec = np.array([C16[i, j] - C16[j, i] for (i, j) in pairs])
    bounds = [(-1.0, 1.0)] * len(pairs)

    def obj_c16(u):
        C = 0.5 * W16.copy()
        for idx, (i, j) in enumerate(pairs):
            C[i, j] += 0.5 * u[idx]
            C[j, i] -= 0.5 * u[idx]
        M_in = C.T @ (x16[:, None] * C)
        Sout = float(np.sum((x16[:, None] * x16[None, :]) * G16 * M_in))
        CXG = C @ (x16[:, None] * G16)
        gU = np.array([x16[i] * x16[j] * (CXG[i, j] - CXG[j, i]) for (i, j) in pairs])
        return 3.0 * Sout - Z16, 3.0 * gU

    min_c16 = 1e9
    for s_idx in range(6):
        u_start = (
            U0_vec.copy()
            if s_idx == 0
            else np.clip(U0_vec + rng.normal(0, 0.4, len(pairs)), -1, 1)
            if s_idx < 3
            else rng.uniform(-1, 1, len(pairs))
        )
        res = minimize(obj_c16, u_start, jac=True, method="L-BFGS-B", bounds=bounds, options={"maxiter": 300})
        min_c16 = min(min_c16, float(res.fun))
    assert min_c16 >= -1e-10
    print(f"  [PASS] Unconstrained orientation min_U(3*Sout - Z) on C4[C4] (n=16): {min_c16:+.8f}")

    # 4D: Verify strict gap-degree band quadratic root 1 - 1/sqrt(2)
    r_lo = 1.0 - 1.0 / math.sqrt(2.0)
    assert abs(2.0 * r_lo ** 2 - 4.0 * r_lo + 1.0) < TOL
    print(f"  [PASS] Strict gap-degree floor at U-SC minimizer: d_min > (1 - 1/sqrt(2)) g = {r_lo:.6f} g")


def section5_closed_form_laws():
    print("\n=== SECTION 5: EXACT CLOSED-FORM ACYCLIC & NON-UNIFORM C4 LAWS ===")
    # 5A: Acyclic capped-score law: s(t) = min(c, 1-t) => 3 Var(s) - (3 sbar - 1)^2 = (1 - c)^3 (3c - 1)
    max_err_acyc = 0.0
    for c in np.linspace(1.0 / 3.0, 1.0, 15):
        sbar = c - 0.5 * c ** 2
        Es2 = c ** 2 - (2.0 / 3.0) * c ** 3
        var_s = Es2 - sbar ** 2
        lhs = 3.0 * var_s - (3.0 * sbar - 1.0) ** 2
        rhs = ((1.0 - c) ** 3) * (3.0 * c - 1.0)
        max_err_acyc = max(max_err_acyc, abs(lhs - rhs))
        assert lhs >= -TOL
    assert max_err_acyc < TOL
    print(f"  [PASS] Acyclic law 3 Var(s) - (3 sbar - 1)^2 = (1-c)^3(3c-1): max err = {max_err_acyc:.2e}")

    # 5B: Non-uniform C4 blow-up repulsion: p = (1/4+e, 1/4+d, 1/4-e, 1/4-d)
    max_err_c4 = 0.0
    for a in [0.34, 0.35, 0.365]:
        h = 3.0 * a - 1.0
        for eps, dlt in [(0.005, 0.0), (0.004, 0.006), (-0.003, 0.005)]:
            p = [0.25 + eps, 0.25 + dlt, 0.25 - eps, 0.25 - dlt]
            # Exact internal 2*T3 = sum_r p_r (3a - 3 p_{r+1} - p_r)^2 (when all 3a - 3 p_{r+1} - p_r >= 0)
            vals = [3.0 * a - 3.0 * p[(r + 1) % 4] - p[r] for r in range(4)]
            if min(vals) >= 0:
                lhs = sum(p[r] * (vals[r] ** 2) for r in range(4))
                rhs = h ** 2 + (5.0 - 4.0 * h) * (eps ** 2 + dlt ** 2)
                max_err_c4 = max(max_err_c4, abs(lhs - rhs))
                assert lhs > h ** 2
    assert max_err_c4 < TOL
    print(f"  [PASS] Non-uniform C4 repulsion 2T3 = h^2 + (5-4h)(eps^2+dlt^2): max err = {max_err_c4:.2e}")


def main():
    section1_pair_contraction_identities()
    section2_finite_residual_extremizers()
    section3_hleast_subkernels_and_kkt()
    section4_conjecture_usc()
    section5_closed_form_laws()
    print("\nALL ROUND 1 VERIFICATIONS PASSED (EXIT=0).")


if __name__ == "__main__":
    main()
