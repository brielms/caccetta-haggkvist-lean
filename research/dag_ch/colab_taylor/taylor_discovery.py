"""
Colab GPU (A100/L4) Taylor-Expansion & Finite Cubic-Tensor Identity Discovery Engine for CH(3).

Runs 4 surgical discovery engines across TIGHT (P = 1), LEGAL_HARD (sinkless/dense-wheel primes, P > 1),
and ILLEGAL_P_LT_1 (triangle-containing oriented graphs with P < 1):
  Engine 1: Resolvent / Spectral-Trace / Walk Power-Series Taylor Coefficients (k = 1..14)
  Engine 2: Finite Noncommutative Word & Hadamard-Cubic 3-Tensor Identity Discovery (modulo A^2 o A^T = 0)
  Engine 3: GPU PyTorch Analytic Potential Taylor Learner f(u) = sum c_k u^k & Bivariate Psi(x, y)
  Engine 4: Vertex-Wise Cubic Tensor Inequalities (tight on ALL vertices of C_{3d+1}^{1..d} & C_4^{o k})
"""
import time
from fractions import Fraction
import numpy as np
import scipy.optimize as opt
import torch

from corpus_builder import build_corpus


def fmt_rat(x: float, max_den: int = 10000) -> str:
    f = Fraction(float(x)).limit_denominator(max_den)
    if abs(float(f) - x) < 1e-6:
        return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else f"{f.numerator}"
    return f"{x:.6f}"


def compute_engine1_features(g: dict) -> tuple[list[str], np.ndarray]:
    """Resolvent, walk-trace, normalized-trace, and spectral power-series features (k = 0..12)."""
    A = g["A"]
    p = g["p"]
    P = g["P"]
    n = g["n"]
    nu = p / P
    Dp = np.diag(p)
    Dnu = np.diag(nu)
    F = np.ones((n, n)) - np.eye(n) - A - A.T

    M_p = Dp @ A       # weighted adjacency (trace k = weighted k-cycles)
    M_nu = Dnu @ A     # normalized weighted adjacency
    Q = 3.0 * M_p      # threshold-scaled operator

    names = []
    vals = []

    # 1. Pure walk traces tr((D_p A)^k) and tr((D_nu A)^k) for k = 3..12 (k=1,2 are 0 for all oriented)
    Mp_pow = M_p @ M_p
    Mnu_pow = M_nu @ M_nu
    for k in range(3, 13):
        Mp_pow = Mp_pow @ M_p
        Mnu_pow = Mnu_pow @ M_nu
        names.append(f"tr((DpA)^{k})")
        vals.append(float(np.trace(Mp_pow)))
        names.append(f"tr((DnuA)^{k})")
        vals.append(float(np.trace(Mnu_pow)))

    # 2. Bilinear walk moments: p^T (A D_p)^k p and nu^T (A D_nu)^k nu for k = 0..10
    v_p = p.copy()
    v_nu = nu.copy()
    for k in range(0, 11):
        names.append(f"pT(ADp)^{k}p")
        vals.append(float(p @ v_p))
        names.append(f"nuT(ADnu)^{k}nu")
        vals.append(float(nu @ v_nu))
        v_p = A @ (p * v_p)
        v_nu = A @ (nu * v_nu)

    # 3. Scaled resolvent & log-det Taylor evaluations at s in {0.5, 1.0, 2.0, 3.0}
    # Note: log det(I + s Dp A) = sum_{k>=1} (-1)^{k-1}/k * s^k tr((Dp A)^k)
    eigs_M = np.linalg.eigvals(M_p)
    eigs_Mnu = np.linalg.eigvals(M_nu)
    for s in [1.0, 2.0, 3.0]:
        ld_p = float(np.sum(np.log(1.0 + s * eigs_M)).real)
        ld_nu = float(np.sum(np.log(1.0 + s * eigs_Mnu)).real)
        names.append(f"logdet(I+{int(s)}DpA)")
        vals.append(ld_p)
        names.append(f"logdet(I+{int(s)}DnuA)")
        vals.append(ld_nu)

    # 4. Constant 1 and P-1 (for reference/offset)
    names.append("1")
    vals.append(1.0)
    names.append("P-1")
    vals.append(P - 1.0)
    names.append("P^2-1")
    vals.append(P * P - 1.0)
    names.append("nuT_F_nu")
    vals.append(float(nu @ F @ nu))
    names.append("pT_F_p")
    vals.append(float(p @ F @ p))

    return names, np.array(vals, dtype=np.float64)


def compute_engine2_features(g: dict) -> tuple[list[str], np.ndarray]:
    """
    Rich finite noncommutative word + Hadamard-cubic 3-tensor DATG basis.
    All features are polynomial/rational in (A, A^T, F, D_p) — completely independent of n!
    """
    A = g["A"]
    AT = A.T
    p = g["p"]
    P = g["P"]
    n = g["n"]
    nu = p / P
    F = np.ones((n, n)) - np.eye(n) - A - AT
    I = np.eye(n)

    # Shorthands for 1-step vectors (in p and in nu)
    Ap = A @ p
    ATp = AT @ p
    Fp = F @ p
    Anu = A @ nu
    ATnu = AT @ nu
    Fnu = F @ nu

    # 2-step matrices (weighted by D_p and D_nu)
    # A D_p A = T + W + R where T=(ADpA)oA (transitive), W=(ADpA)oF (open 2-path), R=(ADpA)oAT (3-cycles, =0 if legal!)
    ADpA = (A * p[None, :]) @ A
    ADpAT = (A * p[None, :]) @ AT
    ATDpA = (AT * p[None, :]) @ A
    ATDpAT = (AT * p[None, :]) @ AT

    T_p = ADpA * A
    W_p = ADpA * F
    R_p = ADpA * AT      # IDENTICALLY ZERO ON EVERY LEGAL GRAPH!

    # Normalized (nu) 2-step matrices — scale-invariant with respect to P!
    ADnuA = (A * nu[None, :]) @ A
    ADnuAT = (A * nu[None, :]) @ AT
    ATDnuA = (AT * nu[None, :]) @ A

    T_nu = ADnuA * A
    W_nu = ADnuA * F
    R_nu = ADnuA * AT

    # Common-neighbor decompositions (symmetric matrices)
    Sout_A = ADnuAT * A
    Sout_F = ADnuAT * F
    Sin_A = ATDnuA * A
    Sin_F = ATDnuA * F

    feats = {}
    # Scalar moments of p and nu
    feats["1"] = 1.0
    feats["P"] = P
    feats["P2"] = P * P
    feats["p2"] = float(np.sum(p ** 2))
    feats["p3"] = float(np.sum(p ** 3))
    feats["p4"] = float(np.sum(p ** 4))
    feats["nu2"] = float(np.sum(nu ** 2))
    feats["nu3"] = float(np.sum(nu ** 3))
    feats["nu4"] = float(np.sum(nu ** 4))

    # Degree-2 and Degree-3 vertex-wise p/nu moments
    feats["pT_F_p"] = float(p @ Fp)
    feats["nuT_F_nu"] = float(nu @ Fnu)
    feats["sum_p_ATp"] = float(p @ ATp)
    feats["sum_p_ATp2"] = float(np.sum(p * ATp * ATp))
    feats["sum_p_Ap_ATp"] = float(np.sum(p * Ap * ATp))
    feats["sum_p_Fp2"] = float(np.sum(p * Fp * Fp))
    feats["sum_p2_ATp"] = float(np.sum(p * p * ATp))
    feats["sum_p2_Fp"] = float(np.sum(p * p * Fp))

    feats["sum_nu_ATnu2"] = float(np.sum(nu * ATnu * ATnu))
    feats["sum_nu_Anu_ATnu"] = float(np.sum(nu * Anu * ATnu))
    feats["sum_nu_Fnu2"] = float(np.sum(nu * Fnu * Fnu))
    feats["sum_nu2_ATnu"] = float(np.sum(nu * nu * ATnu))
    feats["sum_nu2_Anu"] = float(np.sum(nu * nu * Anu))
    feats["sum_nu_Anu2"] = float(np.sum(nu * Anu * Anu))

    # Degree-4 vertex-wise moments
    feats["sum_nu_ATnu3"] = float(np.sum(nu * ATnu ** 3))
    feats["sum_nu_Anu3"] = float(np.sum(nu * Anu ** 3))
    feats["sum_nu_Anu2_ATnu"] = float(np.sum(nu * Anu * Anu * ATnu))
    feats["sum_nu_Anu_ATnu2"] = float(np.sum(nu * Anu * ATnu * ATnu))
    feats["sum_nu2_ATnu2"] = float(np.sum(nu * nu * ATnu * ATnu))
    feats["sum_nu2_Anu2"] = float(np.sum(nu * nu * Anu * Anu))
    feats["sum_nu2_Anu_ATnu"] = float(np.sum(nu * nu * Anu * ATnu))
    feats["sum_nu3_ATnu"] = float(np.sum(nu ** 3 * ATnu))
    feats["sum_nu3_Anu"] = float(np.sum(nu ** 3 * Anu))

    # Noncommutative 2-step & 3-step contractions (both p and nu!)
    feats["pT_ADpA_p"] = float(p @ ADpA @ p)
    feats["pT_ADpAT_p"] = float(p @ ADpAT @ p)
    feats["pT_ATDpA_p"] = float(p @ ATDpA @ p)
    feats["nuT_ADnuA_nu"] = float(nu @ ADnuA @ nu)
    feats["nuT_ADnuAT_nu"] = float(nu @ ADnuAT @ nu)
    feats["nuT_ATDnuA_nu"] = float(nu @ ATDnuA @ nu)

    # Hadamard-cubic 3-tensor contractions (THE EXACT TRIANGLE-FREE SPLITTING!)
    feats["pT_Tp_p"] = float(p @ T_p @ p)
    feats["pT_Wp_p"] = float(p @ W_p @ p)
    feats["pT_Rp_p"] = float(p @ R_p @ p)  # = tr((D_p A)^3), ZERO ON ALL LEGAL!
    feats["nuT_Tnu_nu"] = float(nu @ T_nu @ nu)
    feats["nuT_Wnu_nu"] = float(nu @ W_nu @ nu)
    feats["nuT_Rnu_nu"] = float(nu @ R_nu @ nu)  # = tr((D_nu A)^3), ZERO ON ALL LEGAL!

    # Quadratic / quartic Hadamard tensor norms (sum_{ij} nu_i nu_j X_{ij}^2)
    feats["nu_Tnu_sq"] = float(nu @ (T_nu * T_nu) @ nu)
    feats["nu_Wnu_sq"] = float(nu @ (W_nu * W_nu) @ nu)
    feats["nu_Rnu_sq"] = float(nu @ (R_nu * R_nu) @ nu)
    feats["nu_SoutA_nu"] = float(nu @ Sout_A @ nu)
    feats["nu_SoutF_nu"] = float(nu @ Sout_F @ nu)
    feats["nu_SinA_nu"] = float(nu @ Sin_A @ nu)
    feats["nu_SinF_nu"] = float(nu @ Sin_F @ nu)
    feats["nu_SoutA_sq"] = float(nu @ (Sout_A * Sout_A) @ nu)
    feats["nu_SoutF_sq"] = float(nu @ (Sout_F * Sout_F) @ nu)
    feats["nu_SinA_sq"] = float(nu @ (Sin_A * Sin_A) @ nu)
    feats["nu_SinF_sq"] = float(nu @ (Sin_F * Sin_F) @ nu)

    # Higher 4-cycle and 4-walk noncommutative traces in D_nu A and D_nu AT
    M = np.diag(nu) @ A
    MT = np.diag(nu) @ AT
    M2 = M @ M
    MT2 = MT @ MT
    feats["tr_M4"] = float(np.trace(M2 @ M2))
    feats["tr_M2MT2"] = float(np.trace(M2 @ MT2))
    feats["tr_MMTMMT"] = float(np.trace((M @ MT) @ (M @ MT)))
    feats["tr_M3MT"] = float(np.trace((M2 @ M) @ MT))
    feats["tr_M5"] = float(np.trace((M2 @ M2) @ M))
    feats["tr_M3MT2"] = float(np.trace((M2 @ M) @ MT2))
    feats["tr_M2MTMMT"] = float(np.trace(M2 @ MT @ M @ MT))

    # 3-step bilinear forms
    feats["nuT_ADnuA_DnuA_nu"] = float(nu @ (ADnuA * nu[None, :]) @ A @ nu)
    feats["nuT_ADnuA_DnuAT_nu"] = float(nu @ (ADnuA * nu[None, :]) @ AT @ nu)
    feats["nuT_ADnuAT_DnuA_nu"] = float(nu @ (ADnuAT * nu[None, :]) @ A @ nu)
    feats["nuT_ATDnuA_DnuA_nu"] = float(nu @ (ATDnuA * nu[None, :]) @ A @ nu)

    # Side-agent style cubic interaction: sum_i nu_i * (ADnuAT nu)_i, max_i (B D_p B^T p)_i, etc.
    v_out2 = ADnuAT @ nu
    v_in2 = ATDnuA @ nu
    v_2step = ADnuA @ nu
    feats["sum_nu_vout2_sq"] = float(np.sum(nu * v_out2 * v_out2))
    feats["sum_nu_vin2_sq"] = float(np.sum(nu * v_in2 * v_in2))
    feats["sum_nu_v2step_sq"] = float(np.sum(nu * v_2step * v_2step))
    feats["sum_nu_vout2_ATnu"] = float(np.sum(nu * v_out2 * ATnu))
    feats["sum_nu_v2step_ATnu"] = float(np.sum(nu * v_2step * ATnu))
    feats["sum_nu_v2step_Anu"] = float(np.sum(nu * v_2step * Anu))

    # Hadamard-cubic vertex row sums: T_nu nu and W_nu nu
    Tnu_v = T_nu @ nu
    Wnu_v = W_nu @ nu
    feats["sum_nu_Tnu_sq"] = float(np.sum(nu * Tnu_v * Tnu_v))
    feats["sum_nu_Wnu_sq"] = float(np.sum(nu * Wnu_v * Wnu_v))
    feats["sum_nu_Tnu_Wnu"] = float(np.sum(nu * Tnu_v * Wnu_v))
    feats["sum_nu_Tnu_ATnu"] = float(np.sum(nu * Tnu_v * ATnu))
    feats["sum_nu_Wnu_ATnu"] = float(np.sum(nu * Wnu_v * ATnu))

    # 3-step Hadamard contractions: nu^T (T_nu D_nu A) nu, nu^T (W_nu D_nu A) nu
    feats["nuT_Tnu_DnuA_nu"] = float(nu @ (T_nu * nu[None, :]) @ A @ nu)
    feats["nuT_Wnu_DnuA_nu"] = float(nu @ (W_nu * nu[None, :]) @ A @ nu)
    feats["nuT_Tnu_DnuAT_nu"] = float(nu @ (T_nu * nu[None, :]) @ AT @ nu)
    feats["nuT_Wnu_DnuAT_nu"] = float(nu @ (W_nu * nu[None, :]) @ AT @ nu)

    # Exact cubic-log / entropy-like terms
    feats["H_nu"] = float(-np.sum(nu * np.log(nu)))
    # Notice: H_nu is NOT blowup-invariant (grows with log n), so keep separate or exclude from blowup-invariant basis!
    del feats["H_nu"]

    names = list(feats.keys())
    vals = np.array([feats[k] for k in names], dtype=np.float64)
    return names, vals


def solve_separating_lp(names, X_tight, X_legal, X_illegal, label: str,
                        exclude_cols=None, require_tight_zero: bool = True,
                        l1_reg: float = 1e-3):
    """
    Find sparse vector c such that:
      X_tight @ c == 0  (if require_tight_zero) else >= 0
      X_legal @ c >= 0
      X_illegal @ c <= -margin_i  (maximize minimum separation normalized by 1 - P or constant!)
    Using HiGHS exact LP with L1 sparsity to surface clean rational Taylor coefficients!
    """
    keep = [j for j, nm in enumerate(names) if exclude_cols is None or nm not in exclude_cols]
    sub_names = [names[j] for j in keep]
    Xt = X_tight[:, keep]
    Xl = X_legal[:, keep]
    Xi = X_illegal[:, keep]
    d = len(keep)

    # First inspect exact tight nullspace dimension
    u, s, vt = np.linalg.svd(Xt, full_matrices=True)
    tol = 1e-9 * max(1.0, s[0])
    rank_t = int(np.sum(s > tol))
    print(f"\n=== [{label}] features={d}, TIGHT={Xt.shape[0]} (rank={rank_t}, nullity={d - rank_t}), "
          f"LEGAL={Xl.shape[0]}, ILLEGAL={Xi.shape[0]} ===", flush=True)

    # Variables: [c_pos (d), c_neg (d), margin (1)] where c = c_pos - c_neg, ||c||_1 <= 1
    # Maximize margin - l1_reg * sum(c_pos + c_neg)  subject to:
    #   Xt @ c == 0 (or >= 0)
    #   Xl @ c >= 0
    #   Xi @ c + margin <= 0  (for every illegal graph!)
    #   sum(c_pos + c_neg) <= 1
    n_var = 2 * d + 1
    obj = np.zeros(n_var)
    obj[:2 * d] = l1_reg
    obj[2 * d] = -1.0  # maximize margin

    # Inequality constraints A_ub @ x <= b_ub
    rows_ub = []
    rhs_ub = []
    # -Xl @ (c_pos - c_neg) <= 0
    A_leg = np.zeros((Xl.shape[0], n_var))
    A_leg[:, :d] = -Xl
    A_leg[:, d:2 * d] = Xl
    rows_ub.append(A_leg)
    rhs_ub.append(np.zeros(Xl.shape[0]))

    # Xi @ (c_pos - c_neg) + margin <= 0
    A_ill = np.zeros((Xi.shape[0], n_var))
    A_ill[:, :d] = Xi
    A_ill[:, d:2 * d] = -Xi
    A_ill[:, 2 * d] = 1.0
    rows_ub.append(A_ill)
    rhs_ub.append(np.zeros(Xi.shape[0]))

    # ||c||_1 <= 1
    A_norm = np.zeros((1, n_var))
    A_norm[0, :2 * d] = 1.0
    rows_ub.append(A_norm)
    rhs_ub.append(np.array([1.0]))

    A_eq = None
    b_eq = None
    if require_tight_zero:
        A_eq = np.zeros((Xt.shape[0], n_var))
        A_eq[:, :d] = Xt
        A_eq[:, d:2 * d] = -Xt
        b_eq = np.zeros(Xt.shape[0])
    else:
        A_t = np.zeros((Xt.shape[0], n_var))
        A_t[:, :d] = -Xt
        A_t[:, d:2 * d] = Xt
        rows_ub.append(A_t)
        rhs_ub.append(np.zeros(Xt.shape[0]))

    A_ub = np.vstack(rows_ub)
    b_ub = np.concatenate(rhs_ub)
    bounds = [(0.0, None)] * (2 * d) + [(None, None)]

    res = opt.linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        print(f"  LP status: {res.message}", flush=True)
        return None
    c = res.x[:d] - res.x[d:2 * d]
    margin = float(res.x[2 * d])
    max_t = float(np.max(np.abs(Xt @ c)))
    min_l = float(np.min(Xl @ c))
    max_i = float(np.max(Xi @ c))
    print(f"  SEPARATION margin={margin:.6e} | max|TIGHT|={max_t:.2e} | min(LEGAL)={min_l:.6e} | max(ILLEGAL)={max_i:.6e}", flush=True)

    # Normalize by largest abs coefficient to read clean rationals!
    if np.max(np.abs(c)) > 1e-12:
        c_norm = c / np.max(np.abs(c))
        nz = [(sub_names[j], c_norm[j]) for j in range(d) if abs(c_norm[j]) > 1e-5]
        nz.sort(key=lambda t: -abs(t[1]))
        print(f"  Nonzero terms ({len(nz)}):", flush=True)
        for nm, val in nz[:20]:
            print(f"    {val:+11.6f}  ({fmt_rat(val):>12s})  *  {nm}", flush=True)

        # If margin > 1e-9, run a second L1-sparsification pass fixing margin >= 0.5 * margin!
        if margin > 1e-9:
            obj2 = np.zeros(2 * d)
            obj2[:] = 1.0
            A_leg2 = np.hstack([-Xl, Xl])
            A_ill2 = np.hstack([Xi, -Xi])
            b_ill2 = -np.full(Xi.shape[0], 0.25 * margin)
            A_ub2 = np.vstack([A_leg2, A_ill2])
            b_ub2 = np.concatenate([np.zeros(Xl.shape[0]), b_ill2])
            A_eq2 = np.hstack([Xt, -Xt]) if require_tight_zero else None
            b_eq2 = np.zeros(Xt.shape[0]) if require_tight_zero else None
            if not require_tight_zero:
                A_ub2 = np.vstack([A_ub2, np.hstack([-Xt, Xt])])
                b_ub2 = np.concatenate([b_ub2, np.zeros(Xt.shape[0])])
            res2 = opt.linprog(obj2, A_ub=A_ub2, b_ub=b_ub2, A_eq=A_eq2, b_eq=b_eq2,
                               bounds=[(0.0, None)] * (2 * d), method="highs")
            if res2.success:
                c2 = res2.x[:d] - res2.x[d:2 * d]
                if np.max(np.abs(c2)) > 1e-12:
                    c2n = c2 / np.max(np.abs(c2))
                    nz2 = [(sub_names[j], c2n[j]) for j in range(d) if abs(c2n[j]) > 1e-5]
                    nz2.sort(key=lambda t: -abs(t[1]))
                    print(f"  SPARSEST L1 SOLUTION ({len(nz2)} terms, min_L={np.min(Xl@c2n):.3e}, max_I={np.max(Xi@c2n):.3e}):", flush=True)
                    for nm, val in nz2[:20]:
                        print(f"    {val:+11.6f}  ({fmt_rat(val):>12s})  *  {nm}", flush=True)
                    return sub_names, c2n
    return sub_names, c


def solve_P_minus_1_identity(names, X_tight, X_legal, X_illegal, legal_list, illegal_list):
    """
    THE HOLY GRAIL PROBE:
    Can (P - 1) itself be LOWER-BOUNDED on ALL oriented graphs (legal + illegal!) by
      P - 1 >= sum c_alpha Phi_alpha(D) - beta * tr((D_nu A)^3)
    Wait: even sharper! Ask for a functional Phi(D) = sum c_alpha Phi_alpha(D) (using ONLY legal-accessible terms,
    EXCLUDING P, P2, and R_p/R_nu!) such that:
      - Phi(D) == 0 on ALL TIGHT (P = 1)
      - Phi(D) <= P - 1 on ALL LEGAL AND ILLEGAL? No, we want:
        (a) 0 <= Phi(D) <= P - 1 on ALL LEGAL (so Phi >= 0 ALREADY forces P >= 1!!)
        (b) Phi(D) >= 0 on ALL LEGAL AND ILLEGAL (universal oriented inequality!) EXCEPT minus a triangle term!
    Let's test BOTH directly:
      Test A (Exact Triangle-Free Positivstellensatz):
        Find c (on basis WITHOUT P, P2, R_p, R_nu) and b_R >= 0 such that:
          (P - 1) + b_R * tr((D_nu A)^3) >= sum c_alpha Phi_alpha(D)   with  RHS == 0 on TIGHT, >= 0 on ALL!
        Wait: simply check if (P - 1) + b_1 * pT_Rp_p + b_2 * nuT_Rnu_nu + b_3 * nu_Rnu_sq >= 0 on ALL illegal graphs!
    """
    print("\n=== [HOLY GRAIL PROBE: Direct (P - 1) vs Triangle Tensor R = (A D A) o A^T] ===", flush=True)
    idx_P = names.index("P")
    idx_Rp = names.index("pT_Rp_p")
    idx_Rnu = names.index("nuT_Rnu_nu")
    idx_Rsq = names.index("nu_Rnu_sq")

    # Compute exact ratio (1 - P) / tr((D_nu A)^3) on ALL illegal graphs!
    ratios_nu = []
    ratios_p = []
    for k, g in enumerate(illegal_list):
        P_val = X_illegal[k, idx_P]
        r_nu = X_illegal[k, idx_Rnu]
        r_p = X_illegal[k, idx_Rp]
        if r_nu > 1e-15:
            ratios_nu.append(((1.0 - P_val) / r_nu, g["name"], P_val, r_nu, g["tri_count"]))
        if r_p > 1e-15:
            ratios_p.append(((1.0 - P_val) / r_p, g["name"], P_val, r_p, g["tri_count"]))
    ratios_nu.sort(reverse=True)
    ratios_p.sort(reverse=True)
    print("  Top 8 largest (1 - P) / tr((D_nu A)^3) among ILLEGAL_P_LT_1:", flush=True)
    for rat, nm, Pv, rv, tc in ratios_nu[:8]:
        print(f"    ratio={rat:12.4f} | P={Pv:.6f} | tr((DnuA)^3)={rv:.3e} | tris={tc:4d} | {nm}", flush=True)
    print("  Top 8 largest (1 - P) / tr((D_p A)^3) among ILLEGAL_P_LT_1:", flush=True)
    for rat, nm, Pv, rv, tc in ratios_p[:8]:
        print(f"    ratio={rat:12.4f} | P={Pv:.6f} | tr((DpA)^3)={rv:.3e} | tris={tc:4d} | {nm}", flush=True)

    # Now check: on ALL graphs (tight + legal + illegal), can P - 1 be represented as:
    #   P - 1 == sum_{non-P, non-R} c_alpha Phi_alpha  +  c_R * R   ??
    # (An EXACT ALGEBRAIC IDENTITY relating P - 1 to degree-3/4 invariants + triangles!)
    X_all = np.vstack([X_tight, X_legal, X_illegal])
    P_all = X_all[:, idx_P]
    target = P_all - 1.0
    excl = {"P", "P2"}
    keep = [j for j, nm in enumerate(names) if nm not in excl]
    sub_names = [names[j] for j in keep]
    X_sub = X_all[:, keep]
    # Least-squares check: how closely does target lie in span(X_sub)?
    coef, _, rank, _ = np.linalg.lstsq(X_sub, target, rcond=None)
    resid = np.max(np.abs(X_sub @ coef - target))
    print(f"  Exact algebraic span check for (P - 1) over all {X_all.shape[0]} graphs (rank={rank}): max_resid={resid:.3e}", flush=True)

    # Also check: (P - 1) >= sum_{no P, no R} c_alpha Phi_alpha  on ALL graphs?
    # Wait: even better, check exact algebraic IDENTITIES among our features on ALL oriented graphs vs ONLY LEGAL graphs!
    X_leg_all = np.vstack([X_tight, X_legal])
    _, s_all, vt_all = np.linalg.svd(X_all, full_matrices=True)
    _, s_leg, vt_leg = np.linalg.svd(X_leg_all, full_matrices=True)
    r_all = int(np.sum(s_all > 1e-9 * s_all[0]))
    r_leg = int(np.sum(s_leg > 1e-9 * s_leg[0]))
    print(f"  Exact universal identities: all_oriented nullity={X_all.shape[1] - r_all}, legal_only nullity={X_leg_all.shape[1] - r_leg} "
          f"(EXTRA triangle-free identities: {(X_leg_all.shape[1] - r_leg) - (X_all.shape[1] - r_all)})", flush=True)


def run_engine3_gpu_taylor_potentials(tight, legal, illegal, device):
    """
    GPU (PyTorch float64) discovery of analytic Taylor potential coefficients:
      (A) Spectral Taylor function f(z) = sum_{k=1..12} c_k Re(z^k) + sum d_k |z|^{2k} on eig(D_nu A) & eig(D_p A)
      (B) Bivariate vertex-wise Taylor potential Psi(p_i, (AT p)_i) and Psi((AT nu)_i, (ADnuAT nu)_i)
      (C) Nonlinear threshold potential phi(u) = u^2 + c_3 u^3 + c_4 u^4 + c_5 u^5 + c_6 u^6
    """
    print("\n=== [ENGINE 3: GPU Spectral & Vertex-Wise Taylor Expansion Discovery] ===", flush=True)
    t0 = time.time()

    # --- (3A) Spectral Taylor Series on eigenvalues of M = D_nu^{1/2} A D_nu^{1/2} and Q = 3 D_p A ---
    def spec_feats(g):
        A = g["A"]
        p = g["p"]
        P = g["P"]
        nu = p / P
        # Spectrum of M = D_nu^{1/2} A D_nu^{1/2} (same nonzero eigenvalues as D_nu A!)
        sq = np.sqrt(nu)
        M = (sq[:, None] * A) * sq[None, :]
        ev = np.linalg.eigvals(M)
        # Also spectrum of B^{-1} = (I + 3A)^{-1}
        n = g["n"]
        Binv = np.linalg.inv(np.eye(n) + 3.0 * A)
        evB = np.linalg.eigvals(Binv)
        # Also spectrum of Hermitian skew/sym parts: H_s = (M + M^T)/2, H_k = (M - M^T)/(2i)
        Hs = 0.5 * (M + M.T)
        evS = np.linalg.eigvalsh(Hs)
        Hk = 0.5 * (M - M.T)
        evK = np.linalg.eigvalsh(1j * Hk)  # real!

        out = {}
        out["1"] = 1.0
        for k in range(1, 13):
            out[f"Re_tr(M^{k})"] = float(np.sum(ev ** k).real)
            out[f"sum_|evM|^{2*k}"] = float(np.sum(np.abs(ev) ** (2 * k)))
            out[f"tr(Hs^{k})"] = float(np.sum(evS ** k))
            if k % 2 == 0:
                out[f"tr((iHk)^{k})"] = float(np.sum(evK ** k))
        for k in range(1, 9):
            out[f"Re_tr(Binv^{k})/n"] = float(np.sum(evB ** k).real / n)
        return out

    # Compute across corpus
    sample_d = spec_feats(tight[0])
    s_names = list(sample_d.keys())
    St = np.array([[spec_feats(g)[k] for k in s_names] for g in tight])
    Sl = np.array([[spec_feats(g)[k] for k in s_names] for g in legal])
    Si = np.array([[spec_feats(g)[k] for k in s_names] for g in illegal])

    # Test pure Re_tr(M^k) Taylor series (EXCLUDING tr(M^3), and WITH tr(M^3)!)
    m_only = [k for k in s_names if k == "1" or k.startswith("Re_tr(M^")]
    solve_separating_lp(m_only, St[:, [s_names.index(k) for k in m_only]],
                        Sl[:, [s_names.index(k) for k in m_only]],
                        Si[:, [s_names.index(k) for k in m_only]],
                        "Engine 3A-i: Pure analytic f(z)=sum c_k z^k on eig(D_nu A) [WITH k=3]")
    m_no3 = [k for k in m_only if k != "Re_tr(M^3)"]
    solve_separating_lp(m_no3, St[:, [s_names.index(k) for k in m_no3]],
                        Sl[:, [s_names.index(k) for k in m_no3]],
                        Si[:, [s_names.index(k) for k in m_no3]],
                        "Engine 3A-ii: Analytic f(z) on eig(D_nu A) [NO k=3! Pure higher powers k>=4]")

    # Test symmetric + skew Hermitian Taylor series tr(Hs^k) & tr((iHk)^2m) (EXCLUDING k=3!)
    hk_only = [k for k in s_names if k == "1" or k.startswith("tr(Hs^") or k.startswith("tr((iHk)^") or k.startswith("sum_|evM|")]
    solve_separating_lp(hk_only, St[:, [s_names.index(k) for k in hk_only]],
                        Sl[:, [s_names.index(k) for k in hk_only]],
                        Si[:, [s_names.index(k) for k in hk_only]],
                        "Engine 3A-iii: Hermitian-Sym + Skew + |evM|^{2k} Taylor series [ZERO tr(M^3)!]")

    # --- (3B) GPU-Learned Multivariate Vertex Taylor Potential Psi(x_i, y_i, z_i) ---
    # For each vertex i:
    #   x_i = nu_i
    #   y_i = (AT nu)_i
    #   z_i = (A D_nu AT nu)_i  (common-successor cubic vector!)
    #   w_i = (A D_nu A nu)_i   (2-step out-walk vector!)
    #   q_i = (AT D_nu A nu)_i  (common-predecessor cubic vector!)
    #   t_i = ((ADnuA o A) nu)_i (transitive-triangle vertex degree!)
    #   g_i = ((ADnuA o F) nu)_i (open-2-path vertex degree!)
    # Check BOTH aggregate sum_i nu_i Psi(...) >= 0 AND pointwise vertex-wise Psi_i >= 0!
    poly_names = []
    exps = []
    # Monomials of total degree <= 3 in (x, y, z, w, q, t, g)
    var_labels = ["nu", "ATnu", "vout2", "v2out", "vin2", "Tnu_v", "Wnu_v"]
    nv = len(var_labels)
    # Generate all monomials of degree 0, 1, 2, 3 (excluding pure deg 0 duplicate)
    def gen_exps(idx, rem, cur):
        if idx == nv:
            exps.append(tuple(cur))
            return
        for e in range(rem + 1):
            cur.append(e)
            gen_exps(idx + 1, rem - e, cur)
            cur.pop()
    for deg in range(0, 4):
        gen_exps(0, deg, [])
    # Deduplicate exps
    exps = sorted(set(exps), key=lambda t: (sum(t), t))
    for ex in exps:
        parts = [f"{var_labels[i]}^{ex[i]}" if ex[i] > 1 else var_labels[i] for i in range(nv) if ex[i] > 0]
        poly_names.append("*".join(parts) if parts else "1")

    exps_t = torch.tensor(exps, dtype=torch.float64, device=device)  # (M, nv)

    def vertex_poly_matrix(g):
        A = torch.tensor(g["A"], dtype=torch.float64, device=device)
        AT = A.T
        nu = torch.tensor(g["p"] / g["P"], dtype=torch.float64, device=device)
        n = g["n"]
        F = torch.ones((n, n), dtype=torch.float64, device=device) - torch.eye(n, dtype=torch.float64, device=device) - A - AT
        ATnu = AT @ nu
        ADnuA = (A * nu.unsqueeze(0)) @ A
        ADnuAT = (A * nu.unsqueeze(0)) @ AT
        ATDnuA = (AT * nu.unsqueeze(0)) @ A
        vout2 = ADnuAT @ nu
        v2out = ADnuA @ nu
        vin2 = ATDnuA @ nu
        Tnu_v = (ADnuA * A) @ nu
        Wnu_v = (ADnuA * F) @ nu
        V = torch.stack([nu, ATnu, vout2, v2out, vin2, Tnu_v, Wnu_v], dim=1)  # (n, nv)
        # Compute monomials: (n, M)
        # Use broadcasting: V[:, None, :] ** exps_t[None, :, :] -> prod over last dim
        Phi_v = torch.prod(V.unsqueeze(1) ** exps_t.unsqueeze(0), dim=2)  # (n, M)
        agg = (nu.unsqueeze(0) @ Phi_v).squeeze(0)  # (M,)
        return agg.cpu().numpy(), Phi_v.cpu().numpy()

    Vt_agg = np.array([vertex_poly_matrix(g)[0] for g in tight])
    Vl_agg = np.array([vertex_poly_matrix(g)[0] for g in legal])
    Vi_agg = np.array([vertex_poly_matrix(g)[0] for g in illegal])

    print(f"  Computed {len(poly_names)} degree<=3 vertex-Taylor monomials on GPU in {time.time()-t0:.2f}s!", flush=True)
    solve_separating_lp(poly_names, Vt_agg, Vl_agg, Vi_agg,
                        "Engine 3B-i: Aggregate sum_i nu_i * Psi(deg<=3 in 7 local cubic vars)")

    # Also test WITHOUT Tnu_v and Wnu_v (pure 5-var without Hadamard split — see if Hadamard split is what makes it work!)
    no_had = {nm for nm in poly_names if ("Tnu_v" in nm or "Wnu_v" in nm)}
    solve_separating_lp(poly_names, Vt_agg, Vl_agg, Vi_agg,
                        "Engine 3B-ii: Aggregate sum_i nu_i * Psi(deg<=3, NO Hadamard T/W)",
                        exclude_cols=no_had)

    # --- (3C) Pointwise Vertex-Wise Cubic Inequality Check (like side agent's certificate!) ---
    # Collect ALL vertices of TIGHT (must == 0 or >= 0), ALL vertices of LEGAL (must >= 0),
    # and require AT LEAST ONE vertex < 0 (or average < 0) on ILLEGAL!
    # Wait: test a simpler direct vertex-wise basis of degree <= 2 in (nu, ATnu, vout2, v2out, vin2, Tnu_v, Wnu_v)!
    deg2_idx = [j for j, ex in enumerate(exps) if sum(ex) <= 2]
    d2_names = [poly_names[j] for j in deg2_idx]
    Vtx_tight = np.vstack([vertex_poly_matrix(g)[1][:, deg2_idx] for g in tight])
    # Subsample legal vertices (all vertices from sinkless + random legal, up to 3000 vertices)
    leg_mats = [vertex_poly_matrix(g)[1][:, deg2_idx] for g in legal]
    Vtx_legal = np.vstack(leg_mats)
    # On illegal graphs, test average over vertices weighted by nu (if vertex-wise >= 0 on legal, avg < 0 on illegal guarantees a violating vertex!)
    Vtx_ill_agg = Vi_agg[:, deg2_idx]
    print(f"  Pointwise vertex check: {Vtx_tight.shape[0]} tight vertices, {Vtx_legal.shape[0]} legal vertices, {Vtx_ill_agg.shape[0]} illegal graphs", flush=True)
    solve_separating_lp(d2_names, Vtx_tight, Vtx_legal, Vtx_ill_agg,
                        "Engine 4: POINTWISE VERTEX-WISE Cubic Inequality (==0 on ALL tight vertices, >=0 on ALL legal vertices, avg<0 on ALL illegal!)")
    no_had2 = {nm for nm in d2_names if ("Tnu_v" in nm or "Wnu_v" in nm)}
    solve_separating_lp(d2_names, Vtx_tight, Vtx_legal, Vtx_ill_agg,
                        "Engine 4-noHad: POINTWISE VERTEX-WISE [NO Hadamard T/W]",
                        exclude_cols=no_had2)


def main():
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"=== COLAB GPU TAYLOR DISCOVERY LAB === device={dev}", flush=True)
    if dev.type == "cuda":
        print(f"  GPU: {torch.cuda.get_device_name(0)}, VRAM={torch.cuda.get_device_properties(0).total_memory / 1e9:.1f} GB", flush=True)

    tight, legal, illegal = build_corpus()

    # --- ENGINE 1 ---
    e1_names, _ = compute_engine1_features(tight[0])
    E1_t = np.array([compute_engine1_features(g)[1] for g in tight])
    E1_l = np.array([compute_engine1_features(g)[1] for g in legal])
    E1_i = np.array([compute_engine1_features(g)[1] for g in illegal])

    solve_separating_lp(e1_names, E1_t, E1_l, E1_i,
                        "Engine 1A: Resolvent / Walk / LogDet Taylor [NO P-1, NO P^2-1, NO tr^3]",
                        exclude_cols={"P-1", "P^2-1", "tr((DpA)^3)", "tr((DnuA)^3)"})
    solve_separating_lp(e1_names, E1_t, E1_l, E1_i,
                        "Engine 1B: Pure Normalized Walk Moments nu^T(ADnu)^k nu + tr((DnuA)^k) [k!=3]",
                        exclude_cols={nm for nm in e1_names if ("Dp" in nm or "P-" in nm or "P^2" in nm or "^3)" in nm or "pT_" in nm)})

    # --- ENGINE 2 ---
    e2_names, _ = compute_engine2_features(tight[0])
    E2_t = np.array([compute_engine2_features(g)[1] for g in tight])
    E2_l = np.array([compute_engine2_features(g)[1] for g in legal])
    E2_i = np.array([compute_engine2_features(g)[1] for g in illegal])

    # Run Engine 2 WITHOUT cheating with P, P2, or the triangle tensor R!
    cheat_cols = {"P", "P2", "pT_Rp_p", "nuT_Rnu_nu", "nu_Rnu_sq"}
    solve_separating_lp(e2_names, E2_t, E2_l, E2_i,
                        "Engine 2A: Full Finite Cubic/Quartic DATG Basis [NO P, NO R-triangle!]",
                        exclude_cols=cheat_cols)

    # Run Engine 2 PURELY SCALE-INVARIANT (nu-only, NO p, NO P, NO R!)
    nu_excl = {nm for nm in e2_names if (nm.startswith("p") or "Dp" in nm or "Tp" in nm or "Wp" in nm or "Rp" in nm or nm in cheat_cols or nm.startswith("sum_p"))}
    solve_separating_lp(e2_names, E2_t, E2_l, E2_i,
                        "Engine 2B: PURE SCALE-INVARIANT (nu-only) Cubic/Quartic DATG [NO P, NO R!]",
                        exclude_cols=nu_excl)

    # Also test WITHOUT Hadamard T/W vs WITH Hadamard T/W!
    nu_no_had = nu_excl | {nm for nm in e2_names if ("Tnu" in nm or "Wnu" in nm or "Sout" in nm or "Sin" in nm)}
    solve_separating_lp(e2_names, E2_t, E2_l, E2_i,
                        "Engine 2C: Pure Noncommutative Words in (nu, A, AT) [NO Hadamard, NO P, NO R!]",
                        exclude_cols=nu_no_had)

    # Holy Grail (P - 1) vs Triangle Tensor probe
    solve_P_minus_1_identity(e2_names, E2_t, E2_l, E2_i, legal, illegal)

    # --- ENGINE 3 & 4 ON GPU ---
    run_engine3_gpu_taylor_potentials(tight, legal, illegal, dev)

    print("\n=== ALL 4 COLAB GPU TAYLOR DISCOVERY ENGINES FINISHED ===", flush=True)


if __name__ == "__main__":
    main()
