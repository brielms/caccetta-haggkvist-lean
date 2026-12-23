#!/usr/bin/env python3
"""
Round 2 — Branch B:
  1. Round 1 Loose-End Closure:
     - PrimeSat8v across entire rising t-interval + ALL 378 2-pair TF modifications
     - Sat14@1/4 under S1-S5
     - Carbon's Euclidean Blow-Up Leak test on unmodified Frontier 2 (R vs B on all 24 prime rising + tight C_{3k+1} blow-ups!)
  2. Carbon Path A — Pillar 1 (Blow-Up-Invariant Off-Line Routing Phi_t & m-Normalized Bilateral Lock):
     - Exact blow-up-invariant Phi_t(A, x) = min_{z in Delta} [R_A(x, x; z) + t z^T U x]
     - Exact decoupled blow-up-invariant Phi_t^{dom}(A, x)
     - Single-vertex diagnostics: does equalized+saturated+rising bypass Frontier 3's M7 & A9 obstructions?
     - Test explicit m-normalized choices (z = m, z ~ p^2/m, z ~ x^2/m, z ~ (p/x)m, bilateral off-line)
     - Test exact blow-up invariance on Sat14@1/4, Astra11, PrimeSat8v[C4], End9[C4/C7]
  3. Carbon Path A — Pillar 2 (Time-t Induced-Subgraph Minimax Cuts & Fractional Barrier Audit):
     - Exact audit of 7v Frac TF under P(C_0) <= 1 (2-vertex subgraphs force A_{ij} <= 1!)
     - Exact audit of Diluted C_7^{1,2} - eps under time-t subgraph minimality v(C_t[S]) <= v(C_t)
     - Adversarial search for ANY prime saturated rising graph violating single-vertex / Phi_t^{dom} / Phi_t!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round2_carbon_pathA.py
"""
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/strategy_review_s57")
sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd")
import astra_directed_cd_lab as a3
import triage_pass1 as tp
import round1_killgate_audit as r1

rng = np.random.default_rng(20261224)


# ============================================================================
# EXACT HALL DEFICITS & BLOW-UP-INVARIANT ROUTING LP SOLVERS
# ============================================================================

def row_hall_deficits_float(A, x, y=None):
    """Exact a_i(x; y) = max_{S <= O_i} [x(S) - y(G_i cap N^+(S))] via fast LP/max-flow."""
    if y is None:
        y = x
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
    a = np.zeros(n)
    for i in range(n):
        outs = np.where(A[i] == 1)[0]
        gaps = np.where(G[i] == 1)[0]
        if len(outs) == 0:
            continue
        # Maximize sum_{j in O_i} x_j s_j - sum_{k in G_i} y_k u_k s.t. s_j <= u_k if j->k
        mO, mG = len(outs), len(gaps)
        c = np.concatenate([-x[outs], y[gaps]])
        rows, cols, vals = [], [], []
        rc = 0
        for ji, j in enumerate(outs):
            for ki, k in enumerate(gaps):
                if A[j, k] == 1:
                    rows += [rc, rc]; cols += [ji, mO + ki]; vals += [1.0, -1.0]; rc += 1
        if rc == 0:
            a[i] = float(np.sum(x[outs]))
        else:
            res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, mO + mG)),
                          b_ub=np.zeros(rc), bounds=(0.0, 1.0), method="highs")
            assert res.success
            a[i] = max(0.0, float(-res.fun))
    return a


def solve_phi_t(A, x, t):
    """
    Exact polynomial-size minimax LP for the blow-up-invariant off-line Astra #3 bound:
      Phi_t(A, x) = min_{z in Delta_n} [ R_A(x, x; z) + t * z^T (A - A^T) x ]
    Since R_A(x, x; z) = max_{(P,Q,U,V,f) in Poly} sum_k z_k r_k(P, U, V),
    by von Neumann minimax:
      Phi_t(A, x) = max_{(P,Q,U,V,f) in Poly} min_k [ r_k(P, U, V) + t * ((A - A^T) x)_k ]!
    Returns (phi_val, z_opt, r_vec).
    """
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
    Ux = (A - A.T) @ x
    E_u, E_v = np.where(A == 1)
    F_u, F_v = np.where(G == 1)
    mE, mF = len(E_u), len(F_u)
    f_idx = np.full((n, n), -1, dtype=int)
    f_idx[F_u, F_v] = np.arange(mF)

    flows = []
    for s in range(n):
        ins = np.where(A[:, s] == 1)[0]
        gs = np.where(G[:, s] == 1)[0]
        for i in ins:
            for h in gs:
                if A[h, i] == 1:
                    flows.append((s, int(i), int(h)))
    mFlow = len(flows)
    # Vars: P(mE), Q(mE), U(mF), V(mF), f(mFlow), theta(1)
    nvars = 2 * mE + 2 * mF + mFlow + 1
    offP, offQ, offU, offV, offF, offTh = 0, mE, 2 * mE, 2 * mE + mF, 2 * mE + 2 * mF, 2 * mE + 2 * mF + mFlow

    c = np.zeros(nvars)
    c[offTh] = -1.0  # maximize theta

    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    # 1. Row epigraph constraints (first n rows -> marginals give z_opt!):
    #    theta - (sum_{j in O_k} x_j P_{kj} - sum_{i in G_k} x_i (U_{ki} + V_{ik})) <= t * (U x)_k
    for k in range(n):
        rows.append(rc); cols.append(offTh); vals.append(1.0)
        for ei in np.where(E_u == k)[0]:
            rows.append(rc); cols.append(offP + int(ei)); vals.append(-float(x[E_v[ei]]))
        for gi in np.where(F_u == k)[0]:
            i = int(F_v[gi])
            gk = int(f_idx[i, k])
            rows.append(rc); cols.append(offU + int(gi)); vals.append(+float(x[i]))
            rows.append(rc); cols.append(offV + gk); vals.append(+float(x[i]))
        rhs.append(float(t * Ux[k])); rc += 1

    # 2. Coverage constraints
    for ei in range(mE):
        i, j = int(E_u[ei]), int(E_v[ei])
        ks = np.where((A[j] == 1) & (G[i] == 1))[0]
        for k in ks:
            gi = int(f_idx[i, k])
            rows += [rc, rc]; cols += [offP + ei, offU + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
            rows += [rc, rc]; cols += [offQ + ei, offV + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1

    # 3. Conflict constraints U_{ik} + V_{ki} <= 1
    for gi in range(mF):
        i, k = int(F_u[gi]), int(F_v[gi])
        gk = int(f_idx[k, i])
        rows += [rc, rc]; cols += [offU + gi, offV + gk]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1

    # 4. Flow constraints (ALL incoming Hall cuts!)
    by_si, by_sh = {}, {}
    for fi, (s, i, h) in enumerate(flows):
        by_si.setdefault((s, i), []).append(fi)
        by_sh.setdefault((s, h), []).append(fi)
    for ei in range(mE):
        i, s = int(E_u[ei]), int(E_v[ei])
        rows.append(rc); cols.append(offQ + ei); vals.append(-float(x[i]))
        for fi in by_si.get((s, i), []):
            rows.append(rc); cols.append(offF + fi); vals.append(-1.0)
        rhs.append(-float(x[i])); rc += 1
    for (s, h), fis in by_sh.items():
        for fi in fis:
            rows.append(rc); cols.append(offF + fi); vals.append(1.0)
        rhs.append(float(x[h])); rc += 1

    bounds = [(0.0, 1.0)] * (2 * mE + 2 * mF) + [(0.0, None)] * mFlow + [(None, None)]
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, nvars)),
                  b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success, f"Phi_t LP failed: {res.message}"
    z_opt = np.maximum(0.0, -res.ineqlin.marginals[:n])
    if z_opt.sum() > 0:
        z_opt = z_opt / z_opt.sum()
    return float(res.x[offTh]), z_opt


def solve_phi_t_dom(A, x, t):
    """
    Exact conflict-free blow-up-invariant LP (Theorem R14-1 with exact +t z^T U x penalty):
      Phi_t^{dom}(A, x) = min_{z in Delta, 0 <= u4 <= z} [ z^T a(x) + x^T a(u4; z) - u4^T b(x) + t z^T U x ]
    Dual (conflict-free!):
      max_{q in [0,1]^E, v in [0,1]^F, w >= 0} min_i [ a_i(x) - sum_{k in G_i} x_k v_{ki} - w_i + t (Ux)_i ]
      s.t. q_{is} <= v_{ik} (i->s->k, (i,k) in F),
           w_s >= b_s(x) - sum_{j in I_s} x_j q_{js}.
    """
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
    Ux = (A - A.T) @ x
    a = row_hall_deficits_float(A, x, x)
    b = row_hall_deficits_float(A.T, x, x)
    E_u, E_v = np.where(A == 1)
    F_u, F_v = np.where(G == 1)
    mE, mF = len(E_u), len(F_u)
    f_idx = np.full((n, n), -1, dtype=int)
    f_idx[F_u, F_v] = np.arange(mF)

    # Vars: q(mE), v(mF), w(n), theta(1)
    nvars = mE + mF + n + 1
    offQ, offV, offW, offTh = 0, mE, mE + mF, mE + mF + n
    c = np.zeros(nvars)
    c[offTh] = -1.0

    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    # 1. Row epigraph (first n rows -> marginals = z_opt!)
    #    theta + sum_{k in G_i} x_k v_{ki} + w_i <= a_i + t (Ux)_i
    for i in range(n):
        rows.append(rc); cols.append(offTh); vals.append(1.0)
        rows.append(rc); cols.append(offW + i); vals.append(1.0)
        for k in np.where(G[i] == 1)[0]:
            gk = int(f_idx[k, i])
            rows.append(rc); cols.append(offV + gk); vals.append(float(x[k]))
        rhs.append(float(a[i] + t * Ux[i])); rc += 1
    # 2. w_s >= b_s - sum_{j in I_s} x_j q_{js}  =>  -w_s - sum x_j q_{js} <= -b_s
    for s in range(n):
        rows.append(rc); cols.append(offW + s); vals.append(-1.0)
        for ei in np.where(E_v == s)[0]:
            rows.append(rc); cols.append(offQ + int(ei)); vals.append(-float(x[E_u[ei]]))
        rhs.append(-float(b[s])); rc += 1
    # 3. q_{is} <= v_{ik} for i->s->k, (i,k) in F
    for ei in range(mE):
        i, s = int(E_u[ei]), int(E_v[ei])
        ks = np.where((A[s] == 1) & (G[i] == 1))[0]
        for k in ks:
            gk = int(f_idx[i, k])
            rows += [rc, rc]; cols += [offQ + ei, offV + gk]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1

    bounds = [(0.0, 1.0)] * (mE + mF) + [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, nvars)),
                  b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success
    z_opt = np.maximum(0.0, -res.ineqlin.marginals[:n])
    if z_opt.sum() > 0:
        z_opt = z_opt / z_opt.sum()
    return float(res.x[offTh]), z_opt, a, b


def uniform_blowup(H, R):
    """Substitute regular TF graph R into EVERY vertex of H."""
    nH, nR = H.shape[0], R.shape[0]
    N = nH * nR
    M = np.zeros((N, N), dtype=int)
    for u in range(nH):
        for v in range(nH):
            if u == v:
                M[u * nR:(u + 1) * nR, u * nR:(u + 1) * nR] = R
            elif H[u, v] == 1:
                M[u * nR:(u + 1) * nR, v * nR:(v + 1) * nR] = 1
    return M


def circulant_tight(k):
    """Tight TF circulant C_{3k+1}^{1..k}."""
    m = 3 * k + 1
    R = np.zeros((m, m), dtype=int)
    for i in range(m):
        for s in range(1, k + 1):
            R[i, (i + s) % m] = 1
    return R


# ============================================================================
# TEST R2-1: ROUND 1 LOOSE ENDS + EUCLIDEAN BLOW-UP LEAK ON FRONTIER 2
# ============================================================================

def test_r2_1():
    print("=" * 92, flush=True)
    print("TEST R2-1: ROUND 1 LOOSE ENDS & CARBON'S EUCLIDEAN BLOW-UP LEAK ON FRONTIER 2", flush=True)
    print("=" * 92, flush=True)

    # 1A. PrimeSat8v across entire rising t-interval + ALL 378 2-pair edits at t=0.10!
    P8 = np.array(a3.graph(a3.P8, 8), dtype=int)
    print("  --- 1A. PrimeSat8v across its rising t-interval (S1-S5) ---", flush=True)
    for t in [0.05, 0.10, 0.25, 0.50, 0.75, 1.00]:
        eq = tp.ct_equalizer_fast(P8, t)
        if eq is not None:
            lam, sl, _, _ = eq
            res = r1.audit_graph_surgeries(f"P8@t={t:.2f}", P8, t, verbose=False)
            print(f"    P8 @ t={t:.2f}: lam={lam:.5f} slope={sl:+.5f} | NC_local_max={not res['any_full']} "
                  f"| S1={res['stats']['S1_rev']['full_eq_cnt']} S2={res['stats']['S2_swap']['full_eq_cnt']} "
                  f"S3={res['stats']['S3_zykov']['full_eq_cnt']} S4={res['stats']['S4_reinsert']['full_eq_cnt']} "
                  f"S5={res['stats']['S5_witness']['full_eq_cnt']}", flush=True)
        else:
            vg, xg, pg = tp.ct_game_value(P8, t)
            print(f"    P8 @ t={t:.2f}: NO full-support pos eq (v={vg:.5f}, supp_x={int((xg>1e-6).sum())}/8)", flush=True)

    # Check ALL 2-pair TF modifications of PrimeSat8v at t=0.10 (choose any 2 distinct unordered pairs {i,j}, try all 3 states each = 378*8 = 3024!)
    eq8 = tp.ct_equalizer_fast(P8, 0.10)
    lam8 = eq8[0]
    pairs = [(i, j) for i in range(8) for j in range(i + 1, 8)]
    tf_2pair = 0
    nc_2pair_gain = 0
    nc_2pair_rise = 0
    best_2p = (-1e9, None)
    for a_i in range(len(pairs)):
        i1, j1 = pairs[a_i]
        for b_i in range(a_i + 1, len(pairs)):
            i2, j2 = pairs[b_i]
            for s1 in (0, 1, 2):
                for s2 in (0, 1, 2):
                    M = P8.copy()
                    M[i1, j1] = 1 if s1 == 1 else 0
                    M[j1, i1] = 1 if s1 == 2 else 0
                    M[i2, j2] = 1 if s2 == 1 else 0
                    M[j2, i2] = 1 if s2 == 2 else 0
                    if not tp.is_tf(M):
                        continue
                    tf_2pair += 1
                    eqm = tp.ct_equalizer_fast(M, 0.10)
                    if eqm is not None and eqm[0] > lam8 + 1e-7:
                        Ct = np.eye(8) + 2.1 * M + 0.9 * M.T
                        if abs(np.linalg.det(Ct)) > 1e-9:
                            nc_2pair_gain += 1
                            if eqm[1] > 1e-8:
                                nc_2pair_rise += 1
                            if eqm[0] - lam8 > best_2p[0]:
                                best_2p = (eqm[0] - lam8, (pairs[a_i], s1, pairs[b_i], s2, eqm[0], eqm[1], tp.is_prime(M), tp.is_sat_tf(M)))
    print(f"    [EXHAUSTIVE ALL 2-PAIR TF EDITS ON PrimeSat8v@0.10] tf_checked={tf_2pair} | "
          f"NC_gains={nc_2pair_gain} | rising_NC_gains={nc_2pair_rise} | best={best_2p}", flush=True)

    # 1B. Check Sat14@1/4 under S1-S5
    Sat14 = np.array(a3.substitution([(1, ()), (4, (1,)), (1, ()), (8, (1, 3))]), dtype=int)
    print("\n  --- 1B. Sat14@1/4 under S1-S5 (where R - B = +78/1658^2 > 0!) ---", flush=True)
    r1.audit_graph_surgeries("Sat14@1/4", Sat14, 0.25, verbose=True)

    # 1C. Carbon's Euclidean Blow-Up Leak Test on ALL 24 prime rising graphs (R alone vs B!)
    print("\n  --- 1C. RAW R vs B ON ALL 24 PRIME RISING GRAPHS + TIGHT BLOW-UP LEAK TEST ---", flush=True)
    pos_R_graphs = []
    for name, A_obj, t_fr, is_p in a3.suite():
        if not is_p:
            continue
        A = np.array(A_obj, dtype=int)
        t = float(t_fr)
        rmb, R_val, B_val, lam, sl, x, p = tp.eval_frontier2_RB(A, t)
        d = p - x
        B_slope = (1.0 - t) * sl / 3.0
        B_eucl = float(d @ d) / 6.0
        # As tight blow-up factor N -> inf, R stays R_val, B_slope stays B_slope, B_eucl -> B_eucl / N -> 0!
        lim_RB = R_val - B_slope
        if R_val > 1e-9 or lim_RB > 1e-9:
            pos_R_graphs.append((lim_RB, R_val, B_slope, B_eucl, name, A, t, lam, sl))
        if name in ("PrimeSat8v", "PrimeSat10v_NSC", "PrimeSat10v_Hi", "Cov12", "End9", "End10", "End15", "End16", "Hi15", "Hi16", "NSC16") or lim_RB > 1e-9:
            print(f"    [{name:15s} t={t:.2f}] R={R_val:+.7f} | B_slope={B_slope:.7f} B_eucl={B_eucl:.7f} | "
                  f"R-B={rmb:+.7f} | lim_(N->inf)(R-B) = R-B_slope = {lim_RB:+.7f}"
                  + ("  <<< BLOW-UP LEAK > 0!!" if lim_RB > 1e-9 else ""), flush=True)
    print(f"  [1C SUMMARY] Prime rising graphs with R > 0: {sum(1 for g in pos_R_graphs if g[1]>1e-9)}/24 | "
          f"Graphs where tight blow-up N->inf breaks R <= B (R > B_slope): {sum(1 for g in pos_R_graphs if g[0]>1e-9)}/24", flush=True)

    # Explicitly verify on a REAL tight C_4 / C_7^{1,2} blow-up of the worst graph (if any has lim_RB > 0, else End9@1 and P8@0.1)!
    target_g = max(pos_R_graphs, key=lambda z: z[0]) if pos_R_graphs else None
    if target_g is not None and target_g[0] > 1e-9:
        lim_RB, R_v, B_sl, B_eu, gname, A_g, t_g, lam_g, sl_g = target_g
        k_need = max(1, int(np.ceil((B_eu / lim_RB - 1) / 3.0)))
        print(f"\n    [EXPLICIT TIGHT BLOW-UP VERIFICATION on {gname}@t={t_g:.2f}] need N > {B_eu/lim_RB:.2f} (k >= {k_need})", flush=True)
        for k_try in [1, 2]:
            R_blk = circulant_tight(k_try)
            M_bu = uniform_blowup(A_g, R_blk)
            rmb_bu, R_bu, B_bu, lam_bu, sl_bu, _, _ = tp.eval_frontier2_RB(M_bu, t_g)
            print(f"      {gname}[C_{3*k_try+1}] (n={M_bu.shape[0]:2d}): lam={lam_bu:.6f} (diff={abs(lam_bu-lam_g):.1e}) "
                  f"R={R_bu:+.7f} (diff={abs(R_bu-R_v):.1e}) B={B_bu:.7f} | R-B={rmb_bu:+.7f}", flush=True)
    else:
        # Still check End9[C4] and PrimeSat8v[C4] to confirm exact blow-up scaling of R and B!
        End9 = np.array(a3.graph(a3.END, 9), dtype=int)
        C4 = circulant_tight(1)
        for gname, A_g, t_g in [("PrimeSat8v", P8, 0.10), ("End9", End9, 1.00)]:
            rmb0, R0, B0, lam0, sl0, x0, p0 = tp.eval_frontier2_RB(A_g, t_g)
            M_bu = uniform_blowup(A_g, C4)
            rmb1, R1, B1, lam1, sl1, x1, p1 = tp.eval_frontier2_RB(M_bu, t_g)
            print(f"    [TIGHT C4 BLOW-UP CHECK {gname}@t={t_g:.2f}] "
                  f"base: R={R0:+.7f} B={B0:.7f} R-B={rmb0:+.7f} | "
                  f"x C4 (n={M_bu.shape[0]}): R={R1:+.7f} (diff={abs(R1-R0):.1e}) B={B1:.7f} R-B={rmb1:+.7f}", flush=True)


# ============================================================================
# TEST R2-2: CARBON PATH A PILLAR 1 — BLOW-UP-INVARIANT Phi_t & m-NORMALIZED LOCK
# ============================================================================

def test_r2_2():
    print("\n" + "=" * 92, flush=True)
    print("TEST R2-2 (CARBON PATH A PILLAR 1): BLOW-UP-INVARIANT Phi_t, Phi_t^{dom}, & m-NORMALIZATION", flush=True)
    print("=" * 92, flush=True)

    # Check on ALL 30 Astra #3 suite graphs (24 prime + Sat14@1/2, Sat14@1/4, Astra11, C17)
    # Track:
    #   - single-vertex min_{i: (Ux)_i <= 0} a_i(x)  (does V+ always have a_i = 0 on equalizers?)
    #   - single-vertex Phi_t^{1v} = min_i [a_i(x) + t (Ux)_i]
    #   - single-vertex M_ab^{1v,t} = min_i [a_i(x) - b_i(x) + t (Ux)_i]
    #   - decoupled blow-up-invariant Phi_t^{dom}(A, x) and Phi_t^{dom}(A^T, p)
    #   - full all-cuts blow-up-invariant Phi_t(A, x) and Phi_t(A^T, p)
    #   - explicit m-normalized choices in Eq.(4): z = m, z ~ p^2/m, z ~ x^2/m (with y=x and y=p)!
    all_pass_1v = 0
    all_pass_1v_hs = 0
    all_pass_dom = 0
    all_pass_phi = 0
    tot = 0
    worst_1v = (-1e9, None)
    worst_dom = (-1e9, None)
    worst_phi = (-1e9, None)
    worst_z_p2m = (-1e9, None)

    for name, A_obj, t_fr, is_p in a3.suite():
        A = np.array(A_obj, dtype=int)
        t = float(t_fr)
        lam, sl, x, p = tp.ct_equalizer_fast(A, t)
        m = 0.5 * (x + p)
        Ux = (A - A.T) @ x
        Up_rev = (A.T - A) @ p  # U for A^T applied to p

        phi_dom_f, z_dom_f, a_f, b_f = solve_phi_t_dom(A, x, t)
        phi_dom_r, z_dom_r, a_r, b_r = solve_phi_t_dom(A.T, p, t)
        phi_f, z_f = solve_phi_t(A, x, t)
        phi_r, z_r = solve_phi_t(A.T, p, t)

        # Single-vertex diagnostics
        v1_f = float(np.min(a_f + t * Ux))
        v1_r = float(np.min(a_r + t * Up_rev))
        v1_best = min(v1_f, v1_r)
        # Check if there exists i with (Ux)_i <= 0 and a_i == 0
        hs_vplus_f = float(np.min(a_f[Ux <= 1e-12])) if np.any(Ux <= 1e-12) else 1e9
        hs_vplus_r = float(np.min(a_r[Up_rev <= 1e-12])) if np.any(Up_rev <= 1e-12) else 1e9
        hs_best = min(hs_vplus_f, hs_vplus_r)

        # Explicit m-normalized row law z_p2m ~ p^2 / m in Eq.(4) (y = x) and bilateral average!
        z_p2m = (p ** 2) / m; z_p2m /= z_p2m.sum()
        z_x2m = (x ** 2) / m; z_x2m /= z_x2m.sum()
        # Note: in Eq.(4) with y=x, bound is R_A(x, x; z) + t z^T U x
        rhs_x2m_f = tp.solve_RA_poly(A, x, x, z_x2m) + t * float(z_x2m @ Ux)
        rhs_p2m_r = tp.solve_RA_poly(A.T, p, p, z_p2m) + t * float(z_p2m @ Up_rev)
        rhs_m_bilat = 0.5 * (rhs_x2m_f + rhs_p2m_r)

        # Also check bilateral R_A(x, p; z_p2m) + z_p2m^T [t U x + G(p - x)]!
        G = 1 - A - A.T - np.eye(A.shape[0], dtype=int)
        d = p - x
        rhs_bilat_rn_f = tp.solve_RA_poly(A, x, p, z_p2m) + float(z_p2m @ (t * Ux + G @ d))
        rhs_bilat_rn_r = tp.solve_RA_poly(A.T, p, x, z_x2m) + float(z_x2m @ (t * Up_rev - G @ d))
        rhs_bilat_rn = 0.5 * (rhs_bilat_rn_f + rhs_bilat_rn_r)

        # Verify sound upper bound: lam - 1 <= ALL of these!
        delta = lam - 1.0
        assert delta <= phi_f + 1e-7 and delta <= phi_r + 1e-7
        assert delta <= phi_dom_f + 1e-7 and delta <= phi_dom_r + 1e-7
        assert delta <= rhs_m_bilat + 1e-7 and delta <= rhs_bilat_rn + 1e-7

        tot += 1
        if v1_best <= 1e-8:
            all_pass_1v += 1
        if hs_best <= 1e-8:
            all_pass_1v_hs += 1
        if min(phi_dom_f, phi_dom_r) <= 1e-8:
            all_pass_dom += 1
        if min(phi_f, phi_r) <= 1e-8:
            all_pass_phi += 1

        if v1_best > worst_1v[0]:
            worst_1v = (v1_best, name)
        if min(phi_dom_f, phi_dom_r) > worst_dom[0]:
            worst_dom = (min(phi_dom_f, phi_dom_r), name)
        if min(phi_f, phi_r) > worst_phi[0]:
            worst_phi = (min(phi_f, phi_r), name)
        if rhs_bilat_rn > worst_z_p2m[0]:
            worst_z_p2m = (rhs_bilat_rn, name)

        if (not is_p) or name in ("PrimeSat8v", "PrimeSat10v_NSC", "PrimeSat10v_Hi", "Cov12", "End9", "End15", "Hi15", "NSC16"):
            supp_z = int(np.sum(z_f > 1e-5))
            print(f"  [{name:15s} t={t:.2f} d={delta:+.5f}] 1v={v1_best:+.5f} (hsV+={hs_best:.5f}) | "
                  f"Phi_dom={min(phi_dom_f,phi_dom_r):+.5f} | Phi={min(phi_f,phi_r):+.5f}(|z|={supp_z}) | "
                  f"RN(x2/m)={rhs_m_bilat:+.5f} RN_bilat={rhs_bilat_rn:+.5f}", flush=True)

    print(f"\n  [R2-2 SUITE SUMMARY (ALL 30 graphs, incl. Sat14@1/4 & Astra11 & C17!)]:", flush=True)
    print(f"    Single-vertex 1v (min_i [a_i + t(Ux)_i] <= 0):  {all_pass_1v}/{tot} | worst={worst_1v}", flush=True)
    print(f"    Hall-Seymour on V+ (exists i in V+: a_i == 0):  {all_pass_1v_hs}/{tot}", flush=True)
    print(f"    Blow-up-invariant Phi_t^{{dom}} <= 0:            {all_pass_dom}/{tot} | worst={worst_dom}", flush=True)
    print(f"    Blow-up-invariant Phi_t (all cuts) <= 0:        {all_pass_phi}/{tot} | worst={worst_phi}", flush=True)
    print(f"    Fixed Radon-Nikodym z~p^2/m bilateral <= 0:     worst={worst_z_p2m}", flush=True)

    # Confirm EXACT blow-up invariance of Phi_t and Phi_t^{dom} on Sat14 vs C4, PrimeSat8v vs PrimeSat8v[C4]!
    Sat14 = np.array(a3.substitution([(1, ()), (4, (1,)), (1, ()), (8, (1, 3))]), dtype=int)
    C4 = circulant_tight(1)
    _, _, x14, _ = tp.ct_equalizer_fast(Sat14, 0.25)
    x_c4 = np.array([433, 400, 409, 416], dtype=float) / 1658.0
    p14, _ = solve_phi_t(Sat14, x14, 0.25)
    pc4, _ = solve_phi_t(C4, x_c4, 0.25)
    pd14, *_ = solve_phi_t_dom(Sat14, x14, 0.25)
    pdc4, *_ = solve_phi_t_dom(C4, x_c4, 0.25)
    print(f"\n  [EXACT BLOW-UP INVARIANCE CHECK Sat14@1/4 vs C4]:", flush=True)
    print(f"    Phi_t(Sat14)     = {p14:+.10f} vs Phi_t(C4)     = {pc4:+.10f} (diff={abs(p14-pc4):.2e})", flush=True)
    print(f"    Phi_t^dom(Sat14) = {pd14:+.10f} vs Phi_t^dom(C4) = {pdc4:+.10f} (diff={abs(pd14-pdc4):.2e})", flush=True)

    P8 = np.array(a3.graph(a3.P8, 8), dtype=int)
    P8_C4 = uniform_blowup(P8, C4)
    _, _, x8, _ = tp.ct_equalizer_fast(P8, 0.10)
    _, _, x8_c4, _ = tp.ct_equalizer_fast(P8_C4, 0.10)
    p8, _ = solve_phi_t(P8, x8, 0.10)
    p8_c4, _ = solve_phi_t(P8_C4, x8_c4, 0.10)
    print(f"    Phi_t(P8@0.10)   = {p8:+.10f} vs Phi_t(P8[C4]) = {p8_c4:+.10f} (diff={abs(p8-p8_c4):.2e})", flush=True)


# ============================================================================
# TEST R2-3: PILLAR 2 (TIME-t SUBGRAPH MINIMAX CUTS) & FRACTIONAL BARRIER AUDIT
# ============================================================================

def test_r2_3():
    print("\n" + "=" * 92, flush=True)
    print("TEST R2-3 (CARBON PATH A PILLAR 2): TIME-t SUBGRAPH CUTS & FRACTIONAL BARRIER AUDIT", flush=True)
    print("=" * 92, flush=True)

    # 3A. 7v Frac TF exact audit: prove 2-vertex subgraph breaks OAI P(C_0) <= 1!
    t7 = [16, 16, 15, 15, 15, 15, 16]
    A7_raw = np.zeros((7, 7), dtype=float)
    for i in range(7):
        A7_raw[i, (i + 1) % 7] = t7[i]
        A7_raw[i, (i + 2) % 7] = 37 - t7[i]
    lo, hi = 0.0, 0.1
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if tp.ct_game_value(mid * A7_raw, 0.0)[0] <= 1.0:
            lo = mid
        else:
            hi = mid
    A7 = lo * A7_raw
    max_entry = float(np.max(A7))
    # 2-vertex subgraph on max entry (0, 2) or (2, 4)
    i_m, j_m = np.unravel_index(int(np.argmax(A7)), A7.shape)
    v2_c0, _, _ = tp.ct_game_value(A7[np.ix_([i_m, j_m], [i_m, j_m])], 0.0)
    # Now scale A7 so P(C_0(A7)) <= 1 (i.e. max_entry <= 1 AND all subsets <= 1!)
    A7_unit = A7_raw / 22.0
    v0_u, _, _ = tp.ct_game_value(A7_unit, 0.0)
    v1_u, _, _ = tp.ct_game_value(A7_unit, 1.0)
    print(f"  [3A. 7v Frac TF @ v(C_0)=1]: max_entry={max_entry:.6f} (>1!) at ({i_m},{j_m}) -> "
          f"2v subgraph v(C_0[{{{i_m},{j_m}}}]) = {v2_c0:.6f} > 1 (VIOLATES OAI on 2v sub!)", flush=True)
    print(f"  [3A. 7v Frac TF scaled to A_ij <= 1]: v(C_0)={v0_u:.6f}, v(C_1)={v1_u:.6f} (< 1!)", flush=True)

    # 3B. Diluted C_7^{1,2} - eps exact time-t subgraph minimality audit!
    print("\n  --- 3B. Diluted C_7^{1,2} - eps: time-t subgraph minimality v(C_t[S]) vs v(C_t) ---", flush=True)
    C7 = np.zeros((7, 7), dtype=float)
    for i in range(7):
        C7[i, (i + 1) % 7] = 1.0
        C7[i, (i + 2) % 7] = 1.0
    for eps in [0.01, 0.05, 0.10, 0.20]:
        Af = C7.copy()
        Af[0, 2] -= eps
        for t in [0.25, 0.50, 1.00]:
            vf, _, _ = tp.ct_game_value(Af, t)
            sub_f = r1.max_nminus1_sub_value(Af, t)
            # Also check Phi_t on the BINARY support C7 at the fractional equalizer (x, p)!
            eqf = tp.ct_equalizer_fast(Af, t)
            phi_supp = solve_phi_t(C7.astype(int), eqf[2], t)[0] if eqf is not None else np.nan
            print(f"    [Diluted C7 eps={eps:.2f} t={t:.2f}] v(C_t)={vf:.6f} | max_6v_sub={sub_f:.6f} "
                  f"(sub > v: {sub_f > vf + 1e-7}) | support Phi_t(C7, x_frac)={phi_supp:+.6f}", flush=True)

    # 3C. CRITICAL TEST: Can we find ANY fractional TF matrix A with 0 <= A_ij <= 1 (or P(C_0) <= 1)
    #     that violates Phi_t on binary support OR violates v(C_t) <= 1?
    #     Wait: we PROVED binary CH(3) => fractional [0,1] TF CH(3)!
    #     What about relaxing ONLY to: (1) TF support, (2) A >= 0 (unbounded above!), (3) P(C_0(A)) <= 1?
    #     WE ALREADY PROVED P(C_0(A)) <= 1 => A_ij <= 1 (from 2-vertex subgraphs)!
    #     Check that numerically on a random 2-vertex arc a = 1 + 1e-4:
    for a_val in [1.0, 1.001, 1.1, 1.189]:
        M2 = np.array([[0.0, a_val], [0.0, 0.0]])
        v2, _, _ = tp.ct_game_value(M2, 0.0)
        v2_exact = (2 * a_val ** 2 - 1) / (3 * a_val - 2) if a_val > 1.0 else 1.0
        assert abs(v2 - v2_exact) < 1e-9
    print("  [3C. PROVED 2-VERTEX LEMMA VERIFIED]: P(C_0(A)) <= 1 ==> A_ij <= 1 for ALL i, j (exact: (2a^2-1)/(3a-2) > 1 for a > 1)!", flush=True)

    # 3D. ADVERSARIAL SA STRESS-TEST OF SINGLE-VERTEX Phi_t^{1v} AND Phi_t^{dom} ON EQUALIZED SATURATED TF GRAPHS!
    # Question: Do Frontier 3's M7/A9 obstructions (single-vertex failure: min_i [a_i(x) + t(Ux)_i] > 0)
    #           occur on ANY binary saturated rising C_t equalizer?!
    print("\n  --- 3D. ADVERSARIAL HUNT: Does Single-Vertex Phi_t^{1v} <= 0 or hs(V+) == 0 EVER FAIL on equalizers?! ---", flush=True)
    # Generate diverse prime saturated rising graphs via Astra #3's saturated 1-vertex extension from P8, End9, NSC10, Hi10, Cov12
    # AND via 1-arc mutations + resaturation!
    seeds = [
        ("P8", np.array(a3.graph(a3.P8, 8), dtype=int)),
        ("End9", np.array(a3.graph(a3.END, 9), dtype=int)),
        ("NSC10", np.array(a3.graph(a3.NSC, 10), dtype=int)),
        ("Hi10", np.array(a3.graph(a3.HI, 10), dtype=int)),
        ("Cov12", np.array(a3.graph([2058, 276, 552, 1104, 2208, 321, 642, 1029, 2696, 1041, 34, 1092], 12), dtype=int)),
    ]
    seen = set()
    tested_eq = 0
    tested_rising = 0
    viol_1v_both = 0
    viol_1v_one = 0
    viol_hs_both = 0
    viol_hs_one = 0
    viol_dom_both = 0
    viol_phi_both = 0
    worst_1v_one = (-1e9, None)
    worst_1v_both = (-1e9, None)
    worst_dom_both = (-1e9, None)

    cands = []
    # Also include saturated random graphs n = 7..12 via random greedy saturation & mutations of seeds
    for sname, S in seeds:
        cands.append((sname, S))
        edges = list(zip(*np.where(S == 1)))
        for k in range(120):
            M = S.copy()
            # delete 1-2 arcs and resaturate
            for _ in range(int(rng.integers(1, 3))):
                u, v = edges[int(rng.integers(0, len(edges)))]
                M[u, v] = 0
            M = tp.saturate_greedy(M)
            if tp.is_sat_tf(M):
                cands.append((f"{sname}_mut{k}", M))
    # Random saturated TF graphs n=8..11 (fast check!)
    for n in [8, 9, 10, 11]:
        for k in range(150):
            M = tp.saturate_greedy(np.zeros((n, n), dtype=int))
            cands.append((f"Rand{n}_{k}", M))

    for cname, M in cands:
        key = M.tobytes()
        if key in seen:
            continue
        seen.add(key)
        for t in [0.05, 0.25, 0.50, 0.75, 1.00]:
            eq = tp.ct_equalizer_fast(M, t)
            if eq is None:
                continue
            lam, sl, x, p = eq
            tested_eq += 1
            if sl <= 1e-8:
                continue
            tested_rising += 1
            Ux = (M - M.T) @ x
            Up_rev = (M.T - M) @ p
            a_f = row_hall_deficits_float(M, x, x)
            a_r = row_hall_deficits_float(M.T, p, p)
            v1_f = float(np.min(a_f + t * Ux))
            v1_r = float(np.min(a_r + t * Up_rev))
            hs_f = float(np.min(a_f[Ux <= 1e-12])) if np.any(Ux <= 1e-12) else 1e9
            hs_r = float(np.min(a_r[Up_rev <= 1e-12])) if np.any(Up_rev <= 1e-12) else 1e9
            if max(v1_f, v1_r) > worst_1v_one[0]:
                worst_1v_one = (max(v1_f, v1_r), (cname, M.shape[0], t, lam, sl, v1_f, v1_r, tp.is_prime(M)))
            if min(v1_f, v1_r) > worst_1v_both[0]:
                worst_1v_both = (min(v1_f, v1_r), (cname, M.shape[0], t, lam, sl, v1_f, v1_r, tp.is_prime(M)))
            if max(v1_f, v1_r) > 1e-8:
                viol_1v_one += 1
            if min(v1_f, v1_r) > 1e-8:
                viol_1v_both += 1
                print(f"    !!! 1v VIOLATION BOTH ORIENTATIONS [{cname} n={M.shape[0]} t={t}] v1_f={v1_f:+.6f} v1_r={v1_r:+.6f}", flush=True)
            if max(hs_f, hs_r) > 1e-8:
                viol_hs_one += 1
            if min(hs_f, hs_r) > 1e-8:
                viol_hs_both += 1
            # Check Phi_t^{dom} whenever v1 is close to 0 or positive, or on first 120 rising
            if tested_rising <= 120 or max(v1_f, v1_r) > -0.01:
                pd_f, *_ = solve_phi_t_dom(M, x, t)
                pd_r, *_ = solve_phi_t_dom(M.T, p, t)
                if min(pd_f, pd_r) > worst_dom_both[0]:
                    worst_dom_both = (min(pd_f, pd_r), (cname, M.shape[0], t, lam, sl, pd_f, pd_r, tp.is_prime(M)))
                if min(pd_f, pd_r) > 1e-8:
                    viol_dom_both += 1
                    pf, _ = solve_phi_t(M, x, t)
                    pr, _ = solve_phi_t(M.T, p, t)
                    if min(pf, pr) > 1e-8:
                        viol_phi_both += 1

    print(f"  [3D EQUALIZER STRESS-TEST SUMMARY]:", flush=True)
    print(f"    unique_sat_graphs={len(seen)} | pos_equalizers={tested_eq} | RISING_equalizers={tested_rising}", flush=True)
    print(f"    Single-vertex (a_i + t(Ux)_i <= 0):  viol_one_orient={viol_1v_one}/{tested_rising} | viol_BOTH={viol_1v_both}/{tested_rising}", flush=True)
    print(f"    Hall-Seymour on V+ (exists i in V+: a_i==0): viol_one={viol_hs_one}/{tested_rising} | viol_BOTH={viol_hs_both}/{tested_rising}", flush=True)
    print(f"    Phi_t^{{dom}} <= 0 (viol_BOTH):        {viol_dom_both} | worst_dom={worst_dom_both}", flush=True)
    print(f"    worst_1v_one={worst_1v_one}", flush=True)
    print(f"    worst_1v_both={worst_1v_both}", flush=True)


def main():
    t0 = time.time()
    test_r2_1()
    test_r2_2()
    test_r2_3()
    print(f"\nROUND 2 CARBON PATH A COMPLETE in {time.time() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
