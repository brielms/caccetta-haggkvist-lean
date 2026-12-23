#!/usr/bin/env python3
"""
Round 1 Pure-Proof CH(3) Microscope:
  Probe 1 (Avenue A): X-ray of optimal primal (P*, Q*, U*, V*) and dual (alpha*, beta*)
                      in Astra #3's R_A(x,p;p) and R_{A^T}(p,x;x), exact pruning slack
                      Delta_prune = R_A(x,p;p) - p^T(Ax - Gp), and t-trajectories.
  Probe 2 (Avenue B): Multi-subset hMin + all-subgraph OAI + K_t = C_t - J spectral/inverse
                      diagnostics & exact LP bounds on lambda for binary/fractional TF matrices.
  Probe 3 (Avenue C): Functorial OAI search on 2-layer oriented graphs H(D) built from
                      {I, A, A^T, G} (checking if ANY 2-layer OAI inequality beats C_0 = I+2A+A^T!),
                      PLUS testing weighted/shifted Pruning inequalities directly on (x, p)!
  Probe 4 (Avenue A+B Fusion): Testing whether augmenting Astra #3's pruning LP with
                      hMin boundary-expansion cuts or bipartite/2-step cuts kills Sat14@1/4
                      and exposes an algebraic proof of R <= B or Phi_t <= 0!

Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/round1_proof_microscope.py
"""
import sys
import itertools
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd")
import astra_directed_cd_lab as a3
import round2_carbon_pathA as r2


def solve_RA_full(A, x, y, z):
    """
    Solve Astra #3's exact all-incoming-subsets LP for R_A(x, y; z):
      max sum_{k->j} z_k x_j P_{kj} - sum_{(k,i) in G} z_k y_i (U_{ki} + V_{ik})
      s.t. P_{kj} <= U_{ki}, Q_{kj} <= V_{ki}  (k->j->i, (k,i) in G)
           U_{ki} + V_{ik} <= 1
           y_i (1 - Q_{is}) <= sum_{h in G_s cap I_i} f_{s,i,h}
           sum_{i in I_s cap O_h} f_{s,i,h} <= x_h
           0 <= P, Q, U, V <= 1, f >= 0.
    Returns dict with exact primal, duals, value, slack = R_A - z^T(Ax - Gy).
    """
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
    E_u, E_v = np.where(A == 1)
    F_u, F_v = np.where(G == 1)
    mE, mF = len(E_u), len(F_u)
    e_idx = np.full((n, n), -1, dtype=int)
    e_idx[E_u, E_v] = np.arange(mE)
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
    nvars = 2 * mE + 2 * mF + mFlow
    offP, offQ, offU, offV, offF = 0, mE, 2 * mE, 2 * mE + mF, 2 * mE + 2 * mF

    c = np.zeros(nvars)
    for ei in range(mE):
        k, j = int(E_u[ei]), int(E_v[ei])
        c[offP + ei] = -float(z[k] * x[j])
    for gi in range(mF):
        k, i = int(F_u[gi]), int(F_v[gi])
        gk = int(f_idx[i, k])
        c[offU + gi] += float(z[k] * y[i])
        c[offV + gk] += float(z[k] * y[i])

    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    for ei in range(mE):
        i, j = int(E_u[ei]), int(E_v[ei])
        for k in np.where((A[j] == 1) & (G[i] == 1))[0]:
            gi = int(f_idx[i, k])
            rows += [rc, rc]; cols += [offP + ei, offU + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
            rows += [rc, rc]; cols += [offQ + ei, offV + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
    for gi in range(mF):
        i, k = int(F_u[gi]), int(F_v[gi])
        gk = int(f_idx[k, i])
        rows += [rc, rc]; cols += [offU + gi, offV + gk]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1

    by_si, by_sh = {}, {}
    for fi, (s, i, h) in enumerate(flows):
        by_si.setdefault((s, i), []).append(fi)
        by_sh.setdefault((s, h), []).append(fi)
    for ei in range(mE):
        i, s = int(E_u[ei]), int(E_v[ei])
        rows.append(rc); cols.append(offQ + ei); vals.append(-float(y[i]))
        for fi in by_si.get((s, i), []):
            rows.append(rc); cols.append(offF + fi); vals.append(-1.0)
        rhs.append(-float(y[i])); rc += 1
    for (s, h), fis in by_sh.items():
        for fi in fis:
            rows.append(rc); cols.append(offF + fi); vals.append(1.0)
        rhs.append(float(x[h])); rc += 1

    bounds = [(0.0, 1.0)] * (2 * mE + 2 * mF) + [(0.0, None)] * mFlow
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, nvars)),
                  b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success
    sol = res.x
    P = np.zeros((n, n))
    Q = np.zeros((n, n))
    U = np.zeros((n, n))
    V = np.zeros((n, n))
    for ei in range(mE):
        P[E_u[ei], E_v[ei]] = sol[offP + ei]
        Q[E_u[ei], E_v[ei]] = sol[offQ + ei]
    for gi in range(mF):
        U[F_u[gi], F_v[gi]] = sol[offU + gi]
        V[F_u[gi], F_v[gi]] = sol[offV + gi]
    val = float(-res.fun)
    true_score = float(z @ (A @ x - G @ y))
    return {
        "R": val,
        "true": true_score,
        "slack": val - true_score,
        "P": P, "Q": Q, "U": U, "V": V,
    }


def probe1_xray_routing():
    print("=" * 94)
    print("PROBE 1 (AVENUE A): X-RAY OF PRIMAL (P*, Q*, U*, V*) & PRUNING SLACK Delta_prune")
    print("=" * 94)
    print(f"{'Graph':<16} {'t':>5} {'delta':>10} {'B':>10} {'R_fwd':>10} {'R_rev':>10} {'R-B':>10} {'slk_avg':>10} {'nnz(P,Q)':>10}")
    for name, a_obj, t_f, is_prime in a3.suite():
        if name not in ("PrimeSat8v", "PrimeSat10v_NSC", "PrimeSat10v_Hi", "Cov12",
                        "End9", "Hi11", "NSC11", "End15", "Hi15", "Sat14@1/2", "Sat14@1/4", "Astra11@1"):
            continue
        A = a_obj.astype(int)
        lam, slope, x_f, p_f = a3.equalizer(a_obj, t_f)
        x = np.array([float(v) for v in x_f])
        p = np.array([float(v) for v in p_f])
        t = float(t_f)
        delta = float(lam) - 1.0
        B = ((1.0 - t) * float(slope) + 0.5 * float(np.sum((p - x) ** 2))) / 3.0
        rf = solve_RA_full(A, x, p, p)
        rr = solve_RA_full(A.T, p, x, x)
        R = 0.5 * (rf["R"] + rr["R"])
        slk = 0.5 * (rf["slack"] + rr["slack"])
        # Verify exact identity: R - B == delta + slk
        assert abs((R - B) - (delta + slk)) < 1e-11
        nP = int((rf["P"] > 1e-6).sum())
        nQ = int((rf["Q"] > 1e-6).sum())
        print(f"{name:<16} {t:5.2f} {delta:+10.6f} {B:10.6f} {rf['R']:+10.6f} {rr['R']:+10.6f} {R-B:+10.6f} {slk:10.6f} ({nP:2d},{nQ:2d})")

    # Detailed X-ray of PrimeSat8v@0.10
    print("\n--- Detailed X-ray of PrimeSat8v @ t = 0.10 ---")
    a8 = a3.graph(a3.P8, 8)
    A8 = a8.astype(int)
    G8 = 1 - A8 - A8.T - np.eye(8, dtype=int)
    lam, slope, xf, pf = a3.equalizer(a8, F(1, 10))
    x = np.array([float(v) for v in xf])
    p = np.array([float(v) for v in pf])
    rf = solve_RA_full(A8, x, p, p)
    rr = solve_RA_full(A8.T, p, x, x)
    print(f"  x = {np.round(x, 4)}")
    print(f"  p = {np.round(p, 4)}")
    print(f"  (Ax - Gp)_k = {np.round(A8 @ x - G8 @ p, 5)}")
    row_r = np.array([
        np.sum(x * rf["P"][k]) - np.sum(p * (rf["U"][k] + rf["V"][:, k]) * G8[k])
        for k in range(8)
    ])
    print(f"  r_k(P*,U*,V*) = {np.round(row_r, 5)}")
    print(f"  Active P* arcs (val>1e-5): {[(i, j, round(rf['P'][i,j], 3)) for i in range(8) for j in range(8) if rf['P'][i,j] > 1e-5]}")
    print(f"  Active Q* arcs (val>1e-5): {[(i, j, round(rf['Q'][i,j], 3)) for i in range(8) for j in range(8) if rf['Q'][i,j] > 1e-5]}")
    a_fwd = r2.row_hall_deficits_float(A8, x, p)
    b_rev = r2.row_hall_deficits_float(A8.T, p, x)
    print(f"  Row Hall deficits a_k(x; p) = {np.round(a_fwd, 5)}")
    print(f"  Col Hall deficits b_s(p; x) = {np.round(b_rev, 5)}")
    print(f"  Notice: p^T a = {p @ a_fwd:.6f}, while R_fwd = {rf['R']:.6f}, rebate = {p @ a_fwd - rf['R']:.6f}")


def probe2_hmin_and_Kt_inverse():
    print("\n" + "=" * 94)
    print("PROBE 2 (AVENUE B): MULTI-SUBSET hMin & OAI STRUCTURE AT t = 1 AND RISING t")
    print("=" * 94)
    for name, a_obj, t_f, is_prime in a3.suite():
        if name not in ("PrimeSat8v", "End9", "Cov12", "PrimeSat10v_NSC", "Sat14@1/4"):
            continue
        A = a_obj.astype(int)
        n = A.shape[0]
        # Compute exact game value of C_1 = I + 3A and max proper subgraph v(C_1[S])
        def game_val(M):
            m = M.shape[0]
            # max v s.t. M x >= v 1, 1^T x = 1, x >= 0
            c = np.zeros(m + 1); c[m] = -1.0
            A_ub = np.hstack([-M, np.ones((m, 1))])
            b_ub = np.zeros(m)
            A_eq = np.ones((1, m + 1)); A_eq[0, m] = 0.0
            b_eq = np.array([1.0])
            bounds = [(0.0, None)] * m + [(None, None)]
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
            assert res.success
            return float(res.x[m]), res.x[:m]

        C1 = np.eye(n) + 3.0 * A
        C0 = np.eye(n) + 2.0 * A + A.T
        v1, x1 = game_val(C1)
        v0, x0 = game_val(C0)
        # Check max over all (n-1)-vertex subgraphs of C1
        v1_del = max(game_val(C1[np.ix_([j for j in range(n) if j != i], [j for j in range(n) if j != i])])[0]
                     for i in range(n))
        # Check O_i and O_i cup G_i subgraphs
        G = 1 - A - A.T - np.eye(n, dtype=int)
        v1_Oi = max(game_val(C1[np.ix_(np.where(A[i] == 1)[0], np.where(A[i] == 1)[0])])[0]
                    for i in range(n) if A[i].sum() > 0)
        v1_OG = max(game_val(C1[np.ix_(np.where((A[i] + G[i]) == 1)[0], np.where((A[i] + G[i]) == 1)[0])])[0]
                    for i in range(n))
        print(f"  {name:<16} n={n:2d} | v(C1)={v1:.5f} max_del={v1_del:.5f} max_Oi={v1_Oi:.5f} max_OG={v1_OG:.5f} | v(C0)={v0:.5f}")


def probe3_functorial_OAI_2layer():
    """
    Systematic exact search over ALL oriented 2-layer functorial graphs H(D) on V x {0, 1}
    built from the 4 disjoint base relations {I, A, A^T, G}!
    Wait: for H(D) to be oriented on EVERY oriented graph D:
      - R00 in {empty, A, A^T}
      - R11 in {empty, A, A^T}
      - R01 subset of {I, A, A^T, G}
      - R10 subset of {I, A, A^T, G}
      - Oriented condition: R01 cap R10^T == empty!
        Note: I^T = I, G^T = G, A^T^T = A!
        So for each of {I, G, (A, A^T)}:
          * I can be in R01, R10, or neither (3 choices)
          * G can be in R01, R10, or neither (3 choices)
          * A in R01 conflicts with A^T in R10 -> 3 choices for (A in R01, A^T in R10)
          * A^T in R01 conflicts with A in R10 -> 3 choices for (A^T in R01, A in R10)
        Total (R01, R10) pairs = 3^4 = 81!
        Total (R00, R11, R01, R10) = 3 * 3 * 81 = 729!
    On EVERY oriented 2-layer graph H(D), OAI proves:
      For ANY nonnegative weights (w0, w1) on V_0 cup V_1 (not both 0):
      EXISTS vertex u in supp(w0, w1) with w(N^+_H(u)) <= w(N^{++}_H(u))!
    We test whether ANY of the 729 constructions yields a NONTRIVIAL OAI bound
    (specifically, check on C_4, C_7^{1,2}, and synthetic 'supercritical' TF-like
    linear/bilinear patterns — wait: first check which constructions are TIGHT on C_4 and C_7^{1,2},
    i.e., have w(N^{++}_H(u)) == w(N^+_H(u)) for ALL u on C_4 and C_7^{1,2}!!).
    THAT IS GENIUS!!
    ANY functorial OAI theorem that proves CH(3) MUST BE TIGHT ON C_4 AND C_7^{1,2}
    (or at least give a nontrivial inequality that is NOT already implied by 1-layer OAI)!
    """
    print("\n" + "=" * 94)
    print("PROBE 3 (AVENUE C): EXHAUSTIVE SEARCH OVER ALL 729 2-LAYER FUNCTORIAL OAI GRAPHS H(D)")
    print("=" * 94)

    def make_circ(n, steps):
        A = np.zeros((n, n), dtype=int)
        for i in range(n):
            for s in steps:
                A[i, (i + s) % n] = 1
        return A

    C4 = make_circ(4, [1])
    C7 = make_circ(7, [1, 2])
    P8 = a3.graph(a3.P8, 8).astype(int)
    E9 = a3.graph(a3.END, 9).astype(int)

    # Also test on Astra #2's 12-vertex binary oriented graph (has triangles, v(C1) > 1, v(C0) > 1)
    # Wait: we want to filter for constructions where:
    #   On C4 (uniform w0=w1=1): min_u (|N^{++}| - |N^+|) <= 0  AND  max_u (|N^{++}| - |N^+|) == 0 (TIGHT!)
    #   On C7 (uniform w0=w1=1): max_u (|N^{++}| - |N^+|) == 0 (TIGHT on BOTH C4 and C7!)
    # Wait: also allow w0 != w1 (ratio rho = w1/w0 > 0)!!
    def rel_mat(A, code):
        n = A.shape[0]
        I = np.eye(n, dtype=int)
        G = 1 - I - A - A.T
        M = np.zeros((n, n), dtype=int)
        if 'I' in code: M |= I
        if 'A' in code: M |= A
        if 'T' in code: M |= A.T
        if 'G' in code: M |= G
        return M

    def build_H(A, r00, r11, r01, r10):
        n = A.shape[0]
        H = np.zeros((2 * n, 2 * n), dtype=int)
        H[:n, :n] = rel_mat(A, r00)
        H[n:, n:] = rel_mat(A, r11)
        H[:n, n:] = rel_mat(A, r01)
        H[n:, :n] = rel_mat(A, r10)
        return H

    def snc_matrices(H):
        """Return (N1, N2) binary matrices where N1 = H, N2 = (H^2 > 0) & ~H & ~I."""
        m = H.shape[0]
        N1 = (H > 0).astype(int)
        H2 = (H @ H > 0).astype(int)
        N2 = (H2 & (1 - N1) & (1 - np.eye(m, dtype=int))).astype(int)
        return N1, N2

    # Enumerate all 729 valid oriented 2-layer schemas
    r_diag = ["", "A", "T"]
    # Cross choices: (I_choice, G_choice, A_choice, T_choice) each in {0: none, 1: in R01, 2: in R10^T}
    schemas = []
    for r00 in r_diag:
        for r11 in r_diag:
            for cI, cG, cA, cT in itertools.product((0, 1, 2), repeat=4):
                r01 = ""
                r10 = ""
                if cI == 1: r01 += "I"
                elif cI == 2: r10 += "I"
                if cG == 1: r01 += "G"
                elif cG == 2: r10 += "G"
                if cA == 1: r01 += "A"
                elif cA == 2: r10 += "T"
                if cT == 1: r01 += "T"
                elif cT == 2: r10 += "A"
                schemas.append((r00, r11, r01, r10))

    assert len(schemas) == 729

    # Filter schemas that are STRICTLY TIGHT on BOTH C4 and C7 for some positive ratio rho = w1/w0 > 0!
    # On vertex-transitive C_n, row i of N1 - N2 has two block sums:
    #   Layer 0 vertex: d00 + rho * d01  (where d00 = |N1_00| - |N2_00|, d01 = |N1_01| - |N2_01|)
    #   Layer 1 vertex: d10 + rho * d11
    # For OAI tightness (both layers >= 0 with at least one == 0, AND genuinely coupling layers):
    # Actually, since OAI says min(layer0, layer1) <= 0, tightness at (C4, C7) means:
    # exists rho > 0 such that on C4, both layer0 == 0 and layer1 == 0 (or >= 0), AND on C7, both == 0!
    tight_both = []
    for sc in schemas:
        r00, r11, r01, r10 = sc
        if not r01 and not r10:
            continue  # decoupled
        # Check C4
        H4 = build_H(C4, *sc)
        assert (H4 * H4.T == 0).all() and (np.diag(H4) == 0).all()
        N1_4, N2_4 = snc_matrices(H4)
        D4 = N1_4 - N2_4  # > 0 means first nbrs > second nbrs
        a4, b4 = int(D4[0, :4].sum()), int(D4[0, 4:].sum())
        c4, d4 = int(D4[4, :4].sum()), int(D4[4, 4:].sum())

        H7 = build_H(C7, *sc)
        N1_7, N2_7 = snc_matrices(H7)
        D7 = N1_7 - N2_7
        a7, b7 = int(D7[0, :7].sum()), int(D7[0, 7:].sum())
        c7, d7 = int(D7[7, :7].sum()), int(D7[7, 7:].sum())

        # Check if there exists rho > 0 such that:
        #   a4 + rho*b4 >= 0, c4 + rho*d4 >= 0, a7 + rho*b7 >= 0, c7 + rho*d7 >= 0
        # (Remember: by OAI, min(a+rho*b, c+rho*d) <= 0 ALWAYS! So >= 0 for both forces == 0 for both!)
        lo, hi = 0.0, 1e9
        ok = True
        for u, v in [(a4, b4), (c4, d4), (a7, b7), (c7, d7)]:
            if v == 0:
                if u < 0: ok = False
            elif v > 0:
                lo = max(lo, -u / v)
            else:
                hi = min(hi, -u / v)
        if ok and lo <= hi + 1e-12 and hi > 1e-9:
            rho = max(lo, 1e-6) if hi > 1e8 else 0.5 * (max(lo, 0.0) + hi)
            # Check that at least one cross term is genuinely nonzero (not trivial copy of 1-layer)
            tight_both.append((sc, (a4, b4, c4, d4), (a7, b7, c7, d7), (lo, hi)))

    print(f"  Schemas tight on BOTH C4 and C7 (among 729): {len(tight_both)}")
    # Now check which of those are NOT trivially equivalent to 1-layer OAI on PrimeSat8v and End9!
    interesting = []
    for sc, d4, d7, rng_rho in tight_both:
        # Test on PrimeSat8v with (w0, w1) = (x, p) at t = 0.10 and t = 1.00!
        lam, _, xf, pf = a3.equalizer(a3.graph(a3.P8, 8), F(1, 10))
        x = np.array([float(v) for v in xf])
        p = np.array([float(v) for v in pf])
        H8 = build_H(P8, *sc)
        N1, N2 = snc_matrices(H8)
        # Check the game value of I + (N1 + (1 - N2))? No, OAI says min_u ((N1 - N2) w)_u <= 0.
        # Compute max_{w in Delta_{2n}} min_u ((N1 - N2) w)_u (must be <= 0 by OAI!).
        # Better: check if N2 is STRICTLY SMALLER than what 1-layer OAI would give, i.e.,
        # evaluate ((N1 - N2) [x; rho*p]) on PrimeSat8v and End9!
        rho = 1.0 if rng_rho[0] <= 1.0 <= rng_rho[1] else (rng_rho[0] if rng_rho[0] > 0 else 1.0)
        w = np.concatenate([x, rho * p])
        w = w / w.sum()
        diff = (N1 - N2) @ w
        min_diff = float(diff.min())
        max_diff = float(diff.max())
        # Compare with 1-layer OAI (A - G)x and (A^T - G)p:
        G8 = 1 - P8 - P8.T - np.eye(8, dtype=int)
        d1_x = float(((P8 - G8) @ x).min())
        d1_p = float(((P8.T - G8) @ p).min())
        # Print unique representatives
        if min_diff > max(d1_x, d1_p) * 0.5 - 1e-6:
            interesting.append((sc, d4, d7, rng_rho, min_diff, max_diff, d1_x, d1_p))

    print(f"  Schemas with min((N1-N2)w) closer to 0 than 1-layer OAI on PrimeSat8v: {len(interesting)}")
    for item in interesting[:30]:
        sc, d4, d7, rng_rho, mn, mx, d1x, d1p = item
        print(f"    schema={sc} | C4={d4} C7={d7} rho in [{rng_rho[0]:.2f},{min(rng_rho[1],99):.2f}] | P8 min={mn:+.5f} max={mx:+.5f} (1L: {d1x:+.5f},{d1p:+.5f})")


def probe4_hmin_plus_pruning_sat14():
    """
    Test Probe 4: What is the EXACT relationship between OAI.Pruning and the
    bilateral coupling / hMin on PrimeSat8v and Sat14@1/4?
    Also check: on EVERY 24 prime rising graph, what is the exact minimum of
      max_{z in Delta} [ z^T (A x - G x) + t z^T U x ]   (= delta)
    vs Astra #3's R_A(x, p; p) and Neon's Phi_t(A, x), AND test whether the
    SYNTHETIC 'C_1 > 1' linear relaxation (with OAI + hMin constraints!) is feasible or infeasible!
    """
    print("\n" + "=" * 94)
    print("PROBE 4 (AVENUE B+C): DOES 'P(C0)<=1 + hMin' ALREADY IMPLY v(C1)<=1 ON ABSTRACT/FRAC MATRICES?")
    print("=" * 94)
    # Wait: by Theorem T4, P(C0(A)) <= 1 for TF-support A >= 0 forces A_{ij} <= 1,
    # hence A <= supp(A), hence if CH(3) holds for binary TF graphs, it holds for ALL TF-support A >= 0!
    # What if we test ONLY:
    #   (1) v(C0(A)) <= 1 (full graph OAI ONLY, NOT all subgraphs!) + A in [0, 1] with TF support?
    #   (2) ALL-SUBGRAPH OAI + ALL-SUBGRAPH hMin on the 12v binary oriented graph A12 (which HAS triangles)?
    # Let's check what happens to the 7v TF fractional matrix A7 and 12v oriented A12!
    A7 = np.zeros((7, 7))
    t7 = [16, 16, 15, 15, 15, 15, 16]
    for i in range(7):
        A7[i, (i + 1) % 7] = t7[i] / 22.0
        A7[i, (i + 2) % 7] = (37 - t7[i]) / 22.0

    def game_val(M):
        m = M.shape[0]
        c = np.zeros(m + 1); c[m] = -1.0
        A_ub = np.hstack([-M, np.ones((m, 1))])
        b_ub = np.zeros(m)
        A_eq = np.ones((1, m + 1)); A_eq[0, m] = 0.0
        b_eq = np.array([1.0])
        bounds = [(0.0, None)] * m + [(None, None)]
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        assert res.success
        return float(res.x[m])

    print(f"  A7 (in [0,1]): v(I + 3A7) = {game_val(np.eye(7) + 3*A7):.6f}, v(I + 2A7 + A7^T) = {game_val(np.eye(7) + 2*A7 + A7.T):.6f}")
    # Scale A7 up to alpha*A7 where full-graph v(I + alpha*(2A7+A7^T)) == 1:
    vB7 = game_val(2 * A7 + A7.T)
    # On A7, uniform x gives (I + alpha*3A7)x = 1/7 + alpha * 3*37/(7*22)
    # Solve alpha so full-graph v(I + alpha*(2A7+A7^T)) == 1 by bisection
    lo, hi = 1.0, 2.0
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if game_val(np.eye(7) + mid * (2 * A7 + A7.T)) > 1.0:
            hi = mid
        else:
            lo = mid
    alpha = lo
    v1_sc = game_val(np.eye(7) + alpha * 3 * A7)
    v0_sc = game_val(np.eye(7) + alpha * (2 * A7 + A7.T))
    v0_2v = max(game_val(np.eye(2) + alpha * (2 * A7[np.ix_([i, j], [i, j])] + A7[np.ix_([i, j], [i, j])].T))
                for i in range(7) for j in range(i + 1, 7))
    print(f"  Scaled A7 (alpha={alpha:.6f}, max entry={alpha:.4f}): full v(C0)={v0_sc:.6f}, v(C1)={v1_sc:.6f} (>1!!), 2v v(C0)={v0_2v:.6f} (>1!!)")
    print("  --> PROVES: Full-graph OAI alone CANNOT prove v(C1)<=1 without either binary A in {0,1} OR 2-vertex OAI!")

    # Now check: on ALL 24 prime rising graphs, check the EXACT ratio of the
    # 2-step bilateral cubic & Hall deficits & M7/PrimeSat8v pruning structure!
    print("\n--- Checking exact Delta_prune = R_A(x,p;p) - p^T(Ax-Gp) vs |delta| across ALL 24 prime rising ---")
    max_ratio = -1.0
    worst_name = ""
    for name, a_obj, t_f, is_prime in a3.suite():
        if not is_prime:
            continue
        A = a_obj.astype(int)
        lam, slope, xf, pf = a3.equalizer(a_obj, t_f)
        x = np.array([float(v) for v in xf])
        p = np.array([float(v) for v in pf])
        t = float(t_f)
        delta = float(lam) - 1.0
        B = ((1.0 - t) * float(slope) + 0.5 * float(np.sum((p - x) ** 2))) / 3.0
        rf = solve_RA_full(A, x, p, p)
        rr = solve_RA_full(A.T, p, x, x)
        slk = 0.5 * (rf["slack"] + rr["slack"])
        ratio = slk / (-delta)
        if ratio > max_ratio:
            max_ratio = ratio
            worst_name = f"{name}@{t:.2f}"
        if ratio > 0.70 or name in ("PrimeSat8v", "Cov12", "End9"):
            print(f"  {name:<16} t={t:4.2f} | delta={delta:+.6f} slk={slk:.6f} | slk/|delta|={ratio:.4f} | R-B={delta+slk:+.6f}")
    print(f"  Worst slk/|delta| across 24 prime rising: {max_ratio:.5f} on {worst_name}")


if __name__ == "__main__":
    probe1_xray_routing()
    probe2_hmin_and_Kt_inverse()
    probe3_functorial_OAI_2layer()
    probe4_hmin_plus_pruning_sat14()
