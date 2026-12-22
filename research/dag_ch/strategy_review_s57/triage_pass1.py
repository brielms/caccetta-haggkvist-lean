#!/usr/bin/env python3
r"""
Strategic Triage Pass 1 (Zero-Zeno Kill-and-Triage of All 5 Advisor Bets):
  TEST 1 (Unanimous #1 — Astra & Carbon): Try to DESTROY unmodified Frontier 2 (R <= B)
         by breaking Sat14 / PrimeSat8v blowups into PRIME saturated rising graphs!
  TEST 2 (Astra Bet #2 — ODE Barrier): Test (1 - t) v'_+(t) <= 1 - v(t) across all 24
         prime rising curves, Sat14, Astra11, C17, D60, Barrier15, + adversarial SA!
  TEST 3 (Astra Bet #1 — Extremal Graph Surgery / Zykov): Check whether ANY of the 24
         prime rising graphs (or Sat14, Astra11) is a local maximum of v(C_t) under
         (a) 2-path-free arc reversal + resaturation, (b) 1-arc delete + resaturate,
         (c) Zykov vertex clone-replace!
  TEST 4 (Carbon Bet #1 — Path A): Test blow-up-invariant m-normalized U_{2,4}^{dom}
         on Sat14 + prime-twisted blowups AND verify time-t induced-subgraph minimax cuts
         v(C_t[S]) on Sat14 and fractional C_7^{1,2} - eps!
  TEST 5 (Carbon Bet #2 — Path B): Test direct t = 1 Goal 2 Farkas LP coupling full OAI
         dual distributions (y+, y-) + multi-subset hMin cuts on {O_i, I_i, G_i, V\O_i, V\I_i}
         on the binary & fractional adversarial zoo (12v/17v binary oriented, 7v fractional TF,
         PrimeSat8v, Sat14, Astra11, C_7^{1,2})!
"""
import sys
import time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent.parent / "astra_directed_coffee_drop"))
import astra_directed_cd_lab as a3

rng = np.random.default_rng(20261222)


# ============================================================================
# FAST POLYNOMIAL-SIZE EXACT LP FOR FULL R_A(x, y; z) (ALL INCOMING CUTS!)
# ============================================================================

def is_tf(A):
    return int(np.sum((A @ A) * A.T)) == 0


def is_sat_tf(A):
    n = A.shape[0]
    if not is_tf(A):
        return False
    A2 = (A @ A) > 0
    G = 1 - A - A.T - np.eye(n, dtype=int)
    return bool(np.all(A2[G == 1]))


def is_prime(A):
    n = A.shape[0]
    if n <= 2:
        return True
    U = A - A.T
    for i in range(n):
        for j in range(i):
            seen = {i, j}
            todo = [j]
            while todo and len(seen) < n:
                b = todo.pop()
                for k in range(n):
                    if k not in seen and U[k, i] != U[k, b]:
                        seen.add(k)
                        todo.append(k)
            if len(seen) < n:
                return False
    return True


def is_sc(A):
    n = A.shape[0]
    return bool(np.all(np.linalg.matrix_power(np.eye(n, dtype=int) + A, n - 1) > 0))


def ct_game_value(A, t):
    """Exact max_{x in Delta} min_i (C_t x)_i where C_t = I + (2+t)A + (1-t)A^T."""
    n = A.shape[0]
    Ct = np.eye(n) + (2.0 + t) * A + (1.0 - t) * A.T
    c = np.zeros(n + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-Ct, np.ones((n, 1))])
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    bounds = [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs")
    assert res.success
    x = res.x[:n]
    p = np.maximum(0.0, -res.ineqlin.marginals)
    if p.sum() > 0:
        p = p / p.sum()
    return float(res.x[-1]), x, p


def ct_equalizer_fast(A, t):
    """Positive full-support equalizer C_t x = C_t^T p = lam 1."""
    n = A.shape[0]
    Ct = np.eye(n) + (2.0 + t) * A + (1.0 - t) * A.T
    try:
        xr = np.linalg.solve(Ct, np.ones(n))
        pr = np.linalg.solve(Ct.T, np.ones(n))
    except np.linalg.LinAlgError:
        return None
    sx, sp = float(xr.sum()), float(pr.sum())
    if sx <= 1e-10 or sp <= 1e-10:
        return None
    x, p = xr / sx, pr / sp
    if np.min(x) > 1e-8 and np.min(p) > 1e-8:
        lam = 1.0 / sx
        slope = float(p @ (A - A.T) @ x)
        return lam, slope, x, p
    return None


def solve_RA_poly(A, x, y, z):
    """
    Exact polynomial-size LP for Astra #3 R_A(x, y; z) with ALL incoming Hall cuts (1):
      max sum_k z_k [ sum_{j in O_k} x_j P_{kj} - sum_{i in G_k} y_i (U_{ki} + V_{ik}) ]
      s.t. P_{ij} <= U_{ik}, Q_{ij} <= V_{ik} (j in O_i cap I_k, k in G_i),
           U_{ik} + V_{ki} <= 1,
           For each col s: exists f_{s,i,h} >= 0 (i in I_s, h in G_s cap I_i) with
             sum_h f_{s,i,h} + y_i Q_{is} >= y_i   (all i in I_s)
             sum_i f_{s,i,h} <= x_h                (all h in G_s).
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

    # Flow vars f_{s,i,h} for s, i in I_s (A[i,s]=1), h in G_s cap I_i (G[h,s]=1 and A[h,i]=1)
    flows = []  # (s, i, h)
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

    # Maximize -> minimize -c
    c = np.zeros(nvars)
    c[offP:offP + mE] = -(z[E_u] * x[E_v])
    c[offU:offU + mF] = +(z[F_u] * y[F_v])
    c[offV:offV + mF] = +(z[F_v] * y[F_u])

    rows, cols, vals, rhs = [], [], [], []
    rc = 0
    # Coverage constraints
    for ei in range(mE):
        i, j = E_u[ei], E_v[ei]
        ks = np.where((A[j] == 1) & (G[i] == 1))[0]
        for k in ks:
            gi = f_idx[i, k]
            rows += [rc, rc]; cols += [offP + ei, offU + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
            rows += [rc, rc]; cols += [offQ + ei, offV + gi]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
    # Conflict constraints U_{ik} + V_{ki} <= 1
    for gi in range(mF):
        i, k = F_u[gi], F_v[gi]
        gk = f_idx[k, i]
        rows += [rc, rc]; cols += [offU + gi, offV + gk]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1

    # Flow constraints per column s
    # Group flows by (s, i) and (s, h)
    by_si = {}
    by_sh = {}
    for fi, (s, i, h) in enumerate(flows):
        by_si.setdefault((s, i), []).append(fi)
        by_sh.setdefault((s, h), []).append(fi)
    # -sum_h f_{s,i,h} - y_i Q_{is} <= -y_i
    for ei in range(mE):
        i, s = int(E_u[ei]), int(E_v[ei])
        rows.append(rc); cols.append(offQ + ei); vals.append(-float(y[i]))
        for fi in by_si.get((s, i), []):
            rows.append(rc); cols.append(offF + fi); vals.append(-1.0)
        rhs.append(-float(y[i])); rc += 1
    # sum_i f_{s,i,h} <= x_h
    for (s, h), fis in by_sh.items():
        for fi in fis:
            rows.append(rc); cols.append(offF + fi); vals.append(1.0)
        rhs.append(float(x[h])); rc += 1

    bounds = [(0.0, 1.0)] * (2 * mE + 2 * mF) + [(0.0, None)] * mFlow
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, nvars)),
                  b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success, f"RA LP failed: {res.message}"
    return float(-res.fun)


def eval_frontier2_RB(A, t, eq=None):
    """Exact full R - B for Astra #3 Eq. (5) at equalizer (x, p)."""
    if eq is None:
        eq = ct_equalizer_fast(A, t)
    if eq is None:
        return None
    lam, slope, x, p = eq
    Rf = solve_RA_poly(A, x, p, p)
    Rr = solve_RA_poly(A.T, p, x, x)
    R_bilat = 0.5 * (Rf + Rr)
    d = p - x
    B = (1.0 - t) * slope / 3.0 + float(d @ d) / 6.0
    return R_bilat - B, R_bilat, B, lam, slope, x, p


def saturate_greedy(A):
    """Greedily add legal TF arcs until arc-maximal."""
    n = A.shape[0]
    A = A.copy()
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if A[i, j] == 1 or A[j, i] == 1:
            continue
        if not np.any((A[j] == 1) & (A[:, i] == 1)):
            A[i, j] = 1
    return A


# ============================================================================
# TEST 1: UNANIMOUS #1 — TRY TO DESTROY FRONTIER 2 (R <= B) ON PRIME TWISTS!
# ============================================================================

def run_test_1():
    print("\n" + "=" * 78, flush=True)
    print("TEST 1 (UNANIMOUS #1): TRY TO DESTROY FRONTIER 2 (R <= B) VIA PRIME TWISTS", flush=True)
    print("=" * 78, flush=True)
    # 1A. Calibrate poly LP against Astra #3 exact rational Sat14@1/2 and Sat14@1/4!
    Sat14 = np.array(a3.substitution([(1, ()), (4, (1,)), (1, ()), (8, (1, 3))]), dtype=int)
    eq_half = ct_equalizer_fast(Sat14, 0.5)
    lam_h, sl_h, x_h, p_h = eq_half
    R_xx = solve_RA_poly(Sat14, x_h, x_h, x_h)
    R_xp = solve_RA_poly(Sat14, x_h, p_h, p_h)
    rmb_h, R_h, B_h, *_ = eval_frontier2_RB(Sat14, 0.5, eq_half)
    print(f"  [CALIB Sat14@1/2] R_A(x,x;x)*642^2={R_xx*642**2:+.4f} (exp -10), "
          f"R_A(x,p;p)*642^2={R_xp*642**2:+.4f} (exp +22), (R-B)*642^2={rmb_h*642**2:+.4f} (exp -10)", flush=True)
    assert abs(R_xx * 642**2 + 10.0) < 1e-4 and abs(R_xp * 642**2 - 22.0) < 1e-4

    rmb_q, R_q, B_q, lam_q, sl_q, x_q, p_q = eval_frontier2_RB(Sat14, 0.25)
    print(f"  [EXACT FULL Sat14@1/4] nonprime! lam={lam_q:.6f} slope={sl_q:+.6f} | "
          f"FULL (R-B) = {rmb_q:+.8f} (x 1658^2 = {rmb_q*1658**2:+.4f}, exp +78!)", flush=True)

    # Also test other blowups of C4 & PrimeSat8v (non-prime baseline!)
    C7_12 = np.zeros((7, 7), dtype=int)
    for i in range(7):
        C7_12[i, (i + 1) % 7] = 1
        C7_12[i, (i + 2) % 7] = 1

    # Helper: substitute block B into vertex v0 of base H
    def sub_vertex(H, v0, B):
        nH, nB = H.shape[0], B.shape[0]
        N = nH - 1 + nB
        M = np.zeros((N, N), dtype=int)
        # Keep vertices != v0 as 0..nH-2, put B at nH-1..N-1
        other = [i for i in range(nH) if i != v0]
        for a_i, u in enumerate(other):
            for b_i, v in enumerate(other):
                M[a_i, b_i] = H[u, v]
            if H[u, v0]:
                M[a_i, nH - 1:] = 1
            if H[v0, u]:
                M[nH - 1:, a_i] = 1
        M[nH - 1:, nH - 1:] = B
        return M

    P8 = np.array(a3.graph(a3.P8, 8), dtype=int)
    # Check nonprime blowups of Sat14 (replace K1 by C4/C7) and PrimeSat8v[v0 -> C7_12]
    seeds = [("Sat14", Sat14, [0.15, 0.25, 0.35])]
    Sat17 = np.array(a3.substitution([(1, ()), (4, (1,)), (1, ()), (11, (1, 2, 3))]), dtype=int)
    Sat15_C5 = np.array(a3.substitution([(1, ()), (5, (1,)), (1, ()), (8, (1, 3))]), dtype=int)
    Sat17_b = np.array(a3.substitution([(1, ()), (4, (1,)), (5, (1,)), (7, (1, 2))]), dtype=int)
    seeds.append(("Sat17_C11", Sat17, [0.15, 0.25, 0.35]))
    seeds.append(("Sat15_C5", Sat15_C5, [0.15, 0.25, 0.35]))
    seeds.append(("Sat17_mix", Sat17_b, [0.15, 0.25, 0.5]))
    for v0 in [0, 1, 5]:
        P8_C7 = sub_vertex(P8, v0, C7_12)
        seeds.append((f"P8_v{v0}_C7(14v)", P8_C7, [0.05, 0.1, 0.2]))

    for sname, S, tlist in seeds:
        for t in tlist:
            out = eval_frontier2_RB(S, t)
            if out is not None and out[4] > 1e-8:
                print(f"  [BASE {sname:16s} t={t:.2f}] prime={is_prime(S)} sat={is_sat_tf(S)} "
                      f"lam={out[3]:.5f} slope={out[4]:+.6f} | R-B={out[0]:+.8f}", flush=True)

    # 1B. AGGRESSIVE PRIME-TWIST KILL HUNT ON Sat14, Sat17_C11, Sat15_C5, AND P8_C7!
    # Strategy 1: Break modules by adding 1 or 2 small-mass distinguisher vertices (via Astra #3's exact saturated extension!)
    # Strategy 2: Break modules in-place by deleting/flipping 1-3 arcs touching modules + greedy resaturation!
    prime_rising_tested = 0
    prime_violations = []
    worst_prime = (-1e9, None)
    fail_reasons = {"not_prime": 0, "not_sat": 0, "no_pos_eq": 0, "not_rising": 0}

    # Method A: Saturated 1-vertex & 2-vertex extensions of Sat14 (15v, 16v) that break BOTH C4 & C8 modules!
    def extend_sat_random(base, tries=250):
        n = base.shape[0]
        exts = []
        for _ in range(tries):
            # Pick random S (out-neighbors of new vertex v) of size 3..n//2
            k = int(rng.integers(2, max(3, n // 2 + 1)))
            S_idx = rng.choice(n, size=k, replace=False)
            S_mask = np.zeros(n, dtype=bool)
            S_mask[S_idx] = True
            # N+(S)
            outS = np.any(base[S_idx] == 1, axis=0)
            T_mask = (~S_mask) & (~outS)
            if not np.any(T_mask):
                continue
            # Check condition: every vertex in outS \ S hits T
            need = outS & (~S_mask)
            if np.any(need):
                # For each u in need, must have an arc to some t in T
                if not np.all(np.any(base[np.ix_(np.where(need)[0], np.where(T_mask)[0])] == 1, axis=1)):
                    continue
            # Also check reverse saturation for new vertex gaps (outS \ S): each u in outS\S needs 2-path u->t->v (already true!)
            # and v->s->u (already true since u in outS)!
            M = np.zeros((n + 1, n + 1), dtype=int)
            M[:n, :n] = base
            M[n, np.where(S_mask)[0]] = 1
            M[np.where(T_mask)[0], n] = 1
            if is_sat_tf(M):
                exts.append(M)
        return exts

    print("\n  --- Hunting PRIME SATURATED RISING twists of Sat14 / Sat15 / P8_C7 ---", flush=True)
    cand_graphs = []

    # 1. Saturated extensions of Sat14 (15v and 16v)
    ext15 = extend_sat_random(Sat14, tries=1200)
    print(f"    Sat14 1-vertex saturated extensions found: {len(ext15)} (prime: {sum(is_prime(M) for M in ext15)})", flush=True)
    for idx, M in enumerate(ext15):
        if is_prime(M):
            cand_graphs.append((f"Sat14_ext15_{idx}", M, [0.1, 0.25, 0.4]))
    # 2-vertex extensions of Sat14 (16v) — first extend by 1 breaking C8, then 1 breaking C4!
    ext16_cnt = 0
    for M15 in ext15[:35]:
        e16 = extend_sat_random(M15, tries=120)
        for M16 in e16:
            if is_prime(M16):
                cand_graphs.append((f"Sat14_ext16_{ext16_cnt}", M16, [0.1, 0.25, 0.4]))
                ext16_cnt += 1
                if ext16_cnt >= 60:
                    break
        if ext16_cnt >= 60:
            break
    print(f"    Sat14 2-vertex PRIME saturated extensions queued: {ext16_cnt}", flush=True)

    # 2. In-place minimal arc twists of Sat14, Sat15_C5, Sat17_C11, P8_C7 (delete 1-4 arcs touching modules + resaturate)
    for bname, B_mat, tlist in seeds:
        edges = list(zip(*np.where(B_mat == 1)))
        for tr in range(180):
            M = B_mat.copy()
            k_del = int(rng.integers(1, 5))
            for _ in range(k_del):
                u, v = edges[int(rng.integers(0, len(edges)))]
                M[u, v] = 0
            M = saturate_greedy(M)
            if not is_prime(M):
                fail_reasons["not_prime"] += 1
                continue
            if not is_sat_tf(M):
                fail_reasons["not_sat"] += 1
                continue
            cand_graphs.append((f"Twist_{bname}_{tr}", M, tlist))

    # 3. Also test 1-vertex / 2-vertex extensions of P8_v0_C7 (15v, 16v)
    P8_C7_0 = sub_vertex(P8, 0, C7_12)
    e15_p8 = extend_sat_random(P8_C7_0, tries=600)
    p_e15 = [M for M in e15_p8 if is_prime(M)]
    print(f"    P8[v0->C7] 1-vertex PRIME saturated extensions found: {len(p_e15)}", flush=True)
    for idx, M in enumerate(p_e15[:40]):
        cand_graphs.append((f"P8C7_ext15_{idx}", M, [0.05, 0.15, 0.25]))

    seen_hashes = set()
    for cname, M, tlist in cand_graphs:
        hkey = M.tobytes()
        if hkey in seen_hashes:
            continue
        seen_hashes.add(hkey)
        for t in tlist:
            eq = ct_equalizer_fast(M, t)
            if eq is None:
                fail_reasons["no_pos_eq"] += 1
                continue
            lam, slope, x, p = eq
            if slope <= 1e-8:
                fail_reasons["not_rising"] += 1
                continue
            prime_rising_tested += 1
            rmb, R_val, B_val, *_ = eval_frontier2_RB(M, t, eq)
            if rmb > worst_prime[0]:
                worst_prime = (rmb, (cname, M.shape[0], t, lam, slope, R_val, B_val, float(np.min(x)), float(np.min(p))))
            if rmb > 1e-7:
                prime_violations.append((rmb, cname, M.shape[0], t, lam, slope, R_val, B_val))
                print(f"  !!! PRIME VIOLATION OF FRONTIER 2 (R > B) !!! [{cname} n={M.shape[0]} t={t}] "
                      f"lam={lam:.6f} slope={slope:+.6f} | R={R_val:+.8f} B={B_val:+.8f} R-B={rmb:+.8f}", flush=True)

    print(f"  [TEST 1 SUMMARY] unique_prime_cand={len(seen_hashes)} | prime_rising_tested={prime_rising_tested} | "
          f"PRIME_VIOLATIONS(R>B)={len(prime_violations)} | fails={fail_reasons}", flush=True)
    if worst_prime[1] is not None:
        print(f"  [WORST PRIME RISING] R-B={worst_prime[0]:+.8f} | details={worst_prime[1]}", flush=True)
    return len(prime_violations), worst_prime


# ============================================================================
# TEST 2: ASTRA BET #2 — DIRECT ODE BARRIER (1 - t) v'_+(t) <= 1 - v(t)
# ============================================================================

def run_test_2():
    print("\n" + "=" * 78, flush=True)
    print("TEST 2 (ASTRA BET #2): DIRECT ODE BARRIER (1 - t) v'_+(t) <= 1 - v(t)", flush=True)
    print("=" * 78, flush=True)
    t_grid = [0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.95]
    eps = 1e-4

    def max_ode_ratio(A):
        best_r = -1e9
        best_info = None
        for t in t_grid:
            v0, _, _ = ct_game_value(A, t)
            v1, _, _ = ct_game_value(A, t + eps)
            dv = (v1 - v0) / eps
            gap = 1.0 - v0
            if gap <= 1e-9:
                if dv > 1e-9:
                    return 1e9, (t, v0, dv)
                continue
            ratio = (1.0 - t) * dv / gap
            if ratio > best_r:
                best_r = ratio
                best_info = (t, v0, dv, (1.0 - t) * dv - gap)
        return best_r, best_info

    worst_r = -1e9
    worst_rec = None
    viols = 0
    for name, A_obj, t_fr, is_p in a3.suite():
        A = np.array(A_obj, dtype=int)
        r, info = max_ode_ratio(A)
        if r > worst_r:
            worst_r = r
            worst_rec = (name, r, info)
        if r > 1.0 + 1e-5:
            viols += 1
            print(f"  !!! ODE VIOLATION !!! [{name}] ratio={r:.6f} info={info}", flush=True)
    print(f"  [Suite 30 graphs] max (1-t)v'_+/(1-v) = {worst_r:.6f} at {worst_rec} | viols={viols}", flush=True)

    # Adversarial SA directly maximizing (1 - t) v'_+(t) / (1 - v(t)) on TF graphs n = 7..14!
    sa_best = (-1e9, None)
    for n in [7, 8, 9, 10, 12, 14]:
        for r_i in range(6):
            A = saturate_greedy(np.zeros((n, n), dtype=int))
            cur_r, cur_inf = max_ode_ratio(A)
            for st in range(60):
                M = A.copy()
                # Flip/toggle 1 random pair preserving TF
                for _ in range(15):
                    i = int(rng.integers(0, n))
                    j = int(rng.integers(0, n - 1))
                    if j >= i:
                        j += 1
                    st_old = 1 if M[i, j] else (2 if M[j, i] else 0)
                    cands = [s for s in (0, 1, 2) if s != st_old]
                    rng.shuffle(cands)
                    ok = False
                    for sc_ in cands:
                        M[i, j] = 1 if sc_ == 1 else 0
                        M[j, i] = 1 if sc_ == 2 else 0
                        if sc_ == 0:
                            ok = True; break
                        u, v_ = (i, j) if sc_ == 1 else (j, i)
                        if not np.any((M[v_] == 1) & (M[:, u] == 1)):
                            ok = True; break
                    if ok:
                        break
                    M[i, j], M[j, i] = A[i, j], A[j, i]
                nr, ninf = max_ode_ratio(M)
                if nr >= cur_r or rng.random() < np.exp((nr - cur_r) / 0.05):
                    A, cur_r, cur_inf = M, nr, ninf
                if cur_r > sa_best[0]:
                    sa_best = (cur_r, (n, cur_inf, A.copy()))
        print(f"  [ODE SA through n={n:2d}] best ratio = {sa_best[0]:.6f} info={sa_best[1][1]}", flush=True)
        if sa_best[0] > 1.0 + 1e-4:
            print(f"  !!! ODE BARRIER KILLED AT n={sa_best[1][0]}: ratio={sa_best[0]:.6f} > 1 !!!", flush=True)
            break
    return worst_r, sa_best[0]


# ============================================================================
# TEST 3: ASTRA BET #1 — EXTREMAL GRAPH SURGERY / ZYKOV AT FIXED t
# ============================================================================

def run_test_3():
    print("\n" + "=" * 78, flush=True)
    print("TEST 3 (ASTRA BET #1): EXTREMAL GRAPH SURGERY / ZYKOV ON ALL 24 PRIME RISING", flush=True)
    print("=" * 78, flush=True)
    local_maxima = 0
    total_prime = 0
    for name, A_obj, t_fr, is_p in a3.suite():
        if not is_p:
            continue
        total_prime += 1
        A = np.array(A_obj, dtype=int)
        n = A.shape[0]
        t = float(t_fr)
        v0, _, _ = ct_game_value(A, t)

        best_rev = (-1e9, None)
        best_del = (-1e9, None)
        best_clone = (-1e9, None)

        # Surgery 1: Reverse any arc u->v with NO alternate forward 2-step path u->w->v, then resaturate!
        A2 = A @ A
        for u in range(n):
            for v in range(n):
                if A[u, v] == 1 and A2[u, v] == 0:
                    M = A.copy()
                    M[u, v] = 0
                    M[v, u] = 1
                    assert is_tf(M)
                    # Add any newly legal arcs greedily (try 3 orders)
                    for _ in range(2):
                        Ms = saturate_greedy(M)
                        vm, _, _ = ct_game_value(Ms, t)
                        if vm - v0 > best_rev[0]:
                            best_rev = (vm - v0, (u, v, vm))

        # Surgery 2: Delete 1 arc + try adding a newly legal arc & resaturating
        edges = list(zip(*np.where(A == 1)))
        for u, v in edges:
            M = A.copy()
            M[u, v] = 0
            # Find newly legal arcs (not u->v)
            M2 = M @ M
            for a_i in range(n):
                for b_i in range(n):
                    if a_i != b_i and M[a_i, b_i] == 0 and M[b_i, a_i] == 0 and not (a_i == u and b_i == v):
                        if M2[b_i, a_i] == 0:
                            M2c = M.copy()
                            M2c[a_i, b_i] = 1
                            vm, _, _ = ct_game_value(M2c, t)
                            if vm - v0 > best_del[0]:
                                best_del = (vm - v0, ((u, v), (a_i, b_i), vm))

        # Surgery 3: Zykov clone-replace (replace vertex v by clone of vertex u)
        for v in range(n):
            for u in range(n):
                if u == v:
                    continue
                M = A.copy()
                M[v, :] = A[u, :]
                M[:, v] = A[:, u]
                M[v, u] = 0
                M[u, v] = 0
                M[v, v] = 0
                assert is_tf(M)
                vm, _, _ = ct_game_value(M, t)
                if vm - v0 > best_clone[0]:
                    best_clone = (vm - v0, (v, u, vm))

        best_all = max(best_rev[0], best_del[0], best_clone[0])
        is_locmax = (best_all <= 1e-7)
        if is_locmax:
            local_maxima += 1
        print(
            f"  [{name:16s} n={n:2d} t={t:.2f}] v0={v0:.5f} | "
            f"d_rev={best_rev[0]:+.5f} d_swap={best_del[0]:+.5f} d_zykov={best_clone[0]:+.5f} | "
            f"{'LOCAL MAX!' if is_locmax else 'IMPROVABLE'}",
            flush=True,
        )
    print(f"  [TEST 3 SUMMARY] Local maxima under Surgeries 1-3: {local_maxima} / {total_prime}", flush=True)
    return local_maxima, total_prime


# ============================================================================
# TEST 4: CARBON BET #1 (PATH A) — m-NORMALIZED BLOW-UP RESERVE & TIME-t CUTS
# ============================================================================

def run_test_4():
    print("\n" + "=" * 78, flush=True)
    print("TEST 4 (CARBON BET #1): BLOW-UP-INVARIANT RESERVE & TIME-t SUBGRAPH CUTS", flush=True)
    print("=" * 78, flush=True)
    Sat14 = np.array(a3.substitution([(1, ()), (4, (1,)), (1, ()), (8, (1, 3))]), dtype=int)
    eq = ct_equalizer_fast(Sat14, 0.25)
    lam, slope, x, p = eq
    m = 0.5 * (x + p)
    d = p - x
    chi2 = float(np.sum((d ** 2) / m))
    eucl = float(np.sum(d ** 2))
    print(f"  [Sat14@1/4] lam={lam:.6f} slope={slope:+.6f} | ||d||^2/6 = {eucl/6:.8f} vs chi2(d,m)/6 = {chi2/6:.8f} ({chi2/eucl:.1f}x larger!)", flush=True)

    # Check time-t induced-subgraph minimax cut on Sat14@1/4: pick 1 representative per module!
    # Blocks of Sat14: {0}, {1..4}, {5}, {6..13} -> S = {0, 1, 5, 6} (4v C4!) and S_keep8 = {0, 1, 5, 6..13} (11v Astra11!)
    for sname, S_idx in [("C4_rep(4v)", [0, 1, 5, 6]), ("Astra11_sub(11v)", [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
                         ("Drop_v0(13v)", list(range(1, 14))), ("Drop_C8_1v(13v)", list(range(13)))]:
        subA = Sat14[np.ix_(S_idx, S_idx)]
        vs, _, _ = ct_game_value(subA, 0.25)
        print(f"  [Time-t Subgraph Sat14@1/4 {sname:18s}] v(C_t[S]) = {vs:.6f} vs lam(Sat14) = {lam:.6f} (diff={vs - lam:+.6f})", flush=True)

    # Check fractional diluted C_7^{1,2} - eps * e_0 e_2^T at t = 0.5
    C7 = np.zeros((7, 7), dtype=float)
    for i in range(7):
        C7[i, (i + 1) % 7] = 1.0
        C7[i, (i + 2) % 7] = 1.0
    A_frac = C7.copy()
    A_frac[0, 2] -= 0.1
    vf, _, _ = ct_game_value(A_frac, 0.5)
    max_sub_f = -1e9
    for drop in range(7):
        idx = [i for i in range(7) if i != drop]
        vs, _, _ = ct_game_value(A_frac[np.ix_(idx, idx)], 0.5)
        max_sub_f = max(max_sub_f, vs)
    print(f"  [Diluted C7 (eps=0.1, t=0.5)] v(C_t) = {vf:.6f} | max 6v subgraph v(C_t[S]) = {max_sub_f:.6f} (diff={max_sub_f - vf:+.6f})", flush=True)


# ============================================================================
# TEST 5: CARBON BET #2 (PATH B) — DIRECT t=1 GOAL 2 FARKAS LP PROBE
# ============================================================================

def run_test_5():
    print("\n" + "=" * 78, flush=True)
    print("TEST 5 (CARBON BET #2): DIRECT t=1 FULL-OAI DUAL + MULTI-SUBSET hMin FARKAS LP", flush=True)
    print("=" * 78, flush=True)
    # Non-circular test:
    # Given an oriented graph A, suppose we ONLY enforce:
    #   (1) All OAI duals y+, y- (v(C0) <= 1, v(C0^T) <= 1) via C0^T y+ <= v(C0) 1, C0 y- <= v(C0^T) 1,
    #   (2) Canonical partition hMin cuts on U in {O_i, I_i, G_i, V\O_i, V\I_i} (both D[U] and D^op[U]):
    #       for each proper nonempty U, compute optimal CH(3) dual w_U on D[U] (i.e. (I+3A[U])^T w_U <= v_U 1),
    #       and impose w_U^T (I + 3 A[U]) p_U <= v_U * sum_{u in U} p_u (Wait: on ANY real p, that ALWAYS holds!).
    # Wait: the non-circular question is: what is the MAXIMUM lambda achievable by ANY matrix-entry-free
    # vector p in Delta_n satisfying (I + 3 A) p >= lambda 1 vs ONLY those canonical-subset + OAI constraints?
    # Better yet: test directly on graphs where v(I + 3 A) > 1 (NON-TF 12v binary from Astra #2 §1.2,
    # and 7v fractional TF from Astra #2 §1.1!), AND check whether ALL proper subgraphs of those
    # graphs satisfy CH(3) while full OAI + hMin cuts separate them — AND check on binary TF graphs
    # whether the canonical-partition LP on (I + 3 A) ALREADY gives lambda_max <= 1 WITHOUT knowing CH(3)!
    # Wait: let's test the exact LP: given D (binary TF), maximize lambda over p in Delta_n subject to:
    #   - Every vertex i: p_i + 3 (A p)_i >= lambda  (wait: that IS v(I+3A) <= 1 already!)
    # To test whether ONLY the canonical-partition hMin + full OAI inequalities IMPLY v(I+3A) <= 1
    # WITHOUT using the rest of A's matrix structure:
    # Treat the inter-subset edge flows / vertex out-masses as free variables subject ONLY to:
    #   (a) Full OAI duals on D and D^op: (y^+)^T C_0 p <= 1 and (y^-)^T C_0^T p <= 1,
    #   (b) For every i: hMin on O_i gives p(O_i) + 3 p(O_i^{(2)}) >= lambda (already in Capstone!),
    #   (c) For every i: hMin on I_i, G_i, V\O_i, V\I_i (both D and D^op) gives exact lower bounds on
    #       internal edge masses / crossing edge masses!
    # Even cleaner & 100% non-circular: test whether the 7v fractional TF witness (Astra #2 §1.1) and
    # 12v binary oriented witness (Astra #2 §1.2, scaled so v(2A+A^T) = 1!) satisfy OAI AND hMin!
    # 1. Astra #2 §1.1 7v fractional TF witness (t = [16,16,15,15,15,15,16], A_{i,i+1}=t_i, A_{i,i+2}=37-t_i):
    t7 = [16, 16, 15, 15, 15, 15, 16]
    A7 = np.zeros((7, 7), dtype=float)
    for i in range(7):
        A7[i, (i + 1) % 7] = t7[i]
        A7[i, (i + 2) % 7] = 37 - t7[i]
    # Scale by s so v(I + 2A + A^T) == 1 (exact OAI boundary!)
    # Find s via binary search
    lo, hi = 0.0, 0.1
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        v0, _, _ = ct_game_value(mid * A7, 0.0)
        if v0 <= 1.0:
            lo = mid
        else:
            hi = mid
    s7 = lo
    v0_7, _, _ = ct_game_value(s7 * A7, 0.0)
    v1_7, x1_7, _ = ct_game_value(s7 * A7, 1.0)
    max_sub_7 = max(ct_game_value((s7 * A7)[np.ix_([j for j in range(7) if j != d], [j for j in range(7) if j != d])], 1.0)[0] for d in range(7))
    print(f"  [7v Frac TF @ OAI=1] v(C_0)={v0_7:.6f} | v(I+3A)={v1_7:.6f} (>1: {v1_7>1}) | max 6v sub v(I+3A[S])={max_sub_7:.6f}", flush=True)

    # 2. Astra #2 §1.2 12v binary oriented witness (Z_12 steps {1,2,4,5,9} minus 0->4, 2->6)
    A12 = np.zeros((12, 12), dtype=float)
    for i in range(12):
        for st in (1, 2, 4, 5, 9):
            A12[i, (i + st) % 12] = 1.0
    A12[0, 4] = 0.0
    A12[2, 6] = 0.0
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        v0, _, _ = ct_game_value(mid * A12, 0.0)
        if v0 <= 1.0:
            lo = mid
        else:
            hi = mid
    s12 = lo
    v0_12, _, _ = ct_game_value(s12 * A12, 0.0)
    v1_12, _, _ = ct_game_value(s12 * A12, 1.0)
    max_sub_12 = max(ct_game_value((s12 * A12)[np.ix_([j for j in range(12) if j != d], [j for j in range(12) if j != d])], 1.0)[0] for d in range(12))
    print(f"  [12v Bin NonTF @ OAI=1] v(C_0)={v0_12:.6f} | v(I+3A)={v1_12:.6f} (>1: {v1_12>1}) | max 11v sub v(I+3A[S])={max_sub_12:.6f}", flush=True)

    # 3. Direct Path B Farkas slack check on our actual prime saturated TF zoo:
    # For a binary TF graph D, compute:
    #   (a) full OAI duals y+, y- achieving C0^T y+ <= v(C0) 1, C0 y- <= v(C0^T) 1,
    #   (b) check on canonical subsets U = V \ O_i, V \ I_i, O_i, I_i, G_i whether combining
    #       the OAI duals with hSecNbr + canonical-partition Shen bounds separates v(I+3A) <= 1!
    # Specifically check the EXACT Weighted-Shen + Dual-OAI inequality:
    # On any TF graph, let y+ be an OAI dual (C0^T y+ <= 1), so (y+)^T (I + 2A + A^T) x <= 1.
    # For CH(3) counterexample (I + 3A) x > 1, this forces (y+)^T (A - A^T) x > 0!
    # Check what (y+)^T (I + 3A) x - 1 vs Shen's transitive triangle mass T(O_i) looks like on PrimeSat8v, Sat14, Astra11!
    for name, A_obj, t_fr, is_p in list(a3.suite())[:6] + list(a3.suite())[-4:]:
        A = np.array(A_obj, dtype=float)
        n = A.shape[0]
        v0, x0, y0 = ct_game_value(A, 0.0)
        v1, x1, y1 = ct_game_value(A, 1.0)
        # Check y0^T (I + 3 A) x1 (how much OAI dual y0 ALREADY bounds x1!)
        y0_c1_x1 = float(y0 @ (np.eye(n) + 3.0 * A) @ x1)
        # Check reverse OAI dual y0_rev on A^T
        _, _, y0r = ct_game_value(A.T, 0.0)
        y0r_c1_x1 = float(y0r @ (np.eye(n) + 3.0 * A) @ x1)
        # Check canonical subset max v(I+3A[U]) over U in {O_i, I_i, G_i, V\O_i, V\I_i}
        G = 1.0 - np.eye(n) - A - A.T
        max_can = 0.0
        for i in range(n):
            for mask in [A[i] > 0.5, A[:, i] > 0.5, G[i] > 0.5, A[i] < 0.5, A[:, i] < 0.5]:
                idx = np.where(mask)[0]
                if 0 < len(idx) < n:
                    vs, _, _ = ct_game_value(A[np.ix_(idx, idx)], 1.0)
                    if vs > max_can:
                        max_can = vs
        print(f"  [PathB {name:16s} n={n:2d}] v(C0)={v0:.5f} v(I+3A)={v1:.5f} | "
              f"y0^T C1 x1={y0_c1_x1:.5f} | max_canon_sub={max_can:.5f}", flush=True)


def main():
    t0 = time.time()
    run_test_1()
    run_test_2()
    run_test_3()
    run_test_4()
    run_test_5()
    print(f"\nTRIAGE PASS 1 COMPLETE in {time.time() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
