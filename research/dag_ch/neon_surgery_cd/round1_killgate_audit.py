#!/usr/bin/env python3
"""
Round 1 — Kill-Gate 1A: Non-Collapse Audit + Extremal Surgery Calculus + Routing Dual Coupling.
Run with:
  wsl.exe -d Ubuntu -- env OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error \
    /mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round1_killgate_audit.py
"""
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_directed_coffee_drop")
sys.path.insert(0, "/mnt/c/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/strategy_review_s57")
import astra_directed_cd_lab as a3
import triage_pass1 as tp

rng = np.random.default_rng(20261222)


# ============================================================================
# EXACT NON-COLLAPSE DIAGNOSTICS
# ============================================================================

def full_game_profile(A, t):
    """
    Return dict with:
      v: exact game value v(C_t(A))
      v_op: exact game value v(C_t(A^T))
      eq: (lam, slope, x, p) if strictly positive invertible full-support equalizer exists, else None
      is_full_eq: True iff eq is not None and |v - eq[0]| < 1e-7 and |v_op - eq[0]| < 1e-7
      supp_x, supp_p: support sizes of LP optimal x, p for C_t(A)
      x, p: LP optimal x, p for C_t(A)
    """
    n = A.shape[0]
    v, x, p = tp.ct_game_value(A, t)
    v_op, x_op, p_op = tp.ct_game_value(A.T, t)
    eq = tp.ct_equalizer_fast(A, t)
    is_full_eq = False
    if eq is not None:
        lam, slope, xe, pe = eq
        if abs(v - lam) < 1e-7 and abs(v_op - lam) < 1e-7:
            # Verify C_t is genuinely invertible (unique primal/dual)
            Ct = np.eye(n) + (2.0 + t) * A + (1.0 - t) * A.T
            if abs(np.linalg.det(Ct)) > 1e-9:
                is_full_eq = True
    return {
        "v": v,
        "v_op": v_op,
        "v_max": max(v, v_op),
        "eq": eq,
        "is_full_eq": is_full_eq,
        "supp_x": int(np.sum(x > 1e-6)),
        "supp_p": int(np.sum(p > 1e-6)),
        "x": x,
        "p": p,
    }


def max_nminus1_sub_value(A, t):
    """Max over all u of max(v(C_t(A-u)), v(C_t((A-u)^T)))."""
    n = A.shape[0]
    best = -1e9
    for u in range(n):
        idx = [i for i in range(n) if i != u]
        As = A[np.ix_(idx, idx)]
        v1, _, _ = tp.ct_game_value(As, t)
        v2, _, _ = tp.ct_game_value(As.T, t)
        if v1 > best:
            best = v1
        if v2 > best:
            best = v2
    return best


def classify_candidate(M, t, v0, check_sub=True, check_collapse_lp=True):
    """
    Fast 100%-exact classification using von Neumann minimax:
    A strictly positive equalizer x>0, p>0 of invertible C_t(M) IMMEDIATELY certifies
    v(C_t(M)) == v(C_t(M^T)) == lam (zero LP calls needed unless gain > 0!).
    """
    eq = tp.ct_equalizer_fast(M, t)
    if eq is not None:
        lam, slope, xe, pe = eq
        gain = lam - v0
        if gain > 1e-7:
            # Verify invertibility + exact LP cross-check!
            n = M.shape[0]
            Ct = np.eye(n) + (2.0 + t) * M + (1.0 - t) * M.T
            if abs(np.linalg.det(Ct)) > 1e-9:
                v_lp, _, _ = tp.ct_game_value(M, t)
                v_op, _, _ = tp.ct_game_value(M.T, t)
                if abs(v_lp - lam) < 1e-6 and abs(v_op - lam) < 1e-6:
                    sub_max = max_nminus1_sub_value(M, t) if check_sub else None
                    return "GENUINE_FULL_EQ", gain, None, {
                        "lam": lam,
                        "slope": slope,
                        "sub_max": sub_max,
                        "beats_n1_sub": (sub_max is not None and lam > sub_max + 1e-7),
                        "prime": tp.is_prime(M),
                        "sat": tp.is_sat_tf(M),
                    }
        else:
            # Has positive equalizer with lam <= v0 -> by minimax, v(M) == v(M^T) == lam <= v0!
            return "NO_GAIN", gain, None, None

    if not check_collapse_lp:
        return "SKIPPED_NON_EQ", -1e9, None, None

    v, _, _ = tp.ct_game_value(M, t)
    v_op, _, _ = tp.ct_game_value(M.T, t)
    gain = max(v, v_op) - v0
    if gain <= 1e-7:
        return "NO_GAIN", gain, None, None
    return "TRIVIAL_COLLAPSE", gain, None, None


# ============================================================================
# EXACT ENUMERATION OF MAXIMAL TF NEIGHBORHOOD PAIRS (O', I') IN H = D - v
# ============================================================================

def enumerate_maximal_tf_pairs(H, limit=2500):
    """
    Enumerate ALL maximal pairs (O', I') in H (on m vertices) with O' cap I' = empty
    and no arc from O' to I' in H.
    Equivalently: in bipartite conflict graph between L={0..m-1} (O') and R={0..m-1} (I')
    where edge (u, w) is ALLOWED iff u != w and H[u, w] == 0:
    every maximal (O', I') is a maximal biclique of the allowed relation, i.e. a closed set
    under Galois closure:
      I(O) = {w : forall u in O, u != w and H[u, w] == 0}
      O(I) = {u : forall w in I, u != w and H[u, w] == 0}
    We enumerate all closed sets O = O(I(O)) using Ganter's NextClosure algorithm!
    Exact, duplicate-free, lexicographic, blazingly fast!
    """
    m = H.shape[0]
    # Bitmasks for fast closure!
    full = (1 << m) - 1
    # allowed_I[u] = bitmask of w allowed in I if u in O (i.e. w != u and H[u, w] == 0)
    allowed_I = [0] * m
    allowed_O = [0] * m
    for u in range(m):
        mi = 0
        mo = 0
        for w in range(m):
            if w != u and H[u, w] == 0:
                mi |= (1 << w)
            if w != u and H[w, u] == 0:
                mo |= (1 << w)
        allowed_I[u] = mi
        allowed_O[u] = mo

    def close_O(mask_O):
        mask_I = full
        tmp = mask_O
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            mask_I &= allowed_I[u]
            tmp ^= lsb
        new_O = full
        tmp = mask_I
        while tmp:
            lsb = tmp & -tmp
            w = lsb.bit_length() - 1
            new_O &= allowed_O[w]
            tmp ^= lsb
        return new_O, mask_I

    # Ganter's NextClosure on bitmasks (bits 0..m-1, highest bit = 0-th element or vice versa)
    # Use index i = m-1 down to 0 for lectic order (element i is bit i, prefix < i is bits < i)
    results = []
    cur_O, cur_I = close_O(0)
    results.append((cur_O, cur_I))
    truncated = False

    while cur_O != full:
        if len(results) >= limit:
            truncated = True
            break
        found = False
        for i in range(m - 1, -1, -1):
            if not (cur_O & (1 << i)):
                # prefix of cur_O strictly before i (bits 0..i-1) plus bit i
                prefix_mask = (1 << i) - 1
                cand = (cur_O & prefix_mask) | (1 << i)
                cl_O, cl_I = close_O(cand)
                # Check lectic condition: (cl_O ^ cand) has no bit < i
                if ((cl_O ^ cand) & prefix_mask) == 0:
                    cur_O, cur_I = cl_O, cl_I
                    results.append((cur_O, cur_I))
                    found = True
                    break
        if not found:
            break
    return results, truncated


def resaturate_all_minimal(M, max_out=8):
    """
    If M is already saturated, return [M].
    Otherwise find all legal TF arcs that can be added; if few, enumerate maximal completions,
    otherwise return several randomized greedy completions + deterministic max-degree order.
    """
    n = M.shape[0]
    G = 1 - M - M.T - np.eye(n, dtype=int)
    M2 = (M @ M) > 0
    # Legal arcs: G[i,j]=1 and M2[j,i]==0
    legal = [(i, j) for i in range(n) for j in range(n) if G[i, j] == 1 and not M2[j, i]]
    if not legal:
        return [M]
    out = []
    seen = set()

    def add_mat(X):
        k = X.tobytes()
        if k not in seen:
            seen.add(k)
            out.append(X)

    # First, the unsat M itself too (just in case!)
    add_mat(M)
    # Deterministic completion in legal order
    for order_idx in range(max_out):
        X = M.copy()
        perm = list(legal)
        if order_idx == 1:
            perm.reverse()
        elif order_idx >= 2:
            rng.shuffle(perm)
        for i, j in perm:
            if X[i, j] == 0 and X[j, i] == 0:
                if not np.any((X[j] == 1) & (X[:, i] == 1)):
                    X[i, j] = 1
        # Make sure completely saturated
        X = tp.saturate_greedy(X)
        add_mat(X)
    return out


# ============================================================================
# ROUTING LP DUAL EXTRACTOR (FOR SURGERY 5 & DUAL-COUPLING TEST)
# ============================================================================

def solve_RA_with_duals(A, x, y, z):
    """
    Solve R_A(x, y; z) AND return primal (P, Q, U, V) and tight gap/arc dual bottlenecks.
    """
    n = A.shape[0]
    G = 1 - A - A.T - np.eye(n, dtype=int)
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
    nvars = 2 * mE + 2 * mF + mFlow
    offP, offQ, offU, offV, offF = 0, mE, 2 * mE, 2 * mE + mF, 2 * mE + 2 * mF

    c = np.zeros(nvars)
    c[offP:offP + mE] = -(z[E_u] * x[E_v])
    c[offU:offU + mF] = +(z[F_u] * y[F_v])
    c[offV:offV + mF] = +(z[F_v] * y[F_u])

    rows, cols, vals, rhs = [], [], [], []
    row_tags = []
    rc = 0
    for ei in range(mE):
        i, j = int(E_u[ei]), int(E_v[ei])
        ks = np.where((A[j] == 1) & (G[i] == 1))[0]
        for k in ks:
            gi = int(f_idx[i, k])
            rows += [rc, rc]; cols += [offP + ei, offU + gi]; vals += [1.0, -1.0]; rhs.append(0.0); row_tags.append(("P_cov", i, j, int(k))); rc += 1
            rows += [rc, rc]; cols += [offQ + ei, offV + gi]; vals += [1.0, -1.0]; rhs.append(0.0); row_tags.append(("Q_cov", i, j, int(k))); rc += 1
    for gi in range(mF):
        i, k = int(F_u[gi]), int(F_v[gi])
        gk = int(f_idx[k, i])
        rows += [rc, rc]; cols += [offU + gi, offV + gk]; vals += [1.0, 1.0]; rhs.append(1.0); row_tags.append(("conflict", i, k, -1)); rc += 1

    by_si, by_sh = {}, {}
    for fi, (s, i, h) in enumerate(flows):
        by_si.setdefault((s, i), []).append(fi)
        by_sh.setdefault((s, h), []).append(fi)
    for ei in range(mE):
        i, s = int(E_u[ei]), int(E_v[ei])
        rows.append(rc); cols.append(offQ + ei); vals.append(-float(y[i]))
        for fi in by_si.get((s, i), []):
            rows.append(rc); cols.append(offF + fi); vals.append(-1.0)
        rhs.append(-float(y[i])); row_tags.append(("demand", i, s, -1)); rc += 1
    for (s, h), fis in by_sh.items():
        for fi in fis:
            rows.append(rc); cols.append(offF + fi); vals.append(1.0)
        rhs.append(float(x[h])); row_tags.append(("cap", s, h, -1)); rc += 1

    bounds = [(0.0, 1.0)] * (2 * mE + 2 * mF) + [(0.0, None)] * mFlow
    res = linprog(c, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, nvars)),
                  b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success
    val = float(-res.fun)
    sol = res.x
    P = np.zeros((n, n))
    Q = np.zeros((n, n))
    for ei in range(mE):
        P[E_u[ei], E_v[ei]] = sol[offP + ei]
        Q[E_u[ei], E_v[ei]] = sol[offQ + ei]
    # Dual prices (nonnegative since A_ub x <= b_ub and minimizing)
    duals = np.maximum(0.0, -res.ineqlin.marginals)
    # Extract highest-dual routing bottlenecks: conflict gaps (i,k) and tight P_cov / Q_cov 2-paths (i->j->k)
    bottleneck_paths = []
    for tag, du in zip(row_tags, duals):
        if du > 1e-8 and tag[0] in ("P_cov", "Q_cov"):
            bottleneck_paths.append((float(du), tag))
    bottleneck_paths.sort(reverse=True)
    return val, P, Q, bottleneck_paths


# ============================================================================
# COMPREHENSIVE 5-FAMILY SURGERY AUDIT ON ONE GRAPH
# ============================================================================

def audit_graph_surgeries(name, A, t, verbose=True):
    n = A.shape[0]
    prof0 = full_game_profile(A, t)
    v0 = prof0["v"]
    sub0 = max_nminus1_sub_value(A, t)
    eq0 = prof0["eq"]
    lam0, sl0, x0, p0 = eq0 if eq0 is not None else (v0, 0.0, prof0["x"], prof0["p"])

    # Stats per surgery family:
    # For each family: best_any (including collapse), best_full_eq (non-collapse!),
    # best_rising_full_eq, best_beats_n1, count_tested, count_collapse, count_full_eq
    families = ["S1_rev", "S2_swap", "S3_zykov", "S4_reinsert", "S5_witness"]
    stats = {
        f: {
            "tested": 0,
            "any_gain": -1e9,
            "collapse_cnt": 0,
            "full_eq_cnt": 0,
            "full_eq_gain": -1e9,
            "rising_eq_cnt": 0,
            "rising_eq_gain": -1e9,
            "beats_n1_cnt": 0,
            "best_full_desc": None,
        }
        for f in families
    }

    def record(fam, M, desc, do_lp=True):
        st = stats[fam]
        st["tested"] += 1
        kind, gain, prof, extra = classify_candidate(M, t, v0, check_sub=True, check_collapse_lp=do_lp)
        if gain > st["any_gain"]:
            st["any_gain"] = gain
        if kind == "TRIVIAL_COLLAPSE":
            st["collapse_cnt"] += 1
        elif kind == "GENUINE_FULL_EQ":
            st["full_eq_cnt"] += 1
            if gain > st["full_eq_gain"]:
                st["full_eq_gain"] = gain
                st["best_full_desc"] = (desc, extra)
            if extra["slope"] > 1e-8:
                st["rising_eq_cnt"] += 1
                if gain > st["rising_eq_gain"]:
                    st["rising_eq_gain"] = gain
            if extra["beats_n1_sub"]:
                st["beats_n1_cnt"] += 1

    # --- SURGERY 1: 2-path-free arc reversal + resaturation ---
    A2 = A @ A
    for u in range(n):
        for v in range(n):
            if A[u, v] == 1 and A2[u, v] == 0:
                M = A.copy()
                M[u, v] = 0
                M[v, u] = 1
                assert tp.is_tf(M)
                for k_i, Ms in enumerate(resaturate_all_minimal(M, max_out=5)):
                    record("S1_rev", Ms, f"rev({u}->{v})#{k_i}")

    # --- SURGERY 2: 1-arc swap (delete u->v, add a newly legal arc a->b + resaturate) ---
    edges = list(zip(*np.where(A == 1)))
    seen_s2 = set()
    for u, v in edges:
        M = A.copy()
        M[u, v] = 0
        M2 = (M @ M) > 0
        G_m = 1 - M - M.T - np.eye(n, dtype=int)
        # Newly legal arcs (excluding u->v)
        new_arcs = [
            (a, b) for a in range(n) for b in range(n)
            if G_m[a, b] == 1 and not M2[b, a] and not (a == u and b == v)
        ]
        for a, b in new_arcs:
            Mc = M.copy()
            Mc[a, b] = 1
            for k_i, Ms in enumerate(resaturate_all_minimal(Mc, max_out=3)):
                key = Ms.tobytes()
                if key not in seen_s2:
                    seen_s2.add(key)
                    record("S2_swap", Ms, f"swap({u}->{v}|{a}->{b})#{k_i}")

    # --- SURGERY 3: Zykov clone-replace for gap pairs G_{uv}=1 (raw + arc-linked + resaturated) ---
    G = 1 - A - A.T - np.eye(n, dtype=int)
    seen_s3 = set()
    for v in range(n):
        for u in range(n):
            if G[u, v] == 1:
                for arc_mode in (0, 1, 2):  # 0: gap, 1: u->v, 2: v->u
                    M = A.copy()
                    M[v, :] = A[u, :]
                    M[:, v] = A[:, u]
                    M[v, v] = 0
                    M[u, v] = 1 if arc_mode == 1 else 0
                    M[v, u] = 1 if arc_mode == 2 else 0
                    assert tp.is_tf(M)
                    for k_i, Ms in enumerate(resaturate_all_minimal(M, max_out=4)):
                        key = Ms.tobytes()
                        if key not in seen_s3:
                            seen_s3.add(key)
                            record("S3_zykov", Ms, f"clone({v}<-{u},m={arc_mode})#{k_i}")

    # --- SURGERY 4: EXACT 1-vertex delete-and-reinsert (all maximal TF (O', I') via NextClosure) ---
    seen_s4 = set()
    trunc_any = False
    s4_lp_budget = 250
    for v in range(n):
        idx = [i for i in range(n) if i != v]
        H = A[np.ix_(idx, idx)]
        orig_O = sum((1 << k) for k, orig_i in enumerate(idx) if A[v, orig_i] == 1)
        orig_I = sum((1 << k) for k, orig_i in enumerate(idx) if A[orig_i, v] == 1)
        pairs, trunc = enumerate_maximal_tf_pairs(H, limit=3000)
        if trunc:
            trunc_any = True
        for mO, mI in pairs:
            if mO == orig_O and mI == orig_I:
                continue
            if mO == 0 or mI == 0:
                continue
            M = np.zeros((n, n), dtype=int)
            M[np.ix_(idx, idx)] = H
            for k, orig_i in enumerate(idx):
                if (mO >> k) & 1:
                    M[v, orig_i] = 1
                if (mI >> k) & 1:
                    M[orig_i, v] = 1
            assert tp.is_tf(M)
            for k_i, Ms in enumerate(resaturate_all_minimal(M, max_out=2)):
                key = Ms.tobytes()
                if key not in seen_s4:
                    seen_s4.add(key)
                    do_lp = (s4_lp_budget > 0)
                    if do_lp:
                        s4_lp_budget -= 1
                    record("S4_reinsert", Ms, f"reins(v={v})#{k_i}", do_lp=do_lp)

    # --- SURGERY 5: Routing-dual witness-breaking 2-arc modification ---
    # Find unique 2-step witnesses i->j->k of top bottleneck gaps in R_A(x,p;p) and R_{A^T}(p,x;x)!
    _, _, _, b_fwd = solve_RA_with_duals(A, x0, p0, p0)
    _, _, _, b_rev = solve_RA_with_duals(A.T, p0, x0, x0)
    witness_arcs = set()
    for du, tag in (b_fwd[:25] + b_rev[:25]):
        _, i, j, k = tag
        if A[i, j]:
            witness_arcs.add((i, j))
        if A[j, k]:
            witness_arcs.add((j, k))
        if A[j, i]:
            witness_arcs.add((j, i))
        if A[k, j]:
            witness_arcs.add((k, j))
    # Also include ALL arcs that are unique 2-step witnesses for some gap (A^2)_{ik} == 1
    uniq_witness_pairs = []
    for i in range(n):
        for k in range(n):
            if G[i, k] == 1 and A2[i, k] == 1:
                j = int(np.where((A[i] == 1) & (A[:, k] == 1))[0][0])
                uniq_witness_pairs.append((i, j, k))
                witness_arcs.add((i, j))
                witness_arcs.add((j, k))

    seen_s5 = set()
    # Try deleting 1 witness arc (i->j or j->k) AND flipping the gap k->i (now legal!) + resaturating,
    # AND try 2-arc deletions among witness arcs + adding k->i + resaturating!
    for i, j, k in uniq_witness_pairs:
        for del_arc in ((i, j), (j, k)):
            M = A.copy()
            M[del_arc[0], del_arc[1]] = 0
            # Now (M^2)[i, k] == 0, so k -> i is legal!
            if not np.any((M[i] == 1) & (M[:, k] == 1)):
                M[k, i] = 1
                assert tp.is_tf(M)
                for k_i, Ms in enumerate(resaturate_all_minimal(M, max_out=4)):
                    key = Ms.tobytes()
                    if key not in seen_s5:
                        seen_s5.add(key)
                        record("S5_witness", Ms, f"wb({i}->{j}->{k},del={del_arc})#{k_i}")
    # Also try pairs of bottleneck witness arcs reversed/deleted + resaturated
    wlist = sorted(witness_arcs)[:24]
    for a_idx in range(len(wlist)):
        for b_idx in range(a_idx + 1, min(len(wlist), a_idx + 8)):
            u1, v1 = wlist[a_idx]
            u2, v2 = wlist[b_idx]
            M = A.copy()
            M[u1, v1] = 0
            M[u2, v2] = 0
            # Try reversing both if legal
            if not np.any((M[u1] == 1) & (M[:, v1] == 1)):
                M[v1, u1] = 1
            if not np.any((M[u2] == 1) & (M[:, v2] == 1)):
                M[v2, u2] = 1
            assert tp.is_tf(M)
            for k_i, Ms in enumerate(resaturate_all_minimal(M, max_out=3)):
                key = Ms.tobytes()
                if key not in seen_s5:
                    seen_s5.add(key)
                    record("S5_witness", Ms, f"wb2({u1}->{v1},{u2}->{v2})#{k_i}")

    any_full = any(stats[f]["full_eq_cnt"] > 0 for f in families)
    any_rising_full = any(stats[f]["rising_eq_cnt"] > 0 for f in families)
    any_beats_n1 = any(stats[f]["beats_n1_cnt"] > 0 for f in families)

    if verbose:
        parts = []
        for f in families:
            st = stats[f]
            fg = f"{st['full_eq_gain']:+.4f}" if st["full_eq_cnt"] > 0 else "  NONE"
            ag = f"{st['any_gain']:+.4f}" if st["any_gain"] > 1e-7 else "  none"
            parts.append(f"{f[0:2]}:{fg}({st['full_eq_cnt']}/{st['collapse_cnt']}c,any={ag})")
        flag = "NC-IMPROVABLE" if any_full else "*** NC-LOCAL-MAX ***"
        print(
            f"  [{name:15s} n={n:2d} t={t:.2f} v0={v0:.5f} sub={sub0:.5f}] "
            + " | ".join(parts)
            + f" || {flag} (rise={any_rising_full}, >sub={any_beats_n1})"
            + (" [T]" if trunc_any else ""),
            flush=True,
        )
    return {
        "name": name,
        "n": n,
        "t": t,
        "v0": v0,
        "sub0": sub0,
        "slope0": sl0,
        "stats": stats,
        "any_full": any_full,
        "any_rising_full": any_rising_full,
        "any_beats_n1": any_beats_n1,
        "trunc": trunc_any,
    }


# ============================================================================
# PART 2: SA SEARCH FOR HIGH-v PRIME SATURATED RISING GRAPHS (n = 8..16)
# ============================================================================

def search_high_v_prime_rising():
    print("\n" + "=" * 90, flush=True)
    print("PART 2: SEARCHING FOR HIGH-v PRIME SATURATED RISING GRAPHS (n = 8..16)", flush=True)
    print("=" * 90, flush=True)
    found = []
    seen = set()
    # Search at t in [0.1, 0.25, 0.5, 0.75, 0.9, 1.0]
    for n, t_list, tries in [
        (8, [0.1, 0.5, 0.9], 200),
        (9, [0.1, 0.5, 1.0], 250),
        (10, [0.1, 0.3, 0.7, 1.0], 250),
        (11, [0.1, 0.5, 0.9], 200),
        (12, [0.1, 0.5, 0.9], 200),
        (13, [0.1, 0.5], 150),
        (14, [0.1, 0.5], 150),
    ]:
        best_n = (-1e9, None)
        for _ in range(tries):
            A = tp.saturate_greedy(np.zeros((n, n), dtype=int))
            if not (tp.is_prime(A) and tp.is_sat_tf(A)):
                continue
            for t in t_list:
                eq = tp.ct_equalizer_fast(A, t)
                if eq is not None and eq[1] > 1e-7:
                    lam, sl = eq[0], eq[1]
                    if lam > best_n[0]:
                        best_n = (lam, (A.copy(), t, lam, sl))
                    curA, cur_lam, cur_sl = A.copy(), lam, sl
                    for _ in range(30):
                        M = curA.copy()
                        edges = list(zip(*np.where(M == 1)))
                        u, v = edges[int(rng.integers(0, len(edges)))]
                        M[u, v] = 0
                        M = tp.saturate_greedy(M)
                        if tp.is_prime(M) and tp.is_sat_tf(M):
                            eqm = tp.ct_equalizer_fast(M, t)
                            if eqm is not None and eqm[1] > 1e-7 and eqm[0] > cur_lam + 1e-8:
                                curA, cur_lam, cur_sl = M, eqm[0], eqm[1]
                    if cur_lam > best_n[0]:
                        best_n = (cur_lam, (curA.copy(), t, cur_lam, cur_sl))
        if best_n[1] is not None:
            A_b, t_b, lam_b, sl_b = best_n[1]
            key = (A_b.tobytes(), t_b)
            if key not in seen:
                seen.add(key)
                found.append((f"SA_HiV_n{n}", A_b, t_b))
                print(f"  [SA n={n:2d}] best prime sat rising full-eq: t={t_b:.2f} lam={lam_b:.6f} slope={sl_b:+.6f}", flush=True)
    return found


# ============================================================================
# PART 3: FIRST-ORDER EXTREMAL CALCULUS + ROUTING DUAL COUPLING ANALYSIS
# ============================================================================

def analyze_first_order_and_duals():
    print("\n" + "=" * 90, flush=True)
    print("PART 3: FIRST-ORDER EXTREMAL OPTIMALITY & 7v FRACTIONAL TF SUPERCRITICAL AUDIT", flush=True)
    print("=" * 90, flush=True)

    # 3A. Test exact first-order reversal sign p_v x_u - p_u x_v on reversible arcs of all 24 prime rising graphs!
    print("  --- 3A. Reversible arcs ((A^2)_{uv} == 0): sign of first-order p_v x_u - p_u x_v vs actual non-collapse gain! ---", flush=True)
    pos_fo_total = 0
    pos_fo_nc_gain = 0
    pos_fo_any_gain = 0
    zero_rev_graphs = 0
    for name, A_obj, t_fr, is_p in a3.suite():
        if not is_p:
            continue
        A = np.array(A_obj, dtype=int)
        n = A.shape[0]
        t = float(t_fr)
        lam, sl, x, p = tp.ct_equalizer_fast(A, t)
        A2 = A @ A
        revs = [(u, v) for u in range(n) for v in range(n) if A[u, v] == 1 and A2[u, v] == 0]
        if not revs:
            zero_rev_graphs += 1
        pos_fo = [(u, v, float(p[v] * x[u] - p[u] * x[v])) for u, v in revs if p[v] * x[u] - p[u] * x[v] > 1e-9]
        neg_fo = [(u, v, float(p[v] * x[u] - p[u] * x[v])) for u, v in revs if p[v] * x[u] - p[u] * x[v] < -1e-9]
        best_fo_actual = -1e9
        best_fo_nc = -1e9
        for u, v, fo in pos_fo:
            pos_fo_total += 1
            M = A.copy()
            M[u, v] = 0
            M[v, u] = 1
            for Ms in resaturate_all_minimal(M, max_out=4):
                kind, gain, prof, _ = classify_candidate(Ms, t, lam, check_sub=False)
                if gain > best_fo_actual:
                    best_fo_actual = gain
                if kind == "GENUINE_FULL_EQ" and gain > best_fo_nc:
                    best_fo_nc = gain
            # Check raw reversal (without resat)
            kind_r, gain_r, _, _ = classify_candidate(M, t, lam, check_sub=False)
            if gain_r > 1e-7:
                pos_fo_any_gain += 1
            if kind_r == "GENUINE_FULL_EQ":
                pos_fo_nc_gain += 1
        if name in ("PrimeSat8v", "PrimeSat10v_NSC", "PrimeSat10v_Hi", "Cov12", "End9", "End16", "Hi16", "NSC16"):
            print(f"    [{name:15s} t={t:.2f}] #rev_arcs={len(revs):2d} (#pos_FO={len(pos_fo):2d}, #neg_FO={len(neg_fo):2d}) | "
                  f"best_any={best_fo_actual:+.5f} best_NC={best_fo_nc:+.5f}", flush=True)
    print(f"  [3A SUMMARY] Graphs with 0 reversible arcs: {zero_rev_graphs}/24 | "
          f"Pos-FO rev arcs: {pos_fo_total}, raw any_gain={pos_fo_any_gain}, raw NC_gain={pos_fo_nc_gain}", flush=True)

    # 3B. SUPERCRITICAL 7v FRACTIONAL TF AUDIT (v(C_t) > 1 AND ALL 6v subgraphs < 1!)
    print("\n  --- 3B. SUPERCRITICAL 7v FRACTIONAL TF AUDIT (v(C_t) > 1, ALL 6v sub < 1!) ---", flush=True)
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
    for t in [0.0, 0.25, 0.5, 0.75, 1.0]:
        prof = full_game_profile(A7, t)
        sub_m = max_nminus1_sub_value(A7, t)
        lam, sl, x, p = prof["eq"]
        print(f"    [7v Frac TF t={t:.2f}] lam={lam:.8f} (>1: {lam>1}) slope={sl:+.8f} | max_6v_sub={sub_m:.8f} | "
              f"full_eq={prof['is_full_eq']} | min(x)={x.min():.5f} min(p)={p.min():.5f}", flush=True)

    # Check on 7v Frac TF at t=1.0:
    # (1) Can ANY 1-vertex fractional TF reinsertion (keeping support TF and A_{ij} in [0, s_max], or OAI-bounded)
    #     improve v(C_1)?
    # Wait: in 7v Frac TF, the entries are in [0, 22*lo ~ 0.594], NOT 0/1!
    # So increasing ANY entry inside C_7^{1,2} support increases v(C_1) trivially (since entries < 1!).
    # What if we maximize v(C_1(A)) over ALL fractional TF matrices A with support <= C_7^{1,2} (or arbitrary TF support)
    # SUBJECT TO v(C_0(A)) <= 1?
    # Let's check first-order directional derivative d/dA_{ij} [v(C_1(A)) - mu * v(C_0(A))]!
    t_test = 1.0
    _, _, x1, p1 = tp.ct_equalizer_fast(A7, 1.0)
    _, _, x0, p0 = tp.ct_equalizer_fast(A7, 0.0)
    # Gradient of v(C_1) wrt A_{ij} is 3 * p1_i * x1_j
    # Gradient of v(C_0) wrt A_{ij} is 2 * p0_i * x0_j + p0_j * x0_i
    g1 = 3.0 * np.outer(p1, x1)
    g0 = 2.0 * np.outer(p0, x0) + np.outer(x0, p0)
    ratios = []
    for i in range(7):
        for j in range(7):
            if A7[i, j] > 0:
                ratios.append((g1[i, j] / g0[i, j], i, j, A7[i, j]))
    ratios.sort()
    print(f"    [7v Frac TF grad ratio dv(C_1)/dv(C_0) on support arcs]: min={ratios[0][0]:.6f} (arc {ratios[0][1]}->{ratios[0][2]}) "
          f"max={ratios[-1][0]:.6f} (arc {ratios[-1][1]}->{ratios[-1][2]}) -> NOT even optimal under C_0<=1!", flush=True)
    # Check what happens if we shift mass from min-ratio arc to max-ratio arc (preserving TF support AND v(C_0)<=1!)
    _, i_lo, j_lo, _ = ratios[0]
    _, i_hi, j_hi, _ = ratios[-1]
    A7_pert = A7.copy()
    eps = 0.02
    A7_pert[i_hi, j_hi] += eps
    A7_pert[i_lo, j_lo] -= eps * (g0[i_hi, j_hi] / g0[i_lo, j_lo])
    # Rescale so v(C_0) == 1 exactly
    v0_p = tp.ct_game_value(A7_pert, 0.0)[0]
    # Note C_0(s A) = I + s(2A+A^T), so scaling A by alpha scales (v-1)? Wait, just bisection!
    lo2, hi2 = 0.5, 1.5
    for _ in range(50):
        mid = 0.5 * (lo2 + hi2)
        if tp.ct_game_value(mid * A7_pert, 0.0)[0] <= 1.0:
            lo2 = mid
        else:
            hi2 = mid
    A7_pert2 = lo2 * A7_pert
    v0_p2 = tp.ct_game_value(A7_pert2, 0.0)[0]
    v1_p2 = tp.ct_game_value(A7_pert2, 1.0)[0]
    v1_orig = tp.ct_game_value(A7, 1.0)[0]
    print(f"    [7v Frac TF shift {i_lo}->{j_lo} to {i_hi}->{j_hi} @ v(C_0)=1]: "
          f"v(C_1) jumped {v1_orig:.8f} -> {v1_p2:.8f} (gain={v1_p2 - v1_orig:+.8f})!", flush=True)


# ============================================================================
# MAIN
# ============================================================================

def main():
    t0 = time.time()
    print("=" * 90, flush=True)
    print("ROUND 1 — KILL-GATE 1A: NON-COLLAPSE AUDIT ON ALL 24 PRIME RISING GRAPHS (5 SURGERIES)", flush=True)
    print("=" * 90, flush=True)

    results = []
    for name, A_obj, t_fr, is_p in a3.suite():
        if not is_p:
            continue
        A = np.array(A_obj, dtype=int)
        t = float(t_fr)
        res = audit_graph_surgeries(name, A, t, verbose=True)
        results.append(res)

    n_tot = len(results)
    n_nc_locmax = sum(1 for r in results if not r["any_full"])
    n_nc_rise_locmax = sum(1 for r in results if not r["any_rising_full"])
    n_beats_n1_locmax = sum(1 for r in results if not r["any_beats_n1"])

    print("\n" + "-" * 90, flush=True)
    print(f"  [KILL-GATE 1A SUITE SUMMARY (24 prime rising graphs)]:", flush=True)
    print(f"    Non-collapse LOCAL MAXIMA (NO full-support positive-eq gain across ALL 5 surgeries): {n_nc_locmax} / {n_tot}", flush=True)
    print(f"    Non-collapse RISING local maxima (NO rising full-eq gain across ALL 5 surgeries):    {n_nc_rise_locmax} / {n_tot}", flush=True)
    print(f"    Subgraph-dominating local maxima (NO full-eq gain beating max_(n-1) sub):            {n_beats_n1_locmax} / {n_tot}", flush=True)
    for fam in ["S1_rev", "S2_swap", "S3_zykov", "S4_reinsert", "S5_witness"]:
        imp = sum(1 for r in results if r["stats"][fam]["full_eq_cnt"] > 0)
        col = sum(1 for r in results if r["stats"][fam]["collapse_cnt"] > 0)
        ris = sum(1 for r in results if r["stats"][fam]["rising_eq_cnt"] > 0)
        print(f"      {fam:12s}: NC-improved={imp:2d}/24 | rising-NC-improved={ris:2d}/24 | graphs_with_collapse={col:2d}/24", flush=True)

    # Part 2: Search for high-v prime saturated rising graphs and run the EXACT same kill-gate audit on them!
    sa_graphs = search_high_v_prime_rising()
    if sa_graphs:
        print("\n  --- Running Kill-Gate 1A on SA-searched High-v Prime Saturated Rising Graphs ---", flush=True)
        sa_res = []
        for sname, A_s, t_s in sa_graphs:
            sa_res.append(audit_graph_surgeries(sname, A_s, t_s, verbose=True))
        sa_loc = sum(1 for r in sa_res if not r["any_full"])
        print(f"  [SA HIGH-v SUMMARY] Non-collapse LOCAL MAXIMA: {sa_loc} / {len(sa_res)}", flush=True)

    # Part 3: First-order calculus & 7v Frac TF audit
    analyze_first_order_and_duals()

    print(f"\nROUND 1 KILL-GATE AUDIT COMPLETE in {time.time() - t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
