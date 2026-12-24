#!/usr/bin/env python3
"""
CH Closure Kill-Gate A (DATG v11 — 8-core Colab High-RAM):
  1. Convergent All-q Game Gbar_q = M_comp^(q, floor(q/2)) on QFree(q) for q = 4, 5, 6, 7, 8 (n <= 120)
  2. Astra Directional J_{a0, 1-a0} & Symmetric J_{a0, a0} on QFree(q) for q = 4, 5, 6 (n <= 100)
  3. Carbon Dual-Cone Inclusion: PB(2) n M(c) (c = 0.5, 1.0, 1.5 on QFree(2) & QFree(3))
     and PB(q-1) n Gbar_q (q = 4, 5 on QFree(q))

Mandatory positive controls (PC1-PC3), exact Fraction double-check on any candidate hit.
"""

import json
import math
import os
import random
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def k_balls_up_to(A, kmax):
    """Returns dict {r: H_r} for r = 1..kmax (zero diagonal, Boolean 0/1 int8)."""
    n = A.shape[0]
    A32 = A.astype(np.int32)
    P = A32.copy()
    H = A32.copy()
    np.fill_diagonal(H, 0)
    out = {1: H.astype(np.int8)}
    for r in range(2, kmax + 1):
        P = (P @ A32 > 0).astype(np.int32)
        H = np.maximum(H, P)
        np.fill_diagonal(H, 0)
        out[r] = H.astype(np.int8)
    return out


def is_qfree(A, q):
    if np.any(np.diag(A) != 0) or np.any(A + A.T > 1):
        return False
    if q <= 2:
        return True
    A32 = A.astype(np.int32)
    P = A32.copy()
    for _ in range(2, q + 1):
        P = (P @ A32 > 0).astype(np.int32)
        if np.any(np.diag(P) != 0):
            return False
    return True


def game_value_lp(M):
    """Returns max_{x in Delta_n} min_i (M x)_i."""
    n = M.shape[0]
    c = np.zeros(n + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-M.astype(np.float64), np.ones((n, 1))])
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return -999.0, None
    return float(res.x[-1]), res.x[:n]


def cone_separation_lp(M1, M2):
    """
    Tests whether {y in Delta : M1^T y <= 0} and {y in Delta : M2^T y <= 0} are DISJOINT.
    By Farkas, disjoint iff max_{a1, a2 >= 0, sum(a1)+sum(a2)=1} min_i (M1 a1 + M2 a2)_i > 0.
    """
    n = M1.shape[0]
    Mcat = np.hstack([M1.astype(np.float64), M2.astype(np.float64)])
    c = np.zeros(2 * n + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-Mcat, np.ones((n, 1))])
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, 2 * n + 1))
    A_eq[0, :2 * n] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0.0, None)] * (2 * n) + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return -999.0, None
    return float(res.x[-1]), res.x[:2 * n]


def verify_exact_game_positive(M_num, denom, x_approx):
    """Exact Fraction verification of min_i ((M_num / denom) x)_i > 0."""
    n = M_num.shape[0]
    scale = 10_000_000
    xi = [max(0, int(round(float(v) * scale))) for v in x_approx]
    s = sum(xi)
    if s == 0:
        return Fraction(-1)
    xf = [Fraction(v, s) for v in xi]
    mn = None
    for i in range(n):
        val = sum(Fraction(int(M_num[i, j]), denom) * xf[j] for j in range(n) if xf[j] != 0)
        if mn is None or val < mn:
            mn = val
    return mn


def verify_exact_cone_sep(M1_num, d1, M2_num, d2, a_approx):
    n = M1_num.shape[0]
    scale = 10_000_000
    ai = [max(0, int(round(float(v) * scale))) for v in a_approx]
    s = sum(ai)
    if s == 0:
        return Fraction(-1)
    a1 = [Fraction(v, s) for v in ai[:n]]
    a2 = [Fraction(v, s) for v in ai[n:]]
    mn = None
    for i in range(n):
        val = sum(Fraction(int(M1_num[i, j]), d1) * a1[j] for j in range(n) if a1[j] != 0) + \
              sum(Fraction(int(M2_num[i, j]), d2) * a2[j] for j in range(n) if a2[j] != 0)
        if mn is None or val < mn:
            mn = val
    return mn


def gbar_mat(A, q, balls=None):
    """2 * Gbar_q (integer matrix) where Gbar_q = qA - 1/2(H_r + H_r^T + H_{q-r} + H_{q-r}^T), r=floor(q/2)."""
    r = q // 2
    s = q - r
    if balls is None:
        balls = k_balls_up_to(A, s)
    Hr = balls[r].astype(np.int32)
    Hs = balls[s].astype(np.int32)
    M2 = 2 * q * A.astype(np.int32) - (Hr + Hr.T + Hs + Hs.T)
    return M2, 2


def j_dir_mat(A, q, balls=None):
    """Astra Directional (8): a0 = s/(s^2-1), b0 = 1-a0, s = q-1. Returns exact integer numerator and denom."""
    s = q - 1
    if balls is None:
        balls = k_balls_up_to(A, s)
    Hs = balls[s].astype(np.int32)
    N = Hs - A.astype(np.int32)
    # J = sA - A^T - (a0 N + b0 N^T), since 1 - a0 - b0 = 0!
    # Multiply by D = s^2 - 1: a0*D = s, b0*D = s^2 - s - 1
    D = s * s - 1
    M_num = D * (s * A.astype(np.int32) - A.T.astype(np.int32)) - s * N - (D - s) * N.T
    return M_num, D


def j_sym_mat(A, q, balls=None):
    """Astra Symmetric (8): a0 = b0 = s(s-1)/(s^2+1), s = q-1. Returns exact integer numerator and denom."""
    s = q - 1
    if balls is None:
        balls = k_balls_up_to(A, s)
    Hs = balls[s].astype(np.int32)
    N = Hs - A.astype(np.int32)
    N_and = (N & N.T).astype(np.int32)
    D = s * s + 1
    a_num = s * (s - 1)
    # C = a0 N + a0 N^T + (1 - 2 a0) (N & N^T)
    M_num = D * (s * A.astype(np.int32) - A.T.astype(np.int32)) - a_num * (N + N.T) - (D - 2 * a_num) * N_and
    return M_num, D


def m_c_mat(A, c2, balls=None):
    """2 * M(c2/2) = (c2+2)A - (c2-2)A^T - (H_2 + H_2^T) for c = c2/2 (integer numerator, denom=2)."""
    if balls is None:
        balls = k_balls_up_to(A, 2)
    H2 = balls[2].astype(np.int32)
    M2 = (c2 + 2) * A.astype(np.int32) - (c2 - 2) * A.T.astype(np.int32) - (H2 + H2.T)
    return M2, 2


def pb_k_mat(A, k, balls=None):
    if balls is None:
        balls = k_balls_up_to(A, k)
    Hk = balls[k].astype(np.int32)
    return k * A.astype(np.int32) - Hk.T, 1


def build_d21(k, h):
    n = 3 * h
    A = np.zeros((n, n), dtype=np.int8)
    for a in range(h):
        E, F, L = 3 * a, 3 * a + 1, 3 * a + 2
        A[E, F] = 1
        A[F, L] = 1
        for s in range(1, k + 1):
            b = (a + s) % h
            for u in (E, F, L):
                for v in (3 * b, 3 * b + 1, 3 * b + 2):
                    if u == E and v == 3 * b + 2:
                        continue
                    A[u, v] = 1
    return A


def build_hr9():
    """Wave 10 #2 HR-O1 9-vertex 16-arc QFree(3) separator."""
    edges = [
        (0, 8), (1, 4), (2, 1), (2, 4), (3, 2), (3, 4), (4, 0), (5, 6),
        (5, 7), (6, 2), (7, 2), (8, 1), (8, 2), (8, 3), (8, 5), (8, 6),
    ]
    A = np.zeros((9, 9), dtype=np.int8)
    for u, v in edges:
        A[u, v] = 1
    return A


def run_positive_controls():
    print("=== POSITIVE CONTROLS ===", flush=True)
    # PC1: D32 (M_avg^(4)) fails on D21(6, 25) (75v, exact +4/12775), while Gbar_4 = 2 E_1 <= 0!
    D75 = build_d21(6, 25)
    assert is_qfree(D75, 4)
    balls75 = k_balls_up_to(D75, 3)
    N3 = balls75[3].astype(np.float64) - D75.astype(np.float64)
    M_d32 = 3.0 * D75 - D75.T - 0.5 * (N3 + N3.T)
    v_d32, _ = game_value_lp(M_d32)
    M_g4, d4 = gbar_mat(D75, 4, balls75)
    v_g4, _ = game_value_lp(M_g4 / d4)
    assert abs(v_d32 - 4.0 / 12775.0) < 1e-9 and v_g4 <= 1e-9, (v_d32, v_g4)
    print(f"  [PASS PC1] D21(6,25) 75v QFree(4): D32 = {v_d32:+.8f} (exact +4/12775), Gbar_4 = {v_g4:+.8f} (<=0)", flush=True)

    # PC2: M(0.5) n M(1.5) separates on 21v D21(2, 7) (Carbon v11-O3)
    D21_7 = build_d21(2, 7)
    assert is_qfree(D21_7, 3)
    b21 = k_balls_up_to(D21_7, 2)
    M05, _ = m_c_mat(D21_7, 1, b21)
    M15, _ = m_c_mat(D21_7, 3, b21)
    v_sep21, _ = cone_separation_lp(M05 / 2.0, M15 / 2.0)
    assert v_sep21 > 1e-4, v_sep21
    print(f"  [PASS PC2] 21v D21(2,7): M(0.5) n M(1.5) Farkas sep = {v_sep21:+.6f} (>0)", flush=True)

    # PC3: OAI(2) n M(0.5) separates on 9v HR9, while PB(2) n M(0.5) does NOT!
    H9 = build_hr9()
    assert is_qfree(H9, 3)
    b9 = k_balls_up_to(H9, 2)
    OAI9 = 2.0 * H9 - b9[2]
    M05_9, _ = m_c_mat(H9, 1, b9)
    PB9, _ = pb_k_mat(H9, 2, b9)
    v_oai_sep, _ = cone_separation_lp(OAI9, M05_9 / 2.0)
    v_pb_sep, _ = cone_separation_lp(PB9, M05_9 / 2.0)
    assert v_oai_sep > 1e-4 and v_pb_sep <= 1e-9, (v_oai_sep, v_pb_sep)
    print(f"  [PASS PC3] 9v HR9: OAI(2) n M(0.5) sep = {v_oai_sep:+.6f} (>0), PB(2) n M(0.5) sep = {v_pb_sep:+.6f} (<=0)", flush=True)


def seed_qfree_adversarial(n, q, rng):
    """Rich QFree(q) generator: multi-layer block-orbit, asymmetric D21-generalized, greedy dense."""
    mode = rng.randrange(4)
    if mode == 0 and n >= 3 * (q + 1):
        # Asymmetric generalized D21: h >= q*k + 1 layers, 3-4 types per layer with arbitrary internal DAG & cross holes!
        t = rng.choice([3, 4])
        k = rng.randint(1, max(1, min(4, (n // t - 1) // q)))
        h = max(q * k + 1, n // t)
        if t * h > n:
            h = n // t
            k = max(1, (h - 1) // q)
        if h >= q + 1:
            N = t * h
            A = np.zeros((N, N), dtype=np.int8)
            # Random internal DAG on t types
            internal = [(i, j) for i in range(t) for j in range(i + 1, t) if rng.random() < 0.7]
            # Random cross-hole pattern on shifts 1..k (different holes per shift!)
            hole_sets = [{(i, j) for i in range(t) for j in range(t) if rng.random() < rng.uniform(0.05, 0.35)}
                         for _ in range(k)]
            for a in range(h):
                for i, j in internal:
                    A[a * t + i, a * t + j] = 1
                for s in range(1, k + 1):
                    b = (a + s) % h
                    holes = hole_sets[s - 1]
                    for i in range(t):
                        for j in range(t):
                            if (i, j) not in holes:
                                A[a * t + i, b * t + j] = 1
            if is_qfree(A, q):
                return A
    if mode == 1 and n >= q + 2:
        # Multi-layer monotone (q+1 or q+2 layers with internal + next-layer arcs, like 4-layer mono!)
        L = rng.choice([q + 1, q + 2])
        m = max(2, n // L)
        N = L * m
        A = np.zeros((N, N), dtype=np.int8)
        di = rng.randint(1, max(1, m - 1))
        de = rng.randint(0, max(1, m - 1))
        for a in range(L):
            b = (a + 1) % L
            for i in range(m):
                for j in range(m):
                    if 0 < j - i <= di:
                        A[a * m + i, a * m + j] = 1
                    if j - i <= de:
                        A[a * m + i, b * m + j] = 1
        if is_qfree(A, q):
            return A
    if mode == 2 and n >= 2 * (q + 1):
        # Unequal block blowup of C_{q+1} or C_{q+2} with random acyclic internal arcs and random cross deletions
        L = q + 1 if rng.random() < 0.7 else q + 2
        sizes = [1] * L
        for _ in range(n - L):
            sizes[rng.randrange(L)] += 1
        offs = [0]
        for s in sizes:
            offs.append(offs[-1] + s)
        A = np.zeros((n, n), dtype=np.int8)
        for a in range(L):
            sa, ea = offs[a], offs[a + 1]
            for i in range(sa, ea):
                for j in range(i + 1, ea):
                    if rng.random() < 0.65:
                        A[i, j] = 1
            b = (a + 1) % L
            sb, eb = offs[b], offs[b + 1]
            p_cross = rng.uniform(0.5, 1.0)
            for i in range(sa, ea):
                for j in range(sb, eb):
                    if rng.random() < p_cross:
                        A[i, j] = 1
        if is_qfree(A, q):
            return A
    # Default: dense greedy QFree(q) on n vertices
    A = np.zeros((n, n), dtype=np.int8)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() < 0.5:
            u, v = v, u
        A[u, v] = 1
        if not is_qfree(A, q):
            A[u, v] = 0
    return A


def mutate_qfree(A, q, rng):
    """Propose a QFree(q)-preserving move (add/delete/flip/clone-perturb); returns undo token or None."""
    n = A.shape[0]
    mv = rng.randrange(4)
    if mv == 0:
        u = rng.randrange(n)
        v = rng.randrange(n)
        if u != v and A[u, v] == 0 and A[v, u] == 0:
            A[u, v] = 1
            if is_qfree(A, q):
                return ("single", u, v, 0)
            A[u, v] = 0
    elif mv == 1:
        arcs = np.argwhere(A == 1)
        if len(arcs) > 0:
            idx = rng.randrange(len(arcs))
            u, v = int(arcs[idx][0]), int(arcs[idx][1])
            A[u, v] = 0
            return ("single", u, v, 1)
    elif mv == 2:
        arcs = np.argwhere(A == 1)
        if len(arcs) > 0:
            idx = rng.randrange(len(arcs))
            u, v = int(arcs[idx][0]), int(arcs[idx][1])
            A[u, v] = 0
            A[v, u] = 1
            if is_qfree(A, q):
                return ("flip", u, v)
            A[v, u] = 0
            A[u, v] = 1
    else:
        u, w = rng.sample(range(n), 2)
        old_r = A[w].copy()
        old_c = A[:, w].copy()
        A[w, :] = A[u, :]
        A[:, w] = A[:, u]
        A[w, u] = 0
        A[u, w] = 0
        A[w, w] = 0
        for _ in range(2):
            z = rng.randrange(n)
            if z != w and A[w, z]:
                A[w, z] = 0
        if is_qfree(A, q):
            return ("clone", w, old_r, old_c)
        A[w, :] = old_r
        A[:, w] = old_c
    return None


def apply_undo(A, undo):
    kind = undo[0]
    if kind == "single":
        _, u, v, old = undo
        A[u, v] = old
    elif kind == "flip":
        _, u, v = undo
        A[v, u] = 0
        A[u, v] = 1
    elif kind == "clone":
        _, w, old_r, old_c = undo
        A[w, :] = old_r
        A[:, w] = old_c


def worker_allq_games(args):
    wid, q, n_list, budget_sec, seed = args
    rng = random.Random(seed)
    t0 = time.time()
    evals = 0
    best = {"gbar": -1e9, "j_dir": -1e9, "j_sym": -1e9}
    best_meta = {}
    violations = []

    while time.time() - t0 < budget_sec:
        n = rng.choice(n_list)
        A = seed_qfree_adversarial(n, q, rng)
        N = A.shape[0]
        if not is_qfree(A, q) or int(A.sum()) == 0:
            continue

        def eval_all(G):
            nonlocal evals
            balls = k_balls_up_to(G, q - 1)
            res = {}
            for name, fn in [("gbar", gbar_mat), ("j_dir", j_dir_mat), ("j_sym", j_sym_mat)]:
                if name != "gbar" and q > 6:
                    continue
                Mn, den = fn(G, q, balls)
                Mf = Mn.astype(np.float64) / float(den)
                v1, x1 = game_value_lp(Mf)
                v2, x2 = game_value_lp(Mf.T)
                evals += 2
                if v1 >= v2:
                    res[name] = (v1, x1, False, Mn, den)
                else:
                    res[name] = (v2, x2, True, Mn.T, den)
            return res

        cur = eval_all(A)
        cur_score = max(v[0] for v in cur.values())
        for name, (v, x, rev, Mn, den) in cur.items():
            if v > best[name]:
                best[name] = v
                best_meta[name] = {"n": N, "m": int(A.sum()), "v": v, "rev": rev}
            if v > 1e-6:
                ex = verify_exact_game_positive(Mn, den, x)
                if ex > 0:
                    violations.append({"game": name, "q": q, "n": N, "m": int(A.sum()), "v_exact": str(ex),
                                       "A": A.tolist() if N <= 60 else None})
        if violations:
            break

        steps = 120 if N <= 35 else (50 if N <= 70 else 20)
        temp = 0.02
        for st in range(steps):
            if time.time() - t0 >= budget_sec:
                break
            undo = mutate_qfree(A, q, rng)
            if undo is None:
                continue
            nxt = eval_all(A)
            nxt_score = max(v[0] for v in nxt.values())
            for name, (v, x, rev, Mn, den) in nxt.items():
                if v > best[name]:
                    best[name] = v
                    best_meta[name] = {"n": N, "m": int(A.sum()), "v": v, "rev": rev}
                if v > 1e-6:
                    assert is_qfree(A, q)
                    ex = verify_exact_game_positive(Mn, den, x)
                    if ex > 0:
                        violations.append({"game": name, "q": q, "n": N, "m": int(A.sum()), "v_exact": str(ex),
                                           "A": A.tolist() if N <= 60 else None})
            if violations:
                break
            delta = nxt_score - cur_score
            t_cur = temp * (1.0 - st / max(1, steps)) + 1e-4
            if delta >= 0 or rng.random() < math.exp(delta / t_cur):
                cur_score = nxt_score
            else:
                apply_undo(A, undo)
        if violations:
            break

    return {"worker": wid, "q": q, "evals": evals, "best": best, "best_meta": best_meta, "violations": violations}


def worker_cone_sep(args):
    wid, q, target_kind, n_list, budget_sec, seed = args
    rng = random.Random(seed)
    t0 = time.time()
    evals = 0
    best = {}
    violations = []

    while time.time() - t0 < budget_sec:
        n = rng.choice(n_list)
        A = seed_qfree_adversarial(n, q, rng)
        N = A.shape[0]
        if not is_qfree(A, q) or int(A.sum()) == 0:
            continue

        def eval_cones(G):
            nonlocal evals
            out = {}
            if target_kind == "pb2_mc":
                balls = k_balls_up_to(G, 2)
                PB, d_pb = pb_k_mat(G, 2, balls)
                for lbl, c2 in [("PB2_n_M05", 1), ("PB2_n_M10", 2), ("PB2_n_M15", 3)]:
                    Mc, d_mc = m_c_mat(G, c2, balls)
                    v1, a1 = cone_separation_lp(PB.astype(np.float64), Mc.astype(np.float64) / d_mc)
                    evals += 1
                    out[lbl] = (v1, a1, PB, d_pb, Mc, d_mc)
            else:
                balls = k_balls_up_to(G, q - 1)
                PB, d_pb = pb_k_mat(G, q - 1, balls)
                Gb, d_gb = gbar_mat(G, q, balls)
                lbl = f"PB{q-1}_n_Gbar{q}"
                v1, a1 = cone_separation_lp(PB.astype(np.float64), Gb.astype(np.float64) / d_gb)
                evals += 1
                out[lbl] = (v1, a1, PB, d_pb, Gb, d_gb)
            return out

        cur = eval_cones(A)
        cur_score = max(v[0] for v in cur.values())
        for lbl, (v, a, M1, d1, M2, d2) in cur.items():
            if v > best.get(lbl, -1e9):
                best[lbl] = v
            if v > 1e-6:
                ex = verify_exact_cone_sep(M1, d1, M2, d2, a)
                if ex > 0:
                    violations.append({"pair": lbl, "q": q, "n": N, "m": int(A.sum()), "v_exact": str(ex),
                                       "A": A.tolist() if N <= 30 else None})
        if violations:
            break

        steps = 110 if N <= 25 else 45
        temp = 0.015
        for st in range(steps):
            if time.time() - t0 >= budget_sec:
                break
            undo = mutate_qfree(A, q, rng)
            if undo is None:
                continue
            nxt = eval_cones(A)
            nxt_score = max(v[0] for v in nxt.values())
            for lbl, (v, a, M1, d1, M2, d2) in nxt.items():
                if v > best.get(lbl, -1e9):
                    best[lbl] = v
                if v > 1e-6:
                    assert is_qfree(A, q)
                    ex = verify_exact_cone_sep(M1, d1, M2, d2, a)
                    if ex > 0:
                        violations.append({"pair": lbl, "q": q, "n": N, "m": int(A.sum()), "v_exact": str(ex),
                                           "A": A.tolist() if N <= 30 else None})
            if violations:
                break
            delta = nxt_score - cur_score
            t_cur = temp * (1.0 - st / max(1, steps)) + 1e-4
            if delta >= 0 or rng.random() < math.exp(delta / t_cur):
                cur_score = nxt_score
            else:
                apply_undo(A, undo)
        if violations:
            break

    return {"worker": wid, "q": q, "target": target_kind, "evals": evals, "best": best, "violations": violations}


def main():
    t0 = time.time()
    workers = min(8, os.cpu_count() or 4)
    print(f"=== CH CLOSURE GATE A: ALL-q Gbar_q, J_dir, J_sym & PB(k) n M(c) CONE TESTS (workers={workers}) ===", flush=True)
    run_positive_controls()

    # Phase 1: All-q Games (Gbar_q, J_dir, J_sym) for q = 4..8 (~240s)
    print("\n=== PHASE 1: ALL-q Gbar_q & ASTRA (8) GAMES (q = 4..8, n <= 120, 240s) ===", flush=True)
    p1_tasks = [
        (0, 4, [15, 20, 27, 36, 48, 64], 240, 3101),
        (1, 4, [25, 40, 60, 84, 108], 240, 3102),
        (2, 5, [18, 24, 33, 48, 66], 240, 3103),
        (3, 5, [30, 50, 75, 100], 240, 3104),
        (4, 6, [21, 30, 42, 60, 84], 240, 3105),
        (5, 6, [36, 54, 78, 108], 240, 3106),
        (6, 7, [24, 36, 54, 80], 240, 3107),
        (7, 8, [27, 45, 72, 105], 240, 3108),
    ][:workers]

    p1_res = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for fut in as_completed([ex.submit(worker_allq_games, t) for t in p1_tasks]):
            r = fut.result()
            p1_res.append(r)
            print(f"  [P1 w={r['worker']} q={r['q']}] evals={r['evals']} best={r['best']} viols={len(r['violations'])}", flush=True)

    # Phase 2: Dual-Cone Separation Tests (PB2 n M(c) & PB(q-1) n Gbar_q) (~150s)
    print("\n=== PHASE 2: DUAL-CONE SEPARATION SA (PB2 n M(c) & PB(q-1) n Gbar_q, 150s) ===", flush=True)
    p2_tasks = [
        (0, 2, "pb2_mc", [7, 9, 11, 14, 18, 24], 150, 4101),
        (1, 2, "pb2_mc", [10, 15, 22, 30, 40], 150, 4102),
        (2, 3, "pb2_mc", [9, 12, 15, 20, 28], 150, 4103),
        (3, 3, "pb2_mc", [16, 24, 36, 48], 150, 4104),
        (4, 4, "pb_gbar", [12, 16, 22, 30, 40], 150, 4105),
        (5, 4, "pb_gbar", [20, 32, 48], 150, 4106),
        (6, 5, "pb_gbar", [15, 21, 30, 42], 150, 4107),
        (7, 5, "pb_gbar", [24, 36, 50], 150, 4108),
    ][:workers]

    p2_res = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for fut in as_completed([ex.submit(worker_cone_sep, t) for t in p2_tasks]):
            r = fut.result()
            p2_res.append(r)
            print(f"  [P2 w={r['worker']} q={r['q']} {r['target']}] evals={r['evals']} best={r['best']} viols={len(r['violations'])}", flush=True)

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "p1_total_evals": sum(r["evals"] for r in p1_res),
        "p1_violations": [v for r in p1_res for v in r["violations"]],
        "p1_results": p1_res,
        "p2_total_evals": sum(r["evals"] for r in p2_res),
        "p2_violations": [v for r in p2_res for v in r["violations"]],
        "p2_results": p2_res,
    }
    with open("/content/gate_a_summary.json", "w") as f:
        json.dump(summary, f, indent=2)
    print("\n=== GATE A SUMMARY ===", flush=True)
    print(f"  Elapsed: {summary['elapsed_sec']}s", flush=True)
    print(f"  Phase 1 (Gbar_q, J_dir, J_sym): evals={summary['p1_total_evals']}, VIOLATIONS={len(summary['p1_violations'])}", flush=True)
    print(f"  Phase 2 (PB n M / Gbar cones):  evals={summary['p2_total_evals']}, SEPARATIONS={len(summary['p2_violations'])}", flush=True)


if __name__ == "__main__":
    main()
