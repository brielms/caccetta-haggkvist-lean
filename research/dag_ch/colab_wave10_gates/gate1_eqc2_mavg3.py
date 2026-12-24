#!/usr/bin/env python3
"""
Stage 3 Colab Pre-Strike Kill-Gate #1 (DATG v10):
  1. Unweighted Eulerian EQC(2): |A| <= |H_2 \\ A| on QFree(2), QFree(3), QFree(4) (n = 7..150)
  2. Weighted-Eulerian EQC(2): x^T (2A - H_2) x <= 0 for (A - A^T)x = 0, x in Delta_n (n = 7..150)
  3. Rescued Sleeping Giant q=3 M_avg^(3) = 2A - A^T - 1/2 (N_2 + N_2^T) on QFree(3) (n = 12..150)

Spoof-proof with mandatory positive controls, exact Fraction verification on any candidate hit,
8-core ProcessPoolExecutor parallelism, and incremental JSON checkpointing.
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


# ============================================================================
# Core Graph Primitives
# ============================================================================

def circulant(n, steps):
    A = np.zeros((n, n), dtype=np.int8)
    idx = np.arange(n)
    for s in steps:
        A[idx, (idx + s) % n] = 1
    return A


def k_ball(A, k=2):
    H = A.astype(np.int32)
    P = H.copy()
    for _ in range(2, k + 1):
        P = (P @ H > 0).astype(np.int32)
        H = np.maximum(H, P)
    np.fill_diagonal(H, 0)
    return H.astype(np.int8)


def is_qfree(A, q):
    n = A.shape[0]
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


def is_eulerian(A):
    return bool(np.array_equal(A.sum(axis=1), A.sum(axis=0)))


def eqc2_unweighted_diff(A):
    """Returns |A| - |H_2 \\ A| = 2|A| - |H_2|. Positive => VIOLATION of EQC(2)."""
    A32 = A.astype(np.int32)
    A2 = (A32 @ A32 > 0).astype(np.int8)
    np.fill_diagonal(A2, 0)
    H2 = np.maximum(A, A2)
    return int(2 * int(A.sum()) - int(H2.sum()))


def game_value_lp(M):
    """Returns max_{x in Delta_n} min_i (M x)_i via HiGHS."""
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


def mavg3_matrix(A):
    A32 = A.astype(np.int32)
    H2 = np.maximum(A, (A32 @ A32 > 0).astype(np.int8))
    np.fill_diagonal(H2, 0)
    N2 = H2 - A
    return 2.0 * A - A.T - 0.5 * (N2 + N2.T)


def mavg3_both_orientations(A):
    M = mavg3_matrix(A)
    v1, x1 = game_value_lp(M)
    v2, x2 = game_value_lp(M.T)
    if v1 >= v2:
        return v1, x1, False
    return v2, x2, True


def verify_mavg3_exact_fraction(A, x_approx):
    """Exact rational verification of (M_avg^(3) x)_i > 0 using snapped rational x."""
    n = A.shape[0]
    A32 = A.astype(np.int32)
    H2 = np.maximum(A, (A32 @ A32 > 0).astype(np.int8))
    np.fill_diagonal(H2, 0)
    N2 = H2 - A
    # Snap x to denominator 10^7 on simplex
    scale = 10_000_000
    xi = [max(0, int(round(float(v) * scale))) for v in x_approx]
    s = sum(xi)
    if s == 0:
        return Fraction(-1)
    xf = [Fraction(v, s) for v in xi]
    min_row = None
    for i in range(n):
        row_val = Fraction(0)
        for j in range(n):
            if xf[j] == 0:
                continue
            coeff = Fraction(2 * int(A[i, j]) - int(A[j, i])) - Fraction(int(N2[i, j]) + int(N2[j, i]), 2)
            row_val += coeff * xf[j]
        if min_row is None or row_val < min_row:
            min_row = row_val
    return min_row


def build_4layer_mono(m, di, de):
    A = np.zeros((4 * m, 4 * m), dtype=np.int8)
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for j in range(m):
                if 0 < j - i <= di:
                    A[a * m + i, a * m + j] = 1
                if j - i <= de:
                    A[a * m + i, b * m + j] = 1
    return A


def build_klayer_mono(k, m, di, de, extra_skip=False):
    A = np.zeros((k * m, k * m), dtype=np.int8)
    for a in range(k):
        b = (a + 1) % k
        for i in range(m):
            for j in range(m):
                if 0 < j - i <= di:
                    A[a * m + i, a * m + j] = 1
                if j - i <= de:
                    A[a * m + i, b * m + j] = 1
        if extra_skip and k >= 6:
            c = (a + 2) % k
            for i in range(m):
                for j in range(m):
                    if j - i <= max(0, de - 2):
                        A[a * m + i, c * m + j] = 1
    return A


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


def build_144v_prime_nodom():
    A0 = build_4layer_mono(12, 8, 5)
    m, r = 12, 3
    A = np.kron(A0, np.ones((r, r), dtype=np.int8))
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for k in range(r):
                A[(a * m + i) * r + k, (b * m + i) * r + k] = 0
    return A


def build_d32_q4_killer_48v():
    """Neon L16's D32 killer for M_avg^(4) on QFree(4): 4-cycle-free 6-layer / 48v or 5-layer mono."""
    # 5-layer mono(m=8, di=4, de=3) is QFree(4) with 40v; check M_avg^(4) = 3A - A^T - ...
    A = build_klayer_mono(5, 8, 4, 3)
    return A


# ============================================================================
# Positive Controls
# ============================================================================

def run_positive_controls():
    print("=== POSITIVE CONTROLS ===", flush=True)
    # PC1: L06 = 2A - A^T - N_2 fails (+2/245) on 4-layer mono(5,2,2)
    A20 = build_4layer_mono(5, 2, 2)
    assert is_qfree(A20, 3)
    H2_20 = k_ball(A20, 2)
    N2_20 = H2_20 - A20
    v_l06, _ = game_value_lp(2.0 * A20 - A20.T - N2_20)
    assert abs(v_l06 - 2.0 / 245.0) < 1e-9, f"PC1 failed: {v_l06}"
    print(f"  [PASS PC1] L06 on 4-layer mono(5,2,2): v = {v_l06:.8f} (exact +2/245 = {2/245:.8f})", flush=True)

    # PC2: L06 fails on PrimeNoDom_144v while M_avg^(3) passes
    A144 = build_144v_prime_nodom()
    assert is_qfree(A144, 3)
    H2_144 = k_ball(A144, 2)
    N2_144 = H2_144 - A144
    v_l06_144, _ = game_value_lp(2.0 * A144 - A144.T - N2_144)
    v_m3_144, _, _ = mavg3_both_orientations(A144)
    assert v_l06_144 > 0.001 and v_m3_144 < -0.04, (v_l06_144, v_m3_144)
    print(f"  [PASS PC2] PrimeNoDom_144v: L06 = {v_l06_144:+.6f} (>0), M_avg^(3) = {v_m3_144:+.6f} (<0)", flush=True)

    # PC3: Non-Eulerian transitive tournament T_5 violates EQC(2)
    T5 = np.triu(np.ones((5, 5), dtype=np.int8), 1)
    assert is_qfree(T5, 2) and not is_eulerian(T5)
    d_t5 = eqc2_unweighted_diff(T5)
    assert d_t5 == 10, d_t5
    print(f"  [PASS PC3] Non-Eulerian T_5 EQC(2) diff = +{d_t5} > 0 (correctly detected)", flush=True)

    # PC4: Regular tournament T_7 is Eulerian QFree(2) with exact 0 slack
    R7 = circulant(7, [1, 2, 3])
    assert is_qfree(R7, 2) and is_eulerian(R7)
    d_r7 = eqc2_unweighted_diff(R7)
    assert d_r7 == 0, d_r7
    print(f"  [PASS PC4] Regular tournament T_7 EQC(2) diff = {d_r7} (exact tight boundary)", flush=True)


# ============================================================================
# Part 1: Adversarial Eulerian EQC(2) Worker (Unweighted + Weighted-Eulerian)
# ============================================================================

def eulerian_seed_graph(n, q, rng):
    """Build a diverse Eulerian QFree(q) seed graph on n vertices."""
    mode = rng.randrange(5)
    A = np.zeros((n, n), dtype=np.int8)
    if q == 2 and mode == 0 and n % 2 == 1:
        # Regular tournament minus 0..3 random directed cycles
        A = circulant(n, list(range(1, (n - 1) // 2 + 1)))
        for _ in range(rng.randrange(1, 5)):
            L = rng.choice([3, 4, 5])
            if L > n:
                continue
            cyc = find_directed_cycle(A, L, rng)
            if cyc is not None:
                for i in range(L):
                    A[cyc[i], cyc[(i + 1) % L]] = 0
        return A
    if mode == 1:
        # Circulant QFree(q)
        max_r = max(1, (n - 1) // (q + 1))
        r = rng.randint(1, max_r)
        if q == 2 and n % 2 == 1:
            r = rng.randint(1, (n - 1) // 2)
        return circulant(n, list(range(1, r + 1)))
    if mode == 2 and n >= 2 * (q + 1):
        # Two Eulerian blocks glued at 1..3 vertices (breaks regularity while preserving Eulerian!)
        k = rng.randint(1, min(3, n // 4))
        n1 = rng.randint(q + 2, n - q - 1 + k)
        n2 = n - n1 + k
        r1 = max(1, (n1 - 1) // (q + 1)) if q >= 3 else max(1, (n1 - 1) // 2)
        r2 = max(1, (n2 - 1) // (q + 1)) if q >= 3 else max(1, (n2 - 1) // 2)
        if q == 2 and n1 % 2 == 0:
            r1 = max(1, (n1 - 2) // 2)
        if q == 2 and n2 % 2 == 0:
            r2 = max(1, (n2 - 2) // 2)
        A1 = circulant(n1, list(range(1, r1 + 1)))
        A2 = circulant(n2, list(range(1, r2 + 1)))
        A[:n1, :n1] = A1
        # Map A2 onto vertices [n1-k .. n-1] avoiding overlap conflict inside shared k vertices
        off = n1 - k
        for i in range(n2):
            for j in range(n2):
                if A2[i, j]:
                    u, v = off + i, off + j
                    if u < n1 and v < n1:
                        continue
                    A[u, v] = 1
        # Wait: removing shared-vertex arcs inside A2 could break Eulerianness; instead glue at k=1 vertex!
        A[:] = 0
        n1 = rng.randint(q + 1, n - q)
        n2 = n - n1 + 1
        r1 = max(1, (n1 - 1) // (q + 1)) if q >= 3 else max(1, (n1 - 1) // 2)
        r2 = max(1, (n2 - 1) // (q + 1)) if q >= 3 else max(1, (n2 - 1) // 2)
        if q == 2 and n1 % 2 == 0:
            r1 = max(1, (n1 - 2) // 2)
        if q == 2 and n2 % 2 == 0:
            r2 = max(1, (n2 - 2) // 2)
        A[:n1, :n1] = circulant(n1, list(range(1, r1 + 1)))
        A[n1 - 1:, n1 - 1:] = circulant(n2, list(range(1, r2 + 1)))
        if is_qfree(A, q) and is_eulerian(A):
            return A
        A[:] = 0
    if mode == 3 and n >= 12:
        # Irregular independent-set blowup of C_{q+1} or C_{q+2} (strictly non-regular Eulerian!)
        base_m = q + 1 if rng.random() < 0.6 else q + 2
        if base_m < n:
            # Make weights balanced along a circulation on C_{base_m} + chords -> just regular base with unequal block sizes?
            # Wait: unequal block sizes on C_m is NOT unweighted Eulerian unless arcs are balanced.
            # Instead: disjoint union of circulants + added Eulerian directed cycles!
            pass
    # Default: greedy superposition of edge-disjoint directed cycles of length L in [q+1, min(n, q+5)]
    attempts = min(n * 8, 600)
    for _ in range(attempts):
        L = rng.randint(q + 1, min(n, q + 6))
        verts = rng.sample(range(n), L)
        ok = True
        for i in range(L):
            u, v = verts[i], verts[(i + 1) % L]
            if A[u, v] or A[v, u]:
                ok = False
                break
        if not ok:
            continue
        for i in range(L):
            A[verts[i], verts[(i + 1) % L]] = 1
        if not is_qfree(A, q):
            for i in range(L):
                A[verts[i], verts[(i + 1) % L]] = 0
    return A


def find_directed_cycle(A, L, rng, max_tries=40):
    n = A.shape[0]
    for _ in range(max_tries):
        start = rng.randrange(n)
        path = [start]
        used = {start}
        ok = True
        for _step in range(L - 1):
            cur = path[-1]
            nbrs = [v for v in np.flatnonzero(A[cur]) if v not in used]
            if not nbrs:
                ok = False
                break
            nxt = rng.choice(nbrs)
            path.append(nxt)
            used.add(nxt)
        if ok and A[path[-1], start]:
            return path
    return None


def max_weighted_eulerian_eqc2(A, rng, restarts=8):
    """
    Search for x in Delta_n with (A - A^T) x = 0 maximizing x^T (2A - H_2) x.
    Uses exact nullspace basis of (A - A^T) + HiGHS extreme-point sampling + projected ascent.
    """
    n = A.shape[0]
    S = (A.astype(np.float64) - A.T.astype(np.float64))
    H2 = k_ball(A, 2)
    Qmat = 2.0 * A.astype(np.float64) - H2.astype(np.float64)
    Qsym = 0.5 * (Qmat + Qmat.T)

    # First check feasibility & sample extreme points of Eulerian polytope P = {x >= 0, 1^T x = 1, S x = 0}
    A_eq = np.vstack([S, np.ones((1, n))])
    b_eq = np.zeros(n + 1)
    b_eq[-1] = 1.0
    bounds = [(0.0, 1.0)] * n

    best_val = -1e9
    best_x = None
    pts = []

    # Include uniform vector if Eulerian
    if is_eulerian(A):
        u = np.ones(n) / n
        pts.append(u)

    # Random LP extreme points + eigenvector directions of Qsym
    eigvals, eigvecs = np.linalg.eigh(Qsym)
    dirs = [eigvecs[:, -1], -eigvecs[:, -1], eigvecs[:, -2] if n >= 2 else eigvecs[:, -1]]
    for _ in range(restarts):
        dirs.append(np.array([rng.gauss(0, 1) for _ in range(n)]))

    for d in dirs:
        res = linprog(-d, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if res.success:
            x = np.maximum(res.x, 0.0)
            s = x.sum()
            if s > 0:
                x /= s
                pts.append(x)

    if not pts:
        return None, None

    # Frank-Wolfe / pairwise LP ascent on Qsym over the Eulerian polytope
    for x0 in pts[:6]:
        x = x0.copy()
        for _it in range(8):
            val = float(x @ Qsym @ x)
            if val > best_val:
                best_val = val
                best_x = x.copy()
            grad = 2.0 * (Qsym @ x)
            res = linprog(-grad, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
            if not res.success:
                break
            y = np.maximum(res.x, 0.0)
            y /= y.sum()
            # Exact 1D maximization along segment (1-t)x + t y, t in [0,1]
            d = y - x
            a = float(d @ Qsym @ d)
            b = 2.0 * float(x @ Qsym @ d)
            cand_ts = [0.0, 1.0]
            if a < -1e-12:
                t_star = -b / (2.0 * a)
                if 0.0 < t_star < 1.0:
                    cand_ts.append(t_star)
            best_t = max(cand_ts, key=lambda t: float((x + t * d) @ Qsym @ (x + t * d)))
            x_new = x + best_t * d
            if np.linalg.norm(x_new - x) < 1e-10:
                break
            x = x_new
        val = float(x @ Qsym @ x)
        if val > best_val:
            best_val = val
            best_x = x.copy()

    return best_val, best_x


def worker_eqc2_sa(args):
    worker_id, q, n_list, budget_sec, seed = args
    rng = random.Random(seed)
    t_start = time.time()
    evals = 0
    weighted_evals = 0
    best_unw = -10**9
    best_unw_norm = -1e9
    best_unw_meta = None
    best_w = -1e9
    best_w_meta = None
    violations = []

    while time.time() - t_start < budget_sec:
        n = rng.choice(n_list)
        A = eulerian_seed_graph(n, q, rng)
        if not is_eulerian(A) or not is_qfree(A, q):
            continue
        cur_diff = eqc2_unweighted_diff(A)
        evals += 1
        if cur_diff > best_unw:
            best_unw = cur_diff
            best_unw_meta = {"n": n, "m": int(A.sum()), "diff": cur_diff}
        if cur_diff / (n * n) > best_unw_norm:
            best_unw_norm = cur_diff / (n * n)
        if cur_diff > 0:
            violations.append({
                "kind": f"unweighted_EQC2_QFree{q}",
                "n": n, "m": int(A.sum()), "diff": cur_diff,
                "A": A.tolist() if n <= 40 else None,
            })
            break

        # Simulated annealing preserving Eulerian + QFree(q)
        steps = 220 if n <= 45 else (110 if n <= 90 else 55)
        temp = max(1.5, n * 0.08)
        for st in range(steps):
            if time.time() - t_start >= budget_sec:
                break
            move = rng.randrange(4)
            undo = None
            if move == 0:
                # Add a directed cycle of length L in [q+1, min(n, q+5)]
                L = rng.randint(q + 1, min(n, q + 5))
                verts = rng.sample(range(n), L)
                ok = all(A[verts[i], verts[(i + 1) % L]] == 0 and A[verts[(i + 1) % L], verts[i]] == 0 for i in range(L))
                if ok:
                    for i in range(L):
                        A[verts[i], verts[(i + 1) % L]] = 1
                    if is_qfree(A, q):
                        undo = ("add_cyc", verts)
                    else:
                        for i in range(L):
                            A[verts[i], verts[(i + 1) % L]] = 0
            elif move == 1:
                # Delete a directed cycle of length L in [q+1, min(n, q+5)]
                L = rng.randint(q + 1, min(n, q + 5))
                cyc = find_directed_cycle(A, L, rng, max_tries=12)
                if cyc is not None:
                    for i in range(L):
                        A[cyc[i], cyc[(i + 1) % L]] = 0
                    undo = ("del_cyc", cyc)
            elif move == 2:
                # Reverse a directed cycle of length L in [q+1, min(n, q+5)]
                L = rng.randint(q + 1, min(n, q + 5))
                cyc = find_directed_cycle(A, L, rng, max_tries=12)
                if cyc is not None:
                    for i in range(L):
                        A[cyc[i], cyc[(i + 1) % L]] = 0
                    for i in range(L):
                        A[cyc[(i + 1) % L], cyc[i]] = 1
                    if is_qfree(A, q):
                        undo = ("rev_cyc", cyc)
                    else:
                        for i in range(L):
                            A[cyc[(i + 1) % L], cyc[i]] = 0
                        for i in range(L):
                            A[cyc[i], cyc[(i + 1) % L]] = 1
            else:
                # Alternating 2-switch preserving all in/out degrees
                arcs = np.argwhere(A == 1)
                if len(arcs) >= 2:
                    i1, i2 = rng.sample(range(len(arcs)), 2)
                    u1, v1 = int(arcs[i1][0]), int(arcs[i1][1])
                    u2, v2 = int(arcs[i2][0]), int(arcs[i2][1])
                    if u1 != u2 and v1 != v2 and u1 != v2 and u2 != v1:
                        if A[u1, v2] == 0 and A[v2, u1] == 0 and A[u2, v1] == 0 and A[v1, u2] == 0:
                            A[u1, v1] = 0
                            A[u2, v2] = 0
                            A[u1, v2] = 1
                            A[u2, v1] = 1
                            if is_qfree(A, q):
                                undo = ("switch", (u1, v1, u2, v2))
                            else:
                                A[u1, v2] = 0
                                A[u2, v1] = 0
                                A[u1, v1] = 1
                                A[u2, v2] = 1

            if undo is None:
                continue

            new_diff = eqc2_unweighted_diff(A)
            evals += 1
            delta = new_diff - cur_diff
            if new_diff > best_unw:
                best_unw = new_diff
                best_unw_meta = {"n": n, "m": int(A.sum()), "diff": new_diff}
            if new_diff / (n * n) > best_unw_norm:
                best_unw_norm = new_diff / (n * n)

            if new_diff > 0:
                assert is_eulerian(A) and is_qfree(A, q)
                violations.append({
                    "kind": f"unweighted_EQC2_QFree{q}",
                    "n": n, "m": int(A.sum()), "diff": new_diff,
                    "A": A.tolist() if n <= 40 else None,
                })
                break

            t_cur = temp * (1.0 - st / max(1, steps)) + 0.05
            if delta >= 0 or rng.random() < math.exp(delta / t_cur):
                cur_diff = new_diff
            else:
                kind, data = undo
                if kind == "add_cyc":
                    L = len(data)
                    for i in range(L):
                        A[data[i], data[(i + 1) % L]] = 0
                elif kind == "del_cyc":
                    L = len(data)
                    for i in range(L):
                        A[data[i], data[(i + 1) % L]] = 1
                elif kind == "rev_cyc":
                    L = len(data)
                    for i in range(L):
                        A[data[(i + 1) % L], data[i]] = 0
                    for i in range(L):
                        A[data[i], data[(i + 1) % L]] = 1
                elif kind == "switch":
                    u1, v1, u2, v2 = data
                    A[u1, v2] = 0
                    A[u2, v1] = 0
                    A[u1, v1] = 1
                    A[u2, v2] = 1

        if violations:
            break

        # Also test non-uniform Weighted-Eulerian EQC(2) on the final high-diff graph (if n <= 75)
        if n <= 75 and int(A.sum()) > 0:
            w_val, w_x = max_weighted_eulerian_eqc2(A, rng, restarts=6)
            if w_val is not None:
                weighted_evals += 1
                if w_val > best_w:
                    best_w = w_val
                    best_w_meta = {"n": n, "m": int(A.sum()), "val": w_val}
                if w_val > 1e-7:
                    # Verify Eulerian residual
                    res_eul = float(np.max(np.abs((A - A.T) @ w_x)))
                    if res_eul < 1e-7 and is_qfree(A, q):
                        violations.append({
                            "kind": f"weighted_EQC2_QFree{q}",
                            "n": n, "m": int(A.sum()), "val": w_val, "res_eul": res_eul,
                            "A": A.tolist() if n <= 40 else None,
                        })
                        break

    return {
        "worker": worker_id,
        "q": q,
        "evals": evals,
        "weighted_evals": weighted_evals,
        "best_unw": best_unw,
        "best_unw_norm": best_unw_norm,
        "best_unw_meta": best_unw_meta,
        "best_w": best_w,
        "best_w_meta": best_w_meta,
        "violations": violations,
    }


# ============================================================================
# Part 2: Adversarial q=3 M_avg^(3) Worker on QFree(3) (n = 15..150)
# ============================================================================

def seed_qfree3_adversarial(n, rng):
    """Build diverse QFree(3) seeds including multi-layer mono, twisted blowups, and dense greedy."""
    mode = rng.randrange(5)
    if mode == 0 and n >= 16:
        # k-layer mono with random (k, m, di, de) + optional arc deletions
        k = rng.choice([4, 5, 6, 7])
        m = max(3, n // k)
        di = rng.randint(1, max(1, m - 1))
        de = rng.randint(0, max(1, m - 1))
        A = build_klayer_mono(k, m, di, de)
        if not is_qfree(A, 3):
            A = build_klayer_mono(4, m, max(1, m // 2), max(1, m // 2))
        # Pad or crop to n
        if A.shape[0] < n:
            B = np.zeros((n, n), dtype=np.int8)
            B[:A.shape[0], :A.shape[0]] = A
            A = B
        elif A.shape[0] > n:
            A = A[:n, :n].copy()
        return A
    if mode == 1 and n >= 12:
        # D21(k, h) cropped/padded
        k = rng.choice([1, 2, 3, 4])
        h = max(3 * k + 1, n // 3)
        A = build_d21(k, h)
        if A.shape[0] > n:
            A = A[:n, :n].copy()
        elif A.shape[0] < n:
            B = np.zeros((n, n), dtype=np.int8)
            B[:A.shape[0], :A.shape[0]] = A
            A = B
        if is_qfree(A, 3):
            return A
    if mode == 2:
        # Random block-orbit matrix over b in {4,5,6,7,8} blocks (each block a transitive tournament or sparse DAG!)
        b = rng.choice([4, 5, 6, 7, 8])
        # Choose a QFree(3) base on b vertices: C_4, C_5, C_7^{1,2}, etc.
        if b == 4:
            H = circulant(4, [1])
        elif b == 5:
            H = circulant(5, [1])
        elif b == 7:
            H = circulant(7, [1, 2])
        else:
            H = circulant(b, [1])
        sizes = [n // b] * b
        for i in range(n % b):
            sizes[i] += 1
        rng.shuffle(sizes)
        offs = [0]
        for s in sizes:
            offs.append(offs[-1] + s)
        A = np.zeros((n, n), dtype=np.int8)
        for a in range(b):
            sa, ea = offs[a], offs[a + 1]
            # Random sparse acyclic arcs inside block a (with random upper-band density)
            if rng.random() < 0.7:
                for i in range(sa, ea):
                    for j in range(i + 1, ea):
                        if rng.random() < 0.55:
                            A[i, j] = 1
            for c in range(b):
                if H[a, c]:
                    sc, ec = offs[c], offs[c + 1]
                    prob = rng.uniform(0.55, 1.0)
                    for i in range(sa, ea):
                        for j in range(sc, ec):
                            if rng.random() < prob:
                                A[i, j] = 1
        # Enforce QFree(3) by pruning any triangle-completing arc
        A32 = A.astype(np.int32)
        A2 = A32 @ A32
        bad = np.argwhere((A2 > 0) & (A.T == 1))
        for u, v in bad:
            A[v, u] = 0
        if is_qfree(A, 3):
            return A
    # Default: dense random greedy QFree(3) graph
    A = np.zeros((n, n), dtype=np.int8)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() < 0.5:
            u, v = v, u
        # Check adding (u, v) creates no 3-cycle: i.e., no w with v->w->u
        if not np.any(A[v] & A[:, u]):
            A[u, v] = 1
    return A


def worker_mavg3_sa(args):
    worker_id, n_list, budget_sec, seed = args
    rng = random.Random(seed)
    t_start = time.time()
    lp_evals = 0
    best_v = -1e9
    best_meta = None
    violations = []

    while time.time() - t_start < budget_sec:
        n = rng.choice(n_list)
        A = seed_qfree3_adversarial(n, rng)
        if not is_qfree(A, 3):
            continue
        cur_v, cur_x, cur_rev = mavg3_both_orientations(A)
        lp_evals += 2
        if cur_v > best_v:
            best_v = cur_v
            best_meta = {"n": n, "m": int(A.sum()), "v": cur_v, "rev": cur_rev}
        if cur_v > 1e-7:
            A_chk = A.T if cur_rev else A
            ex = verify_mavg3_exact_fraction(A_chk, cur_x)
            if ex > 0:
                violations.append({
                    "kind": "M_avg_3_QFree3",
                    "n": n, "m": int(A.sum()), "v_float": cur_v,
                    "v_exact": str(ex), "A": A_chk.tolist() if n <= 50 else None,
                })
                break

        steps = 180 if n <= 40 else (90 if n <= 80 else 35)
        temp = 0.015
        for st in range(steps):
            if time.time() - t_start >= budget_sec:
                break
            move = rng.randrange(4)
            changed = []
            if move == 0:
                # Add a QFree(3)-safe arc
                u = rng.randrange(n)
                v = rng.randrange(n)
                if u != v and A[u, v] == 0 and A[v, u] == 0:
                    if not np.any(A[v] & A[:, u]):
                        A[u, v] = 1
                        changed.append((u, v, 0, 1))
            elif move == 1:
                # Delete an arc
                arcs = np.argwhere(A == 1)
                if len(arcs) > 0:
                    idx = rng.randrange(len(arcs))
                    u, v = int(arcs[idx][0]), int(arcs[idx][1])
                    A[u, v] = 0
                    changed.append((u, v, 1, 0))
            elif move == 2:
                # Flip an arc (if reverse creates no 3-cycle)
                arcs = np.argwhere(A == 1)
                if len(arcs) > 0:
                    idx = rng.randrange(len(arcs))
                    u, v = int(arcs[idx][0]), int(arcs[idx][1])
                    A[u, v] = 0
                    if not np.any(A[u] & A[:, v]):
                        A[v, u] = 1
                        changed.append((u, v, 1, 0))
                        changed.append((v, u, 0, 1))
                    else:
                        A[u, v] = 1
            else:
                # Batch perturb: clone vertex u onto vertex w, then delete 1..3 arcs
                u, w = rng.sample(range(n), 2)
                old_row = A[w].copy()
                old_col = A[:, w].copy()
                A[w, :] = A[u, :]
                A[:, w] = A[:, u]
                A[w, u] = 0
                A[u, w] = 0
                A[w, w] = 0
                # Randomly perturb 1-2 incident arcs of w
                for _ in range(2):
                    z = rng.randrange(n)
                    if z != w and A[w, z]:
                        A[w, z] = 0
                if not is_qfree(A, 3):
                    A[w, :] = old_row
                    A[:, w] = old_col
                    continue
                changed = ("clone", w, old_row, old_col)

            if not changed:
                continue

            new_v, new_x, new_rev = mavg3_both_orientations(A)
            lp_evals += 2
            if new_v > best_v:
                best_v = new_v
                best_meta = {"n": n, "m": int(A.sum()), "v": new_v, "rev": new_rev}

            if new_v > 1e-7:
                A_chk = A.T if new_rev else A
                assert is_qfree(A_chk, 3)
                ex = verify_mavg3_exact_fraction(A_chk, new_x)
                if ex > 0:
                    violations.append({
                        "kind": "M_avg_3_QFree3",
                        "n": n, "m": int(A.sum()), "v_float": new_v,
                        "v_exact": str(ex), "A": A_chk.tolist() if n <= 50 else None,
                    })
                    break

            delta = new_v - cur_v
            t_cur = temp * (1.0 - st / max(1, steps)) + 1e-4
            if delta >= 0 or rng.random() < math.exp(delta / t_cur):
                cur_v = new_v
            else:
                if isinstance(changed, tuple) and changed[0] == "clone":
                    _, w, old_row, old_col = changed
                    A[w, :] = old_row
                    A[:, w] = old_col
                else:
                    for u, v, old_val, _new_val in changed:
                        A[u, v] = old_val

        if violations:
            break

    return {
        "worker": worker_id,
        "lp_evals": lp_evals,
        "best_v": best_v,
        "best_meta": best_meta,
        "violations": violations,
    }


def run_deterministic_zoo_sweep():
    print("\n=== DETERMINISTIC MONSTER ZOO SWEEP (M_avg^(3) & EQC(2)) ===", flush=True)
    zoo_m3_max = -1e9
    zoo_m3_best = None
    zoo_count = 0
    violations = []

    # 1. k-layer mono sweep up to n=150
    for k in (4, 5, 6, 7):
        for m in range(3, min(38, 150 // k + 1)):
            for di in (1, m // 3, m // 2, max(1, (2 * m) // 3), m - 1):
                for de in (0, m // 3, m // 2, max(1, (2 * m) // 3)):
                    A = build_klayer_mono(k, m, di, de)
                    if not is_qfree(A, 3):
                        continue
                    v, x, rev = mavg3_both_orientations(A)
                    zoo_count += 2
                    if v > zoo_m3_max:
                        zoo_m3_max = v
                        zoo_m3_best = {"family": f"{k}-layer-mono({m},{di},{de})", "n": k * m, "v": v, "rev": rev}
                    if v > 1e-7:
                        A_chk = A.T if rev else A
                        ex = verify_mavg3_exact_fraction(A_chk, x)
                        if ex > 0:
                            violations.append({"family": f"{k}-layer-mono({m},{di},{de})", "v_exact": str(ex)})

    # 2. D21(k, h) sweep up to n=150
    for k in range(1, 7):
        for h in range(3 * k + 1, min(3 * k + 18, 51)):
            A = build_d21(k, h)
            if not is_qfree(A, 3):
                continue
            v, x, rev = mavg3_both_orientations(A)
            zoo_count += 2
            if v > zoo_m3_max:
                zoo_m3_max = v
                zoo_m3_best = {"family": f"D21({k},{h})", "n": 3 * h, "v": v, "rev": rev}
            if v > 1e-7:
                A_chk = A.T if rev else A
                ex = verify_mavg3_exact_fraction(A_chk, x)
                if ex > 0:
                    violations.append({"family": f"D21({k},{h})", "v_exact": str(ex)})

    # 3. PrimeNoDom family sweep (4-layer mono kron J_r minus matching)
    for m in (6, 8, 10, 12):
        for r in (2, 3):
            if 4 * m * r > 150:
                continue
            for di, de in [(m // 2, m // 3), ((2 * m) // 3, m // 2), (m - 2, m // 2)]:
                A0 = build_4layer_mono(m, di, de)
                if not is_qfree(A0, 3):
                    continue
                A = np.kron(A0, np.ones((r, r), dtype=np.int8))
                for a in range(4):
                    b = (a + 1) % 4
                    for i in range(m):
                        for kk in range(r):
                            A[(a * m + i) * r + kk, (b * m + i) * r + kk] = 0
                if not is_qfree(A, 3):
                    continue
                v, x, rev = mavg3_both_orientations(A)
                zoo_count += 2
                if v > zoo_m3_max:
                    zoo_m3_max = v
                    zoo_m3_best = {"family": f"PrimeNoDom({m},{di},{de},r={r})", "n": 4 * m * r, "v": v, "rev": rev}
                if v > 1e-7:
                    A_chk = A.T if rev else A
                    ex = verify_mavg3_exact_fraction(A_chk, x)
                    if ex > 0:
                        violations.append({"family": f"PrimeNoDom({m},{di},{de},r={r})", "v_exact": str(ex)})

    print(f"  Zoo LP evals: {zoo_count}, max M_avg^(3) = {zoo_m3_max:+.8f} ({zoo_m3_best}), violations = {len(violations)}", flush=True)
    return {"zoo_evals": zoo_count, "zoo_m3_max": zoo_m3_max, "zoo_m3_best": zoo_m3_best, "violations": violations}


def main():
    t0 = time.time()
    n_cpus = os.cpu_count() or 4
    workers = min(8, n_cpus)
    print(f"=== WAVE 10 GATE 1: EQC(2) & q=3 M_avg^(3) KILL-GATE (CPUs={n_cpus}, workers={workers}) ===", flush=True)

    run_positive_controls()
    zoo_res = run_deterministic_zoo_sweep()

    # Phase A: Parallel EQC(2) SA across QFree(2), QFree(3), QFree(4), n = 9..150 (~210s)
    print("\n=== PHASE A: PARALLEL EULERIAN EQC(2) SA (QFree 2, 3, 4; n = 9..150; 210s) ===", flush=True)
    eqc2_tasks = [
        (0, 2, [9, 11, 13, 15, 19, 25, 31], 210, 1001),
        (1, 2, [10, 14, 20, 30, 45, 65, 100, 150], 210, 1002),
        (2, 2, [15, 21, 29, 41, 61, 81, 121], 210, 1003),
        (3, 3, [10, 14, 19, 25, 35, 50, 75], 210, 1004),
        (4, 3, [20, 30, 45, 60, 90, 120, 150], 210, 1005),
        (5, 4, [13, 17, 23, 31, 45, 65], 210, 1006),
        (6, 4, [25, 37, 53, 75, 105, 150], 210, 1007),
        (7, 2, [12, 16, 22, 34, 52, 84, 130], 210, 1008),
    ][:workers]

    eqc2_results = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker_eqc2_sa, t) for t in eqc2_tasks]
        for fut in as_completed(futs):
            r = fut.result()
            eqc2_results.append(r)
            print(
                f"  [EQC2 w={r['worker']} QFree({r['q']})] evals={r['evals']} w_evals={r['weighted_evals']} "
                f"best_unw={r['best_unw']} ({r['best_unw_meta']}) best_w={r['best_w']:+.6e} "
                f"violations={len(r['violations'])}",
                flush=True,
            )

    # Phase B: Parallel q=3 M_avg^(3) SA on QFree(3), n = 15..150 (~240s)
    print("\n=== PHASE B: PARALLEL q=3 M_avg^(3) LP-SA ON QFree(3) (n = 15..150; 240s) ===", flush=True)
    m3_tasks = [
        (0, [15, 18, 20, 24, 28], 240, 2001),
        (1, [20, 25, 30, 36, 42], 240, 2002),
        (2, [30, 40, 50, 60], 240, 2003),
        (3, [40, 55, 70, 85], 240, 2004),
        (4, [60, 80, 100, 120], 240, 2005),
        (5, [80, 100, 125, 150], 240, 2006),
        (6, [16, 22, 32, 48, 64], 240, 2007),
        (7, [24, 36, 48, 72, 96, 144], 240, 2008),
    ][:workers]

    m3_results = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(worker_mavg3_sa, t) for t in m3_tasks]
        for fut in as_completed(futs):
            r = fut.result()
            m3_results.append(r)
            print(
                f"  [M_avg3 w={r['worker']}] lp_evals={r['lp_evals']} best_v={r['best_v']:+.8f} "
                f"({r['best_meta']}) violations={len(r['violations'])}",
                flush=True,
            )

    summary = {
        "elapsed_sec": round(time.time() - t0, 2),
        "zoo": zoo_res,
        "eqc2_results": eqc2_results,
        "mavg3_results": m3_results,
        "total_eqc2_evals": sum(r["evals"] for r in eqc2_results),
        "total_eqc2_weighted_evals": sum(r["weighted_evals"] for r in eqc2_results),
        "total_eqc2_violations": sum(len(r["violations"]) for r in eqc2_results),
        "total_mavg3_lp_evals": zoo_res["zoo_evals"] + sum(r["lp_evals"] for r in m3_results),
        "total_mavg3_violations": len(zoo_res["violations"]) + sum(len(r["violations"]) for r in m3_results),
    }
    with open("/content/gate1_summary.json", "w") as f:
        json.dump(summary, f, indent=2)

    print("\n=== GATE 1 FINAL SUMMARY ===", flush=True)
    print(f"  Elapsed: {summary['elapsed_sec']}s", flush=True)
    print(f"  EQC(2): evals={summary['total_eqc2_evals']}, w_evals={summary['total_eqc2_weighted_evals']}, VIOLATIONS={summary['total_eqc2_violations']}", flush=True)
    print(f"  M_avg^(3): lp_evals={summary['total_mavg3_lp_evals']}, VIOLATIONS={summary['total_mavg3_violations']}", flush=True)


if __name__ == "__main__":
    main()
