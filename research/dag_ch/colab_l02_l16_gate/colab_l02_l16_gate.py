#!/usr/bin/env python3
"""
Spoof-Proof Colab GPU Falsification Gate for:
  - Front A: All-q Saturated Gap-Product L02(q) (q = 3, 4, 5)
      * Carbon Eq. (1.2) support-homogeneous objective Phi_L02^(q)(D)
      * Carbon Eq. (3.1) Pi_q column rays mu^(k)
      * Carbon Eq. (1.4)-(1.5) large-n (n=60..240) discrete-skew T_3(p,x)~0 equalizer splices
      * Carbon Eq. (2.4) inner-grown prime family D_m (m=1..8, q=3,4,5) + min N check
  - Fallback / Twin: L16 Symmetrized Skew-OAI (M_sym_1) & Sullivan-2 (M_rev_1)

Designed for Google Colab T4/L4/A100 High-RAM (PyTorch CUDA + SciPy HiGHS + exact Fraction).
Outputs structured JSON to /content/l02_l16_gate_checkpoint.json.
"""

import json
import math
import os
import random
import time
from fractions import Fraction

import numpy as np
import torch
from scipy.optimize import linprog

SEED = 20261223
random.seed(SEED)
np.random.seed(SEED)
torch.manual_seed(SEED)

DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")
T0 = time.time()
CHECKPOINT_PATH = "/content/l02_l16_gate_checkpoint.json"


def log(msg: str) -> None:
    dt = time.time() - T0
    print(f"[{dt:7.1f}s] {msg}", flush=True)


# ============================================================================
# 1. Core Digraph Checks & Exact Rational Verifiers
# ============================================================================

def is_oriented(A: np.ndarray) -> bool:
    if np.any(np.diag(A) != 0):
        return False
    if np.any((A != 0) & (A != 1)):
        return False
    if np.any((A + A.T) > 1):
        return False
    return True


def is_qfree(A: np.ndarray, q: int) -> bool:
    if not is_oriented(A):
        return False
    n = A.shape[0]
    Af = A.astype(np.float64)
    P = Af.copy()
    for step in range(2, q + 1):
        P = (P @ Af > 0.5).astype(np.float64)
        if np.any(np.diag(P) > 0.5):
            return False
    return True


def gap_matrix(A: np.ndarray) -> np.ndarray:
    n = A.shape[0]
    G = np.ones((n, n), dtype=np.int8) - np.eye(n, dtype=np.int8) - A - A.T
    return G


def n2_matrix(A: np.ndarray) -> np.ndarray:
    G = gap_matrix(A)
    A2 = (A.astype(np.int32) @ A.astype(np.int32) > 0).astype(np.int8)
    return (A2 & G).astype(np.int8)


def solve_equalizer(A: np.ndarray, q: int = 3):
    """Solve B_q p = (1+delta) 1, B_q^T x = (1+delta) 1, sum p = sum x = 1.
    Returns (ok, delta, p, x, Pi) or (False, ...)."""
    n = A.shape[0]
    B = np.eye(n, dtype=np.float64) + float(q) * A.astype(np.float64)
    ones = np.ones(n, dtype=np.float64)
    try:
        u = np.linalg.solve(B, ones)
        v = np.linalg.solve(B.T, ones)
    except np.linalg.LinAlgError:
        return False, 0.0, None, None, None
    su = float(u.sum())
    sv = float(v.sum())
    if su <= 1e-12 or sv <= 1e-12:
        return False, 0.0, None, None, None
    p = u / su
    x = v / sv
    lam = 1.0 / su
    delta = lam - 1.0
    if p.min() <= 1e-12 or x.min() <= 1e-12:
        return False, delta, p, x, None
    K = B - np.ones((n, n), dtype=np.float64)
    Pi = None
    if abs(delta) > 1e-13:
        try:
            Pi = delta * np.linalg.inv(K)
        except np.linalg.LinAlgError:
            Pi = None
    return True, delta, p, x, Pi


def eval_l02_full(A: np.ndarray, p: np.ndarray, q: int, use_n2: bool = False):
    """Exact float64 L02(q) ratio over ALL n vertices (100% spoof-proof: no support masking!)."""
    G = (n2_matrix(A) if use_n2 else gap_matrix(A)).astype(np.float64)
    Af = A.astype(np.float64)
    p = np.maximum(np.asarray(p, dtype=np.float64), 0.0)
    s = p.sum()
    if s <= 0:
        return 1e9, 1e9, -1
    p = p / s
    # Nudge zero entries only if checking strict full support; raw eval checks ALL vertices i in 0..n-1
    d = Af @ p
    l = Af.T @ p
    g = G @ p
    if np.any(d <= 1e-14):
        return 1e9, 1e9, int(np.argmin(d))
    qm1 = float(q - 1)
    qm2 = float(q - 2)
    ratios = (l * (g ** (q - 2))) / (((q - 2) ** (q - 2)) * (d ** (q - 1)))
    best_i = int(np.argmax(ratios))
    max_r = float(ratios[best_i])
    gm = (np.maximum(l, 0.0) ** (1.0 / qm1)) * ((np.maximum(g, 0.0) / qm2) ** (qm2 / qm1))
    max_diff = float(np.max(gm - d))
    return max_diff, max_r, best_i


def eval_l02_vec(A: np.ndarray, p: np.ndarray, q: int, supp_tol: float = 1e-10):
    """Exact float64 L02(q) ratio on strict positive support S = {i : p_i > supp_tol}."""
    p = np.maximum(np.asarray(p, dtype=np.float64), 0.0)
    if p.sum() <= 0:
        return 1e9, 1e9, -1
    p = p / p.sum()
    supp = np.where(p > supp_tol)[0]
    if len(supp) < 2:
        return 1e9, 1e9, -1
    Asub = A[np.ix_(supp, supp)]
    psub = p[supp]
    psub = psub / psub.sum()
    diff, r, bi = eval_l02_full(Asub, psub, q, use_n2=False)
    return diff, r, int(supp[bi]) if bi >= 0 else -1


def exact_verify_l02_violation(A: np.ndarray, p_float: np.ndarray, q: int, denom: int = 10**6):
    """Exact Fraction check on support S = {i : p_i >= tau} across thresholds tau (catches subgraph violations!).
    Returns (is_viol, max_r_frac, supp_size, ints_list)."""
    if not is_qfree(A, q):
        return False, Fraction(999, 1), 0, []
    p_base = np.maximum(np.asarray(p_float, dtype=np.float64), 0.0)
    if p_base.sum() <= 0:
        return False, Fraction(999, 1), 0, []
    p_base = p_base / p_base.sum()
    G = gap_matrix(A)
    best_overall = (False, Fraction(999, 1), 0, [])
    for tau in (0.0, 1e-5, 1e-4, 1e-3, 5e-3):
        p_f = np.where(p_base >= tau, p_base, 0.0)
        if p_f.sum() <= 0:
            continue
        p_f = p_f / p_f.sum()
        ints = [int(round(v * denom)) for v in p_f]
        supp = [i for i, v in enumerate(ints) if v > 0]
        if len(supp) < 2:
            continue
        S_sum = sum(ints)
        pQ = [Fraction(v, S_sum) for v in ints]
        max_r = Fraction(-1, 1)
        zero_d = False
        for i in supp:
            di = sum(pQ[j] for j in supp if A[i, j] == 1)
            li = sum(pQ[j] for j in supp if A[j, i] == 1)
            gi = sum(pQ[j] for j in supp if G[i, j] == 1)
            if di == 0:
                zero_d = True
                break
            num = li * (gi ** (q - 2))
            den = ((q - 2) ** (q - 2)) * (di ** (q - 1))
            ri = num / den
            if ri > max_r:
                max_r = ri
        if zero_d:
            continue
        if max_r < best_overall[1]:
            best_overall = (max_r < 1, max_r, len(supp), ints)
        if max_r < 1:
            return True, max_r, len(supp), ints
    return best_overall


def lp_game_value(M: np.ndarray):
    """Exact max_{x in Delta} min_i (M x)_i via HiGHS."""
    n = M.shape[0]
    # Maximize v s.t. -M x + v 1 <= 0, sum x = 1, x >= 0, v free
    c = np.zeros(n + 1, dtype=np.float64)
    c[-1] = -1.0
    A_ub = np.hstack([-M.astype(np.float64), np.ones((n, 1), dtype=np.float64)])
    b_ub = np.zeros(n, dtype=np.float64)
    A_eq = np.zeros((1, n + 1), dtype=np.float64)
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0], dtype=np.float64)
    bounds = [(0.0, None)] * n + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return float("nan"), None
    return float(res.x[-1]), res.x[:n]


def exact_verify_lp_pos(M: np.ndarray, x_float: np.ndarray, denom: int = 10**6):
    """Check if rational rounding of x_float gives M x > 0 strictly."""
    n = M.shape[0]
    x_f = np.maximum(x_float, 0.0)
    if x_f.sum() <= 0:
        return False, Fraction(-1, 1)
    x_f = x_f / x_f.sum()
    ints = [int(round(v * denom)) for v in x_f]
    S = sum(ints)
    if S <= 0:
        return False, Fraction(-1, 1)
    xQ = [Fraction(v, S) for v in ints]
    min_row = None
    for i in range(n):
        val = sum(int(M[i, j]) * xQ[j] for j in range(n) if M[i, j] != 0)
        if min_row is None or val < min_row:
            min_row = val
    return (min_row > 0), min_row


def l16_matrices(A: np.ndarray):
    N2 = n2_matrix(A)
    N2_sym = np.maximum(N2, N2.T).astype(np.int8)
    M_sym1 = (2 * A - A.T - N2_sym).astype(np.int8)
    M_rev1 = (2 * A - A.T - N2.T).astype(np.int8)
    return M_sym1, M_rev1


# ============================================================================
# 2. GPU-Batched Support-Homogeneous Phi_L02^(q) Optimizer (PyTorch CUDA)
# ============================================================================

@torch.no_grad()
def gpu_optimize_phi_l02_single(
    A: np.ndarray,
    q: int,
    n_starts: int = 2048,
    n_steps: int = 450,
    seed_vecs=None,
    use_n2: bool = False,
):
    """
    100% Spoof-Proof GPU optimizer over ALL n vertices (zero single-vertex collapse, zero sink-leakage):
        J(p) = max_{i in V} (GM_i(p) + eps1) / (d_i(p) + eps2),   eps1/eps2 = 100 >> 1.
    Any single-vertex or sink collapse drives d_i -> 0 => J -> 100 >> 1 (violently repelled!).
    Any true full-support violation gives J(p) < 1 and exact max_i r_i < 1 across ALL n vertices!
    """
    n = A.shape[0]
    G = n2_matrix(A) if use_n2 else gap_matrix(A)
    At = torch.tensor(A.astype(np.float32), device=DEVICE)
    ATt = At.T.contiguous()
    Gt = torch.tensor(G.T.astype(np.float32), device=DEVICE)

    B = n_starts
    logits = torch.randn((B, n), device=DEVICE, dtype=torch.float32) * 1.2
    b1 = B // 3
    logits[:b1] = torch.randn((b1, n), device=DEVICE) * 0.2
    b2 = (2 * B) // 3
    logits[b1:b2] = torch.randn((b2 - b1, n), device=DEVICE) * 2.5

    if seed_vecs:
        idx = 0
        for sv in seed_vecs:
            if idx >= B // 8:
                break
            sv_c = np.maximum(np.asarray(sv, dtype=np.float32), 1e-7)
            sv_c = sv_c / sv_c.sum()
            base_l = torch.tensor(np.log(sv_c), device=DEVICE, dtype=torch.float32)
            logits[idx] = base_l
            idx += 1
            for noise in (0.05, 0.25, 0.8):
                if idx < B // 8:
                    logits[idx] = base_l + torch.randn(n, device=DEVICE) * noise
                    idx += 1

    qm1 = float(q - 1)
    qm2 = float(q - 2)
    inv_qm1 = 1.0 / qm1
    frac_g = qm2 / qm1
    eps_gm = 1e-12
    eps1 = 1e-6
    eps2 = 1e-8  # ratio 100.0 repels d_i -> 0

    best_r = 1e9
    best_p = np.ones(n, dtype=np.float64) / n

    logits.requires_grad_(True)
    opt = torch.optim.Adam([logits], lr=0.08)

    with torch.enable_grad():
        for step in range(n_steps):
            opt.zero_grad()
            p = torch.softmax(logits, dim=-1)  # (B, n)
            d = p @ ATt
            l = p @ At
            g = p @ Gt

            gm = ((l + eps_gm) ** inv_qm1) * (((g + eps_gm) / qm2) ** frac_g)
            # Smooth log-ratio objective over ALL n vertices (never masks small p_i!)
            log_ratio = torch.log((gm + eps1) / (d + eps2))
            beta = 12.0 + 180.0 * (step / max(1, n_steps - 1))
            soft_max = torch.logsumexp(beta * log_ratio, dim=-1) / beta
            loss = soft_max.sum()
            loss.backward()
            opt.step()

            if step % 25 == 0 or step == n_steps - 1:
                with torch.no_grad():
                    # Exact unmasked ratio over ALL n vertices
                    r_all = torch.where(
                        d > 1e-11,
                        (l * (g ** (q - 2))) / (((q - 2) ** (q - 2)) * (d ** (q - 1) + 1e-24)),
                        torch.full_like(d, 1e9),
                    )
                    max_r_b = r_all.amax(dim=-1)
                    mr, mr_idx = max_r_b.min(dim=0)
                    mrf = float(mr.item())
                    if mrf < best_r:
                        best_r = mrf
                        best_p = p[mr_idx].detach().cpu().numpy().astype(np.float64)

    # Exact float64 evaluation over ALL n vertices (nudge any tiny zero p_i by 1e-9 if needed)
    if np.min(best_p) <= 1e-12:
        p_nudge = (1.0 - 1e-7) * best_p + 1e-7 / n
        diff_n, r_n, _ = eval_l02_full(A, p_nudge, q, use_n2=use_n2)
        diff_0, r_0, _ = eval_l02_full(A, best_p, q, use_n2=use_n2)
        if r_n < r_0:
            return diff_n, r_n, p_nudge
        return diff_0, r_0, best_p
    diff_f, r_f, _ = eval_l02_full(A, best_p, q, use_n2=use_n2)
    return diff_f, r_f, best_p


@torch.no_grad()
def gpu_optimize_phi_l02_batch(A_list, q: int, starts_per_graph: int = 32, n_steps: int = 220):
    """100% Spoof-Proof batched GPU optimizer over ALL n vertices for K graphs simultaneously."""
    K = len(A_list)
    n = A_list[0].shape[0]
    As = np.stack([A.astype(np.float32) for A in A_list], axis=0)
    Gs = np.stack([gap_matrix(A).astype(np.float32) for A in A_list], axis=0)
    At = torch.tensor(As, device=DEVICE)
    ATt = At.transpose(1, 2).contiguous()
    Gt = torch.tensor(Gs, device=DEVICE)

    S = starts_per_graph
    logits = torch.randn((K, S, n), device=DEVICE, dtype=torch.float32) * 1.2
    s_half = S // 2
    logits[:, :s_half, :] = torch.randn((K, s_half, n), device=DEVICE) * 0.25

    qm1 = float(q - 1)
    qm2 = float(q - 2)
    inv_qm1 = 1.0 / qm1
    frac_g = qm2 / qm1
    eps_gm = 1e-12
    eps1 = 1e-6
    eps2 = 1e-8

    logits.requires_grad_(True)
    opt = torch.optim.Adam([logits], lr=0.09)

    best_r = torch.full((K,), 1e9, device=DEVICE)
    best_diff = torch.full((K,), 1e9, device=DEVICE)
    best_p = torch.full((K, n), 1.0 / n, device=DEVICE)

    with torch.enable_grad():
        for step in range(n_steps):
            opt.zero_grad()
            p = torch.softmax(logits, dim=-1)  # (K, S, n)
            d = torch.bmm(p, ATt)
            l = torch.bmm(p, At)
            g = torch.bmm(p, Gt)
            gm = ((l + eps_gm) ** inv_qm1) * (((g + eps_gm) / qm2) ** frac_g)
            log_ratio = torch.log((gm + eps1) / (d + eps2))

            beta = 12.0 + 160.0 * (step / max(1, n_steps - 1))
            soft_max = torch.logsumexp(beta * log_ratio, dim=-1) / beta
            loss = soft_max.sum()
            loss.backward()
            opt.step()

            if step == n_steps - 1 or step % 35 == 0:
                with torch.no_grad():
                    r_all = torch.where(
                        d > 1e-11,
                        (l * (g ** (q - 2))) / (((q - 2) ** (q - 2)) * (d ** (q - 1) + 1e-24)),
                        torch.full_like(d, 1e9),
                    )
                    min_r, idx_r = r_all.amax(dim=-1).min(dim=-1)
                    better = min_r < best_r
                    best_r = torch.where(better, min_r, best_r)
                    gathered_p = p[torch.arange(K, device=DEVICE), idx_r]
                    best_p = torch.where(better.unsqueeze(-1), gathered_p, best_p)
                    diff_s = (gm - d).amax(dim=-1)[torch.arange(K, device=DEVICE), idx_r]
                    best_diff = torch.where(better, diff_s, best_diff)

    return (
        best_diff.detach().cpu().numpy(),
        best_r.detach().cpu().numpy(),
        best_p.detach().cpu().numpy().astype(np.float64),
    )


# ============================================================================
# 3. Digraph Constructors (Full Monster Zoo + Carbon Families + Splices)
# ============================================================================

def circulant(n: int, steps) -> np.ndarray:
    A = np.zeros((n, n), dtype=np.int8)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def lex_substitute(H: np.ndarray, blocks) -> np.ndarray:
    m = H.shape[0]
    sizes = [B.shape[0] for B in blocks]
    offsets = np.cumsum([0] + sizes)
    N = int(offsets[-1])
    A = np.zeros((N, N), dtype=np.int8)
    for a in range(m):
        sa, ea = offsets[a], offsets[a + 1]
        A[sa:ea, sa:ea] = blocks[a]
        for b in range(m):
            if H[a, b] == 1:
                sb, eb = offsets[b], offsets[b + 1]
                A[sa:ea, sb:eb] = 1
    return A


def twisted_pairs_graph(H: np.ndarray, pair_sizes: dict) -> np.ndarray:
    """Replace disjoint arcs (u, v) in H with independent r-sets & reversed matching."""
    m = H.shape[0]
    sizes = [1] * m
    for (u, v), r in pair_sizes.items():
        sizes[u] = r
        sizes[v] = r
    offsets = np.cumsum([0] + sizes)
    N = int(offsets[-1])
    A = np.zeros((N, N), dtype=np.int8)
    twisted_set = set(pair_sizes.keys())
    for a in range(m):
        for b in range(m):
            if H[a, b] == 1:
                sa, ea = offsets[a], offsets[a + 1]
                sb, eb = offsets[b], offsets[b + 1]
                if (a, b) in twisted_set:
                    r = sizes[a]
                    for i in range(r):
                        for j in range(r):
                            if i == j:
                                A[sb + j, sa + i] = 1  # backward matching
                            else:
                                A[sa + i, sb + j] = 1  # forward off-diagonal
                else:
                    A[sa:ea, sb:eb] = 1
    return A


def build_4layer_mono(m: int, di: int, de: int) -> np.ndarray:
    """Exact Track 3 D30 L06-killer L_4(m; di, de)."""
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


def build_d21_general(k: int, h: int) -> np.ndarray:
    """Exact Astra D21(k, h) on 3h vertices (k=1,h=4 -> 12v; k=2,h=7 -> 21v D30 killer)."""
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


def build_d21_12v() -> np.ndarray:
    return build_d21_general(1, 4)


def build_144v_prime_nodom() -> np.ndarray:
    """Exact Track 3 144v prime + domination-free + SatD=1 L06 killer."""
    A0 = build_4layer_mono(12, 8, 5)
    m, r = 12, 3
    A = np.kron(A0, np.ones((r, r), dtype=np.int8))
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for k in range(r):
                A[(a * m + i) * r + k, (b * m + i) * r + k] = 0
    return A


def twisted_pairs_t_graph(H: np.ndarray, pair_specs: dict) -> np.ndarray:
    """General circulant t-regular reversed matching on disjoint arcs (u, v) in H (size r, reverse t shifts)."""
    m = H.shape[0]
    sizes = [1] * m
    for (u, v), (r, t) in pair_specs.items():
        sizes[u] = r
        sizes[v] = r
    offsets = np.cumsum([0] + sizes)
    N = int(offsets[-1])
    A = np.zeros((N, N), dtype=np.int8)
    for a in range(m):
        for b in range(m):
            if H[a, b] == 1:
                sa, ea = offsets[a], offsets[a + 1]
                sb, eb = offsets[b], offsets[b + 1]
                if (a, b) in pair_specs:
                    r, t = pair_specs[(a, b)]
                    for i in range(r):
                        for j in range(r):
                            if (j - i) % r < t:
                                A[sb + j, sa + i] = 1  # backward t-regular matching
                            else:
                                A[sa + i, sb + j] = 1  # forward remaining
                else:
                    A[sa:ea, sb:eb] = 1
    return A


def build_d21_60v() -> np.ndarray:
    """Exact Astra unweighted 60v additive-table L06 killer."""
    m = 15
    grid = [
        "222222111",
        "222211110",
        "221111100",
        "211110000",
        "111000000",
    ]
    A = np.zeros((4 * m, 4 * m), dtype=np.int8)
    for a in range(4):
        b = (a + 1) % 4
        for i in range(m):
            for j in range(i + 1, m):
                A[a * m + i, a * m + j] = 1
            for j in range(m):
                A[a * m + i, b * m + j] = 1
        for row_idx, row in enumerate(grid):
            tgt = m - 1 - row_idx
            for col_idx, ch in enumerate(row):
                d = int(ch)
                if d >= 1:
                    A[a * m + col_idx, b * m + tgt] = 0
                if d == 2:
                    A[a * m + col_idx, a * m + tgt] = 0
    return A


def build_end13() -> np.ndarray:
    masks = (2058, 276, 552, 5200, 160, 321, 4738, 1029, 6792, 5137, 2082, 84, 1168)
    A = np.zeros((13, 13), dtype=np.int8)
    for i, mk in enumerate(masks):
        for j in range(13):
            if (mk >> j) & 1:
                A[i, j] = 1
    return A


def build_astra_23v_base() -> np.ndarray:
    """Exact 23-vertex base of Astra v7's 1,587v L05 killer."""
    out_lists = [
        [1, 2, 3, 4], [2, 5, 6, 7], [3, 5, 6, 7], [4, 5, 6, 7], [1, 5, 6, 7],
        [13, 14, 20, 21], [10, 12, 21, 22], [10, 12, 13, 15], [16, 18, 19, 20],
        [2, 14, 15, 19], [0, 8, 11, 17], [3, 8, 17, 19], [8, 14, 18, 22],
        [10, 12, 18, 21], [8, 11, 16, 20], [0, 10, 16, 19], [2, 4, 17, 21],
        [1, 9, 12, 20], [4, 9, 16, 22], [0, 1, 3, 13], [0, 13, 15, 18],
        [9, 11, 17, 22], [9, 11, 14, 15],
    ]
    A = np.zeros((23, 23), dtype=np.int8)
    for i, outs in enumerate(out_lists):
        for j in outs:
            A[i, j] = 1
    return A


def build_carbon_Dm(q: int, m: int) -> np.ndarray:
    """Carbon Eq. (2.4): C_{q+1}[H_m, H_m, K_1^{q-1}] - (u_0 -> v_0), H_m = C_{qm+1}^{1..m}."""
    M = q * m + 1
    Hm = circulant(M, range(1, m + 1))
    K1 = np.zeros((1, 1), dtype=np.int8)
    Cqp1 = circulant(q + 1, [1])
    blocks = [Hm, Hm] + [K1] * (q - 1)
    A = lex_substitute(Cqp1, blocks)
    # Delete single cross-arc (u_0 -> v_0) = (0 -> M)
    A[0, M] = 0
    return A


def random_maximal_qfree(n: int, q: int, rng: random.Random) -> np.ndarray:
    """Greedy random maximal (arc-saturated) QFree q oriented graph."""
    A = np.zeros((n, n), dtype=np.int8)
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(pairs)
    # Track reachability incrementally for speed at q=3,4
    for u, v in pairs:
        if A[u, v] or A[v, u]:
            continue
        if q == 3:
            # Adding u->v creates C3 iff exists w with v->w->u
            if np.any(A[v] & A[:, u]):
                continue
            A[u, v] = 1
        else:
            A[u, v] = 1
            if not is_qfree(A, q):
                A[u, v] = 0
    return A


def saturate_c3free(A: np.ndarray, rng: random.Random) -> np.ndarray:
    A = A.copy()
    n = A.shape[0]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0 and A[j, i] == 0]
    rng.shuffle(pairs)
    for u, v in pairs:
        if A[u, v] or A[v, u]:
            continue
        if not np.any(A[v] & A[:, u]):
            A[u, v] = 1
    return A


# ============================================================================
# STAGE 1: Spoof-Proof Monster Zoo + Pi_q Columns + Carbon D_m + L16
# ============================================================================

def run_stage1():
    log("=== STAGE 1: Monster Zoo + Pi_q Columns + Carbon D_m (m=1..8) + L16 ===")
    C4 = circulant(4, [1])
    C7 = circulant(7, [1, 2])
    C8_13 = circulant(8, [1, 3])
    C10 = circulant(10, [1, 2, 3])
    K1 = np.zeros((1, 1), dtype=np.int8)

    monsters = [
        ("D21_12v_sanity", 3, build_d21_12v()),
        ("C7_sep3_15v", 3, twisted_pairs_graph(C7, {(0, 1): 3, (3, 4): 3})),
        ("C7_r5_15v", 3, twisted_pairs_graph(C7, {(2, 3): 5})),
        ("C7_2xC8_21v", 3, lex_substitute(C7, [K1, K1, C8_13, C8_13, K1, K1, K1])),
        ("End13_13v", 3, build_end13()),
        ("4blk_sat24", 3, lex_substitute(C4, [circulant(4, [1]), C8_13, C8_13, circulant(4, [1])])),
        ("L04_29v", 3, twisted_pairs_graph(C7, {(2, 3): 12})),
        ("L04_35v", 3, twisted_pairs_graph(C7, {(0, 1): 8, (2, 3): 8})),
        ("C10_5pair_28v", 3, twisted_pairs_graph(C10, {(0, 1): 2, (2, 3): 4, (4, 5): 4, (6, 7): 2, (8, 9): 2})),
        ("C10_5pair_56v", 3, twisted_pairs_graph(C10, {(0, 1): 4, (2, 3): 8, (4, 5): 8, (6, 7): 4, (8, 9): 4})),
        ("D21_21v_D30", 3, build_d21_general(2, 7)),
        ("L4_m5_20v_D30", 3, build_4layer_mono(5, 2, 2)),
        ("L4_m12_48v_D30", 3, build_4layer_mono(12, 8, 5)),
        ("L4_m20_80v_D30", 3, build_4layer_mono(20, 13, 9)),
        ("D21_60v_D30", 3, build_d21_60v()),
        ("PrimeNoDom_144v", 3, build_144v_prime_nodom()),
        ("Astra_23v_base", 3, build_astra_23v_base()),
    ]
    # Add Carbon Eq. (2.4) D_m for q=3 (m=1..8), q=4 (m=1..5), q=5 (m=1..4)
    for m in range(1, 9):
        monsters.append((f"Carbon_D_q3_m{m}", 3, build_carbon_Dm(3, m)))
    for m in range(1, 6):
        monsters.append((f"Carbon_D_q4_m{m}", 4, build_carbon_Dm(4, m)))
    for m in range(1, 5):
        monsters.append((f"Carbon_D_q5_m{m}", 5, build_carbon_Dm(5, m)))

    # POSITIVE CONTROLS (BOTH MUST PASS!):
    # 1) D21_12v strict-s: exact [13,12,6]*4 gives 1364/1369 = 0.996348; GPU optimizer MUST find < 1 blind!
    A12 = build_d21_12v()
    p_d21 = np.array([13, 12, 6] * 4, dtype=np.float64)
    p_d21 /= p_d21.sum()
    _, r_s_exact, _ = eval_l02_full(A12, p_d21, 3, use_n2=True)
    _, r_g_exact, _ = eval_l02_full(A12, p_d21, 3, use_n2=False)
    _, r_s_gpu, _ = gpu_optimize_phi_l02_single(A12, 3, n_starts=1024, n_steps=450, use_n2=True)
    log(f"POSITIVE CONTROL 1 (D21_12v strict-s): exact={r_s_exact:.6f} (1364/1369), GPU-blind={r_s_gpu:.6f} (<1 PASS={r_s_gpu < 1.0}) | full-g={r_g_exact:.6f}")
    assert r_s_gpu < 1.0, "POSITIVE CONTROL 1 FAILED!"
    # 2) L06 = 2A - A^T - N2 on L4_m5_20v_D30 (m=5,di=2,de=2) MUST give v(M1) = 2/245 = +0.008163 > 0!
    A20 = build_4layer_mono(5, 2, 2)
    M1_20 = (2 * A20 - A20.T - n2_matrix(A20)).astype(np.int8)
    v_l06_20, _ = lp_game_value(M1_20)
    log(f"POSITIVE CONTROL 2 (L06 = 2A-A^T-N2 on L4_m5_20v_D30): v(M1)={v_l06_20:+.6f} (2/245=+0.008163, >0 PASS={v_l06_20 > 0.005})")
    assert v_l06_20 > 0.005, "POSITIVE CONTROL 2 FAILED!"

    results = []
    violations = []
    for name, q, A in monsters:
        n = A.shape[0]
        assert is_qfree(A, q), f"{name} failed QFree {q}!"
        ok_eq, delta, p_eq, x_eq, Pi = solve_equalizer(A, q)
        seeds = []
        min_N = None
        min_pi_col_r = None
        if ok_eq:
            seeds.extend([p_eq, x_eq])
        if Pi is not None:
            if delta < 0:
                Nmat = -Pi / delta  # (J - B)^{-1} = Pi / |delta|
                min_N = float(Nmat.min())
            # Test ALL n normalized Pi_q column rays mu^(k) (and clipped positive parts)
            min_col_r = 1e9
            for k in range(n):
                col = Pi[:, k]
                col_pos = np.maximum(col, 0.0)
                if col_pos.sum() > 1e-12:
                    mu = col_pos / col_pos.sum()
                    if k < 8:
                        seeds.append(mu)
                    _, rk, _ = eval_l02_vec(A, mu, q, supp_tol=1e-9)
                    if rk < min_col_r:
                        min_col_r = rk
                    if rk < 1.0 - 1e-7:
                        is_v, rQ, ssz, p_ints = exact_verify_l02_violation(A, mu, q)
                        if is_v:
                            violations.append({"stage": 1, "kind": "L02_pi_col", "name": name, "q": q, "k": k, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": A.tolist()})
            min_pi_col_r = min_col_r

        n_starts = 1024 if n <= 60 else 512
        n_steps = 400 if n <= 60 else 300
        phi_val, best_r, best_p = gpu_optimize_phi_l02_single(A, q, n_starts=n_starts, n_steps=n_steps, seed_vecs=seeds)
        if best_r < 1.0 - 1e-6 or phi_val < -1e-6:
            is_v, rQ, ssz, p_ints = exact_verify_l02_violation(A, best_p, q)
            if is_v:
                violations.append({"stage": 1, "kind": "L02_full", "name": name, "q": q, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": A.tolist()})
                log(f"!!! EXACT L02 VIOLATION on {name} (q={q}): rQ={rQ} (supp={ssz}) !!!")

        # Also test iterative bottleneck-peeling induced subgraphs D[S] (Carbon boundary-face check!)
        peel_min_r = best_r
        cur_idx = list(range(n))
        cur_p = best_p
        for peel_step in range(min(5, max(0, n - 5))):
            Asub = A[np.ix_(cur_idx, cur_idx)]
            _, r_sub, worst_local = eval_l02_full(Asub, cur_p, q)
            if worst_local < 0 or len(cur_idx) <= 4:
                break
            cur_idx.pop(worst_local)
            Asub2 = A[np.ix_(cur_idx, cur_idx)]
            # Only optimize if no sink (min outdeg >= 1)
            if np.any(Asub2.sum(axis=1) == 0):
                break
            _, r_peel, p_peel = gpu_optimize_phi_l02_single(Asub2, q, n_starts=256, n_steps=200)
            cur_p = p_peel
            if r_peel < peel_min_r:
                peel_min_r = r_peel
            if r_peel < 1.0 - 1e-6:
                is_v, rQ, ssz, p_ints = exact_verify_l02_violation(Asub2, p_peel, q)
                if is_v:
                    violations.append({"stage": 1, "kind": "L02_peel", "name": name, "q": q, "peel": peel_step + 1, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": Asub2.tolist()})
                    log(f"!!! EXACT L02 SUBGRAPH VIOLATION on {name} peel={peel_step+1}: rQ={rQ} (supp={ssz}) !!!")

        # L16 check for q=3 (including 144v!)
        v_sym1 = None
        v_rev1 = None
        if q == 3 and n <= 160:
            Msym, Mrev = l16_matrices(A)
            v_sym1, x_sym = lp_game_value(Msym)
            v_rev1, x_rev = lp_game_value(Mrev)
            if v_sym1 > 1e-7:
                ok_v, mr = exact_verify_lp_pos(Msym, x_sym)
                if ok_v:
                    violations.append({"stage": 1, "kind": "L16_sym", "name": name, "v": str(mr), "x": x_sym.tolist(), "A": A.tolist()})
                    log(f"!!! EXACT L16_sym VIOLATION on {name}: v={mr} !!!")
            if v_rev1 > 1e-7:
                ok_v, mr = exact_verify_lp_pos(Mrev, x_rev)
                if ok_v:
                    violations.append({"stage": 1, "kind": "L16_rev", "name": name, "v": str(mr), "x": x_rev.tolist(), "A": A.tolist()})
                    log(f"!!! EXACT L16_rev VIOLATION on {name}: v={mr} !!!")

        rec = {
            "name": name, "q": q, "n": n, "ok_eq": ok_eq, "delta": round(delta, 7),
            "min_N": None if min_N is None else round(min_N, 6),
            "max_diff": round(phi_val, 7), "best_r": round(best_r, 6),
            "peel_min_r": round(peel_min_r, 6),
            "min_pi_col_r": None if min_pi_col_r is None else round(min_pi_col_r, 6),
            "v_sym1": None if v_sym1 is None else round(v_sym1, 6),
            "v_rev1": None if v_rev1 is None else round(v_rev1, 6),
        }
        results.append(rec)
        log(f"  {name:18s} q={q} n={n:3d} | delta={delta:+.6f} minN={str(rec['min_N']):>9s} | r={best_r:.6f} peel={peel_min_r:.6f} piCol={str(rec['min_pi_col_r']):>8s} | L16=({rec['v_sym1']},{rec['v_rev1']})")

    return results, violations


# ============================================================================
# STAGE 2: Carbon's Large-n (n=48..240) Discrete-Skew Equalizer Splice Attack
# ============================================================================

def build_even_period_splice(outer_type: str, block_ks, splice_mode: str, rng: random.Random) -> np.ndarray:
    """
    Build large-n prime-spliced even-period QFree 3 digraphs trying to minimize |delta|
    while keeping Delta_i = l_i - d_i != 0 on every vertex (Carbon Eq. 1.4-1.5 attack!).
    """
    if outer_type == "C4":
        H = circulant(4, [1])
    elif outer_type == "C8_12":
        H = circulant(8, [1, 2])
    elif outer_type == "C10_123":
        H = circulant(10, [1, 2, 3])
    elif outer_type == "C12_123":
        H = circulant(12, [1, 2, 3])
    elif outer_type == "C14_1234":
        H = circulant(14, [1, 2, 3, 4])
    elif outer_type == "C16_12345":
        H = circulant(16, [1, 2, 3, 4, 5])
    else:
        H = circulant(7, [1, 2])

    m = H.shape[0]
    blocks = []
    for idx in range(m):
        k, kind = block_ks[idx % len(block_ks)]
        if kind == "tight":
            blocks.append(circulant(3 * k + 1, range(1, k + 1)))
        elif kind == "sub1":
            # 3k+2 regular C3-free circulant (steps 1..k-1, k+1)
            steps = list(range(1, k)) + [k + 1] if k >= 2 else [1]
            blocks.append(circulant(3 * k + 2, steps))
        elif kind == "ind":
            blocks.append(np.zeros((k, k), dtype=np.int8))
        else:
            blocks.append(circulant(3 * k + 1, range(1, k + 1)))

    A = lex_substitute(H, blocks)
    sizes = [B.shape[0] for B in blocks]
    offsets = np.cumsum([0] + sizes)

    if splice_mode == "drop_few_cross":
        # Drop 1..3 cross-arcs between alternating adjacent blocks
        for b in range(0, m, 2):
            bn = (b + 1) % m
            if H[b, bn] == 1:
                u = offsets[b]
                v = offsets[bn]
                A[u, v] = 0
                if sizes[b] >= 4 and sizes[bn] >= 4:
                    A[u + 1, v + 1] = 0
    elif splice_mode == "rev_matching":
        # Reverse a partial matching of size 1..min(r) on alternating joins (preserving C3-free!)
        for b in range(0, m, 2):
            bn = (b + 1) % m
            if H[b, bn] == 1:
                # Check if reversing (u->v) to (v->u) creates C3: need no w with u->w->v
                # Only reverse if no 2-path u->w->v exists (e.g. on C4/C8_12/etc. check directly)
                r = min(sizes[b], sizes[bn], 3)
                for t in range(r):
                    u = offsets[b] + t
                    v = offsets[bn] + t
                    A[u, v] = 0
                    if not np.any(A[u] & A[:, v]):
                        A[v, u] = 1
    elif splice_mode == "asymmetric_drop":
        # Drop s_b arcs from block b -> b+1 proportionally to create asymmetric skew
        for b in range(m):
            bn = (b + 1) % m
            if H[b, bn] == 1 and (b % 2 == 0):
                n_drop = max(1, min(sizes[b] * sizes[bn] // 8, 8))
                for _ in range(n_drop):
                    u = rng.randrange(offsets[b], offsets[b + 1])
                    v = rng.randrange(offsets[bn], offsets[bn + 1])
                    A[u, v] = 0
    elif splice_mode == "exact_tight_asym_drop":
        # All tight blocks of unequal sizes, drop exactly 1 arc on odd joins + 2 on even joins
        for b in range(m):
            bn = (b + 1) % m
            if H[b, bn] == 1:
                if b % 2 == 0:
                    A[offsets[b], offsets[bn]] = 0
                elif sizes[b] >= 2 and sizes[bn] >= 2:
                    A[offsets[b], offsets[bn]] = 0
                    A[offsets[b] + 1, offsets[bn] + 1] = 0

    return A


def run_stage2():
    log("=== STAGE 2: Carbon Eq. (1.4)-(1.5) Large-n (n=30..240) STRICT INTERIOR-EQUALIZER Discrete-Skew Attack ===")
    rng = random.Random(SEED + 202)
    C4 = circulant(4, [1])
    C7 = circulant(7, [1, 2])
    C10 = circulant(10, [1, 2, 3])
    C13 = circulant(13, [1, 2, 3, 4])
    C16 = circulant(16, [1, 2, 3, 4, 5])
    C19 = circulant(19, [1, 2, 3, 4, 5, 6])
    C22 = circulant(22, [1, 2, 3, 4, 5, 6, 7])
    K1 = np.zeros((1, 1), dtype=np.int8)

    # 1. Saturated prime twisted-pair & unequal-circulant-block families with GUARANTEED interior equalizers (p>0, x>0)!
    candidates = []
    # (a) Circulant t-regular reversed-matching families on C4, C7, C10, C13, C16, C19, C22 (n=30..220!)
    for label, H, specs in [
        ("C4_t1_r15_32v", C4, {(0, 1): (15, 1)}),
        ("C4_t2_r25_52v", C4, {(0, 1): (25, 2)}),
        ("C4_2pair_r15_60v", C4, {(0, 1): (15, 1), (2, 3): (15, 2)}),
        ("C4_2pair_r30_120v", C4, {(0, 1): (30, 1), (2, 3): (30, 3)}),
        ("C4_2pair_r50_200v", C4, {(0, 1): (50, 1), (2, 3): (50, 4)}),
        ("C7_r20_t1_45v", C7, {(0, 1): (20, 1)}),
        ("C7_2pair_r15_63v", C7, {(0, 1): (15, 1), (3, 4): (15, 2)}),
        ("C7_3pair_r15_91v", C7, {(0, 1): (15, 1), (2, 3): (15, 2), (4, 5): (15, 3)}),
        ("C10_5pair_asym_80v", C10, {(0, 1): (6, 1), (2, 3): (10, 1), (4, 5): (10, 2), (6, 7): (8, 1), (8, 9): (6, 2)}),
        ("C10_5pair_asym_140v", C10, {(0, 1): (10, 1), (2, 3): (18, 2), (4, 5): (18, 3), (6, 7): (14, 1), (8, 9): (10, 2)}),
        ("C13_6pair_asym_121v", C13, {(0, 1): (8, 1), (2, 3): (12, 2), (4, 5): (10, 1), (6, 7): (12, 3), (8, 9): (8, 1), (10, 11): (10, 2)}),
        ("C16_8pair_asym_160v", C16, {(2*k, 2*k+1): (8 + 2*(k % 3), 1 + (k % 2)) for k in range(8)}),
        ("C19_9pair_asym_199v", C19, {(2*k, 2*k+1): (9 + 2*(k % 3), 1 + (k % 3)) for k in range(9)}),
        ("C22_11pair_asym_242v", C22, {(2*k, 2*k+1): (10 + 2*(k % 2), 1 + (k % 2)) for k in range(11)}),
    ]:
        candidates.append((label, twisted_pairs_t_graph(H, specs)))

    # (b) Saturated unequal-block lex-substitutions (tight C_{3k+1} mixed with sub1 C_{3k+2} — 100% saturated, guaranteed interior eq!)
    def blk_tight(k): return circulant(3 * k + 1, range(1, k + 1))
    def blk_sub1(k): return circulant(3 * k + 2, list(range(1, k)) + [k + 1] if k >= 2 else [1])
    for label, H, blks in [
        ("C4_lex_58v", C4, [blk_tight(4), blk_sub1(4), blk_tight(5), blk_sub1(4)]),
        ("C4_lex_106v", C4, [blk_tight(8), blk_sub1(8), blk_tight(9), blk_sub1(9)]),
        ("C4_lex_178v", C4, [blk_tight(14), blk_sub1(14), blk_tight(15), blk_sub1(15)]),
        ("C7_lex_80v", C7, [blk_tight(3), blk_sub1(3), blk_tight(4), blk_sub1(4), blk_tight(3), blk_sub1(3), blk_tight(4)]),
        ("C7_lex_142v", C7, [blk_tight(6), blk_sub1(6), blk_tight(7), blk_sub1(7), blk_tight(6), blk_sub1(6), blk_tight(7)]),
        ("C10_lex_115v", C10, [blk_tight(3) if i % 2 == 0 else blk_sub1(3) for i in range(10)]),
        ("C10_lex_175v", C10, [blk_tight(5) if i % 2 == 0 else blk_sub1(5) for i in range(10)]),
        ("C13_lex_149v", C13, [blk_tight(3) if i % 2 == 0 else blk_sub1(3) for i in range(13)]),
        ("C16_lex_184v", C16, [blk_tight(3) if i % 2 == 0 else blk_sub1(3) for i in range(16)]),
    ]:
        candidates.append((label, lex_substitute(H, blks)))

    # (c) Circulant-symmetric regular partial-join deletions on C4/C8/C10 (guaranteed interior eq, arbitrary |delta| -> 0!)
    for m_blk, drop_even, drop_odd in [(10, 1, 2), (16, 1, 3), (25, 1, 4), (40, 1, 5), (55, 2, 7)]:
        H = C4
        B_t = circulant(m_blk, range(1, max(1, (m_blk - 1) // 3) + 1))
        A = lex_substitute(H, [B_t, B_t, B_t, B_t])
        for lay, dr in [(0, drop_even), (1, drop_odd), (2, drop_even), (3, drop_odd)]:
            ln = (lay + 1) % 4
            for i in range(m_blk):
                for s in range(dr):
                    A[lay * m_blk + i, ln * m_blk + ((i + s) % m_blk)] = 0
        candidates.append((f"C4_circdrop_m{m_blk}_n{4*m_blk}", A))

    best_eq_r = 1e9
    best_phi_r = 1e9
    eq_valid_count = 0
    best_rec = None
    violations = []

    for label, A in candidates:
        n = A.shape[0]
        if not is_qfree(A, 3):
            continue
        ok_eq, delta, p_eq, x_eq, _ = solve_equalizer(A, 3)
        r_eq = None
        min_gap_eq14 = None
        t3_val = None
        if ok_eq:
            eq_valid_count += 1
            _, r_eq, _ = eval_l02_full(A, p_eq, 3)
            Af = A.astype(np.float64)
            d_v = Af @ p_eq
            l_v = Af.T @ p_eq
            Delta = l_v - d_v
            # Carbon Eq. (1.4): L02 fails on equalizer iff max_i (|delta|*l_i - Delta_i^2) < 0 (for delta < 0)
            # Equivalently min_i (Delta_i^2 - |delta|*l_i) > 0!
            min_gap_eq14 = float(np.min(Delta ** 2 - abs(delta) * l_v))
            t3_val = float(x_eq @ ((Af.T - Af) @ p_eq))
            if r_eq < best_eq_r:
                best_eq_r = r_eq
                best_rec = {
                    "label": label, "n": n, "delta": round(delta, 7),
                    "r_eq": round(r_eq, 6), "min_Eq14": round(min_gap_eq14, 8),
                    "T3": round(t3_val, 8), "min_abs_D": round(float(np.abs(Delta).min()), 6),
                }
            if r_eq < 1.0 - 1e-7:
                is_v, rQ, ssz, p_ints = exact_verify_l02_violation(A, p_eq, 3)
                if is_v:
                    violations.append({"stage": 2, "kind": "L02_eq", "label": label, "n": n, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": A.tolist()})
                    log(f"!!! STAGE 2 EXACT L02 VIOLATION (equalizer) {label} n={n}: rQ={rQ} !!!")

        seeds = [p_eq, x_eq] if ok_eq else None
        n_st = 384 if n <= 130 else 192
        n_it = 260 if n <= 130 else 180
        phi_v, r_v, p_v = gpu_optimize_phi_l02_single(A, 3, n_starts=n_st, n_steps=n_it, seed_vecs=seeds)
        if r_v < best_phi_r:
            best_phi_r = r_v
        if r_v < 1.0 - 1e-6:
            is_v, rQ, ssz, p_ints = exact_verify_l02_violation(A, p_v, 3)
            if is_v:
                violations.append({"stage": 2, "kind": "L02_gpu", "label": label, "n": n, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": A.tolist()})
                log(f"!!! STAGE 2 EXACT L02 VIOLATION (GPU) {label} n={n}: rQ={rQ} !!!")
        log(f"  {label:22s} n={n:3d} okEq={str(ok_eq):5s} d={delta:+.6f} | r_eq={str(None if r_eq is None else round(r_eq,6)):>8s} minEq14={str(None if min_gap_eq14 is None else round(min_gap_eq14,7)):>10s} | GPU_r={r_v:.6f}")

    # 2. Targeted SA starting from VALID interior-equalizer graphs minimizing equalizer max_i (l_i g_i / d_i^2)!
    sa_summary = []
    sa_seeds = [
        ("4blk_sat24", lex_substitute(C4, [circulant(4, [1]), circulant(8, [1, 3]), circulant(8, [1, 3]), circulant(4, [1])])),
        ("C7_2pair_45v", twisted_pairs_t_graph(C7, {(0, 1): (10, 1), (3, 4): (10, 2)})),
        ("C10_5pair_56v", twisted_pairs_graph(C10, {(0, 1): 4, (2, 3): 8, (4, 5): 8, (6, 7): 4, (8, 9): 4})),
        ("C4_lex_106v", lex_substitute(C4, [blk_tight(8), blk_sub1(8), blk_tight(9), blk_sub1(9)])),
    ]
    for sname, A0 in sa_seeds:
        A = A0.copy()
        n = A.shape[0]
        ok, d0, p0, x0, _ = solve_equalizer(A, 3)
        assert ok, f"SA seed {sname} must have valid interior equalizer!"
        cur_score = eval_l02_full(A, p0, 3)[1]
        best_A = A.copy()
        best_sc = cur_score
        best_d = d0
        for step in range(450):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u == v:
                continue
            old_uv, old_vu = A[u, v], A[v, u]
            if old_uv == 1:
                A[u, v] = 0
            elif old_vu == 0:
                if np.any(A[v] & A[:, u]):
                    continue
                A[u, v] = 1
            else:
                continue
            ok2, d2, p2, x2, _ = solve_equalizer(A, 3)
            if not ok2 or d2 >= 0:
                A[u, v], A[v, u] = old_uv, old_vu
                continue
            sc2 = eval_l02_full(A, p2, 3)[1]
            temp = 0.015 * ((0.02) ** (step / 450.0))
            if sc2 < cur_score or rng.random() < math.exp((cur_score - sc2) / max(temp, 1e-6)):
                cur_score = sc2
                if sc2 < best_sc:
                    best_sc = sc2
                    best_d = d2
                    best_A = A.copy()
                    if sc2 < 1.0 - 1e-7:
                        is_v, rQ, ssz, p_ints = exact_verify_l02_violation(best_A, p2, 3)
                        if is_v:
                            violations.append({"stage": 2, "kind": "L02_large_SA", "seed": sname, "n": n, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": best_A.tolist()})
                            log(f"!!! STAGE 2 SA EXACT L02 VIOLATION {sname} n={n}: rQ={rQ} !!!")
            else:
                A[u, v], A[v, u] = old_uv, old_vu
        okb, db, pb, xb, _ = solve_equalizer(best_A, 3)
        phi_b, r_b, pv_b = gpu_optimize_phi_l02_single(best_A, 3, n_starts=512, n_steps=300, seed_vecs=[pb, xb] if okb else None)
        if r_b < 1.0 - 1e-6:
            is_v, rQ, ssz, p_ints = exact_verify_l02_violation(best_A, pv_b, 3)
            if is_v:
                violations.append({"stage": 2, "kind": "L02_large_SA_gpu", "seed": sname, "n": n, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": best_A.tolist()})
                log(f"!!! STAGE 2 SA+GPU EXACT L02 VIOLATION {sname} n={n}: rQ={rQ} !!!")
        sa_rec = {"seed": sname, "n": n, "start_eq_r": round(eval_l02_full(A0, p0, 3)[1], 6), "best_eq_r": round(best_sc, 6), "delta": round(best_d, 7), "best_gpu_r": round(r_b, 6)}
        sa_summary.append(sa_rec)
        log(f"  SA {sname:15s} n={n:3d}: eq_r {sa_rec['start_eq_r']:.6f} -> {best_sc:.6f} (d={best_d:+.6f}) | GPU_r={r_b:.6f}")

    # 3. q=4 & q=5 large-n interior-equalizer twisted/lex families (n=40..130)
    q45_best = 1e9
    for q_t, outer_n, steps, bks in [
        (4, 5, [1], [2, 3, 2, 3, 2]),
        (4, 9, [1, 2], [2, 3, 2, 3, 2, 3, 2, 3, 2]),
        (5, 6, [1], [2, 3, 2, 3, 2, 3]),
        (5, 11, [1, 2], [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]),
    ]:
        H = circulant(outer_n, steps)
        blocks = []
        for idx, k in enumerate(bks):
            if idx % 2 == 0:
                blocks.append(circulant(q_t * k + 1, range(1, k + 1)))
            else:
                blocks.append(circulant(q_t * k + 2, range(1, k + 1)))
        A = lex_substitute(H, blocks)
        assert is_qfree(A, q_t)
        ok, dq, pq, xq, _ = solve_equalizer(A, q_t)
        _, r_eq_q = (None, None) if not ok else (None, eval_l02_full(A, pq, q_t)[1])
        _, rq, pvq = gpu_optimize_phi_l02_single(A, q_t, n_starts=384, n_steps=260, seed_vecs=[pq, xq] if ok else None)
        q45_best = min(q45_best, rq)
        if rq < 1.0 - 1e-6:
            is_v, rQ, ssz, p_ints = exact_verify_l02_violation(A, pvq, q_t)
            if is_v:
                violations.append({"stage": 2, "kind": f"L02_q{q_t}_lex", "n": A.shape[0], "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": A.tolist()})
        log(f"  q={q_t} lex outer={outer_n} n={A.shape[0]:3d} okEq={str(ok):5s} d={dq:+.6f} r_eq={str(None if r_eq_q is None else round(r_eq_q,6)):>8s} | GPU_r={rq:.6f}")

    log(f"Stage 2 summary: tested={len(candidates)}, ok_eq={eq_valid_count}, best_eq_r={best_eq_r:.6f}, best_gpu_r={best_phi_r:.6f}, q45_best={q45_best:.6f}, viols={len(violations)}")
    return {"tested": len(candidates), "ok_eq": eq_valid_count, "best_eq_r": best_eq_r, "best_gpu_r": best_phi_r, "best_rec": best_rec, "sa": sa_summary, "q45_best": q45_best}, violations


# ============================================================================
# STAGE 3: GPU-Massive Evolutionary Joint (Graph, Weight) Hunt on Phi_L02^(q)
# ============================================================================

def mutate_qfree(A: np.ndarray, q: int, rng: random.Random, n_edits: int = 2) -> np.ndarray:
    A = A.copy()
    n = A.shape[0]
    for _ in range(n_edits):
        u = rng.randrange(n)
        v = rng.randrange(n)
        if u == v:
            continue
        if A[u, v] == 1:
            A[u, v] = 0
        elif A[v, u] == 1:
            # Try reversing v->u to u->v
            A[v, u] = 0
            A[u, v] = 1
            if not is_qfree(A, q):
                A[u, v] = 0
                A[v, u] = 1
        else:
            A[u, v] = 1
            if not is_qfree(A, q):
                A[u, v] = 0
    return A


def run_stage3():
    log("=== STAGE 3: GPU-Massive Evolutionary Support-Homogeneous Phi_L02^(q) Hunt (q=3, 4) ===")
    rng = random.Random(SEED + 303)
    stage3_res = []
    violations = []

    jobs = [
        # (q, n, pop_size, waves, starts_per_g, steps)
        (3, 8, 64, 14, 48, 200),
        (3, 12, 64, 16, 48, 200),
        (3, 18, 64, 16, 48, 200),
        (3, 28, 48, 14, 32, 200),
        (3, 40, 32, 12, 32, 200),
        (3, 60, 24, 10, 24, 200),
        (4, 10, 48, 12, 48, 200),
        (4, 14, 48, 12, 48, 200),
        (4, 24, 32, 12, 32, 200),
        (5, 15, 32, 10, 32, 200),
        (5, 25, 24, 10, 24, 200),
    ]

    for q, n, pop_size, waves, spg, steps in jobs:
        pop = []
        # Seed diverse population: maximal QFree, circulant perturbations, layered graphs
        for i in range(pop_size):
            if i < pop_size // 3:
                pop.append(random_maximal_qfree(n, q, rng))
            elif i < (2 * pop_size) // 3:
                d = max(1, (n - 1) // q)
                A = circulant(n, range(1, d + 1))
                A = mutate_qfree(A, q, rng, n_edits=rng.randint(2, max(4, n // 2)))
                if q == 3 and rng.random() < 0.5:
                    A = saturate_c3free(A, rng)
                pop.append(A)
            else:
                # Skewed 4-layer or (q+1)-layer graph
                L = q + 1
                A = np.zeros((n, n), dtype=np.int8)
                for u in range(n):
                    lu = u % L
                    for v in range(n):
                        if u == v:
                            continue
                        lv = v % L
                        if lv == (lu + 1) % L and rng.random() < 0.75:
                            A[u, v] = 1
                        elif lv == lu and u < v and rng.random() < 0.5:
                            A[u, v] = 1
                if not is_qfree(A, q):
                    A = random_maximal_qfree(n, q, rng)
                pop.append(A)

        global_best_phi = 1e9
        global_best_r = 1e9
        global_best_A = None
        global_best_p = None

        for w in range(waves):
            phis, rs, ps = gpu_optimize_phi_l02_batch(pop, q, starts_per_graph=spg, n_steps=steps)
            order = np.argsort(rs + 5.0 * np.minimum(phis, 0.0))
            if rs[order[0]] < global_best_r:
                global_best_r = float(rs[order[0]])
                global_best_phi = float(phis[order[0]])
                global_best_A = pop[order[0]].copy()
                global_best_p = ps[order[0]].copy()
            if phis[order[0]] < global_best_phi:
                global_best_phi = float(phis[order[0]])

            # Exact check if anything drops below 1.0
            for idx in order[:4]:
                if rs[idx] < 1.0 - 1e-6 or phis[idx] < -1e-6:
                    is_v, rQ, ssz, p_ints = exact_verify_l02_violation(pop[idx], ps[idx], q)
                    if is_v:
                        violations.append({"stage": 3, "kind": "L02_evo", "q": q, "n": n, "wave": w, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": pop[idx].tolist()})
                        log(f"!!! STAGE 3 EXACT L02 VIOLATION q={q} n={n} wave={w}: rQ={rQ} supp={ssz} !!!")

            # Evolutionary replacement: keep top 25%, mutate into bottom 75%
            elites = [pop[idx] for idx in order[: max(4, pop_size // 4)]]
            new_pop = [E.copy() for E in elites]
            while len(new_pop) < pop_size:
                parent = rng.choice(elites)
                child = mutate_qfree(parent, q, rng, n_edits=rng.randint(1, max(3, n // 5)))
                if q == 3 and rng.random() < 0.35:
                    child = saturate_c3free(child, rng)
                new_pop.append(child)
            pop = new_pop

        # Final heavy polish on global_best_A
        phi_f, r_f, p_f = gpu_optimize_phi_l02_single(global_best_A, q, n_starts=1024, n_steps=400, seed_vecs=[global_best_p])
        if r_f < 1.0 - 1e-6 or phi_f < -1e-6:
            is_v, rQ, ssz, p_ints = exact_verify_l02_violation(global_best_A, p_f, q)
            if is_v:
                violations.append({"stage": 3, "kind": "L02_evo_polish", "q": q, "n": n, "rQ": str(rQ), "supp": ssz, "p_ints": p_ints, "A": global_best_A.tolist()})
                log(f"!!! STAGE 3 POLISH EXACT L02 VIOLATION q={q} n={n}: rQ={rQ} supp={ssz} !!!")

        rec = {"q": q, "n": n, "evals": pop_size * waves * spg * steps, "best_phi": round(min(global_best_phi, phi_f), 7), "best_r": round(min(global_best_r, r_f), 6)}
        stage3_res.append(rec)
        log(f"  Evo q={q} n={n:2d} ({rec['evals']/1e6:.1f}M grad-steps): best_phi={rec['best_phi']:+.6f} best_r={rec['best_r']:.6f}")

    return stage3_res, violations


# ============================================================================
# STAGE 4: Dedicated Adversarial Kill-Gate for L16 (M_sym_1 & M_rev_1)
# ============================================================================

def run_stage4():
    log("=== STAGE 4: Dedicated L16 (Symmetrized Skew-OAI M_sym_1 & Sullivan-2 M_rev_1) Kill-Gate ===")
    rng = random.Random(SEED + 404)
    violations = []
    summaries = []

    # 1. Exhaustive/structured sparse-N2 layered & multi-layer C3-free families (n=8..64)
    best_sym_struct = -1e9
    best_rev_struct = -1e9
    for L in (4, 5, 6, 7):
        for m in (3, 4, 5, 6, 8):
            n = L * m
            if n > 56:
                continue
            for trial in range(12):
                A = np.zeros((n, n), dtype=np.int8)
                # Random DAG inside each layer + sparse biased forward L -> L+1 (and optional L->L+2 for L>=5)
                p_int = rng.uniform(0.2, 0.9)
                p_ext = rng.uniform(0.15, 0.85)
                for lay in range(L):
                    ln1 = (lay + 1) % L
                    for i in range(m):
                        for j in range(i + 1, m):
                            if rng.random() < p_int:
                                A[lay * m + i, lay * m + j] = 1
                        for j in range(m):
                            if (i + j <= m + rng.randint(-2, 2)) and rng.random() < p_ext:
                                A[lay * m + i, ln1 * m + j] = 1
                if not is_qfree(A, 3):
                    continue
                Msym, Mrev = l16_matrices(A)
                vs, xs = lp_game_value(Msym)
                vr, xr = lp_game_value(Mrev)
                if vs > best_sym_struct:
                    best_sym_struct = vs
                if vr > best_rev_struct:
                    best_rev_struct = vr
                if vs > 1e-7:
                    ok, mr = exact_verify_lp_pos(Msym, xs)
                    if ok:
                        violations.append({"stage": 4, "kind": "L16_sym_layered", "n": n, "L": L, "v": str(mr), "x": xs.tolist(), "A": A.tolist()})
                        log(f"!!! EXACT L16_sym VIOLATION (layered L={L} n={n}): v={mr} !!!")
                if vr > 1e-7:
                    ok, mr = exact_verify_lp_pos(Mrev, xr)
                    if ok:
                        violations.append({"stage": 4, "kind": "L16_rev_layered", "n": n, "L": L, "v": str(mr), "x": xr.tolist(), "A": A.tolist()})
                        log(f"!!! EXACT L16_rev VIOLATION (layered L={L} n={n}): v={mr} !!!")
    log(f"  Layered sweep: best v(M_sym_1)={best_sym_struct:+.6f}, best v(M_rev_1)={best_rev_struct:+.6f}")
    summaries.append({"family": "layered_L4_L7", "best_sym": round(best_sym_struct, 6), "best_rev": round(best_rev_struct, 6)})

    # 2. Targeted SA maximizing v(M_sym_1) and v(M_rev_1) starting from D30 L06-killers AND sparse random C3-free!
    d30_seeds = [
        ("L4_20v_D30", build_4layer_mono(5, 2, 2)),
        ("D21_21v_D30", build_d21_general(2, 7)),
        ("L4_28v_D30", build_4layer_mono(7, 4, 3)),
    ]
    for target_name in ("M_sym_1", "M_rev_1"):
        for sname, A_seed in d30_seeds:
            n = A_seed.shape[0]
            best_v = -1e9
            for restart in range(4):
                A = A_seed.copy()
                if restart > 0:
                    A = mutate_qfree(A, 3, rng, n_edits=6)
                Msym, Mrev = l16_matrices(A)
                Mcur = Msym if target_name == "M_sym_1" else Mrev
                cur_v, cur_x = lp_game_value(Mcur)
                if cur_v > best_v:
                    best_v = cur_v
                for step in range(350):
                    u = rng.randrange(n)
                    v = rng.randrange(n)
                    if u == v:
                        continue
                    old_uv, old_vu = A[u, v], A[v, u]
                    if old_uv == 1:
                        A[u, v] = 0
                    elif old_vu == 0:
                        if np.any(A[v] & A[:, u]):
                            continue
                        A[u, v] = 1
                    else:
                        continue
                    Msym2, Mrev2 = l16_matrices(A)
                    M2 = Msym2 if target_name == "M_sym_1" else Mrev2
                    v2, x2 = lp_game_value(M2)
                    temp = 0.025 * ((0.02) ** (step / 350.0))
                    if v2 > cur_v or rng.random() < math.exp((v2 - cur_v) / max(temp, 1e-6)):
                        cur_v = v2
                        if v2 > best_v:
                            best_v = v2
                            if v2 > 1e-7:
                                ok, mr = exact_verify_lp_pos(M2, x2)
                                if ok:
                                    violations.append({"stage": 4, "kind": f"L16_{target_name}_D30SA", "seed": sname, "n": n, "v": str(mr), "x": x2.tolist(), "A": A.tolist()})
                                    log(f"!!! EXACT {target_name} VIOLATION (D30-SA {sname}): v={mr} !!!")
                    else:
                        A[u, v], A[v, u] = old_uv, old_vu
            summaries.append({"target": target_name, "seed": sname, "n": n, "best_v": round(best_v, 6)})
            log(f"  D30-seeded SA {target_name:7s} {sname:12s}: best v={best_v:+.6f}")

    for target_name in ("M_sym_1", "M_rev_1"):
        for n in (12, 16, 20, 28):
            best_v = -1e9
            for restart in range(6):
                # Start from sparse C3-free (missing many 2-paths to maximize G \ N2!)
                A = random_maximal_qfree(n, 3, rng)
                # Drop 30-55% of arcs randomly to create huge G \ N2
                drop_p = rng.uniform(0.25, 0.55)
                for u in range(n):
                    for v in range(n):
                        if A[u, v] == 1 and rng.random() < drop_p:
                            A[u, v] = 0
                Msym, Mrev = l16_matrices(A)
                Mcur = Msym if target_name == "M_sym_1" else Mrev
                cur_v, cur_x = lp_game_value(Mcur)
                if cur_v > best_v:
                    best_v = cur_v
                for step in range(250):
                    u = rng.randrange(n)
                    v = rng.randrange(n)
                    if u == v:
                        continue
                    old_uv, old_vu = A[u, v], A[v, u]
                    if old_uv == 1:
                        A[u, v] = 0
                    elif old_vu == 0:
                        if np.any(A[v] & A[:, u]):
                            continue
                        A[u, v] = 1
                    else:
                        continue
                    Msym2, Mrev2 = l16_matrices(A)
                    M2 = Msym2 if target_name == "M_sym_1" else Mrev2
                    v2, x2 = lp_game_value(M2)
                    temp = 0.03 * ((0.02) ** (step / 250.0))
                    if v2 > cur_v or rng.random() < math.exp((v2 - cur_v) / max(temp, 1e-6)):
                        cur_v = v2
                        if v2 > best_v:
                            best_v = v2
                            if v2 > 1e-7:
                                ok, mr = exact_verify_lp_pos(M2, x2)
                                if ok:
                                    violations.append({"stage": 4, "kind": f"L16_{target_name}_SA", "n": n, "v": str(mr), "x": x2.tolist(), "A": A.tolist()})
                                    log(f"!!! EXACT {target_name} VIOLATION (SA n={n}): v={mr} !!!")
                    else:
                        A[u, v], A[v, u] = old_uv, old_vu
            summaries.append({"target": target_name, "n": n, "best_v": round(best_v, 6)})
            log(f"  SA {target_name:7s} n={n:2d}: best v={best_v:+.6f}")

    return summaries, violations


def save_checkpoint(out: dict) -> None:
    with open(CHECKPOINT_PATH, "w") as f:
        json.dump(out, f, indent=2)


def main():
    log(f"Starting Spoof-Proof Colab Gate on device={DEVICE} (PyTorch {torch.__version__})")
    if torch.cuda.is_available():
        log(f"GPU: {torch.cuda.get_device_name(0)}")

    out = {
        "device": str(DEVICE),
        "elapsed_sec": 0.0,
        "total_exact_violations": 0,
        "violations": [],
        "stage1_monsters_and_Dm": None,
        "stage2_large_n_splices": None,
        "stage3_gpu_evo_phi_l02": None,
        "stage4_l16_gate": None,
    }

    s1, v1 = run_stage1()
    out["stage1_monsters_and_Dm"] = s1
    out["violations"].extend(v1)
    out["total_exact_violations"] = len(out["violations"])
    out["elapsed_sec"] = round(time.time() - T0, 2)
    save_checkpoint(out)

    s2, v2 = run_stage2()
    out["stage2_large_n_splices"] = s2
    out["violations"].extend(v2)
    out["total_exact_violations"] = len(out["violations"])
    out["elapsed_sec"] = round(time.time() - T0, 2)
    save_checkpoint(out)

    s3, v3 = run_stage3()
    out["stage3_gpu_evo_phi_l02"] = s3
    out["violations"].extend(v3)
    out["total_exact_violations"] = len(out["violations"])
    out["elapsed_sec"] = round(time.time() - T0, 2)
    save_checkpoint(out)

    s4, v4 = run_stage4()
    out["stage4_l16_gate"] = s4
    out["violations"].extend(v4)
    out["total_exact_violations"] = len(out["violations"])
    out["elapsed_sec"] = round(time.time() - T0, 2)
    save_checkpoint(out)

    log(f"DONE in {out['elapsed_sec']}s! Total exact violations = {out['total_exact_violations']}. Saved {CHECKPOINT_PATH}.")


if __name__ == "__main__":
    main()
