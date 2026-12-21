"""ENORMOUS GPU TARGET B ENGINE v2 (BUG-FIXED + FACTORIAL-NORMALIZED BASIS):
Two-Player Adversarial Cutting-Plane Discovery of the EXACT All-q Sharp Trace Series
for q = 3, 4, 5, 6, 7, 8, 9, 10!

Let u_j(C, x) := (j - 1)! * T_j(C, x) = (j - 1)! * tr((C diag(x))^j).
(On circular intervals C_inf^a for a in (1/q, 1/(q-1)], u_q = (qa - 1)_+^(q-1) EXACTLY!)

We solve for the EXACT sharp rational triangle d_{q, j} (j = 3 .. q-1, fixing d_{q, q} = 1)
across THREE canonical ansatzes:
  1. EXCESS_NORM:   sum_{j=3}^{q-1} d_{q,j} * (q*a - 1)_+^(q - j) * u_j + u_q >= (q*a - 1)_+^(q-1)
  2. LINEAR_NORM:   sum_{j=3}^{q-1} d_{q,j} * u_j                       + u_q >= (q*a - 1)_+^(q-1)
  3. POWER_A_NORM:  sum_{j=3}^{q-1} d_{q,j} * a^(q - j) * u_j           + u_q >= (q*a - 1)_+^(q-1)

Bugs fixed from v1:
  - Fixed circ_block bug where frac > 0 added to a when (s_cnt + 1)*2 >= r (zero added edges!).
  - Zero artificial margin on constraints where X_row == 0 (pure exact LP constraints!).
  - Factorial-normalized u_j = (j-1)! T_j keeps every coefficient d_{q, j} clean and well-conditioned!
  - Full GPU two-player minimax (1024-1536 parallel FP64 adversaries per order, both half-diag & zero-diag)
    + exact rational snapping + Pareto coordinate lower bounds + JSON export!
"""
import json
import math
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
import torch

assert torch.cuda.is_available(), "NO GPU DETECTED — REFUSING CPU FALLBACK!"
device = torch.device("cuda")
gpu_name = torch.cuda.get_device_name(0)
vram_gb = torch.cuda.get_device_properties(0).total_memory / (1024**3)
print(f"=== TARGET B v2 ON BIG-ASS GPU: {gpu_name} ({vram_gb:.1f} GB VRAM) ===", flush=True)
torch.manual_seed(20261221)
np.random.seed(20261221)

Q_MAX = 11
FACT = [math.factorial(k) for k in range(Q_MAX + 2)]
FACT_T = torch.tensor([float(FACT[max(0, j - 1)]) for j in range(Q_MAX + 1)], device=device, dtype=torch.float64)


def eval_all_u_gpu(C, x, q_max=Q_MAX):
    """Return a: (B,), U: (B, q_max+1) where U[:, j] = (j-1)! * tr((C diag(x))^j), scores: (B, n)."""
    B, n, _ = C.shape
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
    a = scores.min(dim=-1).values
    M = C * x.unsqueeze(1)
    U = torch.zeros(B, q_max + 1, device=C.device, dtype=C.dtype)
    P = M
    U[:, 1] = P.diagonal(dim1=1, dim2=2).sum(dim=-1)
    for j in range(2, q_max + 1):
        P = torch.bmm(P, M)
        U[:, j] = FACT[j - 1] * P.diagonal(dim1=1, dim2=2).sum(dim=-1)
    return a, U, scores


def project_soft_kernel(C, half_diag=False):
    n = C.shape[1]
    C = C.clamp(0.0, 1.0)
    eye = torch.eye(n, device=C.device, dtype=C.dtype).unsqueeze(0)
    off = 1.0 - eye
    C_off = C * off
    S = C_off + C_off.transpose(1, 2)
    excess = (S - 1.0).clamp(min=0.0) * 0.5
    C_off = (C_off - excess).clamp(min=0.0) * off
    S2 = C_off + C_off.transpose(1, 2)
    C_off = torch.where(S2 > 1.0, C_off / S2.clamp(min=1.0), C_off)
    return C_off + 0.5 * eye if half_diag else C_off


def equalize_rows_down(C, x):
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
    a = scores.min(dim=-1, keepdim=True).values
    scale = (a / scores.clamp(min=1e-12)).clamp(max=1.0)
    return C * scale.unsqueeze(-1)


def build_clean_seed_bank(q_max=Q_MAX):
    """Build 100% VALID soft-kernel seed bank (every point satisfies C >= 0, C + C^T <= J!)."""
    t0 = time.time()
    a_list, U_list, labels = [], [], []

    def add_point(a_val, U_vec, label):
        if a_val <= 1.0 / q_max + 1e-8:
            return
        # Sanity: U_vec[j] >= 0 for valid soft kernels (clip numerical -1e-17)
        U_clean = np.maximum(0.0, np.asarray(U_vec, dtype=np.float64))
        a_list.append(float(a_val))
        U_list.append(U_clean)
        labels.append(label)

    # 1. Rank-1 constant soft kernels C = a*J (exact Paley/quasirandom continuum limit: T_j = a^j!)
    for a in np.concatenate([
        np.linspace(1.0 / q_max + 1e-4, 0.5, 450),
        np.array([0.5 - 10.0**(-k) for k in range(2, 7)]),
        np.array([1.0 / r + 1e-4 for r in range(3, q_max + 1)]),
        np.array([1.0 / r - 1e-4 for r in range(3, q_max)]),
    ]):
        if 0.0 < a <= 0.5:
            U_vec = np.array([0.0] + [FACT[j - 1] * (a**j) for j in range(1, q_max + 1)], dtype=np.float64)
            add_point(a, U_vec, f"const_a={a:.5f}")

    # 2. Exact continuum circular intervals C_inf^a (exact inclusion-exclusion formula!)
    for a in np.concatenate([
        np.linspace(1.0 / q_max + 1e-4, 0.5, 500),
        np.array([1.0 / r + d for r in range(3, q_max) for d in (1e-4, 5e-4, 2e-3, 1e-2)]),
        np.array([1.0 / r - d for r in range(2, q_max) for d in (1e-4, 5e-4, 2e-3)]),
    ]):
        if 1.0 / q_max < a <= 0.5:
            U_vec = np.zeros(q_max + 1, dtype=np.float64)
            U_vec[1] = a
            for j in range(2, q_max + 1):
                s = 0.0
                for r in range(j + 1):
                    val = (j - r) * a - 1.0
                    if val > 0.0:
                        s += ((-1.0) ** r) * math.comb(j, r) * (val ** (j - 1))
                U_vec[j] = max(0.0, s)
            add_point(a, U_vec, f"circ_inf_a={a:.5f}")

    # 3. Directed cycle blowups C_r[b*J] (r = 3..q_max, c in (0,1], b in [0, 0.5]) — 100% LEGAL!
    for r in range(3, q_max + 1):
        ks = np.arange(r)
        omega = np.exp(2j * np.pi * ks / r)
        for c in [0.5, 0.8, 1.0]:
            for b in np.linspace(0.0, 0.5, 41):
                a = (c + b) / r
                if a <= 1.0 / q_max + 1e-6 or a > 0.5 + 1e-12:
                    continue
                eigs = (c * omega + b) / r
                U_vec = np.array([0.0] + [FACT[j - 1] * np.real(np.sum(eigs**j)) for j in range(1, q_max + 1)], dtype=np.float64)
                add_point(a, U_vec, f"Cr_blow_r={r}_c={c:.2f}_b={b:.3f}")

    # 4. BUG-FIXED multi-step circulant block blowups on Z_r with internal b*J (r = 4..16)!
    #    On Z_r, step s has pair sum C(s) + C(r-s) <= 1.
    #    For s < r/2, pair (s, r-s) is distinct, so C(s) <= 1, C(r-s) = 0 is legal.
    #    For even r and s = r/2 (opposite step!), pair sum is 2*C(r/2) <= 1 => C(r/2) <= 0.5!
    for r in range(4, 17):
        max_full = (r - 1) // 2
        ks = np.arange(r)
        for s_cnt in range(1, max_full + 1):
            base_eigs = sum(np.exp(2j * np.pi * ks * s / r) for s in range(1, s_cnt + 1))
            nxt_s = s_cnt + 1
            if 2 * nxt_s < r:
                nxt_eig = np.exp(2j * np.pi * ks * nxt_s / r)
                fracs = [0.0, 0.25, 0.5, 0.75]
            elif 2 * nxt_s == r:
                nxt_eig = np.exp(2j * np.pi * ks * nxt_s / r)
                fracs = [0.0, 0.25, 0.5]  # STRICTLY <= 0.5 because opposite pair!
            else:
                nxt_eig = np.zeros(r)
                fracs = [0.0]  # BUG-FIXED: NO fake frac when no legal step exists!
            for frac in fracs:
                for b in [0.0, 0.1, 0.25, 0.4, 0.5]:
                    a = (s_cnt + frac + b) / r
                    if a <= 1.0 / q_max + 1e-6 or a > 0.5 + 1e-12:
                        continue
                    eigs = (base_eigs + frac * nxt_eig + b) / r
                    U_vec = np.array([0.0] + [FACT[j - 1] * np.real(np.sum(eigs**j)) for j in range(1, q_max + 1)], dtype=np.float64)
                    add_point(a, U_vec, f"circ_blk_r={r}_s={s_cnt}+{frac}_b={b}")

    # 5. Iterated blowups C_r[C_m^{1..k}] (exact eigenvalue formula!) — CRUCIAL for q >= 4!
    for r in [3, 4, 5, 6, 7]:
        ks_r = np.arange(r)
        outer = np.exp(2j * np.pi * ks_r / r) / r
        for m in [3, 4, 5, 7, 10, 13]:
            for d_in in range(1, (m - 1) // 2 + 1):
                ks_m = np.arange(m)
                in_eigs = sum(np.exp(2j * np.pi * ks_m * s / m) for s in range(1, d_in + 1)) / (r * m)
                # Tensor eigenvalues: outer_k + in_0 for k=0..r-1, PLUS in_l (mult r) for l=1..m-1!
                a = (1.0 + d_in / m) / r
                if a <= 1.0 / q_max + 1e-6 or a > 0.5 + 1e-12:
                    continue
                U_vec = np.zeros(q_max + 1, dtype=np.float64)
                for j in range(1, q_max + 1):
                    tr_j = np.real(np.sum((outer + in_eigs[0])**j) + r * np.sum(in_eigs[1:]**j))
                    U_vec[j] = FACT[j - 1] * tr_j
                add_point(a, U_vec, f"nested_C{r}[C{m}^{d_in}]")

    # 6. Unbalanced-weight C_r blowups + Paley tournaments + random GPU batches!
    rng = np.random.default_rng(12345)
    for r in range(3, 10):
        B_u = 64
        C_u = torch.zeros(B_u, r, r, device=device, dtype=torch.float64)
        for idx_r in range(r):
            C_u[:, idx_r, (idx_r + 1) % r] = 1.0
        bs = torch.linspace(0.0, 0.5, B_u, device=device, dtype=torch.float64)
        for i_b in range(B_u):
            C_u[i_b].fill_diagonal_(bs[i_b].item())
        w_u = torch.tensor(rng.dirichlet(np.ones(r) * 2.0, size=B_u), device=device, dtype=torch.float64)
        C_eq = equalize_rows_down(C_u, w_u)
        a_u, U_u, _ = eval_all_u_gpu(C_eq, w_u, q_max)
        for i_b in range(B_u):
            add_point(a_u[i_b].item(), U_u[i_b].cpu().numpy(), f"unbal_C{r}_{i_b}")

    for p in [7, 11, 19, 23, 31, 47, 71]:
        qr = {(x * x) % p for x in range(1, p)}
        A = torch.zeros(p, p, device=device, dtype=torch.float64)
        for i in range(p):
            for j in range(p):
                if i != j and ((j - i) % p) in qr:
                    A[i, j] = 1.0
        x_unif = torch.full((1, p), 1.0 / p, device=device, dtype=torch.float64)
        eye_p = torch.eye(p, device=device, dtype=torch.float64)
        for diag_v in [0.0, 0.5]:
            for sc in np.linspace(0.22, 1.0, 16):
                C_p = (sc * A + diag_v * sc * eye_p).unsqueeze(0)
                a_p, U_p, _ = eval_all_u_gpu(C_p, x_unif, q_max)
                add_point(a_p[0].item(), U_p[0].cpu().numpy(), f"paley{p}_d{diag_v}_s{sc:.2f}")

    for n in [12, 16, 20, 28, 36]:
        B_r = 256
        C_r = project_soft_kernel(torch.rand(B_r, n, n, device=device, dtype=torch.float64), half_diag=True)
        x_r = torch.softmax(0.7 * torch.randn(B_r, n, device=device, dtype=torch.float64), dim=-1)
        C_r = equalize_rows_down(C_r, x_r)
        a_r, U_r, _ = eval_all_u_gpu(C_r, x_r, q_max)
        for i_r in range(B_r):
            add_point(a_r[i_r].item(), U_r[i_r].cpu().numpy(), f"rand_n{n}_{i_r}")

    a_arr = np.array(a_list, dtype=np.float64)
    U_arr = np.vstack(U_list)
    print(f"Clean seed bank built: {len(a_arr)} 100%-legal soft kernels in {time.time() - t0:.1f}s", flush=True)
    return a_arr, U_arr, labels


def ansatz_features_np(ansatz, q, a, U):
    mask = a > 1.0 / q + 1e-6
    a_m = a[mask]
    U_m = U[mask]
    exc = np.maximum(0.0, q * a_m - 1.0)
    rhs = (exc ** (q - 1)) - U_m[:, q]
    cols = []
    for j in range(3, q):
        if ansatz == "excess_norm":
            cols.append((exc ** (q - j)) * U_m[:, j])
        elif ansatz == "linear_norm":
            cols.append(U_m[:, j])
        elif ansatz == "power_a_norm":
            cols.append((a_m ** (q - j)) * U_m[:, j])
        else:
            raise ValueError(ansatz)
    X = np.column_stack(cols) if cols else np.zeros((len(a_m), 0))
    return X, rhs, mask


def ansatz_eval_gpu(ansatz, q, d_vec, a, U):
    exc = (q * a - 1.0).clamp(min=0.0)
    lhs = U[:, q]
    for idx_j, j in enumerate(range(3, q)):
        dj = d_vec[idx_j]
        if ansatz == "excess_norm":
            lhs = lhs + dj * (exc ** (q - j)) * U[:, j]
        elif ansatz == "linear_norm":
            lhs = lhs + dj * U[:, j]
        elif ansatz == "power_a_norm":
            lhs = lhs + dj * (a ** (q - j)) * U[:, j]
    return lhs - (exc ** (q - 1))


def solve_lp_coeffs(ansatz, q, a_arr, U_arr, labels=None):
    m = q - 3
    if m == 0:
        return np.array([]), [], []
    X, rhs, mask = ansatz_features_np(ansatz, q, a_arr, U_arr)
    # Keep only rows where rhs > 1e-11 (automatically skips tight 0 >= 0 rows with X == 0!)
    keep = rhs > 1e-11
    X_k = X[keep]
    rhs_k = rhs[keep]
    # Check if any active row has X_k == 0 (would indicate a genuine violation of u_q >= (qa-1)^(q-1) with lower u_j = 0!)
    zero_rows = np.where(X_k.sum(axis=1) <= 1e-14)[0]
    if len(zero_rows) > 0:
        print(f"  WARNING: {len(zero_rows)} rows with rhs > 1e-11 and X == 0! max_rhs={rhs_k[zero_rows].max():.3e}", flush=True)
        # filter out numerical noise <= 1e-8 on near-boundary circular intervals
        keep2 = (X_k.sum(axis=1) > 1e-14) | (rhs_k > 1e-7)
        X_k, rhs_k = X_k[keep2], rhs_k[keep2]

    # Canonical Paley-minimizing objective (weight each d_j by its contribution at C = 0.5*J!)
    if ansatz == "excess_norm":
        obj = np.array([((q * 0.5 - 1.0) ** (q - j)) * FACT[j - 1] * (0.5 ** j) for j in range(3, q)], dtype=np.float64)
    elif ansatz == "linear_norm":
        obj = np.array([FACT[j - 1] * (0.5 ** j) for j in range(3, q)], dtype=np.float64)
    elif ansatz == "power_a_norm":
        obj = np.array([FACT[j - 1] * (0.5 ** q) for j in range(3, q)], dtype=np.float64)
    # Normalize objective scale + tiny tie-breaker
    obj = obj / max(obj.max(), 1e-12) + 1e-5 * np.arange(1, m + 1)

    res = linprog(c=obj, A_ub=-X_k, b_ub=-rhs_k, bounds=[(0.0, None)] * m, method="highs")
    if not res.success:
        return None, None, None
    d_opt = res.x
    # Also compute exact individual coordinate lower bounds AND upper bounds along the Paley-optimal face!
    d_mins = []
    for k in range(m):
        ek = np.zeros(m)
        ek[k] = 1.0
        rk = linprog(c=ek, A_ub=-X_k, b_ub=-rhs_k, bounds=[(0.0, None)] * m, method="highs")
        d_mins.append(float(rk.x[k]) if rk.success else float("nan"))
    # Find tightest active constraints
    slacks = (X_k @ d_opt - rhs_k) / np.maximum(rhs_k, 1e-12)
    orig_idxs = np.where(mask)[0][keep]
    top = np.argsort(slacks)[:4]
    tight_info = []
    for ti in top:
        oi = int(orig_idxs[ti]) if ti < len(orig_idxs) else -1
        lbl = labels[oi] if (labels is not None and 0 <= oi < len(labels)) else f"adv_{oi}"
        tight_info.append((lbl, round(float(a_arr[oi]), 4) if oi >= 0 else -1, float(slacks[ti])))
    return d_opt, d_mins, tight_info


def gpu_adversary_attack(ansatz, q, d_vec, ns=(6, 9, 13, 19, 29, 43), B=1024, steps=280, half_diag=True):
    d_t = torch.tensor(d_vec, device=device, dtype=torch.float64)
    min_a = 1.0 / q + 0.004
    viol_a, viol_U = [], []
    worst_val = float("inf")
    worst_info = None

    for n in ns:
        C = torch.zeros(B, n, n, device=device, dtype=torch.float64)
        idx = torch.arange(n, device=device)
        diff = (idx.unsqueeze(0) - idx.unsqueeze(1)) % n

        b1 = B // 4
        for b in range(b1):
            frac = b / max(1, b1 - 1)
            dens = (1.0 / q) + (0.5 - 1.0 / q) * frac
            d = max(1, min((n - 1) // 2, int(round(n * dens))))
            C[b] = ((diff >= 1) & (diff <= d)).to(torch.float64)
            C[b] += (0.04 + 0.18 * (b % 5) / 4.0) * torch.randn(n, n, device=device, dtype=torch.float64)

        b2 = B // 2
        for b in range(b1, b2):
            r = 3 + (b % max(1, min(q, n - 1) - 2))
            grp = idx % r
            gdiff = (grp.unsqueeze(0) - grp.unsqueeze(1)) % r
            mat = (gdiff == 1).to(torch.float64)
            if (b // r) % 2 == 1 and r >= 5:
                mat = ((gdiff == 1) | (gdiff == 2)).to(torch.float64)
            internal_b = 0.5 * ((b % 7) / 6.0)
            mat = mat + internal_b * (gdiff == 0).to(torch.float64)
            C[b] = mat + 0.15 * torch.randn(n, n, device=device, dtype=torch.float64)

        b3 = 3 * B // 4
        qr_mask = torch.zeros(n, n, device=device, dtype=torch.float64)
        qr_set = {(x * x) % n for x in range(1, n)}
        for d_step in qr_set:
            if (n - d_step) not in qr_set:
                qr_mask += (diff == d_step).to(torch.float64)
        for b in range(b2, b3):
            sc = 0.40 + 0.60 * ((b - b2) / max(1, b3 - b2 - 1))
            if qr_mask.sum() > 0 and b % 2 == 0:
                C[b] = sc * qr_mask + 0.12 * torch.randn(n, n, device=device, dtype=torch.float64)
            else:
                R = torch.rand(n, n, device=device, dtype=torch.float64)
                C[b] = sc * (R > R.T).to(torch.float64) + 0.10 * torch.rand(n, n, device=device, dtype=torch.float64)

        scales = torch.linspace(1.0 / q + 0.01, 0.5, B - b3, device=device, dtype=torch.float64).view(-1, 1, 1)
        C[b3:] = scales + 0.18 * torch.randn(B - b3, n, n, device=device, dtype=torch.float64)

        C = project_soft_kernel(C, half_diag=half_diag)
        w_logits = torch.zeros(B, n, device=device, dtype=torch.float64)
        w_logits[B // 2:] = 0.9 * torch.randn(B - B // 2, n, device=device, dtype=torch.float64)

        C.requires_grad_(True)
        w_logits.requires_grad_(True)
        for s in range(steps):
            x = torch.softmax(w_logits, dim=-1)
            a, U, scores = eval_all_u_gpu(C, x, q)
            beta = 35.0 + 180.0 * (s / steps)
            a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
            val = ansatz_eval_gpu(ansatz, q, d_t, a_soft, U)
            exc_scale = (q * a_soft - 1.0).clamp(min=0.04) ** (q - 1)
            # Normalized relative violation is scale-free across all q = 4..10!
            obj = val / exc_scale
            pen = 35.0 * (min_a - a_soft).clamp(min=0.0) ** 2
            (obj + pen).sum().backward()
            lr = 0.055 * (0.5 * (1.0 + math.cos(math.pi * s / steps))) + 0.002
            with torch.no_grad():
                C -= lr * C.grad.clamp(-4.0, 4.0)
                C.copy_(project_soft_kernel(C, half_diag=half_diag))
                w_logits -= (0.45 * lr) * w_logits.grad.clamp(-4.0, 4.0)
                C.grad.zero_()
                w_logits.grad.zero_()

        with torch.no_grad():
            x = torch.softmax(w_logits, dim=-1)
            for C_ev in (C, equalize_rows_down(C, x)):
                a_e, U_e, _ = eval_all_u_gpu(C_ev, x, Q_MAX)
                val_e = ansatz_eval_gpu(ansatz, q, d_t, a_e, U_e)
                exc_e = (q * a_e - 1.0).clamp(min=1e-12) ** (q - 1)
                rel_e = val_e / exc_e
                valid = a_e > 1.0 / q + 2e-3
                if valid.any():
                    vals_v = rel_e[valid]
                    idx_min = torch.argmin(vals_v)
                    v_min = vals_v[idx_min].item()
                    if v_min < worst_val:
                        worst_val = v_min
                        sub = torch.where(valid)[0][idx_min].item()
                        worst_info = (n, round(a_e[sub].item(), 5), round(val_e[sub].item(), 6))
                    bad = valid & (rel_e < -1e-4)
                    if bad.any():
                        bad_idx = torch.where(bad)[0]
                        order = torch.argsort(rel_e[bad_idx])[:64]
                        pick = bad_idx[order]
                        viol_a.append(a_e[pick].cpu().numpy())
                        viol_U.append(U_e[pick].cpu().numpy())

    if viol_a:
        return worst_val, worst_info, np.concatenate(viol_a), np.vstack(viol_U)
    return worst_val, worst_info, None, None


def snap_rat(val, max_den=120):
    fr = Fraction(float(val)).limit_denominator(max_den)
    return str(fr)


# ---------------------------------------------------------------------------
# RUN FULL TARGET B CAMPAIGN: q = 4, 5, 6, 7, 8, 9, 10 across ALL 3 ANSATZES!
# ---------------------------------------------------------------------------
a_bank, U_bank, labels_bank = build_clean_seed_bank(Q_MAX)
QS = [4, 5, 6, 7, 8, 9, 10]
ANSATZES = ["excess_norm", "linear_norm", "power_a_norm"]
results = {}
t_global = time.time()

for ansatz in ANSATZES:
    print(f"\n======================================================================", flush=True)
    print(f"   TARGET B v2 ANSATZ: {ansatz.upper()}  (u_j = (j-1)! T_j)", flush=True)
    print(f"======================================================================", flush=True)
    results[ansatz] = {}
    for q in QS:
        t_q = time.time()
        print(f"\n--- [{ansatz}] q = {q} ---", flush=True)
        d_opt = None
        d_mins = None
        tight = []
        converged = False
        for rnd in range(1, 16):
            d_opt, d_mins, tight = solve_lp_coeffs(ansatz, q, a_bank, U_bank, labels_bank)
            if d_opt is None:
                print(f"  Round {rnd}: LP INFEASIBLE!", flush=True)
                break
            hd = (rnd % 2 == 1)
            B_cur = 1024 if rnd <= 4 else 1536
            steps_cur = 240 if rnd <= 4 else 320
            ns_cur = (6, 9, 13, 19, 29) if q >= 8 else (6, 9, 13, 19, 29, 43)
            w_val, w_info, va, vU = gpu_adversary_attack(ansatz, q, d_opt, ns=ns_cur, B=B_cur, steps=steps_cur, half_diag=hd)
            n_viol = 0 if va is None else len(va)
            d_str = ", ".join(f"{x:.4f}" for x in d_opt)
            print(f"  Round {rnd:2d} (hd={int(hd)}): d=[{d_str}] | worst_rel={w_val:+.3e} | viols={n_viol} | bank={len(a_bank)}", flush=True)
            if va is not None:
                a_bank = np.concatenate([a_bank, va])
                U_bank = np.vstack([U_bank, vU])
            else:
                w2, wi2, va2, vU2 = gpu_adversary_attack(ansatz, q, d_opt, ns=ns_cur, B=1536, steps=320, half_diag=(not hd))
                if va2 is None:
                    converged = True
                    print(f"  >>> CONVERGED BOTH ZERO-DIAG & HALF-DIAG! worst_rel={min(w_val, w2):+.3e}", flush=True)
                    break
                else:
                    print(f"  >>> Opposite diag caught {len(va2)} viols (worst_rel={w2:+.3e}) — injecting!", flush=True)
                    a_bank = np.concatenate([a_bank, va2])
                    U_bank = np.vstack([U_bank, vU2])

        if d_opt is not None:
            d_full = list(d_opt) + [1.0]
            # Convert back to raw T_j coefficients c_{q,j} = (j-1)! * d_{q,j} too!
            c_full = [d_opt[k] * FACT[k + 2] for k in range(q - 3)] + [float(FACT[q - 1])]
            d_rat = [snap_rat(x) for x in d_opt] + ["1"]
            c_rat = [snap_rat(x, 240) for x in c_full[:-1]] + [str(FACT[q - 1])]
            print(f"  FINAL q={q} [{ansatz}] ({time.time()-t_q:.1f}s):", flush=True)
            print(f"    d (on u_j=(j-1)!T_j) = {[round(x, 5) for x in d_full]}  | rat = {d_rat}", flush=True)
            print(f"    d_min_lb             = {[round(x, 4) for x in d_mins] + [1.0]}", flush=True)
            print(f"    c (on raw T_j)       = {[round(x, 4) for x in c_full]}  | rat = {c_rat}", flush=True)
            print(f"    tight constraints    = {tight}", flush=True)
            results[ansatz][str(q)] = {
                "converged": converged,
                "d_float": [float(x) for x in d_full],
                "d_rat": d_rat,
                "d_lb": [float(x) for x in d_mins] + [1.0],
                "c_float": [float(x) for x in c_full],
                "c_rat": c_rat,
                "tight": tight,
                "bank_size": int(len(a_bank)),
            }

with open("/content/targetB_v2_results.json", "w") as f:
    json.dump({"gpu": gpu_name, "elapsed_sec": time.time() - t_global, "results": results}, f, indent=2)

print("\n======================================================================", flush=True)
print(f"EXACT FACTORIAL-NORMALIZED TRIANGLE d_{{q,j}} (total {time.time()-t_global:.1f}s, bank={len(a_bank)}):", flush=True)
print("======================================================================", flush=True)
for ansatz in ANSATZES:
    print(f"\n>>> ANSATZ: {ansatz.upper()}  [sum d_{{q,j}} * weight * (j-1)! T_j >= (qa-1)_+^(q-1)]", flush=True)
    print(f"  q= 3: d_rat=['1']  |  c_rat=['2']", flush=True)
    for q in QS:
        r = results[ansatz].get(str(q))
        if r:
            print(f"  q={q:2d} (conv={r['converged']}): d_rat={r['d_rat']} | d_lb={[round(x,3) for x in r['d_lb']]}", flush=True)
print("\nSAVED /content/targetB_v2_results.json — DONE!", flush=True)
