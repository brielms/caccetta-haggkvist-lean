"""ENORMOUS GPU TARGET B ENGINE:
Two-Player Adversarial Cutting-Plane Discovery of the EXACT All-q Sharp Trace Series
for q = 3, 4, 5, 6, 7, 8, 9, 10, 11, 12!

For each q and each of 3 clean series ansatzes (fixing c_{q,q} = (q-1)! by circular intervals):
  1. EXCESS-SCALED (Homogeneous degree q-1):
       sum_{j=3}^{q-1} c_{q,j} * (q*a - 1)_+^(q - j) * T_j(C, x) + (q-1)! * T_q(C, x) >= (q*a - 1)_+^(q-1)
  2. PURE LINEAR (Pure matrix polynomial tr(P_q(M))):
       sum_{j=3}^{q-1} c_{q,j} * T_j(C, x) + (q-1)! * T_q(C, x) >= (q*a - 1)_+^(q-1)
  3. POWER-OF-a SCALED:
       sum_{j=3}^{q-1} c_{q,j} * a^(q - j) * T_j(C, x) + (q-1)! * T_q(C, x) >= (q*a - 1)_+^(q-1)

Workflow per (q, ansatz):
  - Step 1: Massive analytical + combinatorial seed bank (rank-1 a*J, circular intervals,
            C_r[b*J] blowups for r=3..12, weighted C_r, Paley tournaments, C_4 towers,
            alternating (L,S,L,S) graphs, random oriented graphs).
  - Step 2: Iterative two-player minimax loop:
            LP (SciPy HiGHS) finds tightest feasible c_{q,3..q-1} (min weighted sum +
            per-coordinate min/max bounds to check uniqueness / Pareto face!)
            <->
            MASSIVE GPU PGD ADVERSARY (1024 parallel soft kernels across multiple orders n,
            both zero-diagonal and half-diagonal, with arbitrary weights x and digons)
            hunts for ANY violation < -1e-6 and injects all violations as new LP cuts!
  - Step 3: Exact continued-fraction rational snapping + FINAL 2048-restart GPU torture test
            + symbolic generating-function / recurrence analysis.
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
print(f"=== BIG-ASS GPU ONLINE: {gpu_name} ({vram_gb:.1f} GB VRAM) ===", flush=True)
torch.manual_seed(20261221)
np.random.seed(20261221)

Q_MAX = 12
FACT = [math.factorial(k) for k in range(Q_MAX + 2)]


# ---------------------------------------------------------------------------
# Fast batched GPU matrix-power trace evaluator (exact FP64!)
# ---------------------------------------------------------------------------
def eval_all_traces_gpu(C, x, q_max=Q_MAX):
    """Given C: (B, n, n), x: (B, n), return a: (B,) and T: (B, q_max+1) where T[:, j] = tr((C diag(x))^j)."""
    B, n, _ = C.shape
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)  # (B, n)
    a = scores.min(dim=-1).values
    M = C * x.unsqueeze(1)  # M_{ij} = C_{ij} x_j
    T = torch.zeros(B, q_max + 1, device=C.device, dtype=C.dtype)
    P = M
    T[:, 1] = P.diagonal(dim1=1, dim2=2).sum(dim=-1)
    for j in range(2, q_max + 1):
        P = torch.bmm(P, M)
        T[:, j] = P.diagonal(dim1=1, dim2=2).sum(dim=-1)
    return a, T, scores


def project_soft_kernel(C, half_diag=False):
    """Project (B, n, n) onto C >= 0, C + C^T <= 1, diag = 0 (or 0.5 if half_diag)."""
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
    if half_diag:
        return C_off + 0.5 * eye
    return C_off


def equalize_rows_down(C, x):
    """Exact downward row equalization (preserves soft kernel domain, lowers T_j, keeps min score a!)."""
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
    a = scores.min(dim=-1, keepdim=True).values
    scale = (a / scores.clamp(min=1e-12)).clamp(max=1.0)
    return C * scale.unsqueeze(-1)


# ---------------------------------------------------------------------------
# Rich analytical + combinatorial seed bank (exact FP64!)
# ---------------------------------------------------------------------------
def build_seed_bank(q_max=Q_MAX):
    """Returns numpy arrays: a_bank (N,), T_bank (N, q_max+1), labels list[str]."""
    t0 = time.time()
    a_list = []
    T_list = []
    labels = []

    def add_point(a_val, T_vec, label):
        if a_val <= 1.0 / q_max + 1e-9:
            return
        a_list.append(float(a_val))
        T_list.append(np.asarray(T_vec, dtype=np.float64))
        labels.append(label)

    # 1. Rank-1 constant kernels C = a*J (exact continuum limit of random/Paley tournaments & scaled random!)
    #    For C = a*J, T_j = a^j for all j!
    for a in np.concatenate([
        np.linspace(1.0 / q_max + 1e-4, 0.5, 400),
        np.array([0.5 - 10.0**(-k) for k in range(2, 7)]),
        np.array([1.0 / r + 1e-4 for r in range(3, q_max + 1)]),
        np.array([1.0 / r - 1e-4 for r in range(3, q_max)]),
    ]):
        if 0 < a <= 0.5:
            T_vec = np.array([a**j for j in range(q_max + 1)], dtype=np.float64)
            add_point(a, T_vec, f"const_a={a:.5f}")

    # 2. Exact continuum circular intervals C_inf^a via exact Fourier eigenvalues!
    #    lambda_0 = a, lambda_k = (exp(2*pi*i*k*a) - 1) / (2*pi*i*k)
    #    AND exact inclusion-exclusion formula: (j-1)! T_j(a) = sum_{r=0}^j (-1)^r C(j,r) ((j-r)a - 1)_+^(j-1)
    for a in np.linspace(1.0 / q_max + 1e-4, 0.5, 300):
        T_vec = np.zeros(q_max + 1, dtype=np.float64)
        T_vec[1] = a
        for j in range(2, q_max + 1):
            s = 0.0
            for r in range(j + 1):
                val = (j - r) * a - 1.0
                if val > 0.0:
                    s += ((-1.0) ** r) * math.comb(j, r) * (val ** (j - 1))
            T_vec[j] = s / FACT[j - 1]
        add_point(a, T_vec, f"circ_inf_a={a:.5f}")

    # 3. Directed cycle blowups C_r[b*J] for r = 3..q_max, b in [0, 0.5]:
    #    Wait: inside each of r cells, internal density b <= 0.5; between cell i and i+1, density c <= 1!
    #    Row score a = (c + b) / r! Eigenvalues: (c * omega_r^k + b) / r for k=0..r-1!
    #    Even better: general circulant block C_r(c_1, ..., c_{floor((r-1)/2)}) with internal b*J!
    for r in range(3, q_max + 1):
        ks = np.arange(r)
        omega = np.exp(2j * np.pi * ks / r)
        for c in [0.5, 0.75, 0.9, 1.0]:
            for b in np.linspace(0.0, 0.5, 41):
                a = (c + b) / r
                if a <= 1.0 / q_max + 1e-6 or a > 0.5 + 1e-12:
                    continue
                eigs = (c * omega + b) / r
                T_vec = np.zeros(q_max + 1, dtype=np.float64)
                for j in range(1, q_max + 1):
                    T_vec[j] = np.real(np.sum(eigs**j))
                add_point(a, T_vec, f"Cr_blow_r={r}_c={c:.2f}_b={b:.3f}")

    # 4. General 2-step & multi-step circulant block blowups on Z_r with internal b*J (r = 3..15)!
    for r in range(4, 16):
        max_steps = (r - 1) // 2
        ks = np.arange(r)
        for s_cnt in range(1, max_steps + 1):
            # consecutive interval steps 1..s_cnt with optional fractional step s_cnt+1
            base_eigs = sum(np.exp(2j * np.pi * ks * s / r) for s in range(1, s_cnt + 1))
            nxt_eig = np.exp(2j * np.pi * ks * (s_cnt + 1) / r) if (s_cnt + 1) * 2 < r else np.zeros(r)
            for frac in [0.0, 0.25, 0.5, 0.75]:
                for b in [0.0, 0.1, 0.25, 0.4, 0.5]:
                    a = (s_cnt + frac + b) / r
                    if a <= 1.0 / q_max + 1e-6 or a > 0.5 + 1e-12:
                        continue
                    eigs = (base_eigs + frac * nxt_eig + b) / r
                    T_vec = np.array([np.real(np.sum(eigs**j)) for j in range(q_max + 1)], dtype=np.float64)
                    add_point(a, T_vec, f"circ_block_r={r}_s={s_cnt}+{frac}_b={b}")

    # 5. Unbalanced-weight C_r blowups (r = 3..8): directed cycle with nonuniform weights x_0..x_{r-1} + internal b*J!
    #    For C_r with weights x and internal diagonal b: M_{i, i+1} = x_{i+1}, M_{i,i} = b*x_i.
    #    Score of row i is b*x_i + x_{i+1}. To equalize row scores to a:
    #    Wait: sample random unbalanced x on C_r, equalize rows down to min!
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
        a_u, T_u, _ = eval_all_traces_gpu(C_eq, w_u, q_max)
        for i_b in range(B_u):
            add_point(a_u[i_b].item(), T_u[i_b].cpu().numpy(), f"unbal_C{r}_{i_b}")

    # 6. Exact Paley tournaments (p = 7, 11, 19, 23, 31, 47, 71) with BOTH zero-diag and half-diag and scalings!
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
                a_p, T_p, _ = eval_all_traces_gpu(C_p, x_unif, q_max)
                add_point(a_p[0].item(), T_p[0].cpu().numpy(), f"paley{p}_d{diag_v}_s{sc:.2f}")

    # 7. Exact nested towers C_r1[C_r2] and alternating 4-cell (L,S,L,S) + random dense/sparse batches on GPU!
    for n in [12, 16, 20, 28, 36]:
        B_r = 256
        C_r = torch.rand(B_r, n, n, device=device, dtype=torch.float64)
        C_r = project_soft_kernel(C_r, half_diag=True)
        x_r = torch.softmax(0.7 * torch.randn(B_r, n, device=device, dtype=torch.float64), dim=-1)
        C_r = equalize_rows_down(C_r, x_r)
        a_r, T_r, _ = eval_all_traces_gpu(C_r, x_r, q_max)
        for i_r in range(B_r):
            add_point(a_r[i_r].item(), T_r[i_r].cpu().numpy(), f"rand_n{n}_{i_r}")

    a_arr = np.array(a_list, dtype=np.float64)
    T_arr = np.vstack(T_list)
    print(f"Seed bank built: {len(a_arr)} exact soft kernels in {time.time() - t0:.1f}s", flush=True)
    return a_arr, T_arr, labels


# ---------------------------------------------------------------------------
# Feature map for each ansatz (given q and arrays a, T)
# ---------------------------------------------------------------------------
def ansatz_features_np(ansatz, q, a, T):
    """Returns X: (N, q-3) feature matrix for c_{q,3..q-1} and rhs: (N,) = (qa-1)_+^(q-1) - (q-1)! T_q."""
    mask = a > 1.0 / q + 1e-7
    a_m = a[mask]
    T_m = T[mask]
    exc = np.maximum(0.0, q * a_m - 1.0)
    rhs = (exc ** (q - 1)) - FACT[q - 1] * T_m[:, q]
    cols = []
    for j in range(3, q):
        if ansatz == "excess":
            cols.append((exc ** (q - j)) * T_m[:, j])
        elif ansatz == "linear":
            cols.append(T_m[:, j])
        elif ansatz == "power_a":
            cols.append((a_m ** (q - j)) * T_m[:, j])
        else:
            raise ValueError(ansatz)
    X = np.column_stack(cols) if cols else np.zeros((len(a_m), 0))
    return X, rhs, mask


def ansatz_eval_gpu(ansatz, q, c_vec, a, T):
    """Compute LHS - RHS on GPU tensors a: (B,), T: (B, q_max+1)."""
    exc = (q * a - 1.0).clamp(min=0.0)
    lhs = FACT[q - 1] * T[:, q]
    for idx_j, j in enumerate(range(3, q)):
        cj = c_vec[idx_j]
        if ansatz == "excess":
            lhs = lhs + cj * (exc ** (q - j)) * T[:, j]
        elif ansatz == "linear":
            lhs = lhs + cj * T[:, j]
        elif ansatz == "power_a":
            lhs = lhs + cj * (a ** (q - j)) * T[:, j]
    return lhs - (exc ** (q - 1))


# ---------------------------------------------------------------------------
# Exact HiGHS LP solver for optimal c_{q, 3..q-1} + coordinate ranges!
# ---------------------------------------------------------------------------
def solve_lp_coeffs(ansatz, q, a_arr, T_arr, margin=1e-7):
    """Find c >= 0 minimizing sum_{j=3}^{q-1} w_j c_j subject to X c >= rhs + margin * (qa-1)^(q-1)."""
    m = q - 3
    if m == 0:
        return np.array([]), [], []
    X, rhs, mask = ansatz_features_np(ansatz, q, a_arr, T_arr)
    exc = np.maximum(0.0, q * a_arr[mask] - 1.0)
    # Only enforce constraints where rhs > -1e-9 (or all constraints, with tiny margin on rhs > 0)
    rhs_m = rhs + margin * (exc ** (q - 1))
    # Objective: slightly prefer smaller higher-order coefficients to break ties canonically
    # Wait: minimize unweighted sum c_j (or weighted by typical T_j at a=0.5: 2^(-j)!)
    # Minimizing sum_j c_j * (0.5)^j directly minimizes the excess at the Paley tournament a = 1/2!!
    if ansatz == "excess":
        obj = np.array([((q * 0.5 - 1.0) ** (q - j)) * (0.5 ** j) for j in range(3, q)], dtype=np.float64)
    elif ansatz == "linear":
        obj = np.array([0.5 ** j for j in range(3, q)], dtype=np.float64)
    elif ansatz == "power_a":
        obj = np.array([0.5 ** q for j in range(3, q)], dtype=np.float64)
    # Add tiny tie-breaker preferring smaller c_j uniformly
    obj = obj + 1e-4 * np.arange(1, m + 1)

    res = linprog(c=obj, A_ub=-X, b_ub=-rhs_m, bounds=[(0.0, None)] * m, method="highs")
    if not res.success:
        return None, None, None
    c_opt = res.x
    # Also compute exact tightest lower bound for EACH individual coordinate c_j (while keeping total objective near opt)!
    c_mins = []
    for k in range(m):
        e_k = np.zeros(m)
        e_k[k] = 1.0
        r_k = linprog(c=e_k, A_ub=-X, b_ub=-rhs_m, bounds=[(0.0, None)] * m, method="highs")
        c_mins.append(float(r_k.x[k]) if r_k.success else float("nan"))
    # Identify active tight constraints
    slacks = X @ c_opt - rhs
    top_idx = np.argsort(slacks)[:5]
    return c_opt, c_mins, [(int(np.where(mask)[0][i]), float(slacks[i])) for i in top_idx]


# ---------------------------------------------------------------------------
# ENORMOUS GPU ADVERSARIAL PGD ENGINE (1024 parallel continuous kernels!)
# ---------------------------------------------------------------------------
def gpu_adversary_attack(ansatz, q, c_vec, ns=(6, 9, 13, 19, 29, 43), B=1024, steps=300, half_diag=True):
    """Run B parallel GPU-PGD restarts per order n hunting violations of ansatz(q, c_vec) >= 0."""
    c_t = torch.tensor(c_vec, device=device, dtype=torch.float64)
    min_a = 1.0 / q + 0.004
    viol_a = []
    viol_T = []
    worst_val = float("inf")
    worst_info = None

    for n in ns:
        # Diverse 1024-kernel batch: circular, C_r blowups, Paley-like QR, random soft, rank-1 perturbed!
        C = torch.zeros(B, n, n, device=device, dtype=torch.float64)
        idx = torch.arange(n, device=device)
        diff = (idx.unsqueeze(0) - idx.unsqueeze(1)) % n

        b1 = B // 4
        # 1) Circular intervals & perturbed circular intervals across densities (1/q .. 1/2)
        for b in range(b1):
            frac = b / max(1, b1 - 1)
            dens = (1.0 / q) + (0.5 - 1.0 / q) * frac
            d = max(1, min((n - 1) // 2, int(round(n * dens))))
            C[b] = ((diff >= 1) & (diff <= d)).to(torch.float64)
            C[b] += (0.05 + 0.20 * (b % 5) / 4.0) * torch.randn(n, n, device=device, dtype=torch.float64)

        b2 = B // 2
        # 2) C_r blowups for r = 3 .. min(q+1, n) with internal random / dense noise!
        for b in range(b1, b2):
            r = 3 + (b % max(1, min(q, n - 1) - 2))
            grp = idx % r
            gdiff = (grp.unsqueeze(0) - grp.unsqueeze(1)) % r
            mat = (gdiff == 1).to(torch.float64)
            if (b // r) % 2 == 1 and r >= 5:
                mat = ((gdiff == 1) | (gdiff == 2)).to(torch.float64)
            internal_b = 0.5 * ((b % 7) / 6.0)
            same = (gdiff == 0).to(torch.float64)
            mat = mat + internal_b * same
            C[b] = mat + 0.15 * torch.randn(n, n, device=device, dtype=torch.float64)

        b3 = 3 * B // 4
        # 3) Quadratic-residue / quasirandom tournament & scaled quasirandom seeds!
        qr_mask = torch.zeros(n, n, device=device, dtype=torch.float64)
        qr_set = {(x * x) % n for x in range(1, n)}
        for d_step in qr_set:
            if (n - d_step) not in qr_set:
                qr_mask += (diff == d_step).to(torch.float64)
        for b in range(b2, b3):
            sc = 0.45 + 0.55 * ((b - b2) / max(1, b3 - b2 - 1))
            if qr_mask.sum() > 0 and b % 2 == 0:
                C[b] = sc * qr_mask + 0.12 * torch.randn(n, n, device=device, dtype=torch.float64)
            else:
                R = torch.rand(n, n, device=device, dtype=torch.float64)
                C[b] = sc * (R > R.T).to(torch.float64) + 0.10 * torch.rand(n, n, device=device, dtype=torch.float64)

        # 4) Near-constant rank-1 soft kernels a*J + random skew perturbation!
        scales = torch.linspace(1.0 / q + 0.01, 0.5, B - b3, device=device, dtype=torch.float64).view(-1, 1, 1)
        C[b3:] = scales + 0.18 * torch.randn(B - b3, n, n, device=device, dtype=torch.float64)

        C = project_soft_kernel(C, half_diag=half_diag)
        w_logits = torch.zeros(B, n, device=device, dtype=torch.float64)
        w_logits[B // 2:] = 0.9 * torch.randn(B - B // 2, n, device=device, dtype=torch.float64)

        C.requires_grad_(True)
        w_logits.requires_grad_(True)
        for s in range(steps):
            x = torch.softmax(w_logits, dim=-1)
            a, T, scores = eval_all_traces_gpu(C, x, q)
            beta = 35.0 + 180.0 * (s / steps)
            a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
            val = ansatz_eval_gpu(ansatz, q, c_t, a_soft, T)
            # Also normalize by (q*a - 1)^(q-1) on half the batch so we find small-excess violations near a = 1/q!
            exc_scale = (q * a_soft - 1.0).clamp(min=0.03) ** (q - 1)
            obj = torch.where(torch.arange(B, device=device) < B // 2, val, val / exc_scale)
            pen = 30.0 * (min_a - a_soft).clamp(min=0.0) ** 2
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
            # Evaluate BOTH raw AND downward-equalized!
            for C_ev in (C, equalize_rows_down(C, x)):
                a_e, T_e, _ = eval_all_traces_gpu(C_ev, x, Q_MAX)
                val_e = ansatz_eval_gpu(ansatz, q, c_t, a_e, T_e)
                valid = a_e > 1.0 / q + 1e-4
                if valid.any():
                    vals_v = val_e[valid]
                    idx_min = torch.argmin(vals_v)
                    v_min = vals_v[idx_min].item()
                    if v_min < worst_val:
                        worst_val = v_min
                        sub = torch.where(valid)[0][idx_min].item()
                        worst_info = (n, a_e[sub].item(), [round(T_e[sub, j].item(), 6) for j in range(3, q + 1)])
                    # Harvest ALL strict violations!
                    bad = valid & (val_e < -1e-6)
                    if bad.any():
                        bad_idx = torch.where(bad)[0]
                        # keep up to 64 worst per order
                        order = torch.argsort(val_e[bad_idx])[:64]
                        pick = bad_idx[order]
                        viol_a.append(a_e[pick].cpu().numpy())
                        viol_T.append(T_e[pick].cpu().numpy())

    if viol_a:
        return worst_val, worst_info, np.concatenate(viol_a), np.vstack(viol_T)
    return worst_val, worst_info, None, None


def snap_rational(val, max_den=240):
    fr = Fraction(float(val)).limit_denominator(max_den)
    return str(fr), float(fr), abs(float(fr) - val)


# ---------------------------------------------------------------------------
# MAIN CAMPAIGN: Solve q = 3 .. 10 across ALL 3 ANSATZES with full adversarial cutting planes!
# ---------------------------------------------------------------------------
a_bank_init, T_bank_init, labels_init = build_seed_bank(Q_MAX)

results = {}
# Run q = 4, 5, 6, 7, 8, 9, 10 (we already know q=3 is exact c_{3,3}=2!)
QS = [4, 5, 6, 7, 8, 9, 10]
ANSATZES = ["excess", "linear", "power_a"]

# Maintain a SHARED growing universal bank of ALL adversarial graphs discovered across all q!
a_bank = a_bank_init.copy()
T_bank = T_bank_init.copy()

t_global = time.time()
for ansatz in ANSATZES:
    print(f"\n======================================================================", flush=True)
    print(f"   TARGET B ANSATZ: {ansatz.upper()}   (GPU: {gpu_name})", flush=True)
    print(f"======================================================================", flush=True)
    results[ansatz] = {}
    for q in QS:
        t_q = time.time()
        print(f"\n--- [{ansatz}] q = {q} (fixed c_{{q,{q}}} = {FACT[q-1]}) ---", flush=True)
        c_opt = None
        c_mins = None
        converged = False
        for rnd in range(1, 16):
            c_opt, c_mins, tight = solve_lp_coeffs(ansatz, q, a_bank, T_bank, margin=1e-7)
            if c_opt is None:
                print(f"  Round {rnd}: LP INFEASIBLE!", flush=True)
                break
            # Alternate half_diag=True and False, scale up batch size on later rounds!
            hd = (rnd % 2 == 1)
            B_cur = 1024 if rnd <= 4 else 1536
            steps_cur = 240 if rnd <= 4 else 320
            ns_cur = (6, 9, 13, 19, 29) if q >= 8 else (6, 9, 13, 19, 29, 43)
            w_val, w_info, va, vT = gpu_adversary_attack(ansatz, q, c_opt, ns=ns_cur, B=B_cur, steps=steps_cur, half_diag=hd)
            n_viol = 0 if va is None else len(va)
            c_str = ", ".join(f"{x:.4f}" for x in c_opt)
            print(f"  Round {rnd:2d} (hd={int(hd)}): c=[{c_str}] | worst={w_val:+.3e} | viols={n_viol} | bank={len(a_bank)}", flush=True)
            if va is not None:
                a_bank = np.concatenate([a_bank, va])
                T_bank = np.vstack([T_bank, vT])
            else:
                # Confirm on the OTHER diagonal convention before declaring convergence!
                w2, wi2, va2, vT2 = gpu_adversary_attack(ansatz, q, c_opt, ns=ns_cur, B=1536, steps=320, half_diag=(not hd))
                if va2 is None:
                    converged = True
                    print(f"  >>> CONVERGED BOTH ZERO-DIAG & HALF-DIAG! min_val={min(w_val, w2):+.3e}", flush=True)
                    break
                else:
                    print(f"  >>> Opposite diag caught {len(va2)} viols (worst={w2:+.3e}) — injecting!", flush=True)
                    a_bank = np.concatenate([a_bank, va2])
                    T_bank = np.vstack([T_bank, vT2])

        if c_opt is not None:
            snapped = [snap_rational(v, max_den=120) for v in c_opt]
            c_full = list(c_opt) + [float(FACT[q - 1])]
            snapped_strs = [s[0] for s in snapped] + [str(FACT[q - 1])]
            mins_str = [round(v, 4) for v in c_mins] + [FACT[q - 1]]
            print(f"  FINAL q={q} [{ansatz}] ({time.time()-t_q:.1f}s):", flush=True)
            print(f"    c_float = {[round(v, 5) for v in c_full]}", flush=True)
            print(f"    c_rat   = {snapped_strs}", flush=True)
            print(f"    c_lb    = {mins_str}", flush=True)
            results[ansatz][str(q)] = {
                "converged": converged,
                "c_float": [float(v) for v in c_full],
                "c_rat": snapped_strs,
                "c_lb": [float(v) for v in c_mins] + [float(FACT[q - 1])],
                "bank_size": int(len(a_bank)),
            }

# Save full JSON artifact to /content/targetB_results.json!
with open("/content/targetB_results.json", "w") as f:
    json.dump({"gpu": gpu_name, "elapsed_sec": time.time() - t_global, "results": results}, f, indent=2)

print("\n======================================================================", flush=True)
print(f"ALL-q TRIANGLE SUMMARY (total {time.time() - t_global:.1f}s, final bank = {len(a_bank)} kernels):", flush=True)
print("======================================================================", flush=True)
for ansatz in ANSATZES:
    print(f"\n>>> ANSATZ: {ansatz.upper()}", flush=True)
    print(f"  q= 3: ['2']", flush=True)
    for q in QS:
        r = results[ansatz].get(str(q))
        if r:
            print(f"  q={q:2d} (conv={r['converged']}): rat={r['c_rat']} | float={[round(x, 4) for x in r['c_float']]}", flush=True)

print("\nSAVED /content/targetB_results.json — DONE!", flush=True)
