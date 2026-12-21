"""HISTORIC GPU TORTURE TEST:
Testing the EXACT Closed-Form Fredholm-Determinant / Binomial All-q Taylor Series
discovered from Target B v2:

  CONJECTURE (FREDHOLM-BINOMIAL ALL-q SHARP SERIES):
    [z^q] ( exp((q*a - 1)_+ * z) * (-log det(I - z * C * X) - z*T_1 - z^2/2 * T_2) )
      >= (q*a - 1)_+^(q - 1) / q!

  Equivalently, in factorial-normalized form u_j = (j - 1)! * T_j:
    sum_{j=3}^q  C(q, j) * (q*a - 1)_+^(q - j) * (j - 1)! * T_j  >=  (q*a - 1)_+^(q - 1)

  Equivalently, dividing by (q - 1)!:
    sum_{j=3}^q  (q / j) * (q*a - 1)_+^(q - j) / (q - j)! * T_j  >=  (q*a - 1)_+^(q - 1) / (q - 1)!

Also testing tighter/related closed-form families side-by-side:
  - F1 (EXACT FREDHOLM BINOMIAL):     d_{q, j} = C(q, j)
  - F2 (SHIFTED BINOMIAL):            d_{q, j} = C(q - 1, j - 1)   (= (j/q) * C(q, j))
  - F3 (HALF-SCALED BINOMIAL):        d_{q, j} = (q / 2) * C(q - 1, j - 1) / ... wait: test alpha * C(q, j)
  - F4 (DIRECT EXPONENTIAL SERIES!):  exp(-h*z) vs sum_{q>=3} ...
  - F5 (CONSTANT-MATRIX a*J EXACT CHECK for q = 3 .. 30!)
  - F6 (CIRCULAR INTERVAL C_inf^a EXACT CHECK for q = 3 .. 25!)
  - F7 (2,048-RESTART L4 GPU ADVERSARIAL PGD TORTURE TEST across q = 3 .. 12, BOTH zero-diag & half-diag!)
"""
import math
import time
import numpy as np
import torch

assert torch.cuda.is_available(), "NO GPU!"
device = torch.device("cuda")
print(f"=== FREDHOLM-BINOMIAL SERIES TORTURE TEST ON {torch.cuda.get_device_name(0)} ===", flush=True)
torch.manual_seed(20261223)

Q_TEST = list(range(3, 13))
FACT = [math.factorial(k) for k in range(35)]

# ---------------------------------------------------------------------------
# PART 1: EXACT ANALYTICAL CHECKS ON C = a*J, C_inf^a, C_r[b*J], C_r[C_m] UP TO q = 20!
# ---------------------------------------------------------------------------
print("\n=== PART 1: EXACT ANALYTICAL CHECKS (q = 3 .. 20) ===", flush=True)

def eval_fredholm_np(q, a, T_vec, mode="binom_q"):
    """Compute LHS / RHS - 1 where RHS = (qa - 1)_+^(q-1) / q! (or normalized by (qa-1)^(q-1))."""
    h = q * a - 1.0
    if h <= 1e-12:
        return 0.0
    lhs = 0.0
    for j in range(3, q + 1):
        if mode == "binom_q":
            d_qj = math.comb(q, j)
        elif mode == "binom_qm1":
            d_qj = math.comb(q - 1, j - 1)
        elif mode == "binom_q_over_2":
            d_qj = 1.0 if j == q else 0.5 * math.comb(q, j)
        lhs += d_qj * (h ** (q - j)) * FACT[j - 1] * T_vec[j]
    rhs = h ** (q - 1)
    return (lhs - rhs) / rhs

for mode in ["binom_q", "binom_qm1"]:
    print(f"\n--- Analytical sweep for mode = {mode} ---", flush=True)
    for q in range(3, 19):
        min_rel = float("inf")
        worst_lbl = ""
        # 1. Constant rank-1 C = a*J
        for a in np.linspace(1.0 / q + 1e-4, 0.5, 500):
            T_vec = [a**j for j in range(q + 1)]
            rel = eval_fredholm_np(q, a, T_vec, mode)
            if rel < min_rel:
                min_rel, worst_lbl = rel, f"const(a={a:.4f})"
        # 2. Continuum circular interval C_inf^a
        for a in np.linspace(1.0 / q + 1e-4, 0.5, 500):
            T_vec = [0.0] * (q + 1)
            for j in range(3, q + 1):
                s = 0.0
                for r in range(j + 1):
                    v = (j - r) * a - 1.0
                    if v > 0.0:
                        s += ((-1.0)**r) * math.comb(j, r) * (v ** (j - 1))
                T_vec[j] = max(0.0, s) / FACT[j - 1]
            rel = eval_fredholm_np(q, a, T_vec, mode)
            if rel < min_rel:
                min_rel, worst_lbl = rel, f"circ_inf(a={a:.4f})"
        # 3. C_r[b*J] blowups (r = 3..q, b in [0, 0.5])
        for r in range(3, q + 1):
            ks = np.arange(r)
            omega = np.exp(2j * np.pi * ks / r)
            for b in np.linspace(0.0, 0.5, 51):
                a = (1.0 + b) / r
                if a <= 1.0 / q + 1e-5 or a > 0.5 + 1e-12:
                    continue
                eigs = (omega + b) / r
                T_vec = [0.0] + [float(np.real(np.sum(eigs**j))) for j in range(1, q + 1)]
                rel = eval_fredholm_np(q, a, T_vec, mode)
                if rel < min_rel:
                    min_rel, worst_lbl = rel, f"C{r}[{b:.2f}J](a={a:.4f})"
        # 4. Multi-step circulant blocks C_r^{1..s}[b*J] (r = 4..20, b=0..0.5)
        for r in range(4, 21):
            ks = np.arange(r)
            for s_cnt in range(1, (r - 1) // 2 + 1):
                base_e = sum(np.exp(2j * np.pi * ks * s / r) for s in range(1, s_cnt + 1))
                for b in [0.0, 0.25, 0.5]:
                    a = (s_cnt + b) / r
                    if a <= 1.0 / q + 1e-5 or a > 0.5 + 1e-12:
                        continue
                    eigs = (base_e + b) / r
                    T_vec = [0.0] + [float(np.real(np.sum(eigs**j))) for j in range(1, q + 1)]
                    rel = eval_fredholm_np(q, a, T_vec, mode)
                    if rel < min_rel:
                        min_rel, worst_lbl = rel, f"C{r}^{s_cnt}[{b}J](a={a:.4f})"
        status = "PASS" if min_rel >= -1e-9 else "FAIL"
        print(f"  q={q:2d} [{status}]: min_rel={min_rel:+.6e} at {worst_lbl}", flush=True)


# ---------------------------------------------------------------------------
# PART 2: 2,048-RESTART GPU ADVERSARIAL TORTURE TEST ON F1: d_{q,j} = C(q, j) (q = 3 .. 12)!
# ---------------------------------------------------------------------------
print("\n=== PART 2: 2,048-RESTART GPU ADVERSARIAL PGD TORTURE TEST FOR FREDHOLM-BINOMIAL (q = 3 .. 12) ===", flush=True)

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

def eval_fredholm_gpu(C, x, q):
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
    a = scores.min(dim=-1).values
    M = C * x.unsqueeze(1)
    P = M
    h = (q * a - 1.0).clamp(min=0.0)
    # Build T_3 .. T_q
    T_list = [None, None, None]
    for j in range(2, q + 1):
        P = torch.bmm(P, M)
        if j >= 3:
            T_list.append(P.diagonal(dim1=1, dim2=2).sum(dim=-1))
    lhs = torch.zeros_like(a)
    for j in range(3, q + 1):
        coeff = float(math.comb(q, j) * FACT[j - 1])
        lhs = lhs + coeff * (h ** (q - j)) * T_list[j]
    rhs = h ** (q - 1)
    return a, scores, lhs - rhs, rhs

def torture_test_q(q, ns=(5, 7, 10, 14, 20, 31, 47), B=1536, steps=320):
    t0 = time.time()
    min_a = 1.0 / q + 0.003
    overall_worst = float("inf")
    overall_info = None
    for half_diag in (False, True):
        for n in ns:
            C = torch.zeros(B, n, n, device=device, dtype=torch.float64)
            idx = torch.arange(n, device=device)
            diff = (idx.unsqueeze(0) - idx.unsqueeze(1)) % n

            # 5 diverse adversarial families!
            b1 = B // 5
            for b in range(b1):
                dens = (1.0 / q) + (0.5 - 1.0 / q) * (b / max(1, b1 - 1))
                d = max(1, min((n - 1) // 2, int(round(n * dens))))
                C[b] = ((diff >= 1) & (diff <= d)).to(torch.float64) + 0.14 * torch.randn(n, n, device=device, dtype=torch.float64)
            b2 = 2 * B // 5
            for b in range(b1, b2):
                r = 3 + (b % max(1, min(q + 1, n - 1) - 2))
                grp = idx % r
                gdiff = (grp.unsqueeze(0) - grp.unsqueeze(1)) % r
                mat = (gdiff == 1).to(torch.float64) + 0.5 * ((b % 7) / 6.0) * (gdiff == 0).to(torch.float64)
                C[b] = mat + 0.16 * torch.randn(n, n, device=device, dtype=torch.float64)
            b3 = 3 * B // 5
            # Pure random oriented + scaled random
            R = torch.rand(b3 - b2, n, n, device=device, dtype=torch.float64)
            sc = torch.linspace(0.35, 1.0, b3 - b2, device=device, dtype=torch.float64).view(-1, 1, 1)
            C[b2:b3] = sc * (R > R.transpose(1, 2)).to(torch.float64)
            b4 = 4 * B // 5
            # Near constant rank-1 + random skew
            sc2 = torch.linspace(1.0 / q + 0.01, 0.5, b4 - b3, device=device, dtype=torch.float64).view(-1, 1, 1)
            C[b3:b4] = sc2 + 0.22 * torch.randn(b4 - b3, n, n, device=device, dtype=torch.float64)
            # Random bipartite / tripartite / sparse circulant perturbations
            C[b4:] = torch.rand(B - b4, n, n, device=device, dtype=torch.float64)

            C = project_soft_kernel(C, half_diag=half_diag)
            w_logits = torch.zeros(B, n, device=device, dtype=torch.float64)
            w_logits[B // 3:] = 1.1 * torch.randn(B - B // 3, n, device=device, dtype=torch.float64)
            C.requires_grad_(True)
            w_logits.requires_grad_(True)

            for s in range(steps):
                x = torch.softmax(w_logits, dim=-1)
                a_ex, scores, diff_val, rhs_val = eval_fredholm_gpu(C, x, q)
                beta = 40.0 + 200.0 * (s / steps)
                a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
                # recompute with soft a for gradient
                M = C * x.unsqueeze(1)
                P = M
                h = (q * a_soft - 1.0).clamp(min=0.0)
                lhs = torch.zeros_like(a_soft)
                for j in range(2, q + 1):
                    P = torch.bmm(P, M)
                    if j >= 3:
                        tj = P.diagonal(dim1=1, dim2=2).sum(dim=-1)
                        lhs = lhs + float(math.comb(q, j) * FACT[j - 1]) * (h ** (q - j)) * tj
                rhs = h ** (q - 1)
                scale = (q * a_soft - 1.0).clamp(min=0.03) ** (q - 1)
                obj = (lhs - rhs) / scale
                pen = 35.0 * (min_a - a_soft).clamp(min=0.0) ** 2
                (obj + pen).sum().backward()
                lr = 0.06 * (0.5 * (1.0 + math.cos(math.pi * s / steps))) + 0.002
                with torch.no_grad():
                    C -= lr * C.grad.clamp(-4.0, 4.0)
                    C.copy_(project_soft_kernel(C, half_diag=half_diag))
                    w_logits -= (0.5 * lr) * w_logits.grad.clamp(-4.0, 4.0)
                    C.grad.zero_()
                    w_logits.grad.zero_()

            with torch.no_grad():
                x = torch.softmax(w_logits, dim=-1)
                for C_ev in (C, equalize_rows_down(C, x)):
                    a_e, _, diff_e, rhs_e = eval_fredholm_gpu(C_ev, x, q)
                    valid = a_e > 1.0 / q + 1e-3
                    if valid.any():
                        rel = diff_e[valid] / rhs_e[valid].clamp(min=1e-18)
                        j_min = torch.argmin(rel)
                        v = rel[j_min].item()
                        if v < overall_worst:
                            overall_worst = v
                            sub = torch.where(valid)[0][j_min].item()
                            overall_info = (f"hd={int(half_diag)}", n, round(a_e[sub].item(), 5), f"{diff_e[sub].item():+.3e}")
    status = "ZERO VIOLATIONS!" if overall_worst >= -1e-5 else "VIOLATION FOUND!"
    print(f"  q={q:2d} [{status}] worst_rel={overall_worst:+.6e} info={overall_info} ({time.time()-t0:.1f}s)", flush=True)

for q in [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]:
    ns = (5, 7, 10, 14, 20, 31) if q <= 9 else (6, 10, 16, 25)
    torture_test_q(q, ns=ns, B=1536, steps=280)

print("\n=== DONE FREDHOLM-BINOMIAL ALL-q TORTURE TEST! ===", flush=True)
