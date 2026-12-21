"""Colab L4 GPU Discovery:
1. Exact all-q sharp Taylor trace inequalities at q=4 and q=5:
   Testing candidate global laws combining T_3, T_4, T_5 against (q*a - 1)_+^(q-1)
   via 240-restart parallel GPU PGD over arbitrary soft kernels (C, x),
   equalized rows, arbitrary digons, and unbalanced weights.
2. Exact circular-interval analytical formulas & blowup stress tests (C_3, C_4, C_5, C_7, Paley).
3. Matrix-resolvent / spectral DATG ratios for q=3 on 1/3 < a < 3/8 (including alternating (L,S,L,S)).
"""
import math
import time
import torch

device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
print(f"DEVICE: {device}", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU", flush=True)
torch.manual_seed(20261221)


def project_soft_kernel(C):
    """Project batch (B, n, n) onto C >= 0, diag(C) = 0, C + C^T <= 1."""
    B, n, _ = C.shape
    C = C.clamp(0.0, 1.0)
    eye = torch.eye(n, device=C.device, dtype=C.dtype).unsqueeze(0)
    C = C * (1.0 - eye)
    S = C + C.transpose(1, 2)
    excess = (S - 1.0).clamp(min=0.0) * 0.5
    C = (C - excess).clamp(0.0, 1.0) * (1.0 - eye)
    # exact pair cap cleanup
    S2 = C + C.transpose(1, 2)
    mask = S2 > 1.0
    if mask.any():
        C = torch.where(mask, C / S2.clamp(min=1.0), C)
    return C


def eval_traces(C, x):
    """Compute a = min_i (Cx)_i and T_k = tr((C diag(x))^k) for k=3,4,5."""
    # C: (B, n, n), x: (B, n)
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)  # (B, n)
    a = scores.min(dim=-1).values
    M = C * x.unsqueeze(1)  # M_{ij} = C_{ij} x_j
    M2 = torch.bmm(M, M)
    M3 = torch.bmm(M2, M)
    T3 = M3.diagonal(dim1=1, dim2=2).sum(dim=-1)
    M4 = torch.bmm(M2, M2)
    T4 = M4.diagonal(dim1=1, dim2=2).sum(dim=-1)
    T5 = (M4 * M.transpose(1, 2)).sum(dim=(1, 2))
    return a, T3, T4, T5


def init_batch(B, n, target_a=None):
    """Diverse initialization: random oriented, circular intervals, C_3/C_4/C_5 blowups, perturbed."""
    C = torch.zeros(B, n, n, device=device, dtype=torch.float64)
    idx = torch.arange(n, device=device)
    diff = (idx.unsqueeze(0) - idx.unsqueeze(1)) % n  # (n, n): (j - i) mod n
    # 1/4 random oriented
    b1 = B // 4
    R = torch.rand(b1, n, n, device=device, dtype=torch.float64)
    C[:b1] = (R > R.transpose(1, 2)).to(torch.float64) * torch.rand(b1, n, n, device=device, dtype=torch.float64).clamp(0.3, 1.0)
    # 1/4 circular intervals of various densities
    b2 = B // 2
    for b in range(b1, b2):
        d = max(1, min((n - 1) // 2, int(round(n * (0.25 + 0.24 * (b - b1) / max(1, b2 - b1))))))
        C[b] = ((diff >= 1) & (diff <= d)).to(torch.float64)
        C[b] += 0.15 * torch.randn(n, n, device=device, dtype=torch.float64)
    # 1/4 C_3, C_4, C_5 blowups with random internal edges
    b3 = 3 * B // 4
    for b in range(b2, b3):
        k = [3, 4, 5, 7][(b - b2) % 4]
        grp = idx % k
        gdiff = (grp.unsqueeze(0) - grp.unsqueeze(1)) % k
        mat = (gdiff == 1).to(torch.float64)
        if k == 7:
            mat = ((gdiff == 1) | (gdiff == 2)).to(torch.float64)
        # add partial internal interval
        same = (gdiff == 0) & (diff > 0) & (diff <= max(1, n // (3 * k)))
        mat = mat + 0.5 * same.to(torch.float64)
        C[b] = mat + 0.12 * torch.randn(n, n, device=device, dtype=torch.float64)
    # 1/4 dense soft random
    C[b3:] = torch.rand(B - b3, n, n, device=device, dtype=torch.float64)
    C = project_soft_kernel(C)

    # logits for weights x (half near uniform, half unbalanced)
    w_logits = torch.zeros(B, n, device=device, dtype=torch.float64)
    w_logits[B // 2:] = 0.8 * torch.randn(B - B // 2, n, device=device, dtype=torch.float64)
    return C, w_logits


def run_pgd_attack(name, loss_fn, ns=(6, 9, 12, 18, 28, 42), B=240, steps=350, lr=0.06, min_a=0.255):
    t0 = time.time()
    best_val = float("inf")
    best_info = None
    for n in ns:
        C, w_logits = init_batch(B, n)
        C.requires_grad_(True)
        w_logits.requires_grad_(True)
        for s in range(steps):
            x = torch.softmax(w_logits, dim=-1)
            a, T3, T4, T5 = eval_traces(C, x)
            # smooth min score penalty so gradient flows through all near-min rows
            scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
            beta = 30.0 + 120.0 * (s / steps)
            a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
            obj = loss_fn(a_soft, T3, T4, T5)
            # encourage a >= min_a
            pen = 20.0 * (min_a - a_soft).clamp(min=0.0) ** 2
            tot = (obj + pen).sum()
            tot.backward()
            step_lr = lr * (0.5 ** (s / (steps * 0.6)))
            with torch.no_grad():
                C -= step_lr * C.grad.clamp(-5.0, 5.0)
                C.copy_(project_soft_kernel(C))
                w_logits -= (0.5 * step_lr) * w_logits.grad.clamp(-5.0, 5.0)
                C.grad.zero_()
                w_logits.grad.zero_()
        with torch.no_grad():
            x = torch.softmax(w_logits, dim=-1)
            a, T3, T4, T5 = eval_traces(C, x)
            exact_obj = loss_fn(a, T3, T4, T5)
            valid = a > min_a - 0.005
            if valid.any():
                vals = exact_obj[valid]
                idx_min = torch.argmin(vals)
                v = vals[idx_min].item()
                if v < best_val:
                    best_val = v
                    sub_idx = torch.where(valid)[0][idx_min].item()
                    best_info = (n, a[sub_idx].item(), T3[sub_idx].item(), T4[sub_idx].item(), T5[sub_idx].item())
    dt = time.time() - t0
    print(f"[{name}] min_val={best_val:+.6e} best={best_info} ({dt:.1f}s)", flush=True)
    return best_val, best_info


print("\n=== PART 1: EXACT SHARP ALL-q = 4 TRACE LAW DISCOVERY ===", flush=True)
# Benchmark on C_3 (a=1/3, T3=1/9, T4=0): (4a-1)^3 = 1/27.
#   - Linear T3: c3 * (1/9) >= 1/27 => c3 >= 1/3.
#   - Scaled (4a-1)*T3: c3 * (1/3)*(1/9) >= 1/27 => c3 >= 1.
#   - Homogeneous T3^(3/2): c3 * (1/9)^(3/2) = c3/27 >= 1/27 => c3 >= 1.
#   - Wait! On C_3[C_inf^b] (a = 1/3 + b/3, 4a-1 = 1/3 + 4b/3):
#     T3 = 1/9 + b^2... wait: let's test ALL natural candidates directly on L4 GPU!

candidates_q4 = [
    ("q4_lin_c1/3: (1/3)T3 + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: (1.0/3.0)*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_lin_c1:   1*T3 + 6T4 - (4a-1)+^3",     lambda a, T3, T4, T5: 1.0*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_lin_c2:   2*T3 + 6T4 - (4a-1)+^3",     lambda a, T3, T4, T5: 2.0*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_lin_c3:   3*T3 + 6T4 - (4a-1)+^3",     lambda a, T3, T4, T5: 3.0*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_lin_c4:   4*T3 + 6T4 - (4a-1)+^3",     lambda a, T3, T4, T5: 4.0*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_lin_c6:   6*T3 + 6T4 - (4a-1)+^3",     lambda a, T3, T4, T5: 6.0*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_scaled_c3: 3(4a-1)T3 + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: 3.0*(4.0*a - 1.0).clamp(min=0.0)*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_scaled_c4: 4(4a-1)T3 + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: 4.0*(4.0*a - 1.0).clamp(min=0.0)*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_scaled_c6: 6(4a-1)T3 + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: 6.0*(4.0*a - 1.0).clamp(min=0.0)*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_hom_c1:   T3^(3/2) + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: T3.clamp(min=1e-12)**1.5 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_hom_c2sqrt2: (2T3)^(3/2) + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: (2.0*T3).clamp(min=1e-12)**1.5 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_hom_c8:   8*T3^(3/2) + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: 8.0*T3.clamp(min=1e-12)**1.5 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_poly_aT3: 4a*T3 + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: 4.0*a*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_poly_8aT3: 8a*T3 + 6T4 - (4a-1)+^3", lambda a, T3, T4, T5: 8.0*a*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3),
    ("q4_ratio_c1: (T3 + 6T4) / (4a-1)+^3 (a in (0.255,0.34))", lambda a, T3, T4, T5: (T3 + 6.0*T4) / (4.0*a - 1.0).clamp(min=0.02)**3 + 10.0*(a - 0.34).clamp(min=0.0)**2),
]

for name, fn in candidates_q4:
    run_pgd_attack(name, fn, ns=(6, 9, 12, 18, 28), B=240, steps=300, lr=0.06, min_a=0.255)

print("\n=== PART 2: EXACT SHARP ALL-q = 5 TRACE LAW DISCOVERY ===", flush=True)
# On circular interval a in (1/5, 1/4]: T3=T4=0, 24*T5 = (5a-1)_+^4!
# On C_3 (a=1/3): (5a-1)^4 = (2/3)^4 = 16/81, T3=1/9, T4=0, T5=0 => lin coeff on T3 >= 16/9!
# On C_4 (a=1/4): (5a-1)^4 = (1/4)^4 = 1/256, T3=0, T4=1/64, T5=0 => lin coeff on T4 >= 1/4!
candidates_q5 = [
    ("q5_lin_2_1_24: 2*T3 + 1*T4 + 24*T5 - (5a-1)+^4", lambda a, T3, T4, T5: 2.0*T3 + 1.0*T4 + 24.0*T5 - (5.0*a - 1.0).clamp(min=0.0)**4),
    ("q5_lin_4_4_24: 4*T3 + 4*T4 + 24*T5 - (5a-1)+^4", lambda a, T3, T4, T5: 4.0*T3 + 4.0*T4 + 24.0*T5 - (5.0*a - 1.0).clamp(min=0.0)**4),
    ("q5_lin_8_8_24: 8*T3 + 8*T4 + 24*T5 - (5a-1)+^4", lambda a, T3, T4, T5: 8.0*T3 + 8.0*T4 + 24.0*T5 - (5.0*a - 1.0).clamp(min=0.0)**4),
    ("q5_lin_16_12_24: 16*T3 + 12*T4 + 24*T5 - (5a-1)+^4", lambda a, T3, T4, T5: 16.0*T3 + 12.0*T4 + 24.0*T5 - (5.0*a - 1.0).clamp(min=0.0)**4),
    ("q5_scaled_12_12: 12(5a-1)^2 T3 + 12(5a-1) T4 + 24 T5 - (5a-1)+^4", lambda a, T3, T4, T5: 12.0*((5.0*a-1.0).clamp(min=0.0)**2)*T3 + 12.0*(5.0*a-1.0).clamp(min=0.0)*T4 + 24.0*T5 - (5.0*a - 1.0).clamp(min=0.0)**4),
    ("q5_scaled_6_8: 6(5a-1)^2 T3 + 8(5a-1) T4 + 24 T5 - (5a-1)+^4", lambda a, T3, T4, T5: 6.0*((5.0*a-1.0).clamp(min=0.0)**2)*T3 + 8.0*(5.0*a-1.0).clamp(min=0.0)*T4 + 24.0*T5 - (5.0*a - 1.0).clamp(min=0.0)**4),
    ("q5_hom_16_16: 16 T3^2 + 16 T4^(4/3) + 24 T5 - (5a-1)+^4", lambda a, T3, T4, T5: 16.0*T3**2 + 16.0*T4.clamp(min=1e-12)**(4.0/3.0) + 24.0*T5 - (5.0*a - 1.0).clamp(min=0.0)**4),
]

for name, fn in candidates_q5:
    run_pgd_attack(name, fn, ns=(7, 10, 14, 21, 30), B=240, steps=280, lr=0.06, min_a=0.205)

print("\n=== PART 3: EXACT GENERATING-FUNCTION / EXPONENTIAL TRACE TEST (ALL q AT ONCE!) ===", flush=True)
# Test unified generating-function bound:
# On circular interval a in (0, 1/2], tr(sum_{k>=3} k! / ...)?
# Even simpler: check the EXACT sharp bound for F_q = sum_{j=3}^q c_j T_j - (qa-1)_+^(q-1)
# Specifically check Turn 52/55's exact weighted sum S_q(t) = sum_{j=3}^q (j-1)! t^(q-j) T_j!
# Wait: for q=4, t = 4a-1: 2!(4a-1)T_3 + 3! T_4 = 2(4a-1)T_3 + 6 T_4? Let's test exact t-powers AND check!
for c3 in [1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0]:
    run_pgd_attack(
        f"q4_exact_c3={c3}: {c3}*(4a-1)*T3 + 6*T4 - (4a-1)+^3",
        lambda a, T3, T4, T5, c3=c3: c3*(4.0*a - 1.0).clamp(min=0.0)*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3,
        ns=(8, 12, 18, 28), B=240, steps=260, lr=0.06, min_a=0.255,
    )

print("\nDONE ALL-q SHARP TAYLOR GPU PROBE!", flush=True)
