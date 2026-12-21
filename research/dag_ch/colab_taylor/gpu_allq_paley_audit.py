"""Paley-seeded & high-order L4 GPU verification of exact sharp all-q trace laws (q=4, q=5)."""
import time
import torch

device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
torch.manual_seed(20261222)


def paley_matrix(p):
    """Exact Paley tournament on prime p == 3 (mod 4)."""
    qr = {(x * x) % p for x in range(1, p)}
    A = torch.zeros(p, p, device=device, dtype=torch.float64)
    for i in range(p):
        for j in range(p):
            if i != j and ((j - i) % p) in qr:
                A[i, j] = 1.0
    return A


def eval_single(C, x=None):
    n = C.shape[0]
    if x is None:
        x = torch.full((n,), 1.0 / n, device=device, dtype=torch.float64)
    a = (C @ x).min().item()
    M = C * x.unsqueeze(0)
    M2 = M @ M
    M3 = M2 @ M
    M4 = M2 @ M2
    T3 = M3.diagonal().sum().item()
    T4 = M4.diagonal().sum().item()
    T5 = (M4 * M.T).sum().item()
    return a, T3, T4, T5


print("=== EXACT PALEY & CONTINUUM BENCHMARKS ===", flush=True)
for p in [7, 11, 19, 23, 31, 47, 71]:
    A = paley_matrix(p)
    a, T3, T4, T5 = eval_single(A)
    c3_req_lin = ((4*a - 1)**3 - 6*T4) / T3
    c3_req_scaled = c3_req_lin / (4*a - 1)
    print(f"Paley({p:2d}): a={a:.5f} T3={T3:.6f} T4={T4:.6f} T5={T5:.6f} | q4 req c3_lin={c3_req_lin:.4f}, c3_scaled={c3_req_scaled:.4f}", flush=True)

# Also check Paley with half-diagonal (exact continuum limit a = 1/2):
print("\n=== PALEY WITH HALF-DIAGONAL (CONTINUUM LIMIT a = 0.5) ===", flush=True)
for p in [19, 47, 71]:
    C = paley_matrix(p) + 0.5 * torch.eye(p, device=device, dtype=torch.float64)
    a, T3, T4, T5 = eval_single(C)
    c3_req = ((4*a - 1)**3 - 6*T4) / T3
    print(f"Paley+I/2({p:2d}): a={a:.5f} T3={T3:.6f} T4={T4:.6f} T5={T5:.6f} | q4 req c3={c3_req:.5f}", flush=True)


def project_soft_kernel(C):
    n = C.shape[1]
    C = C.clamp(0.0, 1.0)
    eye = torch.eye(n, device=C.device, dtype=C.dtype).unsqueeze(0)
    C = C * (1.0 - eye)
    S = C + C.transpose(1, 2)
    excess = (S - 1.0).clamp(min=0.0) * 0.5
    C = (C - excess).clamp(min=0.0) * (1.0 - eye)
    S2 = C + C.transpose(1, 2)
    mask = S2 > 1.0
    if mask.any():
        C = torch.where(mask, C / S2.clamp(min=1.0), C)
    return C


def eval_batch(C, x):
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
    a = scores.min(dim=-1).values
    M = C * x.unsqueeze(1)
    M2 = torch.bmm(M, M)
    M3 = torch.bmm(M2, M)
    T3 = M3.diagonal(dim1=1, dim2=2).sum(dim=-1)
    M4 = torch.bmm(M2, M2)
    T4 = M4.diagonal(dim1=1, dim2=2).sum(dim=-1)
    T5 = (M4 * M.transpose(1, 2)).sum(dim=(1, 2))
    return a, T3, T4, T5


def paley_seeded_attack(name, loss_fn, primes=(11, 19, 23, 31, 47), B=120, steps=250, min_a=0.255):
    t0 = time.time()
    best_val = float("inf")
    best_info = None
    for p in primes:
        P = paley_matrix(p)
        C = P.unsqueeze(0).repeat(B, 1, 1)
        # diverse scalings of Paley + random perturbations + circular mixes
        scales = torch.linspace(0.52, 1.0, B, device=device, dtype=torch.float64).view(B, 1, 1)
        C = C * scales + 0.12 * torch.randn(B, p, p, device=device, dtype=torch.float64)
        # keep first 10 exact Paley / scaled Paley
        for k in range(10):
            C[k] = P * (0.55 + 0.05 * k)
        C = project_soft_kernel(C)
        w_logits = torch.zeros(B, p, device=device, dtype=torch.float64)
        w_logits[B // 2:] = 0.6 * torch.randn(B - B // 2, p, device=device, dtype=torch.float64)
        C.requires_grad_(True)
        w_logits.requires_grad_(True)
        for s in range(steps):
            x = torch.softmax(w_logits, dim=-1)
            a, T3, T4, T5 = eval_batch(C, x)
            scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
            beta = 40.0 + 160.0 * (s / steps)
            a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
            obj = loss_fn(a_soft, T3, T4, T5)
            pen = 25.0 * (min_a - a_soft).clamp(min=0.0) ** 2
            (obj + pen).sum().backward()
            lr = 0.04 * (0.5 ** (s / (steps * 0.6)))
            with torch.no_grad():
                C -= lr * C.grad.clamp(-5.0, 5.0)
                C.copy_(project_soft_kernel(C))
                w_logits -= 0.5 * lr * w_logits.grad.clamp(-5.0, 5.0)
                C.grad.zero_()
                w_logits.grad.zero_()
        with torch.no_grad():
            x = torch.softmax(w_logits, dim=-1)
            a, T3, T4, T5 = eval_batch(C, x)
            exact = loss_fn(a, T3, T4, T5)
            valid = a > min_a - 0.005
            if valid.any():
                vals = exact[valid]
                j = torch.argmin(vals)
                v = vals[j].item()
                if v < best_val:
                    best_val = v
                    sub = torch.where(valid)[0][j].item()
                    best_info = (p, a[sub].item(), T3[sub].item(), T4[sub].item(), T5[sub].item())
    print(f"[{name}] min_val={best_val:+.6e} best={best_info} ({time.time()-t0:.1f}s)", flush=True)


print("\n=== PALEY-SEEDED ADVERSARIAL PGD FOR q=4 & q=5 ===", flush=True)
for c3 in [4.0, 4.5, 5.0, 5.5, 6.0]:
    paley_seeded_attack(
        f"q4_lin c3={c3}: {c3}*T3 + 6*T4 - (4a-1)+^3",
        lambda a, T3, T4, T5, c3=c3: c3*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3,
    )
for c3 in [4.0, 4.5, 5.0, 5.5, 6.0]:
    paley_seeded_attack(
        f"q4_scaled c3={c3}: {c3}*(4a-1)*T3 + 6*T4 - (4a-1)+^3",
        lambda a, T3, T4, T5, c3=c3: c3*(4.0*a - 1.0).clamp(min=0.0)*T3 + 6.0*T4 - (4.0*a - 1.0).clamp(min=0.0)**3,
    )
# For q=5 on Paley (a=1/2, (5a-1)^4 = (3/2)^4 = 81/16 = 5.0625):
# T3 = 1/8, T4 = 1/16, 24*T5 = 24/32 = 3/4 = 12/16 => remaining = 69/16 = 4.3125!
# Test clean linear & scaled combinations at q=5!
for name, fn in [
    ("q5_scaled 16(5a-1)^2 T3 + 12(5a-1) T4 + 24 T5 - (5a-1)+^4",
     lambda a, T3, T4, T5: 16.0*((5.0*a-1.0).clamp(min=0.0)**2)*T3 + 12.0*(5.0*a-1.0).clamp(min=0.0)*T4 + 24.0*T5 - (5.0*a-1.0).clamp(min=0.0)**4),
    ("q5_scaled 15(5a-1)^2 T3 + 10(5a-1) T4 + 24 T5 - (5a-1)+^4",
     lambda a, T3, T4, T5: 15.0*((5.0*a-1.0).clamp(min=0.0)**2)*T3 + 10.0*(5.0*a-1.0).clamp(min=0.0)*T4 + 24.0*T5 - (5.0*a-1.0).clamp(min=0.0)**4),
    ("q5_lin 28*T3 + 16*T4 + 24*T5 - (5a-1)+^4",
     lambda a, T3, T4, T5: 28.0*T3 + 16.0*T4 + 24.0*T5 - (5.0*a-1.0).clamp(min=0.0)**4),
]:
    paley_seeded_attack(name, fn, min_a=0.205)

print("DONE PALEY-SEEDED AUDIT!", flush=True)
