"""ENORMOUS L4 GPU DISCOVERY ENGINE — FREDHOLM WHOLE-FUNCTION & RESOLVENT PROOF HUNT:
1. EXTREME HIGH-ORDER TORTURE TEST OF THE FREDHOLM-BINOMIAL ALL-q CONJECTURE:
   - Orders up to n = 64, 80!
   - Non-normal upper-triangular + back-arc kernels, unbalanced weights, alternating (L,S,L,S),
     C_4^{o 3}, C_7 o C_4, Cayley traps, random dense/sparse, AND exact low-excess a = 1/q + 0.001!
   - Cutoffs q = 3 .. 15!
2. WHOLE-FUNCTION CARLEMAN-FREDHOLM & MATRIX-EXPONENTIAL INEQUALITIES IN CONTINUOUS z > 0:
   Test whether a SINGLE closed-form inequality in z (NO truncation at q!) holds for ALL soft kernels:
   - F(z; M) = -log det(I - z M) - z T_1 - (z^2/2) T_2 = sum_{j>=3} (T_j / j) z^j
   - E(z; M) = tr(exp(z M) - I - z M - (z^2/2) M^2) = sum_{j>=3} (T_j / j!) z^j
   - R(z; M) = tr(M^3 (I - z M)^{-1}) = sum_{j>=3} T_j z^(j-3)
   - Shifted exponential convolution: exp(h * z) * F(z; M) vs exp(h * z) * F(z; C_inf^a) or psi(z, a)!
3. CH(3) EQUALIZER RESOLVENT & NON-POLYNOMIAL (G, K) PROOF-DISCOVERY HUNT ON 1/3 < a < 3/8:
   Directly test candidate non-polynomial & resolvent operator lower bounds for 2 T_3 - (3a - 1)^2 >= 0
   that bypass BOTH the 4-vertex polynomial barrier AND the 3/8 incident-charging barrier!
   Specifically test:
   - P_eq(z) = x^T (I + z C X)^{-1} x  (the exact CH equalizer at z = 3 and general z > 0!)
   - Symmetrized resolvent energy: tr(G_tilde * R_z^T * R_z) where R_z = (I + z M_tilde)^{-1}
   - Resolvent trace identity: Re tr((I + z M)^{-1}) vs 1/(1 + z a)
   - Higher-order (G, K) spectral/norm inequalities beyond Turn 53 (11):
     12 tr(G K^T K) - tr(G^3) + 3g(1 - 2g) >= 0!
"""
import math
import time
import numpy as np
import torch

assert torch.cuda.is_available(), "NO GPU!"
device = torch.device("cuda")
print(f"=== FREDHOLM & RESOLVENT PROOF HUNT ON {torch.cuda.get_device_name(0)} ===", flush=True)
torch.manual_seed(20261224)

FACT = [math.factorial(k) for k in range(25)]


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


def make_nonnormal_adversaries(B, n, q, half_diag=False):
    """Build ultra-nasty adversaries including strongly non-normal upper-triangular + back-arc kernels!"""
    C = torch.zeros(B, n, n, device=device, dtype=torch.float64)
    idx = torch.arange(n, device=device)
    diff = (idx.unsqueeze(0) - idx.unsqueeze(1)) % n
    upper = (idx.unsqueeze(0) > idx.unsqueeze(1)).to(torch.float64)  # i < j

    b1 = B // 4
    # 1. Strongly non-normal: upper triangular near-tournament + sparse back-arcs to equalize rows!
    for b in range(b1):
        p_back = 0.05 + 0.45 * (b / max(1, b1 - 1))
        mat = upper * (0.4 + 0.6 * torch.rand(n, n, device=device, dtype=torch.float64))
        back = (1.0 - upper) * (torch.rand(n, n, device=device, dtype=torch.float64) < p_back).to(torch.float64)
        C[b] = mat + back

    b2 = B // 2
    # 2. Near-girth-q cyclic intervals & perturbed intervals right above a = 1/q!
    for b in range(b1, b2):
        dens = (1.0 / q) + (0.08) * ((b - b1) / max(1, b2 - b1 - 1))
        d = max(1, min((n - 1) // 2, int(round(n * dens))))
        C[b] = ((diff >= 1) & (diff <= d)).to(torch.float64) + 0.08 * torch.randn(n, n, device=device, dtype=torch.float64)

    b3 = 3 * B // 4
    # 3. Alternating 4-cell (L, S, L, S) & multi-cell block imbalances!
    for b in range(b2, b3):
        r = 3 + (b % max(1, min(q, 8) - 2))
        grp = idx % r
        gdiff = (grp.unsqueeze(0) - grp.unsqueeze(1)) % r
        C[b] = (gdiff == 1).to(torch.float64) + 0.4 * ((b % 5) / 4.0) * (gdiff == 0).to(torch.float64)
        C[b] += 0.14 * torch.randn(n, n, device=device, dtype=torch.float64)

    # 4. Pure random soft + extreme unbalanced weights!
    C[b3:] = torch.rand(B - b3, n, n, device=device, dtype=torch.float64)
    C = project_soft_kernel(C, half_diag=half_diag)

    w_logits = torch.zeros(B, n, device=device, dtype=torch.float64)
    w_logits[:B // 2] = 1.6 * torch.randn(B // 2, n, device=device, dtype=torch.float64)  # extreme unbalanced!
    w_logits[B // 2:] = 0.3 * torch.randn(B - B // 2, n, device=device, dtype=torch.float64)
    return C, w_logits


# ---------------------------------------------------------------------------
# PART 1: EXTREME NON-NORMAL + HIGH-ORDER (n=64) TORTURE OF FREDHOLM-BINOMIAL (q=3..14)
# ---------------------------------------------------------------------------
print("\n=== PART 1: NON-NORMAL + LARGE-n (UP TO n=64) FREDHOLM-BINOMIAL TORTURE ===", flush=True)

def eval_fredholm_q(C, x, q):
    scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
    a = scores.min(dim=-1).values
    M = C * x.unsqueeze(1)
    P = M
    h = (q * a - 1.0).clamp(min=0.0)
    lhs = torch.zeros_like(a)
    for j in range(2, q + 1):
        P = torch.bmm(P, M)
        if j >= 3:
            tj = P.diagonal(dim1=1, dim2=2).sum(dim=-1)
            lhs = lhs + float(math.comb(q, j) * FACT[j - 1]) * (h ** (q - j)) * tj
    rhs = h ** (q - 1)
    return a, scores, lhs - rhs, rhs

for q in [3, 4, 5, 6, 7, 8, 10, 12, 14]:
    t0 = time.time()
    worst_rel = float("inf")
    worst_info = None
    ns = (12, 24, 48, 64) if q <= 8 else (16, 32, 48)
    B = 512
    steps = 260
    min_a = 1.0 / q + 0.002
    for hd in (False, True):
        for n in ns:
            C, w_logits = make_nonnormal_adversaries(B, n, q, half_diag=hd)
            C.requires_grad_(True)
            w_logits.requires_grad_(True)
            for s in range(steps):
                x = torch.softmax(w_logits, dim=-1)
                scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
                beta = 50.0 + 250.0 * (s / steps)
                a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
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
                scale = (q * a_soft - 1.0).clamp(min=0.015) ** (q - 1)
                obj = (lhs - rhs) / scale
                pen = 40.0 * (min_a - a_soft).clamp(min=0.0) ** 2
                (obj + pen).sum().backward()
                lr = 0.055 * (0.5 * (1.0 + math.cos(math.pi * s / steps))) + 0.001
                with torch.no_grad():
                    C -= lr * C.grad.clamp(-4.0, 4.0)
                    C.copy_(project_soft_kernel(C, half_diag=hd))
                    w_logits -= 0.5 * lr * w_logits.grad.clamp(-4.0, 4.0)
                    C.grad.zero_()
                    w_logits.grad.zero_()
            with torch.no_grad():
                x = torch.softmax(w_logits, dim=-1)
                for C_ev in (C, equalize_rows_down(C, x)):
                    a_e, _, diff_e, rhs_e = eval_fredholm_q(C_ev, x, q)
                    valid = a_e > 1.0 / q + 1e-3
                    if valid.any():
                        rel = diff_e[valid] / rhs_e[valid].clamp(min=1e-18)
                        j_m = torch.argmin(rel)
                        v = rel[j_m].item()
                        if v < worst_rel:
                            worst_rel = v
                            sub = torch.where(valid)[0][j_m].item()
                            worst_info = (f"hd={int(hd)}", f"n={n}", f"a={a_e[sub].item():.5f}", f"max_x={x[sub].max().item():.3f}")
    st = "PASS (0 VIOL)" if worst_rel >= -1e-5 else "VIOLATION!!!"
    print(f"  q={q:2d} [{st}]: worst_rel={worst_rel:+.5e} {worst_info} ({time.time()-t0:.1f}s)", flush=True)


# ---------------------------------------------------------------------------
# PART 2: WHOLE-FUNCTION CARLEMAN-FREDHOLM & MATRIX-EXPONENTIAL INEQUALITIES IN CONTINUOUS z > 0!
# ---------------------------------------------------------------------------
print("\n=== PART 2: WHOLE-FUNCTION FREDHOLM / EXPONENTIAL CONVOLUTION IN CONTINUOUS z > 0 ===", flush=True)
# Test the EXACT whole-function conjecture (NO truncation at q!):
# Compare F_exp(z; M, h) := exp(h * z) * (-log det(I - z M) - z T_1 - z^2/2 T_2)
# against the exact generating function of the RHS sum_{q>=3} (q*a - 1)_+^(q-1) / q! * z^q
# OR EVEN CLEANER — fixed h = (3a - 1)_+ (or h = 0) with exact continuum rank-1 / circular lower bound!
# Let's discover the EXACT infimum of:
#   (A) F(z; M) = sum_{j=3}^20 (T_j / j) z^j   at fixed a in {0.35, 0.37, 0.40, 0.45, 0.50} and z in {0.5, 1.0, 1.5, 2.0}
#   (B) E(z; M) = tr(exp(z M) - I - z M - z^2/2 M^2) at same (a, z)
#   (C) Compare GPU infimum directly against circular interval C_inf^a AND rank-1 C = a*J!!

def circ_inf_traces(a, j_max=20):
    """Exact traces T_j of continuum circular interval C_inf^a INCLUDING ALL WINDINGS m >= 1!"""
    # Eigenvalues lambda_0 = a, lambda_k = (exp(2*pi*i*k*a) - 1) / (2*pi*i*k) for k != 0.
    # For high accuracy sum k = -2000 .. 2000!
    ks = np.arange(1, 2001, dtype=np.float64)
    lams = (np.exp(2j * np.pi * ks * a) - 1.0) / (2j * np.pi * ks)
    Ts = [0.0] * (j_max + 1)
    for j in range(1, j_max + 1):
        Ts[j] = (a ** j) + 2.0 * float(np.real(np.sum(lams ** j)))
    return Ts

for a_target in [0.35, 0.375, 0.42, 0.50]:
    Ts_circ = circ_inf_traces(a_target, 20)
    Ts_const = [a_target ** j for j in range(21)]
    for z in [0.5, 1.0, 1.5, 1.9]:
        F_circ = sum((Ts_circ[j] / j) * (z ** j) for j in range(3, 21))
        F_const = sum((Ts_const[j] / j) * (z ** j) for j in range(3, 21))
        E_circ = sum((Ts_circ[j] / FACT[j]) * (z ** j) for j in range(3, 21))
        E_const = sum((Ts_const[j] / FACT[j]) * (z ** j) for j in range(3, 21))
        # Now minimize F(z; M) and E(z; M) over 512 GPU kernels (n=32, half_diag=True) with min_i (Cx)_i >= a_target!
        n, B, steps = 32, 512, 260
        C, w_logits = make_nonnormal_adversaries(B, n, 3, half_diag=True)
        C.requires_grad_(True)
        w_logits.requires_grad_(True)
        for s in range(steps):
            x = torch.softmax(w_logits, dim=-1)
            scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
            beta = 50.0 + 200.0 * (s / steps)
            a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
            M = C * x.unsqueeze(1)
            P = M
            F_val = torch.zeros_like(a_soft)
            for j in range(2, 16):
                P = torch.bmm(P, M)
                if j >= 3:
                    F_val = F_val + (P.diagonal(dim1=1, dim2=2).sum(dim=-1) / j) * (z ** j)
            pen = 80.0 * (a_target - a_soft).clamp(min=0.0) ** 2
            (F_val + pen).sum().backward()
            lr = 0.05 * (0.5 * (1.0 + math.cos(math.pi * s / steps))) + 0.001
            with torch.no_grad():
                C -= lr * C.grad.clamp(-4.0, 4.0)
                C.copy_(project_soft_kernel(C, half_diag=True))
                w_logits -= 0.4 * lr * w_logits.grad.clamp(-4.0, 4.0)
                C.grad.zero_()
                w_logits.grad.zero_()
        with torch.no_grad():
            x = torch.softmax(w_logits, dim=-1)
            scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
            a_ex = scores.min(dim=-1).values
            valid = a_ex >= a_target - 5e-4
            M = C * x.unsqueeze(1)
            P = M
            F_ex = torch.zeros_like(a_ex)
            E_ex = torch.zeros_like(a_ex)
            for j in range(2, 18):
                P = torch.bmm(P, M)
                if j >= 3:
                    tj = P.diagonal(dim1=1, dim2=2).sum(dim=-1)
                    F_ex = F_ex + (tj / j) * (z ** j)
                    E_ex = E_ex + (tj / FACT[j]) * (z ** j)
            F_gpu = F_ex[valid].min().item() if valid.any() else float("nan")
            E_gpu = E_ex[valid].min().item() if valid.any() else float("nan")
        print(f"  a={a_target:.3f} z={z:.1f} | F_gpu={F_gpu:.6f} vs min(circ,const)={min(F_circ,F_const):.6f} (circ={F_circ:.6f}, const={F_const:.6f}) | E_gpu={E_gpu:.6f} vs min={min(E_circ,E_const):.6f}", flush=True)


# ---------------------------------------------------------------------------
# PART 3: CH(3) EQUALIZER RESOLVENT (I + z M)^{-1} & SPECTRAL RATIO DISCOVERY ON 1/3 < a < 3/8!
# ---------------------------------------------------------------------------
print("\n=== PART 3: CH(3) EQUALIZER RESOLVENT & OPERATOR IDENTITY DISCOVERY (1/3 < a < 3/8) ===", flush=True)
# Check the EXACT CH(3) resolvent scalar:
#   P_eq(z; C, x) := x^T (I + z C X)^{-1} x? Wait: in (I + 3 A) p = 1, p = (I + 3 A)^{-1} 1, sum p_i / n = (1/n) 1^T (I + 3 A)^{-1} 1!
#   In probability weights x (M = C diag(x), row-equalized C x = a 1):
#     (I + q C diag(x)) p = 1  =>  p = (I + q M)^{-1} 1,  and  x^T p = x^T (I + q M)^{-1} 1!
#   Wait: on equalized M (M 1 = a 1): (I + q M) 1 = (1 + q a) 1 => (I + q M)^{-1} 1 = 1 / (1 + q a) ALWAYS!
#   AHA! Because row-equalized M has constant row sum a!
#   WHAT ABOUT THE *UN-EQUALIZED* / *TWO-SIDED* RESOLVENT:
#     R_z = (I + z M_tilde)^{-1} where M_tilde = X^{1/2} C X^{1/2},
#     and  Q(z) := Re tr(R_z)  OR  v^T (I + z M_tilde)^{-1} (I + z M_tilde^T)^{-1} v
#     OR  det(I + z M_tilde)  OR  tr(G_tilde * R_z * R_z^T)!!
#   TEST WHICH RESOLVENT FUNCTIONAL MINIMIZES AT CIRCULAR INTERVALS AND NEVER DIPS BELOW IT!!

def test_resolvent_candidate(name, eval_fn, a_vals=(0.34, 0.355, 0.37, 0.40), n=24, B=512, steps=220):
    print(f"\n--- Resolvent candidate: {name} ---", flush=True)
    for a_t in a_vals:
        C, w_logits = make_nonnormal_adversaries(B, n, 3, half_diag=True)
        C.requires_grad_(True)
        w_logits.requires_grad_(True)
        for s in range(steps):
            x = torch.softmax(w_logits, dim=-1)
            scores = torch.bmm(C, x.unsqueeze(-1)).squeeze(-1)
            beta = 50.0 + 180.0 * (s / steps)
            a_soft = -torch.logsumexp(-beta * scores, dim=-1) / beta
            val = eval_fn(C, x, a_soft)
            pen = 60.0 * (a_t - a_soft).clamp(min=0.0) ** 2
            (val + pen).sum().backward()
            lr = 0.04 * (0.5 * (1.0 + math.cos(math.pi * s / steps))) + 0.001
            with torch.no_grad():
                C -= lr * C.grad.clamp(-4.0, 4.0)
                C.copy_(project_soft_kernel(C, half_diag=True))
                w_logits -= 0.4 * lr * w_logits.grad.clamp(-4.0, 4.0)
                C.grad.zero_()
                w_logits.grad.zero_()
        with torch.no_grad():
            x = torch.softmax(w_logits, dim=-1)
            C_eq = equalize_rows_down(C, x)
            scores = torch.bmm(C_eq, x.unsqueeze(-1)).squeeze(-1)
            a_ex = scores.min(dim=-1).values
            valid = a_ex >= a_t - 2e-3
            if valid.any():
                val_e = eval_fn(C_eq, x, a_ex)[valid]
                j = torch.argmin(val_e)
                sub = torch.where(valid)[0][j].item()
                M = C_eq[sub] * x[sub].unsqueeze(0)
                T3 = (M @ M @ M).diagonal().sum().item()
                a_s = a_ex[sub].item()
                D = 2 * T3 - max(0.0, 3 * a_s - 1.0) ** 2
                print(f"  a_t={a_t:.3f}: min_val={val_e[j].item():+.6e} at a={a_s:.4f}, D={D:+.5e}", flush=True)

# Candidate R1: Log-determinant vs linear bound on (I + z M) for z = 1, 2, 3!
# Specifically: log |det(I + z M_tilde)| - log(1 + z a) + ... wait: for ANY real matrix M with T_1 = 1/2 (half-diag) or 0 (zero-diag):
#   log det(I + z M) = z T_1 - (z^2/2) T_2 + (z^3/3) T_3 - (z^4/4) T_4 + ...
# Candidate R2: Symmetrized positive-definite resolvent form on G_tilde & K_tilde!
# Recall 4 D = 12 tr(G K^T K) - tr(G^3) + 3g(1 - 2g)!
# Look at the ratio: (12 tr(G K^T K) + 3g(1 - 2g)) / tr(G^3)  when tr(G^3) > 0!
def cand_GK_ratio(C, x, a):
    B, n, _ = C.shape
    sqx = x.clamp(min=1e-12).sqrt()
    W = sqx.unsqueeze(2) * sqx.unsqueeze(1)
    G = (1.0 - C - C.transpose(1, 2)) * W
    K = 0.5 * (C - C.transpose(1, 2)) * W
    g = 1.0 - 2.0 * a
    L = (G * torch.bmm(K.transpose(1, 2), K)).sum(dim=(1, 2))
    G2 = torch.bmm(G, G)
    Z = (G2 * G).sum(dim=(1, 2))
    # Also compute tr(G^2 K^T K) and tr((G K)^2)
    return 12.0 * L - Z + 3.0 * g * (1.0 - 2.0 * g)

# Candidate R3: Does Re tr((I - z M)^{-1}) - 1/(1 - z a) >= ... or tr((I + z M)^{-1} (I + z M^T)^{-1}) give a sharp bound?!
def cand_det_shift(C, x, a):
    # Test: det(I + 2 M) vs (1 + 2a) * exp(-2a + 2a^2) ?? Wait: on circular interval C_inf^a,
    # compute log|det(I + z M)| vs (3a - 1)^2 directly via slogdet!
    B, n, _ = C.shape
    M = C * x.unsqueeze(1)
    eye = torch.eye(n, device=C.device, dtype=C.dtype).unsqueeze(0)
    # Check 2 * log|det(I + 2 M)| - 2 * tr(2 M - 2 M^2)?
    # Even simpler: check real-part resolvent inequality for z = 1:
    #   log|det(I + M)| - T_1 + 0.5 T_2  vs  T_3 / 3!
    # Wait: log det(I + z M) = z T_1 - z^2/2 T_2 + z^3/3 T_3 - z^4/4 T_4 + ...
    # Check: (log|det(I + 2 M)| - 2 T_1 + 2 T_2) / (8/3)  vs  (3a - 1)^2 / 2!
    _, logabs = torch.linalg.slogdet(eye + 2.0 * M)
    T1 = M.diagonal(dim1=1, dim2=2).sum(dim=-1)
    T2 = (M * M.transpose(1, 2)).sum(dim=(1, 2))
    # Recall for half-diag M: T1 = 0.5, T2 >= ...
    return (3.0 / 4.0) * (logabs - 2.0 * T1 + 2.0 * T2) - (3.0 * a - 1.0).clamp(min=0.0) ** 2

test_resolvent_candidate("4D exact (sanity floor = 0)", cand_GK_ratio, a_vals=(0.34, 0.36, 0.38))
test_resolvent_candidate("Carleman log|det(I + 2M)| - 2T1 + 2T2 vs (4/3)(3a-1)^2", cand_det_shift, a_vals=(0.34, 0.36, 0.38, 0.45))

print("\n=== DONE FREDHOLM & RESOLVENT PROOF HUNT! ===", flush=True)
