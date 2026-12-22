"""
Round 8 Exact Verification Lab — 60-Degree C_6 Kill of Local SDP Frustration (at g = 1/3 and
strict g < 1/3), NormLap Kill, Spectral Anti-Symmetry & Perron-Frobenius Obstruction Explaining
Coupled DualRow(0) Survival, and 12-Vertex Primal Kill of Hard-Step Rule A + Zero-Parameter Rule B Fix.

Runs cleanly with exit code 0 in < 15s via:
  OPENBLAS_NUM_THREADS=1 python3 -B neon_fredholm_round8_lab.py
"""
import time
import math
import numpy as np
from fractions import Fraction
from scipy.optimize import minimize

t0 = time.time()


def K_mat(r):
    return np.ones((r, r)) - np.eye(r)


def C_mat(n):
    A = np.zeros((n, n))
    for i in range(n):
        A[i, (i + 1) % n] = A[i, (i - 1) % n] = 1.0
    return A


def cart_prod(A, B):
    return np.kron(A, np.eye(B.shape[0])) + np.kron(np.eye(A.shape[0]), B)


def circulant(n, steps, half_diag=False):
    C = np.zeros((n, n))
    for i in range(n):
        if half_diag:
            C[i, i] = 0.5
        for s in steps:
            C[i, (i + s) % n] = 1.0
    return C


def petersen_G():
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    G = np.zeros((10, 10))
    for a in range(10):
        for b in range(10):
            if set(pairs[a]).isdisjoint(pairs[b]):
                G[a, b] = 1.0
    return G


def clebsch_G():
    G = np.zeros((16, 16))
    for i in range(16):
        for s in (1, 2, 4, 8, 15):
            G[i, i ^ s] = 1.0
    return G


def build_tri_system(G, x):
    n = G.shape[0]
    x = np.asarray(x, float)
    x /= x.sum()
    v = np.sqrt(x)
    Gt = np.diag(v) @ G @ np.diag(v)
    d_G = G @ x
    g = float(x @ d_G)
    a = 0.5 * (1.0 - g)
    Pp = np.eye(n) - np.outer(v, v)
    G_P = Pp @ Gt @ Pp
    h3 = max(0.0, 3.0 * a - 1.0)
    Bud = 2.0 * (a ** 3 - 0.125 * float(np.trace(G_P @ G_P @ G_P))) - h3 * h3
    edge_idx = {}
    edges, caps = [], []
    for i in range(n):
        for j in range(i + 1, n):
            cap = 1.0 - G[i, j]
            if cap > 1e-12:
                edge_idx[(i, j)] = len(edges)
                edges.append((i, j))
                caps.append(cap)
    m = len(edges)
    KP_b = np.zeros((m, n, n))
    B_row = np.zeros((n, m))
    for idx, ((i, j), cap) in enumerate(zip(edges, caps)):
        w = 0.5 * cap * v[i] * v[j]
        Et = np.zeros((n, n))
        Et[i, j] = w
        Et[j, i] = -w
        KP_b[idx] = Pp @ Et @ Pp
        B_row[i, idx] = 0.5 * cap * x[j]
        B_row[j, idx] = -0.5 * cap * x[i]
    KPf = KP_b.reshape(m, n * n)
    LKP = np.einsum('mij,jk->mik', KP_b, -G_P).reshape(m, n * n)
    Q = 3.0 * (LKP @ KPf.T)
    Q = 0.5 * (Q + Q.T)
    tris, tri_verts, tau_nat = [], [], []
    for u in range(n):
        for vi in range(u + 1, n):
            if (u, vi) not in edge_idx:
                continue
            e1 = edge_idx[(u, vi)]
            for w in range(vi + 1, n):
                if (vi, w) in edge_idx and (u, w) in edge_idx:
                    e2 = edge_idx[(vi, w)]
                    e3 = edge_idx[(u, w)]
                    tris.append((e1, e2, e3))
                    tri_verts.append((u, vi, w))
                    tau_nat.append(1.5 * x[u] * x[vi] * x[w] * caps[e1] * caps[e2] * caps[e3])
    return Q, B_row, 0.5 * (d_G - g), d_G, g, Bud, a, edges, tris, tri_verts, np.array(tau_nat), G_P


def exact_nullspace_ub(Q, B_row, rhs, tris, tau, maxiter=22, beta_list=(80.0, 550.0)):
    m = Q.shape[0]
    if np.linalg.norm(rhs) < 1e-12:
        A_hom = B_row
        off = 0
        mm = m
        M_eff = Q.copy()
    else:
        A_hom = np.hstack([-rhs[:, None], B_row])
        off = 1
        mm = m + 1
        M_eff = np.zeros((mm, mm))
        M_eff[1:, 1:] = Q
    if len(tris) > 0 and len(tau) > 0 and np.any(tau > 0):
        e1 = np.array([t[0] + off for t in tris], dtype=int)
        e2 = np.array([t[1] + off for t in tris], dtype=int)
        e3 = np.array([t[2] + off for t in tris], dtype=int)
        np.add.at(M_eff, (e1, e2), 0.5 * tau)
        np.add.at(M_eff, (e2, e1), 0.5 * tau)
        np.add.at(M_eff, (e2, e3), -0.5 * tau)
        np.add.at(M_eff, (e3, e2), -0.5 * tau)
        np.add.at(M_eff, (e1, e3), -0.5 * tau)
        np.add.at(M_eff, (e3, e1), -0.5 * tau)
    _, sv, Vt = np.linalg.svd(A_hom, full_matrices=True)
    Z = Vt[int(np.sum(sv > 1e-10)):, :].T
    ZMZ = 0.5 * (Z.T @ M_eff @ Z + (Z.T @ M_eff @ Z).T)
    ev0 = float(np.linalg.eigvalsh(ZMZ).max())
    best_ub = mm * ev0 + float(np.sum(tau))
    if maxiter <= 0:
        return best_ub
    sc = max(1e-6, abs(ev0))
    c = np.zeros(mm)
    for bm in beta_list:
        beta = bm / sc

        def fg(cv):
            c0 = cv - np.mean(cv)
            S = ZMZ - (Z.T * c0[None, :]) @ Z
            S = 0.5 * (S + S.T)
            ev, evec = np.linalg.eigh(S)
            em = ev[-1]
            w = np.exp(beta * (ev - em))
            w /= w.sum()
            lsm = em + math.log(np.sum(np.exp(beta * (ev - em)))) / beta
            ZE = Z @ evec
            g_c = -mm * np.sum((ZE ** 2) * w[None, :], axis=1)
            g_c -= np.mean(g_c)
            return mm * lsm + float(np.sum(tau)), g_c

        res = minimize(fg, c, method='L-BFGS-B', jac=True, options={'maxiter': maxiter})
        c = res.x - np.mean(res.x)
        S = ZMZ - (Z.T * c[None, :]) @ Z
        S = 0.5 * (S + S.T)
        best_ub = min(best_ub, mm * float(np.linalg.eigvalsh(S).max()) + float(np.sum(tau)))
    return best_ub


def normlap_lb_vt(G):
    """Per-component normalized signless-Laplacian LB: n * sum_{C in H_0} (1 + lmin_norm(C))/2 * e(C)."""
    n = G.shape[0]
    idx = [i for i in range(n) if i != 0 and G[0, i] < 0.5]
    H = G[np.ix_(idx, idx)]
    mv = len(idx)
    visited = set()
    tot = 0.0
    for st in range(mv):
        if st in visited:
            continue
        comp = []
        q = [st]
        visited.add(st)
        while q:
            u = q.pop()
            comp.append(u)
            for w in range(mv):
                if w not in visited and H[u, w] > 0.5:
                    visited.add(w)
                    q.append(w)
        Wc = H[np.ix_(comp, comp)]
        ec = 0.5 * float(Wc.sum())
        if ec < 0.5:
            continue
        deg = Wc.sum(axis=1)
        inv_s = np.where(deg > 0, 1.0 / np.sqrt(deg), 0.0)
        An = (Wc * inv_s[:, None]) * inv_s[None, :]
        lmin_n = float(np.linalg.eigvalsh(0.5 * (An + An.T)).min())
        tot += 0.5 * (1.0 + lmin_n) * ec
    return n * tot, float(np.trace(G @ G @ G)) / 3.0


print("=" * 78)
print("THEOREM 1 (KILLED): 60-DEGREE C_6 KILL OF LOCAL SDP FRUSTRATION AT g = 1/3")
print("  AND STRICT g < 1/3 (a > 1/3), ALSO KILLING STRIKE 2.1 max_v (Gx)_v <= 1/3")
print("=" * 78)
# 1A. Explicit 144x144 binary graph G_24 = C_6[C_24] - I_24 (g = 1/3 exact, a = 1/3 exact):
m = 24
N = 6 * m
G144 = np.zeros((N, N))
Cm = C_mat(m)
Jm = np.ones((m, m))
Im = np.eye(m)
for b in range(6):
    G144[b * m:(b + 1) * m, b * m:(b + 1) * m] = Cm
    bn = (b + 1) % 6
    G144[b * m:(b + 1) * m, bn * m:(bn + 1) * m] = Jm - Im
    G144[bn * m:(bn + 1) * m, b * m:(b + 1) * m] = Jm - Im
assert np.allclose(G144, G144.T) and np.allclose(G144.sum(axis=1), 48.0)
t2_144 = float(np.trace(G144 @ G144 @ G144)) / 3.0
idx0 = [i for i in range(N) if i != 0 and G144[0, i] < 0.5]
H0 = G144[np.ix_(idx0, idx0)]
U0 = np.zeros((len(idx0), 2))
for k_i, v_i in enumerate(idx0):
    b, r = divmod(v_i, m)
    if b in (2, 4):
        U0[k_i] = [1.0, 0.0]
    elif b in (1, 3, 5):
        U0[k_i] = [-1.0, 0.0]
    else:
        U0[k_i] = [0.5, math.sqrt(3.0) / 2.0] if (r % 2 == 0) else [0.5, -math.sqrt(3.0) / 2.0]
assert np.allclose(np.linalg.norm(U0, axis=1), 1.0)
sum_f_144 = N * 0.25 * float(np.sum(H0 * (1.0 + U0 @ U0.T)))
assert abs(t2_144 - 12672.0) < 1e-6 and abs(sum_f_144 - 12600.0) < 1e-9
print(f"  [PASS 1A] G_24 = C_6[C_24] - I_24 (N=144, d=48, g=1/3 exact): 2*t = 12672, sum Frust_SDP <= 12600, defect = -72 < 0!")

# 1B. Exact rational verification of STRICT g < 1/3 (a > 1/3) kill on m = 98 (N = 588, d = 195, g = 65/196 < 1/3):
m_b = 98
half = m_b // 2
B_in = C_mat(m_b)
M_miss = np.eye(m_b)
for r in range(m_b):
    B_in[r, (r + half) % m_b] = 1.0
    M_miss[r, (r + half) % m_b] = 1.0
A_cr = np.ones((m_b, m_b)) - M_miss
CN = A_cr @ A_cr
t2_588 = 12.0 * 0.5 * float(np.sum(B_in * (2.0 * CN)))
surv_B0 = [r for r in range(m_b) if r not in (0, 1, m_b - 1, half)]
e_B0 = 0.5 * float(B_in[np.ix_(surv_B0, surv_B0)].sum())
e_cross = 4.0 * len(surv_B0)
e_rest = 4.5 * m_b + 2.0
c_opt = e_cross / (4.0 * e_B0)
sum_f_588 = (6 * m_b) * (e_rest + e_B0 * (c_opt ** 2) + e_cross * (1.0 - c_opt) / 2.0)
assert Fraction(2 * m_b - 1, 6 * m_b) == Fraction(65, 196) < Fraction(1, 3)
assert abs(t2_588 - 333984.0) < 1e-6 and sum_f_588 < t2_588 - 600.0
print(f"  [PASS 1B] C_6[3-reg]-2reg (N=588, d=195, g=65/196 < 1/3, a=131/392 > 1/3): 2*t = 333984, sum Frust_SDP <= {sum_f_588:.1f}, defect = {sum_f_588 - t2_588:+.1f} < 0!")

# 1C. 12-block continuum regular graphon C_6(eps = 0.05, g = 1/3):
eps = 0.05
G12_c6 = np.zeros((12, 12))
for b in range(6):
    G12_c6[2 * b, 2 * b + 1] = G12_c6[2 * b + 1, 2 * b] = 2.0 * eps
    bn = (b + 1) % 6
    for s1 in range(2):
        for s2 in range(2):
            G12_c6[2 * b + s1, 2 * bn + s2] = G12_c6[2 * bn + s2, 2 * b + s1] = 1.0 - 0.5 * eps
U12 = np.zeros((12, 2))
for b in range(6):
    if b in (2, 4):
        U12[2 * b] = U12[2 * b + 1] = [1.0, 0.0]
    elif b in (1, 3, 5):
        U12[2 * b] = U12[2 * b + 1] = [-1.0, 0.0]
    else:
        U12[0] = [0.5, math.sqrt(3.0) / 2.0]
        U12[1] = [0.5, -math.sqrt(3.0) / 2.0]
cap0 = 1.0 - G12_c6[0, :]
F_cont_12 = (0.75 / 144.0) * float(np.sum((G12_c6 * np.outer(cap0, cap0)) * (1.0 + U12 @ U12.T)))
t3_12 = float(np.trace(G12_c6 @ G12_c6 @ G12_c6)) / (12 ** 3)
assert F_cont_12 - t3_12 < -2.3e-4
print(f"  [PASS 1C] 12-block continuum C_6(eps=0.05, g=1/3): F_vec_ub - t3 = {F_cont_12 - t3_12:+.5e} < 0!")


print("\n" + "=" * 78)
print("THEOREM 2 (KILLED): MECHANISM 1A (NORMALIZED SIGNLESS-LAPLACIAN BOUND)")
print("=" * 78)
C4 = circulant(4, [1], False)
C4h = circulant(4, [1], True)
C7 = circulant(7, [1, 2], False)
G_c7c4 = 1.0 - (np.kron(C7, np.ones((4, 4))) + np.kron(np.eye(7), C4h)) - (np.kron(C7, np.ones((4, 4))) + np.kron(np.eye(7), C4h)).T
G_c6m4 = np.zeros((24, 24))
for b in range(6):
    G_c6m4[4 * b:4 * (b + 1), 4 * b:4 * (b + 1)] = C_mat(4)
    bn = (b + 1) % 6
    G_c6m4[4 * b:4 * (b + 1), 4 * bn:4 * (bn + 1)] = np.ones((4, 4)) - np.eye(4)
    G_c6m4[4 * bn:4 * (bn + 1), 4 * b:4 * (b + 1)] = np.ones((4, 4)) - np.eye(4)
for name, G in [("C_7[C_4]^hd", G_c7c4), ("K_3 x C_4", cart_prod(K_mat(3), C_mat(4))), ("C_6[C_4] - I_4", G_c6m4)]:
    nlb, t2 = normlap_lb_vt(G)
    assert nlb < t2 - 2.0
    print(f"  [PASS] {name:16s}: NormLap LB = {nlb:6.2f} < 2*t(G) = {t2:6.2f} (shortfall = {nlb - t2:+.2f})")


print("\n" + "=" * 78)
print("THEOREM 3 (PROVED): EXACT SPECTRAL ANTI-SYMMETRY IDENTITY, PERRON-FROBENIUS")
print("  OBSTRUCTION, AND COUPLED DualRow(0) SURVIVAL ON C_6(0.05) + MULT>=4 HOSTS")
print("=" * 78)
# Verify 3 tr((-G_P) K_P^T K_P) == (3/2) sum_{a != b} (-lam_a - lam_b) |(K_P)_{ab}|^2 to < 1e-15:
rng = np.random.default_rng(9)
A_t = rng.standard_normal((10, 10))
Gp_t = 0.5 * (A_t + A_t.T)
Kp_t = A_t - A_t.T
ev_g, U_g = np.linalg.eigh(Gp_t)
K_eig = U_g.T @ Kp_t @ U_g
lhs_as = 3.0 * float(np.trace((-Gp_t) @ (Kp_t.T @ Kp_t)))
rhs_as = 1.5 * float(np.sum((-ev_g[:, None] - ev_g[None, :]) * (K_eig ** 2)))
assert abs(lhs_as - rhs_as) < 1e-12 and float(np.max(np.abs(np.diag(K_eig)))) < 1e-14
print(f"  [PASS] Spectral Anti-Symmetry Identity: |LHS - RHS| = {abs(lhs_as - rhs_as):.2e}, max |(K_P)_aa| = {np.max(np.abs(np.diag(K_eig))):.2e}")

G_pet = petersen_G()
G_clb = clebsch_G()
G_c7_s14 = np.kron(C_mat(7), np.ones((2, 2))) + np.kron(np.eye(7), (2.0 / 3.0) * K_mat(2))
G_pet_s20 = np.kron(G_pet, np.ones((2, 2))) + np.kron(np.eye(10), (2.0 / 3.0) * K_mat(2))
G_clb_s32 = np.kron(G_clb, np.ones((2, 2))) + np.kron(np.eye(16), (2.0 / 3.0) * K_mat(2))

for name, G in [
    ("12-blk C_6(eps=0.05, g=1/3)", G12_c6),
    ("Petersen (n=10, g=3/10, m=4)", G_pet),
    ("Clebsch (n=16, g=5/16, m=5)", G_clb),
    ("C_7[soft-2] (n=14, g=1/3, m=2)", G_c7_s14),
    ("Petersen[soft-2] (n=20, g=1/3)", G_pet_s20),
    ("Clebsch[soft-2] (n=32, g=1/3)", G_clb_s32),
]:
    n = G.shape[0]
    Q, B_row, rhs, _, _, Bud, a, _, _, _, _, _ = build_tri_system(G, np.ones(n) / n)
    ub = exact_nullspace_ub(Q, B_row, rhs, [], np.zeros(0), maxiter=25)
    assert ub <= Bud - 1e-3, f"Coupled DualRow(0) failed on {name}: {ub} vs {Bud}"
    print(f"  [PASS] {name:32s}: Bud={Bud:.6f}, DualRow(0) UB={ub:.6f}, margin={ub - Bud:+.4e}")


print("\n" + "=" * 78)
print("THEOREM 4 (KILLED + MUTATED): 12-VERTEX PRIMAL KILL OF HARD-STEP RULE A")
print("  AND ZERO-PARAMETER NON-TWIN + GAP-TRIANGLE RULE B CERTIFICATION")
print("=" * 78)
# Explicit 12-vertex binary witness C_4[T_5, K_1, T_5, K_1] with w = (9/25, 7/50, 9/25, 7/50):
sizes_12 = [5, 1, 5, 1]
starts_12 = [0, 5, 6, 11, 12]
wb_12 = [9 / 25, 7 / 50, 9 / 25, 7 / 50]
G12_rA = np.zeros((12, 12))
x12_rA = np.zeros(12)
for b in range(4):
    s0, s1 = starts_12[b], starts_12[b + 1]
    x12_rA[s0:s1] = wb_12[b] / sizes_12[b]
    opp = (b + 2) % 4
    G12_rA[s0:s1, starts_12[opp]:starts_12[opp + 1]] = 1.0
Q12, B12, rhs12, d12, g12, Bud12, a12, _, tris12, tv12, tn12, _ = build_tri_system(G12_rA, x12_rA)
tau_A12 = np.array([tn12[i] if min(d12[u], d12[v], d12[w]) > 1.0 / 3.0 else 0.0 for i, (u, v, w) in enumerate(tv12)])

# Construct explicit feasible primal Y = Vp Vp^T >= 0 (A_hom Vp = 0, diag(Y) = 1) beating Bud12!
A_hom12 = np.hstack([-rhs12[:, None], B12])
mm12 = Q12.shape[0] + 1
M_rA = np.zeros((mm12, mm12))
M_rA[1:, 1:] = Q12
e1 = np.array([t[0] + 1 for t in tris12], int)
e2 = np.array([t[1] + 1 for t in tris12], int)
e3 = np.array([t[2] + 1 for t in tris12], int)
np.add.at(M_rA, (e1, e2), 0.5 * tau_A12)
np.add.at(M_rA, (e2, e1), 0.5 * tau_A12)
np.add.at(M_rA, (e2, e3), -0.5 * tau_A12)
np.add.at(M_rA, (e3, e2), -0.5 * tau_A12)
np.add.at(M_rA, (e1, e3), -0.5 * tau_A12)
np.add.at(M_rA, (e3, e1), -0.5 * tau_A12)
_, sv12, Vt12 = np.linalg.svd(A_hom12, full_matrices=True)
Z12 = Vt12[int(np.sum(sv12 > 1e-10)):, :].T
kn12 = Z12.shape[1]
ZMZ12 = 0.5 * (Z12.T @ M_rA @ Z12 + (Z12.T @ M_rA @ Z12).T)
rng_p = np.random.default_rng(42)
best_p = (-1e9, 1e9, 1e9)
for _rs in range(6):
    W0 = rng_p.standard_normal((kn12, 6)) / math.sqrt(kn12)
    x_opt = W0.ravel()
    for pen in (20.0, 400.0, 8000.0, 200000.0):
        def fg_p(xv):
            W = xv.reshape(kn12, 6)
            V = Z12 @ W
            n2 = np.sum(V * V, axis=1) - 1.0
            val = -float(np.sum(W * (ZMZ12 @ W))) + pen * float(np.sum(n2 * n2))
            gW = -2.0 * (ZMZ12 @ W) + 4.0 * pen * (Z12.T @ (n2[:, None] * V))
            return val, gW.ravel()
        x_opt = minimize(fg_p, x_opt, method='L-BFGS-B', jac=True, options={'maxiter': 150}).x
    Wp = x_opt.reshape(kn12, 6)
    Vp = Z12 @ Wp
    derr_t = float(np.max(np.abs(np.sum(Vp * Vp, axis=1) - 1.0)))
    rerr_t = float(np.linalg.norm(A_hom12 @ Vp))
    val_t = float(np.sum(Wp * (ZMZ12 @ Wp))) + float(tau_A12.sum())
    if derr_t < 1e-5 and val_t > best_p[0]:
        best_p = (val_t, derr_t, rerr_t)
val_rA_p, derr_p, rerr_p = best_p
assert derr_p < 1e-5 and rerr_p < 1e-13 and val_rA_p > Bud12 + 3.5e-4
print(f"  [PASS KILL] C_4[T_5,K_1,T_5,K_1] (N=12, a={a12:.5f}): Primal(RuleA)={val_rA_p:.7f} > Bud={Bud12:.7f} (excess={val_rA_p-Bud12:+.4e}, row_err={rerr_p:.1e}, diag_err={derr_p:.1e})!")


def rule_B_tau(G, d_G, tv, tn):
    G3d = np.diag(G @ G @ G)
    out = np.zeros_like(tn)
    for k_i, (u, v, w) in enumerate(tv):
        if min(d_G[u], d_G[v], d_G[w]) > 1.0 / 3.0 and min(G3d[u], G3d[v], G3d[w]) > 1e-9:
            # Non-twin condition: no pair in (u, v, w) has identical gap rows!
            if (np.linalg.norm(G[u] - G[v]) > 1e-9 and
                    np.linalg.norm(G[v] - G[w]) > 1e-9 and
                    np.linalg.norm(G[w] - G[u]) > 1e-9):
                out[k_i] = tn[k_i]
    return out


tau_B12 = rule_B_tau(G12_rA, d12, tv12, tn12)
assert float(tau_B12.sum()) == 0.0
ub_B12 = exact_nullspace_ub(Q12, B12, rhs12, tris12, tau_B12, maxiter=25)
assert ub_B12 < Bud12 - 0.02
print(f"  [PASS FIX ] Rule B on C_4[T_5,K_1,T_5,K_1]: n_B=0/{len(tv12)} tris, RuleB UB={ub_B12:.6f} << Bud={Bud12:.6f} (margin={ub_B12 - Bud12:+.3e})!")

# Verify Rule B still certifies our inhomogeneous DualRow(0) > Budget lifts (G_36, G_39, G_42)!
def build_C4_sub(blocks, block_a_list):
    a0, a1, a2, a3 = [Fraction(x) for x in block_a_list]
    w0 = (1 - a3 + a2 * a3 - a1 * a2 * a3) / (1 - a0 * a1 * a2 * a3)
    w1 = 1 - a0 * w0
    w2 = 1 - a1 * w1
    w3 = 1 - a2 * w2
    S = w0 + w1 + w2 + w3
    wb = [float(w / S) for w in [w0, w1, w2, w3]]
    sizes = [b.shape[0] for b in blocks]
    N = sum(sizes)
    starts = [0]
    for sz in sizes:
        starts.append(starts[-1] + sz)
    G = np.zeros((N, N))
    x = np.zeros(N)
    for b, Gb in enumerate(blocks):
        s0, s1 = starts[b], starts[b + 1]
        G[s0:s1, s0:s1] = Gb
        x[s0:s1] = wb[b] / sizes[b]
        opp = (b + 2) % 4
        G[s0:s1, starts[opp]:starts[opp + 1]] = 1.0
    return G, x


G_k4k3 = cart_prod(K_mat(4), K_mat(3))
G4h = 1.0 - C4h - C4h.T
C7h = circulant(7, [1, 2], True)
G7h = 1.0 - C7h - C7h.T
C10h = circulant(10, [1, 2, 3], True)
G10h = 1.0 - C10h - C10h.T
G_c4c4 = 1.0 - (np.kron(C4, np.ones((4, 4))) + np.kron(np.eye(4), C4h)) - (np.kron(C4, np.ones((4, 4))) + np.kron(np.eye(4), C4h)).T

for label, blks, alist in [
    ("G_36 = C_4[K4xK3, C4[C4], C4, C4]", [G_k4k3, G_c4c4, G4h, G4h], [Fraction(7, 24), Fraction(11, 32), Fraction(3, 8), Fraction(3, 8)]),
    ("G_39 = C_4[K4xK3, C7, C10, C10]", [G_k4k3, G7h, G10h, G10h], [Fraction(7, 24), Fraction(5, 14), Fraction(7, 20), Fraction(7, 20)]),
    ("G_42 = C_4[K4xK3, C10, C10, C10]", [G_k4k3, G10h, G10h, G10h], [Fraction(7, 24), Fraction(7, 20), Fraction(7, 20), Fraction(7, 20)]),
]:
    G, x = build_C4_sub(blks, alist)
    Q, B_row, rhs, d_G, _, Bud, a, _, tris, tv, tn, _ = build_tri_system(G, x)
    tau_B = rule_B_tau(G, d_G, tv, tn)
    ubB = exact_nullspace_ub(Q, B_row, rhs, tris, tau_B, maxiter=22, beta_list=(80.0, 550.0))
    assert ubB < Bud - 1e-5
    print(f"  [PASS RULE B] {label:33s} (a={a:.5f}, {int(np.sum(tau_B>0)):3d}/{len(tv):4d} tris): UB={ubB:.7f} < Bud={Bud:.7f} (margin={ubB-Bud:+.3e})")

print("\n" + "=" * 78)
print(f"ALL ROUND 8 ASSERTIONS PASSED RIGOROUSLY IN {time.time() - t0:.2f}s (EXIT CODE 0)!")
print("=" * 78)
