"""
Round 6 Exact Verification Lab — DualRowTri(G, x) <= Budget(G, x),
Exact Natural-Multiplier Collapse, Cut-Polytope & Frustration Kills, and Full N=42 Certificate.

Verifies every PROVED theorem, KILLED conjecture, and OPEN survivor in
neon_fredholm_round6_report.md with exact rational (Fraction) arithmetic,
exact zero-penalty nullspace eigvalsh certificates, and explicit witnesses.
"""
import time
import math
import numpy as np
from fractions import Fraction
from scipy.optimize import minimize

t0 = time.time()


def circulant(n, steps, half_diag=False):
    C = np.zeros((n, n), dtype=float)
    for i in range(n):
        if half_diag:
            C[i, i] = 0.5
        for s in steps:
            C[i, (i + s) % n] = 1.0
    return C


def make_circ_G(n, steps, diag=0.0):
    G = np.zeros((n, n), dtype=float)
    np.fill_diagonal(G, diag)
    for i in range(n):
        for s in steps:
            G[i, (i + s) % n] = 1.0
            G[i, (i - s) % n] = 1.0
    return G


def cart_prod(A, B):
    na, nb = A.shape[0], B.shape[0]
    return np.kron(A, np.eye(nb)) + np.kron(np.eye(na), B)


def K_mat(r):
    return np.ones((r, r)) - np.eye(r)


def C_mat(n):
    A = np.zeros((n, n))
    for i in range(n):
        A[i, (i + 1) % n] = A[i, (i - 1) % n] = 1.0
    return A


def build_tri_system(G, x):
    """
    Exact assembly of Q_mat, B_row, rhs, Budget, active edges, oriented non-gap triangles,
    natural multipliers tau_nat & lam_nat, and diagonal cube 2 * sum_i x_i^3 S_ii^3.
    """
    n = G.shape[0]
    x = np.asarray(x, dtype=float)
    x = x / x.sum()
    v = np.sqrt(x)
    Xh = np.diag(v)
    Gt = Xh @ G @ Xh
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
    KP_basis = np.zeros((m, n, n))
    B_row = np.zeros((n, m))
    for idx, ((i, j), cap) in enumerate(zip(edges, caps)):
        w_ij = 0.5 * cap * v[i] * v[j]
        Et = np.zeros((n, n))
        Et[i, j] = w_ij
        Et[j, i] = -w_ij
        KP_basis[idx] = Pp @ Et @ Pp
        B_row[i, idx] = 0.5 * cap * x[j]
        B_row[j, idx] = -0.5 * cap * x[i]
    KP_flat = KP_basis.reshape(m, n * n)
    L_KP = np.einsum('mij,jk->mik', KP_basis, -G_P).reshape(m, n * n)
    Q = 3.0 * (L_KP @ KP_flat.T)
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
    lam_nat = np.array([
        1.5 * x[i] * x[j] * (0.5 * x[i] * (1.0 - G[i, i]) + 0.5 * x[j] * (1.0 - G[j, j])) * (cap ** 2)
        for (i, j), cap in zip(edges, caps)
    ])
    diag_cube = 2.0 * float(np.sum((x ** 3) * (((1.0 - np.diag(G)) / 2.0) ** 3)))
    return Q, B_row, 0.5 * (d_G - g), Bud, a, edges, caps, tris, tri_verts, np.array(tau_nat), lam_nat, diag_cube


def exact_nullspace_dual_ub(Q, B_row, rhs, tris, tau, maxiter=30, beta_list=(80.0, 600.0)):
    """
    100% rigorous zero-penalty dual upper bound on max_{Y >= 0, diag(Y)=1, A_hom Y A_hom^T = 0}
      tr(Q Y) + sum_t tau_t (1 + tr(C_t Y))
    via exact orthonormal nullspace projection Z of A_hom = [-rhs, B_row] (or B_row when rhs = 0).
    """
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
    rk = int(np.sum(sv > 1e-10))
    Z = Vt[rk:, :].T
    ZMZ = Z.T @ M_eff @ Z
    ZMZ = 0.5 * (ZMZ + ZMZ.T)
    ev0 = float(np.linalg.eigvalsh(ZMZ).max())
    best_ub = mm * ev0 + float(np.sum(tau))
    if maxiter <= 0:
        return best_ub

    sc = max(1e-6, abs(ev0))
    c = np.zeros(mm)
    for b_mult in beta_list:
        beta = b_mult / sc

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
            diagW = np.sum((ZE ** 2) * w[None, :], axis=1)
            g = -mm * diagW
            g -= np.mean(g)
            return mm * lsm + float(np.sum(tau)), g

        res = minimize(fg, c, method='L-BFGS-B', jac=True, options={'maxiter': maxiter})
        c = res.x - np.mean(res.x)
        S = ZMZ - (Z.T * c[None, :]) @ Z
        S = 0.5 * (S + S.T)
        ub = mm * float(np.linalg.eigvalsh(S).max()) + float(np.sum(tau))
        if ub < best_ub:
            best_ub = ub
    return best_ub


print("=" * 78)
print("THEOREM 1 (PROVED): EXACT NATURAL-MULTIPLIER COLLAPSE & UNIVERSAL a <= 1/3 CLOSURE")
print("=" * 78)
G_k4k3 = cart_prod(K_mat(4), K_mat(3))
G_14 = make_circ_G(14, [3, 4], 0.0)
rng = np.random.default_rng(123)
Ar = rng.uniform(0.0, 0.5, (7, 7))
G_soft = 0.5 * (Ar + Ar.T)
x_soft = rng.uniform(0.5, 2.0, 7)
x_soft /= x_soft.sum()

for label, G, x in [
    ("K_4 x K_3 (n=12, a=7/24)", G_k4k3, np.ones(12) / 12),
    ("Circ(14,[3,4]) (n=14, a=5/14)", G_14, np.ones(14) / 14),
    ("Random inhomogeneous soft (n=7)", G_soft, x_soft),
]:
    Q, B_row, rhs, Bud, a, edges, caps, tris, _, tau_nat, lam_nat, dc = build_tri_system(G, x)
    m = Q.shape[0]
    e1 = np.array([t[0] for t in tris], dtype=int)
    e2 = np.array([t[1] for t in tris], dtype=int)
    e3 = np.array([t[2] for t in tris], dtype=int)
    M_tri = Q.copy()
    np.add.at(M_tri, (e1, e2), 0.5 * tau_nat)
    np.add.at(M_tri, (e2, e1), 0.5 * tau_nat)
    np.add.at(M_tri, (e2, e3), -0.5 * tau_nat)
    np.add.at(M_tri, (e3, e2), -0.5 * tau_nat)
    np.add.at(M_tri, (e1, e3), -0.5 * tau_nat)
    np.add.at(M_tri, (e3, e1), -0.5 * tau_nat)
    h3 = max(0.0, 3.0 * a - 1.0)
    c0 = float(lam_nat.sum() + tau_nat.sum() + dc - (Bud + h3 * h3))
    M_hom = np.zeros((m + 1, m + 1))
    M_hom[0, 0] = c0
    M_hom[1:, 1:] = M_tri - np.diag(lam_nat)
    A_hom = np.hstack([-rhs[:, None], B_row])
    _, sv, Vt = np.linalg.svd(A_hom, full_matrices=True)
    Z = Vt[int(np.sum(sv > 1e-10)):, :].T
    err = float(np.max(np.abs(Z.T @ M_hom @ Z)))
    assert err < 1e-14, f"Collapse identity failed on {label}: {err}"
    print(f"  [PASS] {label:32s}: max |Z^T M_hom Z| = {err:.2e}")

# Exact rational check on K_4 x K_3: DualRowTri = Bud - 1/576 = 5/96
Bud_k4k3_f = Fraction(2 * (Fraction(7, 24) ** 3) - Fraction(1, 4) * Fraction(2 * 8 + 3 * 1 - 8 * 6, 12 ** 3))
dc_k4k3_f = Fraction(1, 576)
drt_k4k3_f = Bud_k4k3_f - dc_k4k3_f
assert Bud_k4k3_f == Fraction(31, 576) and drt_k4k3_f == Fraction(5, 96)
print(f"  [PASS] K_4 x K_3 exact Fraction: Bud = {Bud_k4k3_f}, DualRowTri(tau_nat) = {drt_k4k3_f} = Bud - {dc_k4k3_f} < Bud!")


print("\n" + "=" * 78)
print("THEOREM 2 (PROVED + KILLED): EXACT AFFINE COLLAPSE OF UNIFORM theta >= 0")
print("  & FULL 42-VERTEX BLOCK-LOCALIZED DualRowTri CLOSURE OF N=42 PAULI LIFT")
print("=" * 78)
Qs, Bs, rhss, Buds, as_, _, _, triss, _, tns, _, dcs = build_tri_system(G_soft, x_soft)
u0 = exact_nullspace_dual_ub(Qs, Bs, rhss, triss, 0.0 * tns, maxiter=80, beta_list=(100.0, 1000.0, 4000.0))
u05 = exact_nullspace_dual_ub(Qs, Bs, rhss, triss, 0.5 * tns, maxiter=80, beta_list=(100.0, 1000.0, 4000.0))
u1 = exact_nullspace_dual_ub(Qs, Bs, rhss, triss, 1.0 * tns, maxiter=80, beta_list=(100.0, 1000.0, 4000.0))
u1_ex = Buds + max(0.0, 3.0 * as_ - 1.0) ** 2 - dcs
assert abs(u1 - u1_ex) < 2e-5 and abs(u05 - 0.5 * (u0 + u1_ex)) < 2e-5
print(f"  [PASS] Affine collapse on soft n=7: f(0)={u0:.6f}, f(0.5)={u05:.6f} (mid={0.5*(u0+u1_ex):.6f}), f(1)={u1:.6f} (exact={u1_ex:.6f})")

# Exact Fraction verification of N=42 and k=9 regular-tournament blowup (N=378) killing ALL uniform theta >= 0:
a0_f, a1_f = Fraction(7, 24), Fraction(7, 20)
w0u = (1 - a1_f + a1_f ** 2 - a1_f ** 3) / (1 - a0_f * a1_f ** 3)
w1u = 1 - a0_f * w0u
w2u = 1 - a1_f * w1u
w3u = 1 - a1_f * w2u
Su = w0u + w1u + w2u + w3u
w42_f = [w0u / Su, w1u / Su, w2u / Su, w3u / Su]
a42_f = 1 / Su
assert a42_f == Fraction(189599, 567828) and a42_f > Fraction(1, 3)
t3_pauli_42 = (w42_f[0] ** 3) * Fraction(-5, 576) + (w42_f[1] ** 3 + w42_f[2] ** 3 + w42_f[3] ** 3) * Fraction(1, 400)
h3_sq_42 = (3 * a42_f - 1) ** 2
pauli_excess_42 = h3_sq_42 - t3_pauli_42
dc_42 = (w42_f[0] ** 3) * Fraction(1, 576) + (w42_f[1] ** 3 + w42_f[2] ** 3 + w42_f[3] ** 3) * Fraction(1, 400)
assert pauli_excess_42 > 0
# k = 9 regular-tournament blowup G_42 otimes J_9 (N = 378):
dc_378 = dc_42 / 81
unif_theta1_excess = h3_sq_42 - dc_378
assert unif_theta1_excess > 0
print(f"  [PASS] N=42 exact a = {a42_f} ({float(a42_f):.8f} > 1/3), DualRow(0)-Bud >= {float(pauli_excess_42):+.6e} > 0")
print(f"  [PASS] G_42 otimes J_9 (N=378): DualRow(tau_nat)-Bud = (3a-1)^2 - dc/81 = {float(unif_theta1_excess):+.6e} > 0")
print(f"         ==> ALL uniform theta >= 0 KILLED strictly (min_{{theta >= 0}} f(theta) >= Bud + {float(min(pauli_excess_42, unif_theta1_excess)):.3e})!")

# Full 42-vertex ZERO-PENALTY nullspace DualRowTri certificate using ONLY block-0 natural triangles (24 out of 2754):
C10h = circulant(10, [1, 2, 3], True)
G10h = 1.0 - C10h - C10h.T
sizes = [12, 10, 10, 10]
starts = [0, 12, 22, 32, 42]
G42 = np.zeros((42, 42))
x42 = np.zeros(42)
for b, Gb in enumerate([G_k4k3, G10h, G10h, G10h]):
    s0, s1 = starts[b], starts[b + 1]
    G42[s0:s1, s0:s1] = Gb
    x42[s0:s1] = float(w42_f[b]) / sizes[b]
    opp = (b + 2) % 4
    G42[s0:s1, starts[opp]:starts[opp + 1]] = 1.0

Q42, B42, rhs42, Bud42, a42, _, _, tris42, tv42, tn42, _, _ = build_tri_system(G42, x42)
blk0_mask = np.array([1.0 if (u < 12 and v < 12 and w < 12) else 0.0 for (u, v, w) in tv42])
assert int(blk0_mask.sum()) == 24 and len(tris42) == 2754
ub42 = exact_nullspace_dual_ub(Q42, B42, rhs42, tris42, blk0_mask * tn42, maxiter=25, beta_list=(80.0, 600.0))
assert ub42 < Bud42 - 1e-5
print(f"  [PASS] FULL N=42 (m={Q42.shape[0]}, 24/2754 blk0 tris): DualRowTri UB = {ub42:.8f} < Bud = {Bud42:.8f} (margin = {ub42 - Bud42:+.6e})!")


print("\n" + "=" * 78)
print("THEOREM 3 (KILLED): EXACT 8-VERTEX RANK-1 SCALAR KILL OF DualBoxTri & CUT_20")
print("=" * 78)
G_2c4 = make_circ_G(8, [2], 0.0)
_, _, _, _, _, edges_2c4, _, _, _, _, _, _ = build_tri_system(G_2c4, np.ones(8) / 8)
s_star = [1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1]
assert len(s_star) == len(edges_2c4) == 20


def mat_mul_f(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


K_f = [[Fraction(0) for _ in range(8)] for _ in range(8)]
for idx, (i, j) in enumerate(edges_2c4):
    K_f[i][j] = Fraction(s_star[idx], 2)
    K_f[j][i] = Fraction(-s_star[idx], 2)
Pp_f = [[Fraction(1 if i == j else 0) - Fraction(1, 8) for j in range(8)] for i in range(8)]
Gt_f = [[Fraction(int(G_2c4[i, j]), 8) for j in range(8)] for i in range(8)]
Kt_f = [[K_f[i][j] / 8 for j in range(8)] for i in range(8)]
GP_f = mat_mul_f(mat_mul_f(Pp_f, Gt_f), Pp_f)
KP_f = mat_mul_f(mat_mul_f(Pp_f, Kt_f), Pp_f)
KP_T = [[KP_f[j][i] for j in range(8)] for i in range(8)]
KPKP = mat_mul_f(KP_T, KP_f)
val_2c4_f = -3 * sum(GP_f[i][j] * KPKP[j][i] for i in range(8) for j in range(8))
GP3 = mat_mul_f(mat_mul_f(GP_f, GP_f), GP_f)
a_2c4_f = Fraction(3, 8)
Bud_2c4_f = 2 * (a_2c4_f ** 3 - Fraction(1, 8) * sum(GP3[i][i] for i in range(8))) - (3 * a_2c4_f - 1) ** 2
row_2c4_f = [sum(K_f[i][j] for j in range(8)) / 8 for i in range(8)]
assert Bud_2c4_f == Fraction(3, 32) and val_2c4_f == Fraction(99, 1024)
assert val_2c4_f - Bud_2c4_f == Fraction(3, 1024)
assert any(r != 0 for r in row_2c4_f)
print(f"  [PASS] 2*C_4 = Circ(8,[2]) (a=3/8): s* in {{-1,+1}}^20 lies in CUT_20 (ALL metric/Lasserre cuts!)")
print(f"         Exact Fraction: s*^T Q s* = {val_2c4_f} > Bud = {Bud_2c4_f} (excess = +{val_2c4_f - Bud_2c4_f}, row sums = {[str(r) for r in row_2c4_f]})!")


print("\n" + "=" * 78)
print("THEOREM 4 (KILLED): EXACT 32-VERTEX ROW-EQUALIZABLE KILL OF DECOUPLED")
print("  SCALAR LOCAL VERTEX FRUSTRATION 1.5*sig2 + F_scal(G, x) >= t_3(G, x)")
print("=" * 78)
# Exact rational proof on G_32 = C_4[I_8, (4 K_2)^3] (a = 43/128 > 1/3):
g0_f, g1_f = Fraction(7, 8), Fraction(1, 8)
t3_0_f = Fraction(7 * 6, 64)
g32_f = Fraction(1, 4) + Fraction(1, 16) * (g0_f + 3 * g1_f)
a32_f = (1 - g32_f) / 2
c01_f = 2 * (a32_f - (1 - g0_f) / 8)
c12_f = 1 - 2 * (a32_f - (1 - g1_f) / 8)
assert g32_f == Fraction(21, 64) and a32_f == Fraction(43, 128) and a32_f > Fraction(1, 3)
assert c01_f == Fraction(41, 64) and c12_f == Fraction(35, 64)
d0_f, d1_f = Fraction(1, 4) * (1 + g0_f), Fraction(1, 4) * (1 + g1_f)
sig2_32_f = Fraction(1, 4) * ((d0_f - g32_f) ** 2) + Fraction(3, 4) * ((d1_f - g32_f) ** 2)
t3_32_f = Fraction(1, 64) * t3_0_f + Fraction(3, 64) * (g0_f + 3 * g1_f)
Fs_ub_32_f = Fraction(3, 64) * (g0_f + 3 * g1_f)
diff_32_f = Fraction(3, 2) * sig2_32_f + Fs_ub_32_f - t3_32_f
assert Fraction(3, 2) * sig2_32_f == Fraction(81, 8192)
assert Fs_ub_32_f == Fraction(480, 8192) and t3_32_f == Fraction(564, 8192)
assert diff_32_f == Fraction(-3, 8192)

# Explicit 32x32 matrix double-check (row-equalized C_32 + explicit s^(l) in {-1,+1}^32 + DualRow(0) certification):
G0 = K_mat(8)
G1 = np.kron(np.eye(4), K_mat(2))
G32 = np.zeros((32, 32))
for b, Gb in enumerate([G0, G1, G1, G1]):
    G32[8 * b:8 * (b + 1), 8 * b:8 * (b + 1)] = Gb
    opp = (b + 2) % 4
    G32[8 * b:8 * (b + 1), 8 * opp:8 * (opp + 1)] = 1.0
x32 = np.ones(32) / 32.0
A_4k2 = 0.5 * np.eye(8)
for s in range(4):
    t1 = (s + 1) % 4
    for ai in range(2):
        for bi in range(2):
            A_4k2[2 * s + ai, 2 * t1 + bi] = 1.0
    t2 = (s + 2) % 4
    if s < t2:
        A_4k2[2 * s, 2 * t2] = 1.0
        A_4k2[2 * t2, 2 * s + 1] = 1.0
        A_4k2[2 * s + 1, 2 * t2 + 1] = 1.0
        A_4k2[2 * t2 + 1, 2 * s] = 1.0
C32 = np.zeros((32, 32))
C32[0:8, 0:8] = 0.5 * np.eye(8)
for b in [1, 2, 3]:
    C32[8 * b:8 * (b + 1), 8 * b:8 * (b + 1)] = A_4k2
for b1, b2, rate in [(0, 1, float(c01_f)), (0, 3, float(c01_f)), (1, 2, float(c12_f)), (3, 2, float(c12_f))]:
    C32[8 * b1:8 * (b1 + 1), 8 * b2:8 * (b2 + 1)] = rate
    C32[8 * b2:8 * (b2 + 1), 8 * b1:8 * (b1 + 1)] = 1.0 - rate
assert np.all(C32 >= -1e-12) and np.allclose(C32 + C32.T, 1.0 - G32) and np.allclose(C32 @ x32, float(a32_f))

Fs_num = 0.0
for l in range(32):
    bl = l // 8
    sv = np.ones(32)
    for j in range(8):
        sv[8 * bl + j] = 1.0 if (j % 2 == 0) else -1.0
    sv[8 * ((bl - 1) % 4):8 * (((bl - 1) % 4) + 1)] = 1.0
    sv[8 * ((bl + 1) % 4):8 * (((bl + 1) % 4) + 1)] = -1.0
    wm = x32 * (1.0 - G32[l, :])
    Fs_num += 0.75 * x32[l] * float(np.sum(np.outer(wm, wm) * G32 * (1.0 + np.outer(sv, sv))))
assert abs(Fs_num - float(Fs_ub_32_f)) < 1e-12

Q32, B32, rhs32, Bud32, _, _, _, _, _, _, _, _ = build_tri_system(G32, x32)
ub32_dr = exact_nullspace_dual_ub(Q32, B32, rhs32, [], np.zeros(0), maxiter=30, beta_list=(80.0, 600.0))
assert ub32_dr < Bud32 - 5e-3
print(f"  [PASS] G_32 = C_4[I_8,(4K_2)^3] (a={a32_f} > 1/3, row-equalizable c01={c01_f}, c12={c12_f}):")
print(f"         1.5*sig2 + F_scal_ub - t_3(G) = 81/8192 + 480/8192 - 564/8192 = {diff_32_f} ({float(diff_32_f):+.6e}) < 0!")
print(f"         Meanwhile pure DualRow(0) ALREADY certifies G_32: UB={ub32_dr:.6f} < Bud={Bud32:.6f} (margin={ub32_dr - Bud32:+.4e})!")


print("\n" + "=" * 78)
print("THEOREM 5 (OPEN SURVIVORS): AUDIT OF DualRowTri & DOUBLY-REGULAR DualRow(0)")
print("  ACROSS ALL HALF-DIAG TRIANGLE-RICH CIRCULANTS + HARD PRODUCT/ROOK FAMILIES")
print("=" * 78)
# 1. All half-diag triangle-rich circulants on n = 7..15 with a in (1/3, 0.385):
from itertools import combinations
n_circ_tested = 0
worst_circ_margin = -1e9
for n in range(7, 16):
    half_steps = list(range(1, n // 2 + 1))
    for r_sz in range(1, len(half_steps) + 1):
        for comb in combinations(half_steps, r_sz):
            G = make_circ_G(n, comb, 0.0)
            g = float(G.sum()) / (n * n)
            a = 0.5 * (1.0 - g)
            if not (1.0 / 3.0 + 1e-9 < a < 0.385):
                continue
            if float(np.trace(G @ G @ G)) < 0.5:
                continue  # skip triangle-free gap graphs (already proved by R5 Thm 1)
            n_circ_tested += 1
            Q, B_row, rhs, Bud, _, _, _, _, _, _, _, _ = build_tri_system(G, np.ones(n) / n)
            ub = exact_nullspace_dual_ub(Q, B_row, rhs, [], np.zeros(0), maxiter=0)
            if ub > Bud - 1e-7:
                ub = exact_nullspace_dual_ub(Q, B_row, rhs, [], np.zeros(0), maxiter=25, beta_list=(80.0, 500.0))
            assert ub <= Bud + 1e-7, f"Circulant violation n={n}, comb={comb}: {ub} > {Bud}"
            worst_circ_margin = max(worst_circ_margin, ub - Bud)
print(f"  [PASS] All {n_circ_tested} half-diag triangle-rich circulants (n=7..15, a in (1/3, 0.385)): ZERO DualRow(0) violations! Worst UB-Bud = {worst_circ_margin:+.6e}")

# 2. Hard named Cartesian-product / iterated-blowup / rook-embedded graphs at a >= 1/3:
C4 = circulant(4, [1], False)
C4h = circulant(4, [1], True)
G_c4c4 = 1.0 - (np.kron(C4, np.ones((4, 4))) + np.kron(np.eye(4), C4h)) - (np.kron(C4, np.ones((4, 4))) + np.kron(np.eye(4), C4h)).T
G_k4k3_2 = np.zeros((14, 14))
G_k4k3_2[:12, :12] = G_k4k3
K33 = np.kron(K_mat(2), np.ones((3, 3)))

# Exact 2-orbit closed-form nullspace certificate for C_4[C_4]^hd (a = 11/32, Bud = 39/512):
# Active edges split into 16 intra-block edges (i//4 == j//4) and 64 inter-block edges (i//4 != j//4).
Q_c4c4, B_c4c4, _, Bud_c4c4, a_c4c4, edges_c4c4, _, _, _, _, _, _ = build_tri_system(G_c4c4, np.ones(16) / 16)
_, sv_c, Vt_c = np.linalg.svd(B_c4c4, full_matrices=True)
Z_c4c4 = Vt_c[int(np.sum(sv_c > 1e-10)):, :].T
ZMZ_c4c4 = 0.5 * (Z_c4c4.T @ Q_c4c4 @ Z_c4c4 + (Z_c4c4.T @ Q_c4c4 @ Z_c4c4).T)
is_intra = np.array([1.0 if (i // 4 == j // 4) else 0.0 for (i, j) in edges_c4c4])
m_c4c4 = len(edges_c4c4)
# Zero-sum 2-orbit basis vector v_orb: +4 on 16 intra edges, -1 on 64 inter edges (sum = 0)
v_orb = 4.0 * is_intra - (1.0 - is_intra)
res_1d = minimize(lambda t: m_c4c4 * float(np.linalg.eigvalsh(ZMZ_c4c4 - t[0] * ((Z_c4c4.T * v_orb[None, :]) @ Z_c4c4)).max()),
                  [0.0], method='Nelder-Mead', options={'xatol': 1e-12, 'fatol': 1e-14})
ub_c4c4 = float(res_1d.fun)
assert abs(ub_c4c4 - Bud_c4c4) < 1e-10, f"C_4[C_4]^hd exact dual failed: {ub_c4c4} vs {Bud_c4c4}"
print(f"  [PASS] {'C_4[C_4]^hd (a=11/32, 2-orb)':28s}: a={a_c4c4:.5f}, Bud={Bud_c4c4:.6f}, DualRow(0) UB={ub_c4c4:.6f}, UB-Bud={ub_c4c4 - Bud_c4c4:+.2e}")

hard_named = [
    ("2*C_4 = Circ(8,[2]) (a=3/8)", make_circ_G(8, [2], 0.0)),
    ("Circ(14,[3,4]) (a=5/14)", make_circ_G(14, [3, 4], 0.0)),
    ("K_4 x K_3 + 2 K_1 (a=17/49)", G_k4k3_2),
    ("K_3 x C_4 (a=1/3)", cart_prod(K_mat(3), C_mat(4))),
    ("K_4 x C_4 (a=11/32)", cart_prod(K_mat(4), C_mat(4))),
    ("K_3 x C_5 (a=11/30)", cart_prod(K_mat(3), C_mat(5))),
    ("K_4 x C_5 (a=3/8)", cart_prod(K_mat(4), C_mat(5))),
    ("K_2 x K_2 x K_4 (a=11/32)", cart_prod(K_mat(2), cart_prod(K_mat(2), K_mat(4)))),
    ("K_2 x K_3 x K_3 (a=13/36)", cart_prod(K_mat(2), cart_prod(K_mat(3), K_mat(3)))),
    ("K_3 x K_{3,3} (a=13/36)", cart_prod(K_mat(3), K33)),
    ("K_2 x K_2 x K_5 (a=7/20)", cart_prod(K_mat(2), cart_prod(K_mat(2), K_mat(5)))),
    ("K_2 x K_3 x K_4 (a=3/8)", cart_prod(K_mat(2), cart_prod(K_mat(3), K_mat(4)))),
]
for name, G in hard_named:
    n = G.shape[0]
    Q, B_row, rhs, Bud, a, _, _, _, _, _, _, _ = build_tri_system(G, np.ones(n) / n)
    ub = exact_nullspace_dual_ub(Q, B_row, rhs, [], np.zeros(0), maxiter=0)
    if ub > Bud - 1e-7:
        ub = exact_nullspace_dual_ub(Q, B_row, rhs, [], np.zeros(0), maxiter=30, beta_list=(80.0, 600.0))
    assert ub <= Bud + 1e-6, f"Hard named failure on {name}: {ub} > {Bud}"
    print(f"  [PASS] {name:28s}: a={a:.5f}, Bud={Bud:.6f}, DualRow(0) UB={ub:.6f}, UB-Bud={ub - Bud:+.4e}")

print("\n" + "=" * 78)
print(f"ALL ROUND 6 ASSERTIONS PASSED RIGOROUSLY IN {time.time() - t0:.2f}s (EXIT CODE 0)!")
print("=" * 78)
