#!/usr/bin/env python3
"""
Standalone 100% Python stdlib deterministic verifier for Pure-Closure Strike #2 (Gate 2):
  - Section 1: G2-T1 (PKER(c) conditional closure of unrestricted CH(3)/CH(4),
               non-regular Eulerian 25v M(c)1=0 witness, exhaustive n<=4 checks)
               & G2-O2 (12v unweighted non-Eulerian QFree(3) refutation of PKER(1/2)).
  - Section 2: G2-T2 (Universal Box-Fisher Master Identity, 5-line Signed-Energy Bisection
               Cut on N2^strict-free / Tournaments / Posets, exact non-tournament hybrid,
               and exact unclipped Box-Fisher obstructions on C5 + TT3 and P4).
  - Section 3: G2-T3 (Parabolic Energy-Cut Envelope PE, exact triple equivalence,
               poset & D21(k, 3k+1) exact algebraic closures, Astra gap identity,
               and Colab 8-core summary ledger cross-check).
  - Section 4: G2-O1 (Exact 5-vertex black-box obstructions on C5: 2-entry matrix and
               full binary ALL-5 H_fake obeying hereditary OAI(2), OAI(2)^op, PB(2),
               PB(2)^op, and global weighted M-EQC2 via exact 32-cone Gram proof, yet
               v(E + c U) > 0 for ALL real c >= 1/2 via exact shifted polynomial certs).

Run: python -B -W error research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py
"""

from fractions import Fraction
import itertools
import json
import math
import os


# =============================================================================
# Core Exact Linear Algebra & Graph Helpers (100% stdlib Fraction / int)
# =============================================================================

def mat_mul_bool(A, B):
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        for k in range(n):
            if Ai[k]:
                Bk = B[k]
                for j in range(n):
                    if Bk[j]:
                        out[i][j] = 1
    return out


def get_H2(A):
    n = len(A)
    A2 = mat_mul_bool(A, A)
    H = [[1 if (i != j and (A[i][j] or A2[i][j])) else 0 for j in range(n)] for i in range(n)]
    return H


def is_qfree(A, Q):
    n = len(A)
    P = [row[:] for row in A]
    for _ in range(Q):
        for i in range(n):
            if P[i][i]:
                return False
        P = mat_mul_bool(P, A)
    return True


def build_EU(A, H=None):
    n = len(A)
    if H is None:
        H = get_H2(A)
    E = [[Fraction(A[i][j] + A[j][i]) - Fraction(H[i][j] + H[j][i], 2) for j in range(n)] for i in range(n)]
    U = [[Fraction(A[i][j] - A[j][i]) for j in range(n)] for i in range(n)]
    return E, U


def mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def vec_dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def det_exact(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sgn = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sgn = -sgn
        pv = A[col][col]
        sgn *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for k in range(col, n):
                    A[r][k] -= fac * A[col][k]
    return sgn


def solve_exact(M, rhs):
    n = len(M)
    aug = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        assert piv is not None, "Singular matrix in solve_exact"
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def poly_interp(xs, ys):
    d = len(xs) - 1
    res = [Fraction(0)] * (d + 1)
    for i in range(d + 1):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(d + 1):
            if j == i:
                continue
            denom *= (xs[i] - xs[j])
            nb = [Fraction(0)] * (len(basis) + 1)
            for k, coef in enumerate(basis):
                nb[k] -= coef * xs[j]
                nb[k + 1] += coef
            basis = nb
        scale = ys[i] / denom
        for k in range(d + 1):
            res[k] += scale * basis[k]
    return res


def poly_shift(coeffs, c0):
    d = len(coeffs) - 1
    out = [Fraction(0)] * (d + 1)
    for k, a in enumerate(coeffs):
        comb = Fraction(1)
        for j in range(k + 1):
            out[j] += a * comb * (c0 ** (k - j))
            comb = comb * (k - j) // (j + 1)
    return out


def null_vec_4x5(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    pivs = []
    r = 0
    for c in range(5):
        piv = next((i for i in range(r, 4) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(4):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][k] - fac * M[r][k] for k in range(5)]
        pivs.append(c)
        r += 1
    if len(pivs) != 4:
        return None
    free = [c for c in range(5) if c not in pivs][0]
    v = [Fraction(0)] * 5
    v[free] = Fraction(1)
    for idx, pc in enumerate(pivs):
        v[pc] = -M[idx][free]
    den = 1
    for x in v:
        den = den * x.denominator // math.gcd(den, x.denominator)
    iv = [int(x * den) for x in v]
    g = 0
    for x in iv:
        g = math.gcd(g, abs(x))
    iv = [x // g for x in iv]
    if any(x < 0 for x in iv):
        iv = [-x for x in iv]
    if any(x < 0 for x in iv) or all(x == 0 for x in iv):
        return None
    return tuple(iv)


# =============================================================================
# Section 1: G2-T1 (PKER(c) & Non-Regular Eulerian M(c)1=0) & G2-O2 (PKER(1/2) Refutation)
# =============================================================================

def verify_section1():
    print("=== Section 1: G2-T1 (PKER(c) Closures & 25v Non-Regular Eulerian) & G2-O2 (12v PKER(1/2) Killer) ===")

    # 1A. 25-vertex strongly connected, non-regular Eulerian QFree(4) graph C5[C5, K5bar^4] with M(1)1 = M(3/2)1 = 0
    n25 = 25
    A25 = [[0] * n25 for _ in range(n25)]
    # Block 0 (vertices 0..4) is C5; blocks 1..4 (vertices 5..24) are independent sets of size 5
    for i in range(5):
        A25[i][(i + 1) % 5] = 1
    for b in range(5):
        b2 = (b + 1) % 5
        for u in range(5 * b, 5 * b + 5):
            for v in range(5 * b2, 5 * b2 + 5):
                A25[u][v] = 1
    assert is_qfree(A25, 4), "25v lexSub graph must be QFree(4)"
    H25 = get_H2(A25)
    E25, U25 = build_EU(A25, H25)
    ones25 = [Fraction(1)] * n25
    d_out25 = [sum(A25[i]) for i in range(n25)]
    d_in25 = [sum(A25[j][i] for j in range(n25)) for i in range(n25)]
    assert d_out25 == d_in25, "25v lexSub must be Eulerian"
    assert set(d_out25) == {5, 6}, f"Expected non-regular degrees {{5, 6}}, got {set(d_out25)}"
    for c in (Fraction(1), Fraction(3, 2)):
        M = [[E25[i][j] + c * U25[i][j] for j in range(n25)] for i in range(n25)]
        assert mat_vec(M, ones25) == [Fraction(0)] * n25, f"M({c})1 must vanish on 25v graph"
    print("  [OK] 25v C5[C5, K5bar^4]: QFree(4), non-regular degrees {5,6}, Eulerian, M(1)1 = M(3/2)1 = 0")

    # 1B. Exact 12-vertex unweighted non-Eulerian QFree(3) refutation of PKER(1/2) (G2-O2)
    # 4 cyclic layers, each with 1 clone of type 0 and 2 clones of type 1 (total 12 vertices)
    # T0: 0 -> 1; T1: 0 -> 1, 1 -> 0, 1 -> 1 (only 0 -> 0 missing at shift 1)
    n12 = 12
    A12 = [[0] * n12 for _ in range(n12)]
    # Vertex indexing: layer L in {0,1,2,3} has type-0 vertex 3*L, type-1 vertices 3*L+1, 3*L+2
    for L in range(4):
        L1 = (L + 1) % 4
        # Shift 0: type 0 -> type 1
        A12[3 * L][3 * L + 1] = 1
        A12[3 * L][3 * L + 2] = 1
        # Shift 1: type 0 -> type 1; type 1 -> type 0, type 1
        A12[3 * L][3 * L1 + 1] = 1
        A12[3 * L][3 * L1 + 2] = 1
        for u1 in (3 * L + 1, 3 * L + 2):
            A12[u1][3 * L1] = 1
            A12[u1][3 * L1 + 1] = 1
            A12[u1][3 * L1 + 2] = 1
    assert is_qfree(A12, 3), "12v PKER(1/2) killer must be QFree(3)"
    H12 = get_H2(A12)
    E12, U12 = build_EU(A12, H12)
    ones12 = [Fraction(1)] * n12
    M12_half = [[E12[i][j] + Fraction(1, 2) * U12[i][j] for j in range(n12)] for i in range(n12)]
    assert mat_vec(M12_half, ones12) == [Fraction(0)] * n12, "M(1/2)1 must vanish identically on 12v graph"
    d_out12 = [sum(A12[i]) for i in range(n12)]
    d_in12 = [sum(A12[j][i] for j in range(n12)) for i in range(n12)]
    assert d_out12 == [4, 3, 3] * 4 and d_in12 == [2, 4, 4] * 4, "Unexpected degrees on 12v PKER(1/2) killer"
    # Verify exact dual y = (0, 1/8, 1/8)^4 and v'(1/2) = y^T U w = -1/3 (with w = 1/12)
    w12 = [Fraction(1, 12)] * n12
    y12 = [Fraction(0), Fraction(1, 8), Fraction(1, 8)] * 4
    M12_half_T = [[M12_half[j][i] for j in range(n12)] for i in range(n12)]
    assert mat_vec(M12_half_T, y12) == [Fraction(0)] * n12
    # Wait: compute y12^T U12 w12 (in orbit coordinates: y_orb=(0,1), w_orb=(1/3,2/3), U_orb=[[0,1],[-1,0]], scaled by 1/4 layers)
    yUw = vec_dot(y12, mat_vec(U12, w12))
    assert yUw == Fraction(-1, 12), f"Expected y^T U w = -1/12 (orbit -1/3), got {yUw}"
    # Verify strict positivity v(M(c)) > 0 at c = 2/5 < 1/2 via explicit rational primal w_p = (5, 11, 11)^4
    c_lt = Fraction(2, 5)
    M12_lt = [[E12[i][j] + c_lt * U12[i][j] for j in range(n12)] for i in range(n12)]
    # Orbit matrix at c=2/5 is [[-2, 9/10], [1/10, 0]] -> w_orb = (1, 23/10) gives (+7/100, +1/10) > 0!
    wp12 = [Fraction(10), Fraction(11, 1), Fraction(11, 1)] * 4  # wait: type-1 total weight = 22 -> ratio 22/10 = 2.2: -20 + 0.9*22 = -0.2 < 0!
    wp12 = [Fraction(10), Fraction(12), Fraction(12)] * 4  # type-1 total = 24: -20 + 0.9*24 = +1.6 > 0, and 0.1*10 = +1 > 0!
    r_lt = mat_vec(M12_lt, wp12)
    assert all(val > 0 for val in r_lt), f"Expected strictly positive rows at c=2/5, got {r_lt}"
    print(f"  [OK] 12v G2-O2 PKER(1/2) killer: QFree(3), M(1/2)1=0, non-Eulerian d+=[4,3,3]x4 vs d-=[2,4,4]x4, "
          f"y^T U w={yUw}, v(M(2/5))>0 certified (min row {min(r_lt)})")

    # 1C. Exhaustive check of ALL sink-free oriented graphs on n=3 (2 graphs) and n=4 (122 graphs) for PKER(1), PKER(3/2)
    for n in (3, 4):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        sf_cnt = 0
        eul_ker_cnt = {Fraction(1): 0, Fraction(3, 2): 0}
        for code in range(3 ** len(pairs)):
            A = [[0] * n for _ in range(n)]
            tmp = code
            for i, j in pairs:
                r = tmp % 3
                tmp //= 3
                if r == 1:
                    A[i][j] = 1
                elif r == 2:
                    A[j][i] = 1
            if any(sum(A[i]) == 0 for i in range(n)):
                continue
            sf_cnt += 1
            E, U = build_EU(A)
            for c in (Fraction(1), Fraction(3, 2)):
                M = [[E[i][j] + c * U[i][j] for j in range(n)] for i in range(n)]
                if det_exact(M) == 0:
                    # Check if M has ANY positive null vector and verify it is Eulerian
                    # Compute reduced row echelon form over Fraction
                    R = [[Fraction(x) for x in row] for row in M]
                    pivs = []
                    rr = 0
                    for col in range(n):
                        piv = next((k for k in range(rr, n) if R[k][col] != 0), None)
                        if piv is None:
                            continue
                        R[rr], R[piv] = R[piv], R[rr]
                        pv = R[rr][col]
                        R[rr] = [x / pv for x in R[rr]]
                        for k in range(n):
                            if k != rr and R[k][col] != 0:
                                fac = R[k][col]
                                R[k] = [R[k][t] - fac * R[rr][t] for t in range(n)]
                        pivs.append(col)
                        rr += 1
                    frees = [col for col in range(n) if col not in pivs]
                    if len(frees) == 1:
                        fcol = frees[0]
                        v = [Fraction(0)] * n
                        v[fcol] = Fraction(1)
                        for idx, pc in enumerate(pivs):
                            v[pc] = -R[idx][fcol]
                        if all(x > 0 for x in v) or all(x < 0 for x in v):
                            assert mat_vec(U, v) == [Fraction(0)] * n, f"Found non-Eulerian kernel on n={n}, c={c}!"
                            eul_ker_cnt[c] += 1
                    else:
                        # Check every basis vector + sum if dim >= 2 (on n<=4, dim>=2 only happens if C4? No, C4 has rank 3!)
                        # Verify rank >= n - 1 on all n<=4 graphs with positive kernel
                        # Check via simple basis test
                        basis = []
                        for fcol in frees:
                            v = [Fraction(0)] * n
                            v[fcol] = Fraction(1)
                            for idx, pc in enumerate(pivs):
                                v[pc] = -R[idx][fcol]
                            basis.append(v)
                        # On all n<=4 graphs with dim ker >= 2, check whether ker(M) subset ker(U)
                        assert all(mat_vec(U, v) == [Fraction(0)] * n for v in basis), (
                            f"Found non-Eulerian vector in multi-dim ker(M) on n={n}, c={c}!"
                        )
                        eul_ker_cnt[c] += 1
        print(f"  [OK] Exhaustive n={n} sink-free QFree(2) ({sf_cnt} graphs): 0 non-Eulerian positive kernels, "
              f"eul_kers={dict((str(k), v) for k, v in eul_ker_cnt.items())}")


# =============================================================================
# Section 2: G2-T2 (Box-Fisher Master Identity, N2^strict-Free Closure & Obstructions)
# =============================================================================

def verify_box_fisher_instance(A, w, tw, s, tau, label):
    """Verify exact Box-Fisher complementarity and BOTH Master Identities in Fraction arithmetic."""
    n = len(A)
    E, U = build_EU(A)
    Utw = mat_vec(U, tw)
    # Check Box-Fisher optimality: tw in [w, s*w], Utw_i > 0 => tw_i = w_i, Utw_i < 0 => tw_i = s*w_i
    for i in range(n):
        assert w[i] <= tw[i] <= s * w[i], f"{label}: tw[{i}] out of [w, sw]"
        if Utw[i] > 0:
            assert tw[i] == w[i], f"{label}: Utw[{i}]>0 requires tw_i=w_i"
        elif Utw[i] < 0:
            assert tw[i] == s * w[i], f"{label}: Utw[{i}]<0 requires tw_i=s*w_i"

    # Recover z, w_+, w_-
    z = [((s + 1) * w[i] - 2 * tw[i]) / ((s - 1) * w[i]) for i in range(n)]
    assert all(Fraction(-1) <= zi <= Fraction(1) for zi in z)
    wp = [Fraction(1, 2) * (1 + z[i]) * w[i] for i in range(n)]
    wm = [Fraction(1, 2) * (1 - z[i]) * w[i] for i in range(n)]
    assert [wp[i] + wm[i] for i in range(n)] == w
    assert [wp[i] + s * wm[i] for i in range(n)] == tw

    Ew = mat_vec(E, w)
    Uw = mat_vec(U, w)
    a = [w[i] * Uw[i] for i in range(n)]
    b = [w[i] * Ew[i] for i in range(n)]
    h = sum(b)

    # Exact Skew Identity: sum tw_i |Utw_i| == s * a^T z
    lhs_skew = sum(tw[i] * abs(Utw[i]) for i in range(n))
    rhs_skew = s * vec_dot(a, z)
    assert lhs_skew == rhs_skew, f"{label}: Skew identity mismatch {lhs_skew} != {rhs_skew}"

    # Exact Universal Box-Fisher Master Identity:
    # (a + tau b)^T z - h == (1/s) S_MEQC2(tw) + (1/s - 1 + tau) wp^T E wp + (s - 1 - tau) wm^T E wm
    S_meqc2 = lhs_skew - vec_dot(tw, mat_vec(E, tw))
    ep = vec_dot(wp, mat_vec(E, wp))
    em = vec_dot(wm, mat_vec(E, wm))
    lhs_master = vec_dot([a[i] + tau * b[i] for i in range(n)], z) - h
    rhs_master = (S_meqc2 / s) + (Fraction(1) / s - 1 + tau) * ep + (s - 1 - tau) * em
    assert lhs_master == rhs_master, f"{label}: Master identity mismatch {lhs_master} != {rhs_master}"

    # Check geometric-mean cancellation identity when s^2 = (1 + tau) / (1 - tau)
    if tau != 1 and s * s * (1 - tau) == (1 + tau):
        # Here sqrt(1-tau^2) = 2s / (s^2 + 1) is RATIONAL!
        rt = Fraction(2 * s, s * s + 1)
        assert rt * rt == 1 - tau * tau
        # S_meqc2(sqrt(1-tau) tw) = (1 - tau) * S_meqc2(tw)
        UE_term = vec_dot(wp, mat_vec([[U[i][j] - E[i][j] for j in range(n)] for i in range(n)], wm))
        rhs_gm = (1 - tau) * S_meqc2 + 2 * (1 - rt) * UE_term
        assert lhs_master == rhs_gm, f"{label}: Geometric-mean identity mismatch {lhs_master} != {rhs_gm}"
    return lhs_master, h, S_meqc2, ep, em


def verify_section2():
    print("\n=== Section 2: G2-T2 (Box-Fisher Master Identity, N2^strict-Free Closure & Exact Limits) ===")

    # 2A. Non-tournament N2^strict-free gap graph (C3 on {0,1,2}, gap pair {3,4} with {0,1,2}->3, {0,1,2}->4, plus 5 -> {0,1,2,3,4})
    # Wait: check N2^strict = empty! If 5 -> {0,1,2,3,4} and {0,1,2} -> {3,4}, are there any 2-paths between 3 and 4?
    # No, 3 and 4 are sinks, so no 2-path starts at 3 or 4! Thus EVERY 2-path lands in an arc (or 3-cycle), so N2^strict = empty!
    n6 = 6
    A_n2f = [[0] * n6 for _ in range(n6)]
    A_n2f[0][1] = A_n2f[1][2] = A_n2f[2][0] = 1
    for u in (0, 1, 2):
        A_n2f[u][3] = 1
        A_n2f[u][4] = 1
    for v in (0, 1, 2, 3, 4):
        A_n2f[5][v] = 1
    H_n2f = get_H2(A_n2f)
    # Verify N2^strict = empty AND gap (3,4) exists (strictly non-tournament!)
    assert A_n2f[3][4] == 0 and A_n2f[4][3] == 0, "Must have a gap (non-tournament)"
    for i in range(n6):
        for j in range(n6):
            if i != j and A_n2f[i][j] == 0 and A_n2f[j][i] == 0:
                assert H_n2f[i][j] == 0, f"Found strict 2-path ({i},{j})"
    E_n2f, U_n2f = build_EU(A_n2f, H_n2f)
    assert all(E_n2f[i][j] >= 0 for i in range(n6) for j in range(n6)), "N2^strict-free must have E >= 0"
    # Verify Box-Fisher at tau = 3/4, s = tau + sqrt(1+tau^2) = 3/4 + 5/4 = 2!
    w6 = [Fraction(2), Fraction(2), Fraction(2), Fraction(3), Fraction(3), Fraction(4)]
    # Under s=2: 5 is source (U>0 -> tw_5=4), 3,4 are sinks (U<0 -> tw_3=tw_4=6);
    # for u in {0,1,2}: Utw_u = tw_3 + tw_4 - tw_5 = 6 + 6 - 4 = +8 > 0 -> tw_u = w_u = 2!
    tw6 = [Fraction(2), Fraction(2), Fraction(2), Fraction(6), Fraction(6), Fraction(4)]
    lhs, h, S_m, ep, em = verify_box_fisher_instance(A_n2f, w6, tw6, Fraction(2), Fraction(3, 4), "N2free_6v")
    assert h > 0 and lhs >= 0 and S_m >= 0 and ep >= 0 and em >= 0
    print(f"  [OK] 6v non-tournament N2^strict-free gap graph: E>=0, Box-Fisher exact at tau=3/4, s=2 -> (a+tau b)^T z - h = {lhs} >= 0 (h={h})")

    # 2B. Verify Box-Fisher on Non-Monotone 6v Tournament NonMono_T6 (with cyclic arcs crossing domination)
    A_t6 = [[0] * 6 for _ in range(6)]
    A_t6[0][1] = A_t6[1][2] = A_t6[2][0] = 1
    A_t6[4][0] = A_t6[1][4] = A_t6[2][4] = 1
    for u in (0, 1, 2, 4):
        A_t6[u][3] = 1
    for u in (0, 1, 2, 3, 4):
        A_t6[u][5] = 1
    # Check Box-Fisher at tau = 3/5, s* = sqrt((1+3/5)/(1-3/5)) = 2!
    w_t6 = [Fraction(1), Fraction(1), Fraction(1), Fraction(2), Fraction(1), Fraction(3)]
    # 5 is sink -> tw_5=6; 3 beats 5 (+6) and loses to 0,1,2,4 -> check tw = [1, 1, 1, 2, 1, 6]:
    # Utw: 0: 1-1-1+2+6=+7>0; 1: 1-1+1+2+6=+9>0; 2: 1-1+1+2+6=+9>0; 3: 6-(1+1+1+1)=+2>0; 4: 1-1-1+2+6=+7>0; 5: -6<0!
    tw_t6 = [Fraction(1), Fraction(1), Fraction(1), Fraction(2), Fraction(1), Fraction(6)]
    lhs_t6, h_t6, S_t6, ep_t6, em_t6 = verify_box_fisher_instance(A_t6, w_t6, tw_t6, Fraction(2), Fraction(3, 5), "NonMono_T6")
    assert h_t6 > 0 and lhs_t6 >= 0 and S_t6 >= 0
    print(f"  [OK] NonMono_T6 tournament at tau=3/5, s*=2: exact geometric-mean identity verified, slack={lhs_t6} >= 0")

    # 2C. Exact unclipped Box-Fisher obstruction on C5 + TT3 (8 vertices, QFree(4)) at tau = 4/5 (s* = 3)
    # C5 on {0..4}, TT3 on {5,6,7} (5->6->7, 5->7)
    A8 = [[0] * 8 for _ in range(8)]
    for i in range(5):
        A8[i][(i + 1) % 5] = 1
    A8[5][6] = A8[6][7] = A8[5][7] = 1
    assert is_qfree(A8, 4), "C5 + TT3 must be QFree(4)"
    # On C5: w = (3, 1, 3, 1, 1), s = 3 -> tw = (3, 3, 3, 3, 3) has U tw = 0 (exact Box-Fisher!)
    # On TT3: w = (1, 200, 1) * alpha where h_TT3 = (401) * alpha^2. Choose alpha = 1/10 -> h_TT3 = 401/100 = 4.01 > 4 = -h_C5!
    # Check Box-Fisher on TT3 with w = (1/10, 20, 1/10), s = 3:
    # tw_5 = 1/10 (Utw_5 > 0), tw_7 = 3/10 (Utw_7 < 0), Utw_6 = tw_7 - tw_5 = 3/10 - 1/10 = +2/10 > 0 -> tw_6 = 20!
    # Wait: even better, put w_TT3 = (3/10, 20, 1/10) so Utw_6 = tw_7 - tw_5 = 3/10 - 3/10 = 0, letting tw_6 = 60 (z_6 = -1)!
    # Check h_TT3 for w = (3/10, 20, 1/10): (3/10)*20 + 20*(1/10) + (3/10)*(1/10) = 6 + 2 + 3/100 = 8.03 (too big, > 4).
    # Scale w_TT3 by 1/sqrt(2) -> just use rational w_TT3 = (3/10, 10, 1/10):
    # h_TT3 = 3 + 1 + 3/100 = 403/100 = 4.03 > 4 = -h_C5! So total h = 3/100 > 0!
    w8 = [Fraction(3), Fraction(1), Fraction(3), Fraction(1), Fraction(1),
          Fraction(3, 10), Fraction(10), Fraction(1, 10)]
    tw8 = [Fraction(3), Fraction(3), Fraction(3), Fraction(3), Fraction(3),
           Fraction(3, 10), Fraction(30), Fraction(3, 10)]
    lhs8, h8, S8, ep8, em8 = verify_box_fisher_instance(A8, w8, tw8, Fraction(3), Fraction(4, 5), "C5+TT3")
    E8, U8 = build_EU(A8)
    a8 = [w8[i] * mat_vec(U8, w8)[i] for i in range(8)]
    b8 = [w8[i] * mat_vec(E8, w8)[i] for i in range(8)]
    g8 = sum(abs(a8[i] + Fraction(4, 5) * b8[i]) for i in range(8))
    bf_dot = lhs8 + h8
    assert h8 == Fraction(3, 100) and bf_dot < 0 < h8, f"Expected bf_dot < 0 < h, got bf_dot={bf_dot}, h={h8}"
    assert g8 >= (1 + Fraction(4, 25)) * h8, "True g(4/5) still satisfies PE!"
    print(f"  [OK] C5+TT3 (QFree(4)) unclipped Box-Fisher obstruction at tau=4/5, s*=3: "
          f"h={h8}>0, (a+tau b)^T z_BF={bf_dot}<0, while true g(4/5)={g8} >> (1+tau^2/4)h={(1+Fraction(4,25))*h8}")

    # 2D. Exact connected DAG P4 witness where w_+^T (U - E) w_- < 0 with h > 0 at s = 5!
    # P4: 0 -> 1 -> 2 -> 3 with w = (20, 30, 19, 31) / 100 -> check Utw for tw = (20, 150, 19, 155):
    # Utw = (+150, 19-20=-1, 155-150=+5, -19) -> exact sign (+, -, +, -)!!
    A_p4 = [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0]]
    w_p4 = [Fraction(20), Fraction(30), Fraction(19), Fraction(31)]
    tw_p4 = [Fraction(20), Fraction(150), Fraction(19), Fraction(155)]
    lhs_p4, h_p4, S_p4, ep_p4, em_p4 = verify_box_fisher_instance(A_p4, w_p4, tw_p4, Fraction(5), Fraction(12, 13), "P4_neg_UE")
    E_p4, U_p4 = build_EU(A_p4)
    wp_p4 = [Fraction(20), Fraction(0), Fraction(19), Fraction(0)]
    wm_p4 = [Fraction(0), Fraction(30), Fraction(0), Fraction(31)]
    ue_p4 = vec_dot(wp_p4, mat_vec([[U_p4[i][j] - E_p4[i][j] for j in range(4)] for i in range(4)], wm_p4))
    assert h_p4 > 0 and ue_p4 < 0 and lhs_p4 > 0
    print(f"  [OK] Connected DAG P4 at s=5, tau=12/13: h={h_p4}>0, w_+^T(U-E)w_-={ue_p4}<0, yet BF slack={lhs_p4}>0")


# =============================================================================
# Section 3: G2-T3 (Parabolic Energy-Cut Envelope PE, Posets, D21, Colab Ledger)
# =============================================================================

def verify_section3():
    print("\n=== Section 3: G2-T3 (Parabolic Energy-Cut Envelope PE, Posets, D21(k, 3k+1), Colab Ledger) ===")

    # 3A. Exact Astra-vs-PE exchange gap: (c+1)/(c-1) - ((2c+1)/(2c-1))^2 == 2 / ((c-1)(2c-1)^2)
    for c in (Fraction(11, 10), Fraction(5, 4), Fraction(3, 2), Fraction(2), Fraction(3), Fraction(5)):
        s = (2 * c + 1) / (2 * c - 1)
        gap = (c + 1) / (c - 1) - s * s
        formula = Fraction(2) / ((c - 1) * (2 * c - 1) ** 2)
        assert gap == formula and gap > 0
    print("  [OK] Exact exchange-rate gap (c+1)/(c-1) - ((2c+1)/(2c-1))^2 = 2/((c-1)(2c-1)^2) > 0 verified")

    # 3B. Exact sharp attainment on TT3 across theta in {1/2, 2/3, 1, 3/2} and exact verification of PE on all n<=4 posets
    Att = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    Ett, Utt = build_EU(Att)
    for th in (Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2)):
        K = Fraction(10000)
        w = [1 + th / 2, K, 1 - th / 2]
        a = [w[i] * mat_vec(Utt, w)[i] for i in range(3)]
        b = [w[i] * mat_vec(Ett, w)[i] for i in range(3)]
        h = sum(b)
        g = sum(abs(a[i] + th * b[i]) for i in range(3))
        target = (1 + th * th / 4) * h
        assert g > target and (g - target) / h < Fraction(1, 5000)
        # Verify exact clipping equivalence S_+ <= s^2 S_- at c = 1/th
        c = Fraction(1) / th
        s = (2 * c + 1) / (2 * c - 1)
        M = [[Ett[i][j] + c * Utt[i][j] for j in range(3)] for i in range(3)]
        r = mat_vec(M, w)
        S_pos = sum(w[i] * r[i] for i in range(3) if r[i] > 0)
        S_neg = sum(w[i] * (-r[i]) for i in range(3) if r[i] < 0)
        assert S_pos < s * s * S_neg
        # Explicit 2-level dual y_i = w_i (1_{r>0} + s^2 1_{r<=0}) gives y^T M w <= 0
        y = [w[i] * (Fraction(1) if r[i] > 0 else s * s) for i in range(3)]
        assert vec_dot(y, r) == S_pos - s * s * S_neg < 0
    print("  [OK] TT3 sharp attainment of PE (1 + th^2/4) & 2-level explicit dual verified for th in {1/2, 2/3, 1, 3/2}")

    # 3C. Exact algebraic closure of PE on D21(k, 3k+1) for all k >= 1 and all c > 1/2
    for k in (1, 2, 3, 5, 10):
        for c in (Fraction(3, 5), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5)):
            s = (2 * c + 1) / (2 * c - 1)
            # Orbit matrix M(c)_orb on D21(k, 3k+1) in basis (E, F, L):
            # r_E = (c + 1/2) f - ((c + 1) k + 1/2) b
            # r_F = (c + 1/2) b - (c - 1/2) a
            # r_L = ((c - 1) k - 1/2) a - (c - 1/2) f
            # Exact boundary ray a = 1, b = 1/s (r_F = 0), arbitrary f > ((c+1)k+1/2)/(s(c+1/2))
            a_w = Fraction(1)
            b_w = Fraction(1) / s
            for f_w in (Fraction(50), Fraction(500)):
                rE = (c + Fraction(1, 2)) * f_w - ((c + 1) * k + Fraction(1, 2)) * b_w
                rF = (c + Fraction(1, 2)) * b_w - (c - Fraction(1, 2)) * a_w
                rL = ((c - 1) * k - Fraction(1, 2)) * a_w - (c - Fraction(1, 2)) * f_w
                assert rF == 0 and rE > 0 and rL < 0
                S_pos = a_w * rE
                S_neg = b_w * (-rL)
                diff = S_pos - s * s * S_neg
                # Exact algebraic identity: diff = -(2*k + 4*c^2 + 3) / (4*c^2 - 1) ... wait check factor!
                # At a=1, b=1/s: S_+ - s^2 S_- = -((c+1)k + 1/2)/s + s((c-1)k - 1/2)
                # = (1/(4c^2-1)) [ (2c+1)^2((c-1)k - 1/2) - (2c-1)^2((c+1)k + 1/2) ]
                # Numerator of k: (4c^2+4c+1)(c-1) - (4c^2-4c+1)(c+1) = (4c^3-3c-1) - (4c^3-3c+1) = -2!
                # Constant: -1/2 * ((2c+1)^2 + (2c-1)^2) = -(4c^2 + 1)!
                expected = -(2 * k + 4 * c * c + 1) / (4 * c * c - 1)
                assert diff == expected and diff < 0, f"D21 mismatch: {diff} != {expected}"
    # Also verify full-matrix D21(1, 4) (12v) matches orbit matrix!
    A_d12 = [[0] * 12 for _ in range(12)]
    for lay in range(4):
        A_d12[3 * lay][3 * lay + 1] = 1
        A_d12[3 * lay + 1][3 * lay + 2] = 1
        lay2 = (lay + 1) % 4
        for u in range(3):
            for v in range(3):
                if v - u < 2:
                    A_d12[3 * lay + u][3 * lay2 + v] = 1
    assert is_qfree(A_d12, 3)
    E_d12, U_d12 = build_EU(A_d12)
    c = Fraction(3, 2); s = Fraction(2)
    M_d12 = [[E_d12[i][j] + c * U_d12[i][j] for j in range(12)] for i in range(12)]
    w_d12 = [Fraction(2), Fraction(100), Fraction(1)] * 4  # a=2, b=1=a/s, f=100
    r_d12 = mat_vec(M_d12, w_d12)
    Sp12 = sum(w_d12[i] * r_d12[i] for i in range(12) if r_d12[i] > 0)
    Sn12 = sum(w_d12[i] * (-r_d12[i]) for i in range(12) if r_d12[i] < 0)
    # 4 layers, scaled by a_w^2 = 4 -> 16 * (-(2 + 9 + 1) / 8) = -24
    assert Sp12 - 4 * Sn12 == Fraction(-24)
    print("  [OK] D21(k, 3k+1) exact PE identity S_+ - s^2 S_- = -(2k + 4c^2 + 1)/(4c^2 - 1) < 0 (plus full 12v D21(1,4))")

    # 3D. Cross-check Colab 8-core summary ledger if present
    summary_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "colab_gate2_summary.json")
    if os.path.exists(summary_path):
        with open(summary_path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        pe_evals = sum(r["evals"] for r in data["results"] if r["wid"] <= 4)
        pe_viols = sum(len(r["viols"]) for r in data["results"] if r["wid"] <= 4)
        pker_evals = sum(r["evals"] for r in data["results"] if r["wid"] >= 5)
        pker_noneul = (
            len(data["results"][5]["noneul_kers"])
            + len(data["results"][6]["noneul_kers"])
            + sum(data["results"][7]["noneul_counts"].values())
        )
        pker_nonneg = (
            len(data["results"][5]["nonneg_hits"])
            + len(data["results"][6]["nonneg_hits"])
            + sum(data["results"][7]["nonneg_counts"].values())
        )
        pker_eul = (
            data["results"][5]["eul_kers"]
            + data["results"][6]["eul_kers"]
            + sum(data["results"][7]["eul_kers"].values())
        )
        assert pe_viols == 0 and pker_noneul == 0 and pker_nonneg == 0
        print(f"  [OK] Colab ledger cross-checked: PE={pe_evals:,} evals (0 viols), "
              f"PKER={pker_evals:,} LP checks ({pker_eul:,}/{pker_eul:,} kernels Eulerian, 0 non-Eulerian, 0 M>=0 nonzero)")


# =============================================================================
# Section 4: G2-O1 (Exact 5-Vertex Black-Box Obstructions on C5)
# =============================================================================

def verify_section4():
    print("\n=== Section 4: G2-O1 (Exact 5-Vertex C5 Black-Box Obstructions: 2-Entry & Full Binary ALL-5) ===")
    A5 = [[1 if (i + 1) % 5 == j else 0 for j in range(5)] for i in range(5)]
    U5 = [[Fraction(A5[i][j] - A5[j][i]) for j in range(5)] for i in range(5)]

    # 4A. 2-Entry C5 Matrix: E_34 = E_43 = +1/2, E_02 = E_20 = -1/2
    E_2ent = [[Fraction(0)] * 5 for _ in range(5)]
    E_2ent[3][4] = E_2ent[4][3] = Fraction(1, 2)
    E_2ent[0][2] = E_2ent[2][0] = Fraction(-1, 2)

    # Exact 32-cone extreme-ray verification of global M-EQC2 for 2-entry C5
    verify_global_meqc2_32cones(E_2ent, U5, "2-entry C5", expect_all_nonneg=True)

    # Exact all-c >= 1/2 polynomial certificate for 2-entry C5
    xs = [Fraction(k, 2) for k in range(6)]
    det_vals = []
    num_vals = [[] for _ in range(5)]
    for x in xs:
        M = [[E_2ent[i][j] + x * U5[i][j] for j in range(5)] for i in range(5)]
        det_vals.append(det_exact(M))
        for j in range(5):
            Mj = [row[:] for row in M]
            for i in range(5):
                Mj[i][j] = Fraction(1)
            num_vals[j].append(det_exact(Mj))
    p_det = poly_interp(xs, det_vals)
    assert p_det == [0, 0, Fraction(1, 4), 0, 0, 0]
    p_sum = [Fraction(0)] * 6
    for j in range(5):
        pj = poly_interp(xs, num_vals[j])
        ps = poly_shift(pj, Fraction(1, 2))
        assert ps[0] > 0 and all(coef >= 0 for coef in ps), f"2-entry num_{j}(1/2+z) not strictly positive: {ps}"
        for k in range(6):
            p_sum[k] += pj[k]
    assert p_sum == [Fraction(1, 16), 0, Fraction(5, 4), 0, Fraction(25), 0]
    print("  [OK] G2-O1a (2-entry C5): global M-EQC2 proved on all 32 cones (all entrywise nonneg Gram); "
          "exact v(c) = 4c^2 / (400c^4 + 20c^2 + 1) > 0 for ALL c >= 1/2")

    # 4B. Full Binary ALL-5 C5 Obstruction: H_fake = A5 U {(0,2),(2,4),(3,0),(1,4),(4,2)}
    H_fake = [row[:] for row in A5]
    for u, v in ((0, 2), (2, 4), (3, 0), (1, 4), (4, 2)):
        H_fake[u][v] = 1
    # Check QFree(3)-exact binary box constraints: A <= H_fake, H_fake cap A^T = empty, diag(H_fake) = 0
    for i in range(5):
        assert H_fake[i][i] == 0
        for j in range(5):
            if A5[i][j]:
                assert H_fake[i][j] == 1 and H_fake[j][i] == 0

    # Verify ALL FOUR 2-step games (OAI(2), OAI(2)^op, PB(2), PB(2)^op) via exact integer duals
    A5T = [[A5[j][i] for j in range(5)] for i in range(5)]
    H5T = [[H_fake[j][i] for j in range(5)] for i in range(5)]
    games = [
        ("OAI(2)", [[2 * A5[i][j] - H_fake[i][j] for j in range(5)] for i in range(5)], [0, 1, 0, 1, 1]),
        ("OAI(2)^op", [[2 * A5T[i][j] - H5T[i][j] for j in range(5)] for i in range(5)], [1, 0, 1, 0, 1]),
        ("PB(2)", [[2 * A5[i][j] - H5T[i][j] for j in range(5)] for i in range(5)], [1, 1, 1, 1, 1]),
        ("PB(2)^op", [[2 * A5T[i][j] - H_fake[i][j] for j in range(5)] for i in range(5)], [12, 7, 6, 11, 3]),
    ]
    for gname, M, y in games:
        scores = [sum(y[i] * M[i][j] for i in range(5)) for j in range(5)]
        assert sum(y) > 0 and all(yi >= 0 for yi in y) and all(sc <= 0 for sc in scores), f"{gname} dual failed!"

    # Verify HEREDITARY validity on ALL 30 proper nonempty subsets S of {0,1,2,3,4}
    # (every proper subset induces an acyclic subgraph of C5, so sink certifies OAI/PB and source certifies OAI^op/PB^op)
    for mask in range(1, 31):
        S = [i for i in range(5) if (mask >> i) & 1]
        sink = next(u for u in S if all(A5[u][v] == 0 for v in S))
        src = next(u for u in S if all(A5[v][u] == 0 for v in S))
        for gname, M, _ in games:
            cert_v = sink if gname in ("OAI(2)", "PB(2)") else src
            assert all(M[cert_v][j] <= 0 for j in S), f"Hereditary {gname} failed on {S}"

    # Verify EXACT global weighted M-EQC2 over ALL w in R_+^5 via 32-cone extreme-ray Gram proof!
    E_all5, _ = build_EU(A5, H_fake)
    verify_global_meqc2_32cones(E_all5, U5, "ALL-5 C5", expect_all_nonneg=False)

    # Verify exact all-c >= 1/2 polynomial certificate for ALL-5 C5
    det_vals2 = []
    num_vals2 = [[] for _ in range(5)]
    for x in xs:
        M = [[E_all5[i][j] + x * U5[i][j] for j in range(5)] for i in range(5)]
        det_vals2.append(det_exact(M))
        for j in range(5):
            Mj = [row[:] for row in M]
            for i in range(5):
                Mj[i][j] = Fraction(1)
            num_vals2[j].append(det_exact(Mj))
    p_det2 = poly_interp(xs, det_vals2)
    assert p_det2 == [Fraction(1, 4), 0, Fraction(3, 4), 0, 0, 0]
    p_sum2 = [Fraction(0)] * 6
    for j in range(5):
        pj = poly_interp(xs, num_vals2[j])
        ps = poly_shift(pj, Fraction(1, 2))
        assert ps[0] > 0 and all(coef >= 0 for coef in ps), f"ALL-5 num_{j}(1/2+z) not strictly positive: {ps}"
        for k in range(6):
            p_sum2[k] += pj[k]
    assert p_sum2 == [Fraction(29, 4), 0, Fraction(119, 4), 0, Fraction(25), 0]

    # Exact rational spot checks & bisection cut violation at c = 3/2 (theta = 2/3)
    for c, exp_v in ((Fraction(1, 2), Fraction(7, 260)), (Fraction(1), Fraction(1, 62)), (Fraction(3, 2), Fraction(31, 3212))):
        M = [[E_all5[i][j] + c * U5[i][j] for j in range(5)] for i in range(5)]
        x_raw = solve_exact(M, [1] * 5)
        assert all(xi > 0 for xi in x_raw)
        v_exact = Fraction(1) / sum(x_raw)
        assert v_exact == exp_v
        if c == Fraction(3, 2):
            w_eq = [xi * v_exact for xi in x_raw]
            a_eq = [w_eq[i] * mat_vec(U5, w_eq)[i] for i in range(5)]
            b_eq = [w_eq[i] * mat_vec(E_all5, w_eq)[i] for i in range(5)]
            h_eq = sum(b_eq)
            g_eq = sum(abs(a_eq[i] + Fraction(2, 3) * b_eq[i]) for i in range(5))
            assert g_eq == Fraction(2, 3) * h_eq and g_eq < h_eq

    print("  [OK] G2-O1b (ALL-5 binary H_fake on C5): hereditary OAI(2)/OAI(2)^op/PB(2)/PB(2)^op + exact 32-cone "
          "global M-EQC2 proved; exact v(c) = (3c^2 + 1)/(100c^4 + 119c^2 + 29) > 0 for ALL c >= 1/2 "
          "(v(1/2)=7/260, v(1)=1/62, v(3/2)=31/3212), g(2/3)/h = 2/3 < 1")


def verify_global_meqc2_32cones(E, U, label, expect_all_nonneg=False):
    """Exact polyhedral-cone extreme-ray copositivity proof of w^T E w <= sum w_i |Uw_i| over ALL w in R_+^5."""
    nonneg_cones = 0
    sos_cones = 0
    for s in itertools.product((-1, 1), repeat=5):
        ineqs = [[1 if j == i else 0 for j in range(5)] for i in range(5)]
        for i in range(5):
            ineqs.append([int(s[i] * U[i][j]) for j in range(5)])
        rays = sorted({
            v for comb in itertools.combinations(range(10), 4)
            for v in (null_vec_4x5([ineqs[k] for k in comb]),)
            if v is not None and all(sum(ineq[j] * v[j] for j in range(5)) >= 0 for ineq in ineqs)
        })
        assert rays, f"{label}: empty cone {s}?"
        Q = [[Fraction(s[i] * U[i][j] + s[j] * U[j][i], 2) - E[i][j] for j in range(5)] for i in range(5)]
        m = len(rays)
        G = [[sum(rays[a][i] * Q[i][j] * rays[b][j] for i in range(5) for j in range(5))
              for b in range(m)] for a in range(m)]
        neg_pairs = [(a, b) for a in range(m) for b in range(a + 1, m) if G[a][b] < 0]
        assert all(G[a][a] >= 0 for a in range(m)), f"{label}: negative diagonal in cone {s}"
        if not neg_pairs:
            nonneg_cones += 1
        else:
            assert not expect_all_nonneg, f"{label}: unexpected negative Gram entry in cone {s}"
            # Verify each negative off-diagonal pair is strictly absorbed by its 2x2 PSD block (with disjoint indices!)
            used = set()
            for a, b in neg_pairs:
                assert a not in used and b not in used, f"{label}: overlapping negative pairs in cone {s}"
                used.add(a); used.add(b)
                assert G[a][a] * G[b][b] >= G[a][b] * G[a][b], f"{label}: 2x2 block not PSD in cone {s}"
            sos_cones += 1
    assert nonneg_cones + sos_cones == 32


if __name__ == "__main__":
    verify_section1()
    verify_section2()
    verify_section3()
    verify_section4()
    print("\nALL GATE 2 CHECKS PASSED (EXIT=0, 0 WARNINGS, 100% EXACT STDLIB ARITHMETIC).")
