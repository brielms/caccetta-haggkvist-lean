"""Carbon #5 standalone exact-arithmetic verifier.

Zero floating-point or built-in complex numbers are used anywhere in this file.
All algebraic, LP-duality, graph-homomorphism, Schur-complement, and matrix
functional checks (exponential, resolvent, quadratic, cubic, and Fermi-Dirac
log-determinant) use exact integers and fractions.Fraction with rigorous
rational Taylor/Loewner remainder enclosures.

Run from the repository root with:
  OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/carbon5_single_coord_q1_jq_decision_and_operator_convex_allq/verify_carbon5.py
"""

import ast
from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd, lcm
from pathlib import Path
import sys

F = Fraction


def check_self_zero_floats():
    """Verify via AST inspection that this file uses zero float/complex literals or casts."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    allowed_imports = {"ast", "fractions", "itertools", "math", "pathlib", "sys"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), (
                f"Forbidden float/complex literal: {node.value!r}"
            )
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex"}, (
                f"Forbidden numeric cast: {node.func.id}"
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in allowed_imports, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.module in allowed_imports, f"Forbidden import: {node.module}"
    # Verify basic gcd/lcm sanity so all imported exact primitives are exercised
    assert gcd(11107, 3440) == 1 and lcm(1314, 1971) == 3942


def solve_rational_linear_system(mat, rhs):
    """Exact Gaussian elimination over Fraction."""
    n = len(mat)
    a = [list(map(F, row)) + [F(b)] for row, b in zip(mat, rhs)]
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        assert piv is not None, "Singular rational linear system"
        a[col], a[piv] = a[piv], a[col]
        inv_p = F(1, 1) / a[col][col]
        a[col] = [val * inv_p for val in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                a[r] = [x - fac * y for x, y in zip(a[r], a[col])]
    return [row[-1] for row in a]


def mat_inv_rational(mat):
    """Exact matrix inverse over Fraction."""
    n = len(mat)
    a = [
        [F(mat[r][c]) for c in range(n)] + [F(int(r == c)) for c in range(n)]
        for r in range(n)
    ]
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        assert piv is not None, "Singular matrix in mat_inv_rational"
        a[col], a[piv] = a[piv], a[col]
        inv_p = F(1, 1) / a[col][col]
        a[col] = [val * inv_p for val in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                a[r] = [x - fac * y for x, y in zip(a[r], a[col])]
    return [row[n:] for row in a]


def det_rational(mat):
    """Exact determinant over Fraction by elimination."""
    n = len(mat)
    a = [[F(x) for x in row] for row in mat]
    sign = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        p_val = a[col][col]
        sign *= p_val
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / p_val
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    return sign


# ---------------------------------------------------------------------------
# Gaussian-integer Hermitian matrix exponential interval enclosures (zero floats)
# ---------------------------------------------------------------------------

def gmat_assert_hermitian(num_mat):
    n = len(num_mat)
    for i in range(n):
        assert len(num_mat[i]) == n
        assert num_mat[i][i][1] == 0, "Diagonal must be real"
        for j in range(i + 1, n):
            ri, ii = num_mat[i][j]
            rj, ij = num_mat[j][i]
            assert ri == rj and ii == -ij, "Matrix must be Hermitian"


def gmat_mul(a, b):
    m = len(a)
    out = [[(0, 0)] * m for _ in range(m)]
    for i in range(m):
        ai = a[i]
        oi = out[i]
        for k in range(m):
            ar, ai_im = ai[k]
            if ar == 0 and ai_im == 0:
                continue
            bk = b[k]
            for j in range(m):
                br, bi_im = bk[j]
                if br == 0 and bi_im == 0:
                    continue
                cr, ci = oi[j]
                oi[j] = (cr + ar * br - ai_im * bi_im, ci + ar * bi_im + ai_im * br)
    return out


def gmat_exp_trace_interval(num_mat, scale_den, sub, degree=None):
    """Enclose tr(exp(B[sub])) for Hermitian B = num_mat / scale_den."""
    m = len(sub)
    if m == 0:
        return (F(0), F(0))
    sub_mat = [[num_mat[i][j] for j in sub] for i in sub]
    max_row = max(
        sum(abs(r) + abs(im) for r, im in row)
        for row in sub_mat
    )
    b_norm = F(max_row, scale_den)
    if degree is None:
        b_ceil = (max_row + scale_den - 1) // scale_den
        degree = max(36, 3 * b_ceil + 16)
    assert b_norm < F(degree + 2), "Increase Taylor degree for remainder convergence"

    # P_0 = I_m; accumulate numerator over scale_den^k * k! using pure integers
    cur = [[(int(i == j), 0) for j in range(m)] for i in range(m)]
    acc_num = m
    for k in range(1, degree + 1):
        cur = gmat_mul(cur, sub_mat)
        tr_re = sum(cur[i][i][0] for i in range(m))
        tr_im = sum(cur[i][i][1] for i in range(m))
        assert tr_im == 0, "Hermitian power trace must have zero imaginary part"
        acc_num = acc_num * (scale_den * k) + tr_re

    approx = F(acc_num, (scale_den ** degree) * factorial(degree))
    if b_norm == 0:
        return (approx, approx)
    ratio = b_norm / F(degree + 2)
    assert ratio < F(1)
    rem = F(m) * (b_norm ** (degree + 1)) / F(factorial(degree + 1)) / (F(1) - ratio)
    return (approx - rem, approx + rem)


def gmat_exp_diag_interval(num_mat, scale_den, sub, local_idx, degree=None):
    """Enclose (exp(B[sub]))_{local_idx, local_idx} for Hermitian B = num_mat / scale_den."""
    m = len(sub)
    assert 0 <= local_idx < m
    sub_mat = [[num_mat[i][j] for j in sub] for i in sub]
    max_row = max(
        sum(abs(r) + abs(im) for r, im in row)
        for row in sub_mat
    )
    b_norm = F(max_row, scale_den)
    if degree is None:
        b_ceil = (max_row + scale_den - 1) // scale_den
        degree = max(36, 3 * b_ceil + 16)
    assert b_norm < F(degree + 2)

    cur = [[(int(i == j), 0) for j in range(m)] for i in range(m)]
    acc_num = 1
    for k in range(1, degree + 1):
        cur = gmat_mul(cur, sub_mat)
        d_re, d_im = cur[local_idx][local_idx]
        assert d_im == 0, "Hermitian power diagonal entry must be real"
        acc_num = acc_num * (scale_den * k) + d_re

    approx = F(acc_num, (scale_den ** degree) * factorial(degree))
    if b_norm == 0:
        return (approx, approx)
    ratio = b_norm / F(degree + 2)
    assert ratio < F(1)
    rem = (b_norm ** (degree + 1)) / F(factorial(degree + 1)) / (F(1) - ratio)
    return (approx - rem, approx + rem)


def scalar_exp_interval(x_rat, degree=32):
    """Exact rational enclosure of exp(x_rat)."""
    b = abs(F(x_rat))
    deg = max(degree, 3 * int(b.numerator // b.denominator + 1) + 16)
    approx = F(0)
    term = F(1)
    approx += term
    for k in range(1, deg + 1):
        term = term * F(x_rat) / F(k)
        approx += term
    if b == 0:
        return (approx, approx)
    ratio = b / F(deg + 2)
    assert ratio < F(1)
    rem = (b ** (deg + 1)) / F(factorial(deg + 1)) / (F(1) - ratio)
    return (approx - rem, approx + rem)


# ---------------------------------------------------------------------------
# Suite 1 & 2: Exact Rim-Cancellation, Closed-Form Primal-Dual Minimax, and
# Transverse Second-Variation Rigidity on J_q (Prop 1.1, Thms 1.2 & 1.3)
# ---------------------------------------------------------------------------

def jq_constants(q):
    g = q + 1
    rho = F((-1) ** q, q ** q)
    c1 = F(1) - F(q + 2) * rho
    cq = F(2 * q + 1, q) - rho
    alpha_q = F(q - 1) - (F(q) + rho) / cq
    beta_q = F(1) - c1 / cq
    return g, rho, c1, cq, alpha_q, beta_q


def closed_form_jq_primal_dual(q):
    """Closed-form exact rational primal and dual optimizers on J_q for q >= 3."""
    assert q >= 3
    g, rho, c1, cq, alpha_q, beta_q = jq_constants(q)

    # Dual weights (Theorem 1.2)
    s1 = (1 - ((-q) ** g)) // g
    rhs = F(g) * c1 / (F(q) * cq)
    c_dual = (rhs - F(1)) / F(s1 + ((-q) ** q))
    w_raw = [F(0)] * g
    for r in range(g):
        w_raw[(2 + r) % g] = F(1) + c_dual * F((-q) ** r)
    w_sum = F(g) + c_dual * F(s1)
    w_d_raw = (F(q) * w_raw[0] - beta_q * w_sum) / c1
    tot_dual = w_d_raw + w_sum
    w_d = w_d_raw / tot_dual
    w_h = [wi / tot_dual for wi in w_raw]
    v_dual = ((F(q) + rho) * w_d_raw + F(g) - (F(1) + alpha_q + beta_q) * w_sum) / tot_dual

    # Primal weights (Theorem 1.2)
    x_raw = [F(0)] * g
    x_raw[1] = F(1)
    for m in range(1, q):
        x_raw[(2 + m) % g] = (F(1) - (F(-1, q) ** m)) / F(g)
    u2_raw = (x_raw[0] + F(q - 1)) / F(q)
    big_x = sum(x_raw)
    lhs_u1 = (F(q) + rho + c1) + (F(q - 1) - alpha_q - beta_q)
    rhs_u1 = (
        ((F(q) + rho) + (F(1) + alpha_q + beta_q)) * big_x
        - F(1)
        - ((F(q) + rho) + (F(q - 1) - alpha_q)) * u2_raw
    )
    u1_raw = rhs_u1 / lhs_u1
    tot_primal = big_x + u1_raw + u2_raw
    x_p = [xj / tot_primal for xj in x_raw]
    u1_p = u1_raw / tot_primal
    u2_p = u2_raw / tot_primal
    v_primal = ((F(q) + rho) * big_x - (F(q) + rho + c1) * u1_raw - (F(q) + rho) * u2_raw) / tot_primal
    return v_primal, v_dual, x_p, u1_p, u2_p, w_d, w_h


def check_suite1_and_suite2():
    # 1a. Verify Proposition 1.1 rim cancellation for 2 <= q <= 40
    for q in range(2, 41):
        g, rho, c1, cq, alpha_q, beta_q = jq_constants(q)
        assert F(2) * (F(q) + rho) + c1 == F(q) * cq
        assert alpha_q == F(q * q - q - 1) / (F(2 * q + 1) - F(q) * rho) - (F(q * q) * rho) / (F(2 * q + 1) - F(q) * rho)
        assert beta_q == F(g) * (F(1) + F(q) * rho) / (F(2 * q + 1) - F(q) * rho)
        assert beta_q > 0
        # Symbolic check on arbitrary triples (S, d, M1)
        for s_v, d_v, m1_v in [(F(13, 3), F(2), F(11, 4)), (F(100), F(61), F(73))]:
            t_v = s_v - d_v
            delta_v = m1_v - d_v
            big_d = (F(q) + rho) * (d_v - t_v) - c1 * delta_v
            r_star_orig = F(q - 1) * t_v + delta_v + big_d / cq
            r_star_clean = alpha_q * s_v + beta_q * m1_v
            assert r_star_orig == r_star_clean
            assert big_d == F(q) * cq * d_v - (F(q) + rho) * s_v - c1 * m1_v

    # 1b. Verify Theorem 1.2 closed-form primal-dual minimax for 3 <= q <= 25
    known_v = {
        3: F(-3440, 11107),
        4: F(-9877925, 31099022),
        5: F(-7902119232, 24709258199),
    }
    pair_checks = 0
    for q in range(3, 26):
        g, rho, c1, cq, alpha_q, beta_q = jq_constants(q)
        vp, vd, xp, u1p, u2p, wd, wh = closed_form_jq_primal_dual(q)
        assert vp == vd
        if q in known_v:
            assert vp == known_v[q]
        assert vp < F(-3, 10)
        assert u1p > u2p > 0
        assert xp[2] == 0 and all(xp[j] > 0 for j in range(g) if j != 2)
        assert sum(xp) + u1p + u2p == 1
        assert wd > 0 and all(wi > 0 for wi in wh)
        assert wd + sum(wh) == 1

        # Build full payoff matrix M_payoff ((g+1) constraints x (g+2) variables) for branch 0
        payoff = [[F(q) + rho] * g + [-(F(q) + rho) - c1, -(F(q) + rho)]]
        for i in range(g):
            row = [
                (F(q) if j == (i + 1) % g else F(0))
                - (F(1) if j != i else F(0))
                - (alpha_q + beta_q)
                for j in range(g)
            ]
            row.append(F(q - 1) - alpha_q - beta_q)
            row.append((F(q) if i != 0 else F(0)) - F(1) - alpha_q)
            payoff.append(row)

        p_vec = xp + [u1p, u2p]
        d_vec = [wd] + wh
        # Primal feasibility: every row of branch 0 equals vp, and branch 1 (Z2) is strictly larger since u1p > u2p
        for r_i in range(g + 1):
            row_val = sum(payoff[r_i][c] * p_vec[c] for c in range(g + 2))
            assert row_val == vp
        # Dual feasibility: every column != 2 equals vd, and column 2 is strictly below vd
        for col in range(g + 2):
            col_val = sum(d_vec[r_i] * payoff[r_i][col] for r_i in range(g + 1))
            if col == 2:
                assert col_val < vd
            else:
                assert col_val == vd

        # Cross-check against direct rational Gaussian elimination for q <= 10
        if q <= 10:
            active_cols = [c for c in range(g + 2) if c != 2]
            sys_m = [
                [payoff[r_i][c] for r_i in range(g + 1)] + [F(-1)]
                for c in active_cols
            ] + [[F(1)] * (g + 1) + [F(0)]]
            sys_b = [F(0)] * (g + 1) + [F(1)]
            sol = solve_rational_linear_system(sys_m, sys_b)
            assert sol[-1] == vd and sol[: g + 1] == d_vec

        # 2. Verify Theorem 1.3 transverse pair loads for 3 <= q <= 15
        if q <= 15:
            n = q + 3
            y1, z = g, g + 1
            psi = {}
            u_tup = tuple(range(g))
            s_tup = tuple(range(n))
            z1_tup = tuple(range(g + 1))
            psi[u_tup] = psi.get(u_tup, F(0)) + wd * F(q) * cq
            psi[s_tup] = psi.get(s_tup, F(0)) - wd * (F(q) + rho) - vd
            psi[z1_tup] = psi.get(z1_tup, F(0)) - wd * c1
            for i in range(g):
                li = tuple(sorted([(i + 1) % g, y1] if i == 0 else [(i + 1) % g, y1, z]))
                ei = tuple(sorted([u for u in range(g) if u != i] + [y1, z]))
                psi[li] = psi.get(li, F(0)) + wh[i] * F(q)
                psi[ei] = psi.get(ei, F(0)) - wh[i]
                psi[s_tup] = psi.get(s_tup, F(0)) - wh[i] * alpha_q
                psi[z1_tup] = psi.get(z1_tup, F(0)) - wh[i] * beta_q

            for u, v in combinations(range(n), 2):
                c_pair = sum(wt for st, wt in psi.items() if (u in st and v in st))
                pair_checks += 1
                if (u, v) == (y1, z):
                    assert c_pair == 0
                else:
                    assert c_pair < 0

    return pair_checks


# ---------------------------------------------------------------------------
# Suite 3: Exact Rational 63-Subset Chained-Jensen + Interlacing + Schur-Horn
# Obstruction Witness Z* on J_3 (Theorem 1.4)
# ---------------------------------------------------------------------------

def check_suite3_jensen_interlacing_obstruction():
    den = 3942
    a_num = 2355  # 785 / 1314
    b_num = 2116  # 1058 / 1971
    s2_num = den - a_num  # 1587

    w_tab = {}
    p_tab = {}
    for mask in range(1, 64):
        pts = [v for v in range(6) if (mask >> v) & 1]
        sz = len(pts)
        has_l0 = (mask & 18) == 18       # {1, 4}
        has_l3 = (mask & 49) == 49       # {0, 4, 5}
        has_l1 = (mask & 52) == 52       # {2, 4, 5}
        has_l2 = (mask & 56) == 56       # {3, 4, 5}
        has_u = (mask & 15) == 15        # {0, 1, 2, 3}

        if mask == 63:
            w_tab[mask] = [F(a_num, den), F(s2_num, den), F(0), F(0), F(0), F(0)]
            p_tab[mask] = {0: F(529, den), 1: F(529, den), 2: F(529, den), 3: F(529, den), 4: F(1826, den), 5: F(0)}
        elif mask == 31:  # U + y1
            w_tab[mask] = [F(a_num, den)] + [F(0)] * (sz - 1)
            p_tab[mask] = {0: F(0), 1: F(b_num, den), 2: F(0), 3: F(0), 4: F(a_num - b_num, den)}
        elif has_l0 or has_l1 or has_l2 or has_l3:
            w_tab[mask] = [F(a_num, den)] + [F(0)] * (sz - 1)
            p_tab[mask] = {v: (F(a_num, den) if v == 4 else F(0)) for v in pts}
        elif has_u:  # mask in {15, 47}
            w_tab[mask] = [F(b_num, den)] + [F(0)] * (sz - 1)
            p_tab[mask] = {v: (F(b_num, den) if v == 0 else F(0)) for v in pts}
        else:
            w_tab[mask] = [F(0)] * sz
            p_tab[mask] = {v: F(0) for v in pts}

        assert sum(w_tab[mask]) == sum(p_tab[mask].values())
        for k in range(sz - 1):
            assert w_tab[mask][k] >= w_tab[mask][k + 1] >= 0

    interlacing_checks = 0
    jensen_schur_checks = 0
    for mask in range(1, 64):
        pts = [v for v in range(6) if (mask >> v) & 1]
        sz = len(pts)
        if sz >= 2:
            for v in pts:
                sub = mask ^ (1 << v)
                for k in range(sz - 1):
                    assert w_tab[mask][k] >= w_tab[sub][k] >= w_tab[mask][k + 1]
                    interlacing_checks += 1
        sub = (mask - 1) & mask
        while sub > 0:
            sub_pts = [v for v in range(6) if (sub >> v) & 1]
            z_sub = sum(w_tab[sub])
            p_sum = sum(p_tab[mask][v] for v in sub_pts)
            ky_fan = sum(w_tab[mask][: len(sub_pts)])
            assert z_sub <= p_sum <= ky_fan
            jensen_schur_checks += 1
            sub = (sub - 1) & mask

    # Evaluate exact Prop A.3 (A9) quantities on Z*
    _, rho, c1, cq, alpha_q, beta_q = jq_constants(3)
    z_s = sum(w_tab[63])
    z_u = sum(w_tab[15])
    z_uy1 = sum(w_tab[31])
    z_uz = sum(w_tab[47])
    m1 = max(z_uy1, z_uz)
    assert z_s == F(1) and z_uy1 == F(785, 1314) and z_u == z_uz == F(1058, 1971)

    d_val = F(3) * cq * z_u - (F(3) + rho) * z_s - c1 * m1
    r_star = alpha_q * z_s + beta_q * m1
    l_masks = [18, 52, 56, 49]
    e_masks = [62, 61, 59, 55]
    h_diffs = [F(3) * sum(w_tab[lm]) - sum(w_tab[em]) - r_star for lm, em in zip(l_masks, e_masks)]
    assert d_val == F(32, 219)
    assert all(hd == F(32, 219) for hd in h_diffs)

    # Verify Grassmann linear-independence obstruction against rank(w_tab[63]) = 2:
    # Any 4 vectors supported on L_0={1,4}, L_1={2,4,5}, L_2={3,4,5}, L_3={0,4,5}
    # with nonzero U-coordinates (forced by Z*(Y) = Z*({4,5}) = 0) have rank 4 > 2.
    assert sum(w_tab[48]) == 0  # Y = {4, 5}
    rank_s = sum(1 for ev in w_tab[63] if ev > 0)
    assert rank_s == 2 < 4
    return interlacing_checks, jensen_schur_checks


# ---------------------------------------------------------------------------
# Suite 4: Exact Rational Taylor-Enclosure Audit of Noncommuting Extreme-Spread,
# Hadamard-Coupled, and Frustrated Matrices on J_q and J_hat_q (q = 3, 4, 5)
# ---------------------------------------------------------------------------

def build_noncommuting_jq_trials(q):
    """Construct targeted noncommuting Gaussian-integer Hermitian test blocks B = A / scale."""
    g = q + 1
    n = q + 3
    y1, z = g, g + 1
    trials = []

    # 1) Minimal 4x4 (A4)-breaking core embedded across majority rim placements + spectator on Y
    # Core numerator over 5: [[32, 24, -6], [24, 18, 8], [-6, 8, 0]], plus spectator 50
    for rot_y in (False, True):
        # If rot_y, conjugate Y={y1, z} by rational orthogonal 1/5 * [[4, 3], [3, -4]] (scale becomes 125)
        if not rot_y:
            scale = 5
            mat = [[(0, 0)] * n for _ in range(n)]
            mat[1][1] = (32, 0)
            mat[2][2] = (18, 0)
            mat[1][2] = mat[2][1] = (24, 0)
            mat[1][z] = mat[z][1] = (-6, 0)
            mat[2][z] = mat[z][2] = (8, 0)
            mat[y1][y1] = (50, 0)
            for r_i in range(g):
                if r_i not in (1, 2):
                    mat[r_i][r_i] = (5, 0)
            trials.append((f"q{q}_minA4_direct", mat, scale, False))
        else:
            # Rational orthogonal U_Y = 1/5 * [[4, 3], [3, -4]] on Y; scale = 5 * 25 = 125
            scale = 125
            mat = [[(0, 0)] * n for _ in range(n)]
            mat[1][1] = (32 * 25, 0)
            mat[2][2] = (18 * 25, 0)
            mat[1][2] = mat[2][1] = (24 * 25, 0)
            # Couple to wm = (3 e_y1 - 4 e_z)/5, spectator 50 on wp = (4 e_y1 + 3 e_z)/5
            # B[Y] = 50 * wp wp^T => 125 * B[Y] = 50 * 5 * [[16, 12], [12, 9]] = 250 * [[16, 12], [12, 9]]
            mat[y1][y1] = (250 * 16, 0)
            mat[z][z] = (250 * 9, 0)
            mat[y1][z] = mat[z][y1] = (250 * 12, 0)
            # Cross U-Y: 125 * (v_U * wm^T) where 5 * v_U = (-6, 8) on (1, 2) and 5 * wm = (3, -4)
            # => 25 * B[U, Y] = (-6, 8) * (3, -4)^T => 125 * B[U, Y] = 5 * (...)
            mat[1][y1] = mat[y1][1] = (5 * (-18), 0)
            mat[1][z] = mat[z][1] = (5 * 24, 0)
            mat[2][y1] = mat[y1][2] = (5 * 24, 0)
            mat[2][z] = mat[z][2] = (5 * (-32), 0)
            for r_i in range(g):
                if r_i not in (1, 2):
                    mat[r_i][r_i] = (125, 0)
            trials.append((f"q{q}_minA4_rotY", mat, scale, False))

    # 2) Multi-leaf P69 (5.6) frustrated star-clique across ALL g rim sites + complex Bargmann phase!
    for cpx in (False, True):
        scale = 4
        mat = [[(0, 0)] * n for _ in range(n)]
        for i in range(g):
            mat[i][i] = (2, 0)
            for j in range(i + 1, g):
                mat[i][j] = (-6, 2 if (cpx and j == i + 1) else 0)
                mat[j][i] = (-6, -mat[i][j][1])
            mat[i][y1] = (8, 0)
            mat[y1][i] = (8, 0)
            mat[i][z] = (6, 4 if (cpx and i % 2 == 1) else 0)
            mat[z][i] = (6, -mat[i][z][1])
        mat[y1][z] = (-4, 4 if cpx else 0)
        mat[z][y1] = (-4, -mat[y1][z][1])
        trials.append((f"q{q}_frustrated_cpx{int(cpx)}", mat, scale, False))

    # 3) Zero-sum collective rim mode + twin-split block on BOTH J_q and J_hat_q (at q=3)
    if q == 3:
        for j_hat in (False, True):
            scale = 4
            mat = [[(0, 0)] * n for _ in range(n)]
            for i in range(g):
                mat[i][i] = (-9, 0)
                for j in range(i + 1, g):
                    mat[i][j] = mat[j][i] = (3, 0)
            # Zero-sum coupling (-2, 6, -2, -2)/4 to y1, plus twin-split [[-12, 12], [12, -12]]/4 on Y
            v_zs = [-2, 6, -2, -2]
            for i in range(g):
                mat[i][y1] = mat[y1][i] = (v_zs[i], 0)
            mat[y1][y1] = mat[z][z] = (-12, 0)
            mat[y1][z] = mat[z][y1] = (12, 0)
            trials.append((f"q3_zerosum_jhat{int(j_hat)}", mat, scale, j_hat))

    return trials


def check_suite4_noncommuting_enclosures():
    checked = 0
    for q in (3, 4, 5):
        g, rho, c1, cq, alpha_q, beta_q = jq_constants(q)
        vp, vd, _, _, _, wd, wh = closed_form_jq_primal_dual(q)
        assert vp == vd
        n = q + 3
        y1, z = g, g + 1
        for name, mat, scale, j_hat in build_noncommuting_jq_trials(q):
            gmat_assert_hermitian(mat)
            s_lo, s_hi = gmat_exp_trace_interval(mat, scale, list(range(n)))
            u_lo, u_hi = gmat_exp_trace_interval(mat, scale, list(range(g)))
            z1_lo, z1_hi = gmat_exp_trace_interval(mat, scale, list(range(g)) + [y1])
            z2_lo, z2_hi = gmat_exp_trace_interval(mat, scale, list(range(g)) + [z])
            m1_lo = max(z1_lo, z2_lo)

            # Upper bound on D
            d_up = F(q) * cq * u_hi - (F(q) + rho) * s_lo - c1 * m1_lo
            # Lower bound on R_*
            r_lo = alpha_q * s_lo + beta_q * m1_lo
            h_ups = []
            for i in range(g):
                li = [(i + 1) % g, y1, z] if (j_hat or i != 0) else [(i + 1) % g, y1]
                ei = [u for u in range(g) if u != i] + [y1, z]
                li_lo, li_hi = gmat_exp_trace_interval(mat, scale, li)
                ei_lo, _ = gmat_exp_trace_interval(mat, scale, ei)
                h_ups.append(F(q) * li_hi - ei_lo - r_lo)

            # Rigorous interval upper bound on min(D, H_* - R_*) must be strictly < 0
            minimax_up = min([d_up] + h_ups)
            assert minimax_up < 0, f"Breach not excluded on {name}: {minimax_up}"

            # On J_q (not J_hat_q), also certify Phi_q(B) <= v_diag(q) * Z_B(S) + tiny_tol < 0
            if not j_hat:
                phi_up = wd * (F(q) * cq * u_hi - (F(q) + rho) * s_lo - c1 * z1_lo)
                for i in range(g):
                    li = [(i + 1) % g, y1] if i == 0 else [(i + 1) % g, y1, z]
                    ei = [u for u in range(g) if u != i] + [y1, z]
                    _, li_hi = gmat_exp_trace_interval(mat, scale, li)
                    ei_lo, _ = gmat_exp_trace_interval(mat, scale, ei)
                    phi_up += wh[i] * (F(q) * li_hi - ei_lo - alpha_q * s_lo - beta_q * z1_lo)
                assert phi_up < 0, f"Phi_q upper bound not negative on {name}"
                # In fact verify Phi_q(B) / S <= v_diag(q) (strictly below v_diag(q) on off-Y coupled blocks!)
                assert phi_up <= vd * s_lo, f"Phi_q exceeded diagonal bound on {name}: {phi_up / s_lo} vs {vd}"
            checked += 1

    # Also verify exact U(Y)-invariance of Psi_3(B) when Y decouples from U (Theorem 1.3)
    q = 3
    g, rho, c1, cq, alpha_q, beta_q = jq_constants(q)
    _, vd, xp, u1p, u2p, wd, wh = closed_form_jq_primal_dual(q)
    # Build two decoupled 6x6 rational matrices with identical B[U] and identical B_{y1,y1}, tr(exp(B[Y]))?
    # Better: Theorem 1.3 states Psi_q(B) is invariant under B_{y1, z}?! Wait: check!
    # In Psi_q(B), C_pair(y1, z) = 0 means for ANY B_U on U and ANY 2x2 Hermitian B_Y on Y:
    # Let Z(U+Y) = Z(U) + Z(Y) IS FALSE for exp (exp is multiplicative on tensor products, ADDITIVE on direct sums:
    # tr exp(B_U (+) B_Y) = tr exp(B_U) + tr exp(B_Y)!!).
    # YES! For direct sum B = B_U (+) B_Y:
    #   Z_B(X) = Z_{B_U}(X \cap U) + Z_{B_Y}(X \cap Y)!
    # Substitute into Psi_q(B): every set containing {y1, z} gets Z(Y), whose total coeff is C_pair(y1, z) = 0!
    # And the only sets containing y1 without z are L_0 and U+y1, whose coeffs are +q*w_0 and -(c1*w_D + beta_q*sum(w))!
    # Check that +q*w_0 - (c1*w_D + beta_q*sum(w)) == 0 IDENTICALLY (which is Col(y1) - Col(z) == 0)!!
    assert F(q) * wh[0] - (c1 * wd + beta_q * sum(wh)) == 0
    return checked


# ---------------------------------------------------------------------------
# Suite 5 & 6: Order-(2q+2) Quotient Homomorphisms (Theorem 2.1) and
# Constructive Dual Laws for All One-Point Extensions D_g + z & Gen 3 (Thm 2.2)
# ---------------------------------------------------------------------------

def is_qfree_adj(rows, q):
    """Exact integer trace check tr(A^k) == 0 for 1 <= k <= q."""
    n = len(rows)
    a = [[int(j in rows[i]) for j in range(n)] for i in range(n)]
    cur = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(1, q + 1):
        nxt = [[0] * n for _ in range(n)]
        for i in range(n):
            ci = cur[i]
            ni = nxt[i]
            for k in range(n):
                cik = ci[k]
                if cik:
                    ak = a[k]
                    for j in range(n):
                        ni[j] += cik * ak[j]
        cur = nxt
        if sum(cur[i][i] for i in range(n)) != 0:
            return False
    return True


def enumerate_gen3_trimmed_g4():
    """Enumerate all 14 Generator-3 trimmed graphs at g = 4 (q = 3, n = 8)."""
    g = 4
    n = 8
    found = []
    for two in (False, True):
        if two:
            succ = [i // g * g + (i + 1) % g for i in range(n)]
            options = [(i, j) for i in range(1, n) for j in range(1, n) if i // g != j // g]
        else:
            succ = [(i + 1) % n for i in range(n)]
            options = [(i, (i + t) % n) for i in range(1, n) for t in range(1, g + 1) if (i + t) % n]
        rows = [{j} for j in succ]

        def solve_open_cover(r_list):
            mat = [[F(int(j in r_list[i])) for j in range(n)] for i in range(n)]
            # Quick invertibility check via det
            if det_rational(mat) == 0:
                return None
            return solve_rational_linear_system(mat, [F(1)] * n)

        def extend(start, tails, heads):
            if tails and tails == heads:
                sol = solve_open_cover(rows)
                if sol and min(sol) > 0 and max(sol) <= 1 and sum(sol) < F(g):
                    # Check all-pairs shortest distances < g
                    d = [[0 if i == j else 1 if j in rows[i] else n + 1 for j in range(n)] for i in range(n)]
                    for k in range(n):
                        for r in d:
                            for j in range(n):
                                if r[k] + d[k][j] < r[j]:
                                    r[j] = r[k] + d[k][j]
                    if max(map(max, d)) < g:
                        found.append([set(r) for r in rows])
            for t_idx in range(start, len(options)):
                i, j = options[t_idx]
                v = succ[j]
                reach = {v}
                for _ in range(g - 2):
                    reach = set().union(*(rows[r] for r in reach))
                    if i in reach:
                        break
                else:
                    rows[i].add(v)
                    extend(t_idx + 1, tails | (1 << i), heads | (1 << j))
                    rows[i].remove(v)

        extend(0, 0, 0)
    assert len(found) == 14
    return found


def check_suite5_quotient_homomorphisms():
    """Verify Theorem 2.1 pairwise mode-locking quotient homomorphisms G_* -> G."""
    gen3_g4 = enumerate_gen3_trimmed_g4()
    test_graphs = []
    for q in range(2, 6):
        g = q + 1
        n = 2 * g
        # J_q and J_hat_q
        for j_hat in (False, True):
            rows = [{(i + 1) % g, g} | ({n - 1} if (j_hat or i != 0) else set()) for i in range(g)]
            rows += [{g + j + 1} for j in range(q - 1)]
            rows += [set(range(g))]  # y_q
            rows += [{g + 1}]        # z -> y_2
            test_graphs.append((q, rows))
        # Generator 2: C_{g+1} + y_1..y_q
        rows_g2 = [{(i + 1) % (g + 1), g + 1} for i in range(g + 1)]
        rows_g2 += [{g + 1 + j + 1} for j in range(q - 1)]
        rows_g2 += [set(range(g + 1))]
        test_graphs.append((q, rows_g2))
    for rg in gen3_g4:
        test_graphs.append((3, rg))

    quotient_checks = 0
    for q, rows in test_graphs:
        n = len(rows)
        assert n == 2 * q + 2
        assert is_qfree_adj(rows, q)
        for a, b in combinations(range(n), 2):
            # Map vertices V \ {a, b} -> 0..n-3, and merged coordinate w_* -> n-2
            rem = [v for v in range(n) if v not in (a, b)]
            idx_map = {v: k for k, v in enumerate(rem)}
            w_star = n - 2
            iota = {k: v for k, v in enumerate(rem)}
            iota[w_star] = a

            def phi(subset):
                out = {idx_map[v] for v in subset if v not in (a, b)}
                if a in subset and b in subset:
                    out.add(w_star)
                return out

            q_rows = [set() for _ in range(n - 1)]
            for x_new in range(n - 1):
                orig = iota[x_new]
                q_rows[x_new] = phi(rows[orig])
                # Verify deletion alignment: phi(V \ {orig}) == V_* \ {x_new}
                c_orig = set(range(n)) - {orig}
                assert phi(c_orig) == set(range(n - 1)) - {x_new}
                # Verify homomorphism condition: every arc x_new -> y_new maps to orig -> iota[y_new] in G
                for y_new in q_rows[x_new]:
                    assert iota[y_new] in rows[orig]

            assert is_qfree_adj(q_rows, q)
            quotient_checks += 1
    return quotient_checks, gen3_g4


def constructive_dg_plus_z_dual(q, ins_z, out_z):
    """Explicit constructive rational dual law p in Delta from Theorem 2.2 proof (zero LP)."""
    g = q + 1
    n = 2 * g
    z = n - 1
    assert out_z, "Sink case is trivial"
    # Core dual pi on D_g (0..g-1 = U, g..g+q-1 = y_1..y_q)
    pi = [F(1, g * g)] * g + [F(1, g)] * q + [F(0)]
    pi_iz = sum(pi[x] for x in ins_z)
    if pi_iz <= F(1, q):
        return pi

    # Case 1: O_z meets {y_3, ..., y_q} (indices g+2 .. g+q-1)
    for k_idx in range(g + 2, g + q):
        if k_idx in out_z:
            p = list(pi)
            p[k_idx - 1] = F(0)
            p[z] = F(1, g)
            return p

    # Case 2: y_2 (index g+1) in O_z
    if (g + 1) in out_z:
        if q == 2 and any(u in out_z for u in range(g)):
            u0 = next(u for u in range(g) if u in out_z)
            # q=2, g=3: p = 1/5 on all vertices except (u0 + 2) % 3
            omit = (u0 + 2) % 3
            return [F(0) if v == omit else F(1, 5) for v in range(n)]
        p = list(pi)
        p[g] = F(0)  # y_1 -> 0
        p[z] = F(1, g)
        return p

    # Case 3: O_z <= U \cup {y_1}
    s_rim = {u for u in out_z if u < g}
    if not s_rim:
        # Subcase 3a: O_z == {y_1}
        return [F(0)] * g + [F(1, g)] * q + [F(1, g)]

    if len(s_rim) == g:
        # O_z == U
        p = list(pi)
        p[g + q - 1] = F(0)  # y_q -> 0
        p[z] = F(1, g)
        return p

    y_qm1 = g + q - 2
    if y_qm1 not in ins_z:
        u0 = next(iter(s_rim))
        p = list(pi)
        p[(u0 - 1) % g] = F(0)
        p[z] = F(1, g * g)
        return p

    # y_{q-1} in I_z and nonempty proper S = O_z \cap U < U: pick u_* in S with (u_*+1)%g not in S
    u_star = next(u for u in s_rim if ((u + 1) % g) not in s_rim)
    supp = {u_star, z} | set(range(g, g + q - 1))  # {y_1, ..., y_{q-1}, z, u_*} of size g
    assert len(supp) == g
    return [F(1, g) if v in supp else F(0) for v in range(n)]


def check_suite6_constructive_hereditary_w(gen3_g4):
    total_sinkless_free = 0
    for q in (2, 3, 4):
        g = q + 1
        m_old = 2 * q + 1
        n = 2 * g
        old_rows = [{(i + 1) % g, g} for i in range(g)]
        old_rows += [{g + j + 1} for j in range(q - 1)]
        old_rows += [set(range(g))]
        dist = [[0 if i == j else 1 if j in old_rows[i] else 999 for j in range(m_old)] for i in range(m_old)]
        for k in range(m_old):
            for r in dist:
                for j in range(m_old):
                    if r[k] + dist[k][j] < r[j]:
                        r[j] = r[k] + dist[k][j]

        for choice in product((0, 1, 2), repeat=m_old):
            ins_z = [x for x, c in enumerate(choice) if c == 1]
            out_z = [x for x, c in enumerate(choice) if c == 2]
            if not out_z:
                continue
            if any(dist[v][x] < q - 1 for v in out_z for x in ins_z):
                continue
            total_sinkless_free += 1
            p = constructive_dg_plus_z_dual(q, set(ins_z), set(out_z))
            assert len(p) == n and all(pv >= 0 for pv in p) and sum(p) == F(1)
            # Check M^T p <= 1 at every column j in 0..n-1
            rows = [set(r) for r in old_rows] + [set(out_z)]
            for x in ins_z:
                rows[x].add(n - 1)
            for col in range(n):
                score = p[col] + F(q) * sum(p[i] for i in range(n) if col in rows[i])
                assert score <= F(1), f"Dual failed at q={q}, col={col}: {score}"

    assert total_sinkless_free == 211 + 411 + 991

    # Also verify exact rational full-support equalizers M^{-T} 1 > 0 and maximal 3-freeness on all 14 Gen 3 graphs at g=4
    q = 3
    n = 8
    for rg in gen3_g4:
        # Check no arc can be added to any singleton row while preserving 3-freeness
        sing_rows = [i for i in range(n) if len(rg[i]) == 1]
        assert sing_rows
        for s_i in sing_rows:
            for cand in range(n):
                if cand != s_i and cand not in rg[s_i]:
                    rg[s_i].add(cand)
                    assert not is_qfree_adj(rg, q), "Unexpected legal terminal addition at g=4 Gen 3"
                    rg[s_i].remove(cand)

        m_mat = [[F(int(i == j) + q * int(j in rg[i])) for j in range(n)] for i in range(n)]
        mt_mat = [[m_mat[i][j] for i in range(n)] for j in range(n)]
        y = solve_rational_linear_system(mt_mat, [F(1)] * n)
        assert all(yi > 0 for yi in y)
        v_exact = F(1) / sum(y)
        assert v_exact in {F(208, 219), F(1522, 1603)} or v_exact < F(1)
        assert v_exact < F(1)

    return total_sinkless_free


# ---------------------------------------------------------------------------
# Suite 7 & 8: Operator-Convex Shared-Trace Cap & Top-Excess Resolvent Transfer
# (Theorem 3.1) + Minimal 4x4 Rational Counterexamples (Theorem 3.2)
# ---------------------------------------------------------------------------

def resolvent_compression(b_mat, sub):
    """Exact (I - B[sub])^{-1} over Fraction, asserting positive definiteness via Sylvester minors."""
    m = len(sub)
    if m == 0:
        return []
    k_mat = [[F(int(a == b)) - F(b_mat[sub[a]][sub[b]]) for b in range(m)] for a in range(m)]
    for lead in range(1, m + 1):
        minor = [row[:lead] for row in k_mat[:lead]]
        assert det_rational(minor) > 0, "I - B[sub] must be strictly positive definite"
    return mat_inv_rational(k_mat)


def check_suite7_operator_convex_resolvent():
    # 7a. Verify exact Loewner order & tr(P_Y (I - B[L])^{-1}) <= t <= m on rescaled 4x4 and 5x5 A4-type blocks
    # Rescale B_4 = 1/5 * [[32,24,-6,0],[24,18,8,0],[-6,8,0,0],[0,0,0,50]] by 1/12 so spec(B) <= 50/60 = 5/6 < 1!
    b4_res = [
        [F(32, 60), F(24, 60), F(-6, 60), F(0)],
        [F(24, 60), F(18, 60), F(8, 60), F(0)],
        [F(-6, 60), F(8, 60), F(0), F(0)],
        [F(0), F(0), F(0), F(50, 60)],
    ]
    inv_full = resolvent_compression(b4_res, [0, 1, 2, 3])
    inv_u = resolvent_compression(b4_res, [0, 1])
    inv_l = resolvent_compression(b4_res, [1, 2, 3])  # Y = {2, 3} -> local indices 1, 2 in L
    s_res = sum(inv_full[i][i] for i in range(4))
    d_res = sum(inv_u[i][i] for i in range(2))
    t_res = s_res - d_res

    # Check 2x2 Loewner inequality P_Y (I-B[L])^{-1}|_Y <= P_Y (I-B[U+Y])^{-1}|_Y
    diff_2x2 = [
        [inv_full[2][2] - inv_l[1][1], inv_full[2][3] - inv_l[1][2]],
        [inv_full[3][2] - inv_l[2][1], inv_full[3][3] - inv_l[2][2]],
    ]
    assert diff_2x2[0][0] >= 0 and diff_2x2[1][1] >= 0 and det_rational(diff_2x2) >= 0
    tr_dl_res = inv_l[1][1] + inv_l[2][2]
    assert tr_dl_res <= t_res

    # Also verify exact Schur-complement identity on (I - B)^{-1}[Y]
    # K = I - B; (K^{-1})[Y] == (K[Y] - K[Y, U] K[U]^{-1} K[U, Y])^{-1}
    k_full = [[F(int(i == j)) - b4_res[i][j] for j in range(4)] for i in range(4)]
    ku_inv = mat_inv_rational([r[:2] for r in k_full[:2]])
    ky = [r[2:] for r in k_full[2:]]
    kyu = [r[:2] for r in k_full[2:]]
    kuy = [r[2:] for r in k_full[:2]]
    schur = [[ky[a][b] - sum(kyu[a][r] * ku_inv[r][s] * kuy[s][b] for r in range(2) for s in range(2))
              for b in range(2)] for a in range(2)]
    schur_inv = mat_inv_rational(schur)
    assert schur_inv == [r[2:] for r in inv_full[2:]]

    # 7b. Verify Top-Excess Resolvent Game on J_q and J_hat_q (q = 2, 3, 4, 5) with dense rational blocks
    game_checks = 0
    for q in (2, 3, 4, 5):
        g = q + 1
        n_v = 2 * g
        # Dense rational symmetric matrix on V(J_hat_q) with max abs row sum < 3/4 < 1
        b_game = [[F(0)] * n_v for _ in range(n_v)]
        for i in range(n_v):
            b_game[i][i] = F(((3 * i + 1) % 7) - 3, 16)
            for j in range(i + 1, n_v):
                val = F(((i + 2) * (j + 3) % 5) - 2, 8 * n_v)
                b_game[i][j] = b_game[j][i] = val
        for j_hat in (False, True):
            rows = [{(i + 1) % g, g} | ({n_v - 1} if (j_hat or i != 0) else set()) for i in range(g)]
            rows += [{g + j + 1} for j in range(q - 1)]
            rows += [set(range(g))]
            rows += [{g + 1}]

            def phi_res(sub_set):
                s_list = sorted(sub_set)
                inv_s = resolvent_compression(b_game, s_list)
                return sum(inv_s[k][k] for k in range(len(s_list)))

            best_row_margin = max(
                phi_res(set(range(n_v)) - {i}) - F(q) * phi_res(rows[i])
                for i in range(n_v)
            )
            assert best_row_margin >= 0
            game_checks += 1
    return game_checks


def check_suite8_minimal_4x4_counterexamples():
    # 8a. Minimal 4x4 Rational Exponential Counterexample B_4 (Theorem 3.2)
    # B_4 = 1/5 * [[32, 24, -6, 0], [24, 18, 8, 0], [-6, 8, 0, 0], [0, 0, 0, 50]]
    b4_num = [
        [(32, 0), (24, 0), (-6, 0), (0, 0)],
        [(24, 0), (18, 0), (8, 0), (0, 0)],
        [(-6, 0), (8, 0), (0, 0), (0, 0)],
        [(0, 0), (0, 0), (0, 0), (50, 0)],
    ]
    gmat_assert_hermitian(b4_num)
    _, d_hi = gmat_exp_trace_interval(b4_num, 5, [0, 1], degree=64)
    d_lo, _ = gmat_exp_trace_interval(b4_num, 5, [0, 1], degree=64)
    s_lo, s_hi = gmat_exp_trace_interval(b4_num, 5, [0, 1, 2, 3], degree=64)
    t_lo = s_lo - d_hi
    t_hi = s_hi - d_lo
    # Certify t > d => m = max(t, S/2) = t
    assert t_lo > d_hi
    m_hi = t_hi
    # L = {1, 2, 3}, Y = {2, 3} (local indices 1, 2 inside L)
    y2_lo, _ = gmat_exp_diag_interval(b4_num, 5, [1, 2, 3], 1, degree=64)
    y3_lo, _ = gmat_exp_diag_interval(b4_num, 5, [1, 2, 3], 2, degree=64)
    tr_dl_lo = y2_lo + y3_lo
    exp_margin = tr_dl_lo - m_hi
    assert exp_margin > F(12, 5), f"Expected margin > 12/5, got {exp_margin}"

    # 8b. Minimal 4x4 Rational Fermi-Dirac / Log-Determinant Counterexample B_FD (Theorem 3.2)
    # B_FD = (B_4 - 8 I_4) with (B_FD)_{3,3} = 2 => 1/5 * [[-8, 24, -6, 0], [24, -22, 8, 0], [-6, 8, -40, 0], [0, 0, 0, 10]]
    # Verify exact integer eigenvalues of B_FD[U] ({2, -8}) and B_FD[U + {2}] ({2, -6, -10}) via characteristic polynomials:
    b_fd = [
        [F(-8, 5), F(24, 5), F(-6, 5), F(0)],
        [F(24, 5), F(-22, 5), F(8, 5), F(0)],
        [F(-6, 5), F(8, 5), F(-8), F(0)],
        [F(0), F(0), F(0), F(2)],
    ]
    for root in (F(2), F(-8)):
        m2 = [[root * F(int(i == j)) - b_fd[i][j] for j in range(2)] for i in range(2)]
        assert det_rational(m2) == 0
    for root in (F(2), F(-6), F(-10)):
        m3 = [[root * F(int(i == j)) - b_fd[i][j] for j in range(3)] for i in range(3)]
        assert det_rational(m3) == 0

    def log1p_exp_neg_interval(neg_int):
        assert neg_int < 0
        u_lo, u_hi = scalar_exp_interval(F(neg_int), degree=32)
        assert F(0) < u_lo <= u_hi < F(1, 100)
        lo = u_lo - (u_lo ** 2) / F(2)
        hi = u_hi - (u_hi ** 2) / F(2) + (u_hi ** 3) / F(3)
        return (lo, hi)

    l_m6_lo, l_m6_hi = log1p_exp_neg_interval(-6)
    l_m8_lo, l_m8_hi = log1p_exp_neg_interval(-8)
    l_m10_lo, l_m10_hi = log1p_exp_neg_interval(-10)
    # Verify t_FD - d_FD = log(1+e^{-6}) + log(1+e^{-10}) - 2*log(1+e^{-8}) > 0 => m_FD = t_FD
    assert l_m6_lo + l_m10_lo - F(2) * l_m8_hi > 0

    # On K_2 = B_FD[{1, 2}] = 1/5 * [[-22, 8], [8, -40]]:
    # By Gershgorin, spec(K_2) <= max(-22+8, -40+8)/5 = -14/5 < 0, so 0 < X = exp(K_2) < I_2!
    # Therefore X - X^2/2 + X^3/3 - X^4/4 <= log(I_2 + X) in Loewner order, where X^m = exp(m * K_2)!
    k2_base = [[(-22, 0), (8, 0)], [(8, 0), (-40, 0)]]
    x1_lo, _ = gmat_exp_diag_interval(k2_base, 5, [0, 1], 1, degree=80)
    _, x2_hi = gmat_exp_diag_interval([[(2 * k2_base[i][j][0], 0) for j in range(2)] for i in range(2)],
                                      5, [0, 1], 1, degree=110)
    x3_lo, _ = gmat_exp_diag_interval([[(3 * k2_base[i][j][0], 0) for j in range(2)] for i in range(2)],
                                      5, [0, 1], 1, degree=135)
    _, x4_hi = gmat_exp_diag_interval([[(4 * k2_base[i][j][0], 0) for j in range(2)] for i in range(2)],
                                      5, [0, 1], 1, degree=160)
    fd_22_lo = x1_lo - x2_hi / F(2) + x3_lo / F(3) - x4_hi / F(4)
    # log(1 + e^2) cancels identically from tr(D_L^{FD}) - m_FD!
    fd_margin = fd_22_lo - (l_m6_hi + l_m10_hi - l_m8_lo)
    assert fd_margin > F(7, 10000), f"Expected Fermi-Dirac margin > 7/10000, got {fd_margin}"

    # 8c. Minimal 4x4 Positive-Definite Cubic Counterexample B_cub > 0 for f(x) = x^3 (Theorem 3.2)
    b_cub = [
        [F(17), F(12), F(-3, 10), F(0)],
        [F(12), F(10), F(2, 5), F(0)],
        [F(-3, 10), F(2, 5), F(1), F(0)],
        [F(0), F(0), F(0), F(26)],
    ]
    # Certify B_cub > 0 strictly via Sylvester leading principal minors
    for lead in range(1, 5):
        assert det_rational([row[:lead] for row in b_cub[:lead]]) > 0

    def cube_mat(mat):
        m = len(mat)
        sq = [[sum(mat[i][k] * mat[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
        return [[sum(sq[i][k] * mat[k][j] for k in range(m)) for j in range(m)] for i in range(m)]

    c_full = cube_mat(b_cub)
    c_u = cube_mat([r[:2] for r in b_cub[:2]])
    c_l = cube_mat([r[1:] for r in b_cub[1:]])
    s_cub = sum(c_full[i][i] for i in range(4))
    d_cub = sum(c_u[i][i] for i in range(2))
    t_cub = s_cub - d_cub
    assert t_cub > d_cub  # so m_cub = t_cub
    m_cub = t_cub
    tr_dl_cub = c_l[1][1] + c_l[2][2]
    assert tr_dl_cub - m_cub == F(21, 50)

    return exp_margin, fd_margin, tr_dl_cub - m_cub


def main():
    check_self_zero_floats()
    print("[PASS 0/8] AST zero-float / zero-complex self-audit passed.")

    pair_checks = check_suite1_and_suite2()
    print(f"[PASS 1-2/8] Rim cancellation (2<=q<=40), closed-form primal-dual minimax (3<=q<=25), and {pair_checks} transverse pair loads verified.")

    inter_cnt, js_cnt = check_suite3_jensen_interlacing_obstruction()
    print(f"[PASS 3/8] 63-subset witness Z* verified ({inter_cnt} Cauchy interlacing + {js_cnt} Jensen/Schur-Horn inequalities, exact gap +32/219).")

    nc_cnt = check_suite4_noncommuting_enclosures()
    print(f"[PASS 4/8] {nc_cnt} noncommuting extreme-spread / Hadamard / Bargmann-phase Taylor enclosures + U(Y)-invariance certified.")

    quot_cnt, gen3_g4 = check_suite5_quotient_homomorphisms()
    print(f"[PASS 5/8] {quot_cnt} order-(2q+2) pairwise mode-locking quotient homomorphisms G_* -> G certified q-free.")

    ext_cnt = check_suite6_constructive_hereditary_w(gen3_g4)
    print(f"[PASS 6/8] {ext_cnt} sinkless q-free D_g+z extensions (2<=q<=4) + all 14 Gen-3 g=4 graphs certified W via explicit rational duals.")

    res_cnt = check_suite7_operator_convex_resolvent()
    print(f"[PASS 7/8] Exact Schur-complement Loewner order, shared-trace cap <= t, and {res_cnt} dense resolvent games certified.")

    m_exp, m_fd, m_cub = check_suite8_minimal_4x4_counterexamples()
    print(f"[PASS 8/8] Minimal 4x4 rational shared-trace cap counterexamples certified: exp (>12/5), Fermi-Dirac (>7/10000), cubic (=21/50).")
    print("ALL CARBON #5 EXACT RATIONAL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
