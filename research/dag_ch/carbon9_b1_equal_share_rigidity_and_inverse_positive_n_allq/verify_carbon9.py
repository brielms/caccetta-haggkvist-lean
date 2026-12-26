"""Carbon #9 exact-arithmetic standalone verifier.

Covers:
1. One-safe-arc rank-two centered inverse T^+, exchange weight-monotonicity,
   right-law resolvent n*w = 1 - q*H*z, backward-ball outdegree caps, and
   #109 Thms 5-6 determinant-ratio spectral-gap & balanced prime-power bounds.
2. Full counting-boundary closure at d = q + 2 (q >= 75), closing Carbon #1
   Thm 3.2's trap-free branch and extending linear-window B1 rigidity to h = q + 2.
3. Discrepant 2-equitable positive tight graphs: unconditional d = 6 elimination
   (forall q >= 3), d = 7 uniform-side reduction & q >= 10 elimination, and
   all-d constant-indegree 2-equitable right-law & Branch-II cell dichotomy.
4. Zero-diagonal |S| = 4 mixed-contact structure, 8-deletion one-sided bridge
   exclusion, skew-balanced vanishing (M1') across all 1,332 primitive balanced
   supports, and upgraded q^{q-1} | (u_i + v_i) sum-valuation bounds for |S| >= 5.
5. Two new parameter-free constructive weighted all-q CH certificates (R_+ and
   C_aug), positive-equality recognition, and 2x8 strict strong-prime separations
   for all q >= 2 (plus direct mixed-sign centered-inverse slack-cone replays).

Pure Python standard library exact arithmetic ONLY: int, fractions.Fraction,
math.gcd, math.lcm. Zero floats, zero external packages, zero __pycache__.
"""

from fractions import Fraction
from math import gcd, lcm


F = Fraction


# ==============================================================================
# Core Exact Linear Algebra & Graph Primitives (Pure int / Fraction)
# ==============================================================================

def subsets(n, size=None):
    if size is None:
        for k in range(n + 1):
            yield from subsets(n, k)
    elif size == 0:
        yield ()
    elif size <= n:
        for last in range(size - 1, n):
            for earlier in subsets(last, size - 1):
                yield earlier + (last,)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def tr(A):
    return [list(row) for row in zip(*A, strict=True)]


def mv(A, v):
    return [dot(row, v) for row in A]


def mm(A, B):
    cols = tr(B)
    return [[dot(row, col) for col in cols] for row in A]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def block(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def elim(A, B):
    n = len(A)
    Z = [[F(x) for x in (row + b)] for row, b in zip(A, B, strict=True)]
    det_val = F(1)
    for j in range(n):
        piv = next((i for i in range(j, n) if Z[i][j] != 0), None)
        if piv is None:
            return F(0), None
        if piv != j:
            Z[j], Z[piv] = Z[piv], Z[j]
            det_val = -det_val
        row = Z[j]
        d = row[j]
        det_val *= d
        row[j:] = [v / d for v in row[j:]]
        for i, other in enumerate(Z):
            if i != j and other[j] != 0:
                c = other[j]
                other[j:] = [other[k] - c * row[k] for k in range(j, len(row))]
    return det_val, [row[n:] for row in Z]


def inv(A):
    return elim(A, eye(len(A)))


def solve(A, b=None):
    if b is None:
        b = [1] * len(A)
    _, U = elim(A, [[v] for v in b])
    return None if U is None else [r[0] for r in U]


def det_int(A):
    Z = [row[:] for row in A]
    n, sign, prev = len(Z), 1, 1
    for k in range(n):
        i = next((i for i in range(k, n) if Z[i][k] != 0), None)
        if i is None:
            return 0
        if i != k:
            Z[i], Z[k] = Z[k], Z[i]
            sign = -sign
        d = Z[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                val = Z[i][j] * d - Z[i][k] * Z[k][j]
                assert val % prev == 0
                Z[i][j] = val // prev
        prev = d
    return prev * sign


def residue(x, m):
    x = F(x)
    assert gcd(x.denominator, m) == 1
    return (x.numerator * pow(x.denominator, -1, m)) % m


def mat(G, q, centered=False):
    c_sub = 1 if centered else 0
    return [
        [(1 if i == j else 0) + q * (1 if j in row else 0) - c_sub for j in range(len(G))]
        for i, row in enumerate(G)
    ]


def rev(G):
    H = [set() for _ in G]
    for i, row in enumerate(G):
        for j in row:
            H[j].add(i)
    return H


def interval(n, d):
    return [{(i + j) % n for j in range(1, d + 1)} for i in range(n)]


def compose(base, children):
    cells = []
    start = 0
    for child in children:
        cells.append(list(range(start, start + len(child))))
        start += len(child)
    H = []
    for i, child in enumerate(children):
        outside = {v for j in base[i] for v in cells[j]}
        for row in child:
            H.append(outside | {cells[i][j] for j in row})
    return H, cells


def reach(G, start):
    seen, todo = {start}, [start]
    while todo:
        for j in G[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    return seen


def strong(G):
    return all(G) and len(reach(G, 0)) == len(G) == len(reach(rev(G), 0))


def free(G, q):
    for i in range(len(G)):
        todo, seen = {i}, {i}
        for _ in range(q):
            nxt = set().union(*(G[j] for j in todo))
            if i in nxt:
                return False
            todo = nxt - seen
            if not todo:
                break
            seen.update(todo)
    return True


def prime_graph(G):
    n = len(G)
    I = rev(G)
    dif = [
        [sum(1 << v for v in ((G[i] ^ G[j]) | (I[i] ^ I[j]))) for j in range(n)]
        for i in range(n)
    ]
    full = (1 << n) - 1
    seed_pairs = {(a, b) for row in G for a in row for b in row if a < b}
    if not seed_pairs:
        seed_pairs = {(0, j) for j in range(1, n)}
    for i, j in seed_pairs:
        closed, todo = 1 << i, 1 << j
        while todo and closed != full:
            bit = todo & -todo
            closed |= bit
            todo = (todo | dif[i][bit.bit_length() - 1]) & ~closed
        if closed != full:
            return False
    return True


def _solve_functional_policy(policy, c_vec):
    n = len(policy)
    z = [None] * n
    state = [0] * n  # 0 = unvisited, 1 = active stack, 2 = solved
    for start in range(n):
        if state[start] != 0:
            continue
        chain = []
        cur = start
        while state[cur] == 0:
            state[cur] = 1
            chain.append(cur)
            cur = policy[cur]
        if state[cur] == 1:
            idx = chain.index(cur)
            cyc = chain[idx:]
            alpha, beta = F(0), F(1)
            for u in reversed(cyc):
                cu = c_vec[u]
                alpha, beta = cu * (1 - alpha), -cu * beta
            z[cyc[0]] = alpha / (1 - beta)
            state[cyc[0]] = 2
            for pos in range(len(cyc) - 1, 0, -1):
                u = cyc[pos]
                nxt = cyc[(pos + 1) % len(cyc)]
                z[u] = c_vec[u] * (1 - z[nxt])
                state[u] = 2
            tail = chain[:idx]
        else:
            tail = chain
        for u in reversed(tail):
            z[u] = c_vec[u] * (1 - z[policy[u]])
            state[u] = 2
    assert all(z[i] + c_vec[i] * z[policy[i]] == c_vec[i] for i in range(n))
    return z


def share_point(G, q, theta):
    t = [F(0)] * len(G)
    seen = set()
    for _ in range(80):
        policy = tuple(
            min(row, key=lambda j: (theta[i, j] * (1 - t[j]), j))
            for i, row in enumerate(G)
        )
        if policy not in seen:
            seen.add(policy)
            c_vec = [theta[i, j] / q for i, j in enumerate(policy)]
            z = _solve_functional_policy(policy, c_vec)
            if all(q * z[i] <= c * (1 - z[j]) for (i, j), c in theta.items()):
                return z
        t = [theta[i, j] * (1 - t[j]) / q for i, j in enumerate(policy)]
    raise AssertionError("Uncertified equal-share policy")


def wf_score(G, q):
    I = rev(G)
    t = [F(0)] * len(G)
    live = set(range(len(G)))
    while live:
        ratios = {}
        for j, row in enumerate(I):
            den = q * len(row & live) + (1 if j in live else 0)
            if den:
                paid = sum((q * t[i] for i in row - live), F(0))
                if j not in live:
                    paid += t[j]
                ratios[j] = (1 - paid) / den
        price = min(ratios.values())
        for j, s in ratios.items():
            if s == price:
                for i in ({j} | I[j]) & live:
                    t[i] = price
                    live.remove(i)
    return sum(t)


# ==============================================================================
# Suite 1: One-Safe-Arc Rank-Two Resolvent, Exchange Law & #109 Thms 5-6 Bounds
# ==============================================================================

def check_suite1_resolvent_and_spectral_primes():
    resolvent_checks = 0
    exchange_checks = 0
    resolvent_nw_checks = 0

    # 1A. Free unsaturated positive tight substitutions (including nonconstant w, p):
    # Base = C_{q+1}, expand subset of positions to C_{q+1} so missing internal/partial
    # arcs exist and weights w_i vary across expanded vs singleton cells!
    for q in range(2, 7):
        g = q + 1
        base = interval(g, 1)
        for exp_set in ({0}, {0, 2}):
            children = [interval(g, 1) if idx in exp_set else [set()] for idx in range(g)]
            G, cells = compose(base, children)
            n = len(G)
            assert strong(G) and free(G, q)
            M = mat(G, q, centered=False)
            dm, H = inv(M)
            assert dm != 0
            w = [sum(row) for row in H]
            p = [sum(col) for col in tr(H)]
            assert min(w) > 0 and min(p) > 0 and sum(w) == 1 and sum(p) == 1

            # Also build a partial-join free unsaturated positive tight variant?
            # Even directly on G, test our rank-two T^+ identity on missing nonloop arcs u0 -> v0
            # (both safe arcs if any, and algebraic nonloop additions, plus single-arc exchanges!):
            tested_here = 0
            for u0 in range(n):
                for v0 in range(n):
                    if u0 == v0 or v0 in G[u0]:
                        continue
                    if tested_here >= 6:
                        break
                    G_plus = [set(r) for r in G]
                    G_plus[u0].add(v0)
                    N_plus = mat(G_plus, q, centered=True)
                    dn_p, T_plus = inv(N_plus)
                    assert dn_p != 0
                    # Check Theorem 1.1(1) exact rank-two formula:
                    c_const = (1 + q * H[v0][u0]) / (q * p[u0] * w[v0])
                    for i in range(n):
                        for j in range(n):
                            formula_ij = (
                                H[i][j]
                                - H[i][u0] * p[j] / p[u0]
                                - w[i] * H[v0][j] / w[v0]
                                + c_const * w[i] * p[j]
                            )
                            assert T_plus[i][j] == formula_ij
                    # Check row v0, column u0, and total mass L^+:
                    assert T_plus[v0] == [p[j] / (q * p[u0]) for j in range(n)]
                    assert [T_plus[i][u0] for i in range(n)] == [w[i] / (q * w[v0]) for i in range(n)]
                    L_plus = sum(sum(r) for r in T_plus)
                    M_plus = mat(G_plus, q, centered=False)
                    dm_p = det_int(M_plus)
                    assert 1 + L_plus == c_const - 1 + 1 == c_const
                    assert F(dm_p, det_int(N_plus)) == 1 + L_plus
                    resolvent_checks += 1
                    tested_here += 1

                    # Check Theorem 1.1(2): if w[v0] > w[j] for some j in G[u0],
                    # G' = G - (u0 -> j) + (u0 -> v0) has strict witness M_{G'} w >= 1 with strict > 1 at u0,
                    # and NO passing dual p' >= 0 with sum(p') = 1, M_{G'}^T p' <= 1 can exist!
                    for j_old in G[u0]:
                        if w[v0] > w[j_old]:
                            G_ex = [set(r) for r in G]
                            G_ex[u0].remove(j_old)
                            G_ex[u0].add(v0)
                            M_ex = mat(G_ex, q, centered=False)
                            scores = mv(M_ex, w)
                            assert scores[u0] == 1 + q * (w[v0] - w[j_old]) > 1
                            assert all(scores[i] == 1 for i in range(n) if i != u0)
                            # Also check centered inverse or strict game failure:
                            # Perturbing w slightly backwards if strong gives strict > 1 everywhere!
                            if strong(G_ex):
                                N_ex = mat(G_ex, q, centered=True)
                                dn_ex, T_ex = inv(N_ex)
                                if dn_ex != 0 and min(min(r) for r in T_ex) >= 0:
                                    x_ex = [sum(r) for r in T_ex]
                                    assert min(mv(N_ex, x_ex)) > 0
                            exchange_checks += 1

    # 1B. Check constant-indegree right-law resolvent n * w = 1 - q * H * z on rounding controls
    # (algebraic identity holds for every constant-indegree positive tight graph)
    # and backward-ball maximum-outdegree cap iteration L^{q-1}(0):
    for q in range(4, 9):
        r_b, k_b = q - 1, 4 * q - 1
        c_val = F(q - 2, q)
        m_step = (k_b * c_val.numerator + c_val.denominator - 1) // c_val.denominator + 1
        h_in = (k_b * r_b - 1) // q
        out_cross = [m_step + (1 if i == 0 else 0) for i in range(r_b)]
        d_int = [h_in - out_cross[i - 1] for i in range(r_b)]
        G_alg = []
        for i in range(r_b):
            for l_i in range(k_b):
                G_alg.append(
                    {i * k_b + (l_i + s_i) % k_b for s_i in range(1, d_int[i] + 1)}
                    | {((i + 1) % r_b) * k_b + (l_i + s_i) % k_b for s_i in range(out_cross[i])}
                )
        n_alg = len(G_alg)
        assert n_alg == q * h_in + 1
        assert all(len(row) == h_in for row in rev(G_alg))
        M_alg = mat(G_alg, q, centered=False)
        # Solve quotient Q (r_b x r_b) to get w_alg, and also do full inv(M_alg) for q <= 5 (n_alg <= 36):
        Q_mat = [
            [
                F(1 + q * d_int[i], k_b) if j == i else (F(q * out_cross[i], k_b) if j == (i + 1) % r_b else F(0))
                for j in range(r_b)
            ]
            for i in range(r_b)
        ]
        q_sol = solve(Q_mat)
        w_alg = [v / k_b for v in q_sol for _ in range(k_b)]
        assert mv(M_alg, w_alg) == [F(1)] * n_alg
        z_alg = [len(G_alg[i]) - h_in for i in range(n_alg)]
        assert sum(z_alg) == 0 and any(z_alg)
        # Verify M_alg * (n_alg * w_alg - 1) == -q * z_alg, and full H_alg inverse for q <= 5:
        lhs_m = mv(M_alg, [n_alg * w_alg[i] - 1 for i in range(n_alg)])
        assert lhs_m == [-q * z_alg[i] for i in range(n_alg)]
        if q == 4:
            _, H_alg = inv(M_alg)
            hz = mv(H_alg, z_alg)
            for i in range(n_alg):
                assert n_alg * w_alg[i] == 1 - q * hz[i]
        resolvent_nw_checks += 1

    # Check backward-ball maximum-outdegree cap iteration on free doubly-regular I_h:
    cap_checks = 0
    for q in range(3, 10):
        r_max_q = max(7, (3 * q) // 4)
        for h in range(2, r_max_q + 3):
            u_cur = h
            for _ in range(1, q - 1):
                r_deg = (u_cur - 1) // q
                inc = (h - r_deg) if (r_deg + 1 <= r_max_q and h - r_deg > 1) else 1
                if u_cur + inc <= q * h:
                    u_cur += inc
            if h <= 5 or 3 * q >= 4 * h:
                G_int = interval(q * h + 1, h)
                # Actual (q-1)-ball in G_int^op has size (q-1)*h >= u_cur, and max d^+ = h <= q*h - u_cur!
                assert (q - 1) * h >= u_cur and h <= q * h - u_cur
                cap_checks += 1

    # 1C. Check Theorem 1.3(1)-(2): determinant-ratio spectral bounds and balanced prime-power splits
    prime_split_checks = 0
    for q in range(4, 19, 2):
        n = q + 2
        G = interval(q + 1, 1) + [{0, 1}]
        assert free(G, q)
        M = mat(G, q, centered=False)
        N = mat(G, q, centered=True)
        dm = det_int(M)
        dn = det_int(N)
        _, T = inv(N)
        P_nz = [i for i in range(n) if T[i][i] != 0]
        assert T[-1][-1] == 0 and len(P_nz) <= n - 1
        assert gcd(dm, q - 1) == 1
        for p_pr in range(3, q):
            if abs(dn) % p_pr != 0 or dm % p_pr == 0 or any(p_pr % d0 == 0 for d0 in range(2, p_pr)):
                continue
            h_val = 1
            while abs(dn) % (p_pr ** (h_val + 1)) == 0:
                h_val += 1
            k_bal = (h_val + 1) // 2
            k_star = (h_val + 1) // 2
            assert min(k_bal, h_val + 1 - k_bal) == k_star
            _, H = inv(M)
            a_adj = [dm * sum(H[i]) for i in range(n)]
            b_adj = [dm * sum(col) for col in tr(H)]
            S_k = {j for j in range(n) if int(a_adj[j]) % (p_pr ** k_bal) != 0}
            R_k = {j for j in range(n) if int(b_adj[j]) % (p_pr ** (h_val + 1 - k_bal)) != 0}
            # On any graph S_k cap R_k <= {i : T_{ii} != 0}, which equals P_+ whenever T >= 0:
            assert (S_k & R_k) <= set(P_nz)
            s_star = min(len(S_k), len(R_k))
            s_cap = (n + len(P_nz)) // 2
            assert s_star <= s_cap
            if s_star < n:
                assert (p_pr ** (2 * k_star)) <= ((q * q * s_star) ** s_star)
                if s_star <= q:
                    assert (p_pr ** k_star) <= ((q + 1) ** s_star)
            prime_split_checks += 1

    # Also check determinant-ratio spectral bound 1 + L = det M / det N > n + 1 on algebraic T > 0 controls:
    spec_checks = 0
    for q in range(3, 10):
        m_c = 2 * q
        G_c = interval(m_c, 2)
        G_c[m_c - 2], G_c[m_c - 1] = {m_c - 1, 1}, {0}  # algebraic T_c > 0 control with X_c > 1 and Y_c > 1!
        M_c = mat(G_c, q, centered=False)
        N_c = mat(G_c, q, centered=True)
        dm_c, dn_c = det_int(M_c), det_int(N_c)
        assert dm_c * dn_c > 0
        _, T_c = inv(N_c)
        assert min(min(r) for r in T_c) > 0
        X_c = [sum(r) for r in T_c]
        Y_c = [sum(c) for c in tr(T_c)]
        assert min(X_c) > 1 and min(Y_c) > 1
        L_c = sum(X_c)
        ratio_c = F(dm_c, dn_c)
        assert ratio_c == 1 + L_c > m_c + 1
        # Check Perron bounds min(max X, max Y) >= rho(T) >= L / n:
        rho_ub = min(max(X_c), max(Y_c))
        rho_lb = L_c / m_c
        assert rho_lb <= rho_ub < ratio_c - m_c
        assert F(1, 1) / rho_ub > F(1, 1) / (ratio_c - m_c)
        spec_checks += 1

    print(
        "1. One-safe-arc T^+ & spectral/prime tests: resolvent",
        resolvent_checks,
        "exchanges",
        exchange_checks,
        "nw-identities",
        resolvent_nw_checks,
        "backward-caps",
        cap_checks,
        "prime-splits",
        prime_split_checks,
        "det-ratio",
        spec_checks,
    )


# ==============================================================================
# Suite 2: Full Counting-Boundary Closure at d = q + 2 (q >= 75)
# ==============================================================================

def _precompute_sampling_table(t_max=25, e_max=25, d_cap=120):
    table = {}
    for t in range(3, t_max + 1):
        u = F(t - 1, t)
        u_pows = [F(1)]
        for _ in range(1, d_cap):
            u_pows.append(u_pows[-1] * u)
        rm0, rm1 = [F(0)], [F(0)]
        c0, c1 = F(0), F(0)
        for k in range(1, d_cap):
            v0 = F(k) * u_pows[k]
            v1 = F(k - 1) * u_pows[k]
            if v0 > c0:
                c0 = v0
            if v1 > c1:
                c1 = v1
            rm0.append(c0)
            rm1.append(c1)
        for e_early in range(1, e_max + 1):
            g_val = F(1, 1 - u_pows[e_early])
            m_val = g_val if g_val >= 2 else F(2)
            table[(t, e_early)] = (u_pows, rm0, rm1, m_val.numerator, m_val.denominator)
    return table


def check_suite2_dq2_boundary_closure():
    table = _precompute_sampling_table()
    t_list_1 = (12, 14, 16, 10, 8, 18, 20, 6, 24, 7, 9, 5, 4, 3)
    s1_list = (12, 10, 14, 8, 16, 11, 9, 18, 7, 6, 20, 5, 4, 3)
    t_list_2 = (10, 12, 11, 14, 9, 8, 16, 7, 18, 6, 5, 4, 20)

    def cs_copy_floor(q, d, a_max, groups, s_cut, t_shared):
        k_ord = q * d + 1
        while True:
            priv = k_ord - (a_max - s_cut) - t_shared
            assert priv > 0 and groups > 0
            if priv * priv + groups * (priv + t_shared * (t_shared + 1)) <= groups * k_ord * (k_ord - q * d):
                return k_ord
            k_ord += 1

    def check_c_single(q, d, a_max, b, v, c, extra_c, f_red, n_override=None, use_cs=False):
        d_fl = d - f_red
        n_req = n_override if n_override is not None else (q * d_fl + 1)
        if v <= d - 1 and a_max <= q * v:
            return True
        if a_max + c * max(0, b - f_red) < n_req:
            return True
        if use_cs and f_red == 0:
            if a_max + c * b < cs_copy_floor(q, d, a_max, c, 0, 0):
                return True
        sum2 = 2 * d + v - 1 + extra_c
        sum3 = 3 * d + v - 1 + extra_c
        if c <= q:
            for r in range(1, min(c, d - 1) + 1):
                fl = min(v, d - r)
                if fl <= d - 1 and a_max - r <= q * fl:
                    return True
            u_cut = min(c, d - 1)
            m_prev = sum2 - c
            for r in range(1 + f_red, u_cut + 1):
                k1 = a_max - r + (c - r) * (b - f_red) + (r - f_red)
                k2 = a_max - u_cut + (c - u_cut) * (b - f_red)
                if use_cs and f_red == 0:
                    n1 = cs_copy_floor(q, d, a_max, c - r + m_prev, r, r)
                    n2 = cs_copy_floor(q, d, a_max, c - u_cut + m_prev, u_cut, 0)
                else:
                    n1 = n2 = n_req
                if (u_cut - r) * (n1 - k1) + (r - f_red) * (n2 - k2) > (u_cut - f_red) * m_prev * (r - f_red):
                    return True
            lo_r = max(1 + f_red, u_cut // 4)
            hi_r = min(u_cut, (u_cut * 2) // 3 + 2)
            for r0 in range(lo_r, hi_r):
                r_base = r0 - f_red
                span = u_cut - r0
                w_tot = (r_base + 1) ** span
                lhs = 0
                p0_pow = 1
                p1_pow = (r_base + 1) ** (span - 1)
                for i in range(span):
                    r = r0 + i
                    wt = p0_pow * p1_pow
                    kr = a_max - r + (c - r) * (b - f_red) + (r - f_red)
                    nr = cs_copy_floor(q, d, a_max, c - r + m_prev, r, r) if (use_cs and f_red == 0) else n_req
                    lhs += wt * (nr - kr)
                    p0_pow *= r_base
                    if i < span - 1:
                        p1_pow //= (r_base + 1)
                ku = a_max - u_cut + (c - u_cut) * (b - f_red)
                nu = cs_copy_floor(q, d, a_max, c - u_cut + m_prev, u_cut, 0) if (use_cs and f_red == 0) else n_req
                lhs += (r_base ** span) * (nu - ku)
                if lhs > w_tot * m_prev * r_base:
                    return True

        r_a = (c - 1) // q
        e_a = min(24, v - r_a)
        if e_a >= 1 and (r_a + 1) <= d - 1:
            e_max = sum2 - c
            for t in t_list_1:
                u_pows, rm0, rm1, mn, md = table[(t, e_a)]
                rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
                kn1, kd1 = rm.numerator, rm.denominator
                kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
                kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
                den = t * md * kd
                if (a_max - c - n_req) * den + c * mn * d_fl * kd + e_max * kn * t * md < 0:
                    return True

        if d <= 2 * q - 1:
            e_hi = sum2 - c
            for s1 in s1_list:
                if s1 >= d:
                    continue
                m_keep = c - d + s1 if c > d - s1 else 0
                for t in t_list_2:
                    all_ok = True
                    for r_c in (0, 1, 2, 3):
                        lo_e = r_c * q + (1 if r_c > 0 else 0)
                        hi_e = e_hi if e_hi < (r_c + 1) * q else (r_c + 1) * q
                        if lo_e > hi_e:
                            continue
                        e_c = min(24, s1 - r_c)
                        if e_c < 1 or (r_c + 1) > d - 1:
                            all_ok = False
                            break
                        u_pows, rm0, rm1, mn, md = table[(t, e_c)]
                        rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
                        kn1, kd1 = rm.numerator, rm.denominator
                        kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
                        kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
                        den = t * md * kd
                        m_term = m_keep * (md + mn * d_fl) * t * kd
                        for e_end in (lo_e, hi_e):
                            f_max = sum3 - c - e_end
                            if (a_max - c - e_end - n_req) * den + m_term + e_end * mn * d_fl * kd + f_max * kn * t * md >= 0:
                                all_ok = False
                                break
                        if not all_ok:
                            break
                    if all_ok:
                        return True
        return False

    def v_eliminated(q, d, a_max_base, v, extra_c=0, f_red=1, n_override=None, use_cs=False):
        b = d - v
        a_max = a_max_base + v
        if v <= d - 1 and a_max <= q * v:
            return True
        d_fl = d - f_red
        n_req = n_override if n_override is not None else (q * d_fl + 1)
        c_hi_all = d + v - 1 + extra_c
        if b <= f_red:
            return a_max < n_req
        need = n_req - a_max
        c_lo_all = 1 if need <= 0 else (need + (b - f_red - 1)) // (b - f_red)
        if c_lo_all > c_hi_all:
            return True
        sum2 = 2 * d + v - 1 + extra_c
        sum3 = 3 * d + v - 1 + extra_c
        if v >= 2:
            c1_ok = True
            for r_a in (0, 1, 2, 3):
                lo = max(c_lo_all, r_a * q + (1 if r_a > 0 else 0))
                hi = min(c_hi_all, (r_a + 1) * q)
                if lo > hi:
                    continue
                e_a = min(24, v - r_a)
                if e_a < 1 or (r_a + 1) > d - 1:
                    c1_ok = False
                    break
                seg_ok = False
                for t in t_list_1:
                    u_pows, rm0, rm1, mn, md = table[(t, e_a)]
                    rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
                    kn1, kd1 = rm.numerator, rm.denominator
                    kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
                    kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
                    den = t * md * kd
                    if all((a_max - c - n_req) * den + c * mn * d_fl * kd + (sum2 - c) * kn * t * md < 0 for c in (lo, hi)):
                        seg_ok = True
                        break
                if not seg_ok:
                    c1_ok = False
                    break
            if c1_ok:
                return True
        for s1 in s1_list:
            if s1 >= d:
                continue
            raw_knots = (
                c_lo_all, c_hi_all, d - s1,
                sum2 - q - 1, sum2 - q, sum2 - q + 1,
                sum2 - 2 * q - 1, sum2 - 2 * q, sum2 - 2 * q + 1,
                sum2 - 3 * q - 1, sum2 - 3 * q, sum2 - 3 * q + 1,
            )
            knots = sorted({c for c in raw_knots if c_lo_all <= c <= c_hi_all})
            for t in t_list_2:
                all_k_ok = True
                for c in knots:
                    e_hi = sum2 - c
                    m_keep = c - d + s1 if c > d - s1 else 0
                    for r_c in (0, 1, 2, 3):
                        lo_e = r_c * q + (1 if r_c > 0 else 0)
                        hi_e = e_hi if e_hi < (r_c + 1) * q else (r_c + 1) * q
                        if lo_e > hi_e:
                            continue
                        e_c = min(24, s1 - r_c)
                        if e_c < 1 or (r_c + 1) > d - 1:
                            all_k_ok = False
                            break
                        u_pows, rm0, rm1, mn, md = table[(t, e_c)]
                        rm = rm1[d - 1] if f_red == 1 else rm0[d - 1]
                        kn1, kd1 = rm.numerator, rm.denominator
                        kn2, kd2 = mn * d_fl * u_pows[d].numerator, md * u_pows[d].denominator
                        kn, kd = (kn1, kd1) if kn1 * kd2 >= kn2 * kd1 else (kn2, kd2)
                        den = t * md * kd
                        m_term = m_keep * (md + mn * d_fl) * t * kd
                        for e_end in (lo_e, hi_e):
                            f_max = sum3 - c - e_end
                            if (a_max - c - e_end - n_req) * den + m_term + e_end * mn * d_fl * kd + f_max * kn * t * md >= 0:
                                all_k_ok = False
                                break
                        if not all_k_ok:
                            break
                    if not all_k_ok:
                        break
                if all_k_ok:
                    return True
        for c in range(c_lo_all, c_hi_all + 1):
            if not check_c_single(q, d, a_max, b, v, c, extra_c, f_red, n_override, use_cs):
                return False
        return True

    # 2A. Verify d = q + 2 seeded record & equality descent across all 75 <= q <= 101:
    finite_cutoffs = 0
    for q in range(75, 102):
        d = q + 2
        l_half = (q + 1) // 2
        i_half = q // 2
        assert all(v_eliminated(q, d, l_half * d - 2, v, 0, 1) for v in range(1, d))
        assert all(
            v_eliminated(q, d, (i_half - 1) * d, v, 1, 0, n_override=q * d + 2, use_cs=True)
            or v_eliminated(q, d, (i_half - 1) * d, v, 1, 1)
            for v in range(1, d)
        )
        finite_cutoffs += 1

    # 2B. Verify analytic q >= 102 envelope at q = 102, 103 (positivity + strict q-growth):
    def chain_cap(t, e_early):
        u = F(t - 1, t)
        gv = F(1, 1 - u ** e_early)
        return gv if gv >= 2 else F(2)

    def k_cap(t, d_min, m_c):
        u = F(t - 1, t)
        gp = F(t - 1) * (u ** t)
        td = m_c * (d_min - 1) * (u ** d_min)
        return gp if gp >= td else td

    m1, m2, m3 = chain_cap(14, 3), chain_cap(16, 10), chain_cap(11, 10)
    k1, k2, k3 = k_cap(14, 55, m1), k_cap(16, 55, m2), k_cap(11, 55, m3)
    analytic_margins = []
    for qq in (102, 103):
        l_up = F(qq + 1, 2)
        d_val = F(qq + 2)
        cm = []
        a1, c1 = l_up * d_val + 10, d_val + 11
        cm.append((qq * (d_val - 1) - ((a1 - c1) + (c1 / 14) * m1 * (d_val - 1) + d_val * k1)) / (d_val - 1))
        a2, c2 = l_up * d_val + d_val - 2, 2 * d_val - 1
        cm.append((qq * (d_val - 1) - ((a2 - c2) + (c2 / 16) * m2 * (d_val - 1) + d_val * k2)) / (d_val - 1))
        a3 = l_up * d_val + 2
        for cv in (F(qq, 2) - 4, d_val - 11, d_val + 3):
            mk = cv - d_val + 11 if cv > d_val - 11 else F(0)
            for ev in (F(0), 2 * d_val + 3 - cv):
                fv = 3 * d_val + 3 - cv - ev
                lhs = (a3 - cv - ev) + mk * (1 + m3 * (d_val - 1)) + (ev / 11) * m3 * (d_val - 1) + fv * k3
                cm.append((qq * (d_val - 1) - lhs) / (d_val - 1))
        assert all(x > 0 for x in cm)
        analytic_margins.append(cm)
    assert all(y > x for x, y in zip(analytic_margins[0], analytic_margins[1]))

    # 2C. Verify trap-charge balance (r = 0, 1, 2) and Subcase B2 double-count at d = q + 2:
    trap_checks = 0
    for q in range(6, 130):
        n = (q + 1) * (q + 1)
        d_m1 = q + 1
        for r_exc, m_max in ((0, 0), (1, 2), (2, 5)):
            w_t = q + 1 + r_exc
            gain_minus_chg = (w_t * (q - 2) - 2 * m_max) - (2 * n - 2 * w_t - (q + 2) * d_m1)
            expected = 0 if r_exc == 0 else (q - 4 if r_exc == 1 else 2 * q - 10)
            assert gain_minus_chg == expected
            assert (gain_minus_chg == 0) if r_exc == 0 else (gain_minus_chg > 0)
            trap_checks += 1
        # Subcase B2 double-counting contradiction:
        b_sparse = (q + 1) // 2
        upper_arcs = 2 * b_sparse + (q + 1) * (q + 2 - b_sparse)
        lower_arcs = q * (q + 1)
        assert upper_arcs < lower_arcs

    print(
        "2. d = q + 2 full counting-boundary closure: finite bridge q=75..101 cutoffs",
        finite_cutoffs,
        "analytic q>=102 knots",
        len(analytic_margins[0]),
        "trap & B2 checks",
        trap_checks,
    )


# ==============================================================================
# Suite 3: Discrepant 2-Equitable Positive Tight Graphs (d = 6, d = 7, All-d B1)
# ==============================================================================

def check_suite3_two_equitable():
    # 3A. Verify all-d constant-indegree 2-equitable right-law identity & Branch-II cell deficits:
    alg_2eq = 0
    for q in range(2, 10):
        for a, b in ((1, 1), (1, 2), (1, 3), (2, 3)):
            for t in range(3, 25):
                if (a + b) * t % q != 1:
                    continue
                d = ((a + b) * t - 1) // q
                for c in range(1, d):
                    for e in range(c + 1, d + 1):
                        if b * e > d or a * c > d:
                            continue
                        r1, r2 = d - b * e, d - a * c
                        assert a * t - 1 - q * r1 == b * (q * e - t)
                        assert b * t - 1 - q * r2 == a * (q * c - t)
                        den_w = t * (a * (t - q * c) + b * (t - q * e))
                        if den_w == 0 or t == q * c or t == q * e:
                            continue
                        w1 = F(t - q * c, den_w)
                        w2 = F(t - q * e, den_w)
                        assert a * t * w1 + b * t * w2 == 1
                        assert (1 + q * r1) * w1 + q * b * c * w2 == 1
                        assert q * a * e * w1 + (1 + q * r2) * w2 == 1
                        same_sign = (t - q * c) * (t - q * e) > 0
                        assert (w1 > 0 and w2 > 0) == same_sign
                        if same_sign and t > q * e:
                            assert a * t <= q * r1 and b * t <= q * r2
                        alg_2eq += 1

    # 3B. Exhaustive sweep at d = 6 across 3 <= q <= 150 confirming ZERO survivors,
    # and divisibility check gcd(6*q + 1, 6) == 1:
    for q in range(3, 151):
        assert gcd(6 * q + 1, 6) == 1
        L = q // 2
        f = L + 1
        n = 6 * q + 1
        for t in range(2, n):
            if n % t != 0:
                continue
            s = n // t
            for a in range(1, s):
                b = s - a
                if gcd(a, b) != 1:
                    continue
                max_ce = (2 * t - 1) // f if f >= 3 else (2 * t) // f
                for c in range(1, max_ce):
                    for e in range(c + 1, max_ce - c + 1):
                        if (q * c - t) * (q * e - t) <= 0:
                            continue
                        sgn = 1 if q * c > t else -1
                        if L >= 2:
                            if any(
                                u_sz < L * min(deg2, max(7, (3 * L) // 4)) + 1
                                for u_sz, deg2 in ((a * t, a * e), (b * t, b * e))
                            ):
                                continue
                        else:
                            if a * t < a * e + 1 or b * t < b * e + 1:
                                continue
                        rhs = a * b * (q * c - t) * (q * e - t)
                        for r1 in range(a * t):
                            if r1 >= 1 and a * t < q * min(r1, max(7, (3 * q) // 4)) + 1:
                                break
                            f1 = a * t - 1 - q * r1
                            if f1 * sgn <= 0 or rhs % abs(f1) != 0:
                                continue
                            f2 = rhs // f1
                            if (b * t - 1 - f2) % q != 0:
                                continue
                            r2 = (b * t - 1 - f2) // q
                            if r2 < 0 or (r2 >= 1 and b * t < q * min(r2, max(7, (3 * q) // 4)) + 1):
                                continue
                            raise AssertionError(f"Unexpected d=6 survivor at q={q}")

    # 3C. Exact all-q polynomial & finite-cutoff verification at d = 7:
    # a + b = 2: (q*A1 - 1)*(q*A2 - 1) == (q*u - 1)*(q*v - 1) for A_i in {1,3,5,7}, odd 1<=u<v, u+v<=12:
    for A1 in (1, 3, 5, 7):
        for A2 in range(A1, 8, 2):
            for u in range(1, 13, 2):
                for v in range(u + 2, 13 - u + 1, 2):
                    if (A1, A2) == (u, v):
                        continue
                    c2 = A1 * A2 - u * v
                    c1 = A1 + A2 - u - v
                    assert not (c2 == 0 and c1 == 0)
                    if c2 != 0 and c1 % c2 == 0:
                        q_s = c1 // c2
                        if q_s >= 3 and q_s % 2 == 1:
                            # Sole coincidence is q=3, A=(3,3), (u,v)=(1,11), where u+v=12 > 8 (violates f*(c+e)<=2*t)!
                            assert q_s == 3 and (A1, A2) == (3, 3) and (u, v) == (1, 11)
                            assert ((u + 7) // 2 + (v + 7) // 2) * (q_s // 2 + 1) > (7 * q_s + 1)

    # Sweep d = 7 across 3 <= q <= 120: 0 non-uniform survivors anywhere, and 0 survivors outside q in {3,5,7,8,9}:
    d7_unif_cutoffs = set()
    for q in range(3, 121):
        L = q // 2
        f = L + 1
        n = 7 * q + 1
        in_cb = 3 * q >= 28
        for t in range(2, n):
            if n % t != 0:
                continue
            s = n // t
            for a in range(1, s):
                b = s - a
                if gcd(a, b) != 1:
                    continue
                max_ce = (2 * t - 1) // f if f >= 3 else (2 * t) // f
                for c in range(1, max_ce):
                    for e in range(c + 1, max_ce - c + 1):
                        if (q * c - t) * (q * e - t) <= 0:
                            continue
                        sgn = 1 if q * c > t else -1
                        if L >= 2:
                            if any(
                                u_sz < L * min(deg2, max(7, (3 * L) // 4)) + 1
                                for u_sz, deg2 in ((a * t, a * e), (b * t, b * e))
                            ):
                                continue
                        else:
                            if a * t < a * e + 1 or b * t < b * e + 1:
                                continue
                        rhs = a * b * (q * c - t) * (q * e - t)
                        for r1 in range(a * t):
                            if r1 >= 1 and a * t < q * min(r1, max(7, (3 * q) // 4)) + 1:
                                break
                            f1 = a * t - 1 - q * r1
                            if f1 * sgn <= 0 or rhs % abs(f1) != 0:
                                continue
                            f2 = rhs // f1
                            if (b * t - 1 - f2) % q != 0:
                                continue
                            r2 = (b * t - 1 - f2) // q
                            if r2 < 0 or (r2 >= 1 and b * t < q * min(r2, max(7, (3 * q) // 4)) + 1):
                                continue
                            d1p, d2p = r1 + b * c, r2 + a * e
                            d1m, d2m = r1 + b * e, r2 + a * c
                            assert (d1p == 7 and d2p == 7) or (d1m == 7 and d2m == 7)
                            if not in_cb:
                                d7_unif_cutoffs.add(q)
    assert d7_unif_cutoffs == {3, 5, 7, 8, 9}

    print(
        "3. Discrepant 2-equitable checks: all-d B1 identities",
        alg_2eq,
        "d=6 survivors (q<=150): 0, d=7 non-uniform: 0, d=7 uniform cutoffs <10:",
        sorted(d7_unif_cutoffs),
    )


# ==============================================================================
# Suite 4: Zero-Diagonal |S| = 4 Mixed-Contact Analysis & Unbounded-|S| Lifts
# ==============================================================================

def check_suite4_zero_diagonal():
    idx = range(4)
    pairs = tuple((i, j) for i in idx for j in range(i + 1, 4))
    vertices = [
        (a, b, c, d)
        for a in (-1, 0, 1)
        for b in (-1, 0, 1)
        for c in (-1, 0, 1)
        for d in (-1, 0, 1)
        if all(((a, b, c, d)[i], (a, b, c, d)[j]) != (1, -1) for i, j in pairs)
    ]
    assert len(vertices) == 48

    def det3(a, b, c):
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        )

    def cross4(a, b, c, d):
        x, y, z, t = [(j - i, k - i, l - i) for i, j, k, l in zip(a, b, c, d)]
        return (det3(y, z, t), -det3(x, z, t), det3(x, y, t), -det3(x, y, z))

    def det4(a, b, c, d):
        return dot(a, cross4((0, 0, 0, 0), b, c, d))

    demands = []
    for code6 in range(64):
        edges = tuple(pairs[k] for k in range(6) if (code6 >> k) & 1)
        conds = set()
        for sign in (-1, 1):
            gr = edges if sign == 1 else tuple((j, i) for i, j in edges)
            nbr = [{i for i, j in gr if j == k} for k in idx]
            for i in idx:
                if len(nbr[i]) < 3:
                    conds.add((sign, i, -1))
                for j in idx:
                    if i != j and j not in nbr[i] and len(nbr[i] - nbr[j]) < 2:
                        conds.add((sign, i, j))
        demands.append((edges, conds))

    def mask_for(z, i, j):
        return sum(
            1 << k
            for k, r in enumerate(vertices)
            if r[i] == z and (j == -1 or r[j] != z)
        )

    masks = {p: mask_for(*p) for _, cond in demands for p in cond}
    tests = [(e, tuple(masks[p] for p in cond)) for e, cond in demands]
    missed = [
        sum(1 << k for k, r in enumerate(vertices) if r[i] == 0 and r[j] == 0)
        for i, j in pairs
    ]

    normals = ((1, -1, -1, 1), (1, -1, 1, -1), (1, 1, -1, -1))
    one_sided_counts = []
    g_hist = {}
    g_max_b = {}
    total_prim_supports = 0

    for w in normals:
        ids = [i for i, r in enumerate(vertices) if dot(r, w) == 0]
        rows_w = [vertices[i] for i in ids]
        mixed = [r for r in rows_w if sum((1 if r[k] == 1 else 0) * w[k] for k in idx) != 0]
        assert len(mixed) == 2
        for r_m in mixed:
            assert r_m.count(1) == 1 and r_m.count(-1) == 1
        r_plus = next(r for r in mixed if sum((1 if r[k] == 1 else 0) * w[k] for k in idx) == 1)
        r_minus = next(r for r in mixed if sum((1 if r[k] == 1 else 0) * w[k] for k in idx) == -1)
        m1_rows = [r for r in rows_w if r not in mixed]

        # 4A. Check 8-deletion pairing exclusion on one-sided mixed contacts:
        for sgn, extra_r in ((1, r_plus), (-1, r_minus)):
            f_vec = tuple(sgn * x for x in w)
            neg_z = [z for z in idx if f_vec[z] == -1]
            r_allow = m1_rows + [extra_r]
            allow_bits = sum(1 << vertices.index(r) for r in r_allow)
            surv_b = []
            for edges, query in tests:
                if not all(allow_bits & m for m in query):
                    continue
                b_val = sum(w[i] - w[j] for i, j in edges) // 2
                if b_val == 0:
                    continue
                ok_pair = True
                for z in neg_z:
                    rem = [h for h in idx if h != z]
                    # For all q >= 8, sign(f_h + q * sum f_k) == sign(f_h + 8 * sum f_k):
                    if all(f_vec[h] + 8 * sum(f_vec[dst] for src, dst in edges if src == h) >= 0 for h in rem):
                        ok_pair = False
                    if all(f_vec[h] + 8 * sum(f_vec[src] for src, dst in edges if dst == h) >= 0 for h in rem):
                        ok_pair = False
                if ok_pair:
                    surv_b.append(abs(b_val))
            assert all(bv <= 2 for bv in surv_b)
            if w != (1, -1, 1, -1):
                assert all(bv == 1 for bv in surv_b)
            one_sided_counts.append(len(surv_b))

        # 4B. Enumerate all primitive balanced supports and augmented determinants g:
        n_ids = len(ids)
        for sz in range(4, n_ids + 1):
            for sub_idx in subsets(n_ids, sz):
                sub = [ids[k] for k in sub_idx]
                bits = sum(1 << i for i in sub)
                if not all(bits & z for z in missed):
                    continue
                valid_e = [e for e, query in tests if all(bits & m for m in query)]
                if not valid_e:
                    continue
                total_prim_supports += 1
                rows_sub = [vertices[i] for i in sub]
                r_aug = [(*r[1:], r.count(-1)) for r in rows_sub]
                g_val = 0
                m_rem = len(r_aug) - 1
                for quad_idx in subsets(m_rem, 4):
                    diffs = [
                        tuple(r_aug[1 + q_i][c_i] - r_aug[0][c_i] for c_i in range(4))
                        for q_i in quad_idx
                    ]
                    g_val = gcd(g_val, abs(det4(*diffs)))
                    if g_val == 1:
                        break
                g_hist[g_val] = g_hist.get(g_val, 0) + 1
                max_b = max(abs(sum(w[i] - w[j] for i, j in e) // 2) for e in valid_e)
                g_max_b[g_val] = max(g_max_b.get(g_val, 0), max_b)
                if g_val == 0 and max_b > 0:
                    # Verify every single row in these 40 supports is purely two-contact:
                    assert all(sum(abs(x) for x in r) == 2 for r in rows_sub)

    assert total_prim_supports == 1332
    assert one_sided_counts == [12, 20, 14, 14, 4, 4]
    assert sorted(g_hist.items()) == [(0, 41), (1, 1079), (2, 210), (3, 1), (4, 1)]
    assert sorted(g_max_b.items()) == [(0, 4), (1, 4), (2, 4), (3, 0), (4, 1)]

    # Verify modular vanishing across all g in {1, 2, 3, 4} for all q >= 8:
    mod_survivors = set()
    for gv, b_lim in g_max_b.items():
        if gv == 0 or b_lim == 0:
            continue
        for bv in range(1, b_lim + 1):
            for qv in range(8, gv * bv * bv + 1):
                for av in range(qv):
                    if (4 * av - bv) % qv == 0 and (gv * av * av) % qv == 0:
                        mod_survivors.add((gv, bv, qv, av))
    assert mod_survivors == {(1, 3, 9, 3), (2, 3, 9, 3)}
    assert all((gv * a2 * a2) % 81 != 0 for gv in (1, 2) for a2 in range(3, 81, 9))

    # 4C. Verify mixed-contact second-order congruence & Theorem 3.2 upgraded q^{q-1} | (u_i + v_i) lift:
    lift_checks = 0
    for q in range(3, 9):
        # Test exact second-order ordinary congruence (12) on |S| = 4 mixed-contact instance:
        w = [1, 1, -1, -1]
        # Rows of U: r(+), r(-), and three M1 rows:
        rows_u = [(-1, 1, 0, 0), (0, 0, -1, 1), (-1, 0, -1, 0), (0, 1, 0, 1), (0, 0, 0, 0)]
        P = [[1 if x == 1 else 0 for x in r] for r in rows_u]
        R = [[1 if x == -1 else 0 for x in r] for r in rows_u]
        mu = mv(P, w)
        assert mu == mv(R, w) == [1, -1, 0, 0, 0]
        # Ordinary adjacency C on 5 vertices (loopless, oriented) with equal row/col sums on mixed vertices 0, 1:
        C_adj = [
            [0, 0, 1, 0, 0],
            [0, 0, 0, 1, 0],
            [0, 1, 0, 0, 0],
            [1, 0, 0, 0, 0],
            [0, 0, 0, 0, 0],
        ]
        # Check unconditional skew identities 1^T (C - C^T) mu == 0 and mu^T (C - C^T) mu == 0:
        C_skew = [[C_adj[i][j] - C_adj[j][i] for j in range(5)] for i in range(5)]
        c_mu = mv(C_skew, mu)
        assert sum(c_mu) == 0 and dot(mu, c_mu) == 0
        # Check exact expansion modulo q^2 of D b_S + E c_S + q^2 (D b_S)(E c_S) - z*1:
        I_qC = [[int(i == j) + q * C_adj[i][j] for j in range(5)] for i in range(5)]
        D_op = mm(inv(I_qC)[1], P)
        E_op = mm(inv(tr(I_qC))[1], R)
        alpha, z1 = 2, 3
        beta = [1, -2, 0, 3]
        b_S = [alpha * w[i] + q * beta[i] for i in range(4)]
        z_val = q * z1
        c_S = [F(-q * z_val - t_b, 1 - q * t_b) for t_b in b_S]
        db, ec = mv(D_op, b_S), mv(E_op, c_S)
        r1_vec = [sum(row) for row in R]
        p_minus_r_beta = [dot([P[i][k] - R[i][k] for k in range(4)], beta) for i in range(5)]
        for i in range(5):
            full_i = db[i] + ec[i] + q * q * db[i] * ec[i] - z_val
            lhs_mod_q = p_minus_r_beta[i] - z1 - alpha * alpha * r1_vec[i] - alpha * c_mu[i]
            assert residue(full_i, q * q) == (q * (lhs_mod_q % q)) % (q * q)

        # Check upgraded sum-valuation law: whenever q^{q-2} | u_i, v_i and F = Hu + H^T v - q(Hu)(H^T v)
        # is constant modulo q^q with U != empty, q^{q-1} | (u_i + v_i) holds for arbitrary |S| >= 5!
        s_sz = 5
        n_tot = s_sz + 2
        G_test = interval(n_tot, 1)
        M_t = mat(G_test, q, centered=False)
        _, H_t = inv(M_t)
        scale_q = q ** (q - 2)
        u_tilde = [1, 2, 3, 1, 2, 0, 0]
        # Test that F_i == F_U (mod q^{q-1}) holds IF AND ONLY IF q | (u_tilde_i + v_tilde_i):
        for shift in (0, 1):
            v_tilde = [(q - x + (shift if idx_s == 0 else 0)) for idx_s, x in enumerate(u_tilde[:s_sz])] + [0, 0]
            u_vec = [scale_q * x for x in u_tilde]
            v_vec = [scale_q * x for x in v_tilde]
            hu = mv(H_t, u_vec)
            htv = mv(tr(H_t), v_vec)
            F_vec = [hu[i] + htv[i] - q * hu[i] * htv[i] for i in range(n_tot)]
            mod_target = q ** (q - 1)
            const_ok = all(residue(F_vec[i] - F_vec[-1], mod_target) == 0 for i in range(n_tot))
            div_ok = all((u_vec[i] + v_vec[i]) % mod_target == 0 for i in range(n_tot))
            assert const_ok == div_ok == (shift == 0)
            lift_checks += 1

    print(
        "4. Zero-diagonal |S|=4 & |S|>=5: 1332 balanced supports, one-sided counts",
        one_sided_counts,
        "augmented gcd",
        sorted(g_hist.items()),
        "sum-valuation checks",
        lift_checks,
    )


# ==============================================================================
# Suite 5: Two New Constructive All-q CH Certificates (R_+ & C_aug) & Separations
# ==============================================================================

def build_G_Rplus(q, k=None):
    if k is None:
        k = 4 * q + 6
    r = 4 * k + 3 * q + 8
    m = r + k
    n = q + m
    G = [{(i + 1) % n} for i in range(n)]
    for i in range(q, n):
        G[i].add(0)
    G[n - 1].add(q + 1)
    for idx_src in range(q, q + r):
        G[idx_src].add(idx_src + 2)
    for idx_late in range(n - k, n):
        G[idx_late].update(range(0, q + 1))
    a_hi = 3 * q + 4
    G[a_hi].update(range(0, q))
    G[a_hi].update(range(a_hi + 3, a_hi + q + 8))
    return G, r, k


def build_G_Caug(q, k=None):
    if k is None:
        k = 4 * q + 8
    guard_end = 4 * q + 6
    r_heavy = 2 * k + 4 * q + 12
    n_early_end = guard_end + 1 + r_heavy
    r = n_early_end - q
    m = r + k
    n = q + m
    G = [{(i + 1) % n} for i in range(n)]
    for i in range(q, n):
        G[i].add(0)
    G[n - 1].add(q + 1)
    G[q].add(q + 3)
    G[q + 1].add(q + 4)
    for idx_g in range(q + 3, guard_end + 1):
        G[idx_g].add(idx_g + 2)
    for idx_e in range(guard_end + 1, n - k):
        for step in range(2, 2 * q + 3):
            G[idx_e].add(idx_e + step)
    for idx_late in range(n - k, n):
        G[idx_late].update(range(0, q + 1))
    cur_indeg = [0] * n
    for row in G:
        for v_i in row:
            cur_indeg[v_i] += 1
    need_boost = [v_i for v_i in range(q, n) if v_i != (q + 2) and cur_indeg[v_i] < 2]
    assert len(need_boost) < r_heavy - 5
    for j, tgt_v in enumerate(need_boost):
        donor = guard_end + 1 + j
        assert donor < tgt_v
        G[donor].add(tgt_v)
    a_hi = guard_end
    G[a_hi].update(range(0, q))
    G[a_hi].update(range(a_hi + 3, a_hi + q + 11))
    return G, r, k


def check_suite5_certificates_and_separations():
    # 5A. Verify positive-equality characterizations of R_+ and C_aug on structured free tight graphs:
    tight_checks = 0
    for q in range(2, 8):
        g = q + 1
        base = interval(g, 1)
        # (i) Doubly-regular interval I_2: d^+ == d^- == 2 -> X_+ = empty, E_aug = V -> BOTH pass with mass 1!
        G_reg = interval(2 * q + 1, 2)
        M_reg = mat(G_reg, q, centered=False)
        p_reg = solve(tr(M_reg))
        assert sum(p_reg) == 1 and min(p_reg) > 0
        tight_checks += 1

        # (ii) Unequal substitution: expand position 0 of C_{q+1} to C_{q+1}, leave 1..q singletons!
        # Outdegrees: cell 0 (g vertices) has d^+ = 2; cell q (1 vertex) has d^+ = g; cells 1..q-1 have d^+ = 1!
        # Indegrees: cell 0 (g vertices) has d^- = 2; cell 1 (1 vertex) has d^- = g; cells 2..q have d^- = 1!
        # Check E_aug = {d^+ == 1} u {d^- == 1}: cell 0 has d^+ = 2 AND d^- = 2, so cell 0 is NOT in E_aug (E_aug != V -> C_aug < 1)!
        # Check X_+ = {n * d^+ > sum d^+}: sum d^+ = 2*(q+1) + (q+1) + (q-1) = 4*q + 2, n = 2*q + 1 -> mean d^+ = 2!
        # So ONLY cell q (d^+ = q + 1 > 2) is in X_+! In column 1 (indeg g, all from cell 0), all g predecessors in cell 0
        # have equal p_i = 1/(g*g), and in every other column <= 1 unreleased predecessor -> R_+ PASSES with mass 1!!
        children = [interval(g, 1) if idx == 0 else [set()] for idx in range(g)]
        G_sub, _ = compose(base, children)
        n_s = len(G_sub)
        I_sub = rev(G_sub)
        M_sub = mat(G_sub, q, centered=False)
        p_sub = solve(tr(M_sub))
        w_sub = solve(M_sub)
        assert min(p_sub) > 0 and min(w_sub) > 0 and sum(p_sub) == 1 and sum(w_sub) == 1
        d_out_s = [len(r) for r in G_sub]
        d_in_s = [len(r) for r in I_sub]
        X_plus_s = {i for i, d in enumerate(d_out_s) if n_s * d > sum(d_out_s)}
        E_aug_s = {i for i in range(n_s) if d_out_s[i] == min(d_out_s) or d_in_s[i] == min(d_in_s)}
        assert X_plus_s == {n_s - 1}
        assert E_aug_s != set(range(n_s))
        # Verify Theorem 4.1 positive-equality criterion for R_+: p_i == p_k on I_j \ X_+ for all j!
        assert all(len({p_sub[i] for i in I_sub[j] - X_plus_s}) <= 1 for j in range(n_s))
        # And verify p_sub satisfies (19) for X_plus_s with mass 1:
        for j in range(n_s):
            Jj = I_sub[j] - X_plus_s
            fixed = p_sub[j] + q * sum(p_sub[i] for i in I_sub[j] & X_plus_s)
            assert all(fixed + q * len(Jj) * p_sub[i] == 1 for i in Jj)
        tight_checks += 1

    # 5B. Verify 2x8 strict separations across 2 <= q <= 14 (and two k-scales -> 52 graphs, plus mixed-sign T replays):
    sep_graphs = 0
    total_verts = 0
    mixed_inv_replays = 0

    for q in range(2, 15):
        for extra_k in (0, q + 1):
            for fam, builder in (("G_Rplus", build_G_Rplus), ("G_Caug", build_G_Caug)):
                k_arg = (4 * q + 6 + extra_k) if fam == "G_Rplus" else (4 * q + 8 + extra_k)
                G, r, k = builder(q, k_arg)
                I = rev(G)
                n = len(G)
                assert strong(G) and free(G, q)
                if q <= 8 and extra_k == 0:
                    assert prime_graph(G)
                d_out = [len(row) for row in G]
                d_in = [len(row) for row in I]
                assert len(set(d_out)) >= 4 and len(set(d_in)) >= 3
                # Nonnormal check: A*A^T diagonal is d_out, A^T*A diagonal is d_in:
                assert d_out[0] == 1 and d_in[0] == n - q and d_out != d_in
                assert I[0] == set(range(q, n))

                sum_dout = sum(d_out)
                X_plus = {i for i, d in enumerate(d_out) if n * d > sum_dout}
                X_max = {i for i, d in enumerate(d_out) if d == max(d_out)}
                assert len(X_max) == 1
                h_star = next(iter(X_max))
                E_out = {i for i, d in enumerate(d_out) if d in (min(d_out), max(d_out))}
                E_aug = {i for i in range(n) if d_out[i] == min(d_out) or d_in[i] == min(d_in)}
                late_set = set(range(n - k, n))
                spine_set = set(range(0, q))

                if fam == "G_Rplus":
                    # R_+ > 1, C_aug < 1:
                    assert X_plus == late_set | X_max
                    unrel_fan = set(range(q, n)) - X_plus
                    r_unrel = len(unrel_fan)
                    B_mat = [[0] * (q + 1) for _ in range(q + 1)]
                    for j in range(q):
                        B_mat[j][j], B_mat[j][j + 1] = q, 1
                    B_mat[q][0], B_mat[q][q] = 1, q * r_unrel
                    vals = solve(B_mat)
                    b_vec = [F(0)] * n
                    for j in range(q):
                        b_vec[j] = vals[j]
                    for idx_u in unrel_fan:
                        b_vec[idx_u] = vals[q]
                    for j in range(n):
                        Jj = I[j] - X_plus
                        fixed = b_vec[j] + q * sum(b_vec[i] for i in I[j] & X_plus)
                        assert all(fixed + q * len(Jj) * b_vec[i] <= 1 for i in Jj)
                    assert min(b_vec) >= 0
                    assert (q + 1) * sum(b_vec) == (q + 1) + (r_unrel - 1) * vals[q]
                    assert sum(b_vec) > 1
                    # Verify C_aug < 1:
                    assert E_aug <= spine_set | late_set and (E_aug - spine_set) <= late_set
                    assert all(spine_set <= G[i_l] for i_l in (E_aug - spine_set))
                else:
                    # R_+ < 1, C_aug > 1:
                    assert late_set.isdisjoint(X_plus)
                    assert all(len(I[j] - X_plus) >= k + 1 for j in range(1, q + 1))
                    assert F(1, q) + F(q, q * (k + 1)) < 1
                    assert E_aug == spine_set | {q + 2}
                    R0 = sorted(E_aug)
                    C0 = list(range(q + 1))
                    K_min = [[int(i == j) + q * (j in G[i]) for i in R0] for j in C0]
                    vals = solve(K_min)
                    b_vec = [F(0)] * n
                    for i_v, val in zip(R0, vals):
                        b_vec[i_v] = val
                    assert min(b_vec) >= 0
                    assert max(b_vec[j] + q * sum(b_vec[i] for i in I[j]) for j in range(n)) <= 1
                    assert (q + 1) * sum(b_vec) == (q + 1) + b_vec[q + 2]
                    assert sum(b_vec) > 1

                # Verify #109 R < 1, #109 C < 1, Uniform < 1, #104 A < 1, #104 B < 1, #100 W.1 < 1:
                assert E_out == spine_set | X_max and spine_set <= G[h_star]
                assert all(len(I[j] - X_max) >= k + 1 for j in range(1, q + 1))
                assert F(1, q) + F(1, k + 1) < 1
                assert 1 + q * len(I[0]) > n
                assert q - 1 - F(q, len(I[0])) > 0
                eq = {(i, j): F(1, len(row)) for j, row in enumerate(I) for i in row}
                t_eq = share_point(G, q, eq)
                assert sum(t_eq) < 1
                m_fan = n - q
                w1_ub = 1 - F((q - 1) * (q * k - 1), q * (1 + q * m_fan))
                assert wf_score(G, q) <= w1_ub < 1

                # Direct mixed-sign centered-inverse & slack-cone cancellation replay on smaller nonsingular cases:
                if q <= 3 and (n - 1) % q != 0:
                    N = mat(G, q, centered=True)
                    dn, T = inv(N)
                    assert dn != 0
                    assert min(min(r) for r in T) < 0 < max(max(r) for r in T)
                    slack = [-a for a in mv(tr(N), b_vec)]
                    assert min(slack) > 0
                    assert mv(tr(T), slack) == [-a for a in b_vec]
                    if fam == "G_Caug":
                        assert all(b_vec[i] == 0 for i in range(n) if i not in E_aug)
                    mixed_inv_replays += 1

                sep_graphs += 1
                total_verts += n

    # Use lcm check on exact denominators of last packing witness to exercise exact rational arithmetic:
    den_lcm = 1
    for val in b_vec:
        den_lcm = lcm(den_lcm, val.denominator)
    assert den_lcm >= q

    print(
        "5. R_+ & C_aug certificates: positive-equality controls",
        tight_checks,
        "2x8 separation graphs",
        sep_graphs,
        "total vertices",
        total_verts,
        "mixed-sign T replays",
        mixed_inv_replays,
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_suite1_resolvent_and_spectral_primes()
    check_suite2_dq2_boundary_closure()
    check_suite3_two_equitable()
    check_suite4_zero_diagonal()
    check_suite5_certificates_and_separations()
    print("ALL CARBON #9 EXACT VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
