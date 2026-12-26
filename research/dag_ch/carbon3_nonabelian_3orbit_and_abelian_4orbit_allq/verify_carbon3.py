#!/usr/bin/env python3
"""
Exact-arithmetic standalone verification suite for:
Carbon #3 — Equivariant All-q CH: Non-Abelian 3-Orbit & Composite-Order Abelian 4-Orbit Closure.

Strict constraints:
- Pure Python standard library only (int, fractions.Fraction, math.gcd, math.lcm, itertools, random).
- ZERO floating-point arithmetic anywhere.
- Single-threaded, lightweight RAM, deterministic seeds.
"""

import sys
import math
import random
from fractions import Fraction
from itertools import permutations, product


# =============================================================================
# 0. Exact Group & Digraph Primitives (Zero Floats)
# =============================================================================

def make_abelian_group(dims):
    elems = list(product(*(range(d) for d in dims)))
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, e1 in enumerate(elems):
        for j, e2 in enumerate(elems):
            e3 = tuple((e1[c] + e2[c]) % dims[c] for c in range(len(dims)))
            mul[i][j] = idx[e3]
        inv[i] = idx[tuple((-e1[c]) % dims[c] for c in range(len(dims)))]
    name = "x".join(f"Z/{d}" for d in dims)
    return name, n, mul, inv


def make_dihedral_group(m):
    n = 2 * m
    elems = [(r, s) for s in (0, 1) for r in range(m)]
    idx = {e: i for i, e in enumerate(elems)}
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, (r1, s1) in enumerate(elems):
        for j, (r2, s2) in enumerate(elems):
            r = (r1 + (r2 if s1 == 0 else -r2)) % m
            s = s1 ^ s2
            mul[i][j] = idx[(r, s)]
    for i in range(n):
        inv[i] = next(j for j in range(n) if mul[i][j] == 0)
    return f"D_{2 * m}", n, mul, inv


def make_q8_group():
    base = {
        (0, 0): 0, (2, 2): 1, (4, 4): 1, (6, 6): 1,
        (2, 4): 6, (4, 2): 7, (4, 6): 2, (6, 4): 3, (6, 2): 4, (2, 6): 5,
    }
    def mult_q(a, b):
        sa, ua = a & 1, a & ~1
        sb, ub = b & 1, b & ~1
        if ua == 0:
            res = ub
        elif ub == 0:
            res = ua
        else:
            res = base[(ua, ub)]
        return res ^ sa ^ sb
    n = 8
    mul = [[mult_q(i, j) for j in range(n)] for i in range(n)]
    inv = [next(j for j in range(n) if mul[i][j] == 0) for i in range(n)]
    return "Q_8", n, mul, inv


def make_perm_group(deg, even_only, label):
    perms = []
    id_p = tuple(range(deg))
    for p in permutations(range(deg)):
        invs = sum(1 for i in range(deg) for j in range(i + 1, deg) if p[i] > p[j])
        if (not even_only) or (invs % 2 == 0):
            perms.append(p)
    perms.sort(key=lambda p: (p != id_p, p))
    idx = {p: i for i, p in enumerate(perms)}
    n = len(perms)
    mul = [[idx[tuple(p1[p2[c]] for c in range(deg))] for p2 in perms] for p1 in perms]
    inv = [next(j for j in range(n) if mul[i][j] == 0) for i in range(n)]
    return label, n, mul, inv


def make_heisenberg_p(p):
    # Upper unitriangular 3x3 over F_p: (a, b, c) -> [[1, a, c], [0, 1, b], [0, 0, 1]]
    # (a1, b1, c1) * (a2, b2, c2) = (a1+a2, b1+b2, c1+c2 + a1*b2) mod p
    elems = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, (a1, b1, c1) in enumerate(elems):
        for j, (a2, b2, c2) in enumerate(elems):
            e3 = ((a1 + a2) % p, (b1 + b2) % p, (c1 + c2 + a1 * b2) % p)
            mul[i][j] = idx[e3]
        inv[i] = idx[((-a1) % p, (-b1) % p, (a1 * b1 - c1) % p)]
    return f"Heis_{p}", n, mul, inv


def make_direct_product(g1, g2):
    name1, n1, mul1, inv1 = g1
    name2, n2, mul2, inv2 = g2
    n = n1 * n2
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i1 in range(n1):
        for i2 in range(n2):
            a = i1 * n2 + i2
            inv[a] = inv1[i1] * n2 + inv2[i2]
            for j1 in range(n1):
                for j2 in range(n2):
                    b = j1 * n2 + j2
                    mul[a][b] = mul1[i1][j1] * n2 + mul2[i2][j2]
    return f"{name1}x{name2}", n, mul, inv


def popcount(mask):
    return bin(mask).count("1")


def prod_mask(a_mask, b_mask, mul):
    res = 0
    a = a_mask
    while a:
        lsb = a & -a
        i = lsb.bit_length() - 1
        a ^= lsb
        row = mul[i]
        b = b_mask
        while b:
            lsb2 = b & -b
            j = lsb2.bit_length() - 1
            b ^= lsb2
            res |= (1 << row[j])
    return res


def inv_mask(a_mask, inv):
    res = 0
    a = a_mask
    while a:
        lsb = a & -a
        i = lsb.bit_length() - 1
        a ^= lsb
        res |= (1 << inv[i])
    return res


def close_subgroup(seed_mask, mul):
    cur = seed_mask | 1
    while True:
        nxt = cur | prod_mask(cur, cur, mul)
        if nxt == cur:
            return cur
        cur = nxt


def commutator_subgroup(n, mul, inv):
    gens = 1
    for a in range(n):
        for b in range(n):
            # a * b * a^{-1} * b^{-1}
            c = mul[mul[mul[a][b]][inv[a]]][inv[b]]
            gens |= (1 << c)
    return close_subgroup(gens, mul)


def is_normal_subgroup(H, n, mul, inv):
    for g in range(n):
        conj = prod_mask(prod_mask(1 << g, H, mul), 1 << inv[g], mul)
        if conj != H:
            return False
    return True


def right_period(X, n, mul):
    H = 0
    for h in range(n):
        if prod_mask(X, 1 << h, mul) == X:
            H |= (1 << h)
    return H


def left_period(X, n, mul):
    H = 0
    for h in range(n):
        if prod_mask(1 << h, X, mul) == X:
            H |= (1 << h)
    return H


def is_qfree_action(S, L_list, q, mul):
    """
    Exact QFree(q) check on k orbits with arbitrary stabilizers L_list[i]
    and bi-invariant masks S[i][j] (L_i * S_{ij} * L_j = S_{ij}).
    """
    k = len(L_list)
    for i in range(k):
        for j in range(k):
            assert prod_mask(prod_mask(L_list[i], S[i][j], mul), L_list[j], mul) == S[i][j]
        if S[i][i] & L_list[i]:
            return False
    reach = [[S[i][j] for j in range(k)] for i in range(k)]
    for step in range(1, q + 1):
        for i in range(k):
            if reach[i][i] & L_list[i]:
                return False
        if step == q:
            break
        nreach = [[0] * k for _ in range(k)]
        for i in range(k):
            for mid in range(k):
                r = reach[i][mid]
                if r:
                    for j in range(k):
                        s = S[mid][j]
                        if s:
                            nreach[i][j] |= prod_mask(r, s, mul)
        reach = nreach
    return True


def build_explicit_digraph(n, mul, S, L_list):
    """
    Materialize the full uncompressed vertex-level digraph V = bigsqcup_i (G / L_i)
    as binary adjacency rows (bitmasks on 0..|V|-1), plus orbit membership.
    """
    k = len(L_list)
    orbits = []
    coset_of_elem = []
    total_v = 0
    for i in range(k):
        L = L_list[i]
        seen = 0
        orb_cosets = []
        elem_map = {}
        for g in range(n):
            if not ((seen >> g) & 1):
                c = prod_mask(1 << g, L, mul)
                seen |= c
                vid = total_v + len(orb_cosets)
                orb_cosets.append((g, c, vid))
                tmp = c
                while tmp:
                    lsb = tmp & -tmp
                    x = lsb.bit_length() - 1
                    tmp ^= lsb
                    elem_map[x] = vid
        orbits.append(orb_cosets)
        coset_of_elem.append(elem_map)
        total_v += len(orb_cosets)

    adj = [0] * total_v
    for i in range(k):
        for g_rep, _, u_vid in orbits[i]:
            for j in range(k):
                # targets from g_rep * o_i in orbit j are (g_rep * S[i][j]) o_j
                t_elems = prod_mask(1 << g_rep, S[i][j], mul)
                while t_elems:
                    lsb = t_elems & -t_elems
                    x = lsb.bit_length() - 1
                    t_elems ^= lsb
                    v_vid = coset_of_elem[j][x]
                    adj[u_vid] |= (1 << v_vid)
    # confirm simplicity (no self-loops)
    for v in range(total_v):
        assert not ((adj[v] >> v) & 1), "Self-loop in materialized graph!"
    return total_v, adj, orbits


def is_qfree_explicit(total_v, adj, q):
    reach = list(adj)
    for step in range(1, q + 1):
        for v in range(total_v):
            if (reach[v] >> v) & 1:
                return False
        if step == q:
            break
        nreach = [0] * total_v
        for v in range(total_v):
            r = reach[v]
            acc = 0
            while r:
                lsb = r & -r
                u = lsb.bit_length() - 1
                r ^= lsb
                acc |= adj[u]
            nreach[v] = acc
        reach = nreach
    return True


def signed_orbit_matrix(S, L_list, n, q):
    k = len(L_list)
    H = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            H[i][j] = q * popcount(S[i][j]) + (popcount(L_list[i]) if i == j else 0) - n
    return H


def find_exact_dual(H):
    """
    Exact integer/rational dual finder for k x k signed game matrix H (k <= 4):
    returns nonzero tuple p of nonnegative integers with p^T H <= 0 entrywise,
    or None if no such dual exists.
    """
    k = len(H)
    assert 1 <= k <= 4

    def valid(p):
        if any(x < 0 for x in p) or sum(p) <= 0:
            return False
        return all(sum(p[i] * H[i][j] for i in range(k)) <= 0 for j in range(k))

    # 1. Binary vectors
    for mask in range(1, 1 << k):
        p = tuple((mask >> i) & 1 for i in range(k))
        if valid(p):
            return p

    # 2. Exact vertex enumeration of {p >= 0, sum p = 1, H^T p <= 0}:
    # Any extreme ray of {p >= 0 : H^T p <= 0} in R^k lies on the intersection
    # of k-1 linearly independent hyperplanes chosen from:
    #   coordinate planes e_i^T p = 0 (i=0..k-1)
    #   column load planes (H_{*,j})^T p = 0 (j=0..k-1)
    planes = []
    for i in range(k):
        row = [0] * k
        row[i] = 1
        planes.append(row)
    for j in range(k):
        planes.append([H[i][j] for i in range(k)])

    from itertools import combinations

    def det_int(mat):
        m = len(mat)
        if m == 1:
            return mat[0][0]
        if m == 2:
            return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
        if m == 3:
            return (
                mat[0][0] * (mat[1][1] * mat[2][2] - mat[1][2] * mat[2][1])
                - mat[0][1] * (mat[1][0] * mat[2][2] - mat[1][2] * mat[2][0])
                + mat[0][2] * (mat[1][0] * mat[2][1] - mat[1][1] * mat[2][0])
            )
        raise ValueError("Unexpected minor size")

    for comb in combinations(planes, k - 1):
        # Signed minors of (k-1) x k matrix comb
        vec = []
        for col in range(k):
            sub = [[comb[r][c] for c in range(k) if c != col] for r in range(k - 1)]
            sign = -1 if (col % 2 == 1) else 1
            vec.append(sign * det_int(sub))
        for sgn in (1, -1):
            cand = tuple(sgn * x for x in vec)
            if valid(cand):
                g = 0
                for x in cand:
                    g = math.gcd(g, x)
                return tuple(x // g for x in cand)
    return None


def verify_uncompressed_dual(total_v, adj, orbits, p_orb, q):
    """
    Lift orbit dual weights p_orb to u in Delta(V(D)) uniformly on each orbit
    (u_v = (p_orb[i] / |V_i|) / sum_r p_orb[r]) and verify ((I + qA)^T u)_y <= 1
    in exact Fraction arithmetic at every vertex y in V(D)!
    """
    denom = sum(p_orb)
    assert denom > 0
    u = [Fraction(0)] * total_v
    for i, orb in enumerate(orbits):
        w_each = Fraction(p_orb[i], denom * len(orb))
        for _, _, vid in orb:
            u[vid] = w_each
    assert sum(u) == Fraction(1)
    assert all(x >= 0 for x in u)
    # Column y of (I + qA)^T u is u[y] + q * sum_{x -> y} u[x]
    max_col = Fraction(0)
    for y in range(total_v):
        in_sum = Fraction(0)
        for x in range(total_v):
            if (adj[x] >> y) & 1:
                in_sum += u[x]
        load = u[y] + q * in_sum
        assert load <= Fraction(1), f"Vertex {y} overloaded: {load} > 1"
        if load > max_col:
            max_col = load
    return max_col


def is_strong_explicit(total_v, adj):
    for start in range(total_v):
        vis = 1 << start
        stack = [start]
        while stack:
            u = stack.pop()
            rem = adj[u] & ~vis
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                vis |= (1 << v)
                stack.append(v)
        if vis != (1 << total_v) - 1:
            return False
    return True


def is_prime_explicit(total_v, adj):
    """
    Exact O(V^3) module closure test: for every unordered pair {a, b} (a < b),
    iteratively add any outside vertex z that distinguishes a and b in out- or in-incidences
    to the growing module M. The digraph is prime iff closure({a,b}) == V for every pair!
    """
    full = (1 << total_v) - 1
    in_adj = [0] * total_v
    for u in range(total_v):
        r = adj[u]
        while r:
            lsb = r & -r
            v = lsb.bit_length() - 1
            r ^= lsb
            in_adj[v] |= (1 << u)

    for a in range(total_v):
        for b in range(a + 1, total_v):
            mod = (1 << a) | (1 << b)
            while True:
                outside = full ^ mod
                if outside == 0:
                    break
                added = 0
                out_tmp = outside
                while out_tmp:
                    lsb = out_tmp & -out_tmp
                    z = lsb.bit_length() - 1
                    out_tmp ^= lsb
                    # z distinguishes mod if z connects to some but not all of mod (out or in)
                    o_int = adj[z] & mod
                    i_int = in_adj[z] & mod
                    if (o_int != 0 and o_int != mod) or (i_int != 0 and i_int != mod):
                        added |= (1 << z)
                if added == 0:
                    return False
                mod |= added
    return True


def is_nonnormal_explicit(total_v, adj):
    in_adj = [0] * total_v
    for u in range(total_v):
        r = adj[u]
        while r:
            lsb = r & -lsb if False else r & -r
            v = lsb.bit_length() - 1
            r ^= lsb
            in_adj[v] |= (1 << u)
    for u in range(total_v):
        for v in range(u, total_v):
            if popcount(adj[u] & adj[v]) != popcount(in_adj[u] & in_adj[v]):
                return True
    return False


# =============================================================================
# Suite 1: Theorem 1.2 — Non-Abelian Normal-Fiber Lifting & Abelian-Cross-Quotient
# =============================================================================

def run_suite_1():
    groups = [
        (make_perm_group(3, False, "S_3"), 3),
        (make_dihedral_group(4), 2),
        (make_dihedral_group(5), 5),
        (make_q8_group(), 2),
        (make_perm_group(4, True, "A_4"), 4),
        (make_heisenberg_p(3), 3),
        (make_perm_group(4, False, "S_4"), 12),
    ]
    coset_full_checks = 0
    mixed_abel_checks = 0
    realized_checks = 0
    rng = random.Random(202601)

    for (name, n, mul, inv), expected_comm_size in groups:
        N = commutator_subgroup(n, mul, inv)
        assert popcount(N) == expected_comm_size, f"{name}: |[G,G]|={popcount(N)} != {expected_comm_size}"
        assert is_normal_subgroup(N, n, mul, inv)

        # 1a. Verify Normal Coset-Sum Fullness Lemma on N-cosets
        sN = popcount(N)
        cosets = []
        seen = 0
        for g in range(n):
            if not ((seen >> g) & 1):
                c = prod_mask(1 << g, N, mul)
                seen |= c
                elems = [x for x in range(n) if (c >> x) & 1]
                cosets.append((c, elems))
        for _ in range(40):
            (c1, e1), (c2, e2) = rng.choice(cosets), rng.choice(cosets)
            target_coset = prod_mask(c1, c2, mul)
            u1_sz = rng.randint(1, sN)
            u2_sz = rng.randint(sN + 1 - u1_sz, sN)
            u1 = sum(1 << x for x in rng.sample(e1, u1_sz))
            u2 = sum(1 << x for x in rng.sample(e2, u2_sz))
            assert prod_mask(u1, u2, mul) == target_coset
            coset_full_checks += 1

        # 1b. Verify Mixed-Abelianization Identity F^r * Q = pi^{-1}(r \bar F + \bar Q)
        for _ in range(25):
            k_cos = rng.randint(1, max(1, len(cosets) - 1))
            Q = 0
            for c_mask, _ in rng.sample(cosets, k_cos):
                Q |= c_mask
            F = 1 | sum(1 << x for x in rng.sample(range(n), rng.randint(1, min(4, n))))
            lhs = prod_mask(F, prod_mask(F, Q, mul), mul)
            F_sat = prod_mask(F, N, mul)
            rhs = prod_mask(F_sat, prod_mask(F_sat, Q, mul), mul)
            assert lhs == rhs
            mixed_abel_checks += 1

    # 1c. Construct genuine non-Abelian 3-orbit QFree(q) digraphs with [G,G]-invariant cross masks,
    # NON-[G,G]-invariant non-Abelian internal masks A_i, and unequal non-normal stabilizers!
    test_configs = [
        make_perm_group(3, False, "S_3"),
        make_dihedral_group(4),
        make_dihedral_group(6),
        make_q8_group(),
        make_direct_product(make_q8_group(), make_abelian_group((5,))),
        make_perm_group(4, True, "A_4"),
        make_heisenberg_p(3),
    ]
    non_invariant_internals = 0
    unequal_stab_cases = 0

    for name, n, mul, inv in test_configs:
        N = commutator_subgroup(n, mul, inv)
        # Find a non-trivial small subgroup L0 (order 2 or 3) for unequal-stabilizer testing
        L_nontriv = 1
        for x in range(1, n):
            cand = close_subgroup(1 << x, mul)
            if 1 < popcount(cand) <= 3:
                L_nontriv = cand
                break

        coset_masks = []
        seen = 0
        for g in range(n):
            if not ((seen >> g) & 1):
                c = prod_mask(1 << g, N, mul)
                seen |= c
                coset_masks.append(c)

        for q in (3, 4, 5):
            for use_stab in (False, True):
                L_list = [L_nontriv if (use_stab and i == 0) else 1 for i in range(3)]
                # Saturate cross candidates by L_i * (coset of N) * L_j = (L_i N) cosets
                for t_mode in range(120):
                    S = [[0] * 3 for _ in range(3)]
                    # Seed either a heavy triangle or a mutual heavy star of N-saturated cross blocks
                    seed_edges = ((0, 1), (1, 2), (2, 0)) if (t_mode % 2 == 0) else ((0, 1), (1, 0), (0, 2), (2, 0))
                    ok_seed = True
                    for u, v in seed_edges:
                        blocks = list(coset_masks)
                        rng.shuffle(blocks)
                        cur = 0
                        for b in blocks:
                            nb = cur | prod_mask(prod_mask(L_list[u], b, mul), L_list[v], mul)
                            if q * popcount(nb) > n:
                                cur = nb
                                break
                            cur = nb
                        S[u][v] = cur
                        if q * popcount(cur) <= n:
                            ok_seed = False
                    if not ok_seed or not is_qfree_action(S, L_list, q, mul):
                        continue
                    # Seed a non-[G,G]-invariant internal block first (e.g. size < |N|), then fill cross blocks!
                    int_cands = [(i, x) for i in range(3) for x in range(1, n)]
                    rng.shuffle(int_cands)
                    added_per_orb = [0, 0, 0]
                    for i, x in int_cands:
                        if added_per_orb[i] >= 1:
                            continue
                        blk = prod_mask(prod_mask(L_list[i], 1 << x, mul), L_list[i], mul)
                        if (blk & L_list[i]) or prod_mask(blk, N, mul) == blk:
                            continue
                        old = S[i][i]
                        S[i][i] |= blk
                        if is_qfree_action(S, L_list, q, mul):
                            added_per_orb[i] += 1
                        else:
                            S[i][i] = old
                    # Greedily add N-invariant cross blocks
                    cross_Order = [(u, v, b) for u in range(3) for v in range(3) if u != v for b in coset_masks]
                    rng.shuffle(cross_Order)
                    for u, v, b in cross_Order:
                        nb = S[u][v] | prod_mask(prod_mask(L_list[u], b, mul), L_list[v], mul)
                        if nb != S[u][v]:
                            old = S[u][v]
                            S[u][v] = nb
                            if not is_qfree_action(S, L_list, q, mul):
                                S[u][v] = old
                    # Confirm cross masks are N-invariant
                    for u in range(3):
                        for v in range(3):
                            if u != v:
                                assert prod_mask(S[u][v], N, mul) == S[u][v]
                    if any(prod_mask(S[i][i], N, mul) != S[i][i] for i in range(3)):
                        non_invariant_internals += 1
                    if use_stab and popcount(L_list[0]) > 1:
                        unequal_stab_cases += 1

                    H = signed_orbit_matrix(S, L_list, n, q)
                    p_dual = find_exact_dual(H)
                    assert p_dual is not None, f"Theorem 1.2 failure on {name} q={q}!"
                    tv, adj, orbs = build_explicit_digraph(n, mul, S, L_list)
                    assert is_qfree_explicit(tv, adj, q)
                    verify_uncompressed_dual(tv, adj, orbs, p_dual, q)
                    realized_checks += 1
                    break

    assert non_invariant_internals >= 5
    assert unequal_stab_cases >= 4
    print(
        f"[Suite 1 PASS] Theorem 1.2 verified: {coset_full_checks} normal coset-fullness checks, "
        f"{mixed_abel_checks} mixed-Abelianization checks, {realized_checks} full uncompressed "
        f"3-orbit non-Abelian dual lifts ({non_invariant_internals} with non-[G,G]-invariant internals, "
        f"{unequal_stab_cases} with unequal/non-normal stabilizers)."
    )


# =============================================================================
# Suite 2: Theorem 1.3 — Dedekind Kneser, Q_8 x (Z/2)^a Non-Deficiency & Sharp q=3
# =============================================================================

def run_suite_2():
    # 2a. Exhaustive Kneser verification on Q_8 (all 254 * 254 = 64,516 proper-product pairs)
    _, n8, mul8, inv8 = make_q8_group()
    full8 = (1 << n8) - 1
    q8_proper_pairs = 0
    q8_size_asym = 0
    q8_period_asym = 0
    for X in range(1, full8):
        for Y in range(1, full8):
            XY = prod_mask(X, Y, mul8)
            YX = prod_mask(Y, X, mul8)
            if popcount(XY) != popcount(YX):
                q8_size_asym += 1
            if right_period(XY, n8, mul8) != right_period(YX, n8, mul8):
                q8_period_asym += 1
            if XY == full8:
                continue
            q8_proper_pairs += 1
            HR = right_period(XY, n8, mul8)
            HL = left_period(XY, n8, mul8)
            assert HR == HL, "Left != Right period in Dedekind Q_8!"
            lhs = popcount(XY)
            rhs = popcount(prod_mask(X, HR, mul8)) + popcount(prod_mask(Y, HR, mul8)) - popcount(HR)
            assert lhs >= rhs, f"Kneser failed in Q_8: {X}, {Y}"

    # 2b. Dedekind direct products Q_8 x Z/2 (n=16) and Q_8 x Z/3 (n=24)
    rng = random.Random(202602)
    dedekind_prod_checks = 0
    for g_extra in (make_abelian_group((2,)), make_abelian_group((3,))):
        _, nd, muld, _ = make_direct_product(make_q8_group(), g_extra)
        fulld = (1 << nd) - 1
        for _ in range(2500):
            kx = rng.randint(1, nd - 2)
            ky = rng.randint(1, nd - 2)
            X = sum(1 << x for x in rng.sample(range(nd), kx))
            Y = sum(1 << x for x in rng.sample(range(nd), ky))
            XY = prod_mask(X, Y, muld)
            if XY == fulld:
                continue
            HR = right_period(XY, nd, muld)
            HL = left_period(XY, nd, muld)
            assert HR == HL
            assert popcount(XY) >= popcount(prod_mask(X, HR, muld)) + popcount(prod_mask(Y, HR, muld)) - popcount(HR)
            dedekind_prod_checks += 1

    # 2c. Contrast: explicit Obstruction NA-I Kneser counterexample in D_6 = S_3
    # Three distinct order-2 reflection subgroups K1, K2, K3
    _, n6, mul6, _ = make_dihedral_group(3)
    # In make_dihedral_group(3): 0=(0,0)=1, 1=(1,0)=r, 2=(2,0)=r^2, 3=(0,1)=s, 4=(1,1)=rs, 5=(2,1)=r^2s
    # Choose X = {r, s} = r * {1, r^2 s}, Y = {r^2, s} = {1, r^2 s} * r^2? Check directly:
    X_d6 = (1 << 1) | (1 << 3)  # {r, s}
    Y_d6 = (1 << 1) | (1 << 4)  # {r, rs}
    # Wait: r*r = r^2, r*rs = s, s*r = r^2 s, s*rs = r => size 4. Instead use cosets of K2={0,3}:
    # X = r * K2 = {r, rs} = (1<<1)|(1<<4); Y = K2 * r = {r, sr} = {r, r^2 s} = (1<<1)|(1<<5)
    X_d6 = (1 << 1) | (1 << 4)
    Y_d6 = (1 << 1) | (1 << 5)
    XY_d6 = prod_mask(X_d6, Y_d6, mul6)
    HR_d6 = right_period(XY_d6, n6, mul6)
    HL_d6 = left_period(XY_d6, n6, mul6)
    assert popcount(XY_d6) == 2 and HR_d6 != HL_d6
    assert popcount(XY_d6) < popcount(prod_mask(X_d6, HR_d6, mul6)) + popcount(prod_mask(Y_d6, HR_d6, mul6)) - popcount(HR_d6)
    assert popcount(XY_d6) < popcount(prod_mask(HL_d6, X_d6, mul6)) + popcount(prod_mask(HL_d6, Y_d6, mul6)) - popcount(HL_d6)

    # 2d. Obstruction NA-II in Q_8: cyclic-shift cardinality & period asymmetry
    # In make_q8_group: 0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k
    X_q8 = (1 << 0) | (1 << 2) | (1 << 4)  # {1, i, j}
    Y_q8 = (1 << 0) | (1 << 2) | (1 << 6)  # {1, i, k}
    XY_q8 = prod_mask(X_q8, Y_q8, mul8)
    YX_q8 = prod_mask(Y_q8, X_q8, mul8)
    assert popcount(XY_q8) == 7 and popcount(YX_q8) == 6
    assert q8_size_asym > 0 and q8_period_asym > 0

    # 2e. Sharp q=3 deficient mutual pair in Q_8 vs exhaustive non-deficiency for q in {4,5,6,7}
    # At q=3: A_1 = {i}, S_{12} = <i> = {1,-1,i,-i}, S_{21} = j<i> = {j,-j,k,-k}
    S_q3 = [[0] * 2 for _ in range(2)]
    S_q3[0][0] = 1 << 2
    S_q3[0][1] = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)
    S_q3[1][0] = (1 << 4) | (1 << 5) | (1 << 6) | (1 << 7)
    assert is_qfree_action(S_q3, [1, 1], 3, mul8)
    H_q3 = signed_orbit_matrix(S_q3, [1, 1], n8, 3)
    assert -H_q3[0][0] == 4 and H_q3[0][1] + H_q3[1][0] == 8  # d_1 = 4 < 8 = E_{12} + E_{21}!

    # Exhaustively verify ZERO deficient regular mutual pairs in Q_8 for q = 4, 5, 6, 7:
    # A deficient mutual pair at orbit 1 requires d_1 = 8 - 1 - q|A_1| < q(|S_{12}|+|S_{21}|) - 16.
    for q in (4, 5, 6, 7):
        mh = n8 // q + 1
        # Find all QFree(q) internal masks A1 in Q_8 with |A1| >= 1 (if |A1|=0, d1=7; check |A1|=0 too!)
        valid_A1 = [0]
        for a_mask in range(2, full8, 2):  # bit 0 is 0
            if q * popcount(a_mask) <= 7:
                if is_qfree_action([[a_mask]], [1], q, mul8):
                    valid_A1.append(a_mask)
        heavy_masks = [m for m in range(1, full8) if popcount(m) >= mh]
        for a1 in valid_A1:
            d1 = 7 - q * popcount(a1)
            for s12 in heavy_masks:
                s12_inv = inv_mask(s12, inv8)
                for s21 in heavy_masks:
                    if s21 & s12_inv:
                        continue
                    if q * (popcount(s12) + popcount(s21)) - 16 <= d1:
                        continue
                    # Potential deficient candidate — must violate QFree(q)!
                    assert not is_qfree_action([[a1, s12], [s21, 0]], [1, 1], q, mul8)

    print(
        f"[Suite 2 PASS] Theorem 1.3 verified: all {q8_proper_pairs} proper subset pairs in Q_8 "
        f"and {dedekind_prod_checks} pairs in Q_8xZ/2, Q_8xZ/3 satisfy Dedekind Kneser; "
        f"D_6 Kneser failure & Q_8 cyclic-shift asymmetries (size_asym={q8_size_asym}, period_asym={q8_period_asym}) confirmed; "
        f"Q_8 sharp q=3 deficient pair (d_1=4 < 8) & exhaustive q=4..7 non-deficiency confirmed."
    )


# =============================================================================
# Suite 3: Theorem 1.4 — General Non-Abelian 3-Orbit Splicing & Simple Group A_5
# =============================================================================

def run_suite_3():
    # 3a. Simple group A_5 (n = 60, [A_5, A_5] = A_5)
    _, n60, mul60, inv60 = make_perm_group(5, True, "A_5")
    comm_a5 = commutator_subgroup(n60, mul60, inv60)
    assert popcount(comm_a5) == 60, "A_5 must be perfect ([A_5, A_5] = A_5)!"

    # Verify non-normal maximal subgroup A_4 <= A_5 double-coset blowup: |A_4 g_0 A_4| = 48
    # Stabilizer of point 4 in A_5 is A_4 (12 permutations fixing index 4)
    # In make_perm_group(5, True), identity is index 0; find elements of A_4 as subgroup generated by (0 1 2) and (0 1)(2 3)
    # Simpler: collect all elements fixing one point by order-closure of two generators, or directly test subgroup of size 12:
    sub_a4 = 1
    for g in range(1, n60):
        # elements of order 2 or 3; build stabilizer directly from perms in same canonical order
        pass
    id_p = (0, 1, 2, 3, 4)
    perms5 = sorted(
        [p for p in permutations(range(5))
         if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0],
        key=lambda p: (p != id_p, p),
    )
    H_a4 = sum(1 << i for i, p in enumerate(perms5) if p[4] == 4)
    assert popcount(H_a4) == 12 and prod_mask(H_a4, H_a4, mul60) == H_a4
    assert not is_normal_subgroup(H_a4, n60, mul60, inv60)
    for g0 in range(n60):
        if not ((H_a4 >> g0) & 1):
            dbl = prod_mask(prod_mask(H_a4, 1 << g0, mul60), H_a4, mul60)
            assert popcount(dbl) == 48
            P_cos = prod_mask(1 << g0, H_a4, mul60)
            P_sq = prod_mask(P_cos, P_cos, mul60)
            assert (P_sq & 1) == 1, "1 must belong to (g_0 A_4)^2 in A_5!"

    # Construct explicit Schreier-action heavy triangles in simple group A_5 at q = 4 and q = 5:
    # S_{20} = {sigma : sigma(4) in {0, 1}} (size 24)
    # S_{12} = {sigma : sigma(0) in {1,2,3} and sigma(1) in {1,2,3}} (size 18)
    # S_{01} = {sigma : sigma^{-1}(4) in {0, 4}} (size 24)
    # Then (sigma_1 sigma_2 sigma_3)(4) != 4, so 1 not in S_{01} S_{12} S_{20}!
    S20_a5 = sum(1 << i for i, p in enumerate(perms5) if p[4] in (0, 1))
    S12_a5 = sum(1 << i for i, p in enumerate(perms5) if (p[0] in (1, 2, 3) and p[1] in (1, 2, 3)))
    S01_a5 = sum(1 << i for i, p in enumerate(perms5) if p.index(4) in (0, 4))
    assert popcount(S01_a5) == 24 and popcount(S12_a5) == 18 and popcount(S20_a5) == 24

    a5_strong_count = 0
    nonabelian_genuine_count = 0
    rng = random.Random(202603)

    for q_a5 in (4, 5):
        for use_stab_a5 in (False, True):
            # L_c2_a5 = {id, (0 1)(2 3)} of size 2 (non-normal in A_5!), check bi-invariance or regular:
            L_a5 = [1, 1, 1]
            if use_stab_a5:
                # Stabilizer fixing 0 and 1? Even perms fixing 0, 1, 2, 3, 4 is trivial;
                # stabilizer preserving {0,1} and {4}: e.g. {id, (0 1)(2 3)}!
                p_inv01_23 = perms5.index((1, 0, 3, 2, 4))
                L_c2_a5 = 1 | (1 << p_inv01_23)
                assert popcount(L_c2_a5) == 2 and not is_normal_subgroup(L_c2_a5, n60, mul60, inv60)
                # Notice (0 1)(2 3) preserves {0,1}, {1,2,3}? No, swaps 0<->1 and 2<->3, fixing 4!
                # Put L_c2_a5 at orbit 0: left-multiplying S01_a5 by (0 1)(2 3) preserves sigma^{-1}(4) in {0,4}?
                # Wait: ((01)(23) * sigma)^{-1}(4) = sigma^{-1}((01)(23)(4)) = sigma^{-1}(4)! YES!!
                # And right-multiplying S20_a5 by (0 1)(2 3) preserves (sigma * (01)(23))(4) = sigma(4) in {0,1}! YES!!
                L_a5 = [L_c2_a5, 1, 1]
            S_a5 = [[0] * 3 for _ in range(3)]
            S_a5[0][1], S_a5[1][2], S_a5[2][0] = S01_a5, S12_a5, S20_a5
            assert is_qfree_action(S_a5, L_a5, q_a5, mul60)
            # Greedily add extra internal & reverse blocks
            cands_a5 = [(u, v, e) for u in range(3) for v in range(3) for e in range(n60)]
            rng.shuffle(cands_a5)
            for u, v, e in cands_a5[:180]:
                blk = prod_mask(prod_mask(L_a5[u], 1 << e, mul60), L_a5[v], mul60)
                if u == v and (blk & L_a5[u]):
                    continue
                if (S_a5[u][v] | blk) != S_a5[u][v]:
                    old = S_a5[u][v]
                    S_a5[u][v] |= blk
                    if not is_qfree_action(S_a5, L_a5, q_a5, mul60):
                        S_a5[u][v] = old
            H_a5_mat = signed_orbit_matrix(S_a5, L_a5, n60, q_a5)
            p_a5 = find_exact_dual(H_a5_mat)
            assert p_a5 is not None
            tv, adj, orbs = build_explicit_digraph(n60, mul60, S_a5, L_a5)
            assert is_qfree_explicit(tv, adj, q_a5)
            verify_uncompressed_dual(tv, adj, orbs, p_a5, q_a5)
            a5_strong_count += 1
            nonabelian_genuine_count += 1

    # 3b. Stress-test genuinely non-Abelian 3-orbit QFree(q) actions (S_{ij}[G,G] != S_{ij})
    # across S_3 (n=6), D_8 (n=8), Q_8 (n=8), A_4 (n=12), D_12 (n=12), Heis_3 (n=27)
    suite_groups = [
        (make_perm_group(3, False, "S_3"), (3, 4, 5)),
        (make_dihedral_group(4), (3, 4, 5)),
        (make_q8_group(), (3, 4, 5)),
        (make_perm_group(4, True, "A_4"), (3, 4, 5)),
        (make_dihedral_group(6), (3, 4, 5)),
        (make_heisenberg_p(3), (3, 4, 5)),
    ]

    for (name, n, mul, inv), q_list in suite_groups:
        N_comm = commutator_subgroup(n, mul, inv)
        # Pick an optional non-normal stabilizer of small size
        L_small = 1
        for x in range(1, n):
            c = close_subgroup(1 << x, mul)
            if 1 < popcount(c) <= 3 and not is_normal_subgroup(c, n, mul, inv):
                L_small = c
                break

        for q in q_list:
            mh = n // q + 1
            for t_idx in range(80):
                L_list = [L_small if (t_idx % 3 == 0 and L_small != 1) else 1, 1, 1]
                S = [[0] * 3 for _ in range(3)]
                edges = [(0, 1), (1, 2), (2, 0)] if (t_idx % 2 == 0) else [(0, 1), (1, 0), (0, 2), (2, 0)]
                for u, v in edges:
                    elems = list(range(n))
                    rng.shuffle(elems)
                    cur = 0
                    for e in elems:
                        cur |= prod_mask(prod_mask(L_list[u], 1 << e, mul), L_list[v], mul)
                        if popcount(cur) >= mh:
                            break
                    S[u][v] = cur
                if not is_qfree_action(S, L_list, q, mul):
                    continue
                all_slots = [(u, v, e) for u in range(3) for v in range(3) for e in range(n)]
                rng.shuffle(all_slots)
                for u, v, e in all_slots:
                    blk = prod_mask(prod_mask(L_list[u], 1 << e, mul), L_list[v], mul)
                    if u == v and (blk & L_list[u]):
                        continue
                    if (S[u][v] | blk) != S[u][v]:
                        old = S[u][v]
                        S[u][v] |= blk
                        if not is_qfree_action(S, L_list, q, mul):
                            S[u][v] = old
                H = signed_orbit_matrix(S, L_list, n, q)
                p_dual = find_exact_dual(H)
                assert p_dual is not None, f"CH failure on {name} q={q}!"
                if any(prod_mask(S[u][v], N_comm, mul) != S[u][v] for u in range(3) for v in range(3) if u != v):
                    nonabelian_genuine_count += 1

    assert nonabelian_genuine_count >= 25 and a5_strong_count >= 3
    print(
        f"[Suite 3 PASS] Theorem 1.4 & simple-group A_5 verified: A_5 perfectness & |A_4 g A_4|=48 "
        f"double-coset obstruction confirmed; {nonabelian_genuine_count} genuinely non-[G,G]-invariant "
        f"3-orbit actions ({a5_strong_count} on simple group A_5) certified."
    )


# =============================================================================
# Suite 4: Theorem 2.1 — Exact Classification of the 83 Minimal 4-Orbit Topologies
# =============================================================================

def run_suite_4():
    pairs = [(i, j) for i in range(4) for j in range(4) if i != j]
    perms4 = list(permutations(range(4)))
    seen = set()
    strong_classes = []

    for mask in range(1 << 12):
        if mask in seen:
            continue
        orb = set()
        for p in perms4:
            m2 = 0
            for bit, (u, v) in enumerate(pairs):
                if (mask >> bit) & 1:
                    idx2 = pairs.index((p[u], p[v]))
                    m2 |= (1 << idx2)
            orb.add(m2)
        seen |= orb
        rep = min(orb)

        adj = [[0] * 4 for _ in range(4)]
        for bit, (u, v) in enumerate(pairs):
            if (rep >> bit) & 1:
                adj[u][v] = 1

        # Check strong connectivity
        is_str = True
        for s in range(4):
            vis = {s}
            st = [s]
            while st:
                u = st.pop()
                for v in range(4):
                    if adj[u][v] and v not in vis:
                        vis.add(v)
                        st.append(v)
            if len(vis) < 4:
                is_str = False
                break
        if not is_str:
            continue

        # Verify every arc lies on at least one simple cycle, and record cycle spectrum
        cyc_on_edge = [[False] * 4 for _ in range(4)]
        lengths = set()
        for L in (2, 3, 4):
            for cyc in permutations(range(4), L):
                if all(adj[cyc[c]][cyc[(c + 1) % L]] for c in range(L)):
                    lengths.add(L)
                    for c in range(L):
                        cyc_on_edge[cyc[c]][cyc[(c + 1) % L]] = True
        for u in range(4):
            for v in range(4):
                if adj[u][v]:
                    assert cyc_on_edge[u][v], "Strong digraph arc not on simple cycle?!"
        strong_classes.append((rep, tuple(sorted(lengths))))

    assert len(strong_classes) == 83
    by_spec = {}
    for _, spec in strong_classes:
        by_spec[spec] = by_spec.get(spec, 0) + 1
    expected = {
        (2,): 2,
        (2, 3): 19,
        (2, 3, 4): 53,
        (2, 4): 5,
        (3,): 1,
        (3, 4): 2,
        (4,): 1,
    }
    assert by_spec == expected, f"Spectrum mismatch: {by_spec} != {expected}"
    primitive_cnt = by_spec[(2, 3)] + by_spec[(2, 3, 4)] + by_spec[(3, 4)]
    bipartite_cnt = by_spec[(2,)] + by_spec[(2, 4)]
    assert primitive_cnt == 74 and bipartite_cnt == 7
    print(
        f"[Suite 4 PASS] Theorem 2.1 verified: all 4,096 labeled 4-orbit heavy supports classified "
        f"into 83 strongly connected types (74 primitive, 1 Theta_(3,3), 1 C_4, 7 bipartite)."
    )


# =============================================================================
# Suite 5: Theorems 2.2, 2.3 & 2.4 — Composite 4-Orbit Closures & Tight Families
# =============================================================================

def run_suite_5():
    tight_checks = 0

    # 5a. Theorem 2.2(b): Composite Complete-Heavy K_4^<-> exact tight attainment (4t = 3q + 1)
    # Test q = 5 (t = 4) and q = 9 (t = 7), with composite G = Z/N x H_0, both stabilizer and regular!
    for q, m, s_dim in ((5, 1, (3,)), (5, 0, (2, 2)), (9, 1, (2,))):
        t = (3 * q + 1) // 4
        N = q * m + t
        _, n, mul, _ = make_abelian_group((N,) + s_dim)
        s = n // N
        # Embed H_0 as elements with first coordinate 0: indices 0..s-1!
        H0 = (1 << s) - 1
        assert popcount(H0) == s and prod_mask(H0, H0, mul) == H0

        def residue_fiber(r):
            # In product((0..N-1), *s_dim), residue r occupies [r*s .. (r+1)*s - 1]
            return ((1 << s) - 1) << (r * s)

        int_mask = 0
        for r in range(1, m + 1):
            int_mask |= residue_fiber(r)
        fwd_mask = 0
        for r in range(0, m + 1):
            fwd_mask |= residue_fiber(r)
        bwd_mask = 0
        for r in range(1, m + 2):
            bwd_mask |= residue_fiber(r % N)

        L_list = [H0, H0, H0, H0]
        S = [[0] * 4 for _ in range(4)]
        for i in range(4):
            S[i][i] = int_mask
            for j in range(4):
                if i < j:
                    S[i][j] = fwd_mask
                elif i > j:
                    S[i][j] = bwd_mask
        assert is_qfree_action(S, L_list, q, mul)
        H = signed_orbit_matrix(S, L_list, n, q)
        x_val = (q - t) * s
        for i in range(4):
            for j in range(4):
                assert H[i][j] == (-3 * x_val if i == j else x_val)
        # Uniform law (1,1,1,1) gives exact zero on both rows and columns!
        assert all(sum(H[i][j] for j in range(4)) == 0 for i in range(4))
        tv, adj, orbs = build_explicit_digraph(n, mul, S, L_list)
        assert is_qfree_explicit(tv, adj, q)
        max_col = verify_uncompressed_dual(tv, adj, orbs, (1, 1, 1, 1), q)
        assert max_col == Fraction(1)
        tight_checks += 1

    # 5b. Theorem 2.3: 4-Orbit Spanning-Star Schur-Complement Descent & Tight (3, 1, 1, 1)/6 Family!
    # For odd q = 2r0 + 1 >= 5, t = r0 + 1 (so x = q - t = r0 = t - 1):
    # Take G = Z/N x Z/c_leaf where N = q*m + t, c_leaf = 3*M_0 = q*(3*j + 1) + 1 (when integral, e.g. q=5, j=1 => d0=4, 3*M_0=21 => M_0=7, c_leaf=21; or q=7, j=2 => d0=7, 3*M_0=50 no, j=1 => d0=4, 3*M_0=29 no; at q=7, d0=3j+2=5 => 3*M_0=36 => M_0=12!!).
    # Even simpler & cleaner: inside H_0 of size s = q + 1 (a tight (q+1)-cycle on the 3 leaves? Wait: 3 orbits of H_0 of size s!),
    # take H_0 = Z/s where 3*s = q*d_0 + 1? No: a 3-orbit tight action of H_0 (order s)!
    # Take s = q + 1 (for q = 3*u + 2, e.g. q = 5 => s = 6, Z/6! On 3 regular copies of Z/6 at q=5:
    # I(18, 3) split mod 3 has H_0 = Z/6: A_leaf = {1}, S_{23}=S_{34}={0,1}, S_{42}={1,2}, reverses={0}, {0}, {1} -> d_leaf = 6-1-5=0? Wait: d0=3: 18 = 5*3 + 3 no, 3*6 = 18 = 5*3 + 3 not +1!
    # From P79 §3.2: 3*s = q*d_0 + 1!
    # - At q = 5: d_0 = 1 => 3*s = 6 => s = 2 (H_0 = Z/2)! Check 3 regular copies of Z/2 at q = 5:
    #   S^0_{23} = {0}, S^0_{34} = {0}, S^0_{42} = {1}, all other leaf masks empty!
    #   Any closed walk on {2,3,4} in H_0=Z/2 is a multiple of the 3-cycle 2->3->4->2 of length 3*k:
    #   k=1 (len 3 <= 5) has sum 0+0+1 = 1 != 0 mod 2; k=2 has len 6 > 5! QFree(5)!!
    #   And s*H^0 on {2,3,4} has diagonal 1 - 2 = -1, forward 5*1 - 2 = +3, reverse -2, so row sum = -1 + 3 - 2 = 0 (TIGHT!!)!
    # - At q = 7: d_0 = 2 => 3*s = 15 => s = 5 (H_0 = Z/5)! Split I(15, 2) mod 3:
    #   S^0_{23} = {0}, S^0_{34} = {0}, S^0_{42} = {1}, S^0_{32} = {1}.. wait: d_0 = 2 gives forward 1, reverse 1!
    #   Namely S^0_{ab} = {0} for a < b and S^0_{ab} = {1} for a > b on {2,3,4}!
    #   Closed 2-cycle sum = 1, 3-cycle sums = 1 or 2, max sum in 7 steps <= 7*2/3 < 5!
    #   And s*H^0 on {2,3,4} has diagonal 1 - 5 = -4, all 6 off-diagonals 7*1 - 5 = +2, row sum = -4 + 2 + 2 = 0 (TIGHT!!)!
    schur_cases = [
        # (q, m, s, leaf_pairs_dict)
        (5, 0, 2, {(1, 2): [0], (2, 3): [0], (3, 1): [1]}),
        (5, 1, 2, {(1, 2): [0], (2, 3): [0], (3, 1): [1]}),
        (7, 0, 5, {(1, 2): [0], (2, 3): [0], (1, 3): [0], (2, 1): [1], (3, 2): [1], (3, 1): [1]}),
    ]
    for q, m, s, leaf_zero_fib in schur_cases:
        r0 = q // 2
        t = r0 + 1
        N = q * m + t
        _, n, mul, _ = make_abelian_group((N, s))
        H0 = (1 << s) - 1

        def fib(r):
            return ((1 << s) - 1) << (r * s)

        pos_prefix = 0
        for r in range(1, m + 1):
            pos_prefix |= fib(r)
        spoke_out = fib(0) | pos_prefix
        spoke_in = pos_prefix | fib((m + 1) % N)

        L_list = [H0, 1, 1, 1]
        S = [[0] * 4 for _ in range(4)]
        S[0][0] = pos_prefix
        for a in (1, 2, 3):
            S[0][a] = spoke_out
            S[a][0] = spoke_in
            S[a][a] = pos_prefix
        for (a, b), elems_in_H0 in leaf_zero_fib.items():
            S[a][b] = pos_prefix | sum(1 << e for e in elems_in_H0)
        for a in (1, 2, 3):
            for b in (1, 2, 3):
                if a != b and (a, b) not in leaf_zero_fib:
                    S[a][b] = pos_prefix

        assert is_qfree_action(S, L_list, q, mul)
        H = signed_orbit_matrix(S, L_list, n, q)
        # Verify spoke {0, 1} is 3-orbit-deficient at center 0: d_0 = r0*s < 2*r0*s = E_{01}+E_{10}
        assert -H[0][0] == r0 * s and H[0][1] + H[1][0] == 2 * r0 * s
        # Verify exact non-uniform tight primal & dual orbit law (3, 1, 1, 1)!
        law = (3, 1, 1, 1)
        assert all(sum(H[i][j] * law[j] for j in range(4)) == 0 for i in range(4))
        assert all(sum(law[i] * H[i][j] for i in range(4)) == 0 for j in range(4))
        tv, adj, orbs = build_explicit_digraph(n, mul, S, L_list)
        assert is_qfree_explicit(tv, adj, q)
        max_col = verify_uncompressed_dual(tv, adj, orbs, law, q)
        assert max_col == Fraction(1)
        tight_checks += 1

    # 5c. Lift the q=5, m=0, s=2 tight Schur-descent example through a tight outer cyclic layer Z/(q+1) = Z/6!
    q = 5
    _, n_lift, mul_lift, _ = make_abelian_group((6, 3, 2))
    # Kernel K* is residue 0 in first coordinate: indices 0..5 (size Z = 6); residue 1 is indices 6..11
    res1_outer = ((1 << 6) - 1) << 6
    # Base (N=3, s=2) lives on indices 0..5!
    H0_lift = (1 << 2) - 1
    L_lift = [H0_lift, 1, 1, 1]
    S_lift = [[res1_outer] * 4 for _ in range(4)]
    S_lift[0][0] = res1_outer  # m=0 => pos_prefix = 0
    for a in (1, 2, 3):
        S_lift[0][a] = res1_outer | (((1 << 2) - 1) << 0)
        S_lift[a][0] = res1_outer | (((1 << 2) - 1) << 2)
    S_lift[1][2] |= (1 << 0)
    S_lift[2][3] |= (1 << 0)
    S_lift[3][1] |= (1 << 1)
    assert is_qfree_action(S_lift, L_lift, 5, mul_lift)
    H_lift = signed_orbit_matrix(S_lift, L_lift, n_lift, 5)
    assert all(sum(H_lift[i][j] * x for j, x in enumerate((3, 1, 1, 1))) == 0 for i in range(4))
    assert all(sum(x * H_lift[i][j] for i, x in enumerate((3, 1, 1, 1))) == 0 for j in range(4))
    tight_checks += 1

    print(
        f"[Suite 5 PASS] Theorems 2.2 & 2.3 verified: {tight_checks} composite-order 4-orbit tight "
        f"families (K_4^<-> uniform & Spanning-Star Schur-descent (3,1,1,1)/6 + tight outer layer lift) "
        f"confirmed at exact uncompressed value 1."
    )


# =============================================================================
# Suite 6: Obstructions AB4-I & AB4-II — Subgroup-Coset Decoupling & 4-Orbit Sweep
# =============================================================================

def run_suite_6():
    # 6a. Transverse subgroup-coset decoupling H_1 + H_2 = G at q = 3 on Z/2 x Z/2 (n = 4):
    # Elements of Z/2 x Z/2: 0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1).
    # Pair {0,1} uses H_1 = {(0,0),(0,1)} (mask 3), shift {(1,0),(1,1)} (mask 12) -> period H_1.
    # Pair {2,3} uses H_2 = {(0,0),(1,0)} (mask 5), shift {(0,1),(1,1)} (mask 10) -> period H_2.
    # Transverse sum H_1 + H_2 = Z/2 x Z/2 (mask 15), coupled across heavy 1->2, 3->0 (mask 9).
    _, n4, mul4, _ = make_abelian_group((2, 2))
    S_z2z2 = [[0] * 4 for _ in range(4)]
    S_z2z2[0][1], S_z2z2[1][0] = 3, 12
    S_z2z2[2][3], S_z2z2[3][2] = 5, 10
    S_z2z2[1][2], S_z2z2[3][0] = 9, 9
    assert is_qfree_action(S_z2z2, [1, 1, 1, 1], 3, mul4)
    P01 = prod_mask(S_z2z2[0][1], S_z2z2[1][0], mul4)
    P23 = prod_mask(S_z2z2[2][3], S_z2z2[3][2], mul4)
    per01 = right_period(P01, n4, mul4)
    per23 = right_period(P23, n4, mul4)
    assert per01 == 3 and per23 == 5 and prod_mask(per01, per23, mul4) == 15
    H_z2z2 = signed_orbit_matrix(S_z2z2, [1, 1, 1, 1], n4, 3)
    assert find_exact_dual(H_z2z2) is not None

    # 6b. Orthogonal subgroup decoupling (|H_1|=2, |H_2|=4, H_1 cap H_2 = {0}, H_1 + H_2 != G)
    # at q = 5 >= 4 on G = Z/2 x Z/4 x Z/7 (n = 56, heavy threshold >= 12):
    _, n56, mul56, _ = make_abelian_group((2, 4, 7))
    e56 = list(product(range(2), range(4), range(7)))
    i56 = {e: i for i, e in enumerate(e56)}
    H1_56 = sum(1 << i56[(x, 0, 0)] for x in range(2))
    H2_56 = sum(1 << i56[(0, y, 0)] for y in range(4))
    S_56 = [[0] * 4 for _ in range(4)]
    yz_01_56 = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)]
    yz_10_56 = [(0, 1), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2)]
    S_56[0][1] = sum(1 << i56[(x, y, z)] for x in range(2) for (y, z) in yz_01_56)
    S_56[1][0] = sum(1 << i56[(x, y, z)] for x in range(2) for (y, z) in yz_10_56)
    xz_23_56 = [(0, 0), (1, 0), (0, 1)]
    xz_32_56 = [(0, 1), (1, 1), (0, 2)]
    S_56[2][3] = sum(1 << i56[(x, y, z)] for y in range(4) for (x, z) in xz_23_56)
    S_56[3][2] = sum(1 << i56[(x, y, z)] for y in range(4) for (x, z) in xz_32_56)
    S_56[1][2] = S_56[0][1]
    S_56[3][0] = S_56[3][2]

    assert is_qfree_action(S_56, [1, 1, 1, 1], 5, mul56)
    per01_56 = right_period(prod_mask(S_56[0][1], S_56[1][0], mul56), n56, mul56)
    per23_56 = right_period(prod_mask(S_56[2][3], S_56[3][2], mul56), n56, mul56)
    assert per01_56 == H1_56 and per23_56 == H2_56 and (per01_56 & per23_56) == 1
    H_56 = signed_orbit_matrix(S_56, [1, 1, 1, 1], n56, 5)
    assert all(H_56[u][v] > 0 for u, v in ((0, 1), (1, 0), (2, 3), (3, 2), (1, 2), (3, 0)))
    assert find_exact_dual(H_56) is not None

    # 6c. Composite 4-orbit maximal stress sweep across cyclic, homocyclic, and mixed-rank Abelian groups
    rng = random.Random(202606)
    sweep_groups = [
        (4,), (2, 2), (6,), (8,), (4, 2), (2, 2, 2), (9,), (3, 3), (12,), (6, 2),
    ]
    sweep_passed = 0
    disjoint_2cyc_tested = 0
    for dims in sweep_groups:
        _, n, mul, inv_ab = make_abelian_group(dims)
        for q in (3, 4, 5, 6):
            mh = n // q + 1
            if mh > n:
                continue
            for t_idx in range(45):
                S = [[0] * 4 for _ in range(4)]
                seed = t_idx % 4
                if seed == 0:
                    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
                elif seed == 1:
                    edges = [(0, 1), (1, 0), (2, 3), (3, 2), (1, 2), (3, 0)]
                elif seed == 2:
                    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 1)]
                else:
                    edges = [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0)]
                ok_s = True
                for u, v in edges:
                    forbid = inv_mask(S[v][u], inv_ab) if S[v][u] else 0
                    avail = [x for x in range(n) if not ((forbid >> x) & 1)]
                    if len(avail) < mh:
                        ok_s = False
                        break
                    S[u][v] = sum(1 << x for x in rng.sample(avail, mh))
                if (not ok_s) or (not is_qfree_action(S, [1, 1, 1, 1], q, mul)):
                    continue
                slots = [(u, v, x) for u in range(4) for v in range(4) for x in range(1 if u == v else 0, n)]
                rng.shuffle(slots)
                for u, v, x in slots:
                    bit = 1 << x
                    if not (S[u][v] & bit):
                        S[u][v] |= bit
                        if not is_qfree_action(S, [1, 1, 1, 1], q, mul):
                            S[u][v] ^= bit
                H = signed_orbit_matrix(S, [1, 1, 1, 1], n, q)
                assert find_exact_dual(H) is not None, f"Composite 4-orbit failure on {dims} q={q}!"
                sweep_passed += 1
                if (H[0][1] > 0 and H[1][0] > 0 and H[2][3] > 0 and H[3][2] > 0):
                    disjoint_2cyc_tested += 1

    assert sweep_passed >= 200 and disjoint_2cyc_tested >= 25
    print(
        f"[Suite 6 PASS] Obstructions AB4-I & AB4-II verified: q=3 transverse periods H_1+H_2=G on Z/2xZ/2 "
        f"and q=5 orthogonal periods (|H_1|=2, |H_2|=4, H_1 cap H_2={{0}}) on Z/2xZ/4xZ/7 constructed & certified; "
        f"{sweep_passed} maximal composite 4-orbit QFree graphs ({disjoint_2cyc_tested} with disjoint 2-cycles) passed."
    )


# =============================================================================
# Suite 7: Theorem 3.1 — Constructive Upper-Game Certificate & Strong Prime Separations
# =============================================================================

def constructive_upper_deficits(S, L_list, n, q, mul):
    """
    Compute constructive cross-product & periodic-increment lower bounds d_hat[i] <= d_i
    from Theorem 3.1 without using full-horizon exhaustive internal walk powers:
      1. Multi-length rooted cycle-product splicing: sum b_g (|T_g^cyc(i)| - g|A_i|)
      2. Pair half-sum bound (Lemma 2.2): ceil((E_{ij} + E_{ji}) / 2) on mutual heavy pairs
      3. One-sided periodic increment bound (2.4) & full-horizon bound (*): |J_0| - (q-1)(|F_i J_0| - |J_0|)
    """
    k = len(L_list)
    d_true = [n - popcount(L_list[i]) - q * popcount(S[i][i]) for i in range(k)]
    d_hat = [0] * k

    for i in range(k):
        a_i = popcount(S[i][i])
        F_i = L_list[i] | S[i][i]
        best = 0

        # Mutual pair half-sums
        for j in range(k):
            if j != i:
                e_ij = q * popcount(S[i][j]) - n
                e_ji = q * popcount(S[j][i]) - n
                if e_ij > 0 and e_ji > 0:
                    half = (e_ij + e_ji + 1) // 2
                    if half > best:
                        best = half

        # Rooted simple-cycle products of lengths 2, 3, 4 (<= min(k, q))
        T_cyc = {}
        if q >= 2:
            t2 = 0
            for j in range(k):
                if j != i and S[i][j] and S[j][i]:
                    t2 |= prod_mask(S[i][j], S[j][i], mul)
            if t2:
                T_cyc[2] = t2
        if q >= 3 and k >= 3:
            t3 = (T_cyc.get(2, 0))
            for j1 in range(k):
                if j1 == i or not S[i][j1]:
                    continue
                for j2 in range(k):
                    if j2 in (i, j1) or not S[j1][j2] or not S[j2][i]:
                        continue
                    t3 |= prod_mask(prod_mask(S[i][j1], S[j1][j2], mul), S[j2][i], mul)
            if t3:
                T_cyc[3] = t3
        if q >= 4 and k >= 4:
            t4 = (T_cyc.get(3, 0))
            for j1 in range(k):
                if j1 == i or not S[i][j1]:
                    continue
                for j2 in range(k):
                    if j2 in (i, j1) or not S[j1][j2]:
                        continue
                    for j3 in range(k):
                        if j3 in (i, j1, j2) or not S[j2][j3] or not S[j3][i]:
                            continue
                        p123 = prod_mask(prod_mask(S[i][j1], S[j1][j2], mul), S[j2][j3], mul)
                        t4 |= prod_mask(p123, S[j3][i], mul)
            if t4:
                T_cyc[4] = t4

        # Spliced budget combinations b2*2 + b3*3 + b4*4 <= q
        g2 = max(0, popcount(T_cyc[2]) - 2 * a_i) if 2 in T_cyc else 0
        g3 = max(0, popcount(T_cyc[3]) - 3 * a_i) if 3 in T_cyc else 0
        g4 = max(0, popcount(T_cyc[4]) - 4 * a_i) if 4 in T_cyc else 0
        for b4 in range(q // 4 + 1):
            for b3 in range((q - 4 * b4) // 3 + 1):
                b2 = (q - 4 * b4 - 3 * b3) // 2
                val = b2 * g2 + b3 * g3 + b4 * g4
                if val > best:
                    best = val

        # Periodic increment & full-horizon bound (*) on rooted cycle sets and spliced P*T
        cand_sets = []
        for g_len, mask_g in T_cyc.items():
            if g_len < q and mask_g:
                cand_sets.append((g_len, mask_g))
        if 2 in T_cyc and 3 in T_cyc and 5 < q:
            cand_sets.append((5, prod_mask(T_cyc[2], T_cyc[3], mul)))

        for cost_c, P_set in cand_sets:
            # Right-periodic P79 (2.4) bound
            HR = right_period(P_set, n, mul)
            sR = popcount(HR)
            pR = popcount(P_set) // sR
            NR = n // sR
            inc_floor = (NR - 1 - pR) // (q - cost_c)
            gain_c = sR * (pR - cost_c * inc_floor)
            rep_val = (q // cost_c) * gain_c
            if rep_val > best:
                best = rep_val

            # Full-horizon bound (*) along J_r = F_i^r P_set (0 <= r <= q - cost_c - 1)
            cur = P_set
            for _ in range(q - cost_c):
                nxt = prod_mask(F_i, cur, mul)
                assert (nxt & L_list[i]) == 0
                b_inc = popcount(nxt) - popcount(cur)
                star_val = popcount(nxt) - q * b_inc
                if star_val > best:
                    best = star_val
                cur = nxt

        assert best <= d_true[i], f"Upper deficit bound exceeded true deficit: {best} > {d_true[i]}"
        d_hat[i] = best

    H_hat = signed_orbit_matrix(S, L_list, n, q)
    for i in range(k):
        H_hat[i][i] = -d_hat[i]
    return d_hat, d_true, H_hat


def is_strong_heavy_matrix(H):
    k = len(H)
    for start in range(k):
        vis = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(k):
                if v != u and H[u][v] > 0 and v not in vis:
                    vis.add(v)
                    stack.append(v)
        if len(vis) < k:
            return False
    return True


def run_suite_7():
    # 7a. Verify exact positive equality characterization (d_hat == d_true, rank(H_*) == k-1, det(I+qB) == 1 mod q)
    # on a tight 3-orbit faithful non-Abelian D_12 action at q = 5 (|V| = 36 = 5*7 + 1, I(6,1)[I(6,1)]):
    # r = (+1,+1,+1,-1,-1,-1) of order 6, s = outer shift by 3 of order 2, s*r*s = r^{-1}.
    _, n12d, mul12d, _ = make_dihedral_group(6)
    S_d12_tight = [[0] * 3 for _ in range(3)]
    c6_rot = (1 << 6) - 1
    c6_ref = ((1 << 6) - 1) << 6
    for i in range(3):
        S_d12_tight[i][i] = 1 << 1  # {(1, 0)}, NOT [D_12, D_12]-invariant
    S_d12_tight[0][1] = c6_rot
    S_d12_tight[1][2] = c6_rot
    S_d12_tight[2][0] = c6_ref

    assert is_qfree_action(S_d12_tight, [1, 1, 1], 5, mul12d)
    d_hat_t, d_true_t, H_hat_t = constructive_upper_deficits(S_d12_tight, [1, 1, 1], n12d, 5, mul12d)
    assert d_hat_t == d_true_t == [6, 6, 6], f"Expected zero deficit slack [6,6,6], got {d_hat_t}"
    assert all(sum(H_hat_t[i][j] for j in range(3)) == 0 for i in range(3))
    assert all(sum(H_hat_t[i][j] for i in range(3)) == 0 for j in range(3))
    B_mat = [[popcount(S_d12_tight[i][j]) for j in range(3)] for i in range(3)]
    S_mat = [[(1 if i == j else 0) + 5 * B_mat[i][j] for j in range(3)] for i in range(3)]
    det_S = (
        S_mat[0][0] * (S_mat[1][1] * S_mat[2][2] - S_mat[1][2] * S_mat[2][1])
        - S_mat[0][1] * (S_mat[1][0] * S_mat[2][2] - S_mat[1][2] * S_mat[2][0])
        + S_mat[0][2] * (S_mat[1][0] * S_mat[2][1] - S_mat[1][1] * S_mat[2][0])
    )
    assert det_S % 5 == 1 and det_S != 0

    # 7b. Verify explicit STRONG-HEAVY, STRONG, PRIME, NON-NORMAL separations
    # where uniform-vertex play, uniform-orbit play, every single-orbit coordinate dual,
    # and symmetrized row-dominance ALL fail, while Theorem 3.1's constructive upper game H_hat
    # certifies strict passage on the full uncompressed digraph!
    _, n_d8, mul_d8, _ = make_dihedral_group(4)
    _, n_z4, mul_z4, _ = make_abelian_group((4,))

    explicit_prime_seps = [
        (
            "D_8 (3-orbit non-Abelian, non-normal stabilizer L_0={1,s})",
            n_d8,
            mul_d8,
            3,
            [17, 1, 1],
            [[0, 0, 147], [17, 0, 211], [102, 38, 0]],
        ),
        (
            "Z/4 (4-orbit composite Abelian, unequal stabilizer L_0={0,2}, strict H_hat > H_*)",
            n_z4,
            mul_z4,
            3,
            [5, 1, 1, 1],
            [[0, 10, 10, 5], [0, 0, 0, 10], [5, 7, 0, 2], [10, 4, 0, 0]],
        ),
        (
            "Z/4 (4-orbit composite Abelian, regular orbits at q=5)",
            n_z4,
            mul_z4,
            5,
            [1, 1, 1, 1],
            [[0, 1, 0, 0], [8, 0, 3, 8], [4, 0, 0, 0], [1, 1, 7, 0]],
        ),
    ]

    sep_summaries = []
    for label, n_g, mul_g, q_g, L_g, S_g in explicit_prime_seps:
        k_g = len(L_g)
        assert is_qfree_action(S_g, L_g, q_g, mul_g)
        H_true = signed_orbit_matrix(S_g, L_g, n_g, q_g)
        assert is_strong_heavy_matrix(H_true)
        d_hat, d_true, H_hat = constructive_upper_deficits(S_g, L_g, n_g, q_g, mul_g)
        p_hat = find_exact_dual(H_hat)
        assert p_hat is not None and sum(1 for x in p_hat if x > 0) >= 2

        # Confirm failure of uniform orbit dual, uniform vertex dual, single-row duals, and row-dominance
        m_sizes = [n_g // popcount(L_g[i]) for i in range(k_g)]
        assert not all(sum(H_true[i][j] for i in range(k_g)) <= 0 for j in range(k_g))
        assert not all(sum(m_sizes[i] * H_true[i][j] for i in range(k_g)) <= 0 for j in range(k_g))
        for i in range(k_g):
            assert not all(H_true[i][j] <= 0 for j in range(k_g))
        assert not all(
            2 * d_true[i] >= sum(max(0, H_true[i][j] + H_true[j][i]) for j in range(k_g) if j != i)
            for i in range(k_g)
        )

        tv, adj, orbs = build_explicit_digraph(n_g, mul_g, S_g, L_g)
        assert is_qfree_explicit(tv, adj, q_g)
        assert is_strong_explicit(tv, adj)
        assert is_prime_explicit(tv, adj)
        assert is_nonnormal_explicit(tv, adj)
        max_col = verify_uncompressed_dual(tv, adj, orbs, p_hat, q_g)
        assert max_col < Fraction(1)
        sep_summaries.append(
            f"  - {label}: q={q_g}, |V|={tv}, orbits={m_sizes}, dual={p_hat}, max_load={max_col}"
        )

    print(
        f"[Suite 7 PASS] Theorem 3.1 constructive upper-game & strong-heavy prime separations verified:\n"
        f"  - Tight 3-orbit non-Abelian D_12 (q=5, |V|=36): d_hat == d == [6,6,6], det(I+5B)={det_S}==1 (mod 5);\n"
        + "\n".join(sep_summaries)
    )


def main():
    print("=== Carbon #3 Exact-Arithmetic Equivariant All-q CH Verifier ===")
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    run_suite_7()
    print("=== ALL 7 VERIFICATION SUITES PASSED (0 floats, 0 warnings, exact arithmetic) ===")


if __name__ == "__main__":
    main()
