"""Small exact certificates for the CH endpoint and the OAI pruning lifts.

Run with Python, NumPy, SciPy and SymPy. The four-vertex search precedes
verification over the rationals. The pruning computations use integer sets.
"""

import itertools as it
import json
from fractions import Fraction as F

import numpy as np
import sympy as sp
from scipy.optimize import linprog


def frac(v):
    return F(float(v)).limit_denominator(10**6)


def feasible(M):
    """A rational probability column p with M p <= 1, or None."""
    n = M.rows
    opt = linprog(
        np.zeros(n),
        A_ub=np.array(M, float),
        b_ub=np.ones(n),
        A_eq=[np.ones(n)],
        b_eq=[1.0],
        bounds=(0, None),
    )
    if not opt.success:
        return None
    p = sp.Matrix([sp.Rational(frac(x)) for x in opt.x])
    assert sum(p) == 1 and min(p) >= 0 and max(M * p) <= 1
    return list(map(str, p))


def oriented_parts(A):
    E = [(i, j) for i in range(A.rows) for j in range(A.rows) if A[i, j]]
    parts = []
    for bits in it.product((0, 1), repeat=len(E)):
        B = sp.zeros(A.rows)
        for e, b in zip(E, bits):
            B[e] = b
        if (B**3).trace() == 0:
            parts.append(bits)
    C = np.array(parts, float).T
    opt = linprog(
        np.zeros(len(parts)),
        A_eq=np.vstack([C, np.ones(len(parts))]),
        b_eq=[float(A[e]) for e in E] + [1.0],
    )
    if not opt.success:
        return None
    wt = [frac(x) for x in opt.x]
    assert sum(wt) == 1 and all(
        sum(w * b[i] for w, b in zip(wt, parts)) == A[e] for i, e in enumerate(E)
    )
    return [
        [str(w), [list(e) for e, on in zip(E, b) if on]] for w, b in zip(wt, parts) if w
    ]


def certify(A):
    n = A.rows
    M = sp.eye(n) + 3 * A.T
    if M.det() == 0:
        return None
    B = M.inv()
    unit = sp.ones(n, 1)
    x, y = B * unit, B.T * unit
    if min(x) <= 0 or min(y) <= 0 or sum(x) >= 1:
        return None
    assert sum(x) == sum(y) and M * x == unit and M.T * y == unit
    mixtures = oriented_parts(A)
    if not mixtures:
        return None
    witnesses = {}
    for k in range(1, n + 1):
        for S in it.combinations(range(n), k):
            G = A.extract(S, S)
            tests = [sp.eye(k) + 2 * G + G.T, sp.eye(k) + 2 * G.T + G]
            if k < n:
                tests.extend([sp.eye(k) + 3 * G.T, sp.eye(k) + 3 * G])
            ps = [feasible(T) for T in tests]
            if any(p is None for p in ps):
                return None
            witnesses[",".join(map(str, S))] = ps
    deletion = []
    for v in range(n):
        S = [j for j in range(n) if j != v]
        if B[v, v] == 0:
            return None
        C = M.extract(S, S).inv()
        assert C == B.extract(S, S) - B.extract(S, [v]) * B.extract([v], S) / B[v, v]
        assert sum(C * sp.ones(n - 1, 1)) == sum(x) - x[v] * y[v] / B[v, v]
        deletion.append([str(B[v, v]), str(sum(C * sp.ones(n - 1, 1)))])
        key = ",".join(map(str, S))
        for direction, idx in [(M, 2), (M.T, 3)]:
            extended = sp.zeros(n, 1)
            for i, mass in zip(S, witnesses[key][idx]):
                extended[i] = sp.Rational(mass)
            assert (direction * extended)[v] > 1
    p = sp.Matrix(list(map(sp.Rational, witnesses[",".join(map(str, range(n)))][1])))
    assert max((sp.eye(n) + 2 * A.T + A) * p) <= 1
    skew = lambda a: (p.T * (A - A.T) * a)[0]
    assert 2 * skew(x) <= sum(x) - 1 and skew(y) >= 1 - sum(y)
    return {
        "matrix": [[str(A[i, j]) for j in range(n)] for i in range(n)],
        "x": list(map(str, x)),
        "y": list(map(str, y)),
        "sum": str(sum(x)),
        "gap": str(1 / sum(x) - 1),
        "skew_x_y": [str(skew(x)), str(skew(y))],
        "mixture": mixtures,
        "principal_witnesses": witnesses,
        "inverse_diagonal_child_sum": deletion,
    }


def candidate_batch(N):
    n = N.shape[-1]
    one = np.ones((len(N), n, 1))
    C = np.eye(n) + 3 * N
    ok = np.abs(np.linalg.det(C)) > 1e-8
    C = C[ok]
    G = N[ok]
    one = one[ok]
    y = np.linalg.solve(C, one)[:, :, 0]
    x = np.linalg.solve(C.transpose(0, 2, 1), one)[:, :, 0]
    return G[
        (x.min(axis=1) > 1e-8) & (y.min(axis=1) > 1e-8) & (x.sum(axis=1) < 1 - 1e-8)
    ]


def attack_a():
    # Every strongly connected four-vertex orientation embeds in this tournament, up to relabelling.
    E = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]
    for den in (2, 3, 4, 5, 6, 8):
        vals = it.product(range(den + 1), repeat=len(E))
        while chunk := list(it.islice(vals, 12000)):
            a = np.asarray(chunk)
            a = a[
                (a[:, 0] + a[:, 5] + a[:, 3] <= 2 * den)
                & (a[:, 4] + a[:, 2] + a[:, 3] <= 2 * den)
            ]
            if not len(a):
                continue
            G = np.zeros((len(a), 4, 4))
            for j, e in enumerate(E):
                G[:, e[0], e[1]] = a[:, j] / den
            for g in candidate_batch(G):
                exact = sp.Matrix(np.rint(g * den).astype(int).tolist()) / den
                record = certify(exact)
                if record:
                    return record
    return None


def line(cell, axis):
    return (axis,) + cell[:axis] + cell[axis + 1 :]


def packing_cover(hits):
    from functools import lru_cache

    incident = {
        v: sum(1 << i for i, h in enumerate(hits) if v in h) for h in hits for v in h
    }
    bans = [
        sum(1 << j for j, other in enumerate(hits) if not hit.isdisjoint(other))
        for hit in hits
    ]

    @lru_cache(None)
    def packing(mask):
        if not mask:
            return 0
        bit = mask & -mask
        i = bit.bit_length() - 1
        return max(packing(mask ^ bit), 1 + packing(mask & ~bans[i]))

    @lru_cache(None)
    def cover(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        return 1 + min(cover(mask & ~incident[v]) for v in hits[i])

    all_cells = (1 << len(hits)) - 1
    return packing(all_cells), cover(all_cells)


def cover_gap(lines, cells, edges):
    heads = [c for c, h in zip(cells, edges) if h <= lines]
    if not 5 <= len(heads) <= 27:
        return None
    H = [frozenset(line(c, i) for i in range(3)) for c in heads]
    nu, tau = packing_cover(H)
    return (nu, tau, heads, H) if nu < tau else None


def triple_probe():
    rng = np.random.default_rng(771)
    for dims in ((3, 2, 2), (3, 3, 2), (3, 3, 3), (4, 3, 3), (4, 4, 4)):
        cells = list(it.product(*(range(d) for d in dims)))
        edges = [frozenset(line(c, i) for i in range(3)) for c in cells]
        universe = sorted(set().union(*edges))

        for _ in range(18000):
            lines = {v for v in universe if rng.random() < 0.76}
            if not cover_gap(lines, cells, edges):
                continue
            for v in sorted(lines):
                if cover_gap(lines - {v}, cells, edges):
                    lines.remove(v)
            nu, tau, heads, H = cover_gap(lines, cells, edges)
            used = sorted(set().union(*H))
            incidence = np.array([[int(l in h) for l in used] for h in H])
            cov = linprog(np.ones(len(used)), A_ub=-incidence, b_ub=-np.ones(len(H)))
            pack = linprog(-np.ones(len(H)), A_ub=incidence.T, b_ub=np.ones(len(used)))
            a, b = list(map(frac, cov.x)), list(map(frac, pack.x))
            assert sum(a) == sum(b)
            assert all(sum(a[j] for j, l in enumerate(used) if l in h) >= 1 for h in H)
            assert all(sum(b[i] for i, h in enumerate(H) if l in h) <= 1 for l in used)
            return {
                "dims": dims,
                "joint_heads": heads,
                "lines": used,
                "cover": tau,
                "packing": nu,
                "fractional": str(sum(a)),
                "cover_weights": list(map(str, a)),
                "packing_weights": list(map(str, b)),
            }
    return None


def seed_probe(q):
    n = q + 1
    E = {(i, (i + 1) % n) for i in range(n)}
    cells = set(it.product(range(n), repeat=2))
    D = {(i, i) for i in range(n)}

    def L(P):
        return {(v, j) for u, j in P for u1, v in E if u1 == u}

    def R(P):
        return {(i, v) for i, u in P for u1, v in E if u1 == u}

    def conflict(a, b):
        return (a[0], b[0]) in E and (b[1], a[1]) in E

    P, Q = D | L(D), D
    assert not (L(P) & R(Q))
    both = [(a, b) for a in sorted(P) for b in sorted(D | R(D)) if conflict(a, b)]
    U = cells - (L(P) | R(Q))
    left = cells - R(R(Q))
    right = cells - L(L(P))
    H = {(a[0], b[1]) for a in left for b in right if conflict(a, b)}
    Z = {(b[0], a[1]) for a in left for b in right if conflict(a, b)}
    assert (
        P <= left and Q <= right and all(not conflict(a, b) for a in P for b in right)
    )
    assert H == U and len(H) == len(Z)
    return {
        "q": q,
        "n": n,
        "both_first_conflict": both[:1],
        "uncovered": len(U),
        "H": len(H),
        "Z": len(Z),
        "objective": len(P) + len(Q) + len(U),
    }


def exact_crossing(record):
    A = sp.Matrix([[sp.Rational(v) for v in row] for row in record["matrix"]])
    n = A.rows
    t, h = sp.symbols("t h")
    M = sp.eye(n) + (2 + t) * A.T + (1 - t) * A
    p = M.inv() * sp.ones(n, 1)
    w = M.T.inv() * sp.ones(n, 1)
    value = sp.factor(1 / sum(p))
    u = t * (t + 1)
    gap = u * (23 - 4 * u) / (5 * (884 * u + 207))
    assert sp.cancel(value - 1 - gap) == 0

    def positive_unit_interval(f):
        f = sp.factor(f)
        assert f.subs(t, 0) > 0 and f.subs(t, 1) > 0
        num, den = sp.cancel(f.subs(t, h / (1 + h))).as_numer_denom()
        if den.subs(h, 0) < 0:
            num, den = -num, -den
        return all(
            all(v >= 0 for v in sp.Poly(g, h).all_coeffs()) and g.subs(h, 0) > 0
            for g in (num, den)
        )

    assert all(positive_unit_interval(v * value) for vector in (p, w) for v in vector)
    assert all(sp.cancel(x - value) == 0 for x in M * (value * p))
    assert all(sp.cancel(x - value) == 0 for x in M.T * (value * w))
    C = sp.eye(n) + 3 * A.T
    B = C.inv()
    x = B * sp.ones(n, 1)
    y = B.T * sp.ones(n, 1)
    H = (C - sp.ones(n)).inv()
    assert H == B + x * y.T / (1 - sum(x)) and min(H) >= 0
    variance = 9 * x[0] ** 2 * A[0, 1] * (1 - A[0, 1])
    return {
        "t_boundary_slope": str(sp.diff(gap, t).subs(t, 0)),
        "endpoint_gap": str(gap.subs(t, 1)),
        "centered_inverse_min": str(min(H)),
        "centered_inverse_max": str(max(H)),
        "triangle_product_03": str((A * A)[0, 3] * A[3, 0]),
        "equalizer_residual_variance_1": str(variance),
    }


def seed_H_and_uncovered(A):
    n = A.shape[0]
    D = {(i, i) for i in range(n)}
    board = set(it.product(range(n), repeat=2))

    def L(P):
        return {(v, j) for u, j in P for v in A[u].nonzero()[0]}

    def R(P):
        return {(i, v) for i, u in P for v in A[u].nonzero()[0]}

    P = D | L(D)
    Q = D
    missing = board - (L(P) | R(Q))
    lc, rc = board - R(R(Q)), board - L(L(P))
    H = {
        (u, s)
        for u, s in board
        if any((u, j) in lc for j in A[s].nonzero()[0])
        and any((i, s) in rc for i in A[u].nonzero()[0])
    }
    assert H <= missing
    return H, missing


def honest_sample():
    """Seeded, strongly connected triangle-free hosts. Compare rational inverses and actual cuts."""
    from collections import Counter

    rng = np.random.default_rng(60323)
    audit = Counter()
    min_sum = None
    min_cut = None
    per_order = {}
    for n in range(4, 10):
        seen = set()
        for trial in range(64):
            A = np.zeros((n, n), dtype=int)
            A[np.arange(n), (np.arange(n) + 1) % n] = 1
            if n == 7 and trial == 1:
                A[np.arange(n), (np.arange(n) + 2) % n] = 1
            elif trial:
                density = rng.uniform(0.15, 1)
                for e in rng.permutation(n * n):
                    i, j = divmod(int(e), n)
                    if (
                        i != j
                        and A[j, i] == 0
                        and A[j] @ A[:, i] == 0
                        and rng.random() < density
                    ):
                        A[i, j] = 1
            if A.tobytes() in seen:
                continue
            seen.add(A.tobytes())
            assert not np.any(A * A.T) and not np.any((A @ A) * A.T)
            audit["hosts"] += 1
            H, missing = seed_H_and_uncovered(A)
            if H == missing:
                audit["H_equals_uncovered"] += 1
                if len(set(A.sum(axis=1)) | set(A.sum(axis=0))) > 1:
                    audit["H_equals_uncovered_irregular"] += 1
            G = sp.Matrix(A)
            B = (sp.eye(n) + 3 * G.T).inv()
            x, y = B * sp.ones(n, 1), B.T * sp.ones(n, 1)
            assert sum(x) == sum(y)
            if min(x) <= 0 or min(y) <= 0:
                continue
            audit["two_positive_inverses"] += 1
            audit["sum_below_one"] += int(bool(sum(y) < 1))
            min_sum = sum(y) if min_sum is None else min(min_sum, sum(y))
            for weights, arcs in [(y, G), (x, G.T)]:
                for i in range(n):
                    miss = sum(
                        weights[j]
                        for j in range(n)
                        if i != j and arcs[i, j] == arcs[j, i] == 0
                    )
                    slack = 9 * miss - 2 - weights[i]
                    min_cut = slack if min_cut is None else min(min_cut, slack)
                    assert slack >= 0
        per_order[n] = len(seen)
    return {
        "counts": dict(audit),
        "distinct_labelled_by_order": per_order,
        "min_sum": str(min_sum),
        "min_missing_cut_slack": str(min_cut),
    }


def verify_tensor(cert):
    """Realize the line hypergraph inside genuine coordinate images and check flattening pivots."""
    heads = [tuple(h) for h in cert["joint_heads"]]
    lines = [tuple(l) for l in cert["lines"]]
    ranks = []
    for axis in range(3):
        rows = [l for l in lines if l[0] == axis]
        others = sorted(
            {tuple(line(c, j) for j in range(3) if j != axis) for c in heads}
        )
        M = sp.zeros(len(rows), len(others))
        for v, c in enumerate(heads):
            M[
                rows.index(line(c, axis)),
                others.index(tuple(line(c, j) for j in range(3) if j != axis)),
            ] = v + 1
        assert all(
            sum(bool(M[r, k]) for r in range(M.rows)) == 1 for k in range(M.cols)
        )
        ranks.append(M.rank())
    checked = []
    for q in (3, 4):
        # Substitute three heads for the second vertex of a directed (q+1)-cycle.
        parts = [[0], [1, 2, 3]] + [[i] for i in range(4, q + 3)]
        E = {
            (u, v)
            for i, S in enumerate(parts)
            for u in S
            for v in parts[(i + 1) % len(parts)]
        }
        A = sp.zeros(q + 3)
        for u, v in E:
            A[u, v] = 1
        assert all((A**k).trace() == 0 for k in range(1, q + 1))
        covered = [set() for _ in range(3)]
        for axis, b, c in lines:
            tail = [b + 1, c + 1]
            tail.insert(axis, 0)
            for u, v in E:
                if u == tail[axis]:
                    target = tail.copy()
                    target[axis] = v
                    covered[axis].add(tuple(target))
        assert set.intersection(*covered) == {
            tuple(t + 1 for t in cell) for cell in heads
        }
        checked.append(q)
    return {
        "flattening_ranks": list(map(int, ranks)),
        "realized_on_girths": [q + 1 for q in checked],
    }


if __name__ == "__main__":
    import sys

    if "--seeds" in sys.argv:
        print(
            json.dumps(
                {
                    "cycle_seeds": [seed_probe(3), seed_probe(4)],
                    "triple": triple_probe(),
                }
            )
        )
    elif "--matrix" in sys.argv:
        print(json.dumps({"matrix_relaxation": attack_a()}))
    else:
        from concurrent.futures import ThreadPoolExecutor

        with ThreadPoolExecutor(max_workers=2) as pool:
            matrix = pool.submit(attack_a)
            triple = pool.submit(triple_probe)
            tensor = triple.result()
            algebra = matrix.result()
            print(
                json.dumps(
                    {
                        "cycle_seeds": [seed_probe(3), seed_probe(4)],
                        "triple": tensor,
                        "tensor_audit": verify_tensor(tensor),
                    }
                ),
                flush=True,
            )
            print(
                json.dumps(
                    {"matrix_relaxation": algebra, "crossing": exact_crossing(algebra)}
                ),
                flush=True,
            )
            print(json.dumps({"honest_sample": honest_sample()}), flush=True)
