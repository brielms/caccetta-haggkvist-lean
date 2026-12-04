"""Four-vertex flag feasibility with a positive y-submeasure of low-indegree OAI roots."""

import re
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.linalg import qr
from weighted_flag_tables import Tables, pairs, patterns, permute

# Saturated distance code for the adjacency relations missing, forward, backward.
CODES = (2, 1, 4)
PAIR = ((0, 0), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3))


def cut_masks():
    here = Path(globals().get("__file__", "flag_support_model.py")).resolve().parent
    src = here.parent / "dist_flag_univ_20261203" / "DistFlagUniv_q3Data.lean"
    if not src.exists():
        src = Path("DistFlagUniv_q3Data.lean")
    matches = re.findall(
        r"def sub3_q3_t(\d+) : List SubCut := \[([^\n]+)\]",
        src.read_text(encoding="utf8"),
    )
    result = {}
    for code, entry in matches:
        result[int(code)] = [
            (int(s), int(n)) for _, s, n in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", entry)
        ]
    assert {key: len(cuts) for key, cuts in result.items()} == {57: 1, 64: 2, 67: 1}
    for word in patterns(3):
        distances = {}
        for (i, j), relation in zip(pairs(3), word):
            distances[i, j], distances[j, i] = PAIR[CODES[relation]]
        assert all(
            distances[i, j] <= distances[i, k] + distances[k, j]
            for i, j, k in permutations(range(3))
        )
    return result


class Marked(Tables):
    def __init__(self):
        super().__init__(4)
        perms = [(0,) + p for p in permutations((1, 2, 3))]
        canonical = [min(permute(w, p) for p in perms) for w in patterns(4)]
        self.words = sorted(set(canonical))
        self.index = {w: i for i, w in enumerate(self.words)}
        self.ids = np.array([self.index[w] for w in canonical])
        self.width = len(self.words)
        self.total = self.event({})


def column(table, entries):
    coefficients = np.zeros(table.width, dtype=np.int64)
    np.add.at(coefficients, table.ids, entries)
    return coefficients


def local_blocks(table, relations, target, oai=False, full=False):
    """Spanning conditional Gram blocks with the exact outdegree null vectors removed."""
    blocks = []
    for k, rel in [(1, None)] + [(2, z) for z in relations]:
        states = list(product(range(3), repeat=k))
        if k == 2:
            states = [s for s in states if (rel,) + s in patterns(3)]
        # Outdegree equality eliminates these states. For a two-root type the
        # omitted minor has absolute determinant 1-rho, also for the reverse arc.
        if not full:
            assert target != 1
            omit = ((1,),) if k == 1 else ((1, 1), (0, 1))
            states = [s for s in states if s not in omit]
        spec = {} if k == 1 else {(0, 1): rel}
        arr = []
        for s in states:
            row = []
            for h in states:
                fixed = (
                    spec
                    | {(j, k): s[j] for j in range(k)}
                    | {(j, k + 1): h[j] for j in range(k)}
                )
                entry = table.event(fixed)
                if oai:
                    assert k == 1
                    entry = (
                        target.denominator - 2 * target.numerator
                    ) * entry - target.denominator * table.event(fixed | {(0, 3): 2})
                row.append(entry)
            arr.append(row)
        blocks.append(np.array(arr))
    return blocks


def assemble(rho, share, mark=True, balanced=False, full=False):
    p = Tables(4)
    h = Marked()
    width = p.width + (h.width if mark else 0)
    to_p = np.zeros((p.width, width), dtype=np.int64)
    to_p[:, : p.width] = np.eye(p.width, dtype=int)
    forms = [(p, to_p, True)]
    if mark:
        to_h = np.zeros((h.width, width), dtype=np.int64)
        to_h[:, p.width :] = np.eye(h.width, dtype=int)
        lifted = np.array(
            [
                p.index[min(permute(w, perm) for perm in permutations(range(4)))]
                for w in h.words
            ]
        )
        remainder = share.denominator * to_p[lifted] - share.numerator * to_h
        forms.extend([(h, to_h, False), (h, remainder, False)])
    d, b = rho.denominator, rho.numerator
    A, B, ine, blocks = [], [], [], []

    def eq(row, rhs=0):
        A.append(row)
        B.append(rhs)

    masks = cut_masks()
    for idx, (t, trans, is_p) in enumerate(forms):
        if idx < 2:
            eq(t.total @ trans, 1)
            for w in patterns(3):
                base = dict(zip(pairs(3), w))
                root = t.event(base)
                for u in range(3):
                    eq((d * t.event(base | {(u, 3): 1}) - b * root) @ trans)
                    if balanced:
                        eq((d * t.event(base | {(u, 3): 2}) - b * root) @ trans)
                if idx == 1:
                    ine.append(
                        ((d - 2 * b) * root - d * t.event(base | {(0, 3): 2})) @ trans
                    )
        ine.extend(trans)
        for block in local_blocks(t, (0, 1) if is_p else (0, 1, 2), rho, full=full):
            blocks.append(block @ trans)
        # Use every possible position of the marked vertex among the three fixed roots.
        for order in (
            [(0, 1, 2, 3)] if is_p else [s + (3,) for s in permutations((0, 1, 2))]
        ):
            words = [permute(w, order) for w in patterns(4)]
            for typ, cuts in masks.items():
                for mask, nxt in cuts:
                    vals = []
                    for a, c, f, e, g, j in words:
                        root = (CODES[a] * 7 + CODES[c]) * 7 + CODES[e]
                        key = (CODES[f] * 7 + CODES[g]) * 7 + CODES[j]
                        vals.append(
                            0
                            if root != typ or (mask >> key) & 1
                            else d * int((nxt >> key) & 1) - b
                        )
                    v = column(t, vals) @ trans
                    if np.any(v):
                        ine.append(v)
    if mark:
        for w in patterns(3):
            spec = dict(zip(pairs(3), w))
            positions = {(i + 1, j + 1): v for (i, j), v in spec.items()}
            eq(h.event(positions) @ to_h - p.event(spec) @ to_p)
        for i, j in product(range(3), repeat=2):
            mult = d - 2 * b if j == 0 else b
            eq(
                (d * h.event({(0, 1): i, (2, 3): j}) - mult * h.event({(0, 1): i}))
                @ to_h
            )
        blocks.extend(
            mat @ to_h for mat in local_blocks(h, (), rho, oai=True, full=full)
        )
    a = np.array(A)
    rhs = np.array(B)
    g = np.unique(ine, axis=0)
    g = g[np.any(g, axis=1)]
    return a, rhs, g, blocks


def solve(rho, share=Fraction(1, 100), mark=True, balanced=False):
    a, b, g, blocks = assemble(rho, share, mark, balanced)
    scales = np.linalg.norm(a, axis=1)
    ix = np.flatnonzero(scales)
    norm = a[ix] / scales[ix, None]
    _, rr, piv = qr(norm.T, mode="economic", pivoting=True)
    independent = ix[piv[: sum(abs(rr.diagonal()) > 1e-9)]]
    v = cp.Variable(a.shape[1])
    eps = cp.Variable()
    lengths = np.linalg.norm(g, axis=1)
    cons = [
        (a[independent] / scales[independent, None]) @ v
        == b[independent] / scales[independent],
        (g / lengths[:, None]) @ v >= eps,
    ]
    for block in blocks:
        m = len(block)
        op = block.reshape(m * m, -1)
        z = cp.reshape(op @ v, (m, m), order="C")
        scale = max(np.linalg.norm(op, axis=1))
        cons.append((z + z.T) / 2 - scale * eps * np.eye(m) >> 0)
    prob = cp.Problem(cp.Maximize(eps), cons)
    try:
        prob.solve(
            solver="CLARABEL",
            tol_gap_abs=1e-11,
            tol_feas=1e-11,
            tol_gap_rel=1e-11,
            max_iter=400,
        )
    except cp.SolverError:
        prob.solve(solver="CLARABEL", max_iter=400)
    print(
        "slice",
        str(rho),
        "marked",
        mark,
        "share",
        str(share),
        "balanced",
        balanced,
        "variables",
        v.size,
        "equalities",
        len(independent),
        "inequalities",
        len(g),
        "blocks",
        [len(k) for k in blocks],
        "status",
        prob.status,
        "margin",
        eps.value,
        flush=True,
    )
    return a, b, g, blocks, independent, v.value, eps.value, cons


if __name__ == "__main__":
    for target in [Fraction(693, 2000), Fraction(17, 49)]:
        for marked in (False, True):
            solve(target, mark=marked)
