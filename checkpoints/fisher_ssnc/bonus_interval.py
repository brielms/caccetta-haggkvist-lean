"""Check the entire interval below an exact high-density slice by independent arc thinning."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations, product
from math import comb, lcm

import numpy as np
import sympy as sp
from endpoint_bonus import strata, terms


@lru_cache(None)
def thinning(mark):
    t = tables()[int(mark)]
    ids = {w: int(j) for w, j in zip(patterns(4), t.ids)}
    canon = set(t.words)
    out = []
    for w in patterns(4):
        arcs = [i for i, a in enumerate(w) if a]
        for k in range(len(arcs) + 1):
            for subset in combinations(arcs, k):
                z = tuple(a if i in subset else 0 for i, a in enumerate(w))
                if z in canon:
                    out.append((t.index[z], ids[w], k, len(arcs)))
    return out


def thin(v, p, q):
    out = []
    p0, h = tables()
    for t, src, mark in [(p0, v[: p0.width], False)] + [
        (h, v[i : i + h.width], True) for i in range(p0.width, len(v), h.width)
    ]:
        c = np.zeros(t.width, dtype=object)
        for outid, j, k, arcs in thinning(mark):
            c[outid] += src[j] * p**k * (q - p) ** (arcs - k) * q ** (6 - arcs)
        out.extend(c)
    return np.array(out, dtype=object)


from cdf_universal import cap_rows, pairs, patterns, tables
from flag_colored_certificate import symmetric_psd
from flag_support_model import local_blocks
from weighted_flag_tables import canonical


def full_gram_relations(table, relations, density, denominator, numerator):
    """Check the exact-out null vectors which recover each full minimum-degree Gram cone."""
    blocks = local_blocks(table, relations, F(numerator, denominator), full=True)
    for (k, rel), full in zip(
        [(1, None)] + [(2, q) for q in relations], blocks, strict=True
    ):
        states = [
            s
            for s in product(range(3), repeat=k)
            if k == 1 or (rel,) + s in patterns(3)
        ]
        weight = np.array(
            [
                [denominator * int(s[i] == 1) - numerator for s in states]
                for i in range(k)
            ]
        )
        assert not np.any(weight @ (full @ density))
    one = blocks[0] @ density
    for direction in (1, 2):
        three = np.array(
            [
                [
                    table.event({(0, 1): i, (0, 2): j, (0, 3): direction}) @ density
                    for j in range(3)
                ]
                for i in range(3)
            ],
            dtype=object,
        )
        if direction == 1:
            assert np.array_equal(denominator * three, numerator * one)
        else:
            assert not np.any(
                np.array([-numerator, denominator - numerator, -numerator]) @ three
            )


def values(r, high, den, capden, base, baseDen):
    p, h = tables()
    masses = strata(high)
    ds = lcm(*(m.denominator for _, m in masses))
    v = base[: p.width]
    tail = ds * v[[p.index[canonical(4, w)] for w in h.words]]
    forms = [(p, v, None)]
    for j, (t, m) in enumerate(masses):
        z = base[p.width + j * h.width : p.width + (j + 1) * h.width]
        forms.append((h, z, t * r / high))
        tail = tail - int(m * ds) * z
    forms.append((h, tail, None))
    scalar = []
    blocks = []
    n = int(den * r)
    for j, (t, z, tau) in enumerate(forms):
        if j < len(forms) - 1:
            assert t.total @ z == baseDen
            for w in patterns(3):
                root = dict(zip(pairs(3), w))
                for i in range(3):
                    assert (
                        den * t.event(root | {(i, 3): 1}) - n * t.event(root)
                    ) @ z == 0
                if j:
                    assert (
                        h.event({(i + 1, k + 1): b for (i, k), b in root.items()}) @ z
                        == p.event(root) @ v
                    )
            if j:
                for i in range(3):
                    for k in range(3):
                        a = den - 2 * n if k == 0 else n
                        assert (
                            den * t.event({(0, 1): i, (2, 3): k})
                            - a * t.event({(0, 1): i})
                        ) @ z == 0
        full_gram_relations(t, (0, 1) if t is p else (0, 1, 2), z, den, n)
        scalar.extend(z)
        for a, c, root, k in terms(t is h)[0]:
            scalar.extend(
                (
                    (a * den - n * c) @ z,
                    (3 * den * a - den * c + (den - 3 * n) * root) @ z,
                )
            )
        if tau is not None:
            rows, cap = cap_rows(tau, r)
            dilation = capden // tau.denominator
            scalar.extend((rows @ z) * dilation)
            blocks.append((cap @ z) * dilation)
        blocks.extend(
            g @ z for g in local_blocks(t, (0, 1) if t is p else (0, 1, 2), r)
        )
    return (
        np.r_[np.array(scalar, dtype=object), *[g.ravel() for g in blocks]],
        len(scalar),
        [len(g) for g in blocks],
    )


def certify(data, low=F(1, 3)):
    high = F(data["rho"])
    rs = [low + (high - low) * i / 7 for i in range(8)]
    z = np.array([int(x) for x in data["v"]], dtype=object)
    vd = int(data["den"])
    den = lcm(*(r.denominator for r in rs))
    dg = lcm(*((r / high).denominator for r in rs))
    capden = lcm(*((t * r / high).denominator for r in rs for t, m in strata(high)))
    pts = []
    high_masses = list(accumulate(m for _, m in strata(high)))
    assert len(high_masses) == 4 and F(1, 3) <= low <= high
    for r in rs:
        delta = 3 * r - 1
        required = [delta / 2, 3 * delta / 4, delta, r - F(1, 5)]
        assert all(m >= need for m, need in zip(high_masses, required, strict=True))
        assert all(
            t * r / high <= t0
            for (t, _), (t0, _) in zip(
                strata(high),
                [
                    (1 - 2 * r, 0),
                    (1 - 2 * r + 3 * (3 * r - 1) / 4, 0),
                    (r, 0),
                    (F(2, 5), 0),
                ],
            )
        )
        a, n, sh = values(
            r, high, den, capden, thin(z, int(dg * r / high), dg), vd * dg**6
        )
        pts.append(a)
    interp = sp.Matrix(
        [
            [
                sp.Rational(comb(7, k) * i**k * (7 - i) ** (7 - k), 7**7)
                for k in range(8)
            ]
            for i in range(8)
        ]
    ).inv()
    mult = lcm(*(int(v.q) for v in interp))
    mat = np.array(
        [[int(v * mult) for v in row] for row in interp.tolist()], dtype=object
    ) @ np.array(pts, dtype=object)
    for idx, coeff in enumerate(mat):
        if min(coeff[:n]) < 0:
            raise ValueError(("negative Bernstein row", idx, int(np.argmin(coeff[:n]))))
        i = n
        for j, k in enumerate(sh):
            try:
                symmetric_psd(coeff[i : i + k * k].reshape(k, k).tolist())
            except (ValueError, AssertionError) as exc:
                raise ValueError(("Bernstein PSD", idx, j)) from exc
            i += k * k
    return (str(low), str(high), n, len(sh))
