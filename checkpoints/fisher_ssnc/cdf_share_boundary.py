"""Rational polynomial pencils for the two exact marked-share boundary numbers.

The sign-isolated branch and its constant-term convention are given in CdfResults.md.
The matrices below are generated at share 1/4. Column scaling in the mixed
blocks then gives every share without sorting parametric inequalities.
"""

from fractions import Fraction
from functools import reduce
from math import gcd

import numpy as np
from flag_support_model import assemble
from weighted_flag_tables import Tables


def pencils(rho):
    a, b, rows, grams = assemble(rho, Fraction(1, 4))
    n = Tables(4).width
    out = []
    for z in [*(u.reshape((1, 1, -1)) for u in rows), *grams]:
        m = z.copy()
        varies = bool(np.any(m[:, :, :n]) and np.any(m[:, :, n:]))
        slope = np.zeros_like(m)
        if varies:
            slope[:, :, n:] = 4 * m[:, :, n:]
            m[:, :, n:] = 0
        out.append((varies, m, slope))
    return a, b, out


def primitive(z):
    values = tuple(int(i) for i in z.flat)
    divisor = reduce(gcd, values, 0) or 1
    return z.shape, tuple(x // divisor for x in values)


def verify_pencil(rho, e):
    a, b, terms = pencils(rho)
    aa, bb, ineq, blocks = assemble(rho, e)
    assert np.array_equal(a, aa) and np.array_equal(b, bb)
    # Test in Python integers, including shares with a large denominator.
    expected = {
        primitive(e.denominator * z.astype(object) + e.numerator * h.astype(object))
        for _, z, h in terms
    }
    actual = {primitive(z) for z in [*(u.reshape(1, 1, -1) for u in ineq), *blocks]}
    assert expected == actual
    fixed = {primitive(z) for move, z, _ in terms if not move}
    assert all(primitive(-slope) in fixed for move, _, slope in terms if move)
    mixed = [len(z) for move, z, _ in terms if move]
    return {
        "coordinates": a.shape[1],
        "equalities": len(b),
        "cones": len(terms),
        "moving_scalars": mixed.count(1),
        "moving_grams": [z for z in mixed if z != 1],
    }


def exact_system(rho):
    """Emit integer polynomials in factored form (all cone indices are zero-based).

    For every block j the coefficient of e^k v_l at (a,b) is returned.
    Together with the rational normalization row this is the complete input
    for the square-factor primal and dual equations in the handoff.
    """
    a, b, terms = pencils(rho)

    def sparse(t):
        return [[*map(int, i), int(t[tuple(i)])] for i in np.argwhere(t)]

    return {
        "rho": str(rho),
        "variables": a.shape[1],
        "equality_rhs": b.tolist(),
        "equality_matrix": sparse(a),
        "blocks": [
            {"size": len(z), "moves": move, "constant": sparse(z), "linear": sparse(h)}
            for move, z, h in terms
        ],
    }


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--emit",
        type=Path,
        help="write both rational polynomial pencils as sparse JSON",
    )
    args = parser.parse_args()
    if args.emit:
        args.emit.write_text(
            json.dumps(
                [
                    exact_system(r)
                    for r in [Fraction(693, 2000), Fraction(34651, 100000)]
                ]
            )
        )
    for rho in [Fraction(693, 2000), Fraction(34651, 100000)]:
        for e in [Fraction(1, 4), Fraction(1, 100), Fraction(79, 4000)]:
            print(str(rho), str(e), verify_pencil(rho, e))
