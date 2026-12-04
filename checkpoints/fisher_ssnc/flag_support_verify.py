"""Recover and replay an exact positive-share OAI-root witness with all four DistFlag cuts."""

import argparse
import json
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

import numpy as np
import sympy as sp
from flag_colored_certificate import circle_law, symmetric_psd
from flag_support_model import Marked, assemble, solve
from scipy.linalg import qr
from weighted_flag_tables import Tables


def recover(rho, share):
    a, b, _g, _blocks, ind, v, margin, _ = solve(rho, share)
    if margin is None or margin <= 0:
        raise ValueError(f"no strictly feasible numerical start at {rho}, {share}")
    # Float values choose free coordinates and an independent square minor.
    # Exact projection and the verifier below check all original constraints.
    active = a[ind]
    lengths = np.linalg.norm(active, axis=1)
    piv = qr(active / lengths[:, None], mode="economic", pivoting=True)[2][: len(ind)]
    den = 10**12
    guess = sp.Matrix([sp.Rational(round(float(x) * den), den) for x in v])
    matrix = sp.Matrix(active.tolist())
    correction = matrix[:, piv.tolist()].inv(method="DM") * (
        sp.Matrix(b[ind].tolist()) - matrix * guess
    )
    for j, dx in zip(piv, correction):
        guess[int(j)] += dx
    common = lcm(*(int(x.q) for x in guess))
    nums = [int(x * common) for x in guess]
    data = {
        "rho": str(rho),
        "witness_share": str(share),
        "denominator": str(common),
        "numerators": [str(x) for x in nums],
    }
    return data


def verify(data):
    rho = Fraction(data["rho"])
    share = Fraction(data["witness_share"])
    a, b, g, blocks = assemble(rho, share)
    v = np.array([int(n) for n in data["numerators"]], dtype=object)
    den = int(data["denominator"])
    assert den > 0 and 0 < share <= 1 and np.array_equal(a @ v, b.astype(object) * den)
    residual = g @ v
    assert min(residual) > 0
    ranks = []
    for block in blocks:
        m = block @ v
        factor = 0
        for x in m.flat:
            factor = gcd(factor, int(x))
        assert factor > 0
        ranks.append(symmetric_psd((m // factor).tolist()))
        assert ranks[-1] == len(m)
    _, _, _, raw = assemble(rho, share, full=True)
    assert ranks == [symmetric_psd((z @ v).tolist()) for z in raw]
    return {
        "rho": str(rho),
        "reciprocal": str(1 / rho),
        "witness_share": str(share),
        "variables": len(v),
        "raw_equalities": len(a),
        "strict_inequalities": len(g),
        "positive_definite_reduced_blocks": ranks,
    }


def balanced_circle():
    rho, share = Fraction(1, 3), Fraction(1, 4)
    a, b, g, blocks = assemble(rho, share, balanced=True, full=True)
    law = circle_law(4)
    vals = [law.get(w, Fraction(0)) for t in (Tables(4), Marked()) for w in t.words]
    den = lcm(*(x.denominator for x in vals))
    v = np.array([int(x * den) for x in vals], dtype=object)
    assert np.array_equal(a @ v, den * b.astype(object)) and min(g @ v) >= 0
    return [symmetric_psd((z @ v).tolist()) for z in blocks]


if __name__ == "__main__":
    # A Colab plain-Python cell supplies no command-line flags.
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--rho", default="34651/100000")
    parser.add_argument("--share", default="1/100")
    parser.add_argument(
        "--data",
        type=Path,
        default=Path(globals().get("__file__", "flag_support_verify.py")).with_name(
            "flag_support_data.json"
        ),
    )
    args, _ = parser.parse_known_args()
    if args.generate:
        data = recover(Fraction(args.rho), Fraction(args.share))
        report = verify(data)
        args.data.write_text(json.dumps(data, indent=2) + "\n")
    else:
        report = verify(json.loads(args.data.read_text()))
    report["balanced_circle_full_gram_ranks"] = balanced_circle()
    print(json.dumps(report, indent=2))
