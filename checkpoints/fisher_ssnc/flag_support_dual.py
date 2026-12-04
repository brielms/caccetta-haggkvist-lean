"""Exact separating certificate for a quarter of the y-mass on OAI roots at the tested slice."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from flag_support_model import assemble, solve


def residual(data):
    rho, share = Fraction(data["rho"]), Fraction(data["witness_share"])
    a, b, g, blocks = assemble(rho, share)
    scale = int(data["scale"])
    y = np.array([int(j) for j in data["equality_multipliers"]], dtype=object)
    weights = np.array([int(j) for j in data["inequality_multipliers"]], dtype=object)
    assert min(weights) >= 0 and scale > 0 and len(blocks) == len(data["sos_factors"])
    rem = scale * (a.T @ y - g.T @ weights)
    for block, factor in zip(blocks, data["sos_factors"]):
        l = np.array([[int(j) for j in row] for row in factor], dtype=object)
        assert l.shape == (len(block), len(block))
        q = l @ l.T
        rem -= q.reshape(-1) @ block.reshape(len(q) ** 2, -1)
    return rem, scale * (b @ y), a[b == 1].sum(axis=0), int(sum(b))


def recover(rho, share):
    a, b, g, _blocks, ix, _, margin, cons = solve(rho, share)
    assert margin < 0
    den = 10**16

    def integer(z):
        return round(float(z) * den)

    y = [0] * len(b)
    for i, j in enumerate(ix):
        y[j] = integer(cons[0].dual_value[i] / np.linalg.norm(a[j]))
    weights = [
        max(0, integer(t / size))
        for t, size in zip(cons[1].dual_value, np.linalg.norm(g, axis=1))
    ]
    factors = []
    for con in cons[2:]:
        q = con.dual_value
        vals, vecs = np.linalg.eigh((q + q.T) / 2)
        l = vecs * np.sqrt(np.maximum(vals, 0))
        factors.append([[str(integer(z)) for z in row] for row in l])
    data = {
        "rho": str(rho),
        "witness_share": str(share),
        "scale": str(den),
        "equality_multipliers": list(map(str, y)),
        "inequality_multipliers": list(map(str, weights)),
        "sos_factors": factors,
    }
    rem, _, unit, _ = residual(data)
    assert min(unit) > 0
    shift = max([0] + [-(int(z) // int(w)) for z, w in zip(rem, unit)])
    data["normalization_shift"] = str(shift)
    return data


def verify(data):
    rem, rhs, unit, count = residual(data)
    shift = int(data["normalization_shift"])
    # Both probability normalization rows can absorb the rounding residual,
    # since every stored moment is a nonnegative coordinate.
    assert min(rem + shift * unit.astype(object)) >= 0
    bound = Fraction(int(rhs) + shift * count, int(data["scale"]) ** 2)
    assert bound < 0
    return {
        "rho": data["rho"],
        "witness_share": data["witness_share"],
        "exact_farkas_rhs": str(bound),
        "rhs_lt_minus_one_over_100000": bound < Fraction(-1, 100000),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    parser.add_argument(
        "--data",
        type=Path,
        default=Path(globals().get("__file__", "flag_support_dual.py")).with_name(
            "flag_support_dual_data.json"
        ),
    )
    args, _ = parser.parse_known_args()
    if args.generate:
        data = recover(Fraction(34651, 100000), Fraction(1, 4))
        report = verify(data)
        args.data.write_text(json.dumps(data, indent=2) + "\n")
    else:
        report = verify(json.loads(args.data.read_text()))
    print(json.dumps(report, indent=2))
