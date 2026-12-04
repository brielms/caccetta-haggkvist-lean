"""Replay the exact four-vertex endpoint and five-vertex finite certificates."""

import gzip
import json
from fractions import Fraction
from pathlib import Path

from bonus_interval import certify
from bonus_minimum import system
from cdf_primal import check
from cdf_solve import check_dual
from endpoint_bonus import build, terms
from five_export import export, pointwise

HERE = Path(__file__).resolve().parent


def read(name):
    with gzip.open(HERE / name, "rt") as file:
        return json.load(file)


def main():
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    endpoint = read("endpoint_bonus_data.json.gz")
    for mark, counts in [(False, (124, 130)), (True, (333, 347))]:
        rows, _ = terms(mark)
        assert (sum(row[3] <= 2 for row in rows), len(rows)) == counts
    for key in ("uniform_upper", "uniform_lower", "all_upper"):
        z = endpoint[key]
        rho = Fraction(z["rho"])
        model = system(rho) if key.startswith("uniform") else build(rho, "all")
        if key.endswith("upper"):
            check_dual(model, z)
        else:
            check(model, z)
        print(key, str(rho), flush=True)
    position = Fraction(1, 3)
    for piece in reversed(endpoint["cover"]):
        assert position == Fraction(piece["lo"]) and piece["hi"] == piece["law"]["rho"]
        result = certify(piece["law"], position)
        position = Fraction(piece["hi"])
        print("feasible interval", result, flush=True)
    for key in ("uniform_upper", "all_upper"):
        upper = Fraction(endpoint[key]["rho"])
        assert position < upper < Fraction(5414, 15625)
        assert upper - position < Fraction(1, 10**8)
        assert (
            upper.numerator * position.denominator
            - position.numerator * upper.denominator
            == 1
        )
        assert upper.denominator + position.denominator == 60000
    five = read("five_best.json.gz")
    maximum = pointwise(export(five))
    assert maximum == Fraction(five["max"]) and maximum < 0
    print("finite five-vertex threshold", five["rho"], "maximum", maximum, flush=True)


if __name__ == "__main__":
    main()
