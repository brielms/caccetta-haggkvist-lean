"""Cover the connected feasible part with rational Bernstein paths, including its right-hand endpoint."""

import gzip
import json
from fractions import Fraction as F

from bonus_interval import certify
from endpoint_bonus import test
from threadpoolctl import threadpool_limits


def cover(file):
    with gzip.open(file, "rt") as f:
        data = json.load(f)["feasible"]
    path = []
    lo = F(1, 3)
    for step in range(32):
        high = F(data["rho"])
        target = lo
        while True:
            try:
                info = certify(data, target)
                break
            except ValueError:
                target = ((target + high) / 2).limit_denominator(100000)
                if target >= high:
                    raise
        path.append(
            {
                "lo": str(target),
                "hi": str(high),
                "law": {k: data[k] for k in ("v", "den", "rho")},
            }
        )
        print(
            "exact connected interval",
            step,
            str(target),
            str(high),
            info[-2:],
            flush=True,
        )
        with gzip.open("bonus_cover.json.gz", "wt") as f:
            json.dump(path, f, separators=(",", ":"))
        if target == lo:
            return
        data = test(target, "all")
        assert data["status"] == "feasible"
    raise RuntimeError("cover limit")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "witness", help="gzip JSON with an all-cut feasible law at the upper endpoint"
    )
    threadpool_limits(1)
    cover(parser.parse_args().witness)
