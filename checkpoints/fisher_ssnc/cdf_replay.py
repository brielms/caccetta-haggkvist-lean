"""Independently replay the stored rational CDF, marked-share and finite certificates."""

import gzip
import itertools
import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path

from cdf_export import audit
from cdf_finite import table as finite_table
from cdf_finite_marks import assemble as finite_marks
from cdf_finite_marks import root_table, thresholds
from cdf_moments import moments
from cdf_primal import check
from cdf_share_boundary import verify_pencil
from cdf_solve import check_dual
from cdf_universal import assemble, distance_audit
from flag_support_dual import verify as vertex_dual
from flag_support_model import Marked
from flag_support_model import assemble as original
from weighted_flag_tables import Tables, canonical

ROOT = Path(globals().get("__file__", "cdf_replay.py")).resolve().parent


def envelope(rho, tau):
    return min(F(1), max(F(0), 2 * rho + tau - 1, rho + 2 * tau - 1))


def verify_layers(data, continuum):
    rho = F(data["rho"])
    layers = [(F(t), F(m)) for t, m in data["strata"]]
    tail = F(data["tail"]) if data["tail"] else None
    assert all(a[0] < b[0] for a, b in itertools.pairwise(layers))
    assert all(m > 0 for t, m in layers) and sum(m for _, m in layers) < 1
    mass = F(0)
    for j, (t, m) in enumerate(layers):
        mass += m
        if continuum:
            next_t = layers[j + 1][0] if j + 1 < len(layers) else tail
            assert next_t > t and mass >= envelope(rho, next_t)
        else:
            assert mass >= envelope(rho, t)
    if continuum:
        assert envelope(rho, layers[0][0]) == 0 and tail <= 1
    # Restore the outdegree null directions and check the raw matrices exactly.
    system = assemble(rho, layers, tail_tau=tail, full=True)
    return check(system, data)


def finite_lift(data, required):
    """Allocate fractional root labels greedily from the continuum witness."""
    rho = F(data["rho"])
    p, h = Tables(4), Marked()
    v = [F(int(x), int(data["den"])) for x in data["v"]]
    ordinary = v[: p.width]
    cuts = [(F(t), F(m)) for t, m in data["strata"]]
    groups = [
        [t, m, v[p.width + i * h.width : p.width + (i + 1) * h.width]]
        for i, (t, m) in enumerate(cuts)
    ]
    rem = 1 - sum(m for t, m in cuts)
    remaining = [
        (ordinary[p.index[canonical(4, w)]] - sum(m * s[j] for _, m, s in groups)) / rem
        for j, w in enumerate(h.words)
    ]
    groups.append([F(data["tail"]), rem, remaining])
    rooted = []
    for tau, need in required:
        coords = [F(0)] * h.width
        to_fill = need
        for item in groups:
            if item[0] > tau:
                break
            take = min(item[1], to_fill)
            coords = [x + take * y for x, y in zip(coords, item[2])]
            item[1] -= take
            to_fill -= take
            if to_fill == 0:
                break
        assert to_fill == 0
        rooted.append([x / need for x in coords])
    vp = [ordinary[p.index[w]] if 3 not in w else F(0) for w in finite_table().words]
    for row in rooted:
        vp.extend(row[h.index[w]] if 3 not in w else F(0) for w in root_table().words)
    den = lcm(*(x.denominator for x in vp))
    record = {"den": den, "v": [int(x * den) for x in vp]}
    return check(finite_marks(rho, required), record)


def replay():
    print(
        "Original 1% witness",
        moments(json.loads((ROOT / "flag_support_data.json").read_text())),
        flush=True,
    )
    with gzip.open(ROOT / "cdf_evidence.json.gz", "rt") as f:
        saved = json.load(f)
    slices = {693: F(693, 2000), 34651: F(34651, 100000)}
    required = {"cdf_endpoint_share", "cdf_finite_marks_best"}
    for n, rho in slices.items():
        for stem, suffix in (
            ("bracket", ""),
            ("vertex", ""),
            ("continuum", ""),
            ("chain", "_requested"),
        ):
            key = f"cdf_{stem}_{n}{suffix}"
            required.add(key)
            records = saved[key].values() if stem == "bracket" else [saved[key]]
            assert all(F(record["rho"]) == rho for record in records)
    assert set(saved) == required
    for cap in (3, 4):
        print("Distances", distance_audit(cap), flush=True)
    for key, data in saved.items():
        if key.startswith("cdf_bracket_"):
            rho = F(data["lower"]["rho"])
            lower, upper = [F(data[tag]["share"]) for tag in ("lower", "upper")]
            assert 0 < upper - lower <= F(1, 10**12)
            for tag, e in (("lower", lower), ("upper", upper)):
                verify_pencil(rho, e)
                system = original(rho, e)
                if tag == "lower":
                    result = check(original(rho, e, full=True), data[tag])
                    assert result["zero_rows"] == 0
                    reduced = check(system, data[tag])
                    assert reduced["ranks"] == [len(block) for block in system[3]]
                else:
                    assert check_dual(system, data[tag]) < 0
            print(
                "Critical share bracket", str(rho), str(lower), str(upper), flush=True
            )
        elif key.startswith("cdf_vertex_"):
            result = vertex_dual(data)
            assert F(result["witness_share"]) == (3 * F(result["rho"]) - 1) / 2
            print(
                "Vertex-mass Farkas RHS",
                result["rho"],
                result["exact_farkas_rhs"],
                flush=True,
            )
        elif key.startswith(("cdf_chain_", "cdf_continuum_")):
            print(
                key, verify_layers(data, key.startswith("cdf_continuum_")), flush=True
            )
            if key.startswith("cdf_continuum_"):
                r = F(data["rho"])
                step = (3 * r - 1) / 5
                fifths = [(1 - 2 * r + i * step, step) for i in range(1, 5)]
                for name, grid in (
                    ("requested", thresholds(r)),
                    ("four fifths", fifths),
                ):
                    print(
                        "Minimum-outdegree collision-face lift",
                        key,
                        name,
                        finite_lift(data, grid),
                        flush=True,
                    )
        elif key == "cdf_endpoint_share":
            r = F(data["rho"])
            assert r == F(5414, 15625)
            m = F(data["marked_share"])
            assert m == (3 * r - 1) / 2
            print(
                "Minimal endpoint and vertex-share certificate",
                str(r),
                str(check_dual(finite_marks(r, [(1 - 2 * r, m)]), data)),
                flush=True,
            )
        elif key == "cdf_finite_marks_best":
            r = F(data["rho"])
            assert r == F(173277, 500000)
            layers = [(F(t), F(m)) for t, m in data["strata"]]
            cumulative = F(0)
            last = None
            for t, m in layers:
                cumulative += m
                assert (
                    m > 0
                    and (last is None or t > last)
                    and cumulative <= envelope(r, t)
                )
                last = t
            assert cumulative < 1
            val = check_dual(finite_marks(r, layers), data)
            print("Finite four-mark threshold", str(r), str(val), flush=True)
    for name in ("cdf_finite_sparse", "cdf_variance_data"):
        print(
            name, audit(json.loads((ROOT / (name + ".json")).read_text())), flush=True
        )
    print("All exact CDF checks passed.", flush=True)


if __name__ == "__main__":
    replay()
