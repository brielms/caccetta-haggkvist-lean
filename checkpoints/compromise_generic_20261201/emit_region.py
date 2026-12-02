"""Emit independent kernel checks for the base and every strict direction of a pooled certificate."""
import argparse
import json
from pathlib import Path

from emit_moment_case import emit_moment


def emit_region(certificate, folder, module, name):
    data = json.loads(certificate.read_text())
    assert data["rho"] is None and data["n"] == 3 * data["d"]
    assert data["minimum"] > 0 and data["points"] == [[data["d"], data["h"]]]
    folder.mkdir(parents=True, exist_ok=True)
    emit_moment(certificate, folder, module, cache=True)
    stem = f"n{data['n']}_d{data['d']}_h{data['h']}_rpooled"
    old = f"CH.CompromiseGeneric.Cases.{stem}"
    namespace = f"CH.CompromiseGeneric.Cones.{name}"
    table = folder / f"{stem}_table.lean"
    table.write_text(table.read_text().replace(old, namespace))
    base = folder / f"{stem}_checks.lean"
    base.write_text(base.read_text().replace(old, namespace))
    for dd, dh in data["directions"]:
        dz = 2 * dd - dh
        assert 0 <= dz <= dd
        suffix = f"direction_{dd}_{dz}_{dh}"
        text = base.read_text().replace(f"import {module}.{stem}_table",
            f"import {module}.{stem}_table\nimport checkpoints.compromise_generic_20261201.cg_SlopeScore")
        text = text.replace("open BudgetTable Four",
            f"open BudgetTable Four PairMoment\n\nprivate def slopeScore := netSlope {dd} {dz} {dh} weights cachedGram")
        text = text.replace(" cachedScore ", " slopeScore ").replace("private theorem checkedCached", f"private theorem cached_{suffix}")
        text = text.replace("theorem checked : ∀ p : Fin 256, FullFour.checkPalette score",
            f"theorem checked_{suffix} : ∀ p : Fin 256, FullFour.checkPalette (netSlope {dd} {dz} {dh} weights gram)")
        text = text.replace("simpa only [cachedScore_eq] using checkedCached",
            f"simpa only [slopeScore,cachedGram_eq] using cached_{suffix}")
        (folder / f"{stem}_{suffix}.lean").write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("module")
    parser.add_argument("namespace")
    args = parser.parse_args()
    emit_region(args.certificate, args.directory, args.module, args.namespace)
