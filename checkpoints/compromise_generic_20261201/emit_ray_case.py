"""Generate base and forward-difference kernel checks for a pooled degree ray."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from emit_moment_case import emit_moment


def emit_ray(path, directory, module):
    ray = json.loads(path.read_text())
    d, h, dd, dh = (ray[k] for k in ("d", "h", "dd", "dh"))
    assert ray["base_min"] > 0 and ray["slope_min"] > 0
    cert = dict(n=3*d, d=d, h=h, rho=None, k=4, simple=True,
                equalities=[], inequalities=[], squares=[])
    for (side, key), value in ray["weights"]:
        if side == "square":
            pair, w = key
            cert["squares"].append([pair, w, value])
        else:
            cert[{"eq": "equalities", "ub": "inequalities"}[side]].append([key, value])
    name = f"n{3*d}_d{d}_h{h}_rpooled"
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "base.json"
        src.write_text(json.dumps(cert))
        emit_moment(src, directory, module)
    ns = f"CH.CompromiseGeneric.Cases.{name}"
    new_ns = f"CH.CompromiseGeneric.Rays.d{d}_h{h}_step{dd}_{dh}"
    table = directory / f"{name}_table.lean"
    shape1 = f"⟨{d+dd},{h+dh},{2*(d+dd)-1-h-dh},{2*(d+dd)-1-h-dh},false⟩"
    slope = f"""def nextShape : Shape := {shape1}

def difference : FullFour.Score := fun a b c d ab ac ad bc bd cd =>
  netScore nextShape weights gram a b c d ab ac ad bc bd cd -
    score a b c d ab ac ad bc bd cd

end {ns}"""
    table.write_text(table.read_text().replace(f"end {ns}", slope).replace(ns, new_ns))
    file = directory / f"{name}_checks.lean"
    checks = file.read_text().replace(ns, new_ns)
    file.write_text(checks)
    (directory/f"{name}_slope.lean").write_text(checks.replace(" score ", " difference ")
                                                 .replace("theorem checked", "theorem checkedSlope"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("directory",type=Path)
    parser.add_argument("module")
    args = parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    emit_ray(args.certificate,args.directory,args.module)
