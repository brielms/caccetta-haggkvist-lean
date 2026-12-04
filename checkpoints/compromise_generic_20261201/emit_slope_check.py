"""Check another degree direction with the existing factors and a verified dot-product lookup."""
import argparse
import json
from pathlib import Path

from emit_gram_cache import cache_source


def emit(path,folder,module,dd,dz,dh):
    data=json.loads(path.read_text())
    d,h=data["d"],data["h"]
    name=f"n{3*d}_d{d}_h{h}_rpooled"
    ns=f"CH.CompromiseGeneric.Rays.d{d}_h{h}_step{data['dd']}_{data['dh']}"
    cert={"squares":[[*key,value] for (side,key),value in data["weights"] if side=="square"]}
    cache_file=folder/f"{name}_gram.lean"
    cache_file.write_text(f"import {module}.{name}_table\nimport checkpoints.compromise_generic_20261201.cg_SlopeScore\n\n"
        f"namespace {ns}\nopen PairMoment\n\n{cache_source(cert)}\nend {ns}\n")
    score=f"direction_{dd}_{dz}_{dh}"
    source=(folder/f"{name}_slope.lean").read_text().replace(f"{name}_table",f"{name}_gram")
    source=source.replace("open BudgetTable Four",f"open BudgetTable Four PairMoment\n\ndef {score} := netSlope {dd} {dz} {dh} weights cachedGram")
    source=source.replace(" difference ",f" {score} ").replace("theorem checkedSlope",f"theorem checked_{score}")
    (folder/f"{name}_{score}.lean").write_text(source)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("module")
    for name in ("dd","dz","dh"):
        p.add_argument(name,type=int)
    a=p.parse_args()
    emit(a.certificate,a.directory,a.module,a.dd,a.dz,a.dh)
