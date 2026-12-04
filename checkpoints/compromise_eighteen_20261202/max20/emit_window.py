"""Emit only the attainable palettes of the existing six-tag score."""
import argparse
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory

from emit_tag_case import emit


def generate(cert, dest, module):
    dest.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as temp:
        stage=Path(temp)
        emit(cert, stage, module)
        rejected=["".join(map(str,t)) for t in combinations_with_replacement(range(6),4)
                  if 1 in t or 5 in t or t.count(3)>1]
        for path in stage.glob("*.lean"):
            if path.stem in {"p"+t for t in rejected}:
                continue
            source=path.read_text()
            if path.stem=="data":
                old="!(a≤b && b≤c && c≤d) ||"
                assert source.count(old)==1
                source="import checkpoints.compromise_eighteen_20261202.max20.Palette\n"+source.replace(
                    old,"!(a≤b && b≤c && c≤d && packedPalette a b c d) ||")
            if path.stem=="checks":
                for t in rejected:
                    source=source.replace(f"import {module}.p{t}\n","")
                    source=source.replace(f"of_palette checked{t}", "rfl")
            (dest/path.name).write_text(source)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cert",type=Path)
    parser.add_argument("dest",type=Path)
    parser.add_argument("module")
    a=parser.parse_args()
    generate(a.cert,a.dest,a.module)
