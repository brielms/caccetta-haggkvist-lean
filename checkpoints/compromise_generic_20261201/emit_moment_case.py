"""Emit a grouped sum of nonnegative rank-one forms and a full four-set Lean check."""
import argparse
import json
from collections import defaultdict
from pathlib import Path

from emit_budget_case import emit


def emit_moment(source, folder, module, cache=False):
    cert = json.loads(source.read_text())
    assert cert["k"] == 4 and (cert["simple"] or cert["rho"] != 0)
    witness = not cert["simple"]
    net = "WitnessBudget.score" if witness else "netScore"
    emit(source, folder, module)
    n, d, h, rho = (cert[k] for k in ("n", "d", "h", "rho"))
    name = f"n{n}_d{d}_h{h}_r{rho if rho is not None else 'pooled'}"
    table = folder / f"{name}_table.lean"
    text = table.read_text().replace("cg_BudgetTable", "cg_MomentScore")
    end = f"end CH.CompromiseGeneric.Cases.{name}"
    lines = ["open PairMoment", ""]
    groups = defaultdict(list)
    for j, (pair, w, weight) in enumerate(cert["squares"]):
        assert len(w) == 36 and weight > 0
        entries = ",".join(str(x) for x in w)
        lines.append(f"private def v{j} : Array Int := #[{entries}]")
        code = 12 * pair[0] + 3 * pair[1] + pair[2]
        groups[code].append(f"({weight}, fun x => v{j}[x]?.getD 0)")
    lines += ["", "def factors : Nat → Factors"]
    for p, terms in sorted(groups.items()):
        lines.append(f"  | {p} => [" + ",".join(terms) + "]")
    lines += ["  | _ => []", "", "def gram : Gram := fun p => dot (factors p)",
              "", f"def score := {net} shape weights gram", "", end]
    if cache:
        from emit_gram_cache import cache_source
        lines.insert(-1,cache_source(cert).replace("netScore shape weights cachedGram",f"{net} shape weights cachedGram"))
    table.write_text(text.replace(end, "\n".join(lines)))
    checks = folder / f"{name}_checks.lean"
    term = "WitnessBudget.witnessTerm shape weights" if witness else "term shape weights"
    text = checks.read_text().replace(f"({term})", "score")
    for key in ("checkBlock", "checkPalette", "palette_of_full", "coverOrientations"):
        text = text.replace(key, "FullFour." + key)
    if cache:
        text=text.replace(" score ", " cachedScore ").replace("theorem checked :", "private theorem checkedCached :")
        final=("theorem checked : ∀ p : Fin 256, FullFour.checkPalette score (admit shape) p.val = true := by\n"
               "  simpa only [cachedScore_eq] using checkedCached\n\n")
        text=text.replace(end,final+end)
    checks.write_text(text)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("module")
    p.add_argument("certificates", type=Path, nargs="+")
    p.add_argument("--cache", action="store_true",help="Verify a sparse dot-product cache before checking orientations")
    args = p.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for src in args.certificates:
        emit_moment(src, args.directory, args.module,args.cache)
