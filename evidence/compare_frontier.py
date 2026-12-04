"""Compare named open conclusions and their reported bounds with the reference run."""

import json
import sys
from pathlib import Path


def signature(data):
    leaves = [(row["case"], row["missing_implication_conclusion"]) for row in data["leaves"]]
    return (
        sorted(leaves), data["open_leaves"], data["published_bounds"],
        data["independent_obligations"]["separate_obligations"], data.get("native_bank_refinements", {}),
        data.get("common_head_refinements", {}), data.get("cyclic_layer_refinements", {}),
        data.get("common_core_refinements", {}), data.get("native_ball_refinements", {}),
    )


if __name__ == "__main__":
    [live_path] = sys.argv[1:]
    baseline = json.loads(Path(__file__).with_name("frontier.json").read_text(encoding="utf-8"))
    live = json.loads(Path(live_path).read_text(encoding="utf-8"))
    # The frozen evidence predates the diagonal theorem and the three
    # carrier instantiations of the profile window in the catalog at caeef86.
    catalog_windows = [
        "¬GuardedProfileBudget.Window source.V.card s q (Finset.range s)",
        "¬GuardedProfileBudget.Window (Finset.range n).card s q (Finset.range s)",
        "¬GuardedProfileBudget.Window (Finset.range { n := n, s := s, D := D }.n).card "
        "{ n := n, s := s, D := D }.s (CHRuleCatalog.cutoff { n := n, s := s, D := D }) "
        "(Finset.range { n := n, s := s, D := D }.s)",
    ]
    for case, bounds in baseline["published_bounds"].items():
        parity = "hReducedParity : CH.ceilDiv n s % 2 = 1 ∨ CH.ceilDiv n s < s"
        if parity in bounds:
            bounds = (
                [bound for bound in bounds if bound != parity]
                + ["hBelowDiagonal : q < s", "hPackingOrder : CHRuleCatalog.SubdiagonalOrders n s q"]
            )
        baseline["published_bounds"][case] = sorted(set(bounds).union(catalog_windows))
    if signature(live) != signature(baseline):
        raise SystemExit("Frontier changed. Inspect the uploaded Lean diagnostic.")
    print(f"Reproduced {live['open_leaves']} open contexts and their reported bounds.")
