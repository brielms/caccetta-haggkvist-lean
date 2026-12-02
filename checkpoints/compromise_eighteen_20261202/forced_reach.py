"""Test the simultaneously forced neutral vertices at a maximum of indegree 19."""
import argparse
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "compromise_generic_20261201"))
from root_budget_flags import certificate, system


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rho", type=int, choices=(0, 1, 2))
    parser.add_argument("--labels", type=int, choices=(3, 4), default=4)
    parser.add_argument("--seconds", type=int, default=140)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--squares", action="store_true")
    parser.add_argument("--deletion", action="store_true")
    args = parser.parse_args()
    eq, ub, rows = system(54, 18, 19, args.rho, args.labels, False, False,
                          second_group=True, max_returns=2, max_reach=True, forced_columns=14,
                          deletion=args.deletion, deletion_cost=args.deletion)
    rhs = np.zeros(eq.shape[0])
    rhs[rows[0]["mass"]] = 1
    print(f"rho={args.rho} labels={args.labels} eq={eq.shape} ub={ub.shape}", flush=True)
    sol = linprog(np.zeros(eq.shape[1]), A_eq=eq, b_eq=rhs, A_ub=ub, b_ub=np.zeros(ub.shape[0]),
                  method="highs-ipm", options={"time_limit": args.seconds})
    print(sol.status, sol.message, flush=True)
    if sol.status == 2:
        certificate(eq, ub, rows, args.seconds, args.out,
                    dict(model="forced-neutral-reach", n=54, d=18, h=19,
                         rho=args.rho, k=args.labels, forced=14, deletion_cost=args.deletion))

    elif args.squares:
        if args.labels != 4:
            parser.error("Pair moments require four labels")
        from pair_moments import moments
        from direct_moments import export
        from sdp_factors import separate
        mat = moments(54, 18, 19, args.rho, forced_columns=14)
        params = dict(model="forced-neutral-reach", n=54, d=18, h=19, rho=args.rho,
                      k=4, forced=14, deletion_cost=args.deletion, simple=False, max_returns=2, max_reach=True, second_group=True)
        def emit(e, u, psd, count):
            return export(eq, ub, rows, mat, e, u, psd, count, args.out, params)
        separate(eq, ub, rhs, mat, 50, args.seconds, "CLARABEL", direct=emit)
