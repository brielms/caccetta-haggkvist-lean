"""Remove zero-mass sample columns, then lift a dual back to all original columns."""
import argparse
import json
from pathlib import Path

import numpy as np
from direct_moments import export
from pair_moments import moments
from root_budget_flags import system
from sdp_factors import separate


def exposed_faces(eq, ub, mass):
    live = np.ones(eq.shape[1], dtype=bool)
    stages = []
    while np.any(live):
        selected = []
        vector = np.zeros(eq.shape[1], dtype=np.int64)
        for side, matrix in enumerate((eq, ub)):
            active = matrix[:, live].tocsr()
            low = active.min(axis=1).toarray().ravel()
            high = active.max(axis=1).toarray().ravel()
            signs = ((1, (low >= 0) & (high > 0)),)
            if side == 0:
                signs += ((-1, (high <= 0) & (low < 0)),)
            for sign, eligible in signs:
                if side == 0:
                    eligible[mass] = False
                indices = np.flatnonzero(eligible)
                if indices.size:
                    vector += sign * np.asarray(matrix[indices].sum(axis=0)).ravel()
                    selected.extend((side, int(i), sign) for i in indices)
        if not selected:
            break
        removed = np.flatnonzero(live & (vector > 0))
        if not removed.size or np.any(vector[live] < 0):
            raise ArithmeticError("Invalid exposing vector")
        stages.append((selected, vector, removed))
        live[removed] = False
    return live, stages


def lift_faces(stages, score, equalities, inequalities):
    for selected, vector, removed in reversed(stages):
        multiple = max(0, max((-score[i]) // int(vector[i]) + 1 for i in removed))
        if not multiple:
            continue
        for side, row, sign in selected:
            (equalities if side == 0 else inequalities)[row] += sign * multiple
        for i in np.flatnonzero(vector):
            score[i] += multiple * int(vector[i])


def run(n, d, h, t, ports, degree, seconds, out):
    low, high = degree or (None, None)
    eq, ub, rows = system(n, d, h, 1, 4, True, False, shared=t, partner_center=True,
                          partner_ports=ports, partner_bounds=degree)
    mass = rows[0]["mass"]
    live, stages = exposed_faces(eq, ub, mass)
    print("removed per stage", [len(removed) for _, _, removed in stages],
          "surviving", int(live.sum()), "of", live.size, flush=True)
    params = dict(model="fixed-partner", n=n, d=d, h=h, rho=1, k=4, simple=True,
                  layer="plain", low=low, high=high, ports=ports, shared=t, facial=True)
    if not live.any():
        score, y, z = [0]*live.size, [0]*eq.shape[0], [0]*ub.shape[0]
        lift_faces(stages, score, y, z)
        if min(score) <= 0:
            raise ArithmeticError("Incomplete affine separation")
        result = dict(params, minimum=min(score), squares=[],
                      equalities=[[k,y[i]] for k,i in rows[0].items() if y[i]],
                      inequalities=[[k,z[i]] for k,i in rows[1].items() if z[i]])
        out.write_text(json.dumps(result, separators=(",", ":"))+"\n")
        return
    full = moments(n, d, h, 1)
    matrix = {pair: part for pair, M in full.items() if (part := M[:, live]).nnz}
    rhs = np.zeros(eq.shape[0])
    rhs[mass] = 1
    def write(y, z, psd, scale):
        return export(eq, ub, rows, full, y, z, psd, scale, out, params,
                      lift=lambda s, a, b: lift_faces(stages, s, a, b))
    separate(eq[:, live], ub[:, live], rhs, matrix, n-4, seconds, "CLARABEL", direct=write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("n", "d", "h", "t"):
        parser.add_argument(key, type=int)
    parser.add_argument("--indegree", nargs=2, type=int)
    parser.add_argument("--port", nargs=4, action="append", default=[])
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    ports = [(direction, int(group), int(lo), int(hi)) for direction, group, lo, hi in args.port]
    run(args.n, args.d, args.h, args.t, ports, args.indegree, args.seconds, args.out)
