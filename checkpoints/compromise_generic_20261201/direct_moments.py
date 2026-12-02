"""Round the entire semidefinite dual and check each integer column exactly."""
import json

import numpy as np


def accumulate(scoring, matrix, weights):
    for row, weight in enumerate(weights):
        if not weight:
            continue
        for offset in range(matrix.indptr[row], matrix.indptr[row+1]):
            scoring[matrix.indices[offset]] += weight*int(matrix.data[offset])


def export(eq, ub, rows, matrices, equalities, inequalities, psd, count_scale, path, parameters, lift=None):
    # The numerical factorization proposes integers. Only the exact column check accepts them.
    scale = 10**32
    yi = [round(float(x)*scale) for x in equalities]
    yi[rows[0]["mass"]] = 0
    zi = [max(0,round(float(x)*scale)) for x in inequalities]
    base = [0]*eq.shape[1]
    accumulate(base, eq, yi)
    accumulate(base, ub, zi)
    for grid in (2**14, 2**21, 2**27):
        score = base.copy()
        squares = []
        for pair, (side, alive, cone) in psd.items():
            if cone.dual_value is None:
                return False
            eigen, vectors = np.linalg.eigh(cone.dual_value)
            gram = [0]*(side*side)
            for j, lam in enumerate(eigen):
                if lam <= 0:
                    continue
                coefficient = round(float(lam)*scale/(count_scale*grid**2))
                if coefficient <= 0:
                    continue
                w = [0]*side
                for index, value in zip(alive, vectors[:,j]):
                    w[index] = round(float(value)*grid)
                nonzero = [(i,v) for i,v in enumerate(w) if v]
                for i, v in nonzero:
                    for k, u in nonzero:
                        gram[side*i+k] -= coefficient*v*u
                squares.append([list(pair),w,coefficient])
            accumulate(score,matrices[pair],gram)
        eq_weights, in_weights = yi, zi
        if lift is not None:
            eq_weights, in_weights = yi.copy(), zi.copy()
            lift(score, eq_weights, in_weights)
        minimum = min(score)
        print(f"full dual grid={grid} exact minimum={minimum} scale={scale}", flush=True)
        if minimum > 0:
            cert = dict(parameters,minimum=minimum,
                        equalities=[[key,eq_weights[i]] for key,i in rows[0].items() if eq_weights[i]],
                        inequalities=[[key,in_weights[i]] for key,i in rows[1].items() if in_weights[i]],squares=squares)
            path.write_text(json.dumps(cert,separators=(",",":"))+"\n")
            print(f"exact certificate samples={len(score)} squares={len(squares)} file={path}", flush=True)
            return True
    return False
