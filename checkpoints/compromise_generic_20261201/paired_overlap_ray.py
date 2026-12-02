"""Search for a single paired-root table across the first-ceiling overlap interval."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

from paired_zero_roots import build
from transfer_case import immutable


def aligned(frame, columns):
    matrices, keys = frame
    data, rows, cols = [], [], []
    for side, matrix in enumerate(matrices):
        sparse = matrix.tocoo()
        mapping = np.full(matrix.shape[0], -1, dtype=int)
        for key, row in keys[side].items():
            if (side, key) in columns:
                mapping[row] = columns[side, key]
        used = mapping[sparse.row] >= 0
        data.extend(sparse.data[used])
        rows.extend(sparse.col[used])
        cols.extend(mapping[sparse.row[used]])
    return coo_matrix((data, (rows, cols)), shape=(matrices[0].shape[1], len(columns))).tocsr()


def exact_min(matrix, weights):
    return min(sum(int(matrix.data[j]) * weights[matrix.indices[j]]
                   for j in range(matrix.indptr[i], matrix.indptr[i+1])) for i in range(matrix.shape[0]))


def run(d, t, k, steps, seconds, out, seeds):
    shapes = [(d,t)] + [(d+dd,t+dt) for dd,dt in steps]
    if min(t, d-1-t, d-t, t-2, 1+t) < k or any(not (0 <= dt <= dd and dd > 0) for dd,dt in steps):
        raise ValueError("All class capacities must admit every sample and grow along the directions")
    frames = [build(3*a, a, a+1, b, k, False)[:2] for a,b in shapes]
    allowed = None
    if seeds:
        allowed = {(side,immutable(key)) for path in seeds for side,name in enumerate(("equalities","inequalities"))
                   for key,_ in json.loads(path.read_text())[name]}
    keys = sorted({(side,key) for _,labels in frames for side,part in enumerate(labels) for key in part
                   if key != "mass" and (allowed is None or (side,key) in allowed)}, key=repr)
    columns = {key:i for i,key in enumerate(keys)}
    base, *others = [aligned(frame,columns) for frame in frames]
    changes = [m-base for m in others]
    matrix = vstack([base,*changes],format="csr")
    # Limit each multiplier and maximize the strictly positive margin at the base.
    # The sign of each forward difference is allowed to be zero.
    from scipy.sparse import csr_matrix, hstack
    indicator = np.r_[np.ones(base.shape[0]),np.zeros(matrix.shape[0]-base.shape[0])]
    inequalities = hstack([-matrix,csr_matrix(indicator[:,None])],format="csr")
    bounds = [((-1,1) if side==0 else (0,1)) for side,_ in keys] + [(0,None)]
    objective = np.zeros(len(bounds)); objective[-1] = -1
    print(f"d={d} t={t} labels={k} steps={steps} samples={base.shape[0]} weights={len(keys)}",flush=True)
    result = linprog(objective,A_ub=inequalities,b_ub=np.zeros(matrix.shape[0]),bounds=bounds,
                     method="highs-ipm",options={"time_limit":seconds})
    print(f"status={result.status} margin={-result.fun if result.fun is not None else None} {result.message}",flush=True)
    if not result.success or result.fun >= -1e-9:
        return
    weights = result.x[:-1]
    from ray_flags import rational_face
    def candidates():
        for scale in (10**4,10**7,10**10,10**13):
            yield [round(float(w)*scale) for w in weights]
        yield from rational_face(vstack(changes,format="csr"),weights)
    for integers in candidates():
        minima = [exact_min(m,integers) for m in (base,*changes)]
        print("integer minima",minima,flush=True)
        if minima[0]>0 and min(minima[1:])>=0 and all(i>=0 for i,(s,_) in zip(integers,keys) if s==1):
            cert=dict(model="paired-zero-roots",n=3*d,d=d,h=d+1,t=t,k=k,squares=[],minimum=minima[0],
                      directions=steps,slopes=minima[1:])
            for side,name in enumerate(("equalities","inequalities")):
                cert[name]=[[key,w] for (s,key),w in zip(keys,integers) if s==side and w]
            out.write_text(json.dumps(cert,separators=(",",":"))+"\n")
            return


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("d",type=int); p.add_argument("t",type=int)
    p.add_argument("--labels",type=int,choices=(3,4),default=4)
    p.add_argument("--step",nargs=2,type=int,action="append",required=True)
    p.add_argument("--seconds",type=int,default=180)
    p.add_argument("--seed",nargs="*",type=Path,default=[])
    p.add_argument("--out",required=True,type=Path)
    args=p.parse_args()
    run(args.d,args.t,args.labels,args.step,args.seconds,args.out,args.seed)
