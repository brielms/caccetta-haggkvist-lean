"""Try a single integer flag table along an infinite linear family of graph parameters.

For fixed sampling support, the local coefficients in the simple pooled model are
affine in n, d and h. Check every base coefficient for positivity and every forward
difference for nonnegativity. Feasibility of this dual is sufficient for the entire ray.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack, vstack

from root_budget_flags import system


def materialize(d,h):
    eq,ub,labels = system(3*d,d,h,None,4,True,False)
    records = {}
    for key,i in labels[0].items():
        if key != "mass":
            records["eq",key] = eq.getrow(i)
    for key,i in labels[1].items():
        records["ub",key] = ub.getrow(i)
    return records,eq.shape[1]


def run(d,h,dd,dh,seconds,output,method):
    if not (d>=4 and h>=4 and 3*d-1-d-h>=4 and 0<=dh<=2*dd and h>=d and dh>=dd):
        raise ValueError("The ray must preserve all four-sample capacities and the maximum-root range")
    first,n = materialize(d,h)
    next_,m = materialize(d+dd,h+dh)
    assert n == m
    keys = sorted(set(first)|set(next_),key=repr)
    # A zero row may be absent from the sparse data for just one endpoint.
    zero = next(iter(first.values()))*0
    M = vstack([first.get(k,zero) for k in keys]).T.tocsr()
    D = vstack([next_.get(k,zero) for k in keys]).T.tocsr()-M
    signed = [i for i,k in enumerate(keys) if k[0]=="eq"]
    constraints = vstack((M,D),format="csr")
    split = hstack((constraints,-constraints[:,signed]),format="csr")
    rhs = np.concatenate((-np.ones(n),np.zeros(n)))
    result = linprog(np.ones(split.shape[1]),A_ub=-split,b_ub=rhs,
                     method=method,options={"time_limit":seconds})
    print(f"base=({d},{h}) step=({dd},{dh}) flags={len(keys)} types={n} method={method} "
          f"status={result.status} {result.message}",flush=True)
    if not result.success:
        return
    values = result.x[:len(keys)].copy()
    values[signed] -= result.x[len(keys):]
    for scale in (10**4,10**6,10**8):
        weights = [round(float(x)*scale) for x in values]
        def exact(mat):
            return [sum(int(mat.data[j])*weights[mat.indices[j]]
                        for j in range(mat.indptr[i],mat.indptr[i+1])) for i in range(mat.shape[0])]
        base_min,slope_min = min(exact(M)),min(exact(D))
        print(f"  scale={scale} exact_base={base_min} exact_slope={slope_min}",flush=True)
        if base_min>0 and slope_min>=0:
            assert all(w>=0 for k,w in zip(keys,weights) if k[0]=="ub")
            output.write_text(json.dumps(dict(d=d,h=h,dd=dd,dh=dh,base_min=base_min,slope_min=slope_min,
                weights=[[k,w] for k,w in zip(keys,weights) if w]),separators=(",",":"))+"\n")
            break


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("d","h","dd","dh"):
        p.add_argument(name,type=int)
    p.add_argument("--seconds",type=int,default=90)
    p.add_argument("--method",choices=("highs-ipm","highs-ds"),default="highs-ipm")
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    run(args.d,args.h,args.dd,args.dh,args.seconds,args.output,args.method)
