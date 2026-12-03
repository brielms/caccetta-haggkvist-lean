"""Four-label inequalities from multiplying an anchored square by a nonnegative vertex budget."""
import argparse
import json
from collections import defaultdict
from itertools import permutations
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix, vstack
from pair_moments import export_dual, moments
from root_budget_flags import sample_types, system
from sdp_factors import separate


def localized(n, d, h, rho):
    z = n - 1 - d - h
    m = n - 2
    sizes = (d, z if rho is None else rho, 0 if rho is None else z-rho, h)
    entries = defaultdict(lambda: ([], [], []))
    count = 0
    for count, (colour, arcs) in enumerate(sample_types(4, sizes), start=1):
        column = defaultdict(lambda: defaultdict(int))
        for u in range(4):
            a = colour[u]
            other = [i for i in range(4) if i != u]
            mode = {i: ((arcs >> (4*u+i)) & 1) + 2*((arcs >> (4*i+u)) & 1) for i in other}
            typ = {i: 3*colour[i]+mode[i] for i in other}
            costs = {"in": {i: h-int(a == 0)-m*int(mode[i] == 2) for i in other}}
            if (a == 0 and d > z) or (a == 1 and rho is not None):
                costs["budget"] = {i: 3*z-4-m*(3*int(colour[i] != 3 and mode[i] == 2)
                    + 2*int(colour[i] == 0 and mode[i] == 1)) for i in other}
                costs["hit"] = {i: m*int(colour[i] == 0 and mode[i] == 1)-1 for i in other}
            for name, cost in costs.items():
                rows = column["local", a, name]
                for i,j,k in permutations(other):
                    x,y,w = typ[i],typ[j],typ[k]
                    c = cost[i]
                    rows[12*x+x] += c
                    rows[12*y+y] += (m-1)*c
                    rows[12*x+y] += (m-1)*c
                    rows[12*y+x] += (m-1)*c
                    rows[12*y+w] += (m-1)*(m-2)*c
        for key, vals in column.items():
            rr,cc,vv = entries[key]
            for i,val in vals.items():
                if val:
                    rr.append(i); cc.append(count-1); vv.append(val)
    return {key: coo_matrix((vv,(rr,cc)), shape=(144,count), dtype=np.int64).tocsr()
            for key,(rr,cc,vv) in entries.items()}


def run(n,d,h,rho,paid,seconds,out):
    eq,ub,rows=system(n,d,h,rho,4,True,paid)
    keep=[(key,i) for key,i in rows[1].items() if key[1] not in ("neutral_budget","row_ceiling")]
    ub=ub[[i for _,i in keep]]
    rows[1]={key:j for j,(key,_) in enumerate(keep)}
    rhs=np.zeros(eq.shape[0]); rhs[rows[0]["mass"]]=1
    mats=moments(n,d,h,rho)
    loc=localized(n,d,h,rho)
    # Scale each cone independently, preserving the original integer matrices for the LP.
    scales={k:max(1,max(abs(mat.data))) for k,mat in loc.items()}
    mats.update(loc)
    scaled={k:mat/scales[k] if k in scales else mat for k,mat in mats.items()}
    record,_,_,slack=separate(eq,ub,rhs,scaled,n-4,seconds,"CLARABEL")
    print(f"n={n} d={d} h={h} rho={rho} margin={slack}",flush=True)
    if slack is None or slack<=1e-10:
        return
    raw=[]; normed=[]
    for i,(key,w,_) in enumerate(record):
        mat=mats[tuple(key)]
        values=np.asarray(-np.outer(w,w).ravel()@mat).ravel()
        norm=max(1,int(max(abs(values))))
        row=coo_matrix(values.reshape(1,-1)).tocsr()
        raw.append(row); normed.append(row/norm)
        record[i]=[key,w,norm]
    params=dict(n=n,d=d,h=h,rho=rho,k=4,simple=True,underpaid=paid,localized=True)
    out.write_text(json.dumps(dict(params,cuts=record,slack=slack),separators=(",",":"))+"\n")
    export_dual(eq,vstack([ub,*normed],format="csr"),rows,ub.shape[0],record,raw,seconds,
                out.with_suffix(".dual.json"),params)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for v in ("n","d","h"):
        p.add_argument(v,type=int)
    p.add_argument("rho",type=lambda x:None if x=="pooled" else int(x))
    p.add_argument("--underpaid",action="store_true")
    p.add_argument("--seconds",type=int,default=180)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    run(a.n,a.d,a.h,a.rho,a.underpaid,a.seconds,a.out)
