"""Fit the Lean tagged score on palettes possible under the zero-maximum packing bound."""
import argparse
from pathlib import Path
import numpy as np
from scipy.sparse import vstack
from scipy.optimize import linprog
from direct_moments import export
from rich_profiles import profile
from sdp_factors import separate
from root_budget_flags import certificate


def run(limit, path, plain):
    eq,ub,rhs,grams,rows,counts,samples=profile(54,18,20,False,True,no_reach=True,plain_tags=plain)
    live=np.array([1 not in raw and 5 not in raw and raw.count(3)<=1 for raw,g in samples])
    if limit!="free":
        base=counts["mass"]
        delta=counts["rich"]-2*base
        cap=delta if limit=="both" else (delta if limit=="two" else delta+base)
        mat=cap.tocsr()
        mat.eliminate_zeros()
        flags={i:k[0] for k,i in rows[0].items() if isinstance(k,tuple) and k[1]=="out"}
        active=np.flatnonzero(mat.getnnz(axis=1))
        target=1 if limit=="both" else 0
        constraint=ub if target==1 else eq
        for offset,ix in enumerate(active):
            rows[target][flags[ix],"rich_window"]=constraint.shape[0]+offset
        if target==1:
            ub=vstack([ub,mat[active]],format="csr")
        else:
            eq=vstack([eq,mat[active]],format="csr")
            rhs=np.r_[rhs,np.zeros(len(active))]
    eq=eq[:,live]
    ub=ub[:,live]
    blocks={}
    for p,m in grams.items():
        v=m[:,live]
        v.eliminate_zeros()
        if v.nnz:
            blocks[p]=v
    pars=dict(n=54,d=18,h=20,rho=0,k=4,simple=False,charge=False,colored=True,tiers=False,
              reverse=False,rich_interval=None,plain_tags=plain,window=limit,squares=[])
    print("shape",eq.shape,ub.shape,"cones",len(blocks),flush=True)
    fit=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                method="highs-ipm",options={"time_limit":60})
    print("LP",fit.status,flush=True)
    if fit.status==2:
        certificate(eq,ub,rows,150,path,pars)
    if not path.exists():
        record=lambda y,z,p,m:export(eq,ub,rows,blocks,y,z,p,m,path,pars)
        separate(eq,ub,rhs,blocks,50,200,"CLARABEL",grids=(),direct=record)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit",choices=("free","both","one","two"))
    parser.add_argument("out",type=Path)
    parser.add_argument("--plain",action="store_true")
    a=parser.parse_args()
    run(a.limit,a.out,a.plain)
