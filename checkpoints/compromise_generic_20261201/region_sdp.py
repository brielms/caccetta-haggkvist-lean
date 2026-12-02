"""Find common pooled square factors at several parameter points and along forward rays."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix,hstack,vstack

from pair_moments import moments,export_dual
from ray_flags import materialize
from sdp_factors import separate


def run(d,h,points,directions,strict,seconds,solver,out,grids=(8,32,128)):
    points=[(d,h),*map(tuple,points)]
    parameters=points+[(d+a,h+b) for a,b in directions]
    assert all(a>=4 and b>=a and 2*a-1-b>=4 for a,b in parameters)
    mats=[materialize(a,b) for a,b in parameters]
    n=mats[0][1]
    assert all(m==n for _,m in mats)
    keys=sorted(set().union(*(r for r,_ in mats)),key=repr)
    along=lambda blocks:hstack([*blocks[:len(points)],*[b-blocks[0] for b in blocks[len(points):]]],format="csr")
    full=along([vstack([r.get(k,csr_matrix((1,n))) for k in keys]).tocsr() for r,_ in mats])
    eqkeys=[(k[1],i) for i,k in enumerate(keys) if k[0]=="eq"]
    ubkeys=[(k[1],i) for i,k in enumerate(keys) if k[0]=="ub"]
    rows=[{"mass":0,**{k:j+1 for j,(k,_) in enumerate(eqkeys)}},{k:j for j,(k,_) in enumerate(ubkeys)}]
    mass=np.ones(full.shape[1])
    if not strict:
        mass[n*len(points):]=0
    eq=vstack([csr_matrix(mass),full[[i for _,i in eqkeys]]],format="csr")
    ub=full[[i for _,i in ubkeys]]
    parts=[moments(3*a,a,b,None) for a,b in parameters]
    gram={p:along([m[p] for m in parts]) for p in parts[0]}
    rhs=np.zeros(eq.shape[0]); rhs[0]=1
    print(f"points={points} forward={directions} strict={strict} columns={eq.shape[1]}",flush=True)
    record,raw,normed,slack=separate(eq,ub,rhs,gram,3*d-4,seconds,solver,grids=grids)
    params=dict(n=3*d,d=d,h=h,rho=None,k=4,simple=True,points=points,directions=directions)
    out.write_text(json.dumps(dict(params,cuts=record,slack=slack),separators=(",",":"))+"\n")
    if slack is not None and slack>1e-9 and (strict or not directions):
        export_dual(eq,vstack([ub,*normed],format="csr"),rows,ub.shape[0],record,raw,seconds,
                    out.with_suffix(".dual.json"),params)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("d",type=int); p.add_argument("h",type=int)
    p.add_argument("--point",nargs=2,type=int,action="append",default=[])
    p.add_argument("--direction",nargs=2,type=int,action="append",default=[])
    p.add_argument("--strict-slope",action="store_true")
    p.add_argument("--solver",choices=("CLARABEL","SCS"),default="CLARABEL")
    p.add_argument("--seconds",type=int,default=180)
    p.add_argument("--grids",type=int,nargs="+",default=[8,32,128])
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args(); run(a.d,a.h,a.point,a.direction,a.strict_slope,a.seconds,a.solver,a.out,a.grids)
