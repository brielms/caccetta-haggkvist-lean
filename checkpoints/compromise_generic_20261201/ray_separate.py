"""Search for integer square factors that separate an entire cone of root parameters.

The primal variables are a base distribution and one nonnegative array for
each forward difference. Equalities, inequalities and moment matrices apply
to their joint linear combination. A normalized base mass is required.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack

from pair_moments import moments
from ray_flags import materialize


def search(d,h,directions,iterations,seconds,out,seeds,strict):
    parameters=[(d,h)]+[(d+a,h+b) for a,b in directions]
    assert d>=4 and h>=d and 2*d-1-h>=4 and all(0<a<=b<=2*a for a,b in directions)
    frames=[materialize(a,b) for a,b in parameters]
    n=frames[0][1]
    assert all(frame[1]==n for frame in frames)
    keys=sorted(set().union(*(frame[0] for frame in frames)),key=repr)
    mats=[vstack([frame.get(k,csr_matrix((1,n))) for k in keys]).tocsr() for frame,_ in frames]
    same=lambda blocks:hstack([blocks[0]]+[A-blocks[0] for A in blocks[1:]],format="csr")
    joint=same(mats)
    mass=np.ones(joint.shape[1])
    if not strict:
        mass[n:]=0
    eq=vstack([csr_matrix(mass),joint[[i for i,k in enumerate(keys) if k[0]=="eq"]]],format="csr")
    ub=joint[[i for i,k in enumerate(keys) if k[0]=="ub"]]
    parts=[moments(3*a,a,b,None) for a,b in parameters]
    gram={p:same([part[p] for part in parts]) for p in parts[0]}
    saved={}
    def install(p,w):
        key=(tuple(p),tuple(map(int,w)))
        if key in saved:
            return None
        a=np.array(w,dtype=np.int64)
        raw=-np.asarray(np.outer(a,a).ravel()@gram[tuple(p)]).ravel()
        norm=max(1,int(np.max(np.abs(raw))))
        saved[key]=norm
        return csr_matrix(raw/norm)
    initial=[]
    for f in seeds:
        data=json.loads(f.read_text())
        for p,w,_ in data.get("squares",data.get("cuts",[])):
            row=install(p,w)
            if row is not None:
                initial.append(row)
    ub=vstack([ub,*initial],format="csr")
    rhs=np.zeros(eq.shape[0]); rhs[0]=1
    for i in range(iterations):
        result=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                       method="highs-ipm",options={"time_limit":seconds})
        print(f"base=({d},{h}) directions={directions} strict={strict} round={i} cuts={len(saved)} status={result.status}",flush=True)
        if not result.success:
            break
        new=[]
        for p,M in gram.items():
            values,vecs=np.linalg.eigh((M@result.x).reshape(36,36))
            for j in np.flatnonzero(values< -1e-8)[:5]:
                v=vecs[:,j]
                w=np.rint(16*v/max(abs(v))).astype(np.int64)
                if w[np.argmax(abs(w))]<0:
                    w=-w
                row=install(p,w)
                if row is not None:
                    new.append(row)
        if not new:
            break
        ub=vstack([ub,*new],format="csr")
    out.write_text(json.dumps(dict(d=d,h=h,rho=None,directions=directions,status=int(result.status),
        cuts=[[p,w,norm] for (p,w),norm in saved.items()]),separators=(",",":"))+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d",type=int)
    parser.add_argument("h",type=int)
    parser.add_argument("--direction",nargs=2,action="append",type=int,required=True)
    parser.add_argument("--seeds",nargs="*",type=Path,default=[])
    parser.add_argument("--rounds",type=int,default=12)
    parser.add_argument("--seconds",type=int,default=120)
    parser.add_argument("--strict-slope",action="store_true")
    parser.add_argument("--out",type=Path,required=True)
    a=parser.parse_args()
    search(a.d,a.h,a.direction,a.rounds,a.seconds,a.out,a.seeds,a.strict_slope)
