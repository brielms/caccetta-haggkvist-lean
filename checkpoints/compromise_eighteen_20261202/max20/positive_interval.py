"""Fit shared affine or Gram weights for every return count in a given interval.

At a fixed four-vertex orientation the score is affine in the return count.
Keep only the lowest and highest feasible count for that palette.
"""
import argparse
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,csr_matrix,hstack
from direct_moments import export
from pair_moments import moments
from root_budget_flags import certificate,sample_types,system
from sdp_factors import separate


def align(mat, names, combined):
    inverse=[None]*len(names)
    for key,row in names.items():
        inverse[row]=key
    ix=np.array([combined[key] for key in inverse])
    old=mat.tocoo()
    return coo_matrix((old.data,(ix[old.row],old.col)),shape=(len(combined),mat.shape[1])).tocsr()


def run(low,high,out):
    pieces=[]
    labels=[{},{}]
    for rho in range(low,high+1):
        sizes=[18,rho,15-rho,20]
        kept=[j for j,(raw,g) in enumerate(sample_types(4,sizes))
              if rho in {max(low,raw.count(1)),min(high,15-raw.count(2))}]
        if not kept:
            continue
        eq,ub,keys=system(54,18,20,rho,4,False,False)
        for i,names in enumerate(keys):
            for key in names:
                labels[i].setdefault(key,len(labels[i]))
        gs={p:m[:,kept] for p,m in moments(54,18,20,rho).items()}
        pieces.append((eq[:,kept],ub[:,kept],keys,gs))
    eq=hstack([align(a,l[0],labels[0]) for a,b,l,g in pieces],format="csr")
    ub=hstack([align(b,l[1],labels[1]) for a,b,l,g in pieces],format="csr")
    grams={p:hstack([g.get(p,csr_matrix((36**2,a.shape[1]),dtype=np.int64))
                     for a,b,l,g in pieces],format="csr")
           for p in set().union(*(set(g) for a,b,l,g in pieces))}
    rhs=np.zeros(eq.shape[0]);rhs[labels[0]["mass"]]=1
    params=dict(n=54,d=18,h=20,rho=low,k=4,simple=False,interval=[low,high],squares=[])
    print("interval",low,high,"shapes",eq.shape,ub.shape,flush=True)
    fit=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                method="highs-ipm",options={"time_limit":90})
    print("LP",fit.status,flush=True)
    if fit.status==2:
        certificate(eq,ub,labels,180,out,params)
    if not out.exists():
        record=lambda y,z,p,m:export(eq,ub,labels,grams,y,z,p,m,out,params)
        separate(eq,ub,rhs,grams,50,240,"CLARABEL",grids=(),direct=record)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("low",type=int);p.add_argument("high",type=int);p.add_argument("out",type=Path)
    a=p.parse_args()
    run(a.low,a.high,a.out)
