"""Separate fractional pair-extension totals by products of consecutive integers."""
import argparse
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix, vstack
from pair_moments import moments, export_dual
from root_budget_flags import system
from sdp_factors import separate


def directions(cov,alive):
    size=len(alive)
    eye=np.eye(size,dtype=int)
    vectors=list(eye)
    for i,j in combinations(range(size),2):
        vectors.extend([eye[i]+eye[j],eye[i]-eye[j]])
    for i in range(4):
        vectors.append((alive//9==i).astype(int))
    for i in range(3):
        vectors.append((alive//3%3==i).astype(int))
        vectors.append((alive%3==i).astype(int))
    _,basis=np.linalg.eigh(cov)
    for column in basis.T:
        for scale in (1,2,3,4,6):
            vectors.append(np.rint(column/max(abs(column))*scale).astype(int))
    return np.unique(vectors,axis=0)


def gap_cuts(m,mats,sample,seen):
    cuts=[]
    for pair,mat in mats.items():
        gram=(mat@sample).reshape(36,36)
        total=gram.sum()
        if total<1e-8:
            continue
        alive=np.flatnonzero(mat.getnnz(axis=1).reshape(36,36).sum(axis=1))
        gram=gram[np.ix_(alive,alive)]/total
        mu=m*gram.sum(axis=1)
        cov=m*m*gram-np.outer(mu,mu)
        options=directions(cov,alive)
        mean=options@mu
        threshold=np.floor(mean).astype(int)
        frac=mean-threshold
        err=np.einsum("ij,ij->i",options@cov,options)-frac*(1-frac)
        chosen=0
        for i in np.argsort(err):
            if chosen==6 or err[i]>-1e-5:
                break
            w=np.zeros(36,dtype=np.int64); w[alive]=options[i]
            k=int(threshold[i])
            key=pair,tuple(map(int,w)),k
            if key in seen:
                continue
            v=m*w-k
            values=np.asarray(-np.outer(v,v-1).ravel()@mat).ravel()
            # Each anchored population has exactly m extension labels.
            # ordered_product and consecutive_product verify this row.
            if values@sample<=1e-7:
                continue
            seen.add(key)
            scale=max(1,int(max(abs(values))))
            cuts.append(([["integer",*pair,k],list(map(int,w)),scale],csr_matrix(values)))
            chosen+=1
    return cuts


def run(n,d,h,rho,rounds,seconds,paid,out):
    eq,ub,rows=system(n,d,h,rho,4,True,paid)
    keep=[(k,i) for k,i in rows[1].items() if k[1] not in ("neutral_budget","row_ceiling")]
    ub=ub[[i for _,i in keep]]; rows[1]={k:j for j,(k,_) in enumerate(keep)}
    rhs=np.zeros(eq.shape[0]); rhs[rows[0]["mass"]]=1
    mats=moments(n,d,h,rho)
    extra=[]; seen=set()
    for it in range(rounds+1):
        normed=[r/rec[2] for rec,r in extra]
        current=vstack([ub,*normed],format="csr")
        state={}
        squares,raw,square_norm,slack=separate(eq,current,rhs,mats,n-4,seconds,"CLARABEL",state)
        if slack is None or state.get("sample") is None:
            break
        print(f"round={it} integer_cuts={len(extra)} margin={slack}",flush=True)
        if slack>1e-9:
            export_dual(eq,vstack([current,*square_norm],format="csr"),rows,ub.shape[0],
                [rec for rec,_ in extra]+squares,[r for _,r in extra]+raw,seconds,out,
                dict(n=n,d=d,h=h,rho=rho,k=4,simple=True,underpaid=paid,integer_cuts=True))
            if out.is_file():break
        new=gap_cuts(n-3,mats,state["sample"],seen)
        print(f"new={len(new)}",flush=True)
        if not new:break
        extra.extend(new)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("n","d","h"):
        p.add_argument(name,type=int)
    p.add_argument("rho",type=lambda x:None if x=="pooled" else int(x))
    p.add_argument("--rounds",type=int,default=6)
    p.add_argument("--seconds",type=int,default=150)
    p.add_argument("--underpaid",action="store_true")
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args(); run(a.n,a.d,a.h,a.rho,a.rounds,a.seconds,a.underpaid,a.out)
