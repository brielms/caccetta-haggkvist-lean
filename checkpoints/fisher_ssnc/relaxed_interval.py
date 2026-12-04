"""Rational interval certificates for deletion from sink-pruned relaxed homotopy hosts."""
import gzip
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from discover import vector
from relaxed_deletion import exact_cone, integers, matrix


def witness(g, strict):
    """Find nonnegative integer p with p^T g >= 0 (or >= 1 in every entry)."""
    n,m=g.shape
    b=1 if strict else 0
    res=linprog(np.ones(n),A_ub=-g.T,b_ub=[-b]*m,
                A_eq=None if strict else [np.ones(n)],b_eq=None if strict else [1],method="highs-ds")
    if not res.success:
        return None
    p=vector(res.x)
    if sum(p)<=0 or min(p)<0 or min(p@g)<b:
        p=integers(exact_cone(np.vstack((g.T,np.ones(n,dtype=int))),[b]*m+[1]))
    assert sum(p)>0 and min(p)>=0 and min(p@g)>=b
    return p.tolist()


def affine_proper(g0,g1):
    """Bernstein coefficients of an affine density against the affine gain matrix."""
    n=len(g0)
    zero=np.zeros_like(g0)
    unit=np.ones((n,1),dtype=int)
    empty=np.zeros_like(unit)
    test=np.block([[g0,zero,g1,unit,empty],[zero,g1,g0,empty,unit]])
    low=[0]*(3*n)+[1,1]
    for v in range(n):
        ids=[i for i in range(2*n) if i % n!=v]
        sub=test[ids,:]
        lp=linprog(np.ones(len(ids)),A_ub=-sub.T,b_ub=-np.array(low),method="highs-ds")
        if not lp.success:continue
        vec=vector(lp.x)
        if min(vec)<0 or min(vec@sub-np.array(low))<0:
            vec=integers(exact_cone(sub.T,low))
        assert min(vec)>=0 and min(vec@sub-np.array(low))>=0
        x=[0]*(2*n)
        for i,value in zip(ids,vec):x[i]=int(value)
        return {"ends":[x[:n],x[n:]]}
    return None


@lru_cache(None)
def interval(rows,full,lo=F(0),hi=F(1),depth=0):
    n=len(rows)
    a=np.array([[(r>>j)&1 for j in range(n)] for r in rows],dtype=int)
    games=[matrix(a,t) for t in (lo,hi)]
    if full:
        ws=[]
        for v in range(n):
            restricted=np.vstack([np.delete(g,v,axis=0) for g in games])
            w=witness(-restricted.T,True)
            if w is None:break
            ws.append(w)
        if len(ws)==n:return [[str(lo),str(hi),ws]]
    else:
        both=np.column_stack(games)
        p=witness(both,False)
        if p is not None and min(p)==0:return [[str(lo),str(hi),p]]
        for v in range(n):
            p=witness(np.delete(both,v,axis=0),False)
            if p is not None:
                p.insert(v,0)
                return [[str(lo),str(hi),p]]
        affine=affine_proper(games[0]*hi.denominator,games[1]*lo.denominator)
        if affine is not None:return [[str(lo),str(hi),affine]]
    if depth>=6:return []
    mid=(lo+hi)/2
    left=interval(rows,full,lo,mid,depth+1)
    if not left:return []
    right=interval(rows,full,mid,hi,depth+1)
    return left+right if right else []


def run():
    counts=Counter()
    with gzip.open("relaxed_deletion_cases.jsonl.gz","rt") as src, gzip.GzipFile(
            "relaxed_interval_cases.jsonl.gz","wb",mtime=0) as out:
        for line in src:
            rows,group,tests=json.loads(line)
            method,cert=tests["0"]
            ids=cert["core"]
            if method=="sink":
                counts["sink"]+=1
                continue
            core=tuple(sum(((rows[i]>>j)&1)<<k for k,j in enumerate(ids)) for i in ids)
            full=method=="full_support_required"
            assert all((tag=="full_support_required")==full for tag,_ in tests.values())
            pieces=interval(core,full)
            key=("full_support" if full else "proper_support") if pieces else "unresolved"
            counts[key]+=1
            if any(isinstance(p[2],dict) for p in pieces):counts["affine_proper"]+=1
            if len(pieces)>1:counts[key+"_partitioned"]+=1
            out.write((json.dumps([rows,group,ids,key,pieces],separators=(",",":"))+"\n").encode())
    print(counts,flush=True)
    Path("relaxed_interval_summary.json").write_text(json.dumps(counts,indent=2)+"\n")


if __name__=="__main__":
    run()
