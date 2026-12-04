"""Find square factors with a semidefinite solver, then recheck an integer LP dual."""
import argparse
import json
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.sparse import csr_matrix,vstack

from pair_moments import export_dual,moments
from root_budget_flags import system


def separate(eq,ub,rhs,mat,count_scale,seconds,solver,state=None,grids=(8,32,128),direct=None):
    sample=cp.Variable(eq.shape[1],nonneg=True)
    slack=cp.Variable(nonneg=True)
    er=np.maximum(1,abs(eq).max(axis=1).toarray().ravel())
    ur=np.maximum(1,abs(ub).max(axis=1).toarray().ravel())
    constraints=[eq.multiply((1/er)[:,None])@sample==rhs/er,
                 ub.multiply((1/ur)[:,None])@sample<=slack]
    psd={}
    for pair,M in mat.items():
        side=int(np.sqrt(M.shape[0]))
        assert side*side==M.shape[0]
        alive=np.flatnonzero(np.any(M.getnnz(axis=1).reshape(side,side)>0,axis=1))
        indices=(side*alive[:,None]+alive[None,:]).ravel()
        block=cp.reshape(M[indices]@sample,(len(alive),len(alive)),order="C")/count_scale
        cone=(block+slack*np.eye(len(alive)) >> 0)
        psd[pair]=side,alive,cone
        constraints.append(cone)
    problem=cp.Problem(cp.Minimize(slack),constraints)
    if solver=="SCS":
        problem.solve(solver=solver,eps=1e-6,time_limit_secs=seconds,max_iters=14000)
    else:
        problem.solve(solver=solver,max_iter=90,time_limit=seconds,max_threads=1)
    print(f"solver={solver} status={problem.status} slack={slack.value}",flush=True)
    if state is not None:
        state["sample"]=sample.value
    if direct and slack.value is not None and slack.value>1e-10:
        if direct(constraints[0].dual_value/er,constraints[1].dual_value/ur,psd,count_scale):
            return [],[],[],slack.value
    record=[]
    raw=[]
    normed=[]
    seen=set()
    for pair,(side,alive,cone) in psd.items():
        if cone.dual_value is None:
            continue
        eig,Q=np.linalg.eigh(cone.dual_value)
        for j in np.flatnonzero(eig>max(1e-8,float(eig[-1])*1e-4)):
            unit=Q[:,j]
            for grid in grids:
                w=np.zeros(side,dtype=np.int64)
                w[alive]=np.rint(grid*unit/max(abs(unit))).astype(np.int64)
                key=(pair,tuple(map(int,w)))
                if key in seen:
                    continue
                seen.add(key)
                values=-np.asarray(np.outer(w,w).ravel()@mat[pair]).ravel()
                scale=max(1,int(max(abs(values))))
                record.append([list(pair),list(map(int,w)),scale])
                row=csr_matrix(values)
                raw.append(row)
                normed.append(row/scale)
    print(f"integer square factors={len(record)}",flush=True)
    return record,raw,normed,slack.value


def run(n,d,h,rho,seconds,solver,paid,out,witness=False,growth=False,second=False,pivot=None,deletion=False,
        no_rich_return=False,direct=False,common_heads=False,saturated_zero=False,completion=False,max_returns=None,max_reach=False):
    eq,ub,rows=system(n,d,h,rho,4,not witness,paid,second,growth,pivot,deletion,no_rich_return,common_heads,saturated_zero,completion,max_returns,max_reach)
    keep=[(key,i) for key,i in rows[1].items() if second or key[1] not in ("neutral_budget","row_ceiling")]
    ub=ub[[i for _,i in keep]]
    rows[1]={key:j for j,(key,_) in enumerate(keep)}
    rhs=np.zeros(eq.shape[0]); rhs[rows[0]["mass"]]=1
    print(f"n={n} d={d} h={h} rho={rho}",flush=True)
    mat=moments(n,d,h,rho,pivot)
    params=dict(n=n,d=d,h=h,rho=rho,k=4,simple=not witness,underpaid=paid,edge_growth=growth,
                second_group=second,pivot=pivot,deletion=deletion,no_rich_return=no_rich_return,common_heads=common_heads,saturated_zero=saturated_zero,completion=completion,max_returns=max_returns,max_reach=max_reach)
    emit=None
    if direct:
        from direct_moments import export
        emit=lambda y,z,psd,count: export(eq,ub,rows,mat,y,z,psd,count,out.with_suffix(".dual.json"),params)
    record,raw,normed,slack=separate(eq,ub,rhs,mat,n-4,seconds,solver,direct=emit)
    out.write_text(json.dumps(dict(n=n,d=d,h=h,rho=rho,solver=solver,slack=slack,
                                   cuts=record),separators=(",",":"))+"\n")
    if record and slack is not None and slack>1e-9:
        export_dual(eq,vstack([ub,*normed],format="csr"),rows,ub.shape[0],record,raw,seconds,
                    out.with_suffix(".dual.json"),dict(n=n,d=d,h=h,rho=rho,k=4,simple=not witness,
                    underpaid=paid,edge_growth=growth,second_group=second,pivot=pivot,deletion=deletion,
                    no_rich_return=no_rich_return,common_heads=common_heads,saturated_zero=saturated_zero,completion=completion,max_returns=max_returns,max_reach=max_reach))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int); p.add_argument("d",type=int); p.add_argument("h",type=int)
    p.add_argument("rho",type=lambda x:None if x=="pooled" else int(x))
    p.add_argument("--seconds",type=int,default=180)
    p.add_argument("--solver",choices=("CLARABEL","SCS"),default="CLARABEL")
    p.add_argument("--underpaid",action="store_true")
    p.add_argument("--witness",action="store_true",help="Use a witnessed row hit in each rooted triple")
    p.add_argument("--growth",action="store_true",help="Apply the confined edge bound at witnessed arcs")
    p.add_argument("--pivot",choices=("low-row","high-row","low-neutral","shared-row"))
    p.add_argument("--deletion",action="store_true",help="Require every triple to overload a surviving row")
    p.add_argument("--no-rich-return",action="store_true",help="Assume every vertex above degree d has zero returning neutrals")
    p.add_argument("--direct",action="store_true",help="Recheck the rounded full semidefinite dual before fitting a second linear dual")
    p.add_argument("--max-reach",action="store_true",help="Require two-step paths forced by safe replacements at a root attaining the return ceiling")
    p.add_argument("--max-returns",type=int,help="Use a previously established return-count ceiling at every maximum")
    p.add_argument("--common-heads",action="store_true",help="Pack every witnessed pair or triple of sources and its common heads")
    p.add_argument("--saturated-zero",action="store_true",help="Use safe one-arc replacements at a universally zero-return maximum")
    p.add_argument("--completion",action="store_true",help="Simultaneously add every safe parent and preserve a witnessed return")
    p.add_argument("--second-group",action="store_true",help="Use nonreturner budgets in split populations")
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args(); run(a.n,a.d,a.h,a.rho,a.seconds,a.solver,a.underpaid,a.out,
                          a.witness,a.growth,a.second_group,a.pivot,a.deletion,a.no_rich_return,a.direct,a.common_heads,a.saturated_zero,a.completion,a.max_returns,a.max_reach)
