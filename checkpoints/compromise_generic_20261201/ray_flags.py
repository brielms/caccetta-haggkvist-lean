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
from scipy.sparse import csr_matrix, hstack, vstack

from root_budget_flags import system


def rational_face(matrix, values):
    """Preserve the active slope equalities exactly while rounding free coordinates."""
    from flint import fmpz_mat
    support=np.flatnonzero(abs(values)>1e-8)
    face=np.flatnonzero(np.abs(matrix@values)<1e-7)
    block=matrix[face][:,support].tocsr()
    block=block[np.asarray(block.getnnz(axis=1)).ravel()>0]
    if not block.shape[0]:
        return
    raw=fmpz_mat(block.toarray().tolist())
    echelon,den,rank=raw.rref()
    basis=[]
    for i in range(rank):
        pivot=next(j for j in range(len(support)) if echelon[i,j])
        basis.append(pivot)
    free=sorted(set(range(len(support)))-set(basis))
    print(f"  exact face rows={block.shape[0]} support={len(support)} rank={rank} free={len(free)}",flush=True)
    for scale in (10**6,10**10,10**14):
        coords=[round(float(values[k])*scale) for k in support]
        extended=[0]*len(values)
        for j in free:
            extended[support[j]]=int(den)*coords[j]
        for i,pivot in enumerate(basis):
            extended[support[pivot]]=-sum(int(echelon[i,j])*coords[j] for j in free)
        yield extended


def materialize(d,h,cuts=(),rho=None):
    eq,ub,labels = system(3*d,d,h,rho,4,True,False)
    records = {}
    for key,i in labels[0].items():
        if key != "mass":
            records["eq",key] = eq.getrow(i)
    for key,i in labels[1].items():
        records["ub",key] = ub.getrow(i)
    if cuts:
        from pair_moments import moments
        moments_by_pair=moments(3*d,d,h,rho)
        for p,w in cuts:
            v=np.array(w,dtype=np.int64)
            coefficient=-np.asarray(np.outer(v,v).ravel()@moments_by_pair[tuple(p)]).ravel()
            records["square",(p,w)]=csr_matrix(coefficient)
    return records,eq.shape[1]


def run(d,h,dd,dh,seconds,output,method,certificates=(),strict=False,also=None,normalized=False,nonreturners=None):
    if not (d>=4 and h>=4 and 3*d-1-d-h>=4 and 0<=dh<=2*dd and h>=d and dh>=dd):
        raise ValueError("The ray must preserve all four-sample capacities and the maximum-root range")
    def marked(degree,parents):
        return None if nonreturners is None else 2*degree-1-parents-nonreturners
    if nonreturners is not None and (nonreturners<0 or marked(d,h)<4):
        raise ValueError("Split rays require a fixed nonnegative nonreturning class and at least four returns")
    cuts=set()
    for path in certificates:
        record=json.loads(path.read_text())
        if (record["rho"] is None)!=(nonreturners is None):
            raise ValueError("The anchor colours must use the same pooled or split convention")
        cuts.update((tuple(p),tuple(w)) for p,w,_ in record.get("squares",record.get("cuts",[])))
    first,n = materialize(d,h,cuts,marked(d,h))
    directions=[(dd,dh)]+([tuple(also)] if also else [])
    later=[]
    for dx,hx in directions:
        assert dx>0 and dx<=hx<=2*dx
        future,m=materialize(d+dx,h+hx,cuts,marked(d+dx,h+hx))
        assert n==m
        later.append(future)
    keys = sorted(set(first).union(*later),key=repr)
    # A zero row may be absent from the sparse data for just one endpoint.
    zero = next(iter(first.values()))*0
    M = vstack([first.get(k,zero) for k in keys]).T.tocsr()
    D = vstack([vstack([future.get(k,zero) for k in keys]).T.tocsr()-M for future in later],format="csr")
    signed = [i for i,k in enumerate(keys) if k[0]=="eq"]
    constraints = vstack((M,D),format="csr")
    split = hstack((constraints,-constraints[:,signed]),format="csr")
    rhs = np.concatenate((-np.ones(n),-np.ones(D.shape[0]) if strict else np.zeros(D.shape[0])))
    if normalized:
        norms=np.maximum(1,abs(constraints).max(axis=0).toarray().ravel())
        scaled=constraints.multiply(1/norms)
        mat=hstack([-scaled,csr_matrix((-rhs).reshape(-1,1))],format="csr")
        c=np.zeros(mat.shape[1]); c[-1]=-1
        bounds=[(-1,1) if k[0]=="eq" else (0,1) for k in keys]+[(0,None)]
        result=linprog(c,A_ub=mat,b_ub=np.zeros(mat.shape[0]),bounds=bounds,method=method,
                       options={"time_limit":seconds,"primal_feasibility_tolerance":1e-9,
                                "dual_feasibility_tolerance":1e-9})
    else:
        result = linprog(np.ones(split.shape[1]),A_ub=-split,b_ub=rhs,
                         method=method,options={"time_limit":seconds})
    print(f"base=({d},{h}) steps={directions} flags={len(keys)} types={n} method={method} "
          f"status={result.status} {result.message}",flush=True)
    if not result.success:
        return
    if normalized:
        margin=result.x[-1]
        print(f"  margin={margin}",flush=True)
        if margin<=1e-10:
            return
        values=result.x[:-1]/(norms*margin)
    else:
        values = result.x[:len(keys)].copy()
        values[signed] -= result.x[len(keys):]
    def candidates():
        for scale in (10**4,10**6,10**8):
            yield [round(float(x)*scale) for x in values]
        yield from rational_face(D,values)
    for weights in candidates():
        def exact(mat):
            return [sum(int(mat.data[j])*weights[mat.indices[j]]
                        for j in range(mat.indptr[i],mat.indptr[i+1])) for i in range(mat.shape[0])]
        base_min,slope_min = min(exact(M)),min(exact(D))
        nonnegative=all(w>=0 for k,w in zip(keys,weights) if k[0]!="eq")
        print(f"  exact_base={base_min} exact_slope={slope_min} valid_signs={nonnegative}",flush=True)
        if base_min>0 and slope_min>=0 and nonnegative:
            output.write_text(json.dumps(dict(d=d,h=h,dd=dd,dh=dh,directions=directions,base_min=base_min,slope_min=slope_min,
                **({"nonreturners":nonreturners} if nonreturners is not None else {}),
                weights=[[k,w] for k,w in zip(keys,weights) if w]),separators=(",",":"))+"\n")
            break


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("d","h","dd","dh"):
        p.add_argument(name,type=int)
    p.add_argument("--seconds",type=int,default=90)
    p.add_argument("--method",choices=("highs-ipm","highs-ds"),default="highs-ipm")
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--squares",type=Path,nargs="*",default=[])
    p.add_argument("--strict-slope",action="store_true")
    p.add_argument("--normalized",action="store_true")
    p.add_argument("--nonreturners",type=int,help="Split the neutrals and fix the size of the nonreturning class along the ray")
    p.add_argument("--also",nargs=2,type=int)
    args=p.parse_args()
    run(args.d,args.h,args.dd,args.dh,args.seconds,args.output,args.method,args.squares,args.strict_slope,
        args.also,args.normalized,args.nonreturners)
