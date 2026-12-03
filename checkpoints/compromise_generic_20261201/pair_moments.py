"""Separate fractional four-label profiles by exact finite-population square inequalities.

At each ordered pair of roots, classify every other vertex by its colour and two
orientations to the roots. For any integer weights on these classes the square of
their total is nonnegative. Its diagonal and distinct-label terms fit in four labels.
"""
import argparse
import json
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack

from root_budget_flags import pivot_samples, split_forced_columns, system


def moments(n,d,h,rho,pivot=None,forced_columns=None):
    z = n-1-d-h
    sizes = [d,z if rho is None else rho,0 if rho is None else z-rho,h]
    groups = list(range(4))
    if pivot:
        special = 0 if pivot in ("low-row","high-row","shared-row","only-shared-row","incoming-row","miss-neutral") else (1 if rho is None else 2)
        assert sizes[special] > 0
        sizes[special] -= 1
        sizes.append(1)
        groups.append(special)
    split_forced_columns(sizes, groups, pivot, rho, forced_columns)
    side = 9*len(sizes)
    data = defaultdict(lambda: ([],[],[]))
    count = 0
    for col,arcs in pivot_samples(4,sizes,groups,pivot):
        def mode(i,j):
            return ((arcs>>(4*i+j))&1)+2*((arcs>>(4*j+i))&1)
        for u in range(4):
            for v in range(4):
                if u==v:
                    continue
                pair = (col[u],col[v],mode(u,v))
                if pair > (col[v],col[u],mode(v,u)):
                    continue
                x,y = (9*col[i]+3*mode(u,i)+mode(v,i) for i in range(4) if i not in (u,v))
                rows,cols,vals = data[pair]
                rows.extend((side*x+x,side*y+y,side*x+y,side*y+x))
                cols.extend((count,)*4)
                vals.extend((1,1,n-4,n-4))
        count += 1
    return {p:coo_matrix((v,(r,c)),shape=(side*side,count),dtype=np.int64).tocsr()
            for p,(r,c,v) in data.items()}


def export_dual(eq,ub,rows,base,record,raw_cuts,seconds,path,parameters):
    terms = [(key,i) for key,i in rows[0].items() if key!="mass"]
    equalities = eq[[i for _,i in terms]]
    matrix = hstack([equalities.T,-equalities.T,ub.T],format="csr")
    options={"time_limit":seconds}
    method="highs-ipm" if eq.shape[1]>3000 else "highs-ds"
    dual = linprog(np.ones(matrix.shape[1]),A_ub=-matrix,b_ub=-np.ones(matrix.shape[0]),
                   bounds=(0,None),method=method,options=options)
    if dual.success:
        m=len(terms)
        signed=dual.x[:m]-dual.x[m:2*m]
        multipliers=dual.x[2*m:]
    else:
        # Relax every inequality by the same artificial slack. With unit mass
        # the positive optimum itself is a separating margin. Dual marginals
        # avoid a second ill-conditioned unbounded feasibility formulation.
        print(f"direct dual status={dual.status} {dual.message}",flush=True)
        rhs=np.zeros(eq.shape[0])
        rhs[rows[0]["mass"]]=1
        objective=np.zeros(eq.shape[1]+1)
        objective[-1]=1
        phase=linprog(objective,A_eq=hstack([eq,csr_matrix((eq.shape[0],1))]),b_eq=rhs,
            A_ub=hstack([ub,-np.ones((ub.shape[0],1))]),b_ub=np.zeros(ub.shape[0]),
            method=method,options=dict(options,primal_feasibility_tolerance=1e-9,
                                            dual_feasibility_tolerance=1e-9))
        print(f"phase status={phase.status} margin={phase.fun}",flush=True)
        if not phase.success or phase.fun<=0:
            return
        signed=np.array([-phase.eqlin.marginals[i] for _,i in terms])/phase.fun
        multipliers=-phase.ineqlin.marginals/phase.fun
    exact_rows=vstack([ub[:base].astype(np.int64),*raw_cuts],format="csr")
    for scale in (10**10,10**13,10**16,10**19):
        yi=[round(float(x)*scale) for x in signed]
        zi=[max(0,round(float(x)*scale/(1 if i<base else record[i-base][2])))
            for i,x in enumerate(multipliers)]
        score=[0]*eq.shape[1]
        for mat,weights in ((equalities,yi),(exact_rows,zi)):
            for i,w in enumerate(weights):
                if w:
                    for t in range(mat.indptr[i],mat.indptr[i+1]):
                        score[mat.indices[t]]+=w*int(mat.data[t])
        if min(score)>0:
            cert=dict(parameters,minimum=min(score),
                      equalities=[[key,w] for (key,_),w in zip(terms,yi) if w],
                      inequalities=[[key,zi[i]] for key,i in rows[1].items() if zi[i]],
                      squares=[[p,w,zi[base+i]] for i,(p,w,_) in enumerate(record) if zi[base+i]])
            path.write_text(json.dumps(cert,separators=(",",":"))+"\n")
            print(f"exact minimum={min(score)} samples={len(score)} squares={len(cert['squares'])} file={path}",flush=True)
            return
    raise ArithmeticError("No positive exact margin after rounding")


def solve(n,d,h,rho,rounds,seconds,out,plain,precision,underpaid=False):
    eq,ub,rows = system(n,d,h,rho,4,plain,underpaid or not plain,not plain,not plain)
    if plain:
        keep=[(key,i) for key,i in rows[1].items() if key[1] not in ("neutral_budget","row_ceiling")]
        ub=ub[[i for _,i in keep]]
        rows[1]={key:j for j,(key,_) in enumerate(keep)}
    base = ub.shape[0]
    rhs = np.zeros(eq.shape[0])
    rhs[rows[0]["mass"]] = 1
    mat = moments(n,d,h,rho)
    record = []
    raw_cuts = []
    seen = set()
    if out.is_file():
        previous=json.loads(out.read_text())
        for pair,weights,norm in previous["cuts"]:
            w=np.array(weights,dtype=np.int64)
            raw=csr_matrix(-np.asarray(np.outer(w,w).ravel()@mat[tuple(pair)]).ravel())
            raw_cuts.append(raw)
            record.append([pair,weights,norm])
            seen.add((tuple(pair),tuple(weights)))
        if raw_cuts:
            ub=vstack([ub,*[r/n for r,(_,_,n) in zip(raw_cuts,record)]],format="csr")
    for iteration in range(rounds+1):
        result = linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                         method="highs-ipm",options={"time_limit":seconds})
        if not result.success:
            print(f"rho={rho} round={iteration} cuts={len(record)} status={result.status} {result.message}",flush=True)
            if out.is_file() and iteration==0:
                print(f"resumed {out}",flush=True)
            if result.status==2:
                export_dual(eq,ub,rows,base,record,raw_cuts,seconds,out.with_suffix(".dual.json"),
                            dict(n=n,d=d,h=h,rho=rho,k=4,simple=plain,underpaid=underpaid or not plain))
            break
        new = []
        worst = 0.
        for pair,M in mat.items():
            numeric = (M@result.x).reshape(36,36)
            eig,basis = np.linalg.eigh(numeric)
            worst = min(worst,float(eig[0]))
            for j in np.flatnonzero(eig < -1e-8)[:4]:
                vec = basis[:,j]
                w = np.rint(precision*vec/np.max(np.abs(vec))).astype(np.int64)
                if w[np.argmax(np.abs(w))]<0:
                    w = -w
                key = (pair,tuple(map(int,w)))
                if key in seen:
                    continue
                raw = -np.asarray(np.outer(w,w).ravel()@M).ravel()
                norm = max(1,int(np.max(np.abs(raw))))
                # The cut itself is an exact integer square. Only its separation
                # strength at the floating-point iterate is evaluated numerically.
                if (raw@result.x)/norm <= 1e-10:
                    continue
                new.append(csr_matrix(raw/norm))
                raw_cuts.append(csr_matrix(raw))
                record.append([list(pair),list(map(int,w)),norm])
                seen.add(key)
        print(f"rho={rho} round={iteration} cuts={ub.shape[0]-base} worst={worst:.5g} added={len(new)}",flush=True)
        if not new:
            break
        ub = vstack([ub,*new],format="csr")
    out.write_text(json.dumps(dict(n=n,d=d,h=h,rho=rho,cuts=record,status=int(result.status)),
                              separators=(",",":"))+"\n")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int)
    p.add_argument("degree",type=int)
    p.add_argument("parents",type=int)
    p.add_argument("returns",type=lambda x: None if x=="pooled" else int(x))
    p.add_argument("--rounds",type=int,default=40)
    p.add_argument("--seconds",type=int,default=120)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--plain",action="store_true",help="Use only inequalities with the basic Lean replay")
    p.add_argument("--precision",type=int,default=8)
    p.add_argument("--underpaid",action="store_true",help="Include the global lower bound on row indegrees")
    a=p.parse_args()
    solve(a.n,a.degree,a.parents,a.returns,a.rounds,a.seconds,a.out,a.plain,a.precision,a.underpaid)
