"""Condition four-label samples on the missing heads of a common successor."""
import argparse
from pathlib import Path

import numpy as np
from direct_moments import export
from pair_moments import moments
from root_budget_flags import pivot_samples, system
from sdp_factors import separate


def legal(colours, mask, paths, neutral_parents, missing, pivot):
    def arc(i, j):
        return (mask >> (4*i+j)) & 1
    marked = [i for i, c in enumerate(colours) if c == 1]
    if marked:
        x = marked[0]
        if sum(c == 2 and arc(i,x) for i,c in enumerate(colours)) > neutral_parents:
            return False
        shared = [w for w,c in enumerate(colours) if c in (0,4) and arc(x,w)]
        if len(shared) > 1:
            return False
        for w in shared:
            holes = sum(i != w and c in (0,2,4) and not arc(i,x) and not arc(w,i)
                        for i,c in enumerate(colours))
            if holes > missing:
                return False
    if pivot and 4 in colours:
        w = colours.index(4)
        # The shared head reaches at least paths+1 nonreturners.
        if sum(c == 2 and not arc(w,i) for i,c in enumerate(colours)) > missing+neutral_parents:
            return False
    return True


def run(n,d,h,paths,zparents,degree,pivot,seconds,out):
    z = n-1-d-h
    missing = z-2-paths-zparents
    if missing < 0:
        raise ValueError("Negative carrier slack")
    ports = [("in",0,paths,paths),("in",2,zparents,zparents)]
    sizes = [d,1,z-1,h]
    groups = [0,1,2,3]
    if pivot:
        sizes[0] -= 1
        sizes.append(1)
        groups.append(0)
    eq, ub, rows = system(n,d,h,1,4,True,False,shared=1,partner_center=True,
                          partner_ports=ports,partner_bounds=degree,pivot=pivot)
    live = np.fromiter((legal(col,m,paths,zparents,missing,pivot)
                        for col,m in pivot_samples(4,sizes,groups,pivot)), dtype=bool)
    print(f"missing={missing} surviving={live.sum()}/{len(live)}",flush=True)
    eq, ub = eq[:,live], ub[:,live]
    matrix = {p:S for p,M in moments(n,d,h,1,pivot).items() if (S:=M[:,live]).nnz}
    rhs = np.zeros(eq.shape[0])
    rhs[rows[0]["mass"]] = 1
    low, high = degree or (None,None)
    params = dict(model="carrier-mask",shared=1,n=n,d=d,h=h,rho=1,k=4,simple=True,layer="plain",
                  ports=ports,low=low,high=high,pivot=pivot,missing=missing,paths=paths,neutral_parents=zparents)
    def save(y,z,psd,count):
        return export(eq,ub,rows,matrix,y,z,psd,count,out,params)
    separate(eq,ub,rhs,matrix,n-4,seconds,"CLARABEL",direct=save)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("n","d","h","paths","neutral_parents"):p.add_argument(arg,type=int)
    p.add_argument("--indegree",nargs=2,type=int)
    p.add_argument("--pivot",choices=["only-shared-row"])
    p.add_argument("--seconds",type=int,default=110)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    run(a.n,a.d,a.h,a.paths,a.neutral_parents,a.indegree,a.pivot,a.seconds,a.out)
