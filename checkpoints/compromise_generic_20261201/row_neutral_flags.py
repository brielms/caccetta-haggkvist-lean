"""Search with a bounded total indegree deficit at ceiling d+1."""
import argparse
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import vstack
from root_budget_flags import system,certificate
from pair_moments import moments,export_dual
from sdp_factors import separate
from direct_moments import export

def run(n,d,h,r,k,m,seconds,out,cone,case,strong=False,shared=None,partner=None,extremal=False,only=False):
    if only and (case!="all" or shared!=1):raise ValueError("Distinguish the sole common head in the ordinary row case")
    pivot="miss-neutral" if case=="exception" else ("only-shared-row" if only else None)
    eq,ub,rows=system(n,d,h,r,k,False,False,second_group=True,max_returns=r,max_reach=True,
                      maximum_count=m if m>=0 else None,reverse_spare=True,row_case=case,pivot=pivot,
                      deletion=strong,protected=strong,common_heads=strong,edge_growth=strong,
                      shared=shared,partner_bounds=partner,extremal=extremal)
    rhs=np.zeros(eq.shape[0]);rhs[rows[0]["mass"]]=1
    pars=dict(model="row-neutral-split",case=case,pivot=pivot,n=n,d=d,h=h,rho=r,k=k,count=m,strong=strong,shared=shared,partner=partner,extremal=extremal,simple=False)
    print(f"n={n} d={d} h={h} r={r} max_count={m} samples={eq.shape[1]}",flush=True)
    if not cone:
        fit=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":seconds})
        print(f"LP status={fit.status} {fit.message}",flush=True)
        if fit.status==2:certificate(eq,ub,rows,seconds,out,pars)
        return
    mats=moments(n,d,h,r,pivot)
    cb=lambda y,z,p,mul:export(eq,ub,rows,mats,y,z,p,mul,out,pars)
    rec,raw,norm,slack=separate(eq,ub,rhs,mats,n-4,seconds,"CLARABEL",direct=cb)
    if rec and slack is not None and slack>1e-9:
        export_dual(eq,vstack([ub,*norm],format="csr"),rows,ub.shape[0],rec,raw,seconds,out,pars)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    for a in ("n","d","h","r","k","m"):p.add_argument(a,type=int)
    p.add_argument("--only-shared",action="store_true");p.add_argument("--shared",type=int);p.add_argument("--partner",nargs=2,type=int);p.add_argument("--extremal",action="store_true")
    p.add_argument("--strong",action="store_true");p.add_argument("--seconds",type=int,default=100);p.add_argument("--out",type=Path,required=True);p.add_argument("--cone",action="store_true")
    p.add_argument("--case",choices=("all","exception"),required=True)
    a=p.parse_args();run(a.n,a.d,a.h,a.r,a.k,a.m,a.seconds,a.out,a.cone,a.case,a.strong,a.shared,a.partner,a.extremal,a.only_shared)
