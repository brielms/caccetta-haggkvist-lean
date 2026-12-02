"""Test fixed common-head counts against the four-colour maximum-root inequalities."""
import argparse
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import vstack

from direct_moments import export
from pair_moments import export_dual, moments
from root_budget_flags import certificate, system
from sdp_factors import separate


def run(n, d, h, t, layer, low, high, ports, seconds, path,pivot=None,limit=False,reach=False,
        parents=False,root_reach=False,returns=False,uniform=None,aggregate=False,rank=None,head_floor=None,floors=None):
    simple = layer=="plain"
    eq, ub, rows = system(n,d,h,1,4,simple,False,second_group=layer=="second",
                          shared=t if t>=0 else None,partner_bounds=(low,high) if low is not None else None,
                          partner_center=True,partner_ports=ports,pivot=pivot,shared_ceiling=t if limit else None,
                          partner_reach=reach,parent_cap=parents,max_reach=root_reach,max_returns=1 if returns else None,
                          uniform_shared=uniform,aggregate=aggregate,partner_rank=rank,shared_row_floor=head_floor,class_floors=floors)
    rhs = np.zeros(eq.shape[0])
    rhs[rows[0]["mass"]] = 1
    args = dict(model="fixed-partner",n=n,d=d,h=h,rho=1,k=4,shared=t,simple=simple,
                layer=layer,pivot=pivot,limit=limit,reach=reach,parents=parents,root_reach=root_reach,returns=returns,
                uniform=uniform,aggregate=aggregate,rank=rank,head_floor=head_floor,floors=floors,
                low=low,high=high,ports=ports)
    print(args,f"samples={eq.shape[1]}",flush=True)
    opt = linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                  method="highs-ipm",options={"time_limit":seconds})
    if opt.status==2:
        certificate(eq,ub,rows,seconds,path,args)
        if path.is_file():return
    blocks = moments(n,d,h,1,pivot)
    save = lambda y,z,p,c:export(eq,ub,rows,blocks,y,z,p,c,path,args)
    rec,raw,norm,slack=separate(eq,ub,rhs,blocks,n-4,seconds,"CLARABEL",direct=save)
    if rec and slack is not None and slack>1e-9:
        export_dual(eq,vstack([ub,*norm],format="csr"),rows,ub.shape[0],rec,raw,seconds,path,args)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for a in ("n","d","h","t"):p.add_argument(a,type=int)
    p.add_argument("layer",choices=("plain","witness","second"))
    p.add_argument("--limit",action="store_true");p.add_argument("--reach",action="store_true")
    p.add_argument("--parents",action="store_true");p.add_argument("--root-reach",action="store_true")
    p.add_argument("--returns",action="store_true")
    p.add_argument("--uniform",type=int)
    p.add_argument("--aggregate",action="store_true")
    p.add_argument("--rank",type=int)
    p.add_argument("--head-floor",type=int)
    p.add_argument("--floors",nargs=4,type=int)
    p.add_argument("--pivot",choices=("shared-row","only-shared-row","incoming-row"))
    p.add_argument("--indegree",nargs=2,type=int)
    p.add_argument("--port",nargs=4,action="append",default=[],metavar=("DIR","CLASS","LOW","HIGH"))
    p.add_argument("--seconds",type=int,default=120)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    ports=[(direction,int(group),int(low),int(high)) for direction,group,low,high in a.port]
    if any(p[0] not in ("in","out") or not 0<=p[1]<=3 or not 0<=p[2]<=p[3] for p in ports):
        raise ValueError("Invalid partner class or interval")
    run(a.n,a.d,a.h,a.t,a.layer,*(a.indegree or (None,None)),ports,a.seconds,a.out,a.pivot,a.limit,a.reach,
        a.parents,a.root_reach,a.returns,a.uniform,a.aggregate,a.rank,a.head_floor,a.floors)
