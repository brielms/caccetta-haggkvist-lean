"""Evaluate a four-label integer certificate on a new root frame without re-solving the LP."""
import argparse
import json
from collections import defaultdict
from pathlib import Path

from direct_moments import accumulate
from pair_moments import moments
from root_budget_flags import system


def immutable(value):
    return tuple(map(immutable,value)) if isinstance(value,list) else value


def transfer(cert,n,d,h,rho):
    unsupported=("underpaid","second_group","edge_growth","pivot","deletion","no_rich_return",
                 "common_heads","max_reach","saturated_zero","completion","colored")
    if cert.get("max_returns") is not None or not cert["simple"] or cert["k"]!=4 or any(cert.get(key) for key in unsupported):
        raise ValueError("Expected a pooled or split four-label certificate with the standard row budgets")
    if (rho is None)!=(cert["rho"] is None):
        raise ValueError("Pooled and split certificates use different colour meanings")
    eq,ub,keys=system(n,d,h,rho,4,True,False)
    score=[0]*eq.shape[1]
    for mat,labels,entries in zip((eq,ub),keys,(cert["equalities"],cert["inequalities"])):
        weights=[0]*len(labels)
        for key,val in entries:
            key=immutable(key)
            if key in labels:
                weights[labels[key]]=val
        accumulate(score,mat,weights)
    if cert["squares"]:
        grams=moments(n,d,h,rho)
        values=defaultdict(lambda:[0]*(36*36))
        for anchor,w,weight in cert["squares"]:
            mat=values[tuple(anchor)]
            active=[(i,v) for i,v in enumerate(w) if v]
            for i,x in active:
                for j,y in active:
                    mat[36*i+j]-=weight*x*y
        for anchor,entries in values.items():
            if anchor in grams:
                accumulate(score,grams[anchor],entries)
    return min(score),len(score)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path)
    p.add_argument("n",type=int)
    p.add_argument("d",type=int)
    p.add_argument("h",type=int)
    p.add_argument("rho",type=lambda s:None if s=="pooled" else int(s))
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    cert=json.loads(a.certificate.read_text())
    target=(a.n,a.d,a.h,a.rho)
    val,count=transfer(cert,*target)
    print(f"source={a.certificate.name} n={a.n} d={a.d} h={a.h} returns={a.rho} samples={count} minimum={val}",flush=True)
    if a.out and val>0:
        candidate=dict(cert,n=a.n,d=a.d,h=a.h,rho=a.rho,minimum=val)
        a.out.write_text(json.dumps(candidate,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
