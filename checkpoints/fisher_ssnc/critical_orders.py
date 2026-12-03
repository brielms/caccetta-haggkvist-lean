"""Search only a minimum-order saturated counterexample, with equalized positive rows."""
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import z3

def search(n):
    s=z3.SolverFor("QF_LRA");s.set(timeout=240000)
    w=[z3.Real(f"w{i}") for i in range(n)]
    a=[[z3.BoolVal(False) if i==j else z3.Bool(f"a{i}_{j}") for j in range(n)] for i in range(n)]
    s.add(w[-1]>0,*[w[i]>=w[i+1] for i in range(n-1)])
    inc=lambda i,j:z3.And(z3.Not(a[i][j]),z3.Not(a[j][i])) if i!=j else z3.BoolVal(False)
    for i in range(n):
        for j in range(i+1,n):
            s.add(z3.Or(z3.Not(a[i][j]),z3.Not(a[j][i])))
            for k in range(j+1,n):
                s.add(z3.Not(z3.And(a[i][j],a[j][k],a[k][i])),
                      z3.Not(z3.And(a[j][i],a[k][j],a[i][k])))
        # Maximizing the minimum normalized gain has an optimal basic point.
        # At minimal order it has full support; hence all n rows bind.
        s.add(z3.Sum([z3.If(a[i][j],w[j],z3.If(a[j][i],0,-w[j])) for j in range(n) if i!=j])==1)
        s.add(z3.Or(*a[i]),z3.Or(*[a[j][i] for j in range(n)]))
        # A prefix must have more outgoing than missing vertices when weights are sorted.
        s.add(z3.Or(*[z3.PbGe([(a[i][j],1) for j in range(k)]+[(z3.Not(inc(i,j)),1) for j in range(k)],k+1)
                         for k in range(1,n+1)]))
        for j in range(n):
            if i==j:continue
            # Removing i and transferring all its mass to j must hurt at least one retained row.
            # Gain entries are 1 for out-arcs, 0 for a diagonal or in-arc and -1 for a nonedge.
            s.add(z3.Or(*[z3.Or(z3.And(a[k][i],z3.Not(a[k][j])),
                                  z3.And(z3.Not(inc(k,i)),inc(k,j)))
                          for k in range(n) if k!=i]))
            # Work with a saturated representative at minimum order.
            s.add(z3.Implies(inc(i,j),z3.Or(*[z3.And(a[i][k],a[k][j]) for k in range(n) if k!=i and k!=j])))
    ans=s.check()
    return dict(n=n,status=str(ans),reason=s.reason_unknown() if ans==z3.unknown else None)
if __name__=="__main__":
    Path("critical_orders.jsonl").write_text("")
    with ProcessPoolExecutor(max_workers=4) as ex:
        jobs=[ex.submit(search,n) for n in range(9,15)]
        for j in jobs:
            r=j.result()
            with open("critical_orders.jsonl","a") as f:print(json.dumps(r),file=f)
            print(r,flush=True)
