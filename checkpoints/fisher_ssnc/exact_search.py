"""Exact SMT searches for saturated Seymour failures and the continuous skew parameters."""
import gzip
import json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor

import numpy as np
import z3
from discover import matrices, packed


def bounded(n,timeout):
    # If a nonsaturated orientation violates the stricter missing-set row at every
    # vertex, adding any triangle-safe edge preserves those strict inequalities.
    # Thus a countermodel extends to a saturated countermodel on the same vertices.
    s=z3.SolverFor("QF_LRA"); s.set(timeout=timeout)
    w=[z3.Real(f"w{i}") for i in range(n)]
    a=[[z3.BoolVal(False) if i==j else z3.Bool(f"a{i}_{j}") for j in range(n)] for i in range(n)]
    s.add(w[-1]>=0, z3.Sum(w)==1)
    s.add(*[w[i]>=w[i+1] for i in range(n-1)])
    for i in range(n):
        for j in range(i+1,n):
            s.add(z3.Or(z3.Not(a[i][j]),z3.Not(a[j][i])))
            for k in range(j+1,n):
                s.add(z3.Or(z3.Not(a[i][j]),z3.Not(a[j][k]),z3.Not(a[k][i])))
                s.add(z3.Or(z3.Not(a[j][i]),z3.Not(a[k][j]),z3.Not(a[i][k])))
        score=[z3.If(a[i][j],w[j],z3.If(a[j][i],0,-w[j])) for j in range(n) if i!=j]
        s.add(z3.Sum(score)>0)
        # Strict positivity of the score forces at least one outgoing arc.
        s.add(z3.Or(*[a[i][j] for j in range(n) if i!=j]))
    ans=s.check()
    result=dict(n=n,status=str(ans))
    if ans==z3.sat:
        model=s.model(); result["w"]=[str(model.eval(x)) for x in w]
        result["rows"]=packed(np.array([[int(z3.is_true(model.eval(e))) for e in row] for row in a]))
    if ans==z3.unknown: result["reason"]=s.reason_unknown()
    return result


def parameters(rows):
    n=len(rows)
    a=np.array([[(r>>j)&1 for j in range(n)] for r in rows])
    m,l,b,_,p=matrices(a); k1=a-a.T;k2=b-b.T;k3=p-p.T
    results={}
    for label,target in [("S",m),("L",l)]:
        s=z3.SolverFor("QF_NRA"); s.set(timeout=3500)
        mu=[z3.Real(f"x{i}") for i in range(n)]; al,be=z3.Reals("alpha beta")
        s.add(z3.Sum(mu)==1,*[x>=0 for x in mu])
        for j in range(n):
            s.add(z3.Sum([int(target[i,j])*mu[i] for i in range(n)])>=0)
            s.add(z3.Sum([mu[i]*(int(k2[i,j])+al*int(k1[i,j])+be*int(k3[i,j])) for i in range(n)])>=0)
        ans=s.check(); results[label]=dict(status=str(ans))
        if ans==z3.sat:
            model=s.model(); results[label].update(alpha=str(model.eval(al,model_completion=True)),
                beta=str(model.eval(be,model_completion=True)),mu=[str(model.eval(x)) for x in mu])
    return rows,results


if __name__=="__main__":
    import sys
    if len(sys.argv)>1 and sys.argv[1]=="parameters":
        with gzip.open("skew_cases.jsonl.gz","rt") as f:
            cases={tuple(i["rows"]):i for i in map(json.loads,f) if i["triangleFree"]}
        todo=[rows for rows,i in cases.items() if any(all(not v[k][1] for key,v in i["games"].items()
              if key.endswith(",1")) for k in ("S","L"))]
        todo=sorted(todo,key=lambda x:(len(x),sum(v.bit_count() for v in x),x))
        with ProcessPoolExecutor(max_workers=3) as pool:
            result=list(pool.map(parameters,todo[:60]))
        Path("continuous_skew.json").write_text(json.dumps(dict(grid_survivors=len(todo),trials=result)))
        print(len(todo),len(result),flush=True)
    else:
        Path("orders.jsonl").write_text("")
        with ProcessPoolExecutor(max_workers=3) as pool:
            jobs={n:pool.submit(bounded,n,90000 if n<=8 else 45000) for n in range(1,15)}
            for n,job in jobs.items():
                result=job.result()
                with open("orders.jsonl","a") as f: print(json.dumps(result),file=f)
                print(result,flush=True)
