"""Search for the first saturated Seymour failure with a fixed induced four-cycle.

At smallest order both positive solutions of G w = 1 and G.T p = 1 have full
support, where G = A - Missing. A four-cycle must have a blocker in each direction.
The proof of these reductions is in Followup.md.
"""
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import z3


def cycle_problem(n, timeout=180000):
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout)
    w = [z3.Real(f"w{i}") for i in range(n)]
    p = [z3.Real(f"p{i}") for i in range(n)]
    arcs = [[z3.BoolVal(False) if i == j else z3.Bool(f"a{i}_{j}")
             for j in range(n)] for i in range(n)]

    def missing(i, j):
        return z3.And(z3.Not(arcs[i][j]),z3.Not(arcs[j][i])) if i != j else z3.BoolVal(False)

    for i in range(n):
        solver.add(w[i] >= 1, p[i] >= 1)
        for j in range(i+1,n):
            solver.add(z3.Not(z3.And(arcs[i][j],arcs[j][i])))
            for k in range(j+1,n):
                solver.add(z3.Not(z3.And(arcs[i][j],arcs[j][k],arcs[k][i])),
                           z3.Not(z3.And(arcs[i][k],arcs[k][j],arcs[j][i])))
        forward = [z3.If(arcs[i][j],w[j],z3.If(missing(i,j),-w[j],0)) for j in range(n)]
        reverse = [z3.If(arcs[j][i],p[j],z3.If(missing(i,j),-p[j],0)) for j in range(n)]
        solver.add(z3.Sum(forward)==1,z3.Sum(reverse)==1)
        for j in range(n):
            if i == j:
                continue
            solver.add(z3.Implies(missing(i,j),z3.Or(
                [z3.And(arcs[i][k],arcs[k][j]) for k in range(n) if k not in (i,j)])))
            # Both matrices must lose a strict row on every one-vertex mass transfer.
            for backward in (False,True):
                def arc(k,x):
                    return arcs[x][k] if backward else arcs[k][x]
                solver.add(z3.Or([z3.Or(z3.And(arc(k,i),z3.Not(arc(k,j))),
                                         z3.And(z3.Not(missing(k,i)),missing(k,j)))
                                  for k in range(n) if k!=i]))
    for i in range(4):
        solver.add(arcs[i][(i+1)%4], missing(i,(i+2)%4))
    for j,relation in [(4,lambda i:arcs[i][4]),(5,lambda i:arcs[5][i])]:
        solver.add(z3.PbGe([(relation(i),1) for i in range(4)]+
                           [(z3.Not(missing(i,j)),1) for i in range(4)],5))
    # A rotation sends a cycle vertex pointing to the first blocker to 0.
    solver.add(arcs[0][4])
    def key(j):
        return z3.Sum([3**i*z3.If(arcs[i][j],1,z3.If(arcs[j][i],2,0)) for i in range(4)])
    for j in range(6,n-1):
        solver.add(z3.Or(key(j)<key(j+1),z3.And(key(j)==key(j+1),w[j]>=w[j+1])))
    return solver,w,p,arcs


def search(n):
    solver,w,p,arcs=cycle_problem(n)
    status = solver.check()
    record = dict(n=n,status=str(status))
    if status == z3.sat:
        model = solver.model()
        record["rows"] = [sum((1<<j) for j,a in enumerate(row) if z3.is_true(model.eval(a))) for row in arcs]
        record["w"] = [str(model.eval(x)) for x in w]
        record["p"] = [str(model.eval(x)) for x in p]
    elif status == z3.unknown:
        record["reason"] = solver.reason_unknown()
    return record


if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=6) as pool, Path("cycle_orders.jsonl").open("w") as out:
        for result in pool.map(search, range(9,15)):
            print(json.dumps(result),file=out,flush=True)
            print(result,flush=True)
