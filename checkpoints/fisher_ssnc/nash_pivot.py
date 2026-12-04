"""Exact tests of all support equalizers of I+qA and I+qA.T on fixed labelled hosts."""
import ast
import gzip
import json
import os
import random
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import z3
from discover import cycle, matrices, packed


def adjacency(rows):
    return np.array([[(mask >> j) & 1 for j in range(len(rows))] for mask in rows], dtype=int)


def bad_equalizer(a, q):
    # Scale a hypothetical offending probability by its value: all supported rows
    # equal 1, while the mass is strictly between 0 and 1.
    n = len(a)
    x = [z3.Real(f"x{i}") for i in range(n)]
    mass = z3.Sum(x)
    loads = [x[i] + q*z3.Sum([x[j] for j in np.flatnonzero(row)]) for i,row in enumerate(a)]
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=2500)
    solver.add(mass>0,mass<1,*[t>=0 for t in x])
    solver.add(*[z3.Or(t==0,entry==1) for t,entry in zip(x,loads)])
    answer=solver.check()
    report={"equalizer":str(answer)}
    if answer==z3.unsat:
        return report
    if answer==z3.sat:
        model=solver.model()
        report["scaled"]=[str(model.eval(t,model_completion=True)) for t in x]
    for name,comparison in [("max",lambda u:u<=1),("min",lambda u:u>=1)]:
        solver.push()
        solver.add(*[comparison(entry) for entry in loads])
        report[name]=str(solver.check())
        solver.pop()
    return report


def free(a,q):
    reach = a.copy()
    for _ in range(q):
        if np.trace(reach):
            return False
        reach = reach @ a
    return True


def random_free(n,q,rng,trial):
    a = cycle(n,rng.randint(1,(n-1)//q)) if trial%3 else np.zeros((n,n),dtype=int)
    ordered = [(i,j) for i in range(n) for j in range(n) if i!=j]
    rng.shuffle(ordered)
    for u,v in ordered:
        if a[u,v] or a[v,u]:
            continue
        frontier={v}
        seen={v}
        for _ in range(q-1):
            frontier={int(w) for i in frontier for w in np.flatnonzero(a[i])}-seen
            seen.update(frontier)
        if u not in seen and rng.random()<.84:
            a[u,v]=1
    if trial%2:
        for u,v in zip(*np.where(a)):
            if rng.random()<.17:
                a[u,v]=0
    assert free(a,q)
    return a


def job(task):
    rows,q=task
    a=adjacency(rows)
    return (rows,q),{name:bad_equalizer(matrix,q) for name,matrix in [("out",a),("in",a.T)]}


def run():
    data=json.loads(Path("skew_summary.json").read_text())
    sat={tuple(t["rows"]) for t in data["saturated_archive"]} | {
        ast.literal_eval(k) for k in data["saturated_extra"]}
    groups={"saturated_q3":{(rows,3) for rows in sat}}
    with gzip.open("duals.jsonl.gz","rt") as f:
        archived={tuple(x["rows"]) for x in map(json.loads,f)}
    others=set()
    for rows in archived:
        a=adjacency(rows); _,_,b,miss,_=matrices(a)
        if free(a,3) and not np.array_equal(b,miss):
            others.add((rows,3))
    rng=random.Random(60024)
    q4=set()
    trial=0
    while len(others)<2600 or len(q4)<2400:
        trial+=1
        if len(others)<2600:
            a=random_free(rng.randint(5,15),3,rng,trial)
            _,_,b,miss,_=matrices(a)
            if not np.array_equal(b,miss):
                others.add((tuple(packed(a)),3))
        if len(q4)<2400:
            a=random_free(rng.randint(5,16),4,rng,trial)
            q4.add((tuple(packed(a)),4))
    groups.update(nonsaturated_q3=others,qfree4=q4)
    groups["literal_no_directed_four_cycle"]={(tuple(packed(cycle(3))),4)}
    assert all(not np.trace(np.linalg.matrix_power(adjacency(rows),4))
               for rows,_ in groups["literal_no_directed_four_cycle"])
    jobs=sorted(set.union(*groups.values()),key=lambda x:(x[1],len(x[0]),x))
    print("inputs",{name:len(rows) for name,rows in groups.items()},flush=True)
    counts={name:Counter() for name in groups}
    with gzip.GzipFile("nash_pivot_cases.jsonl.gz","wb",mtime=0) as out, ProcessPoolExecutor(
            max_workers=min(5,len(os.sched_getaffinity(0)))) as pool:
        for i,(key,result) in enumerate(pool.map(job,jobs,chunksize=5)):
            tags=[k for k,v in groups.items() if key in v]
            for tag in tags:
                for direction,answer in result.items():
                    counts[tag][direction+"_"+answer["equalizer"]]+=1
            out.write((json.dumps(dict(rows=key[0],q=key[1],groups=tags,results=result),
                                  separators=(",",":"))+"\n").encode())
            if i%1000==0:print(i,flush=True)
    Path("nash_pivot_summary.json").write_text(json.dumps(counts,indent=2))
    print(counts,flush=True)


if __name__=="__main__":
    run()
