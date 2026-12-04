"""Prove blocker partitions impossible by learning exact LP certificates as Boolean cuts."""
import itertools
import json
import os
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np
import z3
from discover import game, packed
from pruned_orders import make_problem, partitions


def separate(task):
    n,pos,neg,seconds=task
    s,_,_,arcs=make_problem(task,boolean_only=True)
    vertices=tuple(range(n))
    not_missing=[[z3.Or(arcs[i][j],arcs[j][i]) if i!=j else z3.BoolVal(True)
                  for j in vertices] for i in vertices]
    cuts=set()
    def learn(index,values,rev):
        key=(tuple(index),tuple(values),rev)
        if key in cuts:return False
        cuts.add(key)
        total=sum(values)
        alternatives=[]
        for j in vertices:
            pairs=[(arcs[j][i] if rev else arcs[i][j],v) for i,v in zip(index,values)]
            pairs.extend((not_missing[i][j],v) for i,v in zip(index,values))
            alternatives.append(z3.PbGe(pairs,total+1))
        s.add(z3.Or(alternatives))
        return True
    # A uniform distribution on a singleton, pair, triple or four-set is a cheap
    # graph-independent candidate certificate in either orientation.
    for size in range(1,5):
        for index in itertools.combinations(vertices,size):
            for rev in (False,True):learn(index,(1,)*size,rev)
    rounds=0;extra=None;deadline=time.monotonic()+seconds
    while time.monotonic()<deadline:
        s.set(timeout=max(100,int(1000*(deadline-time.monotonic()))))
        ans=s.check()
        if ans!=z3.sat:
            status=str(ans);break
        model=s.model()
        a=np.array([[int(z3.is_true(model.eval(e,model_completion=True))) for e in row] for row in arcs])
        miss=1-np.eye(n,dtype=int)-a-a.T;g=a-miss
        blocked=False
        for rev in (False,True):
            matrix=g.T if rev else g
            h,w,t=game(-matrix)
            if t>=0:
                ids=np.flatnonzero(h).tolist()
                blocked |= learn(ids,[int(h[i]) for i in ids],rev)
        if not blocked:
            # Both strict inequalities are possible. Save the actual graph for exact replay.
            extra={"rows":packed(a)};status="sat";break
        rounds+=1
    else:status="unknown"
    return dict(n=n,pos=pos,neg=neg,status=status,rounds=rounds,cuts=len(cuts),candidate=extra)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--n",type=int,default=10)
    parser.add_argument("--seconds",type=int,default=150)
    parser.add_argument("--out",default="boolean_orders.jsonl")
    opts=parser.parse_args()
    completed=set()
    if Path("pruned_orders.jsonl").is_file():
        for line in Path("pruned_orders.jsonl").read_text().splitlines():
            r=json.loads(line)
            if r["n"]==opts.n and r["status"]=="unsat":completed.add((tuple(r["pos"]),tuple(r["neg"])))
    tasks=[(opts.n,a,b,opts.seconds) for a,b in partitions() if (a,b) not in completed]
    with Path(opts.out).open("w") as out, ProcessPoolExecutor(max_workers=min(3,len(os.sched_getaffinity(0)))) as pool:
        jobs=[pool.submit(separate,t) for t in tasks]
        for j in as_completed(jobs):
            evidence=j.result()
            print(json.dumps(evidence),file=out,flush=True)
            print(evidence,flush=True)
