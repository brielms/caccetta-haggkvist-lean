"""Partition the minimum-order search into canonical four-cycle blocker types."""
import itertools
import json
import os
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from functools import lru_cache
from pathlib import Path

import z3
from cycle_orders import cycle_problem


def partitions():
    types=[t for t in itertools.product((-1,0,1),repeat=4)
           if all((t[i],t[(i+1)%4])!=(-1,1) for i in range(4))]
    positive=[t for t in types if t.count(1)>t.count(0)]
    negative=[t for t in types if t.count(-1)>t.count(0)]
    def rotation(t,k):return t[k:]+t[:k]
    def flip(t):return tuple(-t[-i%4] for i in range(4))
    def key(a,b):
        pairs=[(a,b),(flip(b),flip(a))]
        return max((rotation(x,k),rotation(y,k)) for x,y in pairs for k in range(4))
    return sorted({key(a,b) for a in positive for b in negative})


def make_problem(task, boolean_only=False):
    n,pos,neg,seconds=task
    s,w,p,a=cycle_problem(n,seconds*1000)
    if boolean_only:
        integer_problem=s
        s=z3.SolverFor("QF_FD")
        arithmetic={v.get_id() for v in w+p}
        def pure(term):
            stack=[term]
            while stack:
                current=stack.pop()
                if current.get_id() in arithmetic:return False
                stack.extend(current.children())
            return True
        s.add(*[c for c in integer_problem.assertions() if pure(c)])
    for j,pattern in [(4,pos),(5,neg)]:
        for i,entry in enumerate(pattern):
            s.add(a[i][j]==(entry==1),a[j][i]==(entry==-1))
    def missing(i,j):
        return z3.And(z3.Not(a[i][j]),z3.Not(a[j][i])) if i!=j else z3.BoolVal(False)
    vertices=tuple(range(n))
    # No homogeneous proper module. An exterior vertex distinguishes a pair by
    # having different incoming, or different outgoing, incidence at the pair.
    @lru_cache(maxsize=None)
    def distinguish(z,x,y):
        return z3.Or(a[z][x]!=a[z][y],a[x][z]!=a[y][z])
    @lru_cache(maxsize=None)
    def splits(z,U):
        if len(U)==2:return distinguish(z,U[0],U[1])
        return z3.Or(splits(z,U[:-1]),distinguish(z,U[0],U[-1]))
    for size in range(2,n):
        for U in itertools.combinations(vertices,size):
            s.add(z3.Or([splits(z,U) for z in vertices if z not in U]))
    # Classes already covered in Lean cannot be minimum counterexamples.
    s.add(z3.Or([z3.And(missing(u,x),missing(u,y))
                 for u in vertices for x,y in itertools.combinations(vertices,2) if u not in (x,y)]))
    for center in vertices:
        s.add(z3.Or([missing(x,y) for x,y in itertools.combinations(vertices,2) if center not in (x,y)]))
    for transpose in (False,True):
        b=a if not transpose else list(zip(*a))
        s.add(z3.Or([z3.And(b[u][x],b[u][y],missing(x,y))
                     for u in vertices for x,y in itertools.combinations(vertices,2) if u not in (x,y)]))
    # Each induced C4 has a blocker on each side, from the two strict equalizers.
    for U in itertools.combinations(vertices,4):
        cycle=z3.And([z3.Or([a[i][j] for j in U if i!=j]) for i in U])
        for transpose in (False,True):
            alternatives=[]
            for z in vertices:
                if z in U:continue
                win=[(a[z][i] if transpose else a[i][z],1) for i in U]
                alternatives.append(z3.PbGe(win+[(z3.Not(missing(i,z)),1) for i in U],5))
            s.add(z3.Implies(cycle,z3.Or(alternatives)))
    return s,w,p,a


def solve(task):
    n,pos,neg,seconds=task
    s,w,p,a=make_problem(task)
    status=s.check()
    result=dict(n=n,pos=pos,neg=neg,status=str(status))
    if status==z3.sat:
        model=s.model()
        result["rows"]=[sum(1<<j for j,b in enumerate(row) if z3.is_true(model.eval(b))) for row in a]
        result["w"]=[str(model.eval(t)) for t in w]
        result["p"]=[str(model.eval(t)) for t in p]
    if status==z3.unknown:result["reason"]=s.reason_unknown()
    return result


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--orders",type=int,nargs="+",default=[9,10,11,12])
    parser.add_argument("--seconds",type=int,default=120)
    parser.add_argument("--out",default="pruned_orders.jsonl")
    args=parser.parse_args()
    pairs=partitions()
    print("canonical partitions",len(pairs),flush=True)
    parallel=min(8,len(os.sched_getaffinity(0)))
    with Path(args.out).open("w") as out, ProcessPoolExecutor(max_workers=parallel) as pool:
        jobs=[pool.submit(solve,(n,a,b,args.seconds)) for n in args.orders for a,b in pairs]
        for handle in as_completed(jobs):
            result=handle.result()
            print(json.dumps(result),file=out,flush=True)
            print(result["n"],result["pos"],result["neg"],result["status"],flush=True)
