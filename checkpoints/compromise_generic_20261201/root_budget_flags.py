"""Test the free-degree budget at a vertex of maximum indegree, sampling its whole complement.

Rows are its d outgoing neighbours. Parents are its h incoming neighbours.
The remaining n-1-d-h neutral labels may be pooled, or split according to whether
they point to a row. No bound or structural hypothesis on the second neighbourhood
is used. HiGHS status 2 is exploratory until the integer dual has been checked.
"""
import argparse
import sys
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "compromise_eleven_20261201"))
from order33_flags import COLUMN, PARENT, RETURN, ROW, rooted_flag, sample_types


def test(n, d, h, rho, k, seconds):
    z = n-1-d-h
    pooled = rho is None
    sizes = (d, z if pooled else rho, 0 if pooled else z-rho, h)
    if min(sizes) < 0:
        raise ValueError("Incompatible population sizes")
    rows = [{}, {}]
    data = [([],[],[]), ([],[],[])]
    population = n-1
    extension = population-(k-1)
    count = 0
    for colours, graph in sample_types(k,sizes):
        eq, ub = Counter(), Counter()
        eq["mass"] = 1
        def arc(i,j):
            return (graph >> (i*k+j)) & 1
        for v in range(k):
            for u in range(k):
                if v == u:
                    continue
                marked = (u,) + tuple(i for i in range(k) if i not in (u,v))
                flag = rooted_flag(tuple(colours[i] for i in marked),
                    sum(arc(a,b) << (i*(k-1)+j) for i,a in enumerate(marked)
                                                    for j,b in enumerate(marked)))
                def extended(f):
                    return sum(f(i) for i in marked) + extension*f(v)
                for colour in (ROW,RETURN,COLUMN):
                    eq[flag,colour] += extended(lambda i: colours[i]==colour)-sizes[colour]
                a = colours[u]
                eq[flag,"out"] += extended(lambda i: arc(u,i)) + (a==PARENT)-d
                ub[flag,"in"] += extended(lambda i: arc(i,u)) + (a==ROW)-h
                known = any(colours[i]==ROW and arc(u,i) for i in marked)
                must_hit = known or (a==ROW and d>z) or (a==RETURN and not pooled)
                if must_hit:
                    heads = extended(lambda i: (colours[i]==ROW)*arc(u,i))
                    parents = extended(lambda i: (colours[i]!=PARENT)*arc(i,u))
                    ub[flag,"budget"] += 3*parents + 2*heads + (1 if a==PARENT else 4) - 3*z
                    ub[flag,"hit"] += 1-heads
        for side,values in enumerate((eq,ub)):
            rr,cc,vv = data[side]
            for key,val in values.items():
                if val:
                    rr.append(rows[side].setdefault(key,len(rows[side])))
                    cc.append(count)
                    vv.append(val)
        count += 1
    (eq,ub) = [coo_matrix((vv,(rr,cc)),shape=(len(rows[s]),count)).tocsr()
               for s,(rr,cc,vv) in enumerate(data)]
    rhs = np.zeros(eq.shape[0])
    rhs[rows[0]["mass"]] = 1
    result = linprog(np.zeros(count), A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                     method="highs-ipm",options={"time_limit":seconds})
    print(f"n={n} d={d} h={h} neutral={z} returns={rho} k={k} types={count} "
          f"status={result.status} seconds_limit={seconds}",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d",type=int)
    parser.add_argument("--order",type=int)
    parser.add_argument("--parents",nargs="+",type=int)
    parser.add_argument("--split",action="store_true")
    parser.add_argument("--k",type=int,default=4)
    parser.add_argument("--seconds",type=int,default=80)
    args = parser.parse_args()
    n = args.order or 3*args.d
    # Applying the neighbourhood budget with A=B=the entire graph bounds h above.
    upper = (3*n - 5*args.d - 4)//3
    for h in args.parents or range(args.d,upper+1):
        for rho in range(n-args.d-h) if args.split else (None,):
            test(n,args.d,h,rho,args.k,args.seconds)
