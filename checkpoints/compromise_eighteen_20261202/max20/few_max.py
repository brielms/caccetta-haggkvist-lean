"""An exact split according to whether another zero-return maximum exists."""
import argparse
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

from direct_moments import export
from pair_moments import moments
from root_budget_flags import certificate, pivot_samples, rooted_flag, system
from sdp_factors import separate


def build(second, tier):
    n, d, h, z = 54, 18, 20, 15
    pivot = "low-neutral" if second else None
    full = tier == "full"
    plain = tier in ("plain","localplain")
    single = tier in ("plain","witness","two","localplain","localwitness","localtwo")
    eq, ub, keys = system(n, d, h, 0, 4, plain, False, second_group=True,
                          pivot=pivot, deletion=full, common_heads=full,
                          saturated_zero=full, completion=full, max_returns=0 if full else None)
    removed = {"small_head"}
    if tier in ("plain","witness","localplain","localwitness"):
        removed.update(("neutral_budget","row_ceiling"))
    kept = [(key, index) for key, index in keys[1].items() if key[1] not in removed]
    ub = ub[[index for _, index in kept]]
    keys[1] = {key: j for j, (key, _) in enumerate(kept)}
    sizes = [d, 0, z-second, h] + ([1] if second else [])
    groups = [0, 1, 2, 3] + ([2] if second else [])
    labels = {}
    rr, cc, vv = [], [], []
    banned = []
    for j, (colors, graph) in enumerate(pivot_samples(4, sizes, groups, pivot)):
        def edge(i, t):
            if i == 4:
                return t != 4 and colors[t] == 0
            if t == 4:
                return colors[i] == 3
            return (graph >> (4*i+t)) & 1

        # The other maximum is neutral to the root. Every third vertex
        # adjacent to neither root would give three disjoint closed rows.
        if 4 in colors:
            other = colors.index(4)
            if any(c == 2 and not edge(t, other) and not edge(other, t)
                   for t, c in enumerate(colors)):
                banned.append(j)
                continue
            # An observed common head of an incomparable pair is a return.
            if any(t != other and not edge(t,other) and not edge(other,t) and
                   any(edge(t,w) and edge(other,w) for w in range(5))
                   for t in range(5)):
                banned.append(j)
                continue
        entries = Counter()
        for u, v in permutations(range(4), 2):
            fixed = (u, *(w for w in range(4) if w not in (u,v)))
            flag = rooted_flag(tuple(colors[w] for w in fixed),
                sum(edge(t,w) << (3*a+b) for a,t in enumerate(fixed) for b,w in enumerate(fixed)))
            scope = (*fixed,4)
            def total(f):
                return sum(f(t) for t in scope) + (n-4)*f(v)
            rank = total(lambda t: edge(t,u))
            if colors[u] == 4:
                entries[flag,"full"] += h-rank
            elif (not single or colors[u] in (0,3) or
                  (tier.startswith("local") and any(colors[t]==2 and not edge(u,t) and not edge(t,u)
                                                     for t in fixed[1:]))):
                entries[flag,"below"] += rank-(h-1)
            if tier in ("parent","full") and colors[u] == 3 and any(groups[colors[t]]==2 and edge(u,t) for t in fixed):
                entries[flag,"parent"] += rank+d+2-z-h
            # At a row or parent, raising indegree h-1 to h would create
            # adjacent maxima. The incoming repair can preserve the root.
            if full and colors[u] in (0,3):
                for t in fixed[1:]:
                    if edge(u,t) or edge(t,u):
                        continue
                    paths = total(lambda w:edge(u,w)*edge(w,t))
                    entries[flag,"near_reach"] += 1-paths + rank-(h-1)
        for name, value in entries.items():
            if value:
                rr.append(labels.setdefault(name,len(labels)))
                cc.append(j)
                vv.append(value)
    rows = coo_matrix((vv,(rr,cc)),shape=(len(labels),eq.shape[1]),dtype=np.int64).tocsr()
    keys[1].update({key: ub.shape[0]+i for key,i in labels.items()})
    ub = vstack([ub, rows], format="csr")
    live = np.ones(eq.shape[1],dtype=bool)
    live[banned] = False
    gram = {}
    for p,m in moments(n,d,h,0,pivot).items():
        block = m[:,live]
        block.eliminate_zeros()
        if block.nnz:
            gram[p]=block
    return eq[:,live], ub[:,live], keys, gram


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("second",type=int,choices=(0,1))
    parser.add_argument("out",type=Path)
    parser.add_argument("--tier",choices=("caps","parent","full","plain","witness","two",
                                         "localplain","localwitness","localtwo"),default="full")
    args = parser.parse_args()
    eq,ub,keys,gram = build(args.second,args.tier)
    rhs=np.zeros(eq.shape[0])
    rhs[keys[0]["mass"]]=1
    pars=dict(n=54,d=18,h=20,rho=0,model="few-max",tier=args.tier,second=args.second,k=4,squares=[])
    print("shapes",eq.shape,ub.shape,flush=True)
    fit=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                method="highs-ipm",options={"time_limit":110})
    print("LP",fit.status,fit.message,flush=True)
    if fit.status==2:
        certificate(eq,ub,keys,160,args.out,pars)
    if not args.out.exists():
        record = lambda y,z,p,m: export(eq,ub,keys,gram,y,z,p,m,args.out,pars)
        separate(eq,ub,rhs,gram,50,240,"CLARABEL",direct=record,grids=())
