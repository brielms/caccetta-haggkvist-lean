"""Finite extension equations conditioned on the unpaid root, with four vertex colours.

Each variable is the probability of an unlabelled coloured sample of k vertices
among the 32 labels other than the root. Extension counts sample without replacement.
Status 2 from HiGHS is numerical infeasibility and requires an exact certificate.
"""
import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack


ROW, RETURN, COLUMN, PARENT = range(4)


def sample_types(k, sizes, groups=None, palettes=None):
    pairs = list(combinations(range(k), 2))
    palette = [c for c,size in enumerate(sizes) if size]
    for colours in combinations_with_replacement(palette, k):
        if palettes is not None and colours not in palettes:
            continue
        if any(colours.count(c)>size for c,size in enumerate(sizes)):
            continue
        perms = [p for p in permutations(range(k)) if tuple(colours[i] for i in p) == colours]
        options = []
        for i, j in pairs:
            def allowed(a, b):
                if groups is not None:
                    a,b = groups[a],groups[b]
                return (a, b) not in ((ROW, PARENT), (COLUMN, ROW))
            options.append([0] + ([1] if allowed(colours[i], colours[j]) else [])
                           + ([2] if allowed(colours[j], colours[i]) else []))
        seen = set()
        for choices in product(*options):
            arcs = sum(1 << (a*k+b) for (i, j), value in zip(pairs, choices) if value
                       for a, b in [(i,j) if value == 1 else (j,i)])
            if arcs in seen:
                continue
            edges = [(a,b) for a in range(k) for b in range(k) if arcs >> (a*k+b) & 1]
            if any(a == d and arcs >> (b*k+c) & 1 for a,b in edges for c,d in edges):
                continue
            for p in perms:
                seen.add(sum(1 << (p[a]*k+p[b]) for a,b in edges))
            yield colours, arcs


@lru_cache(maxsize=None)
def rooted_flag(colours, arcs):
    k = len(colours)
    return min((tuple(colours[i] for i in p),
                sum(((arcs >> (a*k+b)) & 1) << (i*k+j)
                    for i,a in enumerate(p) for j,b in enumerate(p)))
               for tail in permutations(range(1,k)) for p in [(0,)+tail])


def solve(k, rho, method, seconds, certificate=None, ablate=False, frame_only=False, pooled=False,
          families=None, joint_parents=False):
    sizes = (11, 9 if pooled else rho, 0 if pooled else 9-rho, 0 if frame_only else 12)
    n = sum(sizes)
    extensions = n-k+1
    keys = [{}, {}]
    triples = [([], [], []), ([], [], [])]
    charge_bounds = {}

    def add(column, entries, side):
        rows, cols, values = triples[side]
        for key, val in entries.items():
            if val:
                rows.append(keys[side].setdefault(key, len(keys[side])))
                cols.append(column)
                values.append(val)

    count = 0
    for colours, arcs in sample_types(k,sizes):
        eq, ub = Counter(), Counter()
        eq["mass"] = 1
        def edge(a,b):
            return (arcs >> (a*k+b)) & 1
        for v in range(k):
            for u in range(k):
                if u == v:
                    continue
                part = (u,) + tuple(a for a in range(k) if a not in (u,v))
                subcol = tuple(colours[a] for a in part)
                small = sum(edge(a,b) << (i*(k-1)+j) for i,a in enumerate(part) for j,b in enumerate(part))
                flag = rooted_flag(subcol,small)
                col = colours[u]
                for c in (ROW,RETURN,COLUMN):
                    eq[flag,c] += extensions*(colours[v]==c) - sizes[c] + subcol.count(c)
                def extended(degree):
                    return sum(degree(a) for a in part) + extensions*degree(v)
                out = extended(lambda a:edge(u,a)) - (11-(col==PARENT))
                if col == ROW or not frame_only:
                    eq[flag,"out"] += out
                else:
                    ub[flag,"out_cap"] += out
                indeg = extended(lambda a:edge(a,u)) + (col==ROW)
                ub[flag,"in"] += indeg - 13
                witnessed = any(colours[a]==ROW and edge(u,a) for a in part)
                if col == RETURN and (not pooled or witnessed):
                    delta = 11 - extended(lambda a: (colours[a]==ROW)*edge(a,u))
                    p = extended(lambda a: (colours[a] in (COLUMN,RETURN))*edge(a,u))
                    ret = extended(lambda a: (colours[a]==ROW)*edge(u,a))
                    ub[flag,"unreturned"] += 1-ret
                    ub[flag,"cost"] += 10+3*p+2*ret-3*delta
                if col == ROW:
                    e = 9 - extended(lambda a: (colours[a] in (COLUMN,RETURN))*edge(u,a))
                    pin = extended(lambda a: (colours[a]==ROW or (joint_parents and colours[a]!=PARENT))*edge(a,u))
                    ub[flag,"rowgrowth"] += 3*pin+2*e-19
                    ub[flag,"sees_return"] += 1-extended(lambda a:(colours[a]==RETURN)*edge(u,a))
                    bounds = charge_bounds.setdefault(flag, {"sees_return":1})
                    if not frame_only:
                        ub[flag,"deficit"] += 11-indeg
                        bounds["deficit"] = 1
                    for target_colour in (RETURN,COLUMN):
                        targets = [c for c in part if colours[c]==target_colour and edge(u,c)]
                        if targets:
                            tag = ("hit",target_colour)
                            bounds[tag] = 3*len(targets)
                            for c in targets:
                                w = extended(lambda a: (colours[a]!=PARENT)*edge(c,a))
                                ub[flag,tag] += 8+2*e-3*w
        row_in = sum(edge(a,b) for a in range(k) for b in range(k) if colours[b]==ROW)
        az = sum(edge(a,b) for a in range(k) for b in range(k)
                 if colours[a]==ROW and colours[b] in (RETURN,COLUMN))
        if not frame_only:
            ub["total_row_in"] = 101*k*(k-1) - n*(n-1)*row_in
        ub["row_omissions"] = 71*k*(k-1) - n*(n-1)*az
        add(count, eq, 0)
        add(count, ub, 1)
        count += 1
    types = count
    for flag, bounds in charge_bounds.items():
        # This variable is the expected actual charge on rows carrying flag F,
        # summed over the k(k-1) choices of root and extension.
        entries = Counter({(flag,tag):-scale for tag,scale in bounds.items()})
        entries["charge_cap"] = n
        add(count,entries,1)
        count += 1
    matrices = [coo_matrix((v,(r,c)),shape=(len(keys[i]),count)).tocsr()
                for i,(r,c,v) in enumerate(triples)]
    rhs = np.zeros(len(keys[0]))
    rhs[keys[0]["mass"]] = 1
    budget = np.zeros(len(keys[1]))
    budget[keys[1]["charge_cap"]] = 9*k*(k-1)
    def family(key):
        tag = key if isinstance(key,str) else key[1]
        return tag if isinstance(tag,str) else tag[0]
    if families:
        selected = [(key,i) for key,i in keys[1].items() if family(key) in families]
        indices = [i for _,i in selected]
        matrices[1] = matrices[1][indices]
        budget = budget[indices]
        keys[1] = {key:j for j,(key,_) in enumerate(selected)}
    print(f"k={k} rho={rho} n={n} pooled={pooled} method={method} types={types} eq={len(rhs)} inequalities={len(keys[1])}", flush=True)
    if ablate:
        stages = [(), ("unreturned","cost"), ("unreturned","cost","row_omissions"),
                  ("unreturned","cost","total_row_in"), ("unreturned","cost","in"),
                  ("unreturned","cost","rowgrowth"), ("total_row_in","row_omissions"),
                  ("total_row_in","row_omissions","rowgrowth","in"),
                  ("total_row_in","row_omissions","rowgrowth","in","unreturned","cost"),
                  ("deficit","charge_cap"), ("hit","deficit","charge_cap")]
        for stage in stages:
            selected = [i for key,i in keys[1].items() if family(key) in stage]
            result = linprog(np.zeros(count), A_eq=matrices[0], b_eq=rhs,
                A_ub=matrices[1][selected], b_ub=budget[selected], bounds=(0,None),
                method=method, options={"time_limit":seconds})
            print(f"  {stage} status={result.status} {result.message}",flush=True)
        return
    if certificate is not None:
        extract_certificate(k,rho,n,matrices,keys,rhs,budget,types,certificate,seconds)
        return
    result = linprog(np.zeros(count), A_eq=matrices[0], b_eq=rhs,
                     A_ub=matrices[1], b_ub=budget,
                     bounds=(0,None), method=method, options={"time_limit":seconds})
    print(f"  status={result.status} {result.message}", flush=True)


def extract_certificate(k,rho,n,matrices,keys,rhs,budget,types,destination,seconds):
    eq,ub = matrices
    # y is signed, z nonnegative. A negative weighted sum of right-hand sides,
    # and nonnegative column sums, contradict the existence of a distribution.
    costs = np.concatenate((rhs,-rhs,budget))
    coefficients = hstack((eq.T,-eq.T,ub.T),format="csr")
    dual = linprog(np.ones(len(costs)), A_ub=-coefficients,
                   b_ub=np.zeros(coefficients.shape[0]),
                   A_eq=csr_matrix(costs.reshape(1,-1)), b_eq=[-1],
                   bounds=(0,None),method="highs-ipm", options={"time_limit":seconds})
    print(f"  dual status={dual.status} {dual.message}",flush=True)
    if dual.x is None:
        return
    signed = dual.x[:len(rhs)]-dual.x[len(rhs):2*len(rhs)]
    unsigned = dual.x[2*len(rhs):]
    scale = 10**7
    yi = np.rint(signed*scale).astype(np.int64)
    zi = np.maximum(0,np.rint(unsigned*scale)).astype(np.int64)
    # Account for any rounding errors exactly by the mass equality and charge cap.
    check = eq.T@yi + ub.T@zi
    least_charge = int(min(check[types:]))
    if least_charge < 0:
        zi[keys[1]["charge_cap"]] += (-least_charge+n-1)//n
    check = eq.T@yi + ub.T@zi
    yi[keys[0]["mass"]] -= int(min(check[:types]))
    # Use Python's arbitrary-precision integer arithmetic for the final independent check.
    exact = [0]*eq.shape[1]
    sides = [(eq,yi,rhs),(ub,zi,budget)]
    final_bound = 0
    for matrix,weights,limits in sides:
        for row in np.flatnonzero(weights):
            weight = int(weights[row])
            final_bound += weight*int(limits[row])
            for j in range(matrix.indptr[row],matrix.indptr[row+1]):
                exact[matrix.indices[j]] += weight*int(matrix.data[j])
    print(f"  exact minimum coefficient={min(exact)} rhs={final_bound} "
          f"eq support={np.count_nonzero(yi)} inequality support={np.count_nonzero(zi)}",flush=True)
    if min(exact) < 0 or final_bound >= 0 or min(zi) < 0:
        raise ValueError("Rounded weights did not certify the matrix")
    out = {"k":k, "returns":rho, "sample_population":n,"minimum":min(exact),"rhs":final_bound,
           "equalities":[[key,int(yi[i])] for key,i in keys[0].items() if yi[i]],
           "inequalities":[[key,int(zi[i])] for key,i in keys[1].items() if zi[i]]}
    target = Path(f"{destination}-{rho}.json")
    target.write_text(json.dumps(out,separators=(",",":"))+"\n")
    print(f"  written {target}",flush=True)


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("k", type=int)
    args.add_argument("rho", type=int, nargs="+")
    args.add_argument("--method", choices=["highs","highs-ipm","highs-ds"], default="highs")
    args.add_argument("--seconds", type=int, default=120)
    args.add_argument("--certificate", metavar="OUTPUT_PREFIX")
    args.add_argument("--ablate", action="store_true")
    args.add_argument("--frame-only", action="store_true")
    args.add_argument("--pooled-columns", action="store_true")
    args.add_argument("--joint-parents", action="store_true",
                      help="Count row and column predecessors together in the row growth inequality")
    args.add_argument("--families", help="Comma-separated inequality families to retain")
    spec = args.parse_args()
    for rho in spec.rho:
        solve(spec.k,rho,spec.method,spec.seconds,spec.certificate,spec.ablate,spec.frame_only,
              spec.pooled_columns,spec.families.split(",") if spec.families else None,spec.joint_parents)
