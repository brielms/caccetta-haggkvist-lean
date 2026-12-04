"""Continuous one-hole Fisher games against the exact Sullivan optimal face.

Use exact disjunctive linear arithmetic across the entire parameter domain. Save
every feasible density and the unrestricted primal/dual, including SMT models.
"""
import json
import random
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np
import z3
from discover import game, matrices, packed, random_graph, record, rng
from local_classes import adj


def restricted_failures():
    rr = random.Random(7823)
    rng.seed(9853)
    failures = []
    for _ in range(2600):
        n = rr.randint(5, 16)
        a = random_graph(n, 1)
        x, y = rr.sample(range(n), 2)
        a[x, y] = a[y, x] = 0
        l = matrices(a)[1]
        previous = []
        for remove in ((x, y), (x,), (y,)):
            keep = [i for i in range(n) if i not in remove]
            h = a[np.ix_(keep, keep)]
            p = np.zeros(n, dtype=object)
            p[keep] = game(h.T-h)[0]
            previous.append(p @ l)
        previous.extend([l[x], l[y]])
        if game(np.array(previous, dtype=object))[2] < 0:
            failures.append((packed(a), x, y, "201"))
    assert len(failures) == 201
    return [([58,80,99,54,68,18,9],5,6,"seven")] + failures


def correction(a, x, y):
    t = a.copy()
    t[x, y] = 1
    b = [i for i in range(len(a)) if t[i,x] and (t[i,:] @ t[:,y]) == 1]
    # A skew update supported on a cut and its transpose has rank at most two.
    unit = np.eye(len(a), dtype=int)
    d = np.outer(unit[x], unit[y]) - np.outer(unit[y], unit[x])
    mass = np.array([int(i in b) for i in range(len(a))])
    e = np.outer(mass, unit[y]) - np.outer(unit[y], mass)
    return d, e, b


def dot(row, p):
    return z3.Sum([int(a)*x for a,x in zip(row,p) if a])


def model_data(s, variables):
    m = s.model()
    return [str(m.eval(x,model_completion=True)) for x in variables]


def fixed_point(k, d, e, p, corrected):
    theta, phi = z3.Reals("theta phi")
    s = z3.SolverFor("QF_LRA")
    s.add(theta >= -1, theta <= 1)
    if not corrected:
        s.add(phi == 0)
    s.add(*[int(a)+theta*int(b)+phi*int(c)>=0 for a,b,c in zip(k@p,d@p,e@p)])
    return model_data(s,[theta,phi]) if s.check()==z3.sat else None


def continuum(k, d, e, l, bound, corrected):
    """Decide the entire real parameter interval by disjunctive linear arithmetic.

    All changed rows except the center y have shifts theta*p[y] or phi*p[y].
    On the positive-center face we enforce complementary slackness at every
    other vertex. Skew symmetry then forces equality also at y. At p[y]=0,
    only the center inequality depends on the two parameters.
    """
    n=len(k)
    x,y=map(int,np.argwhere(d==1)[0])
    block=[i for i in range(n) if corrected and e[i,y]==1]
    p=z3.Reals(" ".join(f"p{i}" for i in range(n)))
    shift,cut=z3.Reals("edge_shift cut_shift")
    s=z3.SolverFor("QF_LRA")
    s.add(z3.Sum(p)==1,*[a>=0 for a in p],shift>=-p[y],shift<=p[y])
    s.add(*[bound.denominator*dot(row,p)>=bound.numerator for row in l.T])
    if not block:
        s.add(cut==0)
    # With center mass zero both off-center shifts must vanish, even if phi is free.
    s.add(z3.Implies(p[y]==0,cut==0))
    for i,row in enumerate(k):
        if i==y:
            continue
        r=dot(row,p)+(shift if i==x else 0)+(cut if i in block else 0)
        s.add(r>=0,z3.Or(p[i]==0,r==0))
    block_mass=z3.Sum([p[i] for i in block])
    s.add(z3.Or(p[y]>0,block_mass>0,dot(k[y],p)+p[x]>=0))
    result=s.check()
    if result!=z3.sat:
        if result!=z3.unsat:
            raise RuntimeError(s.reason_unknown())
        return {"status":"unsat","method":"exact disjunctive linear system"}
    m=s.model()
    def val(expr):
        return Fraction(str(m.eval(expr,model_completion=True)))
    weights=np.array([val(z) for z in p],dtype=object)
    base=k@weights
    if weights[y]:
        theta,phi=val(shift)/weights[y],val(cut)/weights[y]
    else:
        theta=Fraction(-1)
        bmass=sum(weights[i] for i in block)
        phi=min(Fraction(0),(base[y]+weights[x])/bmass) if bmass else Fraction(0)
    assert -1<=theta<=1
    actual=(k+theta*d+(phi*e if corrected else 0))@weights
    assert min(actual)>=0 and sum(weights)==1 and min(weights@l)>=bound
    return {"status":"sat","method":"exact disjunctive linear system",
            "parameters":[str(theta),str(phi)],"p":list(map(str,weights))}


def solve(case):
    rows,x,y,tag=case
    a=adj(rows)
    l=matrices(a)[1]
    p,w,t=game(l)
    k=a-a.T
    item={"rows":rows,"hole":[x,y],"tag":tag,"optimum":record((p,w,t)),"games":{}}
    for name,u,v,corr in (("theta",x,y,False),("cut_xy",x,y,True),("cut_yx",y,x,True)):
        d,e,b=correction(a,u,v)
        selected=fixed_point(k,d,e,p,corr)
        result={"blocker":b,"selected_optimum_parameters":selected}
        # phi is unrestricted. This contains the models with |phi| <= 1.
        for tag2,bound in (("feasible",Fraction(0)),("optimal",t)):
            if selected is not None:
                r={"status":"sat","method":"selected optimum","parameters":selected}
            elif not corr and tag2=="optimal" and not t:
                r=result["feasible"]
            elif corr and item["games"]["theta"][tag2]["status"]=="sat":
                r={"status":"sat","method":"theta subfamily","reverse_theta":u==y}
            elif corr and not b:
                r=item["games"]["theta"][tag2].copy()
            elif tag2=="optimal" and result["feasible"]["status"]=="unsat":
                r=dict(status="unsat",method="infeasible at zero")
            else:
                r=continuum(k,d,e,l,bound,corr)
            result[tag2]=r
        item["games"][name]=result
    return item


if __name__=="__main__":
    cases=restricted_failures()
    counts=Counter()
    with ProcessPoolExecutor(max_workers=2) as pool, Path("fractional_hole.jsonl").open("w") as out:
        for idx,r in enumerate(pool.map(solve,cases,chunksize=1)):
            for name,g in r["games"].items():
                for goal in ("feasible","optimal"):
                    counts[f"{r['tag']} {name} {goal} {g[goal]['status']}"]+=1
            print(json.dumps(r,separators=(",",":")),file=out,flush=True)
            if idx%20==0:print(idx,counts,flush=True)
    Path("fractional_summary.json").write_text(json.dumps(counts,indent=2)+"\n")
    print(counts)
