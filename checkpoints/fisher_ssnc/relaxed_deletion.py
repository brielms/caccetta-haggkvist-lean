"""Sink-pruned one-hop deletion tests. All LP decisions carry rational certificates."""
import gzip
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse.csgraph import connected_components
from discover import cycle, game, packed, vector

PARAMETERS = tuple(map(Fraction, ("0","1/4","9/10","1")))


def matrix(a, t):
    n = len(a)
    # Row u against vertex j has gain 1 on nonneighbors, t on parents,
    # -(1+t) on children, and 0 on the diagonal.
    d, k = t.denominator, t.numerator
    return d*(1-np.eye(n,dtype=int)) - (2*d+k)*a - (d-k)*a.T


def exact_cone(matrix, lower):
    """Nonnegative rational prices for matrix*x >= lower, including strict rows scaled to 1."""
    import z3
    x = [z3.Real(f"x{i}") for i in range(matrix.shape[1])]
    lp = z3.SolverFor("QF_LRA")
    lp.add(*[v >= 0 for v in x])
    lp.add(*[z3.Sum([int(a)*v for a,v in zip(row,x)]) >= int(b) for row,b in zip(matrix,lower)])
    if lp.check() != z3.sat:
        raise ArithmeticError("expected rational cone certificate")
    return [lp.model().eval(v,model_completion=True).as_fraction() for v in x]


def integers(q):
    scale = math.lcm(*(v.denominator for v in q))
    return np.array([int(scale*v) for v in q], dtype=object)


def supported(g):
    try:
        p,w,t = game(g)
        return (True,p) if t >= 0 else (False,w)
    except (AssertionError, ArithmeticError):
        n,m = g.shape
        lp = linprog([0]*n,A_ub=-g.T,b_ub=np.zeros(m),A_eq=[np.ones(n)],b_eq=[1])
        if lp.success:
            p = integers(exact_cone(np.vstack((g.T,np.ones(n,dtype=int))),[0]*m+[1]))
            assert min(p)>=0 and sum(p)>0 and min(p@g)>=0
            return True,p
        w = integers(exact_cone(-g,[1]*n))
        assert sum(w)>0 and min(w)>=0 and max(g@w)<0
        return False,w


def child_density(g):
    """Certify the feasible set of a universally safe child is nonempty."""
    n=len(g)
    result=linprog([0]*n,A_ub=-g.T,b_ub=np.zeros(n),A_eq=[np.ones(n)],b_eq=[1],
                   method="highs-ds")
    assert result.success
    p=vector(result.x)
    if min(p)<0 or sum(p)<=0 or min(p@g)<0:
        ok,p=supported(g)
        assert ok
    assert min(p)>=0 and sum(p)>0 and min(p@g)>=0
    return p.tolist()


def universal(gains, cost):
    # All nonnegative child certificates satisfy the new gain column iff it
    # dominates a nonnegative combination of the child columns.
    if min(cost) >= 0:
        return True, {}
    columns = np.flatnonzero(np.all(gains <= cost[:,None],axis=0))
    if len(columns):
        return True, {int(columns[0]): "1"}
    n = len(cost)
    ans = linprog(cost, A_ub=-gains.T, b_ub=np.zeros(n), A_eq=[np.ones(n)], b_eq=[1],
                  bounds=(0,None), method="highs-ds")
    assert ans.success
    if ans.fun < -1e-8:
        p = vector(ans.x)
        if not (sum(p)>0 and min(p)>=0 and min(p@gains)>=0 and p@cost<0):
            p = integers(exact_cone(np.vstack((gains.T,-cost)),[0]*n+[1]))
        assert sum(p)>0 and min(p)>=0 and min(p@gains)>=0 and p@cost<0
        return False, p.tolist()
    dual = [Fraction(-float(v)).limit_denominator(1000000) for v in ans.ineqlin.marginals]
    assert min(dual)>=0
    if not all(sum(d*int(x) for x,d in zip(row,dual))<=int(c) for row,c in zip(gains,cost)):
        dual = exact_cone(-gains,-cost)
    return True, {i:str(v) for i,v in enumerate(dual) if v}


def core(a):
    n=len(a)
    count, labels=connected_components(a, directed=True, connection="strong")
    components=[np.flatnonzero(labels==i).tolist() for i in range(count)]
    terminal=[ids for ids in components if not any(a[i,j] for i in ids for j in range(n) if j not in ids)]
    return min(terminal,key=lambda s:(len(s),s))


def analyze(rows,t):
    n=len(rows)
    a=np.array([[(r>>j)&1 for j in range(n)] for r in rows],dtype=int)
    ids=core(a)
    if len(ids)==1:
        return "sink",{"core":ids}
    a=a[np.ix_(ids,ids)]
    g=matrix(a,t)
    failures=[]
    for v in range(len(a)):
        keep=[i for i in range(len(a)) if i!=v]
        child=g[np.ix_(keep,keep)]
        ok,proof=universal(child,g[keep,v])
        if ok:
            return "deletion",dict(core=ids,vertex=v,prices=proof,p=child_density(child))
        failures.append(proof)
    # Can any selector on any proper child extend? A certificate supported
    # on that child must satisfy all columns on the full terminal component.
    separators=[]
    for v in range(len(a)):
        keep=[i for i in range(len(a)) if i!=v]
        ok,p=supported(g[keep,:])
        if ok:
            return "selective",dict(core=ids,vertex=v,p=p.tolist(),failures=failures)
        separators.append(p.tolist())
    return "full_support_required",dict(core=ids,failures=failures,separators=separators)


def hosts():
    with gzip.open("homotopy_cases.jsonl.gz","rt") as f:
        for line in f:
            rows,group,_=json.loads(line)
            yield rows,group
    for r in (1,2,3,4,5,6,8,10):
        a=np.pad(cycle(3*r+1,r),((0,1),(0,1)))
        a[0,-1]=1
        a[-1,1:2*r+1]=1
        yield packed(a),"one_parent"


if __name__=="__main__":
    counts={}
    first={}
    with gzip.GzipFile("relaxed_deletion_cases.jsonl.gz","wb",mtime=0) as out:
        for i,(rows,group) in enumerate(hosts(),1):
            answers={}
            for t in PARAMETERS:
                method,cert=analyze(rows,t)
                answers[str(t)]=[method,cert]
                for g in ("all",group):
                    counts.setdefault(g,{}).setdefault(str(t),Counter())[method]+=1
                    tag=" ".join((g,str(t),method))
                    if tag not in first or len(rows)<len(first[tag]):
                        first[tag]=rows
            out.write((json.dumps([rows,group,answers],separators=(",",":"))+"\n").encode())
            if i%1000==0: print(i,flush=True)
    Path("relaxed_deletion_summary.json").write_text(json.dumps(dict(counts=counts,first=first),indent=2)+"\n")
