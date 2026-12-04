"""Run the maximum quadratic entropy deletion selector on the sink-pruned benchmark."""
import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
import z3
from scipy.optimize import minimize, linprog
from relaxed_deletion import matrix


def entropy(g):
    """Return the unique minimum-norm feasible child density and exact KKT multipliers."""
    n = len(g)
    uniform = [Fraction(1,n)] * n
    if min(g.sum(axis=0)) >= 0:
        return uniform, [Fraction(0)] * n, Fraction(1,n)
    start = linprog([0]*n,A_ub=-g.T,b_ub=np.zeros(n),A_eq=[np.ones(n)],b_eq=[1])
    assert start.success
    estimated = minimize(lambda x: x@x/2,start.x,jac=lambda x:x,method="SLSQP",
        bounds=[(0,1)]*n,constraints=[
            {"type":"eq","fun":lambda x:x.sum()-1,"jac":lambda x:np.ones(n)},
            {"type":"ineq","fun":lambda x:x@g,"jac":lambda x:g.T}],
        options={"ftol":1e-12,"maxiter":240})
    p = [z3.Real(f"p{i}") for i in range(n)]
    y = [z3.Real(f"y{i}") for i in range(n)]
    c = z3.Real("c")
    sums = [z3.Sum([int(a)*x for a,x in zip(row,p)]) for row in g.T]
    slack = [q-c-z3.Sum([int(a)*x for a,x in zip(row,y)]) for q,row in zip(p,g)]
    s = z3.SolverFor("QF_LRA")
    s.add(z3.Sum(p)==1,*[x>=0 for x in p+y+sums+slack])
    for a,b in zip(p,slack):
        s.add(z3.Or(a==0,b==0))
    for a,b in zip(sums,y):
        s.add(z3.Or(a==0,b==0))
    s.push()
    for a,b,val in zip(p,slack,estimated.x):
        s.add(a==0 if val<1e-7 else b==0)
    for a,b,val in zip(sums,y,estimated.x@g):
        s.add(a==0 if val<1e-7 else b==0)
    if s.check()!=z3.sat:
        s.pop()
        assert s.check()==z3.sat
    m=s.model()
    def val(a):return m.eval(a,model_completion=True).as_fraction()
    q,prices,offset=[val(a) for a in p],[val(a) for a in y],val(c)
    pg=np.array(q,dtype=object)@g
    d=np.array(q,dtype=object)-offset-g@np.array(prices,dtype=object)
    assert sum(q)==1 and min(q)>=0 and min(prices)>=0 and min(pg)>=0 and min(d)>=0
    assert all(a*b==0 for a,b in zip(q,d)) and all(a*b==0 for a,b in zip(prices,pg))
    return q,prices,offset


def run():
    counts={}
    with gzip.open("relaxed_deletion_cases.jsonl.gz","rt") as inp, gzip.GzipFile(
            "relaxed_entropy_cases.jsonl.gz","wb",mtime=0) as out:
        for line in inp:
            rows,group,results=json.loads(line)
            a=np.array([[(r>>i)&1 for i in range(len(rows))] for r in rows],dtype=int)
            details={}
            for t,(method,cert) in results.items():
                if method=="selective":
                    ids=cert["core"]
                    g=matrix(a[np.ix_(ids,ids)],Fraction(t))
                    vertices=[cert["vertex"]]+[i for i in range(len(g)) if i!=cert["vertex"]]
                    method="entropy_blocked"
                    tested=[]
                    for v in vertices:
                        keep=[i for i in range(len(g)) if i!=v]
                        q,prices,offset=entropy(g[np.ix_(keep,keep)])
                        new=sum(p*int(a) for p,a in zip(q,g[keep,v]))
                        tested.append([v,list(map(str,q)),list(map(str,prices)),str(offset)])
                        if new>=0:
                            method="entropy_extends"
                            break
                    details[t]=tested
                counts.setdefault(t,Counter())[method]+=1
            if details:
                out.write((json.dumps([rows,group,details],separators=(",",":"))+"\n").encode())
    Path("relaxed_entropy_summary.json").write_text(json.dumps(counts,indent=2)+"\n")
    print(counts,flush=True)


if __name__=="__main__":
    run()
