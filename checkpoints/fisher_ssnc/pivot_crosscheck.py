"""Check the reduced one-hole experiment against the original bilinear equations."""
import gzip
import itertools
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np
import z3
from discover import game, matrices, record
from fractional_hole import correction, dot
from local_classes import adj


def direct(a,x,y,corrected,threshold=Fraction(0),limit=3500):
    n=len(a)
    k=a-a.T
    l=matrices(a)[1]
    d,e,b=correction(a,x,y)
    p=z3.Reals(" ".join(f"v{i}" for i in range(n)))
    theta,phi=z3.Reals("t f")
    solver=z3.SolverFor("QF_NRA")
    solver.set(timeout=limit)
    solver.add(theta>=-1,theta<=1,z3.Sum(p)==1,*[v>=0 for v in p])
    if not corrected:solver.add(phi==0)
    for i in range(n):
        losing=dot(k[i],p)+theta*dot(d[i],p)+phi*dot(e[i],p)
        solver.add(losing>=0)
        # This consequence follows by multiplying the skew inequalities by p.
        solver.add(z3.Or(p[i]==0,losing==0))
        solver.add(threshold.denominator*dot(l[:,i],p)>=threshold.numerator)
    return str(solver.check())


def independently_check_profiles():
    profiles=[a for a in itertools.product(range(-1,2),repeat=4)
              if not any(a[i]==-1 and a[(i+1)%4]==1 for i in range(4))]
    def rotations(t):return [t[i:]+t[:i] for i in range(4)]
    def reflect(t):return tuple(-t[-i%4] for i in range(4))
    def key(a,b):
        return max(list(zip(rotations(a),rotations(b)))+list(zip(rotations(reflect(b)),rotations(reflect(a)))))
    pos=[i for i,a in enumerate(profiles) if a.count(1)>a.count(0)]
    neg=[i for i,a in enumerate(profiles) if a.count(-1)>a.count(0)]
    pairs={(i,j):key(profiles[i],profiles[j]) for i in pos for j in neg}
    assert len(set(pairs.values()))==15 and not set(pos)&set(neg)
    recorded=[json.loads(t) for t in Path("native_fast.jsonl").read_text().splitlines()]
    assert len(recorded)==45 and all(r["status"]=="unsat" for r in recorded)
    for pair in sorted(set(pairs.values())):
        conflicts=[0]*len(profiles)
        for (i,j),v in pairs.items():
            if v<pair:
                conflicts[i]|=1<<j
                conflicts[j]|=1<<i
        @lru_cache(None)
        def counts(remaining,available):
            if remaining==0:return 1
            total=0
            while available:
                b=available&-available
                j=b.bit_length()-1
                total+=counts(remaining-1,available&~conflicts[j])
                available^=b
            return total
        i,j=(profiles.index(x) for x in pair)
        mask=(1<<len(profiles))-1
        allowed=mask&~(conflicts[i]|conflicts[j])
        matches=[r for r in recorded if (tuple(r["pos"]),tuple(r["neg"]))==pair]
        assert len(matches)==3
        for r in matches:
            assert r["profiles"]==counts(r["n"]-6,allowed)
    return {n:sum(r["profiles"] for r in recorded if r["n"]==n) for n in (9,10,11)}


def fork_single_completion():
    # C4 with one vertex replaced by a cyclic triangle.
    a=adj([10,12,9,16,32,7])
    m,l=matrices(a)[:2]
    missing=list(zip(*np.where(np.triu(1-a-a.T-np.eye(6,dtype=int),1))))
    assert len(missing)==4
    results=[]
    for mask in range(1<<len(missing)):
        t=a.copy()
        for i,(u,v) in enumerate(missing):
            if mask>>i&1:u,v=v,u
            t[u,v]=1
        results.append([str(game(np.column_stack((t.T-t,h)))[2]) for h in (m,l)])
    assert all(Fraction(x)<0 for r in results for x in r)
    return dict(rows=[10,12,9,16,32,7],completions=results)


if __name__=="__main__":
    report=dict(profiles=independently_check_profiles(),single_completion=fork_single_completion())
    with gzip.open("critical_hole.jsonl.gz","rt") as stream:
        bad=[r for r in map(json.loads,stream) if r[1]["status"]=="unsat"]
    small=bad[0][0]
    a=adj(small)
    x,y=map(int,np.argwhere(np.triu(1-a-a.T-np.eye(len(a),dtype=int),1))[0])
    l=matrices(a)[1]
    report["smallest"]=dict(rows=small,hole=[x,y],sullivan=record(game(l)),counts=Counter(len(r[0]) for r in bad),
                            direct=[direct(a,x,y,False,limit=60000),direct(a,x,y,True,limit=60000),
                                    direct(a,y,x,True,limit=60000)])
    report["crosscheck"]=[]
    for rows,r in bad:
        a=adj(rows)
        x,y=map(int,np.argwhere(np.triu(1-a-a.T-np.eye(len(a),dtype=int),1))[0])
        outcomes=[direct(a,x,y,False),direct(a,x,y,True),direct(a,y,x,True)]
        expected=["unsat",*[m["result"]["status"] for m in r["cut"]]]
        assert all(s==e or s=="unknown" for s,e in zip(outcomes,expected))
        report["crosscheck"].append(dict(rows=rows,results=outcomes))
    Path("pivot_crosscheck.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report["profiles"],report["smallest"],Counter(s for r in report["crosscheck"] for s in r["results"]))
