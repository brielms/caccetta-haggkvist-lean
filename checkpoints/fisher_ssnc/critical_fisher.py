"""Stress the global Fisher face on NoOutFork and the continuous missing-arc game."""
import gzip
import json
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from discover import game, matrices, packed, random_graph, record, rng, score
from fractional_hole import continuum, correction
from local_classes import adj


def witnesses(proof):
    return [np.array(p,dtype=object) for p in proof.values()]


def test_fork(rows, proof):
    a=adj(rows)
    k=a-a.T
    m,l=matrices(a)[:2]
    joint=np.column_stack((k.T,m,l))
    for p in witnesses(proof):
        if score(p,joint)>=0:
            return {"status":"sat","method":"archived common density"}
    p,w,t=game(joint)
    return {"status":"sat" if t>=0 else "unsat","method":"joint face","game":record((p,w,t))}


def theta_for_fixed(k,p,x,y):
    cost=k@p
    if any(c<0 for i,c in enumerate(cost) if i not in (x,y)):
        return None
    low,high=Fraction(-1),Fraction(1)
    if p[y]:
        low=max(low,Fraction(-int(cost[x]),int(p[y])))
    elif cost[x]<0:
        return None
    if p[x]:
        high=min(high,Fraction(int(cost[y]),int(p[x])))
    elif cost[y]<0:
        return None
    return min(high,max(low,Fraction(0))) if low<=high else None


def test_hole(rows,proof):
    a=adj(rows)
    k=a-a.T
    l=matrices(a)[1]
    x,y=map(int,np.argwhere(np.triu(1-a-a.T-np.eye(len(a),dtype=int),1))[0])
    for p in witnesses(proof):
        if score(p,l)>=0:
            theta=theta_for_fixed(k,p,x,y)
            if theta is not None:
                return {"status":"sat","method":"archived density","theta":str(theta)}
    p,w,t=game(np.column_stack((k.T,l)))
    if t>=0:
        return {"status":"sat","method":"original Fisher","p":p.tolist()}
    d,e,_=correction(a,x,y)
    r=continuum(k,d,e,l,Fraction(0),False)
    if r["status"]=="unsat":
        r["cut"]=[]
        for i,j in ((x,y),(y,x)):
            d,e,b=correction(a,i,j)
            r["cut"].append(dict(direction=[i,j],block=b,result=continuum(k,d,e,l,Fraction(0),True)))
    return r


def main(family):
    if family=="fork":
        test=test_fork
    else:
        test=test_hole
    counts=Counter()
    first={}
    def entries():
        if family=="random":
            rng.seed(535171)
            rr=random.Random(260054)
            for _ in range(5200):
                n=rr.randint(5,16)
                a=random_graph(n,1)
                x,y=rr.sample(range(n),2)
                a[x,y]=a[y,x]=0
                yield packed(a),{}
        else:
            with gzip.open(f"{family}_census.jsonl.gz","rt") as archive:
                yield from map(json.loads,archive)
    with gzip.GzipFile(f"critical_{family}.jsonl.gz","wb",mtime=0) as output:
        for number,(rows,proof) in enumerate(entries(),1):
            r=test(rows,proof)
            counts[r["status"]]+=1
            counts[r["method"]]+=1
            if number%10000==0:print(family,number,counts,flush=True)
            if r["status"]=="unsat" and ("smallest" not in first or len(rows)<len(first["smallest"]["rows"])):
                first["smallest"]={"rows":rows,**r}
            if r.get("cut"):
                possible=any(t["result"]["status"]=="sat" for t in r["cut"])
                counts["cut rescue" if possible else "both cuts fail"]+=1
                if not possible and ("cuts" not in first or len(rows)<len(first["cuts"]["rows"])):
                    first["cuts"]={"rows":rows,**r}
            output.write((json.dumps([rows,r],separators=(",",":"))+"\n").encode())
    summary=dict(counts=counts,first=first)
    Path(f"critical_{family}.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(family,summary,flush=True)


if __name__=="__main__":
    for family in ("random","fork","hole"):
        main(family)
