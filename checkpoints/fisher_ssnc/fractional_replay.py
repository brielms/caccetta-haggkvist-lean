"""Replay positive fractional-hole witnesses with Python integer neighborhood sums."""
import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from pivot_replay import masks


def entries(path):
    with gzip.open(path,"rt") as stream:
        yield from map(json.loads,stream)


def verify(rows,p,theta,phi=0,block=(),hole=None,threshold=0):
    incoming,missing,second=masks(rows)
    if hole is None:
        x=next(i for i,m in enumerate(missing) if m)
        hole=x,missing[x].bit_length()-1
    x,y=hole
    if not (-1<=theta<=1 and all(x>=0 for x in p) and sum(p)>0):
        return False
    def mass(mask):
        return sum(x for i,x in enumerate(p) if (mask>>i)&1)
    for v in range(len(rows)):
        out,inn=mass(rows[v]),mass(incoming[v])
        ks=out-inn
        if v==x:ks+=theta*p[y]
        if v==y:ks-=theta*p[x]+phi*sum(p[i] for i in block)
        if v in block:ks+=phi*p[y]
        hit=sum(p[i] for i,r in enumerate(second) if r>>v&1)
        if ks<0 or (hit+out-2*inn)<threshold*sum(p):return False
    return True


def unpack(r):
    return list(map(Fraction,r["p"])),*[Fraction(x) for x in r["parameters"]]


if __name__=="__main__":
    counts=Counter()
    for family in ("hole","random"):
        artifact=entries(f"critical_{family}.jsonl.gz")
        if family=="hole":
            iterator=zip(artifact,entries("hole_census.jsonl.gz"),strict=True)
        else:iterator=((a,(a[0],{})) for a in artifact)
        for (rows,r),(same,arch) in iterator:
            assert rows==same
            if r["status"]=="unsat":
                for g in r["cut"]:
                    item=g["result"]
                    if item["status"]=="sat":
                        p,t,f=unpack(item)
                        assert verify(rows,p,t,f,g["block"],g["direction"])
                continue
            if r["method"]=="archived density":
                t=Fraction(r["theta"])
                assert any(verify(rows,p,t) for p in arch.values())
            elif r["method"]=="original Fisher":
                assert verify(rows,r["p"],0)
            else:
                p,t,f=unpack(r)
                assert not f and verify(rows,p,t)
            counts[family]+=1
    for line in Path("fractional_hole.jsonl").read_text().splitlines():
        r=json.loads(line)
        rows=r["rows"]
        t=r["games"]["theta"]["feasible"]
        if t["method"]=="selected optimum":
            p=r["optimum"]["p"]
            theta,phi=map(Fraction,t["parameters"])
        else:p,theta,phi=unpack(t)
        assert verify(rows,p,theta,phi,hole=r["hole"])
        p=r["optimum"]["p"]
        w=r["optimum"]["w"]
        incoming,_,second=masks(rows)
        n=len(rows)
        l=[[(second[i]>>j&1)+(incoming[i]>>j&1)-2*(rows[i]>>j&1) for j in range(n)] for i in range(n)]
        margin=Fraction(r["optimum"]["t"])
        assert margin==Fraction(min(sum(p[i]*l[i][j] for i in range(n)) for j in range(n)),sum(p))
        assert margin==Fraction(max(sum(w[j]*l[i][j] for j in range(n)) for i in range(n)),sum(w))
        counts["selected cases"]+=1
    Path("fractional_replay.json").write_text(json.dumps(counts,indent=2)+"\n")
    print(counts)
