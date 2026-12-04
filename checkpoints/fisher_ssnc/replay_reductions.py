"""Replay the order-8/9 and relaxed-deletion certificates with standard-library arithmetic.

Run from this directory. No LP solver or Colab session is needed.
"""
import gzip
import json
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def records(name):
    with gzip.open(name + ".jsonl.gz", "rt") as stream:
        for line in stream:
            yield json.loads(line)


def vertices(rows):
    return range(len(rows))


def arc(rows, i, j):
    return (rows[i] >> j) & 1


def restrict(rows, ids):
    return [sum(arc(rows,i,j) << k for k,j in enumerate(ids)) for i in ids]


def integers(values):
    q = list(map(Fraction,values))
    scale = math.lcm(*(x.denominator for x in q))
    return [int(x*scale) for x in q],scale


def columns_left(p, g):
    return [sum(a*b for a,b in zip(p,col,strict=True)) for col in zip(*g)]


def normalized(p):
    assert min(p)>=0 and sum(p)>0


def gain(rows,t):
    k,d=t.numerator,t.denominator
    return [[d*int(i!=j)-(2*d+k)*arc(rows,i,j)-(d-k)*arc(rows,j,i)
             for j in vertices(rows)] for i in vertices(rows)]


def triangle_free(rows):
    return all(not arc(rows,i,i) and all(not arc(rows,j,i) and not (rows[j] & sum(
        arc(rows,k,i)<<k for k in vertices(rows))) for j in vertices(rows) if arc(rows,i,j))
        for i in vertices(rows))


def is_terminal(rows,ids):
    assert ids and len(set(ids))==len(ids)
    assert all(j in ids or not arc(rows,i,j) for i in ids for j in vertices(rows))
    for direction in (False,True):
        reached={ids[0]}
        frontier=list(reached)
        while frontier:
            i=frontier.pop()
            for j in ids:
                if j not in reached and (arc(rows,j,i) if direction else arc(rows,i,j)):
                    reached.add(j)
                    frontier.append(j)
        assert reached==set(ids)


def point_weights(g,p):
    normalized(p)
    assert min(columns_left(p,g))>=0


def price_check(g,cost,prices):
    ids=list(map(int,prices))
    assert all(0<=j<len(g[0]) for j in ids)
    y,scale=integers(prices.values())
    assert all(q>=0 for q in y)
    for row,target in zip(g,cost,strict=True):
        assert sum(q*row[k] for k,q in zip(ids,y))<=scale*target


def deleted(g,v):
    kept=[j for j in range(len(g)) if j!=v]
    return [[g[i][j] for j in kept] for i in kept],[g[i][v] for i in kept]


def separated(g,v,w):
    normalized(w)
    assert max(sum(a*b for a,b in zip(w,row,strict=True)) for i,row in enumerate(g) if i!=v)<0


@lru_cache(None)
def tight_density(rows):
    """Solve (I+3A^T)x=1 over Q and check both endpoint games in both directions."""
    n=len(rows)
    aug=[[Fraction(int(i==j)+3*arc(rows,j,i)) for j in range(n)]+[Fraction(1)] for i in range(n)]
    for j in range(n):
        k=next(i for i in range(j,n) if aug[i][j])
        aug[k],aug[j]=aug[j],aug[k]
        pivot=aug[j][j]
        aug[j]=[x/pivot for x in aug[j]]
        for i in range(n):
            if i!=j and aug[i][j]:
                scale=aug[i][j]
                aug[i]=[x-scale*y for x,y in zip(aug[i],aug[j],strict=True)]
    p=[row[-1] for row in aug]
    assert min(p)>0 and sum(p)==1
    for t in (0,1):
        g=gain(rows,Fraction(t))
        assert not any(columns_left(p,g)) and not any(columns_left(p,zip(*g)))
    return p


def check_grid(rows,group,tests,entropy_cases,interval_cases,stats):
    assert triangle_free(rows)
    ids=tests["0"][1]["core"]
    is_terminal(rows,ids)
    h=restrict(rows,ids)
    for t,(method,cert) in tests.items():
        assert ids==cert["core"]
        g=gain(h,Fraction(t))
        if method=="sink":
            assert len(ids)==1
        elif method=="deletion":
            child,cost=deleted(g,cert["vertex"])
            price_check(child,cost,cert["prices"])
            point_weights(child,cert["p"])
            assert sum(x*y for x,y in zip(cert["p"],cost,strict=True))>=0
        else:
            assert len(cert["failures"])==len(g)
            for v,p in enumerate(cert["failures"]):
                sub,cost=deleted(g,v)
                point_weights(sub,p)
                assert sum(a*b for a,b in zip(p,cost,strict=True))<0
            if method=="full_support_required":
                assert len(cert["separators"])==len(g)
                for v,w in enumerate(cert["separators"]):separated(g,v,w)
            else:
                assert method=="selective"
                p=cert["p"][:]
                p.insert(cert["vertex"],0)
                point_weights(g,p)
                wins=False
                tried=set()
                for v,q,prices,c in entropy_cases[t]:
                    assert v not in tried and not wins
                    tried.add(v)
                    q=list(map(Fraction,q))
                    prices=list(map(Fraction,prices))
                    sub,cost=deleted(g,v)
                    qg=columns_left(q,sub)
                    slack=[x-Fraction(c)-sum(Fraction(k)*y for k,y in zip(row,prices,strict=True))
                           for x,row in zip(q,sub,strict=True)]
                    assert sum(q)==1 and min(q)>=0 and min(qg)>=0
                    assert min(prices)>=0 and min(slack)>=0
                    assert all(x*y==0 for x,y in zip(q,slack,strict=True))
                    assert all(x*y==0 for x,y in zip(qg,prices,strict=True))
                    wins=sum(x*y for x,y in zip(q,cost,strict=True))>=0
                assert wins or len(tried)==len(g)
                method="entropy_extends" if wins else "entropy_blocked"
        stats.setdefault(t,Counter())[method]+=1
    if len(h)==1:
        assert interval_cases is None
        return "sink"
    child_ids,key,pieces=interval_cases
    assert ids==child_ids and pieces
    last=Fraction(0)
    for lo,hi,cert in pieces:
        lo,hi=Fraction(lo),Fraction(hi)
        assert last==lo<hi<=1
        last=hi
        g0,g1=gain(h,lo),gain(h,hi)
        if key=="full_support":
            tight_density(tuple(h))
            assert len(cert)==len(g0)
            for v,w in enumerate(cert):
                separated(g0,v,w)
                separated(g1,v,w)
        else:
            assert key=="proper_support"
            a,b=cert["ends"] if isinstance(cert,dict) else (cert,cert)
            point_weights(g0,a)
            point_weights(g1,b)
            assert any(x==y==0 for x,y in zip(a,b,strict=True))
            if isinstance(cert,dict):
                cross=[x*lo.denominator+y*hi.denominator for x,y in zip(
                    columns_left(a,g1),columns_left(b,g0),strict=True)]
                assert min(cross)>=0
    assert last==1
    return key


def forkfree(rows):
    return all(arc(rows,j,k) or arc(rows,k,j) for u in vertices(rows)
        for j in vertices(rows) if arc(rows,u,j) for k in range(j) if arc(rows,u,k))


def prime(rows):
    full=(1<<len(rows))-1
    rev=[sum(arc(rows,j,i)<<j for j in vertices(rows)) for i in vertices(rows)]
    for mask in range(1,full):
        if mask.bit_count()<2: continue
        outside=full ^ mask
        while outside:
            bit=outside & -outside
            i=bit.bit_length()-1
            if (rows[i]&mask) not in (0,mask) or (rev[i]&mask) not in (0,mask):
                break
            outside ^= bit
        else:
            return False
    return True


def joint(rows):
    n=len(rows)
    two=[0]*n
    for i in vertices(rows):
        for k in vertices(rows):
            if arc(rows,i,k):two[i] |= rows[k]
        two[i] &= ~((1<<i)|rows[i])
    return [[arc(rows,j,i)-arc(rows,i,j) for j in vertices(rows)]
            +[arc(two,i,j)-arc(rows,i,j) for j in vertices(rows)] for i in vertices(rows)]


def fork_archive(name,local,densities):
    counts=Counter()
    for rows,method,cert in records(name):
        n=len(rows)
        assert all(not arc(rows,i,i) and all(not arc(rows,i,j) or not arc(rows,j,i)
                   for j in vertices(rows)) for i in vertices(rows))
        assert forkfree(rows) and prime(rows)
        is_terminal(rows,list(vertices(rows)))
        if local:
            rev=[sum(arc(rows,j,i)<<j for j in vertices(rows)) for i in vertices(rows)]
            assert forkfree(rev)
        assert method=="universal_deletion"
        v=cert["z"]
        keep=[i for i in vertices(rows) if i!=v]
        child=joint(restrict(rows,keep))
        g=joint(rows)
        p=next(densities)
        point_weights(child,p)
        point_weights(g,p[:v]+[0]+p[v:])
        for k,prices in enumerate(cert["multipliers"]):
            price_check(child,[g[i][v+k*n] for i in keep],prices)
        counts[n]+=1
    return counts


def benchmark():
    for rows,group,_ in records("homotopy_cases"):
        yield rows,group
    for r in (1,2,3,4,5,6,8,10):
        n=3*r+1
        rows=[sum(1<<((i+j)%n) for j in range(1,r+1)) for i in range(n)]
        rows[0] |= 1<<n
        rows.append(sum(1<<i for i in range(1,2*r+1)))
        yield rows,"one_parent"


def small_local_counts():
    counts=Counter()
    for rows,_ in records("fork_census"):
        n=len(rows)
        if n<3: continue
        rev=[sum(arc(rows,j,i)<<j for j in vertices(rows)) for i in vertices(rows)]
        full=(1<<n)-1
        if any((rows[i]|rev[i]|(1<<i))!=full for i in vertices(rows)) and forkfree(rev):
            counts[n]+=1
    return counts


def run():
    ms=Path("relaxed_entropy_summary.json")
    entropy=iter(records("relaxed_entropy_cases"))
    intervals=iter(records("relaxed_interval_cases"))
    stats,coverage={},Counter()
    full_hosts=0
    for (rows,group,tests),host in zip(records("relaxed_deletion_cases"),benchmark(),strict=True):
        assert (rows,group)==host
        if any(m=="selective" for m,_ in tests.values()):
            r,g,details=next(entropy)
            assert (r,g)==(rows,group)
        else:
            details={}
        if tests["0"][0]=="sink":
            segments=None
        else:
            r,g,*segments=next(intervals)
            assert (r,g)==(rows,group)
        key=check_grid(rows,group,tests,details,segments,stats)
        coverage[key]+=1
        if (key=="full_support" and len(tests["0"][1]["core"])==len(rows)) or len(rows)==1:
            full_hosts+=1
        if segments and any(isinstance(p[2],dict) for p in segments[2]):coverage["affine_proper"]+=1
        if segments and len(segments[2])>1:coverage[key+"_partitioned"]+=1
    assert next(entropy,None) is None and next(intervals,None) is None
    assert stats==json.loads(ms.read_text())
    assert coverage==json.loads(Path("relaxed_interval_summary.json").read_text())
    print("Relaxed costs",coverage,"Full-support original hosts",full_hosts,flush=True)
    densities=iter(records("prime_child_densities"))
    sampled=fork_archive("prime_fork_cases",False,densities)
    local=fork_archive("local_prime_cases",True,densities)
    assert next(densities,None) is None
    assert sampled=={int(n):g["counts"]["universal_deletion"] for n,g in
        json.loads(Path("prime_fork_search.json").read_text()).items()}
    assert local=={int(n):g["universal_deletion"] for n,g in
        json.loads(Path("local_prime_summary.json").read_text())["counts"].items() if g.get("universal_deletion")}
    census=json.loads(Path("local_prime_summary.json").read_text())["counts"]
    assert small_local_counts()=={n:census[str(n)]["all"] for n in range(3,8)}
    print("Prime one-sided sample",sampled,"Local tournament census",local,flush=True)


if __name__=="__main__":
    run()
