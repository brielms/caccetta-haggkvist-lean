"""Enumerate hereditary local out-tournaments and one-hole orientations up to isomorphism."""
import gzip
import json
import os
import random
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np
import pynauty
from discover import game, matrices, packed, random_graph, rng, score


def adj(rows):
    return np.array([[(m >> j)&1 for j in range(len(rows))] for m in rows],dtype=int)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def canonical(rows):
    return pynauty.certificate(pynauty.Graph(len(rows),directed=True,
        adjacency_dict={i:list(bits(row)) for i,row in enumerate(rows)}))


def extend(rows, family):
    n=len(rows)
    full=(1<<n)-1
    adjmask=[row|sum(1<<j for j in range(n) if rows[j]>>i&1) for i,row in enumerate(rows)]
    for out in range(1<<n):
        if family=="fork" and any(out & ~(adjmask[i]|(1<<i)) for i in bits(out)):
            continue
        rest=full^out
        missing=rest if family=="fork" else 0
        while True:
            incoming=rest^missing
            if family=="hole" or all(not(rows[i]&missing) for i in bits(incoming)):
                yield tuple(row|((1<<n) if incoming>>i&1 else 0) for i,row in enumerate(rows))+(out,)
            if missing==0:break
            missing=(missing-1)&rest


def outcome(rows):
    a=adj(rows); m,l,b,_,_=matrices(a)
    n=len(a)
    known=[np.ones(n,dtype=object)]
    if min(a.sum(axis=1))==0:
        v=np.zeros(n,dtype=object);v[np.argmin(a.sum(axis=1))]=1;known.insert(0,v)
    result={}
    for k,target in [("S",m),("L",l)]:
        p=next((v for v in known if score(v,target)>=0),None)
        if p is None:
            p,w,t=game(target)
            if t<0:result[k]={"negative":str(t),"p":p.tolist(),"w":w.tolist()};continue
            known.append(p)
        result[k]=p.tolist()
    return rows, result


def census(family,maximum):
    level=[(0,)] if family=="fork" else [(0,0)]
    stats={}
    with gzip.GzipFile(f"{family}_census.jsonl.gz","wb",mtime=0) as file, ProcessPoolExecutor(
            max_workers=min(4,len(os.sched_getaffinity(0)))) as pool:
        while level:
            n=len(level[0]);count=Counter()
            for rows,proof in pool.map(outcome,level,chunksize=48):
                count["graphs"]+=1
                for k,v in proof.items():
                    count[k+"_fail"]+=int(isinstance(v,dict))
                file.write((json.dumps([rows,proof],separators=(",",":"))+"\n").encode())
            stats[n]=dict(count)
            Path(f"{family}_census.json").write_text(json.dumps(stats,indent=2))
            print(family,n,count,flush=True)
            if n==maximum:break
            representatives={}
            for rows in level:
                for new in extend(rows,family):
                    key=canonical(new)
                    if key not in representatives:representatives[key]=new
            level=list(representatives.values())


def direct_one_hole():
    # Work only on the three induced proper tournaments and the two endpoint atoms.
    rr=random.Random(7823);rng.seed(9853)
    count=Counter();example=None
    for _ in range(2600):
        n=rr.randint(5,16);a=random_graph(n,1)
        x,y=rr.sample(range(n),2);a[x,y]=a[y,x]=0
        l=matrices(a)[1]
        strategies=[]
        for removed in [(x,y),(x,),(y,)]:
            index=[i for i in range(n) if i not in removed]
            h=a[np.ix_(index,index)]
            p=np.zeros(n,dtype=object)
            p[index]=game(h.T-h)[0];strategies.append(p)
        for v in (x,y):
            p=np.zeros(n,dtype=object);p[v]=1;strategies.append(p)
        test=np.array([p@l for p in strategies],dtype=object)
        value=game(test)
        count["faces"]+=1
        count["single_fails"]+=max(score(p,l) for p in strategies)<0
        if value[2]<0:
            count["restricted_fails"]+=1
            if example is None or n<len(example["rows"]):
                p,w,t=game(l);sep=value[1]
                example=dict(rows=packed(a),hole=[x,y],separator=sep.tolist(),
                             restricted_slacks=[str(Fraction(v@l@sep,sum(v)*sum(sep))) for v in strategies],
                             unrestricted=dict(p=p.tolist(),w=w.tolist(),t=str(t)))
    Path("direct_one_hole.json").write_text(json.dumps(dict(counts=count,example=example),indent=2))
    print(count,flush=True)


if __name__=="__main__":
    import sys
    if len(sys.argv)>1 and sys.argv[1]=="direct":direct_one_hole()
    elif len(sys.argv)>1:census(sys.argv[1],int(sys.argv[2]))
    else:
        direct_one_hole()
        census("hole",7)
        census("fork",7)
