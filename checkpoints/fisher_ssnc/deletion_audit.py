"""Measure the exact one-arc matrix change and payoff-column deletion reductions."""
import gzip
import itertools
import json
import os
import random
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from discover import game, matrices, packed, random_graph, rng
from local_classes import adj


def deletion(rows):
    a=adj(rows); n=len(rows);m,l,b,_,_=matrices(a)
    known=[False,False]
    for v in range(n):
        ids=[i for i in range(n) if i!=v]
        if not ids:continue
        child=matrices(a[np.ix_(ids,ids)])
        for j,target in enumerate([m,l]):
            # A child target column is bounded by the newly added target on all retained rows.
            known[j] |= bool(np.any(np.all(child[j] <= target[ids,v,None],axis=0)))
    circlelike=all(not np.any(row) or any(all(w==z or a[w,z] for w in np.flatnonzero(row))
                                          for z in np.flatnonzero(row)) for row in a)
    terminal=not bool(np.min(a.sum(axis=1)))
    cyclic=bool(np.all(b>=a.T))
    tournament=np.all((a+a.T+np.eye(n))==1)
    # Direct structural tests on the host; smaller closed or modular pieces are accounted separately.
    return [n, bool(tournament),terminal,circlelike,cyclic,*known]


def rank_audit():
    rng.seed(732724);r=random.Random(192);count=Counter(); example=None
    for _ in range(2200):
        n=r.randint(5,14);t=random_graph(n,1)
        u,v=r.sample(range(n),2)
        if not t[u,v]:u,v=v,u
        a=t.copy();a[u,v]=0
        both=zip(matrices(a)[:2],matrices(t)[:2])
        for c,(d,old) in enumerate(both):
            change=d-old
            off=change.copy();off[u,:]=0;off[:,v]=0
            cross=np.zeros_like(a);cross[v,u]=-c
            assert np.array_equal(off,cross)
            rnk=int(np.linalg.matrix_rank(change))
            count[f"c{c}_rank{rnk}"]+=1
            if c==1 and rnk==3 and (example is None or n<len(example["rows"])):
                for i,j in itertools.product(itertools.combinations(range(n),3),repeat=2):
                    minor=change[np.ix_(i,j)].tolist()
                    x,y,z=minor
                    det=x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0])
                    if det:
                        example=dict(rows=packed(t),removed=[u,v],row_indices=i,col_indices=j,minor=minor,det=det)
                        break
    return dict(histogram=count,rank_three=example)


if __name__=="__main__":
    result={"rank":rank_audit()}
    for family in ("fork","hole"):
        # The complete through-seven archives are available independently of later extensions.
        with gzip.open(f"{family}_census.jsonl.gz","rt") as f:
            rows=[x[0] for x in map(json.loads,f) if len(x[0])<=7]
        counts=Counter()
        with ProcessPoolExecutor(max_workers=min(4,len(os.sched_getaffinity(0)))) as pool:
            for n,tourn,sink,local,cyclic,ds,dl in pool.map(deletion,rows,chunksize=96):
                counts["graphs"]+=1
                counts["S_column_lift"]+=ds
                counts["L_column_lift"]+=dl
                counts["S_outside_these_four_tests"]+=not(tourn or sink or local or cyclic or ds)
                counts["L_outside_these_four_tests"]+=not(tourn or sink or local or cyclic or dl)
        result[family]=counts
    Path("deletion_audit.json").write_text(json.dumps(result,indent=2))
    print(result,flush=True)
