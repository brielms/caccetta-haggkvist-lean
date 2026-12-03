"""Cover all triangle-free digraphs through order six for the parameterized skew game."""
import itertools
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
import numpy as np
from discover import cycle, empty, game, matrices, packed, score
from exact_search import parameters

def covered(a):
    m,l,b,_,p=matrices(a); k1,k2,k3=a-a.T,b-b.T,p-p.T
    result={}
    for target,M in [("S",m),("L",l)]:
        for al,be in [(0,0),(-1,-1),(1,0),(0,-1),(-1,0),(-2,0),(-2,-1),
                      (0,1),(1,-1),(2,-2),(-1,2),(1,1),(-3,-2),(2,1)]:
            k=k2+al*k1+be*k3
            mu,_,v=game(np.column_stack((k,M)))
            if v>=0:
                result[target]=dict(alpha=al,beta=be,mu=mu.tolist());break
    if len(result)<2:
        _,other=parameters(packed(a))
        for k in ("S","L"):
            if k not in result: result[k]=other[k]
    return result

def rooted(n,k):
    a=empty(n);a[:k,:k]=cycle(k)
    pairs=[(i,j) for i,j in itertools.combinations(range(n),2) if j>=k]
    outside=list(range(k,n))
    orderings=[[(i+t)%k for i in range(k)]+list(perm) for t in range(k)
               for perm in itertools.permutations(outside)]
    seen=set()
    for direction in itertools.product((-1,0,1),repeat=len(pairs)):
        for (i,j),v in zip(pairs,direction):a[i,j],a[j,i]=int(v==1),int(v==-1)
        if min(a.sum(axis=1))==0 or np.trace(a@a@a):continue
        key=min(tuple(packed(a[np.ix_(indices,indices)])) for indices in orderings)
        if key not in seen:
            seen.add(key);yield key,a

def run():
    import gzip
    counts=Counter(); bad=[]
    # A sink s is covered by the point mass: the K[-1,-1] row at s is
    # -N2[:,s]+A[:,s]+(A²)[:,s], nonnegative. Both neighborhood rows at s are nonnegative.
    with gzip.GzipFile("small_skew.jsonl.gz","wb",mtime=0) as out:
        for n in range(4,7):
            for k in range(4,n+1):
                for key,a in rooted(n,k):
                    result=covered(a); counts[n]+=1
                    if any(result[z].get("status") in ("unsat","unknown") for z in result):
                        bad.append(dict(rows=packed(a),result=result))
                    out.write((json.dumps(dict(rows=packed(a),result=result))+"\n").encode())
        print(counts,"unresolved or negative",len(bad),flush=True)
    Path("small_skew_summary.json").write_text(json.dumps(dict(rooted=counts,exceptions=bad),indent=2))
if __name__=="__main__":run()
