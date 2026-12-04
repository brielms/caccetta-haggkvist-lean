"""Test stationarity of the Fisher successor distribution in each local tournament."""
import gzip
import json
import random
from collections import Counter
from pathlib import Path

import numpy as np
from discover import game, matrices, record, score
from local_classes import adj, bits


def neighborhood(rows):
    a=adj(rows)
    n=len(rows)
    m,l,_,_,_=matrices(a)
    f=np.zeros((n,n),dtype=object)
    d=np.zeros(n,dtype=object)
    for i,row in enumerate(rows):
        ids=list(bits(row))
        if not ids:
            ids=[i]
        s=a[np.ix_(ids,ids)]
        assert len(ids)==1 or np.all(s+s.T+np.eye(len(ids),dtype=int)==1)
        weights=game(s.T-s)[0]
        f[i,ids]=weights
        d[i]=sum(weights)
        f[i,i]-=d[i]
    # x_i is occupation mass divided by the denominator of the i-th transition.
    # Exact stationarity is x F = 0. Recover physical mass p_i = d_i*x_i.
    fields={}
    for name,g in (("S",m),("L",l),("both",np.column_stack((m,l)))):
        scaled=d[:,None]*g
        ensemble=np.column_stack((f,-f,scaled))
        x,opponent,value=game(ensemble)
        p=x*d
        if value>=0:
            assert not any(x@f) and score(p,g)>=0
            fields[name]={"status":"sat","p":p.tolist()}
        else:
            fields[name]={"status":"unsat","game":record((x,opponent,value))}
    # Also test the intersection of the original losing-strategy face with both laws.
    k=a-a.T
    p,w,t=game(np.column_stack((k.T,m,l)))
    fields["losing_and_both"]={"status":"sat" if t>=0 else "unsat","game":record((p,w,t))}
    return fields


if __name__=="__main__":
    with gzip.open("fork_census.jsonl.gz","rt") as source:
        graphs=[line[0] for line in map(json.loads,source)]
    rng=random.Random(84651)
    small=[x for x in graphs if len(x)<=5]
    sample=small+rng.sample([x for x in graphs if len(x)==6],900)
    sample+=rng.sample([x for x in graphs if len(x)==7],2600-len(sample))
    counts=Counter()
    first={}
    with gzip.GzipFile("neighborhood_kernel.jsonl.gz","wb",mtime=0) as out:
        for k,rows in enumerate(sample):
            data=neighborhood(rows)
            for field,r in data.items():
                counts[field+" "+r["status"]]+=1
                if r["status"]=="unsat" and field not in first:
                    first[field]={"rows":rows,**r}
            out.write((json.dumps([rows,data],separators=(",",":"))+"\n").encode())
            if k%500==0:print(k,counts,flush=True)
    Path("neighborhood_summary.json").write_text(json.dumps(dict(counts=counts,first=first),indent=2)+"\n")
