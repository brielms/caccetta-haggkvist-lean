"""Falsification of local sink, one-edge completion and near-tournament witness rules."""
import json
import random
from collections import Counter
from pathlib import Path
import numpy as np
from discover import cycle, game, matrices, packed, random_graph, score, substitute
from skew_followup import adj

def forkfree(a):
    for row in a:
        s=np.flatnonzero(row)
        if np.any(np.triu((1-a-a.T)[np.ix_(s,s)],1)):return False
    return True
def safe(a,b,x,y):
    return all(a[x,z] or b[x,z] for z in np.flatnonzero(a[y]))
def run():
    from discover import rng
    rng.seed(14239); r=random.Random(9132)
    c=Counter(); examples={}
    for case in range(3600):
        n=r.randint(4,16);a=random_graph(n,1)
        x,y=r.sample(range(n),2);a[x,y]=a[y,x]=0
        m,l,b,_,_=matrices(a); good=[]; certs=[]
        for u,v in [(x,y),(y,x)]:
            t=a.copy();t[u,v]=1;p=game(t.T-t)[0]
            if safe(a,b,u,v):
                assert score(p,m)>=0
                good.append(score(p,l)>=0)
            certs.append((score(p,m)>=0, score(p,l)>=0))
        assert good
        c["one_missing"]+=1
        c["no_safe_Sullivan"]+=not any(good)
        for i,k in enumerate(("S","L")):
            c["neither_completion_"+k]+=not any(v[i] for v in certs)
        for k,M in [("S",m),("L",l)]:
            val=game(np.column_stack((a.T-a,M)))[2]
            c["no_original_equilibrium_"+k]+=val<0
            if val<0 and k not in examples: examples[k]=dict(rows=packed(a),t=str(val))
        if case<2200:
            a=cycle(n,r.randint(1,(n-1)//2)) if case%2 else random_graph(n,1)
            for _ in range(n*3):
                u,v=r.sample(range(n),2)
                t=a.copy();t[u,v],t[v,u]=r.choice([(0,1),(1,0),(0,0)])
                if forkfree(t):a=t
            m,l,b,_,_=matrices(a)
            c["forkfree"]+=1
            for k,M in [("S",m),("L",l)]:
                val=game(np.column_stack((a.T-a,M)))[2]
                c["no_forkfree_equilibrium_"+k]+=val<0
            # A terminal vertex or a functional cycle of locally dominated successors.
            f=[]
            for u,row in enumerate(a):
                out=np.flatnonzero(row)
                f.append(next((v for v in out if all(v==z or a[z,v] for z in out)),None))
            if not np.all(a.sum(axis=1)>0) or None in f:continue
            seen=[];v=0
            while v not in seen:seen.append(v);v=f[v]
            p=np.zeros(n,dtype=object);p[seen[seen.index(v):]]=1
            assert score(p,m)>=0 and score(p,l)>=0 and score(p,a.T-a)==0
            c["local_sink_orbit"]+=1
    Path("local_rules.json").write_text(json.dumps(dict(counts=c,examples=examples),indent=2))
    print(c,flush=True)
if __name__=="__main__":run()
