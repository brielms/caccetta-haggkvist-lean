"""Test the one-hole hull exactly and stress the missing-star and local-sink theorems."""
import json
import random
from fractions import Fraction
from collections import Counter
from pathlib import Path
import numpy as np
from discover import cycle, game, matrices, packed, random_graph, score
from local_rules import safe

def segment(p,q,M):
    a=[Fraction(x,sum(p)) for x in p@M];b=[Fraction(x,sum(q)) for x in q@M]
    lo,hi=Fraction(0),Fraction(1)
    for x,y in zip(a,b):
        if y>x: lo=max(lo,-x/(y-x))
        elif y<x: hi=min(hi,x/(x-y))
        elif x<0:return None
    return lo if lo<=hi else None

def run():
    from discover import rng
    rng.seed(81027)
    r=random.Random(1081); count=Counter(); examples={}
    for case in range(2600):
        n=r.randint(5,16); a=random_graph(n,1)
        x,y=r.sample(range(n),2);a[x,y]=a[y,x]=0
        m,l=matrices(a)[:2]
        ps=[]
        for u,v in [(x,y),(y,x)]:
            t=a.copy();t[u,v]=1;ps.append(game(t.T-t)[0])
        for name,M in [('S',m),('L',l)]:
            mix=segment(*ps,M)
            count['one_missing_hull_'+name+'_fails']+=mix is None
            if mix is None and (name not in examples or n<len(examples[name]['rows'])):
                p,w,t=game(M)
                examples[name]=dict(rows=packed(a),hole=[x,y],strategies=[u.tolist() for u in ps],
                    columns=[[str(Fraction(v,sum(u))) for v in u@M] for u in ps],
                    unrestricted=dict(p=p.tolist(),w=w.tolist(),t=str(t)))
        for z in r.sample([z for z in range(n) if z!=x],r.randint(1,n-1)):
            a[x,z]=a[z,x]=0
        m,l,b,_,_=matrices(a); T=a.copy()
        for z in range(n):
            if z==x or a[x,z] or a[z,x]:continue
            if safe(a,b,x,z):T[x,z]=1
            else:
                assert safe(a,b,z,x);T[z,x]=1
        p=game(T.T-T)[0];assert score(p,m)>=0
        count['missing_star']+=1
        k=r.randint(1,(n-1)//2)
        a=cycle(n,k)
        # Deleting a subset of vertices keeps clockwise out-neighborhoods transitive.
        keep=sorted(r.sample(range(n),r.randint(4,n)));a=a[np.ix_(keep,keep)]
        m,l=matrices(a)[:2]
        if min(a.sum(axis=1))==0:
            p=np.zeros(len(a),dtype=object);p[np.argmin(a.sum(axis=1))]=1
        else:
            f=[]
            for row in a:
                ss=np.flatnonzero(row)
                f.append(next(v for v in ss if all(z==v or a[z,v] for z in ss)))
            path=[];v=0
            while v not in path:path.append(v);v=f[v]
            p=np.zeros(len(a),dtype=object);p[path[path.index(v):]]=1
        assert score(p,m)>=0 and score(p,l)>=0
        count['dominated_head_or_sink']+=1
    Path('star_sweep.json').write_text(json.dumps(dict(counts=count,examples=examples),indent=2))
    print(count,flush=True)
if __name__=='__main__':run()
