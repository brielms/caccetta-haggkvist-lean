"""Extend four-label profiles to selected five-label palettes, with conditional square tests."""
import argparse
from collections import defaultdict
from itertools import permutations
from math import prod

import numpy as np
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack
from root_budget_flags import rooted_flag, sample_types, system
from pair_moments import moments
from sdp_factors import separate


def restrict(col,graph,ids):
    k=len(col); colors=tuple(col[i] for i in ids); l=len(ids)
    bits=sum(((graph>>(k*i+j))&1)<<(l*a+b) for a,i in enumerate(ids) for b,j in enumerate(ids))
    return colors,bits


def extension(n,d,h,cores):
    z=n-d-h-1; sizes=[d,0,z,h]; colors=[0,2,3]
    palettes={tuple(sorted((*core,c))) for core in cores for c in colors}
    four=list(sample_types(4,sizes)); five=list(sample_types(5,sizes,palettes=palettes))
    print(f"four={len(four)} five={len(five)} palettes={len(palettes)}",flush=True)
    four_id={}
    for i,(col,graph) in enumerate(four):
        for p in permutations(range(4)):
            colors_p,bits=restrict(col,graph,p)
            if colors_p==col:four_id[col,bits]=i
    rows=[defaultdict(lambda:defaultdict(int)) for _ in range(2)]
    triples=defaultdict(lambda:([],[],[]))
    off=len(four)
    for j,(col,g) in enumerate(five,off):
        def arc(i,t):return g>>(5*i+t)&1
        def mode(i,t):return arc(i,t)+2*arc(t,i)
        for i in range(5):
            ids=tuple(l for l in range(5) if l!=i)
            p,bits=restrict(col,g,ids)
            idx=four_id[p,bits]
            key=("marginal",col,idx)
            rows[0][key][j]+=1
            rows[0][key][idx]=-(sizes[col[i]]-p.count(col[i]))
            if p not in cores:continue
            for u in ids:
                fixed=(u,*(l for l in ids if l!=u))
                flag=rooted_flag(*restrict(col,g,fixed))
                # A four-set appears once for each of its n-5 possible fifth labels.
                m=n-5
                out=sum(arc(u,l) for l in ids)+m*arc(u,i)
                inc=sum(arc(l,u) for l in ids)+m*arc(i,u)
                rows[0]["degree",flag][j]+=out+int(col[u]==3)-d
                rows[1]["incoming",flag][j]+=inc+int(col[u]==0)-h
                for color in colors:
                    value=sizes[color]-sum(col[l]==color for l in ids)-m*(col[i]==color)
                    rows[0]["colors",flag,color][j]+=value
                for color in (0,2):
                    if not any(col[l]==color and arc(u,l) for l in ids) and not (
                            col[u]==0 and ((color==0 and d>z) or (color==2 and d>sizes[0]-1))):
                        continue
                    population=z if color==0 else z+h-d
                    in_cols=(0,2) if color==0 else (2,3)
                    def cost(l):
                        return 2*(col[l]==color)*arc(u,l)+3*(col[l] in in_cols)*arc(l,u)
                    correction=(1 if col[u]==3 else 4) if color==0 else (1 if col[u]==0 else 4)
                    rows[1]["budget",flag,color][j]+=sum(cost(l) for l in ids)+m*cost(i)+correction-3*population
        for fixed in permutations(range(5),3):
            p,bits=restrict(col,g,fixed)
            if tuple(sorted(p))!=p:continue
            x,y=(l for l in range(5) if l not in fixed)
            c=col[x]
            if col[y]!=c:continue
            m=sizes[c]-p.count(c)
            a,b=(sum(mode(u,t)*3**k for k,u in enumerate(fixed)) for t in (x,y))
            rr,cc,vv=triples[p,bits,c]
            rr.extend((27*a+a,27*b+b,27*a+b,27*b+a));cc.extend([j]*4)
            vv.extend((1,1,m-1,m-1))
    count=off+len(five)
    def matrix(family):
        r=[];c=[];v=[]
        for i,values in enumerate(family.values()):
            for j,coeff in values.items():
                if coeff:r.append(i);c.append(j);v.append(coeff)
        return coo_matrix((v,(r,c)),shape=(len(family),count),dtype=np.int64).tocsr()
    blocks={key:coo_matrix((v,(r,c)),shape=(27*27,count),dtype=np.int64).tocsr()
            for key,(r,c,v) in triples.items()}
    return [matrix(side) for side in rows],blocks,len(five)


def run(n,d,h,cores,seconds,three):
    eq,ub,keys=system(n,d,h,0,4,False,True,True,True,common_heads=True,
                      no_rich_return=True,saturated_zero=True,completion=True)
    rhs=np.zeros(eq.shape[0]);rhs[keys[0]["mass"]]=1
    (extra,upper),blocks,count=extension(n,d,h,cores)
    widen=lambda M:hstack([M,csr_matrix((M.shape[0],count),dtype=np.int64)],format="csr")
    eq=vstack([widen(eq),extra],format="csr");ub=vstack([widen(ub),upper],format="csr")
    rhs=np.r_[rhs,np.zeros(extra.shape[0])]
    mats={p:widen(M) for p,M in moments(n,d,h,0).items()}
    if three:mats.update(blocks)
    print(f"constraints={eq.shape[0]}+{ub.shape[0]} columns={eq.shape[1]} cones={len(mats)}",flush=True)
    separate(eq,ub,rhs,mats,n-4,seconds,"CLARABEL",grids=())


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("n","d","h"):p.add_argument(name,type=int)
    p.add_argument("cores",nargs="+",help="Four sorted colours per core, e.g. 0022 0223")
    p.add_argument("--seconds",type=int,default=240)
    p.add_argument("--three",action="store_true",help="Include five-label squares at each ordered triple")
    a=p.parse_args()
    run(a.n,a.d,a.h,{tuple(sorted(map(int,s))) for s in a.cores},a.seconds,a.three)
