"""Expose one small-set witness in each selected cell of a maximum-root partition."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from confined_cuts import candidates
from paired_zero_roots import CLASSES
from root_budget_flags import certificate, rooted_flag, sample_types


def build(mode, value, k, picked):
    if mode=="pair":
        t=value
        pop=[t,17-t,18-t,t-2,t+1,18-t]
        classes=CLASSES
    else:
        pop=[18,value,16-value,19]
        classes=[(i,) for i in range(4)]
    anchor=len(classes)
    roots=len(classes[0])
    orig=list(range(anchor))
    sizes=pop.copy()
    for c in picked:
        assert 0<pop[c]<=18
        sizes[c]-=1; sizes.append(1); orig.append(c)
    base=len(sizes)
    # Root colors follow the split ordinary colors.
    types=orig+[anchor+r for r in range(roots)]
    counts=pop+[1]*roots
    mask={(i,j) for i in range(anchor) for j in range(anchor)
          if all((a,b) not in ((0,3),(2,0)) for a,b in zip(classes[i],classes[j]))}
    if roots==2: mask.add((anchor,anchor+1))
    for i,word in enumerate(classes):
        for r,col in enumerate(word):
            if col==0: mask.add((anchor+r,i))
            if col==3: mask.add((i,anchor+r))
    cuts=candidates(counts,mask)
    ceilings={anchor+j:(pop[c]-1)//3 for j,c in enumerate(picked)}
    # If all allowed exits are occupied at the ceiling, those arcs are fixed even when sampled.
    forced=set()
    for w,ceil in ceilings.items():
        c=orig[w]
        ext={b for b in range(len(counts)) if c!=b and (c,b) in mask}
        if 18-ceil==sum(counts[b] for b in ext):
            forced|={(w,b) for b in range(len(types)) if types[b] in ext}
    keys=[{},{}]; data=[([],[],[]),([],[],[])]; count=0
    for cols,bits in sample_types(k,sizes,[classes[i][0] for i in orig]):
        if any(((bits>>(k*i+j))&1 and (orig[cols[i]],orig[cols[j]]) not in mask) or
               (not ((bits>>(k*i+j))&1) and (cols[i],cols[j]) in forced)
               for i,j in permutations(range(k),2)): continue
        raw=cols+tuple(range(base,base+roots))
        cl=tuple(types[c] for c in raw)
        def arc(i,j):
            return (bits>>(k*i+j))&1 if i<k and j<k else int((cl[i],cl[j]) in mask)
        eq=Counter(mass=1);ub=Counter()
        for u,v in permutations(range(k),2):
            kept=(u,*(a for a in range(k) if a not in (u,v)))
            flag=rooted_flag(tuple(cols[a] for a in kept),
                sum(arc(i,j)<<((k-1)*a+b) for a,i in enumerate(kept) for b,j in enumerate(kept)))
            fixed=kept+tuple(range(k,k+roots))
            mult=54-len(fixed)
            def total(f):
                return sum(f(i) for i in fixed)+mult*f(v)
            for c,s in enumerate(sizes):
                eq[flag,"size",c]+=total(lambda i:raw[i]==c)-s
            eq[flag,"out"]+=total(lambda i:arc(u,i))-18
            ub[flag,"in"]+=total(lambda i:arc(i,u))-19
            for j in kept:
                if raw[j] in ceilings:
                    ub[flag,"low",raw[j]]+=total(lambda i:arc(j,i)*(cl[i]==cl[j]))-ceilings[raw[j]]
            for idx,(A,B,size) in enumerate(cuts):
                witnessed=any(arc(u,i) and cl[i] in A for i in fixed)
                possible=sum(counts[c]-(c==cl[u]) for c in range(len(counts))
                             if c not in A and (cl[u],c) in mask)
                if witnessed or possible<18:
                    ub[flag,"cut",idx]+=total(lambda i:2*arc(u,i)*(cl[i] in A)+3*arc(i,u)*(cl[i] in B))+3*(18+int(cl[u] in B)-size)+1
        for j,src in enumerate((eq,ub)):
            rr,cc,vv=data[j]
            for key,v in src.items():
                if v:
                    rr.append(keys[j].setdefault(key,len(keys[j])));cc.append(count);vv.append(v)
        count+=1
    def mat(j):
        rr,cc,vv=data[j]
        return coo_matrix((vv,(rr,cc)),shape=(len(keys[j]),count),dtype=np.int64).tocsr()
    return mat(0),mat(1),keys


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("pair","single"))
    p.add_argument("value",type=int)
    p.add_argument("k",type=int)
    p.add_argument("cells",nargs="+",type=int)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    eq,ub,keys=build(a.mode,a.value,a.k,a.cells)
    rhs=np.zeros(eq.shape[0]);rhs[keys[0]["mass"]]=1
    print(a,eq.shape,ub.shape,flush=True)
    sol=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),method="highs-ipm",options={"time_limit":300})
    print(sol.status,sol.message,flush=True)
    if sol.status==2:
        certificate(eq,ub,keys,300,a.out,dict(model="cell-witness",mode=a.mode,value=a.value,k=a.k,cells=a.cells))
