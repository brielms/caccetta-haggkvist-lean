"""Test confined unions of the cells around one or two roots at (54,18,19)."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

from paired_zero_roots import CLASSES, build
from root_budget_flags import certificate, rooted_flag, sample_types, system


def frames(mode, value, labels):
    if mode == "pair":
        t = value
        sizes = [t, 17-t, 18-t, t-2, t+1, 18-t, 1, 1]
        anchor = 6
        mask = {(a,b) for a in range(6) for b in range(6)
                if all((i,j) not in ((0,3),(2,0)) for i,j in zip(CLASSES[a], CLASSES[b]))}
        mask.add((6,7))
        for col, pair in enumerate(CLASSES):
            for j, side in enumerate(pair):
                if side == 0: mask.add((6+j,col))
                if side == 3: mask.add((col,6+j))
        groups = [c[0] for c in CLASSES]
        (eq,ub), rows, _ = build(54,18,19,t,labels,False)
    else:
        sizes = [18,value,16-value,19,1]
        anchor = 4
        mask = {(a,b) for a in range(4) for b in range(4) if (a,b) not in ((0,3),(2,0))}
        mask.update(((4,0),(3,4)))
        groups = list(range(4))
        eq,ub,rows = system(54,18,19,value,labels,False,False,second_group=True)
    def valid_samples():
        for cols, bits in sample_types(labels,sizes[:anchor],groups):
            if any((bits >> (labels*i+j)) & 1 and (cols[i],cols[j]) not in mask
                   for i,j in permutations(range(labels),2)):
                continue
            yield cols,bits
    return eq,ub,rows,anchor,sizes,mask,valid_samples()


def candidates(sizes, mask):
    """B contains all of A plus all heads of A; any additional eligible cells join A."""
    cols = [i for i,s in enumerate(sizes) if s]
    support = {i: {i} | {j for j in cols if (i,j) in mask} for i in cols}
    unions = {frozenset()}
    for part in support.values():
        unions |= {s | part for s in unions}
    cuts = []
    for B in sorted(unions, key=lambda s: (len(s),sorted(s))):
        A = {i for i in cols if support[i] <= B}
        size = sum(sizes[i] for i in B)
        if A and size<54:
            cuts.append((A,B,size))
    return cuts


def additional(mode, value, k, anchor, sizes, allowed, samples, count, rowids):
    cuts = candidates(sizes, allowed)
    rr,cc,vv = [],[],[]
    n=54
    anchors=tuple(range(k,k+len(sizes)-anchor))
    newids={}
    colnum=0
    for sample,bits in samples:
        cols=sample+tuple(range(anchor,len(sizes)))
        def arc(i,j):
            if i>=k or j>=k:
                return int((cols[i],cols[j]) in allowed)
            return bits>>(k*i+j)&1
        ub=Counter()
        for u,v in permutations(range(k),2):
            kept=(u,*(i for i in range(k) if i not in (u,v)))
            flag=rooted_flag(tuple(cols[i] for i in kept),
                sum(arc(i,j)<<((k-1)*a+b) for a,i in enumerate(kept) for b,j in enumerate(kept)))
            fixed=kept+anchors
            mult=n-len(fixed)
            for idx,(A,B,size) in enumerate(cuts):
                head=sum(arc(u,i) for i in fixed if cols[i] in A)
                if not head:
                    possible=sum(sizes[c]-(c==cols[u]) for c in range(len(sizes))
                                 if c not in A and (cols[u],c) in allowed)
                    if possible>=18: continue
                head+=mult*(cols[v] in A)*arc(u,v)
                inc=sum(arc(i,u) for i in fixed if cols[i] in B)+mult*(cols[v] in B)*arc(v,u)
                ub[flag,("confined",idx)]+=2*head+3*inc+3*(18+int(cols[u] in B)-size)+1
        for name,num in ub.items():
            if num:
                rr.append(newids.setdefault(name,len(newids)));cc.append(colnum);vv.append(num)
        colnum+=1
    assert colnum==count
    base=len(rowids)
    rowids.update({name:base+i for name,i in newids.items()})
    return coo_matrix((vv,(rr,cc)),shape=(len(newids),count),dtype=np.int64).tocsr(),cuts


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("pair","single"))
    p.add_argument("value",type=int)
    p.add_argument("k",type=int,choices=(2,3,4))
    p.add_argument("--seconds",type=int,default=120)
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    eq,ub,rows,anc,sizes,allowed,seq=frames(args.mode,args.value,args.k)
    extra,cuts=additional(args.mode,args.value,args.k,anc,sizes,allowed,seq,eq.shape[1],rows[1])
    ub=vstack((ub,extra),format="csr")
    params=dict(model="confined-cuts",mode=args.mode,value=args.value,k=args.k,
                cuts=[(sorted(A),sorted(B)) for A,B,_ in cuts])
    print(params,eq.shape,ub.shape,flush=True)
    rhs=np.zeros(eq.shape[0]);rhs[rows[0]["mass"]]=1
    fit=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                method="highs-ipm",options={"time_limit":args.seconds})
    print(f"LP status={fit.status} {fit.message}",flush=True)
    if fit.status==2:
        certificate(eq,ub,rows,args.seconds,args.out,params)


if __name__=="__main__":
    main()
