"""Test partial confinement on every cell union, conditioned on a vertex's outgoing support."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import os

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from paired_zero_roots import CLASSES


def solve(mode,t,out):
    if mode=="pair":
        sizes=[t,17-t,18-t,t-2,t+1,18-t,1,1]
        roles=list(CLASSES)
    else:
        sizes=[18,t,16-t,19,1];roles=[(i,) for i in range(4)]
    base=len(roles); n=len(sizes)
    adj={(a,b) for a in range(base) for b in range(base)
         if all((x,y) not in ((0,3),(2,0)) for x,y in zip(roles[a],roles[b]))}
    if mode=="pair":adj.add((base,base+1))
    for a,word in enumerate(roles):
        for j,g in enumerate(word):
            if g==0:adj.add((base+j,a))
            if g==3:adj.add((a,base+j))
    colors=range(n)
    sets=[set(S) for k in range(1,n) for S in combinations(colors,k) if all(sizes[i] for i in S)]
    cuts=[]
    for B in sets:
        bsize=sum(sizes[i] for i in B)
        floor={i:max(0,18-sum(sizes[j] for j in colors if j not in B and (i,j) in adj)) for i in B}
        for d in sorted(set(floor.values())):
            A={i for i in B if floor[i]>=d}
            if os.environ.get("LOW19_FULL") and d!=18:continue
            if os.environ.get("LOW19_ORDINARY") and any(i>=base for i in B):continue
            if os.environ.get("LOW19_MINIMAL"):
                closure=A|{j for j in colors if any((i,j) in adj for i in A)}
                if closure!=B:continue
            if d and bsize-d<25:
                cuts.append((A,B,bsize,d))
    data=[([],[],[],[]),([],[],[],[])]
    variables={}; names=[[],[]]
    def row(ty,key,coeff,rhs=0):
        rr,cc,vv,bb=data[ty]
        for var,v in coeff.items():
            if v:
                rr.append(len(bb)); cc.append(variables.setdefault(var,len(variables))); vv.append(v)
        bb.append(rhs);names[ty].append(key)
    port=[[] for _ in colors]
    for c in colors:
        if sizes[c]==0:continue
        cap=[s-int(c==i) for i,s in enumerate(sizes)]
        tails=[i for i in colors if (c,i) in adj and cap[i]]
        for k in range(1,len(tails)+1):
            for P in combinations(tails,k):
                if sum(cap[i] for i in P)<18:continue
                if c>=base and set(P)!=set(tails):continue
                if any(j>=base and j not in P for j in tails):continue
                z=(c,P);port[c].append(z)
                outs={i:("out",z,i) for i in P}
                ins={i:("in",z,i) for i in colors if (i,c) in adj and cap[i]}
                row(0,("degree",z),{z:-18,**{v:1 for v in outs.values()}})
                row(0 if c>=base else 1,("ceiling",z),{z:-19,**{v:1 for v in ins.values()}})
                for i in colors:
                    side={v[i]:1 for v in (outs,ins) if i in v}
                    if side:
                        row(0 if (i>=base or c>=base) else 1,("port-cap",z,i),{z:-cap[i],**side})
                    if i in outs:
                        row(1,("present",z,i),{z:1,outs[i]:-1})
                for j,(A,B,bsize,d) in enumerate(cuts):
                    if A.isdisjoint(P):continue
                    if os.environ.get("LOW19_STATIC") and not (any(i>=base for i in P if i in A) or sum(cap[i] for i in tails if i not in A)<18):continue
                    row(1,("cut",z,j),{z:3*(d+int(c in B)-bsize)+1,
                        **{v:2 for i,v in outs.items() if i in A},**{v:3 for i,v in ins.items() if i in B}})
                if mode=="single" and c==2 and os.environ.get("LOW19_PATH_CAP"):
                    vals={z:-int(os.environ["LOW19_PATH_CAP"])}
                    if 0 in ins:vals[ins[0]]=1
                    if 3 in outs:vals[outs[3]]=1
                    row(1,("score",z),vals)
        row(0,("pop",c),{z:1 for z in port[c]},sizes[c])
    for a,b in sorted(adj):
        eq={("out",z,b):1 for z in port[a] if ("out",z,b) in variables}
        eq.update({("in",z,a):-1 for z in port[b] if ("in",z,a) in variables})
        if eq:row(0,("flow",a,b),eq)
    mats=[];bs=[]
    for rr,cc,vv,bb in data:
        mats.append(coo_matrix((vv,(rr,cc)),shape=(len(bb),len(variables))).tocsr());bs.append(np.array(bb))
    opt=linprog(np.zeros(len(variables)),A_eq=mats[0],b_eq=bs[0],A_ub=mats[1],b_ub=bs[1],method="highs")
    print(mode,t,len(cuts),len(variables),opt.status,opt.message,flush=True)
    if opt.status==2:
        # Obtain separating edge prices: reusing these will require just a vertexwise arithmetic proof.
        from scipy.sparse import csr_matrix,hstack,vstack
        slack=np.array([1 if tag[0]=="pop" else 0 for tag in names[0]])
        eq=hstack((mats[0],csr_matrix(slack[:,None])))
        ub=hstack((mats[1],csr_matrix((mats[1].shape[0],1))))
        # All types may be removed simultaneously only when normalized per-cell, hence use physical counts.
        eq=eq.tolil();eq[:,-1]=bs[0][:,None];eq=eq.tocsr()
        obj=np.zeros(len(variables)+1);obj[-1]=1
        alt=linprog(obj,A_eq=eq,b_eq=bs[0],A_ub=ub,b_ub=bs[1],method="highs")
        if alt.success:
            import json
            prices=[(tag,v) for tag,v in zip(names[0],alt.eqlin.marginals) if tag[0] in ("flow","pop") and abs(v)>1e-9]
            used=[(tag,v) for tag,v in zip(names[1],alt.ineqlin.marginals) if tag[0]=="cut" and abs(v)>1e-9]
            out.write_text(json.dumps(dict(prices=prices,cuts=[(sorted(A),sorted(B),d) for A,B,s,d in cuts],
                                used=used,objective=alt.fun)))


if __name__=="__main__":
    p=ArgumentParser();p.add_argument("mode");p.add_argument("t",type=int);p.add_argument("out",type=Path)
    a=p.parse_args();solve(a.mode,a.t,a.out)
