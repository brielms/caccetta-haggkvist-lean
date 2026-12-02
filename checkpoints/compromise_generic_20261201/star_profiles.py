"""Test four-label profiles against the exact integer neighbourhood counts at every row.

This version treats the zero-return frame. The three populations have respectively
three, four and four independent incidence counts once the outdegree is fixed.
"""
import argparse
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import bmat, coo_matrix, csr_matrix, hstack, vstack
from pair_moments import moments, export_dual
from root_budget_flags import sample_types, system


def falling(x,k):
    return prod(x-i for i in range(k))


def states(d,h,z,a):
    sizes={0:d,2:z,3:h}
    caps={j:sizes[j]-int(a==j) for j in sizes}
    allowed=lambda i,j: (i,j) not in ((0,3),(2,0))
    for oa in range(caps[0]+1 if allowed(a,0) else 1):
        for oz in range(caps[2]+1):
            op=d-int(a==3)-oa-oz
            if not 0<=op<=(caps[3] if allowed(a,3) else 0):continue
            out=(oa,oz,op)
            incoming=[range(caps[j]-o+1 if allowed(j,a) else 1) for j,o in zip(sizes,out)]
            for ia,iz,ip in product(*incoming):
                if ia+iz+ip+int(a==0)>h:continue
                if oa and 3*(ia+iz)+2*oa+(1 if a==3 else 4)>3*z:continue
                if oz and 3*(iz+ip)+2*oz+(1 if a==0 else 4)>3*(z+h-d):continue
                yield out,(ia,iz,ip)


def star_constraints(n,d,h,peel,focus):
    z=n-1-d-h; b=n-1; m=b-1
    sizes={0:d,2:z,3:h}
    # The remaining outdegree goes into Z for a row, and P for the other colours.
    keys={0:(1,2,11),2:(7,2,8,11),3:(1,7,8,11)}
    patterns={a:[p for k in range(4) for p in combinations_with_replacement(keys[a],k)] for a in sizes}
    active=set(sizes) if focus=="all" else {int(c) for c in focus}
    feats=[(a,p) for a in sizes if a in active for p in patterns[a]]
    idx={k:i for i,k in enumerate(feats)}
    cols=[]
    for col,arcs in sample_types(4,[d,0,z,h]):
        v=np.zeros(len(feats),dtype=np.int64)
        for u,a in enumerate(col):
            if a not in active:continue
            counts=[0]*12
            for j in range(4):
                if u!=j:
                    mode=((arcs>>(4*u+j))&1)+2*((arcs>>(4*j+u))&1)
                    counts[3*col[j]+mode]+=1
            for p in patterns[a]:
                v[idx[a,p]]+=b*falling(m,len(p))*prod(falling(counts[i],p.count(i)) for i in set(p))
        cols.append(v)
    sample=csr_matrix(np.asarray(cols).T)
    points=[]; kinds=[]; outs=[]
    for a in sizes:
        if a not in active:continue
        for out,inc in states(d,h,z,a):
            counts={3*j+1:o for j,o in zip(sizes,out)}
            counts.update({3*j+2:i for j,i in zip(sizes,inc)})
            v=np.zeros(len(feats),dtype=np.int64)
            for p in patterns[a]:
                v[idx[a,p]]=4*falling(3,len(p))*prod(falling(counts[i],p.count(i)) for i in set(p))
            points.append(v); kinds.append(a); outs.append(out)
    state=csr_matrix(np.asarray(points).T); kinds=np.array(kinds); outs=np.array(outs)
    minor=[]; targets=[]; labels=[]
    if peel:
        # The lower triangle rungs supply the small-head bound at every size through n-3.
        for k in range(1,4):
            for group in combinations(sizes,k):
                if not set(group)<=active:continue
                selected=np.isin(kinds,group)
                grouped=outs[:,[list(sizes).index(a) for a in group]].sum(axis=1)
                for root in (0,1):
                    width=sum(sizes[a] for a in group)+root
                    if width>n-3:continue
                    internal=grouped+root*(kinds==3)
                    for j in range(1,width+1):
                        limit=(width-j)//3+j-1
                        root_low=root*int(d*int(0 in group)<=limit)
                        good=selected&(internal<=limit)
                        if j>root_low and np.any(selected&~good):
                            minor.append(csr_matrix(-good.astype(np.int64)))
                            targets.append(root_low-j)
                            labels.append(("tail",group,root,j))
    upper=vstack(minor,format="csr") if minor else csr_matrix((0,len(points)))
    return sample,state,upper,np.array(targets),feats,labels


def run(n,d,h,rounds,seconds,paid,peel,out,plain,focus,certificate):
    eq,ub,rows=system(n,d,h,0,4,plain,paid,not plain,not plain)
    if plain:
        keep=[(key,i) for key,i in rows[1].items() if key[1] not in ("neutral_budget","row_ceiling")]
        ub=ub[[i for _,i in keep]]; rows[1]={key:j for j,(key,_) in enumerate(keep)}
    rhs=np.zeros(eq.shape[0]); rhs[rows[0]["mass"]]=1
    sample,state,extra,targets,feats,labels=star_constraints(n,d,h,peel,focus)
    eqoffset=eq.shape[0]; uboffset=ub.shape[0]
    rows[0].update({("star",a,p):eqoffset+i for i,(a,p) in enumerate(feats)})
    rows[1].update({key:uboffset+i for i,key in enumerate(labels)})
    eq=bmat([[eq,None],[sample,-state]],format="csr"); rhs=np.r_[rhs,np.zeros(state.shape[0])]
    N=sample.shape[1]; states_n=state.shape[1]
    massblock=csr_matrix(np.repeat(-targets[:,None],N,axis=1))
    ub=bmat([[ub,csr_matrix((ub.shape[0],states_n))],[massblock,extra]],format="csr")
    cap=np.zeros(ub.shape[0])
    base=ub.shape[0]; record=[]; raw_cuts=[]
    matrices=moments(n,d,h,0)
    print(f"n={n} d={d} h={h} sample={N} integer states={states_n} moment rows={sample.shape[0]} peeling rows={len(targets)}",flush=True)
    for it in range(rounds+1):
        res=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=cap,
            method="highs-ipm",options={"time_limit":seconds})
        print(f"round={it} status={res.status} {res.message}",flush=True)
        if not res.success:
            if res.status==2 and certificate:
                export_dual(eq,ub,rows,base,record,raw_cuts,seconds,certificate,
                    dict(n=n,d=d,h=h,rho=0,k=4,simple=plain,underpaid=paid,peel=peel,focus=focus,
                         states=states_n,sample_columns=N))
            break
        profile=res.x[:N]
        if out:np.save(out,profile)
        cuts=[]
        for pair,mat in matrices.items():
            gram=(mat@profile).reshape(36,36)
            eig,vec=np.linalg.eigh(gram)
            for j in np.flatnonzero(eig < -1e-8)[:6]:
                w=np.rint(16*vec[:,j]/max(abs(vec[:,j]))).astype(np.int64)
                raw=np.asarray(-np.outer(w,w).ravel()@mat).ravel()
                scale=max(1,int(max(abs(raw))))
                if raw@profile>scale*1e-9:
                    cuts.append(csr_matrix(raw/scale))
                    record.append([list(pair),list(map(int,w)),scale])
                    raw_cuts.append(hstack([csr_matrix(raw),csr_matrix((1,states_n),dtype=np.int64)],format="csr"))
        print(f"new square cuts={len(cuts)}",flush=True)
        if not cuts:break
        ub=vstack([ub,hstack([vstack(cuts),csr_matrix((len(cuts),states_n))])],format="csr")
        cap=np.r_[cap,np.zeros(len(cuts))]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for v in ("n","d","h"):p.add_argument(v,type=int)
    p.add_argument("--rounds",type=int,default=8); p.add_argument("--seconds",type=int,default=120)
    p.add_argument("--underpaid",action="store_true"); p.add_argument("--peel",action="store_true")
    p.add_argument("--out",type=Path)
    p.add_argument("--plain",action="store_true"); p.add_argument("--focus",default="all")
    p.add_argument("--certificate",type=Path)
    a=p.parse_args();run(a.n,a.d,a.h,a.rounds,a.seconds,a.underpaid,a.peel,a.out,a.plain,a.focus,a.certificate)
