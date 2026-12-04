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


def threshold_rows(sizes,active,kinds,outs,ins):
    """Across an arc u->v, parents of u and heads of v avoid each other and both endpoints."""
    colors=list(sizes)
    for width in (1,2):
        for group in combinations(colors,width):
            indices=[colors.index(a) for a in group]
            inside=sum(sizes[c] for c in group)
            internal_out=outs[:,indices].sum(axis=1)
            internal_in=ins[:,indices].sum(axis=1)
            for a,b in product(active,repeat=2):
                received=(kinds==b)*ins[:,colors.index(a)]
                sent=(kinds==a)*outs[:,colors.index(b)]
                if not received.any() or not sent.any():continue
                space=inside-int(a in group)-int(b in group)
                for k in range(1,int(internal_out[kinds==b].max())+1):
                    high=received*(internal_out>=k)
                    limited=sent*(internal_in<=space-k)
                    if not high.any() or np.array_equal(limited,sent):continue
                    yield csr_matrix(high-limited),("arc_threshold",group,a,b,k)


def weighted_rows(sizes,kinds,outs,n,d):
    colors=list(sizes)
    for weights in product(range(4),repeat=len(colors)):
        if max(weights)<2:continue
        counts=np.array(weights)
        owners=np.array([weights[colors.index(a)] for a in kinds])
        for root in (0,1):
            mass=sum(sizes[c]*w for c,w in zip(colors,weights))+root
            if mass>3*d+3:continue
            heads=outs@counts+root*(kinds==3)
            for t in range(1,d):
                kept=min(mass,3*t)
                dropped=mass-kept
                low=heads<=t-1+dropped
                paid=owners*low
                required=dropped+1-root*int(sizes[0]*weights[0]<=t-1+dropped)
                if required>0 and np.any(owners>paid):
                    yield csr_matrix(-paid),-required,("weighted_tail",weights,root,t)


def reverse_state(sizes,a,out,inc):
    neutral=[sizes[j]-int(a==j)-o-i for j,o,i in zip(sizes,out,inc)]
    return {0:3,2:2,3:0}[a],(out[0],neutral[0],inc[0]),(out[2],neutral[2],inc[2])


def seymour_rows(sizes,kinds,outs,ins):
    """Apply weighted second-neighbourhood witnesses after deleting j units of mass."""
    colors=list(sizes)
    for palette in product(range(3),repeat=4):
        if 1 not in palette:continue
        weights=np.array(palette[:3]); root=palette[3]
        owners=np.choose(np.searchsorted(colors,kinds),weights)
        total=sum(sizes[c]*w for c,w in zip(colors,weights))+root
        out=outs@weights+root*(kinds==3)
        inc=ins@weights+root*(kinds==0)
        root_out=sizes[0]*weights[0]; root_in=sizes[3]*weights[2]
        for rev in (False,True):
            score=owners+out+inc+(inc if rev else out)
            root_score=root+root_out+root_in+(root_in if rev else root_out)
            for j in sorted({min(total-1,int(v)-total-1) for v in np.append(score[owners>0],root_score) if v>total}):
                low=score<=total+j
                rhs=j+1-root*int(root_score<=total+j)
                unavoidable=sum(sizes[c]*w for c,w in zip(colors,weights) if np.all(low[kinds==c]))
                if rhs>unavoidable:
                    yield csr_matrix(-owners*low),-rhs,("seymour_tail",palette,rev,j)


def star_constraints(n,d,h,peel,focus,charge=False,threshold=False,weighted=False,rich_zero=False,balance=False,seymour=False,completion=False):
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
    points=[]; kinds=[]; outs=[]; ins=[]; deficits=[]; reverses={}
    admissible={a:set(states(d,h,z,a)) for a in sizes}
    if completion:
        for a in sizes:
            j=list(sizes).index(a)
            dense=a==3 or (a==0 and n-h-1<2*d) or (a==2 and n-d-1<2*d)
            admissible[a]={(o,i) for o,i in admissible[a] if
                (a!=2 or i[0]>0) and
                (not dense or sum(i)+int(a==0)<h or i[j]+o[j]==sizes[a]-1)}
    for a in sizes:
        if a not in active:continue
        for out,inc in sorted(admissible[a]):
            rich=sum(inc)+int(a==0)==h
            if rich and rich_zero:
                b,ro,ri=reverse_state(sizes,a,out,inc)
                if (ro,ri) not in admissible[b]:continue
                if balance:reverses[a,out,inc]=len(points)
            counts={3*j+1:o for j,o in zip(sizes,out)}
            counts.update({3*j+2:i for j,i in zip(sizes,inc)})
            v=np.zeros(len(feats),dtype=np.int64)
            for p in patterns[a]:
                v[idx[a,p]]=4*falling(3,len(p))*prod(falling(counts[i],p.count(i)) for i in set(p))
            points.append(v); kinds.append(a); outs.append(out); ins.append(inc)
            deficits.append(max(0,d-1-sum(inc)) if a==0 else 0)
    state=csr_matrix(np.asarray(points).T); kinds=np.array(kinds); outs=np.array(outs)
    minor=[]; targets=[]; labels=[]
    if balance:
        if not rich_zero or active!=set(sizes) or charge:
            raise ValueError("Root exchange uses all maximum roots and all colours")
        for key,i in reverses.items():
            reverse=reverse_state(sizes,*key)
            j=reverses[reverse]
            if i>=j:continue
            for sign in (1,-1):
                row=csr_matrix(([sign,-sign],([0,0],[i,j])),shape=(1,len(points)))
                minor.append(row);targets.append(0);labels.append(("root_swap",key,sign))
    if seymour:
        if active!=set(sizes):raise ValueError("Seymour witnesses require all populations")
        for row,rhs,key in seymour_rows(sizes,kinds,outs,np.array(ins)):
            minor.append(row);targets.append(rhs);labels.append(key)
    if weighted:
        if active!=set(sizes):raise ValueError("Weighted tails require all three populations")
        for row,rhs,key in weighted_rows(sizes,kinds,outs,n,d):
            minor.append(row); targets.append(rhs); labels.append(key)
    if threshold:
        for row,key in threshold_rows(sizes,active,kinds,outs,np.array(ins)):
            minor.append(row); targets.append(0); labels.append(key)
    if charge:
        if 0 not in active or h<=d:
            raise ValueError("The sharp charge needs the full row population and a rich root")
        minor.append(csr_matrix(np.array(deficits,dtype=np.int64)))
        targets.append((d-1)*(h-d)-1)
        labels.append(("charge",))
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


def run(n,d,h,rounds,seconds,paid,peel,out,plain,focus,certificate,solver=None,charge=False,threshold=False,weighted=False,
        common_heads=False,rich_zero=False,balance=False,seymour=False,completion=False):
    if balance and paid:raise ValueError("An underpaid root does not permit averaging over all maximum roots")
    eq,ub,rows=system(n,d,h,0,4,plain,paid,not plain,not plain,common_heads=common_heads,
                      no_rich_return=rich_zero and h==d+1,saturated_zero=completion,completion=completion)
    if plain:
        keep=[(key,i) for key,i in rows[1].items() if key[1] not in ("neutral_budget","row_ceiling")]
        ub=ub[[i for _,i in keep]]; rows[1]={key:j for j,(key,_) in enumerate(keep)}
    rhs=np.zeros(eq.shape[0]); rhs[rows[0]["mass"]]=1
    sample,state,extra,targets,feats,labels=star_constraints(n,d,h,peel,focus,charge,threshold,weighted,rich_zero,balance,seymour,completion)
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
    if solver:
        from sdp_factors import separate
        extended={key:hstack([matrix,csr_matrix((matrix.shape[0],states_n),dtype=np.int64)],format="csr")
                  for key,matrix in matrices.items()}
        record,raw,normed,slack=separate(eq,ub,rhs,extended,n-4,seconds,solver,grids=(8,32,128,512))
        if certificate and slack is not None and slack>1e-9:
            export_dual(eq,vstack([ub,*normed],format="csr"),rows,base,record,raw,seconds,certificate,
                        dict(n=n,d=d,h=h,rho=0,k=4,simple=plain,underpaid=paid,peel=peel,charge=charge,threshold=threshold,weighted=weighted,common_heads=common_heads,rich_zero=rich_zero,balance=balance,focus=focus,
                             states=states_n,sample_columns=N))
        return
    for it in range(rounds+1):
        res=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=cap,
            method="highs-ipm",options={"time_limit":seconds})
        print(f"round={it} status={res.status} {res.message}",flush=True)
        if not res.success:
            if res.status==2 and certificate:
                export_dual(eq,ub,rows,base,record,raw_cuts,seconds,certificate,
                    dict(n=n,d=d,h=h,rho=0,k=4,simple=plain,underpaid=paid,peel=peel,charge=charge,threshold=threshold,weighted=weighted,common_heads=common_heads,rich_zero=rich_zero,balance=balance,focus=focus,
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
    p.add_argument("--solver",choices=("CLARABEL","SCS"),help="Fit positive semidefinite factors with whole-vertex states in the same solve")
    p.add_argument("--charge",action="store_true",help="Bound the sum of actual nonnegative row deficits of an underpaid root")
    p.add_argument("--threshold",action="store_true",help="Match the endpoint counts above and below each arc capacity threshold")
    p.add_argument("--weighted",action="store_true",help="Apply smaller rungs to retained copies of differently weighted vertices")
    p.add_argument("--common-heads",action="store_true",help="Apply the closed-parent packing bound to witnessed groups")
    p.add_argument("--rich-zero",action="store_true",help="Require every maximum-indegree vertex to have the same zero-return bans")
    p.add_argument("--balance",action="store_true",help="Average over all maximum roots and exchange ordered pairs of them")
    p.add_argument("--seymour",action="store_true",help="Apply weighted Seymour in both orientations after removing mass")
    p.add_argument("--completion",action="store_true",help="Complete parents subject to the universal maximum and zero-return laws")
    a=p.parse_args();run(a.n,a.d,a.h,a.rounds,a.seconds,a.underpaid,a.peel,a.out,a.plain,a.focus,a.certificate,a.solver,a.charge,a.threshold,a.weighted,a.common_heads,a.rich_zero,a.balance,a.seymour,a.completion)
