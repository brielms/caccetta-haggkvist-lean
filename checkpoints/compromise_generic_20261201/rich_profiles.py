"""Remember which sampled vertices attain the global indegree ceiling in a zero-return frame."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack
from root_budget_flags import rooted_flag, sample_types
from sdp_factors import separate
from pair_moments import export_dual
from direct_moments import export


def profile(n,d,h,charge,colored,tiers=False,reverse=False,no_reach=False,static=False,plain_tags=False,rank_bounds=False,head_range=None,completion=False):
    if h<=d or ((charge or tiers) and h!=d+1):
        raise ValueError("The maximum must exceed d; charge and three-tier profiles require h=d+1")
    N=n-1; z=N-d-h; sizes={0:d,2:z,3:h}
    if rank_bounds and (not z<d or n>3*d or charge or tiers):
        raise ValueError("Rank bounds use a minimum-rich-head root at order at most 3d and z<d")
    levels=3 if tiers else 2
    groups=[c for c in sizes for _ in range(levels)]; bound=[sizes[c] for c in groups]
    fixed=[{},{}]; data=[([],[],[]),([],[],[])]; grams=defaultdict(lambda:([],[],[]))
    conditional=defaultdict(lambda:([],[],[]));samples=[]
    count=0
    for raw,graph in sample_types(4,bound,groups):
        cols=tuple(groups[c] for c in raw)
        grades=tuple(c%levels for c in raw)
        rich=tuple(c==levels-1 for c in grades)+(True,)
        if head_range:
            lower,upper=head_range
            high_heads=sum(c==0 and full for c,full in zip(cols,rich))
            low_heads=sum(c==0 and not full for c,full in zip(cols,rich))
            if high_heads>upper or low_heads>d-lower:continue
        at_least=tuple(h if rich[i] else (d if tiers and grades[i]==1 else 0) for i in range(4))
        def arc(i,j):
            if i==4:return int(j!=4 and cols[j]==0)
            if j==4:return int(cols[i]==3)
            return graph>>(4*i+j)&1
        def mode(i,j):return arc(i,j)+2*arc(j,i)
        def shared(i,j):
            dense=(i!=4 and j!=4 and cols[i]==cols[j] and
                   (cols[i]==3 or 2*d>(n-h-1 if cols[i]==0 else n-d-1)))
            return dense or any(arc(i,t) and arc(j,t) for t in range(5))
        strangers={i:{j for j in range(5) if j!=i and not mode(i,j)} for i in range(5)}
        if any(rich[i] and shared(i,j) for i in range(5) for j in strangers[i]):continue
        if not plain_tags and any(cols[i]==3 and cols[j]==2 and arc(i,j) and at_least[i]+d+2>z+h
               for i in range(4) for j in range(4)):continue
        if not plain_tags and 3*d>=n-2 and any(rich[i] and rich[j] and strangers[i]&strangers[j]
                              for i in range(5) for j in strangers[i]):continue
        eq=Counter(mass=1);ub=Counter()
        if charge:
            ub["root_charge"]=(d*d-d-(d-2))*12-N*(N-1)*sum(arc(i,j) for i in range(4)
                for j in range(4) if cols[j]==0)+3*N*sum(rich[i] and cols[i]==0 for i in range(4))
        for u in range(4):
            for v in range(4):
                if u==v:continue
                kept=(u,*(t for t in range(4) if t not in (u,v)))
                flag=rooted_flag(tuple(raw[t] for t in kept),
                    sum(arc(s,t)<<(3*i+j) for i,s in enumerate(kept) for j,t in enumerate(kept)))
                def ext(f):
                    return sum(f(t) for t in kept)+(N-3)*f(v)
                if completion:
                    anchors=(*kept,4)
                    def known_pair(i,j):
                        dense=(i!=4 and j!=4 and cols[i]==cols[j] and
                               (cols[i]==3 or 2*d>(n-h-1 if cols[i]==0 else n-d-1)))
                        return dense or any(arc(i,t) and arc(j,t) for t in anchors)
                    strangers_here=[t for t in anchors if t!=u and not mode(u,t)]
                    conflict=[t for t in strangers_here if known_pair(u,t)]
                    unseen=[t for t in strangers_here if not any(arc(u,x) and arc(x,t) for x in anchors)]
                    indeg=arc(4,u)+ext(lambda t:arc(t,u))
                    miss={t:1-arc(u,4)*arc(4,t)-ext(lambda x:arc(u,x)*arc(x,t)) for t in unseen}
                    for keep in [None,*conflict]:
                        candidates=[t for t in unseen if t!=keep]
                        for mask in range(1<<len(candidates)):
                            targets=[t for j,t in enumerate(candidates) if mask>>j&1]
                            if keep is None and not targets:continue
                            kind=("complete",keep is not None,tuple(sorted(len(groups) if t==4 else raw[t] for t in targets)))
                            ub[flag,kind]+=indeg-h+int(keep is not None)+sum(miss[t] for t in targets)
                if head_range:
                    lower,upper=head_range
                    rich_heads=ext(lambda t:int(rich[t] and cols[t]==0))
                    ub[flag,"head_lower"]+=lower-rich_heads
                    ub[flag,"head_upper"]+=rich_heads-upper
                    if rich[u]:
                        own=arc(u,4)+ext(lambda t:arc(u,t)*rich[t])
                        ub[flag,"all_head_lower"]+=lower-own
                if rank_bounds:
                    # The root minimizes its number of maximum-indegree heads.
                    # All maxima have zero returns and the same neutral count.
                    total_rich=1+ext(lambda t:int(rich[t]))
                    root_rich_heads=ext(lambda t:int(rich[t] and cols[t]==0))
                    if h==d+1:
                        ub[flag,"min_rich_count"]+=2*(3*d+1-n)+1-total_rich
                    ub[flag,"sparse_rich_root"]+=3*root_rich_heads+1-total_rich
                    limit=max(0,d-3*(d-z)-1)
                    ub[flag,"root_rank"]+=root_rich_heads-limit
                    if rich[u]:
                        own_rich_heads=arc(u,4)+ext(lambda t:arc(u,t)*rich[t])
                        ub[flag,"own_rank"]+=own_rich_heads-limit
                        ub[flag,"minimum_root"]+=root_rich_heads-own_rich_heads
                f_id=fixed[0].setdefault((flag,"out"),len(fixed[0]))
                for key,val in (("mass",1),("rich",1+ext(lambda t:int(rich[t]))),
                                ("deficit",d-ext(lambda t:arc(t,u))-arc(4,u))):
                    rr,cc,vv=conditional[key];rr.append(f_id);cc.append(count);vv.append(val)
                eq[flag,"out"]+=ext(lambda t:arc(u,t))+arc(u,4)-d
                if at_least[u]:eq[flag,"exact_in"]+=ext(lambda t:arc(t,u))+arc(4,u)-at_least[u]
                else:ub[flag,"in"]+=ext(lambda t:arc(t,u))+arc(4,u)-(h-levels+1)
                for c,num in sizes.items():
                    eq[flag,"size",c]+=ext(lambda t:cols[t]==c)-num
                for c in (0,2):
                    witnessed=any(cols[t]==c and arc(u,t) for t in kept)
                    forced=cols[u]==0 and ((c==0 and d>z) or (c==2 and d>sizes[0]-1))
                    if not forced and (static or not witnessed):continue
                    parents=(0,2) if c==0 else (2,3)
                    cap=z if c==0 else z+h-d
                    fix=(1 if cols[u]==3 else 4) if c==0 else (1 if cols[u]==0 else 4)
                    ub[flag,"budget",c]+=ext(lambda t:2*(cols[t]==c)*arc(u,t)+3*(cols[t] in parents)*arc(t,u))+fix-3*cap
                if reverse:
                    for c,T,root in ((0,(0,3),True),(2,(0,2,3),False),(3,(2,3),False)):
                        inside=sum(sizes[j] for j in T)+int(root)
                        for degree in ((d,h) if tiers else (h,)):
                            def target(t):return cols[t]==c and at_least[t]>=degree and arc(t,u)
                            if not any(target(t) for t in kept):continue
                            def cost(t):return 2*target(t)+3*int(cols[t] in T)*arc(u,t)
                            ub[flag,"reverse",c,degree]+=ext(cost)+3*int(root)*arc(u,4)+3*degree+1+3*int(cols[u] in T)-3*inside
                for target in (() if no_reach else (*kept,4)):
                    if target==u or target not in strangers[u]:continue
                    # A rich target cannot accept a new incoming arc. Each neutral
                    # must be reached from it in at most two steps.
                    if rich[target]:
                        ub[flag,"reach",4 if target==4 else raw[target]]+=1-arc(target,4)*arc(4,u)-ext(lambda t:arc(target,t)*arc(t,u))
                if not no_reach and cols[u]==0:
                    for t in kept[1:]:
                        if cols[t]==2 and not arc(u,t):
                            ub[flag,"row_reach"]+=1-ext(lambda j:arc(u,j)*arc(j,t))
                # Every pair of roots conditions an integer square. Coarsening the
                # two extension colours is optional and leaves the root labels fixed.
                pair=(raw[u],raw[v],mode(u,v))
                if pair>(raw[v],raw[u],mode(v,u)):continue
                side=27*levels if colored else 27
                x,y=(9*(raw[t] if colored else raw[t]//levels)+3*mode(u,t)+mode(v,t)
                     for t in range(4) if t not in (u,v))
                rr,cc,vv=grams[pair]
                rr.extend((side*x+x,side*y+y,side*x+y,side*y+x));cc.extend([count]*4);vv.extend((1,1,n-4,n-4))
        for index,rows in enumerate((eq,ub)):
            rr,cc,vv=data[index]
            for name,val in rows.items():
                if val:
                    rr.append(fixed[index].setdefault(name,len(fixed[index])));cc.append(count);vv.append(val)
        samples.append((raw,graph));count+=1
    def mat(rows,cols,vals,dim):return coo_matrix((vals,(rows,cols)),shape=(dim,count),dtype=np.int64).tocsr()
    tables=[mat(*trip,len(fixed[i])) for i,trip in enumerate(data)]
    rhs=np.zeros(tables[0].shape[0]);rhs[fixed[0]["mass"]]=1
    return *tables,rhs,{p:mat(*trip,side*side) for p,trip in grams.items()},fixed,{key:mat(*trip,len(fixed[0])) for key,trip in conditional.items()},samples


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("n","d","h"):p.add_argument(name,type=int)
    p.add_argument("--seconds",type=int,default=300)
    p.add_argument("--charge",action="store_true");p.add_argument("--colored",action="store_true")
    p.add_argument("--tiers",action="store_true",help="Distinguish low, exact-d, and maximum indegrees")
    p.add_argument("--reverse",action="store_true",help="Apply the small-set budget to the reversed high-indegree populations")
    p.add_argument("--no-reach",action="store_true",help="Omit conditional two-step return requirements")
    p.add_argument("--static",action="store_true",help="Use only degree budgets activated by the root colour")
    p.add_argument("--plain-tags",action="store_true",help="Omit extra restrictions beyond shared heads and root bans")
    p.add_argument("--rank-bounds",action="store_true",help="Use the indegree shortfall, rich-row ranks and a sparsest rich root")
    p.add_argument("--completion",action="store_true",help="Complete safe parents simultaneously while preserving a witnessed return")
    p.add_argument("--head-range",type=int,nargs=2,metavar=("LOW","HIGH"),
                   help="Choose a maximum minimizing the number of maximum heads and condition on an integer interval")
    p.add_argument("--ranges",nargs="+",help="Probe fixed intervals for the number of rich vertices, e.g. 1-6 7-15")
    p.add_argument("--lp",action="store_true",help="Check the color equations before imposing square inequalities")
    p.add_argument("--cert",type=Path,help="Round a dual and check each tagged sample in integer arithmetic")
    p.add_argument("--solver",choices=("CLARABEL","SCS"),default="CLARABEL")
    a=p.parse_args()
    if a.head_range and (a.charge or not 0<=a.head_range[0]<=a.head_range[1]<=a.d):
        p.error("A minimum-head root requires 0≤LOW≤HIGH≤d and cannot also be chosen for its charge")
    if a.ranges and a.h!=a.d+1:
        p.error("The deficit inequality for a fixed rich-count interval requires h=d+1")
    eq,ub,rhs,blocks,rows,counts,_=profile(a.n,a.d,a.h,a.charge,a.colored,a.tiers,a.reverse,a.no_reach,a.static,a.plain_tags,a.rank_bounds,a.head_range,a.completion)
    print(f"columns={eq.shape[1]} equations={eq.shape[0]} inequalities={ub.shape[0]} cones={len(blocks)}",flush=True)
    for interval in a.ranges or [f"1-{a.n-1}"]:
        lo,hi=map(int,interval.split("-"))
        low=lo*counts["mass"]-counts["rich"]
        high=counts["rich"]-hi*counts["mass"]
        deficit=counts["deficit"]-hi*counts["mass"]
        named=dict(rows[1]);parts=[ub];index=ub.shape[0]
        if a.ranges:
            for name,mat in (("min_rich",low),("max_rich",high),("max_deficit",deficit)):
                mat.eliminate_zeros()
                flag_by_id={i:key[0] for key,i in rows[0].items() if isinstance(key,tuple) and key[1]=="out"}
                selected=np.flatnonzero(mat.getnnz(axis=1))
                for old in selected:
                    named[flag_by_id[old],name]=index;index+=1
                parts.append(mat[selected])
        extra=vstack(parts,format="csr");keys=(rows[0],named)
        params=dict(n=a.n,d=a.d,h=a.h,rho=0,k=4,simple=False,charge=a.charge,colored=a.colored,tiers=a.tiers,
                    reverse=a.reverse,no_reach=a.no_reach,static=a.static,plain_tags=a.plain_tags,
                    rich_interval=(lo,hi) if a.ranges else None,rank_bounds=a.rank_bounds,head_range=a.head_range,completion=a.completion)
        out=a.cert.with_name(a.cert.stem+"-"+interval+".json") if a.cert and a.ranges else a.cert
        print(f"rich={interval}",flush=True)
        if a.lp:
            res=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=rhs,A_ub=extra,b_ub=np.zeros(extra.shape[0]),
                        method="highs-ipm",options={"time_limit":a.seconds})
            print(f"LP status={res.status} {res.message}",flush=True)
            if out and res.status==2:
                export_dual(eq,extra,keys,extra.shape[0],[],[],a.seconds,out,params)
        else:
            emit=(lambda y,z,psd,m:export(eq,extra,keys,blocks,y,z,psd,m,out,params)) if out else None
            record,raw,normed,slack=separate(eq,extra,rhs,blocks,a.n-4,a.seconds,a.solver,
                      direct=emit,grids=(16,64,256) if out else ())
            if out and record and slack is not None and slack>1e-10:
                export_dual(eq,vstack([extra,*normed],format="csr"),keys,extra.shape[0],record,raw,a.seconds,out,params)
