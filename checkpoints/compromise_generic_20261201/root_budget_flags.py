"""Test the free-degree budget at a vertex of maximum indegree, sampling its whole complement.

Rows are its d outgoing neighbours. Parents are its h incoming neighbours.
The remaining n-1-d-h neutral labels may be pooled, or split according to whether
they point to a row. No bound or structural hypothesis on the second neighbourhood
is used. HiGHS status 2 is exploratory until the integer dual has been checked.
"""
import argparse
import json
import sys
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "compromise_eleven_20261201"))
from order33_flags import COLUMN, PARENT, RETURN, ROW, rooted_flag, sample_types


def pivot_samples(k,sizes,groups,pivot):
    for colours,arcs in sample_types(k,sizes,groups):
        if pivot=="incoming-row" and RETURN in colours and 4 in colours:
            if not ((arcs>>(k*colours.index(4)+colours.index(RETURN)))&1):
                continue
        if pivot=="only-shared-row" and RETURN in colours:
            tail=colours.index(RETURN)
            if any(bool((arcs>>(k*tail+i))&1)!=(c==4) for i,c in enumerate(colours) if c in (ROW,4)):
                continue
        if pivot=="shared-row" and RETURN in colours and 4 in colours:
            tail,head=colours.index(RETURN),colours.index(4)
            if not ((arcs>>(k*tail+head))&1):
                continue
        if pivot=="miss-neutral" and 4 in colours:
            a=colours.index(4)
            if any(i!=a and bool((arcs>>(k*a+i))&1)!=(c in (ROW,RETURN)) for i,c in enumerate(colours)):
                continue
        yield colours,arcs


def split_forced_columns(sizes, groups, pivot, rho, forced_columns):
    if forced_columns is not None:
        if pivot is not None or rho is None or not 0 <= forced_columns <= sizes[COLUMN]:
            raise ValueError("The reach split requires a nonpooled frame and its own column class")
        spare = sizes[COLUMN] - forced_columns
        if spare:
            sizes[COLUMN] = forced_columns
            sizes.append(spare)
            groups.append(COLUMN)


def system(n, d, h, rho, k, simple, underpaid, second_group=False, edge_growth=False, pivot=None, deletion=False,
           no_rich_return=False,common_heads=False,saturated_zero=False,completion=False,max_returns=None,max_reach=False,maximum_count=None,reverse_spare=False,row_case=None,protected=False,
           shared=None,partner_bounds=None,extremal=False,partner_center=False,partner_ports=None,
           shared_ceiling=None,partner_reach=False,parent_cap=False,uniform_shared=None,aggregate=False,partner_rank=None,
           shared_row_floor=None,class_floors=None,forced_columns=None,deletion_cost=False):
    z = n-1-d-h
    pooled = rho is None
    sizes = [d, z if pooled else rho, 0 if pooled else z-rho, h]
    groups = [ROW,RETURN,COLUMN,PARENT]
    special = {"low-row":ROW,"high-row":ROW,"shared-row":ROW,"only-shared-row":ROW,"incoming-row":ROW,"miss-neutral":ROW,"low-neutral":RETURN if pooled else COLUMN}.get(pivot)
    block_size = sizes[special] if special is not None else 0
    if row_case and (rho!=1 or row_case not in ("all","exception") or (row_case=="exception")!=(pivot=="miss-neutral")):
        raise ValueError("The row split applies to a single returning neutral")
    if pivot in ("shared-row","only-shared-row","incoming-row") and rho!=1:
        raise ValueError("The distinguished row is a head of the unique returning neutral")
    if special is not None:
        if block_size < 1 or block_size > d:
            raise ValueError("The distinguished block must be nonempty and admit its small-set test")
        if pivot=="high-row" and (not underpaid or (d-1)*(h-d)-1>=d):
            raise ValueError("This frame does not force a row of indegree at least d")
        sizes[special] -= 1
        sizes.append(1)
        groups.append(special)
    split_forced_columns(sizes, groups, pivot, rho, forced_columns)
    if min(sizes) < 0:
        raise ValueError("Incompatible population sizes")
    rows = [{}, {}]
    data = [([],[],[]), ([],[],[])]
    population = n-1
    extension = population-(k-1)
    count = 0
    for raw, graph in pivot_samples(k,sizes,groups,pivot):
        colours = tuple(groups[i] for i in raw)
        eq, ub = Counter(), Counter()
        eq["mass"] = 1
        def arc(i,j):
            return (graph >> (i*k+j)) & 1
        for v in range(k):
            for u in range(k):
                if v == u:
                    continue
                marked = (u,) + tuple(i for i in range(k) if i not in (u,v))
                flag = rooted_flag(tuple(raw[i] for i in marked),
                    sum(arc(a,b) << (i*(k-1)+j) for i,a in enumerate(marked)
                                                    for j,b in enumerate(marked)))
                def extended(f):
                    return sum(f(i) for i in marked) + extension*f(v)
                if forced_columns is not None and colours[u] == ROW:
                    for other in marked[1:]:
                        if raw[other] == COLUMN and not arc(u, other):
                            paths = extended(lambda i: arc(u, i) * arc(i, other))
                            ub[flag, ("forced_reach", raw[other])] += 1 - paths
                if class_floors is not None:
                    a=colours[u]
                    ub[flag,("floor",a)]+=class_floors[a]-int(a==ROW)-extended(lambda i:arc(i,u))
                if shared_row_floor is not None and colours[u]==ROW:
                    visible=(raw[u]==4 and pivot in ("only-shared-row","shared-row")) or any(
                        colours[i]==RETURN and arc(i,u) for i in marked)
                    if visible:
                        if rho!=1:raise ValueError("This head bound uses the unique returning partner")
                        heads=extended(lambda i:colours[i]==COLUMN and arc(u,i))
                        ub[flag,"many_neutrals"]+=shared_row_floor+1-heads
                if partner_rank is not None:
                    if rho!=1:raise ValueError("The partner ceiling needs a single-return frame")
                    def rank(i):return int(colours[i]==ROW)+extended(lambda z:arc(z,i))
                    def shared_in_frame(i,j):
                        return (colours[i]==colours[j] and (colours[i]==PARENT or
                            (colours[i]==ROW and 2*d+3+h>n) or (colours[i]==COLUMN and 3*d+3>n))
                            or any(arc(i,z) and arc(j,z) for z in marked))
                    for w in marked[1:]:
                        if not arc(u,w) and not arc(w,u) and shared_in_frame(u,w):
                            ub[flag,("partner_rank",raw[w])]+=rank(w)-partner_rank+(h-partner_rank)*(rank(u)-h)
                if uniform_shared is not None:
                    if rho!=1:raise ValueError("The uniform overlap cut needs a single returning partner")
                    C=uniform_shared
                    for w in marked[1:]:
                        if arc(u,w) or arc(w,u):continue
                        same=colours[u]==colours[w]
                        forced=(same and ((colours[u]==ROW and 2*d+3+h>n+C) or
                                          (colours[u]==COLUMN and 3*d+3>n+C)))
                        forced|=(colours[u]==COLUMN and colours[w]==RETURN and shared is not None
                                 and 3*d+3>n+C+shared)
                        if forced:ub[flag,("uniform_hole",raw[w])]+=int(colours[u]==ROW)+extended(lambda i:arc(i,u))-h+1
                    if aggregate:
                        degree=int(colours[u]==ROW)+extended(lambda i:arc(i,u))
                        same=(colours[u]==ROW and 2*d+3+h>n+C) or (colours[u]==COLUMN and 3*d+3>n+C)
                        if same:
                            group_size=d if colours[u]==ROW else z-1
                            holes=extended(lambda i:colours[i]==colours[u] and i!=u and not arc(u,i) and not arc(i,u))
                            ub[flag,"group_holes"]+=holes-(group_size-1)*(h-degree)
                        if colours[u]==PARENT:
                            for group,overlap,pop in ((COLUMN,0,z-1),(RETURN,shared,1)):
                                gap=h+2*d+3-n-overlap
                                if gap<=0:continue
                                heads=extended(lambda i:colours[i]==group and arc(u,i))
                                ub[flag,("parent_count",group)]+=gap*heads-pop*(h-degree)
                                if any(colours[i]==group and arc(u,i) for i in marked):
                                    ub[flag,("parent_seen",group)]+=degree-h+gap
                if parent_cap and colours[u]==PARENT and any(colours[i]==RETURN and arc(u,i) for i in marked):
                    if rho!=1 or shared is None:raise ValueError("A common-parent cap requires a fixed common-head count")
                    ub[flag,"common_parent"]+=extended(lambda i:arc(i,u))-(n-2*d-3+shared)
                if shared_ceiling is not None or partner_reach:
                    if rho!=1:raise ValueError("The fixed partner must be unique")
                    for other in marked[1:]:
                        if arc(u,other) or arc(other,u):continue
                        if shared_ceiling is not None:
                            common=extended(lambda i:arc(u,i)*arc(other,i))+int(colours[u]==PARENT and colours[other]==PARENT)
                            indeg0=int(colours[u]==ROW)+extended(lambda i:arc(i,u))
                            ub[flag,("overlap_cap",raw[other])]+=common-shared_ceiling+(d-shared_ceiling)*(indeg0-h)
                        if partner_reach and (colours[u]==RETURN or (colours[u]==ROW and colours[other]==RETURN)):
                            paths=extended(lambda i:arc(u,i)*arc(i,other))+int(colours[u]==PARENT and colours[other]==ROW)
                            ub[flag,("partner_reach",raw[other])]+=1-paths
                if shared is not None or partner_bounds is not None or partner_ports:
                    if rho!=1:raise ValueError("The partner needs to be unique")
                    for p in ((u,) if partner_center else marked):
                        if colours[p]!=RETURN:continue
                        if shared is not None:
                            eq[flag,"shared"]+=extended(lambda i:colours[i]==ROW and arc(p,i))-shared
                        if partner_bounds is not None:
                            low,high=partner_bounds
                            pi=extended(lambda i:arc(i,p))
                            ub[flag,"partner_lower"]+=low-pi
                            ub[flag,"partner_upper"]+=pi-high
                        for direction,colour,low,high in partner_ports or ():
                            observed=extended(lambda i:colours[i]==colour and (arc(p,i) if direction=="out" else arc(i,p)))
                            ub[flag,("port_lower",direction,colour)]+=low-observed
                            ub[flag,("port_upper",direction,colour)]+=observed-high
                if extremal:
                    frame=(*marked,k)
                    def edge(i,j):
                        if i==k:return j!=k and colours[j]==ROW
                        if j==k:return colours[i]==PARENT
                        return arc(i,j)
                    def indeg(i):return h if i==k else int(colours[i]==ROW)+extended(lambda j:arc(j,i))
                    for t in frame:
                        if t==u or edge(t,u) or edge(u,t):continue
                        paths=extended(lambda i:edge(t,i)*edge(i,u))+edge(t,k)*edge(k,u)
                        for b in frame:
                            if not edge(u,b):continue
                            key=("switch",4 if b==k else raw[b],4 if t==k else raw[t])
                            ub[flag,key]+=indeg(t)-indeg(b)+1-(h+1)*paths
                if maximum_count is not None:
                    if h!=d+1:raise ValueError("The maximum count equals the total deficit at ceiling d+1")
                    def indegree(a):return int(colours[a]==ROW)+extended(lambda i:arc(i,a))
                    for mask in range(1,1<<len(marked)):
                        selected=[a for j,a in enumerate(marked) if mask>>j&1]
                        key=tuple(sorted(raw[a] for a in selected))
                        ub[flag,("deficit",key)]+=sum(d-indegree(a) for a in selected)-maximum_count
                    for mask in range(1,(1<<4)-1):
                        ub["class_deficit",mask]+=population*int(mask>>colours[u]&1)*(d-indegree(u))-maximum_count
                if reverse_spare and colours[u]==COLUMN:
                    if rho is None or rho>=d or z>=d:raise ValueError("The spare-row hypotheses are required")
                    ub[flag,"reverse_spare"]+=1-extended(lambda i:colours[i]==PARENT and arc(u,i))
                if max_reach:
                    if rho is None:
                        raise ValueError("Maximum-return replacement needs a split frame")
                    if colours[u] in (RETURN,COLUMN):
                        ub[flag,"root_reach"]+=1-extended(lambda t:(colours[t]==ROW)*arc(t,u))
                    if colours[u]==ROW:
                        for target in marked[1:]:
                            if colours[target]==COLUMN and not arc(u,target):
                                ub[flag,"new_return"]+=1-extended(lambda t:arc(u,t)*arc(t,target))
                if max_returns is not None:
                    if rho is None or not 0<=rho<=max_returns<=z:
                        raise ValueError("A split root and a uniform ceiling on returns at every maximum are required")
                    witnesses=(*marked,k)
                    def edge(i,j):
                        if i==k:return j!=k and colours[j]==ROW
                        if j==k:return colours[i]==PARENT
                        return arc(i,j)
                    def visible_return(t):
                        if t==u or edge(u,t) or edge(t,u):return 0
                        if t==k:return int(colours[u]==RETURN)
                        dense=(colours[t]==colours[u] and (colours[u]==PARENT or
                            (colours[u]==ROW and 2*d>n-h-1) or (colours[u]==COLUMN and 2*d>n-d-1)))
                        return int(dense or any(edge(u,j) and edge(t,j) for j in witnesses))
                    counted=visible_return(k)+extended(visible_return)
                    indeg=int(colours[u]==ROW)
                    indeg+=extended(lambda t:arc(t,u))
                    ub[flag,"return_penalty"]+=counted-max_returns+(z-max_returns+1)*(indeg-h)
                    if sum(visible_return(t) for t in witnesses)>max_returns:
                        ub[flag,"excess_returns"]+=indeg-h+1
                if completion or protected:
                    if k!=4 or (completion and rho!=0):raise ValueError("Completion requires four labels and the legacy setting requires zero returns")
                    if protected and max_returns is None:raise ValueError("Protected parents require the return ceiling")
                    frame=(*marked,k)
                    def link(i,j):
                        if i==k:return j!=k and colours[j]==ROW
                        if j==k:return colours[i]==PARENT
                        return arc(i,j)
                    def observed(f):
                        return extended(f)+f(k)
                    def dense(i,j):
                        if k in (i,j) or colours[i]!=colours[j]:return False
                        return (colours[i]==PARENT or
                                (colours[i]==ROW and n-h-1<2*d) or
                                (colours[i]==COLUMN and n-d-1<2*d))
                    indeg=observed(lambda i:link(i,u))
                    strangers=[x for x in frame if x!=u and not link(x,u) and not link(u,x)]
                    conflict=[x for x in strangers if dense(u,x) or any(link(u,i) and link(x,i) for i in frame)]
                    unseen=[x for x in strangers if not any(link(u,i) and link(i,x) for i in frame)]
                    miss={x:1-observed(lambda i:link(u,i)*link(i,x)) for x in unseen}
                    from itertools import combinations
                    sets=[(),*combinations(conflict,1 if completion else max_returns+1)]
                    for saved in sets:
                        cand=[x for x in unseen if x not in saved]
                        for mask in range(1<<len(cand)):
                            group=[x for j,x in enumerate(cand) if mask>>j&1]
                            if not group and not saved:continue
                            key=("complete",bool(saved),tuple(sorted(4 if x==k else colours[x] for x in group)))
                            ub[flag,key]+=indeg-h+int(bool(saved))+sum(miss[x] for x in group)
                if saturated_zero:
                    if rho!=0:raise ValueError("Row replacement requires the zero-return maximum frame")
                    if colours[u]==COLUMN:
                        ub[flag,"rich_reach"]+=1-extended(lambda i: (colours[i]==ROW)*arc(i,u))
                    if colours[u]==ROW:
                        for target in marked[1:]:
                            if colours[target]!=COLUMN or arc(u,target):continue
                            ub[flag,"row_reach"]+=1-extended(lambda i: arc(u,i)*arc(i,target))
                if common_heads:
                    # The distinguished root is the additional label k.
                    def edge(i,j):
                        if i==k:return j!=k and colours[j]==ROW
                        if j==k:return colours[i]==PARENT
                        return arc(i,j)
                    _,i,j=marked
                    for name,S in (("pair",(i,j)),("root_pair",(u,k)),("triple",marked),
                                   ("root_triple",(i,j,k))):
                        common=lambda x: all(edge(s,x) for s in S)
                        forced=(completion or protected) and len(S)==2 and dense(*S)
                        if not forced and not any(common(x) for x in (*marked,k)):continue
                        def contribution(x):
                            return 3*int(x in S or any(edge(x,s) for s in S))+2*int(common(x))
                        ub[flag,"common_"+name]+=extended(contribution)+contribution(k)+1+3*d-3*n
                if deletion_cost:
                    if k != 4 or d < 5 or not 4 < n <= 3*d:
                        raise ValueError("Four deletions require the previous triangle rung and at least five heads")
                    # Delete the root and the three fixed labels. Every survivor
                    # pays once for each deleted head after the first.
                    hits = int(colours[v] == PARENT) + sum(arc(v, i) for i in marked)
                    ub[flag, "four_deletion_cost"] += 3*d + 2 - n - extension * max(0, hits - 1)
                if deletion:
                    assert k == 4 and 3 < n <= 3*d
                    # A previous degree-(d-1) rung forces a survivor that hits
                    # at least two of the three deleted vertices.
                    if sum(colours[i]==ROW for i in marked)<2:
                        ub[flag,"bank_three"] += 1-extension*int(sum(arc(v,i) for i in marked)>=2)
                    others=[i for i in marked if i!=u]
                    def root_hit(i):
                        return int((colours[i]==PARENT)+sum(arc(i,j) for j in others)>=2)
                    ub[flag,"bank_root"] += 1-root_hit(u)-extension*root_hit(v)
                for colour in range(len(sizes)):
                    if colour!=PARENT:
                        eq[flag,colour] += extended(lambda i: raw[i]==colour)-sizes[colour]
                a = colours[u]
                if raw[u]==4 and special is not None and pivot not in ("shared-row","only-shared-row","incoming-row","miss-neutral"):
                    if pivot=="high-row":
                        ub[flag,"high_row"] += d-1-extended(lambda i: arc(i,u))
                    else:
                        ub[flag,"small_head"] += extended(lambda i: (colours[i]==special)*arc(u,i))-(block_size-1)//3
                eq[flag,"out"] += extended(lambda i: arc(u,i)) + (a==PARENT)-d
                ub[flag,"in"] += extended(lambda i: arc(i,u)) + (a==ROW)-h
                if no_rich_return:
                    # The extra index k is the original root outside the sample.
                    # A vertex with no returning neutral cannot share a successor
                    # with a vertex to which it is nonadjacent.
                    def seen_arc(i,j):
                        if i==k:return j!=k and colours[j]==ROW
                        if j==k:return colours[i]==PARENT
                        return arc(i,j)
                    frame=(*marked,k)
                    if any(i!=u and not seen_arc(i,u) and not seen_arc(u,i) and
                           any(seen_arc(u,j) and seen_arc(i,j) for j in frame) for i in frame):
                        ub[flag,"nonrich"] += extended(lambda i: arc(i,u))+(a==ROW)-d
                non_return_hit = (a==ROW and (rho==0 or row_case=="all" or (row_case=="exception" and raw[u]!=4))) or (not simple and any(
                    colours[i]==COLUMN and arc(u,i) for i in marked))
                if (rho == 0 or (second_group and rho is not None)) and a == ROW and non_return_hit:
                    # Add the two budgets on a row, cancel its d heads, and round.
                    row_ceiling = (6*z+3*h+2*rho-5*d-2)//3
                    ub[flag,"row_ceiling"] += extended(lambda i: arc(i,u))+1-row_ceiling
                known = any(colours[i]==ROW and arc(u,i) for i in marked)
                must_hit = (known and not simple) or (a==ROW and d>z) or (a==RETURN and not pooled)
                if must_hit:
                    heads = extended(lambda i: (colours[i]==ROW)*arc(u,i))
                    parents = extended(lambda i: (colours[i]!=PARENT)*arc(i,u))
                    ub[flag,"budget"] += 3*parents + 2*heads + (1 if a==PARENT else 4) - 3*z
                    ub[flag,"hit"] += 1-heads
                if (rho == 0 or (second_group and rho is not None)) and non_return_hit:
                    # The nonreturning neutrals all have d heads among neutrals and parents.
                    heads = extended(lambda i: (colours[i]==COLUMN)*arc(u,i))
                    parents = extended(lambda i: (colours[i] in ((RETURN,COLUMN,PARENT) if row_case else (COLUMN,PARENT)))*arc(i,u))
                    ub[flag,"neutral_budget"] += 3*parents+2*heads+(1 if a==ROW else 4)-3*(z+h-d)
                if edge_growth:
                    indeg = extended(lambda i: arc(i,u))+(a==ROW)
                    for group,hit in ((ROW,must_hit),(COLUMN,non_return_hit and rho is not None)):
                        if not hit:
                            continue
                        heads = extended(lambda i: (colours[i]==group)*arc(u,i))
                        for target_colour in range(4):
                            targets = [t for t in marked if colours[t]==target_colour and arc(u,t)]
                            if not targets:
                                continue
                            value = len(targets)*(3*indeg+2*heads+4-3*d)
                            for t in targets:
                                if group==ROW:
                                    inside = extended(lambda i: (colours[i]!=PARENT)*arc(t,i))
                                else:
                                    inside = extended(lambda i: (colours[i]!=ROW)*arc(t,i))
                                value -= 3*inside
                            ub[flag,("edge_growth",group,target_colour)] += value
        if underpaid:
            cap = (d-1)*(h-d)-1
            target = d*(d-1)-cap  # the root itself supplies one arc into each row
            row_in = sum(arc(i,j) for i in range(k) for j in range(k) if colours[j]==ROW)
            ub["row_total"] = target*k*(k-1)-population*(population-1)*row_in
        for side,values in enumerate((eq,ub)):
            rr,cc,vv = data[side]
            for key,val in values.items():
                if val:
                    rr.append(rows[side].setdefault(key,len(rows[side])))
                    cc.append(count)
                    vv.append(val)
        count += 1
    (eq,ub) = [coo_matrix((vv,(rr,cc)),shape=(len(rows[s]),count)).tocsr()
               for s,(rr,cc,vv) in enumerate(data)]
    return eq,ub,rows


def certificate(eq,ub,rows,seconds,target,parameters):
    # Removing the mass row leaves homogeneous inequalities. Strict positivity of
    # every column excludes any nonempty graph population. Split signed equalities.
    terms = [(key,i) for key,i in rows[0].items() if key!="mass"]
    equality = eq[[i for _,i in terms]].T
    matrix = hstack((equality,-equality,ub.T),format="csr")
    dual = linprog(np.ones(matrix.shape[1]),A_ub=-matrix,b_ub=-np.ones(matrix.shape[0]),
                   bounds=(0,None),method="highs-ipm",options={"time_limit":seconds})
    if not dual.success:
        print(f"  dual status={dual.status}",flush=True)
        return
    m = len(terms)
    signed = dual.x[:m]-dual.x[m:2*m]
    unsigned = dual.x[2*m:]
    for scale in (10**5,10**7,10**9,10**11):
        yi = [round(float(x)*scale) for x in signed]
        zi = [max(0,round(float(x)*scale)) for x in unsigned]
        exact = [0]*eq.shape[1]
        for mat,indices,values in ((eq,[i for _,i in terms],yi),(ub,range(len(zi)),zi)):
            for i,w in zip(indices,values):
                if w:
                    for pos in range(mat.indptr[i],mat.indptr[i+1]):
                        exact[mat.indices[pos]] += w*int(mat.data[pos])
        minimum = min(exact)
        if minimum > 0:
            record = dict(parameters,minimum=minimum,
                equalities=[[key,w] for (key,_),w in zip(terms,yi) if w],
                inequalities=[[key,zi[i]] for key,i in rows[1].items() if zi[i]])
            target.write_text(json.dumps(record,separators=(",",":"))+"\n")
            print(f"  exact integer minimum={minimum} certificate={target}",flush=True)
            return
    raise ArithmeticError("Rounded dual has no strict exact margin")


def test(n, d, h, rho, k, seconds, simple, certificates, underpaid, second_group=False, edge_growth=False, pivot=None):
    eq,ub,rows = system(n,d,h,rho,k,simple,underpaid,second_group,edge_growth,pivot)
    count = eq.shape[1]
    rhs = np.zeros(eq.shape[0])
    rhs[rows[0]["mass"]] = 1
    result = linprog(np.zeros(count), A_eq=eq,b_eq=rhs,A_ub=ub,b_ub=np.zeros(ub.shape[0]),
                     method="highs-ipm",options={"time_limit":seconds})
    print(f"n={n} d={d} h={h} neutral={n-1-d-h} returns={rho} k={k} types={count} simple={simple} "
          f"underpaid={underpaid} second_group={second_group} edge_growth={edge_growth} pivot={pivot} status={result.status} seconds_limit={seconds}",flush=True)
    if certificates and result.status==2:
        certificates.mkdir(parents=True,exist_ok=True)
        tag = "pooled" if rho is None else str(rho)
        target = certificates/f"n{n}_d{d}_h{h}_r{tag}.json"
        certificate(eq,ub,rows,seconds,target,dict(n=n,d=d,h=h,rho=rho,k=k,simple=simple,
                    underpaid=underpaid,second_group=second_group,edge_growth=edge_growth,pivot=pivot))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d",type=int)
    parser.add_argument("--order",type=int)
    parser.add_argument("--parents",nargs="+",type=int)
    parser.add_argument("--split",action="store_true")
    parser.add_argument("--returns",nargs="+",type=int)
    parser.add_argument("--underpaid",action="store_true",help="Assume the chosen root pays below the sharp transport threshold")
    parser.add_argument("--second-group",action="store_true",help="Apply confinement to the nonreturning neutrals even when some other neutrals return")
    parser.add_argument("--edge-growth",action="store_true",help="Test the confined-head growth inequality at every retained outgoing arc")
    parser.add_argument("--pivot",choices=("low-row","low-neutral","high-row"))
    parser.add_argument("--simple",action="store_true",help="Use only budgets certain from the vertex colour")
    parser.add_argument("--certificates",type=Path)
    parser.add_argument("--k",type=int,default=4)
    parser.add_argument("--seconds",type=int,default=80)
    args = parser.parse_args()
    n = args.order or 3*args.d
    # Applying the neighbourhood budget with A=B=the entire graph bounds h above.
    upper = (3*n - 5*args.d - 4)//3
    for h in args.parents or range(args.d,upper+1):
        if args.underpaid and h <= args.d:
            continue
        cases = args.returns if args.returns is not None else (range(n-args.d-h) if args.split else (None,))
        for rho in cases:
            test(n,args.d,h,rho,args.k,args.seconds,args.simple,args.certificates,args.underpaid,args.second_group,args.edge_growth,args.pivot)
