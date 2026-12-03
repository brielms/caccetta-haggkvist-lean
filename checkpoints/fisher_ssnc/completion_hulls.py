"""Certified completion hulls. Column generation searches for an improving completion by SMT."""
import gzip
import itertools
import json
import os
import random
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
import numpy as np
import z3
from discover import cycle, game, matrices, packed, score
from skew_followup import adj


def row_cost(p, mode, mat, threshold, target):
    if mode=="selected":
        return sum(target)*p-sum(p)*target
    return threshold.denominator*(p@mat)-threshold.numerator*sum(p)


def hull_game(R):
    try:
        return game(R)
    except (AssertionError, ArithmeticError):
        # Only the sign is needed. Exact linear feasibility gives a mixture or a strict separator.
        from math import lcm
        def nonnegative(M,strict):
            s=z3.SolverFor("QF_LRA")
            x=[z3.Real(f"h{i}") for i in range(len(M))]
            s.add(*[v>=0 for v in x])
            if not strict: s.add(z3.Sum(x)==1)
            for col in M.T:
                s.add(z3.Sum([int(a)*v for a,v in zip(col,x)]) >= int(strict))
            if s.check()!=z3.sat: return None
            model=s.model()
            vals=[model.eval(v,model_completion=True) for v in x]
            d=lcm(*(v.denominator_as_long() for v in vals))
            return np.array([v.numerator_as_long()*(d//v.denominator_as_long()) for v in vals],dtype=object)
        h=nonnegative(R,False)
        if h is not None:
            assert min(h@R)>=0
            return h,None,Fraction(0)
        w=nonnegative(-R.T,True)
        assert w is not None and max(R@w)<0
        return None,w,Fraction(-1)


def seek_atom(a, allowed, coeff, milliseconds):
    # Orient missing edges outside the support toward it. This maximizes the
    # outside losing-game constraints. All remaining unknowns lie within the face.
    n=len(a); keep=set(allowed)
    s=z3.SolverFor("QF_LRA"); s.set(timeout=milliseconds)
    x={i:z3.Real(f"x{i}") for i in allowed}
    s.add(*[v>=0 for v in x.values()],z3.Sum(list(x.values()))==1)
    s.add(z3.Sum([int(coeff[i])*v for i,v in x.items()])>=0)
    bits={}
    for u in range(n):
        terms=[]
        for v,pv in x.items():
            if u==v: continue
            if a[u,v]: terms.append(pv)
            elif a[v,u]: terms.append(-pv)
            elif u not in keep: terms.append(pv)
            else:
                i,j=sorted((u,v))
                y=bits.setdefault((i,j),z3.Bool(f"b{i}_{j}"))
                terms.append(z3.If(y,pv,-pv) if u==i else z3.If(y,-pv,pv))
        s.add(z3.Sum(terms)>=0)
    ans=s.check()
    if ans!=z3.sat:
        return str(ans),None
    model=s.model(); t=a.copy()
    for i,j in itertools.combinations(range(n),2):
        if t[i,j] or t[j,i]: continue
        if (i,j) in bits:
            direction=z3.is_true(model.eval(bits[i,j],model_completion=True))
        else:
            direction=i not in keep
        t[i,j],t[j,i]=int(direction),int(not direction)
    p=game(t.T-t)[0]
    assert all(p[i]==0 for i in range(n) if i not in keep) and p@coeff>=0
    return "sat",(p,t)


def one(item):
    a=adj(item["rows"]); n=len(a); m,l,b,miss,paths=matrices(a)
    missing=list(zip(*np.where(np.triu(miss,1))))
    rng=random.Random(str(item["rows"]))
    atoms={}; full={}
    def add(p,t):
        key=tuple(p)
        if key not in atoms: atoms[key]=packed(t)
    def tournament(bits):
        t=a.copy()
        for (i,j),bit in zip(missing,bits):
            t[i,j],t[j,i]=int(bit),int(not bit)
        return t
    def sample(bits):
        t=tournament(bits);p=game(t.T-t)[0];add(p,t)
        return p
    rules={}
    for label,ranking in [("exact",b-b.T),("paths",paths-paths.T)]:
        for sign in (1,-1):
            p=sample([sign*ranking[i,j]>=0 for i,j in missing])
            rules[f"{label}{sign}"]=[str(score(p,m)),str(score(p,l))]
    if len(missing)<=8:
        for bits in itertools.product((0,1),repeat=len(missing)): sample(bits)
        full[tuple(range(n))]=True
    else:
        for _ in range(60):
            sample([rng.getrandbits(1) for e in missing])
    def all_on_face(face):
        face=tuple(face)
        if face in full: return full[face]
        if tuple(range(n)) in full: return True
        keep=set(face)
        edges=[(i,j) for i,j in missing if i in keep and j in keep]
        if len(edges)>7: return False
        t=tournament([i not in keep for i,j in missing])
        for bits in itertools.product((0,1),repeat=len(edges)):
            for (i,j),v in zip(edges,bits): t[i,j],t[j,i]=v,1-v
            sub=t[np.ix_(face,face)]
            q=game(sub.T-sub)[0]
            p=np.zeros(n,dtype=object);p[list(face)]=q
            if score(p,t.T-t)==0: add(p,t)
        full[face]=True
        return True
    queries={}
    for lab,mat in [("S",m),("L",l)]:
        sol=item[lab]
        pstar=np.array(sol["p"],dtype=object);op=np.array(sol["w"],dtype=object)
        val=Fraction(sol["t"])
        for mode in ["selected","optimal","feasible"]:
            t=val if mode=="optimal" else Fraction(0)
            if mode=="selected": face=tuple(map(int,np.flatnonzero(pstar)))
            elif t==val: face=tuple(i for i in range(n) if Fraction((mat@op)[i],sum(op))==val)
            else: face=tuple(range(n))
            exhaustive=all_on_face(face); outside=set(range(n))-set(face)
            for iteration in range(5):
                ps=[np.array(p,dtype=object) for p in atoms if all(p[i]==0 for i in outside)]
                if ps:
                    R=np.array([row_cost(p,mode,mat,t,pstar) for p in ps],dtype=object)
                    h,w,margin=hull_game(R)
                    if margin>=0:
                        combo=[dict(p=ps[i].tolist(),T=atoms[tuple(ps[i])],h=int(h[i]))
                               for i in np.flatnonzero(h)]
                        answer=dict(status="yes",atoms=combo)
                        break
                else:
                    w=np.zeros(n,dtype=object); w[0]=1
                if exhaustive:
                    answer=dict(status="no",proof="enumerated face",face=face,w=w.tolist())
                    break
                if iteration==4:
                    answer=dict(status="unknown",reason="column limit")
                    break
                coeff=(sum(pstar)*w-int(pstar@w) if mode=="selected"
                       else t.denominator*(mat@w)-t.numerator*sum(w))
                if not ps: coeff=np.zeros(n,dtype=object)
                status,atom=seek_atom(a,face,coeff,300)
                if atom is not None:
                    add(*atom)
                elif status=="unsat":
                    answer=dict(status="no",proof="SMT face separator",face=face,w=w.tolist())
                    break
                else:
                    answer=dict(status="unknown",reason="SMT timeout")
                    break
            queries[lab+"_"+mode]=answer
    return dict(name=item["name"],rows=item["rows"],unrestricted={k:item[k] for k in ("S","L")},
                missing=len(missing),atoms=len(atoms),rules=rules,queries=queries)


def run():
    with gzip.open("duals.jsonl.gz","rt") as f:
        items=[x for x in map(json.loads,f) if Fraction(x["common"]["t"])<0]
    a=cycle(5,2)
    for edge in [(0,2),(0,1)]:
        t=a.copy();t[edge]=0
        item=dict(name=f"C5 minus {edge}",rows=packed(t))
        for k,M in zip(("S","L"),matrices(t)[:2]):
            p,w,v=game(M);item[k]=dict(p=p.tolist(),w=w.tolist(),t=str(v))
        items.insert(0,item)
    six=[x for x in items if x["rows"]==[2,4,8,16,32,5]][0]
    items.insert(0,six)
    # Deduplicate labelled inputs for the solvers, and restore benchmark multiplicities for counts.
    unique={tuple(item["rows"]):item for item in items}
    records={}
    with ProcessPoolExecutor(max_workers=min(4,len(os.sched_getaffinity(0)))) as pool:
        for i,r in enumerate(pool.map(one,unique.values(),chunksize=1)):
            records[tuple(r["rows"])]=r
            if i<3 or i%50==0: print(i,r["name"],{k:v["status"] for k,v in r["queries"].items()},flush=True)
    counts=Counter();rule_counts=Counter()
    for item in items[3:]:
        r=records[tuple(item["rows"])]
        for k,v in r["queries"].items(): counts[k+"_"+v["status"]]+=1
        for rule,scores in r["rules"].items():
            for name,s in zip(("S","L"),scores): rule_counts[rule+name]+=int(Fraction(s)>=0)
    with gzip.GzipFile("hull_cases.jsonl.gz","wb",mtime=0) as f:
        for r in records.values(): f.write((json.dumps(r,separators=(",",":"))+"\n").encode())
    result=dict(entries=len(items)-3,counts=counts,rules=rule_counts,
                named=[records[tuple(item["rows"])] for item in items[:3]])
    Path("hull_summary.json").write_text(json.dumps(result,indent=2))
    print("completed",counts,flush=True)
if __name__=="__main__": run()
