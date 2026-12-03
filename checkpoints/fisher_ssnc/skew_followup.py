"""Second-pass skew games, saturated costs and stress tests on the archived vertex order."""
import gzip
import json
import os
import random
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np
from discover import cycle, empty, game, matrices, maximal, packed, random_graph, score, substitute

PARAMETERS = [(1,0),(Fraction(1,2),0),(1,1),(0,0),(-1,0),(0,1),(0,-1),
              (-1,1),(1,-1),(2,0),(-1,-1),(Fraction(1,2),Fraction(1,2))]
def adj(rows):
    return np.array([[(r>>j)&1 for j in range(len(rows))] for r in rows],dtype=int)

def certify_skew(k,m,l,p,sols):
    flags = {}
    for name,a,sol in zip(("S","L"),(m,l),sols):
        valid = score(p,a)>=0
        # If an unrestricted optimum is a skew equilibrium it is a joint witness too.
        prior = np.array(sol["p"],dtype=object)
        common = valid or score(prior,k)>=0 or game(np.column_stack((k,a)))[2]>=0
        flags[name]=[bool(valid),bool(common)]
    return flags

def max_independent(a):
    graph=a+a.T
    best=0
    sets=[]
    def go(candidates, chosen):
        nonlocal best,sets
        if len(chosen)+len(candidates)<best:
            return
        if not candidates:
            if len(chosen)>best:
                best=len(chosen); sets=[]
            sets.append(chosen)
            return
        u=candidates[0]
        tail=candidates[1:]
        go([v for v in tail if not graph[u,v]],chosen+[u])
        go(tail,chosen)
    go(list(range(len(a))),[])
    return sets

def saturated(a,m,l,sols):
    eye=np.eye(len(a),dtype=int)
    miss=1-eye-a-a.T
    b=m+a
    if np.trace((a@a)@a) or not np.array_equal(b,miss):
        return None
    c=eye+a+2*a.T
    d=eye+3*a.T
    assert np.array_equal(m.T,1-c) and np.array_equal(l.T,1-d)
    assert np.array_equal(c+c.T,d+d.T)
    s,pi=[np.array(sol["p"],dtype=object) for sol in sols]
    e=2*eye+3*(a+a.T)
    sym,opp,_=game(-e.T)
    independent=max_independent(a)
    energy=[]
    for subset in independent:
        v=np.zeros(len(a),dtype=object); v[subset]=1
        assert sum(v*(c@v))==len(subset)
        energy.append(score(v,m)>=0)
    # Optimum-face intersection via stacking exact scaled inequalities at their two values.
    ts,tl=[Fraction(sol["t"]) for sol in sols]
    joint=np.column_stack((ts.denominator*m-ts.numerator,tl.denominator*l-tl.numerator))
    overlap=score(s,joint)>=0 or score(pi,joint)>=0 or game(joint)[2]>=0
    return dict(n=len(a),S=str(ts),L=str(tl),S_at_pi=str(score(pi,m)),L_at_S=str(score(s,l)),
                equal_distributions=bool(all(s*sum(pi)==pi*sum(s))),common_optimum=bool(overlap),
                independence=len(independent[0]),energy_any=any(energy),energy_all=all(energy),
                sym_cost_minimax_S=bool(score(sym,m)>=0),sym_opponent_S=bool(score(opp,m)>=0),
                S_weights=s.tolist(),pi_weights=pi.tolist())

def one(item):
    a=adj(item["rows"]); m,l,b,miss,paths=matrices(a)
    k1=a-a.T; k2=b-b.T; k3=paths-paths.T
    tested={}
    sols=[item["S"],item["L"]]
    for alpha,beta in PARAMETERS:
        alpha,beta=Fraction(alpha),Fraction(beta)
        den=alpha.denominator*beta.denominator
        k=den*k2+int(den*alpha)*k1+int(den*beta)*k3
        for sign in ([1,-1] if (alpha,beta) in [(1,0),(Fraction(1,2),0),(1,1)] else [1]):
            matrix=sign*k
            p=game(matrix)[0]
            tested[f"{alpha},{beta},{sign}"]=certify_skew(matrix,m,l,p,sols)
    return dict(name=item["name"],kind=item["kind"],rows=item["rows"],oldFail=Fraction(item["common"]["t"])<0,
                triangleFree=not bool(np.trace(paths@a)),games=tested,sat=saturated(a,m,l,sols))

def exact_solution(mat):
    p,w,t=game(mat)
    return dict(p=p.tolist(),w=w.tolist(),t=str(t))

def extra_saturated():
    from discover import rng
    rng.seed(74493)
    rows={}
    for n in range(4,15):
        seen=set()
        # Some small orders have few labelled maximal graphs with this fixed Hamilton cycle.
        for trial in range(220):
            a=maximal(n,cycle(n)) if trial%3 else maximal(n)
            key=tuple(packed(a))
            if key in seen: continue
            seen.add(key); m,l,*_=matrices(a)
            x=saturated(a,m,l,[exact_solution(m),exact_solution(l)])
            assert x is not None
            rows[str(key)]=x
    return rows

def class_stress():
    rr=random.Random(88136)
    from discover import rng
    rng.seed(97341)
    counts=Counter()
    for _ in range(2200):
        base=random_graph(rr.randint(2,6),rr.random())
        blocks=[random_graph(rr.randint(1,4),rr.random()) for _ in base]
        full=substitute(base,blocks)
        start=np.cumsum([0]+[len(a) for a in blocks])
        base_m=matrices(base)[:2]; full_m=matrices(full)[:2]
        inner=[matrices(x)[:2] for x in blocks]
        for idx,(a,m) in enumerate(zip(base_m,full_m)):
            p=game(a)[0]
            v=[game(b[idx])[0] for b in inner]
            from math import lcm
            scale=lcm(*(sum(k) for k in v))
            lift=np.concatenate([s*t*(scale//sum(t)) for s,t in zip(p,v)])
            for i,t in enumerate(v):
                part=(lift@m)[start[i]:start[i+1]]
                assert all(part==scale*(p@a)[i]+p[i]*(scale//sum(t))*(t@inner[i][idx]))
            assert score(lift,m)>=0
        counts["substitutions"]+=1
        n=rr.randint(4,16)
        a=random_graph(n,1)
        u,v=rr.sample(range(n),2)
        a[u,v]=a[v,u]=0
        m,l=matrices(a)[:2]
        counts["one_missing"]+=1
        counts["one_missing_S_negative"]+=int(game(m)[2]<0)
        counts["one_missing_L_negative"]+=int(game(l)[2]<0)
        # Cyclic round digraphs and their tournament substitutions are locally out-tournament.
        k=rr.randint(1,(n-1)//2)
        a=cycle(n,k)
        full=substitute(a,[random_graph(rr.randint(1,2),1) for _ in a])
        assert all(not np.any(np.triu((1-full-full.T)[np.ix_(r,r)],1)) for r in
                   [np.flatnonzero(row) for row in full])
        for name,target in zip(("S","L"),matrices(full)[:2]):
            counts["round_"+name+"_negative"]+=int(game(target)[2]<0)
        counts["round"]+=1
    return counts

def run():
    with gzip.open("duals.jsonl.gz","rt") as f:
        items=[json.loads(x) for x in f]
    unique={tuple(x["rows"]):x for x in items}
    with ProcessPoolExecutor(max_workers=min(6,len(os.sched_getaffinity(0)))) as pool:
        records={}
        for i,r in enumerate(pool.map(one,unique.values(),chunksize=8)):
            records[tuple(r["rows"])]=r
            if i%300==0: print("skew",i,flush=True)
    with gzip.GzipFile("skew_cases.jsonl.gz","wb",mtime=0) as fp:
        for item in items:
            graph = dict(records[tuple(item["rows"])], name=item["name"], kind=item["kind"])
            fp.write((json.dumps(graph,separators=(",",":"))+"\n").encode())
    summary={}
    for item in items:
        r=records[tuple(item["rows"])]
        for param,tests in r["games"].items():
            count=summary.setdefault(param,Counter())
            for name,(selected,exists) in tests.items():
                count[name+"_selected_fail"]+=not selected
                count[name+"_all_fail"]+=not exists
                if r["oldFail"]: count["old_"+name+"_all_fail"]+=not exists
    sat=[r for r in records.values() if r["sat"] is not None and len(r["rows"])<=14]
    satmore=extra_saturated()
    result=dict(games=summary,saturated_archive=sat,saturated_extra=satmore)
    Path("skew_summary.json").write_text(json.dumps(result,separators=(",",":")))
    print("skew done",len(sat),len(satmore),flush=True)
    Path("class_stress.json").write_text(json.dumps(class_stress(),indent=2))
    print("class stress done",flush=True)
if __name__=="__main__":
    run()
