"""Check symmetric Nash interpretations and exact exclusion of all completion strategies."""
import gzip
import itertools
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
import numpy as np
import z3
from discover import game, matrices, packed, score
from skew_followup import adj

def nash(rows):
    a=adj(rows);n=len(a)
    c=np.eye(n,dtype=int)+a+2*a.T
    p=[z3.Real(f"x{i}") for i in range(n)];v=z3.Real("v")
    cp=[z3.Sum([int(a)*x for a,x in zip(row,p)]) for row in c]
    result={}
    for maximizing in (True,False):
        s=z3.SolverFor("QF_LRA");s.set(timeout=2500)
        s.add(*[x>=0 for x in p],z3.Sum(p)==1,*[cost<=1 for cost in cp])
        for x,cost in zip(p,cp):
            s.add(cost<=v if maximizing else cost>=v,z3.Or(x==0,cost==v))
        ans=s.check(); entry=dict(status=str(ans))
        if ans==z3.sat:
            m=s.model();entry["p"]=[str(m.eval(x)) for x in p];entry["v"]=str(m.eval(v))
        result["payoff" if maximizing else "cost"]=entry
    return tuple(rows),result

def audit():
    from ast import literal_eval
    stats=json.loads(Path("skew_summary.json").read_text())
    rows={tuple(x["rows"]) for x in stats["saturated_archive"]}
    more={tuple(literal_eval(k)) for k in stats["saturated_extra"]}
    with ProcessPoolExecutor(max_workers=5) as pool:
        res=dict(pool.map(nash,sorted(rows|more),chunksize=3))
    nash_stats={}
    for name,subset in [("archive",rows),("extra",more)]:
        tally=Counter()
        for key in subset:
            for label,report in res[key].items():tally[label+"_"+report["status"]]+=1
        nash_stats[name]=tally
    with gzip.GzipFile("sat_nash.jsonl.gz","wb",mtime=0) as file:
        for key,value in res.items():file.write((json.dumps([key,value])+"\n").encode())
    proof=[];approvals=Counter()
    with gzip.open("hull_cases.jsonl.gz","rt") as f:
        for test in map(json.loads,f):
            a=adj(test["rows"]);m,l,b,miss,_=matrices(a)
            for name,result in test["queries"].items():
                mat=m if name[0]=="S" else l
                if result["status"]=="yes":
                    total=np.zeros(len(a),dtype=object)
                    for atom in result["atoms"]:
                        t=adj(atom["T"]);p=np.array(atom["p"],dtype=object)
                        assert np.all(a<=t) and np.all(t+t.T==1-np.eye(len(a),dtype=int))
                        assert min(p)>=0 and sum(p)>0 and score(p,t.T-t)==0
                        assert atom["h"]>0
                        total+=atom["h"]*p
                    val=score(total,mat)
                    opt=test["unrestricted"][name[0]]
                    if name.endswith("selected"):
                        pp=np.array(opt["p"],dtype=object);assert all(total*sum(pp)==pp*sum(total))
                    elif name.endswith("optimal"):assert val==Fraction(opt["t"])
                    else:assert val>=0
                    approvals[name]+=1
                elif name.endswith("feasible") and result["status"]=="no":
                    w=np.array(result["w"],dtype=object)
                    edges=list(zip(*np.where(np.triu(miss,1)))); case=[]
                    assert len(result["face"])==len(a) and len(edges)<=8
                    for bits in itertools.product((0,1),repeat=len(edges)):
                        t=a.copy()
                        for (i,j),v in zip(edges,bits):t[i,j],t[j,i]=v,1-v
                        p=game(t.T-t)[0]
                        slack=Fraction(p@mat@w,sum(p)*sum(w))
                        joint=game(np.column_stack((t.T-t,mat@w)))
                        assert slack<0 and joint[2]<0
                        case.append(dict(fisher=p.tolist(),payoff=str(slack),upper=joint[1].tolist(),
                                         joint_t=str(joint[2])))
                    proof.append(dict(name=name,rows=test["rows"],sep=w.tolist(),cases=case))
    Path("followup_audit.json").write_text(json.dumps(dict(nash=nash_stats,replayed=approvals,
        excluded=proof),separators=(",",":")))
    print(nash_stats,approvals,flush=True)
if __name__=="__main__":audit()
