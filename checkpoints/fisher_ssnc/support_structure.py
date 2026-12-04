"""Check the supported in-neighborhoods of global Fisher certificates in the fork census."""
import gzip
import json
from collections import Counter
from pathlib import Path

from pivot_replay import masks


def run():
    counts=Counter()
    example=None
    with gzip.open("fork_census.jsonl.gz","rt") as source, gzip.open("critical_fork.jsonl.gz","rt") as proofs:
        for (rows,arch),(same,result) in zip(map(json.loads,source),map(json.loads,proofs),strict=True):
            assert rows==same
            incoming,miss,two=masks(rows)
            def mass(p,mask):
                return sum(w for i,w in enumerate(p) if mask>>i&1)
            def admissible(p):
                for z in range(len(rows)):
                    hit=sum(w for i,w in enumerate(p) if two[i]>>z&1)
                    if mass(p,rows[z])<mass(p,incoming[z]) or hit<mass(p,incoming[z]):return False
                return True
            p=(result["game"]["p"] if "game" in result else next(p for p in arch.values() if admissible(p)))
            assert admissible(p)
            support=sum(1<<i for i,x in enumerate(p) if x)
            for i,x in enumerate(p):
                if x:
                    assert mass(p,rows[i])==mass(p,incoming[i])
                    assert all(not(miss[j]&incoming[i]&support) for j in range(len(p)) if (incoming[i]&support)>>j&1)
            counts["graphs"]+=1
            whole_bad=any(miss[j]&incoming[i] for i in range(len(rows)) for j in range(len(rows)) if incoming[i]>>j&1)
            if whole_bad:
                counts["host_has_in_fork"]+=1
                if example is None: example=dict(rows=rows,p=p)
    report=dict(counts=counts,first=example)
    Path("support_structure.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report)


if __name__=="__main__":run()
