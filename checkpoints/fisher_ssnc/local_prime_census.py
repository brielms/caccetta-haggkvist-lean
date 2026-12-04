"""Generate all nontournament two-sided local tournaments by vertex augmentation from a missing pair."""
import gzip
import json
from collections import Counter
from pathlib import Path
import pynauty
from prime_fork_search import analyze, bits, elementary, incoming, module, obstruction, reach


def children(rows, rev):
    n=len(rows)
    full=(1<<n)-1
    cliques = {0}
    for v in range(n):
        cliques.update([s | (1<<v) for s in cliques if not s & ~(rows[v] | rev[v])])
    for out in cliques:
        # Every old parent of an out-neighbor must be adjacent to the new vertex.
        adjacent = 0
        for v in bits(out):
            adjacent |= rev[v]
        for inn in cliques:
            if out & inn:
                continue
            missing = full ^ (out | inn)
            if missing & adjacent or any(missing & rows[i] for i in bits(inn)):
                continue
            yield tuple(r | (((inn>>i)&1)<<n) for i,r in enumerate(rows))+(out,)


def run():
    old=[(0,0)]
    stats={}
    examples=[]
    with gzip.GzipFile("local_prime_cases.jsonl.gz","wb",mtime=0) as f:
        for n in range(3,10):
            seen=set()
            next_gen=[]
            count=Counter()
            for parent in old:
                for rows in children(parent,incoming(parent)):
                    key=pynauty.certificate(pynauty.Graph(n,directed=True,
                        adjacency_dict={i:list(bits(r)) for i,r in enumerate(rows)}))
                    if key in seen:continue
                    seen.add(key)
                    if n<9:next_gen.append(rows)
                    count["all"]+=1
                    full=(1<<n)-1
                    rev=incoming(rows)
                    if reach(rows,1)!=full or reach(rev,1)!=full or module(rows,rev):
                        continue
                    count["strong_prime"]+=1
                    if elementary(rows,rev):
                        count["elementary"]+=1
                        continue
                    method,cert=analyze(rows)
                    count[method]+=1
                    if method=="irreducible":
                        examples.append(obstruction(rows))
                    f.write((json.dumps([rows,method,cert],separators=(",",":"))+"\n").encode())
            stats[n]=count
            Path("local_prime_summary.json").write_text(json.dumps(dict(counts=stats,obstructions=examples),indent=2)+"\n")
            print(n,count,flush=True)
            old=next_gen


if __name__=="__main__":
    run()
