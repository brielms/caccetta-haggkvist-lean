"""Target prime, strongly connected 8- and 9-vertex NoOutFork hosts outside the elementary cases."""
import gzip
import json
import random
import argparse
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from discover import game, matrices, record, vector
from fork_deletion import analyze


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def incoming(rows):
    return [sum(1 << u for u,r in enumerate(rows) if r & (1 << v)) for v in range(len(rows))]


def reach(rows, mask):
    seen = 0
    while mask:
        seen |= mask
        nxt = 0
        for i in bits(mask):
            nxt |= rows[i]
        mask = nxt & ~seen
    return seen


def module(rows, rev):
    n = len(rows)
    full = (1 << n)-1
    for root in range(n):
        split = [(rows[root]^row) | (rev[root]^rev[v]) for v,row in enumerate(rows)]
        for v in range(root):
            seen = (1 << root) | (1 << v)
            todo = 1 << v
            while todo and seen != full:
                extra = 0
                for j in bits(todo):
                    extra |= split[j]
                todo = extra & ~seen
                seen |= todo
            if seen != full:
                return seen
    return 0


def elementary(rows, rev):
    n = len(rows)
    full = (1 << n)-1
    if not all(rows) or all((row | rev[i] | (1 << i)) == full for i,row in enumerate(rows)):
        return True
    if all(all(rows[j] & rev[i] for j in bits(row)) for i,row in enumerate(rows)):
        return True
    last = {}
    for i,row in enumerate(rows):
        for j in bits(row):
            if not rows[j] & row:
                last[i] = j
                break
    for i in last:
        seen = set()
        while i in last:
            if i in seen:
                return True
            seen.add(i)
            i = last[i]
    return False


def extensions(rows):
    n = len(rows)
    rev = incoming(rows)
    full = (1 << n)-1
    for out in range(1,full):
        if any(out & ~(rows[i] | rev[i] | (1 << i)) for i in bits(out)):
            continue
        allowed = full ^ out
        inn = allowed
        while inn:
            missed = allowed ^ inn
            if all(not rows[i] & missed for i in bits(inn)):
                yield tuple(r | (((inn >> i) & 1) << n) for i,r in enumerate(rows)) + (out,)
            inn = (inn-1) & allowed


def adj(rows):
    n = len(rows)
    return np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)


def obstruction(rows):
    a = adj(rows)
    m = matrices(a)[0]
    joint = np.column_stack((a.T-a,m))
    full = record(game(joint))
    children = []
    for z in range(len(a)):
        ids = [i for i in range(len(a)) if i != z]
        b = a[np.ix_(ids,ids)]
        gains = np.column_stack((b.T-b,matrices(b)[0]))
        for label,target in (("fisher",a.T-a),("seymour",m)):
            cost = target[ids,z]
            ans = linprog(cost, A_ub=-gains.T, b_ub=np.zeros(gains.shape[1]),
                          A_eq=[np.ones(len(ids))], b_eq=[1], bounds=(0,None), method="highs-ds")
            assert ans.success
            if ans.fun < -1e-8:
                p = vector(ans.x)
                assert min(p) >= 0 and min(p @ gains) >= 0 and p @ cost < 0
                children.append(dict(z=z, constraint=label, p=p.tolist()))
                break
        else:
            raise AssertionError("deletion has no blocking certificate")
    return dict(rows=rows, common=full, deletion_blocks=children)


def run():
    rng = random.Random(369083)
    hard, easy = [], []
    with gzip.open("fork_induction_cases.jsonl.gz","rt") as data:
        for rows, method, _ in map(json.loads,data):
            if len(rows)==7:
                (hard if method in ("irreducible","universal_deletion") else easy).append(tuple(rows))
    rng.shuffle(hard)
    rng.shuffle(easy)
    parents = hard + easy[:500]
    result = {}
    with gzip.GzipFile("prime_fork_cases.jsonl.gz","wb",mtime=0) as audit:
        search_orders(rng,parents,result,audit)
    Path("prime_fork_search.json").write_text(json.dumps(result,indent=2)+"\n")


def search_orders(rng,parents,result,audit):
    import pynauty
    for n in (8,9):
        stats, examples = Counter(), []
        seen = set()
        next_pool = []
        for parent in parents:
            stats["parents_entered"] += 1
            for rows in extensions(parent):
                stats["labelled_extensions"] += 1
                rev = incoming(rows)
                if elementary(rows,rev):
                    continue
                full = (1 << n)-1
                if reach(rows,1) != full or reach(rev,1) != full or module(rows,rev):
                    continue
                key = pynauty.certificate(pynauty.Graph(n,directed=True,
                    adjacency_dict={i:list(bits(r)) for i,r in enumerate(rows)}))
                if key in seen:
                    continue
                seen.add(key)
                stats["prime_pending_deletion"] += 1
                method,proof = analyze(rows)
                audit.write((json.dumps([rows,method,proof],separators=(",",":"))+"\n").encode())
                assert method in ("universal_deletion","irreducible")
                stats[method] += 1
                if method == "irreducible":
                    examples.append(obstruction(rows))
                if n==8:
                    next_pool.append(rows)
                if len(seen)>=12000 or len(examples)>=3:
                    break
            if len(seen)>=12000 or len(examples)>=3:
                break
        result[n] = dict(counts=stats, witnesses=examples)
        print(n,stats,flush=True)
        if n==8:
            rng.shuffle(next_pool)
            parents = [tuple(x["rows"]) for x in examples] + next_pool


def write_densities():
    """Certify an actual child and its zero-extension for each archived deletion."""
    count=0
    with gzip.GzipFile("prime_child_densities.jsonl.gz","wb",mtime=0) as out:
        for source in ("prime_fork_cases","local_prime_cases"):
            with gzip.open(source+".jsonl.gz","rt") as data:
                for rows,method,cert in map(json.loads,data):
                    assert method=="universal_deletion"
                    a=adj(rows)
                    v=cert["z"]
                    keep=[i for i in range(len(rows)) if i!=v]
                    b=a[np.ix_(keep,keep)]
                    g=np.column_stack((b.T-b,matrices(b)[0]))
                    lp=linprog([0]*len(b),A_ub=-g.T,b_ub=np.zeros(g.shape[1]),
                               A_eq=[np.ones(len(b))],b_eq=[1],method="highs-ds")
                    assert lp.success
                    p=vector(lp.x)
                    if min(p)<0 or sum(p)<=0 or min(p@g)<0:
                        p,_,margin=game(g)
                        assert margin>=0
                    assert min(p)>=0 and sum(p)>0 and min(p@g)>=0
                    out.write((json.dumps(p.tolist(),separators=(",",":"))+"\n").encode())
                    count+=1
    print(count,"child densities",flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(__doc__)
    parser.add_argument("--witnesses",action="store_true",help="certify archived child densities")
    if parser.parse_args().witnesses:
        write_densities()
    else:
        run()
