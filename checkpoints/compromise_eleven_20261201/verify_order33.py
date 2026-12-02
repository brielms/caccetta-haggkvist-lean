"""Replay the order-33 weights directly on four labelled vertices using integers.

This program uses neither the optimization model nor a solver. Its three rooted
positions are the distinguished vertex and the two other retained vertices.
"""
import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path


PAIR = tuple(combinations(range(4),2))
SLOTS = ("row_count","return_count","column_count","out","in","cost","rowgrowth","unreturned")
ZERO = (0,)*8


def triple_code(colours, predicate):
    digits = [int(predicate(i,j)) + 2*int(predicate(j,i)) for i,j in combinations(range(3),2)]
    return ((colours[0]*4+colours[1])*4+colours[2])*27 + digits[0]+3*digits[1]+9*digits[2]


def read_weights(path):
    certificate = json.loads(path.read_text())
    table = {}
    mass = None
    for relation in ("equalities","inequalities"):
        for key, value in certificate[relation]:
            if key == "mass":
                mass = value
                continue
            (colours,mask), tag = key
            slot = tag if isinstance(tag,int) else SLOTS.index(tag)
            if relation == "inequalities":
                assert slot >= 4 and value >= 0
            else:
                assert slot < 4
            for p in ((0,1,2),(0,2,1)):
                code = triple_code([colours[i] for i in p],
                    lambda i,j: (mask >> (3*p[i]+p[j])) & 1)
                vector = table.setdefault(code,[0]*8)
                assert vector[slot] in (0,value)
                vector[slot] = value
    assert mass is not None and mass < 0
    return {i:tuple(v) for i,v in table.items()}, mass, certificate["returns"]


def replay(path):
    weights, mass, rho = read_weights(path)
    sizes = (11,rho,9-rho,12)

    @lru_cache(maxsize=None)
    def term(code, first, other1, other2, extra, incoming, outgoing):
        # incoming/outgoing are the two incidence bitsets at the root,
        # in the order other1, other2, extra. An extra label has multiplicity 29.
        w = weights.get(code,ZERO)
        if w == ZERO:
            return 0
        count = Counter({first:1})
        inc, out = [0]*4, [0]*4
        for i,(colour,mult) in enumerate(((other1,1),(other2,1),(extra,29))):
            count[colour] += mult
            inc[colour] += mult*((incoming >> i)&1)
            out[colour] += mult*((outgoing >> i)&1)
        return (sum(w[i]*(count[i]-sizes[i]) for i in range(3))
                + w[3]*(sum(out)-11+(first==3))
                + w[4]*(sum(inc)+(first==0)-13)
                + w[5]*(3*sum(inc[:3])+2*out[0]-23)
                + w[6]*(3*inc[0]-2*(out[1]+out[2])-1)
                + w[7]*(1-out[0]))

    matches = []
    # Each unlabelled colour multiset is checked with every permitted orientation.
    for group in combinations_with_replacement(range(4),4):
        if any(group.count(i)>sizes[i] for i in range(4)):
            continue
        tested, least = 0, None
        for trits in product(range(3),repeat=6):
            adj = [[0]*4 for _ in range(4)]
            for (a,b),direction in zip(PAIR,trits):
                if direction == 1:
                    adj[a][b] = 1
                if direction == 2:
                    adj[b][a] = 1
            if any(adj[a][b] and (group[a],group[b]) in ((0,3),(2,0)) for a,b in permutations(range(4),2)):
                continue
            if any(adj[a][b] and adj[b][c] and adj[c][a] for a,b,c in permutations(range(4),3)):
                continue
            score = 0
            for root,extension in permutations(range(4),2):
                rest = [v for v in range(4) if v not in (root,extension)]
                keep = [root,*rest]
                code = triple_code([group[i] for i in keep],lambda i,j:adj[keep[i]][keep[j]])
                others = rest+[extension]
                ins = sum(adj[v][root] << i for i,v in enumerate(others))
                outs = sum(adj[root][v] << i for i,v in enumerate(others))
                score += term(code,group[root],group[rest[0]],group[rest[1]],group[extension],ins,outs)
            tested += 1
            least = score if least is None else min(least,score)
            if score < -mass:
                raise ValueError((rho,group,trits,score,mass))
        matches.append((group,tested,least))
    print(f"rho={rho} tested={sum(n for _,n,_ in matches)} local_minimum={min(m for _,_,m in matches)} "
          f"required={-mass} colour_multisets={len(matches)}",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates",nargs="+",type=Path)
    for file in parser.parse_args().certificates:
        replay(file)
