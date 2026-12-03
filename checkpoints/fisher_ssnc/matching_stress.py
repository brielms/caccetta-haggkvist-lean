"""Stress the minimum-degree proof on labelled triangle-free tournaments minus matchings."""
import json
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from discover import cycle, game, matrices, packed, random_graph, rng, score


def triangle_free_matching(r, n):
    blocks = []
    remaining = n
    while remaining:
        size = 4 if remaining >= 4 and r.random() < .48 else 1
        blocks.append(size)
        remaining -= size
    a = np.triu(np.ones((n,n),dtype=int),1)
    singletons = []
    i = 0
    for size in blocks:
        if size == 4:
            a[i:i+4,i:i+4] = cycle(4)
        else:
            singletons.append(i)
        i += size
    r.shuffle(singletons)
    for i,j in zip(singletons[::2],singletons[1::2]):
        if r.random() < .8:
            a[i,j] = a[j,i] = 0
    permutation = r.sample(range(n),n)
    return a[np.ix_(permutation,permutation)]


def run():
    r = random.Random(399184)
    rng.seed(182544)
    seen = set()
    counts = Counter()
    while len(seen) < 2600:
        a = triangle_free_matching(r,r.randint(5,16))
        key = tuple(packed(a))
        if key in seen:
            continue
        seen.add(key)
        m,l,_,missing,walks = matrices(a)
        assert max(missing.sum(axis=1)) <= 1 and np.trace(walks@a) == 0
        degree = a.sum(axis=1)
        low = list(np.flatnonzero(degree==min(degree)))
        p = np.zeros(len(a),dtype=object)
        if min(degree) == 0:
            p[low[0]] = 1
            counts["with_sink"] += 1
        else:
            assert min(degree) == 1
            for u in low:
                assert all(v in low for v in np.flatnonzero(a[u]))
            orbit = []
            u = low[0]
            while u not in orbit:
                orbit.append(u)
                u = np.flatnonzero(a[u])[0]
            support = orbit[orbit.index(u):]
            p[support] = 1
            assert len(support) == 4
            counts["terminal_four_cycle"] += 1
        assert score(p,m) >= 0 and score(p,l) >= 0
    counts["distinct_matching"] = len(seen)

    # A separate general-oriented search adds the two missing endpoints as pure
    # strategies, supplementing the two Fisher tournament completions.
    example = None
    for _ in range(2200):
        n = r.randint(5,16)
        a = random_graph(n,1)
        x,y = r.sample(range(n),2)
        a[x,y]=a[y,x]=0
        l = matrices(a)[1]
        strategies = []
        for u,v in [(x,y),(y,x)]:
            t=a.copy()
            t[u,v]=1
            strategies.append(game(t.T-t)[0])
        strategies.extend(np.eye(n,dtype=int)[[x,y]])
        restricted = np.array([p@l for p in strategies],dtype=object)
        mix,opp,val = game(restricted)
        if val < 0:
            counts["completion_plus_endpoints_fails_Sullivan"] += 1
            if example is None or n<len(example["rows"]):
                example = dict(rows=packed(a),hole=[x,y],separator=opp.tolist(),
                               slacks=[str(Fraction(p@l@opp,sum(p)*sum(opp))) for p in strategies])
        counts["one_missing"] += 1
    Path("matching_stress.json").write_text(json.dumps(dict(counts=counts,example=example),indent=2))
    print(counts,flush=True)


if __name__ == "__main__":
    run()
