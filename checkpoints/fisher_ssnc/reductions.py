"""Replay every stored LP certificate and test contractions and the all-q packing bridge."""
import gzip
import itertools
import json
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from discover import cycle, empty, game, matrices, packed, score


def adjacency(rows):
    return np.array([[(mask >> j) & 1 for j in range(len(rows))] for mask in rows])


def verify(s, matrix):
    p, w = (np.array(s[k], dtype=object) for k in ("p","w"))
    t = Fraction(s["t"])
    assert min(p) >= 0 and min(w) >= 0 and sum(p) > 0 and sum(w) > 0
    assert score(p,matrix) == t == Fraction(max(matrix @ w), sum(w))
    return p


def trial_contract(a, mats, rng, count):
    pairs = [(i,j) for i,j in itertools.combinations(range(len(a)),2) if not a[i,j] and not a[j,i]]
    rng.shuffle(pairs)
    for i,j in pairs:
        out = a[i] | a[j]
        inn = a[:,i] | a[:,j]
        if np.any(out & inn):
            continue
        if (a[i] == a[j]).all() and (a[:,i] == a[:,j]).all():
            continue
        merged = a.copy()
        merged[i] = out
        merged[:,i] = inn
        merged = np.delete(np.delete(merged,j,axis=0),j,axis=1)
        count["eligible"] += 1
        for name, mat, smaller in zip(("S","L"),mats,matrices(merged)[:2]):
            p = game(smaller)[0]
            lift = np.insert(2*p,j,p[i])
            lift[i] = p[i]
            count[name+"-equal-split-fails"] += int(score(lift,mat)<0)
        break


def layers(a, q):
    n = len(a)
    seen = np.eye(n,dtype=bool)
    frontier = seen.copy()
    free = True
    levels = []
    for k in range(1,q+1):
        walks = (frontier.astype(int) @ a) > 0
        free &= not np.any(np.diag(walks))
        frontier = walks & ~seen
        seen |= frontier
        if k < q:
            levels.append(frontier.astype(int))
    return free,levels


def bridge(a,q):
    free, lay = layers(a,q)
    assert free
    assert np.array_equal(a,lay[0])
    shell = sum(lay[1:],np.zeros_like(a))
    payoff = shell + a.T - (q-1)*a
    row = np.eye(len(a),dtype=int)+q*a
    # Count each column exactly once, for all nonnegative w simultaneously.
    assert np.all(row+payoff <= 1)
    return game(payoff)[2]


def bridge_suite(rng):
    stats = {}
    for q in (3,4,5):
        count = Counter()
        seen = set()
        while len(seen) < 2200:
            n = rng.randint(q+1,16)
            a = cycle(n,rng.randint(1,(n-1)//q))
            # Maintain the Hamilton cycle and accept random chord edits only when q-free.
            for _ in range(rng.randint(2,3*n)):
                i,j = rng.sample(range(n),2)
                if (j-i)%n==1 or a[j,i]:
                    continue
                a[i,j] ^= 1
                if not layers(a,q)[0]:
                    a[i,j] ^= 1
            # Also vary labels to prevent an assumption about cyclic row ordering.
            key = tuple(packed(a))
            if key in seen:
                continue
            seen.add(key)
            order = rng.sample(range(n),n)
            t = bridge(a[np.ix_(order,order)],q)
            count["negative"] += int(t<0)
            count["positive"] += int(t>0)
            count["tested"] += 1
        stats[str(q)] = count
    return stats


def terminal_suite():
    from discover import random_graph
    from discover import rng as graph_rng
    graph_rng.seed(57721)
    stats = Counter()
    seen = set()
    while len(seen)<2200:
        n = graph_rng.randint(5,16)
        k = graph_rng.randint(2,n-1)
        a = random_graph(n,graph_rng.uniform(.25,.85))
        a[:k,:k] = random_graph(k,1)
        a[:k,k:] = 0
        key = tuple(packed(a))
        if key in seen:
            continue
        seen.add(key)
        m,l = matrices(a)[:2]
        p = np.pad(game((a[:k,:k].T-a[:k,:k]))[0],(0,n-k))
        assert score(p,a.T-a)==0 and score(p,m)>=0 and score(p,l)>=0
        stats["tested"]+=1
    return stats


def check_small_optimal_faces(named):
    # Uniform mass is forced in the quotient by the column equalities and
    # normalization. Independent twins can distribute that mass arbitrarily.
    import sympy as sp
    faces = {}
    for item in named:
        if "S_entropy" not in item:
            continue
        a = adjacency(item["rows"])
        if item["name"]=="C4[1,1,2,3]":
            blocks = [[0],[1],[2,3],[4,5,6]]
        else:
            blocks = [[i] for i in range(len(a))]
        f = [i for i,c in enumerate(blocks) for _ in c]
        base = a[np.ix_([c[0] for c in blocks],[c[0] for c in blocks])]
        for k,(full,m) in enumerate(zip(matrices(a)[:2],matrices(base)[:2])):
            assert np.array_equal(full,m[np.ix_(f,f)])
            assert np.all(m.sum(axis=0)==0) and np.all(m.sum(axis=1)==0)
            assert sp.Matrix(m.T).col_join(sp.ones(1,len(m))).rank()==len(m)
            result = item[("S_entropy","L_entropy")[k]]
            assert result["vertices"]==int(np.prod(list(map(len,blocks))))
            assert abs(result["min_bits"]-np.log2(len(blocks)))<1e-9
        faces[item["name"]] = dict(blocks=blocks,mass_per_block=str(Fraction(1,len(blocks))))
    return faces


def run():
    rng = random.Random(2661)
    counts = Counter()
    contracts = Counter()
    worst = None
    transition = None
    prev = None
    with gzip.open("duals.jsonl.gz","rt") as file:
        for line in file:
            item = json.loads(line)
            a = adjacency(item["rows"])
            m, l, b, miss, _ = matrices(a)
            for k, mat in [("S",m),("L",l),("common",np.column_stack((a.T-a,m)))]:
                verify(item[k],mat)
            p = np.array(item["fisher"],dtype=object)
            assert min(p)>=0 and sum(p)>0 and score(p,a.T-a)==0
            assert str(score(p,m))==item["fisher_S"] and str(score(p,l))==item["fisher_L"]
            for z in range(len(a)):
                s, r = a[:,z], 1-a[:,z]-b[:,z]
                deficit = int(p@s-p@b[:,z])
                cross = int((p*r)@miss@(p*s))
                assert deficit<=int(p@r) and max(0,deficit)**2<=cross
            trial_contract(a,(m,l),rng,contracts)
            counts["replayed"] += 1
            if item["kind"]=="nested" and item["missing"] and Fraction(item["fisher_S"])<0:
                if transition is None or (item["missing"],len(a)) < (transition["after"]["missing"],len(transition["after"]["rows"])):
                    transition = dict(before=prev, after=item)
            if item["kind"].startswith("hill") and (worst is None or Fraction(item["fisher_S"])<Fraction(worst["fisher_S"])):
                worst=item
            prev=item
    q_counts = bridge_suite(rng)
    from discover import record, distance_to_face
    paired = []
    for arc in [None,(0,1),(0,2)]:
        a = cycle(5,2)
        if arc:
            a[arc] = 0
        m,l = matrices(a)[:2]
        p = game(a.T-a)[0]
        s,sl = game(m),game(l)
        paired.append(dict(removed=arc,rows=packed(a),fisher=p.tolist(),S=record(s),L=record(sl),
                           fisher_S=str(score(p,m)),fisher_L=str(score(p,l)),
                           distance_F_to_S=distance_to_face(m,p,s[2])))
    summary = dict(replay=counts,contractions=contracts,bridge=q_counts,transition=transition,
                   worst=worst, paired=paired,terminal=terminal_suite(),
                   small_faces=check_small_optimal_faces(json.loads(Path('summary.json').read_text())['named']))
    Path("reductions.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(counts, contracts, q_counts,flush=True)


if __name__ == "__main__":
    run()
