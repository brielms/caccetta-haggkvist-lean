"""Check GapBalance.md on Colab. The solver proposes prices and multipliers only."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

import numpy as np
from scipy.optimize import linprog

from check_graph_discounts import data, levels
from check_neighborhood_weights import matrix, substitute
from check_pivot_routing import flat_weights, square_candidates
from check_ranked_corners import EIGHT, PRIME12A, PRIME12B
from check_transport_reversal import CASES


TEN = [2,396,552,736,37,513,17,880,628,65]
C9 = [78,148,136,208,288,69,130,272,33]
C16 = [2062,7184,20498,41476,20672,4099,905,41,163,59648,8392,58368,3648,33076,1440,16692]
BASE = [EIGHT,TEN,PRIME12B,PRIME12A]+[row[0] for row in CASES]+[C9,C16]
SINGLE = np.zeros((1, 1), dtype=int)


def terms(w, outer, blocks, split):
    """A row of a substituted graph has disjoint internal and external targets."""
    result = []
    ids = []
    p = 0
    for block in blocks:
        ids.append(list(range(p, p+len(block))))
        p += len(block)

    def row(sources, gaps, weight, label):
        if not sources:
            assert not gaps
            return
        cuts = []
        for length in range(len(sources)+1):
            for S in combinations(range(len(sources)), length):
                targets = set().union(*(sources[j][1] for j in S))
                heads = set().union(*(sources[j][0] for j in S))
                assert not heads or targets
                cuts.append((heads, sum(w[j] for j in targets)))
        result.append((weight, sum(w[j] for j in gaps), cuts, label))

    E = data(outer)[0]
    def outside(S):
        return set().union(*(set(ids[j]) for j in np.flatnonzero(S)))
    for i, block in enumerate(blocks):
        P = ids[i]
        def inside(S):
            return {P[j] for j in np.flatnonzero(S)}
        z = data(block)[0]
        for j in range(len(block)):
            row([({P[k]}, inside(block[k]*z[j])) for k in np.flatnonzero(block[j])],
                inside(z[j]),w[P[j]],int(split))
        row([(set(ids[k]),outside(outer[k]*E[i])) for k in np.flatnonzero(outer[i])],
            outside(E[i]),sum(w[j] for j in P),0)
    return result


def bounds(rows, w):
    cap, K = [F(0), F(0)], [0, 0]
    for weight, z, cuts, label in rows:
        costs = [(sum(w[i] for i in S), b) for S,b in cuts]
        for a,b in costs:
            if b:
                cap[label] = max(cap[label], F(a,b)-1)
        K[label] += weight*(z-costs[-1][0]+max(a-b for a,b in costs))
    return cap, K


def linear_program(rows, G, W, cap, K, unit=False):
    n = len(G)
    A, b = [], []
    for i, (_, z, cuts, g) in enumerate(rows):
        template = np.zeros(n+len(rows)+2)
        template[list(cuts[-1][0])] = 1
        for S, f in cuts:
            v = np.zeros_like(template)
            v[list(S)] = 1
            diff = v-template
            diff[n+i] = -1
            A.append(diff)
            b.append((f-z)/W)
            v[-2+g] = -f/W
            A.append(v)
            b.append(f/W)
    cost = [-x/W for x in G]+[float(cap[g]*q/W) for q,_,_,g in rows]+[k/W**2 for k in K]
    eq = (np.r_[np.ones(n),np.zeros(len(rows)+2)][None,:],[1.]) if unit else (None,None)
    sol = linprog(cost,A,b,*eq,bounds=(0,None),options={'dual_feasibility_tolerance':1e-9})
    assert sol.success, sol.message
    return sol


def upper(rows, G, W, cap, K, sol):
    """Verify an upper bound on the maximum with exact nonnegative dual weights."""
    mu = iter(-sol.ineqlin.marginals)
    charge = F(0)
    demand = [F(0)]*len(G)
    spent = [F(0), F(0)]
    options = [[] for _ in G]
    for weight,z,cuts,label in rows:
        budget = weight*cap[label]
        for S,f in cuts:
            # Round down the two nonnegative dual weights. Enforce all budgets.
            a = min(budget, F(max(0,round(next(mu)*10**14))*W,10**14))
            budget -= a
            raw = F(max(0,round(next(mu)*10**14))*W,10**14)
            b = min(raw, (K[label]-spent[label])/f) if f else F(0)
            spent[label] += f*b
            charge += a*(f-z)+b*f
            for j in cuts[-1][0]-S:
                demand[j] -= a
            for j in S:
                demand[j] += b
                options[j].append((f,label))
    for j,need in enumerate(G):
        if demand[j] < need:
            deficit = need-demand[j]
            for f,g in sorted(options[j]):
                if spent[g]+deficit*f <= K[g]:
                    spent[g] += deficit*f
                    charge += deficit*f
                    demand[j] += deficit  # other heads in this cut can only gain
                    break
            else:
                return None
    assert all(demand[j]>=x for j,x in enumerate(G)) and all(s<=k for s,k in zip(spent,K))
    return charge


def verify(outer, blocks=None, split=False, detail=False):
    if blocks is None:
        blocks = [SINGLE]*len(outer)
    A = substitute(outer,blocks)
    assert np.trace(A@A@A)==0
    w, c0 = flat_weights(A,3)
    if min(w)<=0:
        return 'nonpositive'
    W = sum(w)
    assert all(w[i]+3*sum(w[j] for j in np.flatnonzero(row))==c0 for i,row in enumerate(A))
    if W == c0:
        return 'tight'
    rows = terms(w,outer,blocks,split)
    E = data(A)[0]
    G = [sum(int(u)*v for u,v in zip(row,w)) for row in A.T-E]
    gain = lambda u: sum(a*b for a,b in zip(G,u))
    delta = gain(w)
    assert delta == W*(c0-W) < 0
    cap, K = bounds(rows,w)
    sol = linear_program(rows,G,W,cap,K)
    q = 10**13
    a = [max(1,round(x*q))*W for x in sol.x[:len(A)]]
    d, Y = bounds([(u,z*q,[(S,f*q) for S,f in cuts],g) for u,z,cuts,g in rows],a)
    score = gain(a)-q*delta-sum(d[g]*K[g]*q+cap[g]*Y[g] for g in range(2))
    if score>=0:
        return 'positive'
    ub = upper(rows,G,W,cap,K,sol)
    if detail:
        _,s = levels(A,w,w)
        _,z = levels(A,w,[F(t,q) for t in a])
        loss = sum(w[i]*w[j]*max(0,-s[i,j]*z[j,i]) for i,j in s)
        margin = gain(a)-q*delta-q*loss
        print('n',len(A),'dual margin',None if ub is None else float((ub-delta)/(-delta)),
              'actual opposite loss test', float(margin/(-q*delta)))
        assert margin>0
    return 'negative' if ub is not None and ub < delta else 'unresolved'


def test():
    p = argparse.ArgumentParser()
    p.add_argument('--sample',action='store_true')
    p.add_argument('--substitute',action='store_true')
    args = p.parse_args()
    counter = Counter()
    for R in BASE:
        A = matrix(R)
        if max(A.sum(1))<=10:
            counter[verify(A)] += 1
    print('Base controls',counter,flush=True)
    for i,j,l in [(8,15,7),(8,1,7),(8,4,7),(8,15,8)]:
        A = matrix(BASE[i])
        blocks = [matrix(BASE[l]) if u==j else SINGLE for u in range(len(A))]
        print(i,j,l,verify(A,blocks,True,True),flush=True)
    if args.sample:
        count = Counter()
        for seed in [79467,335,142,117,1861,1197,2440,78888,17377,651117,8337,5943]:
            first = seed in (79467,335,142,117)
            for A,w,co in square_candidates(1050 if first else 1950,Counter(),3,seed):
                if max(A.sum(1))<=(10 if first else 12) and co!=sum(w):
                    count[verify(A)] += 1
        print('Sample',count,flush=True)
    if args.substitute:
        count = Counter()
        for R in BASE:
            A = matrix(R)
            if max(A.sum(1))>9:
                continue
            for j in range(len(A)):
                for l in [0,1,2,7,8,12]:
                    B=matrix(BASE[l])
                    if max(B.sum(1))>9:
                        continue
                    blocks = [B if u==j else SINGLE for u in range(len(A))]
                    for split in (False,True):
                        count[split,verify(A,blocks,split)] += 1
        print('Substitutions',count,flush=True)


if __name__=='__main__':
    test()
