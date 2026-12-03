"""Enumerate cyclic Cayley digraphs close to n=3d and evaluate opposite paths."""
from itertools import combinations
from math import comb

def run(n,d):
    # Never use both members of a pair of opposite residues.
    pairs = [(i,n-i) for i in range(1,(n+1)//2)]
    checked = 0
    best = None
    both = None
    def visit(i, chosen, sums):
        nonlocal checked,best,both
        if len(chosen)==d:
            checked += 1
            S=set(chosen)
            for v in range(1,n):
                if v in S or (-v)%n in S: continue
                p=sum((v-a)%n in S for a in S)
                q=sum((-v-a)%n in S for a in S)
                common=sum((a+v)%n in S for a in S)
                row=(p+q-common-d, p,q,common,tuple(sorted(S)),v)
                if best is None or row[0]>best[0]: best=row
                if common and (both is None or row[0]>both[0]):both=row
            return
        if len(pairs)-i<d-len(chosen):return
        visit(i+1, chosen,sums)
        for x in pairs[i]:
            if (-x)%n in sums or (-2*x)%n in chosen or 3*x%n==0: continue
            visit(i+1, chosen|{x}, sums|{(x+a)%n for a in chosen}|{2*x%n})
    visit(0,set(),set())
    print(n,d,checked,best,both,flush=True)
if __name__=='__main__':
    print('n d labelled_step_sets max(excess,p,q,parents,steps,pair) max_with_common_parent',flush=True)
    for d in range(2,10):
        for gap in [1,2,3,4]:
            run(3*d+gap,d)
