from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
import networkx as nx
from common import CASES, bits, host, labels, mask, put


def transforms(kind,n):
    if kind=='circle':
        return [[(i+a)%n for i in range(n)] for a in range(n)]
    return [[4*((i//4+a)%4)+(i+b)%4 for i in range(n)] for a in range(4) for b in range(4)]


def scan(kind,r,d):
    g=host(kind,r)
    n=len(g)
    allv=(1<<n)-1
    e=r-d
    perms=transforms(kind,n)
    seen=set()
    forward=Counter()
    returns=Counter()
    witness=None
    rank=None
    rooted=n<=13 and d<=2
    edges=defaultdict(set)
    win=set()
    nodes=set()
    obs=[]
    @lru_cache(None)
    def paid(t,k):
        return mask(i for i in bits(t) if (g[i]&t).bit_count()>=k)

    def record_edges(T, dest, keep, gain):
        if not rooted:
            return
        for perm in perms:
            if not (keep >> perm.index(0) & 1):
                continue
            a=mask(perm[i] for i in bits(T))
            b=mask(perm[i] for i in bits(dest))
            edges[a].add(b)
            if gain:
                win.add(a)

    for T in labels(n,3*d):
        if T in seen:
            continue
        orbit={mask(perm[i] for i in bits(T)) for perm in perms}
        seen.update(orbit)
        wt=len(orbit)
        U=allv^T
        old=paid(T,d)
        weak=T^old
        tight=old^paid(T,d+1)
        if rooted:
            nodes.update(a for a in orbit if a&paid(a,d)&1)
        forward['sides']+=wt
        low=list(bits(U^paid(U,e+1)))
        strict=U^paid(U,e)
        for tri in combinations(low,3):
            C=mask(tri)
            if not strict&C:
                continue
            rem=C
            while rem:
                donor=U^(C^rem)
                peel=next((i for i in bits(rem) if (g[i]&donor).bit_count()<e),None)
                if peel is None:
                    break
                rem^=1<<peel
            if rem:
                continue
            S=T|C
            raised=paid(S,d+1)
            assert C&raised==C
            P=weak&raised
            B=tight & ~raised
            state='no_weak' if not weak else 'full' if P==weak else 'partial' if P else 'none'
            forward[state]+=wt
            if n==16 and len(obs)<1800 and (not obs or obs[-1][0]!=T):
                obs.append([T,S,d])
            if B.bit_count()<2 or (not rooted and not P):
                continue
            eligible=S^paid(S,d+2)
            both_miss=any_return=keep_all=False
            pairs=paid_pairs=0
            for i,j in combinations(bits(B),2):
                pair=(1<<i)|(1<<j)
                rest=S^pair
                pair_safe=all(not (g[p]&pair) for p in bits(P))
                usable=False
                for x in bits(rest&eligible):
                    if (g[x]&rest).bit_count()>=d+1:
                        continue
                    dest=rest^(1<<x)
                    ok=paid(dest,d)
                    usable=any_return=True
                    if P&ok==P:
                        keep_all=True
                        if pair_safe:
                            both_miss=True
                    record_edges(T,dest,old&raised&ok,P&ok)
                pairs+=1
                paid_pairs+=usable
            if not P:
                continue
            key=state+'_'
            returns[key+'fronts']+=wt
            returns[key+'pairs']+=wt*pairs
            returns[key+'returnable_pairs']+=wt*paid_pairs
            result='miss_safe' if both_miss else 'adaptive_safe' if keep_all else 'forced_loss' if any_return else 'no_return'
            returns[key+result]+=wt
            score=(result=='forced_loss',state=='full',result=='no_return',P.bit_count(),B.bit_count(),-T,-C)
            if rank is None or score>rank:
                rank=score
                witness=dict(kind=kind,r=r,d=d,T=T,C=C,P=P,B=B,state=state,result=result)

    recurrence={}
    if rooted:
        graph=nx.DiGraph()
        graph.add_nodes_from(nodes)
        graph.add_edges_from((a,b) for a,ds in edges.items() for b in ds)
        dist={a:0 for a in win}
        q=deque(win)
        while q:
            a=q.popleft()
            for b in graph.predecessors(a):
                if b not in dist:
                    dist[b]=dist[a]+1
                    q.append(b)
        trapped=graph.subgraph(nodes-set(dist))
        cyclic=[s for s in nx.strongly_connected_components(trapped)
                if (len(s)>1 or any(trapped.has_edge(a,a) for a in s))
                and all(b in s for a in s for b in trapped.successors(a))]
        recurrence=dict(sides=len(nodes),moves=graph.number_of_edges(),immediate=len(win),
                        delay_hist=dict(Counter(dist.values())),unreachable=len(trapped),
                        deadends=sum(trapped.out_degree(a)==0 for a in trapped),
                        terminal_cycle_sizes=sorted(map(len,cyclic)),cycle_sample=sorted(next(iter(cyclic),()))[:8])
    print(kind,r,d,dict(forward),dict(returns),flush=True)
    return dict(kind=kind,r=r,d=d,forward=forward,returns=returns,witness=witness,recurrence=recurrence),obs


if __name__=='__main__':
    data=[]
    observations={}
    for kind,r in CASES:
        patterns=[]
        for d in range(1,r-1):
            record,obs=scan(kind,r,d)
            data.append(record)
            put('moves',data)
            patterns.extend(obs)
        if patterns:
            observations[kind]=patterns
            put('observations',observations)
