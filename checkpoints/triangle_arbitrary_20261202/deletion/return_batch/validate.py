"""Independent set-based witness replay and unreduced order-ten enumeration."""
from collections import Counter
from itertools import combinations, permutations
from math import comb
from common import bits, get, host, mask, put


def simple(rows):
    g=list(map(lambda row:set(bits(row)),rows))
    assert all(x not in g[x] and all(x not in g[y] and not (g[y]&{z for z in range(len(g)) if x in g[z]}) for y in g[x]) for x in range(len(g)))
    return g


def replay(w):
    g=simple(host(w['kind'],w['r']))
    univ=set(range(len(g)))
    T,C,P,B=(set(bits(w[k])) for k in ('T','C','P','B'))
    U=univ-T
    S=T|C
    d=w['d']
    e=w['r']-d
    assert all(len(g[x]&U)<=e for x in C)
    assert any(all(len(g[x]&(U-set(order[:k])))<e for k,x in enumerate(order)) for order in permutations(C))
    weak={x for x in T if len(g[x]&T)<d}
    assert P=={x for x in weak if len(g[x]&S)>d}
    assert B=={x for x in T if len(g[x]&T)==d and not g[x]&C}
    assert (w['state']=='full')==(P==weak)
    returns=[]
    for a,b in combinations(sorted(B),2):
        for x in sorted(S-{a,b}):
            if len(g[x]&S)>d+1 or len(g[x]&(S-{a,b}))>d:
                continue
            dest=S-{a,b,x}
            lost=sorted(p for p in P if p not in dest or len(g[p]&dest)<d)
            returns.append(dict(pair=[a,b],third=x,lost=lost,
                                missed=all(not g[p]&{a,b} for p in P)))
    expected=('miss_safe' if any(not z['lost'] and z['missed'] for z in returns) else
              'adaptive_safe' if any(not z['lost'] for z in returns) else
              'forced_loss' if returns else 'no_return')
    assert expected==w['result']
    return returns


def census10():
    g=simple(host('circle',3))
    univ=set(range(10))
    c=Counter()
    for t in combinations(univ,3):
        T=set(t)
        U=univ-T
        weak={x for x in T if not g[x]&T}
        for seq in combinations(U,3):
            if any(len(g[x]&U)>2 for x in seq):
                continue
            if not any(all(len(g[x]&(U-set(order[:i])))<2 for i,x in enumerate(order)) for order in permutations(seq)):
                continue
            S=T|set(seq)
            P={x for x in weak if len(g[x]&S)>=2}
            c['no_weak' if not weak else 'full' if P==weak else 'partial' if P else 'none']+=1
    return dict(c)


if __name__=='__main__':
    moves=get('moves')
    assert len(moves)==9
    assert all(z['forward']['sides']==comb(3*z['r']+1,3*z['d']) for z in moves)
    census=census10()
    assert census=={k:v for k,v in moves[0]['forward'].items() if k!='sides'}
    replays=[dict(trace=z['witness'],returns=replay(z['witness'])) for z in moves if z['witness']]
    certs=0
    for task in ('puncture','frontier'):
        cells=get(task)
        assert len(cells)==12
        for z in cells:
            if 'rows' not in z:
                continue
            g=simple(z['rows'])
            assert all(len(row) in (z['r']-1,z['r']) for row in g)
            assert z['short']==sum(len(row)<z['r'] for row in g)
            if task=='frontier':
                assert [len(g[i]) for i in range(len(g))]==[z['r']-int(i<z['k']) for i in range(len(g))]
            else:
                original=host(z['kind'],z['r'])
                assert sum(len({j-1 for j in bits(original[i+1]) if j>0}-row) for i,row in enumerate(g))<=z['radius']
            certs+=1
    dense=0
    for obj in get('density'):
        w=obj['trace']
        g=host(w['kind'],w['r'])
        for region in obj['regions'].values():
            z=region['best']
            if z:
                assert not z['mask']&~region['region']
                vals=[sum(j in set(bits(g[i])) for j in bits(z['mask'])) for i in bits(z['mask'])]
                assert vals==z['internal'] and min(vals)==z['degree']
                assert len(vals)-3*min(vals)==z['slack']
                dense+=1
    type_count=0
    for case in get('types'):
        for z in case['tests']:
            if 'profile' not in z:
                continue
            pop=[tuple(t) for t,c in z['profile'] for _ in range(c)]
            assert len(pop)==z['n']-3
            for i,row in enumerate(case['rootrows']):
                assert row.bit_count()+sum(t[i]==-1 for t in pop)==z['r']
            for a,t in enumerate(pop):
                assert t.count(1)+sum(a!=b and all(not (ti==-1 and ui==1) for ti,ui in zip(t,u)) for b,u in enumerate(pop))>=z['r']
            type_count+=1
    partitions=0
    for obj in get('decoding'):
        g=host(obj['trace']['kind'],5)
        for c in obj['checkpoints']+[dict(envelope=g,partition=obj['true_partition'])]:
            assert all((row&allowed)==row for row,allowed in zip(g,c['envelope']))
            p=c['partition']
            if p:
                assert all(i.bit_count()==4 for i in p) and len(set.union(*(set(bits(i)) for i in p)))==16
                for i,part in enumerate(p):
                    assert all(not c['envelope'][v]&~(part|p[(i+1)%4]) for v in bits(part))
                partitions+=1
    put('validation',dict(census10=census,graphs=certs,sets=dense,type_profiles=type_count,
                          partition_certificates=partitions,replayed=replays))
    print('Validation passed',certs,dense,type_count,partitions)
