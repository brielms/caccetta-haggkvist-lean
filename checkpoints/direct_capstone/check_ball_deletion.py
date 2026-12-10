"""Exact all-radius tail covers, row-slot matchings and transitive fiber minima."""
from itertools import combinations
from random import Random

from check_completed_pivots import PRIME, SEVEN
from check_separator_transport import NINE
from check_predecessor_cuts import JOIN_ROWS


def bits(s):
    while s:
        bit = s & -s
        yield bit.bit_length()-1
        s ^= bit


def image(rows, s):
    out = 0
    for i in bits(s):
        out |= rows[i]
    return out


def positive_balls(rows, q):
    ans = list(rows)
    for _ in range(1, q):
        ans = [x | image(rows, x) for x in ans]
    return ans


def min_cover_cost(rows, roots, target, price):
    # Use every zero-cost row; merging duplicate partial unions is exact.
    target &= ~image(rows, sum(1 << i for i in bits(roots) if price[i] == 0))
    if not target:
        return 0
    table = {0: 0}
    for v in bits(roots):
        head = rows[v] & target
        if not head:
            continue
        for old, val in list(table.items()):
            new = old | head
            cost = val + price[v]
            if new != old and (new not in table or cost < table[new]):
                table[new] = cost
    return table[target]


def audit_credit(name, rows, q, roots=None):
    n = len(rows)
    full = (1 << n)-1
    shorter = positive_balls(rows, q-1)
    balls = positive_balls(rows, q)
    free = not any(row >> i & 1 for i,row in enumerate(balls))
    eps = [q*out.bit_count()-b.bit_count() for out,b in zip(rows,balls)]
    credit = [max(z, 0) for z in eps]
    if roots is None:
        roots = range(1, full)
    num = strict = covered = positive = tight = 0
    best = None
    for s in roots:
        if not s or s == full:
            continue
        ns = image(rows, s)
        target = ns & ~s
        second = image(shorter, ns) & ~ns
        budget = (q-1) * target.bit_count() - second.bit_count()
        price = min_cover_cost(rows, s, target, credit)
        num += 1
        strict += budget > 0
        covered += budget >= price
        positive += price > 0
        tight += budget == price
        key = (budget-price, s, budget, price)
        if best is None or key < best:
            best = key
    print(name, 'q', q, 'qfree', free, 'eps', sorted(set(eps)), 'proper_sets',num,
          'strict_pass',strict, 'cover_pass',covered,'positive_covers',positive,
          'cover_tight',tight,'minimum',best)
    return num, strict, covered, positive, tight, best


def circ(n, jumps):
    return [sum(1 << ((i+j)%n) for j in range(1,jumps+1)) for i in range(n)]


def cantor(q):
    d=q+1
    return [(1 << (b*d+(i+1)%d)) | (((1<<d)-1) << (d*((b+1)%d)))
            for b in range(d) for i in range(d)]


def three_small(n):
    full = (1 << n)-1
    small = {sum(1<<x for x in xs) for k in (1,2,3) for xs in combinations(range(n),k)}
    return small | {full ^ s for s in small}


def tails(q):
    # Merging branches and disjoint paths with all non-sinks designated as failing.
    # Each has one outgoing arc, so any proper subgraph spoils a designated row.
    if q == 3:
        return [1<<2,1<<2,1<<3,0,1<<5,0,1<<7,1<<8,0]
    return [1<<2,1<<2,1<<3,1<<4,0,1<<6,1<<7,0,1<<9,0]


def matching_rank(slots, bank, q):
    owner = {}

    def augment(i, seen):
        for y in bits(bank[i//q]):
            if y in seen:
                continue
            seen.add(y)
            if y not in owner or augment(owner[y], seen):
                owner[y] = i
                return True
        return False

    return sum(augment(i,set()) for i in slots)


def field_rank(columns, slots, mod):
    pivots={}
    for i in slots:
        v=columns[i].copy()
        for j in sorted(pivots):
            if v[j]:
                c=v[j]
                v=[(a-c*b)%mod for a,b in zip(v,pivots[j])]
        lead=next((j for j,x in enumerate(v) if x),None)
        if lead is not None:
            scale=pow(v[lead],-1,mod)
            pivots[lead]=[x*scale%mod for x in v]
    return len(pivots)


def strong_seed_fork(q):
    # All non-sinks form the specified failing set. At root zero, the two
    # successor heads feed one common path with q-1 edges after either head.
    n=q+2
    return [6,8,8]+[1<<(x+1) for x in range(3,n-1)]+[0]


def verify_seed(rows,q):
    edges=[(i,j) for i,h in enumerate(rows)for j in bits(h)]
    active=[i for i,h in enumerate(rows)if h]
    assert all(positive_balls(rows,q)[i].bit_count()<q*rows[i].bit_count()for i in active)
    for mask in range((1<<len(edges))-1):
        s=[0]*len(rows)
        for k,(i,j) in enumerate(edges):
            if mask>>k&1:
                s[i]|=1<<j
        balls=positive_balls(s,q)
        assert any(q*s[i].bit_count()<=balls[i].bit_count() for i in active)


def audit_slots(name,rows,q):
    mod=1_000_000_007
    n=len(rows)
    bank=[row | (1<<i) for i,row in enumerate(positive_balls(rows,q-1))]
    balls=positive_balls(rows,q)
    for i in range(n):
        assert image(bank,rows[i])==balls[i]
    rng=Random(q*n+723)
    matrix=[[rng.randrange(1,mod) if bank[i//q]>>j&1 else 0 for j in range(n)] for i in range(q*n)]
    checked=good=deficient=0
    bad=[]
    for v,s in enumerate(rows):
        full=image(bank,s).bit_count()
        slots=[i*q+a for i in bits(s)for a in range(q)]
        t=(s-1)&s
        first_failure=None
        while t:
            if image(bank,t).bit_count()<q*t.bit_count():
                first_failure=t
                break
            t=(t-1)&s
        if first_failure is not None:
            sub=[i*q+a for i in bits(first_failure)for a in range(q)]
            assert matching_rank(sub,bank,q)<len(sub)
            bad.append(v)
            continue
        good+=1
        deficient+=int(full<len(slots))
        if len(slots)<=8:
            samples=[ss for k in range(len(slots)+1)for ss in combinations(slots,k)]
        else:
            samples=[slots]+[rng.sample(slots,min(len(slots),k)) for k in range(max(0,full-2),full+2)
                             for _ in range(3)]
        for ss in samples:
            expected=min(full,len(ss))
            assert matching_rank(ss,bank,q)==expected
            assert field_rank(matrix,ss,mod)==expected
            checked+=1
    print(name,q,'proper-Hall rows',good,'positive deficits among those',deficient,
          'exceptions',bad,'slot matchings and ranks',checked)
    return len(bad),deficient


def blowup(rows,m):
    return [sum(1 << (b*m+j) for b in bits(out) for j in range(m)) |
            sum(1 << (a*m+j) for j in range(i+1,m))
            for a,out in enumerate(rows) for i in range(m)]


def bounds(rows,q,m,s):
    out = image(rows,s)
    first_only = s & ~out
    later = image(positive_balls(rows,q-1),out)
    direct_only = out & ~later
    assert direct_only & ~image(rows,first_only) == 0
    tau = min_cover_cost(rows,first_only,direct_only,[1]*len(rows))
    d = (q-1)*(out&~s).bit_count()-(later&~out).bit_count()
    return m*d-(q-1)*first_only.bit_count()+tau


def audit_fibers(rows,q,m):
    n=len(rows)
    full=(1 << n)-1
    big=blowup(rows,m)
    later=positive_balls(big,q-1)
    minima={}
    count=0
    for u in range(1,(1 << (n*m))-1):
        s=sum((1<<i) for i in range(n) if u>>(i*m)&((1<<m)-1))
        if s==full:
            continue
        count+=1
        x=image(big,u)
        z=image(later,x)
        gap=q*x.bit_count()-(q-1)*u.bit_count()-z.bit_count()
        minima[s]=min(gap,minima.get(s,gap))
    for s in range(1,full):
        assert minima[s]==bounds(rows,q,m,s), (q,m,rows,s,minima[s],bounds(rows,q,m,s))
    return count,full-1


if __name__ == '__main__':
    cases = [('C4', circ(4, 1), 3), ('C7', circ(7, 2), 3), ('C10', circ(10, 3), 3),
             ('C4[C4]', cantor(3), 3), ('SEVEN', SEVEN, 3), ('NINE', NINE, 3),
             ('PRIME11', PRIME, 3), ('27-control', JOIN_ROWS, 3),
             ('C5', circ(5, 1), 4), ('C9', circ(9, 2), 4), ('C13', circ(13, 3), 4),
             ('C5[C5]', cantor(4), 4)]
    for label, rows, q in cases:
        audit_credit(label, rows, q, three_small(len(rows)) if len(rows) > 16 else None)
        audit_slots(label, rows, q)
    for q in (3, 4, 5):
        rows = strong_seed_fork(q)
        verify_seed(rows, q)
        assert audit_slots('seeded fork', rows, q)[0] == 0
    for q in (3, 4):
        n, _, passing, positive, tight, _ = audit_credit('seeded forest', tails(q), q)
        assert n == passing and positive and tight
    for label, rows, q, m in [('C4', circ(4, 1), 3, 3), ('C7', circ(7, 2), 3, 2),
                              ('SEVEN', SEVEN, 3, 2), ('C5', circ(5, 1), 4, 3),
                              ('C9', circ(9, 2), 4, 2), ('C6', circ(6, 1), 5, 2)]:
        print(label, q, m, 'exact fiber minima', audit_fibers(rows, q, m))
