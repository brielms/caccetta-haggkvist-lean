"""Check blocker growth and locally optimal swaps on the sharp circular examples."""
from itertools import combinations
from collections import defaultdict, deque


def labels(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def experiment(r, d, layered=False):
    n = 3*r + 1
    universe = (1 << n) - 1
    rows = [sum(1 << ((i+j) % n) for j in range(1, r+1)) for i in range(n)]
    if layered:
        assert (n,r) == (16,5)
        rows = [sum(1 << (4*((i//4+1)%4)+j) for j in range(4)) |
                (1 << (4*(i//4)+(i+1)%4)) for i in range(n)]
    parents = sum(1 << i for i, row in enumerate(rows) if row & 1)
    if layered:
        # Two intermediate vertices with paths from the same predecessor to 0.
        a = max((i for i in range(n) if i and not (rows[0] >> i) & 1),
                key=lambda i: (rows[i] & parents).bit_count())
        seed = (rows[a] & parents) | (1 << a)
    else:
        seed = parents | (1 << (2*r))
    visited = seed
    rounds = [seed.bit_count()]
    while visited != universe:
        new = sum(1 << i for i in labels(universe ^ visited)
                  if (rows[i] & visited).bit_count() > d)
        if not new:
            break
        visited |= new
        rounds.append(visited.bit_count())
    if not layered:
        assert rounds[-1] == n
        assert rounds == [min(n, r+1+i*(r-d)) for i in range(len(rounds))]
    e = r-d
    states = {}
    for side in combinations(range(n), 3*d):
        left = sum(1 << i for i in side)
        right = universe ^ left
        bad_left = sum(1 << i for i in side if (rows[i] & left).bit_count() < d)
        bad_right = sum(1 << i for i in labels(right) if (rows[i] & right).bit_count() < e)
        states[left] = (bad_left, bad_right)
    def reaches_exit(mode):
        reverse = defaultdict(list)
        escaped = set()
        near = set()
        for left, (bad_left, bad_right) in states.items():
            if not bad_left or not bad_right:
                escaped.add(left)
                continue
            missing = (bad_left | bad_right).bit_count()
            any_up = False
            pairs = ((a, b) for a in labels(bad_left) for b in labels(bad_right))
            if mode == 'one_weak':
                pairs = ((a, b) for a in labels(left) for b in labels(universe ^ left)
                         if ((bad_left >> a) | (bad_right >> b)) & 1)
            for a, b in pairs:
                new = left ^ (1 << a) ^ (1 << b)
                bad_a, bad_b = states[new]
                gap = (bad_a | bad_b).bit_count()
                if mode == 'both_any_score' or gap <= missing:
                    reverse[new].append(left)
                any_up |= gap < missing
            if not any_up:
                near.add(left)
        queue = deque(escaped)
        while queue:
            for prev in reverse[queue.popleft()]:
                if prev not in escaped:
                    escaped.add(prev)
                    queue.append(prev)
        return len(near), len(states)-len(escaped)

    family = 'four-layer' if layered else 'circular'
    print(f'{family} n={n} r={r} d={d} closure={rounds} partitions={len(states)}', flush=True)
    for mode in ['both_nondecreasing','both_any_score','one_weak']:
        stationary, trapped = reaches_exit(mode)
        print(f'  {mode} stationary={stationary} cannot_reach_paid_side={trapped}', flush=True)


def across_budgets(rows, *, transfers=None, allow_squares=True, monotone_squares=False):
    n = len(rows)
    r = rows[0].bit_count()
    all_rows = (1 << n)-1
    squares = []
    for four in (combinations(range(n), 4) if allow_squares else ()):
        group = sum(1 << x for x in four)
        if all(rows[x] & group for x in four):
            squares.append(group)
    states = {}
    for d in range(1,r):
        for part in combinations(range(n), 3*d):
            t = sum(1 << x for x in part)
            u = all_rows ^ t
            weak_a = sum(1 << x for x in part if (rows[x] & t).bit_count() < d)
            weak_b = sum(1 << x for x in labels(u) if (rows[x] & u).bit_count() < r-d)
            states[t] = (d,weak_a,weak_b)
    reverse = defaultdict(list)
    exits = set()
    square_moves = 0
    triple_moves = 0
    for t,(d,wa,wb) in states.items():
        u = all_rows ^ t
        if not wa or not wb:
            exits.add(t)
            continue
        for left in labels(t):
            for right in labels(u):
                if not ((wa >> left) | (wb >> right)) & 1:
                    continue
                dest = t ^ (1 << left) ^ (1 << right)
                _, va, vb = states[dest]
                if (va|vb).bit_count() <= (wa|wb).bit_count():
                    reverse[dest].append(t)
        for other, weak, quota in [(u,wa,r-d),(t,wb,d)]:
            if quota <= 1:
                continue
            tight = sum(1 << y for y in labels(other) if (rows[y] & other).bit_count()==quota)
            for group in squares:
                if group & tight != group:
                    continue
                forbidden = 0
                for y in labels(group):
                    forbidden |= rows[y]
                for x in labels(weak & ~forbidden):
                    dest = t ^ group ^ (1 << x)
                    _, va, vb = states[dest]
                    if monotone_squares and (va|vb).bit_count() > (wa|wb).bit_count():
                        continue
                    reverse[dest].append(t)
                    square_moves += 1
        if transfers:
            for source, quota in [(t, d), (u, r-d)]:
                if quota <= 1:
                    continue
                candidates = list(labels(source))
                if transfers in ('low', 'low-nondecreasing'):
                    candidates = [x for x in candidates if (rows[x] & source).bit_count() <= quota]
                for vertices in combinations(candidates, 3):
                    triple = sum(1 << x for x in vertices)
                    remaining = source
                    pending = triple
                    while pending:
                        eligible = sum(1 << x for x in labels(pending)
                                       if (rows[x] & remaining).bit_count() < quota)
                        if not eligible:
                            break
                        pending ^= eligible
                        remaining ^= eligible
                    if not pending:
                        dest = t ^ triple
                        _, va, vb = states[dest]
                        if transfers == 'low-nondecreasing' and (va|vb).bit_count() > (wa|wb).bit_count():
                            continue
                        reverse[dest].append(t)
                        triple_moves += 1
    queue = deque(exits)
    reachable = set(exits)
    while queue:
        for prev in reverse[queue.popleft()]:
            if prev not in reachable:
                reachable.add(prev)
                queue.append(prev)
    print(f'pooled budgets, n={n}, partitions={len(states)}, paid={len(exits)}, '
          f'square_moves={square_moves}, triple_moves={triple_moves}, trapped={len(states)-len(reachable)}',flush=True)
    if len(states)>len(reachable):
        stuck = set(states)-reachable
        t = min(stuck)
        print(f'  first trapped side={list(labels(t))}',flush=True)
        print('  trapped by budget:', {d:sum(states[t][0]==d for t in stuck)
              for d in range(1,r)}, flush=True)
        # Work within one recurrent class so partitions unrelated to this start
        # do not contribute incidence counts. Only trapped-to-trapped arcs enter.
        forward = defaultdict(list)
        for dst in stuck:
            for src in reverse[dst]:
                if src in stuck:
                    forward[src].append(dst)
        def reachable(start, edges):
            found = {start}
            todo = [start]
            while todo:
                for nxt in edges[todo.pop()]:
                    if nxt in stuck and nxt not in found:
                        found.add(nxt)
                        todo.append(nxt)
            return found
        remaining = set(stuck)
        terminal = []
        while remaining:
            start = min(remaining)
            reach = reachable(start, forward)
            comp = reach & reachable(start, reverse)
            remaining -= comp
            if len(comp)==len(reach):
                terminal.append(comp)
        print('  terminal class sizes:', sorted(len(c) for c in terminal), flush=True)
        if terminal:
            recover_groups(rows, max(terminal,key=len), forward)


def recover_groups(rows, stuck, forward):
    """Use only the trapped memberships and the arcs, without the supplied layer labels."""
    n = len(rows)
    frequencies = {(i,j):sum(bool(t & (1 << i)) and bool(t & (1 << j)) for t in stuck)
                   for i,j in combinations(range(n),2)}
    smallest = min(frequencies.values())
    pairs = [(1 << i)|(1 << j) for (i,j),f in frequencies.items() if f==smallest]
    print('  pair counts:', sorted(set(frequencies.values())), flush=True)
    if len(pairs)*2 != n or len({v for p in pairs for v in labels(p)}) != n:
        return
    # For a single-label exchange, the change in a row count is exactly
    # its edge into the entering label minus its edge into the departing label.
    # Use only comparisons to the quota, as observed in the recurrent class.
    d = min(stuck).bit_count()//3
    edges = [(t,v,next(labels(t & ~v)),next(labels(v & ~t)))
             for t in stuck for v in forward[t] if v in stuck and (t^v).bit_count()==2]
    known_rows = []
    possible_rows = []
    for x,row in enumerate(rows):
        rank = {t: ((row & t).bit_count()>d) - ((row & t).bit_count()<d) for t in stuck}
        joined = list(range(n))
        def root(i):
            while joined[i]!=i:
                joined[i] = joined[joined[i]]
                i=joined[i]
            return i
        yes, no = set(), {x}
        for t,v,a,b in edges:
            if rank[t]==rank[v]==0:
                joined[root(a)] = root(b)
            elif rank[t]<rank[v]:
                no.add(a)
                yes.add(b)
            elif rank[t]>rank[v]:
                no.add(b)
                yes.add(a)
        yes = {root(i) for i in yes}
        no = {root(i) for i in no}
        assert not yes & no
        lower = sum(1 << i for i in range(n) if root(i) in yes)
        upper = sum(1 << i for i in range(n) if root(i) not in no)
        assert lower & ~row == 0 and row & ~upper == 0
        known_rows.append(lower)
        possible_rows.append(upper)
    print('  certified outgoing counts per row:', sorted({r.bit_count() for r in known_rows}),
          'possible:', sorted({r.bit_count() for r in possible_rows}),flush=True)
    def sees(p,q):
        return any(known_rows[x] & q for x in labels(p))
    groups = {p|q for p,q in combinations(pairs,2) if sees(p,q) and sees(q,p)}
    if sum(g.bit_count() for g in groups) != n or len({v for g in groups for v in labels(g)}) != n:
        return
    groups = sorted(groups)
    outs = [max((possible_rows[x] & ~g).bit_count() for x in labels(g)) for g in groups]
    print('  recovered:', [list(labels(g)) for g in groups], 'external caps:', outs, flush=True)
    print('  quotient:', [[j for j,h in enumerate(groups) if h!=g and sees(g,h)]
                          for g in groups], flush=True)


if __name__ == '__main__':
    for degree, budget in [(3,1),(4,1),(4,2),(5,2),(5,3)]:
        experiment(degree, budget)

    for budget in (1,2,3,4):
        experiment(5,budget,layered=True)

    r = 5
    ring = [sum(1 << ((x+j)%16) for j in range(1,r+1)) for x in range(16)]
    layers = [sum(1 << (4*((x//4+1)%4)+j) for j in range(4)) |
              (1 << (4*(x//4)+(x+1)%4)) for x in range(16)]
    print('circular',flush=True)
    across_budgets(ring)
    print('four-layer',flush=True)
    across_budgets(layers)
    for rule in ('all', 'low', 'low-nondecreasing'):
        print(f'four-layer with {rule} three-vertex transfers', flush=True)
        across_budgets(layers, transfers=rule)
    print('four-layer, nondecreasing swaps and low triples only', flush=True)
    across_budgets(layers, transfers='low-nondecreasing', allow_squares=False)
    print('four-layer, swaps and low triples allowing score loss on triples', flush=True)
    across_budgets(layers, transfers='low', allow_squares=False)
    print('four-layer, all three move types with nondecreasing score', flush=True)
    across_budgets(layers, transfers='low-nondecreasing', monotone_squares=True)
