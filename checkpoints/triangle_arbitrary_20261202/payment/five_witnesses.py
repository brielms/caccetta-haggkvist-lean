"""Integer separating prices for all five-mark patterns extending 0→1→2→3."""

from itertools import product


def eligible():
    optional = [(0,2),(1,3),(0,3),(0,4),(1,4),(2,4),(3,4)]
    for choices in product(range(3), repeat=7):
        arcs = {(0,1),(1,2),(2,3)}
        for side, (i,j) in zip(choices, optional):
            if side:
                arcs.add((i,j) if side == 1 else (j,i))
        if not all(any(q == j for _, q in arcs) for j in range(5)):
            continue
        if any((b,c) in arcs and (c,a) in arcs for a,b in arcs for c in range(5)):
            continue
        yield tuple(tuple(1 if (i,j) in arcs else -1 if i != j and (j,i) not in arcs else 0
                          for j in range(5)) for i in range(5))


def separates(family, price):
    rows = [sum(a*b for a,b in zip(row,price)) for row in family]
    return min(rows) >= 0 and max(rows) > 0


if __name__ == '__main__':
    families = list(eligible())
    for bound in (1,2,3):
        cover = {p:{k for k,f in enumerate(families) if separates(f,p)}
                 for p in product(range(-bound,bound+1),repeat=5)}
        unseen = set(range(len(families)))
        basis = []
        while unseen:
            p = min(cover, key=lambda p:(-len(unseen & cover[p]),sum(abs(n) for n in p),p))
            if not unseen & cover[p]:
                break
            unseen -= cover[p]
            basis.append(p)
        print('coordinate bound', bound, 'families', len(families), 'uncovered', len(unseen), 'basis', basis, flush=True)
        if not unseen:
            break
