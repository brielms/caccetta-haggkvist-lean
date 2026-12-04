"""Exact tests of cut drift and column inventories on balanced mark families."""

from fractions import Fraction
from itertools import product


def inspect(name, rows, weights):
    k = len(rows)
    r = range(k)
    mass = sum(weights)
    income = [sum(weights[j] for j in r if i in rows[j]) for i in r]
    out = [sum(weights[j] for j in rows[i]) for i in r]
    assert all(weights[i] + 2 * income[i] + out[i] == mass for i in r)
    assert not any(i in rows[j] or any(i in rows[z] for z in rows[j]) for i in r for j in rows[i])
    drift = [weights[i] * (income[i] - out[i]) for i in r]
    assert sum(drift) == 0
    print(name, 'marks', k, 'weights', weights, 'drift', drift, flush=True)
    splits, dominant = [], []
    for modulus in range(2, max(weights) + 1):
        rem = [w % modulus for w in weights]
        if 0 < sum(rem) < modulus:
            splits.append(modulus)
        for a in r:
            other = [i for i in r if i != a and rem[i]]
            if other and sum(rem[i] for i in other) < modulus and all(i in rows[a] for i in other):
                dominant.append((modulus, a, other))
    print('nontrivial global splits', splits, 'strict indegree certificates (modulus, root, marks)', dominant, flush=True)

    def energy(vertex_set):
        part = sum(weights[i] for i in vertex_set)
        pairs = sum(weights[i] * weights[j] for i in vertex_set for j in rows[i] if j in vertex_set)
        return 3 * pairs + sum(weights[i] ** 2 for i in vertex_set) - part ** 2

    marks = set(r)
    for bits in product(range(2), repeat=k):
        part = {i for i in r if bits[i]}
        assert energy(marks - part) - energy(part) == sum(drift[i] for i in part)
    score_range, differences = [], []
    for column in product(range(3), repeat=k):
        # 0 neutral, 1 hit, 2 back.
        hit, back, neutral = [{i for i in r if column[i] == j} for j in (1, 2, 0)]
        if not hit or sum(weights[i] for i in hit) != sum(weights[i] for i in neutral):
            continue
        if any(rows[j] & hit for j in back):
            continue
        score_range.append((sum(drift[i] for i in back), tuple(column)))
        differences.append((sum(drift[i] for i in back)-sum(drift[i] for i in hit),tuple(column)))
    print('permitted external columns', len(score_range), 'back-set drift extrema',
          (min(score_range), max(score_range)) if score_range else None, flush=True)
    if differences:
        print('back-minus-hit extrema',min(differences),max(differences),flush=True)
    internal = [sum(drift[i] for i in rows[j])-sum(drift[i] for i in r if j in rows[i]) for j in r]
    assert sum(weights[j]*internal[j] for j in r)==sum(weights[j]*(income[j]-out[j])**2 for j in r)
    print('internal column differences',internal,flush=True)
    for direction, degrees in [('in', income), ('out', out)]:
        harmonic = sum(Fraction(weights[i], 1 + degrees[i]) for i in r)
        sharp = Fraction(3 * mass**2, mass**2 - sum(w*w for w in weights) + 3*mass)
        print(direction, 'harmonic', harmonic, 'second-moment bound', sharp,
              'mass-only bound', Fraction(3*mass,mass+2), flush=True)
        assert harmonic >= sharp >= Fraction(3*mass,mass+2) >= 2


def substitute(first, graph, w):
    # Replace one mark of a directed four-cycle by the internally balanced graph.
    k = len(graph)
    m = sum(w)
    rows = [set(s) | {k} for s in graph] + [{k+1}, {k+2}, set(range(k))]
    return first, rows, list(w) + [m,m,m]


if __name__ == '__main__':
    prime = [{2}, {2,3}, {3,5}, {5}, {0,1,2,3}, {6}, {0,1,4}]
    inspect('prime seven', prime, [2,1,4,1,2,5,5])
    for leaves in (2,3,4,5):
        star = [set(range(1,leaves+1))] + [set() for _ in range(leaves)]
        inspect(*substitute('four-cycle with star of '+str(leaves)+' leaves', star, [leaves-1]+[1]*leaves))
    for d in (1,2,3):
        n = 3*d+1
        inspect('interval '+str(n), [{(i+j)%n for j in range(1,d+1)} for i in range(n)], [1]*n)
