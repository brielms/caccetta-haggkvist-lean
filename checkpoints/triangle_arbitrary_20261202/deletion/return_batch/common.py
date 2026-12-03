import itertools
import json
from pathlib import Path

CASES = [('circle', 3), ('circle', 4), ('circle', 5), ('layers', 5)]


def mask(xs):
    return sum(1 << x for x in xs)


def bits(s):
    while s:
        bit = s & -s
        yield bit.bit_length() - 1
        s ^= bit


def host(kind, r):
    n = 3*r + 1
    if kind == 'circle':
        return [mask((i+j) % n for j in range(1, r+1)) for i in range(n)]
    return [mask([4*((i//4+1) % 4)+j for j in range(4)]
                 + [4*(i//4)+(i+1)%4]) for i in range(16)]


def put(name, data):
    p = Path('results')
    p.mkdir(exist_ok=True)
    tmp = p / (name+'.tmp')
    tmp.write_text(json.dumps(data, separators=(',', ':')))
    tmp.replace(p / (name+'.json'))


def get(name):
    return json.loads(Path('results', name+'.json').read_text())


def labels(n, size):
    return map(mask, itertools.combinations(range(n), size))


def triangle_free(g):
    return all(not (g[x] >> x & 1) and
               all(not (g[y] >> x & 1) and
                   all(not (g[z] >> x & 1) for z in bits(g[y]))
                   for y in bits(g[x])) for x in range(len(g)))
