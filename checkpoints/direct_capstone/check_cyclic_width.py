"""Reproduce the circular price calculation on Colab, with assertions enabled."""
import argparse
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
import re

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

from check_neighborhood_weights import matrix
from check_pivot_routing import flat_weights
from check_transport_reversal import CASES


def read_rule():
    """Read the integer leaves of the Lean decision tree. No evaluator is needed."""
    source = Path(__file__).with_name("DirectCH").joinpath("WindowBits.lean").read_text(
        encoding="utf-8")
    body = source.split("def tick ", 1)[1].split(":=", 1)[1].split("def check", 1)[0]
    tokens = iter(body.split())

    def parse():
        s = next(tokens)
        if s != "if":
            assert re.fullmatch(r"-?[0-9]+", s)
            return int(s)
        label = next(tokens)
        assert len(label) == 1 and "a" <= label <= "j"
        assert next(tokens) == "then"
        yes = parse()
        assert next(tokens) == "else"
        no = parse()
        return ord(label) - ord("a"), yes, no

    def apply(tree, row):
        while isinstance(tree, tuple):
            i, yes, no = tree
            tree = yes if row[i] else no
        return tree

    tree = parse()
    assert next(tokens, None) is None
    return [apply(tree, bits) for bits in product((0, 1), repeat=10)]


def verify(q):
    """Integer checks indexed by the bits b[-6], ..., b[8]."""
    assert len(q) == 1024 and all(type(x) is int for x in q)
    for s in range(1 << 15):
        a, b, c, d, e, f = [q[(s >> (5-i)) & 1023] for i in range(6)]
        prev, here, nxt = [(s >> (14-i)) & 1 for i in (5, 6, 7)]
        p = [a+b+c, b+c+d, c+d+e, d+e+f]
        assert p[1] >= 0 and sum(p[:3]) >= 1-nxt
        assert 2*b + 2*c - d + 3*here*nxt*p[3] >= 3*prev*p[0]
    print("verified all 32768 patterns, distinct integer coefficients", len(set(q)))


def search():
    """The search LP suggests a table. Only exact checks certify a result.

    Maximize total price over the length-12 patterns with coefficients
    bounded by one in absolute value. Check the positivity implication
    separately. Equivalent optima need not give the same table.
    """
    n = 1 << 10
    sample = np.arange(1 << 15)
    keys = (sample[:, None] >> np.arange(5, -1, -1)) & (n-1)
    prev, here, nxt = [(sample >> k) & 1 for k in (9, 8, 7)]
    left = np.array([1, 1, 1, 0, 0, 0])
    right = np.array([0, 0, 0, 1, 1, 1])
    coeff = (np.array([0, 2, 2, -1, 0, 0]) + 3*(here*nxt)[:, None]*right
             - 3*prev[:, None]*left)
    triples = keys[::8, :3]
    mass = coo_matrix((np.ones(triples.size),
                       (np.repeat(np.arange(len(triples)), 3), triples.ravel())),
                      (len(triples), n)).tocsr()
    columns = coo_matrix((coeff.ravel(), (np.repeat(sample, 6), keys.ravel())),
                         (len(sample), n)).tocsr()
    columns.eliminate_zeros()
    M = -vstack([mass, columns]).tocsr()
    res = linprog(-mass.sum(axis=0).A1, A_ub=M, b_ub=np.zeros(M.shape[0]),
                  bounds=(-1, 1), method="highs",
                  options={"primal_feasibility_tolerance": 1e-9})
    if not res.success:
        raise ValueError(res.message)
    fs = [Fraction(float(x)).limit_denominator(10**6) for x in res.x]
    scale = lcm(*(x.denominator for x in fs))
    q = [int(x*scale) for x in fs]
    verify(q)
    return q


def circle(bits, q, return_price=False):
    """Build the largest graph for these long arcs and check every column."""
    n = len(bits)
    assert n % 3 == 2 and n >= 5
    r, h = (n-2)//3, (n+1)//3
    a = np.zeros((n, n), int)
    for k, bit in enumerate(bits):
        i = (h*k) % n
        for d in range(1, r+1):
            a[i, (i+d) % n] = 1
        a[i, (i+h) % n] = bit
        if bits[k-2] and bits[k-1]:
            a[i, (i+r) % n] = 0
    assert not np.trace(a @ a) and not np.trace(a @ a @ a)
    # k runs in step-h order. Vertex labels run in step-one order.
    coeff = [q[sum(bits[(k-3+t) % n] << (9-t) for t in range(10))]
             for k in range(n)] if not all(bits) else [1]*n
    p = [0]*n
    for k in range(n):
        p[(h*k) % n] = coeff[k] + coeff[k-1] + coeff[k-2]
    assert min(p) >= 0 and sum(p) > 0
    assert all(p[j]+3*sum(p[i] for i in range(n) if a[i,j]) <= sum(p) for j in range(n))
    return (a, p) if return_price else a


def examples(q):
    for n in [5, 8, 11]:
        for bits in product((0, 1), repeat=n):
            circle(bits, q)
    for word in ["01011111", "00101111101", "00111110111110011111011111"]:
        a = circle(tuple(map(int, word)), q)
        w, c = flat_weights(a, 3)
        v, d = flat_weights(a.T, 3)
        assert min(w) > 0 and min(v) > 0
        print(word, Fraction(sum(w)-c, min(w)), Fraction(sum(v)-d, min(v)))
    # A layout of four selected rows on a graph too wide for a direct order.
    a = matrix(CASES[2][0])
    assert not np.trace(a @ a @ a) and not np.trace(a @ a) and not np.trace(a)
    assert 3*max(a.sum(axis=1)) > len(a)+1
    w, c = flat_weights(a, 3)
    assert min(w) > 0
    blocks = [[0, 2, 9, 15], [1, 4, 13], [5, 6, 10, 11, 12], [3, 7, 8, 14]]
    reps = [2, 13, 11, 8]
    assert sorted(sum(blocks, [])) == list(range(len(a)))
    for i, u in enumerate(reps):
        cell = blocks[i]
        assert u in cell
        assert w[u]+3*sum(w[j] for j in cell if a[u,j]) <= sum(w[j] for j in cell)
        assert set(np.flatnonzero(a[u])) - set(cell) <= set(blocks[(i+1) % 4])
    print("four blocks", reps, "equalized load", c, "mass", sum(w))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    table = read_rule()
    verify(table)
    examples(table)
    if args.search:
        print("same table as Lean", table == search())
