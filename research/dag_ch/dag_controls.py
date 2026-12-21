"""Named controls for dag_lab, with row i indicating arcs i -> j.

The integer masks, split crown, overlap31 edit and 'nested' reproduce the
like-named fixtures in ../../tools/atg3.py. The 13-vertex edit is from the
unit-weight example in ../../docs/atg3.md. No imports from the parent tree.
"""
import numpy as np


def masks(rows):
    return np.array([[(row >> j) & 1 for j in range(len(rows))]
                     for row in rows], dtype=np.int64)


def circulant(n, steps):
    a = np.arange(n)
    return np.isin((a[None, :] - a[:, None]) % n, list(steps)).astype(np.int64)


def interval(n, k=1):
    return circulant(n, range(1, k + 1))


def lex(base, blocks):
    """Substitute a list of graphs, preserving both index orders."""
    assert len(base) == len(blocks)
    labels = np.repeat(np.arange(len(base)), [len(b) for b in blocks])
    result = base[np.ix_(labels, labels)]
    offset = 0
    for b in blocks:
        s = slice(offset, offset + len(b))
        result[s, s] = b
        offset += len(b)
    return result


def split_crown():
    """split_crown(3, 2), the known counterexample at mean m > h."""
    a = np.zeros((18, 18), dtype=np.int64)
    for j in (2, 3):
        a[j, j + 2] = 1
        a[j + 2, :4] = 1
        a[j + 2, j] = 0
    for t in range(6):
        s, u, v = t // 3, 6 + t, 12 + t
        a[s, [u, v]] = 1
        a[u, [2, 3, v]] = 1
        a[v, [1 - s, 2, 3]] = 1
        a[v, 6:12] = 1
        a[v, u] = 0
    return a


def controls():
    """The first five have a directed cycle of length <= q. The rest are q-free."""
    z = circulant(31, (1, 2, 3, 4, 8, 9, 16, 17))
    edited = z.copy()
    edited[0, 5] = 1
    edited[5, 14] = edited[22, 0] = 0
    one = np.zeros((1, 1), dtype=np.int64)
    c4, c5, c7 = interval(4), interval(5), interval(7, 2)
    b = circulant(8, (1, 3))
    nested = lex(c4, [lex(c4, [b, b, one, one]), one, c4, one])
    defect = lex(c5, [c5, c5, one, one, one])
    defect[0, 5] = 0
    return [
        ("C3", 3, interval(3)),
        ("C8(1..3)", 3, interval(8, 3)),
        ("C29(1..10)", 3, interval(29, 10)),
        ("C59(1..20)", 3, interval(59, 20)),
        ("C8(1..2)", 4, interval(8, 2)),
        ("Z31", 3, z),
        ("Z31edit", 3, edited),
        ("Mirror14", 3, masks((1638, 7612, 4440, 12320, 8320, 6480, 4752,
                              10504, 13312, 6554, 6232, 12292, 8208, 1))),
        ("Mirror10", 3, masks((288, 773, 33, 7, 650, 16, 44, 333, 96, 453))),
        ("Arc12", 3, masks((192, 900, 904, 1808, 3104, 2113, 142, 280,
                           560, 49, 2083, 71))),
        ("C7[C4^7]", 3, lex(c7, [c4] * 7)),
        ("nested", 3, nested),
        ("C5[C5,C5,1,1,1]-e", 3, defect),
        ("Inverse10", 3, masks((32, 64, 640, 384, 768, 30, 29, 19, 7, 11))),
        ("Shift10", 3, masks((450, 840, 554, 800, 193, 17, 392, 4, 640, 48))),
        ("SplitCrown18", 3, split_crown()),
        ("C4", 3, c4),
        ("C7(1..2)", 3, c7),
        ("C4^3", 3, lex(c4, [lex(c4, [c4] * 4)] * 4)),
        ("C4[C7,C4,C4,1]", 3, lex(c4, [c7, c4, c4, one])),
        ("C13(1..3)", 4, interval(13, 3)),
        ("Z31binary", 4, circulant(31, (1, 2, 4, 8, 16))),
        ("Z63extra", 4, circulant(63, (1, 2, 4, 8, 16, 32, 3, 17, 33))),
        ("C16(1..3)", 5, interval(16, 3)),
        ("C6[C7,1,1,1,1,1]", 5, lex(interval(6), [interval(7)] + [one] * 5)),
    ]
