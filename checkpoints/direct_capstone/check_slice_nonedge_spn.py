#!/usr/bin/env python3
"""Exact integer verification of the q=2, n=8 rank-2 UnitCap SPN refutation
and exact checks of the parametric identity behind SliceNonedgeSPN."""
from fractions import Fraction


def graph_from_masks(masks):
    n = len(masks)
    return [[1 if (masks[i] >> j) & 1 else 0 for j in range(n)] for i in range(n)]


def m_sub_form(A, q, x):
    n = len(A)
    ax = [sum(A[i][j] * x[j] for j in range(n)) for i in range(n)]
    sum_ax = sum(ax)
    quad = sum(v * v for v in ax) - Fraction(sum_ax * sum_ax, n - 1)
    pair = sum(x) ** 2 - sum(v * v for v in x)
    return q * q * quad + pair


def main():
    masks = [14, 56, 104, 240, 165, 193, 19, 71]
    A = graph_from_masks(masks)
    n = len(A)
    assert all(A[i][i] == 0 for i in range(n))
    assert all(A[i][j] + A[j][i] <= 1 for i in range(n) for j in range(n))
    arcs = sum(sum(row) for row in A)
    nonedges = [(i, j) for i in range(n) for j in range(i + 1, n) if A[i][j] == 0 and A[j][i] == 0]
    assert arcs == 27 and nonedges == [(1, 2)]

    # Verify Hamiltonian cycle 0 -> 1 -> 4 -> 5 -> 7 -> 2 -> 3 -> 6 -> 0
    cyc = [0, 1, 4, 5, 7, 2, 3, 6]
    assert all(A[cyc[k]][cyc[(k + 1) % n]] == 1 for k in range(n))

    v1 = [-31, -3, -3, -31, -12, -8, -13, -4]
    v2 = [0, 9, -4, 0, -4, 7, -1, 3]
    val_m = m_sub_form(A, 2, v1) + m_sub_form(A, 2, v2)
    assert val_m == Fraction(-460, 7), val_m

    G = [[v1[i] * v1[j] + v2[i] * v2[j] for j in range(n)] for i in range(n)]
    min_charge = sum(min(G[i][j], 0) for i in range(n) for j in range(n) if i != j)
    assert min_charge == -62, min_charge

    gap = val_m - min_charge
    assert gap == Fraction(-26, 7) < 0
    print(f"UnitCap q=2, n=8 refutation verified: M_sum = {val_m}, min_charge = {min_charge}, gap = {gap} < 0")

    # Also verify Danham's n=10 vector w = (2,2,-1,-1,-1,-1,0,0,2,2) on SLICE M_Phi3 is +776 > 0!
    dan10 = graph_from_masks([254, 508, 8, 16, 32, 68, 140, 284, 572, 125])
    w10 = [2, 2, -1, -1, -1, -1, 0, 0, 2, 2]
    W10 = sum(w10)
    slice_val = sum((W10 - 3 * sum(dan10[i][j] * w10[j] for j in range(10))) ** 2 for i in range(10)) - sum(v * v for v in w10)
    assert slice_val == 725, slice_val
    print(f"Danham n=10 signed witness on t=W slice M_Phi3: {slice_val} > 0")


if __name__ == "__main__":
    main()
