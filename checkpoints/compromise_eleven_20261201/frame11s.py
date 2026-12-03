r"""Inspection only: frame11.py plus the SELECTED-HEAD layer.

For every row a there is a head b in A (a -> b) with at most k(a) = floor((W(a) - 1)/3) heads among
the A-heads of a (SmallOut on W(a)).  Then
  I(a) >= k0 + e(b) - k(a) + |M_a \ M_b| + #(c in M_a & M_b reached: delta(c) <= W(a) or c is a
          Z-head of a column a points to)
(b's heads outside W(a) u {a} in A, and b's heads in M_a, are second neighbours of a), and
in_A(b) >= #{a : b selected by a}.  Also ret_in(a) = #columns returning to a, sum = sum u(c),
ret_in(a) <= e(a), and D(a) <= 10 - in_A(a) - ret_in(a).
Usage: frame11s.py m cap TIME [rules]"""
import sys
from frame11 import run, ALL

def sel_layer(M, g):
    miss, e, delta, q, p, u, D, I, Z, R, m, k0, inA, W, z = (g[k] for k in
        ("miss", "e", "delta", "q", "p", "u", "D", "I", "Z", "R", "m", "k0", "inA", "W", "z"))
    sel = {(a, b): M.NewBoolVar(f"sel{a}_{b}") for a in R for b in R if a != b}
    for a in R:
        # |W(a)| = 3k+1  =>  two members of W(a) with at most k heads in W(a)
        one = M.NewBoolVar(f"one{a}")
        md = M.NewIntVar(0, 2, f"md{a}")
        M.AddModuloEquality(md, W[a], 3)
        M.Add(md == 1).OnlyEnforceIf(one)
        M.Add(md != 1).OnlyEnforceIf(one.Not())
        M.Add(sum(sel[a, b] for b in R if b != a) == 1 + one)
    for b in R:
        M.Add(inA[b] >= sum(sel[a, b] for a in R if a != b))
    # k(a) = floor((W(a)-1)/3)
    for a in R:
        k = M.NewIntVar(0, 4, f"k{a}")
        M.Add(3 * k <= W[a] - 1); M.Add(3 * k >= W[a] - 3)
        # other reached columns of M_a (independent of b)
        oth = {}
        for c in Z:
            o = M.NewBoolVar(f"oth{a}_{c}")
            big = M.NewBoolVar(f"obg{a}_{c}")
            M.Add(delta[c] >= W[a] + 1).OnlyEnforceIf(big)
            M.Add(delta[c] <= W[a]).OnlyEnforceIf(big.Not())
            # o may be 0 only if c not missed by a, or (big and no column a points to heads c)
            M.Add(o <= miss[a, c])
            M.Add(o >= miss[a, c] - big)
            for kk in Z:
                if kk != c:
                    M.Add(o >= miss[a, c] + z[kk, c] - miss[a, kk] - 1)
            oth[c] = o
        for b in R:
            if b == a:
                continue
            terms = []
            for c in Z:
                t = M.NewBoolVar("")
                # t <= miss[a,c] and (not miss[b,c] or oth[c])
                M.Add(t <= miss[a, c])
                M.Add(t <= 1 - miss[b, c] + oth[c])
                M.Add(t >= miss[a, c] - miss[b, c])
                M.Add(t >= oth[c] + miss[b, c] - 1)
                terms.append(t)
            M.Add(I[a] >= k0 + e[b] - k + sum(terms)).OnlyEnforceIf(sel[a, b])
    ret_in = {a: M.NewIntVar(0, m, f"rin{a}") for a in R}
    M.Add(sum(ret_in.values()) == sum(u[c] for c in Z))
    for a in R:
        M.Add(ret_in[a] <= e[a])
        M.Add(D[a] <= 10 - inA[a] - ret_in[a])

if __name__ == "__main__":
    m = int(sys.argv[1]); cap = int(sys.argv[2]); T = float(sys.argv[3])
    rules = tuple(sys.argv[4].split(",")) if len(sys.argv) > 4 else ALL
    run(m, cap, T, rules, extra=sel_layer)
