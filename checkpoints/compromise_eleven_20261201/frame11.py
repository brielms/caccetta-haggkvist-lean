"""Inspection only: abstract frame of a degree-11 root y.

A = N+(y) (11 rows), Z = N++(y) (m columns, m in {8, 9}); every row has k0 + e(a) heads in A,
k0 = 11 - m, and misses e(a) columns.  D(a) = (11 - in(a))^+ is the charge of row a.
Rules (each a consequence of out-degree 11, no loop/digon/directed triangle, compromise failure
|N++(v)| + in(v) <= 21 everywhere, and SmallOut / SmallIn for sets of size <= 30):

  base    u(c) + q(c) <= 11, delta(c) <= 10, k0 + e(a) <= 10
  growth  |I(a)| >= W - floor((W - 1)/3), W = k0 + e(a)        (CompromiseFrameGrowth.selected)
  reach   |I(a)| >= n2A(a) + #(missed columns reached): a missed column c is reached when
          delta(c) <= W or c is a Z-head of a column a points to; n2A >= k0 + emin - floor((W-1)/3)
  cap     a -> c  =>  D(a) >= 1 + |I(a)| - u(c) - q(c)            (head capture)
  ret     u(c) >= 1  =>  k0 + 1 + p(c) + u(c) <= delta(c) + floor((u(c) - 1)/3)
  targets u(c) <= #rows missing c and every Z-predecessor of c
  colin   (11 - delta(c)) + p(c) <= 13                             (in-degree cap 13)
  rowA    local degree bound in A summed: in_A(a) + out_A(a) + k0 + 1 <= 11 + floor((out_A - 1)/3)
  inA     D(a) <= 10 - in_A(a)  (y and the rows pointing to a are in-neighbours)
  smallZ  every subset S of Z has a vertex with <= floor((|S|-1)/3) heads in S (and the same for
          parents in S)
  four    (m = 8 only) at least four rows with e = 0                (four-core lemma, t = 3)

Usage: frame11.py m cap TIME [rules]   (cap = largest total charge asked for; INFEASIBLE means
the frame always pays at least cap + 1)."""
import sys, time, itertools
from ortools.sat.python import cp_model

DEG = 11
INCAP = DEG - 1 + (DEG - 1) // 3
ALL = ("base", "growth", "reach", "cap", "ret", "targets", "colin", "rowA", "inA", "smallZ", "four")


def fl3(M, expr, lo, hi, name):
    """f = floor(expr / 3) for an integer expression with lo <= expr <= hi."""
    f = M.NewIntVar(lo // 3 if lo >= 0 else -1, hi // 3 + 1, name)
    M.Add(3 * f <= expr)
    M.Add(3 * f >= expr - 2)
    return f


def run(m, cap, limit, rules=ALL, workers=16, extra=None, show=True, minimise=False, seed=None,
        hint=None):
    k0 = DEG - m
    Z = list(range(m)); R = list(range(DEG))
    M = cp_model.CpModel()
    z = {(i, j): M.NewBoolVar(f"z{i}_{j}") for i in Z for j in Z if i != j}
    for i in Z:
        for j in Z:
            if i < j:
                M.Add(z[i, j] + z[j, i] <= 1)
    for i, j, k in itertools.permutations(Z, 3):
        if i < j and i < k:
            M.Add(z[i, j] + z[j, k] + z[k, i] <= 2)
    miss = {(a, c): M.NewBoolVar(f"m{a}_{c}") for a in R for c in Z}
    e = {}
    for a in R:
        e[a] = M.NewIntVar(0, m, f"e{a}")
        M.Add(e[a] == sum(miss[a, c] for c in Z))
    delta = {c: sum(miss[a, c] for a in R) for c in Z}
    q = {c: sum(z[c, j] for j in Z if j != c) for c in Z}
    p = {c: sum(z[j, c] for j in Z if j != c) for c in Z}
    u = {c: M.NewIntVar(0, DEG, f"u{c}") for c in Z}
    ret = {c: M.NewBoolVar(f"ret{c}") for c in Z}
    for c in Z:
        M.Add(u[c] >= 1).OnlyEnforceIf(ret[c])
        M.Add(u[c] == 0).OnlyEnforceIf(ret[c].Not())
    if "base" in rules:
        for c in Z:
            M.Add(u[c] + q[c] <= DEG)
            M.Add(delta[c] <= DEG - 1)
        for a in R:
            M.Add(k0 + e[a] <= DEG - 1)
    emin = M.NewIntVar(0, m, "emin")
    M.AddMinEquality(emin, [e[a] for a in R])
    W = {a: k0 + e[a] for a in R}
    fW = {a: fl3(M, W[a] - 1, k0 - 1, DEG, f"fW{a}") for a in R}
    I = {a: M.NewIntVar(0, 2 * DEG, f"I{a}") for a in R}
    if "growth" in rules:
        for a in R:
            M.Add(I[a] >= W[a] - fW[a])
    if "reach" in rules:
        for a in R:
            n2a = M.NewIntVar(0, DEG, f"n2a{a}")
            M.Add(n2a >= k0 + emin - fW[a])
            reached = []
            for c in Z:
                rc = M.NewBoolVar(f"rc{a}_{c}")
                M.Add(rc <= miss[a, c])
                big = M.NewBoolVar(f"bg{a}_{c}")       # delta(c) >= W + 1
                M.Add(delta[c] >= W[a] + 1).OnlyEnforceIf(big)
                M.Add(delta[c] <= W[a]).OnlyEnforceIf(big.Not())
                # rc may be 0 only if (not missed) or (big and no pointed column heads c)
                M.Add(rc >= miss[a, c] - big)
                for k in Z:
                    if k != c:
                        M.Add(rc >= miss[a, c] + z[k, c] - miss[a, k] - 1)
                reached.append(rc)
            M.Add(I[a] >= n2a + sum(reached))
    D = {a: M.NewIntVar(0, DEG, f"D{a}") for a in R}
    if "cap" in rules:
        for a in R:
            for c in Z:
                M.Add(D[a] >= 1 + I[a] - u[c] - q[c]).OnlyEnforceIf(miss[a, c].Not())
    if "ret" in rules:
        for c in Z:
            fu = M.NewIntVar(0, 4, f"fu{c}")
            M.Add(3 * fu <= u[c] - 1).OnlyEnforceIf(ret[c])
            M.Add(3 * fu >= u[c] - 3).OnlyEnforceIf(ret[c])
            M.Add(fu == 0).OnlyEnforceIf(ret[c].Not())
            M.Add(k0 + 1 + p[c] + u[c] <= delta[c] + fu).OnlyEnforceIf(ret[c])
    if "targets" in rules:
        for c in Z:
            ts = []
            for a in R:
                t = M.NewBoolVar(f"t{a}_{c}")
                M.Add(t <= miss[a, c])
                for j in Z:
                    if j != c:
                        M.Add(t + z[j, c] - 1 <= miss[a, j])
                ts.append(t)
            M.Add(u[c] <= sum(ts))
    if "colin" in rules:
        for c in Z:
            M.Add((DEG - delta[c]) + p[c] <= INCAP)
    inA = {a: M.NewIntVar(0, DEG - 1, f"inA{a}") for a in R}
    if "rowA" in rules:
        M.Add(sum(inA.values()) == sum(W[a] for a in R))
        for a in R:
            M.Add(inA[a] + W[a] + k0 + 1 <= DEG + fW[a])
    if "inA" in rules:
        for a in R:
            M.Add(D[a] <= DEG - 1 - inA[a])
    if "smallZ" in rules:
        for size in range(4, m + 1):
            t = (size - 1) // 3
            for S in itertools.combinations(Z, size):
                for direction in (0, 1):
                    lits = []
                    for v in S:
                        lit = M.NewBoolVar("")
                        if direction == 0:
                            M.Add(sum(z[v, w] for w in S if w != v) <= t).OnlyEnforceIf(lit)
                        else:
                            M.Add(sum(z[w, v] for w in S if w != v) <= t).OnlyEnforceIf(lit)
                        lits.append(lit)
                    M.AddBoolOr(lits)
    if "four" in rules and m == 8:
        zero = []
        for a in R:
            b = M.NewBoolVar(f"zero{a}")
            M.Add(e[a] == 0).OnlyEnforceIf(b)
            zero.append(b)
        M.Add(sum(zero) >= 4)
    total = sum(D.values())
    if minimise:
        M.Minimize(total)
    else:
        M.Add(total <= cap)
    # symmetry: rows sorted by miss code
    code = {a: sum(miss[a, c] * (1 << (m - 1 - c)) for c in Z) for a in R}
    for a in range(DEG - 1):
        M.Add(code[a] >= code[a + 1])
    if extra:
        extra(M, dict(z=z, miss=miss, e=e, delta=delta, q=q, p=p, u=u, D=D, I=I, Z=Z, R=R,
                      m=m, k0=k0, inA=inA, ret=ret, W=W))
    S = cp_model.CpSolver()
    S.parameters.max_time_in_seconds = limit
    S.parameters.num_search_workers = workers
    if seed is not None:
        S.parameters.random_seed = seed
    t0 = time.time(); r = S.Solve(M)
    name = S.StatusName(r)
    obj = f" obj={S.ObjectiveValue():.0f} bound={S.BestObjectiveBound():.0f}" if minimise and r in (cp_model.OPTIMAL, cp_model.FEASIBLE) else ""
    print(f"frame11 m={m} cap={cap} rules={','.join(rules)}: {name} in {time.time()-t0:.1f}s{obj}", flush=True)
    if show and r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        V = S.Value
        for c in Z:
            print(f"  col {c}: delta={V(delta[c])} u={V(u[c])} q={V(q[c])} p={V(p[c])} "
                  f"heads={[j for j in Z if j != c and V(z[c, j])]}")
        for a in R:
            print(f"  row {a}: misses={[c for c in Z if V(miss[a, c])]} e={V(e[a])} I>={V(I[a])} "
                  f"inA={V(inA[a])} D={V(D[a])}")
    return name


if __name__ == "__main__":
    m = int(sys.argv[1]); cap = int(sys.argv[2]); limit = float(sys.argv[3])
    rules = tuple(sys.argv[4].split(",")) if len(sys.argv) > 4 else ALL
    run(m, cap, limit, rules)
