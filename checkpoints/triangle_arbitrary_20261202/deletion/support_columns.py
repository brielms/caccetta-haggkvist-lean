"""Count admissible external columns for an explicit seven-mark support."""

from itertools import product
from ortools.sat.python import cp_model

ROWS = [{2}, {2,3}, {3,5}, {5}, {0,1,2,3}, {6}, {0,1,4}]
WEIGHTS = [2,1,4,1,2,5,5]


def signatures():
    result = []
    for sig in product((-1, 0, 1), repeat=len(ROWS)):
        hit = {i for i, s in enumerate(sig) if s == 1}
        back = {i for i, s in enumerate(sig) if s == -1}
        if not hit or any(ROWS[j] & hit for j in back):
            continue
        if sum(WEIGHTS[i] for i in hit) != sum(w for w, s in zip(WEIGHTS, sig) if s == 0):
            continue
        result.append((hit, back))
    return result


def calculate(strength, bound=10000):
    types = signatures()
    k = len(ROWS)
    m = cp_model.CpModel()
    d = m.new_int_var(1, bound, "degree")
    count = [m.new_int_var(0, 3*bound, f"c{j}") for j in range(len(types))]
    m.add(sum(count) + k == 3*d - 1)
    for i in range(k):
        inside_in = sum(i in row for row in ROWS)
        m.add(sum(v for v, (hit, _) in zip(count, types) if i in hit) + len(ROWS[i]) == d)
        m.add(sum(v for v, (_, back) in zip(count, types) if i in back) + inside_in == d-2)
    if strength:
        for j, (hit, back) in enumerate(types):
            present = m.new_bool_var("")
            m.add(count[j] >= 1).only_enforce_if(present)
            m.add(count[j] == 0).only_enforce_if(~present)
            external = sum(v for l, (v, (_, target_back)) in enumerate(zip(count, types))
                           if l != j and not hit & target_back)
            # Only pairs respecting the marked triangles can carry an arc;
            # at most one orientation is available on each internal pair.
            m.add(2*d <= 2*(len(back)+external)+count[j]-1).only_enforce_if(present)
    m.minimize(d)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 80
    solver.parameters.num_search_workers = 4
    status = solver.solve(m)
    print("port capacity", strength, "signatures", len(types), "degree bound", bound,
          "status", solver.status_name(status), flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        print("degree", solver.value(d), "counts", [solver.value(v) for v in count], flush=True)


def separator():
    from fractions import Fraction
    from math import lcm
    import numpy as np
    from scipy.optimize import linprog

    types = signatures()
    k = len(ROWS)
    lhs = [[1]*len(types)+[-3]]
    rhs = [-1-k]
    for i in range(k):
        lhs += [[int(i in hit) for hit, _ in types]+[-1],
                [int(i in back) for _, back in types]+[-1]]
        rhs += [-len(ROWS[i]), -2-sum(i in row for row in ROWS)]
    lhs = np.array(lhs, dtype=int)
    rhs = np.array(rhs, dtype=int)
    result = linprog(np.zeros(len(rhs)), A_ub=np.vstack((-lhs.T,rhs)),
                     b_ub=[0]*lhs.shape[1]+[-1], bounds=(None,None), method="highs")
    if not result.success:
        print("no unbounded real separator", result.message, flush=True)
        return
    rational = [Fraction(float(v)).limit_denominator(100000) for v in result.x]
    factor = lcm(*(v.denominator for v in rational))
    y = np.array([int(factor*v) for v in rational], dtype=np.int64)
    coeff = y @ lhs
    constant = int(y @ rhs)
    assert min(coeff) >= 0 and constant < 0
    print("all-degree certificate", y.tolist(), "column bounds", coeff.tolist(), "rhs", constant, flush=True)


if __name__ == "__main__":
    for strength in (False, True):
        calculate(strength)
    separator()
