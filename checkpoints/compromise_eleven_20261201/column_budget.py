"""A smaller necessary model for a nine-column frame with total charge at most nine."""
from itertools import combinations
import sys
from ortools.sat.python import cp_model


def solve(returns, seconds, *, targets=False, leading_omissions=None):
    m = cp_model.CpModel()
    cols, rows = range(9), range(11)
    miss = [[m.new_bool_var("") for c in cols] for a in rows]
    e = [m.new_int_var(0, 8, "") for a in rows]
    delta = [m.new_int_var(0, 10, "") for c in cols]
    d = [m.new_int_var(0, 9, "") for a in rows]
    k = [m.new_int_var(0, 3, "") for a in rows]
    z = {(c,t): m.new_bool_var("") for c in cols for t in cols if c != t}
    u = [m.new_int_var(int(c < returns), 10 if c < returns else 0, "") for c in cols]
    p = [sum(z[t,c] for t in cols if c != t) for c in cols]
    q = [sum(z[c,t] for t in cols if c != t) for c in cols]
    for a in rows:
        m.add(e[a] == sum(miss[a]))
        m.add_division_equality(k[a], 1+e[a], 3)
        if a:
            m.add(e[a-1] >= e[a])
        # Under charge <= 9, every zero payer has a returning column head.
        m.add(d[a] + sum(1-miss[a][c] for c in range(returns)) >= 1)
    m.add(sum(d) <= 9)
    m.add(2*sum(e) <= 44+sum(k))
    for c in cols:
        m.add(delta[c] == sum(miss[a][c] for a in rows))
        if c and c != returns:
            m.add(delta[c-1] >= delta[c])
        m.add(p[c] <= 2+delta[c])
        if c < returns:
            t = m.new_int_var(0, 3, "")
            m.add_division_equality(t, u[c]-1, 3)
            m.add(3+p[c]+u[c] <= delta[c]+t)
            if targets:
                eligible = []
                for a in rows:
                    can = m.new_bool_var("")
                    m.add(can <= miss[a][c])
                    m.add(e[a] >= 1 + p[c]).only_enforce_if(can)
                    m.add(e[a] + 3 <= delta[c]).only_enforce_if(can)
                    for j in cols:
                        if j != c:
                            m.add(can + z[j,c] <= 1 + miss[a][j])
                    eligible.append(can)
                m.add(sum(eligible) >= u[c])
        for a in rows:
            m.add(d[a]+u[c]+q[c] >= 3+e[a]-k[a]).only_enforce_if(miss[a][c].Not())
    if leading_omissions is not None:
        m.add(delta[0] == leading_omissions)
    for c,t in combinations(cols,2):
        m.add(z[c,t]+z[t,c] <= 1)
    for c,t,v in combinations(cols,3):
        m.add(z[c,t]+z[t,v]+z[v,c] <= 2)
        m.add(z[c,v]+z[v,t]+z[t,c] <= 2)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 2
    status = solver.solve(m)
    print(f"returns={returns} targets={targets} largest_return_omissions={leading_omissions} "
          f"status={solver.status_name(status)} time={solver.wall_time:.1f}", flush=True)
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        val = solver.value
        print("  E",sum(map(val,e)), "return,omissions,heads,parents",
              [(val(u[c]), val(delta[c]), val(q[c]), val(p[c])) for c in cols], flush=True)
        for a in rows:
            print(" ", [c for c in cols if val(miss[a][c])], "charge", val(d[a]), flush=True)


if __name__ == "__main__":
    for count in map(int, sys.argv[2:]):
        solve(count, float(sys.argv[1]))
