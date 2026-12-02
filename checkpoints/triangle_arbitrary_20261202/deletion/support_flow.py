"""Seek a positive balanced support with unequal weighted influx and outflux."""

import sys

from ortools.sat.python import cp_model


def search(n, mass_limit, seconds):
    m = cp_model.CpModel()
    vertices = range(n)
    w = [m.new_int_var(1, mass_limit, f"w{i}") for i in vertices]
    total = sum(w)
    m.add(total <= mass_limit)
    a = {(i, j): m.new_bool_var(f"a{i}_{j}") for i in vertices for j in vertices if i != j}
    for i in vertices:
        for j in range(i):
            m.add(a[i, j] + a[j, i] <= 1)
            for k in range(j):
                m.add(a[i, j] + a[j, k] + a[k, i] <= 2)
                m.add(a[j, i] + a[k, j] + a[i, k] <= 2)
    incoming = []
    outgoing = []
    for i in vertices:
        parents, heads = [], []
        for j in vertices:
            if j == i:
                continue
            for arc, group in [(a[j, i], parents), (a[i, j], heads)]:
                part = m.new_int_var(0, mass_limit, "")
                m.add(part == w[j]).only_enforce_if(arc)
                m.add(part == 0).only_enforce_if(~arc)
                group.append(part)
        incoming.append(sum(parents))
        outgoing.append(sum(heads))
        m.add(w[i] + 2 * incoming[i] + outgoing[i] == total)
        m.add(sum(a[j, i] for j in vertices if i != j) >= 1)
    # Any imbalance forces some positive imbalance since total
    # p-weighted incoming and outgoing agree. Relabel that vertex as zero.
    m.add(incoming[0] > outgoing[0])
    m.add(w[1] <= w[2])
    if "--strong" in sys.argv:
        for mask in range(1, 2**n-1, 2):
            inside = [i for i in vertices if mask & (1 << i)]
            outside = [i for i in vertices if i not in inside]
            m.add(sum(a[i, j] for i in inside for j in outside) >= 1)
            m.add(sum(a[j, i] for i in inside for j in outside) >= 1)
    if "--prime" in sys.argv:
        difference = {}
        for i in vertices:
            for j in range(i+1, n):
                for k in vertices:
                    if k in (i, j):
                        continue
                    for u, v in [(a[k, i], a[k, j]), (a[i, k], a[j, k])]:
                        marker = m.new_bool_var("")
                        m.add(u != v).only_enforce_if(marker)
                        m.add(u == v).only_enforce_if(~marker)
                        difference.setdefault((i, j, k), []).append(marker)
        for mask in range(1, 2**n-1):
            inside = [i for i in vertices if mask & (1 << i)]
            if len(inside) < 2:
                continue
            outside = [k for k in vertices if k not in inside]
            m.add_bool_or([b for j in inside[1:] for k in outside
                           for b in difference[inside[0], j, k]])
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 4
    status = solver.solve(m)
    print("size", n, "mass at most", mass_limit, "status", solver.status_name(status), flush=True)
    if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        return False
    weights = [solver.value(v) for v in w]
    adj = [[j for j in vertices if j != i and solver.value(a[i, j])] for i in vertices]
    inflow = [sum(weights[j] for j in vertices if i in adj[j]) for i in vertices]
    outflow = [sum(weights[j] for j in adj[i]) for i in vertices]
    assert all(weights[i]+2*inflow[i]+outflow[i] == sum(weights) for i in vertices)
    assert all(j not in adj[j] and i not in adj[j] and not set(adj[j]).intersection(
        k for k in vertices if i in adj[k]) for i in vertices for j in adj[i])
    assert inflow[0] > outflow[0]
    print("rows", adj, "weights", weights, "in", inflow, "out", outflow, flush=True)
    return True


if __name__ == "__main__":
    for size in range(5, 11):
        if search(size, 36, 45):
            break
