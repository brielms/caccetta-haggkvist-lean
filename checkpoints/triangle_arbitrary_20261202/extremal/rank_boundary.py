"""Exact capped rank extrema just outside the triangle order boundary."""

import json

from ortools.sat.python import cp_model


def investigate(degree, order, cap):
    model = cp_model.CpModel()
    labels = range(order)
    arc = {
        (i, j): model.new_bool_var(f"a_{i}_{j}")
        for i in labels for j in labels if j != i
    }
    indeg = [model.new_int_var(0, cap, f"i_{v}") for v in labels]
    for u in labels:
        model.add(sum(arc[u, v] for v in labels if v != u) == degree)
        model.add(sum(arc[v, u] for v in labels if v != u) == indeg[u])
        if u:
            model.add(arc[0, u] == int(u <= degree))
            model.add(indeg[u] <= indeg[0])
        for v in range(u):
            model.add(arc[u, v] + arc[v, u] <= 1)
            for w in range(v):
                model.add(arc[u, v] + arc[v, w] + arc[w, u] <= 2)
                model.add(arc[v, u] + arc[u, w] + arc[w, v] <= 2)
    powers = [(order + 2) ** k for k in range(cap + 1)]
    scores = [model.new_int_var(1, powers[-1], f"s_{u}") for u in labels]
    for index, value in zip(indeg, scores):
        model.add_element(index, powers, value)
    model.maximize(sum(scores))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 2
    solver.parameters.max_time_in_seconds = 75
    status = solver.solve(model)
    result = {"degree": degree, "order": order, "cap": cap, "status": solver.status_name(status)}
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        print(json.dumps(result), flush=True)
        return
    rows = [{v for v in labels if u != v and solver.value(arc[u, v])} for u in labels]
    incoming = [solver.value(i) for i in indeg]
    misses = []
    for y in labels:
        seen = {y} | rows[y] | {v for u in rows[y] for v in rows[u]}
        fresh = [u for u in labels if u not in seen and y not in rows[u]]
        width = min(len(fresh), cap - incoming[y])
        if width:
            high = sum(i >= incoming[y] + width for i in incoming)
            misses.append([y, len(fresh), width, high])
    result.update(
        score=sum(powers[i] for i in incoming),
        indegrees=incoming,
        rows=[sorted(row) for row in rows],
        misses=misses,
    )
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    for d, n, h in [(1, 5, 2), (2, 8, 3), (2, 9, 4), (3, 11, 4)]:
        investigate(d, n, h)
