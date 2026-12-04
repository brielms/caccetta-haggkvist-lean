"""Search at exact order for a graph with only one outdegree defect.

Fix the short vertex and its heads by relabelling. Every other row can
be trimmed independently, so imposing equality loses no examples.
"""
import argparse
from itertools import combinations
from ortools.sat.python import cp_model


def search(degree, seconds):
    n = 3 * degree
    vertices = range(n)
    model = cp_model.CpModel()
    edge = {(i, j): model.new_bool_var(f"e{i}_{j}")
            for i in vertices for j in vertices if i != j}
    for i in vertices:
        model.add(sum(edge[i, j] for j in vertices if j != i) == degree - (i == 0))
    for j in range(1, n):
        model.add(edge[0, j] == (j < degree))
    for i, j in combinations(vertices, 2):
        model.add(edge[i, j] + edge[j, i] <= 1)
    for i, j, k in combinations(vertices, 3):
        for a, b in ((j, k), (k, j)):
            model.add(edge[i, a] + edge[a, b] + edge[b, i] <= 2)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 4
    solver.parameters.max_time_in_seconds = seconds
    result = solver.solve(model)
    print(f"d={degree} n={n} result={solver.status_name(result)} wall={solver.wall_time:.2f}", flush=True)
    if result in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        heads = [{j for j in vertices if j != i and solver.value(edge[i, j])} for i in vertices]
        assert all(len(row) == degree - (i == 0) for i, row in enumerate(heads))
        assert all(i not in heads[j] and not (heads[j] & {k for k in vertices if i in heads[k]})
                   for i in vertices for j in heads[i])
        print("rows", [sorted(row) for row in heads], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degrees", type=int, nargs="+")
    parser.add_argument("--seconds", type=float, default=60)
    args = parser.parse_args()
    for degree in args.degrees:
        search(degree, args.seconds)
