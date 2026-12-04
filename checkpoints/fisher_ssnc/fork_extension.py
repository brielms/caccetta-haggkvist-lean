"""Exercise the deletion induction on seeded locally out-tournament extensions."""
import gzip
import json
import random
from collections import Counter
from pathlib import Path

import numpy as np
from discover import game, matrices, record
from fork_deletion import analyze


def extend(rows, incoming, outgoing):
    n = len(rows)
    return tuple(row | (((incoming >> u) & 1) << n) for u, row in enumerate(rows)) + (outgoing,)


def legal(rows, incoming, outgoing):
    available = incoming | outgoing
    for u, row in enumerate(rows):
        if (incoming >> u) & 1 and (row & ~available):
            return False
        if (outgoing >> u) & 1:
            for v in range(u):
                if (outgoing >> v) & 1 and not (((row >> v) | (rows[v] >> u)) & 1):
                    return False
    return True


def module(rows):
    n = len(rows)
    # Smallest module containing each pair, by repeated addition of distinguishers.
    for i in range(n):
        for j in range(i):
            members = {i, j}
            while len(members) < n:
                split = {v for v, row in enumerate(rows) if v not in members and len({
                    ((row >> u) & 1, (rows[u] >> v) & 1) for u in members}) > 1}
                if not split:
                    return sorted(members)
                members.update(split)
    return None


def run():
    rng = random.Random(107035)
    frontier = {tuple(v) for v in json.loads(Path("fork_deletion_summary.json").read_text())["irreducible"]}
    with gzip.open("fork_census.jsonl.gz", "rt") as f:
        pool = [tuple(rows) for rows, _ in map(json.loads, f) if len(rows) == 7]
    frontier.update(rng.sample(pool, 90))
    tested = set()
    counts = Counter()
    shortest = {}
    for step in range(4):
        children = set()
        for rows in sorted(frontier):
            n = len(rows)
            for _ in range(140):
                choices = rng.choices((0, 1, 2), weights=(1, 2, 2), k=n)
                incoming = sum(1 << i for i, v in enumerate(choices) if v == 1)
                outgoing = sum(1 << i for i, v in enumerate(choices) if v == 2)
                if incoming and outgoing and legal(rows, incoming, outgoing):
                    children.add(extend(rows, incoming, outgoing))
        keep = []
        for rows in sorted(children):
            if rows in tested:
                continue
            tested.add(rows)
            method, _ = analyze(rows)
            counts[method] += 1
            if method == "irreducible":
                block = module(rows)
                key = "composite" if block else "prime"
                counts[key] += 1
                if key not in shortest or len(rows) < len(shortest[key]["rows"]):
                    n = len(rows)
                    a = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
                    sol = game(np.column_stack((a.T - a, matrices(a)[0])))
                    shortest[key] = dict(rows=rows, block=block, joint=record(sol))
            if method in ("irreducible", "universal_deletion"):
                keep.append(rows)
        extra = sorted(children - set(keep))
        frontier = set(rng.sample(keep, min(75, len(keep))) + rng.sample(extra, min(35, len(extra))))
        print(step, len(tested), counts, flush=True)
    Path("fork_extension_summary.json").write_text(json.dumps(
        {"seed": 107035, "graphs": len(tested), "counts": counts, "shortest": shortest},
        indent=2) + "\n")


if __name__ == "__main__":
    run()
