"""Which Seymour endpoint certificates continue to the CH endpoint?"""
import gzip
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from discover import game, matrices, record
from scipy.sparse.csgraph import connected_components


def run():
    counts = {}
    examples = {}
    with gzip.open("homotopy_cases.jsonl.gz", "rt") as hosts, gzip.GzipFile(
            "homotopy_faces.jsonl.gz", "wb", mtime=0) as output:
        for line in hosts:
            rows, group, certs = json.loads(line)
            n = len(rows)
            a = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
            sey, sul, _, missing, _ = matrices(a)
            k = a.T - a
            base = missing - a
            end = base + k
            optimum = Fraction(certs["cost"][0]["t"])
            games = {
                "losing_cost": np.column_stack((base, k)),
                "optimal_start_to_end": np.column_stack((optimum.denominator * base - optimum.numerator, end)),
                "common_exact_law": np.column_stack((sey, sul)),
            }
            groups = ["all", group]
            if min(a.sum(0)) < min(a.sum(1)):
                groups.append("imbalanced")
                if connected_components(a, directed=True, connection="strong")[0] == 1:
                    groups.append("strong_imbalanced")
            result = {}
            for label, matrix in games.items():
                sol = game(matrix)
                result[label] = record(sol)
                for g in groups:
                    counts.setdefault(g, Counter())[label + "_fail"] += int(sol[2] < 0)
                    if sol[2] < 0:
                        tag = g + "_" + label
                        if tag not in examples or n < len(examples[tag]["rows"]):
                            examples[tag] = {"rows": rows, "base_optimum": str(optimum), **record(sol)}
            output.write((json.dumps([rows, result], separators=(",", ":")) + "\n").encode())
    Path("homotopy_faces.json").write_text(json.dumps({"counts": counts, "smallest": examples}, indent=2) + "\n")


if __name__ == "__main__":
    run()
