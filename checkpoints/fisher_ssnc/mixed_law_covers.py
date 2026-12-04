"""Bernstein certificates for the full interval of mixed second-neighborhood laws."""
import gzip
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
import z3
from discover import matrices


def controls(left, right, degree):
    """Each weight control is a probability. Nonnegative product coefficients
    prove nonnegativity of each column everywhere on the closed interval."""
    n = len(left)
    p = [[z3.Real(f"p{k}_{i}") for i in range(n)] for k in range(degree+1)]
    solver = z3.SolverFor("QF_LRA")
    for row in p:
        solver.add(z3.Sum(row) == 1, *[v >= 0 for v in row])
    for k in range(degree+2):
        for j in range(n):
            terms = []
            if k <= degree:
                terms.extend(int((degree+1-k)*left[i,j])*p[k][i] for i in range(n) if left[i,j])
            if k > 0:
                terms.extend(int(k*right[i,j])*p[k-1][i] for i in range(n) if right[i,j])
            solver.add(z3.Sum(terms) >= 0)
    status = solver.check()
    if status == z3.unsat:
        return None
    assert status == z3.sat
    model = solver.model()
    result = []
    for row in p:
        q = [model.eval(v).as_fraction() for v in row]
        assert min(q) >= 0 and sum(q) == 1
        denom = math.lcm(*(v.denominator for v in q))
        result.append([int(v*denom) for v in q])
    return result


def run():
    covers = []
    counts = Counter()
    with gzip.open("homotopy_faces.jsonl.gz", "rt") as src:
        for line in src:
            rows, face = json.loads(line)
            if Fraction(face["common_exact_law"]["t"]) >= 0:
                counts["one_constant"] += 1
                continue
            n = len(rows)
            a = np.array([[(r >> j) & 1 for j in range(n)] for r in rows], dtype=int)
            m = matrices(a)[0]
            skew = a.T - a
            work = [(Fraction(0), Fraction(1), 0)]
            cover = []
            while work:
                lo, hi, depth = work.pop()
                den = math.lcm(lo.denominator, hi.denominator)
                left, right = (den*m + int(t*den)*skew for t in (lo, hi))
                control = None
                for degree in (0, 1, 2):
                    control = controls(left, right, degree)
                    if control is not None:
                        break
                if control is not None or depth == 6:
                    cover.append({"left": str(lo), "right": str(hi), "controls": control})
                else:
                    mid = (lo + hi) / 2
                    work.extend(((mid, hi, depth+1), (lo, mid, depth+1)))
            assert cover[0]["left"] == "0" and cover[-1]["right"] == "1"
            assert all(l["right"] == r["left"] for l, r in zip(cover, cover[1:]))
            counts["bernstein" if all(piece["controls"] is not None for piece in cover) else "unresolved"] += 1
            covers.append({"rows": rows, "cover": cover})
    Path("mixed_law_covers.json").write_text(json.dumps({"counts": counts, "covers": covers}, indent=2) + "\n")


if __name__ == "__main__":
    run()
