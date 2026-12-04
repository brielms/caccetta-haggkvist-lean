"""The known four-vertex witness determines the first two indegree moments of y."""

import json
from fractions import Fraction
from pathlib import Path

from flag_support_model import Marked
from weighted_flag_tables import Tables


def moments(data):
    den = int(data["denominator"])
    scores = [Fraction(int(k), den) for k in data["numerators"]]
    p, h = Tables(4), Marked()

    def density(table, v, event):
        return sum(int(a) * b for a, b in zip(table.event(event), v))

    one = {(0, 1): 2}
    two = one | {(0, 2): 2}
    three = two | {(0, 3): 2}
    mean = density(p, scores[: p.width], one)
    second = density(p, scores[: p.width], two)
    marked = density(h, scores[p.width :], one)
    return {
        k: str(v)
        for k, v in {
            "mean_y": mean,
            "second_y": second,
            "variance_y": second - mean**2,
            "mean_Q": marked,
            "third_y": density(p, scores[: p.width], three),
        }.items()
    }


if __name__ == "__main__":
    path = Path("flag_support_data.json")
    if not path.exists():
        path = Path(__file__).with_name(path.name)
    print(json.dumps(moments(json.loads(path.read_text())), indent=2))
