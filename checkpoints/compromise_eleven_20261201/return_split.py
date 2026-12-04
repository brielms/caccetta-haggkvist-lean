"""Test the 11/9 charge cap with the row inequality on each actual column head."""
import sys

from frame11 import ALL, run
from frame11s import sel_layer


def search(returns, limit, workers):
    def constraints(model, g):
        sel_layer(model, g)
        rows, cols = g["R"], g["Z"]
        model.Add(sum(g["ret"].values()) == returns)
        # Columns can be relabelled before imposing the built-in row sort.
        for c in cols:
            model.Add(g["ret"][c] == int(c < returns))
        for a in rows:
            k = model.NewIntVar(0, 3, f"floor_{a}")
            model.Add(3 * k <= g["W"][a] - 1)
            model.Add(g["W"][a] - 1 <= 3 * k + 2)
            for c in cols:
                inner = []
                for t in cols:
                    if t == c:
                        continue
                    b = model.NewBoolVar("")
                    model.Add(b <= g["z"][c, t])
                    model.Add(b <= 1 - g["miss"][a, t])
                    model.Add(b >= g["z"][c, t] - g["miss"][a, t])
                    inner.append(b)
                model.Add(g["D"][a] + k + sum(inner) + g["u"][c] >= 3).OnlyEnforceIf(
                    g["miss"][a, c].Not())
    return run(9, 9, limit, ALL, workers=workers, extra=constraints)


if __name__ == "__main__":
    for count in map(int, sys.argv[3:]):
        print(f"returning columns = {count}", flush=True)
        search(count, int(sys.argv[1]), int(sys.argv[2]))
