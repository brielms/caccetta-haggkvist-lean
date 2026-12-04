"""LP separation of five-vertex SOS directions; rational finite-order certificates."""

import gzip
import json
import time
from fractions import Fraction as F

import numpy as np
from five_flags import grams, linear, table, variance
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack


class Model:
    def __init__(self, rho):
        self.rho = rho
        t = table()
        cs, self.names = linear()
        gs, self.tags = grams()
        self.total = t.total
        self.raw = (
            cs[:, 0].astype(np.int64) * rho.denominator
            - cs[:, 1].astype(np.int64) * rho.numerator
        )
        self.var, self.center, self.lower = variance(rho)
        self.gram = gs
        self.op = [g.reshape(len(g) ** 2, -1).astype(float) / self.total for g in gs]
        flat = self.raw / self.total
        self.scales = np.max(np.abs(flat), axis=1)
        self.rows = csr_matrix(flat / self.scales[:, None])
        del flat

    def integer_row(self, key):
        if key[0] == "linear":
            return self.raw[key[1]].astype(object)
        if key[0] == "cdf":
            return self.var
        i, d = key[1:]
        z = np.array(d, dtype=object)
        return (z[:, None] * z).ravel() @ self.gram[i].reshape(len(d) ** 2, -1)

    def cap(self, keys, duals, scales):
        data = {
            "rho": str(self.rho),
            "center": str(self.center),
            "variance": str(self.lower),
            "terms": [],
        }
        coeff = np.zeros(len(self.total), dtype=object)
        for k, du, sc in zip(keys, duals, scales):
            if du <= 0:
                continue
            w = round(F.from_float(float(du)) * 10**34 / F.from_float(float(sc)))
            if w:
                data["terms"].append([k, str(w)])
                coeff += w * self.integer_row(k)
        mx = max(F(int(x), int(t)) for x, t in zip(coeff, self.total))
        if mx >= 0:
            return None
        data["max"] = str(mx)
        return data

    def run(self, max_iters=60, start=None):
        t0 = time.monotonic()
        n = len(self.total)
        used = {j for j, k in enumerate(self.names) if k[1] <= 3 or k[0] == "degree"}
        if start:
            used.update(k[1] for k, s in start["terms"] if k[0] == "linear")
        dirs = {}
        dirs[("cdf",)] = self.var
        for i, (g, typ) in enumerate(zip(self.gram, self.tags)):
            for j in range(len(g)):
                for k in range(j):
                    z = [0] * len(g)
                    z[j] = 1
                    z[k] = -1
                    dirs["gram", i, tuple(z)] = (
                        g[j, j] + g[k, k] - g[j, k] - g[k, j]
                    ).astype(float)
        if start:
            for k, _ in start["terms"]:
                if k[0] == "gram":
                    key = ("gram", k[1], tuple(k[2]))
                    dirs[key] = np.array(self.integer_row(key), dtype=float)
        for it in range(max_iters):
            ids = sorted(used)
            extra = []
            keys = [("linear", j) for j in ids]
            scales = self.scales[ids].tolist()
            for key, row in dirs.items():
                a = np.asarray(row, dtype=float) / self.total
                scale = max(abs(a))
                if scale > 0:
                    extra.append(a / scale)
                    scales.append(scale)
                    keys.append(key)
            cons = vstack([self.rows[ids], csr_matrix(extra)], format="csr")
            obj = np.zeros(n + 1)
            obj[-1] = -1
            ans = linprog(
                obj,
                A_ub=hstack([-cons, np.ones((len(keys), 1))], format="csr"),
                b_ub=np.zeros(len(keys)),
                A_eq=np.array([[*np.ones(n), 0]]),
                b_eq=[1],
                bounds=[(0, None)] * n + [(None, None)],
                method="highs",
                options={
                    "primal_feasibility_tolerance": 1e-9,
                    "dual_feasibility_tolerance": 1e-9,
                },
            )
            if not ans.success:
                raise RuntimeError(ans.message)
            x = ans.x[:-1]
            v = ans.x[-1]
            if v < 0:
                data = self.cap(keys, -ans.ineqlin.marginals, scales)
                if data is not None:
                    print(
                        "N5 EXACT",
                        self.rho,
                        "iterations",
                        it,
                        "linear",
                        sum(k[0] == "linear" for k, w in data["terms"]),
                        "gram",
                        sum(k[0] == "gram" for k, w in data["terms"]),
                        "max",
                        data["max"],
                        "secs",
                        round(time.monotonic() - t0, 1),
                        flush=True,
                    )
                    return data
            slack = self.rows @ x
            bad = np.flatnonzero(slack < max(-1e-10, v - 1e-10))
            worst = sorted(
                (int(j) for j in bad if j not in used), key=lambda j: slack[j]
            )
            used.update(worst[:300])
            eigbad = 0
            worste = 0
            for i, op in enumerate(self.op):
                k = len(self.gram[i])
                mom = (op @ x).reshape(k, k)
                ev, vec = np.linalg.eigh((mom + mom.T) / 2)
                worste = min(worste, ev[0])
                for l in np.flatnonzero(ev < -1e-10):
                    z = np.rint(vec[:, l] * 10000).astype(np.int64)
                    key = ("gram", i, tuple(map(int, z)))
                    if key not in dirs:
                        dirs[key] = (z[:, None] * z).ravel() @ self.gram[i].reshape(
                            k * k, -1
                        )
                        eigbad += 1
            print(
                "N5 iteration",
                str(self.rho),
                it,
                "rows",
                len(used),
                len(dirs),
                "margin",
                v,
                "viol",
                min(slack),
                "eig",
                worste,
                "s",
                round(time.monotonic() - t0, 1),
                flush=True,
            )
            if not worst and not eigbad:
                break
        return None


def verify(data):
    rho = F(data["rho"])
    model = Model(rho)
    assert str(model.center) == data["center"] and str(model.lower) == data["variance"]
    out = np.zeros(len(model.total), dtype=object)
    for k, w in data["terms"]:
        wt = int(w)
        assert wt > 0
        out += wt * model.integer_row(k)
    mx = max(F(int(v), int(n)) for v, n in zip(out, model.total))
    assert mx < 0 and str(mx) == data["max"]
    return mx


if __name__ == "__main__":
    from threadpoolctl import threadpool_limits

    threadpool_limits(1)
    best = None
    for rho in map(
        F,
        [
            ".34649",
            ".346",
            ".345",
            ".344",
            ".343",
            ".342",
            ".341",
            ".340",
            ".339",
            ".3385",
        ],
    ):
        m = Model(rho)
        data = m.run(55, best)
        if data is None:
            break
        assert verify(data) < 0
        best = data
        with gzip.open("five_best.json.gz", "wt") as f:
            json.dump(data, f, separators=(",", ":"))
    print("five run complete", best and best["rho"], flush=True)
