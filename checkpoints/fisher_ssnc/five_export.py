"""Expand a discovered certificate into graph predicates and conditional integer squares."""

import gzip
import json
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from cdf_finite import finite_words, permute
from five_flags import ext, linear, root_reps, table
from weighted_flag_tables import pairs

HERE = Path(__file__).resolve().parent


def packed(seq):
    return sum(int(x) << (2 * j) for j, x in enumerate(seq))


def qcode(w):
    return packed([w[i] for i in (0, 1, 3, 2, 4, 5)])


def pref(w, n, k):
    return tuple(w[pairs(n).index(e)] for e in pairs(k))


def last(w, n, k):
    return tuple(w[pairs(n).index((i, n - 1))] for i in range(k))


def export(data):
    idx = linear()[1]
    tags = [(k, w) for k in (1, 2, 3) for w in root_reps(k, True)] + [(0, ())]
    actions = defaultdict(list)
    triple = []
    single = []
    W4 = finite_words(4)
    W3 = finite_words(3)
    r = F(data["rho"])
    fs = sorted({min(w, permute(w, (0, 2, 1))) for w in W3})
    for key, weight in data["terms"]:
        m = int(weight)
        if key[0] == "linear":
            typ, k, w, *arg = idx[key[1]]
            for u in W4:
                if pref(u, 4, k) != w:
                    continue
                if typ == "degree":
                    q = [0, arg[0], 0, m]
                else:
                    old = {p: j for j, p in enumerate(ext(k, w))}
                    masks = [
                        sum(1 << packed(p) for p in ext(4, u) if mask >> old[p[:k]] & 1)
                        for mask in arg
                    ]
                    q = [1, *masks, m]
                actions[qcode(u)].append(q)
        elif key[0] == "gram":
            k, w = tags[key[1]]
            z = key[2]
            if k:
                vs = dict(zip(ext(k, w), z))
                c = {
                    qcode(u): int(vs[last(u, 4, k)])
                    for u in W4
                    if pref(u, 4, k) == w and vs[last(u, 4, k)]
                }
                triple.append((m, c))
            else:
                single.append((m, {packed(w): int(v) for w, v in zip(fs, z) if v}))
        else:
            assert key[0] == "cdf" and data.get("square_only")
            b = F(data["center"])
            d = b.denominator
            a = b.numerator
            single.append((m, {packed(w): d * int(w[0] == 2) - a for w in W3}))
    return (r, dict(actions), triple, single)


def pointwise(model):
    r, actions, triple, single = model
    t = table()
    lab = t.lab.astype(np.int32)

    def code(ix):
        return lab[:, ix] @ (4 ** np.arange(len(ix), dtype=np.int32))

    q = code([0, 1, 4, 2, 5, 7])
    q2 = code([0, 1, 4, 3, 6, 8])
    s = code([3, 6, 8, 9])
    tab = np.zeros((4096, 256), dtype=object)
    for u, rows in actions.items():
        for j in set(s[q == u].tolist()):
            for typ, a, b, m in rows:
                x = (
                    (r.denominator * int((j >> (2 * a)) % 4 == 1) - r.numerator)
                    if typ == 0
                    else (
                        0
                        if a >> j & 1
                        else r.denominator * int(b >> j & 1) - r.numerator
                    )
                )
                tab[u, j] += m * x
    raw = tab[q, s]
    for families, left, right, n in [
        (triple, q, q2, 4096),
        (single, code([0, 1, 4]), code([2, 3, 9]), 64),
    ]:
        for m, f in families:
            vals = np.zeros(n, dtype=object)
            for j, v in f.items():
                vals[j] = v
            raw += m * vals[left] * vals[right]
    orbit = np.zeros(t.width, dtype=object)
    np.add.at(orbit, t.ids, raw)
    return max(F(int(v), int(a)) for v, a in zip(orbit, t.total))


def tree(seq):
    a = seq[0]
    if all(v == a for v in seq):
        return "(.leaf " + str(a) + ")"
    return "(.node " + tree(seq[::2]) + " " + tree(seq[1::2]) + ")"


def lit(v):
    return "(" + str(v) + ")" if v < 0 else str(v)


def emit_gram_checks(lines, table_names, one):
    import re

    sizes = {
        m.group(1): int(m.group(2))
        for line in lines
        if (m := re.match(r"def (gram\d+) : Gram := ⟨(\d+),", line))
    }
    guards = [
        "import checkpoints.fisher_ssnc.FiveData",
        "",
        "namespace LeanCH.Fisher.Five.Data",
        "open LeanCH.DistFlagN4",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "set_option Elab.async false",
        "",
        "private def rowOK (g : Gram) (i : ℕ) := (List.range g.size).all fun j => (g.values.get i).get j == cross g.factors i j",
        "",
    ]
    for name, k in sizes.items():
        guards += [
            "private theorem "
            + name
            + "Index : "
            + name
            + ".index.all (fun i => i < "
            + name
            + ".size) = true := by decide +kernel"
        ]
        rows = []
        for i in range(k):
            n = name + "Row" + str(i)
            rows.append(n)
            guards += [
                "private theorem "
                + n
                + " : rowOK "
                + name
                + " "
                + str(i)
                + " = true := by decide +kernel"
            ]
        guards += [
            "private theorem " + name + "Verified : " + name + ".ok = true := by",
            "  change (_ && (List.range "
            + str(k)
            + ").all (rowOK "
            + name
            + ")) = true",
            "  rw [" + name + "Index]",
            "  change (true && (["
            + ",".join(map(str, range(k)))
            + "] : List ℕ).all (rowOK "
            + name
            + ")) = true",
            "  simp only [List.all_cons,List.all_nil,"
            + ", ".join(rows)
            + ",Bool.and_self]",
            "",
        ]
    guards += [
        "theorem tripleGram : cert.triple.all Gram.ok = true := by",
        "  simp only [cert,triples,BinTree.all,"
        + ", ".join(k + "Verified" for k in sorted(set(table_names)))
        + ",Bool.and_self]",
        "theorem singleGram : cert.single.ok = true := " + one + "Verified",
        "",
        "end LeanCH.Fisher.Five.Data",
    ]
    (HERE / "FiveGram.lean").write_text("\n".join(guards) + "\n", encoding="utf8")


def emit(model):
    _, actions, triple, single = model
    lines = [
        "import checkpoints.fisher_ssnc.FiveBound",
        "",
        "/-! Integer certificate for five-vertex triangle-free adjacency flags. -/",
        "",
        "namespace LeanCH.Fisher.Five.Data",
        "open LeanCH.DistFlagN4",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "",
    ]
    names = ["[]"] * 4096
    lsdefs = {}
    for u, ls in actions.items():
        code = tuple(map(tuple, ls))
        if code not in lsdefs:
            name = "actions" + str(len(lsdefs))
            lsdefs[code] = name
            acts = [
                f".degree {a} {m}" if k == 0 else f".cut {a} {b} {m}"
                for k, a, b, m in ls
            ]
            lines.append("def " + name + " : List Action := [" + ", ".join(acts) + "]")
        names[u] = lsdefs[code]
    lines.append("def actionTable : BinTree (List Action) := " + tree(names))
    block_names = {}

    def gram(factors):
        key = tuple((m, tuple(sorted(vals.items()))) for m, vals in factors)
        if key in block_names:
            return block_names[key]
        name = "gram" + str(len(block_names))
        block_names[key] = name
        vectors = [tuple(f.get(i, 0) for m, f in factors) for i in range(64)]
        columns = sorted(set(vectors))
        index = {v: i for i, v in enumerate(columns)}
        width = 1 << (len(columns) - 1).bit_length()
        names = []
        for j, (weight, _) in enumerate(factors):
            vals = [lit(col[j]) for col in columns] + ["0"] * (width - len(columns))
            fn = name + "F" + str(j)
            names.append(fn)
            lines.append(
                "def " + fn + " : Factor := ⟨" + str(weight) + ", " + tree(vals) + "⟩"
            )
        vs = []
        for i, col in enumerate(columns):
            row = [
                lit(sum(m * a * b for (m, _), a, b in zip(factors, col, v)))
                for v in columns
            ] + ["0"] * (width - len(columns))
            vn = name + "R" + str(i)
            lines.append("def " + vn + " : BinTree ℤ := " + tree(row))
            vs.append(vn)
        vs += ["(.leaf 0)"] * (width - len(columns))
        lines.append(
            "def "
            + name
            + " : Gram := ⟨"
            + str(len(columns))
            + ", "
            + tree([index[v] for v in vectors])
            + ", "
            + tree(vs)
            + ", ["
            + ", ".join(names)
            + "]⟩"
        )
        return name

    table_names = []
    for root in range(64):
        factors = []
        for m, f in triple:
            restricted = {key // 64: v for key, v in f.items() if key % 64 == root}
            if restricted:
                factors.append((m, restricted))
        table_names.append(gram(factors))
    one = gram(single)
    lines += [
        "def triples : BinTree Gram := " + tree(table_names),
        "def cert : Certificate := ⟨actionTable,triples," + one + "⟩",
    ]
    lines += ["", "end LeanCH.Fisher.Five.Data"]
    emit_gram_checks(lines, table_names, one)
    (HERE / "FiveData.lean").write_text("\n".join(lines) + "\n", encoding="utf8")


if __name__ == "__main__":
    with gzip.open(HERE / "five_best.json.gz", "rt") as f:
        data = json.load(f)
    m = export(data)
    got = pointwise(m)
    print("expanded exact maximum", got, "expected", data["max"], flush=True)
    assert got == F(data["max"]) and got < 0
    emit(m)
