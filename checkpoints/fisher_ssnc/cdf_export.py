"""Translate a finite adjacency certificate to the repository's distance-flag verifier."""

import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path

import numpy as np
from cdf_finite import coeffs, extensions
from cdf_finite_certificate import verify
from cdf_variance_certificate import exact_max
from flag_support_model import PAIR
from weighted_flag_tables import pairs

REL = (3, 1, 0, 0, 2, 0, 0)
HERE = Path(__file__).resolve().parent


def decode(i):
    return i // 49, (i // 7) % 7, i % 7


def expanded(data):
    _cols, names, _grams = coeffs()
    scal = [[[0] * 343 for _ in range(3)], defaultdict(list)]
    for id, weight in data["weights"]:
        token, w, idx, *rest = names[id]
        value = int(weight)
        for c in range(343):
            if tuple(REL[j] for j in decode(c)) != tuple(w):
                continue
            if token == "degree":
                scal[0][idx][c] += value
            else:
                assert token == "cut"
                profiles = extensions(3, w)
                S, T = idx, rest[0]

                def lift(mask, profiles=profiles):
                    allowed = {x for j, x in enumerate(profiles) if (mask >> j) & 1}
                    return sum(
                        1 << u
                        for u in range(343)
                        if tuple(REL[j] for j in decode(u)) in allowed
                    )

                scal[1][c].append((value, lift(S), lift(T)))
    f = [np.array(k, dtype=object) for k in data["factors"]]
    single = [[row[REL[j]] for j in range(7)] + [0] for row in f[0]]
    matrices = {"1": single}
    maps = {}
    for tag, typ, fac in [
        ("13", 1, f[2]),
        ("22", 0, f[1]),
        ("23", 0, f[1]),
        ("33", 0, f[1]),
    ]:
        ext = extensions(2, (typ,))
        ids = {v: i for i, v in enumerate(ext)}
        maps[tag] = [
            ids.get((REL[i], REL[j]), len(ext)) for i, j in product(range(7), repeat=2)
        ]
        rows = [list(row) + [0] for row in fac]
        if tag == "23":
            rows += [[row[ids[v[::-1]]] for v in ext] + [0] for row in fac]
        matrices[tag] = rows
    return matrices, maps, scal


def root_adjustment(data, i, j):
    if "cdf_weight" not in data:
        return 0
    b, L = F(data["center"]), F(data["moment_lower"])
    d = lcm((b * b - L).denominator, (2 * b).denominator)
    return int(data["cdf_weight"]) * int(
        d * ((int(i == 4) - b) * (int(j == 4) - b) - L)
    )


def audit(data):
    rho = F(data["rho"])
    maximum = exact_max(data) if "cdf_weight" in data else verify(data)
    assert maximum < 0
    ls, maps, (deg, cuts) = expanded(data)
    q = {
        k: (np.array(v, dtype=object).T @ np.array(v, dtype=object)).tolist()
        for k, v in ls.items()
    }
    rev = [PAIR.index((b, a)) for a, b in PAIR]

    def valid(a, b, c):
        p, r = PAIR[a]
        s, t = PAIR[b]
        v, w = PAIR[c]
        return (
            p <= s + w
            and r <= t + v
            and s <= p + v
            and t <= w + r
            and v <= r + s
            and w <= t + p
        )

    tri = {w for w in product(range(7), repeat=3) if valid(*w)}
    from functools import lru_cache

    @lru_cache(None)
    def raw(a, b, c, d, e, f):
        v = q["1"][b][c] + root_adjustment(data, b, c)
        tag = {1: "13", 2: "22", 3: "23", 6: "33"}.get(a)
        if tag:
            v += q[tag][maps[tag][7 * b + d]][maps[tag][7 * c + e]]
        k = (7 * a + b) * 7 + d
        j = (7 * c + e) * 7 + f
        for ds, z in zip(deg, (c, e, f)):
            v += ds[k] * (rho.denominator * int(z == 1) - rho.numerator)
        for wt, S, T in cuts.get(k, []):
            if not (S >> j) & 1:
                v += wt * (rho.denominator * ((T >> j) & 1) - rho.numerator)
        return v

    tr = [
        [
            (pairs(4).index(tuple(sorted((p[i], p[j])))), p[i] > p[j])
            for i, j in pairs(4)
        ]
        for p in permutations(range(4))
    ]
    visited = set()
    count = 0
    mx = None
    for w in product(range(7), repeat=6):
        if w in visited:
            continue
        a, b, c, d, e, f = w
        if any(z not in tri for z in ((a, b, d), (a, c, e), (b, c, f), (d, e, f))):
            continue
        orb = [tuple(rev[w[j]] if flip else w[j] for j, flip in t) for t in tr]
        visited.update(orb)
        count += 1
        z = sum(raw(*u) for u in orb)
        mx = z if mx is None else max(mx, z)
    assert count == 1768 and len(visited) == 37765 and mx == 24 * maximum
    return count, len(visited), mx


def leaf(value):
    return f"(.leaf {value})"


def tree(values):
    if len(set(values)) == 1:
        return leaf(values[0])
    return f"(.node {tree(values[::2])} {tree(values[1::2])})"


def lit(k):
    return f"({k})" if k < 0 else str(k)


def write_lean(data):
    rho = F(data["rho"])
    ls, maps, (degree, cut) = expanded(data)
    print("raw finite audit", audit(data))
    extra = "cdf_weight" in data
    module_stem = "CdfVarianceFlag" if extra else "CdfDistFlag"
    ns = "LeanCH.Fisher.CdfFlags" + (".Variance" if extra else "")
    lines = [
        "import checkpoints.dist_flag_univ_20261203.DistFlagUnivBase",
        "",
        "/-! Integer SOS and subset weights for the finite triangle threshold. Generated by cdf_export.py. -/",
        "",
        f"namespace {ns}",
        "open LeanCH.DistFlagUniv LeanCH.DistFlagN4",
        "",
    ]
    fields = []
    for tag, rows in ls.items():
        L = np.array(rows, dtype=object)
        Q = L.T @ L
        if tag != "1":
            fields.extend(
                [f"  nf{tag} := {L.shape[1] - 1}", f"  flagMap{tag} := map{tag}"]
            )
            lines.append(
                f"private def map{tag} : BinTree ℕ := "
                + tree(list(map(str, maps[tag])))
            )
        fields.append(f"  rk{tag} := {len(rows)}")
        for letter, mat in [("L", L), ("Q", Q)]:
            stem = letter + tag
            for i, row in enumerate(mat):
                lines.append(
                    f"private def {stem}r{i} : BinTree ℤ := "
                    + tree([lit(x) for x in row])
                )
            lines.append(
                f"private def {stem} : BinTree (BinTree ℤ) := "
                + tree([stem + "r" + str(i) for i in range(len(mat))])
            )
            fields.append(f"  psd{stem} := {stem}")
        lines.append("")
    for j, row in enumerate(degree):
        lines.append(
            f"private def degree{j} : BinTree ℕ := " + tree(list(map(str, row)))
        )
    unique = sorted({tuple(v) for v in cut.values()})
    for i, v in enumerate(unique):
        lines.append(
            f"private def cuts{i} : List SubCut := ["
            + ", ".join("⟨" + ", ".join(map(str, c)) + "⟩" for c in v)
            + "]"
        )
    lines.append(
        "private def subTable : BinTree (List SubCut) := "
        + tree(
            [
                "cuts" + str(unique.index(tuple(cut[i]))) if i in cut else "([])"
                for i in range(343)
            ]
        )
    )
    lines += [
        "",
        f"def finiteCertificate : DistCert4Q3 {rho.numerator} {rho.denominator} where",
        *fields,
        "  out2_0 := .leaf 0",
        "  out2_1 := .leaf 0",
        "  sub2 := .leaf []",
        *[f"  out3_{i} := degree{i}" for i in range(3)],
        "  sub3 := subTable",
        "",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 0",
        "",
        "theorem finiteGram : checkAllPsdQ3 finiteCertificate = true := by decide +kernel",
        "",
    ]
    if extra:
        base = np.array(ls["1"], dtype=object)
        mat = base.T @ base
        for i in range(8):
            vals = [int(mat[i, j]) + root_adjustment(data, i, j) for j in range(8)]
            lines.append(
                f"private def cdfRow{i} : BinTree ℤ := " + tree(list(map(lit, vals)))
            )
        lines.append(
            "def adjustedRoot : BinTree (BinTree ℤ) := "
            + tree([f"cdfRow{i}" for i in range(8)])
        )
        lines.extend(
            [
                f"def momentCertificate : DistCert4Q3 {rho.numerator} {rho.denominator} := {{ finiteCertificate with psdQ1 := adjustedRoot }}",
                "",
            ]
        )
    for i, (x, y) in enumerate(PAIR):
        lines += [
            f"private theorem cutsAt{i} : (validPairs3.all fun p02 => validPairs3.all fun p12 =>",
            f"    if validTripleBool ({x}, {y}) p02 p12 then checkSubCutsAt3Q3 finiteCertificate.sub3 ({x}, {y}) p02 p12 else true) = true := by decide +kernel",
        ]
    lines += [
        "",
        "theorem finiteCuts : checkAllCuts3Q3 finiteCertificate = true := by",
        "  have two : validPairs3.all (checkSubCutsAt2 spec3 finiteCertificate.sub2) = true := by decide +kernel",
        "  unfold checkAllCuts3Q3",
        "  rw [two, Bool.true_and]",
        "  change List.all [(0, 0), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]",
        "    (fun p01 => validPairs3.all fun p02 => validPairs3.all fun p12 =>",
        "      if validTripleBool p01 p02 p12 then checkSubCutsAt3Q3 finiteCertificate.sub3 p01 p02 p12 else true) = true",
        "  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]",
        "  exact ⟨cutsAt0, cutsAt1, cutsAt2, cutsAt3, cutsAt4, cutsAt5, cutsAt6⟩",
        "",
        f"end {ns}",
    ]
    (HERE / (module_stem + "Data.lean")).write_text(
        "\n".join(lines) + "\n", encoding="utf8"
    )
    template = (
        HERE.parent / "dist_flag_univ_20261203" / "DistFlagUniv_q3.lean"
    ).read_text(encoding="utf8")
    first = template.index("private lemma list_all_of_chunks")
    last = template.index("/-- **Exact finite-", first)
    replay = template[first:last].replace(
        "cert_q3_17_49", "momentCertificate" if extra else "finiteCertificate"
    )
    # Keep the same bounded kernel-reduction shards as the original verifier.
    theorem = f"ch_q3_{rho.numerator}_{rho.denominator}"
    body = [
        f"import checkpoints.fisher_ssnc.{module_stem}Data",
        *(["import checkpoints.fisher_ssnc.CdfRoot"] if extra else []),
        "",
        "/-! Finite triangle bound from the four-label distance certificate. -/",
        "",
        f"namespace {ns}",
        "open LeanCH.DistFlagUniv LeanCH.DistFlagN4",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 0",
        "",
        replay,
        f"/-- Minimum outdegree at least {rho.numerator}/{rho.denominator} of the order forces a directed cycle of length at most three. -/",
        f"theorem {theorem} {{n r : ℕ}} (G : CH.Digraph) (hn : 0 < n) (hl : CH.Loopless G n)",
        f"    (hd : CH.MinOutdegreeAtLeast G n r) (hr : {rho.numerator} * n ≤ {rho.denominator} * r) :",
        "    CH.HasDirectedCycleAtMost G n 3 :=",
        "  dist_flag_univ_n4_q3 finiteCertificate finiteGram finiteCuts checkAllQuads_q3 n r G hn hl hd hr",
        "",
        f"/-- info: '{ns}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound] -/",
        "#guard_msgs in",
        f"#print axioms {theorem}",
        "",
        f"end {ns}",
    ]
    if extra:
        index = body.index(
            "  dist_flag_univ_n4_q3 finiteCertificate finiteGram finiteCuts checkAllQuads_q3 n r G hn hl hd hr"
        )
        body[index : index + 1] = [
            "  dist_flag_univ_n4_q3_of_root momentCertificate finiteCertificate.psdQ1 finiteGram",
            "    (fun {_ _} D hn hl hd hr hf => momentRoot_nonneg D hn hl hd hr hf) finiteCuts checkAllQuads_q3 n r G hn hl hd hr",
        ]
        idx = body.index(replay)
        weight = data["cdf_weight"]
        sub = [
            "private theorem entries : ((List.range 8).all fun i => (List.range 8).all fun j =>",
            f"    (adjustedRoot.get i).get j == (finiteCertificate.psdQ1.get i).get j + {weight} * indegreeAtom i j) = true := by decide +kernel",
            "",
            "private theorem momentRoot_nonneg {n r : ℕ} (G : CH.Digraph) (hn : 0 < n) (hl : CH.Loopless G n)",
            f"    (hd : CH.MinOutdegreeAtLeast G n r) (hr : {rho.numerator} * n ≤ {rho.denominator} * r)",
            "    (hf : ¬CH.HasDirectedCycleAtMost G n 3) :",
            "    let f := fun u w : Fin n => pairId3 (distCap G n 3 u w, distCap G n 3 w u)",
            "    (0 : ℤ) ≤ ∑ u : Fin n, ∑ _v : Fin n, ∑ w : Fin n, ∑ z : Fin n,",
            "      (momentCertificate.psdQ1.get (f u w)).get (f u z) := by",
            f"  apply root_with_moment G hn hl hd hr hf finiteCertificate.psdQ1 adjustedRoot {weight} (by decide)",
            "  · intro i j hi hj",
            "    exact beq_iff_eq.mp ((List.all_eq_true.mp (List.all_eq_true.mp entries i (List.mem_range.mpr hi))) j (List.mem_range.mpr hj))",
            "  · have g := finiteGram",
            "    simp only [checkAllPsdQ3, Bool.and_eq_true] at g",
            "    exact fun f h => sum_psd_nonneg g.1.1.1.1.1.1.1.1 f h",
            "",
        ]
        body[idx:idx] = sub
    (HERE / (module_stem + ".lean")).write_text("\n".join(body) + "\n", encoding="utf8")


if __name__ == "__main__":
    for filename in ("cdf_finite_sparse.json", "cdf_variance_data.json"):
        write_lean(json.loads((HERE / filename).read_text()))
