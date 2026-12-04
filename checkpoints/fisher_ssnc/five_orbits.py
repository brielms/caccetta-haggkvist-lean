"""Build a certificate of orbit coverage and partition the kernel checks."""

from cdf_finite import finite_words, permute
from five_export import HERE, packed, qcode, tree
from five_flags import ext, joined
from weighted_flag_tables import pairs

COLORS = ("gap", "out", "inc", "same")


def plist(l):
    if not l:
        return [tuple(range(5))]
    a, *tail = l
    ps = plist(tail)
    return ps + [
        tuple(b if i == a else a if i == b else i for i in p) for b in tail for p in ps
    ]


P = plist(list(range(5)))


def rank(w):
    matrix = dict(zip(pairs(5), w))
    return 256 * qcode(tuple(matrix[e] for e in pairs(4))) + packed(
        [matrix[i, 4] for i in range(4)]
    )


def qlit(w):
    i = [0, 1, 3, 2, 4, 5]
    return "⟨" + ",".join(COLORS[w[j]] for j in i) + "⟩"


def elit(s):
    return "⟨" + ",".join(COLORS[j] for j in s) + "⟩"


def flaglit(w, s):
    return "⟨" + qlit(w) + "," + elit(s) + "⟩"


def make():
    lines = [
        "import checkpoints.fisher_ssnc.FiveOrbit",
        "",
        "namespace LeanCH.Fisher.Five.OrbitData",
        "open R LeanCH.DistFlagN4",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "",
    ]
    roots = [0] * 4096
    moves = ["(.leaf 0)"] * 4096
    reps = ["[]"] * 4096
    certs = []
    byroot = {}
    for w in finite_words(4):
        code = qcode(w)
        smaller = next(
            (
                i
                for i, p in enumerate(P)
                if p[4] == 4 and qcode(permute(w, p[:4])) < code
            ),
            None,
        )
        if smaller is not None:
            roots[code] = smaller
            continue
        E = [0] * 256
        entries = []
        ids = []
        for s in ext(4, w):
            f = joined(4, w, s)
            k = rank(f)
            better = next((i for i, p in enumerate(P) if rank(permute(f, p)) < k), None)
            if better is not None:
                E[packed(s)] = better
            else:
                name = "rep" + str(len(certs))
                certs.append(name)
                entries.append(name)
                ids.append(len(certs) - 1)
                lines.append("def " + name + " : Flag := " + flaglit(w, s))
        if any(E):
            name = "move" + str(code)
            lines.append("def " + name + " : BinTree ℕ := " + tree(E))
            moves[code] = name
        if entries:
            name = "reps" + str(code)
            lines.append("def " + name + " : List Flag := [" + ",".join(entries) + "]")
            reps[code] = name
            byroot[name] = ids
    assert len(certs) == 457
    lines += [
        "def repTable : BinTree (List Flag) := " + tree(reps),
        "def catalog : Catalog := ⟨" + tree(roots) + ", " + tree(moves) + ", repTable⟩",
        "",
        "end LeanCH.Fisher.Five.OrbitData",
    ]
    (HERE / "FiveCatalog.lean").write_text("\n".join(lines) + "\n", encoding="utf8")
    modules = []
    for j in range(8):
        ls = [
            "import checkpoints.fisher_ssnc.FiveCatalog",
            "import checkpoints.fisher_ssnc.FiveData",
            "",
            "namespace LeanCH.Fisher.Five.Checked",
            "open R OrbitData Data",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 0",
            "",
        ]
        ls += ["set_option Elab.async false", ""]
        if j == 2:
            ls += [
                "private def piece (P : Q → Bool) (a b c d : R) := palette.all fun e => palette.all fun f =>",
                "  let q : Q := ⟨a,b,c,d,e,f⟩",
                "  !q.valid || P q",
                "private theorem mergePieces (P : Q → Bool) (a b c : R)",
                "    (h : ∀ d, piece P a b c d = true) : scan P a b c = true :=",
                "  List.all_eq_true.mpr (fun d _ => h d)",
                "",
            ]
        for i in range(j, len(certs), 8):
            ls += [
                "theorem neg"
                + str(i)
                + " : symNeg (cert.raw 171 500) rep"
                + str(i)
                + " = true := by decide +kernel"
            ]
        for k in range(j * 8, j * 8 + 8):
            a, b, c = k // 16, k // 4 % 4, k % 4
            code = str(a) + str(b) + str(c)
            args = " ".join(COLORS[v] for v in (a, b, c))
            P0 = "(fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q)"
            if j == 2:
                for h in range(4):
                    ls += [
                        "private theorem piece"
                        + code
                        + str(h)
                        + " : piece "
                        + P0
                        + " "
                        + args
                        + " "
                        + COLORS[h]
                        + " = true := by decide +kernel"
                    ]
                ls += [
                    "theorem scan"
                    + code
                    + " : scan "
                    + P0
                    + " "
                    + args
                    + " = true := by",
                    "  apply mergePieces",
                    "  intro d; cases d",
                ] + ["  · exact piece" + code + str(i) for i in range(4)]
            else:
                ls += [
                    "theorem scan"
                    + code
                    + " : scan "
                    + P0
                    + " "
                    + args
                    + " = true := by decide +kernel"
                ]
        ls += ["", "end LeanCH.Fisher.Five.Checked"]
        mod = "FiveEval" + str(j)
        modules.append(mod)
        (HERE / (mod + ".lean")).write_text("\n".join(ls) + "\n", encoding="utf8")
    ls = (
        ["import checkpoints.fisher_ssnc.FiveGram"]
        + ["import checkpoints.fisher_ssnc." + m for m in modules]
        + [
            "",
            "namespace LeanCH.Fisher.Five",
            "open Data OrbitData Checked LeanCH.DistFlagN4",
            "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 0",
            "",
        ]
    )
    for name, ids in byroot.items():
        ls += [
            "private theorem "
            + name
            + "Ok : "
            + name
            + ".all (symNeg (cert.raw 171 500)) = true := by",
            "  simp only ["
            + name
            + ", List.all_cons, List.all_nil, "
            + ", ".join("neg" + str(i) for i in ids)
            + ", Bool.and_self]",
        ]
    ls += [
        "private theorem rep_ok : catalog.reps.all (fun l => l.all (symNeg (cert.raw 171 500))) = true := by",
        "  simp only [catalog,repTable,BinTree.all,List.all_nil,"
        + ", ".join(n + "Ok" for n in byroot)
        + ",Bool.and_self]",
        "",
        "/-- Exact finite triangle bound from five-vertex flags, including repeated vertices. -/",
        "theorem ch_q3_171_500 {n r : ℕ} (G : CH.Digraph) (hn : 0<n) (hl : CH.Loopless G n)",
        "    (hd : CH.MinOutdegreeAtLeast G n r) (hr : 171*n ≤ 500*r) : CH.HasDirectedCycleAtMost G n 3 := by",
        "  apply triangle_of_catalog cert catalog tripleGram singleGram rep_ok _ n r G hn hl hd hr",
        "  intro a b c",
        "  cases a <;> cases b <;> cases c",
    ]
    ls += [
        "  · exact scan" + str(i // 16) + str(i // 4 % 4) + str(i % 4)
        for i in range(64)
    ]
    ls += [
        "",
        "/-- info: 'LeanCH.Fisher.Five.ch_q3_171_500' depends on axioms: [propext, Classical.choice, Quot.sound] -/",
        "#guard_msgs in",
        "#print axioms ch_q3_171_500",
        "",
        "end LeanCH.Fisher.Five",
    ]
    (HERE / "FiveTriangle.lean").write_text("\n".join(ls) + "\n", encoding="utf8")
    print("orbit certificate", len(certs), len(byroot), flush=True)


if __name__ == "__main__":
    make()
