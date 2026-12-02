"""Emit a kernel-verified sparse lookup for the dot products of a square certificate."""
from collections import defaultdict

from emit_budget_case import lookup_tree


def fin_cases(size, body, conclusion):
    lines=[conclusion]
    lines.extend(f"  | ⟨{i},_⟩ => {body(i)}" for i in range(size))
    lines.append(f"  | ⟨n+{size},h⟩ => by omega")
    return lines


def cache_source(cert):
    by_pair=defaultdict(list)
    for (a,b,ab),w,m in cert["squares"]:
        by_pair[12*a+3*b+ab].append((m,w))
    lines=["set_option maxRecDepth 16384", "set_option maxHeartbeats 0", ""]
    rows_by_pair={}
    for p,terms in sorted(by_pair.items()):
        rows=[]
        for x in range(36):
            row=[(y,sum(m*w[x]*w[y] for m,w in terms)) for y in range(36)]
            nonzero=[(y,f"({v} : Int)") for y,v in row if v]
            if nonzero:
                lines += [f"private def g{p}_{x} (code : Nat) : Int :=", "  "+lookup_tree(nonzero),""]
                rows.append(x)
        rows_by_pair[p]=rows
        lines.append(f"private def pair{p} (x y : Nat) : Int := match x with")
        lines.extend(f"  | {x} => g{p}_{x} y" for x in rows)
        lines+=["  | _ => 0",""]
    lines.append("private def entry (p x y : Nat) : Int := match p with")
    lines.extend(f"  | {p} => pair{p} x y" for p in sorted(by_pair))
    lines+=["  | _ => 0",""]
    for p in sorted(by_pair):
        for x in range(36):
            lines+=[f"private theorem ok{p}_{x} : ∀ y : Fin 36, entry {p} {x} y.val = gram {p} {x} y.val := by decide +kernel"]
        lines+=fin_cases(36,lambda i:f"ok{p}_{i}",
            f"private theorem ok{p} : ∀ x y : Fin 36, entry {p} x.val y.val = gram {p} x.val y.val")
    for p in range(48):
        if p not in by_pair:
            lines.append(f"private theorem ok{p} (x y : Fin 36) : entry {p} x.val y.val = gram {p} x.val y.val := rfl")
    lines+=fin_cases(48,lambda i:f"ok{i}",
        "private theorem exactEntry : ∀ (p : Fin 48) (x y : Fin 36), entry p.val x.val y.val = gram p.val x.val y.val")
    lines+=["","def cachedGram : Gram := fun p x y =>",
        "  if p < 48 ∧ x < 36 ∧ y < 36 then entry p x y else gram p x y","",
        "theorem cachedGram_eq : cachedGram = gram := by","  funext p x y","  unfold cachedGram",
        "  split","  · rename_i h","    exact exactEntry ⟨p,h.1⟩ ⟨x,h.2.1⟩ ⟨y,h.2.2⟩","  · rfl","",
        "def cachedScore := netScore shape weights cachedGram","",
        "theorem cachedScore_eq : cachedScore = score := by rw [cachedScore,cachedGram_eq]; rfl",""]
    return "\n".join(lines)
