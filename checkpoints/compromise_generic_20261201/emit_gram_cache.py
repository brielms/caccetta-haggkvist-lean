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


def emit_blocks(cert,colors,write,generic,module):
    families=defaultdict(list)
    for (a,b,m),vec,k in cert["squares"]:
        assert k>=0 and len(vec)==9*colors
        families[(colors*a+b)*3+m].append((k,vec))
    for p,fs in sorted(families.items()):
        active=[i for i in range(9*colors) if any(w[i] for _,w in fs)]
        K=len(active)+1
        idx=lookup_tree([(i,f"⟨{j},by decide⟩") for j,i in enumerate(active,1)])
        gram=[[sum(k*w[i]*w[j] for k,w in fs) for j in active] for i in active]
        dat=[f"def idx (code : Nat) : Fin {K} := {idx}"]
        for i,row in enumerate(gram,1):
            es=[(j,f"({val}:Int)") for j,val in enumerate(row,1) if val]
            dat.append(f"private def g{i} (code : Nat) : Int := "+lookup_tree(es))
        dat += ["def table (x y : Nat) : Int := match x with",
                *[f"  | {i} => g{i} y" for i in range(1,K)],"  | _ => 0",
                "def value (x y : Nat) := table (idx x).val (idx y).val"]
        write(f"g{p}",[generic],dat,f".G{p}")
        proof=[]
        for j,(_,w) in enumerate(fs):
            es=[(t,f"({w[i]}:Int)") for t,i in enumerate(active,1) if w[i]]
            proof.append(f"private def f{j} (code : Nat) : Int := "+lookup_tree(es))
        proof+=["def factors : Factors := ["+",".join(f"({k},f{j})" for j,(k,_) in enumerate(fs))+"]"]
        for x in range(K):
            proof.append(f"private theorem row{x} : ∀ y : Fin {K}, table {x} y.val = dot factors {x} y.val := by decide +kernel")
        proof+=fin_cases(K,lambda i:f"row{i}",f"private theorem rows : ∀ x y : Fin {K}, table x.val y.val=dot factors x.val y.val")
        proof+=["theorem exactValue (x y : Nat) : value x y = dot factors (idx x).val (idx y).val := rows (idx x) (idx y)"]
        write(f"proof{p}",[f"{module}.g{p}"],proof,f".G{p}")
    pair_ids=sorted(families)
    return pair_ids
