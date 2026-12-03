import checkpoints.flag_sos_20261202.FlagSOSBase
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases

/-!
# Generic Inductive Canonicalization Engine for Triangle-Free Oriented Graphs

Proves that every `FinDigraph (k + 1)` satisfying `TriFree` is isomorphic to a canonical
representative in a finite lookup table `tgtTree`, given:
  1. every `FinDigraph k` satisfying `TriFree` is isomorphic to some entry in `srcTree`, and
  2. for every `(idx, ext)` with `idx < srcLen` and `ext < 3 ^ k`, either the one-vertex
     extension contains a directed triangle through the new vertex `k`, or an explicit
     packed permutation maps it to an entry in `tgtTree`.

Everything is checked by pure kernel reduction (`decide`, zero `native_decide`) in
`O(log M)` per lookup via binary lookup trees `BinTree`.
-/

namespace LeanCH.FlagSOS

/-- Balanced binary lookup tree indexed by the bits of a `Nat` (LSB first). -/
inductive BinTree (α : Type) where
  | leaf (v : α) : BinTree α
  | node (l r : BinTree α) : BinTree α

/-- `O(depth)` pure-kernel lookup in a `BinTree`. -/
def BinTree.get {α : Type} : BinTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx => if idx &&& 1 == 0 then l.get (idx >>> 1) else r.get (idx >>> 1)

/-- Read edge `(i → j)` from a `k`-vertex adjacency bitmask `m`. -/
def maskEdge (k m i j : Nat) : Bool :=
  ((m >>> (k * i + j)) &&& 1) == 1

/-- Construct a `FinDigraph k` from its adjacency bitmask `m`. -/
def ofMask (k m : Nat) : FinDigraph k :=
  ⟨fun i j => maskEdge k m i.val j.val⟩

/-- Restrict a `(k + 1)`-vertex digraph to its first `k` vertices. -/
def restrictDigraph {k : Nat} (H : FinDigraph (k + 1)) : FinDigraph k :=
  ⟨fun i j => H.adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩⟩

lemma restrictDigraph_triFree {k : Nat} {H : FinDigraph (k + 1)} (h : H.TriFree) :
    (restrictDigraph H).TriFree :=
  ⟨fun i => h.1 ⟨i.val, by omega⟩,
   fun i j hij => h.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij,
   fun i j l hij hjl => h.2.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ hij hjl⟩

lemma FinDigraph.TriFree.permute {N : Nat} {H : FinDigraph N} (h : H.TriFree)
    (π : Equiv.Perm (Fin N)) : (H.permute π).TriFree :=
  ⟨fun i => h.1 (π i),
   fun i j hij => h.2.1 (π i) (π j) hij,
   fun i j l hij hjl => h.2.2 (π i) (π j) (π l) hij hjl⟩

/-- Extend a permutation of `Fin k` to `Fin (k + 1)` by fixing vertex `k`. -/
def extendPerm {k : Nat} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun i := if h : i.val < k then ⟨(π ⟨i.val, h⟩).val, by omega⟩ else ⟨k, by omega⟩
  invFun i := if h : i.val < k then ⟨(π.symm ⟨i.val, h⟩).val, by omega⟩ else ⟨k, by omega⟩
  left_inv i := by
    by_cases h : i.val < k
    · have hlt : (π ⟨i.val, h⟩).val < k := (π ⟨i.val, h⟩).isLt
      simp only [h, ↓reduceDIte, hlt]
      apply Fin.ext; dsimp
      have := π.symm_apply_apply ⟨i.val, h⟩
      exact congrArg Fin.val this
    · have hnk : ¬ (k < k) := lt_irrefl k
      simp only [h, ↓reduceDIte, hnk]
      apply Fin.ext; dsimp; omega
  right_inv i := by
    by_cases h : i.val < k
    · have hlt : (π.symm ⟨i.val, h⟩).val < k := (π.symm ⟨i.val, h⟩).isLt
      simp only [h, ↓reduceDIte, hlt]
      apply Fin.ext; dsimp
      have := π.apply_symm_apply ⟨i.val, h⟩
      exact congrArg Fin.val this
    · have hnk : ¬ (k < k) := lt_irrefl k
      simp only [h, ↓reduceDIte, hnk]
      apply Fin.ext; dsimp; omega

lemma restrict_permute_extendPerm {k : Nat} (H : FinDigraph (k + 1)) (π : Equiv.Perm (Fin k)) :
    restrictDigraph (H.permute (extendPerm π)) = (restrictDigraph H).permute π := by
  ext i j
  simp [restrictDigraph, FinDigraph.permute, extendPerm]

/-- Encode an oriented edge pair `(a, b)` into `{0, 1, 2}`. -/
def edgeTrit (a b : Bool) : Nat :=
  if a then 1 else if b then 2 else 0

lemma edgeTrit_lt_three (a b : Bool) : edgeTrit a b < 3 := by
  cases a <;> cases b <;> decide

/-- Auxiliary base-3 encoding of the edges between `{0..i-1}` and vertex `k`. -/
def extCodeAux {k : Nat} (H : FinDigraph (k + 1)) : (i : Nat) → i ≤ k → Nat
  | 0, _ => 0
  | i + 1, hi =>
      extCodeAux H i (by omega) +
      3 ^ i * edgeTrit (H.adj ⟨i, by omega⟩ ⟨k, by omega⟩)
                       (H.adj ⟨k, by omega⟩ ⟨i, by omega⟩)

/-- Base-3 encoding of all `k` edge orientations between `{0..k-1}` and vertex `k`. -/
def extCodeOf {k : Nat} (H : FinDigraph (k + 1)) : Nat :=
  extCodeAux H k (le_refl k)

lemma extCodeAux_lt {k : Nat} (H : FinDigraph (k + 1)) (i : Nat) (hi : i ≤ k) :
    extCodeAux H i hi < 3 ^ i := by
  induction i with
  | zero => simp [extCodeAux]
  | succ i ih =>
    unfold extCodeAux
    have h1 := ih (by omega)
    have h2 := edgeTrit_lt_three (H.adj ⟨i, by omega⟩ ⟨k, by omega⟩) (H.adj ⟨k, by omega⟩ ⟨i, by omega⟩)
    have h3 : 3 ^ (i + 1) = 3 ^ i + 3 ^ i * 2 := by ring
    nlinarith

lemma extCodeOf_lt {k : Nat} (H : FinDigraph (k + 1)) : extCodeOf H < 3 ^ k :=
  extCodeAux_lt H k (le_refl k)

lemma extCodeAux_digit {k : Nat} (H : FinDigraph (k + 1)) :
    ∀ (i : Nat) (hi : i ≤ k) (j : Nat) (hj : j < i),
      (extCodeAux H i hi / 3 ^ j) % 3 =
      edgeTrit (H.adj ⟨j, by omega⟩ ⟨k, by omega⟩) (H.adj ⟨k, by omega⟩ ⟨j, by omega⟩) := by
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro hi j hj
    unfold extCodeAux
    have hpos : 0 < 3 ^ j := by positivity
    by_cases hji : j < i
    · have hpow : 3 ^ i = 3 ^ j * (3 * 3 ^ (i - j - 1)) := by
        have : j + (1 + (i - j - 1)) = i := by omega
        calc 3 ^ i = 3 ^ (j + (1 + (i - j - 1))) := by rw [this]
          _ = 3 ^ j * (3 * 3 ^ (i - j - 1)) := by rw [pow_add, pow_add, pow_one]
      have hdiv : (extCodeAux H i (by omega) +
          3 ^ i * edgeTrit (H.adj ⟨i, by omega⟩ ⟨k, by omega⟩)
                           (H.adj ⟨k, by omega⟩ ⟨i, by omega⟩)) / 3 ^ j =
          extCodeAux H i (by omega) / 3 ^ j +
          3 * (3 ^ (i - j - 1) * edgeTrit (H.adj ⟨i, by omega⟩ ⟨k, by omega⟩)
                                          (H.adj ⟨k, by omega⟩ ⟨i, by omega⟩)) := by
        rw [hpow, mul_assoc, mul_comm (3 ^ j), Nat.add_mul_div_right _ _ hpos]
        ring
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih (by omega) j hji
    · have hjeq : j = i := by omega
      subst hjeq
      have hlt : extCodeAux H j (by omega) < 3 ^ j := extCodeAux_lt H j (by omega)
      have hdiv : (extCodeAux H j (by omega) +
          3 ^ j * edgeTrit (H.adj ⟨j, by omega⟩ ⟨k, by omega⟩)
                           (H.adj ⟨k, by omega⟩ ⟨j, by omega⟩)) / 3 ^ j =
          edgeTrit (H.adj ⟨j, by omega⟩ ⟨k, by omega⟩)
                   (H.adj ⟨k, by omega⟩ ⟨j, by omega⟩) := by
        rw [mul_comm (3 ^ j), Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hdiv]
      exact Nat.mod_eq_of_lt (edgeTrit_lt_three _ _)

/-- Edge predicate of the one-vertex extension of `k`-vertex mask `m` by base-3 code `ext`. -/
def extEdge (k m ext i j : Nat) : Bool :=
  if i < k then
    if j < k then maskEdge k m i j
    else if j == k then (ext / 3 ^ i) % 3 == 1
    else false
  else if i == k then
    if j < k then (ext / 3 ^ j) % 3 == 2
    else false
  else false

/-- A `FinDigraph (k + 1)` built by extending `m` with `ext`. -/
def ofExt (k m ext : Nat) : FinDigraph (k + 1) :=
  ⟨fun i j => extEdge k m ext i.val j.val⟩

/-- Every triangle-free `H : FinDigraph (k + 1)` whose restriction equals `ofMask k m`
is equal to `ofExt k m (extCodeOf H)`. -/
theorem eq_ofExt_of_restrict {k : Nat} (H : FinDigraph (k + 1)) (h : H.TriFree)
    (m : Nat) (hres : restrictDigraph H = ofMask k m) :
    H = ofExt k m (extCodeOf H) := by
  ext i j
  change H.adj i j = extEdge k m (extCodeOf H) i.val j.val
  unfold extEdge
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · simp only [hi, ↓reduceIte, hj]
      have hsub := congrArg (fun D => D.adj ⟨i.val, hi⟩ ⟨j.val, hj⟩) hres
      simpa [restrictDigraph, ofMask] using hsub
    · have hjk : j.val = k := by omega
      simp only [hi, ↓reduceIte, hjk, lt_irrefl, beq_self_eq_true]
      have hdig := extCodeAux_digit H k (le_refl k) i.val hi
      change (extCodeOf H / 3 ^ i.val) % 3 = _ at hdig
      rw [hdig]
      have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk
      have hi_eq : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
      rw [hj_eq, hi_eq]
      cases h1 : H.adj i ⟨k, by omega⟩ with
      | true => simp [edgeTrit]
      | false =>
        cases h2 : H.adj ⟨k, by omega⟩ i with
        | true => simp [edgeTrit]
        | false => simp [edgeTrit]
  · have hik : i.val = k := by omega
    by_cases hj : j.val < k
    · simp only [hik, lt_irrefl, ↓reduceIte, beq_self_eq_true, hj]
      have hdig := extCodeAux_digit H k (le_refl k) j.val hj
      change (extCodeOf H / 3 ^ j.val) % 3 = _ at hdig
      rw [hdig]
      have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik
      have hj_eq : (⟨j.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
      rw [hi_eq, hj_eq]
      cases h2 : H.adj ⟨k, by omega⟩ j with
      | true =>
        have h1 : H.adj j ⟨k, by omega⟩ = false := h.2.1 _ _ h2
        simp [edgeTrit, h1]
      | false =>
        cases h1 : H.adj j ⟨k, by omega⟩ with
        | true => simp [edgeTrit]
        | false => simp [edgeTrit]
    · have hjk : j.val = k := by omega
      simp only [hik, hjk, lt_irrefl, ↓reduceIte, beq_self_eq_true]
      have heq : i = j := Fin.ext (by omega)
      rw [heq]
      exact h.1 j

/-- Extract 3-bit digit `i` from a packed permutation `p`. -/
def permAt (p i : Nat) : Nat := (p >>> (3 * i)) &&& 7

/-- Check whether `p` encodes a valid permutation of `Fin n`. -/
def isPerm (n p : Nat) : Bool :=
  (List.range n).all (fun i => decide (permAt p i < n)) &&
  (List.range n).all (fun i => (List.range n).all (fun j =>
    (permAt p i == permAt p j) == (i == j)))

/-- Check whether `p` is an isomorphism `(ofExt k m ext).permute p = ofMask (k + 1) target`. -/
def checkIsoExt (k m ext target p : Nat) : Bool :=
  isPerm (k + 1) p &&
  (List.range (k + 1)).all (fun i => (List.range (k + 1)).all (fun j =>
    extEdge k m ext (permAt p i) (permAt p j) == maskEdge (k + 1) target i j))

/-- Check whether `ofExt k m ext` has a directed triangle through vertex `k`. -/
def hasTriAtLast (k m ext : Nat) : Bool :=
  (List.range k).any (fun i => (List.range k).any (fun j =>
    extEdge k m ext k i && maskEdge k m i j && extEdge k m ext j k))

lemma not_triFree_of_hasTriAtLast {k m ext : Nat} (h : hasTriAtLast k m ext = true) :
    ¬ (ofExt k m ext).TriFree := by
  intro htf
  unfold hasTriAtLast at h
  rw [List.any_eq_true] at h
  rcases h with ⟨i, hi_mem, h2⟩
  rw [List.mem_range] at hi_mem
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨j, hj_mem, h3⟩
  rw [List.mem_range] at hj_mem
  simp only [Bool.and_eq_true] at h3
  rcases h3 with ⟨⟨hki, hij⟩, hjk⟩
  have h1' : (ofExt k m ext).adj ⟨k, by omega⟩ ⟨i, by omega⟩ = true := hki
  have h2' : (ofExt k m ext).adj ⟨i, by omega⟩ ⟨j, by omega⟩ = true := by
    simp [ofExt, extEdge, hi_mem, hj_mem, hij]
  have h3' : (ofExt k m ext).adj ⟨j, by omega⟩ ⟨k, by omega⟩ = true := hjk
  have hfalse := htf.2.2 ⟨k, by omega⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ h1' h2'
  rw [h3'] at hfalse
  exact Bool.noConfusion hfalse

lemma perm_of_checkIsoExt {k m ext target p : Nat}
    (h : checkIsoExt k m ext target p = true) :
    ∃ π : Equiv.Perm (Fin (k + 1)), (ofExt k m ext).permute π = ofMask (k + 1) target := by
  unfold checkIsoExt isPerm at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨hlt, hinj⟩, hedges⟩
  let f : Fin (k + 1) → Fin (k + 1) := fun i =>
    ⟨permAt p i.val, of_decide_eq_true (hlt i.val i.isLt)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : permAt p a.val = permAt p b.val := congrArg Fin.val hab
    have h1 := hinj a.val a.isLt b.val b.isLt
    simp only [hval, beq_self_eq_true, beq_iff_eq] at h1
    exact Fin.ext (beq_iff_eq.mp h1.symm)
  let π : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, ?_⟩
  ext i j
  have h1 := hedges i.val i.isLt j.val j.isLt
  simp only [beq_iff_eq] at h1
  exact h1

/-- Check one extension witness `(tidx, p)` (`p = 0` means triangle, otherwise iso to `tgtTree.get tidx`). -/
def checkExtPair (k m : Nat) (tgtTree : BinTree Nat) (tgtLen ext : Nat) (w : Nat × Nat) : Bool :=
  if w.2 == 0 then
    hasTriAtLast k m ext
  else
    decide (w.1 < tgtLen) && checkIsoExt k m ext (tgtTree.get w.1) w.2

/-- Inductive layer step: lifts canonical completeness from `k` vertices to `k + 1` vertices. -/
theorem layer_step {k srcLen tgtLen : Nat}
    (srcTree tgtTree : BinTree Nat) (wit : Nat → Nat → Nat × Nat)
    (hcheck : ∀ idx < srcLen, ∀ ext < 3 ^ k,
      checkExtPair k (srcTree.get idx) tgtTree tgtLen ext (wit idx ext) = true)
    (hprev : ∀ H : FinDigraph k, H.TriFree →
      ∃ idx < srcLen, ∃ π : Equiv.Perm (Fin k), H.permute π = ofMask k (srcTree.get idx)) :
    ∀ H : FinDigraph (k + 1), H.TriFree →
      ∃ tidx < tgtLen, ∃ π : Equiv.Perm (Fin (k + 1)),
        H.permute π = ofMask (k + 1) (tgtTree.get tidx) := by
  intro H hH
  obtain ⟨idx, hidx, π0, hπ0⟩ := hprev (restrictDigraph H) (restrictDigraph_triFree hH)
  let π1 : Equiv.Perm (Fin (k + 1)) := extendPerm π0
  let H1 : FinDigraph (k + 1) := H.permute π1
  have hH1 : H1.TriFree := hH.permute π1
  have hres1 : restrictDigraph H1 = ofMask k (srcTree.get idx) := by
    rw [restrict_permute_extendPerm, hπ0]
  have hEq : H1 = ofExt k (srcTree.get idx) (extCodeOf H1) :=
    eq_ofExt_of_restrict H1 hH1 (srcTree.get idx) hres1
  have hc := hcheck idx hidx (extCodeOf H1) (extCodeOf_lt H1)
  unfold checkExtPair at hc
  cases hp : (wit idx (extCodeOf H1)).2 with
  | zero =>
    simp only [hp, beq_self_eq_true, ↓reduceIte] at hc
    rw [hEq] at hH1
    exact absurd hH1 (not_triFree_of_hasTriAtLast hc)
  | succ n =>
    simp only [hp, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hc
    rcases hc with ⟨htidx, hiso⟩
    obtain ⟨π2, hπ2⟩ := perm_of_checkIsoExt hiso
    refine ⟨(wit idx (extCodeOf H1)).1, of_decide_eq_true htidx, π1 * π2, ?_⟩
    calc H.permute (π1 * π2) = H1.permute π2 := (FinDigraph.permute_permute H π1 π2).symm
      _ = (ofExt k (srcTree.get idx) (extCodeOf H1)).permute π2 := congrArg (fun D => D.permute π2) hEq
      _ = ofMask (k + 1) (tgtTree.get (wit idx (extCodeOf H1)).1) := hπ2

/-- Base case `k = 1`: every loopless 1-vertex digraph equals `ofMask 1 0`. -/
theorem triFree1_eq_mask0 (H : FinDigraph 1) (h : H.TriFree) :
    ∃ idx < 1, ∃ π : Equiv.Perm (Fin 1), H.permute π = ofMask 1 ((BinTree.leaf 0).get idx) := by
  refine ⟨0, by omega, 1, ?_⟩
  ext i j
  have hi : i = 0 := Fin.eq_zero i
  have hj : j = 0 := Fin.eq_zero j
  subst hi; subst hj
  simpa [FinDigraph.permute, ofMask, maskEdge, BinTree.get] using h.1 0

/-- Helper to turn a `List.all` boolean check over `List.range n` into a `∀ i < n` statement. -/
lemma forall_lt_of_range_all {n : Nat} {P : Nat → Bool}
    (h : (List.range n).all P = true) : ∀ i < n, P i = true := by
  intro i hi
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

end LeanCH.FlagSOS
