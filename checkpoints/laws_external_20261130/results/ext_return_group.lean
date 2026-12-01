import checkpoints.laws_external_20261130.results.ext_return_ancestry

namespace LeanCH.BR.ExtReturnGroup
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6

/-- Pool the individual return sources over any selected first-layer set.
At most one third-layer vertex per selected first-layer vertex can return. -/
theorem pooled {D : CH.Digraph} {V H Z : Finset ℕ} {u q r a b s : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ y ∈ V, r ≤ (outN D V y).card)
    (r8 : 8 ≤ r) (rq : r ≤ q) (choices : a=1 ∨ a=2)
    (first : (bfs D V u 1).card=r) (second : (bfs D V u 2).card=r+a)
    (third : (bfs D V u 3).card ≤ r+2-a)
    (price : r ≤ ExtTriangularTargets.gain a (r-1) b) (time : b+s ≤ q)
    (ha : H ⊆ bfs D V u 1) (zn : Z ⊆ bfs D V u 3)
    (returns : ∀ z ∈ Z, ∃ x ∈ H, ∃ l, 1≤l ∧ l≤s ∧ Walk D V z x l) :
    Z.card ≤ H.card := by
  classical
  let R (x : ℕ) := Z.filter fun z => ∃ l, 1≤l ∧ l≤s ∧ Walk D V z x l
  have cover : Z ⊆ H.biUnion R := by
    intro z zm
    obtain ⟨x,xh,back⟩ := returns z zm
    exact mem_biUnion.mpr ⟨x,xh,mem_filter.mpr ⟨zm,back⟩⟩
  have count (x : ℕ) (xh : x ∈ H) : (R x).card ≤ 1 :=
    ExtReturnAncestry.single_return_source free hu degree r8 rq choices first second third price
      time (ha xh) (R x) ((filter_subset _ _).trans zn) (fun _ zr => (mem_filter.mp zr).2)
  calc
    Z.card ≤ (H.biUnion R).card := card_le_card cover
    _ ≤ ∑ x ∈ H, (R x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ H, 1 := sum_le_sum count
    _ = H.card := by simp

/-- Two successive unit rises supply an actual third-layer vertex whose
whole bounded out-ball avoids the first layer. -/
theorem exists_no_return {D : CH.Digraph} {V : Finset ℕ} {u q r b s : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ y ∈ V, r ≤ (outN D V y).card)
    (r8 : 8 ≤ r) (rq : r ≤ q) (first : (bfs D V u 1).card=r)
    (second : (bfs D V u 2).card=r+1) (third : (bfs D V u 3).card=r+1)
    (price : r ≤ ExtTriangularTargets.gain 1 (r-1) b) (time : b+s ≤ q) :
    ∃ z ∈ bfs D V u 3, ∀ x ∈ bfs D V u 1, ∀ l, 1≤l → l≤s → ¬ Walk D V z x l := by
  classical
  by_contra! allReturn
  have count := pooled (a := 1) free hu degree r8 rq (Or.inl rfl) first second (by omega)
    price time (Subset.rfl : bfs D V u 1 ⊆ _) (Subset.rfl : bfs D V u 3 ⊆ _) allReturn
  omega

#print axioms pooled
#print axioms exists_no_return
end LeanCH.BR.ExtReturnGroup
