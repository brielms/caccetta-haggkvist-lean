import LeanCH.BR.BRq3Base

namespace LeanCH.BR.ParentPacking
open Finset BRq2 BRq3
variable {D : CH.Digraph} {U : Finset ℕ} {q d : ℕ}

/-- In any directed chain of q vertices, select heads of each vertex that also send
to the next vertex along the chain, allowing the next vertex itself. At the last
vertex any heads can be selected. These sets are disjoint and omit the first vertex. -/
theorem selected_chain_bound (free : QFree D U q) (v : ℕ → ℕ) (mem : ∀ i, v i ∈ U)
    (edge : ∀ i, i+1<q → D (v (i+1)) (v i)=true) (O : ℕ → Finset ℕ)
    (heads : ∀ i, i<q → O i ⊆ outN D U (v i))
    (dom : ∀ i, i+1<q → ∀ x ∈ O (i+1), x=v i ∨ D x (v i)=true) :
    (∑ i ∈ range q, (O i).card) < U.card := by
  have chain (i k : ℕ) (bound : i+k<q) : Walk D U (v (i+k)) (v i) k := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact .step (mem _) (edge _ bound) (ih (by omega))
  have down (i j : ℕ) (le : i≤j) (bound : j<q) : Walk D U (v j) (v i) (j-i) := by
    simpa only [Nat.add_sub_of_le le] using chain i (j-i) (by omega)
  have apart {i j : ℕ} (ij : i<j) (jq : j<q) : Disjoint (O i) (O j) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    apply disjoint_left.mpr
    intro x xi xj
    have arc := mem_outN.mp (heads i (by omega) xi)
    have last := (down i k (by omega) (by omega)).snoc arc.1 arc.2
    rcases dom k jq x xj with rfl | hit
    · exact free _ _ (by omega) (by omega) last
    · exact free _ _ (by omega) (by omega) (last.snoc (mem k) hit)
  have pair : (range q : Set ℕ).PairwiseDisjoint O := by
    intro i hi j hj diff
    rcases lt_or_gt_of_ne diff with h|h
    · exact apart h (mem_range.mp hj)
    · exact (apart h (mem_range.mp hi)).symm
  have sub : (range q).biUnion O ⊆ U.erase (v (q-1)) := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    have arc := mem_outN.mp (heads i (mem_range.mp hi) xi)
    apply mem_erase.mpr
    refine ⟨?_,arc.1⟩
    rintro rfl
    have iq := mem_range.mp hi
    exact free _ _ (by omega) (by omega) ((down i (q-1) (by omega) (by omega)).snoc (mem _) arc.2)
  have card := card_le_card sub
  rw [card_biUnion pair,card_erase_of_mem (mem _)] at card
  have pos := card_pos.mpr (show U.Nonempty from ⟨_,mem 0⟩)
  change (∑ i ∈ range q, (O i).card) < U.card
  omega

/-- Counting along a backwards chain only uses domination at its successive edges.
The individual outdegrees may differ. -/
theorem chain_bound (free : QFree D U q) (v : ℕ → ℕ) (mem : ∀ i, v i ∈ U)
    (edge : ∀ i, D (v (i+1)) (v i) = true)
    (dom : ∀ i, i+1<q → ∀ x ∈ outN D U (v (i+1)), x=v i ∨ D x (v i)=true) :
    (∑ i ∈ range q, (outN D U (v i)).card) < U.card :=
  selected_chain_bound free v mem (fun i _ => edge i) (fun i => outN D U (v i)) (fun _ _ => Subset.rfl) dom

/-- The exact CH bound for any minimum outdegree and any cutoff on carriers
where each vertex has a parent whose other out-neighbours point to the vertex. -/
theorem bound_of_parents (live : U.Nonempty) (free : QFree D U q)
    (degree : ∀ y ∈ U, d ≤ (outN D U y).card)
    (parents : ∀ y ∈ U, ∃ p ∈ U, D p y=true ∧ ∀ x ∈ outN D U p, x=y ∨ D x y=true) :
    q*d < U.card := by
  classical
  obtain ⟨z,hz⟩ := live
  choose p hp edge dom using parents
  let next : U → U := fun y => ⟨p y y.property,hp y y.property⟩
  let v : ℕ → U := fun i => Nat.rec (motive := fun _ => U) ⟨z,hz⟩ (fun _ y => next y) i
  have score := chain_bound free (fun i => (v i).val) (fun i => (v i).property)
    (fun i => edge (v i) (v i).property) (fun i _ => dom (v i) (v i).property)
  have le := sum_le_sum (s:=range q) (fun i _ => degree (v i) (v i).property)
  simp only [sum_const,card_range] at le
  exact le.trans_lt score

end LeanCH.BR.ParentPacking

/-- info: 'LeanCH.BR.ParentPacking.bound_of_parents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.ParentPacking.bound_of_parents
