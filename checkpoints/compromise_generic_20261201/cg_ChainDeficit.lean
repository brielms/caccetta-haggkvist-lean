import checkpoints.compromise_generic_20261201.cg_ParentPacking

namespace LeanCH.BR.ParentPacking
open Finset BRq2 BRq3
variable {D : CH.Digraph} {U : Finset ℕ} {q d : ℕ}

/-- Any chosen family of out-neighbours pointing to the next vertex gives
a quantitative lower bound on the total number of discarded neighbours. -/
theorem chain_deficit (free : QFree D U q) (v : ℕ → ℕ) (mem : ∀ i, v i ∈ U)
    (edge : ∀ i, i+1<q → D (v (i+1)) (v i)=true) (F : ℕ → Finset ℕ)
    (heads : ∀ i, i<q → F i ⊆ outN D U (v i))
    (dom : ∀ i, i+1<q → ∀ x ∈ F (i+1), x=v i ∨ D x (v i)=true) :
    (∑ i ∈ range q, (outN D U (v i)).card) <
      U.card + ∑ i ∈ range q, (outN D U (v i) \ F i).card := by
  have packed := selected_chain_bound free v mem edge F heads dom
  have e : (∑ i ∈ range q, (outN D U (v i) \ F i).card) +
      (∑ i ∈ range q, (F i).card) = ∑ i ∈ range q, (outN D U (v i)).card := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i hi => card_sdiff_add_card_eq_card (heads i (mem_range.mp hi)))
  omega

/-- On any directed path a→b→c in a q=3 counterexample, one of the two
arcs has a second head outside the in-neighbourhood of its first head. -/
theorem two_edges (free : QFree D U 3) (degree : ∀ y ∈ U, d ≤ (outN D U y).card)
    (size : U.card≤3*d) {a b c : ℕ} (ha : a∈U) (hb : b∈U) (hc : c∈U)
    (ab : D a b=true) (bc : D b c=true) :
    (∃ x ∈ outN D U a, x≠b ∧ D x b≠true) ∨ (∃ x ∈ outN D U b, x≠c ∧ D x c≠true) := by
  classical
  by_contra! missing
  let v := fun i : ℕ => if i=0 then c else if i=1 then b else a
  have mem (i : ℕ) : v i ∈ U := by simp only [v]; split_ifs <;> assumption
  have arc (i : ℕ) (le : i+1<3) : D (v (i+1)) (v i)=true := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact bc
    · exact ab
  have dom (i : ℕ) (le : i+1<3) (x : ℕ) (hit : x ∈ outN D U (v (i+1))) : x=v i ∨ D x (v i)=true := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact or_iff_not_imp_left.mpr (missing.2 x hit)
    · exact or_iff_not_imp_left.mpr (missing.1 x hit)
  have packed := selected_chain_bound free v mem arc (fun i => outN D U (v i)) (fun _ _ => Subset.rfl) dom
  have le := sum_le_sum (s:=range 3) (fun i _ => degree _ (mem i))
  simp only [sum_const,card_range] at le
  change 3*d≤_ at le
  omega

end LeanCH.BR.ParentPacking

/-- info: 'LeanCH.BR.ParentPacking.two_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.ParentPacking.two_edges
