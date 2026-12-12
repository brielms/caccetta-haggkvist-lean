import checkpoints.direct_capstone.DirectCH.PathRatio

/-! # Induction inside a successor set

Write α for an upper bound on a smallest outgoing fraction in every
smaller induced graph. A subset T of one row reaches, outside that
row, at least (1-α) times its weight less the excess at the root.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E F S U : Finset (V × V)}

variable {w : V → ℝ} {α : ℝ} {T : Finset V}

def margin (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (α : ℝ) (i : V) :=
  (∑ j ∈ outN D i, w j) - α * ((∑ j, w j) - w i)

def Children (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (α : ℝ) : Prop :=
  ∀ T : Finset V, T.Nonempty → T.card < Fintype.card V →
    ∃ j ∈ T, (∑ k ∈ outN D j ∩ T, w k) ≤ α * ((∑ k ∈ T, w k) - w j)

private lemma leave (hf : IsQFree D 3) (st : T ⊆ outN D i) (hj : j ∈ T) :
    outN D j \ T ⊆ (outN D i \ T) ∪ reached D i T := by
  intro k hk
  obtain ⟨jk, kt⟩ := mem_sdiff.mp hk
  by_cases ik : k ∈ outN D i
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ik, kt⟩)
  have a := mem_outN.mp (st hj)
  have b := mem_outN.mp jk
  refine mem_union_right _ (reach_mem.mpr
    ⟨mem_gaps.mpr ⟨?_, fun h => ik (mem_outN.mpr h), isQFree_no_tri le_rfl hf a b⟩, j, hj, b⟩)
  intro e
  subst k
  exact isQFree_asym (by decide) hf a b

theorem leave_mass (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (st : T ⊆ outN D i) (hj : j ∈ T) :
    (∑ k ∈ outN D j, w k) + (∑ k ∈ T, w k) ≤
      (∑ k ∈ outN D j ∩ T, w k) + (∑ k ∈ outN D i, w k) + ∑ k ∈ reached D i T, w k := by
  have dis : Disjoint (outN D i \ T) (reached D i T) := by
    apply disjoint_left.mpr
    intro k hk h
    exact (mem_gaps.mp (reach_mem.mp h).1).2.1 (mem_outN.mp (mem_sdiff.mp hk).1)
  have bound := sum_le_sum_of_subset_of_nonneg (leave hf st hj) (fun k _ _ => nn k)
  rw [sum_union dis] at bound
  linarith only [bound, sum_inter_add_sum_sdiff (outN D j) T w, sum_sdiff (f := w) st]

theorem child_ratio (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (ha : 0 ≤ α)
    (lower : ∀ i, 0 ≤ margin D w α i) (kids : Children D w α) (i : V)
    (T : Finset V) (st : T ⊆ outN D i) :
    (1 - α) * (∑ j ∈ T, w j) ≤ (∑ j ∈ reached D i T, w j) + margin D w α i := by
  rcases T.eq_empty_or_nonempty with rfl | ne
  · simpa [reached] using lower i
  have miss : i ∉ T := fun h => isQFree_irrefl (by decide) hf i (mem_outN.mp (st h))
  obtain ⟨j, hj, small⟩ := kids T ne (card_lt_univ_of_notMem miss)
  have lj := lower j
  unfold margin at lj ⊢
  linarith only [leave_mass hf nn st hj, small, lj, mul_nonneg ha (nn i)]

theorem total_margin (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (α : ℝ) :
    budget w (margin D w α) = pairMass w (arrows D) - α * distinctMass w := by
  rw [budget, arc_rows, distinctMass, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold margin
  ring

end
end LeanCH.DirectCapstone.PathPrune
