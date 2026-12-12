import checkpoints.direct_capstone.DirectCH.PathLocal

/-! # The cubic threshold for a weighted outgoing fraction

At a least failure for a fraction α, induction supplies matching
ratio 1-α in each row up to its own margin. The two-price bound
makes the sum of the margins nonpositive when the cubic is nonnegative.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E F S U : Finset (V × V)}

variable {w : V → ℝ} {α : ℝ}

def cubic (α : ℝ) := 2 * α ^ 3 - 7 * α ^ 2 + 8 * α - 2

/-- The raw inequality before using the sign of the cubic. -/
theorem margin_bound (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (ha : 0 ≤ α) (lt : α < 1)
    (lower : ∀ i, 0 ≤ margin D w α i) (kids : Children D w α) :
    cubic α * distinctMass w +
      2 * (1 - α + (1 - α) ^ 2) * budget w (margin D w α) ≤ 0 := by
  have t := ratio hf nn (sub_nonneg.mpr lt.le) (child_ratio hf nn ha lower kids)
  rw [gap_mass hf, total_margin] at t
  rw [total_margin, cubic]
  linarith only [t]

theorem small_of_children [Nonempty V] (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ α) (lt : α < 1) (sign : 0 ≤ cubic α) (kids : Children D w α) :
    ∃ i, (∑ j ∈ outN D i, w j) ≤ α * ((∑ j, w j) - w i) := by
  by_contra! bad
  have pos : ∃ i, 0 < w i := by
    by_contra! neg
    have zero (i) := le_antisymm (neg i) (nn i)
    obtain ⟨i⟩ := ‹Nonempty V›
    simpa [zero] using bad i
  have strict (i) : 0 < margin D w α i := sub_pos.mpr (bad i)
  have b : 0 < budget w (margin D w α) := by
    obtain ⟨i, hi⟩ := pos
    exact sum_pos' (fun j _ => mul_nonneg (nn j) (strict j).le)
      ⟨i, mem_univ _, mul_pos hi (strict i)⟩
  have factor := add_pos_of_pos_of_nonneg (sub_pos.mpr lt) (sq_nonneg (1 - α))
  exact (margin_bound hf nn ha lt (fun i => (strict i).le) kids).not_gt
    (add_pos_of_nonneg_of_pos (mul_nonneg sign (distinct_nonneg nn))
      (mul_pos (mul_pos two_pos factor) b))

private lemma on_set {T : Finset V} (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (i : T) :
    let G := fun a b : T => D a.1 b.1
    (∑ j ∈ outN G i, w j.1) = ∑ j ∈ outN D i.1 ∩ T, w j := by
  dsimp only
  refine sum_bij (fun j _ => j.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro j hj
    have e := mem_outN.mp hj
    exact mem_inter.mpr ⟨mem_outN.mpr e, j.2⟩
  intro j hj
  obtain ⟨ij, ht⟩ := mem_inter.mp hj
  have e := mem_outN.mp ij
  exact ⟨⟨j, ht⟩, mem_outN.mpr e, rfl⟩

/-- A weighted version with the weight of the vertex itself removed.
No degree hypotheses in the opposite direction are needed. -/
theorem weighted_cubic [Nonempty V] (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ α) (lt : α < 1) (sign : 0 ≤ cubic α) :
    ∃ i, (∑ j ∈ outN D i, w j) ≤ α * ((∑ j, w j) - w i) := by
  induction n : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    refine small_of_children hf nn ha lt sign ?_
    intro T ne small
    let G := fun i j : T => D i.1 j.1
    let _ : Nonempty T := ⟨⟨ne.choose, ne.choose_spec⟩⟩
    have free : IsQFree G 3 := isQFree_subtype hf (· ∈ T)
    obtain ⟨i, le⟩ := ih T.card (small.trans_eq n) free (fun i : T => nn i.1) (Fintype.card_coe T)
    refine ⟨i.1, i.2, ?_⟩
    rw [← on_set D w i, sum_subtype T (p := fun j => j ∈ T) (fun _ => Iff.rfl) w]
    exact le

theorem weighted_342702 [Nonempty V] (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) :
    ∃ i, 500000 * (∑ j ∈ outN D i, w j) ≤ 171351 * ((∑ j, w j) - w i) := by
  obtain ⟨i, low⟩ := weighted_cubic (α := 171351 / 500000) hf nn
    (by norm_num) (by norm_num) (by norm_num [cubic])
  exact ⟨i, by linarith only [low]⟩

end
end LeanCH.DirectCapstone.PathPrune
