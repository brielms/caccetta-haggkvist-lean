import checkpoints.direct_capstone.DirectCH.AlignedClosure
import checkpoints.direct_capstone.DirectCH.AlignedClosed

/-! # Signed scalar tests with an arbitrary shift

The penalty disappears when the shift is aligned. In the opposite
direction it supplies exactly the term missing from the estimate on
sign classes. Restriction to a terminal component preserves the penalty
inequality, so only strongly connected graphs need to be tested.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset

noncomputable section
namespace AlignedClosed

variable {V : Type*} [Fintype V] {q : ℕ} {D : V → V → Prop} [DecidableRel D]

/-- The penalized rank-one condition on a binary adjacency matrix. -/
def Scalar (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x : V → ℝ, (∀ i j, i ≠ j → ¬ D i j → ¬ D j i → 0 ≤ x i * x j) →
    ∀ l : ℝ, l ^ 2 + 1 ≤ (q : ℝ) * l → ∀ t : ℝ,
      0 ≤ normUsqShift q D x t + (t - l * ∑ i, x i) ^ 2 / (l * ((q : ℝ) - l))

theorem Scalar.aligned (h : Scalar q D) : AlignedScalar q D := by
  intro x pairs l hl
  simpa using h x pairs l hl (l * ∑ i, x i)

theorem scalar_unit (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (x : V → ℝ) (l t : ℝ) :
    corrected q D (fun i (_ : Unit) => x i) l (fun _ => t) =
      normUsqShift q D x t + (t - l * ∑ i, x i) ^ 2 / (l * ((q : ℝ) - l)) := by
  simp [corrected, distance, vectorNormUsqShift]

theorem scalar_of_frac [Nonempty V] (hq : 3 ≤ q) (hf : IsQFree D q)
    (prior : ∀ k, 2 ≤ k → k ≤ Fintype.card V → MSubFracCopos q k) :
    Scalar q D := by
  intro x pairs l hl t
  by_contra! bad
  have dir : t = 0 ∨ ∃ i, 0 < x i * t := by
    by_contra! opp
    let v := fun i (_ : Unit) => x i
    have gram (i j) (ne : i ≠ j) (a : ¬ D i j) (b : ¬ D j i) :
        0 ≤ ∑ k : Unit, v i k * v j k := by simpa [v] using pairs i j ne a b
    have orient : IsQFree D 2 := fun k hk le => hf k hk (by omega)
    let i : V := Classical.arbitrary V
    have sign : (∑ j ∈ outN D i, x j) * t ≤ 0 := by
      rw [sum_mul]
      exact sum_nonpos fun j _ => opp.2 j
    have high : t ^ 2 ≤ (t - (q : ℝ) * ∑ j ∈ outN D i, x j) ^ 2 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) sign,
        sq_nonneg ((q : ℝ) * ∑ j ∈ outN D i, x j)]
    apply bad.not_ge
    rw [← scalar_unit]
    exact of_large_row orient hl gram (fun _ => t) i (by simpa [row, v] using high)
  obtain ⟨S, hs, side, b, hb, neg⟩ := SignedSlice.exists_penalized_failure hq hf pairs hl dir bad
  have pos (i : S) : 0 < |x i| := by
    rcases side with p | n
    · exact abs_pos.mpr (p i i.property).ne'
    exact abs_pos.mpr (n i i.property).ne
  have card : Fintype.card S = S.card := Fintype.card_coe _
  exact neg.not_ge (DegreeProduct.clipped_of_frac (by omega) (card ▸ hs)
    (by rw [card]; exact prior _ hs (card_le_univ S)) (isQFree_subtype hf (· ∈ S)) _ pos _ hb.le)

/-- One terminal strongly connected component suffices for every shift. -/
theorem scalar_of_terminal [Nonempty V] (hf : IsQFree D 2)
    (test : ∀ S : Finset V, S.Nonempty → (∀ i ∈ S, ∀ j, D i j → j ∈ S) →
      StronglyConnected (fun i j : S => D i j) → Scalar q (fun i j : S => D i j)) :
    Scalar q D := by
  intro x pairs l hl t
  by_contra! bad
  rw [← scalar_unit] at bad
  have gram (i j) (ne : i ≠ j) (a : ¬ D i j) (b : ¬ D j i) :
      0 ≤ ∑ _ : Unit, x i * x j := by simpa using pairs i j ne a b
  obtain ⟨S, hs, close, strong, neg⟩ := strong_failure hf hl
    (v := fun i (_ : Unit) => x i) gram bad
  have sub (i j : S) (ne : i ≠ j) (a : ¬ D i j) (b : ¬ D j i) : 0 ≤ x i * x j :=
    pairs _ _ (fun e => ne (Subtype.ext e)) a b
  exact neg.not_ge (by
    rw [scalar_unit]
    exact test S hs close strong (fun i => x i) sub l hl t)

end AlignedClosed

/-- The fractional condition is equivalent to a single matrix test for
each strongly connected graph, at each admissible shift coefficient. -/
theorem frac_iff_strong_corrected {q M : ℕ} (hq : 3 ≤ q) :
    (∀ k, 2 ≤ k → k ≤ M → MSubFracCopos q k) ↔
    ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V ≤ M →
      ∀ D : V → V → Prop, ∀ [DecidableRel D], IsQFree D q → StronglyConnected D →
        AlignedClosed.Scalar q D := by
  constructor
  · intro all V _ _ bound D _ free _
    exact AlignedClosed.scalar_of_frac hq free (fun k hk le => all k hk (le.trans bound))
  intro test
  apply (frac_iff_alignedScalar hq).mpr
  intro m hm hM D _ free
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  apply AlignedClosed.Scalar.aligned
  apply AlignedClosed.scalar_of_terminal (fun k hk le => free k hk (by omega))
  intro S hs _ strong
  let _ : Nonempty S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  have bound : Fintype.card S ≤ M := by
    rw [Fintype.card_coe]
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  exact test S bound _ (isQFree_subtype free (· ∈ S)) strong

end
end LeanCH.DirectCapstone
