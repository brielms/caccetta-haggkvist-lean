import checkpoints.direct_capstone.DirectCH.RowChoice

/-! # Switching mandatory rows and a simultaneous price obstruction -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

variable {i : V}

/-- A mandatory shifted row cannot have positive Seymour slack anywhere
in the closed cone. Add a large multiple of that price to a strict one
and change only this row. -/
theorem Core.lock (C : Core D S) (hi : i ∈ S)
    (nn : ∀ j, 0 ≤ (pick D S *ᵥ x) j) : (game D 1 *ᵥ x) i ≤ 0 := by
  by_contra! gt
  have px := C.nonneg x nn
  obtain ⟨w, pw, hw⟩ := C.live
  let a := max 0 (-(game D 1 *ᵥ w) i / (game D 1 *ᵥ x) i) + 1
  have ap : 0 < a := (le_max_left _ _).trans_lt (lt_add_one _)
  apply (card_erase_lt_of_mem hi).not_ge
  apply C.fewest
  refine ⟨w + a • x, fun j => add_pos_of_pos_of_nonneg (pw j) (mul_nonneg ap.le (px j)), ?_⟩
  intro j
  rw [pick_load]
  by_cases ji : j = i
  · subst j
    rw [ite_eq_right (notMem_erase _ _), Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have lt : -(game D 1 *ᵥ w) i / (game D 1 *ᵥ x) i < a :=
      (le_max_right _ _).trans_lt (lt_add_one _)
    linarith only [(div_lt_iff₀ gt).mp lt]
  rw [show (if j ∈ S.erase i then (0 : ℝ) else 1) = (if j ∈ S then 0 else 1) by simp [ji], ← pick_load, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (hw j) (mul_nonneg ap.le (nn j))

theorem Core.inverse_lock (C : Core D S) (hi : i ∈ S) (j : V) :
    (game D 1 * (pick D S)⁻¹) i j ≤ 0 := by
  apply C.lock (x := fun k => (pick D S)⁻¹ k j) hi
  intro k
  change 0 ≤ (pick D S * (pick D S)⁻¹) k j
  rw [Matrix.mul_nonsing_inv _ ((pick D S).isUnit_iff_isUnit_det.mp C.unit), Matrix.one_apply]
  split <;> simp

theorem Core.nonempty [Nonempty V] (C : Core D S) : S.Nonempty := by
  by_contra! emp
  obtain ⟨z, pz, hz⟩ := C.live
  have L : Live D 1 := ⟨⟨zero_le_one, le_rfl⟩, z, pz, fun i => by
    simpa [pick_load, emp] using hz i⟩
  exact (stop C.free L).false

/-- The mandatory rows earn strictly positive skew payoff, so a
Seymour row must give a payoff of the opposite sign. -/
theorem Core.reverse_gain [Nonempty V] (C : Core D S)
    (px : ∀ i, 0 < x i) (rows : ∀ i, 0 < (pick D S *ᵥ x) i) :
    ∃ j ∉ S, 0 < (game D 1 *ᵥ x) j ∧ (game D 0 *ᵥ x) j < (game D 1 *ᵥ x) j := by
  have le (i) (hi : i ∈ S) : (game D 1 *ᵥ x) i < (game D 0 *ᵥ x) i := by
    have h := rows i
    rw [pick_load, ite_eq_left hi] at h
    exact (C.lock hi (fun j => (rows j).le)).trans_lt h
  by_contra! bad
  have sub (i) (hi : i ∉ S) : 0 < (game D 1 *ᵥ x) i := by
    simpa [pick_load, hi] using rows i
  have lt : x ⬝ᵥ (game D 1 *ᵥ x) < x ⬝ᵥ (game D 0 *ᵥ x) := by
    obtain ⟨i, hi⟩ := C.nonempty
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (px j).le)
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (le i hi) (px i)⟩
    by_cases hj : j ∈ S
    · exact (le j hj).le
    exact bad j hj (sub j hj)
  rw [invariant, invariant] at lt
  exact lt.false

theorem Core.proper [Nonempty V] (C : Core D S) : S ≠ univ := by
  obtain ⟨z, pz, hz⟩ := C.live
  obtain ⟨i, hi, _⟩ := C.reverse_gain pz hz
  exact fun e => hi (e.symm ▸ mem_univ i)

/-- One common probability for the two right inequalities. -/
def Joint (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, (game D 0 *ᵥ p) i ≤ 0) ∧ ∀ i, (game D 1 *ᵥ p) i ≤ 0

theorem Core.no_joint (C : Core D S) : ¬Joint D := by
  rintro ⟨p, nn, tot, a, b⟩
  have n := C.nonneg (-p) (fun i => by
    rw [Matrix.mulVec_neg, Pi.neg_apply, neg_nonneg, pick_load]
    split
    · exact a i
    exact b i)
  have eq : p = 0 := funext fun i => le_antisymm (neg_nonneg.mp (n i)) (nn i)
  simp [eq] at tot

end
end LeanCH.DirectCapstone.RowChoice
