import checkpoints.direct_capstone.DirectCH.DeletionChoice

/-! # Zero extension and simultaneous rectangle prices on all deletions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Rectify

variable {V : Type} [Fintype V] [DecidableEq V] {Q : Matrix V V ℝ}
    {D : V → V → Prop} {q : ℕ}

/-- Row i of Q is the price on the deletion of i. It pays every
rectangle except possibly those whose only tail is i. -/
structure Cards (D : V → V → Prop) (q : ℕ) (Q : Matrix V V ℝ) : Prop extends Prices Q where
  zero : ∀ i, Q i i = 0
  bound : ∀ i (S T : Finset V), S.Nonempty → (∀ a ∈ S, ∀ b ∈ T, D a b) →
    S ≠ {i} → (∑ j ∈ S, Q i j) + q * (∑ j ∈ T, Q i j) ≤ 1

/-- No choice of optimizer is needed on the smaller graphs. -/
theorem pad (i : V) (p : ↥(univ.erase i) → ℝ) :
    ∃ x : V → ℝ, x i = 0 ∧ (∀ a : ↥(univ.erase i), x a = p a) ∧
      ∀ S : Finset V, (∑ j ∈ S, x j) =
        ∑ j ∈ univ.filter (fun a : ↥(univ.erase i) => a.val ∈ S), p j := by
  let U := univ.erase i
  let x (j) := if h : j ∈ U then p ⟨j,h⟩ else 0
  have zero : x i = 0 := by simp [x, U]
  have eq (a : U) : x a = p a := by simp [x, a.property]
  refine ⟨x, zero, eq, fun S => ?_⟩
  rw [sum_filter]
  conv_lhs => rw [← univ_inter S, ← sum_ite_mem]
  have h : (∑ j, if j ∈ S then x j else 0) = ∑ j ∈ U, if j ∈ S then x j else 0 := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ miss
    simp [x, miss]
  rw [h, ← sum_coe_sort]
  exact sum_congr rfl fun a _ => by rw [eq]

theorem exists_cards (low : Below q (Fintype.card V)) (hf : IsQFree D q)
    (many : 2 ≤ Fintype.card V) : ∃ Q, Cards D q Q := by
  classical
  have per (i : V) :
      ∃ x : V → ℝ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧ x i = 0 ∧
        ∀ S T : Finset V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ T, D a b) →
          S ≠ {i} → (∑ j ∈ S, x j) + q * (∑ j ∈ T, x j) ≤ 1 := by
    let U := univ.erase i
    have size : Fintype.card U = Fintype.card V - 1 := by
      rw [Fintype.card_coe, card_erase_of_mem (mem_univ i), card_univ]
    let _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨p, nn, one, cap⟩ := low U (by omega) _ (isQFree_subtype hf (fun j => j ∈ U))
    obtain ⟨x, zero, eq, sum⟩ := pad i p
    refine ⟨x, fun j => ?_, ?_, zero, fun S T ne edge diff => ?_⟩
    · by_cases ji : j = i
      · exact (ji.symm ▸ zero.ge)
      exact (nn ⟨j, mem_erase.mpr ⟨ji, mem_univ _⟩⟩).trans_eq (eq _).symm
    · rw [sum univ]
      simpa only [mem_univ, filter_true] using one
    rw [sum S, sum T, ← one]
    have rest : ∃ j ∈ S, j ≠ i := by
      by_contra! no
      obtain ⟨j, hj⟩ := ne
      exact diff (eq_singleton_iff_unique_mem.mpr ⟨(no j hj) ▸ hj, no⟩)
    obtain ⟨j, hj, ji⟩ := rest
    exact cap _ _ ⟨⟨j, mem_erase.mpr ⟨ji, mem_univ _⟩⟩, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      (fun a ha b hb => edge _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2)
  choose p nn one zero cap using per
  exact ⟨Matrix.of p, ⟨nn, one⟩, zero, cap⟩

variable [DecidableRel D]

theorem Cards.off (P : Cards D q Q) (i j : V) (ne : j ≠ i) :
    (shiftMat D q *ᵥ Q i) j ≤ 0 := by
  have h := P.bound i {j} (outN D j) (singleton_nonempty _)
    (fun a ha b hb => by rw [mem_singleton.mp ha]; exact mem_outN.mp hb) (by simpa using ne)
  rw [sum_singleton] at h
  rw [shiftMat_load, P.one]
  exact sub_nonpos.mpr h

theorem Cards.full (P : Cards D q Q) {a : V → ℝ} (m : Mix Q a)
    (le : ∀ i, (shiftMat D q *ᵥ (a ᵥ* Q)) i ≤ 0) : Pack D q := by
  refine ⟨_, m.nonneg, m.total, fun S T ne edge => ?_⟩
  by_cases single : ∃ i, S = {i}
  · obtain ⟨i, rfl⟩ := single
    have sub : T ⊆ outN D i := fun j hj => mem_outN.mpr (edge _ (mem_singleton_self i) j hj)
    have h := le i
    rw [shiftMat_load, sub_nonpos] at h
    rw [sum_singleton]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => m.nonneg j)) (Nat.cast_nonneg q)) _).trans h
  push Not at single
  rw [← sub_nonpos, ← total_gain, show (∑ v, gain q S T v * (a ᵥ* Q) v) =
    (a ᵥ* Q) ⬝ᵥ gain q S T from dotProduct_comm _ _, ← Matrix.dotProduct_mulVec]
  apply sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (m.nn i)
  change Q i ⬝ᵥ gain q S T ≤ 0
  rw [dotProduct_comm]
  unfold dotProduct
  rw [total_gain, sub_nonpos, P.one]
  exact P.bound i _ _ ne edge (single i)

end
end LeanCH.DirectCapstone.DeletionFrame
