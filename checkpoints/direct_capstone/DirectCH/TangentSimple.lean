import checkpoints.direct_capstone.DirectCH.TangentSupport

/-! # Removing extra null directions by moving to the first zero -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

variable {r : ℝ}

def Simple (D : V → V → Prop) [DecidableRel D] (s : ℝ) (x : V → ℝ) : Prop :=
  ∀ z : V → ℝ, game D s *ᵥ z = 0 → z = (∑ i, z i) • x

/-- Move from a positive law along a signed null direction. Pick the
sign that does not increase its pairing with the chosen test vector. -/
theorem simple_of_boundary (pos : ∀ i, 0 < x i) (one : ∑ i, x i = 1)
    (flat : game D s *ᵥ x = 0) (zero : y ⬝ᵥ (turn D *ᵥ x) = 0)
    (boundary : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      game D s *ᵥ p = 0 → (∃ i, p i = 0) → 0 < y ⬝ᵥ (turn D *ᵥ p)) :
    Simple D s x := by
  have unique (d : V → ℝ) (total : ∑ i, d i = 0) (null : game D s *ᵥ d = 0)
      (low : y ⬝ᵥ (turn D *ᵥ d) ≤ 0) : d = 0 := by
    by_contra bad
    obtain ⟨i, neg⟩ : ∃ i, d i < 0 := by
      by_contra! nn
      exact bad (funext fun i => (sum_eq_zero_iff_of_nonneg
        (s := univ) (f := d) (fun j _ => nn j)).mp total i (mem_univ _))
    obtain ⟨j, _, big⟩ := exists_max_image univ (fun k => -(d k) / x k) ⟨i, mem_univ _⟩
    let c := -(d j) / x j
    have cp : 0 < c := (div_pos (neg_pos.mpr neg) (pos i)).trans_le (big i (mem_univ i))
    let p := x + c⁻¹ • d
    have nn (k) : 0 ≤ p k := by
      have le : -d k ≤ c * x k := (div_le_iff₀ (pos k)).mp (big k (mem_univ _))
      change 0 ≤ x k + c⁻¹ * d k
      rw [inv_mul_eq_div]
      have h : -(x k) ≤ d k / c := (le_div_iff₀ cp).mpr (by linarith only [le])
      linarith only [h]
    have z : p j = 0 := by
      change x j + c⁻¹ * d j = 0
      rw [inv_mul_eq_div, add_comm, ← eq_neg_iff_add_eq_zero, div_eq_iff cp.ne']
      have e : c * x j = -d j := div_mul_cancel₀ _ (pos j).ne'
      linarith only [e]
    have law : ∑ i, p i = 1 := by
      simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
        ← mul_sum, total, one, mul_zero, add_zero]
    have ker : game D s *ᵥ p = 0 := by
      rw [show p = x + c⁻¹ • d from rfl, Matrix.mulVec_add, Matrix.mulVec_smul,
        flat, null, smul_zero, add_zero]
    have h := boundary p nn law ker ⟨j, z⟩
    rw [show p = x + c⁻¹ • d from rfl, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, zero, zero_add, smul_eq_mul] at h
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr cp.le) low)
  intro z h
  let d := z - (∑ i, z i) • x
  have total : ∑ i, d i = 0 := by
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
      one, mul_one, sub_self]
  have ker : game D s *ᵥ d = 0 := by
    simp only [d, Matrix.mulVec_sub, Matrix.mulVec_smul, h, flat, smul_zero, sub_self]
  apply sub_eq_zero.mp
  change d = 0
  rcases le_total (y ⬝ᵥ (turn D *ᵥ d)) 0 with le | ge
  · exact unique d total ker le
  apply neg_eq_zero.mp
  apply unique (-d) (by simp [total]) (by simp [Matrix.mulVec_neg, ker])
  rw [Matrix.mulVec_neg, dotProduct_neg, neg_nonpos]
  exact ge

theorem boundary_excluded (F : Skew.First D) (L : Live D r)
    (lo : 0 < s) (hi : s < 1) (least : ∀ m < Fintype.card V, ¬Occurs s m)
    (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1)
    (ker : game D s *ᵥ x = 0) (i : V) : 0 < x i := by
  refine (nn i).lt_of_ne fun h => ?_
  exact no_child_price F.free L lo hi nn one ker
    (active_joint F.free nn one ker ⟨i, h.symm⟩ least)

theorem simple_of_live (F : Skew.First D) (L : Live D r)
    (lo : 0 ≤ s) (hi : s < 1) (least : 0 < s → ∀ m < Fintype.card V, ¬Occurs s m)
    (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1) (ker : game D s *ᵥ x = 0) :
    (∀ i, 0 < x i) ∧ Simple D s x := by
  have all (p : V → ℝ) (n : ∀ i, 0 ≤ p i) (o : ∑ i, p i = 1)
      (k : game D s *ᵥ p = 0) : ∀ i, 0 < p i := by
    rcases lo.eq_or_lt with eq | pos
    · exact full_zero n o (eq.symm ▸ k)
    exact boundary_excluded F L pos hi (least pos) n o k
  have px := all _ nn one ker
  refine ⟨px, simple_of_boundary (y := 0) px one ker (by simp) ?_⟩
  rintro p n o k ⟨i, hz⟩
  exact ((all _ n o k i).ne' hz).elim

end
end LeanCH.DirectCapstone.Tangent
