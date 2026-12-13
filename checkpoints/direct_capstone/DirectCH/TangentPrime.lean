import checkpoints.direct_capstone.DirectCH.TangentRigid

/-! # Module contraction for strict and stationary pairs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

open TiedNeighborhoods

/-- Collect the internal price in p, and replace it by a single
vertex in z. The identities hold for every parameter at once. -/
theorem collapse (hf : IsQFree D 3) (pos : ∀ i, 0 < x i)
    (S : Finset V) (large : 2 ≤ S.card) (small : S.card < Fintype.card V)
    (a : V) (ha : a ∈ S)
    (out : ∀ i ∈ S, ∀ j ∉ S, D i j ↔ D a j)
    (inc : ∀ i ∉ S, ∀ j ∈ S, D i j ↔ D i a) :
    ∃ p z : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ z i) ∧
      (∀ i, 0 < p i ↔ i ∈ S) ∧ (∀ i, 0 < z i ↔ i = a ∨ i ∉ S) ∧
      (∃ i, p i = 0) ∧ (∃ i, z i = 0) ∧
      (∀ t i, i ∉ S → (game D t *ᵥ z) i = (game D t *ᵥ x) i) ∧
      ∀ t i, i ∈ S → (game D t *ᵥ x) i = (game D t *ᵥ p) i + (game D t *ᵥ z) a := by
  let p i := if i ∈ S then x i else 0
  let b := ∑ i ∈ S, x i
  let w i := if i = a then b else 0
  let z := x - p + w
  have bp : 0 < b := sum_pos (fun j _ => pos j) ⟨a, ha⟩
  have pp (i) : 0 < p i ↔ i ∈ S := by by_cases h : i ∈ S <;> simp [p, h, pos]
  have zp (i) : 0 < z i ↔ i = a ∨ i ∉ S := by
    by_cases e : i = a
    · subst i; simp [z, p, w, ha, bp]
    by_cases h : i ∈ S <;> simp [z, p, w, h, e, pos]
  have pn (i) : 0 ≤ p i := by unfold p; split; exact (pos i).le; exact le_rfl
  have zn (i) : 0 ≤ z i := by
    by_cases h : i = a ∨ i ∉ S
    · exact ((zp i).mpr h).le
    push Not at h
    simp [z, p, w, h.1, h.2]
  obtain ⟨j, _, off⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset V).card by rwa [card_univ])
  obtain ⟨k, ks, ne⟩ := exists_mem_ne (show 1 < S.card by omega) a
  have at_a (t : ℝ) (i) : (game D t *ᵥ w) i = game D t i a * b := by
    simp [Matrix.mulVec, dotProduct, w, mul_ite]
  have diag (t : ℝ) : game D t a a = 0 := by
    simp [game, turn, shiftMat_apply, adjMat, isQFree_irrefl (by decide) hf a]
  have eq (t : ℝ) (i) (si : i ∈ S) (j) (sj : j ∉ S) :
      game D t i j = game D t a j ∧ game D t j i = game D t j a := by
    have ni : i ≠ j := fun e => sj (e ▸ si)
    have na : a ≠ j := fun e => sj (e ▸ ha)
    simp [game, turn, shiftMat_apply, adjMat, out i si j sj, inc j sj i si, ni, na,
      Ne.symm ni, Ne.symm na]
  refine ⟨p, z, pn, zn, pp, zp, ⟨j, by simp [p, off]⟩, ⟨k, by simp [z, p, w, ks, ne]⟩,
    fun t i oi => ?_, fun t i si => ?_⟩
  · have rem : (game D t *ᵥ p) i = game D t i a * b := by
      simp only [Matrix.mulVec, dotProduct, p, mul_ite, mul_zero, ← sum_filter, b, mul_sum,
        filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun l hl => congrArg (fun m => m * x l) (eq t l hl i oi).2
    simp only [z, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply,
      rem, at_a, sub_add_cancel]
  have ext : (game D t *ᵥ (x - p)) i = (game D t *ᵥ (x - p)) a := by
    refine sum_congr rfl fun l _ => ?_
    by_cases sl : l ∈ S
    · simp [p, sl]
    exact congrArg (fun m => m * (x - p) l) (eq t i si l sl).1
  rw [show z = x - p + w from rfl, Matrix.mulVec_add, Pi.add_apply, at_a, diag,
    zero_mul, add_zero, ← ext, Matrix.mulVec_sub, Pi.sub_apply]
  ring

theorem live_prime {r : ℝ} (F : Skew.First D) (L : Live D r) : Prime D := by
  intro S many small a ha out inc
  obtain ⟨hs, u, pos, rows⟩ := L
  obtain ⟨p, z, pn, zn, pp, zp, pm, zm, ext, inside⟩ :=
    collapse F.free pos S many small a ha out inc
  obtain ⟨i, pi, low⟩ := small_row F hs pn ⟨a, (pp a).mpr ha⟩ pm
  obtain ⟨j, zj, cap⟩ := small_row F hs zn ⟨a, (zp a).mpr (.inl rfl)⟩ zm
  rcases (zp j).mp zj with e | off
  · subst j
    linarith only [inside r i ((pp i).mp pi), rows i, low, cap]
  rw [ext r j off] at cap
  exact (rows j).not_ge cap

theorem tangent_prime (F : Skew.First D) (U : Uneven D s x)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (rig : RigidBelow s (Fintype.card V)) : Prime D := by
  intro S many small a ha out inc
  obtain ⟨p, z, pn, zn, pp, zp, pm, zm, ext, inside⟩ :=
    collapse F.free U.positive S many small a ha out inc
  obtain ⟨i, pi, low⟩ := small_row F hs pn ⟨a, (pp a).mpr ha⟩ pm
  have weak (j) (hj : 0 < z j) : 0 ≤ (game D s *ᵥ z) j := by
    rcases (zp j).mp hj with e | off
    · subst j
      have h := inside s i ((pp i).mp pi)
      rw [U.flat, Pi.zero_apply] at h
      linarith only [low, h]
    rw [ext s j off, U.flat, Pi.zero_apply]
  have full := rig.support F.free zn zm weak
  have za := full a ((zp a).mpr (.inl rfl))
  have pw (j) (hj : 0 < p j) : 0 ≤ (game D s *ᵥ p) j := by
    have h := inside s j ((pp j).mp hj)
    rw [U.flat, Pi.zero_apply, za, add_zero] at h
    exact h.le
  have zero : game D (s + 1) *ᵥ x = 0 := by
    ext j
    by_cases sj : j ∈ S
    · rw [inside _ _ sj, za, rig.support F.free pn pm pw j ((pp j).mpr sj), zero_add, Pi.zero_apply]
    rw [← ext _ _ sj, full j ((zp j).mpr (.inr sj)), Pi.zero_apply]
  apply U.different
  rw [show game D (s + 1) = game D s - turn D by
    rw [game, game, add_smul, one_smul, sub_add_eq_sub_sub],
    Matrix.sub_mulVec, U.flat, zero_sub, neg_eq_zero] at zero
  exact zero

end
end LeanCH.DirectCapstone.Tangent
