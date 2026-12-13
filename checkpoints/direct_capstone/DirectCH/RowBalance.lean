import checkpoints.direct_capstone.DirectCH.RowTree

/-! # Balanced support at an interior singular parameter -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

open Contact TiedNeighborhoods SeymourCuts UnitLoads.Pressure
variable {t : ℝ}

omit [DecidableEq V] in
/-- A zero coordinate would turn the shifted equations into a
homogeneous system with an integer perturbation divisible by three. -/
theorem shift_pos (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1)
    (flat : ∀ i, x i + 3 * outgoing D x i = 1) (k : V) : 0 < x k := by
  classical
  by_contra! no
  have zero := le_antisymm no (nn k)
  let B : Matrix V V ℤ := Matrix.of fun i j =>
    (if D i j then 1 else 0) - (if D k j then 1 else 0)
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (integer_shift (show 2 ≤ 3 by decide) B)
  have eq : x = 0 := by
    apply inj
    rw [Matrix.mulVec_zero]
    ext i
    have e : ((Int.castRingHom ℝ).mapMatrix B *ᵥ x) i = outgoing D x i - outgoing D x k := by
      simp [Matrix.mulVec, dotProduct, B, RingHom.mapMatrix_apply, outgoing, outN, sum_filter,
        sub_mul, sum_sub_distrib, ite_mul]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, e, Nat.cast_ofNat, Pi.zero_apply]
    linarith only [flat k, flat i, zero]
  simp [eq] at one

variable [Nonempty V]

/-- A positive flat price and a common certificate in reverse force
a balanced interval tree throughout the open interval. -/
theorem tree_of_joint (hf : IsQFree D 3) (J : Joint (revAdj D))
    (lo : 0 < t) (hi : t < 1) (px : ∀ i, 0 < x i) (ker : game D t *ᵥ x = 0) :
    ∃ p : V → ℝ, Tree D p univ := by
  have left : x ᵥ* game (revAdj D) t = 0 := by
    rw [Skew.reverse, Matrix.vecMul_transpose, ker]
  obtain ⟨p, nn, one, all⟩ := J.rigid lo hi px left
  have ineq (i) : p i + 3 * incoming D p i = 1 := by
    have h := congrFun (all 0) i
    simp only [Skew.load, sub_zero, zero_mul, add_zero, one, Pi.zero_apply] at h
    exact sub_eq_zero.mp h
  have pp := shift_pos (D := revAdj D) nn one ineq
  have out (i) : p i + 3 * outgoing D p i = 1 := by
    have h := congrFun (all 3) i
    simp only [Skew.load, sub_self, zero_mul, add_zero, one, Pi.zero_apply] at h
    exact sub_eq_zero.mp h
  exact ⟨p, (tree_iff_both hf pp).mpr (fun i => ⟨one.trans_le (out i).ge,
    one.trans_le (ineq i).ge⟩)⟩

/-- In the balanced case the simultaneous cut law supplied by Seymour
is the input law itself, by uniqueness of the integer shift. -/
theorem self_support (hf : IsQFree D 3) (px : ∀ i, 0 < x i) (one : ∑ i, x i = 1)
    (eq : ∀ i, x i + 3 * outgoing D x i = 1)
    (back : ∀ i, x i + 3 * incoming D x i = 1) : Supports D x x := by
  have base : Base D x := by
    intro i
    have o := eq i
    have k := back i
    unfold outgoing at o
    unfold incoming at k
    linarith only [SeymourCuts.mass hf x i, o, k, one]
  obtain ⟨q, nn, unit, supp⟩ := supporting hf px base
  have h (i) : (∑ j ∈ holes (revAdj D) i, x j) ≤ ∑ j ∈ inN (revAdj D) i, x j := by
    rw [show holes (revAdj D) i = holes D i by ext; simp [holes, revAdj, and_comm]]
    exact base i
  have C := coupled_of_support (isQFree_revAdj hf) px one h nn unit supp
  have cap (i) : q i + 3 * incoming D q i ≤ 1 ∧
      (q i + 3 * incoming D q i = 1 ↔ 0 < q i) := coupled_cap C i
  have qp := (paired_equality (D := D) nn unit cap px (fun i => one.trans_le (eq i).ge)).1
  have same : q = x := Primitive.shift_unique (D := revAdj D)
    (fun i => (cap i).2.mpr (qp i)) back
  exact same ▸ supp

theorem interior_support (hf : IsQFree D 3) (J : Joint (revAdj D))
    (lo : 0 < t) (hi : t < 1) (px : ∀ i, 0 < x i) (one : ∑ i, x i = 1)
    (ker : game D t *ᵥ x = 0) : Supports D x x := by
  obtain ⟨p, T⟩ := tree_of_joint hf J lo hi px ker
  have flat (i) (_ : i ∈ univ) : x i + (3 - t) * (∑ j ∈ children D univ i, x j) +
      t * (∑ j ∈ parents D univ i, x j) = 1 := by
    have e := congrFun ker i
    rw [Skew.load, one, Pi.zero_apply] at e
    exact sub_eq_zero.mp e
  have tie (i) : outgoing D x i = incoming D x i := (flat_tree T hf hi.le x 1 flat).2 i (mem_univ _)
  apply self_support hf px one
  · intro i
    have h : x i + (3 - t) * outgoing D x i + t * incoming D x i = 1 := flat i (mem_univ _)
    rw [← tie] at h
    linarith only [h]
  intro i
  have h : x i + (3 - t) * outgoing D x i + t * incoming D x i = 1 := flat i (mem_univ _)
  rw [tie] at h
  linarith only [h]

end
end LeanCH.DirectCapstone.RowChoice
