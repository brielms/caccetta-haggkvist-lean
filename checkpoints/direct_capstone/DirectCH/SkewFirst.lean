import checkpoints.direct_capstone.DirectCH.PathFirst

/-! # Minimum order across the CH to Seymour interpolation -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Skew
open Finset UnitLoads
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x : V → ℝ}

def turn (D : V → V → Prop) [DecidableRel D] : Matrix V V ℝ :=
  Matrix.of (adjMat D) - (Matrix.of (adjMat D))ᵀ

def game (D : V → V → Prop) [DecidableRel D] (t : ℝ) : Matrix V V ℝ :=
  shiftMat D 3 - t • turn D

lemma load (D : V → V → Prop) [DecidableRel D] (t : ℝ) (x : V → ℝ) (i : V) :
    (game D t *ᵥ x) i = x i + (3 - t) * (∑ j ∈ outN D i, x j) +
      t * (∑ j ∈ inN D i, x j) - ∑ j, x j := by
  have eq : (turn D *ᵥ x) i = (∑ j ∈ outN D i, x j) - ∑ j ∈ inN D i, x j := by
    rw [turn, Matrix.sub_mulVec]
    change matVec (adjMat D) x i - matVec (adjMat (revAdj D)) x i = _
    rw [matVec_adjMat_eq_outN, matVec_adjMat_eq_outN]
    rfl
  rw [game, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, shiftMat_load, eq]
  push_cast
  ring

/-- Strict feasibility is tested over the whole closed interpolation
interval, including the original shifted matrix at zero. -/
def Failure (m : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
    Fintype.card U = m ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G),
      IsQFree G 3 ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ z : U → ℝ,
        (∀ i, 0 < z i) ∧ ∀ i, 0 < (game G s *ᵥ z) i

structure First (D : V → V → Prop) [DecidableRel D] : Prop where
  free : IsQFree D 3
  least : ∀ m < Fintype.card V, ¬Failure m

def Live (D : V → V → Prop) [DecidableRel D] (t : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ z : V → ℝ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (game D t *ᵥ z) i

theorem first {n : ℕ} (bad : ShiftFailure 3 n) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
      Fintype.card U ≤ n ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G),
        First G ∧ ShortReturnComplete G 3 ∧ ∃ s, Live G s := by
  classical
  obtain ⟨hn, D, _, free, w, pos, rows⟩ := bad
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have f : Failure n := by
    refine ⟨Fin n, inferInstance, inferInstance, inferInstance, Fintype.card_fin n, D,
      inferInstance, free, 0, ⟨le_rfl, zero_le_one⟩, w, pos, fun i => ?_⟩
    simpa [game, shiftMat_load] using sub_pos.mpr (rows i)
  have ex : ∃ m, Failure m := ⟨n, f⟩
  obtain ⟨U, _, _, _, size, B, _, hf, s, hs, u, pu, strict⟩ := Nat.find_spec ex
  obtain ⟨G, sub, fg, sat⟩ := exists_shortReturnComplete B hf
  refine ⟨U, inferInstance, inferInstance, inferInstance, size.trans_le (Nat.find_min' ex f),
    G, inferInstance, ⟨fg, fun m lt => Nat.find_min ex (lt.trans_eq size)⟩, sat,
    s, hs, u, pu, fun i => ?_⟩
  have fwd : outN B i ⊆ outN G i := fun j hj => mem_outN.mpr (sub i j (mem_outN.mp hj))
  have bwd : inN B i ⊆ inN G i := fun j hj => mem_inN.mpr (sub j i (mem_inN.mp hj))
  refine (strict i).trans_le ?_
  rw [load, load]
  exact sub_le_sub (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg fwd fun j _ _ => (pu j).le) (by linarith [hs.2])) _)
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg bwd fun j _ _ => (pu j).le) hs.1)) le_rfl

theorem First.support (F : First D) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (nn : ∀ i, 0 ≤ x i) (some : ∃ i, 0 < x i)
    (rows : ∀ i, 0 < (game D t *ᵥ x) i) (i : V) : 0 < x i := by
  by_contra! no
  let S := univ.filter fun j => 0 < x j
  obtain ⟨j, hj⟩ := some
  let _ : Nonempty S := ⟨⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩
  have sm : Fintype.card S < Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_lt_univ_of_notMem (show i ∉ S by simp [S, no])
  let B (i j : S) := D i j
  let _ : DecidableRel B := fun i j => inferInstanceAs (Decidable (D i j))
  apply F.least _ sm
  refine ⟨S, inferInstance, inferInstance, inferInstance, rfl, B, inferInstance,
    isQFree_subtype F.free (fun i => i ∈ S), t, ht, fun i => x i,
    fun i => (mem_filter.mp i.property).2, fun i => ?_⟩
  have keep (f : V → ℝ) (zero : ∀ j, x j = 0 → f j = 0) : ∑ j ∈ S, f j = ∑ j, f j := by
    apply sum_subset (subset_univ _)
    exact fun j hj miss => zero j (le_antisymm (le_of_not_gt fun h =>
      miss (mem_filter.mpr ⟨hj, h⟩)) (nn j))
  rw [load, outN, inN, sum_filter, sum_filter,
    sum_coe_sort S (fun j => if D i.val j then x j else 0),
    sum_coe_sort S (fun j => if D j i.val then x j else 0), sum_coe_sort S x,
    keep _ (fun j h => by simp [h]), keep _ (fun j h => by simp [h]), keep _ (fun _ h => h)]
  simpa only [load, outN, inN, sum_filter] using rows i.val

theorem First.nonneg (F : First D) (L : Live D t) (z : V → ℝ)
    (hz : ∀ i, 0 ≤ (game D t *ᵥ z) i) (i) : 0 ≤ z i := by
  obtain ⟨ht, w, pos, rows⟩ := L
  by_contra! bad
  obtain ⟨j, _, best⟩ := exists_max_image univ (fun k => -(z k) / w k) ⟨i, mem_univ _⟩
  let a := -(z j) / w j
  have ha : 0 < a := (div_pos (neg_pos.mpr bad) (pos i)).trans_le (best i (mem_univ _))
  let u := z + a • w
  have nn (k : V) : 0 ≤ u k :=
    neg_le_iff_add_nonneg'.mp ((div_le_iff₀ (pos k)).mp (best k (mem_univ k)))
  have zero : u j = 0 := by
    change z j + a * w j = 0
    rw [show a * w j = -(z j) from div_mul_cancel₀ _ (pos j).ne', add_neg_cancel]
  have high (k : V) : 0 < (game D t *ᵥ u) k := by
    rw [show u = z + a • w from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hz k) (mul_pos ha (rows k))
  have ne : ∃ k, 0 < u k := by
    by_contra! none
    have eq : u = 0 := funext fun k => le_antisymm (none k) (nn k)
    have h := high j
    simp [eq] at h
  exact (F.support ht nn ne high j).ne' zero

theorem First.unit (F : First D) (L : Live D t) : IsUnit (game D t) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have a := F.nonneg L (x - y) (fun i => by simp [Matrix.mulVec_sub, e])
  have b := F.nonneg L (y - x) (fun i => by simp [Matrix.mulVec_sub, e])
  exact funext fun i => le_antisymm (sub_nonneg.mp (b i)) (sub_nonneg.mp (a i))

theorem First.solve (F : First D) (L : Live D t) (b : V → ℝ) :
    game D t *ᵥ ((game D t)⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((game D t).isUnit_iff_isUnit_det.mp (F.unit L)), Matrix.one_mulVec]

theorem First.inverse_nn (F : First D) (L : Live D t) (i j : V) :
    0 ≤ (game D t)⁻¹ i j := by
  apply F.nonneg L (fun k => (game D t)⁻¹ k j) _ i
  intro k
  change 0 ≤ (game D t * (game D t)⁻¹) k j
  rw [Matrix.mul_nonsing_inv _ ((game D t).isUnit_iff_isUnit_det.mp (F.unit L)), Matrix.one_apply]
  split <;> simp

theorem First.pair (F : First D) (L : Live D t) :
    ∃ x y : V → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      game D t *ᵥ x = 1 ∧ y ᵥ* game D t = 1 := by
  let P := (game D t)⁻¹
  have lp : game D t * P = 1 :=
    Matrix.mul_nonsing_inv _ ((game D t).isUnit_iff_isUnit_det.mp (F.unit L))
  have rp : P * game D t = 1 :=
    Matrix.nonsing_inv_mul _ ((game D t).isUnit_iff_isUnit_det.mp (F.unit L))
  refine ⟨P *ᵥ 1, 1 ᵥ* P, ?_, ?_, F.solve L 1, ?_⟩
  · intro i
    change 0 < ∑ j, P i j * 1
    simp only [mul_one]
    by_contra! no
    have eq := (sum_eq_zero_iff_of_nonneg (fun j _ => F.inverse_nn L i j)).mp
      (no.antisymm (sum_nonneg fun j _ => F.inverse_nn L i j))
    have h := congrArg (fun M : Matrix V V ℝ => M i i) rp
    simp [Matrix.mul_apply, P, eq] at h
  · intro i
    change 0 < ∑ j, 1 * P j i
    simp only [one_mul]
    by_contra! no
    have eq := (sum_eq_zero_iff_of_nonneg (fun j _ => F.inverse_nn L j i)).mp
      (no.antisymm (sum_nonneg fun j _ => F.inverse_nn L j i))
    have h := congrArg (fun M : Matrix V V ℝ => M i i) lp
    simp [Matrix.mul_apply, P, eq] at h
  rw [Matrix.vecMul_vecMul, rp, Matrix.vecMul_one]

end
end LeanCH.DirectCapstone.Skew
