import checkpoints.direct_capstone.DirectCH.SkewThree

/-! # Independent selection of the shifted and Seymour inequalities -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

/-- Use the original row at S and the Seymour row elsewhere. -/
def pick (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => game D (if i ∈ S then 0 else 1) i j

lemma pick_load (D : V → V → Prop) [DecidableRel D] (S : Finset V) (x : V → ℝ) (i : V) :
    (pick D S *ᵥ x) i = (game D (if i ∈ S then 0 else 1) *ᵥ x) i := rfl

def Wins (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Prop :=
  ∃ z : V → ℝ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (pick D S *ᵥ z) i

def Fails (m : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
    Fintype.card U = m ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G),
      IsQFree G 3 ∧ ∃ S : Finset U, Wins G S

structure Core (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Prop where
  free : IsQFree D 3
  complete : ShortReturnComplete D 3
  least : ∀ m < Fintype.card V, ¬Fails m
  live : Wins D S
  fewest : ∀ T, Wins D T → S.card ≤ T.card

theorem from_shift {n : ℕ} (bad : ShiftFailure 3 n) : Fails n := by
  obtain ⟨hn, D, _, free, w, pos, rows⟩ := bad
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Fin n, inferInstance, inferInstance, inferInstance, Fintype.card_fin n, D,
    inferInstance, free, univ, w, pos, fun i => ?_⟩
  simpa [pick_load, game, shiftMat_load] using sub_pos.mpr (rows i)

theorem minimal {n : ℕ} (bad : Fails n) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
      Fintype.card U ≤ n ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G)
        (S : Finset U), Core G S := by
  classical
  have ex : ∃ m, Fails m := ⟨n, bad⟩
  obtain ⟨U, _, _, _, size, B, _, hf, R, u, pu, strict⟩ := Nat.find_spec ex
  obtain ⟨G, sub, fg, sat⟩ := exists_shortReturnComplete B hf
  have new : Wins G R := by
    refine ⟨u, pu, fun i => (strict i).trans_le ?_⟩
    have fwd : outN B i ⊆ outN G i := fun j hj => mem_outN.mpr (sub i j (mem_outN.mp hj))
    have bwd : inN B i ⊆ inN G i := fun j hj => mem_inN.mpr (sub j i (mem_inN.mp hj))
    rw [pick_load, pick_load, Skew.load, Skew.load]
    exact sub_le_sub (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg fwd fun j _ _ => (pu j).le) (by split <;> norm_num)) _)
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg bwd fun j _ _ => (pu j).le)
        (by split <;> norm_num))) le_rfl
  have some : ∃ k, ∃ T, Wins G T ∧ T.card = k := ⟨_, R, new, rfl⟩
  obtain ⟨S, ok, eq⟩ := Nat.find_spec some
  exact ⟨U, inferInstance, inferInstance, inferInstance, size.trans_le (Nat.find_min' ex bad),
    G, inferInstance, S, fg, sat, fun m lt => Nat.find_min ex (lt.trans_eq size), ok,
    fun T h => eq.trans_le (Nat.find_min' some ⟨T, h, rfl⟩)⟩

variable {R : Finset V}

theorem Core.support_at (F : Core D R)
    (nn : ∀ i, 0 ≤ x i) (some : ∃ i, 0 < x i)
    (rows : ∀ i, 0 < (pick D S *ᵥ x) i) (i : V) : 0 < x i := by
  by_contra! no
  let T := univ.filter fun j => 0 < x j
  obtain ⟨j, hj⟩ := some
  let _ : Nonempty T := ⟨⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩
  have sm : Fintype.card T < Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_lt_univ_of_notMem (show i ∉ T by simp [T, no])
  let B (i j : T) := D i j
  let _ : DecidableRel B := fun i j => inferInstanceAs (Decidable (D i j))
  apply F.least _ sm
  refine ⟨T, inferInstance, inferInstance, inferInstance, rfl, B, inferInstance,
    isQFree_subtype F.free (fun i => i ∈ T), univ.filter (fun i : T => i.val ∈ S), fun i => x i,
    fun i => (mem_filter.mp i.property).2, fun i => ?_⟩
  have keep (f : V → ℝ) (zero : ∀ j, x j = 0 → f j = 0) : ∑ j ∈ T, f j = ∑ j, f j := by
    apply sum_subset (subset_univ _)
    exact fun j hj miss => zero j (le_antisymm (le_of_not_gt fun h =>
      miss (mem_filter.mpr ⟨hj, h⟩)) (nn j))
  rw [pick_load, Skew.load, outN, inN, sum_filter, sum_filter,
    sum_coe_sort T (fun j => if D i.val j then x j else 0),
    sum_coe_sort T (fun j => if D j i.val then x j else 0), sum_coe_sort T x,
    keep _ (fun j h => by simp [h]), keep _ (fun j h => by simp [h]), keep _ (fun _ h => h)]
  simpa only [pick_load, Skew.load, outN, inN, sum_filter, mem_filter, mem_univ, true_and] using rows i.val

theorem Core.nonneg_at (F : Core D R) (win : Wins D S) (z : V → ℝ)
    (hz : ∀ i, 0 ≤ (pick D S *ᵥ z) i) (i) : 0 ≤ z i := by
  obtain ⟨w, pos, rows⟩ := win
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
  have high (k : V) : 0 < (pick D S *ᵥ u) k := by
    rw [show u = z + a • w from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hz k) (mul_pos ha (rows k))
  have ne : ∃ k, 0 < u k := by
    by_contra! none
    have eq : u = 0 := funext fun k => le_antisymm (none k) (nn k)
    have h := high j
    simp [eq] at h
  exact (F.support_at nn ne high j).ne' zero

theorem Core.unit_at (F : Core D R) (win : Wins D S) : IsUnit (pick D S) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have a := F.nonneg_at win (x - y) (fun i => by simp [Matrix.mulVec_sub, e])
  have b := F.nonneg_at win (y - x) (fun i => by simp [Matrix.mulVec_sub, e])
  exact funext fun i => le_antisymm (sub_nonneg.mp (b i)) (sub_nonneg.mp (a i))

theorem Core.solve_at (F : Core D R) (win : Wins D S) (b : V → ℝ) :
    pick D S *ᵥ ((pick D S)⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((pick D S).isUnit_iff_isUnit_det.mp (F.unit_at win)), Matrix.one_mulVec]

theorem Core.support (F : Core D S)
    (nn : ∀ i, 0 ≤ x i) (some : ∃ i, 0 < x i)
    (rows : ∀ i, 0 < (pick D S *ᵥ x) i) (i : V) : 0 < x i :=
  F.support_at nn some rows i

theorem Core.nonneg (F : Core D S) (z : V → ℝ)
    (hz : ∀ i, 0 ≤ (pick D S *ᵥ z) i) (i) : 0 ≤ z i :=
  F.nonneg_at F.live z hz i

theorem Core.unit (F : Core D S) : IsUnit (pick D S) :=
  F.unit_at F.live

theorem Core.solve (F : Core D S) (b : V → ℝ) :
    pick D S *ᵥ ((pick D S)⁻¹ *ᵥ b) = b :=
  F.solve_at F.live b

theorem Core.inverse_nn (F : Core D S) (i j : V) :
    0 ≤ (pick D S)⁻¹ i j := by
  apply F.nonneg (fun k => (pick D S)⁻¹ k j) _ i
  intro k
  change 0 ≤ (pick D S * (pick D S)⁻¹) k j
  rw [Matrix.mul_nonsing_inv _ ((pick D S).isUnit_iff_isUnit_det.mp (F.unit)), Matrix.one_apply]
  split <;> simp

end
end LeanCH.DirectCapstone.RowChoice
