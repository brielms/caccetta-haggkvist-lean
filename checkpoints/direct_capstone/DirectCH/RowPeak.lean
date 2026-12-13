import checkpoints.direct_capstone.DirectCH.RowSquares

/-! # Concentrating the negative Seymour scores at the maximum shifted load -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S T : Finset V} {x a b : V → ℝ}

/-- The forward row has a maximum of one on all negative Seymour
scores. There is at most one positive Seymour score and it can be
made arbitrarily small. Its shifted row is strictly negative. -/
structure Peak (D : V → V → Prop) [DecidableRel D] (r : ℝ) (x : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  cap : ∀ i, (game D 0 *ᵥ x) i ≤ 1
  nonzero : game D 1 *ᵥ x ≠ 0
  tight : ∀ i, (game D 1 *ᵥ x) i < 0 → (game D 0 *ᵥ x) i = 1
  except : ∀ i, 0 < (game D 1 *ᵥ x) i →
    (game D 0 *ᵥ x) i < 0 ∧ (∑ k, ((game D 1 *ᵥ x) k)^2) < r * (game D 1 *ᵥ x) i ∧
      ∀ k, k ≠ i → (game D 1 *ᵥ x) k ≤ 0

/-- With Seymour cap zero a winning selector forces a negative shifted
row. The skew identity tests the same nonnegative null price against
a strict witness for this selector. -/
private theorem negative [Nonempty V] (C : Core D S) (w : Wins D T)
    (px : ∀ i, 0 ≤ x i) (cap : ∀ k, (game D 1 *ᵥ x) k ≤ 0)
    (sel : pick D T *ᵥ x = bill T 1 0) : ∃ i, (game D 0 *ᵥ x) i < 0 := by
  by_contra! pos
  obtain ⟨i, hi⟩ := C.nonempty
  have ne : T.Nonempty := card_pos.mp ((card_pos.mpr ⟨i, hi⟩).trans_le (C.fewest T w))
  have one (j) (hj : j ∈ T) : (game D 0 *ᵥ x) j = 1 := by
    simpa [pick_load, bill, hj] using congrFun sel j
  have zero : ∑ j, x j * (game D 0 *ᵥ x) j = 0 := by
    change x ⬝ᵥ (game D 0 *ᵥ x) = 0
    apply le_antisymm _ (sum_nonneg fun k _ => mul_nonneg (px k) (pos k))
    change x ⬝ᵥ (game D 0 *ᵥ x) ≤ 0
    rw [invariant, ← invariant D 1]
    exact sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (px k) (cap k)
  have off (j) (hj : j ∈ T) : x j = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun k _ => mul_nonneg (px k) (pos k))).mp zero j (mem_univ _)
    simpa [one j hj] using h
  obtain ⟨z, nz, wz⟩ := w
  have low : 0 ≤ x ⬝ᵥ (game D 1 *ᵥ z) := by
    apply sum_nonneg
    intro k _
    by_cases t : k ∈ T
    · simp [off k t]
    exact mul_nonneg (px k) (by simpa [pick_load, t] using (wz k).le)
  have high : 0 < z ⬝ᵥ (game D 0 *ᵥ x) := by
    obtain ⟨j, hj⟩ := ne
    exact sum_pos' (fun k _ => mul_nonneg (nz k).le (pos k))
      ⟨j, mem_univ _, mul_pos (nz j) (by rw [one j hj]; exact one_pos)⟩
  have flip : (game D 1)ᵀ *ᵥ x = 2 • (game D 1 *ᵥ x) - game D 0 *ᵥ x := by
    have h := skew_part D 1
    norm_num at h
    rw [← sub_sub_cancel (game D 1) (game D 1)ᵀ, h]
    simp only [game, zero_smul, one_smul, sub_zero, Matrix.sub_mulVec, two_smul]
    abel
  have l : z ⬝ᵥ (game D 1 *ᵥ x) ≤ 0 :=
    sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (nz k).le (cap k)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, flip, dotProduct_comm, dotProduct_sub,
    two_smul, dotProduct_add] at low
  linarith only [low, l, high]

omit [DecidableEq V] in
private theorem row_error (M : Matrix V V ℝ) (k : V) {z v : V → ℝ} {c : ℝ}
    (nc : 0 ≤ c) (lo : x ≤ z) (hi : z ≤ x + c • v) :
    |(M *ᵥ (z - x)) k| ≤ c * ∑ j, |M k j| * |v j| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have h : z j - x j ≤ c * v j := sub_le_iff_le_add'.mpr (hi j)
  rw [Pi.sub_apply, abs_mul, abs_of_nonneg (sub_nonneg.mpr (lo j)), mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) nc))
    (abs_nonneg _)

private theorem perturb (C : Core D S) (w : Wins D T) (top : Capped D 1 0 x)
    (eq : x = (pick D T)⁻¹ *ᵥ bill T 1 0)
    {i : V} (bad : (game D 0 *ᵥ x) i < 0) {r : ℝ} (pr : 0 < r) :
    ∃ y, (∀ k, 0 ≤ y k) ∧ (∀ k, (game D 0 *ᵥ y) k ≤ 1) ∧
      (game D 0 *ᵥ y) i < 0 ∧ 0 < (game D 1 *ᵥ y) i ∧
      (∑ k, ((game D 1 *ᵥ (y - x)) k)^2) < r * (game D 1 *ᵥ y) i ∧
      ∀ k, k ≠ i → (game D 1 *ᵥ y) k ≤ 0 ∧
        ((game D 0 *ᵥ y) k = 1 ∨ (game D 1 *ᵥ y) k = 0) := by
  let e : V → ℝ := fun k => if k = i then 1 else 0
  have zero (k) (h : k ≠ i) : e k = 0 := ite_eq_right h
  have one : e i = 1 := ite_eq_left rfl
  let v := (pick D T)⁻¹ *ᵥ bill T 0 e
  let M := ∑ k, |game D 0 i k| * |v k|
  have nm : 0 ≤ M := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let E (j) := ∑ k, |game D 1 j k| * |v k|
  let L := ∑ j, (E j)^2
  have nl : 0 ≤ L := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨a, pa, ha⟩ := exists_between (lt_min (div_pos pr (add_pos_of_nonneg_of_pos nl one_pos))
    (div_pos (neg_pos.mpr bad) (add_pos_of_nonneg_of_pos nm one_pos)))
  have lim := (lt_div_iff₀ (show 0 < M + 1 by positivity)).mp (lt_min_iff.mp ha).2
  have nn (k) : 0 ≤ (a • e) k := by
    simp only [e, Pi.smul_apply, smul_eq_mul]
    split <;> simp [pa.le]
  obtain ⟨y, ny, sat, big, below⟩ := greatest (a := 1) C (fun _ => zero_le_one) nn
  have lo : x ≤ y := big x (fun k => ⟨(top k).1, (top k).2.trans (nn k)⟩)
  have hi : y ≤ x + a • v := by
    have bill_eq : bill T 1 (a • e) = bill T 1 0 + a • bill T 0 e := by
      ext k
      by_cases t : k ∈ T <;> simp [bill, t]
    have upper := below T w
    rw [bill_eq, Matrix.mulVec_add, Matrix.mulVec_smul, ← eq] at upper
    exact upper
  have bound : (game D 0 *ᵥ (y - x)) i ≤ a * M :=
    (le_abs_self _).trans (row_error (game D 0) i pa.le lo hi)
  rw [Matrix.mulVec_sub, Pi.sub_apply] at bound
  have small : (∑ j, ((game D 1 *ᵥ (y - x)) j)^2) < r * a := by
    have lim' := (lt_div_iff₀ (show 0 < L + 1 by positivity)).mp (lt_min_iff.mp ha).1
    calc
      _ ≤ ∑ j, (a * E j)^2 := by
        refine sum_le_sum fun j _ => ?_
        have g := row_error (game D 1) j pa.le lo hi
        exact sq_le_sq.mpr (g.trans (le_abs_self _))
      _ = a^2 * L := by simp only [L, mul_pow, mul_sum]
      _ < _ := by
        have lt : a * L < r := by linarith only [lim', pa]
        nlinarith only [mul_lt_mul_of_pos_right lt pa]
  have h : (game D 0 *ᵥ y) i < 0 := by linarith only [bound, lim, pa]
  have f : (game D 1 *ᵥ y) i = a := by
    have g := (sat.2 i).resolve_left (show (game D 0 *ᵥ y) i ≠ 1 by linarith)
    simpa [one] using g
  have neg (k) (ne : k ≠ i) : (game D 1 *ᵥ y) k ≤ 0 := by
    simpa [zero k ne] using (sat.1 k).2
  refine ⟨y, ny, fun k => (sat.1 k).1, h, pa.trans_eq f.symm, by rw [f]; exact small,
    fun k ne => ⟨neg k ne, ?_⟩⟩
  simpa [zero k ne] using sat.2 k

/-- At the new price exactly one row has a nonzero product of
shifted slack and Seymour score. Its sign is positive. -/
structure Spike (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) (i : V) : Prop where
  nn : ∀ k, 0 ≤ y k
  cap : ∀ k, (game D 0 *ᵥ y) k ≤ 1
  neg : (game D 0 *ᵥ y) i < 0
  pos : 0 < (game D 1 *ᵥ y) i
  rest : ∀ k, k ≠ i → (game D 1 *ᵥ y) k ≤ 0 ∧
    ((game D 0 *ᵥ y) k = 1 ∨ (game D 1 *ᵥ y) k = 0)

theorem spike [Nonempty V] (C : Core D S) {r : ℝ} (pr : 0 < r) :
    ∃ x y i, (∀ k, 0 ≤ x k) ∧ AtTop D 1 0 x ∧ Spike D y i ∧
      (∑ k, ((game D 1 *ᵥ (y - x)) k)^2) < r * (game D 1 *ᵥ y) i := by
  obtain ⟨x, px, sat, _, _, T, w, e⟩ := attained (a := 1) (b := 0) C
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have eq : pick D T *ᵥ x = bill T 1 0 := by rw [e, C.solve_at w]
  obtain ⟨i, bad⟩ := negative C w px (fun k => (sat.1 k).2) eq
  obtain ⟨y, ny, cap, neg, pos, small, rest⟩ := perturb C w sat.1 e bad pr
  exact ⟨x, y, i, px, sat, ⟨ny, cap, neg, pos, rest⟩, small⟩

theorem peak [Nonempty V] (C : Core D S) {r : ℝ} (pr : 0 < r) : ∃ x, Peak D r x := by
  obtain ⟨x, y, i, px, sat, Y, small⟩ := spike C pr
  by_cases ker : game D 1 *ᵥ x = 0
  · rw [Matrix.mulVec_sub, ker, sub_zero] at small
    refine ⟨y, Y.nn, Y.cap, fun h => Y.pos.ne' ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [h, Pi.zero_apply]
    · have ne : k ≠ i := by rintro rfl; exact hk.not_ge Y.pos.le
      exact (Y.rest k ne).2.resolve_right hk.ne
    have same : k = i := Classical.byContradiction fun ne => hk.not_ge (Y.rest k ne).1
    subst k
    exact ⟨Y.neg, small, fun k h => (Y.rest k h).1⟩
  refine ⟨x, px, fun k => (sat.1 k).1, ker, fun k h => ?_, fun k h => ?_⟩
  · exact (sat.2 k).resolve_right h.ne
  exact (h.not_ge (sat.1 k).2).elim

/-- Only the exceptional multiplier needs a sign. The other rows
are allowed to have either shifted or Seymour slack. -/
def Separation (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ i, ∃ d : V → ℝ, 0 < d i ∧
    ∀ y : V → ℝ, (∀ k, 0 ≤ y k) → (∀ k, (game D 0 *ᵥ y) k ≤ 1) →
    (game D 0 *ᵥ y) i ≤ 0 → 0 ≤ (game D 1 *ᵥ y) i →
    (∀ k, k ≠ i → (game D 1 *ᵥ y) k ≤ 0) →
    0 ≤ ∑ k, d k * ((game D 0 *ᵥ y) k - 1) * (game D 1 *ᵥ y) k

theorem Separation.excludes [Nonempty V] (sep : Separation D) (C : Core D S) : False := by
  obtain ⟨_, y, i, _, _, Y, _⟩ := spike C one_pos
  obtain ⟨d, pos, h⟩ := sep i
  have bound := h y Y.nn Y.cap Y.neg.le Y.pos.le (fun k ne => (Y.rest k ne).1)
  rw [sum_eq_single i] at bound
  · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pos
      (sub_neg.mpr (Y.neg.trans zero_lt_one))) Y.pos).not_ge bound
  · intro k _ ne
    rcases (Y.rest k ne).2 with e | e <;> simp [e]
  simp

end
end LeanCH.DirectCapstone.RowTop
