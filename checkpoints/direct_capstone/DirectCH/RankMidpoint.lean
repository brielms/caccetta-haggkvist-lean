import checkpoints.direct_capstone.DirectCH.RankRepeat

/-! # The midpoint bound for any prescribed walk length -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {v : I → ℕ → V}

variable {B : ℕ}

omit [DecidableEq I] in
private lemma split_grid (g : I → ℕ → ℕ) (m B : ℕ) :
    (∑ z ∈ grid I (m * B), g z.1 z.2) =
      ∑ z ∈ grid I m, ∑ j ∈ range B, g z.1 (B * z.2 + j) := by
  rw [grid, grid, sum_product, sum_product]
  exact sum_congr rfl fun i _ => split_range _ _ _

omit [DecidableEq I] in
theorem plus_scaled (h : 0 < B) (m : ℕ) (d : I → ℕ → ℕ) :
    2 * plus (m * B) (scaled B d) ≤ B ^ 2 * upperArea m d + (grid I m).card * B := by
  unfold plus upperArea
  rw [split_grid (fun i x => scaled B d i x - x), mul_sum, mul_sum,
    ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  refine le_trans (Nat.mul_le_mul_left 2 ?_) (above_repeat h z.2 (d z.1 z.2))
  exact sum_le_sum fun j hj => by simp only [scaled, quo h (mem_range.mp hj), le_refl]

omit [DecidableEq I] in
theorem minus_scaled (h : 0 < B) (m : ℕ) (d : I → ℕ → ℕ) :
    B ^ 2 * lowerArea m d ≤ 2 * minus (m * B) (scaled B d) + (grid I m).card * B := by
  unfold minus lowerArea
  rw [split_grid (fun i x => x - scaled B d i x), mul_sum, mul_sum,
    ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  refine (below_repeat h z.2 (d z.1 z.2)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) _)
  exact sum_le_sum fun j hj => by simp only [scaled, quo h (mem_range.mp hj), le_refl]

private lemma cancel_scale {P N L C : ℕ}
    (h : ∀ B : ℕ, 0 < B → B ^ 2 * N ≤ L ^ 2 * (B ^ 2 * P + C * B) + C * B) :
    N ≤ L ^ 2 * P := by
  let B := (L ^ 2 + 1) * C + 1
  have bp : 0 < B := Nat.succ_pos _
  have a : (L ^ 2 + 1) * C + 1 = B := rfl
  by_contra! bad
  have lo := Nat.mul_le_mul_left (B ^ 2) (show L ^ 2 * P + 1 ≤ N from bad)
  linarith only [lo, h B bp, congrArg (fun t => B * t) a, bp]

theorem midpoint (ord : Ceiling D e v m d) (pos : 0 < L)
    (cycle : ∀ i, (e ^ (L + 1)) i = i) (no : ∀ i, ¬hasWalk D (L + 1) i i) :
    lowerArea m d ≤ L ^ 2 * upperArea m d := by
  apply cancel_scale (C := (grid I m).card)
  intro B bp
  have h := profile_bound (ord.repeat bp) pos cycle no
  have le : minus (m * B) (scaled B d) ≤ L ^ 2 * plus (m * B) (scaled B d) :=
    le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h) (Nat.succ_pos _)
  have up := plus_scaled bp m d
  have dn := minus_scaled bp m d
  linarith only [dn, Nat.mul_le_mul_left (L ^ 2) up, le]

theorem midpoint_walk (ord : Ceiling D e v m d) (pos : 0 < L)
    (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (strict : L ^ 2 * upperArea m d < lowerArea m d) :
    ∃ i, hasWalk D (L + 1) i i := by
  by_contra! no
  exact strict.not_ge (midpoint ord pos cycle no)

end
end LeanCH.DirectCapstone.RankPath
