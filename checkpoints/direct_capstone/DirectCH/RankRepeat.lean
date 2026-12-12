import checkpoints.direct_capstone.DirectCH.RankWalk

/-! # Repeating slots and measuring ranks at their midpoints

The ceiling and the number of slots scale by the same factor.
Using a large finite factor permits a comparison with the exact
doubled midpoint sums. There is no analytic limiting assumption.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {v : I → ℕ → V}

variable {B : ℕ}

def above (x y : ℕ) := 2 * y - (2 * x + 1)
def below (x y : ℕ) := 2 * x + 1 - 2 * y

def upperArea (m : ℕ) (d : I → ℕ → ℕ) :=
  ∑ z ∈ grid I m, above z.2 (d z.1 z.2)

def lowerArea (m : ℕ) (d : I → ℕ → ℕ) :=
  ∑ z ∈ grid I m, below z.2 (d z.1 z.2)

def scaled (B : ℕ) (d : I → ℕ → ℕ) (i : I) (x : ℕ) := B * d i (x / B)

def repeatList (B : ℕ) (v : I → ℕ → V) (i : I) (x : ℕ) := v i (x / B)

lemma split_range (m B : ℕ) (g : ℕ → ℕ) :
    (∑ j ∈ range (m * B), g j) = ∑ x ∈ range m, ∑ j ∈ range B, g (B * x + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm B m]

lemma quo (h : 0 < B) {i x : ℕ} (hi : i < B) : (B * x + i) / B = x := by
  rw [Nat.mul_add_div h, Nat.div_eq_of_lt hi, Nat.add_zero]

omit [Fintype I] [DecidableEq I] in
lemma repeat_miss (h : 0 < B) (D : V → V → Prop) [DecidableRel D]
    (e : Equiv.Perm I) (v : I → ℕ → V) (m : ℕ) (i : I) (x : ℕ) :
    miss D e (repeatList B v) (m * B) i x = B * miss D e v m i (x / B) := by
  rw [miss, miss, card_filter, split_range, card_filter, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ _j ∈ range B, if ¬D (v i (x / B)) (v (e i) a) then 1 else 0 := by
      refine sum_congr rfl fun j hj => ?_
      simp only [repeatList, quo h (mem_range.mp hj)]
    _ = _ := by simp

omit [Fintype I] [DecidableEq I] in
theorem Ceiling.repeat (ord : Ceiling D e v m d) (h : 0 < B) :
    Ceiling D e (repeatList B v) (m * B) (scaled B d) := by
  intro i x y le hy
  rw [repeat_miss h]
  exact Nat.mul_le_mul_left B (ord _ _ _ (Nat.div_le_div_right le)
    ((Nat.div_lt_iff_lt_mul h).mpr hy))

private lemma rank_sum {B : ℕ} (h : 0 < B) :
    2 * (∑ j ∈ range B, j) + B = B ^ 2 := by
  rw [mul_comm, sum_range_id_mul_two, ← Nat.mul_succ, show (B-1).succ = B by omega, sq]

lemma above_repeat (h : 0 < B) (x y : ℕ) :
    2 * (∑ j ∈ range B, (B * y - (B * x + j))) ≤ B ^ 2 * above x y + B := by
  by_cases le : y ≤ x
  · have z : ∀ j, B * y - (B * x + j) = 0 := fun j =>
      Nat.sub_eq_zero_of_le ((Nat.mul_le_mul_left B le).trans (Nat.le_add_right _ _))
    simp [z]
  have big : B * x + B ≤ B * y := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left B (by omega)
  have total : (∑ j ∈ range B, (B * y - (B * x + j))) +
      ∑ j ∈ range B, (B * x + j) = B * (B * y) := by
    rw [← sum_add_distrib]
    have each (j) (hj : j ∈ range B) : B * y - (B * x + j) + (B * x + j) = B * y :=
      Nat.sub_add_cancel ((Nat.add_le_add_left (mem_range.mp hj).le _).trans big)
    calc
      _ = ∑ _j ∈ range B, B * y := sum_congr rfl each
      _ = _ := by simp
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at total
  have a : above x y + (2 * x + 1) = 2 * y := Nat.sub_add_cancel (by omega)
  linarith only [total, rank_sum h, congrArg (fun t => B ^ 2 * t) a]

lemma below_repeat (h : 0 < B) (x y : ℕ) :
    B ^ 2 * below x y ≤ 2 * (∑ j ∈ range B, (B * x + j - B * y)) + B := by
  by_cases le : y ≤ x
  · have total : (∑ j ∈ range B, (B * x + j - B * y)) + B * (B * y) =
        ∑ j ∈ range B, (B * x + j) := by
      have add (j : ℕ) : B * x + j - B * y + B * y = B * x + j :=
        Nat.sub_add_cancel ((Nat.mul_le_mul_left B le).trans (Nat.le_add_right _ _))
      have hh := sum_congr (s₁ := range B) rfl (fun j _ => add j)
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hh
      exact hh
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at total
    have a : below x y + 2 * y = 2 * x + 1 := Nat.sub_add_cancel (by omega)
    linarith only [total, rank_sum h, congrArg (fun t => B ^ 2 * t) a]
  simp [show below x y = 0 from Nat.sub_eq_zero_of_le (by omega)]

end
end LeanCH.DirectCapstone.RankPath
