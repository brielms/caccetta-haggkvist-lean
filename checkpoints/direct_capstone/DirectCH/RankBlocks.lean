import checkpoints.direct_capstone.DirectCH.RankMidpoint

/-! # Consecutive blocks with limited exits

A block of length b, following a slots, may use any ceiling a+t
where q*t < b. Blocks of different lengths may be concatenated
in any order. The underlying rows need not already be sorted.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

/-- Upper bounds given by consecutive blocks. -/
inductive Blocks (q : ℕ) : ℕ → (ℕ → ℕ) → Prop where
  | nil (f : ℕ → ℕ) : Blocks q 0 f
  | add {b t m : ℕ} {f g : ℕ → ℕ}
      (strict : q * t < b) (head : ∀ x < b, f x ≤ t)
      (rest : ∀ x < m, f (b + x) ≤ b + g x) (tail : Blocks q m g) :
      Blocks q (b + m) f

lemma odd_sum (m : ℕ) : (∑ x ∈ range m, (2 * x + 1)) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

lemma above_block (le : t ≤ m) : (∑ x ∈ range m, above x t) = t ^ 2 := by
  rw [← Nat.add_sub_of_le le, sum_range_add]
  have z : ∀ x, above (t + x) t = 0 := by
    intro x
    unfold above
    omega
  simp only [z, sum_const_zero, add_zero]
  rw [← sum_range_reflect, ← odd_sum]
  refine sum_congr rfl fun x hx => ?_
  have lt := mem_range.mp hx
  unfold above
  omega

lemma below_block (le : t ≤ m) : (∑ x ∈ range m, RankPath.below x t) = (m - t) ^ 2 := by
  have split := sum_range_add (fun x => RankPath.below x t) t (m - t)
  rw [Nat.add_sub_of_le le] at split
  have z : (∑ x ∈ range t, RankPath.below x t) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have lt := mem_range.mp hx
    unfold below
    omega
  rw [split, z, zero_add, ← odd_sum]
  exact sum_congr rfl fun _ _ => by unfold below; omega

private lemma splice {b t m : ℕ} {f g : ℕ → ℕ} (le : t < b)
    (h : ∀ x < b + m, f x = if x < b then t else b + g (x - b))
    (tail : L ^ 2 * (∑ x ∈ range m, above x (g x)) ≤ ∑ x ∈ range m, RankPath.below x (g x))
    (strict : (L + 1) * t < b) :
    L ^ 2 * (∑ x ∈ range (b + m), above x (f x)) < ∑ x ∈ range (b + m), RankPath.below x (f x) := by
  have a (x) (hx : x ∈ range b) : f x = t := by
    have lt := mem_range.mp hx
    rw [h x (by omega), ite_eq_left lt]
  have c (x) (hx : x ∈ range m) : f (b + x) = b + g x := by
    rw [h _ (Nat.add_lt_add_left (mem_range.mp hx) _), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have a₁ : (∑ x ∈ range b, above x (f x)) = t ^ 2 :=
    (sum_congr rfl fun x hx => congrArg (above x) (a x hx)).trans (above_block le.le)
  have a₂ : (∑ x ∈ range b, RankPath.below x (f x)) = (b - t) ^ 2 :=
    (sum_congr rfl fun x hx => congrArg (RankPath.below x) (a x hx)).trans (below_block le.le)
  have c₁ : (∑ x ∈ range m, above (b + x) (f (b + x))) = ∑ x ∈ range m, above x (g x) := by
    exact sum_congr rfl fun x hx => by rw [c x hx]; unfold above; omega
  have c₂ : (∑ x ∈ range m, below (b + x) (f (b + x))) = ∑ x ∈ range m, RankPath.below x (g x) := by
    exact sum_congr rfl fun x hx => by rw [c x hx]; unfold below; omega
  rw [sum_range_add, sum_range_add (fun x => RankPath.below x (f x)), a₁, a₂, c₁, c₂, Nat.mul_add,
    ← mul_pow]
  rw [Nat.add_mul, one_mul] at strict
  exact Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_left (by omega) (by decide)) tail

theorem Blocks.envelope {f : ℕ → ℕ} (P : Blocks (L + 1) m f) :
    ∃ d : ℕ → ℕ, (∀ x y, x ≤ y → y < m → f x ≤ d y) ∧
      (L ^ 2 * (∑ x ∈ range m, above x (d x)) ≤ ∑ x ∈ range m, RankPath.below x (d x)) ∧
      (0 < m → L ^ 2 * (∑ x ∈ range m, above x (d x)) < ∑ x ∈ range m, RankPath.below x (d x)) := by
  induction P with
  | nil f => exact ⟨f, by simp⟩
  | @add b t m f g strict head rest _ ih =>
    obtain ⟨d, cover, le, _⟩ := ih
    have small : t < b := (Nat.le_mul_of_pos_left t (Nat.succ_pos L)).trans_lt strict
    let h (x : ℕ) := if x < b then t else b + d (x - b)
    have win := splice (f := h) small (fun _ _ => rfl) le strict
    refine ⟨h, ?_, win.le, fun _ => win⟩
    intro x y xy ym
    unfold h
    split
    · exact head x (by omega)
    by_cases hx : x < b
    · exact (head x hx).trans (by omega)
    have lo := rest (x - b) (by omega)
    rw [Nat.add_sub_of_le (le_of_not_gt hx)] at lo
    exact lo.trans (Nat.add_le_add_left (cover _ _ (Nat.sub_le_sub_right xy b) (by omega)) _)

end
end LeanCH.DirectCapstone.RankPath
