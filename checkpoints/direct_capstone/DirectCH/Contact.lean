import checkpoints.direct_capstone.DirectCH.SeymourDefects

/-! # Weighted contact profiles at an interval quotient -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} {d : ℕ}

def offset (b a : Label d) : ℕ := (a - b).val

def cell (S : Finset V) (c : V → Label d) (b : Label d) := S.filter fun i => c i = b

structure Level (D : V → V → Prop) (w : V → ℝ) (S : Finset V) (c : V → Label d)
    (m : ℝ) : Prop where
  hd : 0 < d
  pos : ∀ i ∈ S, 0 < w i
  unit : 0 < m
  mass : ∀ a, ∑ i ∈ cell S c a, w i = m
  join : ∀ i ∈ S, ∀ j ∈ S, c i ≠ c j → (D i j ↔ step (c i) (c j))

structure Shape (S : Finset V) (c : V → Label d) (J K N : Finset V)
    (b : Label d) (s : ℕ) : Prop where
  limit : s ≤ 2 * d
  first : ∃ i ∈ J, c i = b
  last : ∃ i ∈ J, offset b (c i) = s
  span : ∀ i ∈ J, offset b (c i) ≤ s
  gap : ∀ i ∈ S, s < offset b (c i) → offset b (c i) ≤ s + d → i ∈ N
  full : ∀ i ∈ S, s + d < offset b (c i) → i ∈ K
  cover : ∀ i ∈ K, c i = b ∨ s + d < offset b (c i)

lemma offset_lt (b a : Label d) : offset b a < 3 * d + 1 := (a - b).isLt

@[simp] lemma offset_zero {b a : Label d} : offset b a = 0 ↔ a = b := by
  rw [← sub_eq_zero (a := a) (b := b)]
  rw [Fin.ext_iff]
  rfl

lemma offset_step (a b z : Label d) :
    step b z ↔ (offset a b < offset a z ∧ offset a z ≤ offset a b + d) ∨
      offset a z + 2 * d < offset a b := by
  have arc : step b z ↔ 1 ≤ (z - b).val ∧ (z - b).val ≤ d := by
    rw [Fin.val_sub, show 3 * d + 1 - b.val + z.val = z.val + (3 * d + 1) - b.val by omega]
    rfl
  unfold offset
  rw [arc, ← sub_sub_sub_cancel_right z b a, Fin.val_sub]
  by_cases h : (b - a).val ≤ (z - a).val
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma offset_shift (a b z : Label d) : offset b z =
    if offset a b ≤ offset a z then offset a z - offset a b
    else 3 * d + 1 - offset a b + offset a z := by
  unfold offset
  rw [← sub_sub_sub_cancel_right z b a, Fin.val_sub]
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]

namespace Level
variable {D : V → V → Prop} {w : V → ℝ} {S : Finset V} {c : V → Label d} {m : ℝ}
    (L : Level D w S c m)
include L

lemma nonempty (a : Label d) : ∃ i ∈ S, c i = a := by
  obtain ⟨i, hi⟩ := nonempty_of_sum_ne_zero ((L.mass a).trans_ne L.unit.ne')
  exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

lemma offset_mass (b : Label d) (a n : ℕ) (hn : a + n ≤ 3 * d + 1) :
    (∑ i ∈ S.filter (fun i => a ≤ offset b (c i) ∧ offset b (c i) < a + n), w i) =
      n * m := by
  classical
  induction n with
  | zero =>
    have no (x : V) : ¬(a ≤ offset b (c x) ∧ offset b (c x) < a) := by omega
    simp [no]
  | succ n ih =>
    let h : Label d := b + ⟨a + n, by omega⟩
    have eq (i) : c i = h ↔ offset b (c i) = a + n := by
      rw [show c i = h ↔ c i - b = h - b from sub_left_inj.symm]
      unfold h
      rw [add_sub_cancel_left, Fin.ext_iff]
      rfl
    have part (i) : (if a ≤ offset b (c i) ∧ offset b (c i) < a + (n + 1) then w i else 0) =
        (if a ≤ offset b (c i) ∧ offset b (c i) < a + n then w i else 0) +
          if c i = h then w i else 0 := by
      simp only [eq]
      split_ifs <;> first | omega | simp
    have add := L.mass h
    have prev := ih (by omega)
    simp only [cell, sum_filter] at add prev ⊢
    simp_rw [part, sum_add_distrib, add, prev]
    push_cast
    ring

lemma total : (∑ i ∈ S, w i) = ((3 * d + 1 : ℕ) : ℝ) * m := by
  let b : Label d := 0
  have roof (i : V) : offset b (c i) < 3 * d + 1 := offset_lt _ _
  simpa only [Nat.zero_le, Nat.zero_add, roof, and_self, filter_true] using
    L.offset_mass b 0 (3 * d + 1) (by omega)

end Level
end
end LeanCH.DirectCapstone.Contact
