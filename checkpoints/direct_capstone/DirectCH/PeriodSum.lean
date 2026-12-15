import checkpoints.direct_capstone.DirectCH.PeriodFour

/-! # Weighted row and column counts on the four-periodic ring -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PeriodFour
open Finset
open scoped Classical
noncomputable section

open ResidualFlow

variable {t : ℕ}

def jump (rev : Bool) (n i j : ℕ) : ℕ :=
  if rev then dist n j i else dist n i j

def shift (rev : Bool) (c : Fin 4) (k : ℕ) : Fin 4 :=
  ⟨(if rev then c.val + 4 - k%4 else c.val+k)%4, by omega⟩

lemma recover (rev : Bool) (i j : Slot t) :
    shift rev (tag i) (jump rev (12*t+4) i.val j.val) = tag j := by
  apply Fin.ext
  simp only [tag,jump,shift,dist]
  split_ifs <;> omega

lemma jump_sum {n : ℕ} (rev : Bool) (a : Fin n) (r : ℕ) (lt : r < n) (f : ℕ → ℝ) :
    (∑ j : Fin n, if 0 < jump rev n a.val j.val ∧ jump rev n a.val j.val ≤ r then
      f (jump rev n a.val j.val) else 0) =
    ∑ k ∈ range r, f (k+1) := by
  rw [← sum_filter]
  refine sum_bij (fun j _ => jump rev n a.val j.val - 1) ?_ ?_ ?_ ?_
  · intro j hj
    have := (mem_filter.mp hj).2
    rw [mem_range]
    omega
  · intro x hx y hy eq
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    apply Fin.ext
    unfold jump dist at ex ey eq
    split_ifs at ex ey eq <;> omega
  · intro k hk
    rw [mem_range] at hk
    have find : ∃ b : ℕ, b < n ∧ jump rev n a.val b = k+1 := by
      cases rev
      · refine ⟨if a.val+k+1 < n then a.val+k+1 else a.val+k+1-n, ?_⟩
        simp only [jump,dist,Bool.false_eq_true,ite_false]
        split_ifs <;> omega
      refine ⟨if k+1 ≤ a.val then a.val-(k+1) else n+a.val-(k+1), ?_⟩
      simp only [jump,dist,ite_true]
      split_ifs <;> omega
    obtain ⟨b,hb,e⟩ := find
    refine ⟨⟨b,hb⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change 0 < jump rev n a.val b ∧ jump rev n a.val b ≤ r
      omega
    change jump rev n a.val b - 1 = k
    omega
  · intro j hj
    have := (mem_filter.mp hj).2
    congr 1
    omega

def period (f : Fin 4 → ℝ) : ℝ := f 0 + f 1 + f 2 + f 3

lemma whole_period (rev : Bool) (c : Fin 4) (f : Fin 4 → ℝ) (n : ℕ) :
    (∑ k ∈ range (4*n), f (shift rev c (k+1))) = n * period f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have wrap (k : ℕ) : shift rev c (4*n+k+1) = shift rev c (k+1) := by
      apply Fin.ext
      unfold shift
      split_ifs <;> simp only <;> omega
    have four : (∑ k ∈ range 4, f (shift rev c (k+1))) = period f := by
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
      cases rev <;> fin_cases c <;> norm_num [period,shift] <;> ring
    simp_rw [wrap]
    rw [four]
    push_cast
    ring

lemma arc_sum (rev : Bool) (m : ℕ) (i : Slot t) (f : Fin 4 → ℝ) :
    (∑ k ∈ range (m * (4*t+1)), f (shift rev (tag i) (k+1))) =
    (m*t : ℕ) * period f + ∑ k ∈ range m, f (shift rev (tag i) (k+1)) := by
  rw [show m * (4*t+1) = 4*(m*t)+m by ring,sum_range_add,whole_period]
  have wrap (k : ℕ) : shift rev (tag i) (4*(m*t)+k+1) = shift rev (tag i) (k+1) := by
    apply Fin.ext
    simp only [shift]
    split_ifs <;> omega
  simp_rw [wrap]

lemma all_slots (f : Fin 4 → ℝ) :
    (∑ i : Slot t, f (tag i)) = ((3*t+1 : ℕ) : ℝ) * period f := by
  let F (k : ℕ) := f ⟨k%4,by omega⟩
  have e (k : ℕ) : F k = f (shift false 3 (k+1)) := by
    apply congrArg f
    apply Fin.ext
    simp [shift]
    omega
  change (∑ i : Fin (12*t+4), F i.val) = _
  rw [Fin.sum_univ_eq_sum_range F]
  simp_rw [e]
  rw [show 12*t+4 = 4*(3*t+1) by omega,whole_period]

end
end LeanCH.DirectCapstone.PeriodFour
