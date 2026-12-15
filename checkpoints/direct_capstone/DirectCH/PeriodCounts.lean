import checkpoints.direct_capstone.DirectCH.PeriodSum

/-! # The two radii and the incoming stationary sum -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PeriodFour
open Finset
open scoped Classical
noncomputable section

open ResidualFlow

variable {t : ℕ}

def kind (x : Vertex t) := tag x.1

def sizeSum (f : Fin 4 → ℝ) (i : Fin 4) := (width i : ℝ) * f i

def link (rev : Bool) (m : ℕ) (x y : Vertex t) : Prop :=
  if rev then band m y x else band m x y

instance linkDec (rev : Bool) (m : ℕ) : DecidableRel (link (t := t) rev m) :=
  fun _ _ => by unfold link; infer_instance

private lemma one_block (rev : Bool) {m : ℕ} (hm : m ≤ 2)
    (i : Slot t) (a : Fin (width (tag i))) (j : Slot t) (f : Fin 4 → ℝ) :
    (∑ b : Fin (width (tag j)), if link rev m (t := t) ⟨i,a⟩ ⟨j,b⟩ then f (tag j) else 0) =
    (if i = j then ((m * inner (tag i) : ℕ) : ℝ) * f (tag i) else 0) +
    (if 0 < jump rev (12*t+4) i.val j.val ∧ jump rev (12*t+4) i.val j.val ≤ m * (4*t+1)
      then sizeSum f (shift rev (tag i) (jump rev (12*t+4) i.val j.val)) else 0) := by
  rw [recover]
  by_cases eq : i = j
  · subst j
    have lt : m * inner (tag i) < width (tag i) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (show m ≤ 3 by omega)) (widths _)
    have h := jump_sum rev a _ lt (fun _ => f (tag i))
    cases rev <;> simpa [link, band, jump, dist] using h
  rw [ite_eq_right eq,zero_add]
  cases rev <;> simp [link,band,eq,Ne.symm eq,jump,sizeSum]

lemma link_sum (rev : Bool) {m : ℕ} (hm : m ≤ 2) (x : Vertex t) (f : Fin 4 → ℝ) :
    (∑ y, if link rev m x y then f (kind y) else 0) =
    ((m * inner (kind x) : ℕ) : ℝ) * f (kind x) +
      ((m*t : ℕ) * period (sizeSum f) +
      ∑ k ∈ range m, sizeSum f (shift rev (kind x) (k+1))) := by
  obtain ⟨i,a⟩ := x
  rw [Fintype.sum_sigma]
  simp only [kind,one_block rev hm,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  have lt : m * (4*t+1) < 12*t+4 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) (by omega)
  rw [jump_sum rev i _ lt (fun k => sizeSum f (shift rev (tag i) k)),arc_sum]

lemma sum_by_type (t : ℕ) (f : Fin 4 → ℝ) :
    (∑ x : Vertex t, f (kind x)) = ((3*t+1 : ℕ) : ℝ) * period (sizeSum f) := by
  rw [Fintype.sum_sigma]
  simp only [kind,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact all_slots (sizeSum f)

theorem order (t : ℕ) : Fintype.card (Vertex t) = 3 * (28*t+8) + 4 := by
  have h := sum_by_type t (fun _ => 1)
  have h28 : period (sizeSum (fun _ => 1)) = 28 := by norm_num [period,sizeSum,width]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,h28] at h
  push_cast at h
  apply Nat.cast_injective (R := ℝ)
  push_cast
  linarith only [h]

lemma weight_in (x : Vertex t) (f : Fin 4 → ℝ) :
    (∑ y ∈ inN (graph t) x, f (kind y)) =
      (inner (kind x) : ℝ) * f (kind x) +
      ((t : ℝ) * period (sizeSum f) + sizeSum f (shift true (kind x) 1)) := by
  rw [inN,sum_filter]
  simpa only [link,ite_true,graph,one_mul,sum_range_one,zero_add] using
    link_sum true (m := 1) (by omega) x f

theorem regular (t : ℕ) : IsOutRegular (graph t) (28*t+8) := by
  intro x
  have h := link_sum false (m := 1) (by omega) x (fun _ => 1)
  have c : ((outN (graph t) x).card : ℝ) =
      ∑ y, if link false 1 x y then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [outN,graph,link]
  rw [← c] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h]
  generalize kind x = i
  fin_cases i <;> norm_num [period,sizeSum,shift,inner,width] <;> ring

def excess (i : Fin 4) : ℝ :=
  if i = 0 then -1 else if i = 1 then 3 else if i = 2 then 1 else -3

theorem local_exact (x : Vertex t) :
    ((inN (graph t) x).card : ℝ) + ((ResidualFlow.secondOutN (graph t) x).card : ℝ) -
      2 * ((28*t+8 : ℕ) : ℝ) = excess (kind x) := by
  have c : ((outN (band 2) x).card : ℝ) =
      ∑ y, if link false 2 x y then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [outN,link]
  have inc := weight_in x (fun _ => 1)
  rw [sum_const, nsmul_eq_mul, mul_one] at inc
  rw [link_sum false (m := 2) (by omega) x (fun _ => 1)] at c
  have w : ((28*t+8 : ℕ) : ℝ) + (ResidualFlow.secondOutN (graph t) x).card =
      ((outN (band 2) x).card : ℝ) := by
    have h := second_exact x
    rw [regular t x] at h
    exact_mod_cast h
  rw [c] at w
  rw [inc]
  generalize kind x = i at w ⊢
  fin_cases i <;>
    norm_num [period,sizeSum,shift,inner,width,excess,sum_range_succ] at w ⊢ <;>
    linarith only [w]

theorem local_upper (x : Vertex t) :
    ((inN (graph t) x).card : ℝ) + ((ResidualFlow.secondOutN (graph t) x).card : ℝ) -
      2 * ((28 * t + 8 : ℕ) : ℝ) ≤ excess (kind x) :=
  (local_exact x).le

end
end LeanCH.DirectCapstone.PeriodFour
