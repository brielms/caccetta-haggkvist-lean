import checkpoints.direct_capstone.DirectCH.RimPrices

/-! # Discounts as a function of the size of a deficient cut -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p : ℕ} {S H : Finset V}

private lemma step_cost {n u : ℕ} (pos : 0 < s) (base : d ≤ s)
    (bound : (u : ℝ) ≤ k * (60 * ((2 * s : ℕ) : ℝ) + 2 * d) +
      n * (d : ℝ) / ((2 * s : ℕ) : ℝ)) :
    (u : ℝ) * (d / (s : ℝ)) + n * (d : ℝ) ^ 2 / ((2 * s : ℕ) : ℝ) ^ 2 ≤
      122 * (k : ℝ) * d + n * (d : ℝ) ^ 2 / (s : ℝ) ^ 2 := by
  push_cast at bound ⊢
  have le : 60 * (2 * (s : ℝ)) + 2 * d ≤ 122 * (s : ℝ) := by
    linarith only [show (d : ℝ) ≤ s by exact_mod_cast base]
  have up := bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left le
    (Nat.cast_nonneg (α := ℝ) k)) _)
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right up
    (show 0 ≤ (d : ℝ) / s by positivity)) _) ?_
  field_simp
  nlinarith only [show 0 ≤ (n : ℝ) * d ^ 2 by positivity]

/-- On the dyadic interval (s,2s] only cuts with positive shortfall
incur a charge. A vertex pays only when in the corresponding region. -/
theorem tail (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (sp : SparseRows D d)
    (no : ¬ Packed D k) (j : ℕ) (pos : 0 < s) (base : d ≤ s) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧
      (∑ i, y i) ≤ 122 * (k : ℝ) * d * j + Fintype.card V * (d : ℝ) ^ 2 / (s : ℝ) ^ 2 ∧
      ∀ T, Shortfall D r T → s < T.card → T.card ≤ s * 2 ^ j → (d : ℝ) ≤ ∑ i ∈ T, y i := by
  induction j generalizing s with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · simp only [sum_const_zero]
      positivity
    intro T _ big small
    simp only [pow_zero,mul_one] at small
    exact (big.not_ge small).elim
  | succ j ih =>
    obtain ⟨U,bound,inc⟩ := region hf deg size sp no (show 0 < 2 * s by omega)
    obtain ⟨y,ny,upper,all⟩ := ih (s := 2 * s) (by omega) (by omega)
    let z (i) := if i ∈ U then (d : ℝ) / s else 0
    have nz (i) : 0 ≤ z i := by unfold z; split <;> positivity
    refine ⟨fun i => z i + y i,fun i => add_nonneg (nz i) (ny i),?_,?_⟩
    · have tot : (∑ i, z i) = U.card * ((d : ℝ) / s) := by simp [z]
      rw [sum_add_distrib,tot,Nat.cast_succ]
      linarith only [step_cost pos base bound,upper]
    intro T bad big small
    rw [sum_add_distrib]
    by_cases le : T.card ≤ 2 * s
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun i _ => ny i)
      rw [sum_congr rfl (g := fun _ => (d : ℝ) / s) (fun i hi => ite_eq_left (inc T bad le hi)),
        sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity : (0 : ℝ) < s),
        mul_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr big.le) (Nat.cast_nonneg _)
    refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => nz i) (all T bad (lt_of_not_ge le) ?_)
    rw [pow_succ] at small
    exact small.trans_eq (by ring)

/-- With s the square root of the order, the total discount from the
size bands is at most 124 d². The small region costs less than s/3. -/
theorem sum_bound {n h u : ℕ} {y : ℝ} (hk : 0 < k) (hb : 16 ≤ b)
    (eq : d = k * b) (big : 240 * d ^ 2 ≤ s) (close : n ≤ s * s + s + s)
    (core : h ≤ 16 * d * (2 * b) * k)
    (area : (u : ℝ) ≤ k * (60 * (s : ℝ) + 2 * d) + n * (d : ℝ) / s)
    (aux : y ≤ 122 * (k : ℝ) * d * b + n * (d : ℝ) ^ 2 / (s : ℝ) ^ 2) :
    h + u * ((1 : ℝ) / ((16 * d : ℕ) : ℝ)) + y ≤ s := by
  have E : (d : ℝ) = k * (b : ℝ) := by exact_mod_cast eq
  have K : 16 * (k : ℝ) ≤ d := by
    rw [E,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)
  have dp : 1 ≤ (d : ℝ) := by
    linarith only [K,show 1 ≤ (k : ℝ) by exact_mod_cast (show 1 ≤ k from hk)]
  have ds : 240 * (d : ℝ) ^ 2 ≤ s := by exact_mod_cast big
  have ds' : (d : ℝ) ≤ s := by nlinarith only [ds,dp]
  have ps : 20 ≤ (s : ℝ) := by nlinarith only [ds,dp]
  have sp : 0 < (s : ℝ) := by linarith only [ps]
  have pd : 0 < (d : ℝ) := by linarith only [dp]
  have hi : (n : ℝ) ≤ (s : ℝ) * s + s + s := by exact_mod_cast close
  have high : (n : ℝ) ≤ 11 / 10 * (s : ℝ) ^ 2 := by
    nlinarith only [hi,mul_le_mul_of_nonneg_right ps sp.le]
  have H : (h : ℝ) ≤ 32 * (d : ℝ) ^ 2 := by
    refine (Nat.cast_le.mpr core).trans ?_
    push_cast
    rw [E]
    exact le_of_eq (by ring)
  have B : n * (d : ℝ) / s ≤ 11 / 10 * (d : ℝ) * s := by
    rw [div_le_iff₀ sp]
    linarith only [mul_le_mul_of_nonneg_right high pd.le]
  have U : (u : ℝ) ≤ 5 * (d : ℝ) * s := by
    linarith only [area,B,mul_le_mul_of_nonneg_left ds' (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right K sp.le,mul_nonneg pd.le sp.le]
  have Q : n * (d : ℝ) ^ 2 / (s : ℝ) ^ 2 ≤ 11 / 10 * (d : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right high (sq_nonneg (d : ℝ))]
  have M : u * ((1 : ℝ) / ((16 * d : ℕ) : ℝ)) ≤ 5 / 16 * (s : ℝ) := by
    push_cast
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [U]
  linarith only [H,aux,Q,M,congrArg (fun z => (d : ℝ) * z) E,ds,sp]

end
end LeanCH.DirectCapstone.Wheel.Graded
