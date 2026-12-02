import checkpoints.compromise_generic_20261201.cg_TwoGroupTable
import checkpoints.compromise_generic_20261201.cg_BudgetArithmetic

namespace CH.CompromiseGeneric.TwoGroup
open Finset BudgetTable

theorem weighted_nonpos (v m : ℤ) (pos : 0 ≤ m) (bound : 0 < m → v ≤ 0) : v*m ≤ 0 := by
  by_cases zero : m = 0
  · simp [zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (bound (lt_of_le_of_ne pos (Ne.symm zero))) pos

theorem joint_sum {V : Type*} (B : Finset V) (col m : V → Nat)
    (s : Shape) (key a : Nat) (w : Weights)
    (base : bias s a w.basic + ∑ x ∈ B, rate s a (col x) (m x) w.basic ≤ 0)
    (rows : 0 < rowWeight w key a →
      3*((B.filter (fun x => m x = 2 ∧ col x ≠ 3)).card : ℤ) +
      2*((B.filter (fun x => m x = 1 ∧ col x = 0)).card : ℤ) + (if a = 3 then 1 else 4) ≤ 3*(s.neutrals : ℤ))
    (neutral : 0 < neutralWeight w key a →
      3*((B.filter (fun x => m x = 2 ∧ col x ≠ 0)).card : ℤ) +
      2*((B.filter (fun x => m x = 1 ∧ col x = 2)).card : ℤ) + (if a = 0 then 1 else 4) + 3*(s.degree : ℤ) ≤
        3*((s.neutrals : ℤ)+s.maxIn))
    (inc : 0 < ceilingWeight w a →
      ((B.filter (fun x => m x = 2)).card : ℤ) + 1 ≤ ceiling s) :
    constant s w key a + ∑ x ∈ B, effect s w key a (col x) (m x) ≤ 0 := by
  have r := weighted_nonpos _ (rowWeight w key a)
    (by unfold rowWeight; split <;> positivity) (fun p => sub_nonpos.mpr (rows p))
  have z := weighted_nonpos _ (neutralWeight w key a)
    (by unfold neutralWeight; split <;> positivity) (fun p => sub_nonpos.mpr (neutral p))
  have c := weighted_nonpos _ (ceilingWeight w a)
    (by unfold ceilingWeight; split <;> positivity) (fun p => sub_nonpos.mpr (inc p))
  simp_rw [effect,sum_add_distrib,←sum_filter]
  simp only [sum_const,nsmul_eq_mul,constant,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  linarith only [base,r,z,c]

end CH.CompromiseGeneric.TwoGroup
