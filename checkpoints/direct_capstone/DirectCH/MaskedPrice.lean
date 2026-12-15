import checkpoints.direct_capstone.DirectCH.MaskedSquare

/-! # Prices on the internal and crossing arcs of a square with matching edges omitted -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone ArcCore
namespace Masked

private def hit (i l : Fin 4) (a d : Bool) : Prop :=
  (i = l ∧ a) ∨ (i + 1 = l ∧ ¬d)

private instance (i l : Fin 4) (a d : Bool) : Decidable (hit i l a d) := by
  unfold hit
  infer_instance

private def coeff (i j l : Fin 4) (a b c d e : Bool) : ℤ :=
  (if hit i l a d ∧ hit j l b e then 2 else 0) -
    if hit l j c e ∧ ¬(hit i l a d ∨ l = i ∧ d) then 1 else 0

set_option maxHeartbeats 3500000 in
private theorem outside : ∀ (i : Fin 4) (a b c d e p : Bool),
    (d → ¬a) → (e → ¬b) → (d → b = p) → (d → p → ¬c) → (e → p → ¬a) →
    (d → ¬e) →
    (if a then 1 else 0) + 2 * (if b then 1 else 0) - 1 -
      (if d then (if p then 1 else 0) else 0) +
      (if e then (if p then 1 else 0) else 0) ≤
      ∑ l, coeff i (i + 1) l a b c d e := by
  decide +kernel

private theorem within : ∀ (i : Fin 4) (a b c d e : Bool), (d → ¬a) →
    (d → ¬e) → (if a then 1 else 0) - (if d then 1 else 0) - (if e then 1 else 0) ≤
      ∑ l, coeff i i l a b c d e := by
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

omit [Fintype V] in
private theorem reduce (D : V → V → Prop) [DecidableRel D] (i j l : Fin 4) (u v x : V) :
    coef (lift D) (i,u) (j,v) (l,x) =
      (coeff i j l (decide (D u x)) (decide (D v x)) (decide (D x v))
        (decide (x = u)) (decide (x = v)) : ℝ) := by
  simp [coef,lift,coeff,hit,show u ≠ x ↔ x ≠ u from ne_comm,show v ≠ x ↔ x ≠ v from ne_comm]

def count (D : V → V → Prop) [DecidableRel D] (a x : V) : ℝ := if D a x then 1 else 0

omit [DecidableEq V] in
lemma sum_count (D : V → V → Prop) [DecidableRel D] (a : V) :
    (∑ x, count D a x) = ((outN D a).card : ℝ) := by
  simp [count,outN]

omit [Fintype V] in
private theorem opposite (free : IsQFree D 3) (i : Fin 4) (u v x : V) (ne : u ≠ v) :
    count D u x + 2 * count D v x - 1 - (if x = u then count D v u else 0) +
      (if x = v then count D v u else 0) ≤
      ∑ l, coef (lift D) (i,u) (i + 1,v) (l,x) := by
  have h := outside i (decide (D u x)) (decide (D v x)) (decide (D x v))
    (decide (x = u)) (decide (x = v)) (decide (D v u))
  simp only [decide_eq_true_eq,decide_eq_decide] at h
  have k := h (by rintro rfl; exact isQFree_irrefl (by decide) free _)
    (by rintro rfl; exact isQFree_irrefl (by decide) free _)
    (by rintro rfl; rfl)
    (by rintro rfl; exact isQFree_asym (by decide) free)
    (by rintro rfl; exact isQFree_asym (by decide) free)
    (by rintro rfl; exact ne)
  simp only [count,reduce]
  exact_mod_cast k

theorem crossing (free : IsQFree D 3) (i : Fin 4) (u v : V) (ne : u ≠ v) :
    ((outN D u).card : ℝ) + 2 * (outN D v).card - Fintype.card V ≤
      psi2Weight (lift D) (fun _ => 1) (i,u) (i + 1,v) := by
  rw [← score,Fintype.sum_prod_type,sum_comm]
  have h := sum_le_sum (s := univ) (fun x _ => opposite free i u v x ne)
  simpa [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_count] using h

theorem internal (free : IsQFree D 3) (i : Fin 4) (u v : V) (edge : D u v) :
    ((outN D u).card : ℝ) - 2 ≤
      psi2Weight (lift D) (fun _ => 1) (i,u) (i,v) := by
  have ne : u ≠ v := fun e => isQFree_irrefl (by decide) free _ (e ▸ edge)
  have low (x : V) : count D u x - (if x = u then 1 else 0) - (if x = v then 1 else 0) ≤
      ∑ l, coef (lift D) (i,u) (i,v) (l,x) := by
    have h := within i (decide (D u x)) (decide (D v x)) (decide (D x v))
      (decide (x = u)) (decide (x = v))
    simp only [decide_eq_true_eq] at h
    have k := h (by rintro rfl; exact isQFree_irrefl (by decide) free _)
      (by rintro rfl; exact ne)
    simp only [count,reduce]
    exact_mod_cast k
  rw [← score,Fintype.sum_prod_type,sum_comm]
  have h := sum_le_sum (s := univ) (fun x _ => low x)
  simp [sum_sub_distrib,sum_count] at h
  simp only [mul_one]
  linarith only [h]

end Masked

end
end LeanCH.DirectCapstone.SquareLift
