import checkpoints.direct_capstone.DirectCH.TransitSub
import checkpoints.direct_capstone.DirectCH.PotentialTen

/-! # An internal transition on the ten-vertex stationary obstruction -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone ArcCore
namespace Transit
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

def rate (D : V → V → Prop) [DecidableRel D] (u v x : V) : ℤ :=
  (if D u x then 2 else 0) + charge D x u v +
    (if D v x then 1 else 0) + (if v = x then 1 else 0) - 1

theorem expand (free : IsQFree D 3) (w : V → ℝ) (u v) :
    ∑ x, (rate D u v x : ℝ) * w x = price D w u v := by
  simp only [rate, Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_zero,Int.cast_ite,
    Int.cast_ofNat,charge_cast free,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,score]
  simp [price,out,ite_mul,mul_sum,mul_ite]

theorem good_of_rows {J : Type} [Fintype J] [Nonempty J] (free : IsQFree D 3)
    (u v : J → V) (arcs : ∀ j, D (u j) (v j))
    (paid : ∀ x, ∑ j, rate D (u j) (v j) x ≤ 0) : Good D := by
  intro w pw
  by_contra! bad
  have hi : 0 < ∑ j, price D w (u j) (v j) :=
    sum_pos (fun j _ => bad _ _ (arcs j)) univ_nonempty
  simp only [← expand free] at hi
  rw [sum_comm] at hi
  apply hi.not_ge
  refine sum_nonpos fun x _ => ?_
  rw [← sum_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast paid x) (pw x).le

end Transit

namespace Ten
theorem transit : Transit.Good edge := by
  exact Transit.good_of_rows free ![1,2,4,8] ![2,4,8,9]
    (by decide +kernel) (by decide +kernel)

theorem repair {X : Type} [Fintype X] [DecidableEq X]
    {D : X → X → Prop} [DecidableRel D] {c : X → Thirteen.V} {s : X → ℝ}
    (S : Sub Thirteen.edge D c s)
    (f : V → X) (inj : Function.Injective f)
    (label : ∀ j, c (f j) = 8) (onto : ∀ x, c x = 8 → ∃ j, f j = x)
    (copy : ∀ j k, D (f j) (f k) ↔ edge j k) : OpenDual D 4 :=
  Thirteen.restored S (transit.through 8 f inj label onto copy)

end Ten

end
end LeanCH.DirectCapstone.SquareLift
