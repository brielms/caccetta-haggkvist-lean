import checkpoints.direct_capstone.DirectCH.ArcSupport
import checkpoints.direct_capstone.DirectCH.OpenThirteen

/-! # Restricting the unrestricted and open-walk tests to supports with exact unit charges -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace ArcCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

def Covered (D : V → V → Prop) : Prop :=
  ∀ u v, D u v → ∃ x, D u x ∧ D v x

def Full (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ R, Table.Frame (charges D) R

theorem Full.parents (full : Full D) (x : V) :
    ∃ u v, D u v ∧ D u x ∧ D v x := by
  obtain ⟨R,nn,inverse⟩ := full
  by_contra! none
  have le : ∑ e, charges D e x * R e x ≤ 0 := by
    refine sum_nonpos fun e _ => mul_nonpos_of_nonpos_of_nonneg ?_ (nn e x)
    have miss : ¬(D e.val.1 x ∧ D e.val.2 x) := fun h => none _ _ e.property h.1 h.2
    simp only [charges,coef,miss, ↓reduceIte]
    split <;> norm_num
  rw [inverse x x, ite_eq_left rfl] at le
  norm_num at le

theorem thirteen_not_full : ¬ Full Thirteen.edge := by
  have off : ∀ u v, Thirteen.edge u v → Thirteen.edge u 10 → ¬Thirteen.edge v 10 := by
    decide +kernel
  intro f
  obtain ⟨u,v,e,a,b⟩ := f.parents 10
  exact off u v e a b

/-- Only the least number of vertices is minimized. No choice of optimizer
or assumption on edge deletion enters the inverse. -/
theorem first_frame (free : IsQFree D 3) (live : Nonempty (Edge D))
    (least : ∀ n < Fintype.card V, ¬Bad n) {w : V → ℝ} (pay : Strict D w) :
    Covered D ∧ Full D := by
  have bd := boundary free live least
  have pos (i : V) : 0 < w i := (pay.1 i).lt_of_ne fun h => by
    obtain ⟨e,le⟩ := bd w pay.1 ⟨i,h.symm⟩
    exact (pay.2 e).not_ge le
  let _ : Nonempty V := ⟨live.some.val.1⟩
  let _ : Nonempty (Edge D) := live
  refine ⟨?_,Table.inverse bd pos pay.2⟩
  intro u v e
  obtain ⟨x,a,b,_⟩ := next pay e
  exact ⟨x,a,b⟩

/-- The graph player only has to supply a single arc for each price
on a graph passing the column tests. -/
def Test : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D],
    IsQFree D 3 → Nonempty (Edge D) → Covered D → Full D →
    ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → Psi2ArcWeighted D w

theorem Test.no_bad (test : Test) (n) : ¬Bad n := by
  intro h
  have some : ∃ m, Bad m := ⟨n,h⟩
  have least (m) (lt : m < Nat.find some) := Nat.find_min some lt
  obtain ⟨V,_,_,D,_,eq,free,live,w,pay⟩ := Nat.find_spec some
  obtain ⟨rel,full⟩ := first_frame free live (by rw [eq]; exact least) pay
  obtain ⟨⟨⟨u,v⟩,uv⟩⟩ := live
  obtain ⟨a,b,ab,small⟩ := test V D free ⟨⟨(u,v),uv⟩⟩ rel full w pay.1 ⟨u,v,uv⟩
  have g := pay.2 ⟨(a,b),ab⟩
  change 0 < ∑ x, coef D a b x * w x at g
  rw [score] at g
  exact g.not_ge small

end ArcCore

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open CH3Capstone SquareLift SquareLift.ArcCore Finset

theorem literal_CH3_of_arc_frame (test : ArcCore.Test) :
    CaccettaHaggkvistFixedQ 3 := by
  refine literal_CH3_of_psi2Arc_unweighted fun m D _ free live => ?_
  by_contra! bad
  obtain ⟨u,v,uv⟩ := live
  refine test.no_bad m ⟨Fin m,inferInstance,inferInstance,D,inferInstance,
    Fintype.card_fin _,free,⟨⟨(u,v),uv⟩⟩,fun _ => 1,fun _ => zero_le_one,?_⟩
  rintro ⟨⟨a,b⟩,ab⟩
  change 0 < ∑ x, coef D a b x * (1 : ℝ)
  rw [score, psi2Weight, sub_pos]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast bad a b ab

/-- A fixed length is optional. Any positive length may be used on each
support surviving the inverse and common-successor tests. -/
theorem literal_CH3_of_open_links
    (test : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D],
      IsQFree D 3 → Nonempty (Edge D) → Covered D → Full D →
      ∃ k, 0 < k ∧ OpenDual D k) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_arc_frame
  intro V _ _ D _ free live rel full w nn
  obtain ⟨k,hk,h⟩ := test V D free live rel full
  exact psi2Arc_of_automatonDual free (h.forget hk) w nn

end LeanCH.DirectCapstone
