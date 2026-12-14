import checkpoints.direct_capstone.DirectCH.ArcHull
import checkpoints.direct_capstone.DirectCH.OpenLinks

/-! # An inverse for the full arc inequalities on a smallest violating support -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace ArcCore
open CH3Capstone Table
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

abbrev Edge (D : V → V → Prop) := {e : V × V // D e.1 e.2}

def coef (D : V → V → Prop) [DecidableRel D] (u v x : V) : ℝ :=
  (if D u x ∧ D v x then 2 else 0) - if D x v ∧ ¬(D u x ∨ x = u) then 1 else 0

def charges (D : V → V → Prop) [DecidableRel D] (e : Edge D) (x : V) :=
  coef D e.val.1 e.val.2 x

theorem score (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u v : V) :
    ∑ x, coef D u v x * w x = psi2Weight D w u v := by
  have expand (s : Finset V) : ∑ x ∈ s, w x = ∑ x, if x ∈ s then w x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [psi2Weight,expand,expand,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [coef,mem_inter,mem_outN,mem_sdiff,mem_inN,mem_union,mem_singleton]
  split_ifs <;> ring

def Strict (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ e, 0 < Table.eval (charges D) w e

def Bad (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : V → V → Prop) (_ : DecidableRel D),
    Fintype.card V = n ∧ IsQFree D 3 ∧ Nonempty (Edge D) ∧ ∃ w, Strict D w

/-- A positive common successor exists even at the boundary of the simplex. -/
lemma next {w : V → ℝ} (pay : Strict D w) {u v} (e : D u v) :
    ∃ x, D u x ∧ D v x ∧ 0 < w x := by
  have h := pay.2 ⟨(u,v),e⟩
  change 0 < ∑ x, coef D u v x * w x at h
  rw [score,psi2Weight] at h
  by_contra! none
  have a : (∑ x ∈ outN D u ∩ outN D v, w x) ≤ 0 :=
    sum_nonpos fun x hx => none x (mem_outN.mp (mem_inter.mp hx).1)
      (mem_outN.mp (mem_inter.mp hx).2)
  have b : 0 ≤ ∑ x ∈ inN D v \ (outN D u ∪ {u}), w x :=
    sum_nonneg fun x _ => pay.1 x
  linarith only [h,a,b]

theorem restrict (free : IsQFree D 3) (live : Nonempty (Edge D))
    {w : V → ℝ} (pay : Strict D w) :
    Bad (univ.filter fun x => 0 < w x).card := by
  let S := univ.filter fun x => 0 < w x
  let G (u v : S) := D u.val v.val
  let p (x : S) := w x.val
  have fg : IsQFree G 3 := isQFree_subtype free (· ∈ S)
  obtain ⟨⟨⟨u,v⟩,uv⟩⟩ := live
  obtain ⟨x,_,vx,px⟩ := next pay (show D u v from uv)
  obtain ⟨y,_,xy,py⟩ := next pay vx
  refine ⟨S, inferInstance, inferInstance, G, inferInstance, Fintype.card_coe S, fg,
    ⟨⟨(⟨x,mem_filter.mpr ⟨mem_univ _,px⟩⟩,⟨y,mem_filter.mpr ⟨mem_univ _,py⟩⟩),xy⟩⟩,
    p,fun u => pay.1 _,?_⟩
  rintro ⟨⟨i,j⟩,ij⟩
  have full := pay.2 ⟨(i.val,j.val),ij⟩
  change 0 < ∑ z, coef D i.val j.val z * w z at full
  change 0 < ∑ z : S, coef G i j z * p z
  refine full.trans_eq ?_
  calc
    _ = ∑ z ∈ S, coef D i.val j.val z * w z := by
      symm
      refine sum_subset (subset_univ _) fun z _ miss => ?_
      have hz : w z = 0 := le_antisymm (not_lt.mp fun h =>
        miss (mem_filter.mpr ⟨mem_univ _,h⟩)) (pay.1 z)
      rw [hz,mul_zero]
    _ = _ := by
      rw [← sum_attach]
      exact sum_congr rfl fun z _ => by simp [coef,G,p]

theorem boundary (free : IsQFree D 3) (live : Nonempty (Edge D))
    (least : ∀ n < Fintype.card V, ¬Bad n) : Table.Boundary (charges D) := by
  intro w nn z
  by_contra! pay
  apply least _ _ (restrict free live (w := w) ⟨nn,pay⟩)
  rw [← card_univ]
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  obtain ⟨x,hx⟩ := z
  exact fun sub => (mem_filter.mp (sub (mem_univ x))).2.ne hx.symm

end ArcCore

end
end LeanCH.DirectCapstone.SquareLift
