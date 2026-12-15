import checkpoints.direct_capstone.DirectCH.BlockTransit

/-! # Two four-step walks with an internal transition and unrestricted endpoints -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone ArcCore
namespace Transit
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {B : I → I → Prop} [DecidableRel B] {D : V → V → Prop} [DecidableRel D]
  {c : V → I} {s : V → ℝ}

/-- The entrance and exit need not have the same law. All scores here
depend only on the graph inside the indicated fiber. -/
def Through (D : V → V → Prop) [DecidableRel D] (c : V → I) (i : I) : Prop :=
  ∀ w : V → ℝ, (∀ x, 0 < w x) → ∃ u v, c u = i ∧ c v = i ∧ D u v ∧
    2 * inside D c w u + psi2Weight D (part c w i) u v +
      inside D c w v + w v ≤ total c w i

/-- The quotient routes are a-b-d-e-f and a-g-i-i-j.
The repeated i is priced by the diagonal of the same table. -/
def Routes (B : I → I → Prop) [DecidableRel B] (a b d e f g i j : I) : Prop :=
  B a b ∧ B b d ∧ B d e ∧ B e f ∧ B a g ∧ B g i ∧ B i j ∧
    ∀ x, 3 * (charge B x a b + charge B x b d + charge B x d e + charge B x e f +
      charge B x a g + charge B x g i + charge B x i i + charge B x i j) +
      (if x = f then 2 else 0) + (if x = j then 2 else 0) ≤ 0

lemma cost {a b d e f g i j : I} (free : IsQFree B 3) (R : Routes B a b d e f g i j)
    (W : I → ℝ) (nn : ∀ x, 0 ≤ W x) :
    3 * (psi2Weight B W a b + psi2Weight B W b d + psi2Weight B W d e + psi2Weight B W e f +
      psi2Weight B W a g + psi2Weight B W g i + psi2Weight B W i i + psi2Weight B W i j) +
      2 * W f + 2 * W j ≤ 0 := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := R
  let K (x) := 3 * (charge B x a b + charge B x b d + charge B x d e + charge B x e f +
    charge B x a g + charge B x g i + charge B x i i + charge B x i j) +
    (if x = f then 2 else 0) + (if x = j then 2 else 0)
  have low : ∑ x, (K x : ℝ) * W x ≤ 0 :=
    sum_nonpos fun x _ => mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (show K x ≤ 0 from h x)) (nn x)
  simp only [K,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_ite,Int.cast_zero,
    charge_cast free,add_mul,mul_assoc,sum_add_distrib,← mul_sum,score,ite_mul,zero_mul] at low
  simpa only [mul_add, sum_ite_eq',mem_univ, ↓reduceIte] using low

theorem open_of_through {a b d e f g i j : I} (S : Sub B D c s)
    (R : Routes B a b d e f g i j) (T : Through D c i) : OpenDual D 4 := by
  obtain ⟨y,_,_⟩ := representative S (fun _ => 0) (fun _ => le_rfl) i
  let _ : Nonempty V := ⟨y⟩
  by_contra no
  obtain ⟨w,pw,strict⟩ := separator S.free no
  have nn (u) := (pw u).le
  choose p hp good using representative S w nn
  obtain ⟨u,v,hu,hv,uv,hpass⟩ := T w pw
  have cap := cost S.base R (total c w) (fun x =>
    sum_nonneg fun t _ => by unfold part; split; exact nn _; exact le_rfl)
  obtain ⟨ab,bd,de,ef,ag,gi,ij,_⟩ := R
  have step (l m) (h : B l m) := S.edge (u := p l) (v := p m) (by rwa [hp,hp])
  have t := strict _ _ _ _ _ (step _ _ ab) (step _ _ bd) (step _ _ de) (step _ _ ef)
  have gu : B (c (p g)) (c u) := by rwa [hp,hu]
  have vj : B (c v) (c (p j)) := by rwa [hp,hv]
  have r := strict _ _ _ _ _ (step _ _ ag) (S.edge gu) uv (S.edge vj)
  have cr (l m) (h : B l m) := cross S w (u := p l) (v := p m) (by rwa [hp,hp])
  rw [cr _ _ ab,cr _ _ bd,cr _ _ de,cr _ _ ef] at t
  rw [cr _ _ ag,cross S w gu,internal S w (hu.trans hv.symm),cross S w vj] at r
  simp only [hp,hu,hv] at t r
  have pos : 0 ≤ inside D c w (p a) := sum_nonneg fun x _ =>
    mul_nonneg (by unfold incoming; split <;> norm_num) (nn x)
  linarith only [t,r,hpass,cap,pos,good a,good b,good d,good e,good f,good g,good j,
    pw (p f),pw (p j)]

end Transit

namespace Thirteen
theorem detour : Transit.Routes edge 3 4 1 2 5 7 8 0 := by
  unfold Transit.Routes
  decide +kernel

theorem restored {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {c : V → Thirteen.V} {s : V → ℝ}
    (S : Sub edge D c s) (T : Transit.Through D c 8) : OpenDual D 4 :=
  Transit.open_of_through S detour T

end Thirteen

end
end LeanCH.DirectCapstone.SquareLift
