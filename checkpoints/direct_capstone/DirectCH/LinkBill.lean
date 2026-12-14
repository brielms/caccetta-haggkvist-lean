import checkpoints.direct_capstone.DirectCH.LinkSub

/-! # The exact price of changing both endpoints of a link -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open ArcCore

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {B : I → I → Prop} [DecidableRel B] {D : V → V → Prop} [DecidableRel D]
  {c : V → I} {s : V → ℝ} {k : ℕ}

def toll (D : V → V → Prop) [DecidableRel D] (μ : V → V → ℝ) (x : V) :=
  ∑ u, ∑ v, μ u v * coef D u v x

def send (μ : V → V → ℝ) (x : V) := ∑ y, μ x y
def recv (μ : V → V → ℝ) (x : V) := ∑ y, μ y x

lemma charge_cast (hf : IsQFree D 3) (u v x : V) :
    (charge D x u v : ℝ) = coef D u v x := by
  simp only [charge,coef,CH3Capstone.mem_nonN,mem_inN,mem_outN,Int.cast_sub,Int.cast_ite,
    Int.cast_ofNat,Int.cast_one,Int.cast_zero]
  by_cases e : u = x
  · subst u; simp [isQFree_irrefl (by decide) hf]
  by_cases hu : D u x
  · simp [hu,isQFree_asym (by decide) hf hu]
  by_cases xu : D x u <;> simp [e,Ne.symm e,hu,xu]

namespace Sub

def tailTerm (D : V → V → Prop) [DecidableRel D] (c : V → I) (x u : V) :=
  incoming D c x u + (if u = x then 1 else 0) - (if c u = c x then 1 else 0)

omit [Fintype I] in
lemma split (S : Sub B D c s) (x u v : V) (e : B (c u) (c v)) :
    coef D u v x = coef B (c u) (c v) (c x) + tailTerm D c x u +
      2 * incoming D c x v := by
  have ne : c u ≠ c v := fun h => isQFree_irrefl (by decide) S.base _ (h ▸ e)
  by_cases ux : c u = c x
  · have xv : c x ≠ c v := ux ▸ ne
    have arc : B (c x) (c v) := ux ▸ e
    have a : D x v := S.edge arc
    have rev := isQFree_asym (by decide) S.free a
    have rev' := isQFree_asym (by decide) S.base arc
    by_cases z : u = x
    · subst u
      simp [coef,tailTerm,incoming,rev,rev',isQFree_irrefl (by decide) S.free,
        isQFree_irrefl (by decide) S.base,Ne.symm xv]
    by_cases h : D u x <;>
      norm_num [coef,tailTerm,incoming,ux,a,rev,rev',h,z,Ne.symm z,Ne.symm xv]
  have z : u ≠ x := fun h => ux (congrArg c h)
  by_cases vx : c v = c x
  · have arc : B (c u) (c x) := vx ▸ e
    have a := S.edge (u := u) (v := x) arc
    by_cases h : D v x <;>
      norm_num [coef,tailTerm,incoming,ux,vx,z,arc,a,h,isQFree_irrefl (by decide) S.base]
  simp [coef,tailTerm,incoming,ux,vx,z,Ne.symm z,Ne.symm ux,S.between _ _ ux,
    S.between _ _ vx,S.between _ _ (Ne.symm vx)]

def inner (D : V → V → Prop) [DecidableRel D] (c : V → I) (s : V → ℝ) (x : V) :=
  ∑ u, s u * incoming D c x u

theorem lifted (S : Sub B D c s) (μ : I → I → ℝ) (ok : ∀ i j, ¬ B i j → μ i j = 0) (x : V) :
    toll D (spread c s μ) x = toll B μ (c x) +
      (inner D c s x + s x - 1) * send μ (c x) + 2 * inner D c s x * recv μ (c x) := by
  have prod (u v : V) : spread c s μ u v * coef D u v x =
      s u * (s v * (μ (c u) (c v) * coef B (c u) (c v) (c x))) +
      spread c s μ u v * tailTerm D c x u + spread c s μ u v * (2 * incoming D c x v) := by
    by_cases e : B (c u) (c v)
    · rw [S.split x u v e,spread]; ring
    simp [spread,ok _ _ e]
  have first : (∑ u, ∑ v, s u * (s v * (μ (c u) (c v) * coef B (c u) (c v) (c x)))) =
      toll B μ (c x) := by
    simp_rw [← mul_sum]
    have r (u : V) := S.average (fun j => μ (c u) j * coef B (c u) j (c x))
    simp_rw [r]
    exact S.average (fun i => ∑ j, μ i j * coef B i j (c x))
  have t : (∑ u, ∑ v, spread c s μ u v * tailTerm D c x u) =
      (inner D c s x + s x - 1) * send μ (c x) := by
    have eq : (∑ u, s u * tailTerm D c x u) = inner D c s x + s x - 1 := by
      have a := S.unit (c x)
      simp only [Fiber.mass,sum_filter] at a
      simp [tailTerm,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_ite,inner,a]
    rw [← eq,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul,S.row]
    by_cases e : c u = c x
    · rw [e,send]; ring
    simp [tailTerm,incoming,e,show u ≠ x from fun h => e (congrArg c h)]
  have h : (∑ u, ∑ v, spread c s μ u v * (2 * incoming D c x v)) =
      2 * inner D c s x * recv μ (c x) := by
    rw [sum_comm,inner,mul_sum,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul,S.col]
    by_cases e : c v = c x
    · rw [e,recv]; ring
    simp [incoming,e]
  unfold toll
  simp only [prod,sum_add_distrib,first,t,h]
  rfl

end Sub

end
end LeanCH.DirectCapstone.SquareLift
