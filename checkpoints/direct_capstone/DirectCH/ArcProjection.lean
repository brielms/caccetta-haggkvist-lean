import checkpoints.direct_capstone.DirectCH.FrameExit

/-! # The closest mixture of signed arc rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Table
variable {I X : Type} [Fintype I] [Fintype X]
  {C : I → X → ℝ} {p : I → ℝ} {z : X → ℝ}

def blend (C : I → X → ℝ) (p : I → ℝ) (x : X) := ∑ i, p i * C i x

def energy (z : X → ℝ) : ℝ := ∑ x, (z x)^2

/-- A checkable optimality certificate, including equality for every used row. -/
structure Contact (C : I → X → ℝ) (p : I → ℝ) (z : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  mix : ∀ x, blend C p x = z x
  lower : ∀ i, energy z ≤ eval C z i
  active : ∀ i, 0 < p i → eval C z i = energy z

lemma exchange (C : I → X → ℝ) (p : I → ℝ) (z : X → ℝ) :
    (∑ i, p i * eval C z i) = ∑ x, blend C p x * z x := by
  simp only [eval,blend,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

private lemma slope (y z : X → ℝ)
    (low : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → energy z ≤ energy (fun x => (1-t)*z x + t*y x)) :
    energy z ≤ ∑ x, y x * z x := by
  by_contra! bad
  let d := energy z - ∑ x, y x * z x
  let L := energy (fun x => y x - z x)
  have pd : 0 < d := sub_pos.mpr bad
  have nl : 0 ≤ L := sum_nonneg fun _ _ => sq_nonneg _
  have ps := add_pos_of_pos_of_nonneg pd nl
  let t := d / (d + L)
  have pt : 0 < t := div_pos pd ps
  have t1 : t ≤ 1 := (div_le_one ps).mpr (le_add_of_nonneg_right nl)
  have eq : energy (fun x => (1-t)*z x + t*y x) =
      energy z + t * (t * L - 2 * d) := by
    unfold d L energy
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have lt : t * L < 2 * d := by
    have h : t * (d + L) = d := div_mul_cancel₀ _ ps.ne'
    nlinarith only [h,mul_pos pt pd,pd]
  linarith only [low t pt.le t1, eq,mul_neg_of_pos_of_neg pt (sub_neg.mpr lt)]

theorem closest [Nonempty I] (C : I → X → ℝ) :
    ∃ p z, Contact C p z := by
  have co : Continuous (fun p => energy (blend C p)) := by
    unfold energy blend
    fun_prop
  obtain ⟨p,hp,best⟩ := BR.FiniteDual.simplex_compact.exists_isMinOn
    (BR.FiniteDual.simplex_nonempty (V := I)) co.continuousOn
  let z := blend C p
  have lo (i : I) : energy z ≤ eval C z i := by
    apply slope (C i) z
    intro t nt t1
    let q (j : I) := (1-t)*p j + if j = i then t else 0
    have hq : q ∈ BR.FiniteDual.simplex := by
      constructor
      · intro j
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr t1) (hp.1 j))
          (by split <;> simp [nt])
      · simp [q,sum_add_distrib,← mul_sum,hp.2]
    have eq : blend C q = fun x => (1-t)*z x + t*C i x := by
      ext x
      simp [z,blend,q,add_mul,ite_mul,sum_add_distrib,mul_assoc,← mul_sum]
    rw [← eq]
    exact best hq
  refine ⟨p,z,hp.1,hp.2,fun _ => rfl,lo,?_⟩
  intro i pi
  apply le_antisymm _ (lo i)
  by_contra! h
  have lt : (∑ j, p j * energy z) < ∑ j, p j * eval C z j :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (lo j) (hp.1 j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left h pi⟩
  rw [← sum_mul,hp.2,one_mul,exchange] at lt
  simp only [z,energy,sq,lt_self_iff_false] at lt

theorem Frame.strict {R : I → X → ℝ} (frame : Frame C R)
    (high : ∀ i, 0 < eval C z i) (x : X) : 0 < z x := by
  have swap : (∑ i, R i x * eval C z i) = z x := by
    rw [exchange C (fun i => R i x)]
    simp only [blend,mul_comm (R _ x) (C _ _), frame.2,ite_mul,one_mul,zero_mul]
    simp
  have some : ∃ i, 0 < R i x := by
    by_contra! h
    have e (i) := le_antisymm (h i) (frame.1 i x)
    have u := frame.2 x x
    simp [e] at u
  obtain ⟨i,pi⟩ := some
  exact (sum_pos' (s := univ) (f := fun j => R j x * eval C z j)
    (fun j _ => mul_nonneg (frame.1 j x) (high j).le)
    ⟨i, mem_univ _,mul_pos pi (high i)⟩).trans_eq swap

end Table

end
end LeanCH.DirectCapstone.SquareLift
