import checkpoints.direct_capstone.DirectCH.LinkMix
import checkpoints.direct_capstone.DirectCH.ArcSupport

/-! # Testing the four-state inequalities on a distribution of walks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {k : ℕ}

variable {I : Type} [Fintype I]

namespace Sample

def edgeMass (B : Sample D k I) (t : ℕ) (u v : V) : ℝ :=
  ∑ i, if B.c i (t + 1) = u ∧ B.c i t = v then B.q i else 0

omit [DecidableRel D] in
theorem edge_test (B : Sample D k I) (t : ℕ) (g : V → V → ℝ) :
    (∑ u, ∑ v, B.edgeMass t u v * g u v) =
      ∑ i, B.q i * g (B.c i (t + 1)) (B.c i t) := by
  simp only [edgeMass,sum_mul]
  have swap (u : V) := sum_comm (s := univ) (t := univ)
    (f := fun v i => (if B.c i (t + 1) = u ∧ B.c i t = v then B.q i else 0) * g u v)
  simp_rw [swap]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [ite_mul,ite_and]

def links (B : Sample D k I) (pos : 0 < ∑ i, B.q i) : Links D k where
  p t v := ∑ i, if B.c i t = v then B.q i else 0
  f := B.edgeMass
  pos := by rw [sum_comm]; simpa
  nn t _ u v := sum_nonneg fun i _ => by split; exact B.nn _; exact le_rfl
  along t ht u v off := by
    refine sum_eq_zero fun i _ => ?_
    by_cases small : B.q i = 0
    · simp [small]
    refine ite_eq_right fun h => off ?_
    rw [← h.1, ← h.2]
    exact B.valid i ((B.nn i).lt_of_ne (Ne.symm small)) t ht
  source t _ u := by
    unfold edgeMass
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by by_cases h : B.c i (t + 1) = u <;> simp [h]
  target t _ v := by
    unfold edgeMass
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by by_cases h : B.c i t = v <;> simp [h]

end Sample

def charge (D : V → V → Prop) [DecidableRel D] (x u v : V) : ℤ :=
  (if u ∈ inN D x ∧ v ∈ inN D x then 2 else 0) -
  (if u ∈ outN D x ∧ v ∈ outN D x then 1 else 0) -
  (if u ∈ nonN D x ∧ v ∈ outN D x then 1 else 0)

lemma pays_iff (D : V → V → Prop) [DecidableRel D] (μ : V → V → ℝ) :
    Pays D μ ↔ ∀ x, (∑ u, ∑ v, μ u v * (charge D x u v : ℝ)) ≤ 0 := by
  have pair (S T : Finset V) (b : ℝ) :
      (∑ u, ∑ v, μ u v * (if u ∈ S ∧ v ∈ T then b else 0)) =
        b * ∑ u ∈ S, ∑ v ∈ T, μ u v := by
    rw [mul_sum]
    conv_rhs => rw [← univ_inter S, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : u ∈ S
    · simp only [h,true_and, ↓reduceIte,mul_ite,mul_zero]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
      exact sum_congr rfl fun v _ => mul_comm _ _
    simp [h]
  unfold Pays
  refine forall_congr' fun x => ?_
  simp only [charge, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_one,Int.cast_zero,
    mul_sub,sum_sub_distrib,pair,one_mul]
  constructor <;> intro h <;> linarith

def walkCost (D : V → V → Prop) [DecidableRel D] (k : ℕ) (c : ℕ → V) (x : V) :=
  ∑ t ∈ range k, charge D x (c (t + 1)) (c t)

theorem open_iff_mix (hk : 0 < k) :
    OpenDual D k ↔ ∃ (I : Type) (_ : Fintype I) (B : Sample D k I),
      0 < ∑ i, B.q i ∧ ∀ x, (∑ i, B.q i * (walkCost D k (B.c i) x : ℝ)) ≤ 0 := by
  have eq (L : Links D k) {J : Type} [Fintype J] (B : Sample D k J)
      (tests : ∀ t < k, ∀ g : V → V → ℝ, (∑ i, B.q i * g (B.c i (t + 1)) (B.c i t)) =
        ∑ u, ∑ v, L.f t u v * g u v) :
      Pays D L.arc ↔ ∀ x, (∑ i, B.q i * (walkCost D k (B.c i) x : ℝ)) ≤ 0 := by
    rw [pays_iff]
    refine forall_congr' fun x => ?_
    simp only [walkCost, Int.cast_sum, mul_sum]
    rw [sum_comm (s := (univ : Finset J))]
    have sumtest := sum_congr (rfl : range k = range k) (show ∀ t ∈ range k, (∑ i, B.q i * (charge D x (B.c i (t + 1)) (B.c i t) : ℝ)) =
      ∑ u, ∑ v, L.f t u v * (charge D x u v : ℝ) from fun t ht =>
        tests t (mem_range.mp ht) (fun u v => charge D x u v))
    rw [sumtest, sum_comm (s := range k)]
    simp only [Links.arc,sum_mul]
    apply iff_of_eq
    congr 1
    exact sum_congr rfl fun u _ => sum_comm
  constructor
  · rintro ⟨L,pay⟩
    obtain ⟨J,_,B,head,tests⟩ := L.realize hk k le_rfl
    refine ⟨J,inferInstance,B,?_,(eq L B tests).mp pay⟩
    have h := L.pos
    simp_rw [← head,Fiber.mass,sum_filter] at h
    rw [sum_comm] at h
    simpa using h
  rintro ⟨J,_,B,pos,pay⟩
  exact ⟨B.links pos,(eq _ B (fun t _ g => (B.edge_test t g).symm)).mpr pay⟩

end
end LeanCH.DirectCapstone.SquareLift
