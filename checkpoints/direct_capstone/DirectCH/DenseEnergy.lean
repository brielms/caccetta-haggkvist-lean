import checkpoints.direct_capstone.DirectCH.RankThree
import checkpoints.direct_capstone.DirectCH.SeymourPack

/-! # An energy inequality for the sum of missing and double outgoing mass -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {B : Finset V} {w : V → ℝ}

def gapsIn (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (B : Finset V) (i : V) :=
  ∑ j ∈ B ∩ holes D i, w j

def exitsIn (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (B : Finset V) (i : V) :=
  ∑ j ∈ B ∩ outN D i, w j

/-- Count each missing pair in both orders. -/
def missing (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (B : Finset V) :=
  ∑ i ∈ B, w i * gapsIn D w B i

lemma charge_erase (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    {x : V} (hx : x ∈ B) :
    missing D w B = missing D w (B.erase x) + 2 * w x * gapsIn D w B x := by
  have step (i : V) : gapsIn D w B i = gapsIn D w (B.erase x) i +
      (if i ∈ holes D x then w x else 0) := by
    have e : x ∈ holes D i ↔ i ∈ holes D x := by
      simp [holes, ne_comm, and_comm]
    unfold gapsIn
    rw [← filter_mem_eq_inter, ← filter_mem_eq_inter, sum_filter, sum_filter,
      ← sum_erase_add _ _ hx]
    simp only [e]
  unfold missing
  rw [← sum_erase_add _ _ hx]
  have e : (∑ i ∈ B.erase x, w i * gapsIn D w B i) =
      (∑ i ∈ B.erase x, w i * gapsIn D w (B.erase x) i) + gapsIn D w B x * w x := by
    have z : gapsIn D w B x = ∑ i ∈ B.erase x, if i ∈ holes D x then w i else 0 := by
      unfold gapsIn
      rw [← filter_mem_eq_inter, sum_filter, ← sum_erase_add _ _ hx]
      simp [holes]
    rw [z, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [step i, mul_add, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [e]
  ring

lemma weighted_choice (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (ne : B.Nonempty) :
    ∃ i ∈ B, exitsIn D w B i ≤ gapsIn D w B i := by
  let _ : Nonempty B := ne.to_subtype
  obtain ⟨i, hi⟩ := weighted_secondNeighborhood_real (isQFree_subtype hf (· ∈ B))
    (fun x : B => nn x.val)
  refine ⟨i, i.property, ?_⟩
  unfold exitsIn gapsIn
  rw [← filter_mem_eq_inter, ← filter_mem_eq_inter, sum_filter, sum_filter,
    sum_subtype B (fun _ => Iff.rfl), sum_subtype B (fun _ => Iff.rfl)]
  simp only [outLoad, nonEdgeLoad, outN, sum_filter, holes, mem_filter, mem_univ, true_and] at hi ⊢
  convert hi using 1
  apply sum_congr rfl
  intro j _
  refine if_congr ?_ rfl rfl
  simp only [ne_eq, Subtype.ext_iff, ne_comm]

private lemma scalar {v g h t : ℝ} (nv : 0 ≤ v) (ng : 0 ≤ g)
    (pay : h ≤ g + t) :
    (max h 0)^2 ≤ (max (h - 2 * v) 0)^2 + 4 * v * g + t^2 := by
  rcases le_total h 0 with z | p
  · rw [max_eq_right z]
    nlinarith only [sq_nonneg (max (h - 2 * v) 0), sq_nonneg t, mul_nonneg nv ng]
  rw [max_eq_left p]
  rcases le_total (h - 2 * v) 0 with z | l
  · rw [max_eq_right z]
    nlinarith only [mul_le_mul_of_nonneg_right z ng, mul_le_mul_of_nonneg_left pay p,
      mul_le_mul_of_nonneg_left pay ng, sq_nonneg (h - t)]
  rw [max_eq_left l]
  nlinarith only [mul_le_mul_of_nonneg_left pay nv, sq_nonneg (2 * v - t)]

def Selection (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (B : Finset V) (c : ℝ) :=
  ∀ S ⊆ B, S.Nonempty → ∃ i ∈ S, gapsIn D w S i + 2 * exitsIn D w S i ≤ c * gapsIn D w S i

theorem energy {c h : ℝ} {t : V → ℝ} (nn : ∀ i, 0 ≤ w i) (nt : ∀ i, 0 ≤ t i)
    (nc : 0 ≤ c) (sel : Selection D w B c)
    (pay : ∀ i ∈ B, h ≤ gapsIn D w B i + 2 * exitsIn D w B i + t i)
    (ne : B.Nonempty ∨ h ≤ 0) :
    (max h 0)^2 ≤ 2 * c * missing D w B + ∑ i ∈ B, (t i)^2 := by
  induction B using Finset.strongInductionOn generalizing h with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with e | live
    · subst B
      have z := ne.resolve_left (by simp)
      simp [missing, max_eq_right z]
    obtain ⟨x, hx, good⟩ := sel B (by exact le_rfl) live
    have smaller : Selection D w (B.erase x) c := fun S sub => sel S (sub.trans (erase_subset _ _))
    have step (i) (hi : i ∈ B.erase x) :
        h - 2 * w x ≤ gapsIn D w (B.erase x) i + 2 * exitsIn D w (B.erase x) i + t i := by
      have m := pay i (mem_erase.mp hi).2
      unfold gapsIn exitsIn at m ⊢
      simp only [← filter_mem_eq_inter, sum_filter] at m ⊢
      rw [← sum_erase_add B (fun j => if j ∈ holes D i then w j else 0) hx,
        ← sum_erase_add B (fun j => if j ∈ outN D i then w j else 0) hx] at m
      have ex : x ∈ holes D i → x ∉ outN D i :=
        fun k a => (mem_filter.mp k).2.2.1 (mem_outN.mp a)
      split_ifs at m <;> first | exact (ex ‹_› ‹_›).elim | linarith only [m, nn x]
    have init := (pay x hx).trans (add_le_add_left good _)
    rcases (B.erase x).eq_empty_or_nonempty with e | live'
    · have u : B = {x} := by rw [← insert_erase hx, e, insert_empty_eq]
      have z : gapsIn D w B x = 0 := by simp [u, gapsIn, holes]
      rw [z, mul_zero, zero_add] at init
      have lo : max h 0 ≤ t x := max_le init (nt x)
      have z' : missing D w B = 0 := by unfold missing; rw [u, sum_singleton, ← u, z, mul_zero]
      rw [z', mul_zero, zero_add, u, sum_singleton]
      exact pow_le_pow_left₀ (le_max_right _ _) lo _
    have tail := ih _ (erase_ssubset hx) smaller step (.inl live')
    have ng : 0 ≤ gapsIn D w B x := sum_nonneg fun i _ => nn i
    have a := scalar (nn x) (mul_nonneg nc ng) init
    rw [charge_erase D w hx, ← sum_erase_add _ _ hx]
    linarith only [a, tail]

end
end LeanCH.DirectCapstone.RankOrder
