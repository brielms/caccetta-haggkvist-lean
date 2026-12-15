import checkpoints.direct_capstone.DirectCH.GapPlay

/-! # Rounding a price-dependent real response with a uniform local budget -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

/-- Continuous choices are allowed after p is known. Only the upper
bound b is fixed in advance. -/
def Fractional (D : V → V → Prop) [DecidableRel D] (b : ℝ) : Prop :=
  ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∃ w : V → ℝ,
    (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≤ 1) ∧ (∃ j, w j = 1) ∧
    (∀ i, 0 < w i → ∑ j ∈ outN D i, (1 - w j) ≤ b) ∧
    ∑ j, w j * margin D p j ≤ 0

def weightLevel (t : ℝ) (u : V → Fin 3) (j : V) : ℝ :=
  if u j = 0 then 0 else if u j = 1 then t else 1

private lemma at_vertex {t x : ℝ} (pos : 0 < t) (lo : 0 ≤ x) (hi : x ≤ 1) (m : ℝ) :
    ∃ k : Fin 3,
      let z : ℝ := if k = 0 then 0 else if k = 1 then t else 1
      0 ≤ z ∧ (0 < z → 0 < x) ∧ (t ≤ x → 0 < z) ∧ z * m ≤ x * m := by
  by_cases px : 0 < x
  · rcases le_total m 0 with neg|nn
    · exact ⟨2,zero_le_one,fun _ => px,fun _ => one_pos,mul_le_mul_of_nonpos_right hi neg⟩
    by_cases mid : t ≤ x
    · exact ⟨1,pos.le,fun _ => px,fun _ => pos,mul_le_mul_of_nonneg_right mid nn⟩
    exact ⟨0,le_rfl,fun h => (lt_irrefl _ h).elim,fun h => (mid h).elim,
      mul_le_mul_of_nonneg_right lo nn⟩
  have zero : x = 0 := le_antisymm (not_lt.mp px) lo
  subst x
  exact ⟨0,le_rfl,fun h => h,fun h => (pos.not_ge h).elim,le_rfl⟩

/-- The output has only three possible weights per vertex. Every
successor omitted from an active row had original weight below t. -/
theorem round {t b : ℝ} (tp : 0 < t) (ts : t ≤ 1) (slack : b < 48 * (1 - t))
    {w p : V → ℝ} (lo : ∀ j, 0 ≤ w j) (hi : ∀ j, w j ≤ 1)
    (one : ∃ j, w j = 1) (cap : ∀ i, 0 < w i → ∑ j ∈ outN D i, (1 - w j) ≤ b)
    (score : ∑ j, w j * margin D p j ≤ 0) :
    ∃ u : V → Fin 3, (∀ j, 0 ≤ weightLevel t u j) ∧ (∃ j, 0 < weightLevel t u j) ∧
      SmallOmissions D (weightLevel t u) ∧ (∑ j, weightLevel t u j * margin D p j) ≤ 0 := by
  choose u hu using fun j => at_vertex tp (lo j) (hi j) (margin D p j)
  obtain ⟨v,hv⟩ := one
  refine ⟨u,fun j => (hu j).1,⟨v,(hu v).2.2.1 (hv ▸ ts)⟩,?_,?_⟩
  · intro i h
    let T := outN D i \ active (weightLevel t u)
    have lb (j) (hj : j ∈ T) : 1 - t ≤ 1 - w j := by
      refine sub_le_sub_left (le_of_not_ge ?_) _
      exact fun ge => (mem_sdiff.mp hj).2 (mem_active.mpr ((hu j).2.2.1 ge))
    have le : (T.card : ℝ) * (1 - t) ≤ b := by
      calc
        _ = ∑ _j ∈ T, (1 - t) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ j ∈ T, (1 - w j) := sum_le_sum lb
        _ ≤ ∑ j ∈ outN D i, (1 - w j) :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => sub_nonneg.mpr (hi j))
        _ ≤ b := cap i ((hu i).2.1 h)
    by_contra! big
    have c : (48 : ℝ) ≤ T.card := by exact_mod_cast (show 48 ≤ T.card from big)
    exact slack.not_ge ((mul_le_mul_of_nonneg_right c (sub_nonneg.mpr ts)).trans le)
  exact (sum_le_sum (fun j _ => (hu j).2.2.2)).trans score

theorem Fractional.row [Nonempty V] {b : ℝ} (ans : Fractional D b) (budget : b < 48)
    (hf : IsQFree D 3) : ∃ i, 3 * (outN D i).card + 1 ≤ Fintype.card V := by
  let t := min 1 ((48 - b) / 96)
  have pos : 0 < t := lt_min one_pos (by linarith only [budget])
  have ts : t ≤ 1 := min_le_left ..
  have slack : b < 48 * (1 - t) := by
    linarith only [budget,show t ≤ (48 - b) / 96 from min_le_right ..]
  let U := {u : V → Fin 3 // (∀ j, 0 ≤ weightLevel t u j) ∧
    (∃ j, 0 < weightLevel t u j) ∧ SmallOmissions D (weightLevel t u)}
  let f : U → V → ℝ := fun u => weightLevel t u.val
  have pick (p : V → ℝ) (np : ∀ i, 0 ≤ p i) :
      ∃ a, ∑ j, f a j * margin D p j ≤ 0 := by
    obtain ⟨w,lo,hi,one,cap,score⟩ := ans p np
    obtain ⟨u,nn,nz,small,ok⟩ := GapPotential.round pos ts slack lo hi one cap score
    exact ⟨⟨u,nn,nz,small⟩,ok⟩
  obtain ⟨a,_⟩ := pick (fun _ => 0) (fun _ => le_rfl)
  have : Nonempty U := ⟨a⟩
  exact adaptive hf (f := f) (fun v => v.property.1) (fun v => v.property.2.1)
    (fun v => v.property.2.2.below hf) pick

end
end LeanCH.DirectCapstone.GapPotential

namespace LeanCH.DirectCapstone
open Finset GapPotential

theorem literal_CH3_of_fractional_omissions {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {b : ℝ} (budget : b < 48) (answer : Fractional (chAdj G n) b) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk t => ch_noCycle_to_isQFree loop bad k hk (t.trans hq)
  obtain ⟨i,small⟩ := answer.row budget free
  rw [Fintype.card_fin] at small
  have bound := ch_minOutdeg_to_finset_card deg i
  omega

end LeanCH.DirectCapstone
