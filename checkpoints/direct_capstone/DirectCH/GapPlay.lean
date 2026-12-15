import checkpoints.direct_capstone.DirectCH.GapAdaptiveRows

/-! # Choosing the omitted vertices after seeing the row weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

variable {U : Type} [Fintype U]

/-- The local proof concerns only omitted successors of retained vertices.
The proof can be different for every profile in the family. -/
theorem adaptive [Nonempty V] [Nonempty U] (hf : IsQFree D 3)
    {f : U → V → ℝ} (nn : ∀ a i, 0 ≤ f a i) (nz : ∀ a, ∃ i, 0 < f a i)
    (localTest : ∀ a, Contact.Below D (fun _ => 1) (active (f a)) univ)
    (answer : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∃ a, (∑ j, f a j * margin D p j) ≤ 0) :
    ∃ i, 3 * (outN D i).card + 1 ≤ Fintype.card V := by
  obtain ⟨q,nq,one,base⟩ := (response_iff_mixture D f).mp answer
  have pos : ∃ a, 0 < q a := by
    by_contra! no
    exact (show (∑ a, q a) ≤ 0 from sum_nonpos fun a _ => no a).not_gt
      (by rw [one]; norm_num)
  obtain ⟨a,pa⟩ := pos
  obtain ⟨j,hj⟩ := nz a
  have nn' (i) : 0 ≤ mixture f q i := sum_nonneg fun u _ => mul_nonneg (nq u) (nn u i)
  have pj : 0 < mixture f q j := lt_of_lt_of_le (mul_pos pa hj)
    (single_le_sum (f := fun u => q u * f u j)
      (fun u _ => mul_nonneg (nq u) (nn u j)) (mem_univ a))
  obtain ⟨i,_,le⟩ := Contact.small_row_nonnegative hf nn' ⟨j,pj⟩ base
    (fun _ => zero_le_one) (mixture_below nn nq localTest)
  simp only [outgoing,sum_const,nsmul_eq_mul,mul_one,card_univ] at le
  rw [add_comm] at le
  exact ⟨i,by exact_mod_cast le⟩

/-- The chosen set may omit any number of vertices globally. -/
def Mask (D : V → V → Prop) [DecidableRel D] (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, (outN D i \ S).card ≤ 47

theorem masks [Nonempty V] (hf : IsQFree D 3)
    (answer : ∀ p : V → ℝ, (∀ i, 0 ≤ p i) →
      ∃ S : Finset V, Mask D S ∧ ∑ j ∈ S, margin D p j ≤ 0) :
    ∃ i, 3 * (outN D i).card + 1 ≤ Fintype.card V := by
  classical
  let U := {S : Finset V // Mask D S}
  obtain ⟨S,a,_⟩ := answer (fun _ => 0) (fun _ => le_rfl)
  have : Nonempty U := ⟨⟨S,a⟩⟩
  let f : U → V → ℝ := fun a j => if j ∈ a.val then 1 else 0
  have onSet (a : U) : active (f a) = a.val := by
    ext i
    by_cases hi : i ∈ a.val <;> simp [active,f,hi]
  refine adaptive (f := f) hf (fun a i => by unfold f; split <;> norm_num) ?_ ?_ ?_
  · intro a
    obtain ⟨j,hj⟩ := a.property.1
    exact ⟨j,by simp [f,hj]⟩
  · intro a
    apply SmallOmissions.below hf
    intro i hi
    rw [onSet]
    exact a.property.2 i (by rw [← onSet]; exact mem_active.mpr hi)
  intro p np
  obtain ⟨S,good,le⟩ := answer p np
  refine ⟨⟨S,good⟩,?_⟩
  simpa only [f,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] using le

end
end LeanCH.DirectCapstone.GapPotential

namespace LeanCH.DirectCapstone
open Finset GapPotential

theorem literal_CH3_of_adaptive_omissions {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (answer : ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) →
      ∃ S : Finset (Fin n), Mask (chAdj G n) S ∧ ∑ j ∈ S, margin (chAdj G n) p j ≤ 0) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk t => ch_noCycle_to_isQFree loop bad k hk (t.trans hq)
  obtain ⟨i,small⟩ := masks free answer
  rw [Fintype.card_fin] at small
  have bound := ch_minOutdeg_to_finset_card deg i
  omega

end LeanCH.DirectCapstone
