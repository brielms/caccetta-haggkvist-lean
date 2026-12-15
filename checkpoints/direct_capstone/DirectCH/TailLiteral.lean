import checkpoints.direct_capstone.DirectCH.TailBound
import checkpoints.direct_capstone.DirectCH.BiSeymour3Free

/-! # Literal cycle tests using the lower outdegree distribution -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Tail

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- A counterexample at the target density needs more than fifteen
percent of its vertices below 104 percent of the minimum. -/
theorem many_low [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (hmin : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r) :
    3 * Fintype.card V < 20 * (univ.filter fun i => 25 * (outN D i).card < 26 * r).card := by
  by_contra! few
  let k := (26 * r + 24) / 25
  let T := univ.filter fun i => 25 * (outN D i).card < 26 * r
  let f (i) := 2 * (k - (outN D i).card) - 1
  have loss : ∑ i, f i ≤ T.card * (2 * (k - r)) := by
    calc
      _ = ∑ i ∈ T, f i := by
        symm
        apply sum_subset (subset_univ T)
        intro i _ hi
        have ge : 26 * r ≤ 25 * (outN D i).card :=
          le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
        unfold f k
        omega
      _ ≤ ∑ _ ∈ T, 2 * (k - r) := by
        apply sum_le_sum
        intro i _
        have := hmin i
        unfold f
        omega
      _ = _ := by rw [sum_const,smul_eq_mul]
  let n := Fintype.card V
  have budget : 12500000 * (∑ i, f i) ≤ n * (3750000 * (k - r)) := by
    calc
      _ ≤ 12500000 * (T.card * (2 * (k - r))) := Nat.mul_le_mul_left _ loss
      _ = 20 * T.card * (1250000 * (k - r)) := by ring
      _ ≤ 3 * n * (1250000 * (k - r)) := Nat.mul_le_mul_right _ few
      _ = _ := by ring
  have gap : 3750000 * (k - r) < 26 * (500000 * k - 171351 * n) := by
    unfold k n
    omega
  have bad := (distribution hf k).trans budget
  rw [Nat.mul_comm 26,Nat.mul_assoc] at bad
  exact (Nat.mul_lt_mul_of_pos_left gap Fintype.card_pos).not_ge bad

end Tail

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open Finset SquareLift

/-- Any threshold violating the integer distribution inequality suffices. -/
theorem literal_CH3_of_degree_list {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    (test : ∃ k : ℕ, 12500000 * (∑ i, (2 * (k - (outN (chAdj G n) i).card) - 1)) <
      26 * n * (500000 * k - 171351 * n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree loop bad k hk (h.trans hq)
  obtain ⟨k,lt⟩ := test
  have no := Tail.distribution free k
  rw [Fintype.card_fin] at no
  exact lt.not_ge no

/-- At most 15 percent of the vertices may miss the higher degree. -/
theorem literal_CH3_of_many_high {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (few : 20 * (univ.filter fun i => 25 * (outN (chAdj G n) i).card < 26 * r).card ≤ 3 * n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree loop bad k hk (h.trans hq)
  have no := Tail.many_low free hr (ch_minOutdeg_to_finset_card deg) (by simpa using size)
  rw [Fintype.card_fin] at no
  exact no.not_ge few

/-- At the sharp coefficient, any positive fraction in the mixed
bound suffices for the fixed-cutoff conjecture. -/
theorem literal_CH3_of_mixed_tail {α : ℝ} (ap : 0 < α) (al : α ≤ 1)
    (bound : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop)
      [DecidableRel D], IsQFree D 3 → Tail.Mixed D α (1 / 3)) :
    CaccettaHaggkvistFixedQ 3 := by
  intro n r G hn _hr size loop deg
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra bad
  let D := chAdj G n
  have free : IsQFree D 3 := ch_noCycle_to_isQFree loop bad
  have reg : ∀ i, r ≤ (outN D i).card := ch_minOutdeg_to_finset_card deg
  let p : Fin n → ℝ := fun _ => 1 / n
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have tot : ∑ i, p i = 1 := by
    simp only [p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  obtain ⟨z,nn,_,mass,cheap⟩ := Tail.fraction (D := revAdj D)
    (isQFree_irrefl (by decide) (isQFree_revAdj free)) ap al
    (bound _ _ (isQFree_revAdj free)) (w := p) (fun _ => by unfold p; positivity) tot
  have pos : ∃ i, 0 < z i := by
    by_contra! h
    have := sum_nonpos (s := univ) fun i _ => h i
    linarith only [this,mass,ap]
  have low (i) : 1 / (3:ℝ) ≤ inLoad (revAdj D) p i := by
    change 1 / (3:ℝ) ≤ ∑ _ ∈ outN D i, 1 / (n:ℝ)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ np]
    have h : n ≤ 3 * (outN D i).card := size.trans (Nat.mul_le_mul_left _ (reg i))
    linarith only [show (n:ℝ) ≤ 3 * ((outN D i).card:ℝ) by exact_mod_cast h]
  have hi : ∑ i, z i * (1/3) < ∑ i, z i * (inLoad (revAdj D) p i + z i / 2) := by
    obtain ⟨i,ip⟩ := pos
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      ((low j).trans (le_add_of_nonneg_right (div_nonneg (nn j) (by norm_num)))) (nn j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left
        (lt_add_of_le_of_pos (low i) (half_pos ip)) ip⟩
  rw [← sum_mul,mass] at hi
  exact hi.not_ge cheap

end LeanCH.DirectCapstone
