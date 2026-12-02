import checkpoints.compromise_generic_20261201.cg_SeymourDeficit
import checkpoints.compromise_generic_20261201.cg_UniversalSmall

namespace CH.CompromiseGeneric.WeightedSeymour
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

omit [DecidableEq V] in
theorem deficit_eq_maxima {d : ℕ} (regular : ∀ u, (outN A u).card=d) (cap : ∀ u, (inN A u).card≤d+1) :
    (∑ u, (d-(inN A u).card))=(univ.filter (fun u => (inN A u).card=d+1)).card := by
  classical
  let R := univ.filter (fun u => (inN A u).card=d+1)
  have eq (u : V) : (inN A u).card+(d-(inN A u).card)=d+(if u∈R then 1 else 0) := by
    have bound := cap u; simp only [R,mem_filter,mem_univ,true_and]; split_ifs <;> omega
  have total := sum_congr (s₁:=univ) rfl (fun u _ => eq u)
  simp only [sum_add_distrib,total_indegree A d regular,sum_const,card_univ,smul_eq_mul] at total
  have indicators : (∑ u, if u∈R then 1 else 0 : ℕ)=R.card := by simp
  rw [indicators] at total
  exact Nat.add_left_cancel total

theorem max_count_lower [Nonempty V] {d : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V≤3*d) (cap : ∀ u, (inN A u).card≤d+1) :
    2*(3*d+1-Fintype.card V)<(univ.filter (fun u => (inN A u).card=d+1)).card := by
  rw [←deficit_eq_maxima g.degree cap]
  exact indegree_deficit g.digon g.triangle pos (fun u => (g.degree u).ge) order

omit [DecidableEq V] in
/-- At order at most qd, the vertices with indegree strictly above d fit
inside the preceding order q(d−1), as soon as d≥q. -/
theorem rich_set_size {d q : ℕ} (regular : ∀ u, (outN A u).card=d) (order : Fintype.card V≤q*d)
    (large : q≤d) (R : Finset V) (high : ∀ u∈R, d<(inN A u).card) : R.card≤q*(d-1) := by
  have cap := calc
    R.card*(d+1) = ∑ _u∈R, (d+1) := by simp
    _ ≤ ∑ u∈R,(inN A u).card := sum_le_sum (fun u hu => high u hu)
    _ ≤ ∑ u,(inN A u).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = Fintype.card V*d := total_indegree A d regular
    _ ≤ (q*d)*d := Nat.mul_le_mul_right d order
  cases d with
  | zero => simp_all
  | succ k =>
    simp only [Nat.succ_sub_one]
    by_contra! too_many
    have bound := Nat.mul_le_mul_right (k+1+1) (show q*k+1≤R.card by omega)
    nlinarith only [bound,cap,large]

end CH.CompromiseGeneric.WeightedSeymour

namespace LeanCH.BR.MaximumExclusion
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- In degree induction, a nonempty class of strictly high-indegree vertices
contains a root with fewer than one third of that class among its heads. -/
theorem sparse_high_root {d : ℕ} (g : RowReplacement.Regular A d) (room : Fintype.card V≤3*d) (large : 3≤d)
    (lower : ∀ k, 0<k → k<d → CofinalDegrees.Rung 3 k)
    (R : Finset V) (live : R.Nonempty) (high : ∀ u∈R, d<(inN A u).card) :
    ∃ u∈R, 3*(outN A u∩R).card<R.card := by
  have fits := WeightedSeymour.rich_set_size g.degree room large R high
  have test := universal_small A g.digon g.triangle (k:=3*(d-1))
    (fun k pos bound => noHost_of_rung (by decide) (lower k pos (by omega)))
  obtain ⟨u,hu,cost⟩ := test R live fits
  exact ⟨u,hu,by have := card_pos.mpr live; omega⟩

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.sparse_high_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.sparse_high_root