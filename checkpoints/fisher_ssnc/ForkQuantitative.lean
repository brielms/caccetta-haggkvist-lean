import checkpoints.fisher_ssnc.SeymourHomotopy

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

/-- Mass of the common predecessors of a pair of heads. -/
def commonIn (A : I → I → Prop) (p : I → ℝ) (u v : I) : ℝ :=
  weight p (fun x => A x u ∧ A x v)

private def pairMass (A : I → I → Prop) (p : I → ℝ) (u v : I) : ℝ :=
  p u * p v * bit (Missing A u v)

/-- Each ordered missing pair contributes once for each common predecessor,
with its full product weight. This is the weighted sum of local fork sets. -/
theorem forkMass_by_pairs (A : I → I → Prop) (p : I → ℝ) :
    forkMass A p = ∑ u, ∑ v, p u*p v*bit (Missing A u v)*commonIn A p u v := by
  change (∑ x, ∑ u, ∑ v, p x*p u*p v*bit (A x u ∧ A x v ∧ Missing A u v)) = _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  unfold commonIn weight
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : Missing A u v <;> by_cases j : A x u <;> by_cases k : A x v <;>
    simp [bit,h,j,k]
  ring

private def cutPair (A : I → I → Prop) (p : I → ℝ) (z u v : I) : ℝ :=
  if u ∈ remainder A z ∧ A v z then pairMass A p u v else 0

private theorem cut_by_pairs (A : I → I → Prop) (p : I → ℝ) (z : I) :
    missingCut A p z = ∑ u, ∑ v, cutPair A p z u v := by
  classical
  unfold missingCut
  conv_lhs => rw [show remainder A z = univ.filter (fun u => u ∈ remainder A z) by ext; simp]
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : u ∈ remainder A z
  · simp only [h,ite_true,mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases e : A v z <;> simp [cutPair,pairMass,h,e,bit]
  · simp [h,cutPair]

/-- Missing-cut mass that lacks the stipulated amount of common-predecessor
mass. At threshold t, each cut pair pays only its actual shortfall. -/
def forkShortfall (A : I → I → Prop) (p : I → ℝ) (z : I) (t : ℝ) : ℝ :=
  ∑ u, ∑ v, cutPair A p z u v * max 0 (t-commonIn A p u v)

/-- Positive CH column excess is charged to out-forks and the uncovered portion
of the missing cut. The formula applies also to columns outside the support. -/
theorem ch_square_le_forks_and_shortfall {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) {p : I → ℝ} (hp : p ∈ simplex)
    (lose : Losing A p) (z : I) {t : ℝ} (ht : 0 ≤ t) :
    t*(max 0 (qLoad 3 A p z-1))^2 ≤ forkMass A p + forkShortfall A p z t := by
  apply (mul_le_mul_of_nonneg_left (ch_square_le_missingCut ori tri hp lose z) ht).trans
  rw [cut_by_pairs,forkMass_by_pairs]
  unfold forkShortfall
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  have pair : 0 ≤ pairMass A p u v := by
    unfold pairMass
    by_cases m : Missing A u v <;> simp [bit,m,mul_nonneg (hp.1 u) (hp.1 v)]
  have codeg : 0 ≤ commonIn A p u v := by
    apply sum_nonneg
    intro x _
    by_cases h : A x u ∧ A x v <;> simp [bit,h,hp.1 x]
  change t*cutPair A p z u v ≤ pairMass A p u v*commonIn A p u v +
    cutPair A p z u v*max 0 (t-commonIn A p u v)
  by_cases cut : u ∈ remainder A z ∧ A v z
  · simp [cutPair,cut]
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (t-commonIn A p u v)) pair]
  · simpa [cutPair,cut] using mul_nonneg pair codeg

theorem forkMass_of_noOutFork {A : I → I → Prop}
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u) (p : I → ℝ) :
    forkMass A p = 0 := by
  have h (i u v : I) : ¬ (A i u ∧ A i v ∧ Missing A u v) := by
    rintro ⟨iu,iv,ne,uv,vu⟩
    exact (fork i u v iu iv ne).elim uv vu
  change (∑ i, ∑ u, ∑ v, p i*p u*p v*bit (A i u ∧ A i v ∧ Missing A u v)) = 0
  simp [bit,h]

open LeanCH.BR.BRq3 in
/-- The innermost finset is precisely OutForkDefect.forkSet on the CH host.
This gives the real-weight version of the fork term used by the cluster bounds. -/
theorem forkMass_host_forkSet (D : CH.Digraph) (V : Finset ℕ) (p : ℕ → ℝ) :
    forkMass (fun i j : V => D i j = true) (fun i => p i) =
      ∑ u ∈ V, p u * ∑ s ∈ outN D V u, p s *
        ∑ y ∈ (outN D V u).filter (fun y => y ≠ s ∧ D s y = false ∧ D y s = false), p y := by
  classical
  change (∑ i : V, ∑ j : V, ∑ k : V, p i*p j*p k*
    bit (D i j = true ∧ D i k = true ∧ Missing (fun a b : V => D a b = true) j k)) = _
  conv_rhs => rw [← sum_coe_sort]
  apply sum_congr rfl
  intro i _
  simp only [outN,sum_filter,mul_sum,mul_ite,mul_zero]
  conv_rhs => rw [← sum_coe_sort]
  apply sum_congr rfl
  intro j _
  by_cases ij : D i j = true
  · simp only [ij,ite_true,true_and]
    conv_rhs => rw [← sum_coe_sort]
    apply sum_congr rfl
    intro k _
    have miss : Missing (fun a b : V => D a b = true) j k ↔
        (k : ℕ) ≠ (j : ℕ) ∧ D j k = false ∧ D k j = false := by
      constructor
      · rintro ⟨n,h₁,h₂⟩
        exact ⟨fun e => n (Subtype.ext e.symm),Bool.eq_false_iff.mpr h₁,Bool.eq_false_iff.mpr h₂⟩
      · rintro ⟨n,h₁,h₂⟩
        exact ⟨fun e => n (congrArg Subtype.val e.symm),Bool.eq_false_iff.mp h₁,Bool.eq_false_iff.mp h₂⟩
    rw [show (D i k = true ∧ Missing (fun a b : V => D a b = true) j k) ↔
        D i k = true ∧ ((k : ℕ) ≠ (j : ℕ) ∧ D j k = false ∧ D k j = false) from and_congr_right (fun _ => miss)]
    by_cases ik : D i k = true <;> by_cases m : (k : ℕ) ≠ (j : ℕ) ∧ D j k = false ∧ D k j = false <;>
      simp [bit,ik,m,mul_assoc]
  · simp [ij,bit]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.forkMass_by_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.forkMass_by_pairs

/-- info: 'LeanCH.Fisher.ch_square_le_forks_and_shortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.ch_square_le_forks_and_shortfall

/-- info: 'LeanCH.Fisher.forkMass_of_noOutFork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.forkMass_of_noOutFork

/-- info: 'LeanCH.Fisher.forkMass_host_forkSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.forkMass_host_forkSet
