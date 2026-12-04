import checkpoints.fisher_ssnc.Nash
namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

theorem losing_support_balanced {A : I → I → Prop} {p : I → ℝ} (hn : ∀ i, 0 ≤ p i)
    (lose : Losing A p) (u : I) (pu : 0 < p u) : weight p (A u) = weight p (fun i => A i u) := by
  let gap := fun j => weight p (A j) - weight p (fun i => A i j)
  have total : (∑ j, p j * gap j) = 0 := by
    simpa [gap,weight,skew,mul_sub,sum_sub_distrib] using self_skew A p univ
  have le := single_le_sum (s := univ) (fun j _ => mul_nonneg (hn j) (sub_nonneg.mpr (lose j))) (mem_univ u)
  change p u * gap u ≤ ∑ j, p j * gap j at le
  rw [total] at le
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right le pu)) (lose u)

private def triple (p : I → ℝ) (f : I → I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, p i * p j * p k * f i j k

private theorem sum_swap12 (p : I → ℝ) (f : I → I → I → ℝ) :
    triple p (fun i j k => f j i k) = triple p f := by
  unfold triple
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  ring

private theorem sum_swap23 (p : I → ℝ) (f : I → I → I → ℝ) :
    triple p (fun i j k => f i k j) = triple p f := by
  unfold triple
  apply sum_congr rfl; intro i _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  ring

private theorem sum_swap13 (p : I → ℝ) (f : I → I → I → ℝ) :
    triple p (fun i j k => f k j i) = triple p f :=
  (sum_swap12 p (fun i j k => f k i j)).trans
    ((sum_swap23 p (fun i j k => f j i k)).trans (sum_swap12 p f))

private def triangleTerm (A : I → I → Prop) (i j k : I) : ℝ := bit (A i j ∧ A j k ∧ A i k)
private def forkTerm (A : I → I → Prop) (i j k : I) : ℝ := bit (A i j ∧ A i k ∧ Missing A j k)

private theorem fork_moment (A : I → I → Prop) (ori : ∀ i j, A i j → ¬ A j i) (p : I → ℝ) :
    (∑ i, p i * (weight p (A i))^2) =
    (∑ j, (p j)^2 * weight p (fun i => A i j)) +
      2*triple p (triangleTerm A) + triple p (forkTerm A) := by
  classical
  have wedge (i j k : I) : bit (A i j) * bit (A i k) =
      bit (A i j) * bit (j=k) + triangleTerm A i j k + triangleTerm A i k j + forkTerm A i j k := by
    by_cases jk : j = k
    · subst k
      have loop : ¬ A j j := fun e => ori _ _ e e
      by_cases e : A i j <;> simp [bit,triangleTerm,forkTerm,Missing,e,loop]
    · by_cases e : A i j <;> by_cases h : A i k <;> by_cases a : A j k <;> by_cases b : A k j
      all_goals first | exact (ori _ _ a b).elim | norm_num [bit,triangleTerm,forkTerm,Missing,jk,e,h,a,b]
  have expand : (∑ i, p i * (weight p (A i))^2) =
      triple p (fun i j k => bit (A i j)*bit (A i k)) := by
    unfold triple weight
    simp only [pow_two,sum_mul,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    ring
  have diag : triple p (fun i j k => bit (A i j)*bit (j=k)) =
      ∑ j, (p j)^2 * weight p (fun i => A i j) := by
    unfold triple weight
    have inner (i j : I) : (∑ k, p i * p j * p k * (bit (A i j) * bit (j=k))) =
        p j^2 * (p i * bit (A i j)) := by
      rw [sum_eq_single j]
      · simp [bit]; ring
      · intro k _ ne
        simp [bit,Ne.symm ne]
      · simp
    simp_rw [inner]
    rw [sum_comm]
    simp only [mul_sum]
  have split : triple p (fun i j k => bit (A i j)*bit (A i k)) =
      triple p (fun i j k => bit (A i j)*bit (j=k)) + triple p (triangleTerm A) +
      triple p (fun i j k => triangleTerm A i k j) + triple p (forkTerm A) := by
    unfold triple
    simp only [wedge,mul_add,sum_add_distrib]
  rw [expand,split,diag,sum_swap23 p (triangleTerm A)]
  ring

/-- Total mass of ordered pairs of distinct nonadjacent heads at a common tail. -/
def forkMass (A : I → I → Prop) (p : I → ℝ) : ℝ := triple p (forkTerm A)

/-- The antisymmetric part of the fork count measures the difference between
incoming and outgoing mass, weighted by the mass at or adjacent to each vertex. -/
theorem forkMass_signed {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i) (p : I → ℝ) :
    forkMass A p - forkMass (fun i j => A j i) p =
      ∑ i, p i * (weight p (A i) - weight p (fun j => A j i)) *
        (p i + weight p (A i) + weight p (fun j => A j i)) := by
  let R := fun i j => A j i
  have orig := fork_moment A ori p
  have rev := fork_moment R (fun i j => ori j i) p
  have sameTri : triple p (triangleTerm R) = triple p (triangleTerm A) := by
    have he : triangleTerm R = fun i j k => triangleTerm A k j i := by
      funext i j k
      simp [R,triangleTerm,and_comm,and_left_comm]
    rw [he,sum_swap13]
  rw [sameTri] at rev
  change triple p (forkTerm A) - triple p (forkTerm R) = _
  calc
    _ = ((∑ i, p i*(weight p (A i))^2) - ∑ i, p i*(weight p (R i))^2) +
        ((∑ i, p i^2*weight p (A i)) - ∑ i, p i^2*weight p (R i)) := by
      change (∑ i, p i*(weight p (R i))^2) =
        (∑ j, p j^2*weight p (A j)) + 2*triple p (triangleTerm A) + triple p (forkTerm R) at rev
      change (∑ i, p i*(weight p (A i))^2) =
        (∑ j, p j^2*weight p (R j)) + 2*triple p (triangleTerm A) + triple p (forkTerm A) at orig
      linarith only [orig,rev]
    _ = _ := by
      rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [R]
      ring

theorem forkMass_reverse_of_losing {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (lose : Losing A p) :
    forkMass A p = forkMass (fun i j => A j i) p := by
  apply sub_eq_zero.mp
  rw [forkMass_signed ori]
  apply sum_eq_zero
  intro i _
  rcases (hn i).eq_or_lt with h | h
  · simp [← h]
  · rw [losing_support_balanced hn lose i h,sub_self,mul_zero,zero_mul]

/-- A losing Fisher density on a locally out-tournament host induces a local
tournament on its positive support. The count of weighted out-forks equals
the count of weighted in-forks there. -/
theorem no_in_fork_on_losing_support {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (fork : ∀ i j k, A i j → A i k → j ≠ k → A j k ∨ A k j)
    {p : I → ℝ} (hn : ∀ i, 0 ≤ p i) (lose : Losing A p)
    {u v w : I} (pu : 0 < p u) (pv : 0 < p v) (pw : 0 < p w)
    (vu : A v u) (wu : A w u) (ne : v ≠ w) : A v w ∨ A w v := by
  classical
  let R := fun i j => A j i
  have fzero (i j k : I) : forkTerm A i j k = 0 := by
    have no : ¬ (A i j ∧ A i k ∧ Missing A j k) := by
      rintro ⟨ij,ik,n,hj,hk⟩
      exact (fork i j k ij ik n).elim hj hk
    simp [forkTerm,bit,no]
  have noFork : triple p (forkTerm A) = 0 := by simp [triple,fzero]
  have zero : triple p (forkTerm R) = 0 := (forkMass_reverse_of_losing ori hn lose).symm.trans noFork
  by_contra! h
  have m : Missing R v w := ⟨ne,h.2,h.1⟩
  have one : forkTerm R u v w = 1 := by simp [forkTerm,bit,m,show R u v from vu,show R u w from wu]
  have nonneg (i j k : I) : 0 ≤ p i*p j*p k*forkTerm R i j k := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (hn i) (hn j)) (hn k))
    unfold forkTerm bit
    split <;> norm_num
  have a := single_le_sum (s := univ) (fun k _ => nonneg u v k) (mem_univ w)
  have b := single_le_sum (s := univ) (fun j _ => sum_nonneg (s := univ) (fun k _ => nonneg u j k)) (mem_univ v)
  have c := single_le_sum (s := univ) (fun i _ => sum_nonneg (s := univ) (fun j _ => sum_nonneg (s := univ) (fun k _ => nonneg i j k))) (mem_univ u)
  have bound := a.trans (b.trans c)
  change p u*p v*p w*forkTerm R u v w ≤ triple p (forkTerm R) at bound
  rw [zero,one,mul_one] at bound
  exact (not_lt_of_ge bound) (mul_pos (mul_pos pu pv) pw)

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.losing_support_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.losing_support_balanced

/-- info: 'LeanCH.Fisher.no_in_fork_on_losing_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.no_in_fork_on_losing_support

/-- info: 'LeanCH.Fisher.forkMass_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.forkMass_signed

/-- info: 'LeanCH.Fisher.forkMass_reverse_of_losing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.forkMass_reverse_of_losing
