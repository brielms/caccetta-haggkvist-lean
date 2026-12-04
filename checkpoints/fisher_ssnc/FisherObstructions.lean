import checkpoints.fisher_ssnc.ForkQuantitative
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section

def threePathArc (i j : Fin 3) : Prop := i.val + 1 = j.val
def threePathCutArc (i j : Fin 3) : Prop := threePathArc i j ∧ ¬ (i = 0 ∧ j = 1)
private theorem path_second : ∀ i j, Second threePathArc i j ↔ i = 0 ∧ j = 2 := by
  unfold Second threePathArc
  decide
private theorem cut_second : ∀ i j, ¬ Second threePathCutArc i j := by
  unfold Second threePathCutArc threePathArc
  decide

/-- The same arc deletion and the same cardinal potential as in the vendored
reduction. The affected vertex switches from strictly bad to good for every
positive parameter, while the increase in potential equals the number of heads. -/
theorem path_mixed_deletion_tie {t : ℝ} (ht : 0 < t) :
    row (payoffEntry threePathArc t) (fun _ => 1) 0 < 0 ∧
    row (payoffEntry threePathCutArc t) (fun _ => 1) 0 = 0 ∧
    OAI.SeymourSecondNeighborhood.deficitPotential threePathArc {0} {1} =
      OAI.SeymourSecondNeighborhood.deficitPotential threePathArc {0} ∅ + ({1} : Finset (Fin 3)).card := by
  refine ⟨?_,?_,?_⟩
  · rw [row_entry]
    simp only [weight,Fin.sum_univ_succ,path_second]
    norm_num [bit,threePathArc]
    linarith
  · rw [row_entry]
    simp only [weight,Fin.sum_univ_succ,cut_second]
    norm_num [bit,threePathCutArc,threePathArc]
  · have im0 : OAI.SeymourSecondNeighborhood.image threePathArc {0} = {1} := by
      ext j; fin_cases j <;> simp [threePathArc]
    have im1 : OAI.SeymourSecondNeighborhood.image threePathArc {1} = {2} := by
      ext j; fin_cases j <;> simp [threePathArc]
    simp [OAI.SeymourSecondNeighborhood.deficitPotential,im0,im1]
    decide

def threePathEntropyDensity : Fin 3 → ℝ := ![1/2,0,1/2]

private theorem path_face {p : Fin 3 → ℝ} (hp : p ∈ simplex) (lose : Losing threePathArc p) :
    p 1 = 0 ∧ p 2 = 1 - p 0 := by
  have h := lose 2
  simp [weight,threePathArc,bit,Fin.sum_univ_succ] at h
  have hz := le_antisymm h (hp.1 1)
  have mass := hp.2
  simp [Fin.sum_univ_succ,hz] at mass
  exact ⟨hz,by linarith⟩

/-- The unique maximum-entropy Fisher density already fails at an unsupported
column of the directed three-vertex path. -/
theorem path_entropy_fails :
    threePathEntropyDensity ∈ simplex ∧ Losing threePathArc threePathEntropyDensity ∧ threePathEntropyDensity 1 = 0 ∧
    col (payoffEntry threePathArc 0) threePathEntropyDensity 1 = -1/2 ∧
    ∀ p ∈ simplex, Losing threePathArc p →
      (∑ i, Real.negMulLog (p i)) ≤ ∑ i, Real.negMulLog (threePathEntropyDensity i) ∧
      (((∑ i, Real.negMulLog (p i)) = ∑ i, Real.negMulLog (threePathEntropyDensity i)) → p = threePathEntropyDensity) := by
  have ent {p : Fin 3 → ℝ} (hp : p ∈ simplex) (lose : Losing threePathArc p) :
      (∑ i, Real.negMulLog (p i)) = Real.binEntropy (p 0) := by
    obtain ⟨h₁,h₂⟩ := path_face hp lose
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [Fin.sum_univ_succ,h₁,h₂]
  have den : threePathEntropyDensity ∈ simplex := by
    constructor
    · intro i; fin_cases i <;> norm_num [threePathEntropyDensity]
    · norm_num [threePathEntropyDensity,Fin.sum_univ_succ]
  have lf : Losing threePathArc threePathEntropyDensity := by
    intro z; fin_cases z <;> norm_num [weight,threePathArc,threePathEntropyDensity,bit,Fin.sum_univ_succ]
  refine ⟨den,lf,rfl,?_,?_⟩
  · rw [col_entry]
    norm_num [weight,Fin.sum_univ_succ,bit,path_second,threePathArc,threePathEntropyDensity]
  · intro p hp l
    have m : (∑ i, Real.negMulLog (threePathEntropyDensity i)) = Real.log 2 := by
      rw [ent den lf]
      simp [threePathEntropyDensity,one_div]
    rw [ent hp l,m]
    refine ⟨Real.binEntropy_le_log_two,?_⟩
    intro he
    have z := Real.binEntropy_eq_log_two.mp he
    obtain ⟨h₁,h₂⟩ := path_face hp l
    funext i
    fin_cases i <;> norm_num [threePathEntropyDensity,h₁,h₂,z]

/-- On the same path, even allowing a free choice of losing density cannot
make the literal outgoing Seymour inequalities true at every vertex. -/
theorem path_no_losing_outgoing_seymour :
    ¬ ∃ p ∈ simplex, Losing threePathArc p ∧
      ∀ u, weight p (threePathArc u) ≤ weight p (Second threePathArc u) := by
  rintro ⟨p,hp,lose,all⟩
  have middle := all 1
  have game := lose 1
  have face := path_face hp lose
  simp only [weight,Fin.sum_univ_succ,path_second] at middle
  norm_num [threePathArc,bit,weight,Fin.sum_univ_succ] at middle game
  linarith only [middle,game,face.2]

def fourCycleArc (i j : Fin 4) : Prop := j = i + 1
def fourAlternatingDensity : Fin 4 → ℝ := ![3/8,1/8,3/8,1/8]

/-- On the strongly connected directed four-cycle a full-support losing density
can have zero fork mass in both directions and positive CH excess on its support. -/
theorem four_forkless_defect :
    (∀ i j, fourCycleArc i j → ¬ fourCycleArc j i) ∧ (∀ i j k, fourCycleArc i j → fourCycleArc j k → ¬ fourCycleArc k i) ∧
    fourAlternatingDensity ∈ simplex ∧ (∀ i, 0 < fourAlternatingDensity i) ∧ Losing fourCycleArc fourAlternatingDensity ∧
    forkMass fourCycleArc fourAlternatingDensity = 0 ∧ forkMass (fun i j => fourCycleArc j i) fourAlternatingDensity = 0 ∧
    qLoad 3 fourCycleArc fourAlternatingDensity 1 - 1 = 1/4 ∧ col (payoffEntry fourCycleArc 0) fourAlternatingDensity 1 = -1/4 := by
  have forward : ∀ i u v, fourCycleArc i u → fourCycleArc i v → u ≠ v → fourCycleArc u v ∨ fourCycleArc v u := by unfold fourCycleArc; decide
  have backward : ∀ i u v, fourCycleArc u i → fourCycleArc v i → u ≠ v → fourCycleArc v u ∨ fourCycleArc u v := by unfold fourCycleArc; decide
  have pos (i : Fin 4) : 0 < fourAlternatingDensity i := by fin_cases i <;> norm_num [fourAlternatingDensity]
  refine ⟨by unfold fourCycleArc; decide,by unfold fourCycleArc; decide,⟨fun i => (pos i).le,?_⟩,pos,?_,
    forkMass_of_noOutFork forward _,forkMass_of_noOutFork backward _,?_,?_⟩
  · norm_num [Fin.sum_univ_succ,fourAlternatingDensity]
  · intro z; fin_cases z <;> norm_num [weight,bit,Fin.sum_univ_succ,fourCycleArc,fourAlternatingDensity]
  · norm_num [qLoad,weight,bit,Fin.sum_univ_succ,fourCycleArc,fourAlternatingDensity]
  · have paths : ∀ i j, Second fourCycleArc i j ↔ j = i+2 := by unfold Second fourCycleArc; decide
    rw [col_entry]
    norm_num [weight,bit,Fin.sum_univ_succ,fourCycleArc,fourAlternatingDensity,paths]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.path_mixed_deletion_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.path_mixed_deletion_tie

/-- info: 'LeanCH.Fisher.path_entropy_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.path_entropy_fails

/-- info: 'LeanCH.Fisher.four_forkless_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.four_forkless_defect

/-- info: 'LeanCH.Fisher.path_no_losing_outgoing_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.path_no_losing_outgoing_seymour
