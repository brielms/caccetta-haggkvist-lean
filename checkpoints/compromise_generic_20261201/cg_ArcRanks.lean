import checkpoints.compromise_generic_20261201.cg_PartialBudget
import checkpoints.compromise_generic_20261201.cg_StarRoot
import checkpoints.compromise_generic_20261201.cg_DensePairs

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- The missing comparisons and witnessed returns are measured exactly in the
rank inequality for an arbitrary arc. Neither endpoint needs maximum indegree. -/
theorem arc_rank_bounds (g : RowReplacement.Regular A d) (small : SmallUpTo A d) {y a : V} (edge : A y a)
    (narrow : (neutral A y).card<d) :
    let R := outN A y
    let Z := neutral A y
    let Q := outN A a
    let t := (Q∩R).card
    let holes := (R∩neutral A a).card
    let back := (inN A a∩Z).card
    let exc := (Q∩mark A y true).card
    (3*d+1+3*back≤t+3*holes+3*Z.card) ∧
    ((Q∩unmarked A y).Nonempty → t+3*holes+2*d+1≤3*(neutral A a).card+2*exc) ∧
    (Q∩Z).card+t=d ∧ (Q∩unmarked A y).card+exc=(Q∩Z).card := by
  let R := outN A y
  let Z := neutral A y
  let Q := outN A a
  let J := inN A a
  let K := available A y
  let F := farSide A y
  have lo := fun u e => g.digon u u e e
  have row : a∈R := (mem_outN ..).mpr edge
  have par : y∈J := (mem_inN ..).mpr edge
  have av := rows_available g.digon y row
  have order := StarSampling.root_parts lo g.digon a R
  change (R∩Q).card+(R∩neutral A a).card+(R∩J).card+(if a∈R then 1 else 0)=R.card at order
  rw [ite_eq_left row,inter_comm R Q,inter_comm R J,show R.card=d from g.degree y] at order
  have availableSize := StarSampling.split_inter J K R (rows_available g.digon y)
  change (J∩R).card+(J∩Z).card=(J∩K).card at availableSize
  have b0 := budget lo g.digon g.triangle d g.degree small y a (row_hits_row g.digon g.triangle d g.degree y row narrow)
  rw [ite_eq_left av] at b0
  change 3*(J∩K).card+2*(Q∩R).card+4≤3*Z.card at b0
  have rows := StarSampling.split_inter Q K R (rows_available g.digon y)
  change (Q∩R).card+(Q∩Z).card=(Q∩K).card at rows
  rw [inter_eq_left.mpr (row_heads_available g.digon g.triangle y row),show Q.card=d from g.degree a] at rows
  have cut := StarSampling.split_inter Q Z (mark A y true) (filter_subset _ _)
  change (Q∩mark A y true).card+(Q∩unmarked A y).card=(Q∩Z).card at cut
  change (3*d+1+3*(J∩Z).card≤(Q∩R).card+3*(R∩neutral A a).card+3*Z.card) ∧
    ((Q∩unmarked A y).Nonempty → (Q∩R).card+3*(R∩neutral A a).card+2*d+1≤3*(neutral A a).card+2*(Q∩mark A y true).card) ∧
    (Q∩Z).card+(Q∩R).card=d ∧ (Q∩unmarked A y).card+(Q∩mark A y true).card=(Q∩Z).card
  refine ⟨by omega,?_,by omega,by omega⟩
  intro hit
  have width : (unmarked A y).card≤d := (card_le_card sdiff_subset).trans narrow.le
  have b1 := partial_budget g small y a width hit
  have out : a∉F := by
    intro m
    rcases mem_union.mp m with z|p
    · exact (mem_sdiff.mp z).2 row
    · exact (mem_sdiff.mp av).2 p
  rw [ite_eq_right out] at b1
  change 3*(J∩F).card+2*(Q∩unmarked A y).card+1+3*d≤3*(Z.card+(inN A y).card) at b1
  have dis : Disjoint Z (inN A y) := disjoint_left.mpr fun _ z p => (mem_sdiff.mp (mem_sdiff.mp z).1).2 p
  have sep := card_union_of_disjoint (dis.mono (inter_subset_right (s₁:=J)) (inter_subset_right (s₁:=J)))
  rw [←inter_union_distrib_left] at sep
  change (J∩F).card=(J∩Z).card+(J∩inN A y).card at sep
  have parts := StarSampling.root_parts lo g.digon y J
  change (J∩R).card+(J∩Z).card+(J∩inN A y).card+(if y∈J then 1 else 0)=J.card at parts
  rw [ite_eq_left par] at parts
  obtain ⟨p0,p1⟩ := partition_sizes lo g.digon y
  obtain ⟨q0,q1⟩ := partition_sizes lo g.digon a
  rw [g.degree] at p0
  change d+Z.card=(available A y).card at p0
  rw [g.degree] at q0
  change 1+(available A a).card+J.card=Fintype.card V at q1
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.arc_rank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.arc_rank_bounds
