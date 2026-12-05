import OAI.Combinatorics.SecondNeighborhood.ExtremalContradiction
import Mathlib.Tactic

namespace LeanCH.Fisher.Seeds
open OAI.SeymourSecondNeighborhood OAI.SeymourSecondNeighborhood.Pruning
open OAI.SeymourSecondNeighborhood.Extremal Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def leftSeed (A : V → V → Prop) := diagonal ∪ leftImage A diagonal
def rightSeed (A : V → V → Prop) := diagonal ∪ rightImage A diagonal

private theorem left_mem {A : V → V → Prop} {v u : V} :
    (v,u) ∈ leftSeed A ↔ v=u ∨ A u v := by simp [leftSeed]
private theorem right_mem {A : V → V → Prop} {v u : V} :
    (v,u) ∈ rightSeed A ↔ v=u ∨ A v u := by simp [rightSeed]

/-- The left enlarged diagonal starts a legitimate OAI iteration. -/
theorem left_admissible {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ a b c, A a b → A b c → ¬ A c a) :
    Admissible A (leftSeed A) diagonal := by
  refine ⟨?_,Finset.subset_union_left,fun _ h => h⟩
  rintro ⟨v,u⟩ h ⟨b,c⟩ hd ⟨vb,cu⟩
  have bc := mem_diagonal.mp hd
  change b=c at bc
  subst c
  rcases left_mem.mp h with rfl | uv
  · exact ori.asymmetric vb cu
  · exact tri u v b uv vb cu

/-- Every valid pruning of the OAI candidates preserves the whole left
seed. Its arcs are isolated vertices in the candidate conflict graph. -/
theorem preserves_left_seed {A : V → V → Prop} {P Q P' Q' : Finset (V × V)}
    (ok : Admissible A P Q) (seed : leftSeed A ⊆ P)
    (pr : PruningResult A (leftCandidate A Q) (rightCandidate A P) P' Q') :
    Admissible A P' Q' ∧ leftSeed A ⊆ P' := by
  have next := pruning_preserves_diagonal ok pr
  refine ⟨next,?_⟩
  rintro ⟨v,u⟩ h
  rcases left_mem.mp h with rfl | uv
  · exact next.diagonal_left (diagonal_mem _)
  apply pr.retain_left
  · apply mem_leftCandidate.mpr
    intro twice
    obtain ⟨t,hit,tu⟩ := mem_rightImage.mp twice
    obtain ⟨s,vs,st⟩ := mem_rightImage.mp hit
    exact ok.compatible (u,t) (seed (left_mem.mpr (Or.inr tu))) (v,s) vs ⟨uv,st⟩
  · rintro ⟨w,s⟩ hb ⟨vw,su⟩
    apply mem_rightCandidate.mp hb
    apply mem_leftImage.mpr
    exact ⟨v,mem_leftImage.mpr ⟨u,seed (left_mem.mpr (Or.inr su)),uv⟩,vw⟩

/-- The column-side protection is independent of the row-side protection. -/
theorem preserves_right_seed {A : V → V → Prop} {P Q P' Q' : Finset (V × V)}
    (ok : Admissible A P Q) (seed : rightSeed A ⊆ Q)
    (pr : PruningResult A (leftCandidate A Q) (rightCandidate A P) P' Q') : rightSeed A ⊆ Q' := by
  rintro ⟨v,u⟩ h
  rcases right_mem.mp h with rfl | vu
  · exact (pruning_preserves_diagonal ok pr).diagonal_right (diagonal_mem _)
  apply pr.retain_right
  · apply mem_rightCandidate.mpr
    intro twice
    obtain ⟨t,hit,tv⟩ := mem_leftImage.mp twice
    obtain ⟨s,su,st⟩ := mem_leftImage.mp hit
    exact ok.compatible (s,u) su (t,v) (seed (right_mem.mpr (Or.inr tv))) ⟨st,vu⟩
  · rintro ⟨w,s⟩ ha ⟨wv,us⟩
    apply mem_leftCandidate.mp ha
    exact mem_rightImage.mpr ⟨u,mem_rightImage.mpr ⟨v,seed (right_mem.mpr (Or.inr wv)),vu⟩,us⟩

/-- On oriented triangle-free hosts, simultaneously protecting both arms
is possible at initialization exactly when four-step returns are absent. -/
theorem both_seeds_iff {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ a b c, A a b → A b c → ¬ A c a) :
    ConflictFree A (leftSeed A) (rightSeed A) ↔
      ∀ a b c d, A a b → A b c → A c d → ¬ A d a := by
  constructor
  · intro ok a b c d ab bc cd da
    exact ok (b,a) (left_mem.mpr (Or.inr ab)) (c,d) (right_mem.mpr (Or.inr cd)) ⟨bc,da⟩
  · rintro no ⟨v,u⟩ hl ⟨b,c⟩ hr ⟨vb,cu⟩
    rcases left_mem.mp hl with rfl | uv <;> rcases right_mem.mp hr with rfl | bc
    · exact ori.asymmetric vb cu
    · exact tri _ _ _ vb bc cu
    · exact tri _ _ _ uv vb cu
    · exact no _ _ _ _ uv vb bc cu

/-- On a permutation digraph every admissible pair attains the same OAI
objective, even after imposing a protected seed. -/
theorem permutation_objective (f : V ≃ V) {P Q : Finset (V × V)}
    (ok : ConflictFree (fun i j => f i = j) P Q) :
    objective (fun i j => f i=j) P Q = Fintype.card (V × V) := by
  let g := f.prodCongr (Equiv.refl V)
  let h := (Equiv.refl V).prodCongr f
  have l : leftImage (fun i j => f i=j) P = P.map g.toEmbedding := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,az⟩ := mem_leftImage.mp hz
      exact Finset.mem_map.mpr ⟨(a,z.2),ha,Prod.ext az rfl⟩
    · intro hz
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_map.mp hz
      exact mem_leftImage.mpr ⟨a,hab,rfl⟩
  have r : rightImage (fun i j => f i=j) Q = Q.map h.toEmbedding := by
    ext z
    constructor
    · intro hz
      obtain ⟨b,hb,bz⟩ := mem_rightImage.mp hz
      exact Finset.mem_map.mpr ⟨(z.1,b),hb,Prod.ext rfl bz⟩
    · intro hz
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_map.mp hz
      exact mem_rightImage.mpr ⟨b,hab,rfl⟩
  have eq := uncoveredCount_add_images ok
  rw [l,r,Finset.card_map,Finset.card_map,Finset.card_univ] at eq
  unfold objective
  omega

/-- The OAI H-to-uncovered cardinality estimate is itself a set equality
on permutation digraphs, for every pair of input boards. -/
theorem permutation_H (f : V ≃ V) (P Q : Finset (V × V)) :
    let A i j := f i=j
    H A (leftCandidate A Q) (rightCandidate A P) = uncovered A P Q := by
  let A i j := f i=j
  apply Finset.Subset.antisymm (H_candidates_subset_uncovered A P Q)
  rintro ⟨u,s⟩ hz
  have miss := mem_uncovered.mp hz
  apply mem_H.mpr
  refine ⟨f u,f s,mem_leftCandidate.mpr ?_,mem_rightCandidate.mpr ?_,rfl,rfl⟩
  · intro twice
    obtain ⟨t,hit,ts⟩ := mem_rightImage.mp twice
    have eq : t=s := f.injective ts
    exact miss (Or.inr (eq ▸ hit))
  · intro twice
    obtain ⟨t,hit,tu⟩ := mem_leftImage.mp twice
    have eq : t=u := f.injective tu
    exact miss (Or.inl (eq ▸ hit))

end
end LeanCH.Fisher.Seeds

/-- info: 'LeanCH.Fisher.Seeds.left_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Seeds.left_admissible

/-- info: 'LeanCH.Fisher.Seeds.preserves_left_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Seeds.preserves_left_seed

/-- info: 'LeanCH.Fisher.Seeds.preserves_right_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Seeds.preserves_right_seed

/-- info: 'LeanCH.Fisher.Seeds.both_seeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Seeds.both_seeds_iff

/-- info: 'LeanCH.Fisher.Seeds.permutation_objective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Seeds.permutation_objective

/-- info: 'LeanCH.Fisher.Seeds.permutation_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Seeds.permutation_H
