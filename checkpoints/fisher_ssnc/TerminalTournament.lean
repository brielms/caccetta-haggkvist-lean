import checkpoints.fisher_ssnc.NearMatching

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

/-- A finite digraph has a nonempty closed set whose vertices are mutually reachable. -/
theorem exists_terminal_strong_set (A : I → I → Prop) :
    ∃ S : Finset I, S.Nonempty ∧ (∀ i ∈ S, ∀ j, A i j → j ∈ S) ∧
      ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen A i j := by
  classical
  let reach (i : I) := univ.filter (Relation.ReflTransGen A i)
  have mem (i j : I) : j ∈ reach i ↔ Relation.ReflTransGen A i j := by simp [reach]
  obtain ⟨a,_,least⟩ := exists_min_image (univ : Finset I) (fun i => (reach i).card) univ_nonempty
  refine ⟨reach a,⟨a,(mem a a).mpr .refl⟩,?_,?_⟩
  · intro i hi j edge
    exact (mem a j).mpr (((mem a i).mp hi).tail edge)
  · intro i hi j hj
    have sub : reach i ⊆ reach a := fun x hx => (mem a x).mpr (((mem a i).mp hi).trans ((mem i x).mp hx))
    have same := eq_of_subset_of_card_le sub (least i (mem_univ i))
    exact (mem i j).mp (same.symm ▸ hj)

/-- If the missing pairs have endpoints in different strong components, a terminal
tournament certifies both weighted laws. This allows any number of such holes. -/
theorem law_of_separated_missing_pairs {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (sep : ∀ i j, Missing A i j → ¬ (Relation.ReflTransGen A i j ∧ Relation.ReflTransGen A j i))
    {c : ℝ} (hc : 0 ≤ c) : Law A c := by
  obtain ⟨S,hn,closed,reach⟩ := exists_terminal_strong_set A
  let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  let f : S ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  apply law_of_terminal_subgraph f (fun u z outside e => outside ⟨z,closed u u.2 z e⟩ rfl) hc
  let B := fun i j : S => A (f i) (f j)
  have complete (i j : S) (ne : i ≠ j) : B i j ∨ B j i := by
    by_contra! h
    exact sep i j ⟨fun e => ne (Subtype.ext e),h.1,h.2⟩
      ⟨reach i i.2 j j.2,reach j j.2 i i.2⟩
  obtain ⟨p,hp,hl⟩ := exists_losing B
  exact weighted_of_clique_support (fun i j => ori (f i) (f j)) hp hl
    (fun i j _ _ => complete i j) hc

end
end LeanCH.Fisher
/-- info: 'LeanCH.Fisher.exists_terminal_strong_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.exists_terminal_strong_set

/-- info: 'LeanCH.Fisher.law_of_separated_missing_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_separated_missing_pairs
