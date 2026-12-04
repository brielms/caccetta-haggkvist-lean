import LeanCH.CompromiseSeven

namespace CH.CompromiseGeneric
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- At an arc a→b, the parents of a and the heads of b avoid each other and
both endpoints. The count remains true in an arbitrary vertex set. -/
theorem arc_capacity (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) {a b : V} (ab : A a b) (C : Finset V) :
    (inN A a ∩ C).card+(outN A b ∩ C).card+(if a∈C then 1 else 0)+(if b∈C then 1 else 0)≤C.card := by
  have diff : a≠b := fun h => lo b (h ▸ ab)
  have sep : Disjoint (inN A a ∩ C) (outN A b ∩ C) := disjoint_left.mpr (fun x hp ho =>
    tri a b x ab ((mem_outN ..).mp (mem_inter.mp ho).1) ((mem_inN ..).mp (mem_inter.mp hp).1))
  have sub : (inN A a ∩ C) ∪ (outN A b ∩ C) ⊆ (C.erase a).erase b := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨pa,xc⟩ := mem_inter.mp h
      have hit := (mem_inN ..).mp pa
      exact mem_erase.mpr ⟨fun e => di a b ab (e ▸ hit),mem_erase.mpr ⟨fun e => lo a (e ▸ hit),xc⟩⟩
    · obtain ⟨ob,xc⟩ := mem_inter.mp h
      have hit := (mem_outN ..).mp ob
      exact mem_erase.mpr ⟨fun e => lo b (e ▸ hit),mem_erase.mpr ⟨fun e => di a b ab (e ▸ hit),xc⟩⟩
  have cap := card_le_card sub
  rw [card_union_of_disjoint sep] at cap
  have erase (S : Finset V) (u : V) : (S.erase u).card+(if u∈S then 1 else 0)=S.card := by
    by_cases h : u∈S
    · rw [card_erase_of_mem h,ite_eq_left h]
      have := card_pos.mpr ⟨u,h⟩; omega
    · simp [h]
  have e₁ := erase C a
  have e₂ := erase (C.erase a) b
  have same : b∈C.erase a ↔ b∈C := ⟨mem_of_mem_erase,fun h => mem_erase.mpr ⟨diff.symm,h⟩⟩
  rw [if_congr same rfl rfl] at e₂
  omega

/-- All arcs into the high class can be charged to their actual tails in
the low class, preserving multiplicity even when the two carriers intersect. -/
theorem arc_flow {S T L H : Finset V} (hs : L⊆S) (ht : H⊆T)
    (force : ∀ a∈S, ∀ b∈H, A a b → a∈L) :
    (∑ b∈H, (inN A b ∩ S).card) ≤ ∑ a∈L, (outN A a ∩ T).card := by
  have eq (b : V) (bh : b∈H) : inN A b ∩ S=inN A b ∩ L := by
    ext a
    simp only [mem_inter,mem_inN]
    exact ⟨fun h => ⟨h.1,force a h.2 b bh h.1⟩,fun h => ⟨h.1,hs h.2⟩⟩
  calc
    _ = ∑ b∈H, (inN A b ∩ L).card := sum_congr rfl (fun b bh => congrArg card (eq b bh))
    _ = ∑ a∈L, (outN A a ∩ H).card := (double_count A L H).symm
    _ ≤ _ := sum_le_sum (fun _ _ => card_le_card (inter_subset_inter_left ht))

/-- Threshold at any subset and any integer k. Both sides are sums of local
vertex statistics and can therefore constrain a distribution of whole neighbourhoods. -/
theorem arc_threshold (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) (S T C : Finset V) (k : ℕ) :
    (∑ b∈T.filter (fun b => k≤(outN A b ∩ C).card+(if b∈C then 1 else 0)), (inN A b ∩ S).card)
    ≤ ∑ a∈S.filter (fun a => (inN A a ∩ C).card+(if a∈C then 1 else 0)+k≤C.card), (outN A a ∩ T).card := by
  apply arc_flow (filter_subset _ _) (filter_subset _ _)
  intro a ha b hb ab
  apply mem_filter.mpr
  refine ⟨ha,?_⟩
  have high := (mem_filter.mp hb).2
  have cap := arc_capacity lo di tri ab C
  omega

end CH.CompromiseGeneric

/-- info: 'CH.CompromiseGeneric.arc_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.arc_threshold
