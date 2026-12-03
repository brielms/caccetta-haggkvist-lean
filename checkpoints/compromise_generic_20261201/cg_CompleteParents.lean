import checkpoints.compromise_generic_20261201.cg_ParentPacking
import LeanCH.BR.BR45Base

namespace LeanCH.BR.ParentPacking
open Finset BRq2 BRq3 BR45
variable {D : CH.Digraph} {U S : Finset ℕ} {q d : ℕ}

/-- In a triangle-free semicomplete induced set, one vertex sends to every other.
This argument uses induction on the carrier and only the forbidden triangle. -/
theorem dominant_of_complete {V : Type*} [DecidableEq V] {A : V → V → Prop} {S : Finset V} (nonempty : S.Nonempty)
    (complete : ∀ a ∈ S, ∀ b ∈ S, a≠b → A a b ∨ A b a)
    (tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, A a b → A b c → ¬A c a) :
    ∃ p ∈ S, ∀ x ∈ S, x≠p → A p x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at nonempty
  | @insert a S fresh ih =>
    by_cases live : S.Nonempty
    · obtain ⟨b,hb,dom⟩ := ih live
        (fun u hu v hv => complete u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
        (fun u hu v hv w hw => tri u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) w (mem_insert_of_mem hw))
      have ain := mem_insert_self a S
      have bin : b ∈ insert a S := mem_insert_of_mem hb
      rcases complete a ain b bin (fun h => fresh (h ▸ hb)) with ab | ba
      · refine ⟨a,ain,?_⟩
        intro x hx xa
        have xs := (mem_insert.mp hx).resolve_left xa
        by_cases xb : x=b
        · simpa only [xb] using ab
        · exact (complete a ain x hx (Ne.symm xa)).resolve_right
            (tri a ain b bin x hx ab (dom x xs xb))
      · refine ⟨b,bin,?_⟩
        intro x hx xb
        rcases mem_insert.mp hx with rfl | xs
        · exact ba
        · exact dom x xs xb
    · simp [Finset.not_nonempty_iff_eq_empty.mp live]

/-- A dominant member in every nonempty in-neighbourhood forces balance on
an out-regular carrier and accounts for every out-neighbour of that member. -/
theorem parents_of_dominant (pos : 0<d) (reg : OutEq d D U)
    (loops : ∀ y ∈ U, D y y≠true)
    (dominant : ∀ y ∈ U, (inN D U y).Nonempty →
      ∃ p ∈ inN D U y, ∀ x ∈ inN D U y, x≠p → D p x=true) :
    ∀ y ∈ U, ∃ p ∈ U, D p y=true ∧ ∀ x ∈ outN D U p, x=y ∨ D x y=true := by
  classical
  have base (y : ℕ) (hy : y∈U) (live : (inN D U y).Nonempty) :
      ∃ p ∈ inN D U y, ∃ T ⊆ outN D U p, T.card=(inN D U y).card ∧
        ∀ x ∈ T, x=y ∨ D x y=true := by
    obtain ⟨p,hp,beats⟩ := dominant y hy live
    let T := insert y ((inN D U y).erase p)
    have ny : y ∉ (inN D U y).erase p := fun h => loops y hy (mem_inN.mp (mem_of_mem_erase h)).2
    refine ⟨p,hp,T,?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_outN.mpr ⟨hy,(mem_inN.mp hp).2⟩
      · obtain ⟨ne,h⟩ := mem_erase.mp hx
        exact mem_outN.mpr ⟨(mem_inN.mp h).1,beats x h ne⟩
    · dsimp [T]; rw [card_insert_of_notMem ny,card_erase_of_mem hp]
      have := card_pos.mpr live; omega
    · intro x hx
      exact (mem_insert.mp hx).imp_right (fun h => (mem_inN.mp (mem_of_mem_erase h)).2)
  have upper (y : ℕ) (hy : y∈U) : (inN D U y).card ≤ d := by
    by_cases h : (inN D U y).Nonempty
    · obtain ⟨p,hp,T,sub,size,_⟩ := base y hy h
      exact size ▸ (card_le_card sub).trans_eq (reg p (mem_inN.mp hp).1)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have sums : ∑ y ∈ U, (inN D U y).card = ∑ _y ∈ U, d :=
    (Compose.ThinRigid.sum_out_eq_sum_in D U).symm.trans (sum_congr rfl reg)
  intro y hy
  have eq := (sum_eq_sum_iff_of_le upper).mp sums y hy
  obtain ⟨p,hp,T,sub,size,good⟩ := base y hy (card_pos.mp (by omega))
  have pu := (mem_inN.mp hp).1
  have full : T=outN D U p := eq_of_subset_of_card_le sub (by rw [size,eq,reg p pu])
  exact ⟨p,pu,(mem_inN.mp hp).2,full ▸ good⟩

/-- Every out-regular q-free graph with semicomplete in-neighbourhoods has
more than q*d vertices. The cutoff enters only to forbid a triangle and to pack the chain. -/
theorem bound_of_complete_parents (three : 3≤q) (pos : 0<d) (live : U.Nonempty)
    (reg : OutEq d D U) (free : QFree D U q)
    (complete : ∀ y ∈ U, ∀ a ∈ inN D U y, ∀ b ∈ inN D U y, a≠b → D a b=true ∨ D b a=true) :
    q*d<U.card := by
  apply bound_of_parents live free (fun y hy => (reg y hy).ge)
  apply parents_of_dominant pos reg (fun y hy => loopfree free (by omega) hy)
  intro y hy nonempty
  apply dominant_of_complete (A:=fun a b => D a b=true) nonempty (complete y hy)
  intro a ha b hb c hc ab bc ca
  exact free a 3 (by decide) three (.step (mem_inN.mp hb).1 ab
    (.step (mem_inN.mp hc).1 bc (.step (mem_inN.mp ha).1 ca (.refl a))))

end LeanCH.BR.ParentPacking

/-- info: 'LeanCH.BR.ParentPacking.bound_of_complete_parents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.ParentPacking.bound_of_complete_parents
