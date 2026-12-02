import checkpoints.compromise_generic_20261201.cg_RowReplacement
import checkpoints.compromise_generic_20261201.cg_OrderIndegrees

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

def eligible (A : V → V → Prop) [DecidableRel A] (y : V) :=
  univ.erase y \ (outN A y ∪ second A y)

theorem eligible_iff (y x : V) :
    x∈eligible A y ↔ x≠y ∧ ¬A y x ∧ ∀ m, A y m → ¬A m x := by
  simp only [eligible,mem_sdiff,mem_erase,mem_univ,and_true,mem_union,mem_outN,mem_second]
  grind

theorem eligible_size (g : Regular A d) (y : V) :
    (eligible A y).card+1+d+(second A y).card=Fintype.card V := by
  have subset : outN A y∪second A y ⊆ univ.erase y := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rcases mem_union.mp hx with h|h
    · rintro rfl; have e := (mem_outN ..).mp h; exact g.digon _ _ e e
    · exact ((mem_second ..).mp h).1
  have dis : Disjoint (outN A y) (second A y) := disjoint_left.mpr
    (fun _ ho hs => ((mem_second ..).mp hs).2.1 ((mem_outN ..).mp ho))
  have count := card_sdiff_add_card_eq_card subset
  rw [card_union_of_disjoint dis,g.degree,card_erase_of_mem (mem_univ y),card_univ] at count
  have pos : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
  change (eligible A y).card+_= _ at count
  omega

/-- Install any chosen set of fresh eligible parents simultaneously. Every
row outside the chosen set is preserved, including rows reserved as witnesses. -/
theorem install_parents (g : Regular A d) (pos : 0<d) (y : V) (T : Finset V)
    (subT : T⊆eligible A y \ inN A y) :
    ∃ (E : V → V → Prop) (_dec : DecidableRel E), Regular E d ∧
      inN E y=T∪inN A y ∧ ∀ u, u∉T → ∀ v, (E u v ↔ A u v) := by
  classical
  have live (x : V) : (outN A x).Nonempty := card_pos.mp (by rw [g.degree]; exact pos)
  choose b hb using live
  let E := fun u v => if u∈T then replace A u (b u) y u v else A u v
  have off (u v : V) (hu : u∉T) : E u v ↔ A u v := by simp [E,hu]
  have on (u v : V) (hu : u∈T) : E u v ↔ v=y ∨ (v≠b u ∧ A u v) := by simp [E,hu,replace]
  have fresh (u : V) (hu : u∈T) : ¬A u y := fun e => (mem_sdiff.mp (subT hu)).2 ((mem_inN ..).mpr e)
  have safe (u : V) (hu : u∈T) := (eligible_iff y u).mp (mem_sdiff.mp (subT hu)).1
  have sub (u v : V) (e : E u v) : A u v ∨ (u∈T ∧ v=y) := by
    by_cases h : u∈T
    · rcases (on u v h).mp e with hit|hit
      · exact Or.inr ⟨h,hit⟩
      · exact Or.inl hit.2
    · exact Or.inl ((off u v h).mp e)
  have clean : Regular E d := by
    refine ⟨?_,?_,?_⟩
    · intro u v uv vu
      have := sub u v uv
      have := sub v u vu
      grind [g.digon]
    · intro u v w uv vw wu
      have := sub u v uv
      have := sub v w vw
      have := sub w u wu
      grind [g.triangle]
    · intro u
      by_cases h : u∈T
      · have eq : outN E u=outN (replace A u (b u) y) u := by ext v; simp [E,h]
        rw [eq]
        exact (regular_replace g ((mem_outN ..).mp (hb u)) (fresh u h) (safe u h).1
          (safe u h).2.1 (safe u h).2.2).degree u
      · have eq : outN E u=outN A u := by ext v; simp [E,h]
        rw [eq,g.degree]
  refine ⟨E,inferInstance,clean,?_,fun u hu v => off u v hu⟩
  ext u
  rw [mem_inN,mem_union,mem_inN]
  by_cases hu : u∈T
  · exact iff_of_true ((on u y hu).mpr (Or.inl rfl)) (Or.inl hu)
  · simp only [off u y hu,hu,false_or]

/-- Every individually admissible parent can be installed simultaneously.
The outgoing rows on the original first and strict second neighbourhoods are preserved. -/
theorem complete_into (g : Regular A d) (pos : 0<d) (y : V) :
    ∃ (E : V → V → Prop) (_dec : DecidableRel E), Regular E d ∧
      inN E y=eligible A y ∧ ∀ u, u∉eligible A y → ∀ v, (E u v ↔ A u v) := by
  let T := eligible A y \ inN A y
  obtain ⟨E,dec,clean,inc,off⟩ := install_parents g pos y T (fun _ h => h)
  refine ⟨E,dec,clean,?_,fun u hu v => off u (fun h => hu (mem_sdiff.mp h).1) v⟩
  rw [inc]
  ext u
  have already (h : u∈inN A y) : u∈eligible A y := by
    have e := (mem_inN ..).mp h
    exact (eligible_iff ..).mpr ⟨by rintro rfl; exact g.digon _ _ e e,g.digon _ _ e,fun m ym mu => g.triangle _ _ _ ym mu e⟩
  simp only [T,mem_union,mem_sdiff]
  tauto

theorem second_of_indegree (g : Regular A d) (pos : 0<d) {h : ℕ}
    (upper : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d → ∀ u, (inN E u).card≤h)
    (y : V) : Fintype.card V ≤ 1+d+h+(second A y).card := by
  obtain ⟨E,dec,clean,inc,_⟩ := complete_into g pos y
  let _ := dec
  have bound := upper E clean y
  rw [inc] at bound
  have := eligible_size g y
  omega

/-- The uniform indegree inequality implies an order-independent lower bound on
the strict second neighbourhood of every vertex wherever the small-set test holds universally. -/
theorem second_seven (g : Regular A d) (two : 2≤d) (room : Fintype.card V≤3*d)
    (test : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d → SmallUpTo E d)
    (y : V) : 5*d < 7*(second A y).card+2 := by
  obtain ⟨E,dec,clean,inc,_⟩ := complete_into g (by omega) y
  let _ := dec
  have bound := ParentExtension.indegree_at_order two room (fun x hit => clean.digon x x hit hit)
    clean.digon clean.triangle clean.degree (test E clean) y
  rw [inc] at bound
  have := eligible_size g y
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.second_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.second_seven
