import checkpoints.laws_external_20261130.results.ext_l2_far_incidence
import checkpoints.laws_external_20261130.results.ext_row_induction

namespace LeanCH.BR.ExtL2ParentProfile
open Finset BRq2 BRq3 ExtL2FarIncidence ExtRowInduction

/-- A parent transmits its entire upper bound on allowed earlier landings
to its child with one extra step, independently of the prefix history. -/
theorem parent_cap {D : CH.Digraph} {V P : Finset ℕ} {y z t : ℕ}
    (zv : z ∈ V) (yz : D y z=true) :
    possible D V P z (t+1) ⊆ possible D V P y t := by
  classical
  intro x hx
  obtain ⟨xp,miss⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨xp,?_⟩
  intro hit
  obtain ⟨_,n,nt,walk⟩ := mem_ball.mp hit
  exact miss (mem_ball.mpr ⟨zv,n+1,by omega,walk.snoc zv yz⟩)

/-- A group of terminal rows with few possible earlier landings forces a
degree bound even when their individual internal neighborhoods are unknown. -/
theorem quantile {D : CH.Digraph} {V P B T G : Finset ℕ} {q r f m : ℕ}
    (free : QFree D V q) (q1 : 1 ≤ q) (bv : B ⊆ V) (gb : G ⊆ B)
    (ne : G.Nonempty) (ch : CHdegAt q m) (order : G.card ≤ q*m)
    (deg : ∀ z ∈ G, r ≤ (outN D V z).card)
    (place : ∀ z ∈ G, outN D V z ⊆ P ∪ B ∪ T)
    (few : ∀ z ∈ G, (possible D V P z (q-1)).card ≤ f) :
    r < T.card+(B \ G).card+f+m := by
  classical
  obtain ⟨z,zg,low⟩ : ∃ z ∈ G, (outN D G z).card < m := by
    by_contra! every
    exact (not_lt_of_ge order) (ch D G ne every (free.mono_set (gb.trans bv)))
  have pay := row_price free q1 (deg z zg) (place z zg)
  have covered : outN D B z ⊆ outN D G z ∪ (B \ G) := by
    intro x xo
    obtain ⟨xb,zx⟩ := mem_outN.mp xo
    by_cases xg : x ∈ G
    · exact mem_union_left _ (mem_outN.mpr ⟨xg,zx⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨xb,xg⟩)
  have bound := (card_le_card covered).trans (card_union_le _ _)
  have saved := few z zg
  omega

#print axioms parent_cap
/-- info: 'LeanCH.BR.ExtL2ParentProfile.quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quantile
end LeanCH.BR.ExtL2ParentProfile

