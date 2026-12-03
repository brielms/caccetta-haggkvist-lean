import checkpoints.compromise_generic_20261201.cg_ReturnProfiles
import checkpoints.compromise_generic_20261201.cg_RootExchange

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Excluding all positive counts applies at once to every maximum root.
Equal indegrees give equal neutral populations in a regular orientation. -/
theorem all_maxima_zero (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) {d h z : ℕ} (reg : ∀ u, (outN A u).card=d)
    (small : SmallUpTo A d) (room : 5≤Fintype.card V) (max : ∀ v, (inN A v).card≤h)
    (part : 1+d+z+h=Fintype.card V) (positive : ∀ r, 0<r → r≤z → Certificate ⟨d,h,z,r,true⟩) :
    ∀ u, (inN A u).card=h → mark A u true=∅ := by
  intro u hu
  have pair := partition_sizes lo di u
  have row := reg u
  have nz : (neutral A u).card=z := by omega
  let r := (mark A u true).card
  have width : r≤z := (card_le_card (filter_subset _ _)).trans_eq nz
  by_contra notempty
  have count : 0<r := card_pos.mpr (nonempty_iff_ne_empty.mpr notempty)
  have largest (v : V) : (inN A v).card≤(inN A u).card := (max v).trans_eq hu.symm
  apply excludes_certificate lo di tri d reg small u largest room true
    (s:=⟨d,h,z,r,true⟩) (by simp [rootShape,r,reg,hu,nz]) (positive r count width)

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.all_maxima_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.all_maxima_zero
