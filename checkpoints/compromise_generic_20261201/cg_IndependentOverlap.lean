import checkpoints.compromise_generic_20261201.cg_CommonParentBound

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Among two neutral vertices at a root with at most one return, at most
one can share a head with the root. The two overlap sizes add to at most
the individual ceiling. -/
theorem two_overlaps {a b c : V} {t : ℕ} (ab : b∈neutral A a) (ac : c∈neutral A a) (diff : b≠c)
    (single : (mark A a true).card≤1)
    (bound : ∀ x∈neutral A a, (outN A a∩outN A x).card≤t) :
    (outN A a∩outN A b).card+(outN A a∩outN A c).card≤t := by
  have witness {x : V} (mem : x∈neutral A a) (hit : 0<(outN A a∩outN A x).card) :
      x∈mark A a true := mem_filter.mpr ⟨mem,Or.inr (by rw [inter_comm]; exact card_pos.mp hit)⟩
  have b := bound b ab
  have c := bound c ac
  by_contra! excess
  exact diff (card_le_one.mp single _ (witness ab (by omega)) _ (witness ac (by omega)))

/-- For an independent triple only two vertices need overlap ceilings.
A single return bound at the first vertex suffices. -/
theorem independent_pair_capacity {a b c : V} {s t : ℕ} (lo : ∀ u, ¬A u u)
    (ab : b∈neutral A a) (ac : c∈neutral A a) (bc : c∈neutral A b)
    (single : (mark A a true).card≤1) (bound : ∀ x∈neutral A a, (outN A a∩outN A x).card≤s)
    (last : (outN A b∩outN A c).card≤t) :
    (outN A a).card+(outN A b).card+(outN A c).card+3≤Fintype.card V+s+t := by
  have ne := ((RowReplacement.neutral_iff ..).mp bc).1.symm
  have pair := two_overlaps ab ac ne single bound
  have pack := independent_overlap_three lo ab ac bc
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.independent_pair_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.independent_pair_capacity
