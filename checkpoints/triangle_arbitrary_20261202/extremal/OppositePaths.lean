import checkpoints.compromise_generic_20261201.cg_StarRoot
import checkpoints.compromise_generic_20261201.cg_IndegreeSwitch
import checkpoints.compromise_eleven_20261201.el_NineReturns
import checkpoints.compromise_generic_20261201.cg_DeletionWitness
import checkpoints.triangle_arbitrary_20261202.extremal.OppositePathsCore

namespace CH.TriangleExtremal.OppositePaths
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- In degree induction the deletion witness supplies a common parent of
this very pair. Both sides of its neutral rectangle therefore contain five
or more vertices. -/
theorem five_each_of_previous [Nonempty V] (g : RowReplacement.Regular A d) (large : 2≤d)
    (order : Fintype.card V+1=3*d) (lower : LeanCH.BR.BypassRepair.NoHost 3 (d-1)) :
    ∃ u v, v∈neutral A u ∧ 5≤(via A u v).card ∧ 5≤(via A v u).card ∧
      d+4+(joint A u v).card≤(via A u v).card+(via A v u).card := by
  obtain ⟨u,v,z,many⟩ := large_opposite_pair g order
  have diff := ((RowReplacement.neutral_iff ..).mp z).1
  obtain ⟨w,wu,wv⟩ := LeanCH.BR.MaximumExclusion.pair_common_parent g.digon g.triangle
    (fun x => (g.degree x).ge) large (by omega) (by omega) lower diff.symm
  have pos : 0<(joint A u v).card := card_pos.mpr
    ⟨w,mem_inter.mpr ⟨(mem_inN ..).mpr wu,(mem_inN ..).mpr wv⟩⟩
  have width (a b : V) : (via A a b).card≤d := (card_le_card inter_subset_left).trans_eq (g.degree a)
  exact ⟨u,v,z,by have := width v u; omega,by have := width u v; omega,many⟩

end CH.TriangleExtremal.OppositePaths
