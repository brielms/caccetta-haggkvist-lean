import checkpoints.compromise_generic_20261201.cg_CommonHeadNeutrals

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Within the available part at y, a common head w of x and y must omit
x, w, and the parents of x. All remaining omissions are counted exactly. -/
def eligible_heads (A : V → V → Prop) [DecidableRel A] (y x w : V) :=
  (((available A y).erase x).erase w) \ inN A x

theorem common_head_complement (g : RowReplacement.Regular A d) {y x w : V}
    (non : x∈neutral A y) (yw : A y w) (xw : A x w) :
    outN A w⊆eligible_heads A y x w ∧
    ((eligible_heads A y x w)\outN A w).card+(inN A x∩available A y).card+2=(neutral A y).card := by
  have lo (v : V) := fun e => g.digon v v e e
  have xK := (mem_sdiff.mp non).1
  have wR := (mem_outN ..).mpr yw
  have wK := rows_available g.digon y wR
  have wx : w≠x := by rintro rfl; exact lo _ xw
  have noX : x∉inN A x := fun m => lo _ ((mem_inN ..).mp m)
  have noW : w∉inN A x := fun m => g.digon _ _ xw ((mem_inN ..).mp m)
  have within : outN A w⊆eligible_heads A y x w := by
    intro u hu
    have wu := (mem_outN ..).mp hu
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact lo _ wu,
      mem_erase.mpr ⟨by rintro rfl; exact g.digon _ _ xw wu,row_heads_available g.digon g.triangle y wR hu⟩⟩,
      fun p => g.triangle x w u xw wu ((mem_inN ..).mp p)⟩
  refine ⟨within,?_⟩
  let K := available A y
  have remaining := card_sdiff_add_card_eq_card within
  have mid := card_sdiff_add_card_inter ((K.erase x).erase w) (inN A x)
  have same : (K.erase x).erase w∩inN A x=inN A x∩K := by
    ext v; simp only [mem_erase,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2.2⟩,fun h => ⟨⟨fun e => noW (e ▸ h.1),fun e => noX (e ▸ h.1),h.2⟩,h.1⟩⟩
  rw [same] at mid
  have k1 := card_erase_add_one xK
  have k2 := card_erase_add_one (mem_erase.mpr ⟨wx,wK⟩)
  have parts := (partition_sizes lo g.digon y).1
  rw [g.degree] at remaining parts
  change (eligible_heads A y x w).card+(inN A x∩K).card=((K.erase x).erase w).card at mid
  dsimp only [K] at mid
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.common_head_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.common_head_complement
