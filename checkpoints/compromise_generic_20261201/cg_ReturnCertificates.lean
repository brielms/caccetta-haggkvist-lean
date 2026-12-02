import checkpoints.compromise_generic_20261201.cg_RowReplacement
import checkpoints.compromise_generic_20261201.cg_WitnessReplay
import checkpoints.compromise_generic_20261201.cg_ReturnCeiling

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven BudgetTable PairMoment
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- An individual return count may use ordinary or witness-activated budgets. -/
def ReturnCertificate (s : Shape) : Prop := Certificate s ∨ ∃ (w : ℕ → Row) (fs : ℕ → Factors),
  ∀ p : Fin 256, FullFour.checkPalette (WitnessBudget.score s w (fun i => dot (fs i))) (admit s) p.val=true

theorem excludes_return {d : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (y : V) (highest : ∀ u, (inN A u).card≤(inN A y).card) (room : 5≤Fintype.card V)
    {s : Shape} (shape : rootShape A y true=s) (proof : ReturnCertificate s) : False := by
  have lo := fun u e => g.digon u u e e
  rcases proof with base | ⟨w,fs,checks⟩
  · exact excludes_certificate lo g.digon g.triangle d g.degree small y highest room true shape base
  · apply WitnessBudget.excludes lo g.digon g.triangle d g.degree small y highest room true w fs
    simpa only [shape] using checks

theorem maximum_return_bound {d h z r : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (room : 5≤Fintype.card V) (cap : ∀ u, (inN A u).card≤h) (order : 1+d+z+h=Fintype.card V)
    (higher : ∀ t, r<t → t≤z → ReturnCertificate ⟨d,h,z,t,true⟩) :
    ∀ u, (inN A u).card=h → (mark A u true).card≤r := by
  intro u full
  have part := partition_sizes (fun x e => g.digon x x e e) g.digon u
  have deg := g.degree u
  have neut : (neutral A u).card=z := by omega
  let t := (mark A u true).card
  have width : t≤z := (card_le_card (filter_subset _ _)).trans_eq neut
  by_contra! large
  exact excludes_return g small u (fun v => (cap v).trans_eq full.symm) room
    (s:=⟨d,h,z,t,true⟩) (by simp [rootShape,t,g.degree,full,neut]) (higher t large width)

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.maximum_return_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.maximum_return_bound
