import checkpoints.compromise_generic_20261201.cg_PairedLocalInterval

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven CH.CompromiseGeneric
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- A row budget on arbitrary cell unions. Only the particular outgoing subset
used by the argument has to fit within the small-set induction. -/
theorem cell_budget {d e : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (T S : Finset V) (sub : T⊆S) (degree : ∀ v∈T, e≤(outN A v∩S).card)
    (u : V) (live : (outN A u∩T).Nonempty) :
    2*(outN A u∩T).card+3*(inN A u∩S).card+3*e+1≤3*(S.erase u).card := by
  let Q := outN A u∩T
  have width : Q.card≤d := (card_le_card inter_subset_left).trans (g.degree u).le
  obtain ⟨v,hv,low⟩ := small Q live width
  have pack := neighbourhood_budget (fun x h => g.digon x x h h) g.digon g.triangle S Q u v
    (inter_subset_right.trans sub) inter_subset_left hv
  have deg := degree v (mem_inter.mp hv).2
  have nonempty := card_pos.mpr live
  change 2*Q.card+3*(inN A u∩S).card+3*e+1≤3*(S.erase u).card
  change 0<Q.card at nonempty
  omega

/-- Every missed head outside a cell union can decrease the degree that
enters its budget by at most one. The bound can be shared by many cells. -/
theorem cell_floor {d w : ℕ} (g : RowReplacement.Regular A d) (S : Finset V) (u : V)
    (outside : (outN A u\S).card≤w) : d-w≤(outN A u∩S).card := by
  have split := card_sdiff_add_card_inter (outN A u) S
  rw [g.degree] at split
  omega

end CH.CompromiseEighteen.Low19

/-- info: 'CH.CompromiseEighteen.Low19.cell_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.cell_budget
