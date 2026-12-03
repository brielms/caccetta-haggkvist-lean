import checkpoints.compromise_eighteen_20261202.low19.PositiveMass
import checkpoints.compromise_generic_20261201.cg_RichRows

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.TriangleExtremal.OppositePaths
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Both losses at the returning set are incoming edges to the same vertices.
The forward loss comes from the first row, the reverse loss from the disjoint
nonreturning neutral set. The row's missing pairs remain on the lower side. -/
theorem nonreturn_income {d : ℕ} (g : RowReplacement.Regular A d) (y : V) :
    let M := mark A y true
    let U := unmarked A y
    let R := outN A y
    d*(d+1)+(∑ a∈R, (R∩neutral A a).card)+2*(U.card*d)≤
      2*(∑ b∈U, ((via A y b).card+(via A b y).card))+2*(∑ t∈M,(inN A t).card)+U.card*(U.card-1) := by
  let M := mark A y true
  let U := unmarked A y
  let R := outN A y
  have sub : M⊆neutral A y := filter_subset ..
  have path := neutral_path_mass g y
  have split := sum_sdiff (f:=fun b => (via A y b).card) sub
  change (∑ b∈U, (via A y b).card)+(∑ b∈M, (via A y b).card)=_ at split
  have row (b : V) (hb : b∈U) :
      d≤(outN A b∩U).card+(outN A b∩M).card+(via A b y).card := by
    have sub_ : outN A b⊆((outN A b∩U)∪(outN A b∩M))∪via A b y := by
      intro x hx
      rcases mem_union.mp (confined_unmarked hb hx) with hn|hp
      · by_cases hm : x∈M
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,hm⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hn,hm⟩⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,hp⟩)
    have h := (card_le_card sub_).trans (card_union_le ..)
    have j := card_union_le (outN A b∩U) (outN A b∩M)
    rw [g.degree] at h; omega
  have rev := sum_le_sum (s:=U) (f:=fun _ => d) row
  simp only [sum_const,sum_add_distrib,smul_eq_mul] at rev
  have cap (t : V) : (via A y t).card+(inN A t∩U).card≤(inN A t).card := by
    have dis : Disjoint (via A y t) (inN A t∩U) := disjoint_left.mpr fun x hx xu =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp xu).2).1).2 (mem_inter.mp hx).1
    rw [←card_union_of_disjoint dis]
    exact card_le_card (union_subset inter_subset_right inter_subset_left)
  have cover := sum_le_sum (s:=M) fun t _ => cap t
  rw [sum_add_distrib] at cover
  rw [double_count A U M] at rev
  have internal := CH.CompromiseEleven.twice_internal_arcs g.digon U
  dsimp only
  rw [sum_add_distrib]
  change d*(d+1)+(∑ a∈R,(R∩neutral A a).card)+2*(U.card*d)≤
    2*((∑ b∈U,(via A y b).card)+(∑ b∈U,(via A b y).card))+2*(∑ t∈M,(inN A t).card)+U.card*(U.card-1)
  change d*(d+1)+(∑ a∈R,(R∩neutral A a).card)=_ at path
  omega

theorem row_has_neutral_pair {d : ℕ} (g : RowReplacement.Regular A d) (y : V)
    (narrow : (neutral A y).card<d) :
    0<∑ a∈outN A y, (outN A y∩neutral A a).card := by
  let R := outN A y
  have live : R.Nonempty := card_pos.mp ((g.degree y).symm ▸ (show 0<d by omega))
  by_contra! h
  have complete (u : V) (hu : u∈R) (v : V) (hv : v∈R) (diff : v≠u) : A u v ∨ A v u := by
    by_contra! none
    have hnu := (RowReplacement.neutral_iff u v).mpr ⟨diff,none.2,none.1⟩
    have pos := card_pos.mpr (show (R∩neutral A u).Nonempty from ⟨v,mem_inter.mpr ⟨hv,hnu⟩⟩)
    have lower := single_le_sum (s:=R) (f:=fun a => (R∩neutral A a).card) (fun _ _ => Nat.zero_le _) hu
    change (∑ a∈R, (R∩neutral A a).card)≤0 at h
    omega
  obtain ⟨u,hu,sink⟩ := Tagged.tournament_sink g.digon g.triangle R live complete
  obtain ⟨v,hv⟩ := row_hits_row g.digon g.triangle d g.degree y hu narrow
  have arc := (mem_outN ..).mp (mem_inter.mp hv).1
  rcases sink v (mem_inter.mp hv).2 with rfl|back
  · exact g.digon _ _ arc arc
  · exact g.digon _ _ arc back

/-- One or two returning neutrals force a nonreturning vertex with at least
22 two-edge paths between it and the root. Only the returning vertices
themselves need an indegree bound. -/
theorem positive_pair22 (g : RowReplacement.Regular A 18) (y : V) (neut : (neutral A y).card=16)
    (ret : (mark A y true).card=1 ∨ (mark A y true).card=2)
    (income : ∀ t∈mark A y true, (inN A t).card≤19) :
    ∃ b∈unmarked A y, 22≤(via A y b).card+(via A b y).card := by
  have mass := nonreturn_income g y
  dsimp only at mass
  have missing := row_has_neutral_pair g y (by omega)
  have cap := sum_le_sum income
  simp only [sum_const,smul_eq_mul] at cap
  have sub : mark A y true⊆neutral A y := filter_subset ..
  have pop := card_sdiff_add_card_eq_card sub
  change (unmarked A y).card+(mark A y true).card=_ at pop
  by_contra! no
  have upper := sum_le_sum (s:=unmarked A y) (g:=fun _ => 21)
    (fun b hb => show (via A y b).card+(via A b y).card≤21 from by have := no b hb; omega)
  simp only [sum_const,smul_eq_mul] at upper
  rcases ret with one|two
  · have s : (unmarked A y).card=15 := by omega
    rw [s] at mass upper
    rw [one] at cap
    omega
  · have s : (unmarked A y).card=14 := by omega
    rw [s] at mass upper
    rw [two] at cap
    omega

end CH.CompromiseEighteen.Low19

/-- info: 'CH.CompromiseEighteen.Low19.positive_pair22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.positive_pair22
