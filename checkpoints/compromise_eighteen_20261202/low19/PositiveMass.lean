import checkpoints.triangle_arbitrary_20261202.extremal.OppositePaths
import checkpoints.compromise_generic_20261201.cg_PartialBudget

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.TriangleExtremal.OppositePaths
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Total two-way path mass on neutrals which have no common head with the
root. A returning neutral can remove at most d forward paths and can absorb
at most one outgoing edge from each remaining neutral. -/
theorem nonreturn_mass {d : ℕ} (g : RowReplacement.Regular A d) (y : V) :
    let M := mark A y true
    let U := unmarked A y
    d*(d+1)+2*(U.card*d)≤2*(∑ b∈U, ((via A y b).card+(via A b y).card))+
      2*(M.card*d)+2*(U.card*M.card)+U.card*(U.card-1) := by
  let M := mark A y true
  let U := unmarked A y
  have sub : M⊆neutral A y := filter_subset ..
  have forward := neutral_path_mass g y
  have split := sum_sdiff (f:=fun b => (via A y b).card) sub
  change (∑ b∈U, (via A y b).card)+(∑ b∈M, (via A y b).card)=_ at split
  have loss := sum_le_sum (s:=M) (f:=fun b => (via A y b).card) (g:=fun _ => d)
    fun b _ => (card_le_card (inter_subset_left (s₁:=outN A y) (s₂:=inN A b))).trans (g.degree y).le
  simp only [sum_const,smul_eq_mul] at loss
  have row (b : V) (hb : b∈U) :
      d≤(outN A b∩U).card+M.card+(via A b y).card := by
    have incl : outN A b⊆((outN A b∩U)∪M)∪via A b y := by
      intro x hx
      rcases mem_union.mp (confined_unmarked hb hx) with hn|hp
      · by_cases hm : x∈M
        · exact mem_union_left _ (mem_union_right _ hm)
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hn,hm⟩⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,hp⟩)
    have h := (card_le_card incl).trans (card_union_le ..)
    have j := card_union_le (outN A b∩U) M
    rw [g.degree] at h
    omega
  have reverse := sum_le_sum (s:=U) (f:=fun _ => d) row
  simp only [sum_const,sum_add_distrib,smul_eq_mul] at reverse
  have inter := CH.CompromiseEleven.twice_internal_arcs g.digon U
  change d*(d+1)+2*(U.card*d)≤2*(∑ b∈U, ((via A y b).card+(via A b y).card))+
    2*(M.card*d)+2*(U.card*M.card)+U.card*(U.card-1)
  rw [sum_add_distrib]
  omega

/-- With one or two returns at the first ceiling, one nonreturning neutral
has at least 21 or 20 two-edge paths to and from the root, respectively. -/
theorem positive_pair (g : RowReplacement.Regular A 18) (y : V) (neutralSize : (neutral A y).card=16)
    (ret : (mark A y true).card=1 ∨ (mark A y true).card=2) :
    ∃ b∈unmarked A y, 22-(mark A y true).card≤(via A y b).card+(via A b y).card := by
  have mass := nonreturn_mass g y
  dsimp only at mass
  have sub : mark A y true⊆neutral A y := filter_subset ..
  have pop := card_sdiff_add_card_eq_card sub
  change (unmarked A y).card+(mark A y true).card=_ at pop
  by_contra! no
  have upper := sum_le_sum (s:=unmarked A y) (g:=fun _ => 21-(mark A y true).card)
    (fun b hb => show (via A y b).card+(via A b y).card≤21-(mark A y true).card from by
      have := no b hb; omega)
  simp only [sum_const,smul_eq_mul] at upper
  rcases ret with one|two
  · have s : (unmarked A y).card=15 := by omega
    rw [one,s] at mass upper
    omega
  · have s : (unmarked A y).card=14 := by omega
    rw [two,s] at mass upper
    omega

end CH.CompromiseEighteen.Low19

/-- info: 'CH.CompromiseEighteen.Low19.positive_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.positive_pair
