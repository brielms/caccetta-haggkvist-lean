import checkpoints.compromise_eighteen_20261202.low19.PositiveIncome

namespace CH.TriangleExtremal.PathIncome
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.TriangleExtremal.OppositePaths
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Ordered nonadjacent pairs inside a vertex set. -/
def holes (A : V → V → Prop) [DecidableRel A] (S : Finset V) :=
  ∑ a∈S, (S∩neutral A a).card

def mass (A : V → V → Prop) [DecidableRel A] (y : V) :=
  ∑ b∈unmarked A y, ((via A y b).card+(via A b y).card)

/-- Every correction is a nonnegative graph count. An incoming edge to a return
from outside both the row and the nonreturning neutrals consumes no path counted
by the two losses. -/
def bonus (A : V → V → Prop) [DecidableRel A] (y : V) (h : ℕ) :=
  holes A (outN A y)+holes A (unmarked A y)+
    2*(∑ t∈mark A y true, ((h-(inN A t).card)+((inN A t)\(outN A y∪unmarked A y)).card))

private theorem inside {d : ℕ} (g : RowReplacement.Regular A d) (S : Finset V) :
    2*(∑ a∈S, (outN A a∩S).card)+holes A S+S.card=S.card*S.card := by
  have row (b : V) (hb : b∈S) :
      (outN A b∩S).card+(S∩neutral A b).card+(inN A b∩S).card+1=S.card := by
    have h := StarSampling.root_parts (fun x e => g.digon x x e e) g.digon b S
    rwa [ite_eq_left hb,inter_comm S (outN A b),inter_comm S (inN A b)] at h
  have all := sum_congr (s₁:=S) rfl row
  simp only [sum_const,sum_add_distrib,smul_eq_mul,Nat.mul_one] at all
  rw [←double_count A S S] at all
  unfold holes
  omega

/-- Exact at every order and every regular degree. Only the returning vertices'
indegrees need to be at most h. -/
theorem conservation {d h : ℕ} (g : RowReplacement.Regular A d) (y : V)
    (cap : ∀ t∈mark A y true, (inN A t).card≤h) :
    let s := (unmarked A y).card
    let r := (mark A y true).card
    2*mass A y+s*s+2*(r*h)=d*(d+1)+2*(s*d)+s+bonus A y h := by
  let R := outN A y
  let U := unmarked A y
  let M := mark A y true
  let P := inN A y
  have sub : M⊆neutral A y := filter_subset ..
  have ru : Disjoint R U := disjoint_left.mpr fun x xr xu =>
    (mem_sdiff.mp (mem_sdiff.mp xu).1).2 xr
  have um : Disjoint U M := disjoint_left.mpr fun x xu xm => (mem_sdiff.mp xu).2 xm
  have up : Disjoint U P := disjoint_left.mpr fun x xu xp =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp xu).1).1).2 xp
  have mp : Disjoint M P := disjoint_left.mpr fun x xm xp =>
    (mem_sdiff.mp (mem_sdiff.mp (sub xm)).1).2 xp
  have row (b : V) (hb : b∈U) :
      (outN A b∩U).card+(outN A b∩M).card+(via A b y).card=d := by
    have eq : ((outN A b∩U)∪(outN A b∩M))∪(outN A b∩P)=outN A b := by
      apply Subset.antisymm (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
      intro x hx
      rcases mem_union.mp (confined_unmarked hb hx) with z|p
      · by_cases m : x∈M
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,m⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨z,m⟩⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,p⟩)
    have count := congrArg card eq
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨up.mono inter_subset_right inter_subset_right,
      mp.mono inter_subset_right inter_subset_right⟩),card_union_of_disjoint (um.mono inter_subset_right inter_subset_right),
      g.degree] at count
    exact count
  have income (t : V) (ht : t∈M) :
      (via A y t).card+(inN A t∩U).card+((inN A t)\(R∪U)).card+(h-(inN A t).card)=h := by
    have split := card_sdiff_add_card_inter (inN A t) (R∪U)
    rw [inter_union_distrib_left,card_union_of_disjoint (ru.mono inter_subset_right inter_subset_right),
      inter_comm (inN A t) R] at split
    have bound := cap t ht
    change (R∩inN A t).card+_+_+_=h
    omega
  have f := neutral_path_mass g y
  have msplit := sum_sdiff (f:=fun b => (via A y b).card) sub
  change (∑ b∈U, (via A y b).card)+(∑ b∈M, (via A y b).card)=_ at msplit
  have rev := sum_congr (s₁:=U) rfl row
  have inc := sum_congr (s₁:=M) rfl income
  simp only [sum_const,sum_add_distrib,smul_eq_mul] at rev inc
  rw [double_count A U M] at rev
  have intr := inside g U
  change d*(d+1)+holes A R=_ at f
  dsimp only
  unfold mass bonus
  simp only [sum_add_distrib]
  change 2*((∑ b∈U, (via A y b).card)+(∑ b∈U, (via A b y).card))+U.card*U.card+2*(M.card*h)=
    d*(d+1)+2*(U.card*d)+U.card+(holes A R+holes A U+
    2*((∑ t∈M,(h-(inN A t).card))+(∑ t∈M,((inN A t)\(R∪U)).card)))
  omega

/-- The exact surplus over `2 s (d+k+e+2)`, with excess indegree k,
order 3d−e, and r returning neutrals. Written without natural subtraction. -/
theorem near_third {d k e : ℕ} (g : RowReplacement.Regular A d) (y : V)
    (order : Fintype.card V+e=3*d) (full : (inN A y).card=d+k)
    (cap : ∀ t∈mark A y true, (inN A t).card≤d+k) :
    let s := (unmarked A y).card
    let r := (mark A y true).card
    2*mass A y+r*(r+2*k)=2*s*(d+k+e+2)+(k+e+1)*(k+e+2)+r+bonus A y (d+k) := by
  let s := (unmarked A y).card
  let r := (mark A y true).card
  have sub : mark A y true⊆neutral A y := filter_subset ..
  have parts := card_sdiff_add_card_eq_card sub
  have root := partition_sizes (fun x f => g.digon x x f f) g.digon y
  have deg := g.degree y
  change s+r=_ at parts
  have rel : d=s+r+k+e+1 := by omega
  have law := conservation g y cap
  change 2*mass A y+s*s+2*(r*(d+k))=d*(d+1)+2*(s*d)+s+bonus A y (d+k) at law
  change 2*mass A y+r*(r+2*k)=2*s*(d+k+e+2)+(k+e+1)*(k+e+2)+r+bonus A y (d+k)
  rw [rel] at law ⊢
  nlinarith only [law]

/-- When the quadratic correction covers the cost of the returning set,
some nonreturning neutral carries strictly more than h+e+2 paths. -/
theorem threshold {d k e : ℕ} (g : RowReplacement.Regular A d) (y : V)
    (order : Fintype.card V+e=3*d) (full : (inN A y).card=d+k)
    (cap : ∀ t∈mark A y true, (inN A t).card≤d+k)
    (cover : let r := (mark A y true).card; r*(r+2*k)≤(k+e+1)*(k+e+2)+r) :
    ∃ b∈unmarked A y, d+k+e+3≤(via A y b).card+(via A b y).card := by
  let s := (unmarked A y).card
  let r := (mark A y true).card
  have root := partition_sizes (fun x f => g.digon x x f f) g.digon y
  have deg := g.degree y
  have missing := CH.CompromiseEighteen.Low19.row_has_neutral_pair g y
    (show (neutral A y).card<d by omega)
  have pos : 0<bonus A y (d+k) := by
    change 0<holes A (outN A y)+_+_
    change 0<holes A (outN A y) at missing
    omega
  have law := near_third g y order full cap
  change 2*mass A y+r*(r+2*k)=2*s*(d+k+e+2)+(k+e+1)*(k+e+2)+r+bonus A y (d+k) at law
  change r*(r+2*k)≤_ at cover
  by_contra! none
  have bound := sum_le_sum (s:=unmarked A y) (g:=fun _ => d+k+e+2)
    (fun b hb => show (via A y b).card+(via A b y).card≤d+k+e+2 from by have := none b hb; omega)
  simp only [sum_const,smul_eq_mul] at bound
  change mass A y≤s*(d+k+e+2) at bound
  rw [Nat.mul_assoc 2 s] at law
  omega

end CH.TriangleExtremal.PathIncome

/-- info: 'CH.TriangleExtremal.PathIncome.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleExtremal.PathIncome.threshold
