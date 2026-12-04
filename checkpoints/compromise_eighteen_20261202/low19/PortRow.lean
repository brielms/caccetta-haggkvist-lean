import checkpoints.compromise_eighteen_20261202.low19.CellBudget
import checkpoints.compromise_eighteen_20261202.low19.PortBalance

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven CH.CompromiseGeneric
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {A : V → V → Prop} [DecidableRel A]

def area (col : V → C) (S : Finset C) := univ.filter fun x => col x∈S

omit [Fintype C] in
theorem amount_in_area (col : V → C) (B : Finset V) (S : Finset C) :
    (B∩area col S).card=∑ i∈S, amount col B i := by
  let D := B∩area col S
  have maps : (D : Set V).MapsTo col S := fun _ x => (mem_filter.mp (mem_inter.mp x).2).2
  have split := card_eq_sum_card_fiberwise maps
  change D.card=_
  rw [split]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp [D,area,and_assoc]
  aesop

omit [Fintype V] [DecidableEq V] in
theorem amount_all (col : V → C) (B : Finset V) : (∑ i, amount col B i)=B.card := by
  simpa [amount] using (card_eq_sum_card_fiberwise (s:=B) (t:=univ)
    (f:=col) (fun _ _ => mem_univ _)).symm

omit [Fintype C] in
theorem amount_apart (g : ∀ u v, A u v → ¬ A v u) (col : V → C) (u : V) (j : C) :
    amount col (outN A u) j+amount col (inN A u) j+(if col u=j then 1 else 0)≤amount col univ j := by
  let R := (outN A u).filter fun x => col x=j
  let P := (inN A u).filter fun x => col x=j
  let S := univ.filter fun x => col x=j
  have dis : Disjoint R P := disjoint_left.mpr fun x hx px =>
    g _ _ ((mem_outN ..).mp (mem_filter.mp hx).1) ((mem_inN ..).mp (mem_filter.mp px).1)
  have sub : R∪P⊆S.erase u := by
    intro x hx
    rcases mem_union.mp hx with f|f
    · have arc := (mem_outN ..).mp (mem_filter.mp f).1
      exact mem_erase.mpr ⟨fun e => by subst x; exact g _ _ arc arc,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp f).2⟩⟩
    · have arc := (mem_inN ..).mp (mem_filter.mp f).1
      exact mem_erase.mpr ⟨fun e => by subst x; exact g _ _ arc arc,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp f).2⟩⟩
  have lim := card_le_card sub
  rw [card_union_of_disjoint dis] at lim
  change R.card+P.card+(if col u=j then 1 else 0)≤S.card
  by_cases c : col u=j
  · have h : u∈S := by simp [S,c]
    have e := card_erase_add_one h
    simp only [ite_eq_left c]; omega
  · exact (by simpa [c] using lim.trans (card_le_card (erase_subset u S)))

omit [Fintype C] in
/-- A cell budget expressed wholly in terms of the per-color incoming and
outgoing numbers of a single vertex. -/
theorem amount_gate {d : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (col : V → C) (allowed : C → C → Bool)
    (valid : ∀ u v, A u v → allowed (col u) (col v)=true) (S T : Finset C)
    (closed : ∀ i∈T, i∈S ∧ ∀ j, allowed i j=true → j∈S) (u : V)
    (hit : 0<∑ i∈T, amount col (outN A u) i) :
    2*(∑ i∈T, amount col (outN A u) i)+3*(∑ i∈S, amount col (inN A u) i)+3*d+1+
      3*(if col u∈S then 1 else 0)≤3*(∑ i∈S, amount col univ i) := by
  have sub : area col T⊆area col S := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,(closed _ (mem_filter.mp hx).2).1⟩
  have deg (v : V) (hv : v∈area col T) : d≤(outN A v∩area col S).card := by
    have inc : outN A v⊆area col S := fun x hx => mem_filter.mpr ⟨mem_univ _,
      (closed _ (mem_filter.mp hv).2).2 _ (valid v x ((mem_outN ..).mp hx))⟩
    rw [inter_eq_left.mpr inc,g.degree]
  rw [←amount_in_area] at hit
  have h := cell_budget g small _ _ sub deg u (card_pos.mp hit)
  rw [amount_in_area,amount_in_area] at h
  have sz := amount_in_area col univ S
  rw [univ_inter] at sz
  by_cases e : col u∈S
  · have yes : u∈area col S := by simp [area,e]
    have eq := card_erase_add_one yes
    simp only [ite_eq_left e]; omega
  · have no : u∉area col S := by simp [area,e]
    rw [erase_eq_of_notMem no,sz] at h
    simpa [e] using h

end CH.CompromiseEighteen.Low19

/-- info: 'CH.CompromiseEighteen.Low19.amount_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.amount_gate
