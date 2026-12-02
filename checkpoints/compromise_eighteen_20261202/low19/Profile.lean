import checkpoints.compromise_eighteen_20261202.low19.PairedColor
import checkpoints.compromise_eighteen_20261202.low19.PortRow

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven CH.CompromiseGeneric
open CH.CompromiseGeneric.Paired

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

omit [Fintype V] [DecidableEq V] in
private theorem no_port (R : Finset V) (col : V → Index) (j : Index) (empty : ∀ x∈R, col x≠j) :
    amount col R j=0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun x hx => empty x (mem_filter.mp hx).1 (mem_filter.mp hx).2

omit [DecidableEq V] in
private theorem yes_port (R : Finset V) (col : V → Index) (j : Index) (full : ∀ x, col x=j → x∈R) :
    amount col R j=amount col univ j := by
  unfold amount
  congr 1; ext x; simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨full x h,h⟩⟩

theorem actual_profile {s : Tagged.Frame} (degree : s.d=18) (maximal : s.h=19)
    {y a : V} (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (good : Good A s a)
    (u : V) : let col := col8 A y a
    Profile (amount col univ) (col u) (amount col (outN A u)) (amount col (inN A u)) := by
  let col := col8 A y a
  have pair := paired_edge_colors H narrow edge good
  have high (v : V) (hi : 6≤(col v).val) : v=y ∨ v=a := by
    by_contra! ne
    have small := cell_lt (A:=A) (y:=y) (a:=a) v
    simp [col,col8,ne.1,ne.2] at hi
    omega
  refine ⟨(amount_all ..).trans ((H.reg.degree u).trans degree),?_,amount_apart H.reg.digon col u,?_,?_,?_,?_,?_⟩
  · rw [amount_all,←maximal]; exact H.cap u
  · intro j bad
    exact no_port _ _ _ fun x hx e => by
      have := (pair u x).1 ((mem_outN ..).mp hx)
      rw [e,bad] at this; contradiction
  · intro j bad
    exact no_port _ _ _ fun x hx e => by
      have := (pair x u).1 ((mem_inN ..).mp hx)
      rw [e,bad] at this; contradiction
  · intro j bound ok
    apply yes_port
    intro x e
    apply (mem_outN ..).mpr
    apply (pair u x).2
    · rcases bound with h|h
      · exact (high u h).elim Or.inl (fun e => Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (high x (by simpa [col,e] using h)))
    · rwa [e]
  · intro j bound ok
    apply yes_port
    intro x e
    apply (mem_inN ..).mpr
    apply (pair x u).2
    · rcases bound with h|h
      · exact Or.inr (Or.inr (high u h))
      · exact (high x (by simpa [col,e] using h)).elim Or.inl (fun f => Or.inr (Or.inl f))
    · rwa [e]
  · intro S T closed hit
    have bound := amount_gate H.reg H.small col allowed8 (fun x v => (pair x v).1) S T closed u hit
    rw [degree] at bound
    omega

end CH.CompromiseEighteen.Low19
