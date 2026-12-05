import LeanCH.BR.BRq6Seeds
import checkpoints.shen_extension.ShapeClimbRoot

namespace LeanCH.BR.LayerQuotaPrefix
open Finset BRq2 BRq3

/-- A prefix with a small next shell retains enough degree on its own
labels to invoke the public fixed-degree order theorem. -/
theorem order {D : CH.Digraph} {V U F : Finset ℕ} {q r d : ℕ}
    (free : QFree D U q) (live : U.Nonempty) (hq : 5 ≤ q) (low : 2 ≤ d) (high : d < 6)
    (degree : ∀ v ∈ U, r ≤ (outN D V v).card)
    (keep : ∀ v ∈ U, outN D V v ⊆ U ∪ F) (retained : d + F.card ≤ r) :
    q*d+1 ≤ U.card := by
  apply BRq6.lower_order hq low high free _ live
  intro v vu
  have cover : outN D V v ⊆ outN D U v ∪ F := by
    intro y hy
    exact (mem_union.mp (keep v vu hy)).elim
      (fun yu => mem_union_left _ (mem_outN.mpr ⟨yu,(mem_outN.mp hy).2⟩)) (mem_union_right _)
  have bound := (degree v vu).trans ((card_le_card cover).trans (card_union_le ..))
  omega

/-- The same estimate at any depth in an actual labelled BFS. -/
theorem on_ball {D : CH.Digraph} {V : Finset ℕ} {q r d u : ℕ}
    (free : QFree D V q) (root : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hq : 5 ≤ q) (low : 2 ≤ d) (high : d < 6) (k : ℕ)
    (retained : d + (DotTwoPassShellTransport.layer D V (k + 1) u).card ≤ r) :
    q*d+1 ≤ (ball D V u k).card := by
  apply order (free.mono_set ball_subset) ⟨u,self_mem_ball root⟩ hq low high
    (fun v hv => degree v (ball_subset hv)) _ retained
  intro v hv y hy
  by_cases old : y ∈ ball D V u k
  · exact mem_union_left _ old
  · exact mem_union_right _ (ShapeClimbRoot.mem_layer.mpr ⟨ball_step hv (mem_outN.mp hy).1 (mem_outN.mp hy).2,
      by simpa only [Nat.add_sub_cancel] using old⟩)

/-- Rows marked UNDECIDED in the R10 r=4,5 sweep. Each has outdegree five,
and the proposed violating next shell has at most one label. -/
def pending : List (ℕ × List ℕ) := [
  (7,[5,5,7,8]), (7,[5,6,6,8]), (7,[5,6,7,7]), (7,[5,7,6,7]), (7,[5,7,8]),
  (8,[5,5,7,9]), (8,[5,6,6,9]), (8,[5,7,9]),
  (9,[5,5,5,8,9]), (9,[5,5,8,9]), (9,[5,8,9])]

private theorem sizes : ∀ p ∈ pending, 5 ≤ p.1 ∧ 1+p.2.sum ≤ p.1*4 := by decide

/-- All eleven reported finite prefixes are impossible as soon as their rows
have the SAT model's degree, head containment and girth. Covers the original
BFS with its root included, and the smaller root-free SAT prefix. -/
theorem exclude_eleven {D : CH.Digraph} {V U F : Finset ℕ} {q : ℕ} {widths : List ℕ}
    (listed : (q, widths) ∈ pending) (free : QFree D U q) (live : U.Nonempty)
    (size : U.card ≤ 1 + widths.sum) (degree : ∀ v ∈ U, 5 ≤ (outN D V v).card)
    (keep : ∀ v ∈ U, outN D V v ⊆ U ∪ F) (pool : F.card ≤ 1) : False := by
  obtain ⟨hq,hs⟩ := sizes _ listed
  change 5 ≤ q at hq
  change 1+widths.sum ≤ q*4 at hs
  have bound := order free live hq (by decide : 2 ≤ 4) (by decide) degree keep (by omega)
  omega

end LeanCH.BR.LayerQuotaPrefix

#print axioms LeanCH.BR.LayerQuotaPrefix.order
#print axioms LeanCH.BR.LayerQuotaPrefix.on_ball
#print axioms LeanCH.BR.LayerQuotaPrefix.exclude_eleven
