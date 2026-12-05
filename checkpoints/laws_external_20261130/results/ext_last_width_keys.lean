import checkpoints.laws_external_20261130.results.ext_first_shell_discount
import checkpoints.laws_external_20261130.results.ext_return_wide
import checkpoints.laws_external_20261130.results.ext_adjacent_dip

namespace LeanCH.BR.ExtLastWidthKeys
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture

/-- Two successive unit rises each followed by a unit dip restore the
full next width. The middle rise can have any width at most r+1. -/
theorem rise_dip_twice {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (wide : (bfs D V u 2).card = r + 1) (down : (bfs D V u 3).card + 1 ≤ r)
    (next : (bfs D V u 4).card ≤ r + 1) (topLow : 5 ≤ (bfs D V u 5).card)
    (top : (bfs D V u 5).card ≤ r) : r ≤ (bfs D V u 6).card := by
  have flat (i : ℕ) (i1 : 1 ≤ i) (ik : i<2) : (bfs D V u i).card=r := by rwa [show i=1 by omega]
  obtain ⟨qr,_,_⟩ := ExtAdjacentDip.adjacent_dip_fan free hu deg r10 rq (by decide : 2 ≤ 2)
    (by omega) flat wide down
  apply ExtReturnWide.returned_floor_of_loss (a := 0) (k := 3) (e := 0) free hu deg r10 rq
    (by decide) (by omega)
  · simpa [puncture,one] using (show r ≤ 2*r by omega)
  · simpa only [Nat.reduceAdd,qr] using wide
  · exact down
  · rw [show Icc 1 (3-1) = {1,2} by decide]
    simp only [sum_insert (show 1 ∉ ({2} : Finset ℕ) by decide),sum_singleton,Nat.reduceAdd]
    omega
  · exact topLow
  · exact top.trans (Nat.le_succ _)
  · exact Or.inr (top.trans rq)

/-- The sixth-shell dip after two separated rises has successor at least
r−1 on the two-slack row. Only the total order of the first five shells
and the widths of the first two and sixth shells enter the bound. -/
theorem two_separated_rises {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r + 2 ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card ≤ r) (early : (puncture D V u 5).card ≤ 5 * r + 2)
    (dip : (bfs D V u 6).card + 1 = r) : r ≤ (bfs D V u 7).card+(if 13 ≤ r then 0 else 1) := by
  apply ExtFirstShellDiscount.discounted_floor (k := 5) (p := r-6) (d := 6) (h := 5)
    free hu deg (by omega) (by decide) (by omega) (by omega) (by omega) (by decide) (by decide) one two
    (by simp only [Nat.reduceAdd] at *; omega) (by simp only [Nat.reduceAdd] at *; omega)
    (by simp only [Nat.reduceAdd] at *; omega) (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
  split <;> simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] <;> omega

#print axioms rise_dip_twice
#print axioms two_separated_rises
end LeanCH.BR.ExtLastWidthKeys
