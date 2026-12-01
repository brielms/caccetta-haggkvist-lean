import checkpoints.laws_external_20261130.results.ext_l1_height_four
import checkpoints.laws_external_20261130.results.ext_marked_puncture

namespace LeanCH.BR.ExtL1FourTerminal
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6

/-- A five-shell change in the cumulative BFS order controls the next shell.
All widths and signs before the five indicated shells are free. -/
theorem next_of_order_change {D : CH.Digraph} {V : Finset ℕ} {u q r t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (time : t+6 ≤ q)
    (flat : (bfs D V u (t+1)).card=r)
    (wide : ∀ i : ℕ, t+1 < i → i ≤ t+5 → r < (bfs D V u i).card)
    (closed : ∀ i, t+1 ≤ i → i ≤ t+5 → ∀ x ∈ bfs D V u i, ∀ y ∈ outN D V x,
      ∀ j, j ≤ t → y ∉ bfs D V u j)
    (changeCost : (puncture D V u (t+5)).card+r+1 ≤ (puncture D V u t).card+5*r+q) :
    r ≤ (bfs D V u (t+6)).card := by
  classical
  let L := bfs D V u
  have plus (j : ℕ) : (puncture D V u (j+1)).card = (puncture D V u j).card+(L (j+1)).card := by
    rw [puncture_card,puncture_card,sum_Icc_succ_top (by omega)]
  have sum : (L (t+1)).card+(L (t+2)).card+(L (t+3)).card+(L (t+4)).card+(L (t+5)).card+r+1 ≤ 5*r+q := by
    rw [plus (t+4),plus (t+3),plus (t+2),plus (t+1),plus t] at changeCost
    simp only [Nat.add_assoc, Nat.reduceAdd] at changeCost
    omega
  have widths (i : ℕ) (lo : t+1 ≤ i) (hi : i ≤ t+5) : r ≤ (L i).card := by
    rcases eq_or_lt_of_le lo with eq | less
    · subst i; exact flat.ge
    exact (wide i less hi).le
  have H : ExtL1Cycle.Window D V L q r (t+1) (t+5) := by
    refine ⟨free,bfs_sub hu,bfs_disj,widths,fun i _ _ x xi => deg x (bfs_sub hu i xi),?_⟩
    intro i bi ip x xi y yo
    obtain ⟨j,ji,yj⟩ := bfs_step free hu i (by omega) (by omega) x xi y yo
    exact ⟨j,by by_contra! low; exact closed i bi ip x xi y yo j (by omega) yj,ji,yj⟩
  obtain ⟨s,sm,only⟩ := ExtL1HeightFour.window_four H r11 (by omega) flat wide (by
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega)]
    simp only [Icc_self,sum_singleton,Nat.add_assoc,Nat.reduceAdd]
    omega)
  have enough := (H.quota (t+4) (by omega) (by omega) s (mem_sdiff.mp sm).1).trans (card_le_card only)
  let Y := Yc D V L (t+5)
  have ysub : Y ⊆ L (t+5) := sdiff_subset
  have yv := ysub.trans (bfs_sub hu (t+5))
  change r ≤ Y.card at enough
  have split := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := t+5))
  change Y.card+(Tl D V L (t+5)).card=(L (t+5)).card at split
  have small : (L (t+5)).card ≤ q := by
    have a := H.lo (t+1) (by omega) (by omega)
    have b := H.lo (t+2) (by omega) (by omega)
    have c := H.lo (t+3) (by omega) (by omega)
    have d := H.lo (t+4) (by omega) (by omega)
    omega
  obtain ⟨v,vy,sink⟩ := BRq3.exists_sink (free.mono_set yv) (card_pos.mp (by omega : 0<Y.card))
    ((card_le_card ysub).trans small)
  apply (deg v (yv vy)).trans (card_le_card ?_)
  intro x xo
  have loc := Yc_closed (D := D) (L := L) (ℓ := t+5) vy xo
  exact (mem_union.mp loc).resolve_left (fun xy => sink x xy (mem_outN.mp xo).2)

/-- At a low terminal excess, failure after a flat shell and four wide ones forces
a real arc back to or past their boundary. Only one earlier order floor is used. -/
theorem landing_at_failure {D : CH.Digraph} {V : Finset ℕ} {u q r t E : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (time : t+6 ≤ q) (slack : r+E+1 ≤ q)
    (prior : t*r ≤ (puncture D V u t).card)
    (terminal : (puncture D V u (t+5)).card ≤ (t+5)*r+E)
    (flat : (bfs D V u (t+1)).card=r)
    (wide : ∀ i : ℕ, t+1 < i → i ≤ t+5 → r < (bfs D V u i).card)
    (fail : (bfs D V u (t+6)).card < r) :
    ∃ i, t+1 ≤ i ∧ i ≤ t+5 ∧ ∃ x ∈ bfs D V u i, ∃ y ∈ outN D V x,
      ∃ j, j ≤ t ∧ y ∈ bfs D V u j := by
  classical
  by_contra! no
  apply fail.not_ge
  apply next_of_order_change free hu deg r11 time flat wide no
  rw [Nat.add_mul] at terminal
  omega

#print axioms next_of_order_change
#print axioms landing_at_failure
end LeanCH.BR.ExtL1FourTerminal
