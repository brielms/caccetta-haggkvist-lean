import checkpoints.laws_external_20261130.results.ext_l1_ancestor_price

namespace LeanCH.BR.ExtL1TerminalAncestors
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtRowInduction ExtMarkedPuncture ClaudeLawS6 ExtWideTopCore

/-- Once the first two units exceed the available order, the remaining
plateau of the integral prices every additional ancestor. -/
private theorem two_units {M K T H A : ℕ} (room : K+2 ≤ T)
    (bill : 2*H+(min M T-K)*(min M T-K+1)+2*(T-min M T)*(min M T-K) ≤ 2*A)
    (full : A+1 < H+2*(T-K)) : M ≤ K+1 := by
  by_contra! big
  let J := min M T
  let h := J-K
  have js : K+2 ≤ J := by dsimp [J]; omega
  have hs : 2 ≤ h := by dsimp [h]; omega
  have jt : J ≤ T := min_le_right _ _
  have split : T-K=(T-J)+h := by dsimp [h]; omega
  have quadratic : 4*h ≤ h*(h+1)+2 := by
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hs
    rw [hp]
    nlinarith only [Nat.zero_le (p*p),Nat.zero_le p]
  have tail := Nat.mul_le_mul_left (2*(T-J)) hs
  change 2*H+h*(h+1)+2*(T-J)*h ≤ 2*A at bill
  omega

/-- An entire within-shell ancestor cone of a row returning to the previous
clean core has size at most the current width excess plus two. -/
theorem adjacent_cone {D : CH.Digraph} {V : Finset ℕ} {u q r X j v : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (rq : r ≤ q) (room : 2*X+5 ≤ q)
    (width : (bfs D V u (j+1)).card ≤ r+X)
    (pair : (Yc D V (bfs D V u) j).card + (bfs D V u (j+1)).card ≤ 2*r+X)
    (vm : v ∈ bfs D V u (j+1)) (back : (outN D V v ∩ Yc D V (bfs D V u) j).Nonempty) :
    (ancestors D (bfs D V u (j+1)) v).card+r ≤ (bfs D V u (j+1)).card+2 := by
  classical
  let A := Yc D V (bfs D V u) j
  let B := bfs D V u (j+1)
  let K := B.card+2-(r+1)
  have av : A ⊆ V := (show A ⊆ bfs D V u j from sdiff_subset).trans (bfs_sub hu j)
  have ne : A.Nonempty := back.mono inter_subset_right
  have quota (z : ℕ) (za : z ∈ A) : r ≤ (outN D A z).card+B.card := by
    have inc : outN D V z ⊆ outN D A z ∪ B := by
      intro y yo
      rcases mem_union.mp (Yc_closed za yo) with ya | yb
      · exact mem_union_left _ (mem_outN.mpr ⟨ya,(mem_outN.mp yo).2⟩)
      exact mem_union_right _ yb
    exact (deg z (av za)).trans ((card_le_card inc).trans (card_union_le _ _))
  change B.card ≤ r+X at width
  change A.card+B.card ≤ 2*r+X at pair
  have ch2 : CHdegAt q 2 := ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega)
  have ch3 : CHdegAt q 3 := ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega)
  have small : A.card ≤ q*2 := by
    by_contra! large
    have enough : ∀ z ∈ A, 3 ≤ (outN D A z).card := fun z za => by have := quota z za; omega
    have lim := ch3 D A ne enough (free.mono_set av)
    omega
  have base : r ≤ B.card+1 := by
    by_contra! narrow
    have high := ch2 D A ne (fun z za => by have := quota z za; omega) (free.mono_set av)
    omega
  have hpos := card_pos.mpr back
  change 0 < (outN D V v ∩ A).card at hpos
  have price := ExtL1AncestorPrice.adjacent_price free hu deg ch2 small (by omega) vm back
  have cap := two_units (K := K) (T := q-1) (M := (ancestors D B v).card)
    (H := (outN D V v ∩ A).card) (A := A.card)
    (by dsimp [K]; omega) price (by dsimp [K]; omega)
  change (ancestors D B v).card+r ≤ B.card+2
  dsimp [K] at cap
  omega

/-- Terminal cumulative excess and two prior floors suffice; the history
before them can contain arbitrary gains, dips and previous all-tail shells. -/
theorem adjacent_cone_of_terminal {D : CH.Digraph} {V : Finset ℕ} {u q r X t v : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (rq : r ≤ q) (room : 2*X+5 ≤ q)
    (early : t*r ≤ (puncture D V u t).card) (before : (t+1)*r ≤ (puncture D V u (t+1)).card)
    (terminal : (puncture D V u (t+2)).card ≤ (t+2)*r+X)
    (vm : v ∈ bfs D V u (t+2)) (back : (outN D V v ∩ Yc D V (bfs D V u) (t+1)).Nonempty) :
    (ancestors D (bfs D V u (t+2)) v).card+r ≤ (bfs D V u (t+2)).card+2 := by
  have plus (j : ℕ) : (puncture D V u (j+1)).card = (puncture D V u j).card+(bfs D V u (j+1)).card := by
    rw [puncture_card,puncture_card,sum_Icc_succ_top (by omega)]
  have first := plus t
  have second := plus (t+1)
  rw [Nat.add_mul] at before terminal
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.one_mul] at first second before terminal
  apply adjacent_cone (j := t+1) free hu deg rq room ?_ ?_ vm back
  · change (bfs D V u (t+2)).card ≤ r+X
    omega
  have core := card_le_card (show Yc D V (bfs D V u) (t+1) ⊆ bfs D V u (t+1) from sdiff_subset)
  change (Yc D V (bfs D V u) (t+1)).card+(bfs D V u (t+2)).card ≤ 2*r+X
  omega

#print axioms adjacent_cone
#print axioms adjacent_cone_of_terminal
end LeanCH.BR.ExtL1TerminalAncestors
