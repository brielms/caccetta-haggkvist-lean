import checkpoints.laws_external_20261130.results.ext_p1_source_charge
import checkpoints.laws_external_20261130.results.ext_tail_escape

namespace LeanCH.BR.ExtTailMass
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar ClaudeLawS6 ExtTailEscape

/-- The number of vertices spent descending through earlier return closures
is bounded by the total excess above their r-vertex clean cores. -/
theorem priorTails_le {D : CH.Digraph} {V : Finset ℕ} {u r k X : ℕ}
    (cores : ∀ i, 1 ≤ i → i < k → r ≤ (Yc D V (bfs D V u) i).card)
    (mass : suffixExcess (bfs D V u) r 0 k ≤ (X : ℤ)) : (priorTails D V u k).card ≤ X := by
  classical
  let L := bfs D V u
  let T := Tl D V L
  have unionBound : (priorTails D V u k).card ≤∑ i ∈ Icc 1 (k-1),(T i).card := card_biUnion_le
  have charge : (∑ i ∈ Icc 1 (k-1),((T i).card:ℤ)) ≤ suffixExcess L r 0 k := by
    unfold suffixExcess
    apply sum_le_sum
    intro i hi
    obtain ⟨i1,ik⟩ := mem_Icc.mp hi
    have c := cores i i1 (by omega)
    have eq := card_sdiff_add_card_eq_card (Tl_sub (D:=D) (V:=V) (L:=L) (ℓ:=i))
    change (Yc D V (bfs D V u) i).card+(T i).card=(L i).card at eq
    omega
  have ub : ((priorTails D V u k).card:ℤ) ≤∑ i ∈ Icc 1 (k-1),((T i).card:ℤ) := by
    exact_mod_cast unionBound
  exact_mod_cast ub.trans (charge.trans mass)

/-- The flat-top induction step for any number and placement of earlier
wide shells. The previous induction hypothesis supplies r clean vertices
per shell and the total excess X pays for every earlier return. -/
theorem flat_top_of_source_mass {D : CH.Digraph} {V : Finset ℕ} {u q r k X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k2 : 2 ≤ k) (time : k + 1 ≤ q) (top : (bfs D V u k).card ≤ r)
    (cores : ∀ i, 1 ≤ i → i < k → r ≤ (Yc D V (bfs D V u) i).card)
    (mass : suffixExcess (bfs D V u) r 0 k ≤ (X : ℤ))
    (slack : r + X < q) (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (clock : k - 1 + C+2*X ≤ q) : Tl D V (bfs D V u) k=∅ := by
  classical
  let L := bfs D V u
  let Y := Yc D V L
  have nonneg (i : ℕ) (hi : i ∈ Icc 1 (k-1)) : (0:ℤ) ≤ (L i).card-r := by
    obtain ⟨i1,ik⟩ := mem_Icc.mp hi
    have size := (cores i i1 (by omega)).trans (card_le_card (show Y i ⊆ L i from sdiff_subset))
    omega
  have width (i : ℕ) (i1 : 1 ≤ i) (ik : i < k) : (Y i).card ≤ r+X := by
    have bound : ((L i).card:ℤ)-r ≤ suffixExcess L r 0 k :=
      single_le_sum nonneg (mem_Icc.mpr ⟨i1,by omega⟩)
    have lb := bound.trans mass
    have sub := card_le_card (show Y i ⊆ L i from sdiff_subset)
    omega
  have interval (i : ℕ) : Icc (i+1) (k-1) ⊆ Icc 1 (k-1) :=
    fun j hj => mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,(mem_Icc.mp hj).2⟩
  have low (i : ℕ) : 0 ≤ suffixExcess L r i k :=
    sum_nonneg (fun j hj => nonneg j (interval i hj))
  have tails := priorTails_le cores mass
  apply flat_top_no_tail (g:=C+X) free hu degree (by omega) time top
  · exact (width (k-1) (by omega) (by omega)).trans_lt slack
  · intro m m1 mk
    exact (width m m1 mk).trans slack.le
  · intro m m2 mk
    have a := low m
    have b := cores m (by omega) mk
    change ((C+X:ℕ):ℤ)-suffixExcess L r m k ≤ ((Y m).card:ℤ)
    change r ≤ (Y m).card at b
    omega
  · intro j j1 jk
    have lower (i : ℕ) (i1 : 1 ≤ i) (ik : i < k) : r ≤ (L i).card :=
      (cores i i1 ik).trans (card_le_card (show Y i ⊆ L i from sdiff_subset))
    exact ExtP1SourceCharge.start_triangle (L := L) (r := r) (k := k) lower mass tri j1 (by omega)
      (card_le_card (show Y j ⊆ L j from sdiff_subset))
  · omega

theorem flat_top_of_mass {D : CH.Digraph} {V : Finset ℕ} {u q r k X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k2 : 2 ≤ k) (time : k + 1 ≤ q) (top : (bfs D V u k).card ≤ r)
    (cores : ∀ i, 1 ≤ i → i < k → r ≤ (Yc D V (bfs D V u) i).card)
    (mass : suffixExcess (bfs D V u) r 0 k ≤ (X : ℤ))
    (slack : r + X < q) (tri : 2 * (r + X) ≤ C * (C + 1)) (fit : C + X ≤ r)
    (clock : k - 1 + C+2*X ≤ q) : Tl D V (bfs D V u) k=∅ := by
  exact flat_top_of_source_mass free hu degree k2 time top cores mass slack (by omega) fit clock

#print axioms flat_top_of_source_mass
#print axioms priorTails_le
#print axioms flat_top_of_mass
end LeanCH.BR.ExtTailMass
