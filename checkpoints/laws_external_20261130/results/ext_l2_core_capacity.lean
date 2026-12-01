import checkpoints.laws_external_20261130.results.ext_cycle_excursion
import checkpoints.laws_external_20261130.results.ext_marked_puncture

namespace LeanCH.BR.ExtL2CoreCapacity
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

/-- Marking the high rows permits replacing the actual order by the
two-shell order ceiling while preserving the price of the missing rows. -/
private theorem extend_order {a n M r m Q : ℕ} (nM : n ≤ M) (lo : Q ≤ n)
    (rows : r ≤ a+(M-n)) (rM : r-m ≤ M)
    (bill : a*(r-m) ≤ n*(n-Q)) :
    r*(r-m) ≤ M*(M-Q) := by
  calc
    r*(r-m) ≤ (a+(M-n))*(r-m) := Nat.mul_le_mul_right _ rows
    _ = a*(r-m)+(M-n)*(r-m) := Nat.add_mul _ _ _
    _ ≤ M*(n-Q)+M*(M-n) := Nat.add_le_add
      (bill.trans (Nat.mul_le_mul_right _ nM)) (by
        rw [Nat.mul_comm (M-n)]
        exact Nat.mul_le_mul_right _ rM)
    _ = M*(M-Q) := by rw [← Nat.mul_add]; congr 1; omega

/-- A current-shell vertex has fewer than m heads in the union of its
shell and the preceding clean core, for every certified growth degree m. -/
theorem core_row {D : CH.Digraph} {V : Finset ℕ} {u q r j X m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (q1 : 1 ≤ q) (mr : m ≤ r) (growth : Ball q m) (ch : ExtRowInduction.CHdegAt q m)
    (alive : (bfs D V u (j+1)).Nonempty)
    (width : (bfs D V u (j+1)).card ≤ r+X)
    (pair : (Yc D V (bfs D V u) j).card+(bfs D V u (j+1)).card ≤ 2*r+X)
    (margin : (2*r+X)*(2*r+X-(q*m+1)) < r*(r-m)) :
    ∃ x ∈ bfs D V u (j+1),
      (outN D (Yc D V (bfs D V u) j ∪ bfs D V u (j+1)) x).card < m := by
  classical
  let A := Yc D V (bfs D V u) j
  let B := bfs D V u (j+1)
  let U := A ∪ B
  have av : A ⊆ V := (show A ⊆ bfs D V u j from sdiff_subset).trans (bfs_sub hu j)
  have uv : U ⊆ V := union_subset av (bfs_sub hu (j+1))
  have high (x : ℕ) (xa : x ∈ A) : r ≤ (outN D U x).card := by
    apply (deg x (av xa)).trans (card_le_card ?_)
    intro y yo
    exact mem_outN.mpr ⟨Yc_closed xa yo,(mem_outN.mp yo).2⟩
  by_contra! fail
  have low (x : ℕ) (xu : x ∈ U) : m ≤ (outN D U x).card := by
    rcases mem_union.mp xu with xa | xb
    · exact mr.trans (high x xa)
    exact fail x xb
  have ne : U.Nonempty := alive.mono (show B ⊆ U from subset_union_right)
  have bound := ch D U ne low (free.mono_set uv)
  have size := card_union_le A B
  change U.card ≤ A.card+B.card at size
  change A.card+B.card ≤ 2*r+X at pair
  change B.card ≤ r+X at width
  have qm : m*(q-1)+m=q*m := by
    have e : q-1+1=q := by omega
    calc
      _ = m*(q-1+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by rw [e,Nat.mul_comm]
  have cap := ExtMarkedPuncture.marked_capacity (c := U.card-(q*m+1))
    q1 growth (free.mono_set uv) low (show A ⊆ U from subset_union_left) high (by omega)
  exact margin.not_ge (extend_order (size.trans pair) (by omega) (by omega) (by omega) cap)

/-- In the terminal-excess-22 strip, a dipping row must spend at least
d−1 of its heads outside the previous clean core, current and next shells. -/
theorem deep_heads_22 {D : CH.Digraph} {V : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 53 ≤ r) (rq : r ≤ q) (alive : (bfs D V u (j+1)).Nonempty)
    (width : (bfs D V u (j+1)).card ≤ r+22)
    (pair : (Yc D V (bfs D V u) j).card+(bfs D V u (j+1)).card ≤ 2*r+22) :
    ∃ x ∈ bfs D V u (j+1), r ≤ 1+(bfs D V u (j+2)).card+
      (outN D V x \ ((Yc D V (bfs D V u) j ∪ bfs D V u (j+1)) ∪ bfs D V u (j+2))).card := by
  classical
  have growth : Ball q 2 := by
    intro G W hf out v hv
    exact ball_growth q (by omega) G W hf (fun w hw => (out w hw).ge) v hv (q-1) (by omega)
  have cap : (2*r+22)*(2*r+22-(q*2+1)) ≤ (2*r+22)*21 := Nat.mul_le_mul_left _ (by omega)
  have start : r*51 ≤ r*(r-2) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨x,xb,small⟩ := core_row free hu deg (by omega) (by omega : 2 ≤ r) growth
    (ExtRowInduction.base_two (by omega)) alive width pair (by omega)
  let U := Yc D V (bfs D V u) j ∪ bfs D V u (j+1)
  let T := bfs D V u (j+2)
  let O := outN D V x
  have all_heads : O ⊆ (outN D U x ∪ T) ∪ (O \ (U ∪ T)) := by
    intro y yo
    by_cases yu : y ∈ U
    · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨yu,(mem_outN.mp yo).2⟩))
    by_cases yt : y ∈ T
    · exact mem_union_left _ (mem_union_right _ yt)
    exact mem_union_right _ (mem_sdiff.mpr ⟨yo,by simpa using And.intro yu yt⟩)
  have n := (card_le_card all_heads).trans (card_union_le _ _)
  have p := card_union_le (outN D U x) T
  have minDeg := deg x (bfs_sub hu (j+1) xb)
  change r ≤ O.card at minDeg
  change (outN D U x).card < 2 at small
  exact ⟨x,xb,show r ≤ 1+T.card+(O \ (U ∪ T)).card by omega⟩

/-- The two local width bounds follow from terminal excess and the
two earlier cumulative floors. -/
theorem terminal_deep_heads {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 53 ≤ r) (rq : r ≤ q) (alive : (bfs D V u (k+2)).Nonempty)
    (early : k*r ≤ (ExtMarkedPuncture.puncture D V u k).card)
    (before : (k+1)*r ≤ (ExtMarkedPuncture.puncture D V u (k+1)).card)
    (terminal : (ExtMarkedPuncture.puncture D V u (k+2)).card ≤ (k+2)*r+22) :
    ∃ x ∈ bfs D V u (k+2), r ≤ 1+(bfs D V u (k+3)).card+
      (outN D V x \ ((Yc D V (bfs D V u) (k+1) ∪ bfs D V u (k+2)) ∪ bfs D V u (k+3))).card := by
  have plus (j : ℕ) : (ExtMarkedPuncture.puncture D V u (j+1)).card =
      (ExtMarkedPuncture.puncture D V u j).card+(bfs D V u (j+1)).card := by
    rw [ExtMarkedPuncture.puncture_card,ExtMarkedPuncture.puncture_card,sum_Icc_succ_top (by omega)]
  have first := plus k
  have second := plus (k+1)
  rw [Nat.add_mul] at before terminal
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.one_mul] at first second before terminal
  have sub := card_le_card (show Yc D V (bfs D V u) (k+1) ⊆ bfs D V u (k+1) from sdiff_subset)
  apply deep_heads_22 (j := k+1) free hu deg hr rq alive
  · change (bfs D V u (k+2)).card ≤ r+22
    omega
  change (Yc D V (bfs D V u) (k+1)).card+(bfs D V u (k+2)).card ≤ 2*r+22
  omega

#print axioms terminal_deep_heads
#print axioms core_row
#print axioms deep_heads_22
end LeanCH.BR.ExtL2CoreCapacity


