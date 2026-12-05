import checkpoints.laws_external_20261130.results.ext_paired_cumulative

namespace LeanCH.BR.ExtExcessArea
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

noncomputable def excess (D : CH.Digraph) (V : Finset ℕ) (u r i : ℕ) :=
  (puncture D V u i).card-i*r

/-- Cumulative area counts new positive steps and all units carried over
from the preceding shell. Only prior cumulative floors are assumed. -/
theorem area_identity {D : CH.Digraph} {V : Finset ℕ} {u r s : ℕ}
    (floor : ∀ i, i < s → i * r ≤ (puncture D V u i).card) :
    ∑ i ∈ Icc 1 s, excess D V u r i =
      (∑ i ∈ Icc 1 s, ((bfs D V u i).card-r))+
      ∑ i ∈ Icc 1 s, min (excess D V u r (i-1)) (excess D V u r i) := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i im
  obtain ⟨i1,is⟩ := mem_Icc.mp im
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  have prior := floor j (by omega)
  have step := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := j)
  simp only [excess,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
  omega

/-- At a first candidate failure, an upper bound on internal cumulative
area is a valid budget for the paired cumulative floor. -/
theorem floor_of_internal_area {D : CH.Digraph} {V : Finset ℕ} {u q r n k S : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - S) / 2)
    (prior : ∀ i, i < k + 1 → i * r ≤ (puncture D V u i).card)
    (low : (∑ i ∈ Icc 1 (k + 1), excess D V u r i) ≤ S) :
    ∀ j, j ≤ k+2 → j*r ≤ (puncture D V u j).card := by
  have split := area_identity prior
  apply ExtPairedCumulative.cumulative_floor free hu degree n2 period rq depth
  omega

#print axioms area_identity
#print axioms floor_of_internal_area

/-- The pair margin at index k omits cumulative excess at k and k+1.
Their last two positive changes cost at most the larger endpoint. -/
theorem positive_le_pair_area {D : CH.Digraph} {V : Finset ℕ} {u r k : ℕ}
    (k1 : 1 ≤ k) (prior : ∀ i, i < k + 1 → i * r ≤ (puncture D V u i).card) :
    (∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r)) ≤
      (∑ i ∈ range k, excess D V u r i) + max (excess D V u r k) (excess D V u r (k+1)) := by
  obtain ⟨m,rfl⟩ : ∃ m, k=m+1 := ⟨k-1,by omega⟩
  have before := area_identity (s := m) (fun i hi => prior i (by omega))
  have cap : (∑ i ∈ Icc 1 m, ((bfs D V u i).card-r)) ≤ ∑ i ∈ range (m+1), excess D V u r i := by
    apply le_trans (b := ∑ i ∈ Icc 1 m, excess D V u r i) (by omega)
    exact sum_le_sum_of_subset (fun i im => mem_range.mpr (by have := (mem_Icc.mp im).2; omega))
  have jump {i : ℕ} (il : i ≤ m+1) : (bfs D V u (i+1)).card-r =
      excess D V u r (i+1)-excess D V u r i := by
    have old := prior i (by omega)
    have step := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := i)
    simp only [excess,Nat.add_mul,Nat.one_mul]
    omega
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1+1),sum_Icc_succ_top (by omega : 1 ≤ m+1),
    jump (i := m) (by omega),jump (i := m+1) le_rfl]
  omega

/-- A direct low-regime supplier in the pair margin's actual indexing. -/
theorem floor_of_pair_area {D : CH.Digraph} {V : Finset ℕ} {u q r n k S : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (k1 : 1 ≤ k)
    (prior : ∀ i, i < k + 1 → i * r ≤ (puncture D V u i).card)
    (low : (∑ i ∈ range k, excess D V u r i) + max (excess D V u r k) (excess D V u r (k + 1)) ≤ S)
    (depth : k ≤ n + ((n + 1) / 2 - S) / 2) : ∀ j, j ≤ k+2 → j*r ≤ (puncture D V u j).card :=
  ExtPairedCumulative.cumulative_floor free hu degree n2 period rq depth ((positive_le_pair_area k1 prior).trans low)

#print axioms positive_le_pair_area
#print axioms floor_of_pair_area

/-- The earlier k=t+2 one-rise obstruction lies in the current paired
range exactly from t=9 on. -/
theorem old_depth_iff (t : ℕ) : t+2 ≤ t+((t+1)/2-1)/2 ↔ 9 ≤ t := by omega

theorem old_one_rise_floor {D : CH.Digraph} {V : Finset ℕ} {u t : ℕ}
    (free : QFree D V (4 * t)) (hu : u ∈ V) (degree : ∀ v ∈ V, 4 * t ≤ (outN D V v).card)
    (t9 : 9 ≤ t) (one : (∑ i ∈ Icc 1 (t + 3), ((bfs D V u i).card - 4 * t)) ≤ 1) :
    (t+4)*(4*t) ≤ (puncture D V u (t+4)).card :=
  ExtPairedCumulative.cumulative_floor (k := t+2) free hu degree (by omega : 2 ≤ t)
    (by omega) le_rfl ((old_depth_iff t).mpr t9) one (t+4) le_rfl

/-- Every row of a shell of order at most q belongs to the backward
tail closure if the successor has fewer than r vertices. -/
theorem full_tail_of_narrow {D : CH.Digraph} {V : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (small : (bfs D V u j).card ≤ q) (short : (bfs D V u (j + 1)).card < r) :
    ClaudeLawS6.Tl D V (bfs D V u) j=bfs D V u j := by
  apply eq_of_subset_of_card_le ClaudeLawS6.Tl_sub
  by_contra! proper
  have lb := ExtLayerTailBounds.core_order_at_shortage free hu degree
    (ExtRowInduction.base_one (q := q)) (by omega) proper
  omega

#print axioms old_depth_iff
#print axioms old_one_rise_floor
#print axioms full_tail_of_narrow
end LeanCH.BR.ExtExcessArea
