import checkpoints.laws_external_20261130.results.ext_recentered_floor

namespace LeanCH.BR.ExtTwoWideHalf
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

private theorem choose_first {n t : ℕ} (ht : 1 ≤ t) (tn : t < n) :
    n ≤ Nat.choose n t := by
  have h := ClaudeLawS17.choose_ge_self (K := n-t) (by omega) t ht
  rwa [Nat.sub_add_cancel (by omega : t ≤ n)] at h

/-- At radii well inside the two endpoints, each layer pays its whole
surviving width. Only the first binomial coefficient is discarded. -/
private theorem interior {q r m : ℕ} (rq : r ≤ q) (deep : m + 4 ≤ q - q / 2) :
    (m-1)*(r-1) ≤ ∑ j ∈ Icc 1 m, min (if r<q then r else r-1)
      (Nat.choose (q-q/2+2) j) := by
  let n := q-q/2+1
  have term : ∀ j ∈ Icc 2 m, r-1 ≤ min (if r<q then r else r-1)
      (Nat.choose (q-q/2+2) j) := by
    intro j hj
    obtain ⟨j2,jm⟩ := mem_Icc.mp hj
    have jn : j<n := by dsimp [n]; omega
    have a := choose_first (n := n) (t := j-1) (by omega) (by omega)
    have b := choose_first (n := n) (t := j) (by omega) jn
    have id := Nat.choose_succ_succ' n (j-1)
    rw [show j-1+1=j by omega] at id
    change _ ≤ min _ (Nat.choose (n+1) j)
    apply le_min
    · split <;> omega
    · have rn : r ≤ n+n := by dsimp [n]; omega
      omega
  calc
    _ = ∑ _j ∈ Icc 2 m, (r-1) := by
      rw [sum_const_nat (fun _ _ => rfl),Nat.card_Icc,show m+1-2=m-1 by omega]
    _ ≤ ∑ j ∈ Icc 2 m, min (if r<q then r else r-1) (Nat.choose (q-q/2+2) j) :=
      sum_le_sum term
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_Icc.mpr
      ⟨by have := (mem_Icc.mp hj).1; omega,(mem_Icc.mp hj).2⟩) (by intros; omega)

/-- A flat prefix followed by two shells of nonnegative excess i and j.
The next shell pays their total excess through the full half-depth.
There is no upper bound on an individual excess and no tail hypothesis. -/
theorem two_wide_half_floor {D : CH.Digraph} {V : Finset ℕ} {u q r m i j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (q90 : 90 ≤ q) (r12 : 12 ≤ r) (rq : r ≤ q) (deep : m + 4 ≤ q - q / 2)
    (flat : ∀ n, 1 ≤ n → n ≤ m + 1 → (bfs D V u n).card = r)
    (last : (bfs D V u (m + 2)).card = r + i) (next : (bfs D V u (m + 3)).card = r + j)
    (paid : 1 ≤ i + j) : r ≤ (bfs D V u (m+4)).card+(i+j) := by
  by_cases trivial : r ≤ i+j
  · omega
  have core : (puncture D V u (m+2)).card=(m+2)*r+i := by
    rw [ExtFloorDepth.next_card,last,puncture_card]
    have allflat : (∑ n ∈ Icc 1 (m+1), (bfs D V u n).card)=(m+1)*r := by
      rw [sum_const_nat (fun n hn => flat n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2), Nat.card_Icc]
      simp
    rw [allflat]
    ring
  have lower := interior (m := m) rq deep
  have miss : (m+2)*r ≤ (m-1)*(r-1)+3*r+m := by
    cases m with
    | zero => simp; omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have e := congrArg (fun n : ℕ => m*n) (Nat.sub_add_cancel (by omega : 1 ≤ r))
      change m*(r-1+1)=m*r at e
      nlinarith
  have cost : 3*r+m + (i+12+j+(12+j)*(12-(i+j+1))+(r+j-q)) <
      1+12*(q/2-2) := by
    have lost : r+j-q ≤ j := by omega
    by_cases four : i+j ≤ 4
    · have bound : (12+j)*(12-(i+j+1)) ≤ 16*10 := Nat.mul_le_mul (by omega) (by omega)
      omega
    by_cases ten : i+j ≤ 10
    · have bound : (12+j)*(12-(i+j+1)) ≤ 22*6 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · rw [show 12-(i+j+1)=0 by omega, Nat.mul_zero]
      omega
  apply ExtRecenteredFloor.recentered_next_floor (p := m+1) (k := m+2)
    (d := 12) (h := 12+j) (a := q/2-2) (b := q-q/2+2)
    free hu deg (by omega) rq (by omega) (by omega) flat (by omega)
    (by rw [next]; omega) (by omega) (by rw [next]; omega) (by rw [next]; omega)
    paid (by decide) (by omega) (by omega) (by omega) (by omega)
  rw [core,next,show min (m+1-1) (q-q/2+2)=m by omega]
  omega

#print axioms two_wide_half_floor
end LeanCH.BR.ExtTwoWideHalf
