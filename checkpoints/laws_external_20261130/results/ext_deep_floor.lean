import checkpoints.laws_external_20261130.results.ext_floor_depth
import checkpoints.laws_external_20261130.results.ext_small_region

namespace LeanCH.BR.ExtDeepFloor
open Finset BRq2 BRq3 ExtFloorDepth ExtRetainedSegment ExtRowInduction
open ExtTightDipAndWindow (bfs)

def Certified (q r d : ℕ) : Prop := 2 ≤ d ∧ d ≤ r ∧ 2*d-5 ≤ q ∧ 2*r-1 ≤ d*d

/-- K is the largest useful midpoint depth supplied by the chosen degree, with
the already proved base and high-cutoff regions included. -/
def K (q r : ℕ) :=
  let d := min r ((q+1)/2)
  if r ≤ 3 ∨ q ≤ 6 ∨ 2*r-2 ≤ q then q-q/2
  else if 2 ≤ d ∧ d ≤ r ∧ 2*d-5 ≤ q ∧ 2*r-1 ≤ d*d then min (q-q/2) (depth q r d) else 0

def DeepFloor (q r : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (V : Finset ℕ) (u j : ℕ), QFree D V q →
    (∀ v ∈ V, (outN D V v).card=r) → u ∈ V → q ≤ 2*r-6 → K q r < j → j ≤ q-q/2 →
    r*j ≤ ∑ i ∈ Icc 1 j, (bfs D V u i).card

theorem first_floor {q r : ℕ} (hq : 1 ≤ q) {D : CH.Digraph} {V : Finset ℕ} {u j : ℕ}
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = r) (hu : u ∈ V) (low : j ≤ 1) :
    r*j ≤ ∑ i ∈ Icc 1 j, (bfs D V u i).card := by
  rcases (by omega : j=0 ∨ j=1) with rfl | rfl
  · simp
  · have w1 : (bfs D V u 1).card=r := by
      rw [ExtTightDipAndWindow.bfs_pos one_ne_zero]
      exact ShapeClimbRoot.layer_one_card free hq hu (reg u hu)
    simpa using w1.ge

/-- Both the clean and the window cases have the cumulative floor up to K.
The statement needs no assumption about the current excess or earlier floors. -/
theorem floor_through_K {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (rq : r ≤ q)
    {D : CH.Digraph} {V : Finset ℕ} {u j : ℕ} (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = r) (hu : u ∈ V) (range : j ≤ K q r) :
    r*j ≤ ∑ i ∈ Icc 1 j, (bfs D V u i).card := by
  by_cases j1 : j ≤ 1
  · exact first_floor (by omega) free reg hu j1
  unfold K at range
  dsimp only at range
  split at range
  next known =>
    rcases known with low | low | high
    · exact ExtSmallRegion.mid_floor hr rq (Or.inl low) free reg hu (by omega) range
    · exact ExtSmallRegion.mid_floor hr rq (Or.inr low) free reg hu (by omega) range
    · by_cases low : r ≤ 3
      · exact ExtSmallRegion.mid_floor hr rq (Or.inl low) free reg hu (by omega) range
      have f := BRsGen.half_ball_in_window (by omega : 3 ≤ r) high free
        (fun v hv => (reg v hv).ge) hu j (by omega) (by omega)
      rw [ExtTightDipAndWindow.ball_card_bfs hu] at f
      omega
  next unknown =>
    split at range
    next cert =>
      obtain ⟨d2,dr,hwin,sq⟩ := cert
      exact floor_to_depth free hu (fun v hv => (reg v hv).ge) d2 dr rq hwin sq (le_min_iff.mp range).2
    next => omega

theorem order_from_floors {q r : ℕ}
    (floors : ∀ (D : CH.Digraph) (V : Finset ℕ) (u j : ℕ), QFree D V q →
      (∀ v ∈ V, (outN D V v).card = r) → u ∈ V → j ≤ q - q/2 →
      r * j ≤ ∑ i ∈ Icc 1 j, (bfs D V u i).card) : CHdegAt q r := by
  intro D V ne deg free
  apply ExtTightDipAndWindow.order_of_avgMidSumReg _ free ne deg
  intro E W fe reg
  have pt : ∀ u ∈ W, r*q ≤ ∑ i ∈ Icc 1 (q/2), (bfs E W u i).card +
      ∑ i ∈ Icc 1 (q-q/2), (bfs E W u i).card := by
    intro u hu
    have := floors E W u (q/2) fe reg hu (by omega)
    have := floors E W u (q-q/2) fe reg hu le_rfl
    have eq : r*(q/2)+r*(q-q/2)=r*q := by rw [← Nat.mul_add]; congr 1; omega
    omega
  calc
    _ = ∑ _u ∈ W, r*q := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ _ := sum_le_sum pt

theorem ch_of_deep {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (rq : r ≤ q) (deep : DeepFloor q r) :
    CHdegAt q r := by
  by_cases base : 2*r-5 ≤ q
  · by_cases one : r=1
    · subst r; exact base_one
    exact ExtCapstoneDegree.capstone_degree (by omega) rq base
  apply order_from_floors
  intro D V u j free reg hu depth
  by_cases paid : j ≤ K q r
  · exact floor_through_K hq hr rq free reg hu paid
  · exact deep D V u j free reg hu (by omega) (by omega) depth

theorem ch_on_row_from_deep {q : ℕ} (hq : 2 ≤ q)
    (deep : ∀ r, 3 ≤ r → r ≤ q → DeepFloor q r) : ∀ r, 1 ≤ r → r ≤ q → CHdegAt q r := by
  intro r hr rq
  by_cases low : r ≤ 2
  · rcases (by omega : r=1 ∨ r=2) with rfl | rfl
    · exact base_one
    · exact base_two (by omega)
  exact ch_of_deep hq hr rq (deep r (by omega) rq)

theorem ch_at_full_depth {q r d : ℕ} (rq : r ≤ q) (cert : Certified q r d)
    (full : q - q / 2 ≤ depth q r d) : CHdegAt q r := by
  apply order_from_floors
  intro D V u j free reg hu bound
  exact floor_to_depth free hu (fun v hv => (reg v hv).ge) cert.1 cert.2.1 rq
    cert.2.2.1 cert.2.2.2 (bound.trans full)

/-- The all-excess result reaches two additional high-cutoff diagonals. -/
theorem ch_two_more {q r : ℕ} (hr : 5 ≤ r) (hq : 2 * r - 4 ≤ q) : CHdegAt q r := by
  by_cases known : 2*r-2 ≤ q
  · exact shen_degree (by omega) known
  obtain ⟨a,ra⟩ : ∃ a, r=a+5 := ⟨r-5,by omega⟩
  subst r
  let d := a+3
  have sq : 2*(a+5)-1 ≤ d*d := by
    rw [show 2*(a+5)-1=2*a+9 by omega]
    dsimp [d]
    nlinarith [Nat.zero_le (a*a)]
  have dc : Certified q (a+5) d := ⟨by dsimp [d]; omega,by dsimp [d]; omega,
    by dsimp [d]; omega,sq⟩
  apply ch_at_full_depth (by omega) dc
  apply le_min (by omega)
  have prod : (q-q/2-2)*(a+5) ≤ d*(q-d) := by
    have cut : q=2*a+6 ∨ q=2*a+7 := by omega
    rcases cut with rfl | rfl
    · have left : 2*a+6-(2*a+6)/2-2 = a+1 := by omega
      have right : 2*a+6-d=a+3 := by dsimp [d]; omega
      rw [left,right]; dsimp [d]; nlinarith
    · have left : 2*a+7-(2*a+7)/2-2 = a+2 := by omega
      have right : 2*a+7-d=a+4 := by dsimp [d]; omega
      rw [left,right]; dsimp [d]; nlinarith
  have := (Nat.le_div_iff_mul_le (by omega : 0<a+5)).mpr prod
  omega

#print axioms floor_through_K
#print axioms ch_on_row_from_deep
#print axioms ch_at_full_depth
#print axioms ch_two_more
end LeanCH.BR.ExtDeepFloor
