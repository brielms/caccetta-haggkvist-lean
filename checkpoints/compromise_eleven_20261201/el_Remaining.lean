import checkpoints.compromise_eleven_20261201.el_NineReturns
import checkpoints.compromise_eleven_20261201.el_NineNoReturn
import checkpoints.compromise_eleven_20261201.el_SharpTransport

open Finset CH.CompromiseSeven

namespace CH.CompromiseEleven

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- A failing regular graph with a Seymour witness has a root below the sharp payment. -/
theorem exists_underpaid (d : ℕ) (two : 2 ≤ d) (noDigon : ∀ u v, adj u v → ¬ adj v u)
    (regular : ∀ v, (outN adj v).card = d)
    (bad : ∀ v, (second adj v).card + (inN adj v).card ≤ 2*d-1)
    (seymour : ∃ v, d ≤ (second adj v).card) :
    ∃ y, d < (inN adj y).card ∧
      (∑ a ∈ outN adj y, (d - (inN adj a).card)) < (d-1) * ((inN adj y).card-d) := by
  by_contra! every
  have balanced := transport_sharp adj d two noDigon regular (fun v _ => bad v) every
  obtain ⟨v, hv⟩ := seymour
  have h := bad v
  rw [balanced v] at h
  omega

omit [Fintype V] [DecidableEq V] in
/-- Each positive integer payment covers at least one row. -/
theorem count_zero_payments (A : Finset V) (D : V → ℕ) :
    A.card ≤ (∑ a ∈ A, D a) + (A.filter (fun a => D a = 0)).card := by
  classical
  have h := sum_le_sum (s := A) (fun a _ =>
    (show 1 ≤ D a + (if D a = 0 then 1 else 0) by split_ifs <;> omega))
  simpa [sum_add_distrib, ← sum_filter] using h

/-- The exact residual frame selected by a failure of the degree-eleven compromise. -/
structure UnpaidNine (adj : V → V → Prop) [DecidableRel adj] (y : V) : Prop where
  indegree : (inN adj y).card = 12
  columns : (second adj y).card = 9
  charge : (∑ a ∈ outN adj y, (11 - (inN adj a).card)) ≤ 9
  returns : ((second adj y).filter (fun c => 0 < uu adj y c)).card ≤ 4
  twoRows : 2 ≤ ((outN adj y).filter (fun a => 11 - (inN adj a).card = 0)).card
  seesReturn : ∀ a ∈ outN adj y, 11 ≤ (inN adj a).card →
    ∃ c ∈ outN adj a ∩ second adj y, 0 < uu adj y c

theorem failure_has_unpaid_nine (H : Amb11 adj) (seymour : ∃ v, 11 ≤ (second adj v).card) :
    ∃ y, UnpaidNine adj y := by
  obtain ⟨y, rich, under⟩ := exists_underpaid 11 (by decide) H.noDigon H.regular H.bad seymour
  have z := H.second_ge_eight y
  have inc := H.in_le_thirteen y
  have tight := H.bad y
  by_cases eight : (second adj y).card = 8
  · have h := frame_eight_charge H y eight
    omega
  have h9 : (second adj y).card = 9 := by omega
  have hy : (inN adj y).card = 12 := by omega
  have cap : ∑ a ∈ outN adj y, (11 - (inN adj a).card) ≤ 9 := by omega
  refine ⟨y, hy, h9, cap, nine_at_most_four_returns H y h9 cap, ?_, ?_⟩
  · have count := count_zero_payments (outN adj y) (fun a => 11 - (inN adj a).card)
    rw [H.regular] at count
    omega
  · intro a ha high
    by_contra! no
    have impossible := frame_nine_of_unreturned_row H.loopless H.noDigon H.noTri H.small H.regular
      H.bad y h9 a ha high (fun c hc => Nat.eq_zero_of_le_zero (no c hc))
    omega

end CH.CompromiseEleven

/-- info: 'CH.CompromiseEleven.failure_has_unpaid_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEleven.failure_has_unpaid_nine
