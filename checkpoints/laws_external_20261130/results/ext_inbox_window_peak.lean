import checkpoints.laws_external_20261130.results.ext_l1_four_registered
import checkpoints.laws_external_20261130.results.ext_p1_peak_floor

namespace LeanCH.BR.ExtInboxWindowPeak
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtL1FourRegistered

/-- A weak-slack window of at most four excess units pays at the actual degree
threshold for its height. The ordinary price is available for larger budgets. -/
def Prices (q r T : ℕ) : Prop :=
  r+2*T ≤ q+1 ∨ T ≤ 2 ∨ (5 ≤ r ∧ T ≤ 3) ∨ (11 ≤ r ∧ T ≤ 4)

private theorem runs {L : ℕ → Finset ℕ} {q r K T : ℕ}
    (mass : (∑ i ∈ Icc 1 (K - 1), ((L i).card - r)) ≤ T)
    (slack : r + T + 1 ≤ q) (prices : Prices q r T) : RunsPay4 L q r K := by
  classical
  intro B P b1 bp pk flat wide
  let e := fun i => (L i).card-r
  have total := (sum_le_sum_of_subset_of_nonneg (f := e)
    (Icc_subset_Icc b1 (show P ≤ K-1 by omega)) (fun _ _ _ => Nat.zero_le _)).trans mass
  have ones : ∀ i ∈ Icc (B+1) P, 1 ≤ e i := by
    intro i im
    obtain ⟨lo,hi⟩ := mem_Icc.mp im
    have v := wide i (by omega) hi
    dsimp [e]
    omega
  have len : P-B ≤ ∑ i ∈ Icc B P,e i := by
    have more := sum_le_sum_of_subset_of_nonneg (f := e)
      (Icc_subset_Icc (show B ≤ B+1 by omega) (show P ≤ P from le_rfl)) (fun _ _ _ => Nat.zero_le _)
    simpa using (sum_le_sum ones).trans more
  change ((r+(∑ i ∈ Icc B P,e i)+max 1 (P-B-1) ≤ q) ∨
    5 ≤ r ∧ P=B+3 ∧ r+(∑ i ∈ Icc B P,e i)+1 ≤ q) ∨
    11 ≤ r ∧ P=B+4 ∧ r+(∑ i ∈ Icc B P,e i)+1 ≤ q
  rcases prices with h | h | ⟨_,h⟩ | ⟨_,h⟩ <;> omega

/-- Upper bounds on the running signed excess suffice. At the first dip all
previous positive variations add up to exactly the preceding signed excess. -/
theorem no_dip {D : CH.Digraph} {V : Finset ℕ} {u q r K T C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (r3 : 3 ≤ r) (first : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (peak : ∀ j < K, (puncture D V u j).card ≤ r * j + T)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r) (slack : r + T + 1 ≤ q)
    (prices : Prices q r T) (clock : K - 2 + C+2*T ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro i1 ik
    let S := Icc 1 (i-1)
    let w := fun j => (bfs D V u j).card
    have paid (j : ℕ) (jm : j ∈ S) : (w j-r)+r=w j := by
      obtain ⟨j1,ji⟩ := mem_Icc.mp jm
      exact Nat.sub_add_cancel (ih j (by omega) j1 (by omega))
    have total : (∑ j ∈ S, (w j-r))+r*(i-1)=(puncture D V u (i-1)).card := by
      have steps := sum_congr rfl paid
      rw [sum_add_distrib] at steps
      simpa [puncture_card,S,w,Nat.mul_comm] using steps
    have last := peak (i-1) (by omega)
    have mass : (∑ j ∈ Icc 1 (i-1), ((bfs D V u j).card-r)) ≤ T := by
      change (∑ j ∈ S,(w j-r)) ≤ T
      omega
    exact no_dip_of_four_prices free hu deg r3 first (by omega) mass tri fit slack
      (runs mass slack prices) (by omega) i i1 le_rfl

/-- info: 'LeanCH.BR.ExtInboxWindowPeak.no_dip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_dip
end LeanCH.BR.ExtInboxWindowPeak
