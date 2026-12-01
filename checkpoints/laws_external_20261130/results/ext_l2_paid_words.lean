import checkpoints.laws_external_20261130.results.ext_cycle_excursion
import checkpoints.laws_external_20261130.results.ext_diagonal_flat_core

namespace LeanCH.BR.ExtL2PaidWords
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

/-- Total disjoint dip charges through n, in the ordinary BFS indexing. -/
def charge (r s : ℕ) (w tau : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => charge r s w tau n + if w (n+1)<r then s+tau n else 0

/-- At each dip the preceding wide shell pays the slack and all its tails.
The two-shell charges are disjoint even when the signed excess fluctuates. -/
theorem total {r s k : ℕ} {E w tau : ℕ → ℕ}
    (acc : ∀ i<k, E i+w (i+1)=E (i+1)+r) (first : r ≤ w 1)
    (pay : ∀ i, 1 ≤ i → i+1 ≤ k → w (i+1)<r →
      2*r+s+tau i ≤ w i+w (i+1)) :
    E 0+charge r s w tau k ≤ E k := by
  have go (n : ℕ) : n ≤ k → E 0+charge r s w tau n ≤ E n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro nk
      cases n with
      | zero => simp [charge]
      | succ i =>
        have a := acc i (by omega)
        by_cases dip : w (i+1)<r
        · cases i with
          | zero => exact (not_lt_of_ge first dip).elim
          | succ p =>
            have paid := pay (p+1) (by omega) nk dip
            have wide : ¬w (p+1)<r := by omega
            have b := acc p (by omega)
            have old := ih p (by omega) (by omega)
            rw [charge,ite_eq_left dip,charge,ite_eq_right wide]
            omega
        · have old := ih i (by omega) (by omega)
          rw [charge,ite_eq_right dip]
          omega
  exact go k le_rfl

theorem bfs_charge {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ} (E : ℕ → ℕ)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (first : r ≤ (bfs D V u 1).card)
    (acc : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r)
    (prior : ∀ i, 1 ≤ i → i+1 ≤ k → (bfs D V u (i+1)).card < r →
      (Tl D V (bfs D V u) i).card < (bfs D V u i).card) :
    E 0+charge r (q-r) (fun i => (bfs D V u i).card)
      (fun i => (Tl D V (bfs D V u) i).card) k ≤ E k := by
  apply total acc first
  intro i pos ik dip
  have h := ExtCycleExcursion.proper_core_pays free hu deg rq dip (prior i pos ik dip)
  omega

private theorem charge_at {r s k i : ℕ} {w tau : ℕ → ℕ}
    (lt : i<k) (dip : w (i+1)<r) : s+tau i ≤ charge r s w tau k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [charge]
    by_cases eq : i=k
    · subst i; rw [ite_eq_left dip]; omega
    · have old := ih (by omega)
      omega

/-- Below the slack, the first all-tail dip must have a nondecreasing
cumulative history. Each earlier width individually meets the degree. -/
theorem below_slack {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ} (E : ℕ → ℕ)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (first : r ≤ (bfs D V u 1).card)
    (acc : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r)
    (prior : ∀ i, 1 ≤ i → i+1 ≤ k → (bfs D V u (i+1)).card < r →
      (Tl D V (bfs D V u) i).card < (bfs D V u i).card)
    (small : E k < E 0+(q-r)) :
    ∀ i<k, r ≤ (bfs D V u (i+1)).card := by
  have h := bfs_charge E free hu deg rq first acc prior
  intro i ik
  by_contra! dip
  have paid := charge_at (s := q-r) (tau := fun j => (Tl D V (bfs D V u) j).card)
    (w := fun j => (bfs D V u j).card) ik dip
  omega

/-- At positive slack and zero terminal excess the entire pre-dip prefix
is flat, so the ordinary diagonal floor works up to k+2 ≤ r. -/
theorem positive_slack_zero {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ} (E : ℕ → ℕ)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (slack : r<q) (one : 1 ≤ k) (room : k+2 ≤ r)
    (first : r ≤ (bfs D V u 1).card)
    (acc : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r)
    (prior : ∀ i, 1 ≤ i → i+1 ≤ k → (bfs D V u (i+1)).card < r →
      (Tl D V (bfs D V u) i).card < (bfs D V u i).card) (endE : E k=0) :
    r ≤ (bfs D V u (k+1)).card := by
  have up := below_slack E free hu deg slack.le first acc prior (by omega)
  have mono (n : ℕ) : n ≤ k → ∀ i ≤ n, E i ≤ E n := by
    induction n with
    | zero => intro nk i hi; simp [Nat.le_zero.mp hi]
    | succ n ih =>
      intro nk i hi
      by_cases eq : i=n+1
      · simp [eq]
      have old := ih (by omega) i (by omega)
      have a := acc n (by omega)
      have b := up n (by omega)
      omega
  have fr : QFree D V r := fun a l p t => free a l p (by omega)
  apply (ExtDiagonalFlatCore.flat_core_floor fr hu deg r3 one room ?_).2
  intro i ip ik
  have a := acc (i-1) (by omega)
  rw [show i-1+1=i by omega] at a
  have b := mono k le_rfl i ik
  have c := mono k le_rfl (i-1) (by omega)
  omega

#print axioms bfs_charge
#print axioms below_slack
/-- info: 'LeanCH.BR.ExtL2PaidWords.positive_slack_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive_slack_zero
end LeanCH.BR.ExtL2PaidWords
