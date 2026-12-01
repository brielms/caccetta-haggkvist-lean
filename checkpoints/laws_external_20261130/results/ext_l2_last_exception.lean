import checkpoints.laws_external_20261130.results.ext_l2_zero_restart
import checkpoints.laws_external_20261130.results.ext_l2_paid_words

namespace LeanCH.BR.ExtL2LastException
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

/-- It is enough to inspect earlier dips ending at or below the present
excess. A proper dip cannot reduce the two-shell excess. -/
theorem low_endpoints_suffice {r k : ℕ} {E w : ℕ → ℕ} {P : ℕ → Prop}
    (first : r ≤ w 1) (acc : ∀ i<k, E i+w (i+1)=E (i+1)+r)
    (pays : ∀ i, 1 ≤ i → i+1 ≤ k → w (i+1)<r → P i → 2*r ≤ w i+w (i+1))
    (low : ∀ i, 1 ≤ i → i+1 ≤ k → E (i+1) ≤ E k → w (i+1)<r → P i) :
    ∀ i, 1 ≤ i → i+1 ≤ k → w (i+1)<r → P i := by
  have go (n : ℕ) : n ≤ k → E n ≤ E k → ∀ i, 1 ≤ i → i+1 ≤ n → w (i+1)<r → P i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro nk en i ip inside small
      cases n with
      | zero => omega
      | succ j =>
        have ac := acc j (by omega)
        by_cases dip : w (j+1)<r
        · cases j with
          | zero => exact (not_lt_of_ge first dip).elim
          | succ p =>
            have good := low (p+1) (by omega) nk en dip
            have paid := pays (p+1) (by omega) nk dip good
            have a := acc p (by omega)
            by_cases eq : i=p+1
            · exact eq ▸ good
            have ne : i≠p := by
              intro eq
              subst i
              omega
            exact ih p (by omega) (by omega) (by omega) i ip (by omega) small
        · by_cases eq : i=j
          · subst i; exact (dip small).elim
          exact ih j (by omega) (by omega) (by omega) i ip (by omega) small
  exact go k le_rfl le_rfl

theorem proper_history_of_low {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (first : r ≤ (bfs D V u 1).card) (E : ℕ → ℕ)
    (acc : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r)
    (prior : ∀ i, 1 ≤ i → i+1 ≤ k → E (i+1) ≤ E k → (bfs D V u (i+1)).card < r →
      (Tl D V (bfs D V u) i).card < (bfs D V u i).card) :
    ∀ i, 1 ≤ i → i+1 ≤ k → (bfs D V u (i+1)).card < r →
      (Tl D V (bfs D V u) i).card < (bfs D V u i).card := by
  refine low_endpoints_suffice (w := fun j => (bfs D V u j).card) (P := fun j => (Tl D V (bfs D V u) j).card < (bfs D V u j).card) first acc ?_ prior
  intro i ip ik dip proper
  have h := ExtCycleExcursion.proper_core_pays free hu deg rq dip proper
  omega

/-- A failed zero-excess successor forces an earlier all-tail dip that
itself ended at exactly zero. Earlier positive endings may be unrestricted. -/
theorem zero_endpoint_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (cell : (q=r ∧ 10 ≤ r ∧ k ≤ (r+1)/2) ∨ (r<q ∧ 3 ≤ r ∧ k+2 ≤ r))
    (one : 1 ≤ k) (first : (bfs D V u 1).card=r) (E : ℕ → ℕ)
    (acc : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r) (endE : E k=0)
    (prior : ∀ i, 1 ≤ i → i+1 ≤ k → E (i+1)=0 → (bfs D V u (i+1)).card < r →
      (Tl D V (bfs D V u) i).card < (bfs D V u i).card) :
    r ≤ (bfs D V u (k+1)).card := by
  have rq : r ≤ q := by rcases cell with ⟨h,_,_⟩ | ⟨h,_,_⟩ <;> omega
  have allProper := proper_history_of_low free hu deg rq first.ge E acc
    (fun i ip ik le => prior i ip ik (by omega))
  rcases cell with ⟨rfl,r10,half⟩ | ⟨slack,r3,room⟩
  · exact ExtL2ZeroRestart.first_all_tail_zero_floor free hu deg r10 one half first E acc endE allProper
  · exact ExtL2PaidWords.positive_slack_zero E free hu deg r3 slack one room first.ge acc allProper endE

#print axioms proper_history_of_low
/-- info: 'LeanCH.BR.ExtL2LastException.zero_endpoint_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_endpoint_floor
end LeanCH.BR.ExtL2LastException
