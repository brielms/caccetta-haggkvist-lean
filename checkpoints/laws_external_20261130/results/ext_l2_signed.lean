import checkpoints.laws_external_20261130.results.ext_cycle_excursion

namespace LeanCH.BR.ExtL2Signed
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

/-- A small signed excess at the end of a proper dip forces deficit one.
Only the induction input at degree three is needed in addition to degree two. -/
theorem proper_unit {D : CH.Digraph} {V : Finset ℕ} {u q r k A E : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (q1 : 1 ≤ q) (three : ExtRowInduction.CHdegAt q 3)
    (signed : A + (bfs D V u k).card + (bfs D V u (k + 1)).card = 2 * r+E)
    (small : r + E + 2 ≤ 2 * q) (dip : (bfs D V u (k + 1)).card < r)
    (proper : (Tl D V (bfs D V u) k).card < (bfs D V u k).card) :
    (bfs D V u (k+1)).card+1=r := by
  by_contra fail
  have two := ExtLayerTailBounds.core_order_at_shortage free hu deg
    (ExtRowInduction.base_two q1) (l := k) (by omega) proper
  by_cases big : (bfs D V u (k+1)).card+3 ≤ r
  · have threeBound := ExtLayerTailBounds.core_order_at_shortage free hu deg three big proper
    omega
  omega

/-- Before the first dip out of an entirely tail-closed shell, the last
signed excess controls the historical peak and the size of every prior dip. -/
theorem first_all_tail_history {D : CH.Digraph} {V : Finset ℕ} {u q r K : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (q1 : 1 ≤ q) (three : ExtRowInduction.CHdegAt q 3)
    (E : ℕ → ℕ) (account : ∀ j, j < K →
      E j + (bfs D V u (j + 1)).card = E (j + 1) + r)
    (root : r ≤ (bfs D V u 1).card)
    (prior : ∀ j, 1 ≤ j → j + 1 ≤ K → (bfs D V u (j + 1)).card < r →
      (Tl D V (bfs D V u) j).card < (bfs D V u j).card)
    (small : r + E K + 2 ≤ 2 * q) :
    ∀ j, j ≤ K → E j ≤ E K+1 ∧
      (1 ≤ j → (bfs D V u j).card < r → (bfs D V u j).card+1=r) := by
  let w := fun j => (bfs D V u j).card
  have step (n : ℕ) : n ≤ K → E n ≤ E K → ∀ j, j ≤ n →
      E j ≤ E K+1 ∧ (1 ≤ j → w j < r → w j+1=r) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro nk en j jn
      cases n with
      | zero =>
        have eq : j=0 := by omega
        subst j
        exact ⟨by omega,by omega⟩
      | succ m =>
        have acc := account m (by omega)
        change E m+w (m+1)=E (m+1)+r at acc
        by_cases high : r ≤ w (m+1)
        · by_cases atEnd : j=m+1
          · subst j
            exact ⟨by omega,by omega⟩
          exact ih m (by omega) (by omega) (by omega) j (by omega)
        have dip : w (m+1)<r := by omega
        cases m with
        | zero =>
          change r ≤ w 1 at root
          exact (not_lt_of_ge root dip).elim
        | succ p =>
          have first := account p (by omega)
          change E p+w (p+1)=E (p+1)+r at first
          have clean := prior (p+1) (by omega) nk dip
          have paid := ExtCycleExcursion.proper_core_pays free hu deg rq dip clean
          change q+r+_ ≤ w (p+1)+w (p+1+1) at paid
          have one := proper_unit (k := p+1) (A := E p) (E := E (p+1+1))
            free hu deg rq q1 three (by change E p+w (p+1)+w (p+1+1)=_; omega)
            (by omega) dip clean
          change w (p+1+1)+1=r at one
          by_cases atEnd : j=p+1+1
          · subst j
            exact ⟨by omega,fun _ _ => one⟩
          by_cases peak : j=p+1
          · subst j
            exact ⟨by omega,by omega⟩
          exact ih p (by omega) (by omega) (by omega) j (by omega)
  exact step K le_rfl le_rfl

#print axioms proper_unit
#print axioms first_all_tail_history
end LeanCH.BR.ExtL2Signed
