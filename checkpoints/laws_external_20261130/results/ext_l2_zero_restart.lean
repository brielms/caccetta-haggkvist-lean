import checkpoints.laws_external_20261130.results.ext_l2_signed
import checkpoints.laws_external_20261130.results.ext_restart_transfer

namespace LeanCH.BR.ExtL2ZeroRestart
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

private theorem zero_on_rising {E w : ℕ → ℕ} {n r : ℕ}
    (acc : ∀ i<n, E i+w (i+1)=E (i+1)+r)
    (rise : ∀ i<n, r ≤ w (i+1)) (endE : E n=0) :
    ∀ i, i ≤ n → E i=0 := by
  induction n with
  | zero => intro i h; simpa [Nat.le_zero.mp h] using endE
  | succ n ih =>
    have a := acc n (by omega)
    have up := rise n (by omega)
    have old := ih (fun i hi => acc i (by omega)) (fun i hi => rise i (by omega)) (by omega)
    intro i hi
    by_cases eq : i=n+1
    · simpa [eq] using endE
    exact old i (by omega)

/-- Remove the first paid unit excursion and restart on a strictly shorter
ordinary rooted graph. A flat first shell and any number of excursions are allowed. -/
theorem paired_floor {D : CH.Digraph} {V : Finset ℕ} {u r k : ℕ}
    (free : QFree D V r) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (one : 1 ≤ k) (half : k ≤ (r+1)/2)
    (first : (bfs D V u 1).card=r) (E : ℕ → ℕ)
    (acc : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r)
    (cap : ∀ i ≤ k, E i ≤ 1) (endE : E k=0)
    (pair : ∀ i, 1 ≤ i → i+1 ≤ k → (bfs D V u (i+1)).card < r →
      (bfs D V u i).card=r+1) : r ≤ (bfs D V u (k+1)).card := by
  classical
  induction k using Nat.strong_induction_on generalizing D V u E with
  | h k ih =>
    let w := fun i => (bfs D V u i).card
    change ∀ i<k, E i+w (i+1)=E (i+1)+r at acc
    change w 1=r at first
    change ∀ i, 1 ≤ i → i+1 ≤ k → w (i+1)<r → w i=r+1 at pair
    by_cases dips : ∃ n, 1 ≤ n ∧ n ≤ k ∧ w n<r
    · let N := Nat.find dips
      obtain ⟨n1,nk,small⟩ : 1 ≤ N ∧ N ≤ k ∧ w N<r := Nat.find_spec dips
      have early (i : ℕ) (pos : 1 ≤ i) (lt : i<N) : r ≤ w i := by
        by_contra! bad
        exact Nat.find_min dips lt ⟨pos,by omega,bad⟩
      have n2 : 2 ≤ N := by
        by_contra! low
        have same : N=1 := by omega
        rw [same,first] at small
        omega
      have wide := pair (N-1) (by omega) (by omega) (by rwa [show N-1+1=N by omega])
      have n3 : 3 ≤ N := by
        by_contra! low
        rw [show N-1=1 by omega,first] at wide
        omega
      let a := N-3
      have index : a+3=N := by dsimp [a]; omega
      have rise : w (a+2)=r+1 := by rwa [show a+2=N-1 by omega]
      have narrow : w (a+3)<r := by rwa [index]
      have ay := acc (a+1) (by omega)
      change E (a+1)+w (a+2)=E (a+2)+r at ay
      rw [rise] at ay
      have ceiling := cap (a+2) (by omega)
      have oldzero : E (a+1)=0 := by omega
      have az := acc (a+2) (by omega)
      change E (a+2)+w (a+3)=E (a+3)+r at az
      have newzero : E (a+3)=0 := by omega
      have prev := zero_on_rising (n := a+1) (fun i hi => acc i (by omega))
        (fun i hi => early (i+1) (by omega) (by omega)) oldzero
      have flat (i : ℕ) (pos : 1 ≤ i) (lt : i<a+2) : w i=r := by
        have ac := acc (i-1) (by omega)
        rw [show i-1+1=i by omega] at ac
        have before := prev (i-1) (by omega)
        have after := prev i (by omega)
        omega
      let n := k-(a+2)
      have len : a+2+n=k := by dsimp [n]; omega
      have np : 1 ≤ n := by omega
      obtain ⟨F,U,g,fq,gu,fd,fst,shift⟩ := ExtRestartTransfer.restart_profile (h := n)
        free hu deg r10 le_rfl (by omega) np (by omega) flat rise (by exact narrow)
      let A := fun i => if i=0 then 0 else E (a+2+i)
      have account (i : ℕ) (lt : i<n) : A i+(bfs F U g (i+1)).card=A (i+1)+r := by
        cases i with
        | zero => simp [A,fst,newzero]
        | succ p =>
          rw [shift (p+1+1) (by omega) (by omega)]
          simpa [A,Nat.add_assoc] using acc (a+2+(p+1)) (by omega)
      have limits (i : ℕ) (lt : i ≤ n) : A i ≤ 1 := by
        by_cases eq : i=0
        · simp [A,eq]
        · simpa [A,eq] using cap (a+2+i) (by omega)
      have last : A n=0 := by simpa [A,show n≠0 by omega,len] using endE
      have pairs (i : ℕ) (pos : 1 ≤ i) (lt : i+1 ≤ n) (low : (bfs F U g (i+1)).card<r) :
          (bfs F U g i).card=r+1 := by
        rw [shift (i+1) (by omega) (by omega)] at low
        have risen := pair (a+2+i) (by omega) (by omega) (by exact low)
        by_cases eq : i=1
        · subst i
          change w (a+3)=r+1 at risen
          omega
        · rw [shift i (by omega) (by omega)]
          exact risen
      have out := ih n (by omega) fq gu fd np (by omega) fst A account limits last pairs
      rw [shift (n+1) (by omega) le_rfl,show a+2+(n+1)=k+1 by omega] at out
      exact out
    · have rising (i : ℕ) (lt : i<k) : r ≤ w (i+1) := by
        by_contra! bad
        exact dips ⟨i+1,by omega,by omega,bad⟩
      have allzero := zero_on_rising acc rising endE
      apply (ExtDiagonalFlatCore.flat_core_floor free hu deg (by omega) one (by omega) ?_).2
      intro i pos ik
      have ac := acc (i-1) (by omega)
      rw [show i-1+1=i by omega] at ac
      have before := allzero (i-1) (by omega)
      have after := allzero i ik
      change w i=r
      omega

/-- At zero terminal excess on the diagonal, all earlier dips out of proper
tail closures can be paid and removed. No hypothesis on the terminal tail
closure, the number of excursions, or their locations is needed. -/
theorem first_all_tail_zero_floor {D : CH.Digraph} {V : Finset ℕ} {u r k : ℕ}
    (free : QFree D V r) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (one : 1 ≤ k) (half : k ≤ (r+1)/2)
    (first : (bfs D V u 1).card=r) (E : ℕ → ℕ)
    (acc : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r) (endE : E k=0)
    (prior : ∀ i, 1 ≤ i → i+1 ≤ k → (bfs D V u (i+1)).card < r →
      (Tl D V (bfs D V u) i).card < (bfs D V u i).card) :
    r ≤ (bfs D V u (k+1)).card := by
  have three : ExtRowInduction.CHdegAt r 3 := by
    intro F U ne degree fr
    exact BR45.dt_size (by omega) (BRq3.ball_all r (by omega)) fr degree ne
  have history := ExtL2Signed.first_all_tail_history free hu deg le_rfl (by omega) three E acc
    first.ge prior (by omega)
  apply paired_floor free hu deg r10 one half first E acc (fun i hi => by
    have bound := (history i hi).1
    omega) endE
  intro i pos ik dip
  have paid := ExtCycleExcursion.proper_core_pays free hu deg le_rfl dip (prior i pos ik dip)
  have ac := acc (i-1) (by omega)
  rw [show i-1+1=i by omega] at ac
  have bound := (history i (by omega)).1
  omega

#print axioms paired_floor
/-- info: 'LeanCH.BR.ExtL2ZeroRestart.first_all_tail_zero_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_all_tail_zero_floor
end LeanCH.BR.ExtL2ZeroRestart
