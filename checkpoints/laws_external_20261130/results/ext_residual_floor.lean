import checkpoints.laws_external_20261130.results.ext_interior_centre
import checkpoints.laws_external_20261130.results.ext_deep_floor

namespace LeanCH.BR.ExtResidualFloor
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtInteriorCentre

/-- A width certificate for the proposed allowance e. The second disjunct
tests an internal observed deficit or the hypothetical final deficit. -/
def WidthCut (q r k e : ℕ) (w : ℕ → ℕ) : Prop :=
  (∃ p d b : ℕ, 1 ≤ p ∧ p ≤ k ∧ 0 < w p ∧ 2 ≤ d ∧ d ≤ r ∧ 2*d-5 ≤ q ∧ b ≤ q ∧
    let h := max 1 (w (k+1)+d-r)
    let a := min (q-b) (q-d+2)
    let bill := (∑ i ∈ Icc 1 k, w i) + h + h*(d-(e+1)) + (w (k+1)-q)
    h ≤ w (k+1) ∧ (bill < incoming q r w p b + d*a ∨
      (∀ i, 1 ≤ i → i ≤ p → w i=r) ∧ bill <
      1+(∑ j ∈ Icc 1 (min (p-1) b), min (if r<q then r else r-1) (Nat.choose b j))+d*a)) ∨
  ∃ i d : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧ i+2 ≤ q ∧ d ∈ ExtTailVector.certifiedDegrees q r ∧
    w i ≤ q*d ∧ ExtLayerTailBounds.layerBound q r w i < w i ∧
    (if i=k+1 then r-e-1 else w (i+1))+d ≤ r

theorem cut_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (kq : k + 2 ≤ q)
    (nq : (bfs D V u (k + 1)).card ≤ 2 * q) (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (cut : WidthCut q r k e (fun i => (bfs D V u i).card)) :
    r ≤ (bfs D V u (k+2)).card+e := by
  rcases cut with ⟨p,d,b,p1,pk,positive,d2,dr,win,bq,hn,cut⟩ |
    ⟨i,d,i1,ik,iq,dc,order,proper,short⟩
  · let h := max 1 ((bfs D V u (k+1)).card+d-r)
    let a := min (q-b) (q-d+2)
    have hp : 1 ≤ h := le_max_left _ _
    have width : (bfs D V u (k+1)).card+d ≤ r+h := by dsimp [h]; omega
    have budget : a+b ≤ q := by dsimp [a]; omega
    have rad : a ≤ q-d+2 := min_le_right _ _
    rw [← puncture_card] at cut
    rcases cut with cut | ⟨flat,cut⟩
    · exact interior_next_floor free hu deg r3 rq p1 pk (card_pos.mp positive)
        kq nq hp hn width safe d2 (dr.trans rq) win budget rad cut
    · exact ExtRecenteredFloor.recentered_next_floor_of_budget free hu deg r3 rq p1 pk flat
        kq nq hp hn width safe d2 (dr.trans rq) win budget rad cut
  · have bound := shell_shortage_cut free hu deg r3 rq i1 iq dc order proper
    by_cases last : i=k+1
    · subst i
      simp at short
      change r < (bfs D V u (k+2)).card+d at bound
      omega
    · simp [last] at short
      omega

/-- Only prefixes missed by the explicit arithmetic certificate at a first
possible failure beyond K must be supplied to the CH order theorem. -/
def Remaining (q r : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (V : Finset ℕ) (u k e : ℕ), QFree D V q →
    (∀ v ∈ V, (outN D V v).card=r) → u ∈ V → q ≤ 2*r-6 →
    ExtDeepFloor.K q r < k+2 → k+2 ≤ q-q/2 →
    (∀ j, j < k+2 → r*j ≤ (puncture D V u j).card) →
    (puncture D V u (k+1)).card = r*(k+1)+e → e < r →
    ¬ WidthCut q r k e (fun i => (bfs D V u i).card) →
    r ≤ (bfs D V u (k+2)).card+e

/-- The induction hypotheses at every other root are available on the same graph. -/
def RemainingAll (q r : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (V : Finset ℕ) (u k e : ℕ), QFree D V q →
    (∀ v ∈ V, (outN D V v).card=r) → u ∈ V → q ≤ 2*r-6 →
    ExtDeepFloor.K q r < k+2 → k+2 ≤ q-q/2 →
    (∀ v ∈ V, ∀ j, j < k+2 → r*j ≤ (puncture D V v j).card) →
    (puncture D V u (k+1)).card = r*(k+1)+e → e < r →
    ¬ WidthCut q r k e (fun i => (bfs D V u i).card) →
    r ≤ (bfs D V u (k+2)).card+e

theorem deep_from_remaining_all {q r : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (rest : RemainingAll q r) : ExtDeepFloor.DeepFloor q r := by
  intro D V u j free reg hu row lower half
  have all (n : ℕ) : ∀ v ∈ V, n ≤ q-q/2 → r*n ≤ (puncture D V v n).card := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv nh
      by_cases shallow : n ≤ ExtDeepFloor.K q r
      · rw [puncture_card]
        exact ExtDeepFloor.floor_through_K (by omega) (by omega) rq free reg hv shallow
      by_cases low : n ≤ 1
      · rw [puncture_card]
        exact ExtDeepFloor.first_floor (by omega) free reg hv low
      let k := n-2
      have index : n=k+2 := by dsimp [k]; omega
      have earlier (j : ℕ) (jl : j<k+2) : r*j ≤ (puncture D V v j).card :=
        ih j (by omega) v hv (by omega)
      let e := (puncture D V v (k+1)).card-r*(k+1)
      have prev := earlier (k+1) (by omega)
      have exactE : (puncture D V v (k+1)).card=r*(k+1)+e := by dsimp [e]; omega
      have core := earlier k (by omega)
      have before := ExtFloorDepth.next_card (D := D) (V := V) (u := v) (k := k)
      have mul1 : r*(k+1)=r*k+r := Nat.mul_succ _ _
      have mul2 : r*(k+2)=r*(k+1)+r := Nat.mul_succ _ _
      have floor : r ≤ (bfs D V v (k+2)).card+e := by
        by_cases paid : r ≤ e
        · omega
        by_cases cut : WidthCut q r k e (fun i => (bfs D V v i).card)
        · exact cut_sound free hv (fun v hv => (reg v hv).ge) r3 rq (by omega)
            (by omega) (by omega) cut
        · exact rest D V v k e free reg hv row (by omega) (by omega) (fun w hw j hj => ih j (by omega) w hw (by omega)) exactE (by omega) cut
      have finalStep := ExtFloorDepth.next_card (D := D) (V := V) (u := v) (k := k+1)
      change (puncture D V v (k+2)).card = (puncture D V v (k+1)).card + (bfs D V v (k+2)).card at finalStep
      rw [index]
      omega
  rw [← puncture_card]
  exact all j u hu half

theorem deep_from_remaining {q r : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (rest : Remaining q r) : ExtDeepFloor.DeepFloor q r := by
  apply deep_from_remaining_all r3 rq
  intro D V u k e free reg hu row lower half prior eq small miss
  exact rest D V u k e free reg hu row lower half (prior u hu) eq small miss

theorem ch_from_remaining {q r : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (rest : Remaining q r) : ExtRowInduction.CHdegAt q r :=
  ExtDeepFloor.ch_of_deep (by omega) (by omega) rq (deep_from_remaining r3 rq rest)

#print axioms cut_sound
#print axioms deep_from_remaining
#print axioms deep_from_remaining_all
#print axioms ch_from_remaining
end LeanCH.BR.ExtResidualFloor

