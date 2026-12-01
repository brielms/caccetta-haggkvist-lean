import checkpoints.laws_external_20261130.results.ext_inbox_graph_trace
import checkpoints.laws_external_20261130.results.ext_inbox_ramp_credit

namespace LeanCH.BR.ExtInboxRampJoint
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtPairSharp ExtInboxJointLevel ExtInboxRampCredit ExtInboxPairCredit ExtInboxWindowPeak

/-- Every degree price uses the same history of one rooted graph. -/
def Bills (q r k a : ℕ) (s : Trace r k) : Prop :=
  let X := value s
  let e := X (k+1)
  let x := X k
  let N := r+e-x
  ∀ d : Fin (r+1), 2 ≤ d.val → d.val ≤ k+2 → 2*d.val-5 ≤ q →
    demand q r k (e+a) N d.val x +
      (∑ i ∈ range k, (X i : ℤ) * fee (height q r k (e+a) N d.val) r k i)
      ≤ budget r k e x N

theorem level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (rule : List ℕ → ℕ → Bool) (sound : ShapeClimbX.SoundX q r rule)
    (cert : ∀ s : Trace r k, Survives rule q r k a T s → ¬ Bills q r k a s)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ z ∈ V, (outN D V z).card=r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2*r-6)
    (k1 : 1 ≤ k) (half : k+2 ≤ q-q/2) (time : k+3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d<r → CHdegAt q d)
    (tri : 2*r ≤ C*(C+1)) (fit : C+T ≤ r)
    (slack : r+T+1 ≤ q) (prices : Prices q r T) (clock : k+C+2*T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j<k+2 → r*j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k+1)).card=r*(k+1)+e) :
    r ≤ (bfs D V u (k+2)).card+(e+a) := by
  classical
  by_contra! short
  obtain ⟨s, rep, survives⟩ := ExtInboxGraphTrace.failed_trace rule sound free hu reg r3 rq
    strip k1 half time ind tri fit slack prices clock low terminal short
  apply cert s survives
  have last : value s (k+1)=e := by have := rep (k+1) (by omega); omega
  let x := value s k
  let N := (bfs D V u (k+1)).card
  have previous : (puncture D V u k).card=r*k+x := rep k (by omega)
  have relation : x+N=r+e := by
    have h := @ExtFloorDepth.next_card D V u k
    rw [previous,terminal,Nat.mul_succ] at h
    dsimp [N]; omega
  have deg (z : ℕ) (hz : z∈V) := (reg z hz).ge
  have np : 0<N := by
    by_contra! no
    exact ExtPairTheorem.empty_top free hu deg (by omega) rq strip half terminal (by omega) (by omega)
  have nEq : r+e-x=N := by omega
  have excess (i : ℕ) (h : i<k) :
      ((puncture D V u i).card:ℤ)-(r:ℤ)*i=(value s i:ℤ) := by
    rw [rep i (by omega)]
    push_cast
    ring
  intro d d2 dk win
  rw [last]
  change demand q r k (e+a) (r+e-x) d.val x+
    (∑ i ∈ range k, (value s i:ℤ)*fee (height q r k (e+a) (r+e-x) d.val) r k i)
    ≤ budget r k e x (r+e-x)
  rw [nEq]
  have dr : d.val≤r := by omega
  have h := weighted_cost free hu deg (by omega : 2*k≤q) (by omega)
    (show (bfs D V u (k+1)).card=N from rfl) np (by omega) (by omega : 1≤e+a ∨ N≤q)
    d2 dr (dr.trans rq) win dk short low previous terminal
  convert h using 2
  apply sum_congr rfl
  intro i hi
  rw [excess i (mem_range.mp hi)]

/-- info: 'LeanCH.BR.ExtInboxRampJoint.level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_floor
end LeanCH.BR.ExtInboxRampJoint
