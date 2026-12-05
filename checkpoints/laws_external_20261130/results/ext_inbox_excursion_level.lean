import checkpoints.laws_external_20261130.results.ext_inbox_excursion_price
import checkpoints.laws_external_20261130.results.ext_inbox_excursion_floor

namespace LeanCH.BR.ExtInboxExcursionLevel
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtInboxWindowPeak ExtInboxPairCredit ExtInboxExcursionPrice

/-- Finite arithmetic certificate at free degree, radius and terminal excess.
The history can be ruled out by the direct pair, a peak, or a whole excursion. -/
def Level (q r k a T cap : ℕ) : Prop :=
  ∀ e : Fin r, e.val+a<r → ∀ x : Fin (r+e.val),
    r*(k+1)+e.val ≤ q*min (r-1) (e.val+a+1) ∨
    ∃ d : Fin (r+1), 2 ≤ d.val ∧ d.val ≤ k+2 ∧ 2*d.val-5 ≤ q ∧
      let N := r+e.val-x.val
      let B := budget r k e.val x.val N
      let P := demand q r k (e.val+a) N d.val x.val
      B<P ∨ (max x.val e.val ≤ T ∧ B<P+(r:ℤ)*(T+1)) ∨
        max x.val e.val ≤ cap ∧ B<P+(r:ℤ)*(cap+1) ∧
        B<P+(r:ℤ)*(price q r T cap k x.val e.val)

instance (q r k a T cap : ℕ) : Decidable (Level q r k a T cap) := by unfold Level; infer_instance

/-- Complete coverage of a level in the strip induction. There is no
hypothesis on the shape, prior peak, or the terminal excess e's size
beyond what follows from a supposed failure. -/
theorem level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C cap : ℕ}
    (cert : Level q r k a T cap) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ z ∈ V, (outN D V z).card = r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (k1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2) (time : k + 3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r)
    (slack : r + T + 1 ≤ q) (prices : Prices q r T) (clock : k + C + 2*T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    r ≤ (bfs D V u (k+2)).card+(e+a) := by
  classical
  by_contra! short
  have er : e<r := by omega
  have degree (z : ℕ) (zv : z ∈ V) := (reg z zv).ge
  obtain ⟨x,prev⟩ := Nat.exists_eq_add_of_le (low u hu k (by omega))
  let N := (bfs D V u (k+1)).card
  have np : 0<N := by
    by_contra! no
    exact ExtPairTheorem.empty_top free hu degree (by omega) rq strip half terminal er (by change N=0; omega)
  have relation := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k+1)).card=(puncture D V u k).card+N at relation
  rw [prev,terminal,Nat.mul_succ] at relation
  have size : N ≤ 2*q := by omega
  have safe : 1 ≤ e+a ∨ N ≤ q := by omega
  obtain alt | ⟨df,d2,dk,win,branch⟩ := cert ⟨e,er⟩ (by change e+a<r; omega) ⟨x,by change x<r+e; omega⟩
  · let m := min (r-1) (e+a+1)
    change r*(k+1)+e ≤ q*m at alt
    apply ExtInboxWindowLevel.order_at free hu degree (by omega) (ind m (by dsimp [m]; omega) (by dsimp [m]; omega)) terminal r3 alt
    dsimp [m]
    omega
  let d := df.val
  have dr : d ≤ r := by have := df.isLt; dsimp [d]; omega
  change budget r k e x (r+e-x)<demand q r k (e+a) (r+e-x) d x ∨
    (max x e ≤ T ∧ budget r k e x (r+e-x)<demand q r k (e+a) (r+e-x) d x+(r:ℤ)*(T+1)) ∨
    max x e ≤ cap ∧ budget r k e x (r+e-x)<demand q r k (e+a) (r+e-x) d x+(r:ℤ)*(cap+1) ∧
    budget r k e x (r+e-x)<demand q r k (e+a) (r+e-x) d x+(r:ℤ)*(price q r T cap k x e) at branch
  rw [show r+e-x=N by omega] at branch
  rcases branch with direct | branches
  · have h := peak_cost free hu degree (by omega) (by omega) (show (bfs D V u (k+1)).card=N from rfl)
      np size safe d2 dr (dr.trans rq) win dk short low prev terminal 0 (by omega)
    simp [puncture] at h
    exact direct.not_ge (show demand q r k (e+a) N d x ≤ budget r k e x N from h)
  have root : (bfs D V u 1).card=r := by
    rw [bfs_pos one_ne_zero]
    exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
  rcases branches with ⟨ends,bill⟩ | ⟨ends,bound,bill⟩
  · exact short.not_ge (ExtInboxGraphWindow.width_floor free hu degree r3 root (by omega) time rfl np size
    safe d2 dr (dr.trans rq) win dk low prev terminal ends tri fit slack prices clock bill)

  exact short.not_ge (ExtInboxExcursionFloor.width_floor (price_valid q r T cap) free hu degree
    r3 rq k1 root (by omega) time ind rfl np size safe d2 dr win dk low prev terminal ends
    tri fit slack prices clock bound bill)

/-- info: 'LeanCH.BR.ExtInboxExcursionLevel.level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_floor
end LeanCH.BR.ExtInboxExcursionLevel
