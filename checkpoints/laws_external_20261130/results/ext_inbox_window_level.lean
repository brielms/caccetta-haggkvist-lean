import checkpoints.laws_external_20261130.results.ext_inbox_graph_window

namespace LeanCH.BR.ExtInboxWindowLevel
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtInboxWindowPeak ExtInboxPairCredit

/-- The same finite test is used at every degree and depth. a is the allowed
loss in the final ball and can be zero or the one-unit odd allowance. -/
def Level (q r k a T : ℕ) : Prop :=
  ∀ e : Fin r, e.val+a<r → ∀ x : Fin (r+e.val),
    r*(k+1)+e.val ≤ q*min (r-1) (e.val+a+1) ∨
    ∃ d : Fin (r+1), 2 ≤ d.val ∧ d.val ≤ k+2 ∧ 2*d.val-5 ≤ q ∧
      let N := r+e.val-x.val
      let b := budget r k e.val x.val N
      let p := demand q r k (e.val+a) N d.val x.val
      b<p ∨ max x.val e.val ≤ T ∧ b<p+(r:ℤ)*(T+1)

instance (q r k a T : ℕ) : Decidable (Level q r k a T) := by unfold Level; infer_instance

theorem order_at {D : CH.Digraph} {V : Finset ℕ} {u q r k e m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (time : k + 2 ≤ q) (ch : CHdegAt q m)
    (endE : (puncture D V u (k + 1)).card = r * (k + 1) + e) (r3 : 3 ≤ r)
    (order : r * (k + 1) + e ≤ q * m) (shy : (bfs D V u (k + 2)).card + m ≤ r) : False := by
  classical
  let P := puncture D V u (k+1)
  let N := bfs D V u (k+2)
  have pv : P ⊆ V := by
    intro z hz
    obtain ⟨j,_,jm⟩ := mem_biUnion.mp hz
    exact bfs_sub hu j jm
  have internal (z : ℕ) (hz : z ∈ P) : m ≤ (outN D P z).card := by
    have loc : outN D V z ⊆ outN D P z ∪ N := by
      intro y hy
      have yn := puncture_step free hu time hz hy
      rw [puncture_succ] at yn
      rcases mem_union.mp yn with yp | top
      · exact mem_union_left _ (mem_outN.mpr ⟨yp,(mem_outN.mp hy).2⟩)
      · exact mem_union_right _ top
    have bill := (deg z (pv hz)).trans ((card_le_card loc).trans (card_union_le _ _))
    change N.card+m ≤ r at shy
    omega
  have pos : 0 < P.card := by
    change 0 < (puncture D V u (k+1)).card
    rw [endE,Nat.mul_succ]
    omega
  have bigger := ch D P (card_pos.mp pos) internal (free.mono_set pv)
  change q*m < (puncture D V u (k+1)).card at bigger
  omega

/-- Complete coverage of a level in the strip induction. There is no
hypothesis on the shape, prior peak, or the terminal excess e's size
beyond what follows from a supposed failure. -/
theorem level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (cert : Level q r k a T) (free : QFree D V q) (hu : u ∈ V)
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
    apply order_at free hu degree (by omega) (ind m (by dsimp [m]; omega) (by dsimp [m]; omega)) terminal r3 alt
    dsimp [m]
    omega
  let d := df.val
  have dr : d ≤ r := by have := df.isLt; dsimp [d]; omega
  change budget r k e x (r+e-x)<demand q r k (e+a) (r+e-x) d x ∨
    max x e ≤ T ∧ budget r k e x (r+e-x)<demand q r k (e+a) (r+e-x) d x+(r:ℤ)*(T+1) at branch
  rw [show r+e-x=N by omega] at branch
  rcases branch with direct | ⟨ends,bill⟩
  · have h := peak_cost free hu degree (by omega) (by omega) (show (bfs D V u (k+1)).card=N from rfl)
      np size safe d2 dr (dr.trans rq) win dk short low prev terminal 0 (by omega)
    simp [puncture] at h
    exact direct.not_ge (show demand q r k (e+a) N d x ≤ budget r k e x N from h)
  have root : (bfs D V u 1).card=r := by
    rw [bfs_pos one_ne_zero]
    exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
  exact short.not_ge (ExtInboxGraphWindow.width_floor free hu degree r3 root (by omega) time rfl np size
    safe d2 dr (dr.trans rq) win dk low prev terminal ends tri fit slack prices clock bill)

/-- info: 'LeanCH.BR.ExtInboxWindowLevel.level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_floor
end LeanCH.BR.ExtInboxWindowLevel
