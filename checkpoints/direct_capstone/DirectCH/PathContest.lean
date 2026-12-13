import checkpoints.direct_capstone.DirectCH.PathBank

/-! # Simultaneous replies at the three-cycle threshold -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {X Y U W : Finset (V × V)}
    {w : V → ℝ}

open UnitLoads

/-- The two selections are made before the two surviving families.
Both restrictions on a reply are needed in the comparison. -/
def Wins (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ X Y, X ⊆ gaps D ∧ Y ⊆ gaps D ∧ separate X Y ∧ ∀ U W, Reply D X Y U W →
    deficit D w U + deficit D w W ≤ saving D w X + saving D w Y

theorem Backed.wins (h : Backed D w) : Wins D w := by
  obtain ⟨X, Y, _, _, _, sx, sy, sep, np, l, r, cost⟩ := h
  refine ⟨X, Y, sx, sy, sep, ?_⟩
  intro U W ok
  have sr := r.bound ok.right
  linarith only [cost, l.bound ok.left, sr, shared np ok.apart]

theorem Wins.small (h : Wins D w) (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) :
    pairMass w (arrows D) ≤ pairMass w (gaps D) := by
  obtain ⟨X, Y, sx, sy, sep, win⟩ := h
  obtain ⟨U, W, ok, le⟩ := Copies.reserved hf nn sx sy sep
  linarith only [le, win U W ok]

/-- An actual pair of uncharged, compatible arc sets defeats any
choice of the two masks by at least twice the total forward price. -/
theorem force_reply [Nonempty V] (F : ShiftFirst D 3)
    (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y) :
    ∃ U W, Reply D X Y U W ∧
      2 * (∑ i, forward D i) + saving D (forward D) X + saving D (forward D) Y ≤
        deficit D (forward D) U + deficit D (forward D) W := by
  have e := excess F.free (forward D)
  simp_rw [fun i => (forward_exact F i).2, mul_one] at e
  rw [← e]
  exact Copies.reserved F.free (fun i => (forward_exact F i).1.le) sx sy sep

/-- The test only needs one orientation at the first failure. -/
def ContestThrough (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G 3 → ShortReturnComplete G 3 →
      Wins G (forward G) ∨ Wins (revAdj G) (forward (revAdj G))

theorem Wins.excludes [Nonempty V] (h : Wins D (forward D)) (F : ShiftFirst D 3) : False := by
  obtain ⟨X, Y, sx, sy, sep, win⟩ := h
  obtain ⟨U, W, ok, le⟩ := force_reply F sx sy sep
  have pos := sum_pos (s := univ) (f := forward D) (fun i _ => (forward_exact F i).1) univ_nonempty
  linarith only [le, win U W ok, pos]

theorem ContestThrough.paid {n : ℕ} (h : ContestThrough n) : TestThrough n := by
  intro m hm mn G _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases h m hm mn G first sat with l | r
  · exact (l.excludes first).elim
  exact (r.excludes first.reverse).elim

end
end LeanCH.DirectCapstone.PathPrune

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_path_contest {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : PathPrune.ContestThrough n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_path_payment hn hr hloop hmin hnr test.paid

end LeanCH.DirectCapstone
