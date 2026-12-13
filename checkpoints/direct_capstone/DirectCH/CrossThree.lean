import checkpoints.direct_capstone.DirectCH.CrossLinks
import checkpoints.direct_capstone.DirectCH.PathFirst

/-! # The pivot and threshold tests for the three-cycle bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace CrossCut
open UnitLoads
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {w b c a d : V → ℝ} {X Y : Finset (V × V)}
    {S : Finset V} {i : V}

variable {h g : V → V → ℝ}

/-- A common pivot is necessary even though the two maximum cuts
need not share any particular arc. -/
theorem CutPrices.shared [Nonempty V] (P : ShiftFirst D 3)
    (H : CutPrices D (weights D 3) h g) :
    ∃ i, 0 < lost (arrows D) (weights D 3) h i ∧
      0 < lost (flipSet (arrows D)) (weights D 3) g i := by
  by_contra! miss
  apply exclude_separated P (cheap_best H.front (weights_positive P)).cap
    (cheap_best H.back (weights_positive P)).cap
  intro i
  exact or_iff_not_imp_left.mpr fun a => miss i (not_le.mp a)

/-- All thresholds, including those above one, use the same price
pair. At threshold one a terminal part pays the whole positive loss. -/
theorem CutPrices.terminal [Nonempty V] (P : ShiftFirst D 3) (sat : ShortReturnComplete D 3)
    (H : CutPrices D (weights D 3) h g)
    (ne : S.Nonempty) (sub : S ⊆ rowSet (cheap (arrows D) h) i)
    (sink : ∀ x ∈ S, ∀ y ∈ rowSet (cheap (arrows D) h) i, D x y → y ∈ S) :
    let w := weights D 3
    w i + 3 * lost (arrows D) w h i ≤ (∑ j ∈ S, w j) ∧
      (2 ≤ S.card → w i + 3 * lost (arrows D) w h i < ∑ j ∈ S, w j) := by
  intro w
  have B := cheap_best H.front (weights_positive P)
  have st : rowSet (cheap (arrows D) h) i ⊆ outN D i :=
    fun _ t => mem_outN.mpr (mem_arrows.mp (B.sub (row_mem.mp t)))
  have a := terminal_bound P sat st ne sub sink
  simp only [cost, Nat.cast_ofNat, B.tight i, add_sub_cancel_left] at a
  exact a

/-- This sufficient test for the two q=3 conjectures in DualCollision.md
fails for n ≥ 20 by Twenty.not_through in CrossRefutation. -/
def CollisionThrough (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    IsQFree G 3 → ShortReturnComplete G 3 → ∀ w, (∀ i, 0 < w i) →
    (∀ i, 0 < allowance G 3 w i) → FirstBand G w → CollisionAt G w

/-- The weaker test needs only the actual coverage prices on a
completed first failure. Both links use the very same price pair. -/
def NoPairThrough (n : ℕ) : Prop :=
  ∀ m, 0 < m → m ≤ n → ∀ (G : Fin m → Fin m → Prop) [DecidableRel G],
    ShiftFirst G 3 → ShortReturnComplete G 3 →
    let w := weights G 3
    FirstBand G w → ∀ h g, CutPrices G w h g → UnderBudget G w h g →
      LinearLink G w h g → ProductLink G h g →
      (∃ i, 0 < lost (arrows G) w h i ∧ 0 < lost (flipSet (arrows G)) w g i) → False

theorem CollisionThrough.restrict {n : ℕ} (test : CollisionThrough n) : NoPairThrough n := by
  intro m hm le G _ P sat w fbc h g _ under lin prod _
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have pos : ∀ i, 0 < w i := weights_positive P
  have sp (i) : 0 < allowance G 3 w i :=
    lt_of_le_of_lt (sum_nonneg fun j _ => mul_nonneg (pos j).le (under.hn i j)) (under.left i)
  exact test m hm le G P.free sat w pos sp fbc h g under lin prod

end CrossCut
end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate SquareRate.CrossCut

theorem literal_CH3_of_cut_prices {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : NoPairThrough n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_path_payment hn hr hloop hmin hnr
  intro m hm le D _ P sat
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨fbc, h, g, cut, under, lin, prod⟩ := witness P sat
  exact (test m hm le D P sat fbc h g cut under lin prod (cut.shared P)).elim

theorem literal_CH3_of_dual_collision {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : CollisionThrough n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_cut_prices hn hr hloop hmin hnr test.restrict

end LeanCH.DirectCapstone
