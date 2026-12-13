import checkpoints.direct_capstone.DirectCH.CrossThreshold

/-! # Simultaneous linear and reciprocal links at cutoff three -/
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

open SeymourCuts
variable {h g : V → V → ℝ}

/-- The column function is indexed by the head first, as in Prices. -/
structure UnderBudget (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (h g : V → V → ℝ) : Prop where
  hn : ∀ i j, 0 ≤ h i j
  gn : ∀ l k, 0 ≤ g l k
  left : ∀ i, (∑ j ∈ outN D i, w j * h i j) < allowance D 3 w i
  right : ∀ l, (∑ k ∈ inN D l, w k * g l k) < allowance D 3 w l

def FirstBand (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, T.Nonempty →
    w i + 2 * (∑ j ∈ T, w j) ≤ 3 * cost (hasWalk D 1) (band D 3 1) w i T

def LinearLink (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (h g : V → V → ℝ) : Prop :=
  (∀ i j, D i j → (2 + w i / (∑ k ∈ outN D i, w k)) / 3 ≤ h i j) ∧
    ∀ i j k l, D i j → D j k → D k l → D l i → 2 ≤ h i j + g l k

def ProductLink (D : V → V → Prop) (h g : V → V → ℝ) : Prop :=
  ∀ i j k l, D i j → D j k → D k l → D l i → 1 ≤ h i j * g l k

/-- A single pair must satisfy the links in both conjectures. The two
universal assertions in DualCollision.md each suffice by themselves. -/
def CollisionAt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∀ h g, UnderBudget D w h g → LinearLink D w h g → ProductLink D h g → False

structure CutPrices (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (h g : V → V → ℝ) : Prop where
  front : Prices (hasWalk D 1) (arrows D) (band D 3 1) w w h
  back : Prices (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1) w w g

private lemma band_symm (D : V → V → Prop) [DecidableRel D] :
    flipSet (band D 3 1) = band D 3 1 := by
  ext ⟨i, j⟩
  simp only [flip_mem, band_mem, mem_gaps, show 3 - 1 = (1 : ℕ) + 1 from rfl]
  grind

theorem CutPrices.links (H : CutPrices D w h g) (free : IsQFree D 3) (pw : ∀ i, 0 < w i) :
    ProductLink D h g := by
  intro i j k l ij jk kl li
  have back := H.back
  rw [← band_symm D] at back
  refine reciprocal pw pw H.front back ?_ (mem_arrows.mpr ij) (flip_mem.mpr (mem_arrows.mpr kl))
    (show hasWalk D 1 j k from ⟨k, jk, rfl⟩)
  intro a b ia lb ab
  obtain ⟨d, e⟩ := band_corners free (positions_mem.mpr (by decide : 1 ≤ 1 ∧ 1 ≤ 3 - 2))
    i a b l ia (flip_mem.mp lb) ab ⟨i, li, rfl⟩
  exact ⟨d, flip_mem.mpr e⟩

theorem CutPrices.bills (H : CutPrices D w h g) (pw : ∀ i, 0 < w i)
    (free : IsQFree D 3) (eq : ∀ i, w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1)
    (i : V) :
    (∑ j ∈ outN D i, w j * h i j) ≤ allowance D 3 w i - 1 ∧
    (∑ k ∈ inN D i, w k * g i k) ≤ allowance D 3 w i - 1 := by
  have right : (∑ j ∈ rowSet (band D 3 1) i, w j) ≤ allowance D 3 w i - 1 := by
    have sub : rowSet (band D 3 1) i ⊆ holes D i := by
      intro j a
      obtain ⟨ne, no, back⟩ := mem_gaps.mp (band_mem.mp (row_mem.mp a)).1
      exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, back⟩
    apply (sum_le_sum_of_subset_of_nonneg sub (f := w) (fun j _ _ => (pw j).le)).trans
    simp only [allowance, Nat.cast_ofNat]
    linarith only [mass free w i, eq i]
  have a := (H.front.cap (fun j => (pw j).le) i).trans right
  have b := (H.back.cap (fun j => (pw j).le) i).trans right
  rw [show rowSet (arrows D) i = outN D i by ext; simp [row_mem, mem_outN]] at a
  rw [show rowSet (flipSet (arrows D)) i = inN D i by ext; simp [row_mem, flip_mem, mem_inN]] at b
  exact ⟨a, b⟩

variable [Nonempty V]

theorem witness (P : ShiftFirst D 3) (sat : ShortReturnComplete D 3) :
    let w := weights D 3
    FirstBand D w ∧ ∃ h g, CutPrices D w h g ∧ UnderBudget D w h g ∧
      LinearLink D w h g ∧ ProductLink D h g := by
  intro w
  have pw : ∀ i, 0 < w i := weights_positive P
  have eq (i) : w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := by
    simpa using (show w i + (3 : ℕ) * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 from P.row_sum i)
  have fbc : FirstBand D w := by
    intro i T st ne
    have cut := first_band_cut P sat ne st
    simp only [Nat.cast_ofNat] at cut
    unfold w
    linarith only [cut]
  obtain ⟨h, a⟩ := prices (hasWalk D 1) (arrows D) (band D 3 1) pw (fun i => (pw i).le)
  obtain ⟨g, b⟩ := prices (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1) pw
    (fun i => (pw i).le)
  have H : CutPrices D w h g := ⟨a, b⟩
  have prod := H.links P.free pw
  have bills := H.bills pw P.free eq
  refine ⟨fbc, h, g, H, ⟨fun i => (a i).nn, fun i => (b i).nn,
    fun i => (bills i).1.trans_lt (sub_lt_self _ one_pos),
    fun i => (bills i).2.trans_lt (sub_lt_self _ one_pos)⟩, ⟨?_, ?_⟩, prod⟩
  · intro i j ij
    have low := price_floor P sat a (mem_arrows.mpr ij)
    simp only [firstRate, Nat.cast_ofNat] at low
    unfold w
    convert low using 2
    norm_num
  intro i j k l ij jk kl li
  have t := prod i j k l ij jk kl li
  nlinarith only [t, (a i).nn j, (b l).nn k, sq_nonneg (h i j - g l k)]

end CrossCut
end
end LeanCH.DirectCapstone.SquareRate
