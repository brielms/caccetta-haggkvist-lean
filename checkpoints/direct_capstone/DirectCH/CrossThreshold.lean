import checkpoints.direct_capstone.DirectCH.CrossSuffix

/-! # Exact cheap sets and terminal bounds on each price -/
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

variable {h g : V → V → ℝ} {j : V}

def cheap (X : Finset (V × V)) (h : V → V → ℝ) :=
  X.filter fun e => h e.1 e.2 < 1

def lost (X : Finset (V × V)) (w : V → ℝ) (h : V → V → ℝ) (i : V) :=
  ∑ j ∈ rowSet (cheap X h) i, w j * (1 - h i j)

theorem cheap_best {E : Finset (V × V)} (H : Prices D X E w w h) (pw : ∀ i, 0 < w i) :
    Best D X E w (cheap X h) (lost X w h) := by
  have eq (i) : rowSet (cheap X h) i = (rowSet X i).filter fun j => h i j < 1 := by
    ext j
    simp [cheap, row_mem]
  have fit (i) : lost X w h i = (∑ j ∈ rowSet (cheap X h) i, w j) -
      cost D E w i (rowSet (cheap X h) i) := by
    rw [lost, eq, ← (H.threshold pw i 1).1]
    simp [mul_sub, sum_sub_distrib]
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · intro i T sub
    rw [fit, eq]
    have le := (H.threshold pw i 1).2 T sub
    dsimp only [one_mul, cost] at le ⊢
    linarith only [le]
  intro i
  rw [fit, cost]
  ring

variable [Nonempty V]

/-- A cheap arc has a witness set. Every terminal subset of that set
must have enough mass to pay the discount of the entire witness. -/
theorem price_terminal (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    (H : Prices (hasWalk D 1) (arrows D) (band D q 1) (weights D q) (weights D q) h)
    (ij : D i j) :
    let w := weights D q
    ∃ S ⊆ outN D i, j ∈ S ∧ ∀ U ⊆ S, U.Nonempty →
      (∀ x ∈ U, ∀ y ∈ S, D x y → y ∈ U) →
      w i + q * ((1 - h i j) * ∑ y ∈ S, w y) ≤ ∑ y ∈ U, w y := by
  intro w
  obtain ⟨T, sub, jt, pay⟩ := (H i).witness j (row_mem.mpr (mem_arrows.mpr ij))
  have st : T ⊆ outN D i := fun _ ht => mem_outN.mpr (mem_arrows.mp (row_mem.mp (sub ht)))
  refine ⟨T, st, jt, ?_⟩
  intro U ut ne sink
  have upper := pay T Subset.rfl
  rw [show T \ T = ∅ by simp, show cost (hasWalk D 1) (band D q 1) (weights D q) i ∅ = 0 by
    simp [cost, targets], sub_zero] at upper
  apply le_trans _ (terminal_bound P sat st ne ut sink).1
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [sub_mul, one_mul]
  exact sub_le_sub_left upper _

/-- Bound the price using any mass bound M on one nonempty terminal
part of each possible witness. For example take the largest weight
of a reachable strongly connected component in the pivot row. -/
theorem terminal_floor (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    (H : Prices (hasWalk D 1) (arrows D) (band D q 1) (weights D q) (weights D q) h)
    (ij : D i j) {M : ℝ}
    (loc : ∀ T ⊆ outN D i, j ∈ T → ∃ U ⊆ T, U.Nonempty ∧
      (∀ x ∈ U, ∀ y ∈ T, D x y → y ∈ U) ∧ (∑ k ∈ U, weights D q k) ≤ M) :
    (q - 1 + min 1 (weights D q i / M) : ℝ) ≤ q * h i j := by
  obtain ⟨T, sub, jt, test⟩ := price_terminal P sat H ij
  obtain ⟨U, ut, ne, sink, le⟩ := loc T sub jt
  have qp : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  by_cases hi : 1 ≤ h i j
  · linarith only [min_le_left (1 : ℝ) (weights D q i / M), mul_le_mul_of_nonneg_left hi qp]
  have pw := weights_positive P
  have p : 0 < ∑ k ∈ U, weights D q k := sum_pos (fun k _ => pw k) ne
  have l := sum_le_sum_of_subset_of_nonneg (f := weights D q) ut (fun k _ _ => (pw k).le)
  have t := mul_le_mul_of_nonneg_left l (mul_nonneg qp (sub_nonneg.mpr (not_le.mp hi).le))
  have b := (min_le_right (1 : ℝ) _).trans
    (div_le_div_of_nonneg_left (pw i).le p le)
  apply le_of_mul_le_mul_right _ p
  linarith only [test U ut ne sink, t, (le_div_iff₀ p).mp b]

end CrossCut
end
end LeanCH.DirectCapstone.SquareRate
