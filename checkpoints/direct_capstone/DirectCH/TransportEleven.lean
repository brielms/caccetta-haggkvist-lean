import checkpoints.direct_capstone.DirectCH.TransportDefect

/-! # A saturated graph where the two transport requests both fail -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate.Eleven
open Finset PathPrune
noncomputable section

private abbrev V := Fin 11

def rows : Fin 11 → ℕ := ![14, 1796, 264, 640, 41, 133, 1041, 322, 592, 1120, 52]

def edge (i j : Fin 11) : Prop := (rows i).testBit j.val = true

instance : DecidableRel edge := fun i j =>
  inferInstanceAs (Decidable ((rows i).testBit j.val = true))

def change (i j : Fin 11) : Prop :=
  (edge i j ∧ ¬(i = 2 ∧ j = 3)) ∨ (i = 3 ∧ j = 2)

instance : DecidableRel change := fun i j => by unfold change; infer_instance

def p : Fin 11 → ℕ :=
  ![206276, 175709, 88280, 559238, 303989, 52349, 359861, 520112, 2570, 142322, 321197]
def w : Fin 11 → ℕ :=
  ![2570, 88280, 175709, 520112, 359861, 142322, 303989, 559238, 206276, 52349, 321197]
def improved : Fin 11 → ℕ :=
  ![576056, 1000, 607133, 1000, 1000, 234762, 417097, 1000, 604107, 192685, 96063]

private lemma verify {D : V → V → Prop}
    (loop : ∀ i, ¬D i i) (two : ∀ i j, D i j → ¬D j i)
    (three : ∀ i j k, D i j → D j k → ¬D k i) : IsQFree D 3 := by
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h
    change j = i at eq
    exact loop i (eq ▸ e)
  · obtain ⟨j, e, k, f, eq⟩ := h
    change k = i at eq
    exact two i j e (eq ▸ f)
  · obtain ⟨j, e, k, f, l, g, eq⟩ := h
    change l = i at eq
    exact three i j k e f (eq ▸ g)

theorem free : IsQFree edge 3 := by
  apply verify <;> decide +kernel

theorem complete : ShortReturnComplete edge 3 := by
  have h : ∀ i j, edge j i ∨ i = j ∨ edge i j ∨ ∃ k, edge i k ∧ edge k j := by
    decide +kernel
  intro i j
  rcases h i j with e | e | e | ⟨k, f, g⟩
  · exact .inl e
  · exact .inr ⟨0, by decide, e⟩
  · exact .inr ⟨1, by decide, j, e, rfl⟩
  exact .inr ⟨2, by decide, k, f, j, g, rfl⟩

theorem prices :
    (∑ i, p i) = 2731903 ∧ (∑ i, w i) = 2731903 ∧
    ∀ i, 0 < p i ∧ 0 < w i ∧
      p i + 3 * (∑ j ∈ inN edge i, p j) = 2354873 ∧
      w i + 3 * (∑ j ∈ outN edge i, w j) = 2354873 := by
  decide +kernel

/-- Reversing the arc 2 → 3 strictly increases the minimum row at fixed total. -/
theorem reversal :
    edge 2 3 ∧ IsQFree change 3 ∧ (∑ i, improved i) = 2731903 ∧
    ∀ i, 0 < improved i ∧ 2403454 ≤ improved i + 3 * (∑ j ∈ outN change i, improved j) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · apply verify <;> decide +kernel
  · decide +kernel
  · decide +kernel

def sources : Finset (Fin 11 × Fin 11) := {(1, 10), (6, 10)}

def targets : Finset (Fin 11 × Fin 11) := {(2, 8), (4, 0), (5, 0), (5, 7)}

theorem two_arc_cut {u v : Fin 11 → ℝ} {d : ℝ} (pay : Earns edge 3 1 u v d) :
    crossMass u v sources - 2 * crossMass u v targets ≤ 2 * crossMass u v (arrows edge) - d := by
  apply pay.square_cut
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro e es z az a b
  have h : ∀ i j : V, edge i j → edge 10 i → edge j 1 ∨ edge j 6 →
      (i,j) ∈ targets := by decide +kernel
  rcases z with ⟨i, j⟩
  simp only [sources, mem_insert, mem_singleton] at es
  rcases es with rfl | rfl
  · exact h i j (mem_arrows.mp az) a (.inl b)
  exact h i j (mem_arrows.mp az) a (.inr b)

end
end LeanCH.DirectCapstone.SquareRate.Eleven
