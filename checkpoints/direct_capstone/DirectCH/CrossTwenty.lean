import checkpoints.direct_capstone.DirectCH.CrossThree

/-! # A single counterexample to both unrestricted weight tests in DualCollision

The graph is C₂₀(3,5,7,9,16,18). The two parity classes have different
weights. Both price tables use denominator 40000. The second table is
indexed by the head first, as in CrossLinks.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate.Twenty
open Finset PathPrune CrossCut

private abbrev V := Fin 20

def step (i j : V) : ℕ := (j.val + 20 - i.val) % 20

def edge (i j : V) : Prop :=
  let s := step i j
  (s == 3 || s == 5 || s == 7 || s == 9 || s == 16 || s == 18) = true

instance : DecidableRel edge := fun i j => by unfold edge; dsimp only; infer_instance

def units (i : V) : ℕ := if i.val % 2 = 0 then 7 else 13

def tick (i : V) (s : ℕ) : ℕ :=
  if i.val % 2 = 0 then
    if s = 7 ∨ s = 9 then 39721 else 40181
  else if s = 3 ∨ s = 5 ∨ s = 7 then 40281 else 39821

def left (i j : V) := tick i (step i j)
def right (l k : V) := tick l (step k l)

theorem free : IsQFree edge 3 := by
  have one : ∀ i, ¬edge i i := by decide +kernel
  have two : ∀ i j, edge i j → ¬edge j i := by decide +kernel
  have three : ∀ i j, edge i j → ∀ k, edge j k → ¬edge k i := by decide +kernel
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h
    change j = i at eq
    exact one i (eq ▸ e)
  · obtain ⟨j, e, k, f, eq⟩ := h
    change k = i at eq
    exact two i j e (eq ▸ f)
  · obtain ⟨j, e, k, f, l, g, eq⟩ := h
    change l = i at eq
    exact three i j e k f (eq ▸ g)

theorem complete : ShortReturnComplete edge 3 := by
  have h : ∀ i j, edge j i ∨ i = j ∨ edge i j ∨ ∃ k, edge i k ∧ edge k j := by
    decide +kernel
  intro i j
  rcases h i j with e | e | e | ⟨k, f, g⟩
  · exact .inl e
  · exact .inr ⟨0, by decide, e⟩
  · exact .inr ⟨1, by decide, j, e, rfl⟩
  exact .inr ⟨2, by decide, k, f, j, g, rfl⟩

def load (i : V) := ∑ j ∈ outN edge i, units j

theorem bills : ∀ i, 0 < units i ∧ 0 < load i ∧
    (∑ k ∈ inN edge i, units k) = load i ∧
    (∑ j ∈ outN edge i, units j * left i j) < 40000 * load i ∧
    (∑ k ∈ inN edge i, units k * right i k) < 40000 * load i ∧
    ∀ j, edge i j → 40000 * (2 * load i + units i) < 3 * load i * left i j := by
  decide +kernel


end LeanCH.DirectCapstone.SquareRate.Twenty
