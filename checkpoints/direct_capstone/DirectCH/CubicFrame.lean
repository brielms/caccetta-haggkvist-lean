import checkpoints.direct_capstone.DirectCH.AdaptiveLocal

/-! # Finite estimates for separation from the cubic threshold -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

omit [Fintype V] [DecidableEq V] in
def mass (w : V → ℝ) (S : Finset V) := ∑ j ∈ S, w j

def extSet (D : V → V → Prop) [DecidableRel D] (T : V → Finset V) (i : V) :=
  (outN D i \ T i) ∪ reached D i (T i)

structure Frame (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (b δ d : ℝ) : Prop where
  free : IsQFree D 3
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  reg : ∀ i, mass w (outN D i) = d
  root : cubic b = 0
  blo : 342 / 1000 ≤ b
  bhi : b ≤ 343 / 1000
  dp : 0 < δ
  small : δ ≤ 1 / 1000000
  atom : ∀ i, w i ≤ δ ^ 16
  near : b - d ≤ δ ^ 16
  le : d ≤ b

omit [DecidableEq V] in
theorem Frame.nn (F : Frame D w b δ d) (i : V) : 0 ≤ w i := (F.pos i).le

structure Selected (_F : Frame D w b δ d) (T : V → Finset V) : Prop where
  sub : ∀ i, T i ⊆ outN D i
  upper : ∀ i, mass w (reached D i (T i)) ≤ (1 - b) * mass w (T i) + δ ^ 6

structure Tests (_F : Frame D w b δ d) (T : V → Finset V) : Prop where
  low : ∀ Z : Finset V, (∑ i ∈ Z, w i * ((1 - b) * mass w (SeymourCuts.holes D i) -
    mass w (inN D i))) ≤ δ
  mid : ∀ Z : Finset V, (∑ i ∈ Z, w i * (mass w (inN D i) -
    (1 - b) * mass w (SeymourCuts.holes D i))) ≤ (∑ i, w i * mass w (T i ∩ Z)) + δ
  high : ∀ Z : Finset V, (∑ i ∈ Z, w i * (mass w (SeymourCuts.holes D i) -
    (1 - b) * d)) ≤ (∑ i, w i * mass w (reached D i (T i) ∩ Z)) + δ

def Area (_F : Frame D w b δ d) (T : V → Finset V) : Prop :=
  ∀ i, (∑ j ∈ T i, w j * mass w (extSet D T i \ outN D j)) ≤ 10 * δ ^ 6

structure Traps (_F : Frame D w b δ d) (T : V → Finset V) : Prop where
  large : ∀ i, mass w ((T i).filter fun j => 121 / 1000 ≤ mass w (T j)) ≤ δ
  trap : ∀ (i : V) (P : Finset V),
    (∑ j ∈ T i, w j * mass w (reached D j (T j) ∩ P)) ≤ mass w (T i ∩ P) + δ

def Pivot (_F : Frame D w b δ d) (T : V → Finset V) : Prop :=
  ∀ (i : V) (P : Finset V), 259 / 1000 ≤ mass w (inN D i) →
    (∀ j ∈ P, mass w (inN D j) ≤ 262 / 1000) →
    mass w (reached D i (T i) ∩ P) ≤ 168 / 1000

end
end LeanCH.DirectCapstone.PathPrune.Separation
