import checkpoints.direct_capstone.DirectCH.PositiveChains
import checkpoints.direct_capstone.DirectCH.DisjointClosure

/-! # The first three successors at a cubic root -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {q : ℕ} {x h t j A B b : V}

/-- Data retained at a tight chain of length zero. -/
structure Cubic (D : V → V → Prop) [DecidableRel D] (q : ℕ) (x : V) : Prop where
  hq : 3 ≤ q
  free : IsQFree D q
  sat : ShortReturnComplete D q
  sep : ∀ u v, u ≠ v → ∃ z, D u z ∧ ¬ D v z
  rev : ∀ u v, u ≠ v → ∃ z, D z u ∧ ¬ D z v
  meet : ∀ C E : Fin (q + 1) → V, CycleContacts.Ring D C → CycleContacts.Ring D E →
    (∀ i k, C i ≠ E k) → False
  deg : (outN D x).card = 3
  last : (inN D x).card = 2
  width : ∀ i, 1 < i → i ≤ q → (cycleLayer D q x i).card = 2
  all : ∀ u, ∃ i ≤ q, u ∈ cycleLayer D q x i

/-- The only first layer that survives the switches. A penultimate
vertex points to the start of the path h → t → j. -/
structure Fork (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (x h t j A B b : V) : Prop extends Cubic D q x where
  heads : outN D x = {h, t, j}
  ht : D h t
  tj : D t j
  hA : D h A
  tA : D t A
  jB : D j B
  miss : ¬ D h j
  missB : ¬ D t B
  pair : cycleLayer D q x 2 = {A, B}
  ab : A ≠ B
  pen : b ∈ cycleLayer D q x (q - 1)
  bh : D b h
  viaB : hasWalk D (q - 3) B b
  top : ∀ v, D v x → ¬ D v h ∧ ¬ D v t

/-- At the opposite end, u → v is the horizontal arc, with
penultimate vertices b and p. -/
structure Ends (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (x h t j A B b p u v : V) : Prop extends Fork D q x h t j A B b where
  pb : p ≠ b
  uv : D u v
  ux : D u x
  vx : D v x
  bu : D b u
  pu : D p u
  pv : D p v
  vj : D v j
  notBV : ¬ D b v
  prev : cycleLayer D q x (q - 1) = {p, b}
  pred : inN D x = {u, v}
  viaA : hasWalk D (q - 3) A p
  jrow : outN D j = {B}
  vrow : outN D v = {x, j}

end CycleExterior
end
end LeanCH.DirectCapstone
