import checkpoints.direct_capstone.DirectCH.SquareEnergy

/-! # Opposite pairs in a closed walk

In this file both roots are written in forward order. The lengths of
the two intervening paths may be different. They need only guarantee
that both diagonals belong to the specified mask.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

variable {G : V → V → Prop} {f : V × V → V × V → ℝ}

def flipSet (S : Finset (V × V)) := S.map (Equiv.prodComm V V).toEmbedding

omit [Fintype V] [DecidableEq V] in
lemma flip_mem : (i, j) ∈ flipSet S ↔ (j, i) ∈ S := mem_map_equiv

omit [Fintype V] [DecidableEq V] in
lemma flip_mass (u v : V → ℝ) (S : Finset (V × V)) :
    crossMass u v (flipSet S) = crossMass v u S := by
  rw [crossMass, crossMass, flipSet, sum_map]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def turned (f : V × V → V × V → ℝ) (x y : V × V) := f x y.swap

omit [Fintype V] [DecidableEq V] in
lemma left_turned (f : V × V → V × V → ℝ) (S : Finset (V × V)) :
    leftLoad (flipSet S) (turned f) = leftLoad S f := by
  funext e
  rw [leftLoad, flipSet, sum_map]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma right_turned (f : V × V → V × V → ℝ) (u v : V → ℝ) (S : Finset (V × V)) :
    errorCost (flipSet S) u v (rightLoad S (turned f)) = errorCost S v u (rightLoad S f) := by
  rw [errorCost, errorCost, flipSet, sum_map]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  change (u j * v i - rightLoad S f (i, j)) ^ 2 / (u j * v i) = _
  rw [mul_comm (u j)]

/-- The two roots e and t are separated by transitions from e to t
in D and back from t to e in G. -/
def Opposes (S : Finset (V × V)) (D G : V → V → Prop) (f : V × V → V × V → ℝ) : Prop :=
  ∀ e ∈ S, ∀ t ∈ S, 0 ≤ f e t ∧ (0 < f e t → D e.2 t.1 ∧ G t.2 e.1)

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
theorem Opposes.route (P : Opposes S D G f)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → D j k → G l i →
      (i, k) ∈ E ∧ (j, l) ∈ E) :
    Route D S (flipSet S) E (flipSet E) (turned f) := by
  constructor
  · exact fun e he ⟨_, _⟩ ht => (P e he _ (flip_mem.mp ht)).1
  · exact fun e he ⟨_, _⟩ ht p => ((P e he _ (flip_mem.mp ht)).2 p).1
  rintro ⟨i, j⟩ he ⟨l, k⟩ ht pos x y ix ly xy
  have back := ((P _ he _ (flip_mem.mp ht)).2 pos).2
  obtain ⟨a, b⟩ := diag i x y l ix (flip_mem.mp ly) xy back
  exact ⟨a, flip_mem.mpr b⟩

/-- Left requests are a_i v_j and right requests are u_k b_l.
The costs of their two diagonals have prices a_i u_k and v_j b_l. -/
theorem Opposes.bound (P : Opposes S D G f)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → D j k → G l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (pa : ∀ i, 0 < a i) (pv : ∀ j, 0 < v j) (pu : ∀ k, 0 < u k) (pb : ∀ l, 0 < b l) :
    crossMass a v S + crossMass u b S ≤ crossMass a u E + crossMass v b E +
      errorCost S a v (leftLoad S f) + errorCost S u b (rightLoad S f) := by
  have h := (P.route diag).error_bound pa pv pu pb
  rwa [flip_mass, flip_mass, left_turned, right_turned] at h

theorem Opposes.paired (P : Opposes S D G f)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → D j k → G l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (sym : ∀ e t, f e t = f t e) (pu : ∀ i, 0 < u i) (pv : ∀ j, 0 < v j) :
    2 * crossMass u v S ≤ pairMass u E + pairMass v E + 2 * errorCost S u v (leftLoad S f) := by
  have h := P.bound diag pu pv pu pv
  have r : rightLoad S f = leftLoad S f := by
    funext e
    exact sum_congr rfl fun t _ => sym t e
  rw [r, show crossMass u u E = pairMass u E from rfl,
    show crossMass v v E = pairMass v E from rfl] at h
  linarith only [h]

end
end LeanCH.DirectCapstone.SquareRate
