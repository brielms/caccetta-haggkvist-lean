import checkpoints.direct_capstone.DirectCH.CrossOverlap

/-! # Discounted prices on the shared arcs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section


namespace CrossCut
variable {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : V → V → Prop} [DecidableRel P] [DecidableRel Q]
    {S E X Y U : Finset (V × V)} {w b c d a : V → ℝ}

theorem Best.priced_total (a : V → ℝ) (h : Best P S E w X b) :
    crossMass a w X = crossMass a w (ends P E X) + budget a b := by
  have row (i) : rowSet (ends P E X) i = targets P E i (rowSet X i) := by
    ext
    simp only [row_mem, mem_targets, mem_ends]
  rw [crossMass, crossMass, split_rows, split_rows, budget]
  simp only [row, ← mul_sum, h.tight, mul_add, sum_add_distrib]

/-- Use arbitrary nonnegative prices on one family and pay column
overloads at their ordinary target weights. -/
theorem priced_compare (na : ∀ i, 0 ≤ a i) (nn : ∀ i, 0 ≤ w i)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → P j k → Q l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (x : Best P S E w X b)
    (y : TwoPrices (revAdj P) (flipSet S) (flipSet E) w w c)
    (back : TwoPrices (revAdj Q) (flipSet X) E w a d) :
    pairMass w S + budget a b ≤ pairMass w E + budget w c + budget w d := by
  have corn (j i l k : V) (ij : (j, i) ∈ flipSet X) (kl : (l, k) ∈ flipSet S)
      (li : revAdj Q i l) (jk : revAdj P k j) :
      (j, l) ∈ E ∧ (i, k) ∈ ends P E X := by
    obtain ⟨a, z⟩ := diag i j k l (x.sub (flip_mem.mp ij)) (flip_mem.mp kl) jk li
    exact ⟨z, mem_ends.mpr ⟨a, j, flip_mem.mp ij, jk⟩⟩
  have le := bound nn na nn back y corn
  rw [flip_mass, flip_mass] at le
  change crossMass a w X + pairMass w S ≤ pairMass w E + crossMass a w (ends P E X) + budget w d + budget w c at le
  linarith only [le, x.priced_total a]

variable {Z W : Finset (V × V)} {f g : V → ℝ}

/-- The whole cost of using a decreased price can be checked on the
intersection alone. Both terms in the conclusion retain their labels. -/
theorem discount_bound (nn : ∀ i, 0 ≤ w i) (na : ∀ i, 0 ≤ a i) (low : ∀ i, a i ≤ w i)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → P j k → Q l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (x : Best P S E w X b)
    (y : TwoPrices (revAdj P) (flipSet S) (flipSet E) w w c)
    (v : Best (revAdj Q) (flipSet S) E w W g)
    (pay : TwoPrices (revAdj Q) (flipSet X ∩ W) E w a d) :
    pairMass w S + budget a b ≤ pairMass w E + budget w c + budget w d := by
  have sub : flipSet X ⊆ flipSet S := fun ⟨_, _⟩ h => flip_mem.mpr (x.sub (flip_mem.mp h))
  exact priced_compare na nn diag x y (v.discount low nn sub pay)

open UnitLoads
open scoped Classical
variable {D : V → V → Prop} [DecidableRel D] {q : ℕ} {C : Finset (V × V)}

/-- A deficit of at most d combined with the child bound yields
a multiplicative bound for every subset, including the empty set. -/
theorem first_discount [Nonempty V] (first : ShiftFirst D q) (sat : ShortReturnComplete D q)
    (sub : C ⊆ arrows D) (cap : TwoPrices (hasWalk D 1) C (band D q 1)
      (weights D q) (weights D q) d)
    (price : ∀ i j, (i, j) ∈ C →
      a j ≤ (1 - d i / (q * d i + weights D q i)) * weights D q j) :
    TwoPrices (hasWalk D 1) C (band D q 1) (weights D q) a (fun _ => 0) := by
  let w := weights D q
  intro i T st
  rw [add_zero]
  rcases T.eq_empty_or_nonempty with rfl | ne
  · simp [targets]
  have dn : 0 ≤ d i := by simpa [targets] using cap i ∅ (empty_subset _)
  have wi : 0 < w i := weights_positive first i
  have den : 0 < q * d i + w i := by positivity
  have le := sum_le_sum (s := T) fun j hj => price i j (row_mem.mp (st hj))
  rw [← mul_sum] at le
  apply le.trans
  have ins : T ⊆ outN D i :=
    fun j hj => mem_outN.mpr (mem_arrows.mp (sub (row_mem.mp (st hj))))
  let R := targets (hasWalk D 1) (band D q 1) i T
  have fl : w i + (q - 1 : ℝ) * (∑ j ∈ T, w j) ≤ q * ∑ k ∈ R, w k :=
    first_band_cut first sat ne ins
  have bnd : (∑ j ∈ T, w j) ≤ (∑ k ∈ R, w k) + d i := cap i T st
  change (1 - d i / (q * d i + w i)) * (∑ j ∈ T, w j) ≤ ∑ j ∈ R, w j
  rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ den]
  linarith only [mul_le_mul_of_nonneg_left fl dn, mul_le_mul_of_nonneg_left bnd wi.le]

end CrossCut

end
end LeanCH.DirectCapstone.SquareRate
