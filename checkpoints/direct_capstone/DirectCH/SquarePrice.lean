import checkpoints.direct_capstone.DirectCH.SquareRate

/-! # Reciprocal local prices on opposite sides of a rectangle

Use the outgoing price at one root and the incoming price at the
other. In their two witness sets, remove all sources joined by a
transition. Each side loses at least the other side's removed weight.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

variable {h g : V → V → ℝ}

def cost (D : V → V → Prop) [DecidableRel D] (E : Finset (V × V)) (u : V → ℝ)
    (i : V) (T : Finset V) := ∑ k ∈ targets D E i T, u k

def Prices (D : V → V → Prop) [DecidableRel D] (S E : Finset (V × V))
    (w u : V → ℝ) (h : V → V → ℝ) : Prop :=
  ∀ i, Rates (cost D E u i) w (rowSet S i) (h i)

theorem prices (D : V → V → Prop) [DecidableRel D] (S E : Finset (V × V))
    (pv : ∀ j, 0 < v j) (nu : ∀ j, 0 ≤ u j) :
    ∃ h, Prices D S E v u h := by
  have row (i) : ∃ f, Rates (cost D E u i) v (rowSet S i) f := by
    refine rates _ (by simp [cost, targets]) ?_ pv _
    intro T U sub
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nu j)
    intro k hk
    obtain ⟨g, j, hj, jk⟩ := mem_targets.mp hk
    exact mem_targets.mpr ⟨g, j, sub hj, jk⟩
  choose h hh using row
  exact ⟨h, hh⟩

theorem Prices.cap (H : Prices D S E v u h) (nu : ∀ j, 0 ≤ u j) (i : V) :
    (∑ j ∈ rowSet S i, v j * h i j) ≤ ∑ j ∈ rowSet E i, u j := by
  rw [(H i).total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => nu j)

/-- Removing X from the witness U loses every target in Y that
can be reached only through X. -/
private lemma loss (nu : ∀ j, 0 ≤ u j) {U X Y : Finset V}
    (own : ∀ y ∈ Y, (i, y) ∈ E ∧ ∃ x ∈ U, D x y)
    (all : ∀ x ∈ U, ∀ y ∈ Y, D x y → x ∈ X) :
    (∑ y ∈ Y, u y) ≤ cost D E u i U - cost D E u i (U \ X) := by
  have sub : targets D E i (U \ X) ⊆ targets D E i U := by
    intro z hz
    obtain ⟨a, x, hx, e⟩ := mem_targets.mp hz
    exact mem_targets.mpr ⟨a, x, (mem_sdiff.mp hx).1, e⟩
  rw [cost, cost, ← sum_sdiff_eq_sub sub]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nu j)
  intro y hy
  refine mem_sdiff.mpr ⟨mem_targets.mpr (own y hy), ?_⟩
  intro hit
  obtain ⟨_, x, tx, xy⟩ := mem_targets.mp hit
  obtain ⟨xu, xo⟩ := mem_sdiff.mp tx
  exact xo (all x xu y hy xy)

/-- Here R and F are written with the second root first, so a
right root is (l, k), and its gap is (l, j). -/
theorem reciprocal (pu : ∀ k, 0 < u k) (pv : ∀ j, 0 < v j)
    (H : Prices D S E v u h) (G : Prices (revAdj D) R F u v g)
    (close : ∀ x y, (i, x) ∈ S → (l, y) ∈ R → D x y → (i, y) ∈ E ∧ (l, x) ∈ F)
    (ij : (i, j) ∈ S) (lk : (l, k) ∈ R) (jk : D j k) :
    1 ≤ h i j * g l k := by
  obtain ⟨U, su, ju, hu⟩ := (H i).witness j (row_mem.mpr ij)
  obtain ⟨W, sw, kw, hw⟩ := (G l).witness k (row_mem.mpr lk)
  let X := U.filter fun x => ∃ y ∈ W, D x y
  let Y := W.filter fun y => ∃ x ∈ U, D x y
  have nx : X.Nonempty := ⟨j, mem_filter.mpr ⟨ju, k, kw, jk⟩⟩
  have px : 0 < ∑ x ∈ X, v x := sum_pos (fun x _ => pv x) nx
  have xy : (∑ y ∈ Y, u y) ≤ h i j * ∑ x ∈ X, v x := by
    apply le_trans _ (hu X (filter_subset _ _))
    refine loss (fun k => (pu k).le) ?_ ?_
    · intro y hy
      obtain ⟨yw, x, xu, a⟩ := mem_filter.mp hy
      exact ⟨(close x y (row_mem.mp (su xu)) (row_mem.mp (sw yw)) a).1, x, xu, a⟩
    intro x xu y hy a
    exact mem_filter.mpr ⟨xu, y, (mem_filter.mp hy).1, a⟩
  have yx : (∑ x ∈ X, v x) ≤ g l k * ∑ y ∈ Y, u y := by
    apply le_trans _ (hw Y (filter_subset _ _))
    refine loss (fun j => (pv j).le) ?_ ?_
    · intro x hx
      obtain ⟨xu, y, yw, a⟩ := mem_filter.mp hx
      exact ⟨(close x y (row_mem.mp (su xu)) (row_mem.mp (sw yw)) a).2, y, yw, a⟩
    intro y yw x hx a
    exact mem_filter.mpr ⟨yw, x, (mem_filter.mp hx).1, a⟩
  apply le_of_mul_le_mul_right _ px
  rw [one_mul, mul_comm (h i j), mul_assoc]
  exact yx.trans (mul_le_mul_of_nonneg_left xy ((G l).nn k))

end
end LeanCH.DirectCapstone.SquareRate
