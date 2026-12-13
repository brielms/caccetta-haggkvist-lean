import checkpoints.direct_capstone.DirectCH.PathReserve

/-! # One shared capacity for two opposite returns -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {X Y U W : Finset (V × V)}
    {w : V → ℝ}

/-- A row demand is only made on unused arcs. Each side has a
private allowance b. The other allowance p is attached to a gap. -/
def ReservedRows (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (X : Finset (V × V))
    (b : V → ℝ) (p : V × V → ℝ) : Prop :=
  ∀ i, ∀ T ⊆ rowSet (arrows D \ charge D X) i,
    w i * (∑ j ∈ T, w j) ≤ w i * (∑ j ∈ reached D i T, w j) +
      w i * b i + ∑ j ∈ reached D i T, p (i,j)

variable {b d : V → ℝ} {p : V × V → ℝ}

theorem ReservedRows.bound (h : ReservedRows D w X b p)
    (su : U ⊆ arrows D \ charge D X) :
    deficit D w U ≤ budget w b + ∑ z ∈ second D U, p z := by
  have s (i : V) : rowSet U i ⊆ rowSet (arrows D \ charge D X) i :=
    fun _ t => row_mem.mpr (su (row_mem.mp t))
  have rows (i : V) : rowSet (second D U) i = reached D i (rowSet U i) := by
    ext j
    simp only [row_mem, mem_second, reach_mem]
  have total : (∑ z ∈ second D U, p z) =
      ∑ i, ∑ j ∈ rowSet (second D U) i, p (i,j) := by
    rw [← univ_inter (second D U), ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
    simp only [rowSet, sum_filter, mem_filter, mem_univ, true_and]
  have allRows := sum_le_sum (s := univ) fun i _ => h i _ (s i)
  simp only [sum_add_distrib] at allRows
  rw [deficit, pair_rows, pair_rows, budget, total]
  simp_rw [rows]
  linarith only [allRows]

lemma shared (nn : ∀ z, 0 ≤ p z) (sep : separate (second D U) (second D W)) :
    (∑ z ∈ second D U, p z) + (∑ z ∈ second D W, p z.swap) ≤
      ∑ z ∈ gaps D, p z := by
  let f := (Equiv.prodComm V V).toEmbedding
  have rev : (second D W).map f ⊆ gaps D := by
    intro z hz
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_map.mp hz
    obtain ⟨ne, a, e⟩ := mem_gaps.mp (second_subset h)
    exact mem_gaps.mpr ⟨ne.symm, e, a⟩
  have dis : Disjoint (second D U) ((second D W).map f) := by
    refine disjoint_left.mpr ?_
    intro z h hz
    obtain ⟨⟨i,j⟩, a, rfl⟩ := mem_map.mp hz
    exact sep j i h a
  have s := sum_le_sum_of_subset_of_nonneg (union_subset (second_subset (U := U)) rev)
    (fun z _ _ => nn z)
  rw [sum_union dis, sum_map] at s
  exact s

/-- Combined inequality. A unit put on (i,j) may pay for reaching
j from i on the first side, or i from j on the second side. -/
theorem reserve_bound (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y)
    (np : ∀ z, 0 ≤ p z) (l : ReservedRows D w X b p)
    (r : ReservedRows D w Y d fun z => p z.swap) :
    2 * (pairMass w (arrows D) - pairMass w (gaps D)) + saving D w X + saving D w Y ≤
      budget w b + budget w d + ∑ z ∈ gaps D, p z := by
  obtain ⟨U, W, ok, bound⟩ := Copies.reserved hf nn sx sy sep
  have sr := r.bound ok.right
  linarith only [bound, l.bound ok.left, sr, shared np ok.apart]

def Backed (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ X Y b d p, X ⊆ gaps D ∧ Y ⊆ gaps D ∧ separate X Y ∧ (∀ z, 0 ≤ p z) ∧
    ReservedRows D w X b p ∧ ReservedRows D w Y d (fun z => p z.swap) ∧
    budget w b + budget w d + (∑ z ∈ gaps D, p z) ≤ saving D w X + saving D w Y

theorem Paid.backed (pay : Paid D w) (nn : ∀ i, 0 ≤ w i) : Backed D w := by
  obtain ⟨b, X, Y, h, sx, sy, sep, ok⟩ := pay
  have same (Z) : ReservedRows D w Z b (fun _ => 0) := by
    intro i S st
    have sub : S ⊆ outN D i :=
      fun _ q => mem_outN.mpr (mem_arrows.mp (mem_sdiff.mp (row_mem.mp (st q))).1)
    simpa only [sum_const_zero, add_zero, mul_add] using
      mul_le_mul_of_nonneg_left (h i _ sub) (nn i)
  refine ⟨X, Y, b, b, fun _ => 0, sx, sy, sep, fun _ => le_rfl, same X, same Y, ?_⟩
  rw [sum_const_zero]
  linarith only [ok]

theorem Backed.small (h : Backed D w) (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) :
    pairMass w (arrows D) ≤ pairMass w (gaps D) := by
  obtain ⟨_, _, _, _, _, sx, sy, sep, np, l, r, cost⟩ := h
  linarith only [reserve_bound hf nn sx sy sep np l r, cost]

end
end LeanCH.DirectCapstone.PathPrune
