import checkpoints.direct_capstone.DirectCH.TransportPrime

/-! # First-band prices forced by proper-support minimality -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

open UnitLoads
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} {i j : V}

private lemma step_band (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    {k : V} (ij : D i j) (jk : D j k) (miss : ¬ D i k) : (i, k) ∈ band D q 1 := by
  have hq := P.hq
  obtain h | ⟨r, lt, walk⟩ := sat k i
  · exact (miss h).elim
  have rev : hasWalk D (q - 1) k i := by
    have eq : r = q - 1 := by
      by_contra no
      exact P.free (r + 2) (by omega) (by omega) i ⟨j, ij, k, jk, walk⟩
    exact eq ▸ walk
  exact in_band P.free (positions_mem.mpr ⟨le_rfl, by omega⟩) ⟨j, ij, k, jk, rfl⟩ rev

variable [Nonempty V]
open scoped Classical

/-- Use the same minimizing row inside S for the internal load and for
the external reach. All two-step targets outside the pivot row belong
to the first band, including at cutoffs greater than three. -/
theorem first_band_cut (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    {S : Finset V} (ne : S.Nonempty) (sub : S ⊆ outN D i) :
    let w := weights D q
    w i + (q - 1 : ℝ) * (∑ j ∈ S, w j) ≤
      q * cost (hasWalk D 1) (band D q 1) w i S := by
  intro w
  let u (x : V) := if x ∈ S then w x else 0
  have pw : ∀ i, 0 < w i := weights_positive P
  have nn (j) : 0 ≤ u j := by unfold u; split; exact (pw _).le; exact le_rfl
  have no : i ∉ S := fun e => isQFree_irrefl (by have := P.hq; omega) P.free i (mem_outN.mp (sub e))
  obtain ⟨k, ks⟩ := ne
  obtain ⟨x, xp, small⟩ := P.boundary u nn ⟨k, by simpa [u, ks] using pw k⟩
    ⟨i, by simp [u, no]⟩
  have xs : x ∈ S := by by_contra bad; simp [u, bad] at xp
  have total : (∑ j, u j) = ∑ j ∈ S, w j := by
    unfold u
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [total, show u x = w x from ite_eq_left xs] at small
  let R := targets (hasWalk D 1) (band D q 1) i S
  have cover : outN D x \ S ⊆ (outN D i \ S) ∪ R := by
    intro j hj
    obtain ⟨xj, js⟩ := mem_sdiff.mp hj
    by_cases seen : D i j
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_outN.mpr seen, js⟩)
    exact mem_union_right _ (mem_targets.mpr
      ⟨step_band P sat (mem_outN.mp (sub xs)) (mem_outN.mp xj) seen,
        x, xs, j, mem_outN.mp xj, rfl⟩)
  have outer : (∑ j ∈ outN D x \ S, w j) ≤
      (∑ j ∈ outN D i \ S, w j) + ∑ j ∈ R, w j := by
    apply (sum_le_sum_of_subset_of_nonneg cover (fun j _ _ => (pw j).le)).trans
    linarith only [show (∑ j ∈ (outN D i \ S) ∪ R, w j) + (∑ j ∈ (outN D i \ S) ∩ R, w j) =
      (∑ j ∈ outN D i \ S, w j) + ∑ j ∈ R, w j from sum_union_inter,
      sum_nonneg (s := (outN D i \ S) ∩ R) (f := w) (fun j _ => (pw j).le)]
  have split : (∑ j ∈ outN D x \ S, w j) + (∑ j ∈ outN D x, u j) =
      ∑ j ∈ outN D x, w j := by
    rw [sdiff_eq_filter, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ S <;> simp [u, h]
  have row (y) : w y + q * (∑ j ∈ outN D y, w j) - (∑ j, w j) = 1 := P.row_sum y
  change w i + _ ≤ (q : ℝ) * ∑ j ∈ R, w j
  linarith only [row i, row x, small, mul_le_mul_of_nonneg_left outer (Nat.cast_nonneg q),
    congrArg (fun z => (q : ℝ) * z) split, congrArg (fun z => (q : ℝ) * z) (sum_sdiff sub (f := w))]

def firstRate (D : V → V → Prop) [DecidableRel D] (q : ℕ) (i : V) :=
  ((q - 1 : ℝ) + weights D q i / (∑ k ∈ outN D i, weights D q k)) / q

theorem price_floor (P : ShiftFirst D q) (sat : ShortReturnComplete D q)
    {h : V → V → ℝ} (H : Prices (hasWalk D 1) (arrows D) (band D q 1)
      (weights D q) (weights D q) h) (ij : (i, j) ∈ arrows D) :
    firstRate D q i ≤ h i j := by
  let w := weights D q
  have pw : ∀ i, 0 < w i := weights_positive P
  obtain ⟨S, sub, js, rate⟩ := (H i).witness j (row_mem.mpr ij)
  have inside : S ⊆ outN D i := fun k hk => mem_outN.mpr (mem_arrows.mp (row_mem.mp (sub hk)))
  have low := first_band_cut P sat ⟨j, js⟩ inside
  have upper := rate S Subset.rfl
  rw [show S \ S = ∅ by simp, show cost (hasWalk D 1) (band D q 1) (weights D q) i ∅ = 0 by
    simp [cost, targets], sub_zero] at upper
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (by have := P.hq; omega)
  have sp : 0 < ∑ k ∈ S, w k := sum_pos (fun k _ => pw k) ⟨j, js⟩
  have le : (∑ k ∈ S, w k) ≤ ∑ k ∈ outN D i, w k :=
    sum_le_sum_of_subset_of_nonneg inside fun k _ _ => (pw k).le
  unfold firstRate
  rw [div_le_iff₀ qp]
  apply (add_le_add_right (div_le_div_of_nonneg_left (pw i).le sp le) _).trans
  rw [← le_sub_iff_add_le', div_le_iff₀ sp]
  dsimp only at low
  unfold w
  linarith only [low, mul_le_mul_of_nonneg_left upper qp.le]

end
end LeanCH.DirectCapstone.SquareRate
