import checkpoints.direct_capstone.DirectCH.SuccessorCover
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Compression by real matrix rank

A singular principal submatrix admits a direction that preserves all
current row sums while decreasing or preserving the total vertex mass.
Move until a coordinate vanishes and discard all zero coordinates.
At the end the remaining principal submatrix has full rank.

This handles fractional overlapping blocks and signed factorizations.
Only an upper bound on each entry is needed.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.BlockCover
open Finset
open scoped Matrix
noncomputable section

variable {V : Type*}

/-- Restriction to the same vertices on both axes. -/
def principal (A : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  A.submatrix Subtype.val Subtype.val

private lemma direction (A : Matrix V V ℝ) {S : Finset V}
    (hr : (principal A S).rank ≠ S.card) :
    ∃ c : V → ℝ, 0 ≤ ∑ j ∈ S, c j ∧ (∃ j ∈ S, 0 < c j) ∧
      ∀ i ∈ S, ∑ j ∈ S, A i j * c j = 0 := by
  classical
  have dep : ¬ LinearIndependent ℝ (principal A S)ᵀ.row := by
    intro h
    apply hr
    simpa only [Matrix.rank_transpose, Fintype.card_coe] using h.rank_matrix
  obtain ⟨g, ker, a, ha⟩ := Fintype.not_linearIndependent_iff.mp dep
  have rows (i : S) : ∑ j : S, A i j * g j = 0 := by
    have h := congrFun ker i
    rw [Finset.sum_apply] at h
    change ∑ j : S, g j * A i j = 0 at h
    simpa only [mul_comm] using h
  let d := fun j => if h : j ∈ S then g ⟨j, h⟩ else 0
  have zero (i : V) (hi : i ∈ S) : ∑ j ∈ S, A i j * d j = 0 := by
    rw [← sum_coe_sort]
    simpa [d] using rows ⟨i, hi⟩
  have nz : d a ≠ 0 := by simpa [d] using ha
  have pos (c : V → ℝ) (hc : 0 ≤ ∑ j ∈ S, c j) (ne : c a ≠ 0) : ∃ j ∈ S, 0 < c j := by
    by_contra! hn
    exact ne ((sum_eq_zero_iff_of_nonpos hn).mp (le_antisymm (sum_nonpos hn) hc) a a.property)
  rcases le_total 0 (∑ j ∈ S, d j) with h | h
  · exact ⟨d, h, pos d h nz, zero⟩
  have h' : 0 ≤ ∑ j ∈ S, -d j := by simpa using h
  refine ⟨fun j => -d j, h', pos _ h' (neg_ne_zero.mpr nz), ?_⟩
  intro i hi
  simp only [mul_neg, sum_neg_distrib, zero i hi, neg_zero]


/-- Compress to a nonsingular principal submatrix without losing any
weighted row sum of a surviving vertex or spending extra mass. -/
theorem compress (A : Matrix V V ℝ) (S : Finset V) (hs : S.Nonempty) (w : V → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hr : ∀ i ∈ S, 0 < ∑ j ∈ S, A i j * w j) :
    ∃ T ⊆ S, T.Nonempty ∧ (principal A T).rank = T.card ∧
      ∃ v : V → ℝ, (∀ i ∈ T, 0 < v i) ∧ (∑ j ∈ T, v j) ≤ ∑ j ∈ S, w j ∧
        ∀ i ∈ T, ∑ j ∈ T, A i j * v j = ∑ j ∈ S, A i j * w j := by
  classical
  let good := fun T : Finset V => T.Nonempty ∧
    ∃ v : V → ℝ, (∀ i ∈ T, 0 < v i) ∧ (∑ j ∈ T, v j) ≤ ∑ j ∈ S, w j ∧
      ∀ i ∈ T, ∑ j ∈ T, A i j * v j = ∑ j ∈ S, A i j * w j
  have seed : (S.powerset.filter good).Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hs, w, hw, le_rfl, fun _ _ => rfl⟩⟩
  obtain ⟨T, hT, minT⟩ := exists_min_image _ Finset.card seed
  obtain ⟨sub, hne, v, hv, mass, rows⟩ := mem_filter.mp hT
  have ts := mem_powerset.mp sub
  refine ⟨T, ts, hne, ?_, v, hv, mass, rows⟩
  by_contra sing
  obtain ⟨c, hc, ⟨a, ha, ca⟩, vanish⟩ := direction A sing
  let P := T.filter (fun i => 0 < c i)
  have hp : P.Nonempty := ⟨a, mem_filter.mpr ⟨ha, ca⟩⟩
  obtain ⟨b, hb, best⟩ := exists_min_image P (fun i => v i / c i) hp
  obtain ⟨bt, cb⟩ := mem_filter.mp hb
  let t := v b / c b
  have ht : 0 < t := div_pos (hv b bt) cb
  let u := fun j => v j - t * c j
  have nn (j : V) (hj : j ∈ T) : 0 ≤ u j := by
    apply sub_nonneg.mpr
    by_cases pos : 0 < c j
    · exact (le_div_iff₀ pos).mp (best j (mem_filter.mpr ⟨hj, pos⟩))
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt pos)) (hv j hj).le
  have ub : u b = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ cb.ne').symm
  let U := T.filter (fun j => 0 < u j)
  have ut : U ⊆ T := filter_subset _ _
  have lt : U.card < T.card := by
    apply card_lt_card
    refine ⟨ut, fun tu => ?_⟩
    exact (lt_irrefl 0) ((mem_filter.mp (tu bt)).2.trans_eq ub)
  have same (f : V → ℝ) (fz : ∀ j, u j = 0 → f j = 0) :
      ∑ j ∈ U, f j = ∑ j ∈ T, f j := by
    apply sum_subset ut
    intro j hj out
    exact fz j ((nn j hj).eq_or_lt.resolve_right
      (fun pos => out (mem_filter.mpr ⟨hj, pos⟩))).symm
  have keep (i : V) (hi : i ∈ T) : ∑ j ∈ U, A i j * u j = ∑ j ∈ S, A i j * w j := by
    rw [same _ (fun j hj => by rw [hj, mul_zero])]
    calc
      _ = (∑ j ∈ T, A i j * v j) - t * ∑ j ∈ T, A i j * c j := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl (fun j _ => by unfold u; ring)
      _ = _ := by rw [rows i hi, vanish i hi, mul_zero, sub_zero]
  have une : U.Nonempty := by
    by_contra hem
    have h := hr a (ts ha)
    rw [← keep a ha, not_nonempty_iff_eq_empty.mp hem, sum_empty] at h
    exact (lt_irrefl _) h
  have cost : ∑ j ∈ U, u j ≤ ∑ j ∈ S, w j := by
    rw [same _ (fun _ h => h)]
    simp only [u, sum_sub_distrib, ← mul_sum]
    exact le_trans (sub_le_self _ (mul_nonneg ht.le hc)) mass
  exact (not_lt_of_ge (minT U (mem_filter.mpr ⟨mem_powerset.mpr (ut.trans ts), une, u,
    fun _ hj => (mem_filter.mp hj).2, cost, fun i hi => keep i (ut hi)⟩))) lt


/-- One-sided CH for a signed minorant. Only the orders of nonsingular
principal submatrices are bounded. The diagonal may use strictly less
than the vertex's own contribution to the weighted inequality. -/
theorem low_row [Fintype V] [Nonempty V] {D : V → V → Prop} [DecidableRel D]
    {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q) (A : Matrix V V ℝ)
    (off : ∀ i j, i ≠ j → A i j ≤ adjMat D i j)
    (diag : ∀ i, (q : ℝ) * A i i < 1)
    (small : ∀ S : Finset V, (principal A S).rank = S.card → S.card ≤ 2 * q + 2)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ i, (q : ℝ) * (∑ j, A i j * w j) < ∑ j, w j := by
  classical
  by_contra! bad
  have total := sum_pos (s := univ) (fun i _ => hw i) univ_nonempty
  have pos (i : V) (_ : i ∈ univ) : 0 < ∑ j, A i j * w j :=
    pos_of_mul_pos_right (total.trans_le (bad i)) (by positivity)
  obtain ⟨S, _, hs, rank, v, hv, mass, rows⟩ :=
    compress A univ univ_nonempty w (fun i _ => hw i) pos
  let _ : Nonempty S := hs.to_subtype
  let E : S → S → Prop := fun i j => D i j
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (D i j))
  have free : IsQFree E q := isQFree_subtype hf (fun i => i ∈ S)
  have size : Fintype.card S ≤ 2 * q + 2 := by simpa using small S rank
  obtain ⟨i, hi⟩ :=
    weighted_vertex_le_twice_add_two hq free size (fun j => v j) (fun j => hv j j.property)
  let rhs := fun j : S => (if i = j then v j else 0) + (q : ℝ) * (if E i j then v j else 0)
  have strict : (q : ℝ) * (A i i * v i) < rhs i := by
    have h := mul_lt_mul_of_pos_right (diag i) (hv i i.property)
    simpa [rhs, isQFree_irrefl (by omega) free i, mul_assoc] using h
  have cmp (j : S) : (q : ℝ) * (A i j * v j) ≤ rhs j := by
    by_cases e : i = j
    · subst j
      exact strict.le
    have he : i.val ≠ j.val := fun h => e (Subtype.ext h)
    have h := mul_le_mul_of_nonneg_right (off i j he) (hv j j.property).le
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    simp [rhs, e, adjMat, E, ite_mul]
  have slt : (q : ℝ) * (∑ j : S, A i j * v j) < ∑ j : S, rhs j := by
    rw [mul_sum]
    exact sum_lt_sum (fun j _ => cmp j) ⟨i, mem_univ _, strict⟩
  have eq : ∑ j : S, rhs j = v i + (q : ℝ) * ∑ j ∈ outN E i, v j := by
    simp [rhs, sum_add_distrib, mul_sum, outN, sum_filter]
  rw [eq, sum_coe_sort S (fun j => A i j * v j), rows i i.property] at slt
  rw [sum_coe_sort S v] at hi
  exact (not_lt_of_ge (bad i)) (slt.trans_le (hi.trans mass))


end
end LeanCH.DirectCapstone.BlockCover

namespace LeanCH.DirectCapstone
noncomputable section
open Finset

variable {G : CH.Digraph} {n r : ℕ}

private lemma ceiling_capacity (n : ℕ) (hr : 0 < r) : n ≤ CH.ceilDiv n r * r := by
  unfold CH.ceilDiv
  have h := Nat.div_add_mod (n + r - 1) r
  rw [mul_comm] at h
  have := Nat.mod_lt (n + r - 1) hr
  omega

/-- A matrix certificate for literal CH. Entries may be negative, rows
need only reach the fractional threshold, and principal rank suffices. -/
theorem literal_CH_of_small_principal_rank
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (off : ∀ i j, i ≠ j → A i j ≤ adjMat (chAdj G n) i j)
    (diag : ∀ i, (CH.ceilDiv n r : ℝ) * A i i < 1)
    (rows : ∀ i, (n : ℝ) ≤ (CH.ceilDiv n r : ℝ) * ∑ j, A i j)
    (small : ∀ S : Finset (Fin n), (BlockCover.principal A S).rank = S.card →
      S.card ≤ 2 * CH.ceilDiv n r + 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases hle : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra hno
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := BlockCover.low_row hq (ch_noCycle_to_isQFree hloop hno) A off diag
    small (fun _ => 1) (fun _ => zero_lt_one)
  exact (not_lt_of_ge (rows i)) (by simpa using hi)

/-- The ordinary real rank of any lower approximation to the adjacency
matrix gives a sufficient cutoff, with no restriction on graph order. -/
theorem literal_CH_of_small_rank
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (dom : ∀ i j, A i j ≤ adjMat (chAdj G n) i j)
    (rows : ∀ i, (r : ℝ) ≤ ∑ j, A i j)
    (small : A.rank ≤ 2 * CH.ceilDiv n r + 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH_of_small_principal_rank hn hr hloop hmin A (fun i j _ => dom i j)
  · intro i
    have nonpos : A i i ≤ 0 := by
      simpa [adjMat, chAdj, hloop i i.isLt] using dom i i
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) nonpos) zero_lt_one
  · intro i
    have cap := ceiling_capacity n hr
    exact le_trans (by exact_mod_cast cap : (n : ℝ) ≤ (CH.ceilDiv n r : ℝ) * r)
      (mul_le_mul_of_nonneg_left (rows i) (by positivity))
  intro S full
  rw [← full]
  exact le_trans (Matrix.rank_submatrix_le A _ _) small

/-- Overlapping weighted rectangles may share both tails and heads.
Only their total contribution on each pair must be bounded by adjacency.
In particular no individual rectangle needs to furnish r successors. -/
theorem literal_CH_of_fractional_blocks
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    {I : Type*} [Fintype I] (U : Matrix (Fin n) I ℝ) (W : Matrix I (Fin n) ℝ)
    (dom : ∀ x y, ∑ i, U x i * W i y ≤ adjMat (chAdj G n) x y)
    (rows : ∀ x, (r : ℝ) ≤ ∑ i, U x i * ∑ y, W i y)
    (small : Fintype.card I ≤ 2 * CH.ceilDiv n r + 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH_of_small_rank hn hr hloop hmin (U * W) ?_ ?_ ?_
  · simpa only [Matrix.mul_apply] using dom
  · intro x
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simpa only [mul_sum] using rows x
  exact (Matrix.rank_mul_le_left U W).trans (U.rank_le_card_width.trans small)


/-- Full principal rank forces a permutation supported on nonzero entries,
hence a collection of disjoint directed cycles covering the subset. -/
theorem BlockCover.permutation_of_full {V : Type*} (A : Matrix V V ℝ) (S : Finset V)
    (full : (BlockCover.principal A S).rank = S.card) :
    ∃ p : Equiv.Perm S, ∀ i : S, A i (p i) ≠ 0 := by
  classical
  let M := BlockCover.principal A S
  have onto : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [Fintype.card_coe]; exact full)
  obtain ⟨_, right⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  have nz := Matrix.det_ne_zero_of_right_inverse right
  by_contra! missing
  apply nz
  rw [Matrix.det_apply]
  refine sum_eq_zero fun p _ => ?_
  obtain ⟨i, hi⟩ := missing p.symm
  have bad : M (p (p.symm i)) (p.symm i) = 0 := by
    rw [Equiv.apply_symm_apply]
    exact hi
  have hz : ∏ k : S, M (p k) k = 0 := prod_eq_zero (mem_univ (p.symm i)) bad
  rw [hz, smul_zero]

/-- Literal CH if every family of vertex-disjoint directed cycles covers
at most 2q + 2 vertices. A permutation on the union records its cycles. -/
theorem literal_CH_of_small_cycle_packing
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (pack : ∀ (S : Finset (Fin n)) (p : Equiv.Perm S),
      (∀ i : S, chAdj G n i (p i)) → S.card ≤ 2 * CH.ceilDiv n r + 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  let A := Matrix.of (adjMat (chAdj G n))
  apply literal_CH_of_small_principal_rank hn hr hloop hmin A (fun _ _ _ => le_rfl)
  · intro i
    simp [A, adjMat, chAdj, hloop i i.isLt]
  · intro i
    have cap := ceiling_capacity n hr
    have deg := le_trans cap (Nat.mul_le_mul_left _ (ch_minOutdeg_to_finset_card hmin i))
    have count : ∑ j, A i j = ((outN (chAdj G n) i).card : ℝ) := by
      simp [A, adjMat, outN]
    rw [count]
    exact_mod_cast deg
  intro S full
  obtain ⟨p, hp⟩ := BlockCover.permutation_of_full A S full
  apply pack S p
  intro i
  by_contra missing
  exact hp i (by simp [A, adjMat, missing])

end

end LeanCH.DirectCapstone
