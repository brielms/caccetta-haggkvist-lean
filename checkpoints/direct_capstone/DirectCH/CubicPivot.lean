import checkpoints.direct_capstone.DirectCH.CubicFrame

/-! # Three forbidden sets at a selected pivot -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

namespace Pivot

omit [Fintype V] [DecidableEq V] in
private lemma mono (nn : ∀ j, 0 ≤ w j) {S U : Finset V} (sub : S ⊆ U) :
    mass w S ≤ mass w U :=
  sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn j)

omit [Fintype V] [DecidableEq V] in
private lemma nonneg (nn : ∀ j, 0 ≤ w j) (S : Finset V) : 0 ≤ mass w S :=
  sum_nonneg (fun j _ => nn j)

private lemma swap (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (U Z : Finset V) :
    (∑ j ∈ U, w j * mass w (outN D j ∩ Z)) =
    ∑ k ∈ Z, w k * mass w (inN D k ∩ U) := by
  have out (j) : outN D j ∩ Z = Z.filter (D j) := by ext k; simp [and_comm, mem_outN]
  have inc (k) : inN D k ∩ U = U.filter (fun j => D j k) := by ext j; simp [and_comm, mem_inN]
  simp only [mass, out, inc, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by
    by_cases h : D j k <;> simp [h, mul_comm]

/-- Charge the missing arcs from the selected heads to any portion of the exterior. -/
private lemma missed (F : Frame D w b δ d) (area : Area F T) (i : V) (Z : Finset V)
    (sub : Z ⊆ extSet D T i) :
    (∑ k ∈ Z, w k * mass w (T i \ inN D k)) ≤ 10 * δ ^ 6 := by
  have turn : (∑ k ∈ Z, w k * mass w (T i \ inN D k)) =
      ∑ j ∈ T i, w j * mass w (Z \ outN D j) := by
    have diff (U S : Finset V) : mass w (U \ S) = mass w U - mass w (S ∩ U) := by
      unfold mass
      rw [inter_comm S U]
      linarith only [sum_inter_add_sum_sdiff U S w]
    simp only [diff, mul_sub, sum_sub_distrib, ← sum_mul, ← swap D w (T i) Z]
    unfold mass
    ring
  rw [turn]
  refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (F.nn j)) (area i)
  exact mono F.nn fun k hk => mem_sdiff.mpr ⟨sub (mem_sdiff.mp hk).1, (mem_sdiff.mp hk).2⟩

private lemma incoming (F : Frame D w b δ d) (area : Area F T) (i : V) (K Z : Finset V)
    (sub : Z ⊆ extSet D T i) (dis : Disjoint K (T i))
    (hi : ∀ j ∈ Z, mass w (inN D j) ≤ 262 / 1000) :
    (∑ k ∈ K, w k * mass w (outN D k ∩ Z)) ≤
      mass w Z * (262 / 1000 - mass w (T i)) + 10 * δ ^ 6 := by
  have each (j) (hj : j ∈ Z) : mass w (inN D j ∩ K) ≤
      (262 / 1000 - mass w (T i)) + mass w (T i \ inN D j) := by
    have dis' : Disjoint (inN D j ∩ K) (T i ∩ inN D j) :=
      dis.mono (inter_subset_right) (inter_subset_left)
    have bd := (mono F.nn (union_subset (inter_subset_left (s₁ := inN D j) (s₂ := K))
      (inter_subset_right (s₁ := T i) (s₂ := inN D j)))).trans (hi j hj)
    unfold mass at bd ⊢
    rw [sum_union dis'] at bd
    linarith only [bd, sum_inter_add_sum_sdiff (T i) (inN D j) w]
  rw [swap]
  have le := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (each j hj) (F.nn j)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at le
  exact le.trans (add_le_add_right (missed F area i Z sub) _)

/-- Each successor either misses a substantial part of the selected
heads as parents, or must send substantial mass to the tested gaps. -/
private lemma charge (F : Frame D w b δ d) (sel : Selected F T)
    (i k : V) (Z : Finset V) (ik : D i k) (sub : Z ⊆ reached D i (T i))
    (deg : 341 / 1000 ≤ d) (hi : 259 / 1000 ≤ mass w (inN D i))
    (lo : 255 / 1000 ≤ mass w (T i)) (hz : 168 / 1000 ≤ mass w Z)
    (cap : mass w (reached D i (T i)) ≤ 175 / 1000) :
    22 / 1000 ≤ mass w (outN D k ∩ Z) + mass w (T i \ inN D k) := by
  by_cases h : ∃ j ∈ T i, D k j
  · obtain ⟨j, hj, kj⟩ := h
    have sb : outN D j ∩ T i ⊆ T i \ inN D k := by
      intro a ha
      obtain ⟨ja, at'⟩ := mem_inter.mp ha
      exact mem_sdiff.mpr ⟨at', fun ak => isQFree_no_tri le_rfl F.free kj
        (mem_outN.mp ja) (mem_inN.mp ak)⟩
    have e := leave_mass F.free F.nn (sel.sub i) hj
    change mass w (outN D j) + mass w (T i) ≤ mass w (outN D j ∩ T i) +
      mass w (outN D i) + mass w (reached D i (T i)) at e
    rw [F.reg, F.reg] at e
    linarith only [e, lo, cap, mono F.nn sb, nonneg F.nn (outN D k ∩ Z)]
  have ti : Disjoint (T i) (inN D i) := disjoint_left.mpr fun _ tj ji =>
    isQFree_asym (by decide) F.free (mem_outN.mp (sel.sub i tj)) (mem_inN.mp ji)
  have tk : Disjoint (T i ∪ inN D i) (outN D k) := by
    refine disjoint_left.mpr fun j hj kj => ?_
    rcases mem_union.mp hj with tj | ji
    · exact h ⟨j, tj, mem_outN.mp kj⟩
    exact isQFree_no_tri le_rfl F.free ik (mem_outN.mp kj) (mem_inN.mp ji)
  have tz : Disjoint ((T i ∪ inN D i) ∪ outN D k) (Z \ outN D k) := by
    refine disjoint_left.mpr fun j hj mem => ?_
    obtain ⟨zj, nk⟩ := mem_sdiff.mp mem
    obtain ⟨_, no, back⟩ := mem_gaps.mp (reach_mem.mp (sub zj)).1
    rcases mem_union.mp hj with first | last
    · exact (mem_union.mp first).elim (fun tj => no (mem_outN.mp (sel.sub i tj)))
        (fun ji => back (mem_inN.mp ji))
    exact nk last
  have bound := mono F.nn (subset_univ (((T i ∪ inN D i) ∪ outN D k) ∪ (Z \ outN D k)))
  unfold mass at bound
  rw [sum_union tz, sum_union tk, sum_union ti, F.total] at bound
  have reg := F.reg k
  have nn := nonneg F.nn (T i \ inN D k)
  unfold mass at reg nn hi lo hz ⊢
  rw [inter_comm]
  linarith only [bound, reg, hi, lo, hz, nn, deg, sum_inter_add_sum_sdiff Z (outN D k) w]

end Pivot

open Pivot

/-- Low indegrees on the tested set limit how much of it can be
reached through a selected row of nearly typical indegree. -/
theorem pivot (F : Frame D w b δ d) (sel : Selected F T) (area : Area F T) :
    Pivot F T := by
  intro i P hi hp
  let Z := reached D i (T i) ∩ P
  let K := outN D i \ T i
  by_contra! bad
  have hz : 168 / 1000 ≤ mass w Z := bad.le
  have rz : Z ⊆ reached D i (T i) := inter_subset_left
  have ez : Z ⊆ extSet D T i := fun j hj => mem_union_right _ (rz hj)
  have ek : K ⊆ extSet D T i := fun j hj => mem_union_left _ hj
  have dis : Disjoint K (T i) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have bd := incoming F area i K Z ez dis (fun j hj => hp j (mem_inter.mp hj).2)
  have tiny (n : ℕ) (hn : 1 ≤ n) : δ ^ n ≤ 1 / 1000000 := by
    have h : δ ≤ 1 := by linarith only [F.small]
    simpa using (pow_le_pow_of_le_one F.dp.le h hn).trans (by simpa using F.small :
      δ ^ 1 ≤ 1 / 1000000)
  have deg : 341 / 1000 ≤ d := by linarith only [F.near, F.blo, tiny 16 (by decide)]
  have sel' : mass w (reached D i (T i)) ≤ 658 / 1000 * mass w (T i) + 1 / 1000000 := by
    linarith only [sel.upper i, tiny 6 (by decide),
      mul_le_mul_of_nonneg_right F.blo (nonneg F.nn (T i))]
  have lo : 255 / 1000 ≤ mass w (T i) := by
    linarith only [hz, mono F.nn rz, sel']
  have upper : mass w (T i) ≤ 264 / 1000 := by
    by_contra! large
    have h := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr large.le)
    have nz : 0 ≤ ∑ k ∈ K, w k * mass w (outN D k ∩ Z) :=
      sum_nonneg fun k _ => mul_nonneg (F.nn k) (nonneg F.nn _)
    linarith only [bd, h, hz, nz, large, tiny 6 (by decide)]
  have cap : mass w (reached D i (T i)) ≤ 175 / 1000 := by
    linarith only [sel', upper]
  have kl : 77 / 1000 ≤ mass w K := by
    have reg := F.reg i
    unfold K mass
    unfold mass at reg upper
    linarith only [reg, deg, upper, sum_sdiff (f := w) (sel.sub i)]
  have paid := sum_le_sum (s := K) fun k hk =>
    mul_le_mul_of_nonneg_left (Pivot.charge F sel i k Z (mem_outN.mp (mem_sdiff.mp hk).1)
      rz deg hi lo hz cap) (F.nn k)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at paid
  have cost := mul_le_mul_of_nonneg_left lo (nonneg F.nn Z)
  have zu := (mono F.nn rz).trans cap
  change 77 / 1000 ≤ ∑ k ∈ K, w k at kl
  linarith only [kl, paid, bd, missed F area i K ek, tiny 6 (by decide), cost, zu]

end
end LeanCH.DirectCapstone.PathPrune.Separation
