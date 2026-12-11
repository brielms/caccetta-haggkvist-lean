import checkpoints.direct_capstone.DirectCH.PriorCutoff

/-! # Rigidity of equality at a smaller cutoff

The integer matrix I + kB has determinant congruent to one modulo k.
For k ≥ 2 this supplies a zero-sum perturbation with prescribed effects
on every row except one. A positive weighting with no strict witness
at a smaller cutoff must therefore give equality at every row.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
open scoped Matrix
noncomputable section

variable {V : Type*} [Fintype V] {q m k : ℕ} {D : V → V → Prop} [DecidableRel D]

/-- Reduction modulo k proves invertibility over the reals. -/
theorem integer_shift [DecidableEq V] (hk : 2 ≤ k) (B : Matrix V V ℤ) :
    IsUnit (1 + (k : ℝ) • (Int.castRingHom ℝ).mapMatrix B) := by
  let _ : Fact (1 < k) := ⟨hk⟩
  let M := (1 : Matrix V V ℤ) + (k : ℤ) • B
  have entry (i j) : M i j = (if i = j then (1 : ℤ) else 0) + (k : ℤ) * B i j := by
    rw [show M = (1 : Matrix V V ℤ) + (k : ℤ) • B from rfl, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have red : (Int.castRingHom (ZMod k)).mapMatrix M = 1 := by
    ext i j
    change (M i j : ZMod k) = _
    simp [entry, Matrix.one_apply]
  have nz : M.det ≠ 0 := by
    intro h
    have hm := (Int.castRingHom (ZMod k)).map_det M
    rw [red, Matrix.det_one, h, map_zero] at hm
    exact zero_ne_one hm
  have lift : (Int.castRingHom ℝ).mapMatrix M =
      1 + (k : ℝ) • (Int.castRingHom ℝ).mapMatrix B := by
    ext i j
    change (M i j : ℝ) = _
    simp [entry, Matrix.one_apply, RingHom.mapMatrix_apply]
  rw [← lift, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  change (M.det : ℝ) ≠ 0
  exact_mod_cast nz

/-- One row can absorb the entire change of total mass. The prescribed
gains at all other rows can be arbitrary real numbers. -/
theorem prescribe_except (hk : 2 ≤ k) (D : V → V → Prop) [DecidableRel D] (v : V)
    (g : V → ℝ) :
    ∃ c : V → ℝ, (∑ j, c j) = 0 ∧
      ∀ i, i ≠ v → c i + (k : ℝ) * (∑ j ∈ outN D i, c j) = g i := by
  classical
  let B : Matrix V V ℤ := Matrix.of fun i j =>
    (if D i j then 1 else 0) - (if D i v then 1 else 0)
  obtain ⟨d, hd⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (integer_shift hk B) g
  let c := fun j => d j - if j = v then ∑ l, d l else 0
  refine ⟨c, by simp [c, sum_sub_distrib], fun i iv => ?_⟩
  have mv := congrFun hd i
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at mv
  have eq : ((Int.castRingHom ℝ).mapMatrix B *ᵥ d) i = ∑ j ∈ outN D i, c j := by
    change ∑ j, (Int.castRingHom ℝ) (B i j) * d j = _
    rw [← matVec_adjMat_eq_outN, matVec]
    simp only [B, Matrix.of_apply, map_sub, apply_ite (Int.castRingHom ℝ), map_one, map_zero,
      sub_mul, sum_sub_distrib, c, mul_sub, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, ← mul_sum, adjMat]
  rw [eq] at mv
  simpa only [c, ite_eq_right iv, sub_zero] using mv

/-- At a smaller cutoff any weak violation at every vertex forces
simultaneous equality. -/
theorem Prior.rigidity [Nonempty V] (prior : Prior q m) (hk : 2 ≤ k) (lt : k < q)
    (hf : IsQFree D k) (w : V → ℝ) (pos : ∀ i, 0 < w i)
    (weak : ∀ i, (∑ j, w j) ≤ w i + (k : ℝ) * ∑ j ∈ outN D i, w j) :
    ∀ i, w i + (k : ℝ) * (∑ j ∈ outN D i, w j) = ∑ j, w j := by
  classical
  intro v
  by_contra ne
  let gap := w v + (k : ℝ) * (∑ j ∈ outN D v, w j) - ∑ j, w j
  have hp : 0 < gap := sub_pos.mpr (lt_of_le_of_ne' (weak v) ne)
  obtain ⟨c, zero, inc⟩ := prescribe_except hk D v (fun _ => 1)
  let f := fun i => c i + (k : ℝ) * ∑ j ∈ outN D i, c j
  obtain ⟨z, _, high⟩ := exists_max_image univ (fun i => -c i / w i) univ_nonempty
  let s := max (max 0 (-c z / w z)) (-f v / gap) + 1
  have first : max 0 (-c z / w z) < s := (le_max_left _ _).trans_lt (lt_add_one _)
  have second : -f v / gap < s := (le_max_right _ _).trans_lt (lt_add_one _)
  have hs := (le_max_left _ _).trans_lt first
  have hw (i : V) : 0 < s * w i + c i := by
    have h := (high i (mem_univ i)).trans_lt ((le_max_right _ _).trans_lt first)
    linarith only [(div_lt_iff₀ (pos i)).mp h]
  obtain ⟨i, hi⟩ := prior.outward lt hf _ hw
  simp only [sum_add_distrib, ← mul_sum, zero, add_zero] at hi
  by_cases iv : i = v
  · subst i
    have raised := (div_lt_iff₀ hp).mp second
    unfold f gap at raised
    linarith only [hi, raised]
  linarith only [hi, inc i iv, mul_le_mul_of_nonneg_left (weak i) hs.le]

/-- Two rows covering a common unit of mass force a strict witness.
At equality they would become identical even after maximal completion. -/
theorem Prior.shared_strict [Nonempty V] (prior : Prior q m) (hk : 2 ≤ k) (lt : k < q)
    (hf : IsQFree D k) (w : V → ℝ) (pos : ∀ i, 0 < w i)
    (row : ∀ i, 1 ≤ ∑ j ∈ outN D i, w j)
    {x y : V} (xy : x ≠ y) {S : Finset V} (mass : 1 ≤ ∑ j ∈ S, w j)
    (xs : S ⊆ outN D x) (ys : S ⊆ outN D y) :
    ∃ i, w i + (k : ℝ) < ∑ j, w j := by
  classical
  by_contra! bad
  obtain ⟨E, sub, free, sat⟩ := exists_shortReturnComplete D hf
  have larger (i : V) : outN D i ⊆ outN E i := fun _ h => mem_outN.mpr (sub _ _ (mem_outN.mp h))
  have reach (i) : 1 ≤ ∑ j ∈ outN E i, w j := (row i).trans
    (sum_le_sum_of_subset_of_nonneg (larger i) (fun j _ _ => (pos j).le))
  have eq := prior.rigidity hk lt free w pos (fun i => by
    linarith only [bad i, mul_le_mul_of_nonneg_left (reach i) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have exact_row {i : V} (si : S ⊆ outN D i) : outN E i = S := by
    refine Subset.antisymm ?_ (si.trans (larger i))
    intro j hj
    by_contra miss
    have le := sum_le_sum_of_subset_of_nonneg (insert_subset hj (si.trans (larger i)))
      (fun z _ _ => (pos z).le)
    rw [sum_insert miss] at le
    have strict : 1 < ∑ t ∈ outN E i, w t := by linarith only [pos j, mass, le]
    have hk' : 0 < (k : ℝ) := by positivity
    linarith only [bad i, eq i, mul_lt_mul_of_pos_left strict hk']
  have same (j) : E x j ↔ E y j := by
    have eq := (exact_row xs).trans (exact_row ys).symm
    exact ⟨fun e => mem_outN.mp (eq ▸ mem_outN.mpr e),
      fun e => mem_outN.mp (eq.symm ▸ mem_outN.mpr e)⟩
  rcases sat x y with e | ⟨n, hn, path⟩
  · exact isQFree_irrefl (by omega) free x ((same x).mpr e)
  cases n with
  | zero => exact xy path
  | succ n =>
    obtain ⟨z, e, r⟩ := path
    exact free _ (by omega) hn.le y ⟨_, (same z).mp e, r⟩

end
end LeanCH.DirectCapstone.UnitLoads
