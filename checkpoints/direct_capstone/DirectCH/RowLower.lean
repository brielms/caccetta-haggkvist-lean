import checkpoints.direct_capstone.DirectCH.RowCollision
import checkpoints.direct_capstone.DirectCH.ContactZeros

/-! # The lower boundary of strict feasibility -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

variable [Nonempty V] {t : ℝ}
open Filter Topology

omit [Nonempty V] in
private lemma move_left (ht : 0 < t) (L : Live D t) : ∃ s < t, Live D s := by
  obtain ⟨ht1, z, pz, rows⟩ := L
  have good : ∀ᶠ s in 𝓝[<] t, ∀ i, 0 < (game D s *ᵥ z) i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun s => (game D s *ᵥ z) i) := by simp only [Skew.load]; fun_prop
    exact c.continuousWithinAt.eventually (Ioi_mem_nhds (rows i))
  have a : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have b : ∀ᶠ s in 𝓝[<] t, 0 < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
  obtain ⟨s, lt, pos, strict⟩ := (a.and (b.and good)).exists
  exact ⟨s, lt, ⟨pos.le, lt.le.trans ht1.2⟩, z, pz, strict⟩

private def StrictPair (D : V → V → Prop) [DecidableRel D] (s : ℝ) (u v : V → ℝ) : Prop :=
  Live D s ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ (∑ i, u i) = 1 ∧ (∑ i, v i) = 1 ∧
    (∀ i, (game D s *ᵥ u) i = u ⬝ᵥ (game D s *ᵥ u)) ∧
    (∀ i, (v ᵥ* game D s) i = u ⬝ᵥ (game D s *ᵥ u)) ∧ 0 < u ⬝ᵥ (game D s *ᵥ u)

omit [Nonempty V] in
private lemma live_of_flat (F : Skew.First D) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1)
    (flat : ∀ i, (game D t *ᵥ x) i = x ⬝ᵥ (game D t *ᵥ x))
    (pos : 0 < x ⬝ᵥ (game D t *ᵥ x)) : Live D t := by
  obtain ⟨i, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  have rows (j) := pos.trans_eq (flat j).symm
  exact ⟨ht, x, F.support ht nn ⟨i, (nn i).lt_of_ne nz.symm⟩ rows, rows⟩

private lemma normalized_pair (F : Skew.First D) (seed : Live D t) : ∃ u v, StrictPair D t u v := by
  obtain ⟨x, y, px, py, a, b⟩ := F.pair seed
  let c := (∑ i, x i)⁻¹
  have pos := sum_pos (s := univ) (f := x) (fun i _ => px i) univ_nonempty
  have cp : 0 < c := inv_pos.mpr pos
  have eq : c * (∑ i, x i) = 1 := inv_mul_cancel₀ pos.ne'
  have val : (c • x) ⬝ᵥ (game D t *ᵥ (c • x)) = c := by
    rw [Matrix.mulVec_smul, a, dotProduct_smul, smul_dotProduct, dotProduct_one,
      smul_eq_mul, smul_eq_mul, eq, mul_one]
  refine ⟨c • x, c • y, seed, fun i => mul_pos cp (px i), fun i => mul_pos cp (py i),
    ?_, ?_, ?_, ?_, cp.trans_eq val.symm⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, eq]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, Skew.mass a b, eq]
  · intro i
    rw [val, Matrix.mulVec_smul, a]
    simp
  intro i
  rw [val, Matrix.smul_vecMul, b]
  simp

/-- If zero is infeasible, approach the first feasible interval from
the right. Its lower boundary is singular, with the reversed sign. -/
theorem lower (F : Skew.First D) (seed : Live D t) (off : ¬Live D 0) :
    ∃ (s : ℝ) (u v : V → ℝ), 0 ≤ s ∧ s < t ∧
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ (∑ i, u i) = 1 ∧ (∑ i, v i) = 1 ∧
      game D s *ᵥ u = 0 ∧ v ᵥ* game D s = 0 ∧ v ⬝ᵥ (turn D *ᵥ u) ≤ 0 := by
  let U := ℝ × (V → ℝ) × (V → ℝ)
  let C : Set U := {p | StrictPair D p.1 p.2.1 p.2.2}
  let B := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : V → ℝ) 1 ×ˢ Set.Icc (0 : V → ℝ) 1)
  have box : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have sub : C ⊆ B := by
    rintro p ⟨L, a, b, u, v, _⟩
    exact ⟨L.1, ⟨fun i => (a i).le, fun i => (single_le_sum (f := p.2.1)
      (fun j _ => (a j).le) (mem_univ i)).trans_eq u⟩,
      fun i => (b i).le, fun i => (single_le_sum (f := p.2.2)
        (fun j _ => (b j).le) (mem_univ i)).trans_eq v⟩
  have cb := closure_minimal sub box.isClosed
  have cp : IsCompact (closure C) := box.of_isClosed_subset isClosed_closure cb
  have mem (r) (L : Live D r) : ∃ p ∈ C, p.1 = r := by
    obtain ⟨x, y, pair⟩ := normalized_pair F L
    exact ⟨(r, x, y), pair, rfl⟩
  obtain ⟨w, cw, wt⟩ := mem t seed
  obtain ⟨p, hp, best⟩ := cp.exists_isMinOn ⟨w, subset_closure cw⟩ continuous_fst.continuousOn
  obtain ⟨hs, ⟨un, _⟩, vn, _⟩ := cb hp
  have close (P : U → Prop) (cl : IsClosed {q | P q}) (h : ∀ q ∈ C, P q) : P p :=
    closure_minimal (show C ⊆ {q | P q} from fun q hq => h q hq) cl hp
  have um : ∑ i, p.2.1 i = 1 := close (fun q => (∑ i, q.2.1 i) = 1)
    (isClosed_eq (by fun_prop) continuous_const) (fun _ h => h.2.2.2.1)
  have vm : ∑ i, p.2.2 i = 1 := close (fun q => (∑ i, q.2.2 i) = 1)
    (isClosed_eq (by fun_prop) continuous_const) (fun _ h => h.2.2.2.2.1)
  let e (q : U) := q.2.1 ⬝ᵥ (game D q.1 *ᵥ q.2.1)
  have ce : Continuous e := by simp only [e, dotProduct, Skew.load]; fun_prop
  have right (i) : (game D p.1 *ᵥ p.2.1) i = e p := by
    apply close (fun q => (game D q.1 *ᵥ q.2.1) i = e q)
    · exact isClosed_eq (by simp only [Skew.load]; fun_prop) ce
    exact fun _ h => h.2.2.2.2.2.1 i
  have left (i) : (p.2.2 ᵥ* game D p.1) i = e p := by
    apply close (fun q => (q.2.2 ᵥ* game D q.1) i = e q)
    · exact isClosed_eq (by simp only [← Matrix.mulVec_transpose, ← Skew.reverse, Skew.load]; fun_prop) ce
    exact fun _ h => h.2.2.2.2.2.2.1 i
  have min (r) (L : Live D r) : p.1 ≤ r := by
    obtain ⟨q, cq, qr⟩ := mem r L
    exact (best (subset_closure cq)).trans_eq qr
  have dead : ¬Live D p.1 := by
    intro L
    have pos := hs.1.lt_of_ne fun h => off (h.symm ▸ L)
    obtain ⟨s, lt, h⟩ := move_left pos L
    exact lt.not_ge (min s h)
  have zero : e p = 0 := by
    refine le_antisymm (le_of_not_gt fun pos => dead (live_of_flat F hs un um right pos)) ?_
    exact close (fun q => 0 ≤ e q) (isClosed_le continuous_const ce)
      (fun _ h => h.2.2.2.2.2.2.2.le)
  have a : game D p.1 *ᵥ p.2.1 = 0 := funext fun i => (right i).trans zero
  have b : p.2.2 ᵥ* game D p.1 = 0 := funext fun i => (left i).trans zero
  refine ⟨p.1, p.2.1, p.2.2, hs.1, (min t seed).lt_of_ne (fun h => dead (h.symm ▸ seed)),
    un, vn, um, vm, a, b, ?_⟩
  apply close (fun q => p.2.2 ⬝ᵥ (turn D *ᵥ q.2.1) ≤ 0)
  · exact isClosed_le (by simp only [Matrix.mulVec, dotProduct]; fun_prop) continuous_const
  rintro q ⟨L, _, _, _, _, eq, _, pos⟩
  have lt := (min q.1 L).lt_of_ne fun h => dead (h.symm ▸ L)
  have high : 0 < p.2.2 ⬝ᵥ (game D q.1 *ᵥ q.2.1) := by
    unfold dotProduct
    simp_rw [eq, ← sum_mul, vm, one_mul]
    exact pos
  rw [show game D q.1 = game D p.1 - (q.1 - p.1) • turn D by
    simp only [game, sub_smul]; abel, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, Matrix.dotProduct_mulVec p.2.2 (game D p.1), b, zero_dotProduct,
    dotProduct_smul, smul_eq_mul] at high
  exact le_of_not_gt fun gt => (mul_pos (sub_pos.mpr lt) gt).not_ge (by linarith only [high])

end
end LeanCH.DirectCapstone.RowChoice
