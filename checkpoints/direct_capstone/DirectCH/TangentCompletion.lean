import checkpoints.direct_capstone.DirectCH.TangentSimple

/-! # A stationary price detects all missing safe arcs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

variable {E : V → V → Prop} [DecidableRel E]

omit [Fintype V] in
lemma subset_game (sub : ∀ i j, D i j → E i j)
    (lo : 0 < s) (hi : s < 1) (i j : V) :
    game D s i j ≤ game E s i j := by
  have mono (a b) : adjMat D a b ≤ adjMat E a b := by
    by_cases h : D a b
    · simp [adjMat, h, sub _ _ h]
    simp [adjMat, h]; split <;> norm_num
  simp only [game, Matrix.sub_apply, shiftMat_apply, Matrix.smul_apply,
    smul_eq_mul, turn, Matrix.of_apply, Matrix.transpose_apply, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (mono i j) (show 0 ≤ 3 - s by linarith only [hi]),
    mul_le_mul_of_nonneg_left (mono j i) lo.le]

omit [Fintype V] in
lemma strict_entry (hf : IsQFree E 3) (hi : s < 1) {i j : V} (edge : E i j) (miss : ¬ D i j) :
    game D s i j < game E s i j := by
  have back := isQFree_asym (by decide) hf edge
  simp only [game, Matrix.sub_apply, shiftMat_apply, Matrix.smul_apply, smul_eq_mul, turn,
    Matrix.of_apply, Matrix.transpose_apply, Nat.cast_ofNat, adjMat, edge, miss, back, ↓reduceIte]
  split_ifs <;> linarith only [hi]

variable [Nonempty V]

/-- A maximal completion can be used when taking the first variation.
The resulting left law ignores both endpoints of every added arc. -/
theorem completion (hf : IsQFree D 3) (lo : 0 < s) (hi : s < 1)
    (U : Uneven D s x) (cold : ¬Skew.Failure (Fintype.card V)) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
      v ᵥ* game D s = 0 ∧ v ⬝ᵥ (turn D *ᵥ x) = 0 ∧
      ((∀ i, 0 < v i) → ShortReturnComplete D 3) := by
  classical
  obtain ⟨G, sub, fg, sat⟩ := exists_shortReturnComplete D hf
  have weak (i) : 0 ≤ (game G s *ᵥ x) i := by
    have a : (game D s *ᵥ x) i = 0 := congrFun U.flat i
    exact a.ge.trans (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (subset_game sub lo hi i j) (U.positive j).le)
  have blocked (r) : ¬Live G r := by
    rintro ⟨hr, w, pos, rows⟩
    exact cold ⟨V, inferInstance, inferInstance, inferInstance, rfl, G, inferInstance, fg,
      r, hr, w, pos, rows⟩
  obtain ⟨v, vn, vm, null, skew⟩ := stationary lo hi U.positive weak blocked
  have nz (i) (_ : i ∈ univ) := mul_nonneg (vn i) (weak i)
  have dot : ∑ i, v i * (game G s *ᵥ x) i = 0 := by
    change v ⬝ᵥ (game G s *ᵥ x) = 0
    rw [Matrix.dotProduct_mulVec, null, zero_dotProduct]
  have row (i) (p : 0 < v i) (j) : game D s i j = game G s i j := by
    have eq := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nz).mp dot i (mem_univ _))).resolve_left p.ne'
    apply le_antisymm (subset_game sub lo hi i j)
    by_contra! lt
    have g : (game D s *ᵥ x) i < (game G s *ᵥ x) i :=
      sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_right (subset_game sub lo hi i k) (U.positive k).le)
        ⟨j, mem_univ _, mul_lt_mul_of_pos_right lt (U.positive j)⟩
    rw [U.flat, Pi.zero_apply, eq] at g
    exact g.false
  have fwd (i) (p : 0 < v i) (j) : G i j → D i j := by
    intro ij
    by_contra miss
    exact (strict_entry fg hi ij miss).ne (row i p j)
  have changeTurn (i) (p : 0 < v i) (j) : turn D i j = turn G i j := by
    have eq := row i p j
    have a : adjMat D i j = adjMat G i j := by
      simp [adjMat, show D i j ↔ G i j from ⟨sub i j, fwd i p j⟩]
    simp only [game, Matrix.sub_apply, shiftMat_apply, Matrix.smul_apply, smul_eq_mul, a] at eq
    exact mul_left_cancel₀ lo.ne' (by linarith only [eq] : s * turn D i j = s * turn G i j)
  refine ⟨v, vn, vm, ?_, ?_, ?_⟩
  · rw [← null]
    ext j
    refine sum_congr rfl fun i _ => ?_
    change v i * game D s i j = v i * game G s i j
    rcases (vn i).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    rw [row i h j]
  · rw [← skew]
    refine sum_congr rfl fun i _ => ?_
    rcases (vn i).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have eq : (turn D *ᵥ x) i = (turn G *ᵥ x) i :=
      sum_congr rfl fun j _ => congrArg (fun a => a * x j) (changeTurn i h j)
    rw [eq]
  intro pv
  have same : D = G := funext fun i => funext fun j => propext ⟨sub i j, fwd i (pv i) j⟩
  exact same.symm ▸ sat

end
end LeanCH.DirectCapstone.Tangent
