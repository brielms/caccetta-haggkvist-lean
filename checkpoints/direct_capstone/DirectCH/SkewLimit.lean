import checkpoints.direct_capstone.DirectCH.SkewContrast

/-! # A singular game on the same completed graph -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Skew
open Finset UnitLoads
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x : V → ℝ}

variable {y : V → ℝ}

/-- Normalized left and right equalizers, allowing zero value and
boundary coordinates. The signed difference has nonnegative energy. -/
structure LimitPair (D : V → V → Prop) [DecidableRel D] (s : ℝ) (u v : V → ℝ) : Prop where
  interval : s ∈ Set.Icc (0 : ℝ) 1
  un : ∀ i, 0 ≤ u i
  vn : ∀ i, 0 ≤ v i
  um : ∑ i, u i = 1
  vm : ∑ i, v i = 1
  right : ∀ i, (game D s *ᵥ u) i = energy D u
  left : ∀ i, (v ᵥ* game D s) i = energy D u
  value : 0 ≤ energy D u
  diff : 0 ≤ energy D (v - u)

private lemma scaled (D : V → V → Prop) [DecidableRel D] (c : ℝ) (u : V → ℝ) :
    energy D (c • u) = c * (c * energy D u) := by
  simp only [energy, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]

variable [Nonempty V]

theorem First.normalized (F : First D) (seed : Live D t) (k : ℝ) (hk : 0 ≤ k) :
    ∃ (s : ℝ) (u v : V → ℝ), t ≤ s ∧ LimitPair D s u v ∧
      k * energy D u < energy D (v - u) := by
  obtain ⟨s, x, y, lo, hi, px, py, a, b, big, _⟩ := F.unbounded seed k hk
  let c := (∑ i, x i)⁻¹
  have pos := sum_pos (s := univ) (f := x) (fun i _ => px i) univ_nonempty
  have cp : 0 < c := inv_pos.mpr pos
  have eq : c * (∑ i, x i) = 1 := inv_mul_cancel₀ pos.ne'
  have val : energy D (c • x) = c := by
    rw [scaled, ← invariant D s, a, dotProduct_one, eq, mul_one]
  have gain : k * energy D (c • x) < energy D (c • y - c • x) := by
    rw [val, ← smul_sub, scaled]
    have h := mul_lt_mul_of_pos_left big cp
    rw [mul_left_comm c k, eq, mul_one] at h
    rw [mul_comm k]
    exact mul_lt_mul_of_pos_left h cp
  refine ⟨s, c • x, c • y, lo, ⟨⟨seed.1.1.trans lo, hi.le⟩, fun i => mul_nonneg cp.le (px i).le,
    fun i => mul_nonneg cp.le (py i).le, ?_, ?_, ?_, ?_, val.symm ▸ cp.le,
    (mul_nonneg hk (val.symm ▸ cp.le)).trans gain.le⟩, gain⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, eq]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mass a b, eq]
  · intro i
    rw [Matrix.mulVec_smul, a, val]
    simp
  · intro i
    rw [Matrix.smul_vecMul, b, val]
    simp

omit [Nonempty V] in
private lemma continuous_energy (D : V → V → Prop) [DecidableRel D] :
    Continuous (fun z : V → ℝ => energy D z) := by
  simp only [energy, Matrix.mulVec, dotProduct]
  fun_prop

omit [Nonempty V] in
private lemma compact (D : V → V → Prop) [DecidableRel D] :
    IsCompact {p : ℝ × (V → ℝ) × (V → ℝ) | LimitPair D p.1 p.2.1 p.2.2} := by
  let U := ℝ × (V → ℝ) × (V → ℝ)
  have left (i : V) : Continuous (fun p : U => (p.2.2 ᵥ* game D p.1) i) := by
    dsimp [Matrix.vecMul, dotProduct, game]
    fun_prop
  have right (i : V) : Continuous (fun p : U => (game D p.1 *ᵥ p.2.1) i) := by
    simp only [load]
    fun_prop
  have e : Continuous (fun p : U => energy D p.2.1) :=
    (continuous_energy D).comp (by fun_prop : Continuous (fun p : U => p.2.1))
  have g : Continuous (fun p : U => energy D (p.2.2 - p.2.1)) :=
    (continuous_energy D).comp (by fun_prop : Continuous (fun p : U => p.2.2 - p.2.1))
  let B := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : V → ℝ) 1 ×ˢ Set.Icc (0 : V → ℝ) 1)
  let C : Set U := {p | (∑ i, p.2.1 i) = 1} ∩ {p | (∑ i, p.2.2 i) = 1} ∩
      (⋂ i, {p | (game D p.1 *ᵥ p.2.1) i = energy D p.2.1}) ∩
      (⋂ i, {p | (p.2.2 ᵥ* game D p.1) i = energy D p.2.1}) ∩
      {p | 0 ≤ energy D p.2.1} ∩ {p | 0 ≤ energy D (p.2.2 - p.2.1)}
  have closed : IsClosed C :=
    (((((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i => isClosed_eq (right i) e)).inter
      (isClosed_iInter fun i => isClosed_eq (left i) e)).inter
      (isClosed_le continuous_const e)).inter (isClosed_le continuous_const g)
  have box : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have eq : {p : U | LimitPair D p.1 p.2.1 p.2.2} = B ∩ C := by
    ext p
    constructor
    · intro h
      change LimitPair D p.1 p.2.1 p.2.2 at h
      exact ⟨⟨h.interval, ⟨h.un, fun i => (single_le_sum (f := p.2.1) (fun j _ => h.un j)
        (mem_univ i)).trans_eq h.um⟩, h.vn, fun i => (single_le_sum (f := p.2.2)
        (fun j _ => h.vn j) (mem_univ i)).trans_eq h.vm⟩,
        ⟨⟨⟨⟨h.um, h.vm⟩, Set.mem_iInter.mpr h.right⟩, Set.mem_iInter.mpr h.left⟩, h.value⟩, h.diff⟩
    rintro ⟨⟨ht, hu, hv⟩, ⟨⟨⟨⟨hm, hn⟩, a⟩, b⟩, vc⟩, dc⟩
    rw [Set.mem_iInter] at a b
    exact ⟨ht, hu.1, hv.1, hm, hn, a, b, vc, dc⟩
  rw [eq]
  exact box.inter_right closed

/-- A single parameter strictly beyond the seed has a zero-value
equilibrium. Nonnegativity of the difference survives normalization. -/
theorem First.zero (F : First D) (seed : Live D t) :
    ∃ (s : ℝ) (u v : V → ℝ), t ≤ s ∧ LimitPair D s u v ∧ energy D u = 0 := by
  let U := ℝ × (V → ℝ) × (V → ℝ)
  let C : Set U := {p | LimitPair D p.1 p.2.1 p.2.2} ∩ {p | t ≤ p.1}
  have cp : IsCompact C := (compact D).inter_right (isClosed_le continuous_const continuous_fst)
  obtain ⟨s, u, v, ts, h, _⟩ := F.normalized seed 0 le_rfl
  have ne : C.Nonempty := ⟨(s, u, v), h, ts⟩
  have e : Continuous (fun p : U => energy D p.2.1) :=
    (continuous_energy D).comp (by fun_prop : Continuous (fun p : U => p.2.1))
  have d : Continuous (fun p : U => energy D (p.2.2 - p.2.1)) :=
    (continuous_energy D).comp (by fun_prop : Continuous (fun p : U => p.2.2 - p.2.1))
  obtain ⟨p, ⟨hp, pt⟩, low⟩ := cp.exists_isMinOn ne e.continuousOn
  obtain ⟨q, ⟨hq, _⟩, high⟩ := cp.exists_isMaxOn ne d.continuousOn
  change LimitPair D p.1 p.2.1 p.2.2 at hp
  change LimitPair D q.1 q.2.1 q.2.2 at hq
  refine ⟨p.1, p.2.1, p.2.2, pt, hp, le_antisymm ?_ hp.value⟩
  by_contra! pos
  let k := energy D (q.2.2 - q.2.1) / energy D p.2.1
  have kn : 0 ≤ k := div_nonneg hq.diff pos.le
  obtain ⟨r, a, b, tr, pair, big⟩ := F.normalized seed k kn
  have mem : (r, a, b) ∈ C := ⟨pair, tr⟩
  have min : energy D p.2.1 ≤ energy D a := low mem
  have max : energy D (b - a) ≤ energy D (q.2.2 - q.2.1) := high mem
  have eq : k * energy D p.2.1 = energy D (q.2.2 - q.2.1) := div_mul_cancel₀ _ pos.ne'
  exact big.not_ge (max.trans (eq.ge.trans (mul_le_mul_of_nonneg_left min kn)))

theorem First.singular (F : First D) (seed : Live D t) :
    ∃ (s : ℝ) (u v : V → ℝ), t < s ∧ LimitPair D s u v ∧
      game D s *ᵥ u = 0 ∧ v ᵥ* game D s = 0 ∧ u ≠ v := by
  obtain ⟨s, u, v, ts, pair, z⟩ := F.zero seed
  have a : game D s *ᵥ u = 0 := funext fun i => (pair.right i).trans z
  have b : v ᵥ* game D s = 0 := funext fun i => (pair.left i).trans z
  have no : game D t *ᵥ u ≠ 0 := by
    intro h
    have eq := Matrix.mulVec_injective_iff_isUnit.mpr (F.unit seed)
      (h.trans (Matrix.mulVec_zero _).symm)
    have m := pair.um
    simp [eq] at m
  have lt : t < s := ts.lt_of_ne (fun e => no (e.symm ▸ a))
  refine ⟨s, u, v, lt, pair, a, b, fun eq => ?_⟩
  subst v
  have skew : (3 - 2 * s) • (turn D *ᵥ u) = 0 := by
    rw [← Matrix.smul_mulVec, ← skew_part, Matrix.sub_mulVec, Matrix.mulVec_transpose, a, b,
      sub_zero]
  have trivial : turn D *ᵥ u = 0 :=
    (smul_eq_zero.mp skew).resolve_left (by linarith only [pair.interval.2])
  rw [game, Matrix.sub_mulVec, Matrix.smul_mulVec, trivial, smul_zero, sub_zero] at a
  apply no
  rw [game, Matrix.sub_mulVec, Matrix.smul_mulVec, trivial, smul_zero, sub_zero, a]

end
end LeanCH.DirectCapstone.Skew
