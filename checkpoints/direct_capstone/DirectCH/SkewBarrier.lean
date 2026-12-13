import checkpoints.direct_capstone.DirectCH.SkewFirst
import checkpoints.direct_capstone.DirectCH.SeymourPack

/-! # A last feasible parameter under an exponential mass bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Skew
open Finset UnitLoads
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x : V → ℝ}

variable [Nonempty V]

/-- At the right endpoint the slack is exactly the weight of successors
minus the weight of nonneighbors. -/
theorem stop (hf : IsQFree D 3) (L : Live D t) : t < 1 := by
  obtain ⟨ht, w, pos, rows⟩ := L
  refine lt_of_le_of_ne ht.2 ?_
  intro eq
  subst t
  obtain ⟨i, good⟩ := weighted_secondNeighborhood_real hf (fun i => (pos i).le)
  have gap : nonEdgeLoad D w i = ∑ j ∈ SeymourCuts.holes D i, w j := by
    simp only [nonEdgeLoad, SeymourCuts.holes, sum_filter]
    exact sum_congr rfl fun j _ => by simp [ne_comm]
  rw [gap, outLoad] at good
  have h := rows i
  rw [load] at h
  linarith only [h, good, SeymourCuts.mass hf w i]

def Fits (D : V → V → Prop) [DecidableRel D] (a b t : ℝ) (x : V → ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, 1 ≤ (game D t *ᵥ x) i) ∧ (∑ i, x i) ≤ a * Real.exp (b * t)

omit [Nonempty V] in
private lemma bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : Fits D a b t x) : x ∈ Set.Icc (0 : V → ℝ) (fun _ => a * Real.exp b) := by
  refine ⟨f.2.1, fun i => ?_⟩
  exact (single_le_sum (f := x) (fun j _ => f.2.1 j) (mem_univ i)).trans
    (f.2.2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right hb f.1.2)) ha))

omit [Nonempty V] in
theorem last {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (seed : Fits D a b t x) :
    ∃ s z, Fits D a b s z ∧ ∀ r v, Fits D a b r v → r ≤ s := by
  let K : Set (ℝ × (V → ℝ)) := (Set.Icc (0 : ℝ) 1 ×ˢ
    Set.Icc (0 : V → ℝ) (fun _ => a * Real.exp b)) ∩
    ((⋂ i, {p | 1 ≤ (game D p.1 *ᵥ p.2) i}) ∩
      {p | (∑ j, p.2 j) ≤ a * Real.exp (b * p.1)})
  have cc (i : V) : Continuous (fun p : ℝ × (V → ℝ) => (game D p.1 *ᵥ p.2) i) := by
    simp only [load]
    fun_prop
  have cp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_iInter fun i => isClosed_le continuous_const (cc i)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))
  have mem {r : ℝ} {v : V → ℝ} (f : Fits D a b r v) : (r, v) ∈ K :=
    ⟨⟨f.1, bound ha hb f⟩, Set.mem_iInter.mpr f.2.2.1, f.2.2.2⟩
  obtain ⟨⟨s, z⟩, ⟨⟨hs, hz⟩, high, mass⟩, best⟩ :=
    cp.exists_isMaxOn ⟨_, mem seed⟩ continuous_fst.continuousOn
  exact ⟨s, z, ⟨hs, hz.1, Set.mem_iInter.mp high, mass⟩, fun r v f => best (mem f)⟩

theorem First.at_last (F : First D) (seed : Live D t) (b : ℝ) (hb : 0 ≤ b) :
    ∃ (a s : ℝ) (x y : V → ℝ), 0 < a ∧ t ≤ s ∧ Live D s ∧
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      game D s *ᵥ x = 1 ∧ y ᵥ* game D s = 1 ∧
      (∑ i, x i) ≤ a * Real.exp (b * s) ∧ ∀ r v, Fits D a b r v → r ≤ s := by
  obtain ⟨u, _, pu, _, eu, _⟩ := F.pair seed
  have up := sum_pos (s := univ) (f := u) (fun i _ => pu i) univ_nonempty
  have init : Fits D (∑ i, u i) b t u :=
    ⟨seed.1, fun i => (pu i).le, fun i => by simp [eu],
      le_mul_of_one_le_right up.le (Real.one_le_exp_iff.mpr (mul_nonneg hb seed.1.1))⟩
  obtain ⟨s, z, ⟨hs, nn, rows, mass⟩, best⟩ := last up.le hb init
  have some : ∃ i, 0 < z i := by
    by_contra! no
    have zero : z = 0 := funext fun i => (no i).antisymm (nn i)
    have h := rows (Classical.arbitrary V)
    norm_num [zero] at h
  have strict (i) := zero_lt_one.trans_le (rows i)
  have L : Live D s := ⟨hs, z, F.support hs nn some strict, strict⟩
  obtain ⟨x, y, px, py, eq, rev⟩ := F.pair L
  refine ⟨_, s, x, y, up, best t u init, L, px, py, eq, rev, le_trans ?_ mass, best⟩
  exact sum_le_sum fun i _ => sub_nonneg.mp (F.nonneg L (z - x) (fun j => by
    rw [Matrix.mulVec_sub, eq, Pi.sub_apply, Pi.one_apply]
    exact sub_nonneg.mpr (rows j)) i)

end
end LeanCH.DirectCapstone.Skew
