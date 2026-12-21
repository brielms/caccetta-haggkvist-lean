import Mathlib

/-!
# DATG Module 1: The Threshold Inequality and Substitution Closure

Formalizes Turn 12 (`dag_turn12_trackA.md` §5, equations (10)–(12)) for all integers `q ≥ 3`:
1. The threshold functional
   `V_D(x; b) = ∑ i, (max 0 (b - q * ∑ j ∈ O_i, x j))^2 + (q / (q - 2)) * ∑ i, ∑ j, F_{ij} * x_i * x_j`
   over `ℝ` on finite loopless oriented digraphs `OrientedDigraph V`.
2. `threshold_implies_weighted_CH` and `threshold_implies_CH`:
   `V_D(x; b) ≥ b^2` for all `x ≥ 0, b ≥ 0` implies weighted and unweighted Caccetta–Häggkvist
   at cutoff `q`.
3. `threshold_subst_exact` and `threshold_closed_under_subst` (Turn 12 Theorem 3, eq. (10)):
   exact substitution identity `V_{G[H_i]}(x; b) = ∑ i, V_{H_i}(x^i; b_i) + (q / (q - 2)) * Wᵀ F_G W`
   and closure under arbitrary finite substitution.
4. `threshold_of_arc_deletion`, `threshold_of_has_sink`, and `threshold_of_isDAG`
   (arc deletion monotonicity, graphs with a sink, and DAGs).
5. `threshold_cyclic_interval` (Turn 12 eq. (12)):
   `V_{C_N^{1..r}}(x; b) ≥ b^2` for all `q ≥ 3`, `r ≥ 1`, `N ≥ q * r + 1`, and all `x ≥ 0, b ≥ 0`.
-/

namespace DATG

open scoped BigOperators
open Finset

section Digraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite loopless oriented digraph given by out-neighborhoods `out`. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v
  oriented : ∀ v u, u ∈ out v → v ∉ out u

/-- The undirected gap predicate: distinct vertices with no arc in either direction. -/
def OrientedDigraph.gap (D : OrientedDigraph V) (i j : V) : Prop :=
  i ≠ j ∧ j ∉ D.out i ∧ i ∉ D.out j

instance (D : OrientedDigraph V) (i j : V) : Decidable (D.gap i j) := by
  unfold OrientedDigraph.gap
  infer_instance

lemma OrientedDigraph.gap_symm (D : OrientedDigraph V) {i j : V} : D.gap i j ↔ D.gap j i := by
  unfold OrientedDigraph.gap
  tauto

/-- Sum of weights over the out-neighborhood of `i`. -/
def outSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ D.out i, x j

lemma outSum_nonneg (D : OrientedDigraph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) :
    0 ≤ outSum D x i :=
  Finset.sum_nonneg fun j _ => hx j

lemma outSum_smul (D : OrientedDigraph V) (c : ℝ) (x : V → ℝ) (i : V) :
    outSum D (fun j => c * x j) i = c * outSum D x i := by
  simp [outSum, Finset.mul_sum]

/-- The quadratic gap form `xᵀ F_D x = ∑_{i,j} F_{ij} x_i x_j`. -/
def gapQuad (D : OrientedDigraph V) (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, if D.gap i j then x i * x j else 0

lemma gapQuad_nonneg (D : OrientedDigraph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ gapQuad D x := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (hx i) (hx j)
  · exact le_rfl

lemma gapQuad_smul (D : OrientedDigraph V) (c : ℝ) (x : V → ℝ) :
    gapQuad D (fun j => c * x j) = c ^ 2 * gapQuad D x := by
  simp only [gapQuad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The double count of arc weights: `∑ i, ∑ j, (1_{j ∈ out i} + 1_{i ∈ out j}) x_i x_j = 2 ∑ i, x_i outSum_i`. -/
lemma sum_arc_symm (D : OrientedDigraph V) (x : V → ℝ) :
    ∑ i : V, ∑ j : V, (if j ∈ D.out i then x i * x j else 0) +
    ∑ i : V, ∑ j : V, (if i ∈ D.out j then x i * x j else 0) =
    2 * ∑ i : V, x i * outSum D x i := by
  have h1 : ∑ i : V, ∑ j : V, (if j ∈ D.out i then x i * x j else 0) =
      ∑ i : V, x i * outSum D x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [outSum, Finset.mul_sum]
  have h2 : ∑ i : V, ∑ j : V, (if i ∈ D.out j then x i * x j else 0) =
      ∑ i : V, x i * outSum D x i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : (univ.filter fun i => i ∈ D.out j) = D.out j := by ext i; simp
    rw [hfilt, outSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2]
  ring

/-- Partition identity `W^2 = ∑ x_i^2 + 2 ∑ x_i outSum_i + gapQuad x`. -/
lemma sq_sum_decomp (D : OrientedDigraph V) (x : V → ℝ) :
    (∑ i : V, x i) ^ 2 =
      ∑ i : V, x i ^ 2 + 2 * ∑ i : V, x i * outSum D x i + gapQuad D x := by
  have hsq : (∑ i : V, x i) ^ 2 = ∑ i : V, ∑ j : V, x i * x j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hsq]
  have hpt : ∀ i j : V, x i * x j =
      (if i = j then x i ^ 2 else 0) +
      (if j ∈ D.out i then x i * x j else 0) +
      (if i ∈ D.out j then x i * x j else 0) +
      (if D.gap i j then x i * x j else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [OrientedDigraph.gap, D.loopless i, sq]
    · by_cases hji : j ∈ D.out i
      · have hij' : i ∉ D.out j := D.oriented i j hji
        simp [hij, hji, hij', OrientedDigraph.gap]
      · by_cases hij' : i ∈ D.out j
        · simp [hij, hji, hij', OrientedDigraph.gap]
        · simp [hij, hji, hij', OrientedDigraph.gap]
  calc ∑ i : V, ∑ j : V, x i * x j
      = ∑ i : V, ∑ j : V,
          ((if i = j then x i ^ 2 else 0) +
           (if j ∈ D.out i then x i * x j else 0) +
           (if i ∈ D.out j then x i * x j else 0) +
           (if D.gap i j then x i * x j else 0)) := by
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
    _ = (∑ i : V, ∑ j : V, if i = j then x i ^ 2 else 0) +
        (∑ i : V, ∑ j : V, if j ∈ D.out i then x i * x j else 0) +
        (∑ i : V, ∑ j : V, if i ∈ D.out j then x i * x j else 0) +
        gapQuad D x := by
          simp only [Finset.sum_add_distrib, gapQuad]
    _ = (∑ i : V, x i ^ 2) + 2 * ∑ i : V, x i * outSum D x i + gapQuad D x := by
          have hdiag : (∑ i : V, ∑ j : V, if i = j then x i ^ 2 else 0) = ∑ i : V, x i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by simp
          rw [hdiag, add_assoc (∑ i : V, x i ^ 2), sum_arc_symm D x]

/-- The clipped residual `y_i = max(0, b - q * outSum_i)`. -/
def residual (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) (i : V) : ℝ :=
  max 0 (b - (q : ℝ) * outSum D x i)

/-- The threshold functional `V_D(x; b) = ‖y‖^2 + (q / (q - 2)) * xᵀ F_D x`. -/
noncomputable def thresholdV (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  ∑ i : V, (residual q D x b i) ^ 2 + ((q : ℝ) / ((q : ℝ) - 2)) * gapQuad D x

/-- The threshold inequality for digraph `D` at cutoff `q`: `V_D(x; b) ≥ b^2` for all `x ≥ 0, b ≥ 0`. -/
def SatisfiesThreshold (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ (x : V → ℝ) (b : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ b → b ^ 2 ≤ thresholdV q D x b

/-! ### 1. Threshold inequality implies weighted and ordinary CH(q) -/

/-- If `D` satisfies the threshold inequality at cutoff `q ≥ 3`, then no nonnegative weight vector
on a nonempty vertex set satisfies `x_i + q * outSum_i > ∑ x` at every vertex. -/
theorem threshold_implies_weighted_CH {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    (hth : SatisfiesThreshold q D) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ i : V, x i + (q : ℝ) * outSum D x i ≤ ∑ k : V, x k := by
  by_contra hall
  push Not at hall
  set W : ℝ := ∑ k : V, x k with hW
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun k _ => hx k
  have hV := hth x W hx hW_nonneg
  have hres_le : ∀ i : V, (residual q D x W i) ^ 2 ≤ (x i) ^ 2 := by
    intro i
    have h1 : 0 ≤ residual q D x W i := le_max_left _ _
    have hres_le' : residual q D x W i ≤ x i := max_le (hx i) (by linarith only [hall i])
    exact pow_le_pow_left₀ h1 hres_le' 2
  have hres_sum : ∑ i : V, (residual q D x W i) ^ 2 ≤ ∑ i : V, (x i) ^ 2 :=
    Finset.sum_le_sum fun i _ => hres_le i
  have hV_le : thresholdV q D x W ≤
      ∑ i : V, (x i) ^ 2 + ((q : ℝ) / ((q : ℝ) - 2)) * gapQuad D x := by
    unfold thresholdV
    linarith
  have hbound : W ^ 2 ≤ ∑ i : V, (x i) ^ 2 + ((q : ℝ) / ((q : ℝ) - 2)) * gapQuad D x :=
    le_trans hV hV_le
  have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hquad_nonpos : ((q : ℝ) - 2) * (W ^ 2 - ∑ i : V, (x i) ^ 2) - (q : ℝ) * gapQuad D x ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hbound hqm2.le
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hqm2.ne'] at h1
    linarith only [h1]
  have hdecomp : W ^ 2 = ∑ i : V, x i ^ 2 + 2 * ∑ i : V, x i * outSum D x i + gapQuad D x :=
    sq_sum_decomp D x
  have hpair_eq : 2 * ∑ i : V, x i * (x i + (q : ℝ) * outSum D x i - W) =
      ((q : ℝ) - 2) * (W ^ 2 - ∑ i : V, (x i) ^ 2) - (q : ℝ) * gapQuad D x := by
    have hexp : ∑ i : V, x i * (x i + (q : ℝ) * outSum D x i - W) =
        ∑ i : V, (x i) ^ 2 + (q : ℝ) * ∑ i : V, x i * outSum D x i - W ^ 2 := by
      have hterm : ∀ i : V, x i * (x i + (q : ℝ) * outSum D x i - W) =
          (x i) ^ 2 + (q : ℝ) * (x i * outSum D x i) - W * x i := fun i => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hW]
      ring
    rw [hexp, hdecomp]
    ring
  have hW_pos : 0 < W := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    have hi0 := hall i0
    have hsum_le : outSum D x i0 ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hx k
    have h1 : 0 ≤ x i0 := hx i0
    by_contra hle
    have hW0 : W = 0 := le_antisymm (not_lt.mp hle) hW_nonneg
    have hxi0 : x i0 = 0 := by
      have := Finset.single_le_sum (fun k _ => hx k) (mem_univ i0)
      linarith only [this, h1, hW0]
    have ho0 : outSum D x i0 = 0 := le_antisymm (by linarith only [hsum_le, hW0]) (outSum_nonneg D hx i0)
    rw [hW0, hxi0, ho0, mul_zero, add_zero] at hi0
    exact lt_irrefl 0 hi0
  have hpos_sum : 0 < ∑ i : V, x i * (x i + (q : ℝ) * outSum D x i - W) := by
    have hne : ∃ i0 : V, 0 < x i0 := by
      by_contra hzero
      push Not at hzero
      have : W = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hzero k) (hx k)
      linarith only [this, hW_pos]
    obtain ⟨i0, hi0⟩ := hne
    have hterm_nn : ∀ i : V, 0 ≤ x i * (x i + (q : ℝ) * outSum D x i - W) := fun i =>
      mul_nonneg (hx i) (sub_nonneg.mpr (hall i).le)
    have hterm_pos : 0 < x i0 * (x i0 + (q : ℝ) * outSum D x i0 - W) :=
      mul_pos hi0 (sub_pos.mpr (hall i0))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun k _ => hterm_nn k) (mem_univ i0))
  linarith only [hquad_nonpos, hpair_eq, hpos_sum]

/-- Ordinary Caccetta–Häggkvist corollary from the threshold inequality. -/
theorem threshold_implies_CH {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    (hth : SatisfiesThreshold q D) :
    ∃ i : V, 1 + q * (D.out i).card ≤ Fintype.card V := by
  obtain ⟨i, hi⟩ := threshold_implies_weighted_CH hq D hth (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨i, ?_⟩
  simp only [outSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hi
  exact_mod_cast hi

/-! ### 2. Arc deletion and sink/DAG criteria -/

/-- Arc deletion preserves the threshold inequality (both terms of `V_D` can only increase). -/
theorem threshold_of_arc_deletion {q : ℕ} (hq : 3 ≤ q) {D D' : OrientedDigraph V}
    (hsub : ∀ i, D'.out i ⊆ D.out i) (hth : SatisfiesThreshold q D) :
    SatisfiesThreshold q D' := by
  intro x b hx hb
  have h1 := hth x b hx hb
  have hres : ∀ i : V, (residual q D x b i) ^ 2 ≤ (residual q D' x b i) ^ 2 := by
    intro i
    have ho : outSum D' x i ≤ outSum D x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (hsub i) fun j _ _ => hx j
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hr : residual q D x b i ≤ residual q D' x b i :=
      max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left ho hq_nn) b)
    have hr_nn : 0 ≤ residual q D x b i := le_max_left _ _
    exact pow_le_pow_left₀ hr_nn hr 2
  have hgap : gapQuad D x ≤ gapQuad D' x := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hg : D.gap i j
    · have hg' : D'.gap i j :=
        ⟨hg.1, fun h => hg.2.1 (hsub i h), fun h => hg.2.2 (hsub j h)⟩
      simp [hg, hg']
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact mul_nonneg (hx i) (hx j)
      · exact le_rfl
  have hc_nn : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 2) := by
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  have hres_sum := Finset.sum_le_sum fun i (_ : i ∈ univ) => hres i
  have hgap_mul := mul_le_mul_of_nonneg_left hgap hc_nn
  unfold thresholdV at h1 ⊢
  linarith

/-- Any oriented digraph with a sink (`out s = ∅`) satisfies the threshold inequality. -/
theorem threshold_of_has_sink {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {s : V} (hs : D.out s = ∅) :
    SatisfiesThreshold q D := by
  intro x b hx hb
  have hterm : (residual q D x b s) ^ 2 = b ^ 2 := by
    simp [residual, outSum, hs, max_eq_right hb]
  have hsum_le : (residual q D x b s) ^ 2 ≤ ∑ i : V, (residual q D x b i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg _) (mem_univ s)
  have hc_nn : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 2) := by
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  have hgap_nn := mul_nonneg hc_nn (gapQuad_nonneg D hx)
  unfold thresholdV
  linarith

/-- A finite oriented digraph is acyclic (a DAG) if there is a topological ranking `rank : V → ℕ`
that strictly increases along every arc. -/
def OrientedDigraph.IsDAG (D : OrientedDigraph V) : Prop :=
  ∃ rank : V → ℕ, ∀ i j, j ∈ D.out i → rank i < rank j

/-- Every nonempty finite DAG satisfies the threshold inequality (since a maximum-rank vertex is a sink). -/
theorem threshold_of_isDAG {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    (hdag : D.IsDAG) :
    SatisfiesThreshold q D := by
  obtain ⟨rank, hrank⟩ := hdag
  obtain ⟨s, -, hsmax⟩ := Finset.exists_max_image (univ : Finset V) rank univ_nonempty
  have hs : D.out s = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact not_lt_of_ge (hsmax j (mem_univ j)) (hrank s j hj)
  exact threshold_of_has_sink hq D hs

end Digraph

/-! ### 3. Exact substitution identity and closure (Turn 12 Theorem 3, eq. (10)) -/

section Substitution

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- Lexicographic digraph substitution `G[H_i]` on the sigma type `Σ i, W i`. -/
def OrientedDigraph.subst (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i)) :
    OrientedDigraph (Σ i, W i) where
  out p :=
    ((H p.1).out p.2).map ⟨Sigma.mk p.1, sigma_mk_injective⟩ ∪
    (G.out p.1).sigma (fun j => (Finset.univ : Finset (W j)))
  loopless := by
    intro ⟨i, u⟩ h
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨v, hv, hEq⟩
      cases hEq
      exact (H i).loopless u hv
    · rcases Finset.mem_sigma.mp h2 with ⟨hi, _⟩
      exact G.loopless i hi
  oriented := by
    intro ⟨i, u⟩ ⟨j, v⟩ h h'
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨w, hw, hEq⟩
      cases hEq
      rcases Finset.mem_union.mp h' with h1' | h2'
      · rcases Finset.mem_map.mp h1' with ⟨w', hw', hEq'⟩
        cases hEq'
        exact (H i).oriented _ _ hw hw'
      · rcases Finset.mem_sigma.mp h2' with ⟨hi, _⟩
        exact G.loopless i hi
    · rcases Finset.mem_sigma.mp h2 with ⟨hij, _⟩
      rcases Finset.mem_union.mp h' with h1' | h2'
      · rcases Finset.mem_map.mp h1' with ⟨w', _, hEq'⟩
        cases hEq'
        exact G.loopless j hij
      · rcases Finset.mem_sigma.mp h2' with ⟨hji, _⟩
        exact G.oriented i j hij hji

lemma mem_subst_out (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i))
    (i j : I) (u : W i) (v : W j) :
    (⟨j, v⟩ : Σ k, W k) ∈ (G.subst H).out ⟨i, u⟩ ↔
      (∃ h : i = j, v ∈ (H j).out (h ▸ u)) ∨ j ∈ G.out i := by
  simp only [OrientedDigraph.subst, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_sigma]
  constructor
  · rintro (⟨w, hw, hEq⟩ | ⟨hij, _⟩)
    · cases hEq
      exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr hij
  · rintro (⟨rfl, hv⟩ | hij)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨hij, Finset.mem_univ v⟩

lemma subst_gap_iff (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i))
    (i j : I) (u : W i) (v : W j) :
    (G.subst H).gap ⟨i, u⟩ ⟨j, v⟩ ↔
      (∃ h : i = j, (H j).gap (h ▸ u) v) ∨ G.gap i j := by
  unfold OrientedDigraph.gap
  simp only [mem_subst_out]
  constructor
  · rintro ⟨hne, h1, h2⟩
    by_cases hij : i = j
    · subst hij
      left
      refine ⟨rfl, fun huv => hne (by subst huv; rfl), ?_, ?_⟩
      · intro hv; exact h1 (Or.inl ⟨rfl, hv⟩)
      · intro hu; exact h2 (Or.inl ⟨rfl, hu⟩)
    · right
      refine ⟨hij, ?_, ?_⟩
      · intro hj; exact h1 (Or.inr hj)
      · intro hi; exact h2 (Or.inr hi)
  · rintro (⟨rfl, hne, h1, h2⟩ | ⟨hij, h1, h2⟩)
    · refine ⟨fun hEq => hne (by cases hEq; rfl), ?_, ?_⟩
      · rintro (⟨_, hv⟩ | hj)
        · exact h1 hv
        · exact G.loopless i hj
      · rintro (⟨_, hu⟩ | hi)
        · exact h2 hu
        · exact G.loopless i hi
    · refine ⟨fun hEq => hij (congrArg Sigma.fst hEq), ?_, ?_⟩
      · rintro (⟨rfl, _⟩ | hj)
        · exact hij rfl
        · exact h1 hj
      · rintro (⟨rfl, _⟩ | hi)
        · exact hij rfl
        · exact h2 hi

/-- Exact substitution identity (Turn 12 Theorem 3, eq. (10)). -/
theorem threshold_subst_exact (q : ℕ) (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i))
    (x : (Σ i, W i) → ℝ) (hx : ∀ p, 0 ≤ x p) (b : ℝ) :
    let mass : I → ℝ := fun i => ∑ u : W i, x ⟨i, u⟩
    let bi : I → ℝ := fun i => residual q G mass b i
    thresholdV q (G.subst H) x b =
      ∑ i : I, thresholdV q (H i) (fun u => x ⟨i, u⟩) (bi i) +
      ((q : ℝ) / ((q : ℝ) - 2)) * gapQuad G mass := by
  intro mass bi
  have hout : ∀ (i : I) (u : W i),
      outSum (G.subst H) x ⟨i, u⟩ = outSum (H i) (fun v => x ⟨i, v⟩) u + outSum G mass i := by
    intro i u
    have hdisj : Disjoint (((H i).out u).map ⟨Sigma.mk i, sigma_mk_injective⟩)
        ((G.out i).sigma (fun j => (Finset.univ : Finset (W j)))) := by
      rw [Finset.disjoint_left]
      intro ⟨j, v⟩ h1 h2
      rcases Finset.mem_map.mp h1 with ⟨w, _, hEq⟩
      cases hEq
      rcases Finset.mem_sigma.mp h2 with ⟨hi, _⟩
      exact G.loopless i hi
    simp only [outSum, OrientedDigraph.subst]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_sigma]
    simp only [Function.Embedding.coeFn_mk]
    rfl
  have hres : ∀ (i : I) (u : W i),
      residual q (G.subst H) x b ⟨i, u⟩ = residual q (H i) (fun v => x ⟨i, v⟩) (bi i) u := by
    intro i u
    simp only [residual, bi, hout]
    have hnn : 0 ≤ (q : ℝ) * outSum (H i) (fun v => x ⟨i, v⟩) u :=
      mul_nonneg (Nat.cast_nonneg q) (outSum_nonneg (H i) (fun v => hx ⟨i, v⟩) u)
    by_cases h : 0 ≤ b - (q : ℝ) * outSum G mass i
    · rw [max_eq_right h]
      congr 1; ring
    · have hlt : b - (q : ℝ) * outSum G mass i < 0 := not_le.mp h
      rw [max_eq_left hlt.le, max_eq_left (by linarith), max_eq_left (by linarith)]
  have hres_sum : ∑ p : Σ i, W i, (residual q (G.subst H) x b p) ^ 2 =
      ∑ i : I, ∑ u : W i, (residual q (H i) (fun v => x ⟨i, v⟩) (bi i) u) ^ 2 := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by rw [hres i u]
  have hgap_sum : gapQuad (G.subst H) x =
      ∑ i : I, gapQuad (H i) (fun u => x ⟨i, u⟩) + gapQuad G mass := by
    simp only [gapQuad]
    rw [Fintype.sum_sigma]
    have hinner : ∀ (i : I) (u : W i),
        (∑ q : Σ j, W j, if (G.subst H).gap ⟨i, u⟩ q then x ⟨i, u⟩ * x q else 0) =
        (∑ v : W i, if (H i).gap u v then x ⟨i, u⟩ * x ⟨i, v⟩ else 0) +
        (∑ j : I, if G.gap i j then x ⟨i, u⟩ * mass j else 0) := by
      intro i u
      rw [Fintype.sum_sigma]
      have hterm : ∀ (j : I),
          (∑ v : W j, if (G.subst H).gap ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ * x ⟨j, v⟩ else 0) =
          (if j = i then ∑ v : W j, if (G.subst H).gap ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ * x ⟨j, v⟩ else 0
           else if G.gap i j then x ⟨i, u⟩ * mass j else 0) := by
        intro j
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte]
          have hij : i ≠ j := Ne.symm hji
          have hiff : ∀ v : W j, (G.subst H).gap ⟨i, u⟩ ⟨j, v⟩ ↔ G.gap i j := by
            intro v
            rw [subst_gap_iff]
            constructor
            · rintro (⟨h, _⟩ | hg)
              · exact (hij h).elim
              · exact hg
            · exact Or.inr
          simp_rw [hiff]
          by_cases hg : G.gap i j
          · simp only [hg, ↓reduceIte, mass, Finset.mul_sum]
          · simp [hg]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      have hdiag : (∑ v : W i, if (G.subst H).gap ⟨i, u⟩ ⟨i, v⟩ then x ⟨i, u⟩ * x ⟨i, v⟩ else 0) =
          ∑ v : W i, if (H i).gap u v then x ⟨i, u⟩ * x ⟨i, v⟩ else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hiff : (G.subst H).gap ⟨i, u⟩ ⟨i, v⟩ ↔ (H i).gap u v := by
          rw [subst_gap_iff]
          constructor
          · rintro (⟨_, hg⟩ | hg)
            · exact hg
            · exact (hg.1 rfl).elim
          · intro hg; exact Or.inl ⟨rfl, hg⟩
        simp [hiff]
      have hsplit : ∑ j : I, (if j = i then
            ∑ v : W j, if (G.subst H).gap ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ * x ⟨j, v⟩ else 0
          else if G.gap i j then x ⟨i, u⟩ * mass j else 0) =
          (∑ j : I, if j = i then
            ∑ v : W j, if (G.subst H).gap ⟨i, u⟩ ⟨j, v⟩ then x ⟨i, u⟩ * x ⟨j, v⟩ else 0
           else 0) +
          (∑ j : I, if G.gap i j then x ⟨i, u⟩ * mass j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [OrientedDigraph.gap]
        · simp [hji]
      rw [hsplit, Finset.sum_ite_eq']
      simp [hdiag]
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hg : G.gap i j
    · simp only [hg, ↓reduceIte, mass, Finset.sum_mul]
    · simp [hg]
  unfold thresholdV
  rw [hres_sum, hgap_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Closure of the threshold inequality under arbitrary finite substitution. -/
theorem threshold_closed_under_subst {q : ℕ} (G : OrientedDigraph I)
    (H : ∀ i, OrientedDigraph (W i))
    (hG : SatisfiesThreshold q G) (hH : ∀ i, SatisfiesThreshold q (H i)) :
    SatisfiesThreshold q (G.subst H) := by
  intro x b hx hb
  let mass : I → ℝ := fun i => ∑ u : W i, x ⟨i, u⟩
  have hmass_nn : ∀ i, 0 ≤ mass i := fun i => Finset.sum_nonneg fun u _ => hx ⟨i, u⟩
  have heq := threshold_subst_exact q G H x hx b
  have hinner : ∑ i : I, (residual q G mass b i) ^ 2 ≤
      ∑ i : I, thresholdV q (H i) (fun u => x ⟨i, u⟩) (residual q G mass b i) :=
    Finset.sum_le_sum fun i _ =>
      hH i (fun u => x ⟨i, u⟩) (residual q G mass b i) (fun u => hx ⟨i, u⟩) (le_max_left _ _)
  have houter := hG mass b hmass_nn hb
  unfold thresholdV at houter
  rw [heq]
  linarith

end Substitution

/-! ### 4. Cyclic intervals `C_N^{1..r}` satisfy the threshold inequality (Turn 12 eq. (12)) -/

section CyclicInterval

/-- The cyclic interval digraph `C_N^{1..r}` on `Fin N` with outgoing offsets `1, ..., r` mod `N`,
assuming `N ≥ 2 * r + 1`. -/
def cyclicInterval (N r : ℕ) (hN : 2 * r + 1 ≤ N) : OrientedDigraph (Fin N) where
  out i := (Finset.Icc 1 r).image (fun s => ⟨(i.val + s) % N, Nat.mod_lt _ (by omega)⟩)
  loopless := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨s, hs, hEq⟩
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs2 : s ≤ r := (Finset.mem_Icc.mp hs).2
    have hmod : (i.val + s) % N = i.val := congrArg Fin.val hEq
    have hlt := i.isLt
    by_cases hwrap : i.val + s < N
    · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
    · have : (i.val + s) % N = i.val + s - N := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hwrap), Nat.mod_eq_of_lt (by omega)]
      omega
  oriented := by
    intro i j hij hji
    rcases Finset.mem_image.mp hij with ⟨s, hs, hEq1⟩
    rcases Finset.mem_image.mp hji with ⟨t, ht, hEq2⟩
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs2 : s ≤ r := (Finset.mem_Icc.mp hs).2
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht2 : t ≤ r := (Finset.mem_Icc.mp ht).2
    have hm1 : (i.val + s) % N = j.val := congrArg Fin.val hEq1
    have hm2 : (j.val + t) % N = i.val := congrArg Fin.val hEq2
    have hsum : (i.val + s + t) % N = i.val := by
      rw [← Nat.mod_add_mod, hm1, hm2]
    have hlt := i.isLt
    by_cases hwrap : i.val + (s + t) < N
    · have : (i.val + s + t) % N = i.val + s + t := Nat.mod_eq_of_lt (by omega)
      omega
    · have : (i.val + s + t) % N = i.val + s + t - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- Cyclic shift on `Fin N` by `k`. -/
def shiftFin (N : ℕ) (hN : 0 < N) (k : ℕ) (i : Fin N) : Fin N :=
  ⟨(i.val + k) % N, Nat.mod_lt _ hN⟩

lemma shiftFin_bijective (N : ℕ) (hN : 0 < N) (k : ℕ) :
    Function.Bijective (shiftFin N hN k) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro i j hij
  have hm : (i.val + k) % N = (j.val + k) % N := congrArg Fin.val hij
  have : i.val ≡ j.val [MOD N] := by
    have hk : i.val + k ≡ j.val + k [MOD N] := hm
    exact Nat.ModEq.add_right_cancel' k hk
  exact Fin.ext (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
    exact this)

lemma shiftFin_outSum_eq (N r : ℕ) (hN : 2 * r + 1 ≤ N) (x : Fin N → ℝ) (i : Fin N) :
    outSum (cyclicInterval N r hN) x i =
      ∑ s ∈ Finset.Icc 1 r, x (shiftFin N (by omega) s i) := by
  unfold outSum cyclicInterval
  dsimp only
  rw [Finset.sum_image]
  · rfl
  · intro s₁ hs₁ s₂ hs₂ hEq
    have h1 := Finset.mem_Icc.mp hs₁
    have h2 := Finset.mem_Icc.mp hs₂
    have hm : (i.val + s₁) % N = (i.val + s₂) % N := congrArg Fin.val hEq
    have : s₁ ≡ s₂ [MOD N] := Nat.ModEq.add_left_cancel' i.val hm
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this

lemma shiftFin_add (N : ℕ) (hN : 0 < N) (a b : ℕ) (i : Fin N) :
    shiftFin N hN b (shiftFin N hN a i) = shiftFin N hN (a + b) i := by
  apply Fin.ext
  simp only [shiftFin, Nat.mod_add_mod, add_assoc]

private lemma two_mul_add_one_le {q N r : ℕ} (hq : 3 ≤ q) (hN : q * r + 1 ≤ N) :
    2 * r + 1 ≤ N :=
  le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right r (by omega : 2 ≤ q)) 1) hN

/-- The fundamental cyclic-interval inequality (Turn 12 eq. (12)):
`V_D(x; b) - b^2 ≥ (W - b) * (b - Y)` for all `x ≥ 0` and `b ≥ 0`. -/
theorem cyclicInterval_V_sub_sq_ge {q N r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (hN : q * r + 1 ≤ N)
    (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) (b : ℝ) (_hb : 0 ≤ b) :
    let D := cyclicInterval N r (two_mul_add_one_le hq hN)
    let W := ∑ i : Fin N, x i
    let Y := ∑ i : Fin N, residual q D x b i
    (W - b) * (b - Y) ≤ thresholdV q D x b - b ^ 2 := by
  intro D W Y
  have hN2 : 2 * r + 1 ≤ N := two_mul_add_one_le hq hN
  have hNpos : 0 < N := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set h : ℕ := q - 2 with hh_def
  have hh1 : 1 ≤ h := by omega
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hh_cast : (h : ℝ) = (q : ℝ) - 2 := by
    rw [hh_def, Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  let y : Fin N → ℝ := residual q D x b
  have hy_nn : ∀ i, 0 ≤ y i := fun i => le_max_left _ _
  have hy_ge : ∀ i, b - (q : ℝ) * outSum D x i ≤ y i := fun i => le_max_right _ _
  have hout_ge : ∀ i, (b - y i) / (q : ℝ) ≤ outSum D x i := by
    intro i
    rw [div_le_iff₀ hqpos]
    linarith [hy_ge i]
  -- Offset helper: `shiftFin N hNpos d i` for `1 ≤ d ≤ q * r` are all distinct and ≠ i.
  have hoff_inj : ∀ i : Fin N, ∀ d₁ d₂ : ℕ, d₁ ≤ q * r → d₂ ≤ q * r →
      shiftFin N hNpos d₁ i = shiftFin N hNpos d₂ i → d₁ = d₂ := by
    intro i d₁ d₂ hd₁ hd₂ hEq
    have hm : (i.val + d₁) % N = (i.val + d₂) % N := congrArg Fin.val hEq
    have : d₁ ≡ d₂ [MOD N] := Nat.ModEq.add_left_cancel' i.val hm
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  -- Inequality (12a): x i ≤ W - b + (1/q) ∑_{j=0}^{q-1} y_{i + j*r}.
  have h12a : ∀ i : Fin N,
      x i ≤ W - b + (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, y (shiftFin N hNpos (j * r) i) := by
    intro i
    have hwin_sum : ∑ j ∈ Finset.range q, outSum D x (shiftFin N hNpos (j * r) i) =
        ∑ d ∈ Finset.Icc 1 (q * r), x (shiftFin N hNpos d i) := by
      have hexp : ∀ j, outSum D x (shiftFin N hNpos (j * r) i) =
          ∑ s ∈ Finset.Icc 1 r, x (shiftFin N hNpos (j * r + s) i) := by
        intro j
        rw [shiftFin_outSum_eq N r hN2 x (shiftFin N hNpos (j * r) i)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [shiftFin_add]
      simp_rw [hexp]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => p.1 * r + p.2) ?_ ?_ ?_ ?_
      · rintro ⟨j, s⟩ hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
        simp only [Finset.mem_Icc]
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨j₁, s₁⟩ hp₁ ⟨j₂, s₂⟩ hp₂ hEq
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
        have hj : j₁ = j₂ := by nlinarith
        have hs : s₁ = s₂ := by nlinarith
        exact Prod.ext hj hs
      · intro d hd
        simp only [Finset.mem_Icc] at hd
        refine ⟨((d - 1) / r, (d - 1) % r + 1), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          have hdm : (d - 1) % r < r := Nat.mod_lt _ (by omega)
          have hdd : (d - 1) / r < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          exact ⟨hdd, by omega, by omega⟩
        · have hdiv := Nat.div_add_mod (d - 1) r
          have hmc : r * ((d - 1) / r) = (d - 1) / r * r := mul_comm _ _
          dsimp only
          omega
      · intro p _; rfl
    have hdisj : x i + ∑ d ∈ Finset.Icc 1 (q * r), x (shiftFin N hNpos d i) ≤ W := by
      have h0 : x i = x (shiftFin N hNpos 0 i) := by
        congr 1; apply Fin.ext; simp [shiftFin, Nat.mod_eq_of_lt i.isLt]
      rw [h0]
      have hins : ∑ d ∈ insert 0 (Finset.Icc 1 (q * r)), x (shiftFin N hNpos d i) =
          x (shiftFin N hNpos 0 i) + ∑ d ∈ Finset.Icc 1 (q * r), x (shiftFin N hNpos d i) := by
        rw [Finset.sum_insert (by simp)]
      rw [← hins]
      have himg : ∑ d ∈ insert 0 (Finset.Icc 1 (q * r)), x (shiftFin N hNpos d i) =
          ∑ v ∈ (insert 0 (Finset.Icc 1 (q * r))).image (fun d => shiftFin N hNpos d i), x v := by
        rw [Finset.sum_image]
        intro d₁ hd₁ d₂ hd₂ hEq
        have hd1 : d₁ ≤ q * r := by
          rcases Finset.mem_insert.mp hd₁ with rfl | hd1
          · omega
          · exact (Finset.mem_Icc.mp hd1).2
        have hd2 : d₂ ≤ q * r := by
          rcases Finset.mem_insert.mp hd₂ with rfl | hd2
          · omega
          · exact (Finset.mem_Icc.mp hd2).2
        exact hoff_inj i d₁ d₂ hd1 hd2 hEq
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hx v
    have hlo : ∑ j ∈ Finset.range q, (b - y (shiftFin N hNpos (j * r) i)) / (q : ℝ) ≤
        ∑ j ∈ Finset.range q, outSum D x (shiftFin N hNpos (j * r) i) :=
      Finset.sum_le_sum fun j _ => hout_ge _
    have hlo_eq : ∑ j ∈ Finset.range q, (b - y (shiftFin N hNpos (j * r) i)) / (q : ℝ) =
        b - (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, y (shiftFin N hNpos (j * r) i) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp
    rw [hlo_eq, hwin_sum] at hlo
    linarith
  -- Every vertex in the middle h windows (1 ≤ j ≤ h) is a gap from i.
  have hmid_gap : ∀ (i : Fin N) (d : ℕ), r + 1 ≤ d → d ≤ (q - 1) * r →
      D.gap i (shiftFin N hNpos d i) := by
    intro i d hd1 hd2
    have hdl : d ≤ q * r :=
      le_trans hd2 (Nat.mul_le_mul_right r (Nat.sub_le q 1))
    have hne : i ≠ shiftFin N hNpos d i := by
      intro hEq
      have h0 : shiftFin N hNpos 0 i = shiftFin N hNpos d i := by
        convert hEq using 1
        apply Fin.ext; simp [shiftFin, Nat.mod_eq_of_lt i.isLt]
      have := hoff_inj i 0 d (by omega) hdl h0
      omega
    have hnot_out : shiftFin N hNpos d i ∉ D.out i := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨s, hs, hEq⟩
      have hs' := Finset.mem_Icc.mp hs
      have hEq' : shiftFin N hNpos s i = shiftFin N hNpos d i := hEq
      have hsr : s ≤ q * r := le_trans hs'.2 (le_mul_of_one_le_left (Nat.zero_le r) (by omega : 1 ≤ q))
      have := hoff_inj i s d hsr hdl hEq'
      omega
    have hnot_in : i ∉ D.out (shiftFin N hNpos d i) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hEq⟩
      have ht' := Finset.mem_Icc.mp ht
      have hEq' : shiftFin N hNpos (d + t) i = shiftFin N hNpos 0 i := by
        rw [← shiftFin_add]
        have hi0 : shiftFin N hNpos 0 i = i := Fin.ext (by simp [shiftFin, Nat.mod_eq_of_lt i.isLt])
        rw [hi0]
        exact hEq
      have hdt : d + t ≤ q * r := by
        calc d + t ≤ (q - 1) * r + r := Nat.add_le_add hd2 ht'.2
          _ = (q - 1 + 1) * r := by rw [add_mul, one_mul]
          _ = q * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      have := hoff_inj i (d + t) 0 hdt (by omega) hEq'
      omega
    exact ⟨hne, hnot_out, hnot_in⟩
  -- Inequality (12b): (q/h) ∑_{gap i v} x v ≥ b - (1/h) ∑_{j ∈ Icc 1 h} y_{i + j*r}.
  have h12b : ∀ i : Fin N,
      b - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (shiftFin N hNpos (j * r) i) ≤
      ((q : ℝ) / (h : ℝ)) * ∑ v : Fin N, if D.gap i v then x v else 0 := by
    intro i
    have hmid_le : ∑ j ∈ Finset.Icc 1 h, outSum D x (shiftFin N hNpos (j * r) i) ≤
        ∑ v : Fin N, if D.gap i v then x v else 0 := by
      have hexp : ∀ j, outSum D x (shiftFin N hNpos (j * r) i) =
          ∑ s ∈ Finset.Icc 1 r, x (shiftFin N hNpos (j * r + s) i) := by
        intro j
        rw [shiftFin_outSum_eq N r hN2 x (shiftFin N hNpos (j * r) i)]
        refine Finset.sum_congr rfl fun s _ => by rw [shiftFin_add]
      simp_rw [hexp]
      rw [← Finset.sum_product']
      have himg : ∑ p ∈ Finset.Icc 1 h ×ˢ Finset.Icc 1 r, x (shiftFin N hNpos (p.1 * r + p.2) i) =
          ∑ v ∈ (Finset.Icc 1 h ×ˢ Finset.Icc 1 r).image
            (fun p => shiftFin N hNpos (p.1 * r + p.2) i), x v := by
        rw [Finset.sum_image]
        intro ⟨j₁, s₁⟩ hp₁ ⟨j₂, s₂⟩ hp₂ hEq
        have hp1 := Finset.mem_product.mp hp₁
        have hp2 := Finset.mem_product.mp hp₂
        have hj1 := Finset.mem_Icc.mp hp1.1
        have hs1 := Finset.mem_Icc.mp hp1.2
        have hj2 := Finset.mem_Icc.mp hp2.1
        have hs2 := Finset.mem_Icc.mp hp2.2
        have hbd1 : j₁ * r + s₁ ≤ q * r := by
          calc j₁ * r + s₁ ≤ h * r + r := Nat.add_le_add (Nat.mul_le_mul_right r hj1.2) hs1.2
            _ = (h + 1) * r := by rw [add_mul, one_mul]
            _ ≤ q * r := Nat.mul_le_mul_right r (by omega)
        have hbd2 : j₂ * r + s₂ ≤ q * r := by
          calc j₂ * r + s₂ ≤ h * r + r := Nat.add_le_add (Nat.mul_le_mul_right r hj2.2) hs2.2
            _ = (h + 1) * r := by rw [add_mul, one_mul]
            _ ≤ q * r := Nat.mul_le_mul_right r (by omega)
        have hdEq := hoff_inj i (j₁ * r + s₁) (j₂ * r + s₂) hbd1 hbd2 hEq
        have hjEq : j₁ = j₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (j₁ + 1) * r ≤ j₂ * r := Nat.mul_le_mul_right r hlt
            rw [add_mul, one_mul] at this
            omega
          · have : (j₂ + 1) * r ≤ j₁ * r := Nat.mul_le_mul_right r hgt
            rw [add_mul, one_mul] at this
            omega
        subst hjEq
        exact Prod.ext rfl (by omega)
      rw [himg, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hx v
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨j, s⟩, hp, rfl⟩
      have hp' := Finset.mem_product.mp hp
      have hj := Finset.mem_Icc.mp hp'.1
      have hs := Finset.mem_Icc.mp hp'.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlo : r + 1 ≤ j * r + s := by
        calc r + 1 = 1 * r + 1 := by ring
          _ ≤ j * r + s := Nat.add_le_add (Nat.mul_le_mul_right r hj.1) hs.1
      have hhi : j * r + s ≤ (q - 1) * r := by
        calc j * r + s ≤ h * r + r := Nat.add_le_add (Nat.mul_le_mul_right r hj.2) hs.2
          _ = (h + 1) * r := by rw [add_mul, one_mul]
          _ = (q - 1) * r := by congr 1; omega
      exact hmid_gap i (j * r + s) hlo hhi
    have hlo : ∑ j ∈ Finset.Icc 1 h, (b - y (shiftFin N hNpos (j * r) i)) / (q : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 h, outSum D x (shiftFin N hNpos (j * r) i) :=
      Finset.sum_le_sum fun j _ => hout_ge _
    have hlo_eq : ∑ j ∈ Finset.Icc 1 h, (b - y (shiftFin N hNpos (j * r) i)) / (q : ℝ) =
        ((h : ℝ) / (q : ℝ)) *
          (b - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (shiftFin N hNpos (j * r) i)) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      have hcard : h + 1 - 1 = h := by omega
      rw [hcard, nsmul_eq_mul]
      field_simp
    have hcomb := le_trans (hlo_eq ▸ hlo) hmid_le
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hqpos.le hhpos.le)
    have hcancel : ((q : ℝ) / (h : ℝ)) * ((h : ℝ) / (q : ℝ)) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  -- Multiply (12b) by x i and sum over i.
  have hsum_gap : b * W - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h,
        ∑ i : Fin N, x i * y (shiftFin N hNpos (j * r) i) ≤
      ((q : ℝ) / (h : ℝ)) * gapQuad D x := by
    have hpt : ∀ i : Fin N,
        x i * (b - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (shiftFin N hNpos (j * r) i)) ≤
        x i * (((q : ℝ) / (h : ℝ)) * ∑ v : Fin N, if D.gap i v then x v else 0) :=
      fun i => mul_le_mul_of_nonneg_left (h12b i) (hx i)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) => hpt i
    have hlhs : ∑ i : Fin N,
          x i * (b - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (shiftFin N hNpos (j * r) i)) =
        b * W - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h,
          ∑ i : Fin N, x i * y (shiftFin N hNpos (j * r) i) := by
      have hexp : ∀ i : Fin N,
          x i * (b - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (shiftFin N hNpos (j * r) i)) =
          b * x i - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, x i * y (shiftFin N hNpos (j * r) i) := by
        intro i
        rw [mul_sub]
        congr 1
        · ring
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hrhs : ∑ i : Fin N,
          x i * (((q : ℝ) / (h : ℝ)) * ∑ v : Fin N, if D.gap i v then x v else 0) =
        ((q : ℝ) / (h : ℝ)) * gapQuad D x := by
      simp only [gapQuad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hg : D.gap i v
      · simp only [hg, ↓reduceIte]; ring
      · simp [hg]
    rw [hlhs, hrhs] at hs
    exact hs
  -- Shifted correlation bound: ∑ i, y_{i + k*r} * y_{i + j*r} ≤ ∑ i, y_i^2.
  have hcorr : ∀ k j : ℕ,
      ∑ i : Fin N, y (shiftFin N hNpos (k * r) i) * y (shiftFin N hNpos (j * r) i) ≤
      ∑ i : Fin N, (y i) ^ 2 := by
    intro k j
    have hpt : ∀ i : Fin N,
        y (shiftFin N hNpos (k * r) i) * y (shiftFin N hNpos (j * r) i) ≤
        ((y (shiftFin N hNpos (k * r) i)) ^ 2 + (y (shiftFin N hNpos (j * r) i)) ^ 2) / 2 := by
      intro i; nlinarith [sq_nonneg (y (shiftFin N hNpos (k * r) i) - y (shiftFin N hNpos (j * r) i))]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) => hpt i
    have he1 : ∑ i : Fin N, (y (shiftFin N hNpos (k * r) i)) ^ 2 = ∑ i : Fin N, (y i) ^ 2 :=
      (Equiv.ofBijective _ (shiftFin_bijective N hNpos (k * r))).sum_comp (fun i => (y i) ^ 2)
    have he2 : ∑ i : Fin N, (y (shiftFin N hNpos (j * r) i)) ^ 2 = ∑ i : Fin N, (y i) ^ 2 :=
      (Equiv.ofBijective _ (shiftFin_bijective N hNpos (j * r))).sum_comp (fun i => (y i) ^ 2)
    rw [← Finset.sum_div, Finset.sum_add_distrib, he1, he2] at hs
    linarith
  -- For each j, ∑ i, x_i * y_{i + j*r} ≤ (W - b) * Y + ∑ i, y_i^2.
  have hcross : ∀ j : ℕ,
      ∑ i : Fin N, x i * y (shiftFin N hNpos (j * r) i) ≤
      (W - b) * Y + ∑ i : Fin N, (y i) ^ 2 := by
    intro j
    have hpt : ∀ i : Fin N,
        x i * y (shiftFin N hNpos (j * r) i) ≤
        (W - b) * y (shiftFin N hNpos (j * r) i) +
        (1 / (q : ℝ)) * ∑ k ∈ Finset.range q,
          y (shiftFin N hNpos (k * r) i) * y (shiftFin N hNpos (j * r) i) := by
      intro i
      have hm := mul_le_mul_of_nonneg_right (h12a i) (hy_nn (shiftFin N hNpos (j * r) i))
      have heq : (W - b + (1 / (q : ℝ)) * ∑ k ∈ Finset.range q, y (shiftFin N hNpos (k * r) i)) *
            y (shiftFin N hNpos (j * r) i) =
          (W - b) * y (shiftFin N hNpos (j * r) i) +
          (1 / (q : ℝ)) * ∑ k ∈ Finset.range q,
            y (shiftFin N hNpos (k * r) i) * y (shiftFin N hNpos (j * r) i) := by
        rw [add_mul, mul_assoc, Finset.sum_mul]
      linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hs
    have hy_shift : ∑ i : Fin N, y (shiftFin N hNpos (j * r) i) = Y :=
      (Equiv.ofBijective _ (shiftFin_bijective N hNpos (j * r))).sum_comp y
    have hck : ∑ k ∈ Finset.range q,
          ∑ i : Fin N, y (shiftFin N hNpos (k * r) i) * y (shiftFin N hNpos (j * r) i) ≤
        (q : ℝ) * ∑ i : Fin N, (y i) ^ 2 := by
      calc ∑ k ∈ Finset.range q,
            ∑ i : Fin N, y (shiftFin N hNpos (k * r) i) * y (shiftFin N hNpos (j * r) i)
          ≤ ∑ _k ∈ Finset.range q, ∑ i : Fin N, (y i) ^ 2 :=
            Finset.sum_le_sum fun k _ => hcorr k j
        _ = (q : ℝ) * ∑ i : Fin N, (y i) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hy_shift] at hs
    have hqinv := mul_le_mul_of_nonneg_left hck (div_nonneg zero_le_one hqpos.le)
    have hcancel : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at hqinv
    linarith
  have havg : (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h,
        ∑ i : Fin N, x i * y (shiftFin N hNpos (j * r) i) ≤
      (W - b) * Y + ∑ i : Fin N, (y i) ^ 2 := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 1 h) => hcross j
    rw [Finset.sum_const, Nat.card_Icc] at hsum
    have hcard : h + 1 - 1 = h := by omega
    rw [hcard, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hhpos.le)
    have hcancel : (1 / (h : ℝ)) * (h : ℝ) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  unfold thresholdV
  rw [← hh_cast]
  linarith

/-- Derivative of the squared positive part `(max 0 s)^2` is `2 * max 0 s` everywhere on `ℝ`. -/
lemma hasDerivAt_max_zero_sq (s : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 s) s := by
  by_cases hpos : 0 < s
  · have hEq : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[nhds s] fun t : ℝ => t ^ 2 := by
      filter_upwards [lt_mem_nhds hpos] with t ht
      rw [max_eq_right ht.le]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    rw [max_eq_right hpos.le]
    exact hd.congr_of_eventuallyEq hEq
  · by_cases hneg : s < 0
    · have hEq : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[nhds s] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds hneg] with t ht
        simp [max_eq_left ht.le]
      have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
      rw [max_eq_left hneg.le, mul_zero]
      exact hd.congr_of_eventuallyEq hEq
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hs0
      simp only [max_self, mul_zero]
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul, mul_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with t ht
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht ⊢
      have h1 : 0 ≤ max 0 t := le_max_left _ _
      have h2 : max 0 t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : (max 0 t) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h1 h2 2
      have hmul : |t| ^ 2 ≤ c * |t| := by
        have := mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)
        simpa [sq] using this
      exact le_trans hsq hmul

/-- Every cyclic interval digraph `C_N^{1..r}` with `q ≥ 3`, `r ≥ 1`, `N ≥ q * r + 1` satisfies
the threshold inequality at all nonnegative weights `x ≥ 0` and thresholds `b ≥ 0`. -/
theorem threshold_cyclic_interval {q N r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (hN : q * r + 1 ≤ N) :
    SatisfiesThreshold q (cyclicInterval N r (two_mul_add_one_le hq hN)) := by
  have hN2 : 2 * r + 1 ≤ N := two_mul_add_one_le hq hN
  set D := cyclicInterval N r hN2
  have hNpos : 0 < N := by omega
  have hc_nn : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 2) := by
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  intro x b hx hb
  by_cases hb0 : b = 0
  · subst hb0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    unfold thresholdV
    exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (mul_nonneg hc_nn (gapQuad_nonneg D hx))
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  set c : ℝ := ((q : ℝ) / ((q : ℝ) - 2)) * gapQuad D x with hc_def
  have hc_nonneg : 0 ≤ c := mul_nonneg hc_nn (gapQuad_nonneg D hx)
  set u : Fin N → ℝ := fun i => (q : ℝ) * outSum D x i with hu_def
  have hu_nn : ∀ i, 0 ≤ u i := fun i => mul_nonneg (Nat.cast_nonneg q) (outSum_nonneg D hx i)
  let φ : ℝ → ℝ := fun t => ∑ i : Fin N, (max 0 (b - t * u i)) ^ 2 + c * t ^ 2
  have hφ_eq : ∀ t : ℝ, φ t = thresholdV q D (fun i => t * x i) b := by
    intro t
    unfold thresholdV residual
    simp only [φ, u, outSum_smul, gapQuad_smul, hc_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring_nf
    · ring
  -- Choose T ≥ 1 large enough that every positive u_i satisfies b - T * u_i ≤ 0.
  set T : ℝ := 1 + ∑ i : Fin N, if 0 < u i then b / u i else 0 with hT_def
  have hT_ge1 : 1 ≤ T := by
    have : 0 ≤ ∑ i : Fin N, if 0 < u i then b / u i else 0 := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs with h
      · exact div_nonneg hbpos.le h.le
      · exact le_rfl
    linarith
  have hT_kill : ∀ i : Fin N, 0 < u i → b - T * u i ≤ 0 := by
    intro i hi
    have hle : b / u i ≤ T := by
      have hterm : b / u i ≤ ∑ k : Fin N, if 0 < u k then b / u k else 0 := by
        calc b / u i = (if 0 < u i then b / u i else 0) := by simp [hi]
          _ ≤ ∑ k : Fin N, (if 0 < u k then b / u k else 0) :=
              Finset.single_le_sum (f := fun k : Fin N => if 0 < u k then b / u k else 0)
                (fun k _ => by
                  by_cases hk : 0 < u k
                  · simp [hk, div_nonneg hbpos.le hk.le]
                  · simp [hk]) (mem_univ i)
      linarith
    have := mul_le_mul_of_nonneg_right hle hi.le
    rw [div_mul_cancel₀ _ hi.ne'] at this
    linarith
  have hφ_cont : Continuous φ := by
    refine Continuous.add ?_ (continuous_const.mul (continuous_pow 2))
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_const.max (continuous_const.sub (continuous_id.mul continuous_const))).pow 2
  obtain ⟨tstar, htstar_mem, htstar_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ T))
      hφ_cont.continuousOn
  have htstar_global : ∀ t : ℝ, 0 ≤ t → φ tstar ≤ φ t := by
    intro t ht
    by_cases hle : t ≤ T
    · exact htstar_min ⟨ht, hle⟩
    · have hgt : T ≤ t := (not_le.mp hle).le
      have hT_le_t : φ T ≤ φ t := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hT_ge1]) hgt 2) hc_nonneg)
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hui : 0 < u i
        · have h1 : b - T * u i ≤ 0 := hT_kill i hui
          have h2 : b - t * u i ≤ 0 := by
            have := mul_le_mul_of_nonneg_right hgt hui.le
            linarith only [h1, this]
          simp [max_eq_left h1, max_eq_left h2]
        · have hu0 : u i = 0 := le_antisymm (not_lt.mp hui) (hu_nn i)
          simp [hu0]
      exact le_trans (htstar_min ⟨by linarith, le_rfl⟩) hT_le_t
  suffices hmin : b ^ 2 ≤ φ tstar by
    have := le_trans hmin (htstar_global 1 zero_le_one)
    simpa [hφ_eq 1] using this
  by_contra hlt
  push Not at hlt
  -- tstar > 0 because φ(0) = N * b^2 ≥ b^2.
  have hφ0 : b ^ 2 ≤ φ 0 := by
    have hsum0 : ∑ i : Fin N, (max 0 (b - 0 * u i)) ^ 2 = (N : ℝ) * b ^ 2 := by
      simp [max_eq_right hbpos.le]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    simp only [φ, hsum0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    exact le_mul_of_one_le_left (sq_nonneg b) hN1
  have htstar_pos : 0 < tstar := by
    have ht0 : 0 ≤ tstar := htstar_mem.1
    by_contra hle
    have : tstar = 0 := le_antisymm (not_lt.mp hle) ht0
    rw [this] at hlt
    linarith
  -- Compute derivative of φ at tstar.
  have hderiv : HasDerivAt φ
      (∑ i : Fin N, (-2 * u i * max 0 (b - tstar * u i)) + 2 * c * tstar) tstar := by
    have hsum_d : HasDerivAt (fun t : ℝ => ∑ i : Fin N, (max 0 (b - t * u i)) ^ 2)
        (∑ i : Fin N, (-2 * u i * max 0 (b - tstar * u i))) tstar := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => b - t * u i) (-u i) tstar := by
        have h1 : HasDerivAt (fun _ : ℝ => b) 0 tstar := hasDerivAt_const tstar b
        have h2 : HasDerivAt (fun t : ℝ => t * u i) (1 * u i) tstar :=
          (hasDerivAt_id tstar).mul_const (u i)
        convert h1.sub h2 using 1
        ring
      have hcomp := (hasDerivAt_max_zero_sq (b - tstar * u i)).comp tstar hlin
      exact hcomp.congr_deriv (by ring)
    have hq_d : HasDerivAt (fun t : ℝ => c * t ^ 2) (2 * c * tstar) tstar := by
      have h1 := (hasDerivAt_pow 2 tstar).const_mul c
      convert h1 using 1
      ring
    exact hsum_d.add hq_d
  have hloc : IsLocalMin φ tstar := by
    filter_upwards [lt_mem_nhds htstar_pos] with t ht
    exact htstar_global t ht.le
  have hderiv0 : ∑ i : Fin N, (-2 * u i * max 0 (b - tstar * u i)) + 2 * c * tstar = 0 :=
    hloc.hasDerivAt_eq_zero hderiv
  -- Multiply by tstar / 2 to get φ(tstar) = b * Y.
  set xstar : Fin N → ℝ := fun i => tstar * x i with hxstar_def
  set ystar : Fin N → ℝ := residual q D xstar b with hystar_def
  set W : ℝ := ∑ i : Fin N, xstar i with hW_def
  set Y : ℝ := ∑ i : Fin N, ystar i with hY_def
  have hxstar_nn : ∀ i, 0 ≤ xstar i := fun i => mul_nonneg htstar_pos.le (hx i)
  have hystar_eq : ∀ i, ystar i = max 0 (b - tstar * u i) := by
    intro i
    simp [ystar, residual, xstar, u, outSum_smul]
    ring_nf
  have hV_eq_bY : φ tstar = b * Y := by
    have hkey : ∀ i : Fin N,
        tstar * u i * max 0 (b - tstar * u i) =
        b * max 0 (b - tstar * u i) - (max 0 (b - tstar * u i)) ^ 2 := by
      intro i
      by_cases h : 0 ≤ b - tstar * u i
      · rw [max_eq_right h]; ring
      · rw [max_eq_left (not_le.mp h).le]; ring
    have hmul : tstar * (∑ i : Fin N, (-2 * u i * max 0 (b - tstar * u i)) + 2 * c * tstar) = 0 := by
      rw [hderiv0, mul_zero]
    rw [mul_add, Finset.mul_sum] at hmul
    have hterm : ∑ i : Fin N, tstar * (-2 * u i * max 0 (b - tstar * u i)) =
        -2 * ∑ i : Fin N, (b * ystar i - (ystar i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hystar_eq i]
      linarith [hkey i]
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hmul
    change (∑ i : Fin N, (max 0 (b - tstar * u i)) ^ 2) + c * tstar ^ 2 = b * Y
    have hsum_y : ∑ i : Fin N, (max 0 (b - tstar * u i)) ^ 2 = ∑ i : Fin N, (ystar i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hystar_eq i]
    rw [hsum_y]
    linarith only [hmul]
  have hY_lt_b : Y < b := by
    rw [hV_eq_bY] at hlt
    by_contra hge
    have : b ^ 2 ≤ b * Y := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (not_lt.mp hge) hbpos.le
    linarith only [hlt, this]
  -- Degree double count: ∑ i, outSum D xstar i = r * W.
  have hdeg_sum : ∑ i : Fin N, outSum D xstar i = (r : ℝ) * W := by
    have hexp : ∀ i : Fin N, outSum D xstar i =
        ∑ s ∈ Finset.Icc 1 r, xstar (shiftFin N hNpos s i) :=
      shiftFin_outSum_eq N r hN2 xstar
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hsh : ∀ s : ℕ, ∑ i : Fin N, xstar (shiftFin N hNpos s i) = W := fun s =>
      (Equiv.ofBijective _ (shiftFin_bijective N hNpos s)).sum_comp xstar
    simp_rw [hsh]
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : r + 1 - 1 = r := by omega
    rw [hcard, nsmul_eq_mul]
  -- Y ≥ N * b - q * r * W implies W > b.
  have hY_lb : (N : ℝ) * b - (q : ℝ) * (r : ℝ) * W ≤ Y := by
    calc (N : ℝ) * b - (q : ℝ) * (r : ℝ) * W
        = ∑ i : Fin N, (b - (q : ℝ) * outSum D xstar i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, hdeg_sum]
            ring
      _ ≤ ∑ i : Fin N, ystar i := Finset.sum_le_sum fun i _ => le_max_right _ _
  have hW_gt_b : b < W := by
    have hNge : ((q : ℝ) * (r : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN
    have hqr_pos : (0 : ℝ) < (q : ℝ) * (r : ℝ) := by
      exact_mod_cast (by nlinarith : 0 < q * r)
    have hNb : ((q : ℝ) * (r : ℝ) + 1) * b ≤ (N : ℝ) * b :=
      mul_le_mul_of_nonneg_right hNge hbpos.le
    have h1 : (q : ℝ) * (r : ℝ) * b < (q : ℝ) * (r : ℝ) * W := by
      linarith only [hY_lt_b, hY_lb, hNb]
    exact lt_of_mul_lt_mul_left h1 hqr_pos.le
  -- Contradict (12)!
  have h12 : (W - b) * (b - Y) ≤ thresholdV q D xstar b - b ^ 2 :=
    cyclicInterval_V_sub_sq_ge hq hr hN xstar hxstar_nn b hbpos.le
  change (W - b) * (b - Y) ≤ thresholdV q D (fun i => tstar * x i) b - b ^ 2 at h12
  rw [← hφ_eq tstar] at h12
  have hpos_prod : 0 < (W - b) * (b - Y) := mul_pos (sub_pos.mpr hW_gt_b) (sub_pos.mpr hY_lt_b)
  linarith only [hlt, hV_eq_bY, h12, hpos_prod]

end CyclicInterval

end DATG
