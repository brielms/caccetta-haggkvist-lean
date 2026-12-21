import Mathlib

/-!
# DATG Module 5: Triangle-Free Threshold Theorem, Walk Theorem, and Tight Commutators

Formalizes Turn 14 (`dag_turn14_trackA.md` §2 Theorem 1 `(8)–(13)` and §6 Theorem 3 `(18)`):
1. **Cutoff `q = 3` (all orientations of undirected triangle-free graphs):**
   - `mantel_quad`: `4 * ∑ i, y_i * ∑_{j ∈ O_i} y_j ≤ (∑ i, y_i)^2` for `y ≥ 0` on any
     triangle-free oriented digraph.
   - `threshold_linear_triFree_q3` (`(8)–(10)`):
     `F x = Aᵀ y ∧ 3 A x + y ≥ 1 ∧ x, y ≥ 0 → ∑ y ≥ 1`.
   - `threshold_triFree_q3`: `SatisfiesThreshold 3 D` for all `x ≥ 0, b ≥ 0`.
   - `threshold_triFree_q3_eq_iff` (equality classification for `b = 1, x ≠ 0`):
     `V_D(x; 1) = 1` iff on `T = supp x`, `3 * outSum x i ≥ 1` for all `i ∉ T`, and either
     (a) `|T| = 1`, (b) `|T| = 2` with a single arc `u → v` and `x v ≥ 1/3`, or
     (c) `|T| = 4` inducing a directed 4-cycle with `x_i = 1/4` for all `i ∈ T`.
2. **General cutoffs `q ≥ 4` (no short cycles, no short shortcuts, no 2-step diamonds):**
   - `threshold_linear_walk_ge4` (`(8), (9), (11)–(13)`): redistribution around a shortest directed cycle.
   - `threshold_walk_ge4`: `SatisfiesThreshold q D` for all `x ≥ 0, b ≥ 0`.
3. **Normalized tight commutator substitution law (Turn 14 Theorem 3, `(18)`):**
   - `commutator_subst_exact`: `D'_{ia, jb} = D_{ij} + (if i = j then D^i_{ab} else 0)`.
   - `commutator_tight_interval_zero` and `commutator_interval_tree_zero`:
     every finite substitution tree of tight cyclic intervals `C_{qd+1}^{1..d}` has `D = 0`.
-/

namespace DATG.Turn14

open scoped BigOperators Matrix
open Finset

/-! ### Core definitions -/

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite loopless oriented digraph given by out-neighborhoods `out`. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v
  oriented : ∀ v u, u ∈ out v → v ∉ out u

/-- In-neighborhood of `v`. -/
def OrientedDigraph.inn (D : OrientedDigraph V) (v : V) : Finset V :=
  Finset.univ.filter fun u => v ∈ D.out u

lemma mem_inn {D : OrientedDigraph V} {u v : V} : u ∈ D.inn v ↔ v ∈ D.out u := by
  simp [OrientedDigraph.inn]

/-- Undirected adjacency predicate. -/
def OrientedDigraph.adj (D : OrientedDigraph V) (i j : V) : Prop :=
  j ∈ D.out i ∨ i ∈ D.out j

instance (D : OrientedDigraph V) (i j : V) : Decidable (D.adj i j) := by
  unfold OrientedDigraph.adj; infer_instance

/-- Undirected gap predicate: distinct vertices with no arc in either direction. -/
def OrientedDigraph.gap (D : OrientedDigraph V) (i j : V) : Prop :=
  i ≠ j ∧ j ∉ D.out i ∧ i ∉ D.out j

instance (D : OrientedDigraph V) (i j : V) : Decidable (D.gap i j) := by
  unfold OrientedDigraph.gap; infer_instance

/-- Gap neighborhood of `i`. -/
def OrientedDigraph.gapSet (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.gap i j

/-- Undirected triangle-freeness: no three vertices are pairwise adjacent. -/
def OrientedDigraph.UndirTriFree (D : OrientedDigraph V) : Prop :=
  ∀ i j k : V, D.adj i j → D.adj j k → ¬ D.adj i k

/-- Directed walk of exact length `k` from `u` to `v`. -/
inductive DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | nil (u : V) : DirWalk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → DirWalk D k w v → DirWalk D (k + 1) u v

lemma DirWalk.append {D : OrientedDigraph V} {k₁ k₂ : ℕ} {u w v : V}
    (h1 : DirWalk D k₁ u w) (h2 : DirWalk D k₂ w v) : DirWalk D (k₁ + k₂) u v := by
  induction h1 with
  | nil => simpa using h2
  | cons hstep _ ih =>
    simpa [Nat.succ_add] using DirWalk.cons hstep (ih h2)

/-- `q`-free: no directed cycle (closed walk from `u` to `u`) of length `1 ≤ k ≤ q`. -/
def OrientedDigraph.QFree (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ q → ∀ u : V, ¬ DirWalk D k u u

/-- No short shortcut: no arc `u → v` shares endpoints with a directed walk of length `2..q-1`. -/
def OrientedDigraph.NoShortShortcut (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ q - 1 → ∀ u v : V, v ∈ D.out u → ¬ DirWalk D k u v

/-- No two-step diamond: at most one directed 2-path between any two vertices. -/
def OrientedDigraph.NoTwoStepDiamond (D : OrientedDigraph V) : Prop :=
  ∀ u v w₁ w₂ : V, w₁ ∈ D.out u → v ∈ D.out w₁ → w₂ ∈ D.out u → v ∈ D.out w₂ → w₁ = w₂

/-- Induced subgraph on a subtype `{v : V // v ∈ T}`. -/
def OrientedDigraph.induce (D : OrientedDigraph V) (T : Finset V) :
    OrientedDigraph {v : V // v ∈ T} where
  out x := Finset.univ.filter fun y => y.val ∈ D.out x.val
  loopless x h := D.loopless x.val (Finset.mem_filter.mp h).2
  oriented x y hxy hyx :=
    D.oriented x.val y.val (Finset.mem_filter.mp hxy).2 (Finset.mem_filter.mp hyx).2

lemma DirWalk.map_induce {D : OrientedDigraph V} {T : Finset V} {k : ℕ}
    {u v : {w : V // w ∈ T}} (hw : DirWalk (D.induce T) k u v) :
    DirWalk D k u.val v.val := by
  induction hw with
  | nil x => exact DirWalk.nil x.val
  | cons hstep _ ih => exact DirWalk.cons (Finset.mem_filter.mp hstep).2 ih

lemma OrientedDigraph.induce_undirTriFree {D : OrientedDigraph V} (h : D.UndirTriFree)
    (T : Finset V) : (D.induce T).UndirTriFree := by
  intro i j k h1 h2 h3
  have h1' : D.adj i.val j.val := by
    rcases h1 with h1 | h1
    · exact Or.inl (Finset.mem_filter.mp h1).2
    · exact Or.inr (Finset.mem_filter.mp h1).2
  have h2' : D.adj j.val k.val := by
    rcases h2 with h2 | h2
    · exact Or.inl (Finset.mem_filter.mp h2).2
    · exact Or.inr (Finset.mem_filter.mp h2).2
  have h3' : D.adj i.val k.val := by
    rcases h3 with h3 | h3
    · exact Or.inl (Finset.mem_filter.mp h3).2
    · exact Or.inr (Finset.mem_filter.mp h3).2
  exact h i.val j.val k.val h1' h2' h3'

lemma OrientedDigraph.induce_qFree {q : ℕ} {D : OrientedDigraph V} (h : D.QFree q)
    (T : Finset V) : (D.induce T).QFree q :=
  fun k hk1 hk2 u hw => h k hk1 hk2 u.val hw.map_induce

lemma OrientedDigraph.induce_noShortShortcut {q : ℕ} {D : OrientedDigraph V}
    (h : D.NoShortShortcut q) (T : Finset V) : (D.induce T).NoShortShortcut q :=
  fun k hk1 hk2 u v huv hw => h k hk1 hk2 u.val v.val (Finset.mem_filter.mp huv).2 hw.map_induce

lemma OrientedDigraph.induce_noTwoStepDiamond {D : OrientedDigraph V}
    (h : D.NoTwoStepDiamond) (T : Finset V) : (D.induce T).NoTwoStepDiamond := by
  intro u v w₁ w₂ h1 h2 h3 h4
  exact Subtype.ext (h u.val v.val w₁.val w₂.val
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp h4).2)

/-- Out-neighborhood weight sum. -/
def outSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ D.out i, x j

/-- In-neighborhood weight sum. -/
def inSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ D.inn i, x j

/-- Gap-neighborhood weight sum. -/
def gapSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ D.gapSet i, x j

/-- Directed arc quadratic form `yᵀ A y = ∑ i, y_i * outSum_i(y)`. -/
def arcQuad (D : OrientedDigraph V) (y : V → ℝ) : ℝ :=
  ∑ i : V, y i * outSum D y i

/-- Gap quadratic form `xᵀ F x = ∑ i, x_i * gapSum_i(x)`. -/
def gapQuad (D : OrientedDigraph V) (x : V → ℝ) : ℝ :=
  ∑ i : V, x i * gapSum D x i

lemma arcQuad_eq_inSum (D : OrientedDigraph V) (y : V → ℝ) :
    arcQuad D y = ∑ i : V, y i * inSum D y i := by
  unfold arcQuad outSum inSum
  have h1 : ∀ i : V, y i * ∑ j ∈ D.out i, y j = ∑ j : V, if j ∈ D.out i then y i * y j else 0 := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j; simp
  have h2 : ∀ j : V, y j * ∑ i ∈ D.inn j, y i = ∑ i : V, if j ∈ D.out i then y i * y j else 0 := by
    intro j; rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
    rw [hf]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [h1, h2]
  rw [Finset.sum_comm]

/-- Clipped residual `y_i = max(0, b - q * outSum_i)`. -/
def residual (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) (i : V) : ℝ :=
  max 0 (b - (q : ℝ) * outSum D x i)

/-- Threshold functional `V_D(x; b) = ∑ y_i^2 + (q / (q - 2)) * xᵀ F x`. -/
noncomputable def thresholdV (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  ∑ i : V, (residual q D x b i) ^ 2 + ((q : ℝ) / ((q : ℝ) - 2)) * gapQuad D x

/-- The threshold inequality `V_D(x; b) ≥ b^2` for all `x ≥ 0, b ≥ 0`. -/
def SatisfiesThreshold (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ (x : V → ℝ) (b : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ b → b ^ 2 ≤ thresholdV q D x b

lemma thresholdV_smul {q : ℕ} (D : OrientedDigraph V) (x : V → ℝ) (b t : ℝ) (ht : 0 ≤ t) :
    thresholdV q D (fun i => t * x i) (t * b) = t ^ 2 * thresholdV q D x b := by
  have hres : ∀ i : V, residual q D (fun j => t * x j) (t * b) i = t * residual q D x b i := by
    intro i
    unfold residual outSum
    rw [← Finset.mul_sum]
    have h1 : t * b - (q : ℝ) * (t * ∑ j ∈ D.out i, x j) =
        t * (b - (q : ℝ) * ∑ j ∈ D.out i, x j) := by ring
    rw [h1, mul_max_of_nonneg _ _ ht, mul_zero]
  have hgap : gapQuad D (fun j => t * x j) = t ^ 2 * gapQuad D x := by
    unfold gapQuad gapSum
    simp_rw [← Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold thresholdV
  simp_rw [hres, mul_pow, ← Finset.mul_sum, hgap]
  ring

lemma gapQuad_nonneg (D : OrientedDigraph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ gapQuad D x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => hx j)

/-- Derivative of `(max 0 s)^2` is `2 * max 0 s` everywhere on `ℝ`. -/
lemma hasDerivAt_max_zero_sq (s : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 s) s := by
  by_cases hpos : 0 < s
  · have hEq : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[nhds s] fun t : ℝ => t ^ 2 := by
      filter_upwards [lt_mem_nhds hpos] with t ht
      rw [max_eq_right ht.le]
    rw [max_eq_right hpos.le]
    exact (by simpa using hasDerivAt_pow 2 s : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s).congr_of_eventuallyEq hEq
  · by_cases hneg : s < 0
    · have hEq : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[nhds s] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds hneg] with t ht
        simp [max_eq_left ht.le]
      rw [max_eq_left hneg.le, mul_zero]
      exact (hasDerivAt_const s 0).congr_of_eventuallyEq hEq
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
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : (max 0 t) ^ 2 ≤ |t| ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg t) (le_abs_self t)) 2
      have hmul : |t| ^ 2 ≤ c * |t| := by
        have := mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)
        simpa [sq] using this
      exact le_trans hsq hmul

/-- First-order stationarity and value identity at any positive minimizer of `V_D(·; 1)`. -/
lemma positive_minimizer_kkt {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hmin : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → thresholdV q D x 1 ≤ thresholdV q D z 1) :
    let y := residual q D x 1
    (∀ i, gapSum D x i = ((q : ℝ) - 2) * inSum D y i) ∧
    thresholdV q D x 1 = ∑ i : V, y i := by
  intro y
  have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [this]
  have hstat : ∀ k : V, gapSum D x k = ((q : ℝ) - 2) * inSum D y k := by
    intro k
    let φ : ℝ → ℝ := fun t => thresholdV q D (fun i => x i + t * (if i = k then 1 else 0)) 1
    have hloc : IsLocalMin φ 0 := by
      have hball : ∀ᶠ t : ℝ in nhds 0, |t| < x k := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (hx_pos k)] with t ht
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
      filter_upwards [hball] with t ht
      have h0 : φ 0 = thresholdV q D x 1 := by simp [φ]
      rw [h0]
      refine hmin _ fun i => ?_
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, mul_one]; linarith only [abs_lt.mp ht |>.1]
      · simp [hik, (hx_pos i).le]
    have hres_d : HasDerivAt
        (fun t : ℝ => ∑ i : V, (residual q D (fun j => x j + t * (if j = k then 1 else 0)) 1 i) ^ 2)
        (-2 * (q : ℝ) * inSum D y k) 0 := by
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => by
        let c_i : ℝ := if k ∈ D.out i then (q : ℝ) else 0
        have heq_out : ∀ t : ℝ,
            1 - (q : ℝ) * outSum D (fun j => x j + t * (if j = k then 1 else 0)) i =
            (1 - (q : ℝ) * outSum D x i) - t * c_i := by
          intro t
          unfold outSum
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : (∑ j ∈ D.out i, if j = k then (1 : ℝ) else 0) = if k ∈ D.out i then 1 else 0 := by
            simp
          rw [h1]
          dsimp only [c_i]
          by_cases hk : k ∈ D.out i
          · simp [hk]; ring
          · simp [hk]
        have hlin : HasDerivAt (fun t : ℝ => (1 - (q : ℝ) * outSum D x i) - t * c_i) (-c_i) 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) (1 - (q : ℝ) * outSum D x i)).sub
            ((hasDerivAt_id (0 : ℝ)).mul_const c_i)
          exact h1.congr_deriv (by ring)
        have hcomp := ((hasDerivAt_max_zero_sq (1 - (q : ℝ) * outSum D x i - 0 * c_i)).comp 0 hlin)
        have hfun : (fun t : ℝ => (residual q D (fun j => x j + t * (if j = k then 1 else 0)) 1 i) ^ 2) =
            (fun s : ℝ => (max 0 s) ^ 2) ∘ fun t : ℝ => (1 - (q : ℝ) * outSum D x i) - t * c_i := by
          funext t
          change (max 0 (1 - (q : ℝ) * outSum D (fun j => x j + t * (if j = k then 1 else 0)) i)) ^ 2 =
            (max 0 ((1 - (q : ℝ) * outSum D x i) - t * c_i)) ^ 2
          rw [heq_out t]
        have hcomp' := hcomp.congr_deriv (by
          change 2 * max 0 (1 - (q : ℝ) * outSum D x i - 0 * c_i) * -c_i =
            -2 * (q : ℝ) * (if k ∈ D.out i then y i else 0)
          simp only [zero_mul, sub_zero, c_i, y, residual]
          by_cases hk : k ∈ D.out i
          · simp only [hk, ↓reduceIte]; ring
          · simp [hk])
        exact (hfun ▸ hcomp')
      refine hsum.congr_deriv ?_
      simp_rw [← Finset.mul_sum]
      congr 1
      unfold inSum
      rw [← Finset.sum_filter]
      congr 1
    have hgap_d : HasDerivAt
        (fun t : ℝ => gapQuad D (fun i => x i + t * (if i = k then 1 else 0)))
        (2 * gapSum D x k) 0 := by
      have hfun : (fun t : ℝ => gapQuad D (fun i => x i + t * (if i = k then 1 else 0))) =
          fun t : ℝ => gapQuad D x + 2 * t * gapSum D x k := by
        funext t
        unfold gapQuad gapSum
        have h1 : ∀ i j : V,
            (x i + t * (if i = k then 1 else 0)) * (x j + t * (if j = k then 1 else 0)) =
            x i * x j + t * (if i = k then x j else 0) + t * (if j = k then x i else 0) +
            t ^ 2 * (if i = k ∧ j = k then 1 else 0) := by
          intro i j
          by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2] <;> ring
        have hexp : ∑ i : V, (x i + t * (if i = k then 1 else 0)) *
              ∑ j ∈ D.gapSet i, (x j + t * (if j = k then 1 else 0)) =
            ∑ i : V, ∑ j ∈ D.gapSet i,
              (x i * x j + t * (if i = k then x j else 0) + t * (if j = k then x i else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_filter.mp hj).2.1
          rw [h1 i j]
          have : ¬ (i = k ∧ j = k) := fun ⟨a, b⟩ => hne (a.trans b.symm)
          simp [this]
        rw [hexp]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs1 : ∑ i : V, ∑ j ∈ D.gapSet i, (if i = k then x j else 0) = gapSum D x k := by
          have : ∀ i : V, ∑ j ∈ D.gapSet i, (if i = k then x j else 0) =
              if i = k then gapSum D x k else 0 := by
            intro i; by_cases hik : i = k <;> simp [hik, gapSum]
          simp_rw [this]; simp
        have hs2 : ∑ i : V, ∑ j ∈ D.gapSet i, (if j = k then x i else 0) = gapSum D x k := by
          have hpt : ∀ i : V, ∑ j ∈ D.gapSet i, (if j = k then x i else 0) =
              if D.gap i k then x i else 0 := by
            intro i
            by_cases hg : D.gap i k
            · have hkmem : k ∈ D.gapSet i := Finset.mem_filter.mpr ⟨mem_univ k, hg⟩
              simp [hg, hkmem]
            · have hkmem : k ∉ D.gapSet i := fun h => hg (Finset.mem_filter.mp h).2
              simp [hg, hkmem]
          simp_rw [hpt, ← Finset.sum_filter]
          unfold gapSum
          congr 1; ext i
          simp only [OrientedDigraph.gapSet, OrientedDigraph.gap]
          constructor
          · intro hi; have h := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨mem_univ i, h.1.symm, h.2.2, h.2.1⟩
          · intro hi; have h := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨mem_univ i, h.1.symm, h.2.2, h.2.1⟩
        rw [hs1, hs2]
        unfold gapSum
        ring
      rw [hfun]
      have hd := (hasDerivAt_const (0 : ℝ) (gapQuad D x)).add
        (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (gapSum D x k))
      exact hd.congr_deriv (by ring)
    have hφ_d : HasDerivAt φ
        (-2 * (q : ℝ) * inSum D y k + ((q : ℝ) / ((q : ℝ) - 2)) * (2 * gapSum D x k)) 0 :=
      hres_d.add (hgap_d.const_mul ((q : ℝ) / ((q : ℝ) - 2)))
    have h0 := hloc.hasDerivAt_eq_zero hφ_d
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hmul : (q : ℝ) / ((q : ℝ) - 2) * gapSum D x k = (q : ℝ) * inSum D y k := by linarith only [h0]
    have h2 : gapSum D x k = ((q : ℝ) - 2) * inSum D y k := by
      have hc := congrArg (fun z => (((q : ℝ) - 2) / (q : ℝ)) * z) hmul
      field_simp [hqpos.ne', hqm2.ne'] at hc
      linarith only [hc]
    exact h2
  have hval : thresholdV q D x 1 = ∑ i : V, y i := by
    have hgap_eq : gapQuad D x = ((q : ℝ) - 2) * ∑ i : V, y i * outSum D x i := by
      unfold gapQuad
      calc ∑ i : V, x i * gapSum D x i
          = ∑ i : V, x i * (((q : ℝ) - 2) * inSum D y i) :=
            Finset.sum_congr rfl fun i _ => by rw [hstat i]
        _ = ((q : ℝ) - 2) * ∑ i : V, x i * inSum D y i := by
            simp_rw [← mul_assoc, mul_comm (x _) ((q : ℝ) - 2), mul_assoc, ← Finset.mul_sum]
        _ = ((q : ℝ) - 2) * ∑ i : V, y i * outSum D x i := by
            congr 1
            unfold inSum outSum
            have h1 : ∀ i : V, x i * ∑ j ∈ D.inn i, y j = ∑ j : V, if i ∈ D.out j then y j * x i else 0 := by
              intro i; rw [Finset.mul_sum, ← Finset.sum_filter]
              have hf : (Finset.univ.filter fun j => i ∈ D.out j) = D.inn i := by ext j; simp [mem_inn]
              rw [hf]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
            have h2 : ∀ j : V, y j * ∑ i ∈ D.out j, x i = ∑ i : V, if i ∈ D.out j then y j * x i else 0 := by
              intro j; rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext i; simp
            simp_rw [h1, h2]
            rw [Finset.sum_comm]
    have hcomp : ∀ i : V, (y i) ^ 2 + (q : ℝ) * (y i * outSum D x i) = y i := by
      intro i
      by_cases h : 0 ≤ 1 - (q : ℝ) * outSum D x i
      · simp only [y, residual, max_eq_right h]; ring
      · simp only [y, residual, max_eq_left (not_le.mp h).le]; ring
    unfold thresholdV
    rw [hgap_eq, ← mul_assoc, div_mul_cancel₀ _ hqm2.ne', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hcomp i
  exact ⟨hstat, hval⟩

/-- Existence of a global minimizer of `V_D(·; 1)` on the nonnegative orthant (by truncation at `1/q`). -/
lemma exists_minimizer_thresholdV {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) :
    ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → thresholdV q D x 1 ≤ thresholdV q D z 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [this]
  have hc_nn : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 2) := div_nonneg hqpos.le hqm2.le
  let K : Set (V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (1 / (q : ℝ))
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_ne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, div_nonneg zero_le_one hqpos.le⟩⟩
  have hcont : Continuous (fun x : V → ℝ => thresholdV q D x 1) := by
    unfold thresholdV
    refine Continuous.add ?_ (continuous_const.mul ?_)
    · refine continuous_finsetSum _ fun i _ => ?_
      unfold residual outSum
      exact (continuous_const.max (continuous_const.sub
        (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_apply j)))).pow 2
    · unfold gapQuad gapSum
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ => continuous_apply j)
  obtain ⟨x, hxK, hxmin⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  refine ⟨x, fun i => (hxK i (Set.mem_univ i)).1, fun z hz => ?_⟩
  let zt : V → ℝ := fun i => min (z i) (1 / (q : ℝ))
  have hztK : zt ∈ K := fun i _ =>
    ⟨le_min (hz i) (div_nonneg zero_le_one hqpos.le), min_le_right _ _⟩
  have hzt_le_z : ∀ i, zt i ≤ z i := fun i => min_le_left _ _
  have hzt_nn : ∀ i, 0 ≤ zt i := fun i => (hztK i (Set.mem_univ i)).1
  have hres_eq : ∀ i : V, residual q D zt 1 i = residual q D z 1 i := by
    intro i
    by_cases hex : ∃ j ∈ D.out i, 1 / (q : ℝ) ≤ z j
    · obtain ⟨j, hj, hzj⟩ := hex
      have h1 : 1 / (q : ℝ) ≤ outSum D zt i := by
        calc 1 / (q : ℝ) = zt j := (min_eq_right hzj).symm
          _ ≤ outSum D zt i := Finset.single_le_sum (fun k _ => hzt_nn k) hj
      have h2 : 1 / (q : ℝ) ≤ outSum D z i :=
        le_trans h1 (Finset.sum_le_sum fun k _ => hzt_le_z k)
      have h1' : 1 - (q : ℝ) * outSum D zt i ≤ 0 := by
        have := mul_le_mul_of_nonneg_left h1 hqpos.le
        rw [mul_one_div_cancel hqpos.ne'] at this; linarith only [this]
      have h2' : 1 - (q : ℝ) * outSum D z i ≤ 0 := by
        have := mul_le_mul_of_nonneg_left h2 hqpos.le
        rw [mul_one_div_cancel hqpos.ne'] at this; linarith only [this]
      simp [residual, max_eq_left h1', max_eq_left h2']
    · push Not at hex
      have hout_eq : outSum D zt i = outSum D z i :=
        Finset.sum_congr rfl fun j hj => min_eq_left (hex j hj).le
      simp [residual, hout_eq]
  have hgap_le : gapQuad D zt ≤ gapQuad D z := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul (hzt_le_z i) (Finset.sum_le_sum fun j _ => hzt_le_z j)
      (Finset.sum_nonneg fun j _ => hzt_nn j) (hz i)
  have hV_le : thresholdV q D zt 1 ≤ thresholdV q D z 1 := by
    unfold thresholdV
    simp_rw [hres_eq]
    linarith only [mul_le_mul_of_nonneg_left hgap_le hc_nn]
  exact le_trans (hxmin hztK) hV_le

end Core

/-! ### 1. Cutoff `q = 3`: triangle-free underlying graphs and equality classification -/

section CutoffThree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Mantel quadratic inequality on any loopless oriented triangle-free digraph:
`4 * ∑_i y_i * outSum_i(y) ≤ (∑_i y_i)^2` for all `y ≥ 0`. -/
theorem mantel_quad (D : OrientedDigraph V) (hTF : D.UndirTriFree)
    (y : V → ℝ) (hy : ∀ i, 0 ≤ y i) :
    4 * arcQuad D y ≤ (∑ i : V, y i) ^ 2 := by
  suffices h : ∀ n : ℕ, ∀ w : V → ℝ, (∀ i, 0 ≤ w i) →
      (Finset.univ.filter fun i => 0 < w i).card ≤ n →
      4 * arcQuad D w ≤ (∑ i : V, w i) ^ 2 from h (Fintype.card V) y hy (Finset.card_le_univ _)
  intro n
  induction n with
  | zero =>
    intro w hw hcard
    have h0 : ∀ i : V, w i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hne)
      have hmem : i ∈ Finset.univ.filter fun j => 0 < w j := Finset.mem_filter.mpr ⟨mem_univ i, hpos⟩
      have : 0 < (Finset.univ.filter fun j => 0 < w j).card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    simp [arcQuad, outSum, h0]
  | succ n ih =>
    intro w hw hcard
    let S : Finset V := Finset.univ.filter fun i => 0 < w i
    by_cases hgap : ∃ u ∈ S, ∃ v ∈ S, D.gap u v
    · obtain ⟨u, huS, v, hvS, huv_gap⟩ := hgap
      have huv : u ≠ v := huv_gap.1
      have hno_uv : v ∉ D.out u := huv_gap.2.1
      have hno_vu : u ∉ D.out v := huv_gap.2.2
      let deg : V → ℝ := fun z => outSum D w z + inSum D w z
      -- Helper to transfer all mass from b to a when deg a ≥ deg b and gap a b.
      have hstep : ∀ a b : V, a ∈ S → b ∈ S → D.gap a b → deg b ≤ deg a →
          4 * arcQuad D w ≤ (∑ i : V, w i) ^ 2 := by
        intro a b haS hbS hab hdeg
        have hab_ne : a ≠ b := hab.1
        have hno_ab : b ∉ D.out a := hab.2.1
        have hno_ba : a ∉ D.out b := hab.2.2
        let w' : V → ℝ := fun i => if i = a then w a + w b else if i = b then 0 else w i
        have hw'_nn : ∀ i, 0 ≤ w' i := by
          intro i
          by_cases h1 : i = a
          · simp [w', h1, add_nonneg (hw a) (hw b)]
          · by_cases h2 : i = b
            · simp [w', h2, hab_ne.symm]
            · simp [w', h1, h2, hw i]
        have hsum_eq : ∑ i : V, w' i = ∑ i : V, w i := by
          have h1 : ∀ i : V, w' i = w i + (if i = a then w b else 0) - (if i = b then w b else 0) := by
            intro i
            by_cases ha : i = a
            · subst ha; simp [w', hab_ne]
            · by_cases hb : i = b
              · subst hb; simp [w', ha]
              · simp [w', ha, hb]
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          simp
        have hsupp_sub : (Finset.univ.filter fun i => 0 < w' i) ⊆ S.erase b := by
          intro i hi
          have hpos := (Finset.mem_filter.mp hi).2
          have hne_b : i ≠ b := by
            intro h; subst h; simp [w', hab_ne.symm] at hpos
          refine Finset.mem_erase.mpr ⟨hne_b, Finset.mem_filter.mpr ⟨mem_univ i, ?_⟩⟩
          by_cases ha : i = a
          · subst ha; exact (Finset.mem_filter.mp haS).2
          · simpa [w', ha, hne_b] using hpos
        have hcard_lt : (Finset.univ.filter fun i => 0 < w' i).card ≤ n := by
          have h1 := Finset.card_le_card hsupp_sub
          have h2 : (S.erase b).card = S.card - 1 := Finset.card_erase_of_mem hbS
          have h3 : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, hbS⟩
          have hScard : S.card ≤ n + 1 := hcard
          omega
        -- Compute arcQuad D w' - arcQuad D w = w b * (deg a - deg b) ≥ 0.
        have hdiff : arcQuad D w' - arcQuad D w = w b * (deg a - deg b) := by
          let δ : V → ℝ := fun i => (if i = a then w b else 0) - (if i = b then w b else 0)
          have hw'_eq : ∀ i, w' i = w i + δ i := by
            intro i
            by_cases ha : i = a
            · subst ha; simp [w', δ, hab_ne]
            · by_cases hb : i = b
              · subst hb; simp [w', δ, ha]
              · simp [w', δ, ha, hb]
          have hA_δ : arcQuad D w' - arcQuad D w =
              (∑ i : V, δ i * outSum D w i) + (∑ j : V, δ j * inSum D w j) + arcQuad D δ := by
            have hexp : ∀ i : V, w' i * outSum D w' i =
                w i * outSum D w i + δ i * outSum D w i + w i * outSum D δ i + δ i * outSum D δ i := by
              intro i
              have ho : outSum D w' i = outSum D w i + outSum D δ i := by
                unfold outSum; simp_rw [hw'_eq, Finset.sum_add_distrib]
              rw [hw'_eq i, ho]; ring
            unfold arcQuad
            simp_rw [hexp, Finset.sum_add_distrib]
            have hsw : ∑ i : V, w i * outSum D δ i = ∑ j : V, δ j * inSum D w j := by
              unfold outSum inSum
              have h1 : ∀ i : V, w i * ∑ j ∈ D.out i, δ j = ∑ j : V, if j ∈ D.out i then w i * δ j else 0 := by
                intro i; rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j; simp
              have h2 : ∀ j : V, δ j * ∑ i ∈ D.inn j, w i = ∑ i : V, if j ∈ D.out i then w i * δ j else 0 := by
                intro j; rw [Finset.mul_sum, ← Finset.sum_filter]
                have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
                rw [hf]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
              simp_rw [h1, h2]; rw [Finset.sum_comm]
            rw [hsw]; ring
          have hd_zero : arcQuad D δ = 0 := by
            unfold arcQuad outSum
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases ha : i = a
            · subst ha
              have : ∑ j ∈ D.out i, δ j = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  have h1 : j ≠ i := fun h => D.loopless i (h ▸ hj)
                  have h2 : j ≠ b := fun h => hno_ab (h ▸ hj)
                  simp [δ, h1, h2]
              rw [this, mul_zero]
            · by_cases hb : i = b
              · subst hb
                have : ∑ j ∈ D.out i, δ j = 0 :=
                  Finset.sum_eq_zero fun j hj => by
                    have h1 : j ≠ a := fun h => hno_ba (h ▸ hj)
                    have h2 : j ≠ i := fun h => D.loopless i (h ▸ hj)
                    simp [δ, h1, h2]
                rw [this, mul_zero]
              · simp [δ, ha, hb]
          have hs1 : ∑ i : V, δ i * outSum D w i = w b * (outSum D w a - outSum D w b) := by
            have : ∀ i : V, δ i * outSum D w i =
                (if i = a then w b * outSum D w i else 0) - (if i = b then w b * outSum D w i else 0) := by
              intro i; dsimp only [δ]
              by_cases ha : i = a
              · subst ha; simp [hab_ne]
              · by_cases hb : i = b
                · subst hb; simp [ha]
                · simp [ha, hb]
            simp_rw [this, Finset.sum_sub_distrib]; simp; ring
          have hs2 : ∑ j : V, δ j * inSum D w j = w b * (inSum D w a - inSum D w b) := by
            have : ∀ j : V, δ j * inSum D w j =
                (if j = a then w b * inSum D w j else 0) - (if j = b then w b * inSum D w j else 0) := by
              intro j; dsimp only [δ]
              by_cases ha : j = a
              · subst ha; simp [hab_ne]
              · by_cases hb : j = b
                · subst hb; simp [ha]
                · simp [ha, hb]
            simp_rw [this, Finset.sum_sub_distrib]; simp; ring
          rw [hA_δ, hd_zero, add_zero, hs1, hs2]
          dsimp only [deg]; ring
        have hle : arcQuad D w ≤ arcQuad D w' := by
          have := mul_nonneg (hw b) (sub_nonneg.mpr hdeg)
          linarith only [hdiff, this]
        have hih := ih w' hw'_nn hcard_lt
        rw [hsum_eq] at hih
        linarith only [hle, hih]
      by_cases hle : deg v ≤ deg u
      · exact hstep u v huS hvS huv_gap hle
      · have huv_sym : D.gap v u := ⟨huv.symm, hno_vu, hno_uv⟩
        exact hstep v u hvS huS huv_sym (not_le.mp hle).le
    · -- Every pair of distinct vertices in S is adjacent, so |S| ≤ 2 by UndirTriFree.
      push Not at hgap
      have hadj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → D.adj u v := by
        intro u hu v hv hne
        have hng := hgap u hu v hv
        unfold OrientedDigraph.gap at hng
        unfold OrientedDigraph.adj
        tauto
      have hcard2 : S.card ≤ 2 := by
        by_contra hgt
        have h3 : 2 < S.card := not_le.mp hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hne_rem : ((S.erase a).erase b).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
              Finset.card_erase_of_mem ha]
          omega
        obtain ⟨c, hc⟩ := hne_rem
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
        exact hTF a b c (hadj a ha b hb hab) (hadj b hb c hcS hcb.symm) (hadj a ha c hcS hca.symm)
      have hsumS : ∑ i : V, w i = ∑ i ∈ S, w i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        have hle : w i ≤ 0 := by
          by_contra hpos; exact hi (Finset.mem_filter.mpr ⟨mem_univ i, not_le.mp hpos⟩)
        exact le_antisymm hle (hw i)
      have harcS : arcQuad D w = ∑ i ∈ S, w i * ∑ j ∈ D.out i ∩ S, w j := by
        unfold arcQuad
        calc ∑ i : V, w i * outSum D w i
            = ∑ i ∈ S, w i * outSum D w i := by
                symm
                refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
                have h0 : w i = 0 := by
                  have hle : w i ≤ 0 := by
                    by_contra hpos; exact hi (Finset.mem_filter.mpr ⟨mem_univ i, not_le.mp hpos⟩)
                  exact le_antisymm hle (hw i)
                simp [h0]
          _ = ∑ i ∈ S, w i * ∑ j ∈ D.out i ∩ S, w j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                congr 1; unfold outSum; symm
                refine Finset.sum_subset Finset.inter_subset_left fun j hj hni => ?_
                have hjS : j ∉ S := fun h => hni (Finset.mem_inter.mpr ⟨hj, h⟩)
                have hle : w j ≤ 0 := by
                  by_contra hpos; exact hjS (Finset.mem_filter.mpr ⟨mem_univ j, not_le.mp hpos⟩)
                exact le_antisymm hle (hw j)
      rw [hsumS, harcS]
      have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0]; simp
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha]
        have hno : D.out a ∩ {a} = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
          have hxa : x = a := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
          exact D.loopless a (hxa ▸ (Finset.mem_inter.mp hx).1)
        simp [hno, sq_nonneg]
      · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
        rw [hSab, Finset.sum_pair hab, Finset.sum_pair hab]
        have h1a : ∑ j ∈ D.out a ∩ {a, b}, w j = if b ∈ D.out a then w b else 0 := by
          have : D.out a ∩ {a, b} = if b ∈ D.out a then {b} else ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            by_cases hba : b ∈ D.out a
            · simp only [hba, ↓reduceIte, Finset.mem_singleton]
              constructor
              · rintro ⟨hx, hxa | hxb⟩
                · exact (D.loopless a (hxa ▸ hx)).elim
                · exact hxb
              · intro hxb; rw [hxb]; exact ⟨hba, Or.inr rfl⟩
            · simp only [hba, ↓reduceIte, Finset.notMem_empty, iff_false]
              rintro ⟨hx, hxa | hxb⟩
              · exact D.loopless a (hxa ▸ hx)
              · exact hba (hxb ▸ hx)
          rw [this]; by_cases hba : b ∈ D.out a <;> simp [hba]
        have h1b : ∑ j ∈ D.out b ∩ {a, b}, w j = if a ∈ D.out b then w a else 0 := by
          have : D.out b ∩ {a, b} = if a ∈ D.out b then {a} else ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            by_cases hba : a ∈ D.out b
            · simp only [hba, ↓reduceIte, Finset.mem_singleton]
              constructor
              · rintro ⟨hx, hxa | hxb⟩
                · exact hxa
                · exact (D.loopless b (hxb ▸ hx)).elim
              · intro hxa; rw [hxa]; exact ⟨hba, Or.inl rfl⟩
            · simp only [hba, ↓reduceIte, Finset.notMem_empty, iff_false]
              rintro ⟨hx, hxa | hxb⟩
              · exact hba (hxa ▸ hx)
              · exact D.loopless b (hxb ▸ hx)
          rw [this]; by_cases hba : a ∈ D.out b <;> simp [hba]
        rw [h1a, h1b]
        by_cases hba : b ∈ D.out a
        · have hab' : a ∉ D.out b := D.oriented a b hba
          simp [hba, hab']; linarith only [sq_nonneg (w a - w b)]
        · by_cases hab' : a ∈ D.out b
          · simp [hba, hab']; linarith only [sq_nonneg (w a - w b)]
          · simp [hba, hab']; linarith only [sq_nonneg (w a + w b)]

/-- Turn 14 eq. (8)–(10) at `q = 3`:
for any triangle-free orientation `D` and `x, y ≥ 0` satisfying `F x = Aᵀ y` and `3 A x + y ≥ 1`,
we have `∑ y ≥ 1`. -/
theorem threshold_linear_triFree_q3 (D : OrientedDigraph V) [Nonempty V]
    (hTF : D.UndirTriFree)
    {x y : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hstat : ∀ i, gapSum D x i = inSum D y i)
    (hfeas : ∀ i, 1 ≤ 3 * outSum D x i + y i) :
    1 ≤ ∑ i : V, y i := by
  by_cases hsink : ∃ s : V, D.out s = ∅
  · obtain ⟨s, hs⟩ := hsink
    have h1 := hfeas s
    simp [outSum, hs] at h1
    exact le_trans h1 (Finset.single_le_sum (fun i _ => hy i) (mem_univ s))
  push Not at hsink
  have hchoice : ∀ i : V, ∃ j : V, j ∈ D.out i := hsink
  choose σ hσ using hchoice
  have h9 : ∀ i : V, 1 ≤ 3 * inSum D y i + y (σ i) := by
    intro i
    have hsub : D.out (σ i) ⊆ D.gapSet i := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨mem_univ k, ?_, ?_, ?_⟩
      · intro hik; subst hik; exact D.oriented i (σ i) (hσ i) hk
      · intro hki; exact hTF i (σ i) k (Or.inl (hσ i)) (Or.inl hk) (Or.inl hki)
      · intro hik; exact hTF i (σ i) k (Or.inl (hσ i)) (Or.inl hk) (Or.inr hik)
    have hle : outSum D x (σ i) ≤ gapSum D x i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hx k
    rw [hstat i] at hle
    linarith only [hfeas (σ i), hle]
  set Y : ℝ := ∑ i : V, y i with hY_def
  have h10a : Y ≤ 3 * arcQuad D y + ∑ i : V, y i * y (σ i) := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (h9 i) (hy i)
    simp_rw [mul_one, mul_add, ← mul_assoc, mul_comm (y _) (3 : ℝ), mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [← arcQuad_eq_inSum] at hs
    exact hs
  have h10b : ∑ i : V, y i * y (σ i) ≤ arcQuad D y :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hy k) (hσ i)) (hy i)
  have h10c : 4 * arcQuad D y ≤ Y ^ 2 := mantel_quad D hTF y hy
  have hY_le_sq : Y ≤ Y ^ 2 := by linarith only [h10a, h10b, h10c]
  have hY_pos : 0 < Y := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    have h0 := h9 i0
    have hsum_in : inSum D y i0 ≤ Y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hy k
    have hσ_le : y (σ i0) ≤ Y := Finset.single_le_sum (fun k _ => hy k) (mem_univ (σ i0))
    linarith only [h0, hsum_in, hσ_le]
  by_contra hlt
  have h1 : Y ^ 2 < Y := by
    have := mul_lt_mul_of_pos_left (not_le.mp hlt) hY_pos
    simpa [sq] using this
  linarith only [hY_le_sq, h1]

/-- Helper: deleting zero coordinates outside `T` does not increase `thresholdV`. -/
lemma thresholdV_drop_zero {q : ℕ} (D : OrientedDigraph V) {x : V → ℝ} {b : ℝ}
    {T : Finset V} (hzero : ∀ i, i ∉ T → x i = 0) :
    thresholdV q (D.induce T) (fun w => x w.val) b ≤ thresholdV q D x b := by
  let DT := D.induce T
  let xT : {v : V // v ∈ T} → ℝ := fun w => x w.val
  have hout_eq : ∀ v : {w : V // w ∈ T}, outSum DT xT v = outSum D x v.val := by
    intro v; unfold outSum
    have h1 : ∑ w ∈ DT.out v, xT w = ∑ j ∈ D.out v.val ∩ T, x j := by
      refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
      · intro w hw; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, w.property⟩
      · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
      · intro j hj
        have ⟨hjo, hjT⟩ := Finset.mem_inter.mp hj
        exact ⟨⟨j, hjT⟩, Finset.mem_filter.mpr ⟨mem_univ _, hjo⟩, rfl⟩
      · intro _ _; rfl
    rw [h1]
    exact Finset.sum_subset Finset.inter_subset_left fun j hj hni =>
      hzero j fun h => hni (Finset.mem_inter.mpr ⟨hj, h⟩)
  have hgap_eq : gapQuad DT xT = gapQuad D x := by
    unfold gapQuad gapSum
    have hinner : ∀ v : {w : V // w ∈ T},
        ∑ w ∈ DT.gapSet v, xT w = ∑ j ∈ D.gapSet v.val, x j := by
      intro v
      have h1 : ∑ w ∈ DT.gapSet v, xT w = ∑ j ∈ D.gapSet v.val ∩ T, x j := by
        refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
        · intro w hw
          have hgw := (Finset.mem_filter.mp hw).2
          refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, w.property⟩
          · intro h; exact hgw.1 (Subtype.ext h)
          · intro h; exact hgw.2.1 (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
          · intro h; exact hgw.2.2 (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
        · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
        · intro j hj
          have ⟨hgj, hjT⟩ := Finset.mem_inter.mp hj
          have hg := (Finset.mem_filter.mp hgj).2
          refine ⟨⟨j, hjT⟩, Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, rfl⟩
          · intro h; exact hg.1 (congrArg Subtype.val h)
          · intro h; exact hg.2.1 (Finset.mem_filter.mp h).2
          · intro h; exact hg.2.2 (Finset.mem_filter.mp h).2
        · intro _ _; rfl
      rw [h1]
      exact Finset.sum_subset Finset.inter_subset_left fun j hj hni =>
        hzero j fun h => hni (Finset.mem_inter.mpr ⟨hj, h⟩)
    simp_rw [hinner]
    have h1 : ∑ v : {w : V // w ∈ T}, x v.val * ∑ j ∈ D.gapSet v.val, x j =
        ∑ i ∈ T, x i * ∑ j ∈ D.gapSet i, x j := by
      refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
      · intro v _; exact v.property
      · intro v₁ _ v₂ _ hEq; exact Subtype.ext hEq
      · intro i hi; exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [h1]
    exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by simp [hzero i hi]
  have hres_le : ∑ v : {w : V // w ∈ T}, (residual q DT xT b v) ^ 2 ≤
      ∑ i : V, (residual q D x b i) ^ 2 := by
    have h1 : ∑ v : {w : V // w ∈ T}, (residual q DT xT b v) ^ 2 =
        ∑ i ∈ T, (residual q D x b i) ^ 2 := by
      refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
      · intro v _; exact v.property
      · intro v₁ _ v₂ _ hEq; exact Subtype.ext hEq
      · intro i hi; exact ⟨⟨i, hi⟩, mem_univ _, by simp⟩
      · intro v _; simp [residual, hout_eq v]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => sq_nonneg _
  unfold thresholdV
  rw [hgap_eq]
  linarith only [hres_le]

/-- Generic hereditary reduction: if a class `P` is closed under induced subgraphs and satisfies
Turn 14's linear KKT lemma `(8)`, then every nonempty member satisfies the threshold inequality. -/
theorem threshold_of_linear_lemma {q : ℕ} (hq : 3 ≤ q)
    (P : ∀ {W : Type _} [Fintype W] [DecidableEq W], OrientedDigraph W → Prop)
    (hhered : ∀ {W : Type _} [Fintype W] [DecidableEq W] (D : OrientedDigraph W) (T : Finset W),
      P D → P (D.induce T))
    (hlin : ∀ {W : Type _} [Fintype W] [DecidableEq W] [Nonempty W] (D : OrientedDigraph W),
      P D → ∀ (x y : W → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
        (∀ i, gapSum D x i = ((q : ℝ) - 2) * inSum D y i) →
        (∀ i, 1 ≤ (q : ℝ) * outSum D x i + y i) → 1 ≤ ∑ i : W, y i)
    [Nonempty V] (D : OrientedDigraph V) (hPD : P D) :
    SatisfiesThreshold q D := by
  suffices h : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] [DecidableEq W] [Nonempty W]
      (M : OrientedDigraph W), Fintype.card W ≤ n → P M → SatisfiesThreshold q M from
    h (Fintype.card V) D le_rfl hPD
  intro n
  induction n with
  | zero =>
    intro W _ _ hne _ hcard _
    have := Fintype.card_pos_iff.mpr hne
    omega
  | succ n ih =>
    intro W _ _ hne M hcard hPM x b hx hb
    by_cases hb0 : b = 0
    · subst hb0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      unfold thresholdV
      have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith only [this]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (div_nonneg (Nat.cast_nonneg q) hqm2.le) (gapQuad_nonneg M hx))
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    suffices h1 : (1 : ℝ) ≤ thresholdV q M (fun i => b⁻¹ * x i) 1 by
      have hsm := thresholdV_smul (q := q) M (fun i => b⁻¹ * x i) 1 b hbpos.le
      have hx_eq : (fun i => b * (b⁻¹ * x i)) = x := funext fun i => by field_simp [hbpos.ne']
      rw [hx_eq, mul_one] at hsm
      rw [hsm]
      simpa using mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
    obtain ⟨xm, hxm_nn, hxm_min⟩ := exists_minimizer_thresholdV hq M
    suffices hxm : (1 : ℝ) ≤ thresholdV q M xm 1 by
      exact le_trans hxm (hxm_min _ fun i => mul_nonneg (inv_nonneg.mpr hbpos.le) (hx i))
    by_cases hall_pos : ∀ i : W, 0 < xm i
    · obtain ⟨hstat, hval⟩ := positive_minimizer_kkt hq M hall_pos hxm_min
      rw [hval]
      refine hlin M hPM xm (residual q M xm 1) hxm_nn (fun _ => le_max_left _ _) hstat ?_
      intro i
      have : 1 - (q : ℝ) * outSum M xm i ≤ residual q M xm 1 i := le_max_right _ _
      linarith only [this]
    · push Not at hall_pos
      obtain ⟨v, hv⟩ := hall_pos
      have hv0 : xm v = 0 := le_antisymm hv (hxm_nn v)
      let T : Finset W := Finset.univ.erase v
      by_cases hTne : T.Nonempty
      · have : Nonempty {w : W // w ∈ T} := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
        have hcardT : Fintype.card {w : W // w ∈ T} ≤ n := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ]
          omega
        have hih := ih (M.induce T) hcardT (hhered M T hPM) (fun w => xm w.val) 1
          (fun w => hxm_nn w.val) zero_le_one
        have hdrop := thresholdV_drop_zero (q := q) M (x := xm) (T := T) (b := 1) fun i hi => by
          have hiv : i = v := by
            by_contra hne'; exact hi (Finset.mem_erase.mpr ⟨hne', mem_univ i⟩)
          exact hiv ▸ hv0
        simpa using le_trans hih hdrop
      · have hzero_all : ∀ i : W, xm i = 0 := fun i => by
          have : i = v := by
            by_contra hne'; exact hTne ⟨i, Finset.mem_erase.mpr ⟨hne', mem_univ i⟩⟩
          exact this ▸ hv0
        simp [thresholdV, residual, outSum, gapQuad, gapSum, hzero_all]
        have : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hne
        exact_mod_cast this

/-- Turn 14 Theorem 1 at `q = 3`: every nonempty orientation of an undirected triangle-free graph
satisfies the threshold inequality `V_D(x; b) ≥ b^2` for all `x ≥ 0, b ≥ 0`. -/
theorem threshold_triFree_q3 (D : OrientedDigraph V) [Nonempty V] (hTF : D.UndirTriFree) :
    SatisfiesThreshold 3 D :=
  threshold_of_linear_lemma (q := 3) le_rfl
    (fun M => M.UndirTriFree)
    (fun M T hM => M.induce_undirTriFree hM T)
    (fun M hM _ _ hx hy hstat hfeas =>
      threshold_linear_triFree_q3 M hM hx hy (fun i => by have h := hstat i; norm_num at h; exact h) hfeas)
    D hTF

/-- Exact equality characterization in Turn 14 Theorem 1 at `q = 3`, `b = 1`, `x ≠ 0`:
`V_D(x; 1) = 1` iff on the support `T = supp x`, `3 * outSum D x i ≥ 1` for every `i ∉ T`, and:
- (a) `|T| = 1`, OR
- (b) `|T| = 2` inducing a single arc `u → v` with `x v ≥ 1 / 3`, OR
- (c) `|T| = 4` inducing a directed 4-cycle with `x_i = 1 / 4` for all `i ∈ T`. -/
theorem threshold_triFree_q3_eq_iff (D : OrientedDigraph V) [Nonempty V]
    (hTF : D.UndirTriFree) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hne : ∃ i, 0 < x i) :
    let T := Finset.univ.filter fun i => 0 < x i
    thresholdV 3 D x 1 = 1 ↔
      (∀ i, i ∉ T → 1 ≤ 3 * outSum D x i) ∧
      (T.card = 1 ∨
       (∃ u v : V, u ≠ v ∧ T = {u, v} ∧ v ∈ D.out u ∧ 1 / 3 ≤ x v) ∨
       (T.card = 4 ∧ (∀ i ∈ T, ∃! j, j ∈ D.out i ∩ T) ∧
        (∀ i ∈ T, x i = 1 / 4))) := by
  intro T
  have hTne : T.Nonempty := ⟨hne.choose, Finset.mem_filter.mpr ⟨mem_univ _, hne.choose_spec⟩⟩
  have hzero : ∀ i, i ∉ T → x i = 0 := fun i hi =>
    le_antisymm (by by_contra hp; exact hi (Finset.mem_filter.mpr ⟨mem_univ i, not_le.mp hp⟩)) (hx i)
  let DT := D.induce T
  let xT : {v : V // v ∈ T} → ℝ := fun w => x w.val
  have hxT_pos : ∀ w, 0 < xT w := fun w => (Finset.mem_filter.mp w.property).2
  have : Nonempty {v : V // v ∈ T} := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
  have hsplit_V : thresholdV 3 D x 1 =
      thresholdV 3 DT xT 1 + ∑ i ∈ Finset.univ \ T, (residual 3 D x 1 i) ^ 2 := by
    have hout_eq : ∀ v : {w : V // w ∈ T}, outSum DT xT v = outSum D x v.val := by
      intro v; unfold outSum
      have h1 : ∑ w ∈ DT.out v, xT w = ∑ j ∈ D.out v.val ∩ T, x j := by
        refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
        · intro w hw; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, w.property⟩
        · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
        · intro j hj
          have ⟨hjo, hjT⟩ := Finset.mem_inter.mp hj
          exact ⟨⟨j, hjT⟩, Finset.mem_filter.mpr ⟨mem_univ _, hjo⟩, rfl⟩
        · intro _ _; rfl
      rw [h1]
      exact Finset.sum_subset Finset.inter_subset_left fun j hj hni =>
        hzero j fun h => hni (Finset.mem_inter.mpr ⟨hj, h⟩)
    have hgap_eq : gapQuad DT xT = gapQuad D x := by
      unfold gapQuad gapSum
      have hinner : ∀ v : {w : V // w ∈ T},
          ∑ w ∈ DT.gapSet v, xT w = ∑ j ∈ D.gapSet v.val, x j := by
        intro v
        have h1 : ∑ w ∈ DT.gapSet v, xT w = ∑ j ∈ D.gapSet v.val ∩ T, x j := by
          refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
          · intro w hw
            have hgw := (Finset.mem_filter.mp hw).2
            refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, w.property⟩
            · intro h; exact hgw.1 (Subtype.ext h)
            · intro h; exact hgw.2.1 (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
            · intro h; exact hgw.2.2 (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
          · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
          · intro j hj
            have ⟨hgj, hjT⟩ := Finset.mem_inter.mp hj
            have hg := (Finset.mem_filter.mp hgj).2
            refine ⟨⟨j, hjT⟩, Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, rfl⟩
            · intro h; exact hg.1 (congrArg Subtype.val h)
            · intro h; exact hg.2.1 (Finset.mem_filter.mp h).2
            · intro h; exact hg.2.2 (Finset.mem_filter.mp h).2
          · intro _ _; rfl
        rw [h1]
        exact Finset.sum_subset Finset.inter_subset_left fun j hj hni =>
          hzero j fun h => hni (Finset.mem_inter.mpr ⟨hj, h⟩)
      simp_rw [hinner]
      have h1 : ∑ v : {w : V // w ∈ T}, x v.val * ∑ j ∈ D.gapSet v.val, x j =
          ∑ i ∈ T, x i * ∑ j ∈ D.gapSet i, x j := by
        refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
        · intro v _; exact v.property
        · intro v₁ _ v₂ _ hEq; exact Subtype.ext hEq
        · intro i hi; exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by simp [hzero i hi]
    have hres_split : ∑ i : V, (residual 3 D x 1 i) ^ 2 =
        (∑ v : {w : V // w ∈ T}, (residual 3 DT xT 1 v) ^ 2) +
        ∑ i ∈ Finset.univ \ T, (residual 3 D x 1 i) ^ 2 := by
      have h1 : ∑ v : {w : V // w ∈ T}, (residual 3 DT xT 1 v) ^ 2 =
          ∑ i ∈ T, (residual 3 D x 1 i) ^ 2 := by
        refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
        · intro v _; exact v.property
        · intro v₁ _ v₂ _ hEq; exact Subtype.ext hEq
        · intro i hi; exact ⟨⟨i, hi⟩, mem_univ _, by simp⟩
        · intro v _; simp [residual, hout_eq v]
      rw [h1, ← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ T)]
    unfold thresholdV
    rw [hres_split, hgap_eq]
    ring
  constructor
  · intro hV1
    have hDT_ge : (1 : ℝ) ≤ thresholdV 3 DT xT 1 := by
      simpa using threshold_triFree_q3 DT (D.induce_undirTriFree hTF T) xT 1 (fun w => (hxT_pos w).le) zero_le_one
    have hrem_nn : 0 ≤ ∑ i ∈ Finset.univ \ T, (residual 3 D x 1 i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hDT_eq : thresholdV 3 DT xT 1 = 1 := by linarith only [hV1, hsplit_V, hDT_ge, hrem_nn]
    have hrem0 : ∑ i ∈ Finset.univ \ T, (residual 3 D x 1 i) ^ 2 = 0 := by
      linarith only [hV1, hsplit_V, hDT_eq]
    have hout_ge1 : ∀ i, i ∉ T → 1 ≤ 3 * outSum D x i := by
      intro i hi
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrem0 i
        (Finset.mem_sdiff.mpr ⟨mem_univ i, hi⟩)
      have hr0 : residual 3 D x 1 i = 0 := sq_eq_zero_iff.mp h0
      have : 1 - 3 * outSum D x i ≤ residual 3 D x 1 i := le_max_right _ _
      linarith only [this, hr0]
    refine ⟨hout_ge1, ?_⟩
    have hDT_min : ∀ z : {v : V // v ∈ T} → ℝ, (∀ v, 0 ≤ z v) →
        thresholdV 3 DT xT 1 ≤ thresholdV 3 DT z 1 := fun z hz => by
      rw [hDT_eq]
      simpa using threshold_triFree_q3 DT (D.induce_undirTriFree hTF T) z 1 hz zero_le_one
    obtain ⟨hstat, hY_eq⟩ := positive_minimizer_kkt (q := 3) le_rfl DT hxT_pos hDT_min
    let yT := residual 3 DT xT 1
    have hyT_nn : ∀ v, 0 ≤ yT v := fun _ => le_max_left _ _
    have hY1 : ∑ v : {w : V // w ∈ T}, yT v = 1 := by linarith only [hDT_eq, hY_eq]
    have hstat' : ∀ v, gapSum DT xT v = inSum DT yT v := fun v => by
      have h := hstat v; norm_num at h; exact h
    have hfeas' : ∀ v, 1 ≤ 3 * outSum DT xT v + yT v := fun v => by
      have : 1 - 3 * outSum DT xT v ≤ yT v := le_max_right _ _
      linarith only [this]
    by_cases hsink : ∃ s : {w : V // w ∈ T}, DT.out s = ∅
    · obtain ⟨s, hs⟩ := hsink
      have hys : yT s = 1 := by simp [yT, residual, outSum, hs]
      have hgap0 : gapQuad DT xT = 0 := by
        have hsum_ge : (1 : ℝ) ≤ ∑ v, (yT v) ^ 2 := by
          calc (1 : ℝ) = (yT s) ^ 2 := by rw [hys]; ring
            _ ≤ ∑ v, (yT v) ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ s)
        have hgnn := gapQuad_nonneg DT fun v => (hxT_pos v).le
        have hV : thresholdV 3 DT xT 1 = (∑ v, (yT v) ^ 2) + 3 * gapQuad DT xT := by
          unfold thresholdV; change (∑ v, (yT v) ^ 2) + (3 : ℝ) / ((3 : ℝ) - 2) * gapQuad DT xT = _; norm_num
        linarith only [hDT_eq, hV, hsum_ge, hgnn]
      have hnogap : ∀ a b : {w : V // w ∈ T}, ¬ DT.gap a b := by
        intro a b hab
        have hterm0 : xT a * gapSum DT xT a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
            mul_nonneg (hxT_pos v).le (Finset.sum_nonneg fun _ _ => (hxT_pos _).le)).mp hgap0 a (mem_univ a)
        have hg0 : gapSum DT xT a = 0 := (mul_eq_zero.mp hterm0).resolve_left (hxT_pos a).ne'
        have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => (hxT_pos _).le).mp hg0 b
          (Finset.mem_filter.mpr ⟨mem_univ b, hab⟩)
        exact (hxT_pos b).ne' hb0
      have hcard_le2 : T.card ≤ 2 := by
        by_contra hgt
        have h3 : 2 < Fintype.card {w : V // w ∈ T} := by rw [Fintype.card_coe]; omega
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card {w : V // w ∈ T})
        have hrem_ne : ((Finset.univ.erase a).erase b).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
              Finset.card_erase_of_mem (mem_univ a), Finset.card_univ]
          omega
        obtain ⟨c, hc⟩ := hrem_ne
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hadj : ∀ u w : {v : V // v ∈ T}, u ≠ w → DT.adj u w := fun u w hne' => by
          have := hnogap u w; unfold OrientedDigraph.gap at this; unfold OrientedDigraph.adj; tauto
        exact D.induce_undirTriFree hTF T a b c (hadj a b hab) (hadj b c hcb.symm) (hadj a c hca.symm)
      have hpos_card : 1 ≤ T.card := Finset.card_pos.mpr hTne
      have hc : T.card = 1 ∨ T.card = 2 := by omega
      rcases hc with h1 | h2
      · exact Or.inl h1
      · right; left
        obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp h2
        have hsb : s.val = a ∨ s.val = b := by
          have := s.property; exact Finset.mem_insert.mp (hTab ▸ this) |>.imp id Finset.mem_singleton.mp
        have hno_out_s : ∀ w ∈ T, w ∉ D.out s.val := by
          intro w hw hwo
          have : (⟨w, hw⟩ : {v : V // v ∈ T}) ∈ DT.out s := Finset.mem_filter.mpr ⟨mem_univ _, hwo⟩
          rw [hs] at this; exact Finset.notMem_empty _ this
        have hother_to_s : ∀ u ∈ T, u ≠ s.val → s.val ∈ D.out u := by
          intro u hu hne_s
          have := hnogap ⟨u, hu⟩ s
          unfold OrientedDigraph.gap at this
          have h1 : (⟨u, hu⟩ : {v : V // v ∈ T}) ≠ s := fun h => hne_s (congrArg Subtype.val h)
          have h2 : s ∉ DT.out ⟨u, hu⟩ → (⟨u, hu⟩ : {v : V // v ∈ T}) ∈ DT.out s := by tauto
          by_contra hns
          have hmem : s ∉ DT.out ⟨u, hu⟩ := fun h => hns (Finset.mem_filter.mp h).2
          exact hno_out_s u hu (Finset.mem_filter.mp (h2 hmem)).2
        have hys_other : ∀ u : {w : V // w ∈ T}, u ≠ s → 1 / 3 ≤ x s.val := by
          intro u hne_u
          have hys_sum : ∑ v, (yT v) ^ 2 = 1 := by
            have hV : thresholdV 3 DT xT 1 = (∑ v, (yT v) ^ 2) + 3 * gapQuad DT xT := by
              unfold thresholdV
              have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
              rw [h3]
            linarith only [hDT_eq, hV, hgap0]
          have hyu0 : yT u = 0 := by
            have hsub : (yT s) ^ 2 + (yT u) ^ 2 ≤ ∑ v, (yT v) ^ 2 := by
              calc (yT s) ^ 2 + (yT u) ^ 2
                  = ∑ v ∈ ({s, u} : Finset _), (yT v) ^ 2 := by rw [Finset.sum_pair hne_u.symm]
                _ ≤ ∑ v, (yT v) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
            rw [hys] at hsub
            exact sq_eq_zero_iff.mp (by linarith only [hys_sum, hsub, sq_nonneg (yT u)])
          have hout_u : outSum DT xT u = x s.val := by
            unfold outSum
            have : DT.out u = {s} := by
              ext w; simp only [Finset.mem_singleton]
              constructor
              · intro hw
                have hne_s : w ≠ u := fun h => DT.loopless u (h ▸ hw)
                by_contra hws
                have hne_u' : u.val ≠ s.val := fun h => hne_u (Subtype.ext h)
                have hne_w' : w.val ≠ u.val := fun h => hne_s (Subtype.ext h)
                have hne_ws : w.val ≠ s.val := fun h => hws (Subtype.ext h)
                have hw' := Finset.mem_insert.mp (by rw [← hTab]; exact w.property)
                have hu' := Finset.mem_insert.mp (by rw [← hTab]; exact u.property)
                have hs' := Finset.mem_insert.mp (by rw [← hTab]; exact s.property)
                rcases hw' with h1 | h1 <;> rcases hu' with h2 | h2 <;> rcases hs' with h3 | h3
                · exact hne_w' (h1.trans h2.symm)
                · exact hne_w' (h1.trans h2.symm)
                · exact hne_ws (h1.trans h3.symm)
                · exact hne_u' ((Finset.mem_singleton.mp h2).trans (Finset.mem_singleton.mp h3).symm)
                · exact hne_u' (h2.trans h3.symm)
                · exact hne_ws ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h3).symm)
                · exact hne_w' ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
                · exact hne_w' ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
              · rintro rfl
                exact Finset.mem_filter.mpr ⟨mem_univ _, hother_to_s u.val u.property (fun h => hne_u (Subtype.ext h))⟩
            simp [this, xT]
          have hfe := hfeas' u
          rw [hyu0, hout_u] at hfe
          linarith only [hfe]
        rcases hsb with hsa | hsb
        · have hbT : b ∈ T := by rw [hTab]; simp
          refine ⟨b, a, hab.symm, by rw [hTab, Finset.pair_comm], ?_, ?_⟩
          · exact hsa ▸ hother_to_s b hbT (by intro h; exact hab (hsa.symm.trans h.symm))
          · exact hsa ▸ hys_other ⟨b, hbT⟩ (fun h => hab (hsa.symm.trans (congrArg Subtype.val h).symm))
        · have haT : a ∈ T := by rw [hTab]; simp
          refine ⟨a, b, hab, hTab, ?_, ?_⟩
          · exact hsb ▸ hother_to_s a haT (by intro h; exact hab (h.trans hsb))
          · exact hsb ▸ hys_other ⟨a, haT⟩ (fun h => hab ((congrArg Subtype.val h).trans hsb))
    · push Not at hsink
      right; right
      have hTF_T : DT.UndirTriFree := D.induce_undirTriFree hTF T
      have hin_pos : ∀ v : {w : V // w ∈ T}, 0 < inSum DT yT v := by
        intro v
        obtain ⟨j, hj⟩ := hsink v
        obtain ⟨k, hk⟩ := hsink j
        have hkg : DT.gap v k :=
          ⟨fun hvk => DT.oriented v j hj (hvk ▸ hk),
           fun hvk => hTF_T v j k (Or.inl hj) (Or.inl hk) (Or.inl hvk),
           fun hkv => hTF_T v j k (Or.inl hj) (Or.inl hk) (Or.inr hkv)⟩
        have hgk_pos : 0 < gapSum DT xT v :=
          lt_of_lt_of_le (hxT_pos k)
            (Finset.single_le_sum (fun w _ => (hxT_pos w).le)
              (Finset.mem_filter.mpr ⟨mem_univ k, hkg⟩))
        rwa [← hstat' v]
      have h9 : ∀ v j, j ∈ DT.out v → 1 ≤ 3 * inSum DT yT v + yT j := by
        intro v j hvj
        have hsub : DT.out j ⊆ DT.gapSet v := fun k hk =>
          Finset.mem_filter.mpr ⟨mem_univ k,
            fun hvk => DT.oriented v j hvj (hvk ▸ hk),
            fun hkv => hTF_T v j k (Or.inl hvj) (Or.inl hk) (Or.inl hkv),
            fun hvk => hTF_T v j k (Or.inl hvj) (Or.inl hk) (Or.inr hvk)⟩
        have hle : outSum DT xT j ≤ gapSum DT xT v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hxT_pos k).le
        rw [hstat' v] at hle
        linarith only [hfeas' j, hle]
      have hchoice_eq : ∀ σ : {w : V // w ∈ T} → {w : V // w ∈ T},
          (∀ v, σ v ∈ DT.out v) →
          (∀ v, 0 < yT v → 3 * inSum DT yT v + yT (σ v) = 1) ∧
          (∀ v, 0 < yT v → yT (σ v) = outSum DT yT v) := by
        intro σ hσ
        have h10a : (1 : ℝ) ≤ 3 * arcQuad DT yT + ∑ v, yT v * yT (σ v) := by
          have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
            mul_le_mul_of_nonneg_left (h9 v (σ v) (hσ v)) (hyT_nn v)
          simp_rw [mul_one, mul_add, ← mul_assoc, mul_comm (yT _) (3 : ℝ), mul_assoc,
            Finset.sum_add_distrib, ← Finset.mul_sum] at hs
          rw [← arcQuad_eq_inSum, hY1] at hs
          exact hs
        have h10b : ∑ v, yT v * yT (σ v) ≤ arcQuad DT yT :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hyT_nn k) (hσ v)) (hyT_nn v)
        have h10c : 4 * arcQuad DT yT ≤ 1 := by
          have := mantel_quad DT hTF_T yT hyT_nn; rwa [hY1, one_pow] at this
        have hsum_a_eq : ∑ v, yT v * (3 * inSum DT yT v + yT (σ v) - 1) = 0 := by
          have : ∑ v, yT v * (3 * inSum DT yT v + yT (σ v) - 1) =
              3 * arcQuad DT yT + (∑ v, yT v * yT (σ v)) - 1 := by
            rw [arcQuad_eq_inSum]
            have hpt : ∀ v, yT v * (3 * inSum DT yT v + yT (σ v) - 1) =
                3 * (yT v * inSum DT yT v) + yT v * yT (σ v) - yT v := fun v => by ring
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hY1]
          rw [this]; linarith only [h10a, h10b, h10c]
        have hsum_b_eq : ∑ v, yT v * (outSum DT yT v - yT (σ v)) = 0 := by
          have : ∑ v, yT v * (outSum DT yT v - yT (σ v)) =
              arcQuad DT yT - ∑ v, yT v * yT (σ v) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
          rw [this]; linarith only [h10a, h10b, h10c]
        refine ⟨?_, ?_⟩
        · intro v hv
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
            mul_nonneg (hyT_nn w) (sub_nonneg.mpr (h9 w (σ w) (hσ w)))).mp hsum_a_eq v (mem_univ v)
          linarith only [(mul_eq_zero.mp h0).resolve_left hv.ne']
        · intro v hv
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
            mul_nonneg (hyT_nn w) (sub_nonneg.mpr
              (Finset.single_le_sum (fun k _ => hyT_nn k) (hσ w)))).mp hsum_b_eq v (mem_univ v)
          have hsub0 : outSum DT yT v - yT (σ v) = 0 := (mul_eq_zero.mp h0).resolve_left hv.ne'
          linarith only [hsub0]
      have hall_out : ∀ v j, 0 < yT v → j ∈ DT.out v →
          yT j = outSum DT yT v ∧ 3 * inSum DT yT v + yT j = 1 := by
        intro v j hv hvj
        choose σ0 hσ0 using hsink
        let σ := fun w => if w = v then j else σ0 w
        have hσ : ∀ w, σ w ∈ DT.out w := fun w => by
          by_cases hw : w = v
          · subst hw; simpa [σ] using hvj
          · simp [σ, hw]; exact hσ0 w
        obtain ⟨h1, h2⟩ := hchoice_eq σ hσ
        exact ⟨by simpa [σ] using h2 v hv, by simpa [σ] using h1 v hv⟩
      let Yp : Finset {w : V // w ∈ T} := Finset.univ.filter fun v => 0 < yT v
      have hYp_out_le1 : ∀ v ∈ Yp, (DT.out v ∩ Yp).card ≤ 1 := by
        intro v hv
        have hvp : 0 < yT v := (Finset.mem_filter.mp hv).2
        by_contra hgt
        obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (not_le.mp hgt)
        have h1 := (hall_out v j₁ hvp (Finset.mem_inter.mp hj₁).1).1
        have h2 := (hall_out v j₂ hvp (Finset.mem_inter.mp hj₂).1).1
        have hj1p : 0 < yT j₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hj₁).2).2
        have hj2p : 0 < yT j₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hj₂).2).2
        have hpair : yT j₁ + yT j₂ ≤ outSum DT yT v := by
          calc yT j₁ + yT j₂ = ∑ w ∈ ({j₁, j₂} : Finset _), yT w := by rw [Finset.sum_pair hjne]
            _ ≤ ∑ w ∈ DT.out v, yT w := Finset.sum_le_sum_of_subset_of_nonneg
                (by intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                    · exact (Finset.mem_inter.mp hj₁).1
                    · rw [Finset.mem_singleton.mp hw]; exact (Finset.mem_inter.mp hj₂).1)
                fun _ _ _ => hyT_nn _
        linarith only [h1, h2, hj1p, hj2p, hpair]
      have hYp_in_ge1 : ∀ v : {w : V // w ∈ T}, 1 ≤ (DT.inn v ∩ Yp).card := by
        intro v
        have hpos := hin_pos v
        by_contra h0
        have hemp : DT.inn v ∩ Yp = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsum0 : inSum DT yT v = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hkn : k ∉ Yp := fun h => by
              have := Finset.mem_inter.mpr ⟨hk, h⟩; rw [hemp] at this; exact Finset.notMem_empty _ this
            exact le_antisymm (by by_contra hp; exact hkn (Finset.mem_filter.mpr ⟨mem_univ k, not_le.mp hp⟩)) (hyT_nn k)
        linarith only [hpos, hsum0]
      have hdc : ∑ v ∈ Yp, (DT.inn v ∩ Yp).card = ∑ v ∈ Yp, (DT.out v ∩ Yp).card := by
        have h1 : ∀ v, (DT.inn v ∩ Yp).card = ∑ u ∈ Yp, if v ∈ DT.out u then 1 else 0 := by
          intro v; rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext u; simp [mem_inn, and_comm]
        have h2 : ∀ u, (DT.out u ∩ Yp).card = ∑ v ∈ Yp, if v ∈ DT.out u then 1 else 0 := by
          intro u; rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
        simp_rw [h1, h2]; rw [Finset.sum_comm]
      have hlo : Yp.card ≤ ∑ v ∈ Yp, (DT.inn v ∩ Yp).card := by
        simpa using Finset.sum_le_sum fun v (_ : v ∈ Yp) => hYp_in_ge1 v
      have hhi : ∑ v ∈ Yp, (DT.out v ∩ Yp).card ≤ Yp.card := by
        simpa using Finset.sum_le_sum fun v hv => hYp_out_le1 v hv
      have heq_lo : ∑ v ∈ Yp, (DT.inn v ∩ Yp).card = Yp.card := by linarith only [hlo, hdc, hhi]
      have heq_hi : ∑ v ∈ Yp, (DT.out v ∩ Yp).card = Yp.card := by linarith only [hlo, hdc, hhi]
      have hin_Yp_eq1 : ∀ v ∈ Yp, (DT.inn v ∩ Yp).card = 1 := fun v hv => by
        have hge := hYp_in_ge1 v
        by_contra hne1
        have hrest : (Yp.erase v).card ≤ ∑ w ∈ Yp.erase v, (DT.inn w ∩ Yp).card := by
          simpa using Finset.sum_le_sum fun w (_ : w ∈ Yp.erase v) => hYp_in_ge1 w
        rw [Finset.card_erase_of_mem hv] at hrest
        have hsum := Finset.add_sum_erase Yp (fun w => (DT.inn w ∩ Yp).card) hv
        have := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      have hout_Yp_eq1 : ∀ v ∈ Yp, (DT.out v ∩ Yp).card = 1 := fun v hv => by
        have hle := hYp_out_le1 v hv
        by_contra hne1
        have hrest : ∑ w ∈ Yp.erase v, (DT.out w ∩ Yp).card ≤ (Yp.erase v).card := by
          simpa using Finset.sum_le_sum fun w hw => hYp_out_le1 w (Finset.mem_erase.mp hw).2
        rw [Finset.card_erase_of_mem hv] at hrest
        have hsum := Finset.add_sum_erase Yp (fun w => (DT.out w ∩ Yp).card) hv
        have := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      have hYp_closed : ∀ v ∈ Yp, ∀ j ∈ DT.out v, j ∈ Yp := by
        intro v hv j hvj
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hout_Yp_eq1 v hv]; omega)
        have hvp : 0 < yT v := (Finset.mem_filter.mp hv).2
        have hup : 0 < yT u := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        have h1 := (hall_out v u hvp (Finset.mem_inter.mp hu).1).1
        have h2 := (hall_out v j hvp hvj).1
        exact Finset.mem_filter.mpr ⟨mem_univ j, by linarith only [h1, h2, hup]⟩
      have hYp_univ : Yp = Finset.univ := by
        ext w; simp only [Finset.mem_univ, iff_true]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (hYp_in_ge1 w)
        exact hYp_closed u (Finset.mem_inter.mp hu).2 w (mem_inn.mp (Finset.mem_inter.mp hu).1)
      have hall_y_pos : ∀ v, 0 < yT v := fun v => by
        have hv : v ∈ Yp := by rw [hYp_univ]; exact mem_univ v
        exact (Finset.mem_filter.mp hv).2
      have hout_card1 : ∀ v, (DT.out v).card = 1 := fun v => by
        have := hout_Yp_eq1 v (hYp_univ ▸ mem_univ v); rwa [hYp_univ, Finset.inter_univ] at this
      have hin_card1 : ∀ v, (DT.inn v).card = 1 := fun v => by
        have := hin_Yp_eq1 v (hYp_univ ▸ mem_univ v); rwa [hYp_univ, Finset.inter_univ] at this
      have huniq_out : ∀ v, ∃! j, j ∈ DT.out v := fun v => by
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hout_card1 v)
        exact ⟨j, by rw [hj]; simp, fun k hk => by rw [hj] at hk; exact Finset.mem_singleton.mp hk⟩
      choose σ hσ_mem hσ_uniq using huniq_out
      have hσ_out : ∀ v, DT.out v = {σ v} := fun v => by
        ext k; simp only [Finset.mem_singleton]; exact ⟨hσ_uniq v k, fun h => h ▸ hσ_mem v⟩
      have hσ_inj : Function.Injective σ := by
        intro v₁ v₂ hEq
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hin_card1 (σ v₁))
        have h1 : v₁ ∈ DT.inn (σ v₁) := mem_inn.mpr (hσ_mem v₁)
        have h2 : v₂ ∈ DT.inn (σ v₁) := mem_inn.mpr (hEq ▸ hσ_mem v₂)
        rw [hu] at h1 h2
        exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
      let σe : {w : V // w ∈ T} ≃ {w : V // w ∈ T} :=
        Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
      have hin_eq : ∀ v, DT.inn v = {σe.symm v} := fun v => by
        ext u; simp only [mem_inn, hσ_out, Finset.mem_singleton]
        constructor
        · intro h; exact (σe.symm_apply_eq.mpr h).symm
        · intro h; subst h; exact (σe.apply_symm_apply v).symm
      have h9_eq : ∀ v, 3 * yT (σe.symm v) + yT (σ v) = 1 := fun v => by
        simpa [inSum, hin_eq v] using (hall_out v (σ v) (hall_y_pos v) (hσ_mem v)).2
      have hT_card4 : T.card = 4 := by
        have hsum := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => h9_eq v
        have hS1 : ∑ v, yT (σe.symm v) = 1 := (σe.symm.sum_comp yT).trans hY1
        have hS2 : ∑ v, yT (σ v) = 1 := (σe.sum_comp yT).trans hY1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, hS1, hS2] at hsum
        have hcardR : (Fintype.card {w : V // w ∈ T} : ℝ) = 4 := by linarith only [hsum]
        rw [Fintype.card_coe] at hcardR
        exact_mod_cast hcardR
      have hσ_ne1 : ∀ v, σ v ≠ v := fun v h => by
        have hm := hσ_mem v; rw [h] at hm; exact DT.loopless v hm
      have hσ_ne2 : ∀ v, σ (σ v) ≠ v := fun v h => by
        have hm := hσ_mem (σ v); rw [h] at hm; exact DT.oriented v (σ v) (hσ_mem v) hm
      have hσ_ne3 : ∀ v, σ (σ (σ v)) ≠ v := fun v h => by
        have hm := hσ_mem (σ (σ v)); rw [h] at hm
        exact hTF_T v (σ v) (σ (σ v)) (Or.inl (hσ_mem v)) (Or.inl (hσ_mem (σ v))) (Or.inr hm)
      have hσ4 : ∀ v, σ (σ (σ (σ v))) = v := fun v => by
        have hcard_eq : ({v, σ v, σ (σ v), σ (σ (σ v))} : Finset _).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [(hσ_ne1 v).symm, (hσ_ne2 v).symm, (hσ_ne3 v).symm]),
              Finset.card_insert_of_notMem (by simp [(hσ_ne1 (σ v)).symm, (hσ_ne2 (σ v)).symm]),
              Finset.card_insert_of_notMem (by simp [(hσ_ne1 (σ (σ v))).symm]),
              Finset.card_singleton]
        have huniv := Finset.eq_univ_of_card ({v, σ v, σ (σ v), σ (σ (σ v))} : Finset _)
          (by rw [hcard_eq, Fintype.card_coe, hT_card4])
        have hmem : σ (σ (σ (σ v))) ∈ ({v, σ v, σ (σ v), σ (σ (σ v))} : Finset _) :=
          huniv ▸ mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact h
        · exact (hσ_ne3 (σ v) h).elim
        · exact (hσ_ne2 (σ (σ v)) h).elim
        · exact (hσ_ne1 (σ (σ (σ v))) h).elim
      have hy_quarter : ∀ v, yT v = 1 / 4 := fun v => by
        have h1 := h9_eq (σ v); have h2 := h9_eq (σ (σ (σ v)))
        have hs1 : σe.symm (σ v) = v := σe.symm_apply_apply v
        have hs2 : σe.symm (σ (σ (σ v))) = σ (σ v) := σe.symm_apply_apply (σ (σ v))
        rw [hs1] at h1; rw [hs2, hσ4 v] at h2
        linarith only [h1, h2]
      have hx_quarter : ∀ i ∈ T, x i = 1 / 4 := fun i hi => by
        let v : {w : V // w ∈ T} := ⟨i, hi⟩
        have hprev := hy_quarter (σe.symm v)
        have hpos := hall_y_pos (σe.symm v)
        have hout_v : outSum DT xT (σe.symm v) = x i := by
          have ha : σ (σe.symm v) = v := σe.apply_symm_apply v
          simp only [outSum, hσ_out, ha, Finset.sum_singleton, xT, v]
        have hres_eq : yT (σe.symm v) = max 0 (1 - 3 * x i) := by simp [yT, residual, hout_v]
        have hnn : 0 ≤ 1 - 3 * x i := by
          by_contra hlt; rw [max_eq_left (not_le.mp hlt).le] at hres_eq; linarith only [hpos, hres_eq]
        rw [max_eq_right hnn] at hres_eq
        linarith only [hres_eq, hprev]
      refine ⟨hT_card4, ?_, hx_quarter⟩
      intro i hi
      exact ⟨(σ ⟨i, hi⟩).val,
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (hσ_mem ⟨i, hi⟩)).2, (σ ⟨i, hi⟩).property⟩,
        fun j hj => congrArg Subtype.val (hσ_uniq ⟨i, hi⟩ ⟨j, (Finset.mem_inter.mp hj).2⟩
          (Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_inter.mp hj).1⟩))⟩
  · rintro ⟨hout_ge1, hcase⟩
    have hrem0 : ∑ i ∈ Finset.univ \ T, (residual 3 D x 1 i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := hout_ge1 i (Finset.mem_sdiff.mp hi).2
        simp [residual, max_eq_left (by linarith only [this] : 1 - 3 * outSum D x i ≤ 0)]
    rw [hsplit_V, hrem0, add_zero]
    rcases hcase with h1 | ⟨u, v, huv, hTuv, hvu, hxv⟩ | ⟨h4, huniq, hx4⟩
    · have hcard1 : Fintype.card {w : V // w ∈ T} = 1 := by rw [Fintype.card_coe, h1]
      have : Subsingleton {w : V // w ∈ T} := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      have hzero_out : ∀ w : {w : V // w ∈ T}, outSum DT xT w = 0 := fun w => by
        have : DT.out w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
          exact DT.loopless w (Subsingleton.elim z w ▸ hz)
        simp [outSum, this]
      have hzero_gap : gapQuad DT xT = 0 :=
        Finset.sum_eq_zero fun w _ => by
          have : DT.gapSet w = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
            exact (Finset.mem_filter.mp hz).2.1 (Subsingleton.elim w z)
          simp [gapSum, this]
      unfold thresholdV
      simp only [residual, hzero_out, hzero_gap, mul_zero, sub_zero, add_zero, max_eq_right zero_le_one,
        one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard1, Nat.cast_one]
    · have huT : u ∈ T := by rw [hTuv]; simp
      have hvT : v ∈ T := by rw [hTuv]; simp
      have hgap0 : gapQuad DT xT = 0 :=
        Finset.sum_eq_zero fun w _ => by
          have : DT.gapSet w = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
            have hg := (Finset.mem_filter.mp hz).2
            have hw' := Finset.mem_insert.mp (by rw [← hTuv]; exact w.property)
            have hz' := Finset.mem_insert.mp (by rw [← hTuv]; exact z.property)
            rcases hw' with h1 | h1 <;> rcases hz' with h2 | h2
            · exact hg.1 (Subtype.ext (h1.trans h2.symm))
            · exact hg.2.1 (Finset.mem_filter.mpr ⟨mem_univ _, by rw [h1, Finset.mem_singleton.mp h2]; exact hvu⟩)
            · exact hg.2.2 (Finset.mem_filter.mpr ⟨mem_univ _, by rw [h2, Finset.mem_singleton.mp h1]; exact hvu⟩)
            · exact hg.1 (Subtype.ext ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm))
          simp [gapSum, this]
      have hout_v : outSum DT xT ⟨v, hvT⟩ = 0 := by
        have : DT.out ⟨v, hvT⟩ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
          have hz' := Finset.mem_insert.mp (by rw [← hTuv]; exact z.property)
          rcases hz' with h1 | h1
          · exact D.oriented u v hvu (h1 ▸ (Finset.mem_filter.mp hz).2)
          · exact D.loopless v (Finset.mem_singleton.mp h1 ▸ (Finset.mem_filter.mp hz).2)
        simp [outSum, this]
      have hout_u : outSum DT xT ⟨u, huT⟩ = x v := by
        have : DT.out ⟨u, huT⟩ = {⟨v, hvT⟩} := by
          ext z; simp only [Finset.mem_singleton]
          refine ⟨fun hz => ?_, fun h => h ▸ Finset.mem_filter.mpr ⟨mem_univ _, hvu⟩⟩
          have hz' := Finset.mem_insert.mp (by rw [← hTuv]; exact z.property)
          rcases hz' with h1 | h1
          · exact (D.loopless u (h1 ▸ (Finset.mem_filter.mp hz).2)).elim
          · exact Subtype.ext (Finset.mem_singleton.mp h1)
        simp [outSum, this, xT]
      have huniv : (Finset.univ : Finset {w : V // w ∈ T}) = {⟨u, huT⟩, ⟨v, hvT⟩} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hz' := Finset.mem_insert.mp (by rw [← hTuv]; exact z.property)
        rcases hz' with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))
      unfold thresholdV
      rw [hgap0, mul_zero, add_zero, huniv, Finset.sum_pair (fun h => huv (congrArg Subtype.val h))]
      simp [residual, hout_u, hout_v, max_eq_left (by linarith only [hxv] : 1 - 3 * x v ≤ 0)]
    · have ho1 : ∀ w : {v : V // v ∈ T}, (DT.out w).card = 1 := fun w => by
        obtain ⟨j, hj, hju⟩ := huniq w.val w.property
        refine Finset.card_eq_one.mpr ⟨⟨j, (Finset.mem_inter.mp hj).2⟩, ?_⟩
        ext z; simp only [Finset.mem_singleton]
        exact ⟨fun hz => Subtype.ext (hju z.val (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz).2, z.property⟩)),
               fun h => h ▸ Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_inter.mp hj).1⟩⟩
      have hsum_out : ∀ w : {v : V // v ∈ T}, outSum DT xT w = 1 / 4 := fun w => by
        obtain ⟨j, hj, hju⟩ := huniq w.val w.property
        have hDT_out : DT.out w = {⟨j, (Finset.mem_inter.mp hj).2⟩} := by
          ext z; simp only [Finset.mem_singleton]
          exact ⟨fun hz => Subtype.ext (hju z.val (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz).2, z.property⟩)),
                 fun h => h ▸ Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_inter.mp hj).1⟩⟩
        simp [outSum, hDT_out, xT, hx4 j (Finset.mem_inter.mp hj).2]
      have hres_sum : ∑ w : {v : V // v ∈ T}, (residual 3 DT xT 1 w) ^ 2 = 1 / 4 := by
        have : ∀ w : {v : V // v ∈ T}, (residual 3 DT xT 1 w) ^ 2 = 1 / 16 := fun w => by
          rw [residual, hsum_out w]; norm_num
        simp_rw [this]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, h4, nsmul_eq_mul]; norm_num
      have hcard_in1 : ∀ w : {v : V // v ∈ T}, (DT.inn w).card = 1 := by
        have hdc : ∑ w : {v : V // v ∈ T}, (DT.inn w).card = 4 := by
          have : ∑ w : {v : V // v ∈ T}, (DT.inn w).card = ∑ w : {v : V // v ∈ T}, (DT.out w).card := by
            simp_rw [Finset.card_eq_sum_ones]
            have h1 : ∀ w : {v : V // v ∈ T}, ∑ _u ∈ DT.inn w, (1 : ℕ) =
                ∑ u : {v : V // v ∈ T}, if w ∈ DT.out u then 1 else 0 := by
              intro w; rw [← Finset.sum_filter]; congr 1
            have h2 : ∀ u : {v : V // v ∈ T}, ∑ _w ∈ DT.out u, (1 : ℕ) =
                ∑ w : {v : V // v ∈ T}, if w ∈ DT.out u then 1 else 0 := by
              intro u; rw [← Finset.sum_filter]; congr 1; ext w; simp
            simp_rw [h1, h2]; rw [Finset.sum_comm]
          rw [this]; simp [ho1, h4]
        have hge1 : ∀ w : {v : V // v ∈ T}, 1 ≤ (DT.inn w).card := fun w => by
          by_contra h0
          have hemp : DT.inn w = ∅ := Finset.card_eq_zero.mp (by omega)
          let R := (Finset.univ : Finset {v : V // v ∈ T}).erase w
          have hR_card : R.card = 3 := by
            rw [Finset.card_erase_of_mem (mem_univ w), Finset.card_univ, Fintype.card_coe, h4]
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
          have hnext : ∀ u ∈ R, ∃ z ∈ R, z ∈ DT.out u := fun u _ => by
            obtain ⟨j, hj, _⟩ := huniq u.val u.property
            let z : {v : V // v ∈ T} := ⟨j, (Finset.mem_inter.mp hj).2⟩
            have hz_out : z ∈ DT.out u := Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_inter.mp hj).1⟩
            have hzw : z ≠ w := fun h => by
              have : u ∈ DT.inn w := mem_inn.mpr (h ▸ hz_out)
              rw [hemp] at this; exact Finset.notMem_empty _ this
            exact ⟨z, Finset.mem_erase.mpr ⟨hzw, mem_univ z⟩, hz_out⟩
          obtain ⟨b, hb, hab⟩ := hnext a ha
          obtain ⟨c, hc, hbc⟩ := hnext b hb
          have hba : b ≠ a := fun h => DT.loopless a (h ▸ hab)
          have hcb : c ≠ b := fun h => DT.loopless b (h ▸ hbc)
          have hca : c ≠ a := fun h => DT.oriented a b hab (h ▸ hbc)
          have hR_eq : R = {a, b, c} := by
            symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            · rw [hR_card, Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                  Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
          obtain ⟨d, hd, hcd⟩ := hnext c hc
          rw [hR_eq] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hda | hdb | hdc
          · exact D.induce_undirTriFree hTF T a b c (Or.inl hab) (Or.inl hbc) (Or.inr (hda ▸ hcd))
          · exact DT.oriented b c hbc (hdb ▸ hcd)
          · exact DT.loopless c (hdc ▸ hcd)
        intro w
        have := hge1 w
        by_contra hne1
        have hrest : 3 ≤ ∑ z ∈ Finset.univ.erase w, (DT.inn z).card := by
          calc 3 = (Finset.univ.erase w).card := by
                rw [Finset.card_erase_of_mem (mem_univ w), Finset.card_univ, Fintype.card_coe, h4]
            _ ≤ _ := by simpa using Finset.sum_le_sum fun z (_ : z ∈ Finset.univ.erase w) => hge1 z
        have hsum := Finset.add_sum_erase Finset.univ (fun z => (DT.inn z).card) (mem_univ w)
        omega
      have hgap_sum : ∀ w : {v : V // v ∈ T}, gapSum DT xT w = 1 / 4 := fun w => by
        have hpt : (Finset.univ : Finset {v : V // v ∈ T}).card =
            1 + (DT.out w).card + (DT.inn w).card + (DT.gapSet w).card := by
          have h1 : ∀ z : {v : V // v ∈ T}, (1 : ℕ) =
              (if z = w then 1 else 0) + (if z ∈ DT.out w then 1 else 0) +
              (if z ∈ DT.inn w then 1 else 0) + (if DT.gap w z then 1 else 0) := fun z => by
            by_cases hzw : z = w
            · subst hzw; simp [mem_inn, DT.loopless z, OrientedDigraph.gap]
            · by_cases ho : z ∈ DT.out w
              · have hi : z ∉ DT.inn w := by rw [mem_inn]; exact DT.oriented w z ho
                simp [hzw, ho, hi, OrientedDigraph.gap]
              · by_cases hi : z ∈ DT.inn w
                · simp [hzw, ho, hi, mem_inn.mp hi, OrientedDigraph.gap]
                · have ho' : w ∉ DT.out z := by rwa [mem_inn] at hi
                  simp [hzw, ho, hi, ho', Ne.symm hzw, OrientedDigraph.gap]
          rw [Finset.card_eq_sum_ones, Finset.sum_congr rfl fun z _ => h1 z]
          simp only [Finset.sum_add_distrib]
          have ha : ∑ z : {v : V // v ∈ T}, (if z = w then 1 else 0) = 1 := by simp
          have hb : ∑ z : {v : V // v ∈ T}, (if z ∈ DT.out w then 1 else 0) = (DT.out w).card := by
            rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext z; simp
          have hc : ∑ z : {v : V // v ∈ T}, (if z ∈ DT.inn w then 1 else 0) = (DT.inn w).card := by
            rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1; ext z; simp
          have hd : ∑ z : {v : V // v ∈ T}, (if DT.gap w z then 1 else 0) = (DT.gapSet w).card := by
            rw [← Finset.sum_filter, Finset.card_eq_sum_ones]; congr 1
          rw [ha, hb, hc, hd]
        have hgc : (DT.gapSet w).card = 1 := by
          rw [Finset.card_univ, Fintype.card_coe, h4, ho1 w, hcard_in1 w] at hpt; omega
        unfold gapSum
        rw [Finset.sum_congr rfl fun z _ => hx4 z.val z.property, Finset.sum_const, hgc,
            nsmul_eq_mul]; norm_num
      have hgap_q : gapQuad DT xT = 1 / 4 := by
        unfold gapQuad
        have : ∀ w : {v : V // v ∈ T}, xT w * gapSum DT xT w = 1 / 16 := fun w => by
          dsimp only [xT]; rw [hgap_sum w, hx4 w.val w.property]; norm_num
        simp_rw [this]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, h4, nsmul_eq_mul]; norm_num
      unfold thresholdV
      rw [hres_sum, hgap_q]; norm_num

end CutoffThree

/-! ### 2. Cutoffs `q ≥ 4`: redistribution around a shortest directed cycle (Turn 14 eqs. (11)–(13)) -/

section CutoffGeFour

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct a `DirWalk` of length `d` along a sequence `f : ℕ → V` with `f (j + 1) ∈ D.out (f j)`. -/
lemma dirWalk_of_seq {D : OrientedDigraph V} (f : ℕ → V) (d : ℕ)
    (hstep : ∀ j < d, f (j + 1) ∈ D.out (f j)) :
    DirWalk D d (f 0) (f d) := by
  induction d with
  | zero => exact DirWalk.nil _
  | succ d ih =>
    have hw := ih fun j hj => hstep j (by omega)
    exact hw.append (DirWalk.cons (hstep d (by omega)) (DirWalk.nil _))

/-- Turn 14 eq. (9) along any directed walk sequence `f 0 → f 1 → ... → f h` (`h = q - 2`). -/
lemma seq_ineq_9 {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (hQF : D.QFree q) (hNS : D.NoShortShortcut q)
    {x y : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hstat : ∀ i, gapSum D x i = ((q : ℝ) - 2) * inSum D y i)
    (hfeas : ∀ i, 1 ≤ (q : ℝ) * outSum D x i + y i)
    (f : ℕ → V) (hstep : ∀ j < q - 2, f (j + 1) ∈ D.out (f j)) :
    let h := q - 2
    1 - (1 / (h : ℝ)) * (∑ j ∈ Finset.Icc 1 h, y (f j)) ≤ (q : ℝ) * inSum D y (f 0) := by
  intro h
  have hh_pos : 0 < h := by omega
  have hhR_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hh_cast : (h : ℝ) = (q : ℝ) - 2 := by
    rw [show h = q - 2 from rfl, Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  have hwalk_sub : ∀ a b : ℕ, a ≤ b → b ≤ h → DirWalk D (b - a) (f a) (f b) := by
    intro a b hab hbh
    have := dirWalk_of_seq (fun j => f (a + j)) (b - a) fun j hj => by
      simpa [add_assoc] using hstep (a + j) (by omega)
    simpa [show a + (b - a) = b by omega] using this
  have hsub : ∀ j ∈ Finset.Icc 1 h, D.out (f j) ⊆ D.gapSet (f 0) := by
    intro j hj k hk
    have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
    have hwk0 : DirWalk D j (f 0) (f j) := by
      simpa using hwalk_sub 0 j (by omega) hj2
    have hwk : DirWalk D (j + 1) (f 0) k :=
      hwk0.append (DirWalk.cons hk (DirWalk.nil k))
    refine Finset.mem_filter.mpr ⟨mem_univ k, ?_, ?_, ?_⟩
    · intro h0k; subst h0k; exact hQF (j + 1) (by omega) (by omega) (f 0) hwk
    · intro h0k; exact hNS (j + 1) (by omega) (by omega) (f 0) k h0k hwk
    · intro hk0; exact hQF (j + 2) (by omega) (by omega) (f 0)
        (hwk.append (DirWalk.cons hk0 (DirWalk.nil (f 0))))
  have hdisj : (Finset.Icc 1 h : Set ℕ).PairwiseDisjoint (fun j => D.out (f j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂
    change Disjoint (D.out (f j₁)) (D.out (f j₂))
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hNS (j₂ - j₁ + 1) (by omega) (by omega) (f j₁) k hk₁
        ((hwalk_sub j₁ j₂ hlt.le h2.2).append (DirWalk.cons hk₂ (DirWalk.nil k)))
    · exact hNS (j₁ - j₂ + 1) (by omega) (by omega) (f j₂) k hk₂
        ((hwalk_sub j₂ j₁ hgt.le h1.2).append (DirWalk.cons hk₁ (DirWalk.nil k)))
  have hsum_le : ∑ j ∈ Finset.Icc 1 h, outSum D x (f j) ≤ (h : ℝ) * inSum D y (f 0) := by
    calc ∑ j ∈ Finset.Icc 1 h, outSum D x (f j)
        = ∑ k ∈ (Finset.Icc 1 h).biUnion (fun j => D.out (f j)), x k :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ gapSum D x (f 0) := Finset.sum_le_sum_of_subset_of_nonneg
          (by intro k hk; rcases Finset.mem_biUnion.mp hk with ⟨j, hj, hkj⟩; exact hsub j hj hkj)
          fun k _ _ => hx k
      _ = (h : ℝ) * inSum D y (f 0) := by rw [hstat (f 0), hh_cast]
  have hlo : (h : ℝ) - ∑ j ∈ Finset.Icc 1 h, y (f j) ≤
      (q : ℝ) * ∑ j ∈ Finset.Icc 1 h, outSum D x (f j) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 1 h) => hfeas (f j)
    rw [Finset.sum_const, Nat.card_Icc, show h + 1 - 1 = h by omega, nsmul_eq_mul, mul_one,
        Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith only [h1]
  have hcomb : (h : ℝ) - ∑ j ∈ Finset.Icc 1 h, y (f j) ≤ (h : ℝ) * ((q : ℝ) * inSum D y (f 0)) := by
    have hm := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg q)
    linarith only [hlo, hm]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hhR_pos.le)
  have hcancel : (1 / (h : ℝ)) * (h : ℝ) = 1 := by field_simp [hhR_pos.ne']
  rw [mul_sub, hcancel, ← mul_assoc, hcancel, one_mul] at hdiv
  exact hdiv

/-- Extract a vertex sequence of length `k + 1` along a `DirWalk`. -/
lemma DirWalk.exists_seq {D : OrientedDigraph V} {k : ℕ} {u v : V} (hw : DirWalk D k u v) :
    ∃ f : Fin (k + 1) → V, f 0 = u ∧ f ⟨k, Nat.lt_succ_self k⟩ = v ∧
      ∀ (j : ℕ) (hj : j < k), f ⟨j + 1, by omega⟩ ∈ D.out (f ⟨j, by omega⟩) := by
  induction hw with
  | nil u => exact ⟨fun _ => u, rfl, rfl, fun _ hj => by omega⟩
  | @cons k u w v hstep _ ih =>
    obtain ⟨f, hf0, hflast, hfstep⟩ := ih
    refine ⟨Fin.cases u f, rfl, ?_, fun j hj => ?_⟩
    · exact hflast
    · cases j with
      | zero =>
        change f 0 ∈ D.out u
        rwa [hf0]
      | succ j' =>
        exact hfstep j' (by omega)

/-- Turn 14 eq. (8) for `q ≥ 4`: redistribution around a shortest directed cycle. -/
theorem threshold_linear_walk_ge4 {q : ℕ} (hq : 4 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    (hQF : D.QFree q) (hNS : D.NoShortShortcut q) (hND : D.NoTwoStepDiamond)
    {x y : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hstat : ∀ i, gapSum D x i = ((q : ℝ) - 2) * inSum D y i)
    (hfeas : ∀ i, 1 ≤ (q : ℝ) * outSum D x i + y i) :
    1 ≤ ∑ i : V, y i := by
  have hq3 : 3 ≤ q := by omega
  set h : ℕ := q - 2 with hh_def
  have hh_pos : 0 < h := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [this]
  by_cases hsink : ∃ s : V, D.out s = ∅
  · obtain ⟨s, hs⟩ := hsink
    have h1 := hfeas s; simp [outSum, hs] at h1
    exact le_trans h1 (Finset.single_le_sum (fun i _ => hy i) (mem_univ s))
  push Not at hsink
  -- Existence of a directed cycle.
  have hcyc_ex : ∃ m : ℕ, 1 ≤ m ∧ ∃ u : V, DirWalk D m u u := by
    obtain ⟨u0⟩ := ‹Nonempty V›
    choose σ hσ using hsink
    obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card V + 1) => σ^[i.val] u0) (by simp)
    have hw_it : ∀ u d, DirWalk D d u (σ^[d] u) := fun u d =>
      dirWalk_of_seq (fun j => σ^[j] u) d fun j _ => by
        rw [Function.iterate_succ_apply']; exact hσ _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · refine ⟨b.val - a.val, by omega, σ^[a.val] u0, ?_⟩
      have hw := hw_it (σ^[a.val] u0) (b.val - a.val)
      have : σ^[b.val - a.val] (σ^[a.val] u0) = σ^[b.val] u0 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      rwa [this, ← hEq] at hw
    · refine ⟨a.val - b.val, by omega, σ^[b.val] u0, ?_⟩
      have hw := hw_it (σ^[b.val] u0) (a.val - b.val)
      have : σ^[a.val - b.val] (σ^[b.val] u0) = σ^[a.val] u0 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
      rwa [this, hEq] at hw
  classical
  set m : ℕ := Nat.find hcyc_ex
  obtain ⟨hm1, uC, hwC⟩ := Nat.find_spec hcyc_ex
  have hm_min : ∀ k : ℕ, 1 ≤ k → ∀ u : V, DirWalk D k u u → m ≤ k := fun k hk u hw =>
    Nat.find_min' hcyc_ex ⟨hk, u, hw⟩
  have hm_gt_q : q + 1 ≤ m := by
    by_contra hlt; exact hQF m hm1 (by omega) uC hwC
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨walkSeq, hws0, hws_last, hws_step⟩ := hwC.exists_seq
  let C : ℕ → V := fun r => walkSeq ⟨r % m, Nat.lt_succ_of_lt (Nat.mod_lt r (by omega))⟩
  have hC_mod : ∀ r : ℕ, C (r % m) = C r := fun r => by simp [C]
  have hC_step : ∀ r : ℕ, C (r + 1) ∈ D.out (C r) := fun r => by
    have hrm := Nat.mod_lt r (by omega : 0 < m)
    by_cases hlast : r % m + 1 < m
    · have hm1' : (r + 1) % m = r % m + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hlast]
      simp only [C, hm1']; exact hws_step (r % m) hrm
    · have hr_eq : r % m = m - 1 := by omega
      have hm1' : (r + 1) % m = 0 := by
        rw [Nat.add_mod, hr_eq, Nat.mod_eq_of_lt (by omega : 1 < m),
            show m - 1 + 1 = m by omega, Nat.mod_self]
      simp only [C, hm1', hr_eq]
      have hst := hws_step (m - 1) (by omega)
      have hlast_eq : walkSeq ⟨m - 1 + 1, by omega⟩ = walkSeq ⟨0, by omega⟩ := by
        have h1 : walkSeq ⟨m - 1 + 1, by omega⟩ = uC := by
          have heq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hws_last
        rw [h1, show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl, hws0]
      rwa [hlast_eq] at hst
  have hC_walk : ∀ r d : ℕ, DirWalk D d (C r) (C (r + d)) := fun r d => by
    simpa using dirWalk_of_seq (fun j => C (r + j)) d fun j _ => by
      simpa [add_assoc] using hC_step (r + j)
  have hC_inj : ∀ r s : ℕ, r < m → s < m → C r = C s → r = s := by
    intro r s hr hs hEq; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw := hC_walk r (s - r)
      rw [show r + (s - r) = s by omega, ← hEq] at hw
      have := hm_min (s - r) (by omega) (C r) hw; omega
    · have hw := hC_walk s (r - s)
      rw [show s + (r - s) = r by omega, hEq] at hw
      have := hm_min (r - s) (by omega) (C s) hw; omega
  let Cset : Finset V := (Finset.range m).image C
  have hC_mem : ∀ r : ℕ, C r ∈ Cset := fun r =>
    Finset.mem_image.mpr ⟨r % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hC_mod r⟩
  let degC : V → ℕ := fun v => (D.out v ∩ Cset).card
  -- Cyclic forward distance helper.
  have hcyc_dist : ∀ r s : ℕ,
      (s % m + m - r % m) % m < m ∧ C (r + (s % m + m - r % m) % m) = C s := by
    intro r s
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [← hC_mod (r + (s % m + m - r % m) % m), ← hC_mod s]
    congr 1
    have h1 : (r + (s % m + m - r % m) % m) % m = (r % m + (s % m + m - r % m)) % m := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
    have hr := Nat.mod_lt r (by omega : 0 < m)
    rw [h1, show r % m + (s % m + m - r % m) = s % m + m by omega, Nat.add_mod_right, Nat.mod_mod]
  -- Chordlessness: every c ∈ Cset has degC c = 1.
  have hC_deg1 : ∀ r : ℕ, degC (C r) = 1 := by
    intro r
    refine Finset.card_eq_one.mpr ⟨C (r + 1), ?_⟩
    ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw_out, hw_C⟩
      rcases Finset.mem_image.mp hw_C with ⟨s, _, rfl⟩
      set δ := (s % m + m - r % m) % m
      obtain ⟨hδ_lt, hCs⟩ := hcyc_dist r s
      have hw_back : DirWalk D (m - δ) (C s) (C r) := by
        have := hC_walk (r + δ) (m - δ)
        rw [hCs, show r + δ + (m - δ) = r + m by omega, ← hC_mod (r + m), Nat.add_mod_right, hC_mod] at this
        exact this
      have hδ_le1 : δ ≤ 1 := by
        have := hm_min (m - δ + 1) (by omega) (C r) (DirWalk.cons hw_out hw_back); omega
      have hδ_ne0 : δ ≠ 0 := fun h0 => D.loopless (C r) (by
        have hCs' : C (r + δ) = C s := hCs
        rw [h0, add_zero] at hCs'; exact hCs' ▸ hw_out)
      have hδ1 : δ = 1 := by omega
      have hCs' : C (r + δ) = C s := hCs
      rw [hδ1] at hCs'; exact hCs'.symm
    · rintro rfl; exact ⟨hC_step r, hC_mem (r + 1)⟩
  -- Equation (11): m ≤ q * ∑ v, degC v * y v + ∑ c ∈ Cset, y c.
  have h11 : (m : ℝ) ≤ (q : ℝ) * (∑ v : V, (degC v : ℝ) * y v) + ∑ c ∈ Cset, y c := by
    have hrow : ∀ r : ℕ, 1 - (1 / (h : ℝ)) * (∑ j ∈ Finset.Icc 1 h, y (C (r + j))) ≤
        (q : ℝ) * inSum D y (C r) := fun r =>
      seq_ineq_9 hq3 D hQF hNS hx hstat hfeas (fun j => C (r + j)) fun j _ => by
        simpa [add_assoc] using hC_step (r + j)
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.range m) => hrow r
    have hshift : ∀ j : ℕ, ∑ r ∈ Finset.range m, y (C (r + j)) = ∑ c ∈ Cset, y c := by
      intro j
      have h1 : ∑ r ∈ Finset.range m, y (C (r + j)) = ∑ r ∈ Finset.range m, y (C r) := by
        refine Finset.sum_bij (fun r _ => (r + j) % m) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro r₁ hr₁ r₂ hr₂ hEq
          have := Nat.ModEq.add_right_cancel' j hEq
          rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hr₁),
              Nat.mod_eq_of_lt (Finset.mem_range.mp hr₂)] at this
          exact this
        · intro s hs
          refine ⟨(s + m - j % m) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          have hj := Nat.mod_lt j (by omega : 0 < m)
          have hj_lt : j % m < m := Nat.mod_lt j (by omega)
          have hdiv : j = m * (j / m) + j % m := (Nat.div_add_mod j m).symm
          have hadd : s + m - j % m + j = s + m * (j / m + 1) := by
            calc s + m - j % m + j
                = s + m - j % m + (m * (j / m) + j % m) := by rw [← hdiv]
              _ = s + m + m * (j / m) := by omega
              _ = s + m * (j / m + 1) := by ring
          rw [Nat.mod_add_mod, hadd, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]
        · intro r _; simp [hC_mod]
      rw [h1]
      exact (Finset.sum_image fun r₁ hr₁ r₂ hr₂ hEq =>
        hC_inj r₁ r₂ (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hEq).symm
    have hlhs : ∑ r ∈ Finset.range m, (1 - (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (C (r + j))) =
        (m : ℝ) - ∑ c ∈ Cset, y c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hshift]
      have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
      rw [Finset.sum_const, Nat.card_Icc, show h + 1 - 1 = h by omega, nsmul_eq_mul,
          ← mul_assoc, one_div_mul_cancel hhR.ne', one_mul]
    have hrhs : ∑ r ∈ Finset.range m, (q : ℝ) * inSum D y (C r) =
        (q : ℝ) * ∑ v : V, (degC v : ℝ) * y v := by
      rw [← Finset.mul_sum]; congr 1
      have h1 : ∑ r ∈ Finset.range m, inSum D y (C r) = ∑ c ∈ Cset, inSum D y c :=
        (Finset.sum_image fun r₁ hr₁ r₂ hr₂ hEq =>
          hC_inj r₁ r₂ (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hEq).symm
      rw [h1]
      have h2 : ∀ c : V, inSum D y c = ∑ v : V, if c ∈ D.out v then y v else 0 := fun c => by
        unfold inSum; rw [← Finset.sum_filter]; congr 1
      simp_rw [h2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; congr 1
      have hset : Cset.filter (fun c => c ∈ D.out v) = D.out v ∩ Cset := by
        ext c; simp [and_comm]
      rw [hset]
    rw [hlhs, hrhs] at hsum
    linarith only [hsum]
  -- Define high vertices H = {v | q * degC v > m}.
  let H : Finset V := Finset.univ.filter fun v => m < q * degC v
  have hH_disj_C : ∀ v ∈ H, v ∉ Cset := by
    intro v hv hvC
    rcases Finset.mem_image.mp hvC with ⟨r, _, rfl⟩
    have hgt : m < q * degC (C r) := (Finset.mem_filter.mp hv).2
    rw [hC_deg1 r, mul_one] at hgt
    omega
  have hH_ge2 : ∀ v ∈ H, 2 ≤ degC v := fun v hv => by
    have hgt : m < q * degC v := (Finset.mem_filter.mp hv).2
    by_contra hle
    have : q * degC v ≤ q := by nlinarith
    omega
  -- First claim: no vertex of C enters H.
  have hno_C_to_H : ∀ c ∈ Cset, ∀ v ∈ H, v ∉ D.out c := by
    intro c hc v hv hcv
    rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega : 1 < 2) (hH_ge2 v hv))
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hc₁).2 with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hc₂).2 with ⟨s₂, hs₂, rfl⟩
    have hle2 : ∀ s : ℕ, C s ∈ D.out v → (s % m + m - r % m) % m = 2 := fun s hvs => by
      set δ := (s % m + m - r % m) % m
      obtain ⟨hδ_lt, hCs⟩ := hcyc_dist r s
      have hδ_ne0 : δ ≠ 0 := fun h0 => by
        have hCs' : C (r + δ) = C s := hCs
        rw [h0, add_zero] at hCs'
        exact D.oriented (C r) v hcv (hCs' ▸ hvs)
      have hδ_ne1 : δ ≠ 1 := fun h1 => by
        have hCs' : C (r + δ) = C s := hCs
        rw [h1] at hCs'
        exact hNS 2 (by omega) (by omega) (C r) (C (r + 1)) (hC_step r)
          (DirWalk.cons hcv (DirWalk.cons (hCs' ▸ hvs) (DirWalk.nil _)))
      have hδ_le2 : δ ≤ 2 := by
        by_contra hgt3
        have hw_back : DirWalk D (m - δ) (C s) (C r) := by
          have := hC_walk (r + δ) (m - δ)
          rw [hCs, show r + δ + (m - δ) = r + m by omega, ← hC_mod (r + m), Nat.add_mod_right, hC_mod] at this
          exact this
        have hcyc := DirWalk.cons hcv (DirWalk.cons hvs hw_back)
        have := hm_min (m - δ + 2) (by omega) (C r) hcyc
        omega
      omega
    have hd1 := hle2 s₁ (Finset.mem_inter.mp hc₁).1
    have hd2 := hle2 s₂ (Finset.mem_inter.mp hc₂).1
    have hEq1 := (hcyc_dist r s₁).2
    have hEq2 := (hcyc_dist r s₂).2
    rw [hd1] at hEq1; rw [hd2] at hEq2
    exact hcne (hEq1.symm.trans hEq2)
  -- Spacing lemma: any two distinct hits of w on C have forward cyclic distance ≥ q - 1.
  have hhit_space : ∀ w : V, ∀ r s : ℕ, C r ∈ D.out w → C s ∈ D.out w → C r ≠ C s →
      q - 1 ≤ (s % m + m - r % m) % m := by
    intro w r s hwr hws hne
    set δ := (s % m + m - r % m) % m
    obtain ⟨hδ_lt, hCs⟩ := hcyc_dist r s
    have hδ_ne0 : δ ≠ 0 := fun h0 => hne (by
      have hCs' : C (r + δ) = C s := hCs
      rw [h0, add_zero] at hCs'; exact hCs')
    by_contra hlt
    have hwk : DirWalk D (δ + 1) w (C s) :=
      DirWalk.cons hwr (hCs ▸ hC_walk r δ)
    exact hNS (δ + 1) (by omega) (by omega) w (C s) hws hwk
  -- Second claim (12): if u → v with v ∈ H, then degC u + (q - 1) * degC v ≤ m.
  have h12 : ∀ u v : V, v ∈ H → v ∈ D.out u →
      (m : ℝ) - (q : ℝ) * (degC u : ℝ) ≥ ((q : ℝ) - 1) * ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) := by
    intro u v hv huv
    suffices hnat : degC u + (q - 1) * degC v ≤ m by
      have hR : (degC u : ℝ) + ((q : ℝ) - 1) * (degC v : ℝ) ≤ (m : ℝ) := by
        have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        have := (Nat.cast_le (α := ℝ)).mpr hnat
        simpa [hq1] using this
      nlinarith only [hR, hqpos]
    -- Count hits by charging cyclic arcs starting at each hit in (D.out v ∩ Cset) ∪ (D.out u ∩ Cset)!
    -- Every hit of v charges the next (q - 1) cyclic indices {r, r+1, ..., r+q-2};
    -- every hit of u charges its own index {t} — and ALL these sets in Fin m are pairwise disjoint!
    let Vidx : Finset ℕ := (Finset.range m).filter fun r => C r ∈ D.out v
    let Uidx : Finset ℕ := (Finset.range m).filter fun t => C t ∈ D.out u
    have hVcard : Vidx.card = degC v := by
      refine Finset.card_bij (fun r _ => C r) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2, hC_mem r⟩
      · intro r₁ hr₁ r₂ hr₂ hEq
        exact hC_inj r₁ r₂ (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1) hEq
      · intro c hc
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hc).2 with ⟨r, hr, rfl⟩
        exact ⟨r, Finset.mem_filter.mpr ⟨hr, (Finset.mem_inter.mp hc).1⟩, rfl⟩
    have hUcard : Uidx.card = degC u := by
      refine Finset.card_bij (fun t _ => C t) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2, hC_mem t⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        exact hC_inj t₁ t₂ (Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1) hEq
      · intro c hc
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hc).2 with ⟨t, ht, rfl⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨ht, (Finset.mem_inter.mp hc).1⟩, rfl⟩
    -- Notice: for each r ∈ Vidx, the block B(r) = {(r + j) % m : j ∈ Icc 0 (q - 3)} of size q - 2
    -- and the block of u-hits: wait, for a v-hit r with a > 0 u-hits before the next v-hit s:
    -- d(r, u_1) ≥ q - 2, d(u_i, u_{i+1}) ≥ q - 1, d(u_a, s) ≥ 2.
    -- So charge each v-hit the q - 1 indices {r, r+1, ..., r+q-3} (size q-2) PLUS {r - 1} (size 1)!
    -- Let's check pairwise disjointness of:
    --   BV(r) = {(r + m - 1) % m} ∪ {(r + j) % m : 0 ≤ j ≤ q - 3}   (size q - 1!)
    --   BU(t) = {t}                                                   (size 1!)
    -- Check BV(r) ∩ BV(r') = ∅ for r ≠ r' ∈ Vidx:
    --   cyclic distance δ between r, r' satisfies q - 1 ≤ δ ≤ m - (q - 1)!
    --   offsets in BV are {-1, 0, ..., q - 3}, which span width q - 1, so disjoint!
    -- Check BV(r) ∩ BU(t) = ∅ for r ∈ Vidx, t ∈ Uidx:
    --   - t ≠ r: else u → C r and u → v → C r (shortcut length 2 ≤ q - 1)!
    --   - t ≠ (r + m - 1) % m: else C t → C r gives two 2-paths u → v → C r and u → C t → C r (contradicts hND)!
    --   - t ≠ (r + j) % m for 1 ≤ j ≤ q - 3: else u → v → C r → ... → C t has length j + 2 ≤ q - 1 (shortcut to u → C t)!
    -- OH!! THAT IS SO INSANELY CLEAN — NO INTERVAL SUMMATION, JUST DISJOINT `Finset.biUnion` IN `range m`!!
    let blockV : ℕ → Finset ℕ := fun r =>
      insert ((r + m - 1) % m) ((Finset.range (q - 2)).image fun j => (r + j) % m)
    have hblockV_sub : ∀ r ∈ Vidx, blockV r ⊆ Finset.range m := fun r _ x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hblockV_card : ∀ r ∈ Vidx, (blockV r).card = q - 1 := fun r hr => by
      have hrm : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hnot : (r + m - 1) % m ∉ (Finset.range (q - 2)).image (fun j => (r + j) % m) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
        have hjl : j < q - 2 := Finset.mem_range.mp hj
        have hmod : (r + m - 1) ≡ (r + j) [MOD m] := hEq.symm
        have hmod' : r + (m - 1) ≡ r + j [MOD m] := by rwa [show r + m - 1 = r + (m - 1) by omega] at hmod
        have := Nat.ModEq.add_left_cancel' r hmod'
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn, Finset.card_range]
      · omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂
        have := Nat.ModEq.add_left_cancel' r hEq
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact this
    have hblockV_disj : (Vidx : Set ℕ).PairwiseDisjoint blockV := by
      intro r₁ hr₁ r₂ hr₂ hne
      have h1m := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2m := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hc1 := (Finset.mem_filter.mp hr₁).2
      have hc2 := (Finset.mem_filter.mp hr₂).2
      have hsp1 : q - 1 ≤ (r₂ + m - r₁) % m := by
        have := hhit_space v r₁ r₂ hc1 hc2 (fun h => hne (hC_inj r₁ r₂ h1m h2m h))
        rwa [Nat.mod_eq_of_lt h1m, Nat.mod_eq_of_lt h2m] at this
      have hsp2 : q - 1 ≤ (r₁ + m - r₂) % m := by
        have := hhit_space v r₂ r₁ hc2 hc1 (fun h => hne (hC_inj r₁ r₂ h1m h2m h.symm))
        rwa [Nat.mod_eq_of_lt h1m, Nat.mod_eq_of_lt h2m] at this
      -- Each element of blockV r is (r + m + j - 1) % m for some j ∈ [0, q - 2].
      have hmem_off : ∀ r < m, ∀ x ∈ blockV r, ∃ j : ℕ, j < q - 1 ∧ x = (r + m + j - 1) % m := by
        intro r _ x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨0, by omega, by congr 1⟩
        · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact ⟨j + 1, by have := Finset.mem_range.mp hj; omega, by
            rw [show r + m + (j + 1) - 1 = r + j + m by omega, Nat.add_mod_right]⟩
      change Disjoint (blockV r₁) (blockV r₂)
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      obtain ⟨j₁, hj₁, hEq₁⟩ := hmem_off r₁ h1m x hx₁
      obtain ⟨j₂, hj₂, hEq₂⟩ := hmem_off r₂ h2m x hx₂
      have hmod : (r₁ + m + j₁ - 1) ≡ (r₂ + m + j₂ - 1) [MOD m] := hEq₁.symm.trans hEq₂
      by_cases hge : j₂ ≤ j₁
      · have hd : (r₂ + m - r₁) % m = j₁ - j₂ := by
          have h1 : (r₂ + m - r₁) ≡ (j₁ - j₂) [MOD m] := by
            have := Nat.ModEq.add_right (2 * m + 1 - r₁ - j₂) hmod
            have hl : r₁ + m + j₁ - 1 + (2 * m + 1 - r₁ - j₂) = (j₁ - j₂) + 3 * m := by
              have hq_le : q - 1 ≤ m := by omega
              omega
            have hr : r₂ + m + j₂ - 1 + (2 * m + 1 - r₁ - j₂) = (r₂ + m - r₁) + 2 * m := by
              have hq_le : q - 1 ≤ m := by omega
              omega
            rw [hl, hr] at this
            simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this.symm
          have hmod_lt : (j₁ - j₂) % m = j₁ - j₂ := Nat.mod_eq_of_lt (by omega)
          change (r₂ + m - r₁) % m = (j₁ - j₂) % m at h1
          rwa [hmod_lt] at h1
        omega
      · have hd : (r₁ + m - r₂) % m = j₂ - j₁ := by
          have h1 : (r₁ + m - r₂) ≡ (j₂ - j₁) [MOD m] := by
            have := Nat.ModEq.add_right (2 * m + 1 - r₂ - j₁) hmod.symm
            have hl : r₂ + m + j₂ - 1 + (2 * m + 1 - r₂ - j₁) = (j₂ - j₁) + 3 * m := by
              have hq_le : q - 1 ≤ m := by omega
              omega
            have hr : r₁ + m + j₁ - 1 + (2 * m + 1 - r₂ - j₁) = (r₁ + m - r₂) + 2 * m := by
              have hq_le : q - 1 ≤ m := by omega
              omega
            rw [hl, hr] at this
            simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this.symm
          have hmod_lt : (j₂ - j₁) % m = j₂ - j₁ := Nat.mod_eq_of_lt (by omega)
          change (r₁ + m - r₂) % m = (j₂ - j₁) % m at h1
          rwa [hmod_lt] at h1
        omega
    let BV : Finset ℕ := Vidx.biUnion blockV
    have hdisj_UV : Disjoint Uidx BV := by
      rw [Finset.disjoint_left]; intro t htU htV
      have htm : t < m := Finset.mem_range.mp (Finset.mem_filter.mp htU).1
      have hut : C t ∈ D.out u := (Finset.mem_filter.mp htU).2
      rcases Finset.mem_biUnion.mp htV with ⟨r, hrV, htr⟩
      have hrm : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hrV).1
      have hvr : C r ∈ D.out v := (Finset.mem_filter.mp hrV).2
      rcases Finset.mem_insert.mp htr with hprev | hj_mem
      · -- t = (r + m - 1) % m ⇒ C t → C r ⇒ two 2-paths u → v → C r and u → C t → C r!
        have hstep_tr : C r ∈ D.out (C t) := by
          have h1 := hC_step t
          have : C (t + 1) = C r := by
            rw [← hC_mod (t + 1), hprev, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show r + m - 1 + 1 = r + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrm]
          rwa [this] at h1
        have hveq : v = C t := hND u (C r) v (C t) huv hvr hut hstep_tr
        exact hH_disj_C v hv (hveq ▸ hC_mem t)
      · rcases Finset.mem_image.mp hj_mem with ⟨j, hj, hEq⟩
        have hjl : j < q - 2 := Finset.mem_range.mp hj
        have hCt : C (r + j) = C t := by rw [← hC_mod (r + j), hEq]
        have hwk : DirWalk D (j + 2) u (C t) :=
          DirWalk.cons huv (DirWalk.cons hvr (hCt ▸ hC_walk r j))
        exact hNS (j + 2) (by omega) (by omega) u (C t) hut hwk
    have hsub_all : Uidx ∪ BV ⊆ Finset.range m :=
      Finset.union_subset (fun t ht => (Finset.mem_filter.mp ht).1)
        (fun x hx => by rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩; exact hblockV_sub r hr hxr)
    have hcard_le : (Uidx ∪ BV).card ≤ m := by
      simpa [Finset.card_range] using Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj_UV, hUcard, Finset.card_biUnion hblockV_disj] at hcard_le
    have hBV_card : ∑ r ∈ Vidx, (blockV r).card = (q - 1) * degC v := by
      calc ∑ r ∈ Vidx, (blockV r).card
          = ∑ _r ∈ Vidx, (q - 1) := Finset.sum_congr rfl hblockV_card
        _ = (q - 1) * degC v := by rw [Finset.sum_const, hVcard, smul_eq_mul, mul_comm]
    rw [hBV_card] at hcard_le
    exact hcard_le
  -- Proof by contradiction: assume Y < 1.
  set Y : ℝ := ∑ v : V, y v with hY_def
  by_contra hlt
  have hY_lt1 : Y < 1 := not_le.mp hlt
  -- (13a) For every v ∈ H, q * inSum y v ≥ 1 - y(Cset) > 0.
  have ha_lb : ∀ v ∈ H, 1 - ∑ c ∈ Cset, y c ≤ (q : ℝ) * inSum D y v := by
    intro v hv
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega : 0 < 2) (hH_ge2 v hv))
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hc0).2 with ⟨r0, _, rfl⟩
    let f : ℕ → V := fun j => if j = 0 then v else C (r0 + (j - 1))
    have hstep : ∀ j < q - 2, f (j + 1) ∈ D.out (f j) := fun j _ => by
      cases j with
      | zero => simpa [f] using (Finset.mem_inter.mp hc0).1
      | succ j' => simpa [f, add_assoc] using hC_step (r0 + j')
    have h9 := seq_ineq_9 hq3 D hQF hNS hx hstat hfeas f hstep
    have hsum_le : ∑ j ∈ Finset.Icc 1 h, y (f j) ≤ ∑ c ∈ Cset, y c := by
      have h1 : ∑ j ∈ Finset.Icc 1 h, y (f j) =
          ∑ c ∈ (Finset.Icc 1 h).image f, y c := by
        rw [Finset.sum_image]
        intro j₁ hj₁ j₂ hj₂ hEq
        have h1' := Finset.mem_Icc.mp hj₁; have h2' := Finset.mem_Icc.mp hj₂
        have hf1 : f j₁ = C (r0 + (j₁ - 1)) := by simp [f, show j₁ ≠ 0 by omega]
        have hf2 : f j₂ = C (r0 + (j₂ - 1)) := by simp [f, show j₂ ≠ 0 by omega]
        rw [hf1, hf2] at hEq
        have hmEq : (r0 + (j₁ - 1)) % m = (r0 + (j₂ - 1)) % m :=
          hC_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by rwa [hC_mod, hC_mod])
        have := Nat.ModEq.add_left_cancel' r0 hmEq
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hy _
      intro c hc; rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
      have hj1 := (Finset.mem_Icc.mp hj).1
      simp only [f, show j ≠ 0 by omega, ↓reduceIte]; exact hC_mem _
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
    have hdiv_le : (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (f j) ≤ ∑ c ∈ Cset, y c := by
      have hnn := Finset.sum_nonneg fun c (_ : c ∈ Cset) => hy c
      have h1 : (1 / (h : ℝ)) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hh_pos)]; exact hh_ge1
      calc (1 / (h : ℝ)) * ∑ j ∈ Finset.Icc 1 h, y (f j)
          ≤ (1 / (h : ℝ)) * ∑ c ∈ Cset, y c :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one (Nat.cast_nonneg h))
        _ ≤ 1 * ∑ c ∈ Cset, y c := mul_le_mul_of_nonneg_right h1 hnn
        _ = ∑ c ∈ Cset, y c := one_mul _
    simp only [f, ↓reduceIte] at h9
    linarith only [h9, hdiv_le]
  have hyC_le_Y : ∑ c ∈ Cset, y c ≤ Y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Cset) fun _ _ _ => hy _
  have ha_pos : ∀ v ∈ H, 0 < inSum D y v := fun v hv => by
    have := ha_lb v hv; nlinarith only [this, hyC_le_Y, hY_lt1, hqpos]
  -- (13b) For every u ∉ H, ∑_{v ∈ O_u ∩ H} y v / inSum y v ≤ q - 1.
  have h13 : ∀ u : V, ∑ v ∈ D.out u ∩ H, y v / inSum D y v ≤ (q : ℝ) - 1 := by
    intro u
    by_cases hne : (D.out u ∩ H).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [Finset.sum_empty]; linarith only [hqm1_pos]
    obtain ⟨v0, hv0, hv0_min⟩ := Finset.exists_min_image (D.out u ∩ H) (fun w => inSum D y w) hne
    have hv0H : v0 ∈ H := (Finset.mem_inter.mp hv0).2
    have hv0o : v0 ∈ D.out u := (Finset.mem_inter.mp hv0).1
    have hav0_pos : 0 < inSum D y v0 := ha_pos v0 hv0H
    have d1 : Disjoint Cset (D.out u ∩ H) := by
      rw [Finset.disjoint_left]; intro w hwC hwH; exact hH_disj_C w (Finset.mem_inter.mp hwH).2 hwC
    have d2 : Disjoint Cset (D.inn v0) := by
      rw [Finset.disjoint_left]; intro w hwC hwI; exact hno_C_to_H w hwC v0 hv0H (mem_inn.mp hwI)
    have d3 : Disjoint (D.out u ∩ H) (D.inn v0) := by
      rw [Finset.disjoint_left]; intro w hwH hwI
      exact hNS 2 (by omega) (by omega) u v0 hv0o
        (DirWalk.cons (Finset.mem_inter.mp hwH).1 (DirWalk.cons (mem_inn.mp hwI) (DirWalk.nil v0)))
    have hsum_disj : (∑ c ∈ Cset, y c) + (∑ w ∈ D.out u ∩ H, y w) + inSum D y v0 ≤ Y := by
      have h1 : ∑ c ∈ Cset ∪ (D.out u ∩ H) ∪ D.inn v0, y c ≤ Y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hy _
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨d2, d3⟩), Finset.sum_union d1] at h1
      exact h1
    have hnum_le : ∑ w ∈ D.out u ∩ H, y w ≤ ((q : ℝ) - 1) * inSum D y v0 := by
      linarith only [hsum_disj, hY_lt1, ha_lb v0 hv0H]
    calc ∑ w ∈ D.out u ∩ H, y w / inSum D y w
        ≤ ∑ w ∈ D.out u ∩ H, y w / inSum D y v0 :=
          Finset.sum_le_sum fun w hw => div_le_div_of_nonneg_left (hy w) hav0_pos (hv0_min w hw)
      _ = (∑ w ∈ D.out u ∩ H, y w) / inSum D y v0 := (Finset.sum_div _ _ _).symm
      _ ≤ (q : ℝ) - 1 := (div_le_iff₀ hav0_pos).mpr hnum_le
  -- Redistribution!
  have hredist : ∑ v ∈ H, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v ≤
      ∑ u ∈ Finset.univ \ (H ∪ Cset), ((m : ℝ) - (q : ℝ) * (degC u : ℝ)) * y u := by
    have hsplit_H : ∑ v ∈ H, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v =
        ∑ u ∈ Finset.univ \ (H ∪ Cset), y u *
          ∑ v ∈ D.out u ∩ H, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v := by
      have hlhs : ∑ v ∈ H, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v =
          ∑ v ∈ H, ∑ u ∈ D.inn v,
            y u * (((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hpos := ha_pos v hv
        rw [← Finset.sum_mul]
        change _ = inSum D y v * _
        field_simp [hpos.ne']
      rw [hlhs]
      have h1 : ∀ v ∈ H, ∑ u ∈ D.inn v,
            y u * (((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v) =
          ∑ u : V, if v ∈ D.out u then
            y u * (((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v) else 0 := by
        intro v _; rw [← Finset.sum_filter]; congr 1
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ u : V, ∑ v ∈ H, (if v ∈ D.out u then
            y u * (((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v) else 0) =
          ∑ u ∈ Finset.univ \ (H ∪ Cset), ∑ v ∈ H, (if v ∈ D.out u then
            y u * (((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v) else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        have huHC : u ∈ H ∪ Cset := by
          by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨mem_univ u, hnot⟩)
        refine Finset.sum_eq_zero fun v hv => ?_
        rcases Finset.mem_union.mp huHC with huH | huC
        · by_cases hvo : v ∈ D.out u
          · have h12u := h12 u v hv hvo
            have hgu : (m : ℝ) < (q : ℝ) * (degC u : ℝ) := by exact_mod_cast (Finset.mem_filter.mp huH).2
            have hgv : (m : ℝ) < (q : ℝ) * (degC v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hv).2
            nlinarith only [h12u, hgu, hgv, hqm1_pos]
          · simp [hvo]
        · simp [hno_C_to_H u huC v hv]
      rw [h2]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      congr 1; ext v; simp [and_comm]
    rw [hsplit_H]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu_notH : u ∉ H := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
    have hdu_le : (q : ℝ) * (degC u : ℝ) ≤ (m : ℝ) := by
      have : q * degC u ≤ m := not_lt.mp fun h => hu_notH (Finset.mem_filter.mpr ⟨mem_univ u, h⟩)
      exact_mod_cast this
    have hterm : ∑ v ∈ D.out u ∩ H, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v ≤
        (m : ℝ) - (q : ℝ) * (degC u : ℝ) := by
      calc ∑ v ∈ D.out u ∩ H, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v / inSum D y v
          ≤ ∑ v ∈ D.out u ∩ H, (((m : ℝ) - (q : ℝ) * (degC u : ℝ)) / ((q : ℝ) - 1)) * (y v / inSum D y v) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvH := (Finset.mem_inter.mp hv).2
            have hvo := (Finset.mem_inter.mp hv).1
            have h12uv := h12 u v hvH hvo
            have hbd : (q : ℝ) * (degC v : ℝ) - (m : ℝ) ≤
                ((m : ℝ) - (q : ℝ) * (degC u : ℝ)) / ((q : ℝ) - 1) :=
              (le_div_iff₀ hqm1_pos).mpr (by linarith only [h12uv])
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hbd (div_nonneg (hy v) (ha_pos v hvH).le)
        _ = (((m : ℝ) - (q : ℝ) * (degC u : ℝ)) / ((q : ℝ) - 1)) *
            ∑ v ∈ D.out u ∩ H, y v / inSum D y v := (Finset.mul_sum _ _ _).symm
        _ ≤ (((m : ℝ) - (q : ℝ) * (degC u : ℝ)) / ((q : ℝ) - 1)) * ((q : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (h13 u) (div_nonneg (sub_nonneg.mpr hdu_le) hqm1_pos.le)
        _ = (m : ℝ) - (q : ℝ) * (degC u : ℝ) := div_mul_cancel₀ _ hqm1_pos.ne'
    have := mul_le_mul_of_nonneg_left hterm (hy u)
    linarith only [this]
  -- Combine with (11): q * ∑ degC v * y v + y(C) ≤ m * Y < m, contradiction!
  have hC_slack : ∑ c ∈ Cset, y c ≤ ∑ c ∈ Cset, ((m : ℝ) - (q : ℝ) * (degC c : ℝ)) * y c := by
    refine Finset.sum_le_sum fun c hc => ?_
    rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩
    rw [hC_deg1 r, Nat.cast_one, mul_one]
    have hmq : (1 : ℝ) ≤ (m : ℝ) - (q : ℝ) := by
      have : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_gt_q
      linarith only [this]
    simpa using mul_le_mul_of_nonneg_right hmq (hy (C r))
  have hdisj_HC : Disjoint H Cset := Finset.disjoint_left.mpr fun v hv hvC => hH_disj_C v hv hvC
  have hpart_sum : (∑ v : V, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v) =
      (∑ v ∈ H, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v) -
      (∑ u ∈ Finset.univ \ (H ∪ Cset), ((m : ℝ) - (q : ℝ) * (degC u : ℝ)) * y u) -
      (∑ c ∈ Cset, ((m : ℝ) - (q : ℝ) * (degC c : ℝ)) * y c) := by
    have huniv : H ∪ (Finset.univ \ (H ∪ Cset)) ∪ Cset = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have d1 : Disjoint H (Finset.univ \ (H ∪ Cset)) :=
      Finset.disjoint_left.mpr fun v hv hs => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hv)
    have d2 : Disjoint (H ∪ (Finset.univ \ (H ∪ Cset))) Cset :=
      Finset.disjoint_union_left.mpr ⟨hdisj_HC,
        Finset.disjoint_left.mpr fun v hs hc => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_right _ hc)⟩
    have := Finset.sum_union d2 (f := fun v => ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v)
    rw [huniv, Finset.sum_union d1] at this
    rw [this]
    have hneg : ∀ S : Finset V, ∑ u ∈ S, ((q : ℝ) * (degC u : ℝ) - (m : ℝ)) * y u =
        -∑ u ∈ S, ((m : ℝ) - (q : ℝ) * (degC u : ℝ)) * y u := fun S => by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hneg (Finset.univ \ (H ∪ Cset)), hneg Cset]
    ring
  have hsum_diff : (∑ v : V, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v) =
      (q : ℝ) * (∑ v : V, (degC v : ℝ) * y v) - (m : ℝ) * Y := by
    have hpt : ∀ v : V, ((q : ℝ) * (degC v : ℝ) - (m : ℝ)) * y v =
        (q : ℝ) * ((degC v : ℝ) * y v) - (m : ℝ) * y v := fun v => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hmY_lt : (m : ℝ) * Y < (m : ℝ) := by
    simpa using mul_lt_mul_of_pos_left hY_lt1 hmR_pos
  linarith only [h11, hredist, hC_slack, hpart_sum, hsum_diff, hmY_lt]

/-- Turn 14 Theorem 1 for general `q ≥ 4`. -/
theorem threshold_walk_ge4 {q : ℕ} (hq : 4 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    (hQF : D.QFree q) (hNS : D.NoShortShortcut q) (hND : D.NoTwoStepDiamond) :
    SatisfiesThreshold q D :=
  threshold_of_linear_lemma (q := q) (by omega)
    (fun M => M.QFree q ∧ M.NoShortShortcut q ∧ M.NoTwoStepDiamond)
    (fun M T ⟨h1, h2, h3⟩ =>
      ⟨M.induce_qFree h1 T, M.induce_noShortShortcut h2 T, M.induce_noTwoStepDiamond h3 T⟩)
    (fun M ⟨h1, h2, h3⟩ _ _ hx hy hstat hfeas =>
      threshold_linear_walk_ge4 hq M h1 h2 h3 hx hy hstat hfeas)
    D ⟨hQF, hNS, hND⟩

end CutoffGeFour

/-! ### 3. Normalized tight commutator substitution law (Turn 14 Theorem 3, eq. (18)) -/

section Commutator

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : I → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- Lexicographic substitution `G[H_i]` on `Σ i, W i`. -/
def OrientedDigraph.subst (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i)) :
    OrientedDigraph (Σ i, W i) where
  out p :=
    ((H p.1).out p.2).map ⟨Sigma.mk p.1, sigma_mk_injective⟩ ∪
    (G.out p.1).sigma (fun j => (Finset.univ : Finset (W j)))
  loopless := by
    intro ⟨i, u⟩ h
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨v, hv, hEq⟩
      cases hEq; exact (H i).loopless u hv
    · rcases Finset.mem_sigma.mp h2 with ⟨hi, _⟩
      exact G.loopless i hi
  oriented := by
    intro ⟨i, u⟩ ⟨j, v⟩ h h'
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨w, hw, hEq⟩
      cases hEq
      rcases Finset.mem_union.mp h' with h1' | h2'
      · rcases Finset.mem_map.mp h1' with ⟨w', hw', hEq'⟩
        cases hEq'; exact (H i).oriented _ _ hw hw'
      · rcases Finset.mem_sigma.mp h2' with ⟨hi, _⟩
        exact G.loopless i hi
    · rcases Finset.mem_sigma.mp h2 with ⟨hij, _⟩
      rcases Finset.mem_union.mp h' with h1' | h2'
      · rcases Finset.mem_map.mp h1' with ⟨w', _, hEq'⟩
        cases hEq'; exact G.loopless j hij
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
    · cases hEq; exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr hij
  · rintro (⟨rfl, hv⟩ | hij)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨hij, Finset.mem_univ v⟩

/-- Closed operator matrix `B = I + q A` over `ℝ`. -/
def Bmat {U : Type*} [Fintype U] [DecidableEq U] (q : ℕ) (D : OrientedDigraph U) : Matrix U U ℝ :=
  fun i j => (if i = j then 1 else 0) + (q : ℝ) * (if j ∈ D.out i then 1 else 0)

/-- `det(B) ≠ 0` over `ℝ` for `q ≥ 2`. -/
lemma isUnit_det_Bmat {U : Type*} [Fintype U] [DecidableEq U] {q : ℕ} (hq : 2 ≤ q)
    (D : OrientedDigraph U) : IsUnit (Bmat q D).det := by
  let BZ : Matrix U U ℤ := fun i j => (if i = j then 1 else 0) + (q : ℤ) * (if j ∈ D.out i then 1 else 0)
  have hmapZ : BZ.map (Int.castRingHom (ZMod q)) = (1 : Matrix U U (ZMod q)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    change (Int.castRingHom (ZMod q)) ((if i = j then (1 : ℤ) else 0) +
      (q : ℤ) * (if j ∈ D.out i then 1 else 0)) = if i = j then 1 else 0
    simp only [map_add, map_mul, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero]
    by_cases h : i = j <;> simp [h]
  have hdet_mod : BZ.det ≡ 1 [ZMOD (q : ℤ)] := by
    have h1 := (Int.castRingHom (ZMod q)).map_det BZ
    rw [RingHom.mapMatrix_apply, hmapZ, Matrix.det_one] at h1
    exact (ZMod.intCast_eq_intCast_iff BZ.det 1 q).mp (by simpa using h1)
  have hdet_neZ : BZ.det ≠ 0 := by
    intro h0; rw [h0] at hdet_mod
    have : (q : ℤ) ∣ 1 := by simpa using hdet_mod.dvd
    have : q ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos this
    omega
  have hmapR : BZ.map (Int.castRingHom ℝ) = Bmat q D := by
    ext i j
    change (((if i = j then (1 : ℤ) else 0) + (q : ℤ) * (if j ∈ D.out i then 1 else 0) : ℤ) : ℝ) =
      (if i = j then 1 else 0) + (q : ℝ) * (if j ∈ D.out i then 1 else 0)
    by_cases h1 : i = j <;> by_cases h2 : j ∈ D.out i <;> simp [h1, h2]
  have h1 := (Int.castRingHom ℝ).map_det BZ
  rw [RingHom.mapMatrix_apply, hmapR] at h1
  have hne : (Bmat q D).det ≠ 0 := by
    rw [← h1]
    intro h0
    have h0' : (BZ.det : ℝ) = 0 := by simpa only [Int.coe_castRingHom] using h0
    exact hdet_neZ (Int.cast_eq_zero.mp h0')
  exact hne.isUnit

/-- Weighted commutator `C = (B diag(p) Bᵀ - Bᵀ diag(p) B) B⁻¹`. -/
noncomputable def commC {U : Type*} [Fintype U] [DecidableEq U]
    (q : ℕ) (D : OrientedDigraph U) (p : U → ℝ) : Matrix U U ℝ :=
  (Bmat q D * Matrix.diagonal p * (Bmat q D)ᵀ - (Bmat q D)ᵀ * Matrix.diagonal p * Bmat q D) *
  (Bmat q D)⁻¹

/-- Normalized commutator `D_{ij} = C_{ij} / p_j`. -/
noncomputable def commD {U : Type*} [Fintype U] [DecidableEq U]
    (q : ℕ) (D : OrientedDigraph U) (p : U → ℝ) : Matrix U U ℝ :=
  fun i j => commC q D p i j / p j

/-- Exact product formula `B'_{ia, jb} = δ_{ij} B^i_{ab} + q * 1_{j ∈ G.out i}`. -/
lemma Bmat_subst (q : ℕ) (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i))
    (i j : I) (a : W i) (b : W j) :
    Bmat q (G.subst H) ⟨i, a⟩ ⟨j, b⟩ =
      (if h : i = j then Bmat q (H j) (h ▸ a) b else 0) +
      (q : ℝ) * (if j ∈ G.out i then 1 else 0) := by
  unfold Bmat
  simp_rw [mem_subst_out]
  by_cases hij : i = j
  · subst hij
    simp [G.loopless i]
  · have hne : (⟨i, a⟩ : Σ k, W k) ≠ ⟨j, b⟩ := fun h => hij (congrArg Sigma.fst h)
    simp [hij, hne]

private def commM {U : Type*} [Fintype U] [DecidableEq U] (q : ℕ) (D : OrientedDigraph U)
    (w : U → ℝ) : Matrix U U ℝ :=
  Bmat q D * Matrix.diagonal w * (Bmat q D)ᵀ - (Bmat q D)ᵀ * Matrix.diagonal w * Bmat q D

private lemma commM_entry {U : Type*} [Fintype U] [DecidableEq U] (q : ℕ)
    (D : OrientedDigraph U) (w : U → ℝ) (x y : U) :
    commM q D w x y = ∑ z : U, w z * (Bmat q D x z * Bmat q D y z - Bmat q D z x * Bmat q D z y) := by
  change (Bmat q D * Matrix.diagonal w * (Bmat q D)ᵀ) x y -
         ((Bmat q D)ᵀ * Matrix.diagonal w * Bmat q D) x y = _
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

private lemma commC_mul_Bmat {U : Type*} [Fintype U] [DecidableEq U] {q : ℕ} (hq : 2 ≤ q)
    (D : OrientedDigraph U) (w : U → ℝ) :
    commC q D w * Bmat q D = commM q D w := by
  unfold commC commM
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_Bmat hq D), Matrix.mul_one]

private lemma commC_mulVec_one {U : Type*} [Fintype U] [DecidableEq U] {q : ℕ} (hq : 2 ≤ q)
    (D : OrientedDigraph U) (w : U → ℝ)
    (h1 : (Bmat q D).mulVec w = (fun _ => 1)) (h2 : (Bmat q D)ᵀ.mulVec w = (fun _ => 1)) :
    (commC q D w).mulVec (fun _ => 1) = fun _ => 0 := by
  have heq := congrArg (fun N => N.mulVec w) (commC_mul_Bmat hq D w)
  rw [← Matrix.mulVec_mulVec, h1] at heq
  rw [heq]
  unfold commM
  have hd : (Matrix.diagonal w).mulVec (fun _ => 1) = w := by ext k; simp [Matrix.mulVec_diagonal]
  have hA : (Bmat q D * Matrix.diagonal w * (Bmat q D)ᵀ).mulVec w = fun _ => 1 := by
    rw [← Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, hd, h1]
  have hB : ((Bmat q D)ᵀ * Matrix.diagonal w * Bmat q D).mulVec w = fun _ => 1 := by
    rw [← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hd, h2]
  rw [Matrix.sub_mulVec, hA, hB, sub_self]; rfl

/-- Turn 14 Theorem 3 (eq. (18)): exact substitution additivity of the normalized commutator!
`D'_{ia, jb} = D_{ij} + (if i = j then D^i_{ab} else 0)`. -/
theorem commutator_subst_exact {q : ℕ} (hq : 2 ≤ q)
    (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i))
    {p : I → ℝ} {pH : ∀ i, W i → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hpH_pos : ∀ i a, 0 < pH i a)
    (_hBp : (Bmat q G).mulVec p = fun _ => 1)
    (_hBtp : (Bmat q G)ᵀ.mulVec p = fun _ => 1)
    (hBH : ∀ i, (Bmat q (H i)).mulVec (pH i) = fun _ => 1)
    (hBtH : ∀ i, (Bmat q (H i))ᵀ.mulVec (pH i) = fun _ => 1)
    (hsumH : ∀ i, ∑ a : W i, pH i a = 1)
    (i j : I) (a : W i) (b : W j) :
    let p' : (Σ k, W k) → ℝ := fun x => p x.1 * pH x.1 x.2
    commD q (G.subst H) p' ⟨i, a⟩ ⟨j, b⟩ =
      commD q G p i j + (if h : i = j then commD q (H j) (pH j) (h ▸ a) b else 0) := by
  intro p'
  let Ccand : Matrix (Σ k, W k) (Σ k, W k) ℝ := fun x y =>
    (commD q G p x.1 y.1 + (if h : x.1 = y.1 then commD q (H y.1) (pH y.1) (h ▸ x.2) y.2 else 0)) * p' y
  have hkey : Ccand * Bmat q (G.subst H) = commM q (G.subst H) p' := by
    ext ⟨i₁, a₁⟩ ⟨k₁, c₁⟩
    have hlhs : (Ccand * Bmat q (G.subst H)) ⟨i₁, a₁⟩ ⟨k₁, c₁⟩ =
        commM q G p i₁ k₁ + (if h : i₁ = k₁ then p k₁ * commM q (H k₁) (pH k₁) (h ▸ a₁) c₁ else 0) := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      have hterm : ∀ j : I,
          ∑ b : W j, Ccand ⟨i₁, a₁⟩ ⟨j, b⟩ * Bmat q (G.subst H) ⟨j, b⟩ ⟨k₁, c₁⟩ =
          (commC q G p i₁ j * Bmat q G j k₁) +
          (if h : i₁ = j ∧ j = k₁ then p j * commM q (H j) (pH j) (h.1 ▸ a₁) (h.2 ▸ c₁) else 0) := by
        intro j
        have hCp : ∀ b : W j, commD q G p i₁ j * p' ⟨j, b⟩ = commC q G p i₁ j * pH j b := fun b => by
          unfold commD; dsimp only [p']; field_simp [(hp_pos j).ne']
        have hCHp : ∀ (h : i₁ = j) (b : W j),
            commD q (H j) (pH j) (h ▸ a₁) b * p' ⟨j, b⟩ = p j * commC q (H j) (pH j) (h ▸ a₁) b := fun h b => by
          unfold commD; dsimp only [p']; field_simp [(hpH_pos j b).ne']
        simp_rw [Ccand, Bmat_subst]
        by_cases hij : i₁ = j
        · subst hij
          by_cases hjk : i₁ = k₁
          · subst hjk
            have hno : i₁ ∉ G.out i₁ := G.loopless i₁
            simp only [↓reduceDIte, ↓reduceIte, hno, mul_zero, add_zero, and_self]
            have hpt : ∀ b : W i₁,
                (commD q G p i₁ i₁ + commD q (H i₁) (pH i₁) a₁ b) * p' ⟨i₁, b⟩ * Bmat q (H i₁) b c₁ =
                commC q G p i₁ i₁ * (pH i₁ b * Bmat q (H i₁) b c₁) +
                p i₁ * (commC q (H i₁) (pH i₁) a₁ b * Bmat q (H i₁) b c₁) := fun b => by
              rw [add_mul, hCp b, hCHp rfl b, add_mul]; ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hb1 : ∑ b : W i₁, pH i₁ b * Bmat q (H i₁) b c₁ = 1 := by
              simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun (hBtH i₁) c₁
            have hcb : ∑ b : W i₁, commC q (H i₁) (pH i₁) a₁ b * Bmat q (H i₁) b c₁ =
                commM q (H i₁) (pH i₁) a₁ c₁ := by
              simpa [Matrix.mul_apply] using congrFun (congrFun (commC_mul_Bmat hq (H i₁) (pH i₁)) a₁) c₁
            rw [hb1, hcb, show Bmat q G i₁ i₁ = 1 by simp [Bmat, hno], mul_one]
          · simp only [↓reduceDIte, hjk, and_false, add_zero, zero_add]
            have hpt : ∀ b : W i₁,
                (commD q G p i₁ i₁ + commD q (H i₁) (pH i₁) a₁ b) * p' ⟨i₁, b⟩ *
                  ((q : ℝ) * (if k₁ ∈ G.out i₁ then 1 else 0)) =
                commC q G p i₁ i₁ * Bmat q G i₁ k₁ * pH i₁ b +
                p i₁ * ((q : ℝ) * (if k₁ ∈ G.out i₁ then 1 else 0)) *
                  commC q (H i₁) (pH i₁) a₁ b := fun b => by
              rw [add_mul, hCp b, hCHp rfl b, add_mul,
                  show Bmat q G i₁ k₁ = (q : ℝ) * (if k₁ ∈ G.out i₁ then 1 else 0) by simp [Bmat, hjk]]
              ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hc0 : ∑ b : W i₁, commC q (H i₁) (pH i₁) a₁ b = 0 := by
              simpa [Matrix.mulVec, dotProduct] using congrFun (commC_mulVec_one hq (H i₁) (pH i₁) (hBH i₁) (hBtH i₁)) a₁
            rw [hsumH i₁, hc0, mul_one, mul_zero, add_zero]
        · by_cases hjk : j = k₁
          · subst hjk
            have hno : j ∉ G.out j := G.loopless j
            simp only [hij, ↓reduceDIte, ↓reduceIte, hno, mul_zero, add_zero, false_and]
            calc ∑ b : W j, commD q G p i₁ j * p' ⟨j, b⟩ * Bmat q (H j) b c₁
                = ∑ b : W j, commC q G p i₁ j * (pH j b * Bmat q (H j) b c₁) :=
                  Finset.sum_congr rfl fun b _ => by rw [hCp b]; ring
              _ = commC q G p i₁ j * ∑ b : W j, pH j b * Bmat q (H j) b c₁ := (Finset.mul_sum _ _ _).symm
              _ = commC q G p i₁ j * Bmat q G j j := by
                have hb1 : ∑ b : W j, pH j b * Bmat q (H j) b c₁ = 1 := by
                  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun (hBtH j) c₁
                rw [hb1, show Bmat q G j j = 1 by simp [Bmat, hno]]
          · simp only [hij, hjk, ↓reduceDIte, add_zero, false_and, zero_add]
            have hpt : ∀ b : W j,
                commD q G p i₁ j * p' ⟨j, b⟩ * ((q : ℝ) * (if k₁ ∈ G.out j then 1 else 0)) =
                commC q G p i₁ j * Bmat q G j k₁ * pH j b := fun b => by
              rw [hCp b, show Bmat q G j k₁ = (q : ℝ) * (if k₁ ∈ G.out j then 1 else 0) by simp [Bmat, hjk]]
              ring
            have hsum_j : ∑ b : W j, commC q G p i₁ j * Bmat q G j k₁ * pH j b =
                commC q G p i₁ j * Bmat q G j k₁ := by
              rw [← Finset.mul_sum, hsumH j, mul_one]
            calc ∑ b : W j, commD q G p i₁ j * p' ⟨j, b⟩ * ((q : ℝ) * (if k₁ ∈ G.out j then 1 else 0))
                = ∑ b : W j, commC q G p i₁ j * Bmat q G j k₁ * pH j b :=
                  Finset.sum_congr rfl fun b _ => hpt b
              _ = commC q G p i₁ j * Bmat q G j k₁ := hsum_j
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : ∑ j : I, commC q G p i₁ j * Bmat q G j k₁ = commM q G p i₁ k₁ := by
        have h := congrFun (congrFun (commC_mul_Bmat hq G p) i₁) k₁
        rwa [Matrix.mul_apply] at h
      rw [hs1]; congr 1
      by_cases hik : i₁ = k₁
      · subst hik
        have : ∀ j : I, (if h : i₁ = j ∧ j = i₁ then p j * commM q (H j) (pH j) (h.1 ▸ a₁) (h.2 ▸ c₁) else 0) =
            if j = i₁ then p i₁ * commM q (H i₁) (pH i₁) a₁ c₁ else 0 := fun j => by
          by_cases hji : j = i₁
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        simp_rw [this]; simp
      · have : ∀ j : I, (if h : i₁ = j ∧ j = k₁ then p j * commM q (H j) (pH j) (h.1 ▸ a₁) (h.2 ▸ c₁) else 0) = 0 :=
          fun j => by simp [show ¬ (i₁ = j ∧ j = k₁) from fun ⟨h1, h2⟩ => hik (h1.trans h2)]
        simp_rw [this]; simp [hik]
    have hrhs : commM q (G.subst H) p' ⟨i₁, a₁⟩ ⟨k₁, c₁⟩ =
        commM q G p i₁ k₁ + (if h : i₁ = k₁ then p k₁ * commM q (H k₁) (pH k₁) (h ▸ a₁) c₁ else 0) := by
      rw [commM_entry q (G.subst H) p', commM_entry q G p, Fintype.sum_sigma]
      have hrow_sum : ∀ (i : I) (a : W i), ∑ b : W i, pH i b * Bmat q (H i) a b = 1 := fun i a => by
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun (hBH i) a
      have hcol_sum : ∀ (i : I) (a : W i), ∑ b : W i, pH i b * Bmat q (H i) b a = 1 := fun i a => by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun (hBtH i) a
      have hterm : ∀ j : I,
          ∑ b : W j, p' ⟨j, b⟩ * (Bmat q (G.subst H) ⟨i₁, a₁⟩ ⟨j, b⟩ * Bmat q (G.subst H) ⟨k₁, c₁⟩ ⟨j, b⟩ -
                                  Bmat q (G.subst H) ⟨j, b⟩ ⟨i₁, a₁⟩ * Bmat q (G.subst H) ⟨j, b⟩ ⟨k₁, c₁⟩) =
          p j * (Bmat q G i₁ j * Bmat q G k₁ j - Bmat q G j i₁ * Bmat q G j k₁) +
          (if h : i₁ = j ∧ j = k₁ then p j * commM q (H j) (pH j) (h.1 ▸ a₁) (h.2 ▸ c₁) else 0) := by
        intro j
        simp_rw [Bmat_subst]
        by_cases hij : i₁ = j
        · subst hij
          by_cases hjk : i₁ = k₁
          · subst hjk
            have hno : i₁ ∉ G.out i₁ := G.loopless i₁
            simp only [↓reduceDIte, ↓reduceIte, hno, mul_zero, add_zero, zero_add, and_self, sub_self]
            rw [commM_entry q (H i₁) (pH i₁)]
            simp only [p', Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
          · have hno : i₁ ∉ G.out i₁ := G.loopless i₁
            have hB1 : Bmat q G i₁ i₁ = 1 := by simp [Bmat, hno]
            have hB2 : Bmat q G k₁ i₁ = (q : ℝ) * (if i₁ ∈ G.out k₁ then 1 else 0) := by simp [Bmat, Ne.symm hjk]
            have hB3 : Bmat q G i₁ k₁ = (q : ℝ) * (if k₁ ∈ G.out i₁ then 1 else 0) := by simp [Bmat, hjk]
            simp only [↓reduceDIte, ↓reduceIte, hno, Ne.symm hjk, hjk, mul_zero, add_zero, zero_add,
              and_false, p']
            have hpt : ∀ b : W i₁,
                p i₁ * pH i₁ b * (Bmat q (H i₁) a₁ b * ((q : ℝ) * (if i₁ ∈ G.out k₁ then 1 else 0)) -
                                  Bmat q (H i₁) b a₁ * ((q : ℝ) * (if k₁ ∈ G.out i₁ then 1 else 0))) =
                p i₁ * (((q : ℝ) * (if i₁ ∈ G.out k₁ then 1 else 0)) * (pH i₁ b * Bmat q (H i₁) a₁ b) -
                        ((q : ℝ) * (if k₁ ∈ G.out i₁ then 1 else 0)) * (pH i₁ b * Bmat q (H i₁) b a₁)) :=
              fun b => by ring
            simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hrow_sum i₁ a₁, hcol_sum i₁ a₁, mul_one, hB1, hB2, hB3]; ring
        · by_cases hjk : j = k₁
          · subst hjk
            have hno : j ∉ G.out j := G.loopless j
            have hB1 : Bmat q G j j = 1 := by simp [Bmat, hno]
            have hB2 : Bmat q G i₁ j = (q : ℝ) * (if j ∈ G.out i₁ then 1 else 0) := by simp [Bmat, hij]
            have hB3 : Bmat q G j i₁ = (q : ℝ) * (if i₁ ∈ G.out j then 1 else 0) := by simp [Bmat, Ne.symm hij]
            simp only [hij, ↓reduceDIte, ↓reduceIte, hno, Ne.symm hij, mul_zero, add_zero, zero_add,
              false_and, p']
            have hpt : ∀ b : W j,
                p j * pH j b * (((q : ℝ) * (if j ∈ G.out i₁ then 1 else 0)) * Bmat q (H j) c₁ b -
                                ((q : ℝ) * (if i₁ ∈ G.out j then 1 else 0)) * Bmat q (H j) b c₁) =
                p j * (((q : ℝ) * (if j ∈ G.out i₁ then 1 else 0)) * (pH j b * Bmat q (H j) c₁ b) -
                       ((q : ℝ) * (if i₁ ∈ G.out j then 1 else 0)) * (pH j b * Bmat q (H j) b c₁)) :=
              fun b => by ring
            simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hrow_sum j c₁, hcol_sum j c₁, mul_one, hB1, hB2, hB3]; ring
          · have hB1 : Bmat q G i₁ j = (q : ℝ) * (if j ∈ G.out i₁ then 1 else 0) := by simp [Bmat, hij]
            have hB2 : Bmat q G k₁ j = (q : ℝ) * (if j ∈ G.out k₁ then 1 else 0) := by simp [Bmat, Ne.symm hjk]
            have hB3 : Bmat q G j i₁ = (q : ℝ) * (if i₁ ∈ G.out j then 1 else 0) := by simp [Bmat, Ne.symm hij]
            have hB4 : Bmat q G j k₁ = (q : ℝ) * (if k₁ ∈ G.out j then 1 else 0) := by simp [Bmat, hjk]
            simp only [hij, Ne.symm hij, hjk, Ne.symm hjk, ↓reduceDIte, zero_add,
              false_and, add_zero, p']
            calc ∑ b : W j, p j * pH j b *
                    ((q : ℝ) * (if j ∈ G.out i₁ then 1 else 0) * ((q : ℝ) * (if j ∈ G.out k₁ then 1 else 0)) -
                     (q : ℝ) * (if i₁ ∈ G.out j then 1 else 0) * ((q : ℝ) * (if k₁ ∈ G.out j then 1 else 0)))
                = p j * (Bmat q G i₁ j * Bmat q G k₁ j - Bmat q G j i₁ * Bmat q G j k₁) *
                  ∑ b : W j, pH j b := by
                    rw [hB1, hB2, hB3, hB4, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun b _ => by ring
              _ = p j * (Bmat q G i₁ j * Bmat q G k₁ j - Bmat q G j i₁ * Bmat q G j k₁) := by
                  rw [hsumH j, mul_one]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      by_cases hik : i₁ = k₁
      · subst hik
        have : ∀ j : I, (if h : i₁ = j ∧ j = i₁ then p j * commM q (H j) (pH j) (h.1 ▸ a₁) (h.2 ▸ c₁) else 0) =
            if j = i₁ then p i₁ * commM q (H i₁) (pH i₁) a₁ c₁ else 0 := fun j => by
          by_cases hji : j = i₁
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        simp_rw [this]; simp
      · have : ∀ j : I, (if h : i₁ = j ∧ j = k₁ then p j * commM q (H j) (pH j) (h.1 ▸ a₁) (h.2 ▸ c₁) else 0) = 0 :=
          fun j => by simp [show ¬ (i₁ = j ∧ j = k₁) from fun ⟨h1, h2⟩ => hik (h1.trans h2)]
        simp_rw [this]; simp [hik]
    exact hlhs.trans hrhs.symm
  have hC_eq : commC q (G.subst H) p' = Ccand := by
    have h1 := congrArg (fun N => N * (Bmat q (G.subst H))⁻¹) hkey
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_Bmat hq (G.subst H)),
        Matrix.mul_one] at h1
    exact h1.symm
  have hp'_pos : 0 < p' ⟨j, b⟩ := mul_pos (hp_pos j) (hpH_pos j b)
  conv_lhs => unfold commD
  rw [hC_eq]
  change (commD q G p i j + (if h : i = j then commD q (H j) (pH j) (h ▸ a) b else 0)) *
    p' ⟨j, b⟩ / p' ⟨j, b⟩ = _
  rw [mul_div_cancel_right₀ _ hp'_pos.ne']

/-- Tight cyclic interval `C_{qd+1}^{1..d}` (including singleton `d = 0`). -/
def tightInterval (q d : ℕ) (hq : 2 ≤ q) : OrientedDigraph (Fin (q * d + 1)) where
  out i := (Finset.Icc 1 d).image fun s => ⟨(i.val + s) % (q * d + 1), Nat.mod_lt _ (by omega)⟩
  loopless := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨s, hs, hEq⟩
    have hs1 := (Finset.mem_Icc.mp hs).1; have hs2 := (Finset.mem_Icc.mp hs).2
    have hm : (i.val + s) % (q * d + 1) = i.val := congrArg Fin.val hEq
    have hlt := i.isLt
    have h2d : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq
    by_cases hw : i.val + s < q * d + 1
    · rw [Nat.mod_eq_of_lt hw] at hm; omega
    · rw [Nat.mod_eq_sub_mod (not_lt.mp hw), Nat.mod_eq_of_lt (by omega)] at hm; omega
  oriented := by
    intro i j hij hji
    rcases Finset.mem_image.mp hij with ⟨s, hs, h1⟩
    rcases Finset.mem_image.mp hji with ⟨t, ht, h2⟩
    have hs1 := (Finset.mem_Icc.mp hs).1; have hs2 := (Finset.mem_Icc.mp hs).2
    have ht1 := (Finset.mem_Icc.mp ht).1; have ht2 := (Finset.mem_Icc.mp ht).2
    have hm1 : (i.val + s) % (q * d + 1) = j.val := congrArg Fin.val h1
    have hm2 : (j.val + t) % (q * d + 1) = i.val := congrArg Fin.val h2
    have hsum : (i.val + s + t) % (q * d + 1) = i.val := by
      rw [← Nat.mod_add_mod, hm1, hm2]
    have hlt := i.isLt
    have h2d : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq
    by_cases hw : i.val + s + t < q * d + 1
    · rw [Nat.mod_eq_of_lt hw] at hsum; omega
    · rw [Nat.mod_eq_sub_mod (not_lt.mp hw), Nat.mod_eq_of_lt (by omega)] at hsum; omega

/-- Every tight cyclic interval `C_{qd+1}^{1..d}` has uniform balanced price `p = 1/(qd+1)`
and identically zero normalized commutator `commD = 0`! -/
theorem commutator_tight_interval_zero {q d : ℕ} (hq : 2 ≤ q) :
    let D := tightInterval q d hq
    let p : Fin (q * d + 1) → ℝ := fun _ => (1 : ℝ) / ((q * d + 1 : ℕ) : ℝ)
    (Bmat q D).mulVec p = (fun _ => 1) ∧
    (Bmat q D)ᵀ.mulVec p = (fun _ => 1) ∧
    (∑ i, p i) = 1 ∧
    commD q D p = 0 := by
  let N : ℕ := q * d + 1
  have hN_def : N = q * d + 1 := rfl
  let D : OrientedDigraph (Fin (q * d + 1)) := tightInterval q d hq
  let p : Fin (q * d + 1) → ℝ := fun _ => (1 : ℝ) / ((q * d + 1 : ℕ) : ℝ)
  have hNpos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have h2d : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq
  have hout_card : ∀ i : Fin N, (D.out i).card = d := fun i => by
    have hout_def : D.out i = (Finset.Icc 1 d).image fun s => ⟨(i.val + s) % N, Nat.mod_lt _ hNpos⟩ := rfl
    rw [hout_def, Finset.card_image_of_injOn]
    · simp [Nat.card_Icc]
    · intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := Finset.mem_Icc.mp hs₁; have h2 := Finset.mem_Icc.mp hs₂
      have hm : (i.val + s₁) % N = (i.val + s₂) % N := congrArg Fin.val hEq
      have := Nat.ModEq.add_left_cancel' i.val hm
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
  have hmem_iff : ∀ a b : Fin N, b ∈ D.out a ↔ (b.val + N - a.val) % N ∈ Finset.Icc 1 d := by
    intro a b
    have hout_def : D.out a = (Finset.Icc 1 d).image fun s => ⟨(a.val + s) % N, Nat.mod_lt _ hNpos⟩ := rfl
    rw [hout_def]; constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨s, hs, hEq⟩
      have hs1 := (Finset.mem_Icc.mp hs).1; have hs2 := (Finset.mem_Icc.mp hs).2
      have hmod : (a.val + s) % N = b.val := congrArg Fin.val hEq
      have heq : (b.val + N - a.val) % N = s := by
        have : (b.val + N - a.val) ≡ s [MOD N] := by
          have hmod' : a.val + s ≡ b.val [MOD N] := by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt b.isLt]
          have := Nat.ModEq.add_right (N - a.val) hmod'
          rw [show a.val + s + (N - a.val) = s + N by have := a.isLt; omega] at this
          have h2 : s ≡ b.val + (N - a.val) [MOD N] := by
            simpa [Nat.ModEq, Nat.add_mod_right] using this
          have hsum_eq : b.val + (N - a.val) = b.val + N - a.val := by have := a.isLt; omega
          exact hsum_eq ▸ h2.symm
        have hs_lt : s % N = s := Nat.mod_eq_of_lt (by omega)
        change (b.val + N - a.val) % N = s % N at this
        rwa [hs_lt] at this
      rwa [heq]
    · intro hm
      refine Finset.mem_image.mpr ⟨(b.val + N - a.val) % N, hm, Fin.ext ?_⟩
      dsimp only
      rw [Nat.add_mod_mod, show a.val + (b.val + N - a.val) = b.val + N by have := a.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  have hin_card : ∀ j : Fin N, (D.inn j).card = d := fun j => by
    have hbij : (D.inn j).card = (Finset.Icc 1 d).card := by
      refine Finset.card_bij (fun i _ => (j.val + N - i.val) % N) ?_ ?_ ?_
      · intro i hi; exact (hmem_iff i j).mp (mem_inn.mp hi)
      · intro i₁ hi₁ i₂ hi₂ hEq
        have hs1 := Finset.mem_Icc.mp ((hmem_iff i₁ j).mp (mem_inn.mp hi₁))
        have hs2 := Finset.mem_Icc.mp ((hmem_iff i₂ j).mp (mem_inn.mp hi₂))
        have : i₁.val ≡ i₂.val [MOD N] := by
          have hm : (j.val + N - i₁.val) ≡ (j.val + N - i₂.val) [MOD N] := hEq
          have := Nat.ModEq.add_right (i₁.val + i₂.val) hm
          have h1 : j.val + N - i₁.val + (i₁.val + i₂.val) = j.val + N + i₂.val := by have := i₁.isLt; omega
          have h2 : j.val + N - i₂.val + (i₁.val + i₂.val) = j.val + N + i₁.val := by have := i₂.isLt; omega
          rw [h1, h2] at this
          exact (Nat.ModEq.add_left_cancel' (j.val + N) this).symm
        rw [Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at this
        exact Fin.ext this
      · intro s hs
        have hs1 := (Finset.mem_Icc.mp hs).1; have hs2 := (Finset.mem_Icc.mp hs).2
        let i : Fin N := ⟨(j.val + N - s) % N, Nat.mod_lt _ hNpos⟩
        have heq : (j.val + N - i.val) % N = s := by
          dsimp only [i]
          have : (j.val + N - (j.val + N - s) % N) ≡ s [MOD N] := by
            have hlt : (j.val + N - s) % N < N := Nat.mod_lt _ hNpos
            have hm : (j.val + N - s) % N + s ≡ j.val [MOD N] := by
              rw [Nat.ModEq, Nat.mod_add_mod, show j.val + N - s + s = j.val + N by omega,
                  Nat.add_mod_right]
            have := Nat.ModEq.add_right (N - (j.val + N - s) % N) hm
            rw [show (j.val + N - s) % N + s + (N - (j.val + N - s) % N) = s + N by omega] at this
            have h2 : s ≡ j.val + (N - (j.val + N - s) % N) [MOD N] := by
              simpa [Nat.ModEq, Nat.add_mod_right] using this
            have heq_add : j.val + (N - (j.val + N - s) % N) = j.val + N - (j.val + N - s) % N := by omega
            exact heq_add ▸ h2.symm
          have hmod_s : s % N = s := Nat.mod_eq_of_lt (by omega)
          change (j.val + N - (j.val + N - s) % N) % N = s % N at this
          rw [hmod_s] at this; exact this
        exact ⟨i, mem_inn.mpr ((hmem_iff i j).mpr (heq ▸ hs)), heq⟩
    simpa [Nat.card_Icc] using hbij
  have hBp : (Bmat q D).mulVec p = fun _ => 1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Bmat]
    have hp_eq : ∀ j : Fin N, p j = 1 / (N : ℝ) := fun _ => rfl
    simp_rw [hp_eq]
    have hpt : ∀ j : Fin N, ((if i = j then (1 : ℝ) else 0) +
          (q : ℝ) * (if j ∈ D.out i then 1 else 0)) * (1 / (N : ℝ)) =
        (if i = j then (1 / (N : ℝ)) else 0) +
        (if j ∈ D.out i then (q : ℝ) * (1 / (N : ℝ)) else 0) := fun j => by
      by_cases h1 : i = j
      · subst h1; by_cases h2 : i ∈ D.out i <;> (simp [h2]; try ring)
      · by_cases h2 : j ∈ D.out i <;> simp [h1, h2]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [show ∑ j : Fin N, (if j ∈ D.out i then (q : ℝ) * (1 / (N : ℝ)) else 0) =
          (d : ℝ) * ((q : ℝ) * (1 / (N : ℝ))) by
        rw [← Finset.sum_filter, show (Finset.univ.filter fun j => j ∈ D.out i) = D.out i by ext j; simp,
            Finset.sum_const, hout_card i, nsmul_eq_mul]]
    have hi_sum : ∑ j : Fin N, (if i = j then (1 / (N : ℝ)) else 0) = 1 / (N : ℝ) := by simp
    rw [hi_sum]
    have hNR : (N : ℝ) = (q : ℝ) * (d : ℝ) + 1 := by exact_mod_cast hN_def
    field_simp [hNR_pos.ne']; linarith only [hNR]
  have hBtp : (Bmat q D)ᵀ.mulVec p = fun _ => 1 := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bmat]
    have hp_eq : ∀ i : Fin N, p i = 1 / (N : ℝ) := fun _ => rfl
    simp_rw [hp_eq]
    have hpt : ∀ i : Fin N, ((if i = j then (1 : ℝ) else 0) +
          (q : ℝ) * (if j ∈ D.out i then 1 else 0)) * (1 / (N : ℝ)) =
        (if i = j then (1 / (N : ℝ)) else 0) +
        (if j ∈ D.out i then (q : ℝ) * (1 / (N : ℝ)) else 0) := fun i => by
      by_cases h1 : i = j
      · subst h1; by_cases h2 : i ∈ D.out i <;> (simp [h2]; try ring)
      · by_cases h2 : j ∈ D.out i <;> simp [h1, h2]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [show ∑ i : Fin N, (if j ∈ D.out i then (q : ℝ) * (1 / (N : ℝ)) else 0) =
          (d : ℝ) * ((q : ℝ) * (1 / (N : ℝ))) by
        rw [← Finset.sum_filter, show (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j by ext i; simp [mem_inn],
            Finset.sum_const, hin_card j, nsmul_eq_mul]]
    have hj_sum : ∑ i : Fin N, (if i = j then (1 / (N : ℝ)) else 0) = 1 / (N : ℝ) := by simp
    rw [hj_sum]
    have hNR : (N : ℝ) = (q : ℝ) * (d : ℝ) + 1 := by exact_mod_cast hN_def
    field_simp [hNR_pos.ne']; linarith only [hNR]
  have hsum : ∑ i : Fin N, p i = 1 := by
    have : ∀ i : Fin N, p i = 1 / (N : ℝ) := fun _ => rfl
    simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNR_pos.ne']
  have hnormal : (Bmat q D) * (Bmat q D)ᵀ = (Bmat q D)ᵀ * (Bmat q D) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    let rev : Fin N → Fin N := fun k => ⟨(i.val + j.val + N - k.val) % N, Nat.mod_lt _ hNpos⟩
    have hrev_inv : ∀ k : Fin N, rev (rev k) = k := fun k => by
      apply Fin.ext; dsimp only [rev]
      have h1 : (i.val + j.val + N - (i.val + j.val + N - k.val) % N) ≡ k.val [MOD N] := by
        have hlt : (i.val + j.val + N - k.val) % N < N := Nat.mod_lt _ hNpos
        have hm : (i.val + j.val + N - k.val) % N + k.val ≡ i.val + j.val [MOD N] := by
          rw [Nat.ModEq, Nat.mod_add_mod, show i.val + j.val + N - k.val + k.val = i.val + j.val + N by have := k.isLt; omega,
              Nat.add_mod_right]
        have := Nat.ModEq.add_right (N - (i.val + j.val + N - k.val) % N) hm
        rw [show (i.val + j.val + N - k.val) % N + k.val + (N - (i.val + j.val + N - k.val) % N) = k.val + N by omega] at this
        have h2 : k.val ≡ i.val + j.val + (N - (i.val + j.val + N - k.val) % N) [MOD N] := by
          simpa [Nat.ModEq, Nat.add_mod_right, add_assoc] using this
        have hsum_eq : i.val + j.val + (N - (i.val + j.val + N - k.val) % N) =
            i.val + j.val + N - (i.val + j.val + N - k.val) % N := by omega
        exact hsum_eq ▸ h2.symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt k.isLt] at h1; exact h1
    have hrev_B : ∀ k : Fin N, Bmat q D i k * Bmat q D j k = Bmat q D (rev k) i * Bmat q D (rev k) j := by
      intro k
      have hiff1 : i = k ↔ rev k = j := by
        constructor
        · intro hik; subst hik; apply Fin.ext; dsimp only [rev]
          rw [show i.val + j.val + N - i.val = j.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · intro h; apply_fun rev at h; rw [hrev_inv] at h
          have : rev j = i := Fin.ext (by
            dsimp only [rev]
            rw [show i.val + j.val + N - j.val = i.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
          exact (h.trans this).symm
      have hiff2 : j = k ↔ rev k = i := by
        constructor
        · intro hjk; subst hjk; apply Fin.ext; dsimp only [rev]
          rw [show i.val + j.val + N - j.val = i.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · intro h; apply_fun rev at h; rw [hrev_inv] at h
          have : rev i = j := Fin.ext (by
            dsimp only [rev]
            rw [show i.val + j.val + N - i.val = j.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
          exact (h.trans this).symm
      have hout1 : k ∈ D.out i ↔ j ∈ D.out (rev k) := by
        rw [hmem_iff, hmem_iff]
        have : (j.val + N - (rev k).val) % N = (k.val + N - i.val) % N := by
          dsimp only [rev]
          have h1 : (j.val + N - (i.val + j.val + N - k.val) % N) ≡ (k.val + N - i.val) [MOD N] := by
            have hk := k.isLt; have hi := i.isLt; have hj := j.isLt
            have hlt : (i.val + j.val + N - k.val) % N < N := Nat.mod_lt _ hNpos
            have hmod : (i.val + j.val + N - k.val) % N + k.val ≡ i.val + j.val [MOD N] := by
              rw [Nat.ModEq, Nat.mod_add_mod, show i.val + j.val + N - k.val + k.val = i.val + j.val + N by omega,
                  Nat.add_mod_right]
            have := Nat.ModEq.add_right (2 * N - i.val - (i.val + j.val + N - k.val) % N) hmod
            have hl : (i.val + j.val + N - k.val) % N + k.val +
                (2 * N - i.val - (i.val + j.val + N - k.val) % N) = (k.val + N - i.val) + N := by omega
            have hr : i.val + j.val + (2 * N - i.val - (i.val + j.val + N - k.val) % N) =
                (j.val + N - (i.val + j.val + N - k.val) % N) + N := by omega
            rw [hl, hr] at this
            simpa [Nat.ModEq, Nat.add_mod_right] using this.symm
          exact h1
        rw [this]
      have hout2 : k ∈ D.out j ↔ i ∈ D.out (rev k) := by
        rw [hmem_iff, hmem_iff]
        have : (i.val + N - (rev k).val) % N = (k.val + N - j.val) % N := by
          dsimp only [rev]
          have h1 : (i.val + N - (i.val + j.val + N - k.val) % N) ≡ (k.val + N - j.val) [MOD N] := by
            have hk := k.isLt; have hi := i.isLt; have hj := j.isLt
            have hlt : (i.val + j.val + N - k.val) % N < N := Nat.mod_lt _ hNpos
            have hmod : (i.val + j.val + N - k.val) % N + k.val ≡ i.val + j.val [MOD N] := by
              rw [Nat.ModEq, Nat.mod_add_mod, show i.val + j.val + N - k.val + k.val = i.val + j.val + N by omega,
                  Nat.add_mod_right]
            have := Nat.ModEq.add_right (2 * N - j.val - (i.val + j.val + N - k.val) % N) hmod
            have hl : (i.val + j.val + N - k.val) % N + k.val +
                (2 * N - j.val - (i.val + j.val + N - k.val) % N) = (k.val + N - j.val) + N := by omega
            have hr : i.val + j.val + (2 * N - j.val - (i.val + j.val + N - k.val) % N) =
                (i.val + N - (i.val + j.val + N - k.val) % N) + N := by omega
            rw [hl, hr] at this
            simpa [Nat.ModEq, Nat.add_mod_right] using this.symm
          exact h1
        rw [this]
      unfold Bmat; simp only [hiff1, hiff2, hout1, hout2]; ring
    calc ∑ k : Fin N, Bmat q D i k * Bmat q D j k
        = ∑ k : Fin N, Bmat q D (rev k) i * Bmat q D (rev k) j :=
          Finset.sum_congr rfl fun k _ => hrev_B k
      _ = ∑ k : Fin N, Bmat q D k i * Bmat q D k j :=
          (Equiv.ofBijective rev (Function.Involutive.bijective hrev_inv)).sum_comp (fun k => Bmat q D k i * Bmat q D k j)
  have hcomm0 : commD q D p = 0 := by
    have hdiag : Matrix.diagonal p = ((1 : ℝ) / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, mul_one]; rfl
      · simp [h]
    have hC0 : commC q D p = 0 := by
      unfold commC
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_one, hnormal, sub_self, Matrix.zero_mul]
    ext i j; simp [commD, hC0]
  exact ⟨hBp, hBtp, hsum, hcomm0⟩

/-- Corollary of Theorem 3: any substitution of zero-commutator tight balanced graphs has
zero normalized commutator. -/
theorem commutator_subst_zero {q : ℕ} (hq : 2 ≤ q)
    (G : OrientedDigraph I) (H : ∀ i, OrientedDigraph (W i))
    {p : I → ℝ} {pH : ∀ i, W i → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hpH_pos : ∀ i a, 0 < pH i a)
    (hBp : (Bmat q G).mulVec p = fun _ => 1)
    (hBtp : (Bmat q G)ᵀ.mulVec p = fun _ => 1)
    (hBH : ∀ i, (Bmat q (H i)).mulVec (pH i) = fun _ => 1)
    (hBtH : ∀ i, (Bmat q (H i))ᵀ.mulVec (pH i) = fun _ => 1)
    (hsumH : ∀ i, ∑ a : W i, pH i a = 1)
    (hDG : commD q G p = 0) (hDH : ∀ i, commD q (H i) (pH i) = 0) :
    let p' : (Σ k, W k) → ℝ := fun x => p x.1 * pH x.1 x.2
    commD q (G.subst H) p' = 0 := by
  intro p'; ext ⟨i, a⟩ ⟨j, b⟩
  rw [commutator_subst_exact hq G H hp_pos hpH_pos hBp hBtp hBH hBtH hsumH i j a b, hDG]
  by_cases h : i = j
  · subst h; simp [hDH i]
  · simp [h]

/-- Inductive tree of tight cyclic interval substitutions (including singletons `d = 0`). -/
inductive IntervalTree (q : ℕ) : Type
  | leaf (d : ℕ) : IntervalTree q
  | node (d : ℕ) (children : Fin (q * d + 1) → IntervalTree q) : IntervalTree q

/-- Vertex type of an `IntervalTree`. -/
def IntervalTree.Verts {q : ℕ} : IntervalTree q → Type
  | .leaf d => Fin (q * d + 1)
  | .node d children => Σ i : Fin (q * d + 1), (children i).Verts

instance IntervalTree.instFintype {q : ℕ} :
    ∀ t : IntervalTree q, Fintype t.Verts
  | .leaf d => Fin.fintype (q * d + 1)
  | .node _ children =>
    @Sigma.instFintype _ (fun i => (children i).Verts)
      (fun i => IntervalTree.instFintype (children i)) (Fin.fintype _)

instance IntervalTree.instDecidableEq {q : ℕ} :
    ∀ t : IntervalTree q, DecidableEq t.Verts
  | .leaf d => inferInstanceAs (DecidableEq (Fin (q * d + 1)))
  | .node _ children =>
    @instDecidableEqSigma _ (fun i => (children i).Verts) (inferInstance) (fun i => IntervalTree.instDecidableEq (children i))

/-- Realized oriented digraph of an `IntervalTree`. -/
def IntervalTree.toDigraph {q : ℕ} (hq : 2 ≤ q) :
    ∀ t : IntervalTree q, OrientedDigraph t.Verts
  | .leaf d => tightInterval q d hq
  | .node d children =>
    @OrientedDigraph.subst _ _ _ (fun i => (children i).Verts)
      (fun i => IntervalTree.instFintype (children i))
      (fun i => IntervalTree.instDecidableEq (children i))
      (tightInterval q d hq) (fun i => (children i).toDigraph hq)

/-- Realized balanced price vector of an `IntervalTree`. -/
noncomputable def IntervalTree.price {q : ℕ} :
    ∀ t : IntervalTree q, t.Verts → ℝ
  | .leaf d => fun _ => (1 : ℝ) / ((q * d + 1 : ℕ) : ℝ)
  | .node d children => fun x =>
    ((1 : ℝ) / ((q * d + 1 : ℕ) : ℝ)) * (children x.1).price x.2

/-- Every finite substitution tree of tight cyclic intervals `C_{qd+1}^{1..d}` is balanced tight
with strictly positive prices and identically zero normalized commutator `commD = 0`. -/
theorem commutator_interval_tree_zero {q : ℕ} (hq : 2 ≤ q) (t : IntervalTree q) :
    (∀ v : t.Verts, 0 < t.price v) ∧
    (Bmat q (t.toDigraph hq)).mulVec t.price = (fun _ => 1) ∧
    (Bmat q (t.toDigraph hq))ᵀ.mulVec t.price = (fun _ => 1) ∧
    (∑ v : t.Verts, t.price v) = 1 ∧
    commD q (t.toDigraph hq) t.price = 0 := by
  induction t with
  | leaf d =>
    obtain ⟨h1, h2, h3, h4⟩ := commutator_tight_interval_zero (q := q) (d := d) hq
    exact ⟨fun _ => div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos (q * d))), h1, h2, h3, h4⟩
  | node d children ih =>
    obtain ⟨hGp, hGtp, hGs, hGD⟩ := commutator_tight_interval_zero (q := q) (d := d) hq
    let pG : Fin (q * d + 1) → ℝ := fun _ => (1 : ℝ) / ((q * d + 1 : ℕ) : ℝ)
    have hpG_pos : ∀ i, 0 < pG i := fun _ => div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos (q * d)))
    have hpos : ∀ v : (IntervalTree.node d children).Verts,
        0 < (IntervalTree.node d children).price v := fun v =>
      mul_pos (hpG_pos v.1) ((ih v.1).1 v.2)
    have hsum : ∑ v : (IntervalTree.node d children).Verts,
        (IntervalTree.node d children).price v = 1 := by
      have hconv : (∑ v : (IntervalTree.node d children).Verts,
            (IntervalTree.node d children).price v) =
          ∑ v : Σ i : Fin (q * d + 1), (children i).Verts, pG v.1 * (children v.1).price v.2 :=
        by
          have hF : IntervalTree.instFintype (.node d children) =
              @Sigma.instFintype (Fin (q * d + 1)) (fun i => (children i).Verts)
                (fun i => IntervalTree.instFintype (children i)) _ := Subsingleton.elim _ _
          exact congrArg (fun inst => @Finset.sum _ ℝ _ (@Finset.univ _ inst)
            (fun v => pG v.1 * (children v.1).price v.2)) hF
      rw [hconv, Fintype.sum_sigma]
      have : ∀ i : Fin (q * d + 1),
          ∑ a : (children i).Verts, pG i * (children i).price a = pG i := fun i => by
        rw [← Finset.mul_sum, (ih i).2.2.2.1, mul_one]
      simp_rw [this]
      exact hGs
    have hBp : (Bmat q ((IntervalTree.node d children).toDigraph hq)).mulVec
        (IntervalTree.node d children).price = fun _ => 1 := by
      ext ⟨i, a⟩
      have hconv : ((Bmat q ((IntervalTree.node d children).toDigraph hq)).mulVec
            (IntervalTree.node d children).price) ⟨i, a⟩ =
          ∑ v : Σ j : Fin (q * d + 1), (children j).Verts,
            Bmat q ((tightInterval q d hq).subst fun k => (children k).toDigraph hq) ⟨i, a⟩ v *
              (pG v.1 * (children v.1).price v.2) := by
        simp only [Matrix.mulVec, dotProduct]
        have hF : IntervalTree.instFintype (.node d children) =
            @Sigma.instFintype (Fin (q * d + 1)) (fun i => (children i).Verts)
              (fun i => IntervalTree.instFintype (children i)) _ := Subsingleton.elim _ _
        have hD : IntervalTree.instDecidableEq (.node d children) =
            @instDecidableEqSigma (Fin (q * d + 1)) (fun i => (children i).Verts) _
              (fun i => IntervalTree.instDecidableEq (children i)) := Subsingleton.elim _ _
        cases hF; cases hD; rfl
      rw [hconv, Fintype.sum_sigma]
      have hterm : ∀ j : Fin (q * d + 1),
          ∑ b : (children j).Verts,
            Bmat q ((tightInterval q d hq).subst fun k => (children k).toDigraph hq) ⟨i, a⟩ ⟨j, b⟩ *
              (pG j * (children j).price b) =
          (if j = i then pG i else 0) +
          (q : ℝ) * (if j ∈ (tightInterval q d hq).out i then pG j else 0) := by
        intro j; simp_rw [Bmat_subst]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceDIte, ↓reduceIte, (tightInterval q d hq).loopless i, mul_zero, add_zero]
          have h1 : ∀ b, Bmat q ((children i).toDigraph hq) a b * (pG i * (children i).price b) =
              pG i * (Bmat q ((children i).toDigraph hq) a b * (children i).price b) := fun b => by ring
          simp_rw [h1, ← Finset.mul_sum]
          have := congrFun (ih i).2.1 a
          simp only [Matrix.mulVec, dotProduct] at this
          rw [this, mul_one]
        · simp only [hij, Ne.symm hij, ↓reduceDIte, ↓reduceIte, zero_add]
          have h1 : ∀ b, (q : ℝ) * (if j ∈ (tightInterval q d hq).out i then 1 else 0) *
                (pG j * (children j).price b) =
              ((q : ℝ) * (if j ∈ (tightInterval q d hq).out i then pG j else 0)) * (children j).price b :=
            fun b => by
              by_cases hj : j ∈ (tightInterval q d hq).out i
              · simp [hj]; ring
              · simp [hj]
          simp_rw [h1, ← Finset.mul_sum, (ih j).2.2.2.1, mul_one]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hg := congrFun hGp i
      simp only [Matrix.mulVec, dotProduct, Bmat] at hg
      have hgs : ∑ j : Fin (q * d + 1),
          ((if i = j then (1 : ℝ) else 0) + (q : ℝ) * (if j ∈ (tightInterval q d hq).out i then 1 else 0)) * pG j =
          (∑ j, if j = i then pG i else 0) +
          ∑ j, (q : ℝ) * (if j ∈ (tightInterval q d hq).out i then pG j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : i = j
        · subst h1; simp only [↓reduceIte, (tightInterval q d hq).loopless i, mul_zero, add_zero, one_mul]
        · by_cases h2 : j ∈ (tightInterval q d hq).out i <;> simp [h1, h2, Ne.symm h1]
      rw [hgs] at hg; exact hg
    have hBtp : (Bmat q ((IntervalTree.node d children).toDigraph hq))ᵀ.mulVec
        (IntervalTree.node d children).price = fun _ => 1 := by
      ext ⟨i, a⟩
      have hconv : ((Bmat q ((IntervalTree.node d children).toDigraph hq))ᵀ.mulVec
            (IntervalTree.node d children).price) ⟨i, a⟩ =
          ∑ v : Σ j : Fin (q * d + 1), (children j).Verts,
            Bmat q ((tightInterval q d hq).subst fun k => (children k).toDigraph hq) v ⟨i, a⟩ *
              (pG v.1 * (children v.1).price v.2) := by
        simp only [Matrix.mulVec, dotProduct]
        have hF : IntervalTree.instFintype (.node d children) =
            @Sigma.instFintype (Fin (q * d + 1)) (fun i => (children i).Verts)
              (fun i => IntervalTree.instFintype (children i)) _ := Subsingleton.elim _ _
        have hD : IntervalTree.instDecidableEq (.node d children) =
            @instDecidableEqSigma (Fin (q * d + 1)) (fun i => (children i).Verts) _
              (fun i => IntervalTree.instDecidableEq (children i)) := Subsingleton.elim _ _
        cases hF; cases hD; rfl
      rw [hconv, Fintype.sum_sigma]
      have hterm : ∀ j : Fin (q * d + 1),
          ∑ b : (children j).Verts,
            Bmat q ((tightInterval q d hq).subst fun k => (children k).toDigraph hq) ⟨j, b⟩ ⟨i, a⟩ *
              (pG j * (children j).price b) =
          (if j = i then pG i else 0) +
          (q : ℝ) * (if i ∈ (tightInterval q d hq).out j then pG j else 0) := by
        intro j; simp_rw [Bmat_subst]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceDIte, ↓reduceIte, (tightInterval q d hq).loopless j, mul_zero, add_zero]
          have h1 : ∀ b, Bmat q ((children j).toDigraph hq) b a * (pG j * (children j).price b) =
              pG j * (Bmat q ((children j).toDigraph hq) b a * (children j).price b) := fun b => by ring
          simp_rw [h1, ← Finset.mul_sum]
          have := congrFun (ih j).2.2.1 a
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at this
          rw [this, mul_one]
        · simp only [hji, ↓reduceDIte, ↓reduceIte, zero_add]
          have h1 : ∀ b, (q : ℝ) * (if i ∈ (tightInterval q d hq).out j then 1 else 0) *
                (pG j * (children j).price b) =
              ((q : ℝ) * (if i ∈ (tightInterval q d hq).out j then pG j else 0)) * (children j).price b :=
            fun b => by
              by_cases hj : i ∈ (tightInterval q d hq).out j
              · simp [hj]; ring
              · simp [hj]
          simp_rw [h1, ← Finset.mul_sum, (ih j).2.2.2.1, mul_one]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hg := congrFun hGtp i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bmat] at hg
      have hgs : ∑ j : Fin (q * d + 1),
          ((if j = i then (1 : ℝ) else 0) + (q : ℝ) * (if i ∈ (tightInterval q d hq).out j then 1 else 0)) * pG j =
          (∑ j, if j = i then pG i else 0) +
          ∑ j, (q : ℝ) * (if i ∈ (tightInterval q d hq).out j then pG j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : j = i
        · subst h1; simp only [↓reduceIte, (tightInterval q d hq).loopless j, mul_zero, add_zero, one_mul]
        · by_cases h2 : i ∈ (tightInterval q d hq).out j <;> simp [h1, h2]
      rw [hgs] at hg; exact hg
    have hD0 := commutator_subst_zero hq (tightInterval q d hq) (fun k => (children k).toDigraph hq)
      hpG_pos (fun k => (ih k).1) hGp hGtp (fun k => (ih k).2.1) (fun k => (ih k).2.2.1)
      (fun k => (ih k).2.2.2.1) hGD (fun k => (ih k).2.2.2.2)
    refine ⟨hpos, hBp, hBtp, hsum, ?_⟩
    exact hD0

end Commutator

end DATG.Turn14
