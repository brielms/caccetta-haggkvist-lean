import Mathlib

/-!
# DATG Turn 15: Sharp A3, Single-Cut Identity, Opposite-Radii Balls,
# Unconditional Acyclic Cuts at `q = 3`, Common-Exterior Cubic Fiber & 4th-Vertex Bound

Standalone Lean 4.35 formalization of the proved theorems in
`research/dag_ch/dag_turn15_trackB.md` (§2 `(6)`, §6 Lemma 5 & Theorem 6,
§7 Theorem 7, §8 Theorems 9–10 `(22)–(27)`):

1. **Sharp A3 implies `P ≥ 1` (all `q ≥ 3`):** Cauchy–Schwarz on `z_i = h p_i + q (F p)_i > 0`.
2. **Single-cut identity `(6)`:**
   `C(S) = 2 f(S) + f(S, Sᶜ) - h e(S, S) = (P - 1) p(S) + (q - 1) e(S, Sᶜ) - e(Sᶜ, S)`
   and `C(V) = P (P - 1)`.
3. **Opposite-radii directed ball lower bound (Lemma 5, `(16)`):**
   - Induced-set minimum out-mass lemma: `∃ i ∈ T, x_i / q + x(O_i ∩ T) ≤ (1 - u) x(T)`.
   - Gap lower bound: `G_i ≥ ∑_{j=1}^{q-2} u^j + (1 - u^{q-2}) x_i / q`.
   - Specialization at `q = 3, u = 8/13`: `g_i ≥ (8 + 5 p_i) / 39`.
4. **Theorem 6:**
   - Principal-form PD criterion `(17)`: `∑_{i ∈ S} (h x_i) / (2 G_i + h x_i) < 1`
     implies `Q_p` is strictly positive definite on nonzero vectors supported in `S`.
   - Dominating-source corollary at `q = 3`: every set `S` with a dominating source has
     strictly positive definite `A2` principal form.
   - Stationary lower bound `(18)`: `q M ≥ 1/2 + (2 - √3)(W - 1) - (q - 1)`.
5. **Theorem 7 (Unconditional Acyclic Single-Cut Theorem at `q = 3`):**
   For every triangle-free oriented graph with positive right equalizer `B p = 1` (`q = 3`)
   and every nonempty acyclic subset `S` (no minimality assumption!), `C(S) > 0`.
6. **Theorems 9–10 (`(22)–(27)`):**
   - Common-exterior `T` cubic fiber identity `(22)`.
   - Improved transport bound `B_S` and `(23)`, plus second improvement `(24)` for `|S| > 1`.
   - Boosted coalescence bound `(25)` at `q = 3`.
   - Fourth-vertex stationary bound `(27)` at `q = 3` and row-drop refinement `D_i`.
-/

noncomputable section

namespace DATG.Turn15

open Finset BigOperators

/-! ### 0. Core digraph, equalizer, and mass definitions -/

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite loopless oriented digraph via outgoing neighborhoods. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ i, i ∉ out i
  oriented : ∀ i j, j ∈ out i → i ∉ out j

/-- Incoming neighborhood. -/
def OrientedDigraph.inn (D : OrientedDigraph V) (j : V) : Finset V :=
  Finset.univ.filter fun i => j ∈ D.out i

lemma mem_inn {D : OrientedDigraph V} {i j : V} : i ∈ D.inn j ↔ j ∈ D.out i := by
  simp [OrientedDigraph.inn]

/-- Gap relation: distinct non-adjacent pair. -/
def OrientedDigraph.gap (D : OrientedDigraph V) (i j : V) : Prop :=
  i ≠ j ∧ j ∉ D.out i ∧ i ∉ D.out j

instance (D : OrientedDigraph V) (i j : V) : Decidable (D.gap i j) := by
  unfold OrientedDigraph.gap; infer_instance

lemma OrientedDigraph.gap_symm {D : OrientedDigraph V} {i j : V} (h : D.gap i j) : D.gap j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Gap neighborhood `F_i`. -/
def OrientedDigraph.gapSet (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.gap i j

/-- Directed walk of length `k` from `u` to `v`. -/
inductive DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | nil (u : V) : DirWalk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → DirWalk D k w v → DirWalk D (k + 1) u v

lemma DirWalk.append {D : OrientedDigraph V} {k₁ k₂ : ℕ} {u w v : V}
    (h₁ : DirWalk D k₁ u w) (h₂ : DirWalk D k₂ w v) : DirWalk D (k₁ + k₂) u v := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons hstep _ ih =>
    simpa [Nat.succ_add] using DirWalk.cons hstep (ih h₂)

/-- `q`-free digraph: no closed directed walk of length `1 ≤ k ≤ q`. -/
def OrientedDigraph.QFree (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u, ¬ DirWalk D k u u

/-- In a 3-free digraph, if `i → j → k`, then `k ∉ {i} ∪ I_i`, so `O_j \ O_i ⊆ F_i`. -/
lemma qFree_three_out_sdiff_sub_gap {D : OrientedDigraph V} (hQF : D.QFree 3)
    {i j : V} (hij : j ∈ D.out i) : D.out j \ D.out i ⊆ D.gapSet i := by
  intro k hk
  obtain ⟨hjk, hno⟩ := Finset.mem_sdiff.mp hk
  refine Finset.mem_filter.mpr ⟨mem_univ k, ?_, hno, ?_⟩
  · intro hik; subst hik; exact D.oriented i j hij hjk
  · intro hki
    exact hQF 3 (by omega) le_rfl i (DirWalk.cons hij (DirWalk.cons hjk (DirWalk.cons hki (DirWalk.nil i))))

/-- Vertex-summed masses. -/
def setMass (p : V → ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, p i
def outMass (D : OrientedDigraph V) (p : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.out i, p j
def inMass (D : OrientedDigraph V) (p : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.inn i, p j
def gapMass (D : OrientedDigraph V) (p : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.gapSet i, p j

/-- Directed arc mass `e(S, T) = ∑_{i ∈ S, j ∈ T, i → j} p_i p_j`. -/
def arcMass (D : OrientedDigraph V) (p : V → ℝ) (S T : Finset V) : ℝ :=
  ∑ i ∈ S, p i * ∑ j ∈ D.out i ∩ T, p j

/-- Ordered internal gap mass `∑_{i ∈ S, j ∈ S, i ~ j} p_i p_j = 2 f(S)`. -/
def gapMass2 (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, p i * ∑ j ∈ D.gapSet i ∩ S, p j

/-- Unordered internal gap mass `f(S) = (1/2) ∑_{i, j ∈ S, i ~ j} p_i p_j`. -/
def unordGap (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  gapMass2 D p S / 2

/-- Crossing gap mass `f(S, Sᶜ) = ∑_{i ∈ S, j ∉ S, i ~ j} p_i p_j`. -/
def crossGap (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, p i * ∑ j ∈ D.gapSet i \ S, p j

/-- Vertex height `z_i = (q - 2) p_i + q (F p)_i`. -/
def heightZ (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (i : V) : ℝ :=
  ((q : ℝ) - 2) * p i + (q : ℝ) * gapMass D p i

/-- Right equalizer equation `B p = 1`, i.e., `p_i + q o_i = 1`. -/
def IsRightEq (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) : Prop :=
  ∀ i, p i + (q : ℝ) * outMass D p i = 1

/-- Left equalizer equation `Bᵀ r = 1`, i.e., `r_i + q ι_i = 1`. -/
def IsLeftEq (q : ℕ) (D : OrientedDigraph V) (r : V → ℝ) : Prop :=
  ∀ i, r i + (q : ℝ) * inMass D r i = 1

/-- Partition `univ` into `{i}`, `D.out i`, `D.inn i`, `D.gapSet i`. -/
lemma sum_partition_vertex (D : OrientedDigraph V) (w : V → ℝ) (i : V) :
    ∑ j : V, w j = w i + outMass D w i + inMass D w i + gapMass D w i := by
  have hpt : ∀ j : V, w j =
      (if j = i then w j else 0) + (if j ∈ D.out i then w j else 0) +
      (if j ∈ D.inn i then w j else 0) + (if D.gap i j then w j else 0) := fun j => by
    by_cases hji : j = i
    · subst hji; simp [mem_inn, D.loopless j, OrientedDigraph.gap]
    · by_cases ho : j ∈ D.out i
      · have hi : j ∉ D.inn i := by rw [mem_inn]; exact D.oriented i j ho
        simp [hji, ho, hi, OrientedDigraph.gap]
      · by_cases hi : j ∈ D.inn i
        · simp [hji, ho, hi, mem_inn.mp hi, OrientedDigraph.gap]
        · have ho' : i ∉ D.out j := by rwa [mem_inn] at hi
          simp [hji, ho, hi, ho', Ne.symm hji, OrientedDigraph.gap]
  calc ∑ j : V, w j
      = ∑ j : V, ((if j = i then w j else 0) + (if j ∈ D.out i then w j else 0) +
          (if j ∈ D.inn i then w j else 0) + (if D.gap i j then w j else 0)) :=
        Finset.sum_congr rfl fun j _ => hpt j
    _ = (∑ j : V, if j = i then w j else 0) + (∑ j : V, if j ∈ D.out i then w j else 0) +
        (∑ j : V, if j ∈ D.inn i then w j else 0) + (∑ j : V, if D.gap i j then w j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = w i + outMass D w i + inMass D w i + gapMass D w i := by
        have h0 : ∑ j : V, (if j = i then w j else 0) = w i := by simp
        have h1 : ∑ j : V, (if j ∈ D.out i then w j else 0) = outMass D w i := by
          unfold outMass; rw [← Finset.sum_filter]; congr 1; ext j; simp
        have h2 : ∑ j : V, (if j ∈ D.inn i then w j else 0) = inMass D w i := by
          unfold inMass; rw [← Finset.sum_filter]; congr 1; ext j; simp
        have h3 : ∑ j : V, (if D.gap i j then w j else 0) = gapMass D w i := by
          unfold gapMass OrientedDigraph.gapSet; rw [← Finset.sum_filter]
        rw [h0, h1, h2, h3]

private lemma sum_inter_add_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    (∑ x ∈ A ∩ B, f x) + (∑ x ∈ A \ B, f x) = ∑ x ∈ A, f x := by
  have hdisj : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.sum_union hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- Double counting `∑_i p_i ι_i = ∑_i p_i o_i`. -/
lemma sum_p_inMass_eq_outMass (D : OrientedDigraph V) (p : V → ℝ) :
    ∑ i : V, p i * inMass D p i = ∑ i : V, p i * outMass D p i := by
  unfold inMass outMass
  have h1 : ∀ i : V, p i * ∑ j ∈ D.inn i, p j = ∑ j : V, if i ∈ D.out j then p j * p i else 0 := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : (Finset.univ.filter fun j => i ∈ D.out j) = D.inn i := by ext j; simp [mem_inn]
    rw [hf]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : ∀ j : V, p j * ∑ i ∈ D.out j, p i = ∑ i : V, if i ∈ D.out j then p j * p i else 0 := by
    intro j; rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext i; simp
  simp_rw [h1, h2]; rw [Finset.sum_comm]

/-- Under `B p = 1`, `g_i = (q - 1) o_i - ι_i + P - 1`. -/
lemma gapMass_eq_of_isRightEq {q : ℕ} (D : OrientedDigraph V) {p : V → ℝ}
    (hBp : IsRightEq q D p) (i : V) :
    gapMass D p i = ((q : ℝ) - 1) * outMass D p i - inMass D p i + ((∑ j : V, p j) - 1) := by
  have hp := sum_partition_vertex D p i
  have hrow := hBp i
  linarith only [hp, hrow]

/-- Under `B p = 1`, `∑_i p_i z_i = P * (q * P - 2)`. -/
lemma sum_p_heightZ_eq {q : ℕ} (D : OrientedDigraph V) {p : V → ℝ}
    (hBp : IsRightEq q D p) :
    ∑ i : V, p i * heightZ q D p i = (∑ i : V, p i) * ((q : ℝ) * (∑ i : V, p i) - 2) := by
  set P : ℝ := ∑ i : V, p i
  have hpt : ∀ i : V, p i * heightZ q D p i =
      p i * ((q : ℝ) * P - 2) + (q : ℝ) * (p i * outMass D p i - p i * inMass D p i) := fun i => by
    unfold heightZ
    rw [gapMass_eq_of_isRightEq D hBp i]
    have hrow := hBp i
    calc p i * (((q : ℝ) - 2) * p i + (q : ℝ) * (((q : ℝ) - 1) * outMass D p i - inMass D p i + (P - 1)))
        = p i * ((q : ℝ) * P - 2) +
          (q : ℝ) * (p i * outMass D p i - p i * inMass D p i) +
          ((q : ℝ) - 2) * p i * (p i + (q : ℝ) * outMass D p i - 1) := by ring
      _ = p i * ((q : ℝ) * P - 2) +
          (q : ℝ) * (p i * outMass D p i - p i * inMass D p i) := by
          rw [hrow, sub_self, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, sum_p_inMass_eq_outMass D p,
      sub_self, mul_zero, add_zero]

/-- Double counting `∑_{i ∈ S} p_i ι_i = e(S, S) + e(Sᶜ, S)`. -/
lemma sum_p_inMass_subset (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) :
    ∑ i ∈ S, p i * inMass D p i = arcMass D p S S + arcMass D p (Finset.univ \ S) S := by
  have h1 : ∀ i ∈ S, p i * inMass D p i = ∑ u : V, if i ∈ D.out u then p u * p i else 0 := by
    intro i _; unfold inMass; rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : (Finset.univ.filter fun u => i ∈ D.out u) = D.inn i := by ext u; simp [mem_inn]
    rw [hf]; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  calc ∑ i ∈ S, p i * inMass D p i
      = ∑ i ∈ S, ∑ u : V, if i ∈ D.out u then p u * p i else 0 := Finset.sum_congr rfl h1
    _ = ∑ u : V, ∑ i ∈ S, if i ∈ D.out u then p u * p i else 0 := Finset.sum_comm
    _ = ∑ u : V, p u * ∑ i ∈ D.out u ∩ S, p i := Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext i; simp [and_comm]
    _ = arcMass D p S S + arcMass D p (Finset.univ \ S) S := by
        unfold arcMass
        rw [← Finset.sum_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ S)]

/-- Double counting `∑_{i ∈ S} p_i o_i = e(S, S) + e(S, Sᶜ)`. -/
lemma sum_p_outMass_subset (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) :
    ∑ i ∈ S, p i * outMass D p i = arcMass D p S S + arcMass D p S (Finset.univ \ S) := by
  unfold arcMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]; congr 1; unfold outMass
  have hdisj : Disjoint (D.out i ∩ S) (D.out i ∩ (Finset.univ \ S)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.sum_union hdisj]
  congr 1; ext j
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun hj => by by_cases h : j ∈ S <;> [exact Or.inl ⟨hj, h⟩; exact Or.inr ⟨hj, h⟩],
    fun h => h.elim And.left And.left⟩

/-- Symmetric `A2` quadratic form `vᵀ Q_p v` (in mass coordinates `v = X u`). -/
def q2Form (q : ℕ) (D : OrientedDigraph V) (p v : V → ℝ) : ℝ :=
  (∑ i : V, (v i) ^ 2 / p i * gapMass D p i) -
  ((q : ℝ) - 2) * (∑ i : V, v i * ∑ j ∈ D.out i, v j)

/-- Cut functional `C(S) = (X 1_S)ᵀ Q_p (X 1_S)`. -/
def cutC (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  (∑ i ∈ S, p i * gapMass D p i) - ((q : ℝ) - 2) * arcMass D p S S

lemma q2Form_indicator (q : ℕ) (D : OrientedDigraph V) {p : V → ℝ}
    (hp_pos : ∀ i, 0 < p i) (S : Finset V) :
    q2Form q D p (fun i => if i ∈ S then p i else 0) = cutC q D p S := by
  unfold q2Form cutC arcMass
  congr 1
  · have : ∀ i : V, (if i ∈ S then p i else 0) ^ 2 / p i * gapMass D p i =
        if i ∈ S then p i * gapMass D p i else 0 := fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]; field_simp [(hp_pos i).ne']
      · simp [hi]
    simp_rw [this, ← Finset.sum_filter]; congr 1; ext i; simp
  · congr 1
    have : ∀ i : V, (if i ∈ S then p i else 0) * ∑ j ∈ D.out i, (if j ∈ S then p j else 0) =
        if i ∈ S then p i * ∑ j ∈ D.out i ∩ S, p j else 0 := fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]; congr 1
        rw [← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter]
      · simp [hi]
    simp_rw [this, ← Finset.sum_filter]; congr 1; ext i; simp

end Core

/-! ### 1. Sharp A3 implies `P ≥ 1` (all `q ≥ 3`) -/

section SharpA3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sharp A3 implies CH (`P ≥ 1`) for all `q ≥ 3`.**
If `p > 0` solves `B p = 1`, `z_i > 0`, and `(q - 2) ∑ p_i / z_i ≤ 1`, then `1 ≤ ∑ p_i`. -/
theorem sharp_A3_implies_CH {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq q D p)
    (hz_pos : ∀ i, 0 < heightZ q D p i)
    (hA3 : ((q : ℝ) - 2) * (∑ i : V, p i / heightZ q D p i) ≤ 1) :
    1 ≤ ∑ i : V, p i := by
  set P : ℝ := ∑ i : V, p i
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hp_pos i) Finset.univ_nonempty
  have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [this]
  have hcs : (∑ i : V, Real.sqrt (p i * heightZ q D p i) * Real.sqrt (p i / heightZ q D p i)) ^ 2 ≤
      (∑ i : V, (Real.sqrt (p i * heightZ q D p i)) ^ 2) *
      (∑ i : V, (Real.sqrt (p i / heightZ q D p i)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hlhs : ∑ i : V, Real.sqrt (p i * heightZ q D p i) * Real.sqrt (p i / heightZ q D p i) = P := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.sqrt_mul (mul_nonneg (hp_pos i).le (hz_pos i).le)]
    have heq : (p i * heightZ q D p i) * (p i / heightZ q D p i) = (p i) ^ 2 := by
      field_simp [(hz_pos i).ne']
    rw [heq, Real.sqrt_sq (hp_pos i).le]
  have hr1 : ∑ i : V, (Real.sqrt (p i * heightZ q D p i)) ^ 2 = P * ((q : ℝ) * P - 2) := by
    have : ∀ i : V, (Real.sqrt (p i * heightZ q D p i)) ^ 2 = p i * heightZ q D p i := fun i =>
      Real.sq_sqrt (mul_nonneg (hp_pos i).le (hz_pos i).le)
    simp_rw [this]; exact sum_p_heightZ_eq D hBp
  have hr2 : ∑ i : V, (Real.sqrt (p i / heightZ q D p i)) ^ 2 = ∑ i : V, p i / heightZ q D p i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (div_nonneg (hp_pos i).le (hz_pos i).le)
  rw [hlhs, hr1, hr2] at hcs
  have hpz_nn : 0 ≤ P * ((q : ℝ) * P - 2) := by
    rw [← hr1]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbound : ((q : ℝ) - 2) * P ^ 2 ≤ P * ((q : ℝ) * P - 2) := by
    calc ((q : ℝ) - 2) * P ^ 2
        ≤ ((q : ℝ) - 2) * (P * ((q : ℝ) * P - 2) * ∑ i : V, p i / heightZ q D p i) :=
          mul_le_mul_of_nonneg_left hcs hqm2.le
      _ = P * ((q : ℝ) * P - 2) * (((q : ℝ) - 2) * ∑ i : V, p i / heightZ q D p i) := by ring
      _ ≤ P * ((q : ℝ) * P - 2) * 1 := mul_le_mul_of_nonneg_left hA3 hpz_nn
      _ = P * ((q : ℝ) * P - 2) := mul_one _
  have hlin : ((q : ℝ) - 2) * P ≤ (q : ℝ) * P - 2 := by
    have : 0 ≤ P * (((q : ℝ) * P - 2) - ((q : ℝ) - 2) * P) := by linarith only [hbound]
    nlinarith [hP_pos]
  linarith only [hlin]

end SharpA3

/-! ### 2. Single-cut identity (Turn 15 eq. (6)) -/

section SingleCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Turn 15 eq. `(6)`: exact single-cut identity in both forms. -/
theorem single_cut_identity {q : ℕ} (D : OrientedDigraph V) {p : V → ℝ}
    (hBp : IsRightEq q D p) (S : Finset V) :
    let P := ∑ i : V, p i
    let h := (q : ℝ) - 2
    cutC q D p S = 2 * unordGap D p S + crossGap D p S - h * arcMass D p S S ∧
    cutC q D p S = (P - 1) * setMass p S + ((q : ℝ) - 1) * arcMass D p S (Finset.univ \ S) -
      arcMass D p (Finset.univ \ S) S := by
  intro P h
  constructor
  · unfold cutC unordGap gapMass2 crossGap
    have hsplit : ∑ i ∈ S, p i * gapMass D p i =
        (∑ i ∈ S, p i * ∑ j ∈ D.gapSet i ∩ S, p j) +
        ∑ i ∈ S, p i * ∑ j ∈ D.gapSet i \ S, p j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add]; congr 1; unfold gapMass
      exact (sum_inter_add_sdiff (D.gapSet i) S p).symm
    rw [hsplit]; ring
  · unfold cutC
    have hsum_g : ∑ i ∈ S, p i * gapMass D p i =
        ((q : ℝ) - 1) * (arcMass D p S S + arcMass D p S (Finset.univ \ S)) -
        (arcMass D p S S + arcMass D p (Finset.univ \ S) S) +
        (P - 1) * setMass p S := by
      have hpt : ∀ i ∈ S, p i * gapMass D p i =
          ((q : ℝ) - 1) * (p i * outMass D p i) - (p i * inMass D p i) + (P - 1) * p i := by
        intro i _; rw [gapMass_eq_of_isRightEq D hBp i]; ring
      calc ∑ i ∈ S, p i * gapMass D p i
          = ∑ i ∈ S, (((q : ℝ) - 1) * (p i * outMass D p i) - (p i * inMass D p i) + (P - 1) * p i) :=
            Finset.sum_congr rfl hpt
        _ = ((q : ℝ) - 1) * (∑ i ∈ S, p i * outMass D p i) -
            (∑ i ∈ S, p i * inMass D p i) + (P - 1) * setMass p S := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
        _ = _ := by rw [sum_p_outMass_subset, sum_p_inMass_subset]
    rw [hsum_g]; ring

theorem cutC_univ {q : ℕ} (D : OrientedDigraph V) {p : V → ℝ}
    (hBp : IsRightEq q D p) :
    cutC q D p Finset.univ = (∑ i : V, p i) * ((∑ i : V, p i) - 1) := by
  have h := (single_cut_identity D hBp Finset.univ).2
  have he : Finset.univ \ (Finset.univ : Finset V) = ∅ := Finset.sdiff_self _
  rw [he] at h
  simp only [arcMass, Finset.inter_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
    setMass] at h
  linarith only [h]

end SingleCut

/-! ### 3. Opposite-radii directed ball lower bound (Turn 15 Lemma 5, eq. (16)) -/

section OppositeRadii

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed forward open ball of positive path lengths `1 ≤ r ≤ j` from `i` inside `T`. -/
def openBall (D : OrientedDigraph V) (T : Finset V) (i : V) : ℕ → Finset V
  | 0 => ∅
  | j + 1 => (D.out i ∩ T) ∪ (openBall D T i j).biUnion (fun w => D.out w ∩ T)

lemma openBall_subset_T (D : OrientedDigraph V) (T : Finset V) (i : V) (j : ℕ) :
    openBall D T i j ⊆ T := by
  induction j with
  | zero => simp [openBall]
  | succ j _ =>
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_inter.mp h1).2
    · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hw⟩
      exact (Finset.mem_inter.mp hw).2

lemma openBall_mono_succ (D : OrientedDigraph V) (T : Finset V) (i : V) (m : ℕ) :
    openBall D T i m ⊆ openBall D T i (m + 1) := by
  induction m with
  | zero => simp [openBall]
  | succ m' ih =>
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_union_left _ h1
    · rcases Finset.mem_biUnion.mp h2 with ⟨w, hw, hwx⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ih hw, hwx⟩)

lemma openBall_mono (D : OrientedDigraph V) (T : Finset V) (i : V) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → openBall D T i j₁ ⊆ openBall D T i j₂ := by
  intro j₁ j₂ h
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (openBall_mono_succ D T i _)

lemma openBall_walk (D : OrientedDigraph V) (T : Finset V) (i : V) :
    ∀ {j : ℕ} {v : V}, v ∈ openBall D T i j →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ j ∧ DirWalk D r i v := by
  intro j
  induction j with
  | zero => intro v hv; exact False.elim (Finset.notMem_empty v hv)
  | succ j ih =>
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact ⟨1, le_rfl, by omega, DirWalk.cons (Finset.mem_inter.mp h1).1 (DirWalk.nil v)⟩
    · rcases Finset.mem_biUnion.mp h2 with ⟨w, hw, hwv⟩
      obtain ⟨r, hr1, hrj, hwalk⟩ := ih hw
      exact ⟨r + 1, by omega, by omega,
        hwalk.append (DirWalk.cons (Finset.mem_inter.mp hwv).1 (DirWalk.nil v))⟩

lemma openBall_not_mem_self {q : ℕ} (D : OrientedDigraph V) (hQF : D.QFree q) (T : Finset V)
    (i : V) {j : ℕ} (hj : j ≤ q) : i ∉ openBall D T i j := by
  intro h
  obtain ⟨r, hr1, hrj, hw⟩ := openBall_walk D T i h
  exact hQF r hr1 (le_trans hrj hj) i hw

lemma openBall_out_subset_next (D : OrientedDigraph V) (T : Finset V) (i : V) (j : ℕ)
    {w : V} (hw : w ∈ openBall D T i j) :
    D.out w ∩ T ⊆ openBall D T i (j + 1) := fun _ hx =>
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hx⟩)

lemma openBall_disjoint_rev {q : ℕ} (D : OrientedDigraph V) (hQF : D.QFree q) (T : Finset V)
    {k l : ℕ} (hkl : k + l = q) (i v : V)
    (h1 : v ∈ openBall D T i k) (h2 : i ∈ openBall D T v l) : False := by
  obtain ⟨r₁, hr₁1, hr₁k, hw₁⟩ := openBall_walk D T i h1
  obtain ⟨r₂, hr₂1, hr₂l, hw₂⟩ := openBall_walk D T v h2
  exact hQF (r₁ + r₂) (by omega) (by omega) i (hw₁.append hw₂)

lemma openBall_sdiff_out_sub_gap {q : ℕ} (D : OrientedDigraph V) (hQF : D.QFree q)
    (i : V) : openBall D Finset.univ i (q - 1) \ D.out i ⊆ D.gapSet i := by
  intro v hv
  obtain ⟨hvb, hno⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨r, hr1, hrj, hw⟩ := openBall_walk D Finset.univ i hvb
  refine Finset.mem_filter.mpr ⟨mem_univ v, ?_, hno, ?_⟩
  · intro heq; subst heq; exact hQF r hr1 (by omega) i hw
  · intro hvi; exact hQF (r + 1) (by omega) (by omega) i
      (hw.append (DirWalk.cons hvi (DirWalk.nil i)))

lemma out_sub_openBall {q : ℕ} (D : OrientedDigraph V) (hq : 3 ≤ q) (i : V) :
    D.out i ⊆ openBall D Finset.univ i (q - 1) := fun v hv =>
  openBall_mono D Finset.univ i (by omega : 1 ≤ q - 1)
    (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, mem_univ v⟩))

/-- **Turn 15 Lemma 5 (induced-set minimum out-mass):**
With `k = q / 2`, `l = q - k`, `0 < u < 1`, `u^k + u^l ≤ 1`, `κ = 1 - u ≥ 1 / q`,
for any positive weights `x` on any nonempty subset `T`, there exists `i ∈ T` such that
`x_i / q + x(O_i ∩ T) ≤ (1 - u) * x(T)`. -/
theorem opposite_radii_induced_min {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (hQF : D.QFree q) {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    {u : ℝ} (hu_pos : 0 < u) (hu_lt1 : u < 1)
    (hu_pow : u ^ (q / 2) + u ^ (q - q / 2) ≤ 1)
    (hκ : 1 / (q : ℝ) ≤ 1 - u)
    {T : Finset V} (hT : T.Nonempty) :
    ∃ i ∈ T, x i / (q : ℝ) + setMass x (D.out i ∩ T) ≤ (1 - u) * setMass x T := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set κ : ℝ := 1 - u
  set k : ℕ := q / 2
  set l : ℕ := q - k
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ l := by omega
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n → S.Nonempty →
      ∃ i ∈ S, x i / (q : ℝ) + setMass x (D.out i ∩ S) ≤ κ * setMass x S from
    h T.card T le_rfl hT
  intro n
  induction n with
  | zero =>
    intro S hcard hne; have := Finset.card_pos.mpr hne; omega
  | succ n ih =>
    intro S hcard hne
    by_cases h1 : S.card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      refine ⟨i, by rw [hi]; simp, ?_⟩
      rw [hi]
      have hemp : D.out i ∩ {i} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        exact D.loopless i ((Finset.mem_singleton.mp (Finset.mem_inter.mp hw).2) ▸ (Finset.mem_inter.mp hw).1)
      rw [hemp]; simp only [setMass, Finset.sum_empty, Finset.sum_singleton, add_zero]
      have := mul_le_mul_of_nonneg_right hκ (hx_pos i).le
      simpa [div_eq_mul_inv, mul_comm] using this
    by_contra hall
    push Not at hall
    set a : ℝ := κ * setMass x S
    have hball_lt : ∀ j : ℕ, 1 ≤ j → j ≤ q - 1 → ∀ i ∈ S,
        setMass x S * (1 - u ^ j) - u ^ (j - 1) * (x i / (q : ℝ)) < setMass x (openBall D S i j) := by
      intro j hj1 hjq
      induction j with
      | zero => omega
      | succ j ihj =>
        intro i hi
        cases j with
        | zero =>
          have hhi := hall i hi
          have hb1 : openBall D S i 1 = D.out i ∩ S := by simp [openBall]
          rw [hb1]
          have : setMass x S * (1 - u ^ 1) - u ^ 0 * (x i / (q : ℝ)) = a - x i / (q : ℝ) := by
            simp [a, κ]; ring
          rw [this]; linarith only [hhi]
        | succ j' =>
          have hprev := ihj (by omega) (by omega) i hi
          set B := openBall D S i (j' + 1)
          have hB_sub : B ⊆ S := openBall_subset_T D S i (j' + 1)
          have hB_not_i : i ∉ B := openBall_not_mem_self D hQF S i (by omega)
          have hB_card : B.card ≤ n := by
            have hlt : B.card < S.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub, fun heq => hB_not_i (heq ▸ hi)⟩)
            omega
          have hB_ne : B.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hB0 : setMass x B = 0 := by simp [setMass, hemp]
            have h0 := hall i hi
            have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f := x)
              (openBall_mono D S i (by omega : 1 ≤ j' + 1)) fun _ _ _ => (hx_pos _).le
            have hb1 : openBall D S i 1 = D.out i ∩ S := by simp [openBall]
            rw [hb1] at hmono
            have hxi_le : x i / (q : ℝ) ≤ setMass x S / (q : ℝ) :=
              div_le_div_of_nonneg_right (Finset.single_le_sum (f := x) (fun _ _ => (hx_pos _).le) hi) hqpos.le
            have hS_le : setMass x S / (q : ℝ) ≤ κ * setMass x S := by
              unfold setMass
              have hnn : 0 ≤ ∑ v ∈ S, x v := Finset.sum_nonneg fun _ _ => (hx_pos _).le
              simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hκ hnn
            change setMass x (D.out i ∩ S) ≤ setMass x B at hmono
            linarith only [h0, hxi_le, hS_le, hmono, hB0]
          obtain ⟨w, hwB, hw_le⟩ := ih B hB_card hB_ne
          have hw_gt := hall w (hB_sub hwB)
          have hnew_sub : (D.out w ∩ S) \ B ⊆ openBall D S i (j' + 2) \ B :=
            Finset.sdiff_subset_sdiff (openBall_out_subset_next D S i (j' + 1) hwB) Subset.rfl
          have hB_sub_next : B ⊆ openBall D S i (j' + 2) := openBall_mono_succ D S i (j' + 1)
          have hsplit_w : setMass x (D.out w ∩ S) =
              setMass x (D.out w ∩ B) + setMass x ((D.out w ∩ S) \ B) := by
            unfold setMass
            have hEq : (D.out w ∩ S) ∩ B = D.out w ∩ B := by
              rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hB_sub]
            rw [← hEq]; exact (sum_inter_add_sdiff (D.out w ∩ S) B x).symm
          have hsplit_next : setMass x (openBall D S i (j' + 2)) =
              setMass x B + setMass x (openBall D S i (j' + 2) \ B) := by
            unfold setMass
            rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hB_sub_next]
          have hnew_le : setMass x ((D.out w ∩ S) \ B) ≤ setMass x (openBall D S i (j' + 2) \ B) :=
            Finset.sum_le_sum_of_subset_of_nonneg hnew_sub fun _ _ _ => (hx_pos _).le
          have hstep : a + u * setMass x B < setMass x (openBall D S i (j' + 2)) := by
            linarith only [hw_gt, hw_le, hsplit_w, hnew_le, hsplit_next,
              show a - κ * setMass x B + setMass x B = a + u * setMass x B by simp [κ]; ring]
          have hm := mul_lt_mul_of_pos_left hprev hu_pos
          have halg : a + u * (setMass x S * (1 - u ^ (j' + 1)) - u ^ j' * (x i / (q : ℝ))) =
              setMass x S * (1 - u ^ (j' + 2)) - u ^ (j' + 1) * (x i / (q : ℝ)) := by
            simp only [a, κ, pow_succ]; ring
          rw [show j' + 1 - 1 = j' by omega] at hm
          rw [show j' + 1 + 1 - 1 = j' + 1 by omega]
          linarith only [hstep, hm, halg]
    have hdisj_sum : ∑ i ∈ S, x i * (setMass x (openBall D S i k) + setMass x (openBall D S i l)) ≤
        (setMass x S) ^ 2 - ∑ i ∈ S, (x i) ^ 2 := by
      have hrev : ∑ i ∈ S, x i * setMass x (openBall D S i l) =
          ∑ i ∈ S, x i * setMass x (S.filter fun v => i ∈ openBall D S v l) := by
        unfold setMass
        have h1 : ∀ i ∈ S, x i * ∑ v ∈ openBall D S i l, x v =
            ∑ v ∈ S, if v ∈ openBall D S i l then x i * x v else 0 := fun i _ => by
          rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext v
          simp only [Finset.mem_filter]
          exact ⟨fun hv => ⟨openBall_subset_T D S i l hv, hv⟩, fun ⟨_, hv⟩ => hv⟩
        calc ∑ i ∈ S, x i * ∑ v ∈ openBall D S i l, x v
            = ∑ i ∈ S, ∑ v ∈ S, if v ∈ openBall D S i l then x i * x v else 0 :=
              Finset.sum_congr rfl h1
          _ = ∑ v ∈ S, ∑ i ∈ S, if v ∈ openBall D S i l then x i * x v else 0 := Finset.sum_comm
          _ = ∑ v ∈ S, x v * ∑ i ∈ S.filter (fun i => v ∈ openBall D S i l), x i :=
              Finset.sum_congr rfl fun v _ => by
                rw [Finset.mul_sum, ← Finset.sum_filter]
                exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hrev, ← Finset.sum_add_distrib]
      have hrow : ∀ i ∈ S, x i * setMass x (openBall D S i k) +
            x i * setMass x (S.filter fun v => i ∈ openBall D S v l) ≤
          x i * (setMass x S - x i) := fun i hi => by
        rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hx_pos i).le
        have hdisj : Disjoint (openBall D S i k) (S.filter fun v => i ∈ openBall D S v l) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact openBall_disjoint_rev D hQF S (by omega : k + l = q) i v h1 (Finset.mem_filter.mp h2).2
        have hsub : openBall D S i k ∪ S.filter (fun v => i ∈ openBall D S v l) ⊆ S.erase i := by
          intro v hv; rcases Finset.mem_union.mp hv with h1 | h2
          · exact Finset.mem_erase.mpr
              ⟨fun heq => openBall_not_mem_self D hQF S i (by omega) (heq ▸ h1),
               openBall_subset_T D S i k h1⟩
          · exact Finset.mem_erase.mpr
              ⟨fun heq => openBall_not_mem_self D hQF S i (by omega) (heq ▸ (Finset.mem_filter.mp h2).2),
               (Finset.mem_filter.mp h2).1⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub fun _ _ _ => (hx_pos _).le
        rw [Finset.sum_union hdisj] at hle
        have herase : ∑ v ∈ S.erase i, x v = (∑ v ∈ S, x v) - x i := by
          linarith only [Finset.add_sum_erase S x hi]
        unfold setMass
        exact le_trans (by convert hle using 2) herase.le
      calc ∑ i ∈ S, (x i * setMass x (openBall D S i k) +
              x i * setMass x (S.filter fun v => i ∈ openBall D S v l))
          ≤ ∑ i ∈ S, x i * (setMass x S - x i) := Finset.sum_le_sum hrow
        _ = (setMass x S) ^ 2 - ∑ i ∈ S, (x i) ^ 2 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]; unfold setMass; ring
    have hlow : (setMass x S) ^ 2 - ∑ i ∈ S, (x i) ^ 2 <
        ∑ i ∈ S, x i * (setMass x (openBall D S i k) + setMass x (openBall D S i l)) := by
      have hterm : ∀ i ∈ S,
          x i * (setMass x S * (2 - (u ^ k + u ^ l)) - (u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ) * x i) <
          x i * (setMass x (openBall D S i k) + setMass x (openBall D S i l)) := fun i hi => by
        have hk' := hball_lt k hk1 (by omega) i hi
        have hl' := hball_lt l hl1 (by omega) i hi
        refine mul_lt_mul_of_pos_left ?_ (hx_pos i)
        linarith only [hk', hl',
          show (setMass x S * (1 - u ^ k) - u ^ (k - 1) * (x i / (q : ℝ))) +
               (setMass x S * (1 - u ^ l) - u ^ (l - 1) * (x i / (q : ℝ))) =
               setMass x S * (2 - (u ^ k + u ^ l)) - (u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ) * x i by ring]
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hterm
      have hcoeff1 : 1 ≤ 2 - (u ^ k + u ^ l) := by linarith only [hu_pow]
      have hcoeff2 : (u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ) ≤ 1 := by
        refine (div_le_one hqpos).mpr ?_
        have h1 : u ^ (k - 1) ≤ 1 := pow_le_one₀ hu_pos.le hu_lt1.le
        have h2 : u ^ (l - 1) ≤ 1 := pow_le_one₀ hu_pos.le hu_lt1.le
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
        linarith only [h1, h2, hq2]
      have hge : (setMass x S) ^ 2 - ∑ i ∈ S, (x i) ^ 2 ≤
          ∑ i ∈ S, x i * (setMass x S * (2 - (u ^ k + u ^ l)) -
            (u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ) * x i) := by
        have hs1 : (setMass x S) ^ 2 ≤ (setMass x S) ^ 2 * (2 - (u ^ k + u ^ l)) :=
          le_mul_of_one_le_right (sq_nonneg _) hcoeff1
        have hs2 : ((u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ)) * ∑ i ∈ S, (x i) ^ 2 ≤
            ∑ i ∈ S, (x i) ^ 2 :=
          mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hcoeff2
        have hEq : ∑ i ∈ S, x i * (setMass x S * (2 - (u ^ k + u ^ l)) -
              (u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ) * x i) =
            (setMass x S) ^ 2 * (2 - (u ^ k + u ^ l)) -
            ((u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ)) * ∑ i ∈ S, (x i) ^ 2 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [← Finset.sum_mul, ← Finset.sum_mul]; unfold setMass; ring
          · have : ∀ i ∈ S, x i * ((u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ) * x i) =
                ((u ^ (k - 1) + u ^ (l - 1)) / (q : ℝ)) * (x i) ^ 2 := fun _ _ => by ring
            rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
        rw [hEq]; linarith only [hs1, hs2]
      exact lt_of_le_of_lt hge hsum_lt
    linarith only [hdisj_sum, hlow]

/-- **Turn 15 Lemma 5, eq. `(16)`:**
In scaled units `x_i = q p_i` (`x_i / q + x(O_i) = 1`, `x_i < 1` from a predecessor):
`G_i = x(F_i) ≥ ∑_{j=1}^{q-2} u^j + (1 - u^{q-2}) * (x_i / q)`. -/
theorem opposite_radii_gap_lower_bound {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    (hQF : D.QFree q) {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eq : ∀ i, x i / (q : ℝ) + outMass D x i = 1)
    (hx_lt1 : ∀ i, x i < 1)
    {u : ℝ} (hu_pos : 0 < u) (hu_lt1 : u < 1)
    (hu_pow : u ^ (q / 2) + u ^ (q - q / 2) ≤ 1)
    (hκ : 1 / (q : ℝ) ≤ 1 - u) (i : V) :
    (∑ j ∈ Finset.Icc 1 (q - 2), u ^ j) + (1 - u ^ (q - 2)) * (x i / (q : ℝ)) ≤ gapMass D x i := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hball_ge : ∀ r : ℕ, 1 ≤ r → r ≤ q - 1 →
      (∑ j ∈ Finset.Icc 0 (r - 1), u ^ j) - u ^ (r - 1) * (x i / (q : ℝ)) ≤
        setMass x (openBall D Finset.univ i r) := by
    intro r hr1 hrq
    induction r with
    | zero => omega
    | succ r ihr =>
      cases r with
      | zero =>
        have hb1 : openBall D Finset.univ i 1 = D.out i := by simp [openBall]
        rw [hb1]
        have hrow := hx_eq i
        have hsum : setMass x (D.out i) = 1 - x i / (q : ℝ) := by
          change outMass D x i = _; linarith only [hrow]
        rw [hsum]; simp
      | succ r' =>
        have hprev := ihr (by omega) (by omega)
        set B := openBall D Finset.univ i (r' + 1)
        have hB_ne : B.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hB0 : setMass x B = 0 := by simp [setMass, hemp]
          have hxi_q : x i / (q : ℝ) < 1 / (q : ℝ) :=
            div_lt_div_of_pos_right (hx_lt1 i) hqpos
          have h1_mem : (1 : ℝ) ≤ ∑ j ∈ Finset.Icc 0 r', u ^ j := by
            calc (1 : ℝ) = u ^ 0 := by simp
              _ ≤ _ := Finset.single_le_sum (fun j _ => pow_nonneg hu_pos.le j) (by simp)
          have hup : u ^ r' * (x i / (q : ℝ)) < 1 := by
            calc u ^ r' * (x i / (q : ℝ))
                ≤ 1 * (x i / (q : ℝ)) :=
                  mul_le_mul_of_nonneg_right (pow_le_one₀ hu_pos.le hu_lt1.le)
                    (div_nonneg (hx_pos i).le hqpos.le)
              _ = x i / (q : ℝ) := one_mul _
              _ < 1 / (q : ℝ) := hxi_q
              _ ≤ 1 - u := hκ
              _ < 1 := by linarith only [hu_pos]
          have : 0 < (∑ j ∈ Finset.Icc 0 r', u ^ j) - u ^ r' * (x i / (q : ℝ)) := by
            linarith only [h1_mem, hup]
          change _ ≤ setMass x B at hprev
          rw [show r' + 1 - 1 = r' by omega] at hprev
          linarith only [hprev, hB0, this]
        obtain ⟨w, hwB, hw_le⟩ := opposite_radii_induced_min hq D hQF hx_pos hu_pos hu_lt1 hu_pow hκ hB_ne
        have hnew_sub : D.out w \ B ⊆ openBall D Finset.univ i (r' + 2) \ B := by
          simpa using Finset.sdiff_subset_sdiff
            (openBall_out_subset_next D Finset.univ i (r' + 1) hwB) Subset.rfl
        have hB_sub_next : B ⊆ openBall D Finset.univ i (r' + 2) := openBall_mono_succ D Finset.univ i (r' + 1)
        have hsplit_w : outMass D x w =
            setMass x (D.out w ∩ B) + setMass x (D.out w \ B) := by
          unfold outMass setMass
          exact (sum_inter_add_sdiff (D.out w) B x).symm
        have hsplit_next : setMass x (openBall D Finset.univ i (r' + 2)) =
            setMass x B + setMass x (openBall D Finset.univ i (r' + 2) \ B) := by
          unfold setMass
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hB_sub_next]
        have hnew_le : setMass x (D.out w \ B) ≤ setMass x (openBall D Finset.univ i (r' + 2) \ B) :=
          Finset.sum_le_sum_of_subset_of_nonneg hnew_sub fun _ _ _ => (hx_pos _).le
        have hstep : 1 + u * setMass x B ≤ setMass x (openBall D Finset.univ i (r' + 2)) := by
          linarith only [hx_eq w, hw_le, hsplit_w, hnew_le, hsplit_next]
        have hm := mul_le_mul_of_nonneg_left hprev hu_pos.le
        have hsum_shift : 1 + u * (∑ j ∈ Finset.Icc 0 r', u ^ j) =
            ∑ j ∈ Finset.Icc 0 (r' + 1), u ^ j := by
          rw [Finset.mul_sum]
          have hI : Finset.Icc 0 (r' + 1) = insert 0 (Finset.Icc 1 (r' + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), pow_zero]
          congr 1
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨k - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro j _; rw [pow_succ']
        have halg : 1 + u * ((∑ j ∈ Finset.Icc 0 r', u ^ j) - u ^ r' * (x i / (q : ℝ))) =
            (∑ j ∈ Finset.Icc 0 (r' + 1), u ^ j) - u ^ (r' + 1) * (x i / (q : ℝ)) := by
          rw [mul_sub, ← add_sub_assoc, hsum_shift]; simp only [pow_succ']; ring
        have hsimp1 : (r' + 1) - 1 = r' := by omega
        have hsimp2 : (r' + 2) - 1 = r' + 1 := by omega
        rw [hsimp1] at hm; rw [hsimp2]
        linarith only [hstep, hm, halg]
  have hB := hball_ge (q - 1) (by omega) le_rfl
  rw [show (q - 1) - 1 = q - 2 by omega] at hB
  have hI_split : ∑ j ∈ Finset.Icc 0 (q - 2), u ^ j = 1 + ∑ j ∈ Finset.Icc 1 (q - 2), u ^ j := by
    have hI : Finset.Icc 0 (q - 2) = insert 0 (Finset.Icc 1 (q - 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), pow_zero]
  rw [hI_split] at hB
  have hsplit : setMass x (openBall D Finset.univ i (q - 1)) =
      outMass D x i + setMass x (openBall D Finset.univ i (q - 1) \ D.out i) := by
    unfold outMass setMass
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (out_sub_openBall D hq i)]
  have hgap_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := x) (openBall_sdiff_out_sub_gap D hQF i)
    fun _ _ _ => (hx_pos _).le
  change setMass x (openBall D Finset.univ i (q - 1) \ D.out i) ≤ gapMass D x i at hgap_ge
  have hrow := hx_eq i
  have hlin : (∑ j ∈ Finset.Icc 1 (q - 2), u ^ j) + (1 - u ^ (q - 2)) * (x i / (q : ℝ)) =
      (1 + (∑ j ∈ Finset.Icc 1 (q - 2), u ^ j) - u ^ (q - 2) * (x i / (q : ℝ))) -
      (1 - x i / (q : ℝ)) := by ring
  linarith only [hB, hsplit, hgap_ge, hrow, hlin]

/-- Specialization of Lemma 5 at `q = 3, u = 8/13`: `g_i ≥ (8 + 5 p_i) / 39` in original `p`-units. -/
theorem gap_lower_bound_q3 (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq 3 D p)
    (hpred : ∀ i, (D.inn i).Nonempty) (i : V) :
    (8 + 5 * p i) / 39 ≤ gapMass D p i := by
  let x : V → ℝ := fun j => 3 * p j
  have hx_pos : ∀ j, 0 < x j := fun j => by dsimp only [x]; linarith only [hp_pos j]
  have hx_eq : ∀ j, x j / (3 : ℝ) + outMass D x j = 1 := fun j => by
    have h := hBp j
    unfold outMass at h ⊢
    simp only [x, ← Finset.mul_sum]; norm_num at h ⊢; linarith only [h]
  have hx_lt1 : ∀ j, x j < 1 := fun j => by
    obtain ⟨w, hw⟩ := hpred j
    have hrow := hBp w
    have hle : p j ≤ outMass D p w :=
      Finset.single_le_sum (f := p) (fun _ _ => (hp_pos _).le) (mem_inn.mp hw)
    dsimp only [x]; norm_num at hrow; linarith only [hrow, hle, hp_pos w]
  have hG := opposite_radii_gap_lower_bound (q := 3) le_rfl D hQF hx_pos hx_eq hx_lt1
    (u := 8 / 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i
  have hI : ∑ j ∈ Finset.Icc 1 (3 - 2), ((8 : ℝ) / 13) ^ j = 8 / 13 := by norm_num
  have hG_eq : gapMass D x i = 3 * gapMass D p i := by
    unfold gapMass; simp only [x, ← Finset.mul_sum]
  rw [hI, hG_eq] at hG
  dsimp only [x] at hG
  norm_num at hG
  linarith only [hG]

end OppositeRadii

/-! ### 4. Theorem 6: Principal-form PD criterion, dominating source at `q = 3`, stationary bound `(18)` -/

section Theorem6

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Turn 15 Theorem 6.1 (eq. `(17)`):**
If `∑_{i ∈ S} (h x_i) / (2 G_i + h x_i) < 1` (with `x_i = q p_i, G_i = q g_i`),
then the symmetric `A2` quadratic form `Q_p` is strictly positive definite on every nonzero vector
supported in `S`. -/
theorem A2_principal_PD_of_sum_lt_one {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (S : Finset V)
    (hG_pos : ∀ i ∈ S, 0 < gapMass D p i)
    (hsum : ∑ i ∈ S, (((q : ℝ) - 2) * p i) / (2 * gapMass D p i + ((q : ℝ) - 2) * p i) < 1)
    {v : V → ℝ} (hsupp : ∀ i, i ∉ S → v i = 0) (hne : ∃ i ∈ S, v i ≠ 0) :
    0 < q2Form q D p v := by
  have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [this]
  let u : V → ℝ := fun i => |v i|
  have hu_nn : ∀ i, 0 ≤ u i := fun _ => abs_nonneg _
  have hu_supp : ∀ i, i ∉ S → u i = 0 := fun i hi => by simp [u, hsupp i hi]
  have hle_abs : q2Form q D p u ≤ q2Form q D p v := by
    unfold q2Form
    have h1 : ∀ i : V, (u i) ^ 2 = (v i) ^ 2 := fun i => sq_abs (v i)
    simp_rw [h1]
    have h2 : ∑ i : V, v i * ∑ j ∈ D.out i, v j ≤ ∑ i : V, u i * ∑ j ∈ D.out i, u j := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := calc v i * ∑ j ∈ D.out i, v j
          = ∑ j ∈ D.out i, v i * v j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ D.out i, |v i * v j| := Finset.sum_le_sum fun j _ => le_abs_self _
        _ = ∑ j ∈ D.out i, u i * u j := Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ = u i * ∑ j ∈ D.out i, u j := (Finset.mul_sum _ _ _).symm
      exact this
    linarith only [mul_le_mul_of_nonneg_left h2 hqm2.le]
  suffices hpos_u : 0 < q2Form q D p u from lt_of_lt_of_le hpos_u hle_abs
  -- Bound `2 * ∑_{i → j} u_i u_j ≤ (∑_S u_i)^2 - ∑_S u_i^2`.
  have h2A : 2 * (∑ i : V, u i * ∑ j ∈ D.out i, u j) ≤
      (∑ i ∈ S, u i) ^ 2 - ∑ i ∈ S, (u i) ^ 2 := by
    have hrev : ∑ i : V, u i * ∑ j ∈ D.out i, u j = ∑ j : V, u j * ∑ i ∈ D.inn j, u i := by
      have h1 : ∀ i : V, u i * ∑ j ∈ D.out i, u j = ∑ j : V, if j ∈ D.out i then u i * u j else 0 := by
        intro i; rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j; simp
      have h2 : ∀ j : V, u j * ∑ i ∈ D.inn j, u i = ∑ i : V, if j ∈ D.out i then u i * u j else 0 := by
        intro j; rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
        rw [hf]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp_rw [h1, h2]; rw [Finset.sum_comm]
    have hpair : 2 * (∑ i : V, u i * ∑ j ∈ D.out i, u j) =
        ∑ i : V, u i * (∑ j ∈ D.out i, u j + ∑ j ∈ D.inn i, u j) := by
      rw [two_mul]
      calc (∑ i : V, u i * ∑ j ∈ D.out i, u j) + ∑ i : V, u i * ∑ j ∈ D.out i, u j
          = (∑ i : V, u i * ∑ j ∈ D.out i, u j) + ∑ i : V, u i * ∑ j ∈ D.inn i, u j := by
            rw [hrev]
        _ = ∑ i : V, u i * (∑ j ∈ D.out i, u j + ∑ j ∈ D.inn i, u j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => (mul_add _ _ _).symm
    rw [hpair]
    have hS_eq : ∑ i : V, u i * (∑ j ∈ D.out i, u j + ∑ j ∈ D.inn i, u j) =
        ∑ i ∈ S, u i * (∑ j ∈ D.out i, u j + ∑ j ∈ D.inn i, u j) := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hu_supp i hi]
    rw [hS_eq]
    have hrow : ∀ i ∈ S, ∑ j ∈ D.out i, u j + ∑ j ∈ D.inn i, u j ≤ (∑ j ∈ S, u j) - u i := by
      intro i hi
      have ho_eq : ∑ j ∈ D.out i, u j = ∑ j ∈ D.out i ∩ S, u j := by
        symm; refine Finset.sum_subset Finset.inter_subset_left fun j hj hni =>
          hu_supp j fun h => hni (Finset.mem_inter.mpr ⟨hj, h⟩)
      have hi_eq : ∑ j ∈ D.inn i, u j = ∑ j ∈ D.inn i ∩ S, u j := by
        symm; refine Finset.sum_subset Finset.inter_subset_left fun j hj hni =>
          hu_supp j fun h => hni (Finset.mem_inter.mpr ⟨hj, h⟩)
      rw [ho_eq, hi_eq]
      have hdisj : Disjoint (D.out i ∩ S) (D.inn i ∩ S) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact D.oriented i j (Finset.mem_inter.mp h1).1 (mem_inn.mp (Finset.mem_inter.mp h2).1)
      have hsub : (D.out i ∩ S) ∪ (D.inn i ∩ S) ⊆ S.erase i := by
        intro j hj; rcases Finset.mem_union.mp hj with h1 | h2
        · exact Finset.mem_erase.mpr
            ⟨fun heq => D.loopless i (heq ▸ (Finset.mem_inter.mp h1).1), (Finset.mem_inter.mp h1).2⟩
        · exact Finset.mem_erase.mpr
            ⟨fun heq => by
              have hji : i ∈ D.out j := mem_inn.mp (Finset.mem_inter.mp h2).1
              rw [heq] at hji; exact D.loopless i hji,
             (Finset.mem_inter.mp h2).2⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := u) hsub fun _ _ _ => hu_nn _
      rw [Finset.sum_union hdisj] at hle
      linarith only [hle, Finset.add_sum_erase S u hi]
    calc ∑ i ∈ S, u i * (∑ j ∈ D.out i, u j + ∑ j ∈ D.inn i, u j)
        ≤ ∑ i ∈ S, u i * ((∑ j ∈ S, u j) - u i) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hu_nn i)
      _ = (∑ i ∈ S, u i) ^ 2 - ∑ i ∈ S, (u i) ^ 2 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]
  let c : V → ℝ := fun i => (2 * gapMass D p i + ((q : ℝ) - 2) * p i) / p i
  have hc_pos : ∀ i ∈ S, 0 < c i := fun i hi =>
    div_pos (by linarith only [hG_pos i hi, mul_pos hqm2 (hp_pos i)]) (hp_pos i)
  have h2Q : ∑ i ∈ S, c i * (u i) ^ 2 - ((q : ℝ) - 2) * (∑ i ∈ S, u i) ^ 2 ≤ 2 * q2Form q D p u := by
    unfold q2Form
    have h1 : ∑ i : V, (u i) ^ 2 / p i * gapMass D p i =
        ∑ i ∈ S, (u i) ^ 2 / p i * gapMass D p i := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hu_supp i hi]
    rw [h1]
    have hEq : 2 * ∑ i ∈ S, (u i) ^ 2 / p i * gapMass D p i + ((q : ℝ) - 2) * ∑ i ∈ S, (u i) ^ 2 =
        ∑ i ∈ S, c i * (u i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c]; field_simp [(hp_pos i).ne']
    have hm := mul_le_mul_of_nonneg_left h2A hqm2.le
    linarith only [hm, hEq]
  have hcs : (∑ i ∈ S, u i) ^ 2 ≤ (∑ i ∈ S, c i * (u i) ^ 2) * (∑ i ∈ S, 1 / c i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (c i) * u i)
      (fun i => 1 / Real.sqrt (c i))
    have hl : ∑ i ∈ S, (Real.sqrt (c i) * u i) * (1 / Real.sqrt (c i)) = ∑ i ∈ S, u i :=
      Finset.sum_congr rfl fun i hi => by
        have hsq : Real.sqrt (c i) ≠ 0 := (Real.sqrt_pos.mpr (hc_pos i hi)).ne'
        field_simp [hsq]
    have hr1 : ∑ i ∈ S, (Real.sqrt (c i) * u i) ^ 2 = ∑ i ∈ S, c i * (u i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [mul_pow, Real.sq_sqrt (hc_pos i hi).le]
    have hr2 : ∑ i ∈ S, (1 / Real.sqrt (c i)) ^ 2 = ∑ i ∈ S, 1 / c i :=
      Finset.sum_congr rfl fun i hi => by
        rw [div_pow, one_pow, Real.sq_sqrt (hc_pos i hi).le]
    rwa [hl, hr1, hr2] at h
  have hsum_eq : ((q : ℝ) - 2) * ∑ i ∈ S, 1 / c i =
      ∑ i ∈ S, (((q : ℝ) - 2) * p i) / (2 * gapMass D p i + ((q : ℝ) - 2) * p i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [c]
    have hd : 2 * gapMass D p i + ((q : ℝ) - 2) * p i ≠ 0 :=
      (add_pos (mul_pos (by norm_num) (hG_pos i hi)) (mul_pos hqm2 (hp_pos i))).ne'
    field_simp [(hp_pos i).ne', hd]
  obtain ⟨i0, hi0S, hvi0⟩ := hne
  have hcu_pos : 0 < ∑ i ∈ S, c i * (u i) ^ 2 :=
    lt_of_lt_of_le (mul_pos (hc_pos i0 hi0S) (sq_pos_of_pos (abs_pos.mpr hvi0)))
      (Finset.single_le_sum (f := fun i => c i * (u i) ^ 2)
        (fun i hi => mul_nonneg (hc_pos i hi).le (sq_nonneg _)) hi0S)
  have hlt : ((q : ℝ) - 2) * (∑ i ∈ S, u i) ^ 2 < ∑ i ∈ S, c i * (u i) ^ 2 := by
    calc ((q : ℝ) - 2) * (∑ i ∈ S, u i) ^ 2
        ≤ ((q : ℝ) - 2) * ((∑ i ∈ S, c i * (u i) ^ 2) * ∑ i ∈ S, 1 / c i) :=
          mul_le_mul_of_nonneg_left hcs hqm2.le
      _ = (∑ i ∈ S, c i * (u i) ^ 2) * (((q : ℝ) - 2) * ∑ i ∈ S, 1 / c i) := by ring
      _ < (∑ i ∈ S, c i * (u i) ^ 2) * 1 := by
          rw [hsum_eq]; exact mul_lt_mul_of_pos_left hsum hcu_pos
      _ = ∑ i ∈ S, c i * (u i) ^ 2 := mul_one _
  linarith only [h2Q, hlt]

/-- **Turn 15 Theorem 6.1 (dominating-source corollary at `q = 3`):**
Every subset `S` with a dominating source `s ∈ S` (hitting all of `S \ {s}`) has strictly
positive definite `A2` principal form on all nonzero vectors supported in `S`. -/
theorem A2_principal_PD_dominating_source_q3 (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq 3 D p)
    (hpred : ∀ i, (D.inn i).Nonempty)
    {S : Finset V} {s : V} (hs : s ∈ S) (hdom : S.erase s ⊆ D.out s)
    {v : V → ℝ} (hsupp : ∀ i, i ∉ S → v i = 0) (hne : ∃ i ∈ S, v i ≠ 0) :
    0 < q2Form 3 D p v := by
  have hg : ∀ i : V, (8 + 5 * p i) / 39 ≤ gapMass D p i :=
    gap_lower_bound_q3 D hQF hp_pos hBp hpred
  have hg_pos : ∀ i ∈ S, 0 < gapMass D p i := fun i _ =>
    lt_of_lt_of_le (by linarith only [hp_pos i]) (hg i)
  refine A2_principal_PD_of_sum_lt_one (q := 3) le_rfl D hp_pos S hg_pos ?_ hsupp hne
  set a : ℝ := p s
  have ha_pos : 0 < a := hp_pos s
  have h1_term : (((3 : ℕ) : ℝ) - 2) * p s / (2 * gapMass D p s + (((3 : ℕ) : ℝ) - 2) * p s) ≤
      39 * a / (16 + 49 * a) := by
    have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    rw [h3, one_mul]
    have hden_le : (16 + 49 * a) / 39 ≤ 2 * gapMass D p s + a := by
      linarith only [hg s]
    have hd_pos : 0 < (16 + 49 * a) / 39 := by linarith only [ha_pos]
    calc a / (2 * gapMass D p s + a)
        ≤ a / ((16 + 49 * a) / 39) := div_le_div_of_nonneg_left ha_pos.le hd_pos hden_le
      _ = 39 * a / (16 + 49 * a) := by field_simp [show 16 + 49 * a ≠ 0 by linarith only [ha_pos]]
  have hrest_term : ∑ i ∈ S.erase s,
        (((3 : ℕ) : ℝ) - 2) * p i / (2 * gapMass D p i + (((3 : ℕ) : ℝ) - 2) * p i) ≤
      13 * (1 - a) / 16 := by
    have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    have hpt : ∀ i ∈ S.erase s,
        (((3 : ℕ) : ℝ) - 2) * p i / (2 * gapMass D p i + (((3 : ℕ) : ℝ) - 2) * p i) ≤
        39 / 16 * p i := fun i _ => by
      rw [h3, one_mul]
      have hden_le : 16 / 39 ≤ 2 * gapMass D p i + p i := by linarith only [hg i, hp_pos i]
      calc p i / (2 * gapMass D p i + p i)
          ≤ p i / (16 / 39) := div_le_div_of_nonneg_left (hp_pos i).le (by norm_num) hden_le
        _ = 39 / 16 * p i := by ring
    have hsum_er : ∑ i ∈ S.erase s, p i ≤ (1 - a) / 3 := by
      have h1 : ∑ i ∈ S.erase s, p i ≤ outMass D p s :=
        Finset.sum_le_sum_of_subset_of_nonneg hdom fun _ _ _ => (hp_pos _).le
      have hrow := hBp s
      change a + ((3 : ℕ) : ℝ) * outMass D p s = 1 at hrow
      norm_num at hrow; linarith only [h1, hrow]
    calc ∑ i ∈ S.erase s, (((3 : ℕ) : ℝ) - 2) * p i / (2 * gapMass D p i + (((3 : ℕ) : ℝ) - 2) * p i)
        ≤ ∑ i ∈ S.erase s, 39 / 16 * p i := Finset.sum_le_sum hpt
      _ = 39 / 16 * ∑ i ∈ S.erase s, p i := (Finset.mul_sum _ _ _).symm
      _ ≤ 39 / 16 * ((1 - a) / 3) := mul_le_mul_of_nonneg_left hsum_er (by norm_num)
      _ = 13 * (1 - a) / 16 := by ring
  rw [← Finset.add_sum_erase S _ hs]
  have hpoly : 39 * a / (16 + 49 * a) + 13 * (1 - a) / 16 < 1 := by
    have hd : 0 < 16 * (16 + 49 * a) := by linarith only [ha_pos]
    have hdiff : 1 - (39 * a / (16 + 49 * a) + 13 * (1 - a) / 16) =
        (48 - 269 * a + 637 * a ^ 2) / (16 * (16 + 49 * a)) := by
      field_simp [show 16 + 49 * a ≠ 0 by linarith only [ha_pos]]; ring
    have hnum_pos : 0 < 48 - 269 * a + 637 * a ^ 2 := by
      nlinarith [sq_nonneg (a - 269 / 1274)]
    have : 0 < 1 - (39 * a / (16 + 49 * a) + 13 * (1 - a) / 16) := by
      rw [hdiff]; exact div_pos hnum_pos hd
    linarith only [this]
  linarith only [h1_term, hrest_term, hpoly]

omit [DecidableEq V] in
/-- **Turn 15 Theorem 6.4 (eq. `(18)`):**
For any matrix `K` with `0 ≤ K_{ij}`, `K_{ij} + K_{ji} ≤ 1`, `K w = 1`, `w > 0`, `W = ∑ w`,
and stationary distribution `π ≥ 0`, `∑ π = 1`, `(K diag w)ᵀ π = π`:
`q M = W - q + 1 - wᵀ K π ≥ 1/2 + (2 - √3)(W - 1) - (q - 1)`. -/
theorem stationary_lower_bound_18 {q : ℕ} (K : V → V → ℝ)
    (hK_nn : ∀ i j, 0 ≤ K i j) (hK_sym : ∀ i j, K i j + K j i ≤ 1)
    {w π : V → ℝ} (hw_pos : ∀ i, 0 < w i) (hπ_nn : ∀ i, 0 ≤ π i)
    (hKw : ∀ i, ∑ j : V, K i j * w j = 1)
    (hπ_stat : ∀ j, w j * ∑ i : V, K i j * π i = π j)
    (hπ_sum : ∑ i : V, π i = 1) :
    let W := ∑ i : V, w i
    (1 : ℝ) / 2 + (2 - Real.sqrt 3) * (W - 1) - ((q : ℝ) - 1) ≤
      W - (q : ℝ) + 1 - ∑ i : V, w i * ∑ j : V, K i j * π j := by
  intro W
  have hK_le1 : ∀ i j, K i j ≤ 1 := fun i j => by linarith only [hK_sym i j, hK_nn j i]
  have hπ_le_w : ∀ j, π j ≤ w j := fun j => by
    have h1 : ∑ i : V, K i j * π i ≤ 1 := by
      calc ∑ i : V, K i j * π i
          ≤ ∑ i : V, 1 * π i := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hK_le1 i j) (hπ_nn i)
        _ = 1 := by simp [hπ_sum]
    have := mul_le_mul_of_nonneg_left h1 (hw_pos j).le
    rw [hπ_stat j, mul_one] at this; exact this
  have hKπ_le : ∀ i, ∑ j : V, K i j * π j ≤ Real.sqrt 3 - 1 := fun i => by
    set α : ℝ := ∑ j : V, K i j * π j
    have hα_nn : 0 ≤ α := Finset.sum_nonneg fun j _ => mul_nonneg (hK_nn i j) (hπ_nn j)
    let t : V → ℝ := fun j => π j * K i j
    have ht_nn : ∀ j, 0 ≤ t j := fun j => mul_nonneg (hπ_nn j) (hK_nn i j)
    have ht_sum : ∑ j : V, t j = α := Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h1mα : α ^ 2 / 2 ≤ 1 - α := by
      have hid : ∑ j : V, ∑ k : V, π j * (1 - K j k) * (w k * K i k) = 1 - α := by
        have hpt : ∀ j k : V, π j * (1 - K j k) * (w k * K i k) =
            π j * (w k * K i k) - (K j k * π j) * w k * K i k := fun _ _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib]
        have hs1 : ∑ j : V, ∑ k : V, π j * (w k * K i k) = 1 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hπ_sum, one_mul]
          have : ∑ k : V, w k * K i k = ∑ k : V, K i k * w k :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [this, hKw i]
        have hs2 : ∑ j : V, ∑ k : V, (K j k * π j) * w k * K i k = α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have := hπ_stat k
          calc (∑ j : V, K j k * π j) * w k * K i k
              = (w k * ∑ j : V, K j k * π j) * K i k := by ring
            _ = π k * K i k := by rw [this]
            _ = K i k * π k := mul_comm _ _
        rw [hs1, hs2]
      have hge_t : ∑ j : V, ∑ k : V, t j * (1 - K j k) * t k ≤
          ∑ j : V, ∑ k : V, π j * (1 - K j k) * (w k * K i k) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
          have h1K : 0 ≤ 1 - K j k := by linarith only [hK_le1 j k]
          have htj : t j ≤ π j := by
            have := mul_le_mul_of_nonneg_left (hK_le1 i j) (hπ_nn j); simpa [t] using this
          have htk : t k ≤ w k * K i k := mul_le_mul_of_nonneg_right (hπ_le_w k) (hK_nn i k)
          have h1 := mul_le_mul_of_nonneg_right htj h1K
          exact mul_le_mul h1 htk (ht_nn k) (mul_nonneg (hπ_nn j) h1K)
      have htKt : 2 * ∑ j : V, ∑ k : V, t j * K j k * t k ≤ α ^ 2 := by
        have hsw : ∑ j : V, ∑ k : V, t j * K j k * t k = ∑ j : V, ∑ k : V, t j * K k j * t k := by
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        calc 2 * ∑ j : V, ∑ k : V, t j * K j k * t k
            = ∑ j : V, ∑ k : V, t j * t k * (K j k + K k j) := by
              rw [two_mul]; conv_lhs => arg 2; rw [hsw]
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ∑ j : V, ∑ k : V, t j * t k * 1 :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hK_sym j k) (mul_nonneg (ht_nn j) (ht_nn k))
          _ = α ^ 2 := by
              simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, ht_sum, sq]
      have hexp : ∑ j : V, ∑ k : V, t j * (1 - K j k) * t k =
          α ^ 2 - ∑ j : V, ∑ k : V, t j * K j k * t k := by
        have hpt : ∀ j k : V, t j * (1 - K j k) * t k = t j * t k - t j * K j k * t k :=
          fun _ _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ht_sum, sq]
      linarith only [hid, hge_t, htKt, hexp]
    have hsq : (α + 1) ^ 2 ≤ 3 := by linarith only [h1mα]
    have hle : α + 1 ≤ Real.sqrt 3 := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith only [hα_nn])] at this
    linarith only [hle]
  have hπKπ : ∑ i : V, π i * ∑ j : V, K i j * π j ≤ 1 / 2 := by
    have hsw : ∑ i : V, ∑ j : V, π i * K i j * π j = ∑ i : V, ∑ j : V, π i * K j i * π j := by
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : 2 * ∑ i : V, π i * ∑ j : V, K i j * π j ≤ 1 := by
      have hre : ∑ i : V, π i * ∑ j : V, K i j * π j = ∑ i : V, ∑ j : V, π i * K i j * π j :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hre, two_mul]; conv_lhs => arg 2; rw [hsw]
      simp_rw [← Finset.sum_add_distrib]
      calc ∑ i : V, ∑ j : V, (π i * K i j * π j + π i * K j i * π j)
          = ∑ i : V, ∑ j : V, π i * π j * (K i j + K j i) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : V, ∑ j : V, π i * π j * 1 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hK_sym i j) (mul_nonneg (hπ_nn i) (hπ_nn j))
        _ = 1 := by simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hπ_sum, mul_one]
    linarith only [h2]
  have hwKπ : ∑ i : V, w i * ∑ j : V, K i j * π j ≤
      1 / 2 + (Real.sqrt 3 - 1) * (W - 1) := by
    have hsplit : ∑ i : V, w i * ∑ j : V, K i j * π j =
        (∑ i : V, π i * ∑ j : V, K i j * π j) +
        ∑ i : V, (w i - π i) * ∑ j : V, K i j * π j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrem : ∑ i : V, (w i - π i) * ∑ j : V, K i j * π j ≤ (Real.sqrt 3 - 1) * (W - 1) := by
      calc ∑ i : V, (w i - π i) * ∑ j : V, K i j * π j
          ≤ ∑ i : V, (w i - π i) * (Real.sqrt 3 - 1) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hKπ_le i) (sub_nonneg.mpr (hπ_le_w i))
        _ = (∑ i : V, (w i - π i)) * (Real.sqrt 3 - 1) := (Finset.sum_mul _ _ _).symm
        _ = (Real.sqrt 3 - 1) * (W - 1) := by
            rw [Finset.sum_sub_distrib, hπ_sum]; ring
    linarith only [hsplit, hπKπ, hrem]
  linarith only [hwKπ]

end Theorem6

/-! ### 5. Theorem 7: Unconditional Acyclic Single-Cut Theorem at `q = 3` -/

section AcyclicCutQ3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Clean version with `0 ≤ m`. -/
private lemma fiber_sq_plus_gap_ge_nonneg (D : OrientedDigraph V) {p : V → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (ord : V → ℕ) {m : ℝ} (hm : 0 ≤ m) (C : Finset V)
    (hord : ∀ u ∈ C, ∀ v ∈ C, v ∈ D.out u → ord u < ord v)
    (hdeg : ∀ i ∈ C, setMass p (D.out i ∩ C) ≤ m) :
    (max 0 (setMass p C - m)) ^ 2 ≤ (∑ i ∈ C, (p i) ^ 2) + gapMass2 D p C := by
  suffices h : ∀ n : ℕ, ∀ C : Finset V, C.card ≤ n →
      (∀ u ∈ C, ∀ v ∈ C, v ∈ D.out u → ord u < ord v) →
      (∀ i ∈ C, setMass p (D.out i ∩ C) ≤ m) →
      (max 0 (setMass p C - m)) ^ 2 ≤ (∑ i ∈ C, (p i) ^ 2) + gapMass2 D p C from
    h C.card C le_rfl hord hdeg
  intro n
  induction n with
  | zero =>
    intro C hcard _ _
    have h0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0
    simp [setMass, gapMass2]; exact hm
  | succ n ih =>
    intro C hcard hord hdeg
    by_cases hCne : C.Nonempty
    · obtain ⟨u, huC, hu_min⟩ := Finset.exists_min_image C ord hCne
      let C' := C.erase u
      have hC'_card : C'.card ≤ n := by
        have hpos : 0 < C.card := Finset.card_pos.mpr hCne
        change (C.erase u).card ≤ n
        rw [Finset.card_erase_of_mem huC]; omega
      have hC'_sub : C' ⊆ C := Finset.erase_subset u C
      have hih := ih C' hC'_card
        (fun a ha b hb hab => hord a (hC'_sub ha) b (hC'_sub hb) hab)
        (fun i hi => le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.inter_subset_inter Subset.rfl hC'_sub) fun _ _ _ => hp_nn _)
          (hdeg i (hC'_sub hi)))
      have hno_in_u : ∀ v ∈ C', u ∉ D.out v := fun v hv hvu =>
        not_lt_of_ge (hu_min v (hC'_sub hv)) (hord v (hC'_sub hv) u huC hvu)
      have hgap_u : setMass p (D.gapSet u ∩ C') = setMass p C' - setMass p (D.out u ∩ C') := by
        have hmem_gap : ∀ w, w ∈ D.gapSet u ↔ D.gap u w := fun w => by
          simp [OrientedDigraph.gapSet]
        have hpart : C' = (D.out u ∩ C') ∪ (D.gapSet u ∩ C') := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter, hmem_gap]
          constructor
          · intro hv
            by_cases ho : v ∈ D.out u
            · exact Or.inl ⟨ho, hv⟩
            · exact Or.inr ⟨⟨fun h => (Finset.mem_erase.mp hv).1 h.symm, ho, hno_in_u v hv⟩, hv⟩
          · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
        have hdisj : Disjoint (D.out u ∩ C') (D.gapSet u ∩ C') := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2.2.1 (Finset.mem_inter.mp h1).1
        unfold setMass
        have hsum_eq : ∑ v ∈ C', p v = (∑ v ∈ D.out u ∩ C', p v) + ∑ v ∈ D.gapSet u ∩ C', p v := by
          calc ∑ v ∈ C', p v = ∑ v ∈ (D.out u ∩ C') ∪ (D.gapSet u ∩ C'), p v := by rw [← hpart]
            _ = _ := Finset.sum_union hdisj
        linarith only [hsum_eq]
      have hgap_split : gapMass2 D p C = gapMass2 D p C' + 2 * p u * setMass p (D.gapSet u ∩ C') := by
        unfold gapMass2
        rw [← Finset.add_sum_erase C _ huC]
        have hu_eq : D.gapSet u ∩ C = D.gapSet u ∩ C' := by
          ext v; simp only [Finset.mem_inter, C', Finset.mem_erase]
          exact ⟨fun ⟨hg, hv⟩ => ⟨hg, (Finset.mem_filter.mp hg).2.1.symm, hv⟩,
                 fun ⟨hg, _, hv⟩ => ⟨hg, hv⟩⟩
        have hv_eq : ∀ v ∈ C', ∑ j ∈ D.gapSet v ∩ C, p j =
            (∑ j ∈ D.gapSet v ∩ C', p j) + (if u ∈ D.gapSet v then p u else 0) := fun v _ => by
          by_cases hvu : u ∈ D.gapSet v
          · have hset : D.gapSet v ∩ C = insert u (D.gapSet v ∩ C') := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert, C', Finset.mem_erase]
              constructor
              · rintro ⟨hg, hw⟩; by_cases hwu : w = u
                · exact Or.inl hwu
                · exact Or.inr ⟨hg, hwu, hw⟩
              · rintro (rfl | ⟨hg, _, hw⟩)
                · exact ⟨hvu, huC⟩
                · exact ⟨hg, hw⟩
            rw [hset, Finset.sum_insert (by simp [C']), ite_eq_left hvu]; ring
          · have hset : D.gapSet v ∩ C = D.gapSet v ∩ C' := by
              ext w; simp only [Finset.mem_inter, C', Finset.mem_erase]
              exact ⟨fun ⟨hg, hw⟩ => ⟨hg, fun hwu => hvu (hwu ▸ hg), hw⟩,
                     fun ⟨hg, _, hw⟩ => ⟨hg, hw⟩⟩
            rw [hset, ite_eq_right hvu]; ring
        have hcross : ∑ v ∈ C', p v * (if u ∈ D.gapSet v then p u else 0) =
            p u * setMass p (D.gapSet u ∩ C') := by
          unfold setMass; rw [Finset.mul_sum]
          have hpt : ∀ v ∈ C', p v * (if u ∈ D.gapSet v then p u else 0) =
              if v ∈ D.gapSet u then p u * p v else 0 := fun v _ => by
            have hiff : u ∈ D.gapSet v ↔ v ∈ D.gapSet u := by
              simp only [OrientedDigraph.gapSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨OrientedDigraph.gap_symm, OrientedDigraph.gap_symm⟩
            by_cases h : v ∈ D.gapSet u
            · simp [h, hiff.mpr h, mul_comm]
            · simp [h, mt hiff.mp h]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
          congr 1; ext v; simp [and_comm]
        rw [hu_eq]
        have hsum_er : ∑ v ∈ C', p v * ∑ j ∈ D.gapSet v ∩ C, p j =
            gapMass2 D p C' + p u * setMass p (D.gapSet u ∩ C') := by
          calc ∑ v ∈ C', p v * ∑ j ∈ D.gapSet v ∩ C, p j
              = ∑ v ∈ C', p v * ((∑ j ∈ D.gapSet v ∩ C', p j) + if u ∈ D.gapSet v then p u else 0) :=
                Finset.sum_congr rfl fun v hv => by rw [hv_eq v hv]
            _ = _ := by
                simp_rw [mul_add, Finset.sum_add_distrib, hcross]; rfl
        rw [hsum_er]
        unfold gapMass2
        change p u * setMass p (D.gapSet u ∩ C') +
            ((∑ x ∈ C', p x * ∑ j ∈ D.gapSet x ∩ C', p j) + p u * setMass p (D.gapSet u ∩ C')) = _
        ring
      have hsq_split : ∑ i ∈ C, (p i) ^ 2 = (∑ i ∈ C', (p i) ^ 2) + (p u) ^ 2 := by
        rw [← Finset.add_sum_erase C _ huC, add_comm]
      have hmass_split : setMass p C = setMass p C' + p u := by
        unfold setMass; rw [← Finset.add_sum_erase C _ huC, add_comm]
      have hd_le_m : setMass p (D.out u ∩ C') ≤ m :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.inter_subset_inter Subset.rfl hC'_sub) fun _ _ _ => hp_nn _) (hdeg u huC)
      have hd_le_a' : setMass p (D.out u ∩ C') ≤ setMass p C' :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hp_nn _
      have hgap_ge : max 0 (setMass p C' - m) ≤ setMass p (D.gapSet u ∩ C') := by
        rw [hgap_u]
        exact max_le (by linarith only [hd_le_a']) (by linarith only [hd_le_m])
      set z : ℝ := max 0 (setMass p C' - m)
      have hz_nn : 0 ≤ z := le_max_left _ _
      have hstep_sq : (max 0 (setMass p C - m)) ^ 2 ≤ (z + p u) ^ 2 := by
        refine pow_le_pow_left₀ (le_max_left _ _) ?_ 2
        rw [hmass_split]
        exact max_le (add_nonneg hz_nn (hp_nn u)) (by linarith only [le_max_right 0 (setMass p C' - m)])
      have hmul : 2 * p u * z ≤ 2 * p u * setMass p (D.gapSet u ∩ C') :=
        mul_le_mul_of_nonneg_left hgap_ge (by linarith only [hp_nn u])
      rw [hsq_split, hgap_split]
      linarith only [hstep_sq, hih, hmul, show (z + p u) ^ 2 = z ^ 2 + (p u) ^ 2 + 2 * p u * z by ring]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne]
      simp [setMass, gapMass2]; exact hm

/-- **Turn 15 Theorem 7 (Unconditional Acyclic Single-Cut Theorem at `q = 3`):**
For EVERY triangle-free (`3`-free) oriented graph with positive right equalizer `B p = 1`
(and every vertex having an in-neighbor, e.g., strongly connected) and EVERY nonempty acyclic
subset `S` (witnessed by a topological ordering `ord : V → ℕ`), `C(S) > 0`! -/
theorem acyclic_single_cut_pos_q3 (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq 3 D p)
    (hpred : ∀ i, (D.inn i).Nonempty)
    {S : Finset V} (hS : S.Nonempty)
    (ord : V → ℕ) (hord_inj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ord u ≠ ord v)
    (hord : ∀ u ∈ S, ∀ v ∈ S, v ∈ D.out u → ord u < ord v) :
    0 < cutC 3 D p S := by
  classical
  set α : ℝ := 9 / 20
  let B : V → ℝ := fun i => (8 + 5 * p i) / 39
  let d : V → ℝ := fun i => setMass p (D.out i ∩ S)
  let ℓ : V → ℝ := fun i => setMass p (S.filter fun u => ord u < ord i ∧ D.gap u i)
  have hB_ge : ∀ i : V, B i ≤ gapMass D p i := gap_lower_bound_q3 D hQF hp_pos hBp hpred
  have hB_pos : ∀ i : V, 0 < B i := fun i => by dsimp only [B]; linarith only [hp_pos i]
  have hp_lt_third : ∀ i : V, p i < 1 / 3 := fun i => by
    obtain ⟨w, hw⟩ := hpred i
    have hrow := hBp w; norm_num at hrow
    have hle : p i ≤ outMass D p w :=
      Finset.single_le_sum (f := p) (fun _ _ => (hp_pos _).le) (mem_inn.mp hw)
    linarith only [hrow, hle, hp_pos w]
  -- Choose last internal successor `σ i ∈ O_i ∩ S` for each nonsink `i ∈ S`.
  let isNonSink : V → Prop := fun i => (D.out i ∩ S).Nonempty
  have hchoice : ∀ i : V, isNonSink i → ∃ j ∈ D.out i ∩ S, ∀ w ∈ D.out i ∩ S, ord w ≤ ord j :=
    fun i hi => Finset.exists_max_image (D.out i ∩ S) ord hi
  let σ : V → V := fun i => if h : isNonSink i then (hchoice i h).choose else i
  have hσ_mem : ∀ i, isNonSink i → σ i ∈ D.out i ∩ S := fun i h => by
    dsimp only [σ]; rw [dite_eq_left h]; exact (hchoice i h).choose_spec.1
  have hσ_max : ∀ i, isNonSink i → ∀ w ∈ D.out i ∩ S, ord w ≤ ord (σ i) := fun i h => by
    dsimp only [σ]; rw [dite_eq_left h]; exact (hchoice i h).choose_spec.2
  -- Turn 15 eq. (19) and (20) for every `i ∈ S`.
  have h19 : ∀ i ∈ S, ∀ h : isNonSink i, ℓ i + (p i - p (σ i)) / 3 ≤ gapMass D p i - d i := by
    intro i hi hns
    set j := σ i
    have hj_out : j ∈ D.out i := (Finset.mem_inter.mp (hσ_mem i hns)).1
    have hj_S : j ∈ S := (Finset.mem_inter.mp (hσ_mem i hns)).2
    have hsub1 : D.out j \ D.out i ⊆ D.gapSet i := qFree_three_out_sdiff_sub_gap hQF hj_out
    have hdisj : Disjoint (S.filter fun u => ord u < ord i ∧ D.gap u i) (D.out j \ D.out i) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have hwS : w ∈ S := (Finset.mem_filter.mp h1).1
      have hw_lt : ord w < ord i := (Finset.mem_filter.mp h1).2.1
      have hjw : w ∈ D.out j := (Finset.mem_sdiff.mp h2).1
      have hlt1 := hord i hi j hj_S hj_out
      have hlt2 := hord j hj_S w hwS hjw
      omega
    have hsub2 : (S.filter fun u => ord u < ord i ∧ D.gap u i) ∪ (D.out j \ D.out i) ⊆ D.gapSet i := by
      intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
      · exact Finset.mem_filter.mpr ⟨mem_univ w, OrientedDigraph.gap_symm (Finset.mem_filter.mp h1).2.2⟩
      · exact hsub1 h2
    have hgap_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub2 fun _ _ _ => (hp_pos _).le
    rw [Finset.sum_union hdisj] at hgap_ge
    have hov_le : setMass p (D.out j ∩ D.out i) ≤ outMass D p i - d i := by
      have hsub_ov : D.out j ∩ D.out i ⊆ D.out i \ S := by
        intro w hw; refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hwS => ?_⟩
        have hlt1 := hord j hj_S w hwS (Finset.mem_inter.mp hw).1
        have hle2 := hσ_max i hns w (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hwS⟩)
        change ord w ≤ ord j at hle2
        omega
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub_ov fun _ _ _ => (hp_pos _).le
      have h2 : outMass D p i = d i + setMass p (D.out i \ S) := by
        unfold outMass setMass d
        exact (sum_inter_add_sdiff (D.out i) S p).symm
      unfold setMass at h2 ⊢
      linarith only [h1, h2]
    have hsplit_j : outMass D p j = setMass p (D.out j ∩ D.out i) + setMass p (D.out j \ D.out i) := by
      unfold outMass setMass
      exact (sum_inter_add_sdiff (D.out j) (D.out i) p).symm
    have hrow_i := hBp i; have hrow_j := hBp j; norm_num at hrow_i hrow_j
    change ℓ i + setMass p (D.out j \ D.out i) ≤ gapMass D p i at hgap_ge
    linarith only [hgap_ge, hov_le, hsplit_j, hrow_i, hrow_j]
  have h20 : ∀ i ∈ S, α * ℓ i + (1 - α) * max 0 (B i - d i) -
      (if isNonSink i then max 0 (p (σ i) - p i) / 3 else 0) ≤ gapMass D p i - d i := by
    intro i hi
    by_cases hns : isNonSink i
    · rw [ite_eq_left hns]
      have h1 := h19 i hi hns
      have h2 : B i - d i ≤ gapMass D p i - d i := by linarith only [hB_ge i]
      by_cases hBd : 0 ≤ B i - d i
      · rw [max_eq_right hBd]
        have hch : max 0 (p (σ i) - p i) ≥ p (σ i) - p i := le_max_right _ _
        have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ α))
          (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 - α))
        have hα1 : α * (gapMass D p i - d i) + (1 - α) * (gapMass D p i - d i) = gapMass D p i - d i := by ring
        rw [hα1] at hcomb
        have hc : 0 ≤ α * (max 0 (p (σ i) - p i) / 3) := mul_nonneg (by norm_num) (div_nonneg (le_max_left _ _) (by norm_num))
        linarith only [hcomb, hch, hc, show α ≤ 1 by norm_num]
      · rw [max_eq_left (not_le.mp hBd).le]
        have hℓ_nn : 0 ≤ ℓ i := Finset.sum_nonneg fun _ _ => (hp_pos _).le
        have hch : max 0 (p (σ i) - p i) ≥ p (σ i) - p i := le_max_right _ _
        linarith only [h1, hℓ_nn, hch, show (0 : ℝ) ≤ α by norm_num, show α ≤ 1 by norm_num]
    · rw [ite_eq_right hns]
      have hd0 : d i = 0 := by
        simp [d, setMass, Finset.not_nonempty_iff_eq_empty.mp hns]
      rw [hd0, sub_zero, sub_zero, max_eq_right (hB_pos i).le]
      have hℓ_le : ℓ i ≤ gapMass D p i :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun u hu =>
          Finset.mem_filter.mpr ⟨mem_univ u, OrientedDigraph.gap_symm (Finset.mem_filter.mp hu).2.2⟩) fun _ _ _ => (hp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left hℓ_le (by norm_num : (0 : ℝ) ≤ α),
        mul_le_mul_of_nonneg_left (hB_ge i) (by norm_num : (0 : ℝ) ≤ 1 - α)]
  -- Fiber decomposition: `C_j = {i ∈ S | isNonSink i ∧ σ i = j}`.
  let fib : V → Finset V := fun j => S.filter fun i => isNonSink i ∧ σ i = j
  let L : V → ℝ := fun j =>
    (∑ i ∈ fib j, p i * max 0 (p j - p i) / 3) - α * unordGap D p (fib j)
  -- Key packing bound on earlier gaps: `∑_{i ∈ S} p_i ℓ_i ≥ ∑_{j ∈ S} (f(C_j) + p(C_j) d_j)`.
  have hℓ_pack : ∑ j ∈ S, (unordGap D p (fib j) + setMass p (fib j) * d j) ≤ ∑ i ∈ S, p i * ℓ i := by
    have hsplit_sum : ∑ i ∈ S, p i * ℓ i =
        ∑ i ∈ S, ∑ u ∈ S, if ord u < ord i ∧ D.gap u i then p u * p i else 0 :=
      Finset.sum_congr rfl fun i _ => by
        unfold ℓ setMass; rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    have hfib_rhs : ∑ j ∈ S, (unordGap D p (fib j) + setMass p (fib j) * d j) =
        ∑ j ∈ S, ∑ u ∈ fib j, ∑ i ∈ S,
          if ord u < ord i ∧ D.gap u i ∧ (i ∈ fib j ∨ i ∈ D.out j ∩ S) then p u * p i else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h1 : unordGap D p (fib j) = ∑ u ∈ fib j, ∑ i ∈ S,
          if ord u < ord i ∧ D.gap u i ∧ i ∈ fib j then p u * p i else 0 := by
        unfold unordGap gapMass2
        have hsym : ∑ u ∈ fib j, p u * ∑ i ∈ D.gapSet u ∩ fib j, p i =
            2 * ∑ u ∈ fib j, ∑ i ∈ fib j, if ord u < ord i ∧ D.gap u i then p u * p i else 0 := by
          have hall : ∑ u ∈ fib j, p u * ∑ i ∈ D.gapSet u ∩ fib j, p i =
              ∑ u ∈ fib j, ∑ i ∈ fib j, if D.gap u i then p u * p i else 0 :=
            Finset.sum_congr rfl fun u _ => by
              rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext i
              simp [OrientedDigraph.gapSet, and_comm]
          have hpart : ∀ u ∈ fib j, ∀ i ∈ fib j, (if D.gap u i then p u * p i else 0) =
              (if ord u < ord i ∧ D.gap u i then p u * p i else 0) +
              (if ord i < ord u ∧ D.gap u i then p u * p i else 0) := fun u hu i hi => by
            by_cases hg : D.gap u i
            · have hne_o : ord u ≠ ord i :=
                hord_inj u (Finset.mem_filter.mp hu).1 i (Finset.mem_filter.mp hi).1 hg.1
              rcases lt_or_gt_of_ne hne_o with hlt | hgt
              · simp [hg, hlt, not_lt_of_gt hlt]
              · simp [hg, hgt, not_lt_of_gt hgt]
            · simp [hg]
          rw [hall, Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun i hi => hpart u hu i hi]
          simp_rw [Finset.sum_add_distrib]
          have hswap : ∑ u ∈ fib j, ∑ i ∈ fib j, (if ord i < ord u ∧ D.gap u i then p u * p i else 0) =
              ∑ u ∈ fib j, ∑ i ∈ fib j, (if ord u < ord i ∧ D.gap u i then p u * p i else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => by
              by_cases h1 : ord u < ord i <;> by_cases h2 : D.gap u i
              · have hg' : D.gap i u := OrientedDigraph.gap_symm h2
                simp [h1, h2, hg', mul_comm]
              · have : ¬ D.gap i u := fun h => h2 (OrientedDigraph.gap_symm h)
                simp [h1, h2, this]
              · simp [h1, h2]
              · simp [h1, h2]
          rw [hswap, two_mul]
        rw [hsym, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hi, ho, hg⟩ => ⟨(Finset.mem_filter.mp hi).1, ho, hg, hi⟩,
               fun ⟨_, ho, hg, hi⟩ => ⟨hi, ho, hg⟩⟩
      have h2 : setMass p (fib j) * d j = ∑ u ∈ fib j, ∑ i ∈ S,
          if ord u < ord i ∧ D.gap u i ∧ i ∈ D.out j ∩ S then p u * p i else 0 := by
        unfold setMass d
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_ns := (Finset.mem_filter.mp hu).2.1
        have hu_σ := (Finset.mem_filter.mp hu).2.2
        have huS := (Finset.mem_filter.mp hu).1
        unfold setMass
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hji, hiS⟩
          have hj_out : j ∈ D.out u := hu_σ ▸ (Finset.mem_inter.mp (hσ_mem u hu_ns)).1
          have hlt1 := hord u huS j hj hj_out
          have hlt2 := hord j hj i hiS hji
          have hlt_ui : ord u < ord i := lt_trans hlt1 hlt2
          refine ⟨hiS, hlt_ui, ⟨fun hEq => by subst hEq; omega, ?_, ?_⟩, hji, hiS⟩
          · intro hui
            have hle := hσ_max u hu_ns i (Finset.mem_inter.mpr ⟨hui, hiS⟩)
            rw [hu_σ] at hle; omega
          · intro hiu
            exact hQF 3 (by omega) le_rfl u (DirWalk.cons hj_out (DirWalk.cons hji (DirWalk.cons hiu (DirWalk.nil u))))
        · rintro ⟨_, _, _, hji, hiS⟩; exact ⟨hji, hiS⟩
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hiS => ?_
      have hdisj_i : ¬ (i ∈ fib j ∧ i ∈ D.out j ∩ S) := fun ⟨hif, hio⟩ => by
        have hlt := hord j hj i hiS (Finset.mem_inter.mp hio).1
        have hσi : σ i = j := (Finset.mem_filter.mp hif).2.2
        have hlt2 := hord i hiS j hj (hσi ▸ (Finset.mem_inter.mp (hσ_mem i (Finset.mem_filter.mp hif).2.1)).1)
        omega
      by_cases h1' : ord u < ord i ∧ D.gap u i
      · by_cases h2' : i ∈ fib j
        · have h3' : i ∉ D.out j ∩ S := fun h => hdisj_i ⟨h2', h⟩
          simp [h1', h2', h3']
        · by_cases h3' : i ∈ D.out j ∩ S
          · simp [h1', h2', h3']
          · simp [h1', h2', h3']
      · have ha : ¬(ord u < ord i ∧ D.gap u i ∧ i ∈ fib j) := fun h => h1' ⟨h.1, h.2.1⟩
        have hb : ¬(ord u < ord i ∧ D.gap u i ∧ i ∈ D.out j ∩ S) := fun h => h1' ⟨h.1, h.2.1⟩
        have hc : ¬(ord u < ord i ∧ D.gap u i ∧ (i ∈ fib j ∨ i ∈ D.out j ∩ S)) := fun h => h1' ⟨h.1, h.2.1⟩
        rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, add_zero]
    rw [hsplit_sum, hfib_rhs]
    -- Collapse `∑_{j ∈ S} ∑_{u ∈ fib j}` into a subset of `∑_{u ∈ S}` since fibers are disjoint!
    rw [Finset.sum_comm]
    have hdisj_fib : (S : Set V).PairwiseDisjoint fib := by
      intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    calc ∑ j ∈ S, ∑ u ∈ fib j, ∑ i ∈ S,
            (if ord u < ord i ∧ D.gap u i ∧ (i ∈ fib j ∨ i ∈ D.out j ∩ S) then p u * p i else 0)
        ≤ ∑ j ∈ S, ∑ u ∈ fib j, ∑ i ∈ S, (if ord u < ord i ∧ D.gap u i then p u * p i else 0) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun i _ => by
            split_ifs with hA hB
            · exact le_rfl
            · exact absurd ⟨hA.1, hA.2.1⟩ hB
            · exact mul_nonneg (hp_pos u).le (hp_pos i).le
            · exact le_rfl
      _ = ∑ u ∈ S.biUnion fib, ∑ i ∈ S, (if ord u < ord i ∧ D.gap u i then p u * p i else 0) :=
          (Finset.sum_biUnion hdisj_fib).symm
      _ ≤ ∑ u ∈ S, ∑ i ∈ S, (if ord u < ord i ∧ D.gap u i then p u * p i else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => by rcases Finset.mem_biUnion.mp hu with ⟨_, _, hu'⟩; exact (Finset.mem_filter.mp hu').1)
            fun u _ _ => Finset.sum_nonneg fun i _ => by
              split_ifs <;> [exact mul_nonneg (hp_pos u).le (hp_pos i).le; exact le_rfl]
  -- Strict constant bound: `L j < (1 - α) * p j * B j` for every `j ∈ S`!
  have hL_const_strict : ∀ j ∈ S, L j < (1 - α) * p j * B j := by
    intro j _
    set Cj := fib j
    set t := p j
    have ht_pos : 0 < t := hp_pos j
    have ht_lt : t < 1 / 3 := hp_lt_third j
    by_cases hCj_empty : Cj = ∅
    · change fib j = ∅ at hCj_empty
      simp only [L, unordGap, gapMass2, hCj_empty, Finset.sum_empty, zero_div, mul_zero, sub_zero]
      exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - α) ht_pos) (hB_pos j)
    set m : ℝ := 1 / 3 - t
    have hm_nn : 0 ≤ m := by dsimp only [m]; linarith only [ht_lt]
    set Cp : Finset V := Cj.filter fun i => p i < t
    have hCp_sub : Cp ⊆ Cj := Finset.filter_subset _ _
    have hdeg_p : ∀ i ∈ Cp, setMass p (D.out i ∩ Cp) ≤ m := fun i hi => by
      have hiC := hCp_sub hi
      have hi_ns := (Finset.mem_filter.mp hiC).2.1
      have hi_σ := (Finset.mem_filter.mp hiC).2.2
      have hj_out : j ∈ D.out i := hi_σ ▸ (Finset.mem_inter.mp (hσ_mem i hi_ns)).1
      have hj_not : j ∉ Cj := fun h => by
        have hj_ns := (Finset.mem_filter.mp h).2.1
        have hj_σ := (Finset.mem_filter.mp h).2.2
        have hself : j ∈ D.out j := by
          have := (Finset.mem_inter.mp (hσ_mem j hj_ns)).1
          rwa [hj_σ] at this
        exact D.loopless j hself
      have hsub : D.out i ∩ Cp ⊆ D.out i \ {j} := fun w hw =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).1,
          fun heq => hj_not (hCp_sub (Finset.mem_singleton.mp heq ▸ (Finset.mem_inter.mp hw).2))⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ => (hp_pos _).le
      have hsplit : outMass D p i = p j + setMass p (D.out i \ {j}) := by
        unfold outMass setMass
        have := Finset.add_sum_erase (D.out i) p hj_out
        rw [← Finset.sdiff_singleton_eq_erase] at this
        exact this.symm
      have hrow := hBp i; norm_num at hrow
      unfold setMass at hsplit ⊢
      have hle' : (∑ w ∈ D.out i ∩ Cp, p w) ≤ ∑ w ∈ D.out i \ {j}, p w := hle
      have hrow' : p i + 3 * outMass D p i = 1 := hrow
      dsimp only [m, t]
      linarith only [hle', hsplit, hrow', hp_pos i]
    have hfib_sq := fiber_sq_plus_gap_ge_nonneg D (fun i => (hp_pos i).le) ord hm_nn Cp
      (fun u hu v hv huv => hord u (Finset.mem_filter.mp (hCp_sub hu)).1
        v (Finset.mem_filter.mp (hCp_sub hv)).1 huv) hdeg_p
    have hsum_eq_p : ∑ i ∈ Cj, p i * max 0 (t - p i) / 3 =
        ∑ i ∈ Cp, p i * (t - p i) / 3 := by
      rw [show Cp = Cj.filter (fun i => p i < t) from rfl]
      have hpt : ∀ i ∈ Cj, p i * max 0 (t - p i) / 3 =
          if p i < t then p i * (t - p i) / 3 else 0 := fun i _ => by
        by_cases hlt : p i < t
        · simp [hlt, max_eq_right (by linarith only [hlt] : 0 ≤ t - p i)]
        · simp [hlt, max_eq_left (by linarith only [hlt] : t - p i ≤ 0)]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
    have hgap_mono : gapMass2 D p Cp ≤ gapMass2 D p Cj := by
      unfold gapMass2
      exact Finset.sum_le_sum_of_subset_of_nonneg hCp_sub
        (fun i _ _ => mul_nonneg (hp_pos i).le (Finset.sum_nonneg fun _ _ => (hp_pos _).le))
        |>.trans' (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter Subset.rfl hCp_sub)
              fun _ _ _ => (hp_pos _).le)
            (hp_pos i).le)
    set a' : ℝ := setMass p Cp
    set z : ℝ := max 0 (a' - m)
    have hsum_exp : ∑ i ∈ Cp, p i * (t - p i) / 3 = a' * t / 3 - (∑ i ∈ Cp, (p i) ^ 2) / 3 := by
      have hpt : ∀ i ∈ Cp, p i * (t - p i) / 3 = p i * (t / 3) - (p i) ^ 2 / 3 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      unfold a' setMass; ring
    have hL_le1 : L j ≤ a' * t / 3 - α / 2 * ((∑ i ∈ Cp, (p i) ^ 2) + gapMass2 D p Cp) := by
      unfold L unordGap
      have hsq_nn : 0 ≤ ∑ i ∈ Cp, (p i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hα_le : α / 2 ≤ 1 / 3 := by norm_num
      linarith only [hsum_eq_p, hsum_exp, hgap_mono, mul_le_mul_of_nonneg_right hα_le hsq_nn,
        show α * (gapMass2 D p Cp / 2) = α / 2 * gapMass2 D p Cp by ring]
    have hL_le2 : L j ≤ t / 9 := by
      have h1 : L j ≤ a' * t / 3 - α / 2 * z ^ 2 :=
        le_trans hL_le1 (by linarith only [mul_le_mul_of_nonneg_left hfib_sq (by norm_num : (0 : ℝ) ≤ α / 2)])
      have ha'_le : a' ≤ m + z := by linarith only [le_max_right 0 (a' - m)]
      have h2 : a' * t / 3 - α / 2 * z ^ 2 ≤ m * t / 3 + z * t / 3 - α / 2 * z ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right ha'_le (div_nonneg ht_pos.le (by norm_num : (0 : ℝ) ≤ 3))
        linarith only [hmul, show (m + z) * (t / 3) = m * t / 3 + z * t / 3 by ring,
          show a' * (t / 3) = a' * t / 3 by ring]
      have h3 : z * t / 3 - α / 2 * z ^ 2 ≤ t ^ 2 / (18 * α) := by
        have hsq := sq_nonneg (z - t / (3 * α))
        have hEq : t ^ 2 / (18 * α) - (z * t / 3 - α / 2 * z ^ 2) =
            (α / 2) * (z - t / (3 * α)) ^ 2 := by dsimp only [α]; ring
        linarith only [hEq, mul_nonneg (by dsimp only [α]; norm_num : (0 : ℝ) ≤ α / 2) hsq]
      have h4 : m * t / 3 + t ^ 2 / (18 * α) ≤ t / 9 := by
        have hEq : t / 9 - (m * t / 3 + t ^ 2 / (18 * α)) = 17 / 81 * t ^ 2 := by
          dsimp only [m, α]; ring
        linarith only [hEq, sq_nonneg t]
      linarith only [h1, h2, h3, h4]
    have hstrict : t / 9 < (1 - α) * t * B j := by
      dsimp only [α, B]; nlinarith only [ht_pos, sq_nonneg t]
    exact lt_of_le_of_lt hL_le2 hstrict
  -- Fiber bound: `L j ≤ α a d_j + (1 - α) t (B_j - d_j)_+`.
  have hL_le : ∀ j ∈ S, L j ≤ α * setMass p (fib j) * d j + (1 - α) * p j * max 0 (B j - d j) := by
    intro j hj
    set Cj := fib j
    set a := setMass p Cj
    set t := p j
    have ha_nn : 0 ≤ a := Finset.sum_nonneg fun _ _ => (hp_pos _).le
    have ht_pos : 0 < t := hp_pos j
    have ht_lt : t < 1 / 3 := hp_lt_third j
    have hd_nn : 0 ≤ d j := Finset.sum_nonneg fun _ _ => (hp_pos _).le
    have hL_lin : L j ≤ a * t / 3 := by
      unfold L
      have h1 : ∑ i ∈ Cj, p i * max 0 (t - p i) / 3 ≤ ∑ i ∈ Cj, p i * t / 3 :=
        Finset.sum_le_sum fun i _ => by
          have : max 0 (t - p i) ≤ t := max_le ht_pos.le (by linarith only [hp_pos i])
          have := mul_le_mul_of_nonneg_left this (hp_pos i).le
          linarith only [this]
      have h2 : ∑ i ∈ Cj, p i * t / 3 = a * t / 3 := by
        rw [← Finset.sum_div, ← Finset.sum_mul]; rfl
      have h3 : 0 ≤ α * unordGap D p Cj :=
        mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hp_pos _).le (Finset.sum_nonneg fun _ _ => (hp_pos _).le)) (by norm_num))
      change (∑ i ∈ Cj, p i * max 0 (t - p i) / 3) - α * unordGap D p Cj ≤ a * t / 3
      exact (sub_le_self _ h3).trans (h1.trans_eq h2)
    have hL_const : L j ≤ (1 - α) * t * B j := (hL_const_strict j hj).le
    have hαB : t / 3 ≤ α * B j := by
      dsimp only [α, B]; linarith only [ht_lt]
    by_cases hdB : d j ≤ B j
    · set lam : ℝ := d j / B j
      have hlam_nn : 0 ≤ lam := div_nonneg hd_nn (hB_pos j).le
      have hlam_le1 : lam ≤ 1 := (div_le_one (hB_pos j)).mpr hdB
      have hlin' : L j ≤ α * a * B j :=
        calc L j ≤ a * t / 3 := hL_lin
          _ = a * (t / 3) := by ring
          _ ≤ a * (α * B j) := mul_le_mul_of_nonneg_left hαB ha_nn
          _ = α * a * B j := by ring
      have hcomb := add_le_add
        (mul_le_mul_of_nonneg_left hlin' hlam_nn)
        (mul_le_mul_of_nonneg_left hL_const (by linarith only [hlam_le1] : 0 ≤ 1 - lam))
      rw [max_eq_right (sub_nonneg.mpr hdB)]
      have hlhs : lam * L j + (1 - lam) * L j = L j := by ring
      have hrhs : lam * (α * a * B j) + (1 - lam) * ((1 - α) * t * B j) =
          α * a * d j + (1 - α) * t * (B j - d j) := by
        dsimp only [lam]; field_simp [(hB_pos j).ne']
      linarith only [hcomb, hlhs, hrhs]
    · rw [max_eq_left (by linarith only [hdB] : B j - d j ≤ 0), mul_zero, add_zero]
      have h1 : a * t / 3 ≤ α * a * B j := by
        have hmul := mul_le_mul_of_nonneg_left hαB ha_nn
        have ht1 : a * (t / 3) = a * t / 3 := by ring
        have ht2 : a * (α * B j) = α * a * B j := by ring
        rwa [ht1, ht2] at hmul
      have h2 : α * a * B j ≤ α * a * d j :=
        mul_le_mul_of_nonneg_left (not_le.mp hdB).le (mul_nonneg (by norm_num) ha_nn)
      exact hL_lin.trans (h1.trans h2)
  -- Pick a sink `s ∈ S` (maximizing `ord`) for strict positivity!
  obtain ⟨s, hsS, hs_max⟩ := Finset.exists_max_image S ord hS
  have hs_d0 : d s = 0 := by
    have hemp : D.out s ∩ S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      have := hord s hsS w (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
      have := hs_max w (Finset.mem_inter.mp hw).2
      omega
    simp [d, setMass, hemp]
  have hL_sink_lt : L s < α * setMass p (fib s) * d s + (1 - α) * p s * max 0 (B s - d s) := by
    rw [hs_d0, mul_zero, zero_add, sub_zero, max_eq_right (hB_pos s).le]
    exact hL_const_strict s hsS
  -- Combine `h20`, `hℓ_pack`, `hL_le`, and `hL_sink_lt`.
  have hsum_20 : ∑ i ∈ S, (α * p i * ℓ i + (1 - α) * p i * max 0 (B i - d i) -
      (if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0)) ≤ cutC 3 D p S := by
    have hcut_eq : cutC 3 D p S = ∑ i ∈ S, p i * (gapMass D p i - d i) := by
      unfold cutC arcMass d setMass
      have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
      rw [h3, one_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcut_eq]
    refine Finset.sum_le_sum fun i hi => ?_
    have hm := mul_le_mul_of_nonneg_left (h20 i hi) (hp_pos i).le
    by_cases hns : isNonSink i <;> simp [hns] at hm ⊢ <;> linarith only [hm]
  have hcharge_eq : ∑ i ∈ S, (if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0) =
      ∑ j ∈ S, ∑ i ∈ fib j, p i * max 0 (p j - p i) / 3 := by
    have hdisj_fib : (S : Set V).PairwiseDisjoint fib := by
      intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hpt : ∀ j ∈ S, ∑ i ∈ fib j, p i * max 0 (p j - p i) / 3 =
        ∑ i ∈ fib j, (if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0) :=
      fun j _ => Finset.sum_congr rfl fun i hi => by
        simp [(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2]
    calc ∑ i ∈ S, (if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0)
        = ∑ i ∈ S.biUnion fib, (if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0) := by
          symm; refine Finset.sum_subset
            (fun i hi => by rcases Finset.mem_biUnion.mp hi with ⟨_, _, hi'⟩; exact (Finset.mem_filter.mp hi').1)
            fun i hiS hni => by
              by_cases hns : isNonSink i
              · exfalso; exact hni (Finset.mem_biUnion.mpr ⟨σ i, (Finset.mem_inter.mp (hσ_mem i hns)).2,
                  Finset.mem_filter.mpr ⟨hiS, hns, rfl⟩⟩)
              · simp [hns]
      _ = ∑ j ∈ S, ∑ i ∈ fib j, (if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0) :=
          Finset.sum_biUnion hdisj_fib
      _ = _ := Finset.sum_congr rfl fun j hj => (hpt j hj).symm
  have hsum_L_lt : ∑ j ∈ S, L j <
      ∑ j ∈ S, (α * setMass p (fib j) * d j + (1 - α) * p j * max 0 (B j - d j)) :=
    Finset.sum_lt_sum hL_le ⟨s, hsS, hL_sink_lt⟩
  have hL_sum_eq : ∑ j ∈ S, L j =
      (∑ j ∈ S, ∑ i ∈ fib j, p i * max 0 (p j - p i) / 3) - α * ∑ j ∈ S, unordGap D p (fib j) := by
    simp only [L, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have halg1 : ∑ i ∈ S, (α * p i * ℓ i + (1 - α) * p i * max 0 (B i - d i) -
        (if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0)) =
      α * (∑ i ∈ S, p i * ℓ i) + (∑ i ∈ S, (1 - α) * p i * max 0 (B i - d i)) -
      (∑ i ∈ S, if isNonSink i then p i * max 0 (p (σ i) - p i) / 3 else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have hα_pack := mul_le_mul_of_nonneg_left hℓ_pack (by norm_num : (0 : ℝ) ≤ α)
  simp only [Finset.sum_add_distrib] at hα_pack
  have halg2 : ∑ j ∈ S, (α * setMass p (fib j) * d j + (1 - α) * p j * max 0 (B j - d j)) =
      α * (∑ j ∈ S, setMass p (fib j) * d j) + ∑ j ∈ S, (1 - α) * p j * max 0 (B j - d j) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  rw [halg1, hcharge_eq] at hsum_20
  rw [halg2] at hsum_L_lt
  rw [mul_add] at hα_pack
  have hM_eq : (∑ i ∈ S, (1 - α) * p i * max 0 (B i - d i)) =
      ∑ j ∈ S, (1 - α) * p j * max 0 (B j - d j) := rfl
  have hchain : 0 < α * (∑ i ∈ S, p i * ℓ i) + (∑ i ∈ S, (1 - α) * p i * max 0 (B i - d i)) -
      (∑ j ∈ S, ∑ i ∈ fib j, p i * max 0 (p j - p i) / 3) := by
    calc (0 : ℝ)
        < (α * (∑ j ∈ S, setMass p (fib j) * d j) + ∑ j ∈ S, (1 - α) * p j * max 0 (B j - d j)) -
            ∑ j ∈ S, L j := sub_pos.mpr hsum_L_lt
      _ = α * (∑ j ∈ S, unordGap D p (fib j)) + α * (∑ j ∈ S, setMass p (fib j) * d j) +
            (∑ i ∈ S, (1 - α) * p i * max 0 (B i - d i)) -
            (∑ j ∈ S, ∑ i ∈ fib j, p i * max 0 (p j - p i) / 3) := by
          rw [hL_sum_eq, hM_eq]; ring
      _ ≤ α * (∑ i ∈ S, p i * ℓ i) + (∑ i ∈ S, (1 - α) * p i * max 0 (B i - d i)) -
            (∑ j ∈ S, ∑ i ∈ fib j, p i * max 0 (p j - p i) / 3) := by
          have hα_pack' : α * (∑ j ∈ S, unordGap D p (fib j)) +
              α * (∑ j ∈ S, setMass p (fib j) * d j) ≤ α * (∑ i ∈ S, p i * ℓ i) := by
            convert hα_pack using 2
          exact sub_le_sub_right (add_le_add hα_pack' le_rfl) _
  exact lt_of_lt_of_le hchain hsum_20

end AcyclicCutQ3

/-! ### 6. Theorems 9–10: Common-exterior cubic fiber identity `(22)–(27)` -/

section CommonExterior

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper definitions for Turn 15 §8 (in original `p`-units). -/
def mIn (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) (i : V) : ℝ := setMass p (D.out i ∩ S)
def nIn (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) (i : V) : ℝ := setMass p (D.inn i ∩ S)
def gIn (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) (i : V) : ℝ := setMass p (D.gapSet i ∩ S)
def aVal (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) (i : V) : ℝ :=
  p i + (q : ℝ) * mIn D p S i
def Cext (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (S T : Finset V) (i : V) : ℝ :=
  (q : ℝ) * setMass p (D.gapSet i \ (S ∪ T))
def Vext (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (T : Finset V) (i : V) : ℝ :=
  (q : ℝ) * setMass p (D.out i ∩ T)
def Dval (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  arcMass D p S S + unordGap D p S
def Lval (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (S T : Finset V) : ℝ :=
  2 * (q : ℝ) * unordGap D p S + ∑ i ∈ S, p i * (Cext q D p S T i + Vext q D p T i)
def fiberR (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  2 * (q : ℝ) * setMass p S * unordGap D p S - setMass p S * Dval D p S +
  ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k * (aVal q D p S i - aVal q D p S k)

/-- Internal partition inside `S`: `s = p_i + m'_i + n'_i + G'_i`. -/
lemma internal_partition (D : OrientedDigraph V) (p : V → ℝ) {S : Finset V} {i : V} (hi : i ∈ S) :
    setMass p S = p i + mIn D p S i + nIn D p S i + gIn D p S i := by
  have hpt : ∀ j ∈ S, p j =
      (if j = i then p j else 0) + (if j ∈ D.out i then p j else 0) +
      (if j ∈ D.inn i then p j else 0) + (if D.gap i j then p j else 0) := fun j _ => by
    by_cases hji : j = i
    · subst hji; simp [mem_inn, D.loopless j, OrientedDigraph.gap]
    · by_cases ho : j ∈ D.out i
      · have hi' : j ∉ D.inn i := by rw [mem_inn]; exact D.oriented i j ho
        simp [hji, ho, hi', OrientedDigraph.gap]
      · by_cases hi' : j ∈ D.inn i
        · simp [hji, ho, hi', mem_inn.mp hi', OrientedDigraph.gap]
        · have ho' : i ∉ D.out j := by rwa [mem_inn] at hi'
          simp [hji, ho, hi', ho', Ne.symm hji, OrientedDigraph.gap]
  calc setMass p S = ∑ j ∈ S, ((if j = i then p j else 0) + (if j ∈ D.out i then p j else 0) +
          (if j ∈ D.inn i then p j else 0) + (if D.gap i j then p j else 0)) :=
        Finset.sum_congr rfl hpt
    _ = p i + mIn D p S i + nIn D p S i + gIn D p S i := by
        simp only [Finset.sum_add_distrib]
        have h0 : ∑ j ∈ S, (if j = i then p j else 0) = p i := by simp [hi]
        have h1 : ∑ j ∈ S, (if j ∈ D.out i then p j else 0) = mIn D p S i := by
          unfold mIn setMass; rw [← Finset.sum_filter]; congr 1; ext j; simp [and_comm]
        have h2 : ∑ j ∈ S, (if j ∈ D.inn i then p j else 0) = nIn D p S i := by
          unfold nIn setMass; rw [← Finset.sum_filter]; congr 1; ext j; simp [and_comm]
        have h3 : ∑ j ∈ S, (if D.gap i j then p j else 0) = gIn D p S i := by
          unfold gIn setMass OrientedDigraph.gapSet; rw [← Finset.sum_filter]; congr 1; ext j; simp [and_comm]
        rw [h0, h1, h2, h3]

/-- Arc residual nonnegativity on `i → k` for ANY disjoint common exterior `T`:
`d_{ik} = C_i - V_i + V_k - a_i + a_k ≥ 0`. -/
lemma arc_residual_nonneg {q : ℕ} (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_nn : ∀ v, 0 ≤ p v) (hBp : IsRightEq q D p)
    {S T : Finset V} (hdisj : Disjoint S T)
    {i k : V} (_hi : i ∈ S) (_hk : k ∈ S) (hik : k ∈ D.out i) :
    0 ≤ Cext q D p S T i - Vext q D p T i + Vext q D p T k - aVal q D p S i + aVal q D p S k := by
  have hsub : D.out k \ (S ∪ T) ⊆ (D.out i \ (S ∪ T)) ∪ (D.gapSet i \ (S ∪ T)) := by
    intro w hw; obtain ⟨hkw, hwn⟩ := Finset.mem_sdiff.mp hw
    by_cases hiw : w ∈ D.out i
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiw, hwn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨qFree_three_out_sdiff_sub_gap hQF hik (Finset.mem_sdiff.mpr ⟨hkw, hiw⟩), hwn⟩)
  have hd : Disjoint (D.out i \ (S ∪ T)) (D.gapSet i \ (S ∪ T)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.2.1 (Finset.mem_sdiff.mp h1).1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ => hp_nn _
  rw [Finset.sum_union hd] at hle
  have hpart_out : ∀ v : V, outMass D p v =
      mIn D p S v + setMass p (D.out v ∩ T) + setMass p (D.out v \ (S ∪ T)) := fun v => by
    unfold outMass mIn setMass
    have d1 : Disjoint (D.out v ∩ S) (D.out v ∩ T) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hU : (D.out v ∩ S) ∪ (D.out v ∩ T) = D.out v ∩ (S ∪ T) := (Finset.inter_union_distrib_left _ _ _).symm
    rw [← Finset.sum_union d1, hU]; exact (sum_inter_add_sdiff (D.out v) (S ∪ T) p).symm
  have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg q)
  unfold Cext Vext aVal
  change (q : ℝ) * setMass p (D.out k \ (S ∪ T)) ≤
    (q : ℝ) * (setMass p (D.out i \ (S ∪ T)) + setMass p (D.gapSet i \ (S ∪ T))) at hm
  have hbi := hBp i; have hbk := hBp k
  have hpi := hpart_out i; have hpk := hpart_out k
  rw [hpi] at hbi; rw [hpk] at hbk
  have hq_dist : ∀ a b c : ℝ, (q : ℝ) * (a + b + c) = (q : ℝ) * a + (q : ℝ) * b + (q : ℝ) * c :=
    fun _ _ _ => by ring
  have hq_dist2 : ∀ a b : ℝ, (q : ℝ) * (a + b) = (q : ℝ) * a + (q : ℝ) * b :=
    fun _ _ => by ring
  rw [hq_dist] at hbi hbk; rw [hq_dist2] at hm
  linarith only [hm, hbi, hbk]

/-- **Turn 15 Theorem 9, eq. `(22)`:**
Exact common-exterior cubic fiber identity! -/
theorem cubic_fiber_common_exterior {q : ℕ} (D : OrientedDigraph V)
    {p : V → ℝ} (S T : Finset V) :
    setMass p S * (Lval q D p S T - Dval D p S) =
      fiberR q D p S +
      (∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k *
        (Cext q D p S T i - Vext q D p T i + Vext q D p T k - aVal q D p S i + aVal q D p S k)) +
      ∑ i ∈ S, p i * (Cext q D p S T i * (setMass p S - mIn D p S i) +
                      Vext q D p T i * (setMass p S + mIn D p S i - nIn D p S i)) := by
  have hcancel_a : (∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k * (aVal q D p S i - aVal q D p S k)) +
      (∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k *
        (Cext q D p S T i - Vext q D p T i + Vext q D p T k - aVal q D p S i + aVal q D p S k)) =
      ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k * (Cext q D p S T i - Vext q D p T i + Vext q D p T k) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsplit_CV : ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k *
        (Cext q D p S T i - Vext q D p T i + Vext q D p T k) =
      ∑ i ∈ S, p i * (Cext q D p S T i * mIn D p S i - Vext q D p T i * mIn D p S i +
                      Vext q D p T i * nIn D p S i) := by
    have hpt : ∀ i ∈ S, ∀ k ∈ D.out i ∩ S,
        p i * p k * (Cext q D p S T i - Vext q D p T i + Vext q D p T k) =
        p i * (Cext q D p S T i - Vext q D p T i) * p k + p i * (p k * Vext q D p T k) := fun _ _ _ _ => by ring
    simp_rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => hpt i hi k hk,
      Finset.sum_add_distrib]
    have h1 : ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * (Cext q D p S T i - Vext q D p T i) * p k =
        ∑ i ∈ S, p i * (Cext q D p S T i * mIn D p S i - Vext q D p T i * mIn D p S i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; unfold mIn setMass; ring
    have h2 : ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * (p k * Vext q D p T k) =
        ∑ k ∈ S, p k * (Vext q D p T k * nIn D p S k) := by
      have ha : ∀ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * (p k * Vext q D p T k) =
          ∑ k ∈ S, if k ∈ D.out i then p i * (p k * Vext q D p T k) else 0 := fun i _ => by
        rw [← Finset.sum_filter]; congr 1; ext k; simp [and_comm]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter]
      have hf : S.filter (fun i => k ∈ D.out i) = D.inn k ∩ S := by
        ext i; simp [mem_inn, and_comm]
      rw [hf]; unfold nIn setMass; rw [← Finset.sum_mul]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold Lval fiberR
  linarith only [hcancel_a, hsplit_CV,
    show setMass p S * (2 * (q : ℝ) * unordGap D p S + ∑ i ∈ S, p i * (Cext q D p S T i + Vext q D p T i) - Dval D p S) =
      2 * (q : ℝ) * setMass p S * unordGap D p S - setMass p S * Dval D p S +
      ∑ i ∈ S, p i * (Cext q D p S T i * setMass p S + Vext q D p T i * setMass p S) by
      rw [mul_sub, mul_add, Finset.mul_sum,
        show setMass p S * (2 * (q : ℝ) * unordGap D p S) = 2 * (q : ℝ) * setMass p S * unordGap D p S by ring,
        add_sub_right_comm]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring,
    show (∑ i ∈ S, p i * (Cext q D p S T i * mIn D p S i - Vext q D p T i * mIn D p S i + Vext q D p T i * nIn D p S i)) +
         (∑ i ∈ S, p i * (Cext q D p S T i * (setMass p S - mIn D p S i) +
                          Vext q D p T i * (setMass p S + mIn D p S i - nIn D p S i))) =
         ∑ i ∈ S, p i * (Cext q D p S T i * setMass p S + Vext q D p T i * setMass p S) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]

/-- Improved transport bound `B_S` from Turn 15 §8 (following eq. `(22)`). -/
def improvedBS (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  let s := setMass p S
  Dval D p S + fiberR q D p S / s +
  ∑ i ∈ S, ∑ k ∈ D.out i ∩ S,
    if aVal q D p S k < aVal q D p S i then
      (p i * p k / s) * (min (s - mIn D p S i) (s + mIn D p S k - nIn D p S k) / s) *
      (aVal q D p S i - aVal q D p S k)
    else 0

/-- Turn 15 §8 transport inequality: `B_S ≤ L(S, T)` for any disjoint `S, T` with `s = p(S) > 0`. -/
theorem improved_transport_bound {q : ℕ} (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq q D p)
    {S T : Finset V} (hdisj : Disjoint S T) (hS : S.Nonempty) :
    improvedBS q D p S ≤ Lval q D p S T := by
  set s : ℝ := setMass p S
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ => hp_pos i) hS
  let dt : V → V → ℝ := fun i k =>
    if aVal q D p S k < aVal q D p S i then
      (p i * p k / s) * (min (s - mIn D p S i) (s + mIn D p S k - nIn D p S k) / s)
    else 0
  have hslack1 : ∀ i, 0 ≤ s - mIn D p S i := fun i => by
    unfold s mIn setMass
    linarith only [Finset.sum_le_sum_of_subset_of_nonneg (f := p)
      (Finset.inter_subset_right (s₁ := D.out i) (s₂ := S)) fun v _ _ => (hp_pos v).le]
  have hslack2 : ∀ k, 0 ≤ s + mIn D p S k - nIn D p S k := fun k => by
    unfold s nIn mIn setMass
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := p)
      (Finset.inter_subset_right (s₁ := D.inn k) (s₂ := S)) fun v _ _ => (hp_pos v).le
    have hmn : 0 ≤ ∑ v ∈ D.out k ∩ S, p v := Finset.sum_nonneg fun _ _ => (hp_pos _).le
    linarith only [hle, hmn]
  have hdt_nn : ∀ i k, 0 ≤ dt i k := fun i k => by
    dsimp only [dt]; split_ifs
    · exact mul_nonneg (div_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le) hs_pos.le)
        (div_nonneg (le_min (hslack1 i) (hslack2 k)) hs_pos.le)
    · exact le_rfl
  have hdt_row : ∀ i ∈ S, ∑ k ∈ D.out i ∩ S, dt i k ≤ p i * (s - mIn D p S i) / s := fun i _ => by
    calc ∑ k ∈ D.out i ∩ S, dt i k
        ≤ ∑ k ∈ D.out i ∩ S, (p i * p k / s) * ((s - mIn D p S i) / s) :=
          Finset.sum_le_sum fun k _ => by
            dsimp only [dt]; split_ifs
            · exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (min_le_left _ _) hs_pos.le)
                (div_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le) hs_pos.le)
            · exact mul_nonneg (div_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le) hs_pos.le)
                (div_nonneg (hslack1 i) hs_pos.le)
      _ = (p i * (s - mIn D p S i) / s) * (mIn D p S i / s) := by
          unfold mIn setMass; rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (p i * (s - mIn D p S i) / s) * 1 := by
          have hm_le : mIn D p S i / s ≤ 1 := (div_le_one hs_pos).mpr
            (Finset.sum_le_sum_of_subset_of_nonneg (f := p)
              (Finset.inter_subset_right (s₁ := D.out i) (s₂ := S)) fun v _ _ => (hp_pos v).le)
          exact mul_le_mul_of_nonneg_left hm_le (div_nonneg (mul_nonneg (hp_pos i).le (hslack1 i)) hs_pos.le)
      _ = p i * (s - mIn D p S i) / s := mul_one _
  have hdt_col : ∀ k ∈ S, ∑ i ∈ D.inn k ∩ S, dt i k ≤ p k * (s + mIn D p S k - nIn D p S k) / s := fun k _ => by
    calc ∑ i ∈ D.inn k ∩ S, dt i k
        ≤ ∑ i ∈ D.inn k ∩ S, (p i * p k / s) * ((s + mIn D p S k - nIn D p S k) / s) :=
          Finset.sum_le_sum fun i _ => by
            dsimp only [dt]; split_ifs
            · exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (min_le_right _ _) hs_pos.le)
                (div_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le) hs_pos.le)
            · exact mul_nonneg (div_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le) hs_pos.le)
                (div_nonneg (hslack2 k) hs_pos.le)
      _ = (p k * (s + mIn D p S k - nIn D p S k) / s) * (nIn D p S k / s) := by
          unfold nIn setMass; rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (p k * (s + mIn D p S k - nIn D p S k) / s) * 1 := by
          have hn_le : nIn D p S k / s ≤ 1 := (div_le_one hs_pos).mpr
            (Finset.sum_le_sum_of_subset_of_nonneg (f := p)
              (Finset.inter_subset_right (s₁ := D.inn k) (s₂ := S)) fun v _ _ => (hp_pos v).le)
          exact mul_le_mul_of_nonneg_left hn_le (div_nonneg (mul_nonneg (hp_pos k).le (hslack2 k)) hs_pos.le)
      _ = p k * (s + mIn D p S k - nIn D p S k) / s := mul_one _
  have hdt_sum : ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, dt i k * (aVal q D p S i - aVal q D p S k) ≤
      ∑ i ∈ S, p i * (Cext q D p S T i * (s - mIn D p S i) +
                      Vext q D p T i * (s + mIn D p S i - nIn D p S i)) / s := by
    have h1 : ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, dt i k * (aVal q D p S i - aVal q D p S k) ≤
        ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, dt i k * (Cext q D p S T i - Vext q D p T i + Vext q D p T k) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => by
        have hres := arc_residual_nonneg D hQF (fun v => (hp_pos v).le) hBp hdisj hi
          (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hk).1
        exact mul_le_mul_of_nonneg_left (by linarith only [hres]) (hdt_nn i k)
    have h2 : ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, dt i k * (Cext q D p S T i - Vext q D p T i + Vext q D p T k) =
        ∑ i ∈ S, (Cext q D p S T i - Vext q D p T i) * (∑ k ∈ D.out i ∩ S, dt i k) +
        ∑ k ∈ S, Vext q D p T k * (∑ i ∈ D.inn k ∩ S, dt i k) := by
      have hpt : ∀ i k, dt i k * (Cext q D p S T i - Vext q D p T i + Vext q D p T k) =
          (Cext q D p S T i - Vext q D p T i) * dt i k + Vext q D p T k * dt i k := fun _ _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have ha : ∀ i ∈ S, ∑ k ∈ D.out i ∩ S, Vext q D p T k * dt i k =
          ∑ k ∈ S, if k ∈ D.out i then Vext q D p T k * dt i k else 0 := fun i _ => by
        rw [← Finset.sum_filter]; congr 1; ext k; simp [and_comm]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter]
      have hf : S.filter (fun i => k ∈ D.out i) = D.inn k ∩ S := by ext i; simp [mem_inn, and_comm]
      rw [hf, Finset.mul_sum]
    have hC_nn : ∀ i, 0 ≤ Cext q D p S T i := fun _ =>
      mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun _ _ => (hp_pos _).le)
    have hV_nn : ∀ i, 0 ≤ Vext q D p T i := fun _ =>
      mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun _ _ => (hp_pos _).le)
    -- Use `C_i * row ≤ C_i * slack_row`, and `V_k * col - V_k * row ≤ V_k * (s + m'_k - n'_k)`.
    -- Wait: we need `t_{ik} = p_i p_k / s + dt_{ik}` so `V_i * r'_i ≤ V_i * p_i` cancels cleanly!
    have hcomb : ∑ i ∈ S, (Cext q D p S T i - Vext q D p T i) * (∑ k ∈ D.out i ∩ S, dt i k) +
        ∑ k ∈ S, Vext q D p T k * (∑ i ∈ D.inn k ∩ S, dt i k) ≤
        ∑ i ∈ S, p i * (Cext q D p S T i * (s - mIn D p S i) +
                        Vext q D p T i * (s + mIn D p S i - nIn D p S i)) / s := by
      have hre : ∑ i ∈ S, (Cext q D p S T i - Vext q D p T i) * (∑ k ∈ D.out i ∩ S, dt i k) +
          ∑ k ∈ S, Vext q D p T k * (∑ i ∈ D.inn k ∩ S, dt i k) =
          ∑ i ∈ S, (Cext q D p S T i * (∑ k ∈ D.out i ∩ S, dt i k) +
                    Vext q D p T i * (∑ k ∈ D.inn i ∩ S, dt k i) -
                    Vext q D p T i * (∑ k ∈ D.out i ∩ S, dt i k)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hre]
      refine Finset.sum_le_sum fun i hi => ?_
      have hCr := mul_le_mul_of_nonneg_left (hdt_row i hi) (hC_nn i)
      have hVc := mul_le_mul_of_nonneg_left (hdt_col i hi) (hV_nn i)
      have hVr : 0 ≤ Vext q D p T i * (∑ k ∈ D.out i ∩ S, dt i k) :=
        mul_nonneg (hV_nn i) (Finset.sum_nonneg fun k _ => hdt_nn i k)
      linarith only [hCr, hVc, hVr,
        show Cext q D p S T i * (p i * (s - mIn D p S i) / s) +
             Vext q D p T i * (p i * (s + mIn D p S i - nIn D p S i) / s) =
             p i * (Cext q D p S T i * (s - mIn D p S i) +
                    Vext q D p T i * (s + mIn D p S i - nIn D p S i)) / s by ring]
    exact le_trans h1 (h2.trans_le hcomb)
  have h22 := cubic_fiber_common_exterior (q := q) D (p := p) S T
  have hres_nn : 0 ≤ ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k *
      (Cext q D p S T i - Vext q D p T i + Vext q D p T k - aVal q D p S i + aVal q D p S k) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk =>
      mul_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le)
        (arc_residual_nonneg D hQF (fun v => (hp_pos v).le) hBp hdisj hi
          (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hk).1)
  have hdt_eq : ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, dt i k * (aVal q D p S i - aVal q D p S k) =
      ∑ i ∈ S, ∑ k ∈ D.out i ∩ S,
        if aVal q D p S k < aVal q D p S i then
          (p i * p k / s) * (min (s - mIn D p S i) (s + mIn D p S k - nIn D p S k) / s) *
          (aVal q D p S i - aVal q D p S k)
        else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      dsimp only [dt]; split_ifs <;> simp
  dsimp only [improvedBS]
  have hdiv := div_le_div_of_nonneg_right
    (by linarith only [h22, hres_nn] :
      fiberR q D p S + ∑ i ∈ S, p i * (Cext q D p S T i * (s - mIn D p S i) +
        Vext q D p T i * (s + mIn D p S i - nIn D p S i)) ≤ s * (Lval q D p S T - Dval D p S))
    hs_pos.le
  rw [mul_div_cancel_left₀ _ hs_pos.ne', add_div, Finset.sum_div] at hdiv
  rw [← hdt_eq]
  linarith only [hdiv, hdt_sum]

/-- Turn 15 eq. `(23)` (with `T = ∅` optimized one exterior vertex at a time). -/
theorem cubic_fiber_opt_23 {q : ℕ} (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq q D p)
    {S : Finset V} (hS : S.Nonempty) :
    improvedBS q D p S + (q : ℝ) * ∑ k ∈ Finset.univ \ S,
        p k * max 0 (setMass p (D.gapSet k ∩ S) - setMass p (D.inn k ∩ S)) ≤
      (q : ℝ) * ∑ i ∈ S, p i * gapMass D p i := by
  let T : Finset V := (Finset.univ \ S).filter fun k =>
    setMass p (D.inn k ∩ S) < setMass p (D.gapSet k ∩ S)
  have hdisj : Disjoint S T :=
    Finset.disjoint_left.mpr fun v hv hvT => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvT).1).2 hv
  have hB := improved_transport_bound D hQF hp_pos hBp hdisj hS
  have hdiff : (q : ℝ) * ∑ i ∈ S, p i * gapMass D p i - Lval q D p S T =
      (q : ℝ) * ∑ k ∈ T, p k * (setMass p (D.gapSet k ∩ S) - setMass p (D.inn k ∩ S)) := by
    have hL0 : Lval q D p S ∅ = (q : ℝ) * ∑ i ∈ S, p i * gapMass D p i := by
      unfold Lval unordGap gapMass2 Cext Vext
      have h1 : ∀ i ∈ S, p i * ((q : ℝ) * setMass p (D.gapSet i \ (S ∪ ∅)) +
            (q : ℝ) * setMass p (D.out i ∩ ∅)) =
          (q : ℝ) * (p i * setMass p (D.gapSet i \ S)) := fun _ _ => by
        simp only [Finset.union_empty, Finset.inter_empty, setMass, Finset.sum_empty, mul_zero, add_zero]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have h2 : 2 * (q : ℝ) * ((∑ i ∈ S, p i * ∑ j ∈ D.gapSet i ∩ S, p j) / 2) =
          (q : ℝ) * ∑ i ∈ S, p i * setMass p (D.gapSet i ∩ S) := by unfold setMass; ring
      rw [h2, ← mul_add, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add]; congr 1; unfold gapMass setMass
      exact sum_inter_add_sdiff (D.gapSet i) S p
    rw [← hL0]; unfold Lval Cext Vext
    have hsub_eq : ∑ i ∈ S, p i * ((q : ℝ) * setMass p (D.gapSet i \ (S ∪ ∅)) +
          (q : ℝ) * setMass p (D.out i ∩ ∅)) -
        ∑ i ∈ S, p i * ((q : ℝ) * setMass p (D.gapSet i \ (S ∪ T)) +
          (q : ℝ) * setMass p (D.out i ∩ T)) =
        (q : ℝ) * (∑ i ∈ S, p i * setMass p (D.gapSet i ∩ T) -
                   ∑ i ∈ S, p i * setMass p (D.out i ∩ T)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgp : setMass p (D.gapSet i \ S) =
          setMass p (D.gapSet i \ (S ∪ T)) + setMass p (D.gapSet i ∩ T) := by
        unfold setMass
        have hd : Disjoint (D.gapSet i \ (S ∪ T)) (D.gapSet i ∩ T) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h2).2)
        rw [← Finset.sum_union hd]; congr 1; ext w
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨hg, hnS⟩; by_cases hT : w ∈ T
          · exact Or.inr ⟨hg, hT⟩
          · exact Or.inl ⟨hg, by rintro (h | h) <;> contradiction⟩
        · rintro (⟨hg, hn⟩ | ⟨hg, hT⟩)
          · exact ⟨hg, fun h => hn (Or.inl h)⟩
          · exact ⟨hg, fun h => Finset.disjoint_left.mp hdisj h hT⟩
      simp only [Finset.union_empty, Finset.inter_empty, setMass, Finset.sum_empty, mul_zero, add_zero]
      change p i * ((q : ℝ) * setMass p (D.gapSet i \ S)) - _ = _
      rw [hgp]; unfold setMass; ring
    have hsw1 : ∑ i ∈ S, p i * setMass p (D.gapSet i ∩ T) =
        ∑ k ∈ T, p k * setMass p (D.gapSet k ∩ S) := by
      unfold setMass
      have ha : ∀ i ∈ S, p i * ∑ k ∈ D.gapSet i ∩ T, p k =
          ∑ k ∈ T, if D.gap i k then p i * p k else 0 := fun i _ => by
        rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext k
        simp [OrientedDigraph.gapSet, and_comm]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have : T.filter (fun _ => True) = T := by simp
      have ha' : S.filter (fun i => D.gap i k) = D.gapSet k ∩ S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_inter, OrientedDigraph.gapSet,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨hi, hg⟩ => ⟨OrientedDigraph.gap_symm hg, hi⟩,
               fun ⟨hg, hi⟩ => ⟨hi, OrientedDigraph.gap_symm hg⟩⟩
      rw [← ha']; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hsw2 : ∑ i ∈ S, p i * setMass p (D.out i ∩ T) =
        ∑ k ∈ T, p k * setMass p (D.inn k ∩ S) := by
      unfold setMass
      have ha : ∀ i ∈ S, p i * ∑ k ∈ D.out i ∩ T, p k =
          ∑ k ∈ T, if k ∈ D.out i then p i * p k else 0 := fun i _ => by
        rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext k; simp [and_comm]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hf : S.filter (fun i => k ∈ D.out i) = D.inn k ∩ S := by
        ext i; simp [mem_inn, and_comm]
      rw [← hf]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hmul_sub : (q : ℝ) * (∑ k ∈ T, p k * setMass p (D.gapSet k ∩ S) -
                    ∑ k ∈ T, p k * setMass p (D.inn k ∩ S)) =
         (q : ℝ) * ∑ k ∈ T, p k * (setMass p (D.gapSet k ∩ S) - setMass p (D.inn k ∩ S)) := by
      rw [← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    calc (2 * (q : ℝ) * unordGap D p S + ∑ i ∈ S, p i * ((q : ℝ) * setMass p (D.gapSet i \ (S ∪ ∅)) +
            (q : ℝ) * setMass p (D.out i ∩ ∅))) -
          (2 * (q : ℝ) * unordGap D p S + ∑ i ∈ S, p i * ((q : ℝ) * setMass p (D.gapSet i \ (S ∪ T)) +
            (q : ℝ) * setMass p (D.out i ∩ T)))
        = (∑ i ∈ S, p i * ((q : ℝ) * setMass p (D.gapSet i \ (S ∪ ∅)) +
            (q : ℝ) * setMass p (D.out i ∩ ∅))) -
          (∑ i ∈ S, p i * ((q : ℝ) * setMass p (D.gapSet i \ (S ∪ T)) +
            (q : ℝ) * setMass p (D.out i ∩ T))) := by ring
      _ = (q : ℝ) * (∑ i ∈ S, p i * setMass p (D.gapSet i ∩ T) -
                     ∑ i ∈ S, p i * setMass p (D.out i ∩ T)) := hsub_eq
      _ = (q : ℝ) * (∑ k ∈ T, p k * setMass p (D.gapSet k ∩ S) -
                     ∑ k ∈ T, p k * setMass p (D.inn k ∩ S)) := by rw [hsw1, hsw2]
      _ = _ := hmul_sub
  have hT_sum : ∑ k ∈ T, p k * (setMass p (D.gapSet k ∩ S) - setMass p (D.inn k ∩ S)) =
      ∑ k ∈ Finset.univ \ S, p k * max 0 (setMass p (D.gapSet k ∩ S) - setMass p (D.inn k ∩ S)) := by
    have hpt : ∀ k ∈ Finset.univ \ S,
        p k * max 0 (setMass p (D.gapSet k ∩ S) - setMass p (D.inn k ∩ S)) =
        if setMass p (D.inn k ∩ S) < setMass p (D.gapSet k ∩ S) then
          p k * (setMass p (D.gapSet k ∩ S) - setMass p (D.inn k ∩ S))
        else 0 := fun k _ => by
      by_cases hlt : setMass p (D.inn k ∩ S) < setMass p (D.gapSet k ∩ S)
      · rw [ite_eq_left hlt, max_eq_right (sub_nonneg.mpr hlt.le)]
      · rw [ite_eq_right hlt, max_eq_left (sub_nonpos.mpr (not_lt.mp hlt)), mul_zero]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  rw [hT_sum] at hdiff
  linarith only [hB, hdiff]

/-- **Turn 15 Theorem 9, eq. `(24)` (second improvement for `|S| > 1`):**
If `d = min_{i ∈ S} p_i` and `R_S ≥ (q - 2) d D(S) + 2 q d f(S)`, then
`L(S, T) ≥ ((s + (q - 2) d) / (s - d)) * D(S)`. -/
theorem cubic_fiber_min_bound_24 {q : ℕ} (_hq : 3 ≤ q) (D : OrientedDigraph V)
    (hQF : D.QFree 3) {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq q D p)
    {S T : Finset V} (hdisj : Disjoint S T) (hS_gt1 : 1 < S.card)
    {d : ℝ} (_hd_pos : 0 < d) (hd_le : ∀ i ∈ S, d ≤ p i)
    (hR_lb : ((q : ℝ) - 2) * d * Dval D p S + 2 * (q : ℝ) * d * unordGap D p S ≤ fiberR q D p S) :
    ((setMass p S + ((q : ℝ) - 2) * d) / (setMass p S - d)) * Dval D p S ≤ Lval q D p S T := by
  set s := setMass p S
  have hsd_pos : 0 < s - d := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS_gt1
    have hpair : p a + p b ≤ s := by
      unfold s setMass
      calc p a + p b = ∑ v ∈ ({a, b} : Finset V), p v := (Finset.sum_pair hab).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (by intro v hv; rcases Finset.mem_insert.mp hv with rfl | h
                · exact ha
                · rw [Finset.mem_singleton.mp h]; exact hb)
            fun _ _ _ => (hp_pos _).le
    linarith only [hpair, hd_le a ha, hp_pos b]
  have h22 := cubic_fiber_common_exterior (q := q) D (p := p) S T
  have hres_nn : 0 ≤ ∑ i ∈ S, ∑ k ∈ D.out i ∩ S, p i * p k *
      (Cext q D p S T i - Vext q D p T i + Vext q D p T k - aVal q D p S i + aVal q D p S k) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk =>
      mul_nonneg (mul_nonneg (hp_pos i).le (hp_pos k).le)
        (arc_residual_nonneg D hQF (fun v => (hp_pos v).le) hBp hdisj hi
          (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hk).1)
  have hlast_lb : d * (Lval q D p S T - 2 * (q : ℝ) * unordGap D p S) ≤
      ∑ i ∈ S, p i * (Cext q D p S T i * (s - mIn D p S i) +
                      Vext q D p T i * (s + mIn D p S i - nIn D p S i)) := by
    have hpt : ∀ i ∈ S, d * (Cext q D p S T i + Vext q D p T i) ≤
        Cext q D p S T i * (s - mIn D p S i) + Vext q D p T i * (s + mIn D p S i - nIn D p S i) := by
      intro i hi
      have hpart := internal_partition D p hi
      have h1 : d ≤ s - mIn D p S i := by
        have hnn_n : 0 ≤ nIn D p S i := Finset.sum_nonneg fun _ _ => (hp_pos _).le
        have hnn_g : 0 ≤ gIn D p S i := Finset.sum_nonneg fun _ _ => (hp_pos _).le
        linarith only [hpart, hd_le i hi, hnn_n, hnn_g]
      have h2 : d ≤ s + mIn D p S i - nIn D p S i := by
        have hnn_m : 0 ≤ mIn D p S i := Finset.sum_nonneg fun _ _ => (hp_pos _).le
        have hnn_g : 0 ≤ gIn D p S i := Finset.sum_nonneg fun _ _ => (hp_pos _).le
        linarith only [hpart, hd_le i hi, hnn_m, hnn_g]
      have hC_nn : 0 ≤ Cext q D p S T i :=
        mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun _ _ => (hp_pos _).le)
      have hV_nn : 0 ≤ Vext q D p T i :=
        mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun _ _ => (hp_pos _).le)
      linarith only [mul_le_mul_of_nonneg_left h1 hC_nn, mul_le_mul_of_nonneg_left h2 hV_nn]
    have hEq : d * (Lval q D p S T - 2 * (q : ℝ) * unordGap D p S) =
        ∑ i ∈ S, p i * (d * (Cext q D p S T i + Vext q D p T i)) := by
      unfold Lval; rw [add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hEq]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hp_pos i).le
  have hineq : (s + ((q : ℝ) - 2) * d) * Dval D p S ≤ (s - d) * Lval q D p S T := by
    linarith only [h22, hR_lb, hres_nn, hlast_lb]
  rw [div_mul_eq_mul_div, div_le_iff₀ hsd_pos]
  linarith only [hineq]

/-- **Turn 15 eq. `(25)` (Boosted coalescence bound at `q = 3`):**
Given the Turn 13 `(26)` partition identity `3 P(P - 1) = 3(E_0 - U) - ∑ D(S_j) + V_1`
and `3(E_0 + U) = ∑ L(S_j, T_j) ≥ ∑ B'_{S_j}`, we obtain
`6 U ≥ 3 P(1 - P) + V_1 + ∑_j (B'_{S_j} - D(S_j))`. -/
theorem boosted_coalescence_bound_q3 {I : Type*} [Fintype I]
    {P E₀ U V₁ : ℝ} {D_s B'_s : I → ℝ}
    (hpart26 : 3 * P * (P - 1) = 3 * (E₀ - U) - (∑ j : I, D_s j) + V₁)
    (hL_sum : ∑ j : I, B'_s j ≤ 3 * (E₀ + U)) :
    3 * P * (1 - P) + V₁ + ∑ j : I, (B'_s j - D_s j) ≤ 6 * U := by
  rw [Finset.sum_sub_distrib]
  linarith only [hpart26, hL_sum]

/-- **Turn 15 Theorem 10, eq. `(27)` (Fourth-vertex stationary bound at `q = 3`):**
For a stationary probability `π` (`Rᵀ π = π, ∑ π = 1`) on a `3`-free digraph with `B p = 1`, `p > 0`,
and any row-wise lower bounds `B_i ≤ 3 ∑_{j ∈ O_i} p_j p(F_i \ O_j)`:
`M ≥ J_o + ∑_i (π_i / (3 o_i)) * (B_i - 3 e(O_i, O_i))`, where
`J_o = ∑_{i → j} π_i p_j (o_j / o_i - 1) ≥ 0`! -/
theorem fourth_vertex_stationary_bound (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p π : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq 3 D p)
    (hπ_nn : ∀ i, 0 ≤ π i) (_hπ_sum : ∑ i : V, π i = 1)
    (hπ_stat : ∀ j, p j * (π j + 3 * ∑ i ∈ D.inn j, π i) = π j)
    (ho_pos : ∀ i, 0 < outMass D p i)
    (Bi : V → ℝ)
    (hBi_le : ∀ i, Bi i ≤ 3 * ∑ j ∈ D.out i, p j * setMass p (D.gapSet i \ D.out j)) :
    let m : V → ℝ := fun i => gapMass D p i - outMass D p i
    let M : ℝ := ∑ i : V, π i * m i
    let Jo : ℝ := ∑ i : V, ∑ j ∈ D.out i, π i * p j * (outMass D p j / outMass D p i - 1)
    0 ≤ Jo ∧ Jo + ∑ i : V, π i / (3 * outMass D p i) * (Bi i - 3 * arcMass D p (D.out i) (D.out i)) ≤ M := by
  intro m M Jo
  have hcol_marg : ∀ j : V, ∑ i ∈ D.inn j, π i * p j = π j * outMass D p j := fun j => by
    have hst := hπ_stat j
    have hrow := hBp j; norm_num at hrow
    rw [← Finset.sum_mul]; linarith only [hst, mul_comm (π j) (p j),
      show π j * (1 - p j) = π j * (3 * outMass D p j) by congr 1; linarith only [hrow]]
  have hJo_nn : 0 ≤ Jo := by
    have hlog_zero : ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (outMass D p j / outMass D p i) = 0 := by
      have hpt : ∀ i : V, ∀ j ∈ D.out i,
          π i * p j * Real.log (outMass D p j / outMass D p i) =
          π i * p j * Real.log (outMass D p j) - π i * p j * Real.log (outMass D p i) := fun i j _ => by
        rw [Real.log_div (ho_pos j).ne' (ho_pos i).ne']; ring
      simp_rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hpt i j hj,
        Finset.sum_sub_distrib]
      have h1 : ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (outMass D p j) =
          ∑ j : V, π j * outMass D p j * Real.log (outMass D p j) := by
        have ha : ∀ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (outMass D p j) =
            ∑ j : V, if j ∈ D.out i then π i * p j * Real.log (outMass D p j) else 0 := fun i => by
          rw [← Finset.sum_filter]; congr 1; ext j; simp
        simp_rw [ha]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
        rw [hf, ← Finset.sum_mul, hcol_marg j]
      have h2 : ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (outMass D p i) =
          ∑ i : V, π i * outMass D p i * Real.log (outMass D p i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
      rw [h1, h2, sub_self]
    have hge : ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (outMass D p j / outMass D p i) ≤ Jo :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (by have := Real.log_le_sub_one_of_pos (div_pos (ho_pos j) (ho_pos i)); linarith only [this])
          (mul_nonneg (hπ_nn i) (hp_pos j).le)
    linarith only [hlog_zero, hge]
  have hm_arc : ∀ i : V, ∀ j ∈ D.out i,
      m i = setMass p (D.gapSet i \ D.out j) - setMass p (D.out i ∩ D.out j) +
            outMass D p j - outMass D p i := fun i j hij => by
    have hsub : D.out j \ D.out i ⊆ D.gapSet i := qFree_three_out_sdiff_sub_gap hQF hij
    have h1 : setMass p (D.gapSet i \ D.out j) = gapMass D p i - setMass p (D.gapSet i ∩ D.out j) := by
      unfold gapMass setMass
      linarith only [sum_inter_add_sdiff (D.gapSet i) (D.out j) p]
    have h2 : D.gapSet i ∩ D.out j = D.out j \ D.out i := by
      ext w; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨hg, hj⟩ => ⟨hj, (Finset.mem_filter.mp hg).2.2.1⟩, fun hw => ⟨hsub (Finset.mem_sdiff.mpr hw), hw.1⟩⟩
    have h3 : outMass D p j = setMass p (D.out i ∩ D.out j) + setMass p (D.out j \ D.out i) := by
      unfold outMass setMass
      rw [Finset.inter_comm]
      exact (sum_inter_add_sdiff (D.out j) (D.out i) p).symm
    rw [h1, h2]; dsimp only [m]; linarith only [h3]
  refine ⟨hJo_nn, ?_⟩
  have hM_eq : M = Jo + ∑ i : V, π i / (3 * outMass D p i) *
      (3 * (∑ j ∈ D.out i, p j * setMass p (D.gapSet i \ D.out j)) -
       3 * arcMass D p (D.out i) (D.out i)) := by
    have hrow_M : ∀ i : V, π i * m i =
        (∑ j ∈ D.out i, π i * p j * (outMass D p j / outMass D p i - 1)) +
        π i / (3 * outMass D p i) *
          (3 * (∑ j ∈ D.out i, p j * setMass p (D.gapSet i \ D.out j)) -
           3 * arcMass D p (D.out i) (D.out i)) := fun i => by
      have hoi := ho_pos i
      have hl : π i * m i = ∑ j ∈ D.out i, (π i * p j / outMass D p i) * m i := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
        change π i * m i = π i * outMass D p i / outMass D p i * m i
        field_simp [hoi.ne']
      rw [hl, Finset.sum_congr rfl fun j hj => by rw [hm_arc i j hj]]
      have hpt : ∀ j ∈ D.out i,
          (π i * p j / outMass D p i) *
            (setMass p (D.gapSet i \ D.out j) - setMass p (D.out i ∩ D.out j) +
             outMass D p j - outMass D p i) =
          π i * p j * (outMass D p j / outMass D p i - 1) +
          (π i / outMass D p i) * (p j * setMass p (D.gapSet i \ D.out j) -
            p j * setMass p (D.out i ∩ D.out j)) := fun j _ => by
        field_simp [hoi.ne']; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      have hE : ∑ j ∈ D.out i, p j * setMass p (D.out i ∩ D.out j) = arcMass D p (D.out i) (D.out i) := by
        unfold arcMass setMass
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.inter_comm]
      rw [hE]; field_simp [hoi.ne']
    dsimp only [M, Jo]
    rw [Finset.sum_congr rfl fun i _ => hrow_M i, Finset.sum_add_distrib]
  rw [hM_eq]
  have hle : ∑ i : V, π i / (3 * outMass D p i) *
      (Bi i - 3 * arcMass D p (D.out i) (D.out i)) ≤
      ∑ i : V, π i / (3 * outMass D p i) *
      (3 * (∑ j ∈ D.out i, p j * setMass p (D.gapSet i \ D.out j)) -
       3 * arcMass D p (D.out i) (D.out i)) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by linarith only [hBi_le i])
        (div_nonneg (hπ_nn i) (by linarith only [ho_pos i]))
  linarith only [hle]

/-- Row-drop refinement `D_i` of Turn 15 Theorem 10 (lines 493–498):
for `S = O_i` and `T = {i} ∪ I_i`, all `V_j = 0` so `C_j ≥ a_j - a_k` for every `k ∈ {j} ∪ (O_j ∩ S)`,
yielding `D_i ≤ 3 ∑_{j ∈ O_i} p_j p(F_i \ O_j)` (exact on every tight cyclic interval `C_{3d+1}^{1..d}`!). -/
theorem fourth_vertex_row_drop_refinement (D : OrientedDigraph V) (hQF : D.QFree 3)
    {p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hBp : IsRightEq 3 D p) (i : V) :
    let S := D.out i
    let Di := (∑ j ∈ S, p j * (aVal 3 D p S j -
        Finset.inf' (insert j (D.out j ∩ S)) (Finset.insert_nonempty _ _) (aVal 3 D p S))) +
      3 * ∑ k ∈ D.gapSet i, p k * setMass p (D.out k ∩ S)
    Di ≤ 3 * ∑ j ∈ S, p j * setMass p (D.gapSet i \ D.out j) := by
  intro S Di
  let T : Finset V := insert i (D.inn i)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro j hjS hjT
    rcases Finset.mem_insert.mp hjT with rfl | hji
    · exact D.loopless j hjS
    · exact D.oriented i j hjS (mem_inn.mp hji)
  have hV0 : ∀ j ∈ S, Vext 3 D p T j = 0 := fun j hj => by
    unfold Vext setMass
    have hemp : D.out j ∩ T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      have hjw := (Finset.mem_inter.mp hw).1
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwi | hwi
      · rw [hwi] at hjw; exact D.oriented i j hj hjw
      · exact hQF 3 (by omega) le_rfl i
          (DirWalk.cons hj (DirWalk.cons hjw (DirWalk.cons (mem_inn.mp hwi) (DirWalk.nil i))))
    simp [hemp]
  have hC_ge : ∀ j ∈ S,
      aVal 3 D p S j - Finset.inf' (insert j (D.out j ∩ S)) (Finset.insert_nonempty _ _) (aVal 3 D p S) ≤
      Cext 3 D p S T j := fun j hj => by
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty j (D.out j ∩ S)) (aVal 3 D p S)
    rw [hk_eq]
    rcases Finset.mem_insert.mp hk_mem with rfl | hk_out
    · rw [sub_self]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => (hp_pos _).le)
    · have hres := arc_residual_nonneg D hQF (fun v => (hp_pos v).le) hBp hdisj hj
        (Finset.mem_inter.mp hk_out).2 (Finset.mem_inter.mp hk_out).1
      rw [hV0 j hj, hV0 k (Finset.mem_inter.mp hk_out).2] at hres
      linarith only [hres]
  have hgap_split : ∀ j ∈ S, Cext 3 D p S T j = 3 * setMass p (D.gapSet j ∩ D.gapSet i) := fun j hj => by
    unfold Cext; congr 2; ext w; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, T,
      Finset.mem_insert, mem_inn]
    constructor
    · rintro ⟨hg, hn⟩; refine ⟨hg, Finset.mem_filter.mpr ⟨mem_univ w, ?_, ?_, ?_⟩⟩
      · intro rfl; exact hn (Or.inr (Or.inl rfl))
      · intro ho; exact hn (Or.inl ho)
      · intro hiw; exact hn (Or.inr (Or.inr hiw))
    · rintro ⟨hg, hgi⟩; have := (Finset.mem_filter.mp hgi).2
      refine ⟨hg, ?_⟩
      rintro (ho | rfl | hiw)
      · exact this.2.1 ho
      · exact this.1 rfl
      · exact this.2.2 hiw
  have hL_eq : (∑ j ∈ S, p j * Cext 3 D p S T j) + 3 * ∑ k ∈ D.gapSet i, p k * setMass p (D.out k ∩ S) =
      3 * ∑ j ∈ S, p j * setMass p (D.gapSet i \ D.out j) := by
    have hsw : ∑ k ∈ D.gapSet i, p k * setMass p (D.out k ∩ S) =
        ∑ j ∈ S, p j * setMass p (D.inn j ∩ D.gapSet i) := by
      unfold setMass
      have ha : ∀ k ∈ D.gapSet i, p k * ∑ j ∈ D.out k ∩ S, p j =
          ∑ j ∈ S, if j ∈ D.out k then p k * p j else 0 := fun k _ => by
        rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j; simp [and_comm]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hf : (D.gapSet i).filter (fun k => j ∈ D.out k) = D.inn j ∩ D.gapSet i := by
        ext k; simp [mem_inn, and_comm]
      rw [← hf]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [Finset.sum_congr rfl fun j hj => by rw [hgap_split j hj], hsw, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem_gap : ∀ a b, b ∈ D.gapSet a ↔ D.gap a b := fun a b => by
      simp [OrientedDigraph.gapSet]
    have hpart : D.gapSet i \ D.out j = (D.gapSet j ∩ D.gapSet i) ∪ (D.inn j ∩ D.gapSet i) := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, hmem_gap, mem_inn]
      constructor
      · rintro ⟨hgi, hno⟩
        by_cases hwo : j ∈ D.out w
        · exact Or.inr ⟨hwo, hgi⟩
        · have hne : j ≠ w := fun heq => by
            subst heq; exact hgi.2.1 hj
          exact Or.inl ⟨⟨hne, hno, hwo⟩, hgi⟩
      · rintro (⟨hgj, hgi⟩ | ⟨hwo, hgi⟩)
        · exact ⟨hgi, hgj.2.1⟩
        · exact ⟨hgi, D.oriented w j hwo⟩
    have hd : Disjoint (D.gapSet j ∩ D.gapSet i) (D.inn j ∩ D.gapSet i) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2.2.2
        (mem_inn.mp (Finset.mem_inter.mp h2).1)
    unfold setMass; rw [hpart, Finset.sum_union hd]; ring
  have hsum_le : ∑ j ∈ S, p j * (aVal 3 D p S j -
      Finset.inf' (insert j (D.out j ∩ S)) (Finset.insert_nonempty _ _) (aVal 3 D p S)) ≤
      ∑ j ∈ S, p j * Cext 3 D p S T j :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hC_ge j hj) (hp_pos j).le
  dsimp only [Di]; linarith only [hsum_le, hL_eq]

end CommonExterior

end DATG.Turn15
