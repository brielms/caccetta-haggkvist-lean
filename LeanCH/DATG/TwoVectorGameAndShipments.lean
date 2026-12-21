/-
  LeanCH/DATG/TwoVectorGameAndShipments.lean

  DATG Batch 7 — Module 15 (Track A):
  Two-Vector Game Symmetrization, All-q Stationarity Certificates,
  Adaptive Radius-h Shipments & Flexible-Landing Projections,
  Arbitrary-Support Covering-to-Game Balance & Lift,
  Saturated Neighborhood Equivalence, Opposite-Orientation Girth & H-Gram Bounds,
  Reverse-Entry Comparison Inequality, and Regular Exact Strict-Column Criterion.

  Source treatises:
    * research/dag_ch/dag_turn33_trackA.md (§2 Thm 1)
    * research/dag_ch/dag_turn37_trackA.md (§5 Thm 4)
    * research/dag_ch/dag_turn39_trackA.md (§2 Thms 1–2, §3 Thm 3, §8.1)
    * research/dag_ch/dag_turn41_trackA.md (§2, §4.1 (9), §5.1 (16))
    * research/dag_ch/dag_turn43_trackA.md (§3 (R1)–(R2), §5.1 (H1)–(H2), §5.2 (H3)–(H4))

  Self-contained (`import Mathlib`), 0 `sorry`, 0 `native_decide`, 0 `admit`.
-/

import Mathlib

open scoped BigOperators Matrix

namespace DATG.Batch7.TrackA

private lemma vecMul_eq_transpose_mulVec {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (x : V → ℝ) :
    M.vecMul x = Mᵀ *ᵥ x := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-! ## §0. Oriented Digraph Foundation -/

/-- A finite loopless oriented digraph on vertex type `V`. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  adj : V → V → Prop
  decAdj : DecidableRel adj
  loopless : ∀ i, ¬ adj i i
  oriented : ∀ i j, adj i j → ¬ adj j i

attribute [instance] OrientedDigraph.decAdj

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V)

/-- Directed walk of exact length `ℓ` from `u` to `v`. -/
def HasWalk : ℕ → V → V → Prop
  | 0, u, v => u = v
  | ℓ + 1, u, v => ∃ w, D.adj u w ∧ HasWalk ℓ w v

/-- No directed closed walk of length `1 ≤ ℓ ≤ q`. -/
def qFree (q : ℕ) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ q → ∀ u, ¬ D.HasWalk ℓ u u

/-- Reachability within at most `r` directed steps (holds included). -/
def Within (r : ℕ) (u v : V) : Prop :=
  ∃ ℓ ≤ r, D.HasWalk ℓ u v

/-- Out-neighborhood `O_i`. -/
def out (i : V) : Finset V := Finset.univ.filter fun j => D.adj i j

/-- In-neighborhood `I_i`. -/
def inn (i : V) : Finset V := Finset.univ.filter fun j => D.adj j i

/-- Gap set `F_i = V \ ({i} ∪ O_i ∪ I_i)`. -/
def gapSet (i : V) : Finset V :=
  Finset.univ.filter fun j => i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i

/-- Adjacency matrix `A` (tail rows). -/
def A : Matrix V V ℝ := Matrix.of fun i j => if D.adj i j then 1 else 0

/-- Gap matrix `F = J - I - A - Aᵀ`. -/
def F : Matrix V V ℝ :=
  Matrix.of fun i j => if i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i then 1 else 0

/-- Operator `B = I + q A`. -/
def B (q : ℕ) : Matrix V V ℝ := 1 + (q : ℝ) • D.A

/-- Operator `K = B - J`. -/
def K (q : ℕ) : Matrix V V ℝ := D.B q - Matrix.of fun _ _ => (1 : ℝ)

/-- Covering quadratic matrix `L = I + (q / (q - 2)) F`. -/
noncomputable def LQ (q : ℕ) : Matrix V V ℝ := 1 + ((q : ℝ) / ((q : ℝ) - 2)) • D.F

/-- Threshold functional `V_D(x; b) = ∑_i max(0, b - q (A x)_i)^2 + (q / (q - 2)) xᵀ F x`. -/
noncomputable def Vval (q : ℕ) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * (D.A *ᵥ x) i)) ^ 2) +
    ((q : ℝ) / ((q : ℝ) - 2)) * dotProduct x (D.F *ᵥ x)

/-- Threshold validity in the forward orientation. -/
def SatisfiesThreshold (q : ℕ) : Prop :=
  ∀ (x : V → ℝ) (b : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ b → b ^ 2 ≤ D.Vval q x b

/-- Reverse (transposed) oriented digraph `Dᵀ`. -/
def rev : OrientedDigraph V where
  adj i j := D.adj j i
  decAdj := fun i j => D.decAdj j i
  loopless i := D.loopless i
  oriented i j h := D.oriented j i h

lemma F_symm (i j : V) : D.F i j = D.F j i := by
  simp only [F, Matrix.of_apply]
  have h : (i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i) ↔ (j ≠ i ∧ ¬ D.adj j i ∧ ¬ D.adj i j) := by
    tauto
  by_cases hc : i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i
  · simp [hc, hc.1.symm]
  · simp only [hc, ite_false]
    rw [ite_eq_right (fun h' => hc ⟨h'.1.symm, h'.2.2, h'.2.1⟩)]

lemma F_transpose : D.Fᵀ = D.F := by
  ext i j; simp [Matrix.transpose_apply, D.F_symm j i]

lemma F_eq_J_sub :
    D.F = Matrix.of (fun _ _ : V => (1 : ℝ)) - 1 - D.A - D.Aᵀ := by
  ext i j
  simp only [F, A, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [D.loopless]
  · by_cases h1 : D.adj i j
    · simp [hij, h1, D.oriented i j h1]
    · by_cases h2 : D.adj j i
      · simp [hij, h1, h2]
      · simp [hij, h1, h2]

lemma h_mul_LQ (q : ℕ) (hq : 3 ≤ q) :
    ((q : ℝ) - 2) • D.LQ q =
      (q : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ)) - D.B q - (D.B q)ᵀ := by
  have hh : (q : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  ext i j
  have hF := congrArg (fun M : Matrix V V ℝ => M i j) D.F_eq_J_sub
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at hF
  simp only [LQ, B, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  rw [mul_add, show ((q : ℝ) - 2) * ((q : ℝ) / ((q : ℝ) - 2) * D.F i j) = (q : ℝ) * D.F i j by
    field_simp [hh]]
  rw [hF]; by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring

lemma rev_A : D.rev.A = D.Aᵀ := by
  ext i j; simp [rev, A, Matrix.transpose_apply]; rfl

lemma rev_F : D.rev.F = D.F := by
  ext i j
  simp only [rev, F, Matrix.of_apply]
  by_cases hc : i ≠ j ∧ ¬ D.adj j i ∧ ¬ D.adj i j
  · simp [hc]
  · simp only [hc, ite_false]
    rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.2, h'.2.1⟩)]

lemma F_nn (i j : V) : 0 ≤ D.F i j := by
  simp only [F, Matrix.of_apply]; split_ifs <;> norm_num

lemma A_nn (i j : V) : 0 ≤ D.A i j := by
  simp only [A, Matrix.of_apply]; split_ifs <;> norm_num

lemma A_mulVec_eq_outSum (x : V → ℝ) (i : V) :
    (D.A *ᵥ x) i = ∑ j ∈ D.out i, x j := by
  simp [Matrix.mulVec, dotProduct, A, out, Finset.sum_filter]

lemma AT_mulVec_eq_inSum (x : V → ℝ) (i : V) :
    (D.Aᵀ *ᵥ x) i = ∑ j ∈ D.inn i, x j := by
  simp [Matrix.mulVec, dotProduct, A, inn, Matrix.transpose_apply, Finset.sum_filter]

lemma B_mulVec (q : ℕ) (x : V → ℝ) (i : V) :
    (D.B q *ᵥ x) i = x i + (q : ℝ) * (D.A *ᵥ x) i := by
  simp [B, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

lemma BT_mulVec (q : ℕ) (x : V → ℝ) (i : V) :
    ((D.B q)ᵀ *ᵥ x) i = x i + (q : ℝ) * (D.Aᵀ *ᵥ x) i := by
  simp [B, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

lemma LQ_symm (q : ℕ) : (D.LQ q)ᵀ = D.LQ q := by
  ext i j; simp [LQ, Matrix.transpose_apply, Matrix.one_apply, D.F_symm j i, eq_comm]

lemma LQ_mulVec (q : ℕ) (x : V → ℝ) (i : V) :
    (D.LQ q *ᵥ x) i = x i + ((q : ℝ) / ((q : ℝ) - 2)) * (D.F *ᵥ x) i := by
  simp [LQ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

lemma HasWalk_trans {ℓ₁ ℓ₂ : ℕ} {u v w : V}
    (h1 : D.HasWalk ℓ₁ u v) (h2 : D.HasWalk ℓ₂ v w) :
    D.HasWalk (ℓ₁ + ℓ₂) u w := by
  induction ℓ₁ generalizing u with
  | zero => dsimp only [HasWalk] at h1; subst h1; simpa using h2
  | succ ℓ₁ ih =>
    obtain ⟨m, hum, hmv⟩ := h1
    rw [show ℓ₁ + 1 + ℓ₂ = (ℓ₁ + ℓ₂) + 1 by omega]
    exact ⟨m, hum, ih hmv⟩

lemma Within_zero (u : V) (r : ℕ) : D.Within r u u := ⟨0, Nat.zero_le r, rfl⟩

lemma Within_step {r : ℕ} {u w : V} (h : D.adj u w) (hr : 1 ≤ r) : D.Within r u w :=
  ⟨1, hr, w, h, rfl⟩

lemma Within_mono {r₁ r₂ : ℕ} {u v : V} (h : D.Within r₁ u v) (hle : r₁ ≤ r₂) :
    D.Within r₂ u v :=
  let ⟨ℓ, hℓ, hw⟩ := h; ⟨ℓ, le_trans hℓ hle, hw⟩

end OrientedDigraph

/-! ## §1. Turn 33 Theorem 1: Two-Vector Game Symmetrization & Threshold Exclusion -/

/-- **Theorem 1 — Turn 33 §2 Thm 1 (`(1)–(3)`): Two-Vector Game Symmetrization & Exclusion.**
On any loopless oriented digraph and integer `q ≥ 3` (`k = q - 1, h = q - 2, m_g = q h`):
for `t, p : V → ℝ` with totals `T, P`, `u = t + k p`, `v = p + k t`,
`s = A u + t - T 1`, `s' = Aᵀ v + p - P 1`, `E_+ = ‖t‖^2 + uᵀ F u / m_g - T^2`,
`E_- = ‖p‖^2 + vᵀ F v / m_g - P^2`:
1. Exact symmetrization: `F u + s + k s' = m_g Aᵀ t` and `F v + s' + k s = m_g A p`.
2. Exact deficit identities `(2)`:
   `m_g E_+ = m_g tᵀ s - uᵀ (s + k s')` and `m_g (E_+ + E_-) = -2 (uᵀ s + vᵀ s')`.
3. Two-sided threshold validity excludes every strict game (`t, p ≥ 0, s > 0, s' > 0`),
   and forces `uᵀ s + vᵀ s' = 0` on every weak game (`s, s' ≥ 0`).
4. One-sided clipped bound `(3)`: forward validity implies `m_g ∑ t_i max(0, s_i - t_i) ≥ uᵀ (s + k s')`. -/
theorem two_vector_game_symmetrization_and_exclusion {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q) (t p : V → ℝ) :
    let k : ℝ := (q : ℝ) - 1
    let h : ℝ := (q : ℝ) - 2
    let mg : ℝ := (q : ℝ) * h
    let T : ℝ := ∑ i : V, t i
    let P : ℝ := ∑ i : V, p i
    let u : V → ℝ := fun i => t i + k * p i
    let v : V → ℝ := fun i => p i + k * t i
    let s : V → ℝ := fun i => (D.A *ᵥ u) i + t i - T
    let s' : V → ℝ := fun i => (D.Aᵀ *ᵥ v) i + p i - P
    let Ep : ℝ := (∑ i : V, (t i) ^ 2) + dotProduct u (D.F *ᵥ u) / mg - T ^ 2
    let Em : ℝ := (∑ i : V, (p i) ^ 2) + dotProduct v (D.F *ᵥ v) / mg - P ^ 2
    ((∀ i, (D.F *ᵥ u) i + s i + k * s' i = mg * (D.Aᵀ *ᵥ t) i) ∧
     (∀ i, (D.F *ᵥ v) i + s' i + k * s i = mg * (D.A *ᵥ p) i)) ∧
    (mg * Ep = mg * dotProduct t s - dotProduct u (fun i => s i + k * s' i) ∧
     mg * (Ep + Em) = -2 * (dotProduct u s + dotProduct v s')) ∧
    ((∀ i, 0 ≤ t i) → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ s i) → (∀ i, 0 ≤ s' i) →
      (D.SatisfiesThreshold q → D.rev.SatisfiesThreshold q →
        dotProduct u s + dotProduct v s' = 0 ∧
        (¬ ((∀ i, 0 < s i) ∧ (∀ i, 0 < s' i)))) ∧
      (D.SatisfiesThreshold q →
        dotProduct u (fun i => s i + k * s' i) ≤ mg * ∑ i : V, t i * max 0 (s i - t i))) := by
  intro k h mg T P u v s s' Ep Em
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hmg_pos : 0 < mg := mul_pos hq_pos hh_pos
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  have hsum_u : ∑ i : V, u i = T + k * P := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, T, P]
  have hsum_v : ∑ i : V, v i = P + k * T := by
    simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, T, P]
  -- Exact `F *ᵥ w` formula
  have hF_mv : ∀ w : V → ℝ, ∀ i : V,
      (D.F *ᵥ w) i = (∑ j : V, w j) - w i - (D.A *ᵥ w) i - (D.Aᵀ *ᵥ w) i := fun w i => by
    have hF := D.F_eq_J_sub
    have := congrArg (fun M : Matrix V V ℝ => (M *ᵥ w) i) hF
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      Finset.sum_sub_distrib, sub_mul, Matrix.one_apply] using this
  -- Part 1: Symmetrization identities
  have hsym1 : ∀ i, (D.F *ᵥ u) i + s i + k * s' i = mg * (D.Aᵀ *ᵥ t) i := fun i => by
    rw [hF_mv u i, hsum_u]
    have hATu : (D.Aᵀ *ᵥ u) i = (D.Aᵀ *ᵥ t) i + k * (D.Aᵀ *ᵥ p) i := by
      change (D.Aᵀ *ᵥ (t + k • p)) i = _; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hATv : (D.Aᵀ *ᵥ v) i = (D.Aᵀ *ᵥ p) i + k * (D.Aᵀ *ᵥ t) i := by
      change (D.Aᵀ *ᵥ (p + k • t)) i = _; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hATu]; dsimp only [s, s', u]; rw [hATv]; dsimp only [mg, h, k]; ring
  have hsym2 : ∀ i, (D.F *ᵥ v) i + s' i + k * s i = mg * (D.A *ᵥ p) i := fun i => by
    rw [hF_mv v i, hsum_v]
    have hAv : (D.A *ᵥ v) i = (D.A *ᵥ p) i + k * (D.A *ᵥ t) i := by
      change (D.A *ᵥ (p + k • t)) i = _; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hAu : (D.A *ᵥ u) i = (D.A *ᵥ t) i + k * (D.A *ᵥ p) i := by
      change (D.A *ᵥ (t + k • p)) i = _; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hAv]; dsimp only [s, s', v]; rw [hAu]; dsimp only [mg, h, k]; ring
  -- Helper: `tᵀ A u = uᵀ Aᵀ t`
  have hadj_swap : ∀ x y : V → ℝ, dotProduct x (D.A *ᵥ y) = dotProduct y (D.Aᵀ *ᵥ x) := fun x y => by
    rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, dotProduct_comm]
  -- Part 2: Exact deficit identities `(2)`
  have hE1 : mg * Ep = mg * dotProduct t s - dotProduct u (fun i => s i + k * s' i) := by
    have hFu : dotProduct u (D.F *ᵥ u) =
        mg * dotProduct u (D.Aᵀ *ᵥ t) - dotProduct u (fun i => s i + k * s' i) := by
      have h1 : ∀ i, (D.F *ᵥ u) i = mg * (D.Aᵀ *ᵥ t) i - (s i + k * s' i) := fun i => by
        linarith [hsym1 i]
      simp only [dotProduct, h1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have htAu : dotProduct t (D.A *ᵥ u) = dotProduct t s - (∑ i : V, (t i) ^ 2) + T ^ 2 := by
      have h1 : dotProduct t s = dotProduct t (D.A *ᵥ u) + (∑ i : V, (t i) ^ 2) - T ^ 2 := by
        simp only [dotProduct, s, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, T, sq]
      linarith
    have hmgEp : mg * Ep = mg * ((∑ i : V, (t i) ^ 2) - T ^ 2) + dotProduct u (D.F *ᵥ u) := by
      dsimp only [Ep]; field_simp [hmg_pos.ne']; ring
    rw [hmgEp, hFu, ← hadj_swap t u, htAu]; ring
  have hE2 : mg * Em = mg * dotProduct p s' - dotProduct v (fun i => s' i + k * s i) := by
    have hFv : dotProduct v (D.F *ᵥ v) =
        mg * dotProduct v (D.A *ᵥ p) - dotProduct v (fun i => s' i + k * s i) := by
      have h1 : ∀ i, (D.F *ᵥ v) i = mg * (D.A *ᵥ p) i - (s' i + k * s i) := fun i => by
        linarith [hsym2 i]
      simp only [dotProduct, h1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have hpATv : dotProduct p (D.Aᵀ *ᵥ v) = dotProduct p s' - (∑ i : V, (p i) ^ 2) + P ^ 2 := by
      have h1 : dotProduct p s' = dotProduct p (D.Aᵀ *ᵥ v) + (∑ i : V, (p i) ^ 2) - P ^ 2 := by
        simp only [dotProduct, s', mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, P, sq]
      linarith
    have hmgEm : mg * Em = mg * ((∑ i : V, (p i) ^ 2) - P ^ 2) + dotProduct v (D.F *ᵥ v) := by
      dsimp only [Em]; field_simp [hmg_pos.ne']; ring
    have hsw : dotProduct v (D.A *ᵥ p) = dotProduct p (D.Aᵀ *ᵥ v) := hadj_swap v p
    rw [hmgEm, hFv, hsw, hpATv]; ring
  have hsum_id : mg * (Ep + Em) = -2 * (dotProduct u s + dotProduct v s') := by
    have hcomb1 : ∀ i, u i + k * v i = mg * t i + 2 * u i := fun i => by
      dsimp only [u, v, mg, h, k]; ring
    have hcomb2 : ∀ i, v i + k * u i = mg * p i + 2 * v i := fun i => by
      dsimp only [u, v, mg, h, k]; ring
    have hs1 : dotProduct t (fun i => mg * s i) - dotProduct u (fun i => s i + k * s' i) +
        (dotProduct p (fun i => mg * s' i) - dotProduct v (fun i => s' i + k * s i)) =
        -2 * (dotProduct u s + dotProduct v s') := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib]
      have hsub1 : ∀ i : V, (mg * t i - u i - k * v i) * s i = (-2 * u i) * s i := fun i => by
        have := hcomb1 i; nlinarith
      have hsub2 : ∀ i : V, (mg * p i - v i - k * u i) * s' i = (-2 * v i) * s' i := fun i => by
        have := hcomb2 i; nlinarith
      have ha : ∑ i : V, t i * (mg * s i) = ∑ i : V, mg * t i * s i :=
        Finset.sum_congr rfl fun i _ => by ring
      have hb : ∑ i : V, u i * (k * s' i) = ∑ i : V, k * u i * s' i :=
        Finset.sum_congr rfl fun i _ => by ring
      have hc : ∑ i : V, p i * (mg * s' i) = ∑ i : V, mg * p i * s' i :=
        Finset.sum_congr rfl fun i _ => by ring
      have hd : ∑ i : V, v i * (k * s i) = ∑ i : V, k * v i * s i :=
        Finset.sum_congr rfl fun i _ => by ring
      have hsum_A : ∑ i : V, (mg * t i * s i - u i * s i - k * v i * s i) =
          ∑ i : V, (-2 * u i) * s i :=
        Finset.sum_congr rfl fun i _ => by
          have := hsub1 i; linarith
      have hsum_B : ∑ i : V, (mg * p i * s' i - v i * s' i - k * u i * s' i) =
          ∑ i : V, (-2 * v i) * s' i :=
        Finset.sum_congr rfl fun i _ => by
          have := hsub2 i; linarith
      simp only [Finset.sum_sub_distrib] at hsum_A hsum_B
      have hL1 : ∑ i : V, (-2 * u i) * s i = -2 * ∑ i : V, u i * s i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hL2 : ∑ i : V, (-2 * v i) * s' i = -2 * ∑ i : V, v i * s' i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith [ha, hb, hc, hd, hsum_A, hsum_B, hL1, hL2]
    have hE1' : mg * Ep = dotProduct t (fun i => mg * s i) - dotProduct u (fun i => s i + k * s' i) := by
      rw [hE1]; congr 1; simp [dotProduct, Finset.mul_sum, mul_left_comm]
    have hE2' : mg * Em = dotProduct p (fun i => mg * s' i) - dotProduct v (fun i => s' i + k * s i) := by
      rw [hE2]; congr 1; simp [dotProduct, Finset.mul_sum, mul_left_comm]
    linarith [hE1', hE2', hs1]
  -- Part 3 & 4: Threshold bounds
  refine ⟨⟨hsym1, hsym2⟩, ⟨hE1, hsum_id⟩, fun ht_nn hp_nn hs_nn hs'_nn => ?_⟩
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => ht_nn i
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun i _ => hp_nn i
  have hu_nn : ∀ i, 0 ≤ u i := fun i => add_nonneg (ht_nn i) (mul_nonneg hk_pos.le (hp_nn i))
  have hv_nn : ∀ i, 0 ≤ v i := fun i => add_nonneg (hp_nn i) (mul_nonneg hk_pos.le (ht_nn i))
  have hEp_ge : D.SatisfiesThreshold q → 0 ≤ Ep := fun hV => by
    have htest := hV (fun i => u i / (q : ℝ)) T (fun i => div_nonneg (hu_nn i) hq_pos.le) hT_nn
    have hres : ∀ i, max 0 (T - (q : ℝ) * (D.A *ᵥ fun j => u j / (q : ℝ)) i) ≤ t i := fun i => by
      have hAu : (q : ℝ) * (D.A *ᵥ fun j => u j / (q : ℝ)) i = (D.A *ᵥ u) i := by
        rw [show (fun j => u j / (q : ℝ)) = (1 / (q : ℝ)) • u by ext j; simp [div_eq_inv_mul],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hq_pos.ne']
      rw [hAu]; exact max_le (ht_nn i) (by dsimp only [s] at hs_nn; linarith [hs_nn i])
    have hsq : ∑ i : V, (max 0 (T - (q : ℝ) * (D.A *ᵥ fun j => u j / (q : ℝ)) i)) ^ 2 ≤
        ∑ i : V, (t i) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (le_max_left _ _) (hres i) 2
    have hFscale : ((q : ℝ) / h) * dotProduct (fun j => u j / (q : ℝ))
        (D.F *ᵥ fun j => u j / (q : ℝ)) = dotProduct u (D.F *ᵥ u) / mg := by
      have hsc : (fun j => u j / (q : ℝ)) = (1 / (q : ℝ)) • u := by ext j; simp [div_eq_inv_mul]
      rw [hsc, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [mg]; field_simp [hq_pos.ne', hh_pos.ne']
    dsimp only [OrientedDigraph.Vval] at htest
    have hle : D.Vval q (fun i => u i / (q : ℝ)) T ≤ (∑ i : V, (t i) ^ 2) + dotProduct u (D.F *ᵥ u) / mg := by
      dsimp only [OrientedDigraph.Vval]; rw [hFscale]; linarith [hsq]
    dsimp only [Ep]; linarith [htest, hle]
  have hEm_ge : D.rev.SatisfiesThreshold q → 0 ≤ Em := fun hVr => by
    have htest := hVr (fun i => v i / (q : ℝ)) P (fun i => div_nonneg (hv_nn i) hq_pos.le) hP_nn
    have hres : ∀ i, max 0 (P - (q : ℝ) * (D.rev.A *ᵥ fun j => v j / (q : ℝ)) i) ≤ p i := fun i => by
      have hAv : (q : ℝ) * (D.rev.A *ᵥ fun j => v j / (q : ℝ)) i = (D.Aᵀ *ᵥ v) i := by
        rw [D.rev_A, show (fun j => v j / (q : ℝ)) = (1 / (q : ℝ)) • v by ext j; simp [div_eq_inv_mul],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hq_pos.ne']
      rw [hAv]; exact max_le (hp_nn i) (by dsimp only [s'] at hs'_nn; linarith [hs'_nn i])
    have hsq : ∑ i : V, (max 0 (P - (q : ℝ) * (D.rev.A *ᵥ fun j => v j / (q : ℝ)) i)) ^ 2 ≤
        ∑ i : V, (p i) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (le_max_left _ _) (hres i) 2
    have hFscale : ((q : ℝ) / h) * dotProduct (fun j => v j / (q : ℝ))
        (D.rev.F *ᵥ fun j => v j / (q : ℝ)) = dotProduct v (D.F *ᵥ v) / mg := by
      rw [D.rev_F]
      have hsc : (fun j => v j / (q : ℝ)) = (1 / (q : ℝ)) • v := by ext j; simp [div_eq_inv_mul]
      rw [hsc, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [mg]; field_simp [hq_pos.ne', hh_pos.ne']
    have hle : D.rev.Vval q (fun i => v i / (q : ℝ)) P ≤
        (∑ i : V, (p i) ^ 2) + dotProduct v (D.F *ᵥ v) / mg := by
      dsimp only [OrientedDigraph.Vval]; rw [hFscale]; linarith [hsq]
    dsimp only [Em]; linarith [htest, hle]
  refine ⟨fun hV hVr => ?_, fun hV => ?_⟩
  · have hnn1 : 0 ≤ dotProduct u s := Finset.sum_nonneg fun i _ => mul_nonneg (hu_nn i) (hs_nn i)
    have hnn2 : 0 ≤ dotProduct v s' := Finset.sum_nonneg fun i _ => mul_nonneg (hv_nn i) (hs'_nn i)
    have hEp0 : 0 ≤ Ep := hEp_ge hV
    have hEm0 : 0 ≤ Em := hEm_ge hVr
    have hsum0 : dotProduct u s + dotProduct v s' = 0 := by
      have hle0 : dotProduct u s + dotProduct v s' ≤ 0 := by
        have : 0 ≤ mg * (Ep + Em) := mul_nonneg hmg_pos.le (add_nonneg hEp0 hEm0)
        linarith [hsum_id]
      linarith [hnn1, hnn2, hle0]
    refine ⟨hsum0, fun ⟨hs_pos, hs'_pos⟩ => ?_⟩
    by_cases hzero : (∀ i, t i = 0) ∧ (∀ i, p i = 0)
    · obtain ⟨i⟩ := ‹Nonempty V›
      have := hs_pos i
      simp [s, Matrix.mulVec, dotProduct, u, T, hzero.1, hzero.2] at this
    · have hpos_sum : 0 < dotProduct u s + dotProduct v s' := by
        by_contra hc; push Not at hc
        have hu0 : ∀ i, u i * s i = 0 := fun i => by
          have hs0 : ∑ j : V, u j * s j = 0 := by
            have : dotProduct u s = 0 := le_antisymm (by linarith [hnn2, hc]) hnn1
            simpa [dotProduct] using this
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hu_nn j) (hs_nn j))).mp hs0 i (Finset.mem_univ i)
        have ht0 : ∀ i, t i = 0 := fun i => by
          have hui : u i = 0 := (mul_eq_zero.mp (hu0 i)).resolve_right (hs_pos i).ne'
          have : t i ≤ 0 := by linarith [mul_nonneg hk_pos.le (hp_nn i), hui]
          exact le_antisymm this (ht_nn i)
        have hp0 : ∀ i, p i = 0 := fun i => by
          have hui : u i = 0 := (mul_eq_zero.mp (hu0 i)).resolve_right (hs_pos i).ne'
          have : k * p i = 0 := by linarith [ht0 i, hui]
          exact (mul_eq_zero.mp this).resolve_left hk_pos.ne'
        exact hzero ⟨ht0, hp0⟩
      linarith [hsum0, hpos_sum]
  · -- One-sided clipped bound `(3)`
    have htest := hV (fun i => u i / (q : ℝ)) T (fun i => div_nonneg (hu_nn i) hq_pos.le) hT_nn
    have hFscale : ((q : ℝ) / h) * dotProduct (fun j => u j / (q : ℝ))
        (D.F *ᵥ fun j => u j / (q : ℝ)) = dotProduct u (D.F *ᵥ u) / mg := by
      have hsc : (fun j => u j / (q : ℝ)) = (1 / (q : ℝ)) • u := by ext j; simp [div_eq_inv_mul]
      rw [hsc, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [mg]; field_simp [hq_pos.ne', hh_pos.ne']
    have hres_eq : ∀ i, max 0 (T - (q : ℝ) * (D.A *ᵥ fun j => u j / (q : ℝ)) i) =
        max 0 (t i - s i) := fun i => by
      have hAu : (q : ℝ) * (D.A *ᵥ fun j => u j / (q : ℝ)) i = (D.A *ᵥ u) i := by
        rw [show (fun j => u j / (q : ℝ)) = (1 / (q : ℝ)) • u by ext j; simp [div_eq_inv_mul],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hq_pos.ne']
      rw [hAu]; congr 1; dsimp only [s]; ring
    have hpw : ∀ i, t i * s i - (t i) ^ 2 + (max 0 (t i - s i)) ^ 2 ≤ t i * max 0 (s i - t i) := by
      intro i; by_cases hts : t i ≤ s i
      · rw [max_eq_left (by linarith : t i - s i ≤ 0), max_eq_right (by linarith : 0 ≤ s i - t i)]
        nlinarith [ht_nn i]
      · push Not at hts
        rw [max_eq_right (by linarith : 0 ≤ t i - s i), max_eq_left (by linarith : s i - t i ≤ 0)]
        nlinarith [hs_nn i, hts]
    have hsum_pw : dotProduct t s - (∑ i : V, (t i) ^ 2) +
        ∑ i : V, (max 0 (t i - s i)) ^ 2 ≤ ∑ i : V, t i * max 0 (s i - t i) := by
      calc dotProduct t s - (∑ i : V, (t i) ^ 2) + ∑ i : V, (max 0 (t i - s i)) ^ 2
          = ∑ i : V, (t i * s i - (t i) ^ 2 + (max 0 (t i - s i)) ^ 2) := by
              simp only [dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ ≤ ∑ i : V, t i * max 0 (s i - t i) := Finset.sum_le_sum fun i _ => hpw i
    have hV_ge : 0 ≤ (∑ i : V, (max 0 (t i - s i)) ^ 2) + dotProduct u (D.F *ᵥ u) / mg - T ^ 2 := by
      dsimp only [OrientedDigraph.Vval] at htest; simp_rw [hres_eq] at htest; rw [hFscale] at htest; linarith
    have hdiff : dotProduct t s - Ep ≤ ∑ i : V, t i * max 0 (s i - t i) := by
      dsimp only [Ep]; linarith [hV_ge, hsum_pw]
    have hmul := mul_le_mul_of_nonneg_left hdiff hmg_pos.le
    linarith [hE1, hmul]

/-! ## §2. Turn 37 Theorem 4: All-`q` Stationarity Certificate -/

/-- **Theorem 2 — Turn 37 §5 Thm 4 (`(14)`): All-`q` Stationarity Certificate.**
Any nonnegative vectors `a, b` with `∑ a = q`, `F b ≥ h Aᵀ a`, and `a / q + A b ≤ 1` exclude:
1. every threshold stationarity failure `x, y ≥ 0`, `q A x + y ≥ 1`, `F x ≤ h Aᵀ y`, `∑ y < 1`;
2. every strict two-vector game `t, p ≥ 0`, `s > 0`, `s' > 0`! -/
theorem all_q_stationarity_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q) (a b : V → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha_sum : ∑ i : V, a i = (q : ℝ))
    (hFb : ∀ i, ((q : ℝ) - 2) * (D.Aᵀ *ᵥ a) i ≤ (D.F *ᵥ b) i)
    (hAb : ∀ i, a i / (q : ℝ) + (D.A *ᵥ b) i ≤ 1) :
    (∀ x y : V → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ i, 1 ≤ (q : ℝ) * (D.A *ᵥ x) i + y i) →
      (∀ i, (D.F *ᵥ x) i ≤ ((q : ℝ) - 2) * (D.Aᵀ *ᵥ y) i) →
      1 ≤ ∑ i : V, y i) ∧
    (∀ t p : V → ℝ, (∀ i, 0 ≤ t i) → (∀ i, 0 ≤ p i) →
      ¬ ((∀ i, 0 < (D.A *ᵥ (fun j => t j + ((q : ℝ) - 1) * p j)) i + t i - ∑ j : V, t j) ∧
         (∀ i, 0 < (D.Aᵀ *ᵥ (fun j => p j + ((q : ℝ) - 1) * t j)) i + p i - ∑ j : V, p j))) := by
  have hh_pos : 0 < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hk_pos : 0 < (q : ℝ) - 1 := by linarith
  have hcore : ∀ x y : V → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ i, (D.F *ᵥ x) i ≤ ((q : ℝ) - 2) * (D.Aᵀ *ᵥ y) i) →
      (∑ i : V, (a i / (q : ℝ)) * ((q : ℝ) * (D.A *ᵥ x) i + y i)) ≤ ∑ i : V, y i := by
    intro x y hx_nn hy_nn hFx
    have hstep1 : ∑ i : V, (a i / (q : ℝ)) * ((q : ℝ) * (D.A *ᵥ x) i + y i) =
        dotProduct a (fun i => y i / (q : ℝ)) + dotProduct x (D.Aᵀ *ᵥ a) := by
      have hs : dotProduct a (D.A *ᵥ x) = dotProduct x (D.Aᵀ *ᵥ a) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, dotProduct_comm]
      rw [← hs]
      calc ∑ i : V, (a i / (q : ℝ)) * ((q : ℝ) * (D.A *ᵥ x) i + y i)
          = ∑ i : V, (a i * (y i / (q : ℝ)) + a i * (D.A *ᵥ x) i) :=
            Finset.sum_congr rfl fun i _ => by field_simp [hq_pos.ne']; ring
        _ = _ := Finset.sum_add_distrib
    have hstep2 : dotProduct x (D.Aᵀ *ᵥ a) ≤ dotProduct b (D.F *ᵥ x) / ((q : ℝ) - 2) := by
      have h1 : ((q : ℝ) - 2) * dotProduct x (D.Aᵀ *ᵥ a) ≤ dotProduct x (D.F *ᵥ b) := by
        calc ((q : ℝ) - 2) * dotProduct x (D.Aᵀ *ᵥ a)
            = ∑ i : V, x i * (((q : ℝ) - 2) * (D.Aᵀ *ᵥ a) i) := by
                simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i : V, x i * (D.F *ᵥ b) i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hFb i) (hx_nn i)
      have hFsym : dotProduct x (D.F *ᵥ b) = dotProduct b (D.F *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, D.F_transpose, dotProduct_comm]
      rw [hFsym] at h1
      exact (le_div_iff₀ hh_pos).mpr (by linarith)
    have hstep3 : dotProduct b (D.F *ᵥ x) / ((q : ℝ) - 2) ≤ dotProduct y (D.A *ᵥ b) := by
      have h1 : dotProduct b (D.F *ᵥ x) ≤ ((q : ℝ) - 2) * dotProduct b (D.Aᵀ *ᵥ y) := by
        calc dotProduct b (D.F *ᵥ x)
            ≤ ∑ i : V, b i * (((q : ℝ) - 2) * (D.Aᵀ *ᵥ y) i) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hFx i) (hb_nn i)
          _ = _ := by simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hsw : dotProduct b (D.Aᵀ *ᵥ y) = dotProduct y (D.A *ᵥ b) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
      rw [hsw] at h1
      exact (div_le_iff₀ hh_pos).mpr (by linarith)
    have hstep4 : dotProduct a (fun i => y i / (q : ℝ)) + dotProduct y (D.A *ᵥ b) ≤ ∑ i : V, y i := by
      calc dotProduct a (fun i => y i / (q : ℝ)) + dotProduct y (D.A *ᵥ b)
          = ∑ i : V, y i * (a i / (q : ℝ) + (D.A *ᵥ b) i) := by
              simp only [dotProduct, mul_add, Finset.sum_add_distrib]
              exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)
        _ ≤ ∑ i : V, y i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAb i) (hy_nn i)
        _ = ∑ i : V, y i := by simp
    linarith [hstep1, hstep2, hstep3, hstep4]
  refine ⟨fun x y hx_nn hy_nn hcov hFx => ?_, fun t p ht_nn hp_nn ⟨hs_pos, hs'_pos⟩ => ?_⟩
  · have h1 : 1 ≤ ∑ i : V, (a i / (q : ℝ)) * ((q : ℝ) * (D.A *ᵥ x) i + y i) := by
      calc (1 : ℝ) = ∑ i : V, a i / (q : ℝ) := by rw [← Finset.sum_div, ha_sum, div_self hq_pos.ne']
        _ = ∑ i : V, (a i / (q : ℝ)) * 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcov i) (div_nonneg (ha_nn i) hq_pos.le)
    exact le_trans h1 (hcore x y hx_nn hy_nn hFx)
  · set T : ℝ := ∑ j : V, t j
    set P : ℝ := ∑ j : V, p j
    set u : V → ℝ := fun j => t j + ((q : ℝ) - 1) * p j
    have hT_pos : 0 < T := by
      by_contra hc; push Not at hc
      have hT0 : T = 0 := le_antisymm hc (Finset.sum_nonneg fun j _ => ht_nn j)
      have ht0 : ∀ j, t j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht_nn i).mp hT0 j (Finset.mem_univ j)
      -- Sum `s'` over `V`? Actually take `i` with `a i > 0` (exists since `∑ a = q > 0`), wait `t = 0` makes `s'_i = (Aᵀ p)_i + p_i - P`
      -- Better: `hsym2` gives `F p + s' + k s = m_g A p`? Use `∑_i (s'_i) = ∑_i (d^+_i - 1) p_i`? No, check `v = p` and `s = (q-1) A p`!
      -- On `t = 0`, `s' = Aᵀ p + p - P 1 > 0` gives strict reverse CH witness, Wait: does `(14)` exclude `t = 0, s' > 0`?
      -- Check `hsym1`: `F u + s + k s' = m_g Aᵀ t = 0`! Since `F u ≥ 0, s > 0, k s' > 0`, CONTRADICTION!
      have hex_i : ∃ i : V, True := by
        by_contra hno; push Not at hno
        have : ∑ i : V, a i = 0 := Finset.sum_eq_zero fun i _ => False.elim (hno i)
        linarith [ha_sum, hq_pos]
      obtain ⟨i, _⟩ := hex_i
      have : Nonempty V := ⟨i⟩
      have ⟨⟨hsym1, _⟩, _, _⟩ := two_vector_game_symmetrization_and_exclusion D hq t p
      have h1 := hsym1 i
      have hAT0 : (D.Aᵀ *ᵥ t) i = 0 := by simp [Matrix.mulVec, dotProduct, ht0]
      rw [hAT0, mul_zero] at h1
      have hFu_nn : 0 ≤ (D.F *ᵥ u) i := Finset.sum_nonneg fun j _ =>
        mul_nonneg (D.F_nn i j) (add_nonneg (ht_nn j) (mul_nonneg hk_pos.le (hp_nn j)))
      have hs'_i := hs'_pos i
      have hs_i := hs_pos i
      dsimp only [u, T, P] at h1 hs'_i hs_i hFu_nn
      have hmul_s' : 0 < ((q : ℝ) - 1) * ((D.Aᵀ *ᵥ fun j => p j + ((q : ℝ) - 1) * t j) i + p i - ∑ j : V, p j) :=
        mul_pos hk_pos hs'_i
      linarith [h1, hFu_nn, hs_i, hmul_s']
    have : Nonempty V := by
      by_contra hno; rw [not_nonempty_iff] at hno
      have : ∑ i : V, a i = 0 := Finset.sum_eq_zero fun i _ => (hno.false i).elim
      linarith [ha_sum, hq_pos]
    have ⟨⟨hsym1, _⟩, _, _⟩ := two_vector_game_symmetrization_and_exclusion D hq t p
    let x : V → ℝ := fun i => u i / ((q : ℝ) * T)
    let y : V → ℝ := fun i => t i / T
    have hx_nn : ∀ i, 0 ≤ x i := fun i =>
      div_nonneg (add_nonneg (ht_nn i) (mul_nonneg hk_pos.le (hp_nn i))) (mul_pos hq_pos hT_pos).le
    have hy_nn : ∀ i, 0 ≤ y i := fun i => div_nonneg (ht_nn i) hT_pos.le
    have hy_sum : ∑ i : V, y i = 1 := by rw [← Finset.sum_div]; exact div_self hT_pos.ne'
    have hcov_lt : ∀ i, 1 < (q : ℝ) * (D.A *ᵥ x) i + y i := fun i => by
      have hAx : (q : ℝ) * (D.A *ᵥ x) i = (D.A *ᵥ u) i / T := by
        rw [show x = (1 / ((q : ℝ) * T)) • u by ext j; simp [x, div_eq_inv_mul],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hq_pos.ne', hT_pos.ne']
      rw [hAx]; dsimp only [y]
      rw [show (D.A *ᵥ u) i / T + t i / T = ((D.A *ᵥ u) i + t i) / T by ring, one_lt_div hT_pos]
      linarith [hs_pos i]
    have hFx : ∀ i, (D.F *ᵥ x) i ≤ ((q : ℝ) - 2) * (D.Aᵀ *ᵥ y) i := fun i => by
      have h1 : (D.F *ᵥ u) i ≤ (q : ℝ) * ((q : ℝ) - 2) * (D.Aᵀ *ᵥ t) i := by
        have hs_i := hs_pos i
        have hs'_i := hs'_pos i
        have hsym_i := hsym1 i
        have hk_s' : 0 < ((q : ℝ) - 1) * ((D.Aᵀ *ᵥ fun j => p j + ((q : ℝ) - 1) * t j) i + p i - P) :=
          mul_pos hk_pos hs'_i
        dsimp only [u, T, P] at hsym_i hk_s' hs_i ⊢
        linarith [hsym_i, hs_i, hk_s']
      have hFx_eq : (D.F *ᵥ x) i = (D.F *ᵥ u) i / ((q : ℝ) * T) := by
        rw [show x = (1 / ((q : ℝ) * T)) • u by ext j; simp [x, div_eq_inv_mul],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div]
      have hATy_eq : (D.Aᵀ *ᵥ y) i = (D.Aᵀ *ᵥ t) i / T := by
        rw [show y = (1 / T) • t by ext j; simp [y, div_eq_inv_mul],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [hFx_eq, hATy_eq, div_le_iff₀ (mul_pos hq_pos hT_pos)]
      have : ((q : ℝ) - 2) * ((D.Aᵀ *ᵥ t) i / T) * ((q : ℝ) * T) =
          (q : ℝ) * ((q : ℝ) - 2) * (D.Aᵀ *ᵥ t) i := by field_simp [hT_pos.ne']
      linarith [h1, this]
    have hstrict : 1 < ∑ i : V, (a i / (q : ℝ)) * ((q : ℝ) * (D.A *ᵥ x) i + y i) := by
      have hex_a : ∃ i : V, 0 < a i := by
        by_contra hc; push Not at hc
        have : ∑ i : V, a i ≤ 0 := Finset.sum_nonpos fun i _ => hc i
        linarith [ha_sum]
      obtain ⟨i0, hi0⟩ := hex_a
      calc (1 : ℝ) = ∑ i : V, a i / (q : ℝ) := by rw [← Finset.sum_div, ha_sum, div_self hq_pos.ne']
        _ = ∑ i : V, (a i / (q : ℝ)) * 1 := by simp
        _ < ∑ i : V, (a i / (q : ℝ)) * ((q : ℝ) * (D.A *ᵥ x) i + y i) :=
            Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hcov_lt i).le (div_nonneg (ha_nn i) hq_pos.le))
              ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hcov_lt i0) (div_pos hi0 hq_pos)⟩
    have hle := hcore x y hx_nn hy_nn hFx
    linarith [hstrict, hle, hy_sum]

/-! ## §3. Turn 41 §2 & Turn 43 §3: Adaptive Radius-`h` Shipments & Projections -/

/-- Radius-`r` stochastic shipment matrix on `D` (row sums `1`, supported on `Within r`). -/
structure RadiusShipment {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (r : ℕ) where
  M : Matrix V V ℝ
  nn : ∀ i j, 0 ≤ M i j
  row_sum : ∀ i, ∑ j : V, M i j = 1
  supp : ∀ i j, 0 < M i j → D.Within r i j

/-- Destination marginal `p = Mᵀ x` of a shipment `M` on input `x`. -/
def RadiusShipment.marg {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} {r : ℕ} (S : RadiusShipment D r) (x : V → ℝ) : V → ℝ :=
  S.Mᵀ *ᵥ x

/-- Property `(R1)` at input `x` and cutoff `q` (`h = q - 2`). -/
def SatisfiesR1 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℕ) (x : V → ℝ) : Prop :=
  ∃ S : RadiusShipment D (q - 2),
    (q : ℝ) * ((q : ℝ) - 2) * (dotProduct (S.marg x) (D.A *ᵥ x)) ^ 2 ≤
      dotProduct x (D.F *ᵥ x) * (1 - ∑ j : V, (S.marg x j) ^ 2)

/-- **Theorem 3 — Turn 41 `(1)–(2)` & Turn 43 `(R1)`:**
For any probability `x ≥ 0`, `(R1)` implies `D_{q, q-2} ≥ 0` uniformly for ALL prices `v ≥ 0`
and implies the full threshold inequality `V_D(x; b) ≥ b^2` (for all `x ≥ 0, b ≥ 0` once `(R1)` holds on all probabilities). -/
theorem adaptive_radius_h_shipment_criterion {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q) :
    (∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∑ i : V, x i = 1 → SatisfiesR1 D q x →
      ∀ v : V → ℝ, (∀ j, 0 ≤ v j) →
        ∀ l : V → ℝ, (∀ i, 0 ≤ l i) →
          (∀ i j, D.Within (q - 2) i j → l i ≤ (D.A *ᵥ x) j + v j) →
          (dotProduct x l) ^ 2 ≤ (∑ j : V, (v j) ^ 2) +
            dotProduct x (D.F *ᵥ x) / ((q : ℝ) * ((q : ℝ) - 2))) ∧
    ((∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∑ i : V, x i = 1 → SatisfiesR1 D q x) →
      D.SatisfiesThreshold q) := by
  have hh_pos : 0 < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hmg_pos : 0 < (q : ℝ) * ((q : ℝ) - 2) := mul_pos hq_pos hh_pos
  have hpart1 : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → ∑ i : V, x i = 1 → SatisfiesR1 D q x →
      ∀ v : V → ℝ, (∀ j, 0 ≤ v j) →
        ∀ l : V → ℝ, (∀ i, 0 ≤ l i) →
          (∀ i j, D.Within (q - 2) i j → l i ≤ (D.A *ᵥ x) j + v j) →
          (dotProduct x l) ^ 2 ≤ (∑ j : V, (v j) ^ 2) +
            dotProduct x (D.F *ᵥ x) / ((q : ℝ) * ((q : ℝ) - 2)) := by
    intro x hx_nn hx_sum ⟨S, hR1⟩ v hv_nn l hl_nn hl
    set p : V → ℝ := S.marg x
    set Cx : ℝ := dotProduct x (D.F *ᵥ x) / ((q : ℝ) * ((q : ℝ) - 2))
    have hp_nn : ∀ j, 0 ≤ p j := fun j =>
      Finset.sum_nonneg fun i _ => mul_nonneg (S.nn i j) (hx_nn i)
    have hCx_nn : 0 ≤ Cx := div_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nn i j) (hx_nn j)))
      hmg_pos.le
    have hp_sum : ∑ j : V, p j = 1 := by
      simp only [p, RadiusShipment.marg, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      calc ∑ i : V, ∑ j : V, S.M i j * x i
          = ∑ i : V, (∑ j : V, S.M i j) * x i := Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i : V, x i := by simp_rw [S.row_sum, one_mul]
        _ = 1 := hx_sum
    have hp_sq_le1 : ∑ j : V, (p j) ^ 2 ≤ 1 := by
      calc ∑ j : V, (p j) ^ 2
          ≤ ∑ j : V, p j * 1 := Finset.sum_le_sum fun j _ => by
              have hle1 : p j ≤ 1 := by
                rw [← hp_sum]; exact Finset.single_le_sum (fun k _ => hp_nn k) (Finset.mem_univ j)
              nlinarith [hp_nn j]
        _ = 1 := by simp [hp_sum]
    have hW_le : dotProduct x l ≤ dotProduct p (D.A *ᵥ x) + dotProduct p v := by
      calc dotProduct x l
          = ∑ i : V, x i * (l i * ∑ j : V, S.M i j) := by simp_rw [S.row_sum, mul_one]; rfl
        _ = ∑ i : V, ∑ j : V, x i * S.M i j * l i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : V, ∑ j : V, x i * S.M i j * ((D.A *ᵥ x) j + v j) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                by_cases h0 : S.M i j = 0
                · simp [h0]
                · have hpos : 0 < S.M i j := lt_of_le_of_ne (S.nn i j) (Ne.symm h0)
                  exact mul_le_mul_of_nonneg_left (hl i j (S.supp i j hpos))
                    (mul_nonneg (hx_nn i) (S.nn i j))
        _ = dotProduct p (D.A *ᵥ x) + dotProduct p v := by
              rw [Finset.sum_comm]
              simp only [p, RadiusShipment.marg, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                mul_add, Finset.sum_add_distrib]
              exact congrArg₂ (· + ·)
                (Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring)
                (Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring)
    have hpAx_le : (dotProduct p (D.A *ᵥ x)) ^ 2 ≤ Cx * (1 - ∑ j : V, (p j) ^ 2) := by
      dsimp only [Cx]; rw [div_mul_eq_mul_div, le_div_iff₀ hmg_pos]; linarith [hR1]
    have hcs_v : (dotProduct p v) ^ 2 ≤ (∑ j : V, (p j) ^ 2) * (∑ j : V, (v j) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p v
    have hW_nn : 0 ≤ dotProduct p (D.A *ᵥ x) + dotProduct p v := add_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j)
        (Finset.sum_nonneg fun i _ => mul_nonneg (D.A_nn j i) (hx_nn i)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hp_nn j) (hv_nn j))
    have h2ab : (dotProduct p (D.A *ᵥ x) + dotProduct p v) ^ 2 ≤
        (∑ j : V, (v j) ^ 2) + Cx := by
      have ha : dotProduct p (D.A *ᵥ x) ≤ Real.sqrt (1 - ∑ j : V, (p j) ^ 2) * Real.sqrt Cx := by
        rw [← Real.sqrt_mul (sub_nonneg.mpr hp_sq_le1), mul_comm]
        exact Real.le_sqrt_of_sq_le hpAx_le
      have hb : dotProduct p v ≤ Real.sqrt (∑ j : V, (p j) ^ 2) * Real.sqrt (∑ j : V, (v j) ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg (p j))]
        exact Real.le_sqrt_of_sq_le hcs_v
      have hcs2 : (Real.sqrt (1 - ∑ j : V, (p j) ^ 2) * Real.sqrt Cx +
            Real.sqrt (∑ j : V, (p j) ^ 2) * Real.sqrt (∑ j : V, (v j) ^ 2)) ^ 2 ≤
          ((Real.sqrt (1 - ∑ j : V, (p j) ^ 2)) ^ 2 + (Real.sqrt (∑ j : V, (p j) ^ 2)) ^ 2) *
          ((Real.sqrt Cx) ^ 2 + (Real.sqrt (∑ j : V, (v j) ^ 2)) ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt (1 - ∑ j : V, (p j) ^ 2) * Real.sqrt (∑ j : V, (v j) ^ 2) -
          Real.sqrt (∑ j : V, (p j) ^ 2) * Real.sqrt Cx)]
      rw [Real.sq_sqrt (sub_nonneg.mpr hp_sq_le1),
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (p j)),
        Real.sq_sqrt hCx_nn,
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (v j))] at hcs2
      have hsq1 : (dotProduct p (D.A *ᵥ x) + dotProduct p v) ^ 2 ≤
          (Real.sqrt (1 - ∑ j : V, (p j) ^ 2) * Real.sqrt Cx +
            Real.sqrt (∑ j : V, (p j) ^ 2) * Real.sqrt (∑ j : V, (v j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hW_nn (add_le_add ha hb) 2
      linarith [hsq1, hcs2]
    have hWl_nn : 0 ≤ dotProduct x l := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (hl_nn i)
    exact le_trans (pow_le_pow_left₀ hWl_nn hW_le 2) h2ab
  refine ⟨hpart1, fun hall x b hx_nn hb_nn => ?_⟩
  set X : ℝ := ∑ i : V, x i
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun i _ => hx_nn i
  by_cases hX0 : X = 0
  · have hx0 : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx_nn j).mp hX0 i (Finset.mem_univ i)
    dsimp only [OrientedDigraph.Vval]
    have h1 : ∀ i, (D.A *ᵥ x) i = 0 := fun i => by simp [Matrix.mulVec, dotProduct, hx0]
    have h2 : dotProduct x (D.F *ᵥ x) = 0 := by simp [dotProduct, hx0]
    simp_rw [h1, mul_zero, sub_zero, max_eq_right hb_nn, h2, mul_zero, add_zero]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    nlinarith [sq_nonneg b]
  · have hX_pos : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hX0)
    let x' : V → ℝ := fun i => x i / X
    have hx'_nn : ∀ i, 0 ≤ x' i := fun i => div_nonneg (hx_nn i) hX_pos.le
    have hx'_sum : ∑ i : V, x' i = 1 := by rw [← Finset.sum_div]; exact div_self hX_pos.ne'
    let v : V → ℝ := fun j => max 0 (b / ((q : ℝ) * X) - (D.A *ᵥ x') j)
    let l : V → ℝ := fun _ => b / ((q : ℝ) * X)
    have hres := hpart1 x' hx'_nn hx'_sum (hall x' hx'_nn hx'_sum) v (fun j => le_max_left _ _) l
      (fun _ => div_nonneg hb_nn (mul_pos hq_pos hX_pos).le)
      (fun i j _ => by dsimp only [l, v]; linarith [le_max_right (0 : ℝ) (b / ((q : ℝ) * X) - (D.A *ᵥ x') j)])
    have hl_dot : dotProduct x' l = b / ((q : ℝ) * X) := by
      simp only [dotProduct, l, ← Finset.sum_mul, hx'_sum, one_mul]
    rw [hl_dot] at hres
    have hmul := mul_le_mul_of_nonneg_left hres (sq_nonneg ((q : ℝ) * X))
    have hL : ((q : ℝ) * X) ^ 2 * (b / ((q : ℝ) * X)) ^ 2 = b ^ 2 := by
      field_simp [hq_pos.ne', hX_pos.ne']
    have hRv : ((q : ℝ) * X) ^ 2 * ∑ j : V, (v j) ^ 2 =
        ∑ j : V, (max 0 (b - (q : ℝ) * (D.A *ᵥ x) j)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hAx : (q : ℝ) * X * (D.A *ᵥ x') j = (q : ℝ) * (D.A *ᵥ x) j := by
        rw [show x' = (1 / X) • x by ext i; simp [x', div_eq_inv_mul],
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hX_pos.ne']
      calc ((q : ℝ) * X) ^ 2 * (max 0 (b / ((q : ℝ) * X) - (D.A *ᵥ x') j)) ^ 2
          = ((q : ℝ) * X * max 0 (b / ((q : ℝ) * X) - (D.A *ᵥ x') j)) ^ 2 := by ring
        _ = (max 0 ((q : ℝ) * X * (b / ((q : ℝ) * X) - (D.A *ᵥ x') j))) ^ 2 := by
              rw [mul_max_of_nonneg _ _ (mul_pos hq_pos hX_pos).le, mul_zero]
        _ = (max 0 (b - (q : ℝ) * (D.A *ᵥ x) j)) ^ 2 := by
              congr 2; rw [mul_sub, mul_div_cancel₀ _ (mul_pos hq_pos hX_pos).ne', hAx]
    have hRF : ((q : ℝ) * X) ^ 2 * (dotProduct x' (D.F *ᵥ x') / ((q : ℝ) * ((q : ℝ) - 2))) =
        ((q : ℝ) / ((q : ℝ) - 2)) * dotProduct x (D.F *ᵥ x) := by
      rw [show x' = (1 / X) • x by ext i; simp [x', div_eq_inv_mul],
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp [hq_pos.ne', hh_pos.ne', hX_pos.ne']
    dsimp only [OrientedDigraph.Vval]; linarith [hmul, hL, hRv, hRF]

/-- **Theorem 4 — Turn 43 `(R2)`:**
Any doubly stochastic radius-`h` kernel `P` satisfying `h bᵀ P A_D b ≤ bᵀ F_D b` for all `b ≥ 0`
satisfies `(R1)` for every probability `b`! -/
theorem doubly_stochastic_kernel_satisfies_R1 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q)
    (P : RadiusShipment D (q - 2))
    (hcol : ∀ j, ∑ i : V, P.M i j = 1)
    (hR2 : ∀ b : V → ℝ, (∀ i, 0 ≤ b i) →
      ((q : ℝ) - 2) * dotProduct (P.Mᵀ *ᵥ b) (D.A *ᵥ b) ≤ dotProduct b (D.F *ᵥ b)) :
    ∀ b : V → ℝ, (∀ i, 0 ≤ b i) → ∑ i : V, b i = 1 → SatisfiesR1 D q b := by
  intro b hb_nn hb_sum
  have hh_pos : 0 < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  set g : ℝ := dotProduct b (D.F *ᵥ b)
  set l : ℝ := 1 - ∑ i : V, (b i) ^ 2
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun i _ => mul_nonneg (hb_nn i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nn i j) (hb_nn j))
  have hl_nn : 0 ≤ l := by
    have hsq : ∑ i : V, (b i) ^ 2 ≤ 1 := by
      calc ∑ i : V, (b i) ^ 2
          ≤ ∑ i : V, b i * 1 := Finset.sum_le_sum fun i _ => by
              have hle1 : b i ≤ 1 := by
                rw [← hb_sum]; exact Finset.single_le_sum (fun k _ => hb_nn k) (Finset.mem_univ i)
              nlinarith [hb_nn i]
        _ = 1 := by simp [hb_sum]
    dsimp only [l]; linarith
  by_cases hcase : ((q : ℝ) - 2) * l ≤ (q : ℝ) * g
  · -- Hold!
    let Iship : RadiusShipment D (q - 2) :=
      { M := 1
        nn := fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
        row_sum := fun i => by simp [Matrix.one_apply]
        supp := fun i j h => by
          by_cases heq : i = j
          · subst heq; exact D.Within_zero i (q - 2)
          · simp [heq] at h }
    refine ⟨Iship, ?_⟩
    have hmarg : Iship.marg b = b := by simp [RadiusShipment.marg, Iship]
    rw [hmarg]
    have hcost : dotProduct b (D.A *ᵥ b) = (l - g) / 2 := by
      have hF := D.F_eq_J_sub
      have hdot := congrArg (fun M : Matrix V V ℝ => dotProduct b (M *ᵥ b)) hF
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hdot
      have hJ : dotProduct b ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ b) = 1 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, hb_sum, mul_one]
      have hAT : dotProduct b (D.Aᵀ *ᵥ b) = dotProduct b (D.A *ᵥ b) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
      have hsq : dotProduct b b = ∑ i : V, (b i) ^ 2 := by simp [dotProduct, sq]
      rw [hJ, hAT, hsq] at hdot; dsimp only [l, g]; linarith
    rw [hcost]
    have hlg_nn : 0 ≤ dotProduct b (D.A *ᵥ b) := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hb_nn i) (Finset.sum_nonneg fun j _ => mul_nonneg (D.A_nn i j) (hb_nn j))
    have hbound : (l - g) / 2 ≤ l / (q : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hq_pos]
      have : (2 : ℝ) * l ≤ (q : ℝ) * g + 2 * l := by linarith [mul_nonneg hq_pos.le hg_nn]
      nlinarith [hcase]
    have hsq_bd : ((l - g) / 2) ^ 2 ≤ (l / (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hcost, hlg_nn]) hbound 2
    have hfin : (q : ℝ) * ((q : ℝ) - 2) * (l / (q : ℝ)) ^ 2 ≤ g * l := by
      have h1 : (q : ℝ) * ((q : ℝ) - 2) * (l / (q : ℝ)) ^ 2 = ((q : ℝ) - 2) * l ^ 2 / (q : ℝ) := by
        field_simp [hq_pos.ne']
      rw [h1, div_le_iff₀ hq_pos]
      nlinarith [mul_le_mul_of_nonneg_right hcase hl_nn]
    exact le_trans (mul_le_mul_of_nonneg_left hsq_bd (mul_nonneg hq_pos.le hh_pos.le)) hfin
  · -- Ship with `P`!
    push Not at hcase
    refine ⟨P, ?_⟩
    have hnorm : ∑ j : V, (P.marg b j) ^ 2 ≤ ∑ i : V, (b i) ^ 2 := by
      calc ∑ j : V, (P.marg b j) ^ 2
          ≤ ∑ j : V, ∑ i : V, P.M i j * (b i) ^ 2 := Finset.sum_le_sum fun j _ => by
              have hcs : (∑ i : V, P.M i j * b i) ^ 2 ≤
                  (∑ i : V, P.M i j) * (∑ i : V, P.M i j * (b i) ^ 2) := by
                have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                  (fun i => Real.sqrt (P.M i j)) (fun i => Real.sqrt (P.M i j) * b i)
                have hL : ∑ i : V, Real.sqrt (P.M i j) * (Real.sqrt (P.M i j) * b i) =
                    ∑ i : V, P.M i j * b i := Finset.sum_congr rfl fun i _ => by
                  rw [← mul_assoc, Real.mul_self_sqrt (P.nn i j)]
                have hR1 : ∑ i : V, (Real.sqrt (P.M i j)) ^ 2 = ∑ i : V, P.M i j :=
                  Finset.sum_congr rfl fun i _ => Real.sq_sqrt (P.nn i j)
                have hR2 : ∑ i : V, (Real.sqrt (P.M i j) * b i) ^ 2 = ∑ i : V, P.M i j * (b i) ^ 2 :=
                  Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (P.nn i j)]
                rwa [hL, hR1, hR2] at this
              rw [hcol j, one_mul] at hcs
              simpa [RadiusShipment.marg, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hcs
        _ = ∑ i : V, (∑ j : V, P.M i j) * (b i) ^ 2 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i : V, (b i) ^ 2 := by simp_rw [P.row_sum, one_mul]
    have hcost_nn : 0 ≤ dotProduct (P.marg b) (D.A *ᵥ b) := Finset.sum_nonneg fun j _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (P.nn i j) (hb_nn i))
        (Finset.sum_nonneg fun i _ => mul_nonneg (D.A_nn j i) (hb_nn i))
    have hcost_le : dotProduct (P.marg b) (D.A *ᵥ b) ≤ g / ((q : ℝ) - 2) := by
      rw [le_div_iff₀ hh_pos]; have h := hR2 b hb_nn
      change ((q : ℝ) - 2) * dotProduct (P.marg b) (D.A *ᵥ b) ≤ g at h; linarith
    have hsq_le : (dotProduct (P.marg b) (D.A *ᵥ b)) ^ 2 ≤ (g / ((q : ℝ) - 2)) ^ 2 :=
      pow_le_pow_left₀ hcost_nn hcost_le 2
    have h1 : (q : ℝ) * ((q : ℝ) - 2) * (g / ((q : ℝ) - 2)) ^ 2 = (q : ℝ) * g ^ 2 / ((q : ℝ) - 2) := by
      field_simp [hh_pos.ne']
    have h2 : (q : ℝ) * g ^ 2 / ((q : ℝ) - 2) ≤ g * l := by
      rw [div_le_iff₀ hh_pos]; nlinarith [mul_le_mul_of_nonneg_left hcase.le hg_nn]
    have h3 : g * l ≤ g * (1 - ∑ j : V, (P.marg b j) ^ 2) :=
      mul_le_mul_of_nonneg_left (by dsimp only [l]; linarith [hnorm]) hg_nn
    exact le_trans (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hq_pos.le hh_pos.le))
      (le_trans (by rw [h1]; exact h2) h3)

/-- The cyclic interval digraph `C_N^{1..d}` on `Fin N` (`1 ≤ (j - i) mod N ≤ d`). -/
def cyclicIntervalDigraph {N : ℕ} (d : ℕ) (hN : 2 * d < N) : OrientedDigraph (Fin N) where
  adj i j := let diff := (j.val + N - i.val) % N; 1 ≤ diff ∧ diff ≤ d
  decAdj i j := inferInstance
  loopless i := by
    simp only [Nat.add_sub_cancel_left, Nat.mod_self]; omega
  oriented i j h1 h2 := by
    have hi : i.val < N := i.isLt
    have hj : j.val < N := j.isLt
    by_cases hle : i.val < j.val
    · have hd1 : (j.val + N - i.val) % N = j.val - i.val := by
        rw [show j.val + N - i.val = (j.val - i.val) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hd2 : (i.val + N - j.val) % N = i.val + N - j.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hd1] at h1; rw [hd2] at h2; omega
    · by_cases heq : i.val = j.val
      · simp [heq] at h1
      · have hgt : j.val < i.val := by omega
        have hd1 : (j.val + N - i.val) % N = j.val + N - i.val := Nat.mod_eq_of_lt (by omega)
        have hd2 : (i.val + N - j.val) % N = i.val - j.val := by
          rw [show i.val + N - j.val = (i.val - j.val) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hd1] at h1; rw [hd2] at h2; omega

/-- **Theorem 5 — Turn 43 §3: Cyclic Interval Host `C_N^{1..d}` (`N ≥ q d + 1`) Satisfies `(R2)` & `(R1)`!** -/
theorem cyclic_interval_satisfies_R2 {q d N : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) (hN : q * d + 1 ≤ N) :
    let D := cyclicIntervalDigraph (N := N) d (by nlinarith)
    ∃ P : RadiusShipment D (q - 2),
      (∀ j, ∑ i : Fin N, P.M i j = 1) ∧
      (∀ i j, ((q : ℝ) - 2) * (P.M * D.A) i j ≤ D.F i j) ∧
      (∀ b : Fin N → ℝ, (∀ i, 0 ≤ b i) → ∑ i : Fin N, b i = 1 → SatisfiesR1 D q b) := by
  intro D
  have hh_pos_nat : 1 ≤ q - 2 := by omega
  have hh_pos : 0 < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hh_cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
  let shift (s : ℕ) (i : Fin N) : Fin N := ⟨(i.val + s * d) % N, Nat.mod_lt _ (by omega)⟩
  have hshift_reach : ∀ s, 1 ≤ s → s ≤ q - 2 → ∀ i : Fin N, D.Within (q - 2) i (shift s i) := by
    intro s hs1 hs2 i
    have hstep : ∀ k : ℕ, 1 ≤ k → D.HasWalk k i ⟨(i.val + k * d) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨⟨(i.val + 1 * d) % N, Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩
          dsimp only [D, cyclicIntervalDigraph]
          have hdiff : ((i.val + 1 * d) % N + N - i.val) % N = d := by
            have hd_lt : d < N := by
              have : 3 * d + 1 ≤ q * d + 1 := by nlinarith
              omega
            have hi_lt : i.val < N := i.isLt
            by_cases hl : i.val + d < N
            · rw [one_mul, Nat.mod_eq_of_lt hl, show i.val + d + N - i.val = d + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hd_lt]
            · have hm_eq : (i.val + d) % N = i.val + d - N := by
                have h1 := Nat.mod_eq_sub_mod (by omega : N ≤ i.val + d)
                have hlt : i.val + d - N < N := by omega
                rw [Nat.mod_eq_of_lt hlt] at h1; exact h1
              rw [one_mul, hm_eq, show i.val + d - N + N - i.val = d by omega, Nat.mod_eq_of_lt hd_lt]
          exact ⟨by omega, by omega⟩
        · have hk1 : 1 ≤ k := by omega
          have hprev := ih hk1
          let mid : Fin N := ⟨(i.val + k * d) % N, Nat.mod_lt _ (by omega)⟩
          let nxt : Fin N := ⟨(i.val + (k + 1) * d) % N, Nat.mod_lt _ (by omega)⟩
          have hadj : D.adj mid nxt := by
            dsimp only [D, cyclicIntervalDigraph, mid, nxt]
            have hd_lt : d < N := by
              have : 3 * d + 1 ≤ q * d + 1 := by nlinarith
              omega
            have hadd : (i.val + (k + 1) * d) % N = ((i.val + k * d) % N + d) % N := by
              rw [show i.val + (k + 1) * d = (i.val + k * d) + d by ring]
              rw [Nat.add_mod (i.val + k * d) d N, Nat.add_mod ((i.val + k * d) % N) d N,
                Nat.mod_mod]
            rw [hadd]
            set m := (i.val + k * d) % N
            have hm_lt : m < N := Nat.mod_lt _ (by omega)
            have hdiff : ((m + d) % N + N - m) % N = d := by
              by_cases hl : m + d < N
              · rw [Nat.mod_eq_of_lt hl, show m + d + N - m = d + N by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hd_lt]
              · have hm_eq : (m + d) % N = m + d - N := by
                  have h1 := Nat.mod_eq_sub_mod (by omega : N ≤ m + d)
                  have hlt : m + d - N < N := by omega
                  rw [Nat.mod_eq_of_lt hlt] at h1; exact h1
                rw [hm_eq, show m + d - N + N - m = d by omega, Nat.mod_eq_of_lt hd_lt]
            exact ⟨by omega, by omega⟩
          exact D.HasWalk_trans hprev ⟨nxt, hadj, rfl⟩
    exact ⟨s, hs2, hstep s hs1⟩
  let Sset : Finset ℕ := Finset.Icc 1 (q - 2)
  have hS_card : Sset.card = q - 2 := by simp [Sset]
  let Pmat : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => (∑ s ∈ Sset, if j = shift s i then (1 : ℝ) else 0) / ((q : ℝ) - 2)
  let P : RadiusShipment D (q - 2) :=
    { M := Pmat
      nn := fun i j => div_nonneg (Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num) hh_pos.le
      row_sum := fun i => by
        simp only [Pmat, Matrix.of_apply, ← Finset.sum_div]
        rw [Finset.sum_comm]; simp [hS_card, hh_cast, div_self hh_pos.ne']
      supp := fun i j hpos => by
        simp only [Pmat, Matrix.of_apply] at hpos
        have hsum_pos : 0 < ∑ s ∈ Sset, if j = shift s i then (1 : ℝ) else 0 :=
          pos_of_mul_pos_left (by rwa [div_eq_mul_inv] at hpos) (inv_nonneg.mpr hh_pos.le)
        have hex : ∃ s ∈ Sset, j = shift s i := by
          by_contra hc; push Not at hc
          have : ∑ s ∈ Sset, (if j = shift s i then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun s hs => by rw [ite_eq_right (hc s hs)]
          linarith
        obtain ⟨s, hs, rfl⟩ := hex
        have hs' := Finset.mem_Icc.mp hs
        exact hshift_reach s hs'.1 hs'.2 i }
  have hcol : ∀ j : Fin N, ∑ i : Fin N, P.M i j = 1 := fun j => by
    simp only [P, Pmat, Matrix.of_apply, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hbij : ∀ s ∈ Sset, ∑ i : Fin N, (if j = shift s i then (1 : ℝ) else 0) = 1 := fun s _ => by
      let i0 : Fin N := ⟨(j.val + N - (s * d) % N) % N, Nat.mod_lt _ (by omega)⟩
      rw [Finset.sum_eq_single i0]
      · have heq : shift s i0 = j := by
          ext; dsimp only [shift, i0]
          have h1 : (j.val + N - (s * d) % N) % N + s * d ≡ j.val + N [MOD N] := by
            have := Nat.mod_modEq (j.val + N - (s * d) % N) N
            have h2 := Nat.mod_modEq (s * d) N
            calc (j.val + N - (s * d) % N) % N + s * d
                ≡ (j.val + N - (s * d) % N) + (s * d) % N [MOD N] := Nat.ModEq.add this h2.symm
              _ = j.val + N := Nat.sub_add_cancel (by have := Nat.mod_lt (s * d) (by omega : 0 < N); omega)
          calc ((j.val + N - (s * d) % N) % N + s * d) % N
              = (j.val + N) % N := h1
            _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        simp [heq]
      · intro i _ hne
        rw [ite_eq_right]; intro heq; apply hne; ext
        have hval := congrArg Fin.val heq
        dsimp only [shift, i0] at hval
        have hmod : i.val ≡ j.val + N - (s * d) % N [MOD N] := by
          have : i.val + (s * d) % N ≡ j.val + N [MOD N] := by
            calc i.val + (s * d) % N ≡ i.val + s * d [MOD N] := Nat.ModEq.add rfl (Nat.mod_modEq _ _)
              _ ≡ (i.val + s * d) % N [MOD N] := (Nat.mod_modEq _ _).symm
              _ = j.val := by rw [← hval]
              _ ≡ j.val + N [MOD N] := by change j.val % N = (j.val + N) % N; rw [Nat.add_mod_right]
          have hsub := Nat.sub_add_cancel (show (s * d) % N ≤ j.val + N by
            have := Nat.mod_lt (s * d) (by omega : 0 < N); omega)
          rw [← hsub] at this
          exact Nat.ModEq.add_right_cancel' _ this
        have hi_lt : i.val < N := i.isLt
        rw [Nat.ModEq] at hmod
        rwa [Nat.mod_eq_of_lt hi_lt] at hmod
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [Finset.sum_congr rfl hbij]; simp [hS_card, hh_cast, div_self hh_pos.ne']
  have hPA : ∀ i j : Fin N, ((q : ℝ) - 2) * (P.M * D.A) i j ≤ D.F i j := fun i j => by
    have hL : ((q : ℝ) - 2) * (P.M * D.A) i j =
        ∑ s ∈ Sset, D.A (shift s i) j := by
      simp only [Matrix.mul_apply, P, Pmat, Matrix.of_apply, Finset.mul_sum]
      calc ∑ k : Fin N, ((q : ℝ) - 2) * ((∑ s ∈ Sset, if k = shift s i then (1 : ℝ) else 0) / ((q : ℝ) - 2) * D.A k j)
          = ∑ k : Fin N, (∑ s ∈ Sset, if k = shift s i then (1 : ℝ) else 0) * D.A k j :=
              Finset.sum_congr rfl fun k _ => by field_simp [hh_pos.ne']
        _ = ∑ s ∈ Sset, ∑ k : Fin N, (if k = shift s i then D.A k j else 0) := by
              simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]; exact Finset.sum_comm
        _ = ∑ s ∈ Sset, D.A (shift s i) j := Finset.sum_congr rfl fun s _ => by simp
    rw [hL]
    -- Each `(s, D.adj (shift s i) j)` requires `diff = (j - i) mod N ∈ [s d + 1, (s + 1) d]`, pairwise disjoint in `[d + 1, (q - 1) d] ⊆ gap`!
    set diff := (j.val + N - i.val) % N
    have hdiff_lt : diff < N := Nat.mod_lt _ (by omega)
    have hrange : ∀ s ∈ Sset, D.adj (shift s i) j → s * d + 1 ≤ diff ∧ diff ≤ (s + 1) * d := by
      intro s hs hadj
      have hs' := Finset.mem_Icc.mp hs
      have hsd_lt : s * d < N := by
        have h1 : s * d ≤ (q - 2) * d := Nat.mul_le_mul_right d hs'.2
        have h2 : (q - 2) * d < q * d + 1 := by
          have : q - 2 < q := by omega
          exact lt_of_le_of_lt (Nat.mul_le_mul_right d this.le) (Nat.lt_succ_self _)
        omega
      dsimp only [D, cyclicIntervalDigraph, shift] at hadj
      set m := (j.val + N - (i.val + s * d) % N) % N
      have hadd_mod : (s * d + m) % N = diff := by
        change (s * d + (j.val + N - (i.val + s * d) % N) % N) % N = (j.val + N - i.val) % N
        have h1 : (i.val + s * d) % N + m ≡ j.val + N [MOD N] := by
          have hm1 : m ≡ j.val + N - (i.val + s * d) % N [MOD N] := Nat.mod_modEq _ _
          have hsub := Nat.sub_add_cancel (show (i.val + s * d) % N ≤ j.val + N by
            have := Nat.mod_lt (i.val + s * d) (by omega : 0 < N); omega)
          calc (i.val + s * d) % N + m
              ≡ (i.val + s * d) % N + (j.val + N - (i.val + s * d) % N) [MOD N] := Nat.ModEq.add rfl hm1
            _ = j.val + N := by omega
        have h2 : i.val + (s * d + m) ≡ j.val + N [MOD N] := by
          calc i.val + (s * d + m) = (i.val + s * d) + m := by ring
            _ ≡ (i.val + s * d) % N + m [MOD N] := Nat.ModEq.add (Nat.mod_modEq _ _).symm rfl
            _ ≡ j.val + N [MOD N] := h1
        have h3 : s * d + m ≡ j.val + N - i.val [MOD N] := by
          have hsub := Nat.sub_add_cancel (show i.val ≤ j.val + N by omega)
          rw [← hsub] at h2
          exact Nat.ModEq.add_left_cancel' i.val (by rwa [add_comm (j.val + N - i.val) i.val] at h2)
        exact h3
      have hsm_lt : s * d + m < N := by
        have h1 : s * d + m ≤ (q - 2) * d + d := Nat.add_le_add (Nat.mul_le_mul_right d hs'.2) hadj.2
        have hq1 : (q - 2) * d + d = (q - 1) * d := by
          have : q - 2 + 1 = q - 1 := by omega
          calc (q - 2) * d + d = (q - 2 + 1) * d := by ring
            _ = (q - 1) * d := by rw [this]
        have h2 : (q - 1) * d < q * d + 1 := by
          have : q - 1 < q := by omega
          exact lt_of_le_of_lt (Nat.mul_le_mul_right d this.le) (Nat.lt_succ_self _)
        omega
      rw [Nat.mod_eq_of_lt hsm_lt] at hadd_mod
      have hlow : s * d + 1 ≤ s * d + m := by have := hadj.1; omega
      have hhi : s * d + m ≤ (s + 1) * d := by
        have := hadj.2; calc s * d + m ≤ s * d + d := Nat.add_le_add_left this _
          _ = (s + 1) * d := by ring
      omega
    by_cases hgap : d + 1 ≤ diff ∧ diff ≤ (q - 1) * d
    · have hF1 : D.F i j = 1 := by
        simp only [D, OrientedDigraph.F, Matrix.of_apply]
        rw [ite_eq_left]
        refine ⟨?_, ?_, ?_⟩
        · intro heq; subst heq; simp [diff] at hgap
        · intro h1; dsimp only [cyclicIntervalDigraph] at h1; omega
        · intro h2; dsimp only [cyclicIntervalDigraph] at h2
          have hrev : (i.val + N - j.val) % N = N - diff := by
            by_cases h0 : diff = 0
            · omega
            · have hsum : (diff + (i.val + N - j.val) % N) % N = 0 := by
                have h1 : diff ≡ j.val + N - i.val [MOD N] := Nat.mod_modEq _ _
                have h2' : (i.val + N - j.val) % N ≡ i.val + N - j.val [MOD N] := Nat.mod_modEq _ _
                have := Nat.ModEq.add h1 h2'
                rw [Nat.ModEq] at this
                rw [this, show j.val + N - i.val + (i.val + N - j.val) = 2 * N by omega]
                simp [Nat.mul_mod_left]
              have hr_lt : (i.val + N - j.val) % N < N := Nat.mod_lt _ (by omega)
              have hlt2 : diff + (i.val + N - j.val) % N < 2 * N := by omega
              have hge1 : 1 ≤ diff + (i.val + N - j.val) % N := by omega
              have hdiv := Nat.dvd_of_mod_eq_zero hsum
              rcases hdiv with ⟨t, ht⟩
              have ht1 : t = 1 := by
                have : 0 < t := by nlinarith
                have : t < 2 := by nlinarith
                omega
              rw [ht1, mul_one] at ht; omega
          rw [hrev] at h2
          have : (q - 1) * d + d = q * d := by
            calc (q - 1) * d + d = (q - 1 + 1) * d := by ring
              _ = q * d := by rw [show q - 1 + 1 = q by omega]
          omega
      rw [hF1]
      have huniq : ∀ s₁ ∈ Sset, ∀ s₂ ∈ Sset, D.adj (shift s₁ i) j → D.adj (shift s₂ i) j → s₁ = s₂ := by
        intro s₁ hs₁ s₂ hs₂ h1 h2
        have r1 := hrange s₁ hs₁ h1; have r2 := hrange s₂ hs₂ h2
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (s₁ + 1) * d ≤ s₂ * d := Nat.mul_le_mul_right d hlt; omega
        · have : (s₂ + 1) * d ≤ s₁ * d := Nat.mul_le_mul_right d hgt; omega
      by_cases hex : ∃ s ∈ Sset, D.adj (shift s i) j
      · obtain ⟨s0, hs0, hadj0⟩ := hex
        rw [Finset.sum_eq_single s0]
        · simp [OrientedDigraph.A, hadj0]
        · intro s hs hne; simp only [OrientedDigraph.A, Matrix.of_apply]
          rw [ite_eq_right fun h => hne (huniq s hs s0 hs0 h hadj0)]
        · intro h; exact absurd hs0 h
      · push Not at hex
        have h0 : ∑ s ∈ Sset, D.A (shift s i) j = 0 :=
          Finset.sum_eq_zero fun s hs => by simp [OrientedDigraph.A, hex s hs]
        linarith
    · have h0 : ∑ s ∈ Sset, D.A (shift s i) j = 0 :=
        Finset.sum_eq_zero fun s hs => by
          simp only [OrientedDigraph.A, Matrix.of_apply]
          rw [ite_eq_right fun hadj => by
            have hs' := Finset.mem_Icc.mp hs
            have r := hrange s hs hadj
            have h1 : d + 1 ≤ s * d + 1 := Nat.add_le_add_right (by nlinarith) 1
            have h2 : (s + 1) * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
            exact hgap ⟨le_trans h1 r.1, le_trans r.2 h2⟩]
      rw [h0]; exact D.F_nn i j
  refine ⟨P, hcol, hPA, ?_⟩
  refine doubly_stochastic_kernel_satisfies_R1 D hq P hcol fun b hb_nn => ?_
  calc ((q : ℝ) - 2) * dotProduct (P.Mᵀ *ᵥ b) (D.A *ᵥ b)
      = ((q : ℝ) - 2) * dotProduct b ((P.M * D.A) *ᵥ b) := by
          congr 1
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
            vecMul_eq_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
    _ = ∑ i : Fin N, b i * ∑ j : Fin N, (((q : ℝ) - 2) * (P.M * D.A) i j) * b j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i : Fin N, b i * ∑ j : Fin N, D.F i j * b j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hPA i j) (hb_nn j)) (hb_nn i)
    _ = dotProduct b (D.F *ᵥ b) := rfl

/-- **Theorem 6 — Turn 41 `(3)` & Turn 43 §3: Flexible-Landing Projection Theorem!**
Let `D` be a host graph on `H` satisfying `(R1)` for all probabilities, `R : Finset V`,
`D0 : Matrix V H ℝ` row-stochastic on `R`, and pairwise disjoint nonempty landing sets `L j` (`j : H`).
Under:
1. cost bound: `∀ j, ∀ w ∈ L j, (∀ u ∉ R, D.A w u = 0) ∧ (∀ u ∈ R, D.A w u ≤ ∑ a : H, D_host.A j a * D0 u a)`;
2. copositivity: `∀ y : V → ℝ, (∀ u, 0 ≤ y u) → (∀ u ∉ R, y u = 0) → (D0ᵀ *ᵥ y)ᵀ F_host (D0ᵀ *ᵥ y) ≤ yᵀ F y`;
3. reachability: every `u ∈ R` reaches some `w ∈ L j` within `h` whenever `D0 u j > 0` or `(D0 * S_host.M) u j > 0`,
   and every `u ∉ R` reaches some `w ∈ L j` within `h` for all `j : H`!
Then `D` satisfies `(R1)` for EVERY probability `x`! -/
theorem flexible_landing_projection_satisfies_R1 {V H : Type*}
    [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] [Nonempty H]
    (D : OrientedDigraph V) (Dh : OrientedDigraph H) {q : ℕ} (hq : 3 ≤ q)
    (hhost : ∀ b : H → ℝ, (∀ j, 0 ≤ b j) → ∑ j : H, b j = 1 → SatisfiesR1 Dh q b)
    (R : Finset V) (D0 : Matrix V H ℝ)
    (hD0_nn : ∀ u j, 0 ≤ D0 u j)
    (hD0_row : ∀ u ∈ R, ∑ j : H, D0 u j = 1)
    (land : H → V) (hland_inj : Function.Injective land)
    (hcost_out : ∀ j : H, ∀ u ∉ R, D.A (land j) u = 0)
    (hcost_in : ∀ j : H, ∀ u ∈ R, D.A (land j) u ≤ ∑ a : H, Dh.A j a * D0 u a)
    (hcop : ∀ y : V → ℝ, (∀ u, 0 ≤ y u) → (∀ u ∉ R, y u = 0) →
      dotProduct (D0ᵀ *ᵥ y) (Dh.F *ᵥ (D0ᵀ *ᵥ y)) ≤ dotProduct y (D.F *ᵥ y))
    (hreach_R : ∀ u ∈ R, ∀ j : H, ∀ a : H, 0 < D0 u a → Dh.Within (q - 2) a j →
      D.Within (q - 2) u (land j))
    (hreach_out : ∀ u ∉ R, ∀ j : H, D.Within (q - 2) u (land j)) :
    ∀ x : V → ℝ, (∀ u, 0 ≤ x u) → ∑ u : V, x u = 1 → SatisfiesR1 D q x := by
  intro x hx_nn hx_sum
  have hh_pos : 0 < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hmg_pos : 0 < (q : ℝ) * ((q : ℝ) - 2) := mul_pos hq_pos hh_pos
  set α : ℝ := ∑ u ∈ R, x u
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun u _ => hx_nn u
  by_cases hα0 : α = 0
  · obtain ⟨j0⟩ := ‹Nonempty H›
    have hxR0 : ∀ u ∈ R, x u = 0 := fun u hu =>
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hx_nn w).mp hα0 u hu
    let S : RadiusShipment D (q - 2) :=
      { M := Matrix.of fun u v =>
          if u ∈ R then (if v = u then 1 else 0)
          else (if v = land j0 then 1 else 0)
        nn := fun u v => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num
        row_sum := fun u => by dsimp only [Matrix.of_apply]; split_ifs <;> simp
        supp := fun u v hp => by
          dsimp only [Matrix.of_apply] at hp; split_ifs at hp with huR hv1 hv2
          · subst hv1; exact D.Within_zero v (q - 2)
          · norm_num at hp
          · subst hv2; exact hreach_out u huR j0
          · norm_num at hp }
    have hAx0 : (D.A *ᵥ x) (land j0) = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases huR : u ∈ R
      · rw [hxR0 u huR, mul_zero]
      · rw [hcost_out j0 u huR, zero_mul]
    have hmarg : ∀ v, S.marg x v = if v = land j0 then 1 else 0 := fun v => by
      simp only [RadiusShipment.marg, S, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply]
      have hterm : ∀ u : V, (if u ∈ R then (if v = u then 1 else 0)
            else (if v = land j0 then 1 else 0)) * x u =
          if v = land j0 then x u else 0 := fun u => by
        by_cases huR : u ∈ R
        · simp [huR, hxR0 u huR]
        · simp [huR]
      simp_rw [hterm]
      by_cases hv : v = land j0 <;> simp [hv, hx_sum]
    refine ⟨S, ?_⟩
    have hdot0 : dotProduct (S.marg x) (D.A *ᵥ x) = 0 := by
      simp [dotProduct, hmarg, hAx0]
    rw [hdot0, zero_pow (by norm_num), mul_zero]
    have hF_nn : 0 ≤ dotProduct x (D.F *ᵥ x) := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hx_nn i) (Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nn i j) (hx_nn j))
    have hnorm1 : ∑ v : V, (S.marg x v) ^ 2 = 1 := by simp [hmarg]
    rw [hnorm1, sub_self, mul_zero]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
    let xR : V → ℝ := fun u => if u ∈ R then x u else 0
    let b : H → ℝ := fun a => (D0ᵀ *ᵥ xR) a / α
    have hb_nn : ∀ a, 0 ≤ b a := fun a =>
      div_nonneg (Finset.sum_nonneg fun u _ =>
        mul_nonneg (hD0_nn u a) (by dsimp only [xR]; split_ifs <;> [exact hx_nn u; exact le_rfl])) hα_pos.le
    have hb_sum : ∑ a : H, b a = 1 := by
      simp only [b, ← Finset.sum_div, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      have h1 : ∑ u : V, ∑ a : H, D0 u a * xR u = α := by
        calc ∑ u : V, ∑ a : H, D0 u a * xR u
            = ∑ u : V, (∑ a : H, D0 u a) * xR u := Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ u ∈ R, x u := by
                rw [show ∑ u : V, (∑ a : H, D0 u a) * xR u = ∑ u ∈ R, (∑ a : H, D0 u a) * x u by
                  dsimp only [xR]; simp [mul_ite, Finset.sum_ite_mem]]
                exact Finset.sum_congr rfl fun u hu => by rw [hD0_row u hu, one_mul]
      rw [h1, div_self hα_pos.ne']
    obtain ⟨Sh, hSh⟩ := hhost b hb_nn hb_sum
    set ph : H → ℝ := Sh.marg b
    let Mmat : Matrix V V ℝ := Matrix.of fun u v =>
      if u ∈ R then ∑ j : H, if v = land j then (D0 * Sh.M) u j else 0
      else ∑ j : H, if v = land j then ph j else 0
    have hph_nn : ∀ j, 0 ≤ ph j := fun j =>
      Finset.sum_nonneg fun a _ => mul_nonneg (Sh.nn a j) (hb_nn a)
    have hph_sum : ∑ j : H, ph j = 1 := by
      simp only [ph, RadiusShipment.marg, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      calc ∑ a : H, ∑ j : H, Sh.M a j * b a
          = ∑ a : H, (∑ j : H, Sh.M a j) * b a := Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ a : H, b a := by simp_rw [Sh.row_sum, one_mul]
        _ = 1 := hb_sum
    let S : RadiusShipment D (q - 2) :=
      { M := Mmat
        nn := fun u v => by
          dsimp only [Mmat, Matrix.of_apply]; split_ifs
          · exact Finset.sum_nonneg fun j _ => by
              split_ifs
              · exact Finset.sum_nonneg fun a _ => mul_nonneg (hD0_nn u a) (Sh.nn a j)
              · exact le_rfl
          · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hph_nn j; exact le_rfl]
        row_sum := fun u => by
          dsimp only [Mmat, Matrix.of_apply]; split_ifs with huR
          · rw [Finset.sum_comm]
            have : ∀ j : H, ∑ v : V, (if v = land j then (D0 * Sh.M) u j else 0) = (D0 * Sh.M) u j :=
              fun j => by simp
            simp_rw [this, Matrix.mul_apply]; rw [Finset.sum_comm]
            calc ∑ a : H, ∑ j : H, D0 u a * Sh.M a j
                = ∑ a : H, D0 u a * ∑ j : H, Sh.M a j := Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
              _ = 1 := by simp_rw [Sh.row_sum, mul_one]; exact hD0_row u huR
          · rw [Finset.sum_comm]
            have : ∀ j : H, ∑ v : V, (if v = land j then ph j else 0) = ph j := fun j => by simp
            simp_rw [this]; exact hph_sum
        supp := fun u v hpos => by
          dsimp only [Mmat, Matrix.of_apply] at hpos; split_ifs at hpos with huR
          · have hex : ∃ j : H, v = land j ∧ 0 < (D0 * Sh.M) u j := by
              by_contra hc; push Not at hc
              have : ∑ j : H, (if v = land j then (D0 * Sh.M) u j else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => by
                  by_cases heq : v = land j
                  · rw [ite_eq_left heq]; exact le_antisymm (hc j heq)
                      (Finset.sum_nonneg fun a _ => mul_nonneg (hD0_nn u a) (Sh.nn a j))
                  · rw [ite_eq_right heq]
              linarith
            obtain ⟨j, rfl, hpos_j⟩ := hex
            simp only [Matrix.mul_apply] at hpos_j
            have hex_a : ∃ a : H, 0 < D0 u a * Sh.M a j := by
              by_contra hc; push Not at hc
              linarith [Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) => hc a]
            obtain ⟨a, ha⟩ := hex_a
            have hD0a : 0 < D0 u a := pos_of_mul_pos_left ha (Sh.nn a j)
            have hSha : 0 < Sh.M a j := pos_of_mul_pos_right ha (hD0_nn u a)
            exact hreach_R u huR j a hD0a (Sh.supp a j hSha)
          · have hex : ∃ j : H, v = land j := by
              by_contra hc; push Not at hc
              have : ∑ j : H, (if v = land j then ph j else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hc j)]
              linarith
            obtain ⟨j, rfl⟩ := hex
            exact hreach_out u huR j }
    have hmarg_eq : ∀ v : V, S.marg x v = ∑ j : H, if v = land j then ph j else 0 := fun v => by
      simp only [RadiusShipment.marg, S, Mmat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply]
      have hsplit : ∑ u : V, (if u ∈ R then ∑ j : H, (if v = land j then (D0 * Sh.M) u j else 0)
            else ∑ j : H, (if v = land j then ph j else 0)) * x u =
          ∑ j : H, if v = land j then
            (∑ u ∈ R, (D0 * Sh.M) u j * x u) + (∑ u ∈ Finset.univ \ R, x u) * ph j else 0 := by
        calc _ = ∑ u : V, ∑ j : H, if v = land j then
                (if u ∈ R then (D0 * Sh.M) u j * x u else ph j * x u) else 0 :=
                Finset.sum_congr rfl fun u _ => by
                  split_ifs <;> simp [Finset.sum_mul]
          _ = ∑ j : H, ∑ u : V, if v = land j then
                (if u ∈ R then (D0 * Sh.M) u j * x u else ph j * x u) else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by
                by_cases hv : v = land j
                · simp only [hv, ↓reduceIte]
                  rw [← Finset.sum_sdiff (Finset.subset_univ R),
                    Finset.sum_congr rfl fun u hu => ite_eq_left hu,
                    Finset.sum_congr rfl fun u hu => ite_eq_right (Finset.mem_sdiff.mp hu).2,
                    ← Finset.mul_sum]; ring
                · simp [hv]
      rw [hsplit]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hv : v = land j
      · simp only [hv, ↓reduceIte]
        have hRterm : ∑ u ∈ R, (D0 * Sh.M) u j * x u = α * ph j := by
          simp only [Matrix.mul_apply, ph, RadiusShipment.marg, b, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply]
          calc ∑ u ∈ R, (∑ a : H, D0 u a * Sh.M a j) * x u
              = ∑ u : V, (∑ a : H, D0 u a * Sh.M a j) * xR u := by
                  dsimp only [xR]; simp [mul_ite, Finset.sum_ite_mem]
            _ = ∑ a : H, Sh.M a j * ∑ u : V, D0 u a * xR u := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
            _ = α * ∑ a : H, Sh.M a j * ((∑ u : V, D0 u a * xR u) / α) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by field_simp [hα_pos.ne']
        have hsum_out : ∑ u ∈ Finset.univ \ R, x u = 1 - α := by
          have := Finset.sum_sdiff (s₁ := R) (s₂ := Finset.univ) (Finset.subset_univ R) (f := x)
          rw [hx_sum] at this; dsimp only [α]; linarith
        rw [hRterm, hsum_out]; ring
      · simp [hv]
    have hnorm : ∑ v : V, (S.marg x v) ^ 2 = ∑ j : H, (ph j) ^ 2 := by
      simp_rw [hmarg_eq]
      have hterm : ∀ j : H, S.marg x (land j) = ph j := fun j => by
        rw [hmarg_eq, Finset.sum_eq_single j]
        · simp
        · intro k _ hk; rw [ite_eq_right (fun heq => hk (hland_inj heq.symm))]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hzero : ∀ v : V, (∀ j : H, v ≠ land j) → (∑ j : H, if v = land j then ph j else 0) = 0 :=
        fun v hv => Finset.sum_eq_zero fun j _ => ite_eq_right (hv j)
      calc ∑ v : V, (∑ j : H, if v = land j then ph j else 0) ^ 2
          = ∑ v ∈ Finset.univ.image land, (∑ j : H, if v = land j then ph j else 0) ^ 2 := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnv => ?_
              have : ∀ j : H, v ≠ land j := fun j heq => hnv (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
              rw [hzero v this, zero_pow (by norm_num)]
        _ = ∑ j : H, (∑ k : H, if land j = land k then ph k else 0) ^ 2 :=
              Finset.sum_image fun _ _ _ _ heq => hland_inj heq
        _ = ∑ j : H, (ph j) ^ 2 := Finset.sum_congr rfl fun j _ => by
              rw [← hmarg_eq (land j), hterm j]
    have hAx_le : ∀ j : H, (D.A *ᵥ x) (land j) ≤ α * (Dh.A *ᵥ b) j := fun j => by
      have h1 : (D.A *ᵥ x) (land j) = ∑ u ∈ R, D.A (land j) u * x u := by
        dsimp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_sdiff (Finset.subset_univ R),
          Finset.sum_eq_zero fun u hu => by rw [hcost_out j u (Finset.mem_sdiff.mp hu).2, zero_mul],
          zero_add]
      rw [h1]
      calc ∑ u ∈ R, D.A (land j) u * x u
          ≤ ∑ u ∈ R, (∑ a : H, Dh.A j a * D0 u a) * x u :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hcost_in j u hu) (hx_nn u)
        _ = α * (Dh.A *ᵥ b) j := by
            simp only [Matrix.mulVec, dotProduct, b, Matrix.transpose_apply]
            calc ∑ u ∈ R, (∑ a : H, Dh.A j a * D0 u a) * x u
                = ∑ u : V, (∑ a : H, Dh.A j a * D0 u a) * xR u := by
                    dsimp only [xR]; simp [mul_ite, Finset.sum_ite_mem]
              _ = ∑ a : H, Dh.A j a * ∑ u : V, D0 u a * xR u := by
                    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun a _ => by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
              _ = α * ∑ a : H, Dh.A j a * ((∑ u : V, D0 u a * xR u) / α) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by field_simp [hα_pos.ne']
    have hcost_le : dotProduct (S.marg x) (D.A *ᵥ x) ≤ α * dotProduct ph (Dh.A *ᵥ b) := by
      have hdot : dotProduct (S.marg x) (D.A *ᵥ x) = ∑ j : H, ph j * (D.A *ᵥ x) (land j) := by
        simp_rw [dotProduct, hmarg_eq, Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by simp
      rw [hdot, show α * dotProduct ph (Dh.A *ᵥ b) = ∑ j : H, ph j * (α * (Dh.A *ᵥ b) j) by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hAx_le j) (hph_nn j)
    have hcost_nn : 0 ≤ dotProduct (S.marg x) (D.A *ᵥ x) := Finset.sum_nonneg fun v _ =>
      mul_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (S.nn u v) (hx_nn u))
        (Finset.sum_nonneg fun u _ => mul_nonneg (D.A_nn v u) (hx_nn u))
    have hF_ge : α ^ 2 * dotProduct b (Dh.F *ᵥ b) ≤ dotProduct x (D.F *ᵥ x) := by
      have h1 : α ^ 2 * dotProduct b (Dh.F *ᵥ b) = dotProduct (D0ᵀ *ᵥ xR) (Dh.F *ᵥ (D0ᵀ *ᵥ xR)) := by
        rw [show b = (1 / α) • (D0ᵀ *ᵥ xR) by ext a; simp [b, div_eq_inv_mul],
          Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        field_simp [hα_pos.ne']
      have h2 := hcop xR (fun u => by dsimp only [xR]; split_ifs <;> [exact hx_nn u; exact le_rfl])
        (fun u hu => by simp [xR, hu])
      have h3 : dotProduct xR (D.F *ᵥ xR) ≤ dotProduct x (D.F *ᵥ x) := by
        dsimp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_le_sum fun u _ => ?_
        have hle_u : xR u ≤ x u := by dsimp only [xR]; split_ifs <;> [exact le_rfl; exact hx_nn u]
        have hnn_u : 0 ≤ xR u := by dsimp only [xR]; split_ifs <;> [exact hx_nn u; exact le_rfl]
        exact mul_le_mul hle_u
          (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (by dsimp only [xR]; split_ifs <;> [exact le_rfl; exact hx_nn v]) (D.F_nn u v))
          (Finset.sum_nonneg fun v _ => mul_nonneg (D.F_nn u v)
            (by dsimp only [xR]; split_ifs <;> [exact hx_nn v; exact le_rfl]))
          (hx_nn u)
      linarith [h1, h2, h3]
    refine ⟨S, ?_⟩
    rw [hnorm]
    have hnorm_nn : 0 ≤ 1 - ∑ j : H, (ph j) ^ 2 := by
      have : ∑ j : H, (ph j) ^ 2 ≤ 1 := by
        calc ∑ j : H, (ph j) ^ 2
            ≤ ∑ j : H, ph j * 1 := Finset.sum_le_sum fun j _ => by
                have hle1 : ph j ≤ 1 := by
                  rw [← hph_sum]; exact Finset.single_le_sum (fun k _ => hph_nn k) (Finset.mem_univ j)
                nlinarith [hph_nn j]
          _ = 1 := by simp [hph_sum]
      linarith
    calc (q : ℝ) * ((q : ℝ) - 2) * (dotProduct (S.marg x) (D.A *ᵥ x)) ^ 2
        ≤ (q : ℝ) * ((q : ℝ) - 2) * (α * dotProduct ph (Dh.A *ᵥ b)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcost_nn hcost_le 2) hmg_pos.le
      _ = α ^ 2 * ((q : ℝ) * ((q : ℝ) - 2) * (dotProduct ph (Dh.A *ᵥ b)) ^ 2) := by ring
      _ ≤ α ^ 2 * (dotProduct b (Dh.F *ᵥ b) * (1 - ∑ j : H, (ph j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hSh (sq_nonneg α)
      _ = (α ^ 2 * dotProduct b (Dh.F *ᵥ b)) * (1 - ∑ j : H, (ph j) ^ 2) := by ring
      _ ≤ dotProduct x (D.F *ᵥ x) * (1 - ∑ j : H, (ph j) ^ 2) :=
          mul_le_mul_of_nonneg_right hF_ge hnorm_nn

/-! ## §4. Turn 39 Thms 1–2 & Turn 41 `(9)`: Covering-to-Game Balance, Lift & Price Cap -/

/-- **Theorem 7 — Turn 39 Thms 1–2 (`(1)–(3)`) & Turn 41 `(9)`:**
1. Exact zero-gap balance `(3)` for arbitrary slack support `S`:
   `δ D + sᵀ a + (k z - s)ᵀ b_S + zᵀ N + (q z - μ)ᵀ (C_y)_+ + μᵀ (C_y)_- = 0`.
2. Primal sufficiency (Turn 39 Thm 2): if `μ < q z` and `s_S ≤ k z_S` with `∑ μ = 1 - δ < 1`,
   then `x = z, y = (1 + ε) μ` satisfies the strict joint lift `(1)` (`∑ y < 1`).
3. All-tight global covering minimum price cap (Turn 41 `(9)`):
   if `S = ∅` and `v = z + h μ` satisfies `Q(v / γ) ≥ m`, then `μ_j ≤ q m z_j < q z_j` for all `j`! -/
theorem covering_to_game_exact_balance_and_lift {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q)
    (z μ s : V → ℝ) (S : Finset V) (δ : ℝ)
    (hz_pos : ∀ i, 0 < z i) (hμ_nn : ∀ i, 0 ≤ μ i) (_hs_nn : ∀ i, 0 ≤ s i)
    (hBz : ∀ i, (D.B q *ᵥ z) i = 1 + s i)
    (hsupp : ∀ i, i ∉ S → s i = 0)
    (hcomp : ∀ i ∈ S, μ i = 0)
    (hstat : D.LQ q *ᵥ z = (D.B q)ᵀ *ᵥ μ)
    (hδ_eq : ∑ i : V, μ i = 1 - δ) (hδ_pos : 0 < δ) :
    let k : ℝ := (q : ℝ) - 1
    let h : ℝ := (q : ℝ) - 2
    -- (1) Exact zero-gap balance `(3)`
    (∀ a b c : V → ℝ, (∀ i, i ∉ S → c i = 0) →
      let Dval : ℝ := ∑ i : V, (a i - b i)
      let bS : V → ℝ := fun i => if i ∈ S then b i else 0
      let Cx : V → ℝ := fun i => ((D.B q)ᵀ *ᵥ (fun j => a j - b j)) i - h * (D.LQ q *ᵥ (fun j => b j + c j)) i + k * bS i
      let Cy : V → ℝ := fun i => -Dval + h * (D.B q *ᵥ (fun j => b j + c j)) i - k * bS i - (k / (q : ℝ)) * c i
      let N : V → ℝ := fun i => -Cx i - (q : ℝ) * max 0 (Cy i)
      δ * Dval + dotProduct s a + dotProduct (fun i => k * z i - s i) bS +
        dotProduct z N + dotProduct (fun i => (q : ℝ) * z i - μ i) (fun i => max 0 (Cy i)) +
        dotProduct μ (fun i => max 0 (-Cy i)) = 0) ∧
    -- (2) Primal sufficiency (Turn 39 Thm 2)
    ((∀ i, μ i < (q : ℝ) * z i) → (∀ i ∈ S, s i ≤ k * z i) →
      ∃ ε : ℝ, 0 < ε ∧
        let y : V → ℝ := fun i => (1 + ε) * μ i
        let w : V → ℝ := fun i => ((D.B q)ᵀ *ᵥ y) i - (D.LQ q *ᵥ z) i
        (∀ i, 0 ≤ y i ∧ y i < (q : ℝ) * z i) ∧
        (∑ i : V, y i < 1) ∧
        (∀ i, 0 < h * w i - s i + if i ∈ S then k * (z i - y i) else 0) ∧
        (∀ i ∈ S, (k / (q : ℝ)) * y i < h * w i)) ∧
    -- (3) All-tight price cap `μ ≤ q m z < q z` (Turn 41 `(9)`)
    (S = ∅ →
      let m : ℝ := 1 - δ
      let Z : ℝ := ∑ i : V, z i
      let _γ : ℝ := (q : ℝ) * Z - 1
      let _v : V → ℝ := fun i => z i + h * μ i
      ∀ U : Matrix V V ℝ, U * D.B q = 1 → D.B q * U = 1 →
      (∀ w : V → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 1 ≤ ((D.B q)ᵀ *ᵥ w) i) → m ≤ dotProduct w (D.LQ q *ᵥ w)) →
      ∀ j : V, μ j ≤ (q : ℝ) * m * z j ∧ (q : ℝ) * m * z j < (q : ℝ) * z j) := by
  intro k h
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  refine ⟨fun a b c hc_supp => ?_, fun hcap hs_le => ?_, fun hS_empty => ?_⟩
  · -- Exact zero-gap balance `(3)`
    intro Dval bS Cx Cy N
    have hsplit_Cy : ∀ i, Cy i = max 0 (Cy i) - max 0 (-Cy i) := fun i => by
      by_cases h0 : 0 ≤ Cy i
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      · push Not at h0; rw [max_eq_left h0.le, max_eq_right (by linarith)]; ring
    have hpair : dotProduct z Cx + dotProduct μ Cy =
        δ * Dval + dotProduct s a + dotProduct (fun i => k * z i - s i) bS := by
      have ht1 : dotProduct z ((D.B q)ᵀ *ᵥ fun j => a j - b j) =
          Dval + dotProduct s a - dotProduct s bS := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose]
        simp only [dotProduct, hBz, add_mul, one_mul, Finset.sum_add_distrib, Dval]
        calc (∑ i : V, (a i - b i)) + ∑ i : V, s i * (a i - b i)
            = (∑ i : V, (a i - b i)) + ∑ i : V, (s i * a i - s i * bS i) := by
                congr 1; exact Finset.sum_congr rfl fun i _ => by
                  by_cases hi : i ∈ S
                  · simp [bS, hi]; ring
                  · simp [bS, hi, hsupp i hi]
          _ = _ := by
                simp only [Finset.sum_sub_distrib]
                ring
      have ht2 : dotProduct z (D.LQ q *ᵥ fun j => b j + c j) =
          dotProduct μ (D.B q *ᵥ fun j => b j + c j) := by
        have h1 : dotProduct z (D.LQ q *ᵥ fun j => b j + c j) =
            dotProduct ((D.LQ q)ᵀ *ᵥ z) (fun j => b j + c j) := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
        have h2 : dotProduct μ (D.B q *ᵥ fun j => b j + c j) =
            dotProduct ((D.B q)ᵀ *ᵥ μ) (fun j => b j + c j) := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec]
        rw [h1, h2, D.LQ_symm, hstat]
      have hμc : dotProduct μ c = 0 := Finset.sum_eq_zero fun i _ => by
        by_cases hi : i ∈ S
        · simp [hcomp i hi]
        · simp [hc_supp i hi]
      have hμbS : dotProduct μ bS = 0 := Finset.sum_eq_zero fun i _ => by
        by_cases hi : i ∈ S
        · simp [bS, hi, hcomp i hi]
        · simp [bS, hi]
      have h1 : dotProduct z Cx = dotProduct z ((D.B q)ᵀ *ᵥ fun j => a j - b j) -
          h * dotProduct z (D.LQ q *ᵥ fun j => b j + c j) + k * dotProduct z bS := by
        simp only [dotProduct, Cx, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum]
        have ha : ∑ i : V, z i * (h * (D.LQ q *ᵥ fun j => b j + c j) i) =
            ∑ i : V, h * (z i * (D.LQ q *ᵥ fun j => b j + c j) i) :=
          Finset.sum_congr rfl fun i _ => by ring
        have hb : ∑ i : V, z i * (k * bS i) = ∑ i : V, k * (z i * bS i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [ha, hb]
      have h2 : dotProduct μ Cy = -(1 - δ) * Dval + h * dotProduct μ (D.B q *ᵥ fun j => b j + c j) -
          k * dotProduct μ bS - (k / (q : ℝ)) * dotProduct μ c := by
        simp only [dotProduct, Cy, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.mul_sum]
        have ha1 : ∑ i : V, μ i * (-Dval) = -(1 - δ) * Dval := by
          rw [← Finset.sum_mul, hδ_eq]; ring
        have ha2 : ∑ i : V, μ i * (h * (D.B q *ᵥ fun j => b j + c j) i) =
            ∑ i : V, h * (μ i * (D.B q *ᵥ fun j => b j + c j) i) :=
          Finset.sum_congr rfl fun i _ => by ring
        have ha3 : ∑ i : V, μ i * (k * bS i) = ∑ i : V, k * (μ i * bS i) :=
          Finset.sum_congr rfl fun i _ => by ring
        have ha4 : ∑ i : V, μ i * (k / (q : ℝ) * c i) = ∑ i : V, k / (q : ℝ) * (μ i * c i) :=
          Finset.sum_congr rfl fun i _ => by ring
        have ha5 : ∑ i : V, μ i * Dval = (1 - δ) * Dval := by rw [← Finset.sum_mul, hδ_eq]
        linarith [ha1, ha2, ha3, ha4, ha5]
      have hkzs : k * dotProduct z bS - dotProduct s bS = dotProduct (fun i => k * z i - s i) bS := by
        simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2, ht1, ht2, hμbS, hμc]; linarith [hkzs]
    have hrearr : dotProduct z N + dotProduct (fun i => (q : ℝ) * z i - μ i) (fun i => max 0 (Cy i)) +
        dotProduct μ (fun i => max 0 (-Cy i)) = -(dotProduct z Cx + dotProduct μ Cy) := by
      simp only [dotProduct]
      have hsum : (∑ i : V, z i * N i) +
          (∑ i : V, ((q : ℝ) * z i - μ i) * max 0 (Cy i)) +
          ∑ i : V, μ i * max 0 (-Cy i) =
          -((∑ i : V, z i * Cx i) + ∑ i : V, μ i * Cy i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          dsimp only [N]
          have hsp : Cy i = max 0 (Cy i) - max 0 (-Cy i) := hsplit_Cy i
          calc z i * (-Cx i - (q : ℝ) * max 0 (Cy i)) + ((q : ℝ) * z i - μ i) * max 0 (Cy i) +
                μ i * max 0 (-Cy i)
              = -(z i * Cx i + μ i * (max 0 (Cy i) - max 0 (-Cy i))) := by ring
            _ = -(z i * Cx i + μ i * Cy i) := by rw [← hsp]
      exact hsum
    linarith [hpair, hrearr]
  · -- Primal sufficiency (Turn 39 Thm 2)
    have hLz_pos : ∀ i, 0 < (D.LQ q *ᵥ z) i := fun i => by
      rw [D.LQ_mulVec]
      exact add_pos_of_pos_of_nonneg (hz_pos i)
        (mul_nonneg (div_nonneg hq_pos.le hh_pos.le)
          (Finset.sum_nonneg fun j _ => mul_nonneg (D.F_nn i j) (hz_pos j).le))
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) * (1 - δ) < 1 ∧
        ∀ i, (1 + ε) * μ i < (q : ℝ) * z i := by
      let ratios : Finset ℝ := Finset.univ.filter (fun i => 0 < μ i) |>.image
        fun i => ((q : ℝ) * z i - μ i) / μ i
      let r1 : ℝ := δ / (1 - δ + 1)
      have hr1_pos : 0 < r1 := div_pos hδ_pos (by
        have : 0 ≤ 1 - δ := by rw [← hδ_eq]; exact Finset.sum_nonneg fun i _ => hμ_nn i
        linarith)
      by_cases hne : ratios.Nonempty
      · let r2 := ratios.min' hne
        have hr2_pos : 0 < r2 := by
          obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hne)
          change 0 < ratios.min' hne; rw [← heq]
          exact div_pos (sub_pos.mpr (hcap i)) (Finset.mem_filter.mp hi).2
        refine ⟨min r1 (r2 / 2), lt_min hr1_pos (by linarith), ?_, fun i => ?_⟩
        · have hle : min r1 (r2 / 2) ≤ r1 := min_le_left _ _
          have hm_nn : 0 ≤ 1 - δ := by rw [← hδ_eq]; exact Finset.sum_nonneg fun i _ => hμ_nn i
          have : r1 * (1 - δ) < δ := by
            dsimp only [r1]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
          nlinarith
        · by_cases hμ0 : μ i = 0
          · rw [hμ0, mul_zero]; exact mul_pos hq_pos (hz_pos i)
          · have hμp : 0 < μ i := lt_of_le_of_ne (hμ_nn i) (Ne.symm hμ0)
            have hle : r2 ≤ ((q : ℝ) * z i - μ i) / μ i :=
              Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμp⟩, rfl⟩)
            have hlt : min r1 (r2 / 2) < ((q : ℝ) * z i - μ i) / μ i :=
              lt_of_le_of_lt (min_le_right _ _) (by linarith)
            have := (lt_div_iff₀ hμp).mp hlt; linarith
      · refine ⟨r1, hr1_pos, ?_, fun i => ?_⟩
        · have hm_nn : 0 ≤ 1 - δ := by rw [← hδ_eq]; exact Finset.sum_nonneg fun i _ => hμ_nn i
          have : r1 * (1 - δ) < δ := by
            dsimp only [r1]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
          nlinarith
        · have hμ0 : μ i = 0 := by
            by_contra hc
            have hμp : 0 < μ i := lt_of_le_of_ne (hμ_nn i) (Ne.symm hc)
            exact hne ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμp⟩, rfl⟩⟩
          rw [hμ0, mul_zero]; exact mul_pos hq_pos (hz_pos i)
    obtain ⟨ε, hε_pos, hsum_lt, hcap_ε⟩ := hε_ex
    have hw : ∀ i, ((D.B q)ᵀ *ᵥ (fun j => (1 + ε) * μ j)) i - (D.LQ q *ᵥ z) i = ε * (D.LQ q *ᵥ z) i := by
      intro i
      rw [show (fun j => (1 + ε) * μ j) = (1 + ε) • μ by ext j; simp,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← hstat]; ring
    refine ⟨ε, hε_pos, ?_, ?_, ?_, ?_⟩
    · intro i; exact ⟨mul_nonneg (by linarith) (hμ_nn i), hcap_ε i⟩
    · simp only [← Finset.mul_sum, hδ_eq]; exact hsum_lt
    · intro i
      dsimp only; rw [hw i]
      have hpos_hw : 0 < h * (ε * (D.LQ q *ᵥ z) i) := mul_pos hh_pos (mul_pos hε_pos (hLz_pos i))
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, hcomp i hi, mul_zero, sub_zero]; linarith [hs_le i hi, hpos_hw]
      · rw [ite_eq_right hi, hsupp i hi]; linarith [hpos_hw]
    · intro i hi
      dsimp only; rw [hw i, hcomp i hi, mul_zero, mul_zero]
      exact mul_pos hh_pos (mul_pos hε_pos (hLz_pos i))
  · -- All-tight price cap `μ ≤ q m z < q z` (Turn 41 `(9)`)
    intro m Z γ v U hUB hBU hmin_rev j
    have hs0 : ∀ i, s i = 0 := fun i => hsupp i (by rw [hS_empty]; simp)
    have hBz1 : ∀ i, (D.B q *ᵥ z) i = 1 := fun i => by rw [hBz i, hs0 i, add_zero]
    have hv_pos : ∀ i, 0 < v i := fun i =>
      add_pos_of_pos_of_nonneg (hz_pos i) (mul_nonneg hh_pos.le (hμ_nn i))
    have hBTv : ∀ i, ((D.B q)ᵀ *ᵥ v) i = γ := fun i => by
      have hL := congrArg (fun M : Matrix V V ℝ => (M *ᵥ z) i) (D.h_mul_LQ q hq)
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hstat, hBz1] at hL
      have hJz : ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ z) i = Z := by simp [Matrix.mulVec, dotProduct, Z]
      rw [hJz] at hL
      rw [show v = z + h • μ from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      dsimp only [γ, h] at hL ⊢; linarith
    have hQ_eq : ∀ w : V → ℝ, dotProduct w (D.LQ q *ᵥ w) =
        ((q : ℝ) * (∑ i : V, w i) ^ 2 - 2 * dotProduct w (D.B q *ᵥ w)) / h := fun w => by
      have hL := D.h_mul_LQ q hq
      have h1 : dotProduct w ((h • D.LQ q) *ᵥ w) =
          dotProduct w (((q : ℝ) • Matrix.of (fun _ _ : V => (1 : ℝ)) - D.B q - (D.B q)ᵀ) *ᵥ w) := by
        rw [hL]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul] at h1
      have hJ : dotProduct w ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ w) = (∑ i : V, w i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hBT : dotProduct w ((D.B q)ᵀ *ᵥ w) = dotProduct w (D.B q *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
      rw [hJ, hBT] at h1; exact (eq_div_iff hh_pos.ne').mpr (by linarith)
    have hQz : dotProduct z (D.LQ q *ᵥ z) = m := by
      rw [hstat, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose]
      simp [dotProduct, hBz1, hδ_eq, m]
    have hγ_sq : γ ^ 2 = 1 + (q : ℝ) * h * m := by
      have h1 := hQ_eq z; rw [hQz, show dotProduct z (D.B q *ᵥ z) = Z by simp [dotProduct, hBz1, Z]] at h1
      have h2 := (eq_div_iff hh_pos.ne').mp h1
      dsimp only [γ]; nlinarith
    have hγ_pos : 0 < γ := by
      have hm_nn : 0 ≤ m := by dsimp only [m]; rw [← hδ_eq]; exact Finset.sum_nonneg fun i _ => hμ_nn i
      by_contra hc; push Not at hc
      have hqZ : (q : ℝ) * Z ≤ 1 := by dsimp only [γ] at hc; linarith
      have : γ ^ 2 ≥ 1 := by linarith [hγ_sq, mul_nonneg (mul_nonneg hq_pos.le hh_pos.le) hm_nn]
      have hγ_le : γ ≤ -1 := by nlinarith
      have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => hz_pos i) ⟨j, Finset.mem_univ j⟩
      linarith [mul_pos hq_pos hZ_pos]
    have hLv : ∀ i, (D.LQ q *ᵥ v) i = (q : ℝ) * m - (D.B q *ᵥ μ) i := fun i => by
      have hL := congrArg (fun M : Matrix V V ℝ => (M *ᵥ μ) i) (D.h_mul_LQ q hq)
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hL
      have hJμ : ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ μ) i = m := by
        simp [Matrix.mulVec, dotProduct, hδ_eq, m]
      rw [hJμ] at hL
      rw [show v = z + h • μ from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hstat]; linarith
    have hQv : dotProduct v (D.LQ q *ᵥ v) = m * γ ^ 2 := by
      have hv_sum : ∑ i : V, v i = Z + h * m := by
        simp [v, Finset.sum_add_distrib, ← Finset.mul_sum, Z, hδ_eq, m]
      have hBv_dot : dotProduct v (D.B q *ᵥ μ) = m * γ := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, dotProduct_comm]
        simp only [dotProduct, hBTv, ← Finset.sum_mul, hδ_eq, m]
      have : (∑ i : V, v i * (D.LQ q *ᵥ v) i) =
          (∑ i : V, v i) * ((q : ℝ) * m) - ∑ i : V, v i * (D.B q *ᵥ μ) i := by
        simp_rw [hLv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp only [dotProduct] at hBv_dot ⊢
      rw [this, hv_sum, hBv_dot]; dsimp only [γ]; nlinarith [hγ_sq]
    have hcap_j : μ j ≤ (q : ℝ) * m * z j := by
      by_contra hc; push Not at hc
      set ej : V → ℝ := fun i => if i = j then 1 else 0
      set d : V → ℝ := Uᵀ *ᵥ ej
      have hBTd : (D.B q)ᵀ *ᵥ d = ej := by
        dsimp only [d]; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hUB, Matrix.transpose_one, Matrix.one_mulVec]
      have hd_Lv : dotProduct d (D.LQ q *ᵥ v) = (q : ℝ) * m * z j - μ j := by
        dsimp only [dotProduct]; simp_rw [hLv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hd_sum : ∑ i : V, d i = z j := by
          have h : ∑ i : V, d i = dotProduct (fun _ => (1 : ℝ)) (Uᵀ *ᵥ ej) := by simp [dotProduct, d]
          rw [h, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose]
          have hUp : U *ᵥ (fun _ => (1 : ℝ)) = z := by
            have h1 : D.B q *ᵥ z = fun _ => (1 : ℝ) := funext hBz1
            rw [← h1, Matrix.mulVec_mulVec, hUB, Matrix.one_mulVec]
          rw [dotProduct_comm, hUp]; simp [dotProduct, ej]
        have hd_Bμ : dotProduct d (D.B q *ᵥ μ) = μ j := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, dotProduct_comm]
          dsimp only [dotProduct]; rw [show (D.B q)ᵀ *ᵥ d = ej from hBTd]; simp [ej]
        rw [hd_sum]; dsimp only [dotProduct] at hd_Bμ; rw [hd_Bμ]; ring
      set C0 : ℝ := dotProduct d (D.LQ q *ᵥ d)
      set g0 : ℝ := μ j - (q : ℝ) * m * z j
      have hg0_pos : 0 < g0 := sub_pos.mpr hc
      -- Choose `ε > 0` small enough that `v + ε d ≥ 0` and `2 ε g0 > ε^2 C0`!
      have hε_pos_ex : ∃ ε : ℝ, 0 < ε ∧ (∀ i, 0 ≤ v i + ε * d i) ∧ ε * C0 < 2 * g0 := by
        let cands : Finset ℝ := (Finset.univ.filter fun i => d i < 0).image fun i => v i / (-d i)
        let r1 : ℝ := if C0 ≤ 0 then 1 else g0 / C0
        have hr1_pos : 0 < r1 := by
          dsimp only [r1]; split_ifs with hC
          · exact one_pos
          · push Not at hC; exact div_pos hg0_pos hC
        have hr1_lt : r1 * C0 < 2 * g0 := by
          dsimp only [r1]; split_ifs with hC
          · nlinarith
          · push Not at hC; rw [div_mul_cancel₀ _ hC.ne']; linarith
        by_cases hne : cands.Nonempty
        · let r2 := cands.min' hne
          have hr2_pos : 0 < r2 := by
            obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (Finset.min'_mem cands hne)
            change 0 < cands.min' hne; rw [← heq]
            exact div_pos (hv_pos i) (by linarith [(Finset.mem_filter.mp hi).2])
          refine ⟨min r1 r2, lt_min hr1_pos hr2_pos, fun i => ?_, ?_⟩
          · by_cases hi : d i < 0
            · have hle := Finset.min'_le cands _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
              have hε_le : min r1 r2 ≤ v i / (-d i) := le_trans (min_le_right _ _) hle
              have := (le_div_iff₀ (by linarith : 0 < -d i)).mp hε_le; linarith
            · push Not at hi; nlinarith [hv_pos i, lt_min hr1_pos hr2_pos]
          · by_cases hC : C0 ≤ 0
            · nlinarith [lt_min hr1_pos hr2_pos]
            · push Not at hC
              calc min r1 r2 * C0 ≤ r1 * C0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hC.le
                _ < 2 * g0 := hr1_lt
        · refine ⟨r1, hr1_pos, fun i => ?_, hr1_lt⟩
          have hdi : 0 ≤ d i := by
            by_contra hneg; push Not at hneg
            exact hne ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩, rfl⟩⟩
          nlinarith [hv_pos i]
      obtain ⟨ε, hε_pos, hnn, hdesc⟩ := hε_pos_ex
      let w : V → ℝ := fun i => (v i + ε * d i) / γ
      have hw_nn : ∀ i, 0 ≤ w i := fun i => div_nonneg (hnn i) hγ_pos.le
      have hw_cov : ∀ i, 1 ≤ ((D.B q)ᵀ *ᵥ w) i := fun i => by
        rw [show w = (1 / γ) • (v + ε • d) by ext k; simp [w, div_eq_inv_mul],
          Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hBTv i,
          congrFun hBTd i]
        have hej_nn : 0 ≤ ej i := by dsimp only [ej]; split_ifs <;> norm_num
        rw [one_div_mul_eq_div, le_div_iff₀ hγ_pos]; linarith [mul_nonneg hε_pos.le hej_nn]
      have hQw_ge : m ≤ dotProduct w (D.LQ q *ᵥ w) := hmin_rev w hw_nn hw_cov
      have hQw_eq : dotProduct w (D.LQ q *ᵥ w) = (m * γ ^ 2 - 2 * ε * g0 + ε ^ 2 * C0) / γ ^ 2 := by
        rw [show w = (1 / γ) • (v + ε • d) by ext k; simp [w, div_eq_inv_mul],
          Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hsym : dotProduct v (D.LQ q *ᵥ d) = dotProduct d (D.LQ q *ᵥ v) := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, D.LQ_symm, dotProduct_comm]
        rw [hQv, hsym, hd_Lv]; dsimp only [g0, C0]; field_simp [hγ_pos.ne']; ring
      rw [hQw_eq, le_div_iff₀ (sq_pos_of_pos hγ_pos)] at hQw_ge
      nlinarith [hε_pos, hdesc]
    exact ⟨hcap_j, by
      have hm_lt1 : m < 1 := by dsimp only [m]; linarith
      nlinarith [mul_pos hq_pos (hz_pos j), hm_lt1]⟩

/-! ## §5. Turn 39 Theorem 3: Saturated Neighborhood Equivalence -/

/-- **Theorem 8 — Turn 39 §3 Thm 3 (`(7)`): Symmetric Saturated Neighborhood Equivalence.**
On any `q`-free oriented digraph saturated against every legal arc addition, for distinct `i, j`:
`I_i ⊆ I_j  ↔  O_j ⊆ O_i  ↔  (adj i j ∧ ¬ HasWalk q j i)`. -/
theorem saturated_neighborhood_equivalence {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℕ} (hq : 3 ≤ q) (hQF : D.qFree q)
    (hsat : ∀ i j : V, i ≠ j → ¬ D.adj i j → ¬ D.adj j i →
      ∃ ℓ ≤ q - 1, D.HasWalk ℓ j i)
    {i j : V} (hij_ne : i ≠ j) :
    (D.inn i ⊆ D.inn j ↔ D.out j ⊆ D.out i) ∧
    (D.out j ⊆ D.out i ↔ D.adj i j ∧ ¬ D.HasWalk q j i) := by
  have hwalk_len_ne : ∀ ℓ₁ ℓ₂ u v, D.HasWalk ℓ₁ u v → D.HasWalk ℓ₂ v u →
      1 ≤ ℓ₁ + ℓ₂ → ℓ₁ + ℓ₂ ≤ q → False := fun ℓ₁ ℓ₂ u v h1 h2 hlo hhi =>
    hQF (ℓ₁ + ℓ₂) hlo hhi u (D.HasWalk_trans h1 h2)
  have hO_to_arc : D.out j ⊆ D.out i → D.adj i j ∧ ¬ D.HasWalk q j i := by
    intro hsub
    have hnji : ¬ D.adj j i := fun h => D.loopless i (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))).2
    have hno_ret : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ q → ¬ D.HasWalk ℓ j i := by
      intro ℓ h1 h2 hw
      cases ℓ with
      | zero => omega
      | succ ℓ' =>
        obtain ⟨w, hjw, hwi⟩ := hw
        have hiw : D.adj i w := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hjw⟩))).2
        exact hQF (ℓ' + 1) h1 h2 i ⟨w, hiw, hwi⟩
    have hij : D.adj i j := by
      by_contra hna
      obtain ⟨ℓ, hℓ, hw⟩ := hsat i j hij_ne hna hnji
      cases ℓ with
      | zero => exact hij_ne hw.symm
      | succ ℓ' => exact hno_ret (ℓ' + 1) (by omega) (by omega) hw
    exact ⟨hij, hno_ret q (by omega) le_rfl⟩
  have harc_to_I : D.adj i j ∧ ¬ D.HasWalk q j i → D.inn i ⊆ D.inn j := by
    intro ⟨hij, hnoq⟩ v hv
    have hvi : D.adj v i := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    have hvj_ne : v ≠ j := fun h => by subst h; exact D.oriented i v hij hvi
    have hnjv : ¬ D.adj j v := fun h => hQF 3 (by norm_num) hq v ⟨i, hvi, j, hij, v, h, rfl⟩
    by_contra hna
    obtain ⟨ℓ, hℓ, hw⟩ := hsat v j hvj_ne hna hnjv
    have hret : D.HasWalk (ℓ + 1) j i := D.HasWalk_trans hw ⟨i, hvi, rfl⟩
    cases hℓq : ℓ + 1 with
    | zero => omega
    | succ m =>
      by_cases hlt : ℓ + 1 < q
      · exact hQF (ℓ + 2) (by omega) (by omega) i ⟨j, hij, hret⟩
      · have heq : ℓ + 1 = q := by omega
        rw [heq] at hret; exact hnoq hret
  have hI_to_arc : D.inn i ⊆ D.inn j → D.adj i j ∧ ¬ D.HasWalk q j i := by
    intro hsub
    have hnji : ¬ D.adj j i := fun h => D.loopless j (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))).2
    have hno_ret : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ q → ¬ D.HasWalk ℓ j i := by
      intro ℓ h1 h2 hw
      have hlast : ∀ (k : ℕ) (u : V), 1 ≤ k → D.HasWalk k u i →
          ∃ w, D.HasWalk (k - 1) u w ∧ D.adj w i := by
        intro k; induction k with
        | zero => intro _ h; omega
        | succ m ih =>
          intro u _ hw
          cases m with
          | zero =>
            obtain ⟨w, h1', h2'⟩ := hw
            dsimp only [OrientedDigraph.HasWalk] at h2'
            subst h2'; exact ⟨u, rfl, h1'⟩
          | succ m' =>
            obtain ⟨w, h1', h2'⟩ := hw
            obtain ⟨z, hz1, hz2⟩ := ih w (by omega) h2'
            exact ⟨z, ⟨w, h1', hz1⟩, hz2⟩
      obtain ⟨w, hjw, hwi⟩ := hlast ℓ j h1 hw
      have hwj : D.adj w j := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwi⟩))).2
      exact hQF ℓ h1 h2 j (by
        have hlen : ℓ - 1 + 1 = ℓ := by omega
        rw [← hlen]; exact D.HasWalk_trans hjw ⟨j, hwj, rfl⟩)
    have hij : D.adj i j := by
      by_contra hna
      obtain ⟨ℓ, hℓ, hw⟩ := hsat i j hij_ne hna hnji
      cases ℓ with
      | zero => exact hij_ne hw.symm
      | succ ℓ' => exact hno_ret (ℓ' + 1) (by omega) (by omega) hw
    exact ⟨hij, hno_ret q (by omega) le_rfl⟩
  have harc_to_O : D.adj i j ∧ ¬ D.HasWalk q j i → D.out j ⊆ D.out i := by
    intro ⟨hij, hnoq⟩ v hv
    have hjv : D.adj j v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    have hvi_ne : v ≠ i := fun h => by subst h; exact D.oriented v j hij hjv
    have hnvi : ¬ D.adj v i := fun h => hQF 3 (by norm_num) hq i ⟨j, hij, v, hjv, i, h, rfl⟩
    by_contra hna
    obtain ⟨ℓ, hℓ, hw⟩ := hsat i v hvi_ne.symm hna hnvi
    have hret : D.HasWalk (ℓ + 1) j i := by
      rw [show ℓ + 1 = 1 + ℓ by omega]
      exact D.HasWalk_trans ⟨v, hjv, rfl⟩ hw
    by_cases hlt : ℓ + 1 < q
    · exact hQF (ℓ + 2) (by omega) (by omega) i ⟨j, hij, hret⟩
    · have heq : ℓ + 1 = q := by omega
      rw [heq] at hret; exact hnoq hret
  exact ⟨⟨fun h => harc_to_O (hI_to_arc h), fun h => harc_to_I (hO_to_arc h)⟩,
         ⟨hO_to_arc, harc_to_O⟩⟩

/-! ## §6. Turn 41 `(16)` & Turn 43 `(H1)–(H4)`: Opposite-Orientation Girth & `H`-Gram Bounds -/

/-- **Theorem 9 — Turn 41 `(16)` & Turn 43 `(H1)–(H2)`: Entrywise Opposite-Orientation Girth & Gram Bounds.**
For ANY nonnegative fractional matrix `A` (`0 ≤ A_{ij} ≤ 1`, loopless, oriented, girth `> q`),
`B = I + q A`, `K = B - J`, `H = K⁻¹ ≥ 0`, `e = (1 + 1ᵀ H 1)⁻¹`, `p = e H 1`, `λ = e Hᵀ 1`,
`a = k / q`, `t = a^h`, and row-stochastic matrices `Θ l` supported on the distance-`1..l` balls
`R_l(i)` with internal `B[R_l(i)]ᵀ θ ≤ 1`, `T = t I + ∑_{l=1}^h a^{h-l} Θ l`:
1. `Bᵀ + (k - t) I + T B ≤ q J` entrywise (`(16)`).
2. `(Bᵀ + (k - t) I) H + T ≤ (k t / e) 1 λᵀ` (`(H1)`), forcing `λ_j ≥ e / k` and `e ≤ k / (n + k)`.
3. Gram bound `(k - t) Hᵀ H + H + Hᵀ T ≤ ((k t - 1) / e^2) λ λᵀ` (`(H2)`),
   and entrywise cap `e H_{ij} ≤ √((k t - 1)/(k - t)) λ_j`! -/
theorem opposite_orientation_girth_and_gram_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) {q : ℕ} (hq : 3 ≤ q)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_le1 : ∀ i j, A i j ≤ 1)
    (hA_loop : ∀ i, A i i = 0)
    (_hA_ori : ∀ i j, 0 < A i j → A j i = 0)
    (_hA_girth : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ q → ∀ u v, u = v →
      ¬ ∃ f : Fin (ℓ + 1) → V, f 0 = u ∧ f ⟨ℓ, Nat.lt_succ_self ℓ⟩ = v ∧
        ∀ m : Fin ℓ, 0 < A (f m.castSucc) (f m.succ))
    (H : Matrix V V ℝ)
    (_hHK : H * (1 + (q : ℝ) • A - Matrix.of fun _ _ => (1 : ℝ)) = 1)
    (hKH : (1 + (q : ℝ) • A - Matrix.of fun _ _ => (1 : ℝ)) * H = 1)
    (hH_nn : ∀ i j, 0 ≤ H i j)
    (Rball : ℕ → V → Finset V)
    (hR_step1 : ∀ i j, 0 < A i j → j ∈ Rball 1 i)
    (hR_step : ∀ ℓ i v j, v ∈ Rball ℓ i → 0 < A v j → j ∈ Rball (ℓ + 1) i)
    (hR_mono : ∀ ℓ i, Rball ℓ i ⊆ Rball (ℓ + 1) i)
    (hR_disj : ∀ i, i ∉ Rball (q - 1) i ∧ ∀ j ∈ Rball (q - 1) i, A j i = 0)
    (Θ : ℕ → Matrix V V ℝ)
    (hΘ_nn : ∀ ℓ i j, 0 ≤ Θ ℓ i j)
    (hΘ_row : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ q - 2 → ∀ i, ∑ j : V, Θ ℓ i j = 1)
    (hΘ_supp : ∀ ℓ i j, 0 < Θ ℓ i j → j ∈ Rball ℓ i)
    (hΘ_pack : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ q - 2 → ∀ i, ∀ v ∈ Rball ℓ i,
      ((1 + (q : ℝ) • A)ᵀ *ᵥ (fun j => Θ ℓ i j)) v ≤ 1) :
    let k : ℝ := (q : ℝ) - 1
    let _h : ℝ := (q : ℝ) - 2
    let a : ℝ := k / (q : ℝ)
    let t : ℝ := a ^ (q - 2)
    let B : Matrix V V ℝ := 1 + (q : ℝ) • A
    let T : Matrix V V ℝ := t • 1 + ∑ ℓ ∈ Finset.Icc 1 (q - 2), (a ^ (q - 2 - ℓ)) • Θ ℓ
    let e : ℝ := (1 + ∑ i : V, ∑ j : V, H i j)⁻¹
    let lam : V → ℝ := fun j => e * ∑ i : V, H i j
    (∀ i j, (Bᵀ + (k - t) • 1 + T * B) i j ≤ (q : ℝ)) ∧
    (∀ i j, ((Bᵀ + (k - t) • 1) * H + T) i j ≤ (k * t / e) * lam j) ∧
    (∀ j, e / k ≤ lam j) ∧
    (e ≤ k / ((Fintype.card V : ℝ) + k)) ∧
    (∀ i j, ((k - t) • (Hᵀ * H) + H + Hᵀ * T) i j ≤ ((k * t - 1) / e ^ 2) * lam i * lam j) ∧
    (∀ i j, e * H i j ≤ Real.sqrt ((k * t - 1) / (k - t)) * lam j) := by
  intro k h a t B T e lam
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have ha_pos : 0 < a := div_pos hk_pos hq_pos
  have ha_lt1 : a < 1 := (div_lt_one hq_pos).mpr (by dsimp only [k]; linarith)
  have ht_pos : 0 < t := pow_pos ha_pos _
  have ht_lt1 : t < 1 := pow_lt_one₀ ha_pos.le ha_lt1 (by omega)
  have hkt_pos : 0 < k - t := by dsimp only [k]; linarith
  have hSH_nn : 0 ≤ ∑ i : V, ∑ j : V, H i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hH_nn i j
  have he_pos : 0 < e := inv_pos.mpr (by linarith)
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j =>
    mul_nonneg he_pos.le (Finset.sum_nonneg fun i _ => hH_nn i j)
  have hK_def : B - Matrix.of (fun _ _ : V => (1 : ℝ)) = 1 + (q : ℝ) • A - Matrix.of (fun _ _ : V => (1 : ℝ)) := rfl
  -- Part 1: Entrywise `(16)`: `Bᵀ + (k - t) I + T B ≤ q J`!
  have h16 : ∀ i j, (Bᵀ + (k - t) • 1 + T * B) i j ≤ (q : ℝ) := by
    -- Test on any `w ≥ 0` with `m = ∑ w`, `c = K w = B w - m 1`:
    have hvec : ∀ (w : V → ℝ), (∀ v, 0 ≤ w v) → ∀ i : V,
        (Bᵀ *ᵥ w) i + (k - t) * w i + (T *ᵥ ((B - Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ w)) i ≤
          k * t * (∑ v : V, w v) := by
      intro w hw_nn i
      set m : ℝ := ∑ v : V, w v
      let c : V → ℝ := fun v => (B *ᵥ w) v - m
      have hstep0 : (q : ℝ) * (∑ v ∈ Rball 1 i, w v) ≥ m - w i + c i := by
        have hBi : (B *ᵥ w) i = w i + (q : ℝ) * ∑ v : V, A i v * w v := by
          simp only [B, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply,
            Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
        have hle : ∑ v : V, A i v * w v ≤ ∑ v ∈ Rball 1 i, w v := by
          calc ∑ v : V, A i v * w v
              = ∑ v ∈ Rball 1 i, A i v * w v := by
                  symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnv => ?_
                  have h0 : A i v = 0 := le_antisymm (by by_contra hc; push Not at hc; exact hnv (hR_step1 i v hc)) (hA_nn i v)
                  rw [h0, zero_mul]
            _ ≤ ∑ v ∈ Rball 1 i, w v := Finset.sum_le_sum fun v _ =>
                  mul_le_of_le_one_left (hw_nn v) (hA_le1 i v)
        have hBm : (B *ᵥ w) i = m + c i := by dsimp only [c]; ring
        have h1' : m - w i + c i = (q : ℝ) * ∑ v : V, A i v * w v := by linarith [hBi, hBm]
        linarith [h1', mul_le_mul_of_nonneg_left hle hq_pos.le]
      have hstepL : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ q - 2 →
          k * (∑ v ∈ Rball ℓ i, w v) + m + (Θ ℓ *ᵥ c) i ≤ (q : ℝ) * ∑ v ∈ Rball (ℓ + 1) i, w v := by
        intro ℓ hℓ1 hℓ2
        have havg : (Θ ℓ *ᵥ (B *ᵥ w)) i ≤ (∑ v ∈ Rball ℓ i, w v) +
            (q : ℝ) * ∑ u ∈ Rball (ℓ + 1) i \ Rball ℓ i, w u := by
          have hswap : (Θ ℓ *ᵥ (B *ᵥ w)) i = ∑ u : V, (Bᵀ *ᵥ (fun j => Θ ℓ i j)) u * w u := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            calc ∑ j : V, Θ ℓ i j * ∑ u : V, B j u * w u
                = ∑ u : V, ∑ j : V, B j u * Θ ℓ i j * w u := by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => by ring
              _ = _ := Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
          rw [hswap]
          have hpart : ∑ u : V, (Bᵀ *ᵥ fun j => Θ ℓ i j) u * w u =
              (∑ u ∈ Rball ℓ i, (Bᵀ *ᵥ fun j => Θ ℓ i j) u * w u) +
              (∑ u ∈ Rball (ℓ + 1) i \ Rball ℓ i, (Bᵀ *ᵥ fun j => Θ ℓ i j) u * w u) := by
            symm; rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hR_mono ℓ i)]
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnu => ?_
            have h0 : (Bᵀ *ᵥ fun j => Θ ℓ i j) u = 0 := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              have hΘ0 : Θ ℓ i u = 0 := le_antisymm (by
                by_contra hc; push Not at hc; exact hnu (hR_mono ℓ i (hΘ_supp ℓ i u hc))) (hΘ_nn ℓ i u)
              have hA0 : ∑ j : V, A j u * Θ ℓ i j = 0 := Finset.sum_eq_zero fun j _ => by
                by_cases hj : Θ ℓ i j = 0
                · rw [hj, mul_zero]
                · have hjp : 0 < Θ ℓ i j := lt_of_le_of_ne (hΘ_nn ℓ i j) (Ne.symm hj)
                  have hAj0 : A j u = 0 := le_antisymm (by
                    by_contra hc; push Not at hc; exact hnu (hR_step ℓ i j u (hΘ_supp ℓ i j hjp) hc)) (hA_nn j u)
                  rw [hAj0, zero_mul]
              have hBsum : ∑ j : V, B j u * Θ ℓ i j = Θ ℓ i u + (q : ℝ) * ∑ j : V, A j u * Θ ℓ i j := by
                simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
                  add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
              rw [hBsum, hΘ0, hA0]; simp
            rw [h0, zero_mul]
          rw [hpart]
          refine add_le_add
            (Finset.sum_le_sum fun u hu => mul_le_of_le_one_left (hw_nn u) (hΘ_pack ℓ hℓ1 hℓ2 i u hu))
            (by rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu => ?_
                have hno : Θ ℓ i u = 0 := le_antisymm (by
                  by_contra hc; push Not at hc; exact (Finset.mem_sdiff.mp hu).2 (hΘ_supp ℓ i u hc)) (hΘ_nn ℓ i u)
                have hbu : (Bᵀ *ᵥ fun j => Θ ℓ i j) u ≤ (q : ℝ) := by
                  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
                  have hBsum : ∑ j : V, B j u * Θ ℓ i j = Θ ℓ i u + (q : ℝ) * ∑ j : V, A j u * Θ ℓ i j := by
                    simp only [B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
                      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
                      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
                  rw [hBsum, hno, zero_add]
                  have hA_le : ∑ j : V, A j u * Θ ℓ i j ≤ ∑ j : V, 1 * Θ ℓ i j :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA_le1 j u) (hΘ_nn ℓ i j)
                  simp_rw [one_mul] at hA_le; rw [hΘ_row ℓ hℓ1 hℓ2 i] at hA_le
                  linarith [mul_le_mul_of_nonneg_left hA_le hq_pos.le]
                exact mul_le_mul_of_nonneg_right hbu (hw_nn u))
        have hΘc : (Θ ℓ *ᵥ c) i = (Θ ℓ *ᵥ (B *ᵥ w)) i - m := by
          simp only [Matrix.mulVec, dotProduct, c, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hΘ_row ℓ hℓ1 hℓ2 i, one_mul]
        have hsdiff := Finset.sum_sdiff (hR_mono ℓ i) (f := w)
        have hBm : (Θ ℓ *ᵥ c) i = (Θ ℓ *ᵥ (B *ᵥ w)) i - m := hΘc
        have hk_eq : k = (q : ℝ) - 1 := rfl
        nlinarith [havg, hBm, hsdiff, hk_eq]
      -- Iterate `ℓ = 1..q-2` to get `a^(q-2) * (m - w i + c i) + ∑_{ℓ=1}^{q-2} a^(q-2-ℓ) * (m + (Θ ℓ c)_i) ≤ q * w(R_{q-1}(i))`!
      have hiter : ∀ r : ℕ, r ≤ q - 2 →
          a ^ r * (m - w i + c i) +
            ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) * (m + (Θ ℓ *ᵥ c) i) ≤
            (q : ℝ) * ∑ v ∈ Rball (r + 1) i, w v := by
        intro r hr; induction r with
        | zero => simp; linarith [hstep0]
        | succ r ih =>
          have ihr := ih (by omega)
          have hmul := mul_le_mul_of_nonneg_left ihr ha_pos.le
          have hst := hstepL (r + 1) (by omega) hr
          have hsplit : ∑ ℓ ∈ Finset.Icc 1 (r + 1), a ^ (r + 1 - ℓ) * (m + (Θ ℓ *ᵥ c) i) =
              (∑ ℓ ∈ Finset.Icc 1 r, a ^ (r + 1 - ℓ) * (m + (Θ ℓ *ᵥ c) i)) + (m + (Θ (r + 1) *ᵥ c) i) := by
            rw [Finset.sum_Icc_succ_top (by omega)]; simp
          have ha_mul : a * ((q : ℝ) * ∑ v ∈ Rball (r + 1) i, w v) = k * ∑ v ∈ Rball (r + 1) i, w v := by
            dsimp only [a]; field_simp [hq_pos.ne']
          have hsum_sc : a * ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) * (m + (Θ ℓ *ᵥ c) i) =
              ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r + 1 - ℓ) * (m + (Θ ℓ *ᵥ c) i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            have hle : ℓ ≤ r := (Finset.mem_Icc.mp hℓ).2
            rw [← mul_assoc, ← pow_succ', show r - ℓ + 1 = r + 1 - ℓ by omega]
          rw [hsplit]
          have ha_p : a * (a ^ r * (m - w i + c i)) = a ^ (r + 1) * (m - w i + c i) := by
            rw [← mul_assoc, pow_succ']
          rw [mul_add, ha_p, hsum_sc, ha_mul] at hmul
          linarith [hmul, hst]
      have hfin_it := hiter (q - 2) le_rfl
      rw [show q - 2 + 1 = q - 1 by omega] at hfin_it
      -- Geometric sum: `t + ∑_{ℓ=1}^{q-2} a^(q-2-ℓ) = t + (1 - t) / (1 - a) = t + q (1 - t) = q - k t`!
      have hgeom : t + ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = (q : ℝ) - k * t := by
        have h1a : 1 - a = 1 / (q : ℝ) := by dsimp only [a, k]; field_simp [hq_pos.ne']; ring
        have hsum_g : (1 - a) * ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = 1 - t := by
          have : ∀ r : ℕ, (1 - a) * ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) = 1 - a ^ r := by
            intro r; induction r with
            | zero => simp
            | succ r ih =>
              rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), mul_add,
                show r + 1 - (r + 1) = 0 by omega, pow_zero, mul_one]
              have hsc : ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r + 1 - ℓ) = a * ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                have : r + 1 - ℓ = r - ℓ + 1 := by have := (Finset.mem_Icc.mp hℓ).2; omega
                rw [this, pow_succ']
              rw [hsc, ← mul_assoc, mul_comm (1 - a) a, mul_assoc, ih]; ring
          exact this (q - 2)
        rw [h1a] at hsum_g
        have hval : ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = (q : ℝ) * (1 - t) := by
          have := congrArg ((q : ℝ) * ·) hsum_g; field_simp [hq_pos.ne'] at this ⊢; linarith
        rw [hval]; dsimp only [k]; ring
      -- Bound `(Bᵀ w)_i ≤ w_i + q (m - w_i - w(R_{q-1}(i)))`!
      have hBT_le : (Bᵀ *ᵥ w) i ≤ w i + (q : ℝ) * (m - w i - ∑ v ∈ Rball (q - 1) i, w v) := by
        have h1 : (Bᵀ *ᵥ w) i = w i + (q : ℝ) * ∑ v : V, A v i * w v := by
          simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
            Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            mul_assoc, ← Finset.mul_sum]
        have hle : ∑ v : V, A v i * w v ≤ m - w i - ∑ v ∈ Rball (q - 1) i, w v := by
          have hdisj : Disjoint ({i} : Finset V) (Rball (q - 1) i) :=
            Finset.disjoint_singleton_left.mpr (hR_disj i).1
          have htot := Finset.sum_sdiff (s₁ := {i} ∪ Rball (q - 1) i) (s₂ := Finset.univ) (Finset.subset_univ _) (f := w)
          rw [Finset.sum_union hdisj, Finset.sum_singleton] at htot
          have hsub : ∑ v : V, A v i * w v = ∑ v ∈ Finset.univ \ ({i} ∪ Rball (q - 1) i), A v i * w v := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnv => ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
              Finset.mem_singleton] at hnv
            rcases hnv with rfl | hv
            · rw [hA_loop, zero_mul]
            · rw [(hR_disj i).2 v hv, zero_mul]
          rw [hsub]
          have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ \ ({i} ∪ Rball (q - 1) i)) =>
            mul_le_of_le_one_left (hw_nn v) (hA_le1 v i)
          linarith [htot, this]
        linarith [h1, mul_le_mul_of_nonneg_left hle hq_pos.le]
      have hTc : (T *ᵥ c) i = t * c i + ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) * (Θ ℓ *ᵥ c) i := by
        simp [T, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.one_mulVec]
      have hT_split : t * (m - w i + c i) + ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) * (m + (Θ ℓ *ᵥ c) i) =
          ((q : ℝ) - k * t) * m - t * w i + (T *ᵥ c) i := by
        rw [hTc]
        have : ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) * (m + (Θ ℓ *ᵥ c) i) =
            (∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ)) * m +
            ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) * (Θ ℓ *ᵥ c) i := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [this]
        have : t * m + (∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ)) * m = ((q : ℝ) - k * t) * m := by
          rw [← add_mul, hgeom]
        linarith [this]
      rw [hT_split] at hfin_it
      have hR_val : (Bᵀ *ᵥ w) i + (k - t) * w i + (T *ᵥ c) i ≤ k * t * m := by
        dsimp only [k] at hBT_le hfin_it ⊢
        linarith [hBT_le, hfin_it]
      have hc_eq : (B - Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ w = c := by
        ext v; simp [c, m, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      exact (by rw [hc_eq]; exact hR_val : (Bᵀ *ᵥ w) i + (k - t) * w i +
        (T *ᵥ ((B - Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ w)) i ≤ k * t * m)
    intro i j
    let ej : V → ℝ := fun v => if v = j then 1 else 0
    have hv := hvec ej (fun v => by dsimp only [ej]; split_ifs <;> norm_num) i
    have hsum_ej : ∑ v : V, ej v = 1 := by simp [ej]
    have hT1 : (T *ᵥ fun _ => (1 : ℝ)) i = (q : ℝ) - k * t := by
      have hgeom : t + ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = (q : ℝ) - k * t := by
        have h1a : 1 - a = 1 / (q : ℝ) := by dsimp only [a, k]; field_simp [hq_pos.ne']; ring
        have hsum_g : (1 - a) * ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = 1 - t := by
          have : ∀ r : ℕ, (1 - a) * ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) = 1 - a ^ r := by
            intro r; induction r with
            | zero => simp
            | succ r ih =>
              rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), mul_add,
                show r + 1 - (r + 1) = 0 by omega, pow_zero, mul_one]
              have hsc : ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r + 1 - ℓ) = a * ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                have : r + 1 - ℓ = r - ℓ + 1 := by have := (Finset.mem_Icc.mp hℓ).2; omega
                rw [this, pow_succ']
              rw [hsc, ← mul_assoc, mul_comm (1 - a) a, mul_assoc, ih]; ring
          exact this (q - 2)
        rw [h1a] at hsum_g
        have hval : ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = (q : ℝ) * (1 - t) := by
          have := congrArg ((q : ℝ) * ·) hsum_g; field_simp [hq_pos.ne'] at this ⊢; linarith
        rw [hval]; dsimp only [k]; ring
      have hΘ1 : ∀ ℓ ∈ Finset.Icc 1 (q - 2), (Θ ℓ *ᵥ fun _ => (1 : ℝ)) i = 1 := fun ℓ hℓ => by
        simp [Matrix.mulVec, dotProduct, hΘ_row ℓ (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 i]
      simp only [T, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply]
      rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [hΘ1 ℓ hℓ, mul_one]]
      exact hgeom
    have hJe : ((Matrix.of fun _ _ : V => (1 : ℝ)) *ᵥ ej) = fun _ => (1 : ℝ) := by
      ext v; simp [Matrix.mulVec, dotProduct, ej]
    rw [hsum_ej, mul_one, Matrix.sub_mulVec, Matrix.mulVec_sub, hJe, Pi.sub_apply, hT1] at hv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ej,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv ⊢
    have hBT_e : (Bᵀ *ᵥ fun v => if v = j then 1 else 0) i = Bᵀ i j := by
      simp [Matrix.mulVec, dotProduct]
    have hTB_e : (T *ᵥ (B *ᵥ fun v => if v = j then 1 else 0)) i = (T * B) i j := by
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
    have hv' : Bᵀ i j + (k - t) * (1 : Matrix V V ℝ) i j + (T * B) i j - ((q : ℝ) - k * t) ≤ k * t := by
      have h1ij : (1 : Matrix V V ℝ) i j = if i = j then 1 else 0 := Matrix.one_apply
      rw [h1ij, Matrix.transpose_apply, Matrix.mul_apply]
      have hv_s : (B j i + if i = j then k - t else 0) + (∑ x, T i x * B x j - ((q : ℝ) - k * t)) ≤ k * t := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ej,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] using hv
      split_ifs at hv_s ⊢ <;> linarith [hv_s]
    change Bᵀ i j + (k - t) * (1 : Matrix V V ℝ) i j + (T * B) i j ≤ (q : ℝ)
    linarith [hv']
  -- Helper: `B H = I + (1 / e) 1 λᵀ`!
  have hBH : ∀ i j, (B * H) i j = (1 : Matrix V V ℝ) i j + lam j / e := by
    intro i j
    have hK := congrArg (fun M : Matrix V V ℝ => M i j) hKH
    change ((B - Matrix.of fun _ _ : V => (1 : ℝ)) * H) i j = (1 : Matrix V V ℝ) i j at hK
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply] at hK
    have hlam : lam j / e = ∑ k : V, H k j := by dsimp only [lam]; field_simp [he_pos.ne']
    rw [Matrix.mul_apply]
    have hK' : (∑ k : V, B i k * H k j) - ∑ k : V, H k j = (1 : Matrix V V ℝ) i j := by
      simpa [sub_mul, Finset.sum_sub_distrib, one_mul] using hK
    linarith [hK', hlam]
  -- Part 2: `(H1)`: `(Bᵀ + (k - t) I) H + T ≤ (k t / e) 1 λᵀ`!
  have hH1 : ∀ i j, ((Bᵀ + (k - t) • 1) * H + T) i j ≤ (k * t / e) * lam j := by
    intro i j
    calc ((Bᵀ + (k - t) • 1) * H + T) i j
        = ((Bᵀ + (k - t) • 1 + T * B) * H - T * (B * H - 1)) i j := by
            have heq : (Bᵀ + (k - t) • 1 + T * B) * H - T * (B * H - 1) =
                (Bᵀ + (k - t) • 1) * H + T := by
              rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_one]; abel
            rw [heq]
      _ = (∑ l : V, (Bᵀ + (k - t) • 1 + T * B) i l * H l j) -
            (∑ l : V, T i l * (lam j / e)) := by
            simp only [Matrix.sub_apply, Matrix.mul_apply, hBH, add_sub_cancel_left]
      _ ≤ (∑ l : V, (q : ℝ) * H l j) - ((q : ℝ) - k * t) * (lam j / e) := by
            have hT1 : ∑ l : V, T i l = (q : ℝ) - k * t := by
              have h1a : 1 - a = 1 / (q : ℝ) := by dsimp only [a, k]; field_simp [hq_pos.ne']; ring
              have hsum_g : (1 - a) * ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = 1 - t := by
                have : ∀ r : ℕ, (1 - a) * ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) = 1 - a ^ r := by
                  intro r; induction r with
                  | zero => simp
                  | succ r ih =>
                    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), mul_add,
                show r + 1 - (r + 1) = 0 by omega, pow_zero, mul_one]
                    have hsc : ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r + 1 - ℓ) = a * ∑ ℓ ∈ Finset.Icc 1 r, a ^ (r - ℓ) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                      have : r + 1 - ℓ = r - ℓ + 1 := by have := (Finset.mem_Icc.mp hℓ).2; omega
                      rw [this, pow_succ']
                    rw [hsc, ← mul_assoc, mul_comm (1 - a) a, mul_assoc, ih]; ring
                exact this (q - 2)
              rw [h1a] at hsum_g
              have hval : ∑ ℓ ∈ Finset.Icc 1 (q - 2), a ^ (q - 2 - ℓ) = (q : ℝ) * (1 - t) := by
                have := congrArg ((q : ℝ) * ·) hsum_g; field_simp [hq_pos.ne'] at this ⊢; linarith
              simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                mul_one, Matrix.sum_apply]
              rw [Finset.sum_comm, Finset.sum_congr rfl fun ℓ hℓ => by
                rw [← Finset.mul_sum, hΘ_row ℓ (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2 i, mul_one]]
              rw [hval]; dsimp only [k]; ring
            rw [← Finset.sum_mul, hT1]
            exact sub_le_sub_right
              (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (h16 i l) (hH_nn l j)) _
      _ = (k * t / e) * lam j := by
            rw [← Finset.mul_sum, show ∑ l : V, H l j = lam j / e by dsimp only [lam]; field_simp [he_pos.ne']]
            ring
  -- Part 3: `λ_j ≥ e / k` & `e ≤ k / (n + k)`!
  have hT_nn : ∀ i j, 0 ≤ T i j := fun i j => by
    simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    exact add_nonneg (mul_nonneg ht_pos.le (by by_cases h : i = j <;> simp [Matrix.one_apply, h]))
      (Finset.sum_nonneg fun ℓ _ => mul_nonneg (pow_nonneg ha_pos.le _) (hΘ_nn ℓ i j))
  have hlam_floor : ∀ j, e / k ≤ lam j := fun j => by
    have hd := hH1 j j
    have hTjj : t ≤ T j j := by
      simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte,
        mul_one, Matrix.sum_apply]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun ℓ _ => mul_nonneg (pow_nonneg ha_pos.le _) (hΘ_nn ℓ j j))
    have hBH_nn : 0 ≤ ((Bᵀ + (k - t) • 1) * H) j j :=
      Finset.sum_nonneg fun l _ => mul_nonneg
        (add_nonneg (add_nonneg (by by_cases h : l = j <;> simp [Matrix.one_apply, h])
          (mul_nonneg hq_pos.le (hA_nn l j)))
          (mul_nonneg hkt_pos.le (by by_cases h : j = l <;> simp [Matrix.one_apply, h])))
        (hH_nn l j)
    have hdiag_eq : ((Bᵀ + (k - t) • 1) * H + T) j j = ((Bᵀ + (k - t) • 1) * H) j j + T j j := rfl
    have ht_le : t ≤ (k * t / e) * lam j := by linarith [hd, hdiag_eq, hTjj, hBH_nn]
    rw [div_le_iff₀ hk_pos]
    have hmul := mul_le_mul_of_nonneg_left ht_le he_pos.le
    have hL : e * t = t * e := mul_comm _ _
    have hR : e * ((k * t / e) * lam j) = t * (k * lam j) := by field_simp [he_pos.ne']
    rw [hL, hR] at hmul
    have hle_kl : e ≤ k * lam j := le_of_mul_le_mul_left hmul ht_pos
    linarith [hle_kl]
  have he_cap : e ≤ k / ((Fintype.card V : ℝ) + k) := by
    have hsum_lam : ∑ j : V, lam j = 1 - e := by
      simp only [lam, ← Finset.mul_sum, e]
      have hpos : 0 < 1 + ∑ i : V, ∑ j : V, H i j := by linarith
      rw [show ∑ j : V, ∑ i : V, H i j = ∑ i : V, ∑ j : V, H i j from Finset.sum_comm]
      field_simp [hpos.ne']; ring
    have hlo : (Fintype.card V : ℝ) * (e / k) ≤ 1 - e := by
      rw [← hsum_lam]
      calc (Fintype.card V : ℝ) * (e / k) = ∑ _j : V, (e / k) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ j : V, lam j := Finset.sum_le_sum fun j _ => hlam_floor j
    rw [le_div_iff₀ (by linarith [show (0 : ℝ) ≤ Fintype.card V by positivity])]
    have := mul_le_mul_of_nonneg_left hlo hk_pos.le
    field_simp [hk_pos.ne'] at this; linarith
  -- Part 4: Gram bound `(H2)`: `(k - t) Hᵀ H + H + Hᵀ T ≤ ((k t - 1) / e^2) λ λᵀ`!
  have hH2 : ∀ i j, ((k - t) • (Hᵀ * H) + H + Hᵀ * T) i j ≤ ((k * t - 1) / e ^ 2) * lam i * lam j := by
    intro i j
    have hmul : (Hᵀ * ((Bᵀ + (k - t) • 1) * H + T)) i j ≤
        (Hᵀ * Matrix.of (fun (_ : V) (b : V) => (k * t / e) * lam b)) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hH1 l j) (hH_nn l i)
    have hL : Hᵀ * ((Bᵀ + (k - t) • 1) * H + T) =
        (B * H)ᵀ * H + (k - t) • (Hᵀ * H) + Hᵀ * T := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_one, Matrix.add_mul, Matrix.transpose_mul, Matrix.smul_mul, add_assoc]
    have hBHT : ((B * H)ᵀ * H) i j = H i j + (lam i / e) * (lam j / e) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hBH, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ l : V, (1 : Matrix V V ℝ) l i * H l j = H i j := by
        simp [Matrix.one_apply]
      have h2 : ∑ l : V, (lam i / e) * H l j = (lam i / e) * (lam j / e) := by
        rw [← Finset.mul_sum]; congr 1; dsimp only [lam]; field_simp [he_pos.ne']
      rw [h1, h2]
    have hR : (Hᵀ * Matrix.of (fun (_ : V) (b : V) => (k * t / e) * lam b)) i j =
        (k * t / e ^ 2) * lam i * lam j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← Finset.sum_mul]
      have : ∑ l : V, H l i = lam i / e := by dsimp only [lam]; field_simp [he_pos.ne']
      rw [this]; field_simp [he_pos.ne']
    rw [hL] at hmul
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hBHT, hR] at hmul ⊢
    have hsub : (k * t / e ^ 2) * lam i * lam j - (lam i / e) * (lam j / e) =
        ((k * t - 1) / e ^ 2) * lam i * lam j := by field_simp [he_pos.ne']
    linarith [hmul, hsub]
  -- Part 5: Entrywise cap `e H_{ij} ≤ √((k t - 1) / (k - t)) * λ_j`!
  have hcap_H : ∀ i j, e * H i j ≤ Real.sqrt ((k * t - 1) / (k - t)) * lam j := fun i j => by
    have hdiag := hH2 j j
    have hsq_le : (H i j) ^ 2 ≤ (Hᵀ * H) j j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      exact Finset.single_le_sum (fun l _ => sq_nonneg (H l j)) (Finset.mem_univ i)
    have hHT_nn : 0 ≤ (Hᵀ * T) j j :=
      Finset.sum_nonneg fun l _ => mul_nonneg (hH_nn l j) (hT_nn l j)
    have h1 : (k - t) * (H i j) ^ 2 ≤ ((k * t - 1) / e ^ 2) * (lam j) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_le hkt_pos.le
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
      nlinarith [hdiag, hH_nn j j, hHT_nn]
    have h2 : (e * H i j) ^ 2 ≤ ((k * t - 1) / (k - t)) * (lam j) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg e) hkt_pos.le)
      have hL : e ^ 2 / (k - t) * ((k - t) * (H i j) ^ 2) = (e * H i j) ^ 2 := by
        field_simp [hkt_pos.ne']
      have hR : e ^ 2 / (k - t) * ((k * t - 1) / e ^ 2 * (lam j) ^ 2) =
          (k * t - 1) / (k - t) * (lam j) ^ 2 := by
        field_simp [he_pos.ne', hkt_pos.ne']
      linarith
    have hkt1_nn : 0 ≤ (k * t - 1) / (k - t) := by
      by_contra hc; push Not at hc
      by_cases hlj0 : lam j = 0
      · have h0 : e / k ≤ 0 := by linarith [hlam_floor j]
        linarith [div_pos he_pos hk_pos]
      · have : ((k * t - 1) / (k - t)) * (lam j) ^ 2 < 0 :=
          mul_neg_of_neg_of_pos hc (sq_pos_of_ne_zero hlj0)
        linarith [h2, sq_nonneg (e * H i j)]
    have := Real.le_sqrt_of_sq_le h2
    rwa [Real.sqrt_mul hkt1_nn, Real.sqrt_sq (hlam_nn j)] at this
  exact ⟨h16, hH1, hlam_floor, he_cap, hH2, hcap_H⟩

/-! ## §7. Turn 43 `(H3)–(H4)`: Reverse-Entry Comparison Inequality -/

/-- **Theorem 10 — Turn 43 §5.2 `(H3)–(H4)`: Reverse-Entry Comparison Inequality.**
If `H = K⁻¹ ≥ 0` and probabilities `x, z ≥ 0` satisfy `U = Kᵀ x, V = K z, U + k V ≤ 0, k U + V ≤ 0`
(`k = q - 1, q ≥ 3`), then with disjoint `a = U_+, b = V_+`:
1. `Hᵀ a ≥ x + k Hᵀ b` and `H b ≥ z + k H a` (`(H3)`).
2. `aᵀ (H - k^2 Hᵀ) b ≥ max (aᵀ (z + k x)) (bᵀ (x + k z))` (`(H4)`). -/
theorem reverse_entry_comparison_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (K H : Matrix V V ℝ) {q : ℕ} (hq : 3 ≤ q)
    (hHK : H * K = 1) (hKH : K * H = 1) (hH_nn : ∀ i j, 0 ≤ H i j)
    (x z : V → ℝ) (_hx_nn : ∀ i, 0 ≤ x i) (_hz_nn : ∀ i, 0 ≤ z i)
    (h1 : ∀ i, (Kᵀ *ᵥ x) i + ((q : ℝ) - 1) * (K *ᵥ z) i ≤ 0)
    (h2 : ∀ i, ((q : ℝ) - 1) * (Kᵀ *ᵥ x) i + (K *ᵥ z) i ≤ 0) :
    let k : ℝ := (q : ℝ) - 1
    let a : V → ℝ := fun i => max 0 ((Kᵀ *ᵥ x) i)
    let b : V → ℝ := fun i => max 0 ((K *ᵥ z) i)
    (∀ i, x i + k * (Hᵀ *ᵥ b) i ≤ (Hᵀ *ᵥ a) i) ∧
    (∀ i, z i + k * (H *ᵥ a) i ≤ (H *ᵥ b) i) ∧
    max (dotProduct a (fun i => z i + k * x i)) (dotProduct b (fun i => x i + k * z i)) ≤
      dotProduct a ((H - k ^ 2 • Hᵀ) *ᵥ b) := by
  intro k a b
  have hk_pos : 0 < k := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [k]; linarith
  have ha_nn : ∀ i, 0 ≤ a i := fun i => le_max_left _ _
  have hb_nn : ∀ i, 0 ≤ b i := fun i => le_max_left _ _
  have hU_le : ∀ i, (Kᵀ *ᵥ x) i ≤ a i - k * b i := fun i => by
    by_cases hV : 0 ≤ (K *ᵥ z) i
    · dsimp only [a, b]; rw [max_eq_right hV]
      have hU0 : (Kᵀ *ᵥ x) i ≤ 0 := by linarith [h1 i, mul_nonneg hk_pos.le hV]
      rw [max_eq_left hU0]; linarith [h1 i]
    · push Not at hV; dsimp only [a, b]; rw [max_eq_left hV.le, mul_zero, sub_zero]
      exact le_max_right _ _
  have hV_le : ∀ i, (K *ᵥ z) i ≤ b i - k * a i := fun i => by
    by_cases hU : 0 ≤ (Kᵀ *ᵥ x) i
    · dsimp only [a, b]; rw [max_eq_right hU]
      have hV0 : (K *ᵥ z) i ≤ 0 := by linarith [h2 i, mul_nonneg hk_pos.le hU]
      rw [max_eq_left hV0]; linarith [h2 i]
    · push Not at hU; dsimp only [a, b]; rw [max_eq_left hU.le, mul_zero, sub_zero]
      exact le_max_right _ _
  have hH3a : ∀ i, x i + k * (Hᵀ *ᵥ b) i ≤ (Hᵀ *ᵥ a) i := fun i => by
    have hmul : (Hᵀ *ᵥ (Kᵀ *ᵥ x)) i ≤ (Hᵀ *ᵥ (fun j => a j - k * b j)) i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hU_le j) (hH_nn j i)
    have hL : (Hᵀ *ᵥ (Kᵀ *ᵥ x)) i = x i :=
      congrFun (show Hᵀ *ᵥ (Kᵀ *ᵥ x) = x by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hKH, Matrix.transpose_one, Matrix.one_mulVec]) i
    have hR : (Hᵀ *ᵥ fun j => a j - k * b j) i = (Hᵀ *ᵥ a) i - k * (Hᵀ *ᵥ b) i := by
      change (Hᵀ *ᵥ (a - k • b)) i = _; simp [Matrix.mulVec_sub, Matrix.mulVec_smul]
    linarith [hmul, hL, hR]
  have hH3b : ∀ i, z i + k * (H *ᵥ a) i ≤ (H *ᵥ b) i := fun i => by
    have hmul : (H *ᵥ (K *ᵥ z)) i ≤ (H *ᵥ (fun j => b j - k * a j)) i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hV_le j) (hH_nn i j)
    have hL : (H *ᵥ (K *ᵥ z)) i = z i :=
      congrFun (show H *ᵥ (K *ᵥ z) = z by rw [Matrix.mulVec_mulVec, hHK, Matrix.one_mulVec]) i
    have hR : (H *ᵥ fun j => b j - k * a j) i = (H *ᵥ b) i - k * (H *ᵥ a) i := by
      change (H *ᵥ (b - k • a)) i = _; simp [Matrix.mulVec_sub, Matrix.mulVec_smul]
    linarith [hmul, hL, hR]
  have hswap : dotProduct b (Hᵀ *ᵥ a) = dotProduct a (H *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
  have hswap2 : dotProduct a (Hᵀ *ᵥ b) = dotProduct b (H *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
  have hsub : dotProduct a ((H - k ^ 2 • Hᵀ) *ᵥ b) =
      dotProduct a (H *ᵥ b) - k ^ 2 * dotProduct b (H *ᵥ a) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hswap2]
  have hbd1 : dotProduct a (fun i => z i + k * x i) ≤ dotProduct a ((H - k ^ 2 • Hᵀ) *ᵥ b) := by
    have hs1 : dotProduct a z + k * dotProduct a (H *ᵥ a) ≤ dotProduct a (H *ᵥ b) := by
      calc dotProduct a z + k * dotProduct a (H *ᵥ a)
          = ∑ i : V, a i * (z i + k * (H *ᵥ a) i) := by
              simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by ring)
        _ ≤ ∑ i : V, a i * (H *ᵥ b) i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH3b i) (ha_nn i)
    have hs2 : dotProduct a x + k * dotProduct b (H *ᵥ a) ≤ dotProduct a (H *ᵥ a) := by
      have hcomm : dotProduct a (Hᵀ *ᵥ b) = dotProduct b (H *ᵥ a) := hswap2
      calc dotProduct a x + k * dotProduct b (H *ᵥ a)
          = ∑ i : V, a i * (x i + k * (Hᵀ *ᵥ b) i) := by
              rw [← hcomm]; simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by ring)
        _ ≤ ∑ i : V, a i * (Hᵀ *ᵥ a) i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH3a i) (ha_nn i)
        _ = dotProduct a (H *ᵥ a) := by
              rw [show (∑ i : V, a i * (Hᵀ *ᵥ a) i) = dotProduct a (Hᵀ *ᵥ a) from rfl,
                Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
    rw [hsub]
    have h1' : dotProduct a (fun i => z i + k * x i) = dotProduct a z + k * dotProduct a x := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by ring)
    rw [h1']; nlinarith [hs1, hs2, hk_pos]
  have hbd2 : dotProduct b (fun i => x i + k * z i) ≤ dotProduct a ((H - k ^ 2 • Hᵀ) *ᵥ b) := by
    have hs1 : dotProduct b x + k * dotProduct b (Hᵀ *ᵥ b) ≤ dotProduct a (H *ᵥ b) := by
      rw [← hswap]
      calc dotProduct b x + k * dotProduct b (Hᵀ *ᵥ b)
          = ∑ i : V, b i * (x i + k * (Hᵀ *ᵥ b) i) := by
              simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by ring)
        _ ≤ ∑ i : V, b i * (Hᵀ *ᵥ a) i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH3a i) (hb_nn i)
    have hs2 : dotProduct b z + k * dotProduct b (H *ᵥ a) ≤ dotProduct b (Hᵀ *ᵥ b) := by
      calc dotProduct b z + k * dotProduct b (H *ᵥ a)
          = ∑ i : V, b i * (z i + k * (H *ᵥ a) i) := by
              simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by ring)
        _ ≤ ∑ i : V, b i * (H *ᵥ b) i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH3b i) (hb_nn i)
        _ = dotProduct b (Hᵀ *ᵥ b) := by
              rw [show (∑ i : V, b i * (H *ᵥ b) i) = dotProduct b (H *ᵥ b) from rfl,
                Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, dotProduct_comm]
    rw [hsub]
    have h1' : dotProduct b (fun i => x i + k * z i) = dotProduct b x + k * dotProduct b z := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by ring)
    rw [h1']; nlinarith [hs1, hs2, hk_pos]
  exact ⟨hH3a, hH3b, max_le hbd1 hbd2⟩

/-! ## §8. Turn 39 §8.1: Regular Exact Strict-Column Criterion -/

/-- **Theorem 11 — Turn 39 §8.1 (`(24)`): Exact Strict-Column Criterion for Regular Graphs.**
On any `d`-regular oriented digraph (`∀ i, outdeg i = indeg i = d`) and `q ≥ 3`:
there exists a strict weak column `(t, y)` (`0 ≤ t ≤ 1, y ≥ 0, ∑ y < 1, B t ≥ 1, L t = Bᵀ y`)
**if and only if** `n < 1 + q * d`! -/
theorem regular_exact_strict_column_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) {q d : ℕ} (hq : 3 ≤ q)
    (hout : ∀ i : V, (D.out i).card = d)
    (hin : ∀ i : V, (D.inn i).card = d) :
    (∃ (t y : V → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ (∀ i, 0 ≤ y i) ∧
      (∑ i : V, y i < 1) ∧ (∀ i, 1 ≤ (D.B q *ᵥ t) i) ∧
      (D.LQ q *ᵥ t = (D.B q)ᵀ *ᵥ y)) ↔
    Fintype.card V < 1 + q * d := by
  set n : ℝ := (Fintype.card V : ℝ)
  set h : ℝ := (q : ℝ) - 2
  set b : ℝ := 1 + (q : ℝ) * (d : ℝ)
  set l : ℝ := 1 + ((q : ℝ) / h) * (n - 1 - 2 * (d : ℝ))
  have hh_pos : 0 < h := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [h]; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos
  have hl_pos : 0 < l := by
    have hge : 2 * d ≤ Fintype.card V - 1 := by
      obtain ⟨i0⟩ := ‹Nonempty V›
      have hdisj : Disjoint (D.out i0) (D.inn i0) := Finset.disjoint_left.mpr fun v h1 h2 =>
        D.oriented i0 v (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hni : i0 ∉ D.out i0 ∪ D.inn i0 := by
        simp [OrientedDigraph.out, OrientedDigraph.inn, D.loopless]
      have hcard : (D.out i0 ∪ D.inn i0).card ≤ (Finset.univ.erase i0).card :=
        Finset.card_le_card fun v hv => Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hv), Finset.mem_univ v⟩
      rw [Finset.card_union_of_disjoint hdisj, hout i0, hin i0, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ] at hcard
      omega
    have hge_r : (2 : ℝ) * (d : ℝ) ≤ n - 1 := by
      have h1 : 2 * d + 1 ≤ Fintype.card V := by
        have := Fintype.card_pos (α := V); omega
      have h2 : (2 : ℝ) * (d : ℝ) + 1 ≤ n := by
        have hcast : ((2 * d + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr h1
        push_cast at hcast; exact hcast
      linarith
    dsimp only [l]; exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg hq_pos.le hh_pos.le) (by linarith))
  have hcol_B : ∀ j : V, ∑ i : V, D.B q i j = b := fun j => by
    simp only [OrientedDigraph.B, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      OrientedDigraph.A, Matrix.of_apply, Finset.sum_boole]
    rw [show (Finset.univ.filter fun i => D.adj i j) = D.inn j from rfl, hin j]
  have hcol_BT : ∀ j : V, ∑ i : V, (D.B q)ᵀ i j = b := fun j => by
    simp only [OrientedDigraph.B, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← Finset.mul_sum, OrientedDigraph.A, Matrix.of_apply, Finset.sum_boole]
    rw [show (Finset.univ.filter fun i => D.adj j i) = D.out j from rfl, hout j]
  have hcol_L : ∀ j : V, ∑ i : V, D.LQ q i j = l := fun j => by
    have hsum_F : ∑ i : V, D.F i j = n - 1 - 2 * (d : ℝ) := by
      rw [D.F_eq_J_sub]
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, OrientedDigraph.A, Finset.sum_boole]
      rw [show (Finset.univ.filter fun i => D.adj i j) = D.inn j from rfl,
        show (Finset.univ.filter fun i => D.adj j i) = D.out j from rfl, hin j, hout j]
      dsimp only [n]; ring
    simp only [OrientedDigraph.LQ, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum_F]
    dsimp only [l, h]
  have hfac : h * (n * l - b ^ 2) = (n - b) * ((q : ℝ) * n + h * b) := by
    have hh_ne : h ≠ 0 := hh_pos.ne'
    dsimp only [l, b]; field_simp [hh_ne]; ring
  constructor
  · rintro ⟨t, y, ht, _, hY_lt, hcov, hstat⟩
    have hsum_t : n ≤ b * ∑ i : V, t i := by
      calc n = ∑ _i : V, (1 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i : V, (D.B q *ᵥ t) i := Finset.sum_le_sum fun i _ => hcov i
        _ = ∑ j : V, (∑ i : V, D.B q i j) * t j := by
              simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = b * ∑ j : V, t j := by simp_rw [hcol_B, ← Finset.mul_sum]
    have hsum_stat : l * ∑ j : V, t j = b * ∑ j : V, y j := by
      have h1 : ∑ i : V, (D.LQ q *ᵥ t) i = ∑ i : V, ((D.B q)ᵀ *ᵥ y) i := by simp_rw [hstat]
      have hL : ∑ i : V, (D.LQ q *ᵥ t) i = l * ∑ j : V, t j := by
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hcol_L, ← Finset.mul_sum]
      have hR : ∑ i : V, ((D.B q)ᵀ *ᵥ y) i = b * ∑ j : V, y j := by
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hcol_BT, ← Finset.mul_sum]
      linarith
    have hnl_lt : n * l < b ^ 2 := by
      have h1 : n * l ≤ b * (l * ∑ j : V, t j) := by
        have := mul_le_mul_of_nonneg_right hsum_t hl_pos.le; linarith
      have h2 : b * (b * ∑ j : V, y j) < b ^ 2 := by nlinarith [hY_lt, sq_pos_of_pos hb_pos]
      linarith [h1, h2, congrArg (b * ·) hsum_stat]
    have hneg : (n - b) * ((q : ℝ) * n + h * b) < 0 := by
      rw [← hfac]; exact mul_neg_of_pos_of_neg hh_pos (by linarith)
    have hpos_f : 0 < (q : ℝ) * n + h * b := add_pos (mul_pos hq_pos hn_pos) (mul_pos hh_pos hb_pos)
    have hn_lt : n < b := by
      have : n - b < 0 := by nlinarith
      linarith
    have : (Fintype.card V : ℝ) < ((1 + q * d : ℕ) : ℝ) := by
      push_cast; dsimp only [n, b] at hn_lt; linarith
    exact_mod_cast this
  · intro hlt
    have hn_lt : n < b := by
      have : (Fintype.card V : ℝ) < ((1 + q * d : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; dsimp only [n, b]; linarith
    have hnl_lt : n * l < b ^ 2 := by
      have hneg : (n - b) * ((q : ℝ) * n + h * b) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (add_pos (mul_pos hq_pos hn_pos) (mul_pos hh_pos hb_pos))
      rw [← hfac] at hneg
      have := neg_of_mul_neg_right hneg hh_pos.le
      linarith
    refine ⟨fun _ => 1 / b, fun _ => l / b ^ 2, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨div_nonneg one_pos.le hb_pos.le, (div_le_one hb_pos).mpr (by dsimp only [b]; linarith [show (0 : ℝ) ≤ (q : ℝ) * (d : ℝ) by positivity])⟩
    · intro _; exact div_nonneg hl_pos.le (sq_nonneg b)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (l / b ^ 2) < 1
      rw [mul_div_assoc', div_lt_one (sq_pos_of_pos hb_pos)]; exact hnl_lt
    · intro i
      have hrow_B : (D.B q *ᵥ fun _ => (1 : ℝ)) i = b := by
        simp only [OrientedDigraph.B, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, D.A_mulVec_eq_outSum, Finset.sum_const,
          nsmul_eq_mul, mul_one, hout i]; dsimp only [b]
      rw [show (fun _ : V => 1 / b) = (1 / b) • fun _ : V => (1 : ℝ) by ext; simp,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hrow_B, one_div, inv_mul_cancel₀ hb_pos.ne']
    · ext i
      have hrow_L : (D.LQ q *ᵥ fun _ => (1 : ℝ)) i = l := by
        have hF1 : (D.F *ᵥ fun _ => (1 : ℝ)) i = n - 1 - 2 * (d : ℝ) := by
          rw [D.F_eq_J_sub]
          simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.sub_apply, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            OrientedDigraph.A, Finset.sum_boole]
          rw [show (Finset.univ.filter fun j => D.adj i j) = D.out i from rfl,
            show (Finset.univ.filter fun j => D.adj j i) = D.inn i from rfl, hout i, hin i]
          dsimp only [n]; ring
        rw [D.LQ_mulVec, hF1]
      have hrow_BT : ((D.B q)ᵀ *ᵥ fun _ => (1 : ℝ)) i = b := by
        rw [D.BT_mulVec, D.AT_mulVec_eq_inSum]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hin i]; dsimp only [b]
      rw [show (fun _ : V => 1 / b) = (1 / b) • fun _ : V => (1 : ℝ) by ext; simp,
        show (fun _ : V => l / b ^ 2) = (l / b ^ 2) • fun _ : V => (1 : ℝ) by ext; simp,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, hrow_L, hrow_BT]; field_simp [hb_pos.ne']

end DATG.Batch7.TrackA
