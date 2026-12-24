/-
  LeanCH/DATG/GeneralReductionsAndTransfer.lean
  Stage `§5.22` Modular Leaf Module (Module 24) — Purely General-Graph
  (All-`n`, All-Degree, Zero-Special-Family) Reductions & Obstructions:

  - **Part 1 — Circulant-Blowup Diagonal Recovery (`Astra B §1.1`):**
    `WeightedEulerianCH4`, `circulantBlock` (`J(b, d)` with `4 * d < b`), `circulantBlowup`,
    `unweighted_eulerian_qfree4_four_arcs_le_iff_weightedEulerianCH4`, and
    `asymptotic_eulerian_qfree4_implies_weightedEulerianCH4`.
  - **Part 2 — Tournament Directed-Triangle-Marking Equivalence (`Astra B §2, Theorem 2`):**
    `IsTriangleFreeMarking`, `triangleFreeMarking_iff_twoBall_subset`,
    `triangleFreeMarking_not_hasDirectedCycleLe_four`, `qfree4_exists_host_tournament`,
    `cyclicShiftBalanceLift`, `tournament_triangle_marking_iff_weightedEulerianCH4`,
    and `tournament_triangle_marking_implies_weightedEulerianCH4`.
  - **Part 3 — Universal Sharp Minimum-Fragment Ball Transfer (`Astra A §1`):**
    `outBdry`, `outClos`, `extSet`, `IsLocalMinFragment`, `internalKOutBall`,
    `card_internalKOutBall_eq_induced`, `minFragment_exterior_expansion` (`(1)`),
    `minFragment_ball_transfer` (`(2)`), `minFragment_saturated_ball_identity` (`(3)`),
    `minFragment_rev_pb_transfer` (`(6)`), and `subsetDeficitK_minFragment_exterior_lt`.
  - **Part 4 — Sharp Rectangle Moment-Preservation Obstruction (`Astra B §6.1`, Eq. `(9)`):**
    `sylvesterOp`, `sylvesterOp_mem_twoBall`, and `rectangle_moment_preservation_kernel_bound`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.SixRegularCH4AndBHall
import LeanCH.DATG.MultiRootBounds

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.22. General-Graph Reductions, Tournament Triangle-Marking Equivalence,
           Minimum-Fragment Ball Transfer, and Rectangle Moment Obstruction
    ========================================================================== -/

/-! ### Part 1 — Circulant-Blowup Diagonal Recovery (`Astra B §1.1`) -/

/-- Weighted-Eulerian `CH(4)` in quadratic form on all `QFree(4)` oriented digraphs. -/
def WeightedEulerianCH4 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
    ∀ (x : Fin n → ℝ), (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
      (∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) →
      (∑ i : Fin n, (x i) ^ 2) +
        4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1

/-- Weighted-Eulerian `CH(4)` implies the existence of a positive-weight vertex satisfying
    `x_i + 4 ∑_{j ∈ O_i} x_j ≤ 1`. -/
lemma weightedEulerianCH4_implies_row_le_one (hW : WeightedEulerianCH4)
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  have hquad := hW n hn D hfree x hx_nn hx_sum heul
  have hsum_row : ∑ i : Fin n, x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) ≤ 1 := by
    have heq : ∑ i : Fin n, x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) =
        (∑ i : Fin n, (x i) ^ 2) +
          4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) := by
      simp_rw [← D.adjMat_mulVec_eq_sum_outNbrs x, mul_add, Finset.sum_add_distrib, ← sq]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ j : Fin n, x i * (4 * (D.adjMat i j * x j))
          = ∑ j : Fin n, 4 * (x i * D.adjMat i j * x j) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = 4 * ∑ j : Fin n, x i * D.adjMat i j * x j := (Finset.mul_sum _ _ _).symm
    linarith
  by_contra hno
  push Not at hno
  have hge : ∀ i : Fin n, x i ≤ x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) := fun i => by
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hpos : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hxi)
      nlinarith [hno i hpos]
  have hex : ∃ i : Fin n, 0 < x i := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin n, x i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hlt : x i0 < x i0 * (x i0 + 4 * (∑ j ∈ D.outNbrs i0, x j)) := by
    nlinarith [hno i0 hi0]
  have hsum_gt : ∑ i : Fin n, x i < ∑ i : Fin n, x i * (x i + 4 * (∑ j ∈ D.outNbrs i, x j)) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨i0, Finset.mem_univ i0, hlt⟩
  linarith

/-- Cyclic step `(j - i) mod b` on `Fin b`. -/
private def modStep (b : ℕ) (i j : Fin b) : ℕ :=
  (j.val + b - i.val) % b

private lemma modStep_self (b : ℕ) (i : Fin b) : modStep b i i = 0 := by
  simp only [modStep]
  rw [show i.val + b - i.val = b by omega, Nat.mod_self]

private lemma modStep_add_symm {b : ℕ} {i j : Fin b} (hne : i ≠ j) :
    modStep b i j + modStep b j i = b := by
  have hne' : i.val ≠ j.val := Fin.val_ne_of_ne hne
  have hi := i.isLt
  have hj := j.isLt
  simp only [modStep]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · rw [show j.val + b - i.val = (j.val - i.val) + b by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j.val - i.val < b),
      Nat.mod_eq_of_lt (by omega : i.val + b - j.val < b)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : j.val + b - i.val < b),
      show i.val + b - j.val = (i.val - j.val) + b by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - j.val < b)]
    omega

private lemma modStep_eq_add_mod {b : ℕ} (i j : Fin b) (s : ℕ) (hs : s < b) :
    modStep b i j = s ↔ j.val = (i.val + s) % b := by
  have hi := i.isLt
  have hj := j.isLt
  have hb : 0 < b := by omega
  simp only [modStep]
  constructor
  · intro h
    by_cases hle : i.val ≤ j.val
    · rw [show j.val + b - i.val = (j.val - i.val) + b by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
      rw [show i.val + s = j.val by omega, Nat.mod_eq_of_lt hj]
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      rw [show i.val + s = j.val + b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · intro h
    by_cases hlt : i.val + s < b
    · rw [Nat.mod_eq_of_lt hlt] at h
      rw [h, show i.val + s + b - i.val = s + b by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hs]
    · rw [show i.val + s = (i.val + s - b) + b by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
      rw [h, show i.val + s - b + b - i.val = s by omega, Nat.mod_eq_of_lt hs]

/-- Circulant digraph `J(b, d)` with steps `1, ..., d` modulo `b` (for `4 * d < b`). -/
def circulantBlock (b d : ℕ) (hbd : 4 * d < b) : OrientedDigraph b where
  adj := fun i j => decide (1 ≤ modStep b i j ∧ modStep b i j ≤ d)
  irrefl := fun i => by simp [modStep_self]
  antisymm := fun i j hij => by
    simp only [decide_eq_true_eq] at hij
    have hne : i ≠ j := by
      rintro rfl; rw [modStep_self] at hij; omega
    have hsum := modStep_add_symm hne
    simp only [decide_eq_false_iff_not]; omega

lemma circulantBlock_outDeg {b d : ℕ} (hbd : 4 * d < b) (i : Fin b) :
    (circulantBlock b d hbd).outDeg i = d := by
  have hb : 0 < b := by omega
  unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
  have hbij : (Finset.univ.filter fun j : Fin b => (circulantBlock b d hbd).adj i j = true).card =
      (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun j hj => ⟨modStep b i j - 1, ?_⟩) ?_ ?_ ?_
    · have h := (Finset.mem_filter.mp hj).2
      simp only [circulantBlock, decide_eq_true_eq] at h; omega
    · intro j hj; exact Finset.mem_univ _
    · intro j1 hj1 j2 hj2 heq
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      simp only [circulantBlock, decide_eq_true_eq] at h1 h2
      have hstep : modStep b i j1 = modStep b i j2 := by
        have := congrArg Fin.val heq; dsimp at this; omega
      have h1e := (modStep_eq_add_mod i j1 (modStep b i j1) (by omega)).mp rfl
      have h2e := (modStep_eq_add_mod i j2 (modStep b i j1) (by omega)).mp hstep.symm
      exact Fin.ext (h1e.trans h2e.symm)
    · intro k _
      refine ⟨⟨(i.val + (k.val + 1)) % b, Nat.mod_lt _ hb⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [circulantBlock, decide_eq_true_eq]
        have hs : modStep b i ⟨(i.val + (k.val + 1)) % b, Nat.mod_lt _ hb⟩ = k.val + 1 :=
          (modStep_eq_add_mod i _ (k.val + 1) (by omega)).mpr rfl
        rw [hs]; omega
      · apply Fin.ext
        have hs : modStep b i ⟨(i.val + (k.val + 1)) % b, Nat.mod_lt _ hb⟩ = k.val + 1 :=
          (modStep_eq_add_mod i _ (k.val + 1) (by omega)).mpr rfl
        dsimp; rw [hs]; omega
  rw [hbij, Finset.card_fin]

lemma circulantBlock_inDeg {b d : ℕ} (hbd : 4 * d < b) (j : Fin b) :
    (circulantBlock b d hbd).inDeg j = d := by
  have hb : 0 < b := by omega
  unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
  have hbij : (Finset.univ.filter fun i : Fin b => (circulantBlock b d hbd).adj i j = true).card =
      (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun i hi => ⟨modStep b i j - 1, ?_⟩) ?_ ?_ ?_
    · have h := (Finset.mem_filter.mp hi).2
      simp only [circulantBlock, decide_eq_true_eq] at h; omega
    · intro i hi; exact Finset.mem_univ _
    · intro i1 hi1 i2 hi2 heq
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      simp only [circulantBlock, decide_eq_true_eq] at h1 h2
      have hstep : modStep b i1 j = modStep b i2 j := by
        have := congrArg Fin.val heq; dsimp at this; omega
      have hne1 : i1 ≠ j := by rintro rfl; rw [modStep_self] at h1; omega
      have hne2 : i2 ≠ j := by rintro rfl; rw [modStep_self] at h2; omega
      have hs1 := modStep_add_symm hne1
      have hs2 := modStep_add_symm hne2
      have hrev : modStep b j i1 = modStep b j i2 := by omega
      have h1e := (modStep_eq_add_mod j i1 (modStep b j i1) (by omega)).mp rfl
      have h2e := (modStep_eq_add_mod j i2 (modStep b j i1) (by omega)).mp hrev.symm
      exact Fin.ext (h1e.trans h2e.symm)
    · intro k _
      let i : Fin b := ⟨(j.val + b - (k.val + 1)) % b, Nat.mod_lt _ hb⟩
      have hi_rev : modStep b j i = b - (k.val + 1) :=
        (modStep_eq_add_mod j i (b - (k.val + 1)) (by omega)).mpr (by
          dsimp [i]; congr 1; omega)
      have hine : j ≠ i := by
        rintro heq; rw [← heq, modStep_self] at hi_rev; omega
      have hi_fwd : modStep b i j = k.val + 1 := by
        have := modStep_add_symm hine; omega
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [circulantBlock, decide_eq_true_eq, hi_fwd]; omega
      · apply Fin.ext; dsimp; rw [hi_fwd]; omega
  rw [hbij, Finset.card_fin]

lemma circulantBlock_isEulerian {b d : ℕ} (hbd : 4 * d < b) :
    (circulantBlock b d hbd).IsEulerian := fun v => by
  change (circulantBlock b d hbd).outDeg v = (circulantBlock b d hbd).inDeg v
  rw [circulantBlock_outDeg hbd v, circulantBlock_inDeg hbd v]

private lemma circulantBlock_walk_mod {b d : ℕ} (hbd : 4 * d < b) :
    ∀ (t : ℕ) (u v : Fin b), (circulantBlock b d hbd).hasWalk t u v →
      ∃ s : ℕ, t ≤ s ∧ s ≤ t * d ∧ v.val = (u.val + s) % b
  | 0, u, v, h => by
      change u = v at h; subst h
      exact ⟨0, le_rfl, by simp, (Nat.mod_eq_of_lt u.isLt).symm⟩
  | t + 1, u, v, ⟨w, huw, hwv⟩ => by
      simp only [circulantBlock, decide_eq_true_eq] at huw
      let s1 := modStep b u w
      have h1 : 1 ≤ s1 := huw.1
      have h2 : s1 ≤ d := huw.2
      have hw_eq : w.val = (u.val + s1) % b :=
        (modStep_eq_add_mod u w s1 (by omega)).mp rfl
      obtain ⟨s2, h3, h4, hv_eq⟩ := circulantBlock_walk_mod hbd t w v hwv
      refine ⟨s1 + s2, by omega, by nlinarith, ?_⟩
      rw [hv_eq, hw_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

lemma circulantBlock_not_hasDirectedCycleLe_four {b d : ℕ} (hbd : 4 * d < b) :
    ¬(circulantBlock b d hbd).hasDirectedCycleLe 4 := by
  rintro ⟨t, ht1, ht4, u, hu⟩
  obtain ⟨s, hs1, hs2, hmod⟩ := circulantBlock_walk_mod hbd t u u hu
  have hsb : s < b := by nlinarith
  have h0 : modStep b u u = s := (modStep_eq_add_mod u u s hsb).mpr hmod
  rw [modStep_self] at h0
  omega

/-- Circulant-filled blowup replacing vertex `i` of `D` by `circulantBlock (m i) (d i)` and
    each arc `i → j` by a complete join. -/
noncomputable def circulantBlowup {s : ℕ} (D : OrientedDigraph s) (m d : Fin s → ℕ)
    (hbd : ∀ i : Fin s, 4 * d i < m i) : OrientedDigraph (∑ i : Fin s, m i) :=
  let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  { adj := fun u v =>
      if (e u).1 = (e v).1 then
        decide (1 ≤ ((e v).2.val + m (e u).1 - (e u).2.val) % m (e u).1 ∧
          ((e v).2.val + m (e u).1 - (e u).2.val) % m (e u).1 ≤ d (e u).1)
      else D.adj (e u).1 (e v).1
    irrefl := fun u => by
      simp only [↓reduceIte, decide_eq_false_iff_not]
      have h0 : ((e u).2.val + m (e u).1 - (e u).2.val) % m (e u).1 = 0 := by
        rw [show (e u).2.val + m (e u).1 - (e u).2.val = m (e u).1 by omega, Nat.mod_self]
      omega
    antisymm := fun u v huv => by
      by_cases heq : (e u).1 = (e v).1
      · simp only [heq, ↓reduceIte, decide_eq_true_eq] at huv
        simp only [heq, ↓reduceIte, decide_eq_false_iff_not]
        let a : Fin (m (e v).1) := ⟨(e u).2.val, heq ▸ (e u).2.isLt⟩
        let b : Fin (m (e v).1) := (e v).2
        have huv' : 1 ≤ modStep (m (e v).1) a b ∧ modStep (m (e v).1) a b ≤ d (e v).1 := by
          simpa [modStep, a, b, heq] using huv
        have hne : a ≠ b := by rintro h; rw [h, modStep_self] at huv'; omega
        have hsum := modStep_add_symm hne
        have hbd' := hbd (e v).1
        change ¬(1 ≤ modStep (m (e v).1) b a ∧ modStep (m (e v).1) b a ≤ d (e v).1)
        omega
      · have hne' : (e v).1 ≠ (e u).1 := Ne.symm heq
        simp only [heq, ↓reduceIte] at huv
        simp only [hne', ↓reduceIte]
        exact D.antisymm _ _ huv }

private lemma circulantBlowup_walk_dichotomy {s : ℕ} (D : OrientedDigraph s) (m d : Fin s → ℕ)
    (hbd : ∀ i : Fin s, 4 * d i < m i) :
    let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
    ∀ (t : ℕ) (u v : Fin (∑ i : Fin s, m i)),
      (circulantBlowup D m d hbd).hasWalk t u v →
      ((e u).1 = (e v).1 ∧
        ∃ r : ℕ, t ≤ r ∧ r ≤ t * d (e u).1 ∧ (e v).2.val = ((e u).2.val + r) % m (e u).1) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧ D.hasWalk r (e u).1 (e v).1) := by
  intro e t
  induction t with
  | zero =>
      intro u v h; change u = v at h; subst h
      exact Or.inl ⟨rfl, 0, le_rfl, by simp, (Nat.mod_eq_of_lt (e u).2.isLt).symm⟩
  | succ t ih =>
      intro u v ⟨w, huw, hwv⟩
      by_cases heq : (e u).1 = (e w).1
      · have hstep : 1 ≤ ((e w).2.val + m (e u).1 - (e u).2.val) % m (e u).1 ∧
            ((e w).2.val + m (e u).1 - (e u).2.val) % m (e u).1 ≤ d (e u).1 := by
          simpa [circulantBlowup, e, heq] using huw
        let a : Fin (m (e u).1) := (e u).2
        let b : Fin (m (e u).1) := ⟨(e w).2.val, heq.symm ▸ (e w).2.isLt⟩
        have hb_eq : b.val = (a.val + modStep (m (e u).1) a b) % m (e u).1 :=
          (modStep_eq_add_mod a b _ (by have := hbd (e u).1; dsimp [modStep, a, b] at hstep ⊢; omega)).mp rfl
        rcases ih w v hwv with ⟨hwv_eq, r2, hr2_1, hr2_2, hv_eq⟩ | ⟨r, hr1, hr2, hDw⟩
        · refine Or.inl ⟨heq.trans hwv_eq, modStep (m (e u).1) a b + r2, by
            dsimp [modStep, a, b]; omega, by
            have hd_eq : d (e w).1 = d (e u).1 := by rw [heq]
            dsimp [modStep, a, b] at hstep ⊢; nlinarith, ?_⟩
          have hm_eq : m (e w).1 = m (e u).1 := by rw [heq]
          have hrew : ((e w).2.val + r2) % m (e w).1 = (b.val + r2) % m (e u).1 :=
            congrArg (fun k => ((e w).2.val + r2) % k) hm_eq
          rw [hv_eq, hrew, hb_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        · exact Or.inr ⟨r, hr1, by omega, by rwa [heq]⟩
      · have hDstep : D.adj (e u).1 (e w).1 = true := by
          simpa [circulantBlowup, e, heq] using huw
        rcases ih w v hwv with ⟨hwv_eq, _⟩ | ⟨r, hr1, hr2, hDw⟩
        · exact Or.inr ⟨1, le_rfl, by omega, ⟨(e v).1, hwv_eq ▸ hDstep, rfl⟩⟩
        · exact Or.inr ⟨r + 1, by omega, by omega,
            show D.hasWalk (r + 1) (e u).1 (e v).1 from ⟨(e w).1, hDstep, hDw⟩⟩

lemma circulantBlowup_not_hasDirectedCycleLe_four {s : ℕ} (D : OrientedDigraph s)
    (m d : Fin s → ℕ) (hbd : ∀ i : Fin s, 4 * d i < m i) (hfree : ¬D.hasDirectedCycleLe 4) :
    ¬(circulantBlowup D m d hbd).hasDirectedCycleLe 4 := by
  let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  rintro ⟨t, ht1, ht4, u, hu⟩
  rcases circulantBlowup_walk_dichotomy D m d hbd t u u hu with
    ⟨_, r, hr1, hr2, hmod⟩ | ⟨r, hr1, hr2, hDw⟩
  · have hrb : r < m (e u).1 := by have := hbd (e u).1; nlinarith
    have h0 : modStep (m (e u).1) (e u).2 (e u).2 = r :=
      (modStep_eq_add_mod (e u).2 (e u).2 r hrb).mpr hmod
    rw [modStep_self] at h0; omega
  · exact hfree ⟨r, hr1, by omega, (e u).1, hDw⟩

lemma circulantBlowup_outDeg {s : ℕ} (D : OrientedDigraph s) (m d : Fin s → ℕ)
    (hbd : ∀ i : Fin s, 4 * d i < m i) (u : Fin (∑ i : Fin s, m i)) :
    let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
    (circulantBlowup D m d hbd).outDeg u =
      d (e u).1 + ∑ j : Fin s, if D.adj (e u).1 j = true then m j else 0 := by
  intro e
  set i0 := (e u).1
  unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
  have hsum : (Finset.univ.filter fun v => (circulantBlowup D m d hbd).adj u v = true).card =
      ∑ p : Σ j : Fin s, Fin (m j),
        if (if i0 = p.1 then
          decide (1 ≤ (p.2.val + m i0 - (e u).2.val) % m i0 ∧
            (p.2.val + m i0 - (e u).2.val) % m i0 ≤ d i0)
        else D.adj i0 p.1) = true then 1 else 0 := by
    rw [Finset.card_filter]
    exact Equiv.sum_comp e (fun p : Σ j : Fin s, Fin (m j) =>
      if (if i0 = p.1 then
        decide (1 ≤ (p.2.val + m i0 - (e u).2.val) % m i0 ∧
          (p.2.val + m i0 - (e u).2.val) % m i0 ≤ d i0)
      else D.adj i0 p.1) = true then (1 : ℕ) else 0)
  rw [hsum, Fintype.sum_sigma]
  have hterm : ∀ j : Fin s,
      (∑ x : Fin (m j),
        if (if i0 = j then
          decide (1 ≤ (x.val + m i0 - (e u).2.val) % m i0 ∧
            (x.val + m i0 - (e u).2.val) % m i0 ≤ d i0)
        else D.adj i0 j) = true then 1 else 0) =
      (if j = i0 then d i0 else 0) + (if D.adj i0 j = true then m j else 0) := by
    intro j
    by_cases hji : j = i0
    · subst hji
      simp only [↓reduceIte, D.irrefl, Bool.false_eq_true, add_zero]
      rw [← Finset.card_filter]
      exact circulantBlock_outDeg (hbd i0) (e u).2
    · have hij : i0 ≠ j := Ne.symm hji
      simp only [hij, hji, ↓reduceIte, zero_add]
      by_cases ha : D.adj i0 j = true <;> simp [ha]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
  simp

lemma circulantBlowup_inDeg {s : ℕ} (D : OrientedDigraph s) (m d : Fin s → ℕ)
    (hbd : ∀ i : Fin s, 4 * d i < m i) (v : Fin (∑ i : Fin s, m i)) :
    let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
    (circulantBlowup D m d hbd).inDeg v =
      d (e v).1 + ∑ i : Fin s, if D.adj i (e v).1 = true then m i else 0 := by
  intro e
  set j0 := (e v).1
  unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
  have hsum : (Finset.univ.filter fun u => (circulantBlowup D m d hbd).adj u v = true).card =
      ∑ p : Σ i : Fin s, Fin (m i),
        if (if p.1 = j0 then
          decide (1 ≤ ((e v).2.val + m p.1 - p.2.val) % m p.1 ∧
            ((e v).2.val + m p.1 - p.2.val) % m p.1 ≤ d p.1)
        else D.adj p.1 j0) = true then 1 else 0 := by
    rw [Finset.card_filter]
    exact Equiv.sum_comp e (fun p : Σ i : Fin s, Fin (m i) =>
      if (if p.1 = j0 then
        decide (1 ≤ ((e v).2.val + m p.1 - p.2.val) % m p.1 ∧
          ((e v).2.val + m p.1 - p.2.val) % m p.1 ≤ d p.1)
      else D.adj p.1 j0) = true then (1 : ℕ) else 0)
  rw [hsum, Fintype.sum_sigma]
  have hterm : ∀ i : Fin s,
      (∑ x : Fin (m i),
        if (if i = j0 then
          decide (1 ≤ ((e v).2.val + m i - x.val) % m i ∧
            ((e v).2.val + m i - x.val) % m i ≤ d i)
        else D.adj i j0) = true then 1 else 0) =
      (if i = j0 then d j0 else 0) + (if D.adj i j0 = true then m i else 0) := by
    intro i
    by_cases hij : i = j0
    · subst hij
      simp only [↓reduceIte, D.irrefl, Bool.false_eq_true, add_zero]
      rw [← Finset.card_filter]
      exact circulantBlock_inDeg (hbd j0) (e v).2
    · simp only [hij, ↓reduceIte, zero_add]
      by_cases ha : D.adj i j0 = true <;> simp [ha]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
  simp

private lemma arcCount_eq_sum_outDeg {n : ℕ} (D : OrientedDigraph n) :
    arcCount D = ∑ u : Fin n, D.outDeg u := by
  rw [arcCount_eq_sum_ite]
  exact Finset.sum_congr rfl fun u _ => by
    unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs; rw [Finset.card_filter]

private lemma sum_outDeg_eq_sum_inDeg {n : ℕ} (D : OrientedDigraph n) :
    ∑ u : Fin n, D.outDeg u = ∑ v : Fin n, D.inDeg v := by
  simp_rw [OrientedDigraph.outDeg, OrientedDigraph.inDeg, OrientedDigraph.outNbrs,
    OrientedDigraph.inNbrs, Finset.card_filter]
  exact Finset.sum_comm

lemma circulantBlowup_arcCount {s : ℕ} (D : OrientedDigraph s) (m d : Fin s → ℕ)
    (hbd : ∀ i : Fin s, 4 * d i < m i) :
    arcCount (circulantBlowup D m d hbd) =
      (∑ i : Fin s, m i * d i) +
        ∑ i : Fin s, ∑ j : Fin s, if D.adj i j = true then m i * m j else 0 := by
  let e : Fin (∑ i : Fin s, m i) ≃ Σ i : Fin s, Fin (m i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
  rw [arcCount_eq_sum_outDeg]
  calc ∑ u : Fin (∑ i : Fin s, m i), (circulantBlowup D m d hbd).outDeg u
      = ∑ u : Fin (∑ i : Fin s, m i),
          (d (e u).1 + ∑ j : Fin s, if D.adj (e u).1 j = true then m j else 0) :=
            Finset.sum_congr rfl fun u _ => circulantBlowup_outDeg D m d hbd u
    _ = ∑ p : Σ i : Fin s, Fin (m i),
          (d p.1 + ∑ j : Fin s, if D.adj p.1 j = true then m j else 0) :=
            Equiv.sum_comp e (fun p : Σ i : Fin s, Fin (m i) =>
              d p.1 + ∑ j : Fin s, if D.adj p.1 j = true then m j else 0)
    _ = ∑ i : Fin s, m i * (d i + ∑ j : Fin s, if D.adj i j = true then m j else 0) := by
            rw [Fintype.sum_sigma]
            have hconst : ∀ (k c : ℕ), ∑ _y : Fin k, c = k * c := fun k c => by
              rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
            exact Finset.sum_congr rfl fun i _ =>
              hconst (m i) (d i + ∑ j : Fin s, if D.adj i j = true then m j else 0)
    _ = (∑ i : Fin s, m i * d i) +
          ∑ i : Fin s, ∑ j : Fin s, if D.adj i j = true then m i * m j else 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]

/-- If `WeightedEulerianCH4` fails, then there is a positive rational Eulerian digraph `(D_S, a)`
    whose circulant-filled blowups for all `k ≥ 1` are unweighted Eulerian `QFree(4)` digraphs
    of order `N = 4 * k * M` with `4 * |A| / N^2 = (1 + δ) - 4 / N`. -/
private lemma weightedEulerianCH4_violation_circulant_seq (hfail : ¬WeightedEulerianCH4) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 0 < M ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ (E : OrientedDigraph (4 * k * M)),
          ¬E.hasDirectedCycleLe 4 ∧ E.IsEulerian ∧
          4 * (arcCount E : ℝ) = (1 + δ) * ((4 * k * M : ℕ) : ℝ) ^ 2 - 4 * ((4 * k * M : ℕ) : ℝ) := by
  unfold WeightedEulerianCH4 at hfail
  push Not at hfail
  obtain ⟨n, hn, D, hfree, x, hx_nn, hx_sum, heul, hgt⟩ := hfail
  have heul' : ∀ i : Fin n, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j :=
    fun i => by rw [D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs, heul i]
  let gap : ℝ := (∑ i : Fin n, (x i) ^ 2) +
    4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) - 1
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  let ε : ℝ := gap / (20 * (n : ℝ) ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
  obtain ⟨q, hq_nn, hq_sum, hq_eul, hq_close⟩ :=
    rat_eulerian_dense_in_real_eulerian D x hx_nn hx_sum heul' hε_pos
  -- Bound the perturbation of the quadratic expression.
  have hdiff_diag : |(∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, ((q i : ℝ)) ^ 2)| ≤ 2 * (n : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin n, ((x i) ^ 2 - (q i : ℝ) ^ 2)|
        ≤ ∑ i : Fin n, |(x i) ^ 2 - (q i : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (2 * ε) := Finset.sum_le_sum fun i _ => by
          have hxi1 : x i ≤ 1 := by
            rw [← hx_sum]; exact Finset.single_le_sum (fun j _ => hx_nn j) (Finset.mem_univ i)
          have hqR : ∑ j : Fin n, (q j : ℝ) = 1 := by exact_mod_cast hq_sum
          have hqi1 : (q i : ℝ) ≤ 1 := by
            rw [← hqR]; exact Finset.single_le_sum (fun j _ => Rat.cast_nonneg.mpr (hq_nn j)) (Finset.mem_univ i)
          have hqi0 : 0 ≤ (q i : ℝ) := by exact_mod_cast hq_nn i
          have hc : |x i - (q i : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close i)
          calc |(x i) ^ 2 - (q i : ℝ) ^ 2|
              = |x i - (q i : ℝ)| * |x i + (q i : ℝ)| := by rw [← abs_mul]; ring_nf
            _ ≤ ε * 2 := mul_le_mul hc (by rw [abs_of_nonneg (by linarith [hx_nn i])]; linarith)
                (abs_nonneg _) (le_of_lt hε_pos)
            _ = 2 * ε := by ring
      _ = 2 * (n : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiff_adj : |(∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) -
      (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ))| ≤ 2 * (n : ℝ) ^ 2 * ε := by
    simp_rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin n, ∑ j : Fin n, (x i * D.adjMat i j * x j - (q i : ℝ) * D.adjMat i j * (q j : ℝ))|
        ≤ ∑ i : Fin n, |∑ j : Fin n, (x i * D.adjMat i j * x j - (q i : ℝ) * D.adjMat i j * (q j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * ε) := Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
              have hxi1 : x i ≤ 1 := by
                rw [← hx_sum]; exact Finset.single_le_sum (fun r _ => hx_nn r) (Finset.mem_univ i)
              have hqR : ∑ r : Fin n, (q r : ℝ) = 1 := by exact_mod_cast hq_sum
              have hqj1 : (q j : ℝ) ≤ 1 := by
                rw [← hqR]; exact Finset.single_le_sum (fun r _ => Rat.cast_nonneg.mpr (hq_nn r)) (Finset.mem_univ j)
              have hqj0 : 0 ≤ (q j : ℝ) := by exact_mod_cast hq_nn j
              have hci : |x i - (q i : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close i)
              have hcj : |x j - (q j : ℝ)| ≤ ε := by rw [abs_sub_comm]; exact le_of_lt (hq_close j)
              have hA0 := D.adjMat_nonneg i j
              have hA1 := D.adjMat_le_one i j
              calc |x i * D.adjMat i j * x j - (q i : ℝ) * D.adjMat i j * (q j : ℝ)|
                  = |D.adjMat i j| * |(x i - (q i : ℝ)) * (q j : ℝ) + x i * (x j - (q j : ℝ))| := by
                      rw [← abs_mul]; ring_nf
                _ ≤ 1 * (|(x i - (q i : ℝ)) * (q j : ℝ)| + |x i * (x j - (q j : ℝ))|) :=
                      mul_le_mul (by rwa [abs_of_nonneg hA0]) (abs_add_le _ _) (abs_nonneg _) zero_le_one
                _ = |x i - (q i : ℝ)| * (q j : ℝ) + x i * |x j - (q j : ℝ)| := by
                      rw [one_mul, abs_mul, abs_mul, abs_of_nonneg hqj0, abs_of_nonneg (hx_nn i)]
                _ ≤ ε * 1 + 1 * ε := add_le_add
                      (mul_le_mul hci hqj1 hqj0 (le_of_lt hε_pos))
                      (mul_le_mul hxi1 hcj (abs_nonneg _) zero_le_one)
                _ = 2 * ε := by ring)
      _ = 2 * (n : ℝ) ^ 2 * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hq_viol : 1 < (∑ i : Fin n, (q i : ℝ) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h10 : 10 * (n : ℝ) ^ 2 * ε < gap := by
      have hden_pos : (0 : ℝ) < 20 * (n : ℝ) ^ 2 + 1 := by positivity
      calc 10 * (n : ℝ) ^ 2 * ε = (10 * (n : ℝ) ^ 2) * (gap / (20 * (n : ℝ) ^ 2 + 1)) := rfl
        _ < (20 * (n : ℝ) ^ 2 + 1) * (gap / (20 * (n : ℝ) ^ 2 + 1)) :=
            mul_lt_mul_of_pos_right (by nlinarith) hε_pos
        _ = gap := mul_div_cancel₀ gap (ne_of_gt hden_pos)
    have h1 := (abs_le.mp hdiff_diag).2
    have h2 := (abs_le.mp hdiff_adj).2
    nlinarith [hgap_pos, h10, h1, h2, hε_pos, hn1]
  -- Clear denominators of `q` on its positive support.
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < q i
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ i : Fin n, q i = 0 := Finset.sum_eq_zero fun i _ => by
      have hi : i ∉ S := by simp [hemp]
      have hnot : ¬0 < q i := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      exact le_antisymm (not_lt.mp hnot) (hq_nn i)
    linarith
  let s : ℕ := S.card
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let emb : Fin s → Fin n := fun i => (eS i).val
  let DS : OrientedDigraph s := inducedDigraph D emb
  have hDS_free : ¬DS.hasDirectedCycleLe 4 :=
    inducedDigraph_not_hasDirectedCycleLe D emb hfree
  have hq_out : ∀ i : Fin n, i ∉ S → q i = 0 := fun i hi =>
    le_antisymm (by simpa [S] using hi) (hq_nn i)
  have hq_pos : ∀ i : Fin s, 0 < q (emb i) := fun i => (Finset.mem_filter.mp (eS i).property).2
  let M : ℕ := ∏ i : Fin s, (q (emb i)).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (q (emb i)).den_pos
  have hden_dvd : ∀ i : Fin s, ((q (emb i)).den : ℤ) ∣ (M : ℤ) := fun i => by
    exact_mod_cast Finset.dvd_prod_of_mem (fun j : Fin s => (q (emb j)).den) (Finset.mem_univ i)
  let a : Fin s → ℕ := fun i => (q (emb i) * (M : ℚ)).num.toNat
  have ha_eq : ∀ i : Fin s, (a i : ℚ) = q (emb i) * (M : ℚ) := fun i => by
    have hdvd := hden_dvd i
    have hmul_int : q (emb i) * (M : ℚ) =
        ((q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) : ℤ) := by
      have hM_split : (M : ℤ) = ((q (emb i)).den : ℤ) * ((M : ℤ) / ((q (emb i)).den : ℤ)) :=
        (Int.mul_ediv_cancel' hdvd).symm
      have hM_q : (M : ℚ) = ((q (emb i)).den : ℚ) * (((M : ℤ) / ((q (emb i)).den : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast hM_split
      conv_lhs => rw [← Rat.num_div_den (q (emb i))]
      rw [hM_q]
      have hdn : ((q (emb i)).den : ℚ) ≠ 0 := by exact_mod_cast (q (emb i)).den_ne_zero
      field_simp [hdn]; push_cast; rfl
    have hnn_rat : 0 ≤ q (emb i) * (M : ℚ) :=
      mul_nonneg (le_of_lt (hq_pos i)) (by exact_mod_cast Nat.zero_le M)
    rw [hmul_int] at hnn_rat ⊢
    have hnn_int : 0 ≤ (q (emb i)).num * ((M : ℤ) / ((q (emb i)).den : ℤ)) := by
      exact_mod_cast hnn_rat
    simp only [a, hmul_int, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnn_int
  have ha_pos : ∀ i : Fin s, 0 < a i := fun i => by
    have hpos_q : (0 : ℚ) < (a i : ℚ) := by
      rw [ha_eq i]; exact mul_pos (hq_pos i) (by exact_mod_cast hM_pos)
    exact_mod_cast hpos_q
  have hsum_a : ∑ i : Fin s, a i = M := by
    have hQ_sum_emb : ∑ i : Fin s, q (emb i) = 1 := by
      calc ∑ i : Fin s, q (emb i)
          = ∑ u : S, q u.val := Equiv.sum_comp eS (fun u : S => q u.val)
        _ = ∑ i ∈ S, q i := Finset.sum_coe_sort S q
        _ = ∑ i : Fin n, q i := Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hq_out i hi
        _ = 1 := hq_sum
    have hQ : ((∑ i : Fin s, a i : ℕ) : ℚ) = (M : ℚ) := by
      push_cast; simp_rw [ha_eq, ← Finset.sum_mul, hQ_sum_emb, one_mul]
    exact_mod_cast hQ
  have ha_eul : ∀ i : Fin s,
      (∑ j : Fin s, if DS.adj i j = true then a j else 0) =
        ∑ j : Fin s, if DS.adj j i = true then a j else 0 := by
    intro i
    have hi := hq_eul (emb i)
    have hL : (∑ j : Fin s, if DS.adj i j = true then (a j : ℚ) else 0) =
        (∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
      calc _ = ∑ j : Fin s, (if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * (q (emb j) * (M : ℚ)) :=
              Finset.sum_congr rfl fun j _ => by
                change (if D.adj (emb i) (emb j) = true then (a j : ℚ) else 0) = _
                rw [ha_eq j]; split_ifs <;> ring
        _ = (∑ j : Fin s, (if D.adj (emb i) (emb j) = true then (1 : ℚ) else 0) * q (emb j)) * (M : ℚ) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
              congr 1
              calc _ = ∑ u : S, (if D.adj (emb i) u.val = true then (1 : ℚ) else 0) * q u.val :=
                      Equiv.sum_comp eS _
                _ = ∑ j ∈ S, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_coe_sort S (fun j => (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j)
                _ = ∑ j : Fin n, (if D.adj (emb i) j = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hR : (∑ j : Fin s, if DS.adj j i = true then (a j : ℚ) else 0) =
        (∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
      calc _ = ∑ j : Fin s, (if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * (q (emb j) * (M : ℚ)) :=
              Finset.sum_congr rfl fun j _ => by
                change (if D.adj (emb j) (emb i) = true then (a j : ℚ) else 0) = _
                rw [ha_eq j]; split_ifs <;> ring
        _ = (∑ j : Fin s, (if D.adj (emb j) (emb i) = true then (1 : ℚ) else 0) * q (emb j)) * (M : ℚ) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j) * (M : ℚ) := by
              congr 1
              calc _ = ∑ u : S, (if D.adj u.val (emb i) = true then (1 : ℚ) else 0) * q u.val :=
                      Equiv.sum_comp eS _
                _ = ∑ j ∈ S, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_coe_sort S (fun j => (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j)
                _ = ∑ j : Fin n, (if D.adj j (emb i) = true then (1 : ℚ) else 0) * q j :=
                      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
    have hQ : ((∑ j : Fin s, if DS.adj i j = true then a j else 0 : ℕ) : ℚ) =
        ((∑ j : Fin s, if DS.adj j i = true then a j else 0 : ℕ) : ℚ) := by
      push_cast; rw [hL, hR, hi]
    exact_mod_cast hQ
  let δ : ℝ := (∑ i : Fin n, (q i : ℝ) ^ 2) +
    4 * (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ)) - 1
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hsum_a_eq : (∑ i : Fin s, (a i : ℝ) ^ 2) +
      4 * (∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
      (1 + δ) * (M : ℝ) ^ 2 := by
    have haR : ∀ i : Fin s, (a i : ℝ) = (q (emb i) : ℝ) * (M : ℝ) := fun i => by
      exact_mod_cast ha_eq i
    have hdiag : ∑ i : Fin s, (a i : ℝ) ^ 2 = (M : ℝ) ^ 2 * ∑ i : Fin n, (q i : ℝ) ^ 2 := by
      simp_rw [haR, mul_pow, ← Finset.sum_mul]
      rw [mul_comm]; congr 1
      calc ∑ i : Fin s, (q (emb i) : ℝ) ^ 2
          = ∑ u : S, (q u.val : ℝ) ^ 2 := Equiv.sum_comp eS (fun u : S => (q u.val : ℝ) ^ 2)
        _ = ∑ i ∈ S, (q i : ℝ) ^ 2 := Finset.sum_coe_sort S (fun i => (q i : ℝ) ^ 2)
        _ = ∑ i : Fin n, (q i : ℝ) ^ 2 :=
              Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hq_out i hi]
    have hcross : (∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
        (M : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := by
      have hterm : ∀ i j : Fin s,
          (if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
          (M : ℝ) ^ 2 * ((q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)) := fun i j => by
        rw [haR i, haR j]
        change (if D.adj (emb i) (emb j) = true then _ else _) = _
        simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      calc ∑ i : Fin s, ∑ j : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) (emb j) * (q (emb j) : ℝ)
          = ∑ i : Fin s, ∑ j : Fin n, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
              Finset.sum_congr rfl fun i _ => by
                calc _ = ∑ u : S, (q (emb i) : ℝ) * D.adjMat (emb i) u.val * (q u.val : ℝ) :=
                        Equiv.sum_comp eS _
                  _ = ∑ j ∈ S, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
                        Finset.sum_coe_sort S (fun j => (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ))
                  _ = ∑ j : Fin n, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
                        Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hq_out j hj]
        _ = ∑ j : Fin n, ∑ i : Fin s, (q (emb i) : ℝ) * D.adjMat (emb i) j * (q j : ℝ) :=
              Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
              Finset.sum_congr rfl fun j _ => by
                calc _ = ∑ u : S, (q u.val : ℝ) * D.adjMat u.val j * (q j : ℝ) :=
                        Equiv.sum_comp eS _
                  _ = ∑ i ∈ S, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
                        Finset.sum_coe_sort S (fun i => (q i : ℝ) * D.adjMat i j * (q j : ℝ))
                  _ = ∑ i : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) :=
                        Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hq_out i hi]
        _ = ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * D.adjMat i j * (q j : ℝ) := Finset.sum_comm
    rw [hdiag, hcross]; dsimp [δ]; ring
  refine ⟨δ, M, hδ_pos, hM_pos, fun k hk => ?_⟩
  let m : Fin s → ℕ := fun i => 4 * k * a i
  let d : Fin s → ℕ := fun i => k * a i - 1
  have hbd : ∀ i : Fin s, 4 * d i < m i := fun i => by
    have hka : 1 ≤ k * a i := Nat.mul_pos hk (ha_pos i)
    dsimp [m, d]
    calc 4 * (k * a i - 1) < 4 * (k * a i) := by omega
      _ = 4 * k * a i := (mul_assoc 4 k (a i)).symm
  have hord : ∑ i : Fin s, m i = 4 * k * M := by
    simp only [m, ← Finset.mul_sum, hsum_a]
  let B0 := circulantBlowup DS m d hbd
  let eOrd : Fin (4 * k * M) ≃ Fin (∑ i : Fin s, m i) := finCongr hord.symm
  let E : OrientedDigraph (4 * k * M) :=
    { adj := fun u v => B0.adj (eOrd u) (eOrd v)
      irrefl := fun u => B0.irrefl (eOrd u)
      antisymm := fun u v h => B0.antisymm (eOrd u) (eOrd v) h }
  have hE_free : ¬E.hasDirectedCycleLe 4 := by
    rintro ⟨t, ht1, ht4, u, hu⟩
    have hmap : ∀ (r : ℕ) (p q : Fin (4 * k * M)), E.hasWalk r p q → B0.hasWalk r (eOrd p) (eOrd q) := by
      intro r; induction r with
      | zero => intro p q h; change p = q at h; subst h; rfl
      | succ r ih => intro p q ⟨w, hpw, hwq⟩; exact ⟨eOrd w, hpw, ih w q hwq⟩
    exact circulantBlowup_not_hasDirectedCycleLe_four DS m d hbd hDS_free
      ⟨t, ht1, ht4, eOrd u, hmap t u u hu⟩
  have hE_eul : E.IsEulerian := by
    intro u
    have hout : E.outDeg u = B0.outDeg (eOrd u) := by
      unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
      simp_rw [Finset.card_filter]
      exact Equiv.sum_comp eOrd (fun v => if B0.adj (eOrd u) v = true then 1 else 0)
    have hin : E.inDeg u = B0.inDeg (eOrd u) := by
      unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
      simp_rw [Finset.card_filter]
      exact Equiv.sum_comp eOrd (fun v => if B0.adj v (eOrd u) = true then 1 else 0)
    change E.outDeg u = E.inDeg u
    rw [hout, hin, circulantBlowup_outDeg DS m d hbd, circulantBlowup_inDeg DS m d hbd]
    congr 1
    have hbal : ∀ i0 : Fin s,
        (∑ j : Fin s, if DS.adj i0 j = true then m j else 0) =
          ∑ j : Fin s, if DS.adj j i0 = true then m j else 0 := fun i0 => by
      have hL : (∑ j : Fin s, if DS.adj i0 j = true then m j else 0) =
          4 * k * ∑ j : Fin s, if DS.adj i0 j = true then a j else 0 := by
        simp only [m, Finset.mul_sum, mul_ite, mul_zero]
      have hR : (∑ j : Fin s, if DS.adj j i0 = true then m j else 0) =
          4 * k * ∑ j : Fin s, if DS.adj j i0 = true then a j else 0 := by
        simp only [m, Finset.mul_sum, mul_ite, mul_zero]
      rw [hL, hR, ha_eul i0]
    exact hbal _
  have hE_arc : arcCount E = arcCount B0 := by
    rw [arcCount_eq_sum_ite, arcCount_eq_sum_ite]
    calc ∑ u, ∑ v, (if E.adj u v = true then 1 else 0)
        = ∑ u, ∑ v, (if B0.adj (eOrd u) v = true then 1 else 0) :=
            Finset.sum_congr rfl fun u _ =>
              Equiv.sum_comp eOrd (fun v => if B0.adj (eOrd u) v = true then 1 else 0)
      _ = ∑ u, ∑ v, (if B0.adj u v = true then 1 else 0) :=
            Equiv.sum_comp eOrd (fun u => ∑ v, if B0.adj u v = true then 1 else 0)
  refine ⟨E, hE_free, hE_eul, ?_⟩
  rw [hE_arc, circulantBlowup_arcCount DS m d hbd]
  push_cast
  have h1 : ∑ i : Fin s, (m i : ℝ) * (d i : ℝ) =
      (4 * (k : ℝ)) ^ 2 / 4 * (∑ i : Fin s, (a i : ℝ) ^ 2) - ((4 * k * M : ℕ) : ℝ) := by
    have hterm : ∀ i : Fin s, (m i : ℝ) * (d i : ℝ) =
        4 * (k : ℝ) ^ 2 * (a i : ℝ) ^ 2 - 4 * (k : ℝ) * (a i : ℝ) := fun i => by
      have hka : 1 ≤ k * a i := Nat.mul_pos hk (ha_pos i)
      have hdR : (d i : ℝ) = (k : ℝ) * (a i : ℝ) - 1 := by
        dsimp [d]; rw [Nat.cast_sub hka, Nat.cast_mul, Nat.cast_one]
      have hmR : (m i : ℝ) = 4 * (k : ℝ) * (a i : ℝ) := by dsimp [m]; push_cast; ring
      rw [hmR, hdR]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsumR : ∑ i : Fin s, (a i : ℝ) = (M : ℝ) := by exact_mod_cast hsum_a
    rw [hsumR]; push_cast; ring
  have h2 : (∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (m i : ℝ) * (m j : ℝ) else 0) =
      (4 * (k : ℝ)) ^ 2 *
        ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [m]; push_cast; split_ifs <;> ring
  rw [h1, h2]
  have hscale : 4 * ((4 * (k : ℝ)) ^ 2 / 4 * (∑ i : Fin s, (a i : ℝ) ^ 2) - ((4 * k * M : ℕ) : ℝ) +
      (4 * (k : ℝ)) ^ 2 *
        ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) =
      (4 * (k : ℝ)) ^ 2 * ((∑ i : Fin s, (a i : ℝ) ^ 2) +
        4 * ∑ i : Fin s, ∑ j : Fin s, if DS.adj i j = true then (a i : ℝ) * (a j : ℝ) else 0) -
      4 * ((4 * k * M : ℕ) : ℝ) := by ring
  rw [hscale, hsum_a_eq]; push_cast; ring

/-- **Circulant-Blowup Diagonal Recovery (`Astra B §1.1`):**
    The unweighted Eulerian `QFree(4)` edge bound `4 |A| ≤ n(n - 1)` is EXACTLY equivalent
    to full real `WeightedEulerianCH4`! -/
theorem unweighted_eulerian_qfree4_four_arcs_le_iff_weightedEulerianCH4 :
    (∀ (m : ℕ) (E : OrientedDigraph m), ¬E.hasDirectedCycleLe 4 → E.IsEulerian →
      4 * arcCount E ≤ m * (m - 1)) ↔
    WeightedEulerianCH4 := by
  constructor
  · intro hU
    by_contra hfail
    obtain ⟨δ, M, hδ_pos, hM_pos, hseq⟩ := weightedEulerianCH4_violation_circulant_seq hfail
    obtain ⟨k, hk⟩ := exists_nat_gt (1 + 3 / (4 * δ * (M : ℝ)))
    have hk1 : 1 ≤ k := by
      have hpos : (0 : ℝ) < 3 / (4 * δ * (M : ℝ)) := by positivity
      have hkR : (1 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast le_of_lt hkR
    obtain ⟨E, hEfree, hEeul, hEeq⟩ := hseq k hk1
    have hbd := hU (4 * k * M) E hEfree hEeul
    have hN_pos : 1 ≤ 4 * k * M := Nat.mul_pos (Nat.mul_pos (by omega) hk1) hM_pos
    have hbdR : 4 * (arcCount E : ℝ) ≤ ((4 * k * M : ℕ) : ℝ) * (((4 * k * M : ℕ) : ℝ) - 1) := by
      have := (Nat.cast_le (α := ℝ)).mpr hbd
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN_pos, Nat.cast_one] at this
      simpa using this
    have hNR_pos : (0 : ℝ) < ((4 * k * M : ℕ) : ℝ) := by exact_mod_cast hN_pos
    have h3 : 3 < δ * ((4 * k * M : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < 4 * δ * (M : ℝ) := by positivity
      have hgt : 3 / (4 * δ * (M : ℝ)) < (k : ℝ) := by linarith
      have hmul : 3 < (k : ℝ) * (4 * δ * (M : ℝ)) := (div_lt_iff₀ hden_pos).mp hgt
      push_cast; linarith
    nlinarith [hEeq, hbdR, h3, hNR_pos]
  · intro hW m E hfree heul
    cases m with
    | zero => simp [arcCount_eq_sum_ite]
    | succ m' =>
        let N := m' + 1
        have hN_pos : 0 < N := Nat.succ_pos m'
        have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        let x : Fin N → ℝ := fun _ => (1 : ℝ) / (N : ℝ)
        have hW' := hW N hN_pos E hfree x (fun _ => by positivity)
          (by simp [x, ne_of_gt hNR])
          (fun i => by
            simp only [x, Finset.sum_const, nsmul_eq_mul]
            rw [show (E.outNbrs i).card = (E.inNbrs i).card from heul i])
        have hdiag : ∑ _i : Fin N, ((1 : ℝ) / (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hNR]
        have hquad : ∑ i : Fin N, ∑ j : Fin N, x i * E.adjMat i j * x j =
            (arcCount E : ℝ) / (N : ℝ) ^ 2 := by
          rw [arcCount_eq_sum_ite]; push_cast
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [x, OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
        rw [hdiag, hquad] at hW'
        have hmul := mul_le_mul_of_nonneg_right hW' (sq_nonneg (N : ℝ))
        have hne : (N : ℝ) ≠ 0 := ne_of_gt hNR
        have hlhs : (1 / (N : ℝ) + 4 * ((arcCount E : ℝ) / (N : ℝ) ^ 2)) * (N : ℝ) ^ 2 =
            (N : ℝ) + 4 * (arcCount E : ℝ) := by field_simp [hne]
        rw [hlhs, one_mul] at hmul
        have hnat : 4 * arcCount E + N ≤ N * N := by
          have : ((4 * arcCount E + N : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hsub : N * (N - 1) + N = N * N := by
          have : N - 1 = m' := Nat.succ_sub_one m'
          rw [this]; dsimp [N]; ring
        change 4 * arcCount E ≤ N * (N - 1)
        omega

/-- Asymptotic strengthening of `Astra B §1.1`: `4 |A| ≤ (1 + o(1)) m^2` on Eulerian `QFree(4)`
    digraphs already suffices for exact `WeightedEulerianCH4`! -/
theorem asymptotic_eulerian_qfree4_implies_weightedEulerianCH4
    (hasymp : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (m : ℕ), N₀ ≤ m →
      ∀ (E : OrientedDigraph m), ¬E.hasDirectedCycleLe 4 → E.IsEulerian →
        4 * (arcCount E : ℝ) ≤ (1 + ε) * (m : ℝ) ^ 2) :
    WeightedEulerianCH4 := by
  by_contra hfail
  obtain ⟨δ, M, hδ_pos, hM_pos, hseq⟩ := weightedEulerianCH4_violation_circulant_seq hfail
  obtain ⟨N₀, hN₀⟩ := hasymp (δ / 2) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max 1 (N₀ : ℝ)) (2 / (δ * (M : ℝ))))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    exact_mod_cast le_of_lt this
  have hN_ge : N₀ ≤ 4 * k * M := by
    have : (N₀ : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hkN : N₀ ≤ k := by exact_mod_cast le_of_lt this
    calc N₀ ≤ k := hkN
      _ ≤ 4 * k * M := by nlinarith
  obtain ⟨E, hEfree, hEeul, hEeq⟩ := hseq k hk1
  have hbd := hN₀ (4 * k * M) hN_ge E hEfree hEeul
  have hNR_pos : (0 : ℝ) < ((4 * k * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 4) hk1) hM_pos)
  have h4 : 4 < (δ / 2) * ((4 * k * M : ℕ) : ℝ) := by
    have hgt : 2 / (δ * (M : ℝ)) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hden : (0 : ℝ) < δ * (M : ℝ) := by positivity
    have hmul : 2 < (k : ℝ) * (δ * (M : ℝ)) := (div_lt_iff₀ hden).mp hgt
    push_cast; linarith
  nlinarith [hEeq, hbd, h4, hNR_pos]

/-! ### Part 2 — Tournament Directed-Triangle-Marking Equivalence (`Astra B §2, Theorem 2`) -/

/-- `A` is a triangle-free marking of a tournament `T`: `A ⊆ T` and at most one arc of every
    directed 3-cycle of `T` belongs to `A`. -/
def IsTriangleFreeMarking {n : ℕ} (T A : OrientedDigraph n) : Prop :=
  IsTournament T ∧
  (∀ u v : Fin n, A.adj u v = true → T.adj u v = true) ∧
  (∀ u v w : Fin n, T.adj u v = true → T.adj v w = true → T.adj w u = true →
    ¬(A.adj u v = true ∧ A.adj v w = true))

/-- **Equivalence with 2-ball containment (`Astra B §2`):** for a tournament `T` and `A ⊆ T`,
    `IsTriangleFreeMarking T A ↔ ∀ u v, A.cumBall 2 u v = true → T.adj u v = true`. -/
theorem triangleFreeMarking_iff_twoBall_subset {n : ℕ} (T A : OrientedDigraph n)
    (hT : IsTournament T) (hsub : ∀ u v : Fin n, A.adj u v = true → T.adj u v = true) :
    IsTriangleFreeMarking T A ↔ ∀ u v : Fin n, A.cumBall 2 u v = true → T.adj u v = true := by
  constructor
  · rintro ⟨_, _, hno⟩ u v hcb
    rcases (A.cumBall_two_eq_true_iff u v).mp hcb with ha | ⟨w, huw, z, hwz, hzv⟩
    · exact hsub u v ha
    · change z = v at hzv; subst z
      have hne : u ≠ v := by
        rintro rfl
        have := A.antisymm u w huw; rw [hwz] at this; cases this
      rcases hT u v hne with huv | hvu
      · exact huv
      · exact False.elim (hno u w v (hsub u w huw) (hsub w v hwz) hvu ⟨huw, hwz⟩)
  · intro h2
    refine ⟨hT, hsub, fun u v w huv hvw hwu ⟨hauv, havw⟩ => ?_⟩
    have hcb : A.cumBall 2 u w = true :=
      (A.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, hauv, w, havw, rfl⟩)
    have hTuw := h2 u w hcb
    rw [T.antisymm u w hTuw] at hwu; cases hwu

/-- Any triangle-free marking `A` of a tournament `T` is automatically `QFree(4)`. -/
theorem triangleFreeMarking_not_hasDirectedCycleLe_four {n : ℕ} {T A : OrientedDigraph n}
    (hM : IsTriangleFreeMarking T A) : ¬A.hasDirectedCycleLe 4 := by
  have h2 := (triangleFreeMarking_iff_twoBall_subset T A hM.1 hM.2.1).mp hM
  rintro ⟨t, ht1, ht4, u, hu⟩
  interval_cases t
  · exact A.not_hasDirectedCycleLe_two ⟨1, by omega, by omega, u, hu⟩
  · exact A.not_hasDirectedCycleLe_two ⟨2, by omega, by omega, u, hu⟩
  · rcases hu with ⟨v, huv, w, hvw, z, hwz, hzu⟩
    change z = u at hzu; subst z
    have hTuw := h2 u w ((A.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, huv, w, hvw, rfl⟩))
    have hTwu := hM.2.1 w u hwz
    rw [T.antisymm u w hTuw] at hTwu; cases hTwu
  · rcases hu with ⟨v, huv, w, hvw, z, hwz, y, hzy, hyu⟩
    change y = u at hyu; subst y
    have hTuw := h2 u w ((A.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, huv, w, hvw, rfl⟩))
    have hTwu := h2 w u ((A.cumBall_two_eq_true_iff w u).mpr (Or.inr ⟨z, hwz, u, hzy, rfl⟩))
    rw [T.antisymm u w hTuw] at hTwu; cases hTwu

/-- Every `QFree(4)` oriented digraph `D` admits a host tournament `T` such that
    `IsTriangleFreeMarking T D`. -/
theorem qfree4_exists_host_tournament {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    ∃ T : OrientedDigraph n, IsTriangleFreeMarking T D := by
  have hcb_asym : ∀ u v : Fin n, D.cumBall 2 u v = true → D.cumBall 2 v u = false := fun u v h1 =>
    Bool.eq_false_iff.mpr fun h2 => by
      obtain ⟨m1, hm11, hm12, hw1⟩ := (D.cumBall_eq_true_iff 2 u v).mp h1
      obtain ⟨m2, hm21, hm22, hw2⟩ := (D.cumBall_eq_true_iff 2 v u).mp h2
      exact hfree ⟨m1 + m2, by omega, by omega, u, D.hasWalk_trans hw1 hw2⟩
  let T : OrientedDigraph n :=
    { adj := fun u v =>
        if D.cumBall 2 u v = true then true
        else if D.cumBall 2 v u = true then false
        else decide (u.val < v.val)
      irrefl := fun u => by
        have h0 : D.cumBall 2 u u = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨m, hm1, hm2, hw⟩ := (D.cumBall_eq_true_iff 2 u u).mp h
          exact D.not_hasDirectedCycleLe_two ⟨m, hm1, hm2, u, hw⟩
        simp [h0]
      antisymm := fun u v huv => by
        by_cases h1 : D.cumBall 2 u v = true
        · simp [h1, hcb_asym u v h1]
        · by_cases h2 : D.cumBall 2 v u = true
          · simp [h1, h2] at huv
          · have hlt : u.val < v.val := by
              have h := huv
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
              exact h
            have hnot : ¬v.val < u.val := Nat.not_lt.mpr (le_of_lt hlt)
            simp [h1, h2, hnot] }
  have hT : IsTournament T := fun u v hne => by
    by_cases h1 : D.cumBall 2 u v = true
    · exact Or.inl (by simp [T, h1])
    · by_cases h2 : D.cumBall 2 v u = true
      · exact Or.inr (by simp [T, h2])
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact Or.inl (by simp [T, h1, h2, hlt])
        · exact Or.inr (by simp [T, h1, h2, hgt])
  have h2 : ∀ u v : Fin n, D.cumBall 2 u v = true → T.adj u v = true := fun u v h => by
    simp [T, h]
  have hsub : ∀ u v : Fin n, D.adj u v = true → T.adj u v = true := fun u v h =>
    h2 u v ((D.cumBall_two_eq_true_iff u v).mpr (Or.inl h))
  exact ⟨T, (triangleFreeMarking_iff_twoBall_subset T D hT hsub).mpr h2⟩

/-- **Cyclic-Shift Balancing Lift (`Astra B §2`):**
    Given any `QFree(4)` oriented digraph `A` on `n` vertices, puts `M = 1 + ∑ (d⁺ - d⁻)_+`
    and `h = 4 * M + 1`, lifts `A` to `h` layers with shifts `1..M` removing one matched
    imbalance arc `(i_s, j_s)` per shift `1 ≤ s < M`. The lift is Eulerian, `QFree(4)`, and
    satisfies the exact `ℤ` identity
    `4 * arcCount E - (h * n) * (h * n - 1) = h * (4 * ∑ min(d⁺, d⁻) - n * (n - 1))`. -/
theorem cyclicShiftBalanceLift {n : ℕ} (A : OrientedDigraph n)
    (hfree : ¬A.hasDirectedCycleLe 4) :
    let M : ℕ := 1 + ∑ i : Fin n, (A.outDeg i - A.inDeg i)
    let h : ℕ := 4 * M + 1
    ∃ E : OrientedDigraph (h * n),
      ¬E.hasDirectedCycleLe 4 ∧ E.IsEulerian ∧
      (4 * (arcCount E : ℤ) - ((h * n : ℕ) : ℤ) * (((h * n : ℕ) : ℤ) - 1)) =
        (h : ℤ) * (4 * (∑ i : Fin n, (min (A.outDeg i) (A.inDeg i) : ℤ)) -
          (n : ℤ) * ((n : ℤ) - 1)) := by
  intro M h
  let posDef : Fin n → ℕ := fun i => A.outDeg i - A.inDeg i
  let negDef : Fin n → ℕ := fun i => A.inDeg i - A.outDeg i
  let S : ℕ := ∑ i : Fin n, posDef i
  have hS_eq_neg : S = ∑ i : Fin n, negDef i := by
    have hsum := sum_outDeg_eq_sum_inDeg A
    have hZ : ((∑ i : Fin n, posDef i : ℕ) : ℤ) - ((∑ i : Fin n, negDef i : ℕ) : ℤ) =
        ((∑ i : Fin n, A.outDeg i : ℕ) : ℤ) - ((∑ i : Fin n, A.inDeg i : ℕ) : ℤ) := by
      push_cast; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp [posDef, negDef]; omega
    rw [hsum, sub_self] at hZ
    exact_mod_cast (sub_eq_zero.mp hZ)
  have hM_eq : M = S + 1 := by dsimp [M, S, posDef]; omega
  have hh_eq : h = 4 * M + 1 := rfl
  have hh_pos : 0 < h := by omega
  let ePos : Fin S ≃ Σ i : Fin n, Fin (posDef i) :=
    (Fintype.equivFinOfCardEq (by simp [S, Fintype.card_sigma, Fintype.card_fin])).symm
  let eNeg : Fin S ≃ Σ i : Fin n, Fin (negDef i) :=
    (Fintype.equivFinOfCardEq (by rw [hS_eq_neg]; simp [Fintype.card_sigma, Fintype.card_fin])).symm
  let src : Fin S → Fin n := fun k => (ePos k).1
  let dst : Fin S → Fin n := fun k => (eNeg k).1
  let eV : Fin (h * n) ≃ Fin h × Fin n := finProdFinEquiv.symm
  let liftAdj : Fin h × Fin n → Fin h × Fin n → Bool := fun p q =>
    let Δ := modStep h p.1 q.1
    if Δ = 0 then A.adj p.2 q.2
    else if hk : 1 ≤ Δ ∧ Δ ≤ S then
      decide (¬(p.2 = src ⟨Δ - 1, by omega⟩ ∧ q.2 = dst ⟨Δ - 1, by omega⟩))
    else if Δ = M then true
    else false
  let E : OrientedDigraph (h * n) :=
    { adj := fun u v => liftAdj (eV u) (eV v)
      irrefl := fun u => by simp [liftAdj, modStep_self, A.irrefl]
      antisymm := fun u v huv => by
        dsimp only [liftAdj] at huv ⊢
        by_cases h0 : modStep h (eV u).1 (eV v).1 = 0
        · have heq : (eV u).1 = (eV v).1 := by
            have := (modStep_eq_add_mod (eV u).1 (eV v).1 0 hh_pos).mp h0
            rw [add_zero, Nat.mod_eq_of_lt (eV u).1.isLt] at this
            exact Fin.ext this.symm
          have hrev0 : modStep h (eV v).1 (eV u).1 = 0 := by rw [heq, modStep_self]
          simp only [h0, ↓reduceIte] at huv
          simp only [hrev0, ↓reduceIte]; exact A.antisymm _ _ huv
        · have hne : (eV u).1 ≠ (eV v).1 := fun heq => h0 (by rw [heq, modStep_self])
          have hsum := modStep_add_symm hne
          have hleM : modStep h (eV u).1 (eV v).1 ≤ M := by
            by_cases h1 : 1 ≤ modStep h (eV u).1 (eV v).1 ∧ modStep h (eV u).1 (eV v).1 ≤ S
            · omega
            · by_cases h2 : modStep h (eV u).1 (eV v).1 = M
              · omega
              · simp [h0, h1, h2] at huv
          have hrev_gt : M < modStep h (eV v).1 (eV u).1 := by omega
          have hr0 : modStep h (eV v).1 (eV u).1 ≠ 0 := by omega
          have hr1 : ¬(1 ≤ modStep h (eV v).1 (eV u).1 ∧ modStep h (eV v).1 (eV u).1 ≤ S) := by omega
          have hr2 : modStep h (eV v).1 (eV u).1 ≠ M := by omega
          simp [hr0, hr1, hr2] }
  have hwalk_dich : ∀ (t : ℕ) (u v : Fin (h * n)), E.hasWalk t u v →
      ((eV u).1 = (eV v).1 ∧ A.hasWalk t (eV u).2 (eV v).2) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ t * M ∧ (eV v).1.val = ((eV u).1.val + r) % h) := by
    intro t; induction t with
    | zero =>
        intro u v h; change u = v at h; subst h
        exact Or.inl ⟨rfl, rfl⟩
    | succ t ih =>
        intro u v ⟨w, huw, hwv⟩
        change liftAdj (eV u) (eV w) = true at huw
        dsimp only [liftAdj] at huw
        by_cases h0 : modStep h (eV u).1 (eV w).1 = 0
        · have heq : (eV u).1 = (eV w).1 := by
            have := (modStep_eq_add_mod (eV u).1 (eV w).1 0 hh_pos).mp h0
            rw [add_zero, Nat.mod_eq_of_lt (eV u).1.isLt] at this
            exact Fin.ext this.symm
          simp only [h0, ↓reduceIte] at huw
          rcases ih w v hwv with ⟨hwv_eq, hAw⟩ | ⟨r, hr1, hr2, hmod⟩
          · exact Or.inl ⟨heq.trans hwv_eq, ⟨(eV w).2, huw, hAw⟩⟩
          · exact Or.inr ⟨r, hr1, by nlinarith, by rwa [heq]⟩
        · have hleM : modStep h (eV u).1 (eV w).1 ≤ M := by
            by_cases h1 : 1 ≤ modStep h (eV u).1 (eV w).1 ∧ modStep h (eV u).1 (eV w).1 ≤ S
            · omega
            · by_cases h2 : modStep h (eV u).1 (eV w).1 = M
              · omega
              · simp [h0, h1, h2] at huw
          set s1 := modStep h (eV u).1 (eV w).1
          have hw_mod : (eV w).1.val = ((eV u).1.val + s1) % h :=
            (modStep_eq_add_mod (eV u).1 (eV w).1 s1 (by omega)).mp rfl
          rcases ih w v hwv with ⟨hwv_eq, _⟩ | ⟨r, hr1, hr2, hmod⟩
          · exact Or.inr ⟨s1, by omega, by nlinarith, by rw [← hwv_eq, hw_mod]⟩
          · refine Or.inr ⟨s1 + r, by omega, by nlinarith, ?_⟩
            rw [hmod, hw_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hE_free : ¬E.hasDirectedCycleLe 4 := by
    rintro ⟨t, ht1, ht4, u, hu⟩
    rcases hwalk_dich t u u hu with ⟨_, hAw⟩ | ⟨r, hr1, hr2, hmod⟩
    · exact hfree ⟨t, ht1, ht4, (eV u).2, hAw⟩
    · have hrh : r < h := by nlinarith
      have h0 : modStep h (eV u).1 (eV u).1 = r :=
        (modStep_eq_add_mod (eV u).1 (eV u).1 r hrh).mpr hmod
      rw [modStep_self] at h0; omega
  have hpos_count : ∀ i : Fin n,
      (Finset.univ.filter fun k : Fin S => src k = i).card = posDef i := fun i => by
    rw [← Finset.card_fin (posDef i)]
    refine Finset.card_bij (fun k hk => ⟨(ePos k).2.val, by
      have hki : (ePos k).1 = i := (Finset.mem_filter.mp hk).2
      rw [← hki]; exact (ePos k).2.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro k1 hk1 k2 hk2 heq
      have h1 : (ePos k1).1 = i := (Finset.mem_filter.mp hk1).2
      have h2 : (ePos k2).1 = i := (Finset.mem_filter.mp hk2).2
      have hv : (ePos k1).2.val = (ePos k2).2.val := congrArg Fin.val heq
      apply ePos.injective
      rcases p1 : ePos k1 with ⟨a1, b1⟩
      rcases p2 : ePos k2 with ⟨a2, b2⟩
      rw [p1] at h1 hv; rw [p2] at h2 hv; dsimp at h1 h2 hv
      subst h1; subst h2
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
    · intro b _
      refine ⟨ePos.symm ⟨i, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (ePos (ePos.symm ⟨i, b⟩)).1 = i; rw [ePos.apply_symm_apply]⟩, Fin.ext (by
          change (ePos (ePos.symm ⟨i, b⟩)).2.val = b.val
          rw [ePos.apply_symm_apply])⟩
  have hneg_count : ∀ i : Fin n,
      (Finset.univ.filter fun k : Fin S => dst k = i).card = negDef i := fun i => by
    rw [← Finset.card_fin (negDef i)]
    refine Finset.card_bij (fun k hk => ⟨(eNeg k).2.val, by
      have hki : (eNeg k).1 = i := (Finset.mem_filter.mp hk).2
      rw [← hki]; exact (eNeg k).2.isLt⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro k1 hk1 k2 hk2 heq
      have h1 : (eNeg k1).1 = i := (Finset.mem_filter.mp hk1).2
      have h2 : (eNeg k2).1 = i := (Finset.mem_filter.mp hk2).2
      have hv : (eNeg k1).2.val = (eNeg k2).2.val := congrArg Fin.val heq
      apply eNeg.injective
      rcases p1 : eNeg k1 with ⟨a1, b1⟩
      rcases p2 : eNeg k2 with ⟨a2, b2⟩
      rw [p1] at h1 hv; rw [p2] at h2 hv; dsimp at h1 h2 hv
      subst h1; subst h2
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
    · intro b _
      refine ⟨eNeg.symm ⟨i, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (eNeg (eNeg.symm ⟨i, b⟩)).1 = i; rw [eNeg.apply_symm_apply]⟩, Fin.ext (by
          change (eNeg (eNeg.symm ⟨i, b⟩)).2.val = b.val
          rw [eNeg.apply_symm_apply])⟩
  have hsum_ne_card : ∀ a0 : Fin n, (∑ j : Fin n, if ¬j = a0 then 1 else 0) = n - 1 := fun a0 => by
    have hcard : (∑ j : Fin n, if ¬j = a0 then 1 else 0) = (Finset.univ.erase a0).card := by
      rw [← Finset.card_filter]; congr 1; ext j; simp
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_fin]
  have hE_outDeg : ∀ u : Fin (h * n),
      E.outDeg u = M * n + min (A.outDeg (eV u).2) (A.inDeg (eV u).2) := fun u => by
    set l1 := (eV u).1
    set i := (eV u).2
    have hsum : E.outDeg u = ∑ l2 : Fin h, ∑ j : Fin n,
        if liftAdj (l1, i) (l2, j) = true then 1 else 0 := by
      unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
      rw [Finset.card_filter]
      calc ∑ v : Fin (h * n), (if liftAdj (eV u) (eV v) = true then 1 else 0)
          = ∑ p : Fin h × Fin n, if liftAdj (l1, i) p = true then 1 else 0 :=
              Equiv.sum_comp eV (fun p : Fin h × Fin n => if liftAdj (l1, i) p = true then 1 else 0)
        _ = ∑ l2 : Fin h, ∑ j : Fin n, if liftAdj (l1, i) (l2, j) = true then 1 else 0 :=
              Fintype.sum_prod_type _
    rw [hsum]
    have hlayer : ∀ l2 : Fin h,
        (∑ j : Fin n, if liftAdj (l1, i) (l2, j) = true then 1 else 0) =
        let Δ := modStep h l1 l2
        if Δ = 0 then A.outDeg i
        else if hk : 1 ≤ Δ ∧ Δ ≤ S then
          if i = src ⟨Δ - 1, by omega⟩ then n - 1 else n
        else if Δ = M then n
        else 0 := fun l2 => by
      dsimp only [liftAdj]
      have hΔ_gen : ∀ Δ : ℕ,
          (∑ j : Fin n,
            if (if Δ = 0 then A.adj i j
                else if hk : 1 ≤ Δ ∧ Δ ≤ S then
                  decide (¬(i = src ⟨Δ - 1, by omega⟩ ∧ j = dst ⟨Δ - 1, by omega⟩))
                else if Δ = M then true
                else false) = true then 1 else 0) =
          (if Δ = 0 then A.outDeg i
           else if hk : 1 ≤ Δ ∧ Δ ≤ S then
             if i = src ⟨Δ - 1, by omega⟩ then n - 1 else n
           else if Δ = M then n
           else 0) := fun Δ => by
        by_cases h0 : Δ = 0
        · simp only [h0, ↓reduceIte]; unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
          rw [Finset.card_filter]
        · by_cases h1 : 1 ≤ Δ ∧ Δ ≤ S
          · simp_rw [ite_eq_right h0, dite_eq_left h1]
            by_cases his : i = src ⟨Δ - 1, by omega⟩
            · simp_rw [ite_eq_left his]
              calc (∑ j : Fin n, if decide (¬(i = src ⟨Δ - 1, by omega⟩ ∧ j = dst ⟨Δ - 1, by omega⟩)) = true then 1 else 0)
                  = ∑ j : Fin n, if ¬j = dst ⟨Δ - 1, by omega⟩ then 1 else 0 :=
                      Finset.sum_congr rfl fun j _ => by simp [his]
                _ = n - 1 := hsum_ne_card (dst ⟨Δ - 1, by omega⟩)
            · simp_rw [ite_eq_right his]
              calc (∑ j : Fin n, if decide (¬(i = src ⟨Δ - 1, by omega⟩ ∧ j = dst ⟨Δ - 1, by omega⟩)) = true then 1 else 0)
                  = ∑ _j : Fin n, (1 : ℕ) :=
                      Finset.sum_congr rfl fun j _ => by simp [his]
                _ = n := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
          · by_cases h2 : Δ = M
            · simp_rw [ite_eq_right h0, dite_eq_right h1, ite_eq_left h2]
              rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ite_true, mul_one]
            · simp_rw [ite_eq_right h0, dite_eq_right h1, ite_eq_right h2]
              simp
      exact hΔ_gen (modStep h l1 l2)
    rw [Finset.sum_congr rfl fun l2 _ => hlayer l2]
    let f : ℕ → ℕ := fun Δ =>
      if Δ = 0 then A.outDeg i
      else if hk : 1 ≤ Δ ∧ Δ ≤ S then
        if i = src ⟨Δ - 1, by omega⟩ then n - 1 else n
      else if Δ = M then n
      else 0
    have hreindex : ∑ l2 : Fin h, f (modStep h l1 l2) = ∑ s : Fin h, f s.val := by
      let φ : Fin h ≃ Fin h :=
        { toFun := fun l2 => ⟨modStep h l1 l2, Nat.mod_lt _ hh_pos⟩
          invFun := fun s => ⟨(l1.val + s.val) % h, Nat.mod_lt _ hh_pos⟩
          left_inv := fun l2 => Fin.ext (by
            exact ((modStep_eq_add_mod l1 l2 (modStep h l1 l2) (Nat.mod_lt _ hh_pos)).mp rfl).symm)
          right_inv := fun s => Fin.ext (by
            exact (modStep_eq_add_mod l1 _ s.val s.isLt).mpr rfl) }
      exact Equiv.sum_comp φ (fun s : Fin h => f s.val)
    change ∑ l2 : Fin h, f (modStep h l1 l2) = _
    rw [hreindex]
    have hsum_nat : ∑ s : Fin h, f s.val =
        A.outDeg i + n + ∑ k : Fin S, if i = src k then n - 1 else n := by
      let g : ℕ → ℕ := fun s => f s
      calc ∑ s : Fin h, f s.val
          = ∑ s ∈ Finset.range h, g s := by rw [Fin.sum_univ_eq_sum_range]
        _ = g 0 + g M + ∑ k ∈ Finset.range S, g (k + 1) := by
              have hsplit : Finset.range h =
                  ({0, M} : Finset ℕ) ∪ ((Finset.range S).image (· + 1)) ∪
                  (Finset.Ico (M + 1) h) := by
                ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
                constructor
                · intro hx
                  by_cases hx0 : x = 0; exact Or.inl (Or.inl (Or.inl hx0))
                  by_cases hxS : x ≤ S
                  · exact Or.inl (Or.inr ⟨x - 1, by omega, by omega⟩)
                  by_cases hxM : x = M; exact Or.inl (Or.inl (Or.inr hxM))
                  exact Or.inr ⟨by omega, hx⟩
                · rintro (((rfl | rfl) | ⟨k, hk, rfl⟩) | ⟨_, hx⟩) <;> omega
              have hd1 : Disjoint ({0, M} : Finset ℕ) ((Finset.range S).image (· + 1)) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                simp only [Finset.mem_range] at hk; omega
              have hd2 : Disjoint (({0, M} : Finset ℕ) ∪ ((Finset.range S).image (· + 1)))
                  (Finset.Ico (M + 1) h) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_Ico] at hx2
                rcases Finset.mem_union.mp hx1 with h1 | h2
                · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
                  simp only [Finset.mem_range] at hk; omega
              rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1,
                Finset.sum_pair (by omega : 0 ≠ M),
                Finset.sum_image (fun _ _ _ _ heq => by omega)]
              have hzero : ∑ x ∈ Finset.Ico (M + 1) h, g x = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  have := (Finset.mem_Ico.mp hx).1
                  have hne0 : x ≠ 0 := by omega
                  have hne1 : ¬(1 ≤ x ∧ x ≤ S) := by omega
                  have hne2 : x ≠ M := by omega
                  simp [g, f, hne0, hne1, hne2]
              rw [hzero, add_zero]
        _ = A.outDeg i + n + ∑ k : Fin S, if i = src k then n - 1 else n := by
              have hg0 : g 0 = A.outDeg i := by simp [g, f]
              have hgM : g M = n := by
                have hM0 : M ≠ 0 := by omega
                have hM1 : ¬(1 ≤ M ∧ M ≤ S) := by omega
                simp [g, f, hM0, hM1]
              rw [hg0, hgM]; congr 1
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ => ?_
              have h1 : k.val + 1 ≠ 0 := by omega
              have h2 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ S := ⟨by omega, by omega⟩
              simp [g, f, h2]
    rw [hsum_nat]
    have hn_pos : 1 ≤ n := by have := i.isLt; omega
    have hcnt_sum : (∑ k : Fin S, if i = src k then n - 1 else n) = S * n - posDef i := by
      have hterm : ∀ k : Fin S, (if i = src k then n - 1 else n) + (if src k = i then 1 else 0) = n :=
        fun k => by
          by_cases h : src k = i
          · simp [h, hn_pos]
          · have h' : i ≠ src k := Ne.symm h
            simp [h, h']
      have htot : (∑ k : Fin S, if i = src k then n - 1 else n) +
          (∑ k : Fin S, if src k = i then 1 else 0) = S * n := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hterm k]
        simp [Finset.sum_const]
      rw [← Finset.card_filter, hpos_count i] at htot
      omega
    rw [hcnt_sum]
    have hpos_le : posDef i ≤ A.outDeg i := Nat.sub_le _ _
    have hpos_le_Sn : posDef i ≤ S * n := by
      have h1 : posDef i ≤ S :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact h1.trans (Nat.le_mul_of_pos_right S hn_pos)
    have hMn : M * n = n + S * n := by rw [hM_eq]; ring
    have hmin_eq : A.outDeg i = min (A.outDeg i) (A.inDeg i) + posDef i := by
      dsimp only [posDef]; omega
    omega
  have hE_inDeg : ∀ v : Fin (h * n),
      E.inDeg v = M * n + min (A.outDeg (eV v).2) (A.inDeg (eV v).2) := fun v => by
    set l2 := (eV v).1
    set j := (eV v).2
    have hsum : E.inDeg v = ∑ l1 : Fin h, ∑ i : Fin n,
        if liftAdj (l1, i) (l2, j) = true then 1 else 0 := by
      unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
      rw [Finset.card_filter]
      calc ∑ u : Fin (h * n), (if liftAdj (eV u) (eV v) = true then 1 else 0)
          = ∑ p : Fin h × Fin n, if liftAdj p (l2, j) = true then 1 else 0 :=
              Equiv.sum_comp eV (fun p : Fin h × Fin n => if liftAdj p (l2, j) = true then 1 else 0)
        _ = ∑ l1 : Fin h, ∑ i : Fin n, if liftAdj (l1, i) (l2, j) = true then 1 else 0 :=
              Fintype.sum_prod_type _
    rw [hsum]
    have hlayer : ∀ l1 : Fin h,
        (∑ i : Fin n, if liftAdj (l1, i) (l2, j) = true then 1 else 0) =
        let Δ := modStep h l1 l2
        if Δ = 0 then A.inDeg j
        else if hk : 1 ≤ Δ ∧ Δ ≤ S then
          if j = dst ⟨Δ - 1, by omega⟩ then n - 1 else n
        else if Δ = M then n
        else 0 := fun l1 => by
      dsimp only [liftAdj]
      have hΔ_gen : ∀ Δ : ℕ,
          (∑ i : Fin n,
            if (if Δ = 0 then A.adj i j
                else if hk : 1 ≤ Δ ∧ Δ ≤ S then
                  decide (¬(i = src ⟨Δ - 1, by omega⟩ ∧ j = dst ⟨Δ - 1, by omega⟩))
                else if Δ = M then true
                else false) = true then 1 else 0) =
          (if Δ = 0 then A.inDeg j
           else if hk : 1 ≤ Δ ∧ Δ ≤ S then
             if j = dst ⟨Δ - 1, by omega⟩ then n - 1 else n
           else if Δ = M then n
           else 0) := fun Δ => by
        by_cases h0 : Δ = 0
        · simp only [h0, ↓reduceIte]; unfold OrientedDigraph.inDeg OrientedDigraph.inNbrs
          rw [Finset.card_filter]
        · by_cases h1 : 1 ≤ Δ ∧ Δ ≤ S
          · simp_rw [ite_eq_right h0, dite_eq_left h1]
            by_cases hjd : j = dst ⟨Δ - 1, by omega⟩
            · simp_rw [ite_eq_left hjd]
              calc (∑ i : Fin n, if decide (¬(i = src ⟨Δ - 1, by omega⟩ ∧ j = dst ⟨Δ - 1, by omega⟩)) = true then 1 else 0)
                  = ∑ i : Fin n, if ¬i = src ⟨Δ - 1, by omega⟩ then 1 else 0 :=
                      Finset.sum_congr rfl fun i _ => by simp [hjd]
                _ = n - 1 := hsum_ne_card (src ⟨Δ - 1, by omega⟩)
            · simp_rw [ite_eq_right hjd]
              calc (∑ i : Fin n, if decide (¬(i = src ⟨Δ - 1, by omega⟩ ∧ j = dst ⟨Δ - 1, by omega⟩)) = true then 1 else 0)
                  = ∑ _i : Fin n, (1 : ℕ) :=
                      Finset.sum_congr rfl fun i _ => by simp [hjd]
                _ = n := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
          · by_cases h2 : Δ = M
            · simp_rw [ite_eq_right h0, dite_eq_right h1, ite_eq_left h2]
              rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ite_true, mul_one]
            · simp_rw [ite_eq_right h0, dite_eq_right h1, ite_eq_right h2]
              simp
      exact hΔ_gen (modStep h l1 l2)
    rw [Finset.sum_congr rfl fun l1 _ => hlayer l1]
    let f : ℕ → ℕ := fun Δ =>
      if Δ = 0 then A.inDeg j
      else if hk : 1 ≤ Δ ∧ Δ ≤ S then
        if j = dst ⟨Δ - 1, by omega⟩ then n - 1 else n
      else if Δ = M then n
      else 0
    have hreindex : ∑ l1 : Fin h, f (modStep h l1 l2) = ∑ s : Fin h, f s.val := by
      let φ : Fin h ≃ Fin h :=
        { toFun := fun l1 => ⟨modStep h l1 l2, Nat.mod_lt _ hh_pos⟩
          invFun := fun s => ⟨(l2.val + h - s.val) % h, Nat.mod_lt _ hh_pos⟩
          left_inv := fun l1 => Fin.ext (by
            by_cases h0 : modStep h l1 l2 = 0
            · have heq := (modStep_eq_add_mod l1 l2 0 hh_pos).mp h0
              rw [add_zero, Nat.mod_eq_of_lt l1.isLt] at heq
              dsimp; rw [h0, heq, show l1.val + h - 0 = l1.val + h by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt l1.isLt]
            · have hne : l1 ≠ l2 := fun heq => h0 (by rw [heq, modStep_self])
              have hs := modStep_add_symm hne
              have := (modStep_eq_add_mod l2 l1 (modStep h l2 l1) (by omega)).mp rfl
              dsimp; rw [show l2.val + h - modStep h l1 l2 = l2.val + modStep h l2 l1 by omega]
              exact this.symm)
          right_inv := fun s => Fin.ext (by
            by_cases hs0 : s.val = 0
            · have hl : (⟨(l2.val + h - s.val) % h, Nat.mod_lt _ hh_pos⟩ : Fin h) = l2 :=
                Fin.ext (by dsimp; rw [hs0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt l2.isLt])
              dsimp; rw [hl, modStep_self, hs0]
            · let l1 : Fin h := ⟨(l2.val + h - s.val) % h, Nat.mod_lt _ hh_pos⟩
              have hrev : modStep h l2 l1 = h - s.val :=
                (modStep_eq_add_mod l2 l1 (h - s.val) (by omega)).mpr (by dsimp [l1]; congr 1; omega)
              have hne : l2 ≠ l1 := by rintro heq; rw [← heq, modStep_self] at hrev; omega
              have := modStep_add_symm hne; dsimp; change modStep h l1 l2 = s.val; omega) }
      exact Equiv.sum_comp φ (fun s : Fin h => f s.val)
    change ∑ l1 : Fin h, f (modStep h l1 l2) = _
    rw [hreindex]
    have hsum_nat : ∑ s : Fin h, f s.val =
        A.inDeg j + n + ∑ k : Fin S, if j = dst k then n - 1 else n := by
      let g : ℕ → ℕ := fun s => f s
      calc ∑ s : Fin h, f s.val
          = ∑ s ∈ Finset.range h, g s := by rw [Fin.sum_univ_eq_sum_range]
        _ = g 0 + g M + ∑ k ∈ Finset.range S, g (k + 1) := by
              have hsplit : Finset.range h =
                  ({0, M} : Finset ℕ) ∪ ((Finset.range S).image (· + 1)) ∪
                  (Finset.Ico (M + 1) h) := by
                ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
                constructor
                · intro hx
                  by_cases hx0 : x = 0; exact Or.inl (Or.inl (Or.inl hx0))
                  by_cases hxS : x ≤ S
                  · exact Or.inl (Or.inr ⟨x - 1, by omega, by omega⟩)
                  by_cases hxM : x = M; exact Or.inl (Or.inl (Or.inr hxM))
                  exact Or.inr ⟨by omega, hx⟩
                · rintro (((rfl | rfl) | ⟨k, hk, rfl⟩) | ⟨_, hx⟩) <;> omega
              have hd1 : Disjoint ({0, M} : Finset ℕ) ((Finset.range S).image (· + 1)) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                simp only [Finset.mem_range] at hk; omega
              have hd2 : Disjoint (({0, M} : Finset ℕ) ∪ ((Finset.range S).image (· + 1)))
                  (Finset.Ico (M + 1) h) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_Ico] at hx2
                rcases Finset.mem_union.mp hx1 with h1 | h2
                · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2
                  simp only [Finset.mem_range] at hk; omega
              rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1,
                Finset.sum_pair (by omega : 0 ≠ M),
                Finset.sum_image (fun _ _ _ _ heq => by omega)]
              have hzero : ∑ x ∈ Finset.Ico (M + 1) h, g x = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  have := (Finset.mem_Ico.mp hx).1
                  have hne0 : x ≠ 0 := by omega
                  have hne1 : ¬(1 ≤ x ∧ x ≤ S) := by omega
                  have hne2 : x ≠ M := by omega
                  simp [g, f, hne0, hne1, hne2]
              rw [hzero, add_zero]
        _ = A.inDeg j + n + ∑ k : Fin S, if j = dst k then n - 1 else n := by
              have hg0 : g 0 = A.inDeg j := by simp [g, f]
              have hgM : g M = n := by
                have hM0 : M ≠ 0 := by omega
                have hM1 : ¬(1 ≤ M ∧ M ≤ S) := by omega
                simp [g, f, hM0, hM1]
              rw [hg0, hgM]; congr 1
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ => ?_
              have h1 : k.val + 1 ≠ 0 := by omega
              have h2 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ S := ⟨by omega, by omega⟩
              simp [g, f, h2]
    rw [hsum_nat]
    have hn_pos : 1 ≤ n := by have := j.isLt; omega
    have hcnt_sum : (∑ k : Fin S, if j = dst k then n - 1 else n) = S * n - negDef j := by
      have hterm : ∀ k : Fin S, (if j = dst k then n - 1 else n) + (if dst k = j then 1 else 0) = n :=
        fun k => by
          by_cases h : dst k = j
          · simp [h, hn_pos]
          · have h' : j ≠ dst k := Ne.symm h
            simp [h, h']
      have htot : (∑ k : Fin S, if j = dst k then n - 1 else n) +
          (∑ k : Fin S, if dst k = j then 1 else 0) = S * n := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hterm k]
        simp [Finset.sum_const]
      rw [← Finset.card_filter, hneg_count j] at htot
      omega
    rw [hcnt_sum]
    have hneg_le : negDef j ≤ A.inDeg j := Nat.sub_le _ _
    have hneg_le_Sn : negDef j ≤ S * n := by
      have h1 : negDef j ≤ S := by
        rw [hS_eq_neg]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact h1.trans (Nat.le_mul_of_pos_right S hn_pos)
    have hMn : M * n = n + S * n := by rw [hM_eq]; ring
    have hmin_eq : A.inDeg j = min (A.outDeg j) (A.inDeg j) + negDef j := by
      dsimp only [negDef]; omega
    omega
  have hE_eul : E.IsEulerian := fun u => by
    change E.outDeg u = E.inDeg u
    rw [hE_outDeg u, hE_inDeg u]
  have hE_arc : arcCount E = h * (M * n * n + ∑ i : Fin n, min (A.outDeg i) (A.inDeg i)) := by
    rw [arcCount_eq_sum_outDeg]
    calc ∑ u : Fin (h * n), E.outDeg u
        = ∑ u : Fin (h * n), (M * n + min (A.outDeg (eV u).2) (A.inDeg (eV u).2)) :=
            Finset.sum_congr rfl fun u _ => hE_outDeg u
      _ = ∑ p : Fin h × Fin n, (M * n + min (A.outDeg p.2) (A.inDeg p.2)) :=
            Equiv.sum_comp eV (fun p : Fin h × Fin n => M * n + min (A.outDeg p.2) (A.inDeg p.2))
      _ = ∑ _l : Fin h, ∑ i : Fin n, (M * n + min (A.outDeg i) (A.inDeg i)) :=
            Fintype.sum_prod_type _
      _ = h * (M * n * n + ∑ i : Fin n, min (A.outDeg i) (A.inDeg i)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
            ring
  refine ⟨E, hE_free, hE_eul, ?_⟩
  rw [hE_arc]
  have hhZ : (h : ℤ) = 4 * (M : ℤ) + 1 := by exact_mod_cast hh_eq
  push_cast
  have hmin_cast : (∑ i : Fin n, ((min (A.outDeg i) (A.inDeg i) : ℕ) : ℤ)) =
      ∑ i : Fin n, min (A.outDeg i : ℤ) (A.inDeg i : ℤ) :=
    Finset.sum_congr rfl fun i _ => Nat.cast_min _ _
  rw [← hmin_cast, hhZ]
  ring

/-- **Headline General-Graph Equivalence (`Astra B §2, Theorem 2`):**
    `WeightedEulerianCH4` is EXACTLY equivalent to the balance-free tournament
    directed-triangle-marking semidegree bound:
    for every tournament `T` and subset `A ⊆ T` containing at most one arc of every directed
    3-cycle of `T`, `4 * ∑ min(d_A^+, d_A^-) ≤ n * (n - 1)`! -/
theorem tournament_triangle_marking_iff_weightedEulerianCH4 :
    (∀ (n : ℕ) (T A : OrientedDigraph n), IsTriangleFreeMarking T A →
      4 * (∑ i : Fin n, min (A.outDeg i) (A.inDeg i)) ≤ n * (n - 1)) ↔
    WeightedEulerianCH4 := by
  rw [← unweighted_eulerian_qfree4_four_arcs_le_iff_weightedEulerianCH4]
  constructor
  · intro hTM m E hfree heul
    obtain ⟨T, hM⟩ := qfree4_exists_host_tournament E hfree
    have hbd := hTM m T E hM
    have hsum : ∑ i : Fin m, min (E.outDeg i) (E.inDeg i) = arcCount E := by
      rw [arcCount_eq_sum_outDeg]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : E.outDeg i = E.inDeg i := heul i
      rw [hi, min_self]
    rwa [hsum] at hbd
  · intro hU n T A hM
    have hfree : ¬A.hasDirectedCycleLe 4 := triangleFreeMarking_not_hasDirectedCycleLe_four hM
    let M : ℕ := 1 + ∑ i : Fin n, (A.outDeg i - A.inDeg i)
    let h : ℕ := 4 * M + 1
    obtain ⟨E, hEfree, hEeul, hid⟩ := cyclicShiftBalanceLift A hfree
    have hbd := hU (h * n) E hEfree hEeul
    have hZ : 4 * (arcCount E : ℤ) - ((h * n : ℕ) : ℤ) * (((h * n : ℕ) : ℤ) - 1) ≤ 0 := by
      by_cases hn0 : n = 0
      · have hzero : arcCount E = 0 := by
          rw [arcCount_eq_sum_ite]
          exact Finset.sum_eq_zero fun u _ =>
            False.elim (Nat.not_lt_zero u.val (by
              calc u.val < h * n := u.isLt
                _ = 0 := by rw [hn0, mul_zero]))
        simp [hn0, hzero]
      · have hpos : 1 ≤ h * n := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn0)
        have hbdZ : 4 * (arcCount E : ℤ) ≤ (((h * n) * (h * n - 1) : ℕ) : ℤ) := by
          exact_mod_cast hbd
        rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hbdZ
        linarith
    rw [hid] at hZ
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hinner : 4 * (∑ i : Fin n, (min (A.outDeg i) (A.inDeg i) : ℤ)) - (n : ℤ) * ((n : ℤ) - 1) ≤ 0 :=
      nonpos_of_mul_nonpos_right hZ hh_pos
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hnpos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hsum_cast : ((∑ i : Fin n, min (A.outDeg i) (A.inDeg i) : ℕ) : ℤ) =
          ∑ i : Fin n, min (A.outDeg i : ℤ) (A.inDeg i : ℤ) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => Nat.cast_min _ _
      have hgoalZ : ((4 * (∑ i : Fin n, min (A.outDeg i) (A.inDeg i)) : ℕ) : ℤ) ≤
          ((n * (n - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, hsum_cast, Nat.cast_mul, Nat.cast_sub hnpos, Nat.cast_one]
        linarith
      exact_mod_cast hgoalZ

/-- Direct bridge for `Capstone.lean` Goal 15. -/
theorem tournament_triangle_marking_implies_weightedEulerianCH4
    (hTM : ∀ (n : ℕ) (T A : OrientedDigraph n), IsTriangleFreeMarking T A →
      4 * (∑ i : Fin n, min (A.outDeg i) (A.inDeg i)) ≤ n * (n - 1))
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  have hW : WeightedEulerianCH4 :=
    tournament_triangle_marking_iff_weightedEulerianCH4.mp hTM
  exact ⟨hW n hn D hfree x hx_nn hx_sum heul,
    weightedEulerianCH4_implies_row_le_one hW hn D hfree x hx_nn hx_sum heul⟩

/-! ### Part 3 — Universal Sharp Minimum-Fragment Ball Transfer (`Astra A §1`) -/

/-- Out-boundary `∂⁺S = O(S) \ S`. -/
def outBdry {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion D.outNbrs \ S

/-- Closed out-neighborhood `ΓS = S ∪ O(S)`. -/
def outClos {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.biUnion D.outNbrs

/-- Exterior `T = V \ ΓS`. -/
def extSet {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ outClos D S

/-- A set `S` is a local minimum fragment if `S` and `extSet D S` are nonempty and no
    admissible superset `S ∪ Y` has strictly smaller out-boundary. -/
def IsLocalMinFragment {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ (extSet D S).Nonempty ∧
    ∀ Y : Finset (Fin n), (extSet D (S ∪ Y)).Nonempty →
      (outBdry D S).card ≤ (outBdry D (S ∪ Y)).card

/-- Internal `k`-step forward ball `B_k^{D[S],+}(u)` counting only walks staying entirely in `S`. -/
noncomputable def internalKOutBall {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (k : ℕ) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ HasWalkRel (fun a b => a ∈ S ∧ b ∈ S ∧ D.adj a b = true) t u v

lemma biUnion_outNbrs_eq_kOutImage {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    S.biUnion D.outNbrs = D.kOutImage S := by
  ext v; simp [OrientedDigraph.outNbrs, OrientedDigraph.kOutImage]

lemma outClos_eq_closedOutBall_one {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    outClos D S = closedOutBall D 1 S := by
  rw [← closedOutBall_step_subset D 0 S, closedOutBall_zero, ← biUnion_outNbrs_eq_kOutImage]; rfl

lemma outClos_union {n : ℕ} (D : OrientedDigraph n) (S Y : Finset (Fin n)) :
    outClos D (S ∪ Y) = outClos D S ∪ outClos D Y := by
  ext v
  simp only [outClos, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ((hS | hY) | ⟨a, hS | hY, ha⟩)
    · exact Or.inl (Or.inl hS)
    · exact Or.inr (Or.inl hY)
    · exact Or.inl (Or.inr ⟨a, hS, ha⟩)
    · exact Or.inr (Or.inr ⟨a, hY, ha⟩)
  · rintro ((hS | ⟨a, hS, ha⟩) | (hY | ⟨a, hY, ha⟩))
    · exact Or.inl (Or.inl hS)
    · exact Or.inr ⟨a, Or.inl hS, ha⟩
    · exact Or.inl (Or.inr hY)
    · exact Or.inr ⟨a, Or.inr hY, ha⟩

lemma outBdry_add_card_eq_outClos {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    (outBdry D S).card + S.card = (outClos D S).card := by
  have heq : outClos D S = S ∪ outBdry D S := by
    ext v; simp only [outClos, outBdry, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint S (outBdry D S) := Finset.disjoint_sdiff
  rw [heq, Finset.card_union_of_disjoint hdisj, add_comm]

/-- Equivalence between `internalKOutBall D S k u` and `(D[S]).kOutBall k u`. -/
lemma card_internalKOutBall_eq_induced {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (k : ℕ) (u : Fin n) (hu : u ∈ S) :
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let DS : OrientedDigraph S.card := inducedDigraph D (fun a => (eS a).val)
    (DS.kOutBall k (eS.symm ⟨u, hu⟩)).card = (internalKOutBall D S k u).card := by
  classical
  intro eS DS
  have hwalk : ∀ (t : ℕ) (a b : Fin S.card),
      DS.hasWalk t a b ↔
        HasWalkRel (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y = true) t (eS a).val (eS b).val := by
    intro t; induction t with
    | zero =>
        intro a b; constructor
        · intro h; change a = b at h; subst h; rfl
        · intro h; change (eS a).val = (eS b).val at h; exact eS.injective (Subtype.ext h)
    | succ t ih =>
        intro a b; constructor
        · rintro ⟨w, haw, hwb⟩
          exact ⟨(eS w).val, ⟨(eS a).property, (eS w).property, haw⟩, (ih w b).mp hwb⟩
        · rintro ⟨w, ⟨_, hwS, haw⟩, hwb⟩
          refine ⟨eS.symm ⟨w, hwS⟩, ?_, (ih _ b).mpr ?_⟩
          · change D.adj (eS a).val (eS (eS.symm ⟨w, hwS⟩)).val = true
            simpa using haw
          · simpa using hwb
  refine Finset.card_bij (fun b _ => (eS b).val) ?_ ?_ ?_
  · intro b hb
    obtain ⟨t, ht1, htk, hw⟩ := (DS.cumBall_eq_true_iff k _ b).mp (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht1, htk, ?_⟩
    simpa using (hwalk t (eS.symm ⟨u, hu⟩) b).mp hw
  · intro b1 _ b2 _ heq; exact eS.injective (Subtype.ext heq)
  · intro v hv
    obtain ⟨t, ht1, htk, hw⟩ := (Finset.mem_filter.mp hv).2
    have hvS : v ∈ S := by
      clear hv
      have hlast : ∀ (r : ℕ) (x y : Fin n),
          1 ≤ r → HasWalkRel (fun a b => a ∈ S ∧ b ∈ S ∧ D.adj a b = true) r x y → y ∈ S := by
        intro r; induction r with
        | zero => intro _ _ hr; omega
        | succ r ih =>
            intro x y _ ⟨z, ⟨_, hzS, _⟩, hzy⟩
            cases r with
            | zero => change z = y at hzy; rwa [← hzy]
            | succ r' => exact ih z y (by omega) hzy
      exact hlast t u v ht1 hw
    refine ⟨eS.symm ⟨v, hvS⟩, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (DS.cumBall_eq_true_iff k _ _).mpr ⟨t, ht1, htk, (hwalk t _ _).mpr (by simpa using hw)⟩⟩

/-- **`Astra A §1` Eq. `(1)` (Sharp Exterior Expansion):**
    For any local minimum fragment `S` and any `Y` disjoint from `S`,
    `min |Y| |T| ≤ |ΓY ∩ T|` where `T = extSet D S`. -/
theorem minFragment_exterior_expansion {n : ℕ} (D : OrientedDigraph n)
    (S : Finset (Fin n)) (hS : IsLocalMinFragment D S)
    (Y : Finset (Fin n)) (hdisj : Disjoint S Y) :
    min Y.card (extSet D S).card ≤ (outClos D Y ∩ extSet D S).card := by
  by_cases hne : (extSet D (S ∪ Y)).Nonempty
  · have hmin := hS.2.2 Y hne
    have hclos_eq : outClos D (S ∪ Y) = outClos D S ∪ (outClos D Y ∩ extSet D S) := by
      rw [outClos_union]; ext v
      simp only [extSet, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]; tauto
    have hclos_disj : Disjoint (outClos D S) (outClos D Y ∩ extSet D S) :=
      Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 h1
    have hc1 := outBdry_add_card_eq_outClos D S
    have hc2 := outBdry_add_card_eq_outClos D (S ∪ Y)
    rw [hclos_eq, Finset.card_union_of_disjoint hclos_disj,
      Finset.card_union_of_disjoint hdisj] at hc2
    have hle : Y.card ≤ (outClos D Y ∩ extSet D S).card := by omega
    exact le_trans (min_le_left _ _) hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have huniv : outClos D (S ∪ Y) = Finset.univ := by
      ext v; constructor
      · intro _; exact Finset.mem_univ v
      · intro _; by_contra hv
        have : v ∈ extSet D (S ∪ Y) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hne] at this; exact Finset.notMem_empty v this
    have hsub : extSet D S ⊆ outClos D Y ∩ extSet D S := fun v hv => by
      have hv_u : v ∈ outClos D (S ∪ Y) := by rw [huniv]; exact Finset.mem_univ v
      rw [outClos_union] at hv_u
      have hv_nS : v ∉ outClos D S := (Finset.mem_sdiff.mp hv).2
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hv_u).resolve_left hv_nS, hv⟩
    exact le_trans (min_le_right _ _) (Finset.card_le_card hsub)

private lemma minFragment_Y_lower {n : ℕ} (D : OrientedDigraph n)
    (S : Finset (Fin n)) (hS : IsLocalMinFragment D S) (u : Fin n) (hu : u ∈ S) :
    let e := (D.outNbrs u \ S).card
    let t := (extSet D S).card
    ∀ i : ℕ, 1 ≤ i → e + min ((i - 1) * e) t ≤ (closedOutBall D i {u} \ S).card := by
  intro e t i hi
  let Y : ℕ → Finset (Fin n) := fun r => closedOutBall D r {u} \ S
  have hY_mono : ∀ r : ℕ, Y r ⊆ Y (r + 1) := fun r v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨by rw [← closedOutBall_step_subset]; exact Finset.mem_union_left _ h1, h2⟩
  have hY1_eq : Y 1 = D.outNbrs u \ S := by
    dsimp [Y]; rw [← closedOutBall_step_subset D 0 {u}, closedOutBall_zero,
      ← biUnion_outNbrs_eq_kOutImage, Finset.singleton_biUnion]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | h, hn⟩; exact absurd hu hn; exact ⟨h, hn⟩
    · rintro ⟨h, hn⟩; exact ⟨Or.inr h, hn⟩
  have hY1_sub_Bdry : Y 1 ⊆ outBdry D S := by
    rw [hY1_eq]; intro v hv
    obtain ⟨hvO, hvS⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hvO⟩, hvS⟩
  induction i with
  | zero => omega
  | succ i ih =>
      cases i with
      | zero =>
          simp only [Nat.sub_self, zero_mul, Nat.zero_min, add_zero]
          change e ≤ (Y 1).card; rw [hY1_eq]
      | succ i' =>
          have hih := ih (by omega)
          have hBdry_sub : D.outNbrs u \ S ⊆ Y (i' + 2) ∩ outBdry D S := fun v hv => by
            have h1 : v ∈ Y 1 := hY1_eq ▸ hv
            have h2 : v ∈ Y (i' + 2) := by
              have hmono : ∀ a b : ℕ, a ≤ b → Y a ⊆ Y b := fun a b hab => by
                induction hab with
                | refl => exact Subset.rfl
                | step _ ih' => exact ih'.trans (hY_mono _)
              exact hmono 1 (i' + 2) (by omega) h1
            exact Finset.mem_inter.mpr ⟨h2, hY1_sub_Bdry (hY1_eq ▸ hv)⟩
          have hExt_sub : outClos D (Y (i' + 1)) ∩ extSet D S ⊆ Y (i' + 2) ∩ extSet D S := fun v hv => by
            obtain ⟨hvC, hvT⟩ := Finset.mem_inter.mp hv
            have hv_nS : v ∉ S := fun h =>
              (Finset.mem_sdiff.mp hvT).2 (Finset.mem_union_left _ h)
            have hv_ball : v ∈ closedOutBall D (i' + 2) {u} := by
              rw [← closedOutBall_step_subset]
              rcases Finset.mem_union.mp hvC with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1
              · rw [biUnion_outNbrs_eq_kOutImage] at h2
                obtain ⟨w, hwY, hwv⟩ := Finset.mem_filter.mp h2 |>.2
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, w, (Finset.mem_sdiff.mp hwY).1, hwv⟩)
            exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv_ball, hv_nS⟩, hvT⟩
          have hdisj_BE : Disjoint (Y (i' + 2) ∩ outBdry D S) (Y (i' + 2) ∩ extSet D S) :=
            Finset.disjoint_left.mpr fun v h1 h2 =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
                (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1)
          have hcard_split : (Y (i' + 2) ∩ outBdry D S).card + (Y (i' + 2) ∩ extSet D S).card ≤
              (Y (i' + 2)).card := by
            rw [← Finset.card_union_of_disjoint hdisj_BE]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          have hexp := minFragment_exterior_expansion D S hS (Y (i' + 1)) Finset.disjoint_sdiff
          have h1 := Finset.card_le_card hBdry_sub
          have h2 := Finset.card_le_card hExt_sub
          change e + min ((i' + 1) * e) t ≤ (Y (i' + 2)).card
          change e + min (i' * e) t ≤ (Y (i' + 1)).card at hih
          have hmul : (i' + 1) * e = i' * e + e := by ring
          omega

/-- **`Astra A §1` Eq. `(2)` (Universal Sharp Minimum-Fragment Ball Transfer):**
    For any `k ≥ 1`, any local minimum fragment `S` of ANY oriented digraph `D`, and any `u ∈ S`,
    `|B_k^{D[S],+}(u)| + e + min((k - 1) e, t) ≤ |B_k^+(u)|` where `e = |O(u) \ S|`, `t = |T|`. -/
theorem minFragment_ball_transfer {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (S : Finset (Fin n)) (hS : IsLocalMinFragment D S) (u : Fin n) (hu : u ∈ S) :
    let e := (D.outNbrs u \ S).card
    let t := (extSet D S).card
    (internalKOutBall D S k u).card + e + min ((k - 1) * e) t ≤ (D.kOutBall k u).card := by
  classical
  intro e t
  have hY_lo := minFragment_Y_lower D S hS u hu k hk
  have hInt_sub : internalKOutBall D S k u ⊆ D.kOutBall k u ∩ S := fun v hv => by
    obtain ⟨len, hlen1, hlenk, hw⟩ := (Finset.mem_filter.mp hv).2
    have hwD : D.hasWalk len u v :=
      (HasWalkRel_adj_iff D len u v).mp (hw.mono fun _ _ h => h.2.2)
    have hvS : v ∈ S := by
      have hlast : ∀ (r : ℕ) (x y : Fin n),
          1 ≤ r → HasWalkRel (fun a b => a ∈ S ∧ b ∈ S ∧ D.adj a b = true) r x y → y ∈ S := by
        intro r; induction r with
        | zero => intro _ _ hr; omega
        | succ r ih =>
            intro x y _ ⟨z, ⟨_, hzS, _⟩, hzy⟩
            cases r with
            | zero => change z = y at hzy; rwa [← hzy]
            | succ r' => exact ih z y (by omega) hzy
      exact hlast len u v hlen1 hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff k u v).mpr ⟨len, hlen1, hlenk, hwD⟩⟩, hvS⟩
  have hY_sub : closedOutBall D k {u} \ S ⊆ D.kOutBall k u \ S := fun v hv => by
    obtain ⟨hvB, hvS⟩ := Finset.mem_sdiff.mp hv
    have hv_ne : v ≠ u := fun heq => hvS (heq ▸ hu)
    rcases Finset.mem_union.mp hvB with h1 | h2
    · exact absurd (Finset.mem_singleton.mp h1) hv_ne
    · obtain ⟨w, hw, len, hlen1, hlenk, hwv⟩ := mem_relBallSet.mp h2
      rw [Finset.mem_singleton.mp hw] at hwv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff k u v).mpr
          ⟨len, hlen1, hlenk, (HasWalkRel_adj_iff D len u v).mp hwv⟩⟩, hvS⟩
  have hdisj : Disjoint (D.kOutBall k u ∩ S) (D.kOutBall k u \ S) :=
    Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hcard : (D.kOutBall k u ∩ S).card + (D.kOutBall k u \ S).card ≤ (D.kOutBall k u).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.sdiff_subset)
  have hc1 := Finset.card_le_card hInt_sub
  have hc2 := Finset.card_le_card hY_sub
  dsimp only [e, t] at hY_lo ⊢
  omega

/-- **`Astra A §1` Eq. `(3)` (Saturated Minimum-Fragment Exact Ball Identity):**
    When `t ≤ (k - 1) * e`, the entire exterior `extSet D S` lies in `D.kOutBall k u`, and the
    exact subtraction-free ball partition holds! -/
theorem minFragment_saturated_ball_identity {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (S : Finset (Fin n)) (hS : IsLocalMinFragment D S) (u : Fin n) (hu : u ∈ S)
    (hsat : (extSet D S).card ≤ (k - 1) * (D.outNbrs u \ S).card) :
    extSet D S ⊆ D.kOutBall k u ∧
    (D.kOutBall k u).card =
      (internalKOutBall D S k u).card +
      ((D.kOutBall k u ∩ S) \ internalKOutBall D S k u).card +
      (D.kOutBall k u ∩ outBdry D S).card +
      (extSet D S).card := by
  classical
  set e := (D.outNbrs u \ S).card
  set t := (extSet D S).card
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1, Nat.sub_self, zero_mul] at hsat
    have hpos : 0 < t := Finset.card_pos.mpr hS.2.1
    omega
  have hY_lo := minFragment_Y_lower D S hS u hu (k - 1) (by omega)
  have hYk1_ge : t ≤ (closedOutBall D (k - 1) {u} \ S).card := by
    have hmul : (k - 1) * e = e + (k - 1 - 1) * e := by
      conv_lhs => rw [show k - 1 = 1 + (k - 1 - 1) by omega, add_mul, one_mul]
    have hsat' : t ≤ (k - 1) * e := hsat
    dsimp only [e, t] at hY_lo hmul hsat' ⊢
    omega
  have hexp := minFragment_exterior_expansion D S hS (closedOutBall D (k - 1) {u} \ S)
    Finset.disjoint_sdiff
  rw [min_eq_right hYk1_ge] at hexp
  have hExt_sub_Yk : outClos D (closedOutBall D (k - 1) {u} \ S) ∩ extSet D S ⊆
      closedOutBall D k {u} \ S := fun v hv => by
    obtain ⟨hvC, hvT⟩ := Finset.mem_inter.mp hv
    have hv_nS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvT).2 (Finset.mem_union_left _ h)
    have hv_b : v ∈ closedOutBall D k {u} := by
      rw [show k = (k - 1) + 1 by omega, ← closedOutBall_step_subset]
      rcases Finset.mem_union.mp hvC with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1
      · rw [biUnion_outNbrs_eq_kOutImage] at h2
        obtain ⟨w, hw, hwv⟩ := (Finset.mem_filter.mp h2).2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, w, (Finset.mem_sdiff.mp hw).1, hwv⟩)
    exact Finset.mem_sdiff.mpr ⟨hv_b, hv_nS⟩
  have hExt_sub_Bk : extSet D S ⊆ D.kOutBall k u := by
    have hsub_inter : outClos D (closedOutBall D (k - 1) {u} \ S) ∩ extSet D S = extSet D S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hexp
    intro v hv
    have hv_k : v ∈ closedOutBall D k {u} \ S := hExt_sub_Yk (hsub_inter.symm ▸ hv)
    have hv_ne : v ≠ u := fun heq => (Finset.mem_sdiff.mp hv_k).2 (heq ▸ hu)
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv_k).1 with h1 | h2
    · exact absurd (Finset.mem_singleton.mp h1) hv_ne
    · obtain ⟨w, hw, len, hlen1, hlenk, hwv⟩ := mem_relBallSet.mp h2
      rw [Finset.mem_singleton.mp hw] at hwv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff k u v).mpr
          ⟨len, hlen1, hlenk, (HasWalkRel_adj_iff D len u v).mp hwv⟩⟩
  have hInt_sub : internalKOutBall D S k u ⊆ D.kOutBall k u ∩ S := fun v hv => by
    obtain ⟨len, hlen1, hlenk, hw⟩ := (Finset.mem_filter.mp hv).2
    have hwD : D.hasWalk len u v :=
      (HasWalkRel_adj_iff D len u v).mp (hw.mono fun _ _ h => h.2.2)
    have hvS : v ∈ S := by
      have hlast : ∀ (r : ℕ) (x y : Fin n),
          1 ≤ r → HasWalkRel (fun a b => a ∈ S ∧ b ∈ S ∧ D.adj a b = true) r x y → y ∈ S := by
        intro r; induction r with
        | zero => intro _ _ hr; omega
        | succ r ih =>
            intro x y _ ⟨z, ⟨_, hzS, _⟩, hzy⟩
            cases r with
            | zero => change z = y at hzy; rwa [← hzy]
            | succ r' => exact ih z y (by omega) hzy
      exact hlast len u v hlen1 hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff k u v).mpr ⟨len, hlen1, hlenk, hwD⟩⟩, hvS⟩
  have hpart : D.kOutBall k u =
      (D.kOutBall k u ∩ S) ∪ (D.kOutBall k u ∩ outBdry D S) ∪ extSet D S := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, outBdry, extSet, outClos,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hv
      by_cases h1 : v ∈ S
      · exact Or.inl (Or.inl ⟨hv, h1⟩)
      · by_cases h2 : v ∈ S.biUnion D.outNbrs
        · exact Or.inl (Or.inr ⟨hv, h2, h1⟩)
        · exact Or.inr (by tauto)
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | hT)
      · exact hv
      · exact hv
      · exact hExt_sub_Bk (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa [outClos] using hT⟩)
  have hd1 : Disjoint (D.kOutBall k u ∩ S) (D.kOutBall k u ∩ outBdry D S) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint ((D.kOutBall k u ∩ S) ∪ (D.kOutBall k u ∩ outBdry D S)) (extSet D S) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      have hn := (Finset.mem_sdiff.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact hn (Finset.mem_union_left _ (Finset.mem_inter.mp h1a).2)
      · exact hn (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1b).2).1)
  have hS_split := Finset.card_sdiff_add_card_eq_card hInt_sub
  have hc := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
  exact ⟨hExt_sub_Bk, by omega⟩

private lemma rev_hasWalk_iff_gen {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (u v : Fin n), D.rev.hasWalk t u v ↔ D.hasWalk t v u := by
  intro t; induction t with
  | zero => intro u v; exact ⟨fun h => h.symm, fun h => h.symm⟩
  | succ t ih =>
      intro u v; constructor
      · rintro ⟨w, huw, hwv⟩
        exact D.hasWalk_trans ((ih w v).mp hwv) ⟨u, huw, rfl⟩
      · intro hw
        have hlast : ∀ (s : ℕ) (a b : Fin n), D.hasWalk (s + 1) a b →
            ∃ z : Fin n, D.hasWalk s a z ∧ D.adj z b = true := by
          intro s; induction s with
          | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, rfl, haz⟩
          | succ s ihs =>
              intro a b ⟨z, haz, hzb⟩; obtain ⟨w, hzw, hwb⟩ := ihs z b hzb
              exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
        obtain ⟨z, hvz, hzu⟩ := hlast t v u hw
        exact ⟨z, hzu, (ih z v).mpr hvz⟩

private lemma rev_kOutBall_eq_kInBall {n k : ℕ} (D : OrientedDigraph n) (u : Fin n) :
    D.rev.kOutBall k u = D.kInBall k u := by
  ext v; simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter,
    Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
    rev_hasWalk_iff_gen D t u v

/-- **`Astra A §1` Eq. `(6)` (Reversal `PB(k)` Transfer Corollary):**
    For any `k ≥ 1`, any local minimum reverse fragment `S` (`IsLocalMinFragment D.rev S`), and
    any `u ∈ S`, gives both the exact `kInBall` transfer and the `ℤ` `PB(k)` surplus bound! -/
theorem minFragment_rev_pb_transfer {n k : ℕ} (hk : 1 ≤ k) (D : OrientedDigraph n)
    (S : Finset (Fin n)) (hS : IsLocalMinFragment D.rev S) (u : Fin n) (hu : u ∈ S) :
    let f := (D.inNbrs u \ S).card
    let e := (D.outNbrs u \ S).card
    let t := (extSet D.rev S).card
    (internalKOutBall D.rev S k u).card + f + min ((k - 1) * f) t ≤ (D.kInBall k u).card ∧
    ((internalKOutBall D.rev S k u).card : ℤ) - (k : ℤ) * ((D.outNbrs u ∩ S).card : ℤ) +
      (k : ℤ) * ((f : ℤ) - (e : ℤ)) - max 0 (((k : ℤ) - 1) * (f : ℤ) - (t : ℤ)) ≤
      ((D.kInBall k u).card : ℤ) - (k : ℤ) * (D.outDeg u : ℤ) := by
  have htr := minFragment_ball_transfer hk D.rev S hS u hu
  rw [D.rev_outNbrs u, rev_kOutBall_eq_kInBall D u] at htr
  refine ⟨htr, ?_⟩
  have hout : (D.outNbrs u ∩ S).card + (D.outNbrs u \ S).card = D.outDeg u := by
    unfold OrientedDigraph.outDeg
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := D.outNbrs u) (s₂ := S))
    have heq : D.outNbrs u \ (D.outNbrs u ∩ S) = D.outNbrs u \ S := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [heq] at h; omega
  have hminZ : ((min ((k - 1) * (D.inNbrs u \ S).card) (extSet D.rev S).card : ℕ) : ℤ) =
      min (((k : ℤ) - 1) * ((D.inNbrs u \ S).card : ℤ)) ((extSet D.rev S).card : ℤ) := by
    rw [Nat.cast_min, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  have htrZ : ((internalKOutBall D.rev S k u).card : ℤ) + ((D.inNbrs u \ S).card : ℤ) +
      min (((k : ℤ) - 1) * ((D.inNbrs u \ S).card : ℤ)) ((extSet D.rev S).card : ℤ) ≤
      ((D.kInBall k u).card : ℤ) := by
    rw [← hminZ]; exact_mod_cast htr
  have houtZ : ((D.outNbrs u ∩ S).card : ℤ) + ((D.outNbrs u \ S).card : ℤ) = (D.outDeg u : ℤ) := by
    exact_mod_cast hout
  have hmax_min : ∀ a b : ℤ, a - max 0 (a - b) = min a b := fun a b => by
    by_cases h : a ≤ b
    · rw [max_eq_left (by linarith), min_eq_left h, sub_zero]
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  have hmm := hmax_min (((k : ℤ) - 1) * ((D.inNbrs u \ S).card : ℤ)) ((extSet D.rev S).card : ℤ)
  have hkeq : (k : ℤ) * (D.outDeg u : ℤ) =
      (k : ℤ) * ((D.outNbrs u ∩ S).card : ℤ) + (k : ℤ) * ((D.outNbrs u \ S).card : ℤ) := by
    rw [← houtZ]; ring
  have hkmul : (k : ℤ) * ((D.inNbrs u \ S).card : ℤ) =
      ((D.inNbrs u \ S).card : ℤ) + ((k : ℤ) - 1) * ((D.inNbrs u \ S).card : ℤ) := by ring
  linarith [htrZ, hkeq, hkmul, hmm]

/-- **`Astra A §1` (Exterior Deficit Bound under `SubsetDeficitK`):**
    Under unamplified `SubsetDeficitK k D` (`k ≥ 2`), every local minimum fragment `S` satisfies
    `|extSet D S| < (k - 1) * |outBdry D S|`! -/
theorem subsetDeficitK_minFragment_exterior_lt {n k : ℕ} (hk : 2 ≤ k) (D : OrientedDigraph n)
    (hdef : SubsetDeficitK k D) (S : Finset (Fin n)) (hS : IsLocalMinFragment D S) :
    (extSet D S).card < (k - 1) * (outBdry D S).card := by
  have hSne : S ≠ Finset.univ := fun heq => by
    obtain ⟨v, hv⟩ := hS.2.1
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (by rw [heq]; exact Finset.mem_univ v))
  have hsd := hdef S hS.1 hSne
  rw [← biUnion_outNbrs_eq_kOutImage] at hsd
  change (D.kOutShellUnion k S \ S.biUnion D.outNbrs).card < (k - 1) * (outBdry D S).card at hsd
  have hWk_sub : closedOutBall D k S \ outClos D S ⊆ D.kOutShellUnion k S \ S.biUnion D.outNbrs := by
    intro v hv
    obtain ⟨hvk, hv1⟩ := Finset.mem_sdiff.mp hv
    have hv_nS : v ∉ S := fun h => hv1 (Finset.mem_union_left _ h)
    have hv_nO : v ∉ S.biUnion D.outNbrs := fun h => hv1 (Finset.mem_union_right _ h)
    obtain ⟨w, hwS, len, hlen1, hlenk, hwv⟩ := mem_relBallSet.mp
      ((Finset.mem_union.mp hvk).resolve_left hv_nS)
    have hlen2 : 2 ≤ len := by
      by_contra hlt
      have hl1 : len = 1 := by omega
      subst hl1
      obtain ⟨z, hwz, hzv⟩ := (HasWalkRel_adj_iff D 1 w v).mp hwv
      change z = v at hzv; subst z
      exact hv_nO (Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩)
    exact Finset.mem_sdiff.mpr ⟨by
      rw [D.kOutShellUnion_eq_relShellUnion]
      exact mem_relShellUnion.mpr ⟨w, hwS, len, hlen2, hlenk, hwv⟩, hv_nO⟩
  have hmono : ∀ a b : ℕ, a ≤ b → closedOutBall D a S ⊆ closedOutBall D b S := fun a b hab => by
    induction hab with
    | refl => exact Subset.rfl
    | step _ ih =>
        exact ih.trans (by rw [← closedOutBall_step_subset]; exact Finset.subset_union_left)
  have hWk_eq_univ : closedOutBall D k S = Finset.univ := by
    by_contra hne
    have hstep_ge : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        (outBdry D S).card ≤ (closedOutBall D (j + 1) S \ closedOutBall D j S).card := by
      intro j hj1 hjk
      have heq_union : S ∪ (closedOutBall D j S \ S) = closedOutBall D j S := by
        have hsub : S ⊆ closedOutBall D j S := by
          have := hmono 0 j (by omega); rwa [closedOutBall_zero] at this
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun hs => hsub hs) (fun hh => hh.1),
          fun h => by by_cases hs : v ∈ S; exact Or.inl hs; exact Or.inr ⟨h, hs⟩⟩
      have hext_ne : (extSet D (S ∪ (closedOutBall D j S \ S))).Nonempty := by
        rw [heq_union, extSet, outClos_eq_closedOutBall_one]
        have hclos_eq : closedOutBall D 1 (closedOutBall D j S) = closedOutBall D (j + 1) S := by
          rw [← closedOutBall_step_subset D 0 (closedOutBall D j S), closedOutBall_zero,
            closedOutBall_step_subset]
        rw [hclos_eq]
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne; ext v; constructor
        · intro _; exact Finset.mem_univ v
        · intro _; by_contra hv
          have : v ∈ Finset.univ \ closedOutBall D (j + 1) S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => hv (hmono (j + 1) k (by omega) h)⟩
          rw [hemp] at this; exact Finset.notMem_empty v this
      have hmin := hS.2.2 (closedOutBall D j S \ S) hext_ne
      rw [heq_union] at hmin
      have hbdry_eq : outBdry D (closedOutBall D j S) =
          closedOutBall D (j + 1) S \ closedOutBall D j S := by
        rw [outBdry, biUnion_outNbrs_eq_kOutImage, ← closedOutBall_step_subset]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rwa [hbdry_eq] at hmin
    have htele : ∀ r : ℕ, r ≤ k - 1 →
        r * (outBdry D S).card ≤ (closedOutBall D (r + 1) S \ closedOutBall D 1 S).card := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
          have h1 := ih (by omega)
          have h2 := hstep_ge (r + 1) (by omega) (by omega)
          have hsplit : (closedOutBall D (r + 2) S \ closedOutBall D (r + 1) S).card +
              (closedOutBall D (r + 1) S \ closedOutBall D 1 S).card =
              (closedOutBall D (r + 2) S \ closedOutBall D 1 S).card := by
            have ha := Finset.card_sdiff_add_card_eq_card (hmono 1 (r + 1) (by omega))
            have hb := Finset.card_sdiff_add_card_eq_card (hmono (r + 1) (r + 2) (by omega))
            have hc := Finset.card_sdiff_add_card_eq_card (hmono 1 (r + 2) (by omega))
            omega
          have hstep' : (outBdry D S).card ≤
              (closedOutBall D (r + 2) S \ closedOutBall D (r + 1) S).card := h2
          rw [show r + 1 + 1 = r + 2 by omega,
            show (r + 1) * (outBdry D S).card = r * (outBdry D S).card + (outBdry D S).card by ring]
          omega
    have hlo := htele (k - 1) le_rfl
    rw [show k - 1 + 1 = k by omega, ← outClos_eq_closedOutBall_one] at hlo
    have hhi := (Finset.card_le_card hWk_sub).trans_lt hsd
    omega
  have hle : (extSet D S).card ≤ (D.kOutShellUnion k S \ S.biUnion D.outNbrs).card := by
    have : extSet D S = closedOutBall D k S \ outClos D S := by rw [extSet, hWk_eq_univ]
    rw [this]; exact Finset.card_le_card hWk_sub
  exact lt_of_le_of_lt hle hsd

/-! ### Part 4 — Sharp Rectangle Moment-Preservation Obstruction (`Astra B §6.1`, Eq. `(9)`) -/

private lemma outer_li_eq_zero {𝔽 : Type*} [Field 𝔽] {n d1 d2 : ℕ}
    (f1 : Fin d1 → Fin n → 𝔽) (f2 : Fin d2 → Fin n → 𝔽)
    (h1 : LinearIndependent 𝔽 f1) (h2 : LinearIndependent 𝔽 f2)
    (A : Fin d1 × Fin d2 → 𝔽)
    (h : ∀ i j : Fin n,
      ∑ a : Fin d1, ∑ b : Fin d2, A (a, b) * (f1 a i * f2 b j) = 0) : A = 0 := by
  have ha : ∀ a : Fin d1, ∑ b : Fin d2, A (a, b) • f2 b = 0 := fun a =>
    funext fun j => by
      have hcol : ∑ a' : Fin d1, (∑ b : Fin d2, A (a', b) * f2 b j) • f1 a' = 0 :=
        funext fun i => by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul]
          calc ∑ a' : Fin d1, ∑ b : Fin d2, A (a', b) * f2 b j * f1 a' i
              = ∑ a' : Fin d1, ∑ b : Fin d2, A (a', b) * (f1 a' i * f2 b j) :=
                  Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => by ring
            _ = 0 := h i j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        Fintype.linearIndependent_iff.mp h1 (fun a' => ∑ b : Fin d2, A (a', b) * f2 b j) hcol a
  exact funext fun ⟨a, b⟩ => Fintype.linearIndependent_iff.mp h2 (fun b' => A (a, b')) (ha a) b

/-- Exact Sylvester linear operator `(P, Q) ↦ P * Y + X * Q` on arc-supported matrix pairs. -/
def sylvesterOp {n : ℕ} (𝔽 : Type*) [Field 𝔽] (D : OrientedDigraph n)
    (X Y : Matrix (Fin n) (Fin n) 𝔽) :
    (arcSupportSubmodule 𝔽 D × arcSupportSubmodule 𝔽 D) →ₗ[𝔽]
      Matrix (Fin n) (Fin n) 𝔽 where
  toFun pq := pq.1.val * Y + X * pq.2.val
  map_add' pq1 pq2 := by simp [add_mul, mul_add]; abel
  map_smul' c pq := by simp [smul_add]

lemma sylvesterOp_mem_twoBall {n : ℕ} (𝔽 : Type*) [Field 𝔽] (D : OrientedDigraph n)
    (X Y : Matrix (Fin n) (Fin n) 𝔽)
    (hX : ∀ i j, i ≠ j → D.adj i j = false → X i j = 0)
    (hY : ∀ i j, i ≠ j → D.adj i j = false → Y i j = 0)
    (pq : arcSupportSubmodule 𝔽 D × arcSupportSubmodule 𝔽 D) :
    sylvesterOp 𝔽 D X Y pq ∈ twoBallSupportSubmodule 𝔽 D := by
  intro i j hij
  have h1 : (pq.1.val * Y) i j = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    by_cases ha : D.adj i k = false
    · simp [pq.1.property i k ha]
    · have hik : D.adj i k = true := Bool.eq_true_of_not_eq_false ha
      by_cases hkj : k = j
      · subst hkj
        have := (D.cumBall_two_eq_true_iff i k).mpr (Or.inl hik)
        rw [hij] at this; cases this
      · have haf : D.adj k j = false := Bool.eq_false_iff.mpr fun hkt => by
          have := (D.cumBall_two_eq_true_iff i j).mpr (Or.inr ⟨k, hik, j, hkt, rfl⟩)
          rw [hij] at this; cases this
        simp [hY k j hkj haf]
  have h2 : (X * pq.2.val) i j = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    by_cases ha : D.adj k j = false
    · simp [pq.2.property k j ha]
    · have hkj : D.adj k j = true := Bool.eq_true_of_not_eq_false ha
      by_cases hik : i = k
      · subst hik
        have := (D.cumBall_two_eq_true_iff i j).mpr (Or.inl hkj)
        rw [hij] at this; cases this
      · have haf : D.adj i k = false := Bool.eq_false_iff.mpr fun hit => by
          have := (D.cumBall_two_eq_true_iff i j).mpr (Or.inr ⟨k, hit, j, hkj, rfl⟩)
          rw [hij] at this; cases this
        simp [hX i k hik haf]
  change (pq.1.val * Y + X * pq.2.val) i j = 0
  simp [h1, h2]

private lemma mul_finrank_le_sylvester_ker_of_li {𝔽 : Type*} [Field 𝔽] {n d0 d1 dV : ℕ}
    (D : OrientedDigraph n) (S T : Finset (Fin n))
    (hST : ∀ i ∈ S, ∀ j ∈ T, D.adj i j = true)
    (X Y : Matrix (Fin n) (Fin n) 𝔽)
    (f0 : Fin d0 → Fin n → 𝔽) (f1 : Fin d1 → Fin n → 𝔽) (fV : Fin dV → Fin n → 𝔽)
    (hf0_supp : ∀ a i, i ∉ S → f0 a i = 0)
    (hf0_ker : ∀ a, X.mulVec (f0 a) = 0)
    (hf1_supp : ∀ a i, i ∉ S → f1 a i = 0)
    (hf1_Xsupp : ∀ a i, i ∉ S → (X.mulVec (f1 a)) i = 0)
    (hfV_supp : ∀ b j, j ∉ T → fV b j = 0)
    (hfV_Ysupp : ∀ b j, j ∉ T → (Y.vecMul (fV b)) j = 0)
    (hli0 : LinearIndependent 𝔽 f0)
    (hli1 : LinearIndependent 𝔽 (fun a => X.mulVec (f1 a)))
    (hliV : LinearIndependent 𝔽 fV) :
    d1 * dV + d0 * dV ≤ Module.finrank 𝔽 (LinearMap.ker (sylvesterOp 𝔽 D X Y)) := by
  have hmul_vmv : ∀ (u v : Fin n → 𝔽),
      X * Matrix.vecMulVec u v = Matrix.vecMulVec (X.mulVec u) v := fun u v => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hvmv_mul : ∀ (u v : Fin n → 𝔽),
      Matrix.vecMulVec u v * Y = Matrix.vecMulVec u (Y.vecMul v) := fun u v => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsupp_ST : ∀ (u v : Fin n → 𝔽),
      (∀ i, i ∉ S → u i = 0) → (∀ j, j ∉ T → v j = 0) →
      Matrix.vecMulVec u v ∈ arcSupportSubmodule 𝔽 D := fun u v hu hv i j hij => by
    simp only [Matrix.vecMulVec_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ T
      · have := hST i hi j hj; rw [hij] at this; cases this
      · simp [hv j hj]
    · simp [hu i hi]
  let mkZ1 : (Fin d1 × Fin dV → 𝔽) →ₗ[𝔽] Matrix (Fin n) (Fin n) 𝔽 :=
    { toFun := fun A => ∑ a, ∑ b, A (a, b) • Matrix.vecMulVec (f1 a) (fV b)
      map_add' := fun A1 A2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let mkZ0 : (Fin d0 × Fin dV → 𝔽) →ₗ[𝔽] Matrix (Fin n) (Fin n) 𝔽 :=
    { toFun := fun B => ∑ a, ∑ b, B (a, b) • Matrix.vecMulVec (f0 a) (fV b)
      map_add' := fun B1 B2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c B => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hXZ1_supp : ∀ A, X * mkZ1 A ∈ arcSupportSubmodule 𝔽 D := fun A => by
    change X * (∑ a, ∑ b, A (a, b) • Matrix.vecMulVec (f1 a) (fV b)) ∈ _
    simp_rw [Finset.mul_sum, Matrix.mul_smul, hmul_vmv]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hsupp_ST _ _ (hf1_Xsupp a) (hfV_supp b))
  have hZ1Y_supp : ∀ A, mkZ1 A * Y ∈ arcSupportSubmodule 𝔽 D := fun A => by
    change (∑ a, ∑ b, A (a, b) • Matrix.vecMulVec (f1 a) (fV b)) * Y ∈ _
    simp_rw [Finset.sum_mul, Matrix.smul_mul, hvmv_mul]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hsupp_ST _ _ (hf1_supp a) (hfV_Ysupp b))
  have hZ0_supp : ∀ B, mkZ0 B ∈ arcSupportSubmodule 𝔽 D := fun B => by
    change (∑ a, ∑ b, B (a, b) • Matrix.vecMulVec (f0 a) (fV b)) ∈ _
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (hsupp_ST _ _ (hf0_supp a) (hfV_supp b))
  have hXZ0_zero : ∀ B, X * mkZ0 B = 0 := fun B => by
    change X * (∑ a, ∑ b, B (a, b) • Matrix.vecMulVec (f0 a) (fV b)) = 0
    simp_rw [Finset.mul_sum, Matrix.mul_smul, hmul_vmv]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    ext x y; simp [hf0_ker a]
  let Ψ : ((Fin d1 × Fin dV → 𝔽) × (Fin d0 × Fin dV → 𝔽)) →ₗ[𝔽]
      LinearMap.ker (sylvesterOp 𝔽 D X Y) :=
    { toFun := fun AB =>
        ⟨(⟨X * mkZ1 AB.1, hXZ1_supp AB.1⟩,
          ⟨-(mkZ1 AB.1 * Y) + mkZ0 AB.2,
            Submodule.add_mem _ (Submodule.neg_mem _ (hZ1Y_supp AB.1)) (hZ0_supp AB.2)⟩), by
          change (X * mkZ1 AB.1) * Y + X * (-(mkZ1 AB.1 * Y) + mkZ0 AB.2) = 0
          rw [mul_add, mul_neg, hXZ0_zero AB.2, add_zero, Matrix.mul_assoc, add_neg_cancel]⟩
      map_add' := fun AB1 AB2 => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change X * mkZ1 (AB1.1 + AB2.1) = X * mkZ1 AB1.1 + X * mkZ1 AB2.1
          rw [map_add, mul_add]
        · change -(mkZ1 (AB1.1 + AB2.1) * Y) + mkZ0 (AB1.2 + AB2.2) =
            (-(mkZ1 AB1.1 * Y) + mkZ0 AB1.2) + (-(mkZ1 AB2.1 * Y) + mkZ0 AB2.2)
          rw [map_add, map_add, add_mul]; abel
      map_smul' := fun c AB => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change X * mkZ1 (c • AB.1) = c • (X * mkZ1 AB.1)
          rw [map_smul, Matrix.mul_smul]
        · change -(mkZ1 (c • AB.1) * Y) + mkZ0 (c • AB.2) =
            c • (-(mkZ1 AB.1 * Y) + mkZ0 AB.2)
          rw [map_smul, map_smul, Matrix.smul_mul, smul_add, smul_neg] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨A, B⟩ h0
    have hP0 : X * mkZ1 A = 0 := congrArg (fun x => x.val.1.val) h0
    have hQ0 : -(mkZ1 A * Y) + mkZ0 B = 0 := congrArg (fun x => x.val.2.val) h0
    have hA0 : A = 0 := outer_li_eq_zero _ _ hli1 hliV A fun i j => by
      have hij := congrFun (congrFun hP0 i) j
      change (X * ∑ a, ∑ b, A (a, b) • Matrix.vecMulVec (f1 a) (fV b)) i j = 0 at hij
      simp_rw [Finset.mul_sum, Matrix.mul_smul, hmul_vmv] at hij
      simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using hij
    have hZ1_0 : mkZ1 A = 0 := by rw [hA0, map_zero]
    rw [hZ1_0, zero_mul, neg_zero, zero_add] at hQ0
    have hB0 : B = 0 := outer_li_eq_zero _ _ hli0 hliV B fun i j => by
      have hij := congrFun (congrFun hQ0 i) j
      change (∑ a, ∑ b, B (a, b) • Matrix.vecMulVec (f0 a) (fV b)) i j = 0 at hij
      simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using hij
    exact Prod.ext hA0 hB0
  have hrank_le := LinearMap.finrank_le_finrank_of_injective hΨ_inj
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hrank_le
  exact hrank_le

private lemma exists_fin_li_of_submodule {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (W : Submodule 𝔽 (Fin n → 𝔽)) :
    ∃ f : Fin (Module.finrank 𝔽 W) → Fin n → 𝔽,
      (∀ i, f i ∈ W) ∧ LinearIndependent 𝔽 f := by
  let b := Module.finBasis 𝔽 W
  exact ⟨fun i => (b i).val, fun i => (b i).property,
    b.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective W))⟩

private lemma mul_finrank_le_sylvester_ker {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (D : OrientedDigraph n) (S T : Finset (Fin n))
    (hST : ∀ i ∈ S, ∀ j ∈ T, D.adj i j = true)
    (X Y : Matrix (Fin n) (Fin n) 𝔽)
    (U V : Submodule 𝔽 (Fin n → 𝔽))
    (hU : ∀ u ∈ U, (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∉ S → (X.mulVec u) i = 0))
    (hV : ∀ v ∈ V, (∀ j, j ∉ T → v j = 0) ∧ (∀ j, j ∉ T → (Y.vecMul v) j = 0)) :
    Module.finrank 𝔽 U * Module.finrank 𝔽 V ≤
      Module.finrank 𝔽 (LinearMap.ker (sylvesterOp 𝔽 D X Y)) := by
  let Uker : Submodule 𝔽 (Fin n → 𝔽) := U ⊓ LinearMap.ker X.mulVecLin
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Uker
  let Ucomp : Submodule 𝔽 (Fin n → 𝔽) := U ⊓ W
  have hinf : Uker ⊓ Ucomp = ⊥ := by
    ext x
    constructor
    · rintro ⟨hk, _, hw⟩
      have : x ∈ Uker ⊓ W := ⟨hk, hw⟩
      rwa [hW.inf_eq_bot] at this
    · intro hx; rw [(Submodule.mem_bot 𝔽).mp hx]; exact Submodule.zero_mem _
  have hsup : Uker ⊔ Ucomp = U := by
    rw [show Ucomp = W ⊓ U from inf_comm U W, ← sup_inf_assoc_of_le W (inf_le_left : Uker ≤ U),
      hW.sup_eq_top, top_inf_eq]
  have hd_sum : Module.finrank 𝔽 Uker + Module.finrank 𝔽 Ucomp = Module.finrank 𝔽 U := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Uker Ucomp
    rw [hsup, hinf, finrank_bot, add_zero] at h
    exact h.symm
  obtain ⟨f0, hf0_mem, hli0⟩ := exists_fin_li_of_submodule Uker
  obtain ⟨f1, hf1_mem, hli1_raw⟩ := exists_fin_li_of_submodule Ucomp
  obtain ⟨fV, hfV_mem, hliV⟩ := exists_fin_li_of_submodule V
  have hli1 : LinearIndependent 𝔽 (fun a => X.mulVec (f1 a)) :=
    Fintype.linearIndependent_iff.mpr fun c hc => by
      let u : Fin n → 𝔽 := ∑ a, c a • f1 a
      have hu_U : u ∈ U := Submodule.sum_mem U fun a _ =>
        Submodule.smul_mem U _ (hf1_mem a).1
      have hu_W : u ∈ W := Submodule.sum_mem W fun a _ =>
        Submodule.smul_mem W _ (hf1_mem a).2
      have hu_ker : u ∈ LinearMap.ker X.mulVecLin := by
        change X.mulVec u = 0
        dsimp only [u]
        rw [Matrix.mulVec_sum]
        simpa only [Matrix.mulVec_smul] using hc
      have hu_bot : u ∈ Uker ⊓ Ucomp := ⟨⟨hu_U, hu_ker⟩, ⟨hu_U, hu_W⟩⟩
      rw [hinf, Submodule.mem_bot] at hu_bot
      exact Fintype.linearIndependent_iff.mp hli1_raw c hu_bot
  have hbound := mul_finrank_le_sylvester_ker_of_li D S T hST X Y f0 f1 fV
    (fun a => (hU _ (hf0_mem a).1).1)
    (fun a => (hf0_mem a).2)
    (fun a => (hU _ (hf1_mem a).1).1)
    (fun a => (hU _ (hf1_mem a).1).2)
    (fun b => (hV _ (hfV_mem b)).1)
    (fun b => (hV _ (hfV_mem b)).2)
    hli0 hli1 hliV
  have hdim_eq :
      Module.finrank 𝔽 Ucomp * Module.finrank 𝔽 V +
      Module.finrank 𝔽 Uker * Module.finrank 𝔽 V =
      Module.finrank 𝔽 U * Module.finrank 𝔽 V := by
    rw [← add_mul, add_comm (Module.finrank 𝔽 Ucomp), hd_sum]
  calc Module.finrank 𝔽 U * Module.finrank 𝔽 V
      = Module.finrank 𝔽 Ucomp * Module.finrank 𝔽 V +
          Module.finrank 𝔽 Uker * Module.finrank 𝔽 V := hdim_eq.symm
    _ ≤ Module.finrank 𝔽 (LinearMap.ker (sylvesterOp 𝔽 D X Y)) := hbound

/-- **Sharp Rectangle Moment-Preservation Obstruction (`Astra B §6.1`, Eq. `(9)`):**
    Over ANY field `𝔽` and ANY `OrientedDigraph n`, given disjoint nonempty `S, T` with
    `S × T ⊆ A(D)`, `U₀ = I(S) \ S`, `V₀ = O(T) \ T`, matrices `X, Y` supported on `diag ∪ A(D)`,
    and a `p × n` matrix `C` of rank `p` on `S ∪ U₀` satisfying `C X e_j = λ_j C e_j` (`j ∈ S`),
    if `|U₀| < p` and `|V₀| < |T|`, then
    `(p - |U₀|) * (|T| - |V₀|) ≤ finrank ker (sylvesterOp 𝔽 D X Y)`. -/
theorem rectangle_moment_preservation_kernel_bound
    {𝔽 : Type*} [Field 𝔽] {n p : ℕ} (D : OrientedDigraph n)
    (S T : Finset (Fin n)) (_hS_ne : S.Nonempty) (_hT_ne : T.Nonempty)
    (_hdisj : Disjoint S T)
    (hST : ∀ i ∈ S, ∀ j ∈ T, D.adj i j = true)
    (X Y : Matrix (Fin n) (Fin n) 𝔽)
    (hX : ∀ i j, i ≠ j → D.adj i j = false → X i j = 0)
    (hY : ∀ i j, i ≠ j → D.adj i j = false → Y i j = 0)
    (C : Matrix (Fin p) (Fin n) 𝔽)
    (lam : Fin n → 𝔽)
    (hCrank :
      let U₀ := S.biUnion D.inNbrs \ S
      Module.finrank 𝔽
        (LinearMap.range
          (C.submatrix id (fun k : (S ∪ U₀ : Finset (Fin n)) => k.val)).mulVecLin) = p)
    (hCmom : ∀ j ∈ S, C.mulVec (X.mulVec (Pi.single j 1)) = lam j • C.mulVec (Pi.single j 1))
    (hUp : (S.biUnion D.inNbrs \ S).card < p)
    (_hVT : (T.biUnion D.outNbrs \ T).card < T.card) :
    (p - (S.biUnion D.inNbrs \ S).card) * (T.card - (T.biUnion D.outNbrs \ T).card) ≤
      Module.finrank 𝔽 (LinearMap.ker (sylvesterOp 𝔽 D X Y)) := by
  classical
  let U₀ : Finset (Fin n) := S.biUnion D.inNbrs \ S
  let V₀ : Finset (Fin n) := T.biUnion D.outNbrs \ T
  let suppS : Submodule 𝔽 (Fin n → 𝔽) :=
    { carrier := {u | ∀ i, i ∉ S → u i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      smul_mem' := fun c _ ha i hi => by simp [ha i hi] }
  let suppT : Submodule 𝔽 (Fin n → 𝔽) :=
    { carrier := {v | ∀ j, j ∉ T → v j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
      smul_mem' := fun c _ ha j hj => by simp [ha j hj] }
  let U : Submodule 𝔽 (Fin n → 𝔽) :=
    { carrier := {u | (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∉ S → (X.mulVec u) i = 0)}
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
      add_mem' := fun ha hb =>
        ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi],
         fun i hi => by rw [Matrix.mulVec_add]; simp [ha.2 i hi, hb.2 i hi]⟩
      smul_mem' := fun c _ ha =>
        ⟨fun i hi => by simp [ha.1 i hi],
         fun i hi => by rw [Matrix.mulVec_smul]; simp [ha.2 i hi]⟩ }
  let V : Submodule 𝔽 (Fin n → 𝔽) :=
    { carrier := {v | (∀ j, j ∉ T → v j = 0) ∧ (∀ j, j ∉ T → (Y.vecMul v) j = 0)}
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
      add_mem' := fun ha hb =>
        ⟨fun j hj => by simp [ha.1 j hj, hb.1 j hj],
         fun j hj => by rw [Matrix.add_vecMul]; simp [ha.2 j hj, hb.2 j hj]⟩
      smul_mem' := fun c _ ha =>
        ⟨fun j hj => by simp [ha.1 j hj],
         fun j hj => by rw [Matrix.smul_vecMul]; simp [ha.2 j hj]⟩ }
  -- Step 1: `finrank suppS = S.card` and `finrank suppT = T.card`.
  have hfin_supp : ∀ R : Finset (Fin n),
      Module.finrank 𝔽
        ({ carrier := {u : Fin n → 𝔽 | ∀ i, i ∉ R → u i = 0}
           zero_mem' := fun _ _ => rfl
           add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
           smul_mem' := fun c _ ha i hi => by simp [ha i hi] } : Submodule 𝔽 (Fin n → 𝔽)) =
      R.card := fun R => by
    let SR : Submodule 𝔽 (Fin n → 𝔽) :=
      { carrier := {u | ∀ i, i ∉ R → u i = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
        smul_mem' := fun c _ ha i hi => by simp [ha i hi] }
    let e : SR ≃ₗ[𝔽] (R → 𝔽) :=
      { toFun := fun u i => u.val i.val
        invFun := fun f => ⟨fun i => if h : i ∈ R then f ⟨i, h⟩ else 0,
          fun i hi => by simp [hi]⟩
        left_inv := fun u => Subtype.ext <| funext fun i => by
          by_cases h : i ∈ R <;> simp [h, u.property i]
        right_inv := fun f => funext fun i => by simp [i.property]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]
  have hfinS : Module.finrank 𝔽 suppS = S.card := hfin_supp S
  have hfinT : Module.finrank 𝔽 suppT = T.card := hfin_supp T
  -- Step 2: `p - U₀.card ≤ finrank U`.
  let M : Matrix (Fin n) (Fin n) 𝔽 := X - Matrix.diagonal lam
  have hM_supp : ∀ u ∈ suppS, ∀ i, i ∉ S ∪ U₀ → (M.mulVec u) i = 0 := fun u hu i hi => by
    have hiS : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
    have hiU : i ∉ U₀ := fun h => hi (Finset.mem_union_right _ h)
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S
    · have hne : i ≠ j := fun heq => hiS (heq ▸ hj)
      have ha : D.adj i j = false := Bool.eq_false_iff.mpr fun ht =>
        hiU (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩, hiS⟩)
      simp [M, hX i j hne ha, hne]
    · simp [hu j hj]
  have hCM_zero : ∀ u ∈ suppS, C.mulVec (M.mulVec u) = 0 := fun u hu => by
    have hdecomp : u = ∑ j ∈ S, u j • Pi.single j (1 : 𝔽) := funext fun i => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hu i hi]
    rw [hdecomp, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hdiag : (Matrix.diagonal lam).mulVec (Pi.single j (1 : 𝔽)) = lam j • Pi.single j 1 :=
      funext fun i => by
        by_cases hij : i = j <;> simp [Matrix.mulVec_diagonal, hij]
    have hMj : M.mulVec (Pi.single j 1) = X.mulVec (Pi.single j 1) - lam j • Pi.single j 1 := by
      dsimp only [M]; rw [Matrix.sub_mulVec, hdiag]
    rw [hMj, Matrix.mulVec_sub, Matrix.mulVec_smul, hCmom j hj, sub_self, smul_zero]
  let Csub : Matrix (Fin p) (S ∪ U₀ : Finset (Fin n)) 𝔽 :=
    C.submatrix id (fun k => k.val)
  let φ : suppS →ₗ[𝔽] ((S ∪ U₀ : Finset (Fin n)) → 𝔽) :=
    { toFun := fun u k => (M.mulVec u.val) k.val
      map_add' := fun u1 u2 => funext fun k => by
        change (M.mulVec (u1.val + u2.val)) k.val = _
        rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c u => funext fun k => by
        change (M.mulVec (c • u.val)) k.val = _
        rw [Matrix.mulVec_smul]; rfl }
  have hφ_kerC : LinearMap.range φ ≤ LinearMap.ker Csub.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine funext fun r => ?_
    have h0 := congrFun (hCM_zero u.val u.property) r
    change ∑ k : (S ∪ U₀ : Finset (Fin n)), C r k.val * (M.mulVec u.val) k.val = 0
    change ∑ i : Fin n, C r i * (M.mulVec u.val) i = 0 at h0
    rw [← h0, Finset.sum_coe_sort (S ∪ U₀) (fun i => C r i * (M.mulVec u.val) i)]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp [hM_supp u.val u.property i hi]
  let π : ((S ∪ U₀ : Finset (Fin n)) → 𝔽) →ₗ[𝔽] (U₀ → 𝔽) :=
    { toFun := fun w k => w ⟨k.val, Finset.mem_union_right _ k.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hU_eq : ∀ u : suppS, u ∈ LinearMap.ker (π.comp φ) ↔ u.val ∈ U := fun u => by
    constructor
    · intro hk
      refine ⟨u.property, fun i hiS => ?_⟩
      by_cases hiU : i ∈ U₀
      · have h0 := congrFun hk ⟨i, hiU⟩
        change (M.mulVec u.val) i = 0 at h0
        have hdiag0 : ((Matrix.diagonal lam).mulVec u.val) i = 0 := by
          simp [Matrix.mulVec_diagonal, u.property i hiS]
        dsimp only [M] at h0; rw [Matrix.sub_mulVec] at h0
        simpa [hdiag0] using h0
      · have h0 := hM_supp u.val u.property i (by
          simp only [Finset.mem_union]; tauto)
        have hdiag0 : ((Matrix.diagonal lam).mulVec u.val) i = 0 := by
          simp [Matrix.mulVec_diagonal, u.property i hiS]
        dsimp only [M] at h0; rw [Matrix.sub_mulVec] at h0
        simpa [hdiag0] using h0
    · intro hu
      refine funext fun k => ?_
      have hkS : k.val ∉ S := (Finset.mem_sdiff.mp k.property).2
      change (M.mulVec u.val) k.val = 0
      dsimp only [M]; rw [Matrix.sub_mulVec]
      simp [hu.2 k.val hkS, Matrix.mulVec_diagonal, u.property k.val hkS]
  have hfinU_eq : Module.finrank 𝔽 (LinearMap.ker (π.comp φ)) = Module.finrank 𝔽 U := by
    let e : LinearMap.ker (π.comp φ) ≃ₗ[𝔽] U :=
      { toFun := fun x => ⟨x.val.val, (hU_eq x.val).mp x.property⟩
        invFun := fun u => ⟨⟨u.val, u.property.1⟩, (hU_eq ⟨u.val, u.property.1⟩).mpr u.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearEquiv.finrank_eq e
  have hkerC_rn := LinearMap.finrank_range_add_finrank_ker Csub.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe,
    Finset.card_union_of_disjoint Finset.disjoint_sdiff] at hkerC_rn
  have hrange_C : Module.finrank 𝔽 (LinearMap.range Csub.mulVecLin) = p := hCrank
  have hkerC_eq : Module.finrank 𝔽 (LinearMap.ker Csub.mulVecLin) = S.card + U₀.card - p := by
    have hU0_eq : (S.biUnion D.inNbrs \ S).card = U₀.card := rfl
    omega
  have hφ_le : Module.finrank 𝔽 (LinearMap.range φ) ≤ S.card + U₀.card - p := by
    have := Submodule.finrank_mono hφ_kerC
    omega
  have hcomp_le : Module.finrank 𝔽 (LinearMap.range (π.comp φ)) ≤
      Module.finrank 𝔽 (LinearMap.range φ) := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le π (LinearMap.range φ)
  have hπφ_rn := LinearMap.finrank_range_add_finrank_ker (π.comp φ)
  rw [hfinS, hfinU_eq] at hπφ_rn
  have hp_le : p ≤ S.card + U₀.card := by
    have hU0_eq : (S.biUnion D.inNbrs \ S).card = U₀.card := rfl
    omega
  have hU_ge : p - U₀.card ≤ Module.finrank 𝔽 U := by omega
  -- Step 3: `T.card - V₀.card ≤ finrank V`.
  let ψ : suppT →ₗ[𝔽] (V₀ → 𝔽) :=
    { toFun := fun v k => (Y.vecMul v.val) k.val
      map_add' := fun v1 v2 => funext fun k => by
        change (Y.vecMul (v1.val + v2.val)) k.val = _
        rw [Matrix.add_vecMul]; rfl
      map_smul' := fun c v => funext fun k => by
        change (Y.vecMul (c • v.val)) k.val = _
        rw [Matrix.smul_vecMul]; rfl }
  have hV_eq : ∀ v : suppT, v ∈ LinearMap.ker ψ ↔ v.val ∈ V := fun v => by
    constructor
    · intro hk
      refine ⟨v.property, fun j hjT => ?_⟩
      by_cases hjV : j ∈ V₀
      · exact congrFun hk ⟨j, hjV⟩
      · simp only [Matrix.vecMul, dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ T
        · have hne : i ≠ j := fun heq => hjT (heq ▸ hi)
          have ha : D.adj i j = false := Bool.eq_false_iff.mpr fun ht =>
            hjV (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
              ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩, hjT⟩)
          simp [hY i j hne ha]
        · simp [v.property i hi]
    · intro hv
      refine funext fun k => ?_
      exact hv.2 k.val (Finset.mem_sdiff.mp k.property).2
  have hfinV_eq : Module.finrank 𝔽 (LinearMap.ker ψ) = Module.finrank 𝔽 V := by
    let e : LinearMap.ker ψ ≃ₗ[𝔽] V :=
      { toFun := fun x => ⟨x.val.val, (hV_eq x.val).mp x.property⟩
        invFun := fun v => ⟨⟨v.val, v.property.1⟩, (hV_eq ⟨v.val, v.property.1⟩).mpr v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearEquiv.finrank_eq e
  have hψ_rn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hfinT, hfinV_eq] at hψ_rn
  have hψ_le : Module.finrank 𝔽 (LinearMap.range ψ) ≤ V₀.card := by
    have := Submodule.finrank_le (LinearMap.range ψ)
    rwa [Module.finrank_pi, Fintype.card_coe] at this
  have hV_ge : T.card - V₀.card ≤ Module.finrank 𝔽 V := by omega
  -- Step 4: Tensor product `(U_comp ⊗ V) ⊕ (U_ker ⊗ V)` embeds injectively into `ker (sylvesterOp)`.
  calc (p - U₀.card) * (T.card - V₀.card)
      ≤ Module.finrank 𝔽 U * Module.finrank 𝔽 V := Nat.mul_le_mul hU_ge hV_ge
    _ ≤ Module.finrank 𝔽 (LinearMap.ker (sylvesterOp 𝔽 D X Y)) :=
        mul_finrank_le_sylvester_ker D S T hST X Y U V (fun _ h => h) (fun _ h => h)

end DATG.Capstone
