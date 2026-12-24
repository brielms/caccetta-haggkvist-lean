/-
  LeanCH/DATG/HodgeAndFredholm.lean
  §§5.1–5.5: Minimal weighted CE bridges, sharp cubic walls, universal resolvent accretivity, and trace/gap identities.
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.Core

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5. Minimal Open-Goal Bridges & Universal `(1/3, 3/8)` Wall Engines
    ========================================================================== -/

/-- Second out-neighborhood `O_i^{(2)}` of `i`: vertices at directed distance `2` from `i`
    that are neither `i`, nor in `outNbrs i`, nor in `inNbrs i`. -/
def OrientedDigraph.secondOutNbrs {n : ℕ} (D : OrientedDigraph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k =>
    k ≠ i ∧ k ∉ D.outNbrs i ∧ k ∉ D.inNbrs i ∧ ∃ u ∈ D.outNbrs i, D.adj u k = true

/-- A finite weighted CH(3) counterexample: positive weights summing to `< 1` on a
    triangle-free oriented digraph satisfying `p_i + 3 ∑_{j ∈ O_i} p_j ≥ 1` everywhere. -/
def WeightedCH3CE (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  0 < n ∧ ¬D.hasDirectedTriangle ∧ (∀ i : Fin n, 0 < p i) ∧
  (∀ i : Fin n, 1 ≤ p i + 3 * ∑ j ∈ D.outNbrs i, p j) ∧
  (∑ i : Fin n, p i < 1)

/-- A vertex-minimal finite weighted CH(3) counterexample. -/
def MinimalWeightedCH3CE (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  WeightedCH3CE n D p ∧
  ∀ (m : ℕ), m < n → ∀ (D' : OrientedDigraph m) (q : Fin m → ℝ), ¬WeightedCH3CE m D' q

/-- **Open-Goal Bridge A1:** Eliminating all `MinimalWeightedCH3CE` implies `LiteralCH3`. -/
theorem no_minimal_weighted_CE_implies_literal_CH3
    (hnone : ∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ), ¬MinimalWeightedCH3CE n D p) :
    LiteralCH3 := by
  classical
  intro n hn D hdeg
  by_contra hnt
  have hce : WeightedCH3CE n D (fun _ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    refine ⟨hn, hnt, fun _ => div_pos one_pos hden, fun i => ?_, ?_⟩
    · simp only [Finset.sum_const, nsmul_eq_mul]
      change (1 : ℝ) ≤ 1 / ((n : ℝ) + 1) + 3 * ((D.outDeg i : ℝ) * (1 / ((n : ℝ) + 1)))
      rw [show 1 / ((n : ℝ) + 1) + 3 * ((D.outDeg i : ℝ) * (1 / ((n : ℝ) + 1))) =
          (1 + 3 * (D.outDeg i : ℝ)) / ((n : ℝ) + 1) by ring, one_le_div hden]
      have : (n : ℝ) ≤ 3 * (D.outDeg i : ℝ) := by exact_mod_cast hdeg i
      linarith
    · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_lt_one hden]; linarith
  have hex : ∃ m : ℕ, ∃ (D' : OrientedDigraph m) (q : Fin m → ℝ), WeightedCH3CE m D' q :=
    ⟨n, D, _, hce⟩
  let m0 := Nat.find hex
  obtain ⟨D0, q0, h0⟩ := Nat.find_spec hex
  have hmin : MinimalWeightedCH3CE m0 D0 q0 :=
    ⟨h0, fun m hm D' q hce' => Nat.find_min hex hm ⟨D', q, hce'⟩⟩
  exact hnone m0 D0 q0 hmin

/-- **Wall Engine A2:** Every `MinimalWeightedCH3CE` satisfies:
    (a) `1 ≤ p(O_i) + 3 p(O_i^{(2)})` for every vertex `i`, and
    (b) `8 / 9 < ∑ i, p i` unconditionally. -/
theorem minimal_weighted_CE_second_nbr_and_eight_ninths
    {n : ℕ} {D : OrientedDigraph n} {p : Fin n → ℝ}
    (hmin : MinimalWeightedCH3CE n D p) :
    (∀ i : Fin n, 1 ≤ (∑ j ∈ D.outNbrs i, p j) + 3 * (∑ k ∈ D.secondOutNbrs i, p k)) ∧
    8 / 9 < ∑ i : Fin n, p i := by
  obtain ⟨⟨hn, hnt, hp, hrow, hP_lt⟩, hno_smaller⟩ := hmin
  have hPO_pos : ∀ i : Fin n, 0 < ∑ j ∈ D.outNbrs i, p j := fun i => by
    have hne : (D.outNbrs i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := hrow i; rw [hempty, Finset.sum_empty, mul_zero, add_zero] at h1
      have h2 : p i ≤ ∑ j : Fin n, p j :=
        Finset.single_le_sum (fun j _ => le_of_lt (hp j)) (Finset.mem_univ i)
      linarith
    exact Finset.sum_pos (fun j _ => hp j) hne
  have hsec : ∀ i : Fin n, 1 ≤ (∑ j ∈ D.outNbrs i, p j) + 3 * (∑ k ∈ D.secondOutNbrs i, p k) := by
    intro i
    let Oi := D.outNbrs i
    let m := Oi.card
    have hm_pos : 0 < m := Finset.card_pos.mpr (by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := hPO_pos i; dsimp [Oi] at hempty; rw [hempty, Finset.sum_empty] at h1; linarith)
    have hm_lt : m < n := by
      have hnot : i ∉ Oi := fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl i] at this; cases this
      have hlt : Oi.card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => hnot (heq ▸ Finset.mem_univ i)⟩)
      simpa [m] using hlt
    let e : Fin m ≃ {x // x ∈ Oi} := (Oi.equivFin).symm
    let D' : OrientedDigraph m :=
      { adj := fun u v => D.adj (e u).1 (e v).1
        irrefl := fun u => D.irrefl (e u).1
        antisymm := fun u v huv => D.antisymm (e u).1 (e v).1 huv }
    have hD'_nt : ¬D'.hasDirectedTriangle := fun ⟨u, v, w, h1, h2, h3⟩ =>
      hnt ⟨(e u).1, (e v).1, (e w).1, h1, h2, h3⟩
    have hPO_eq : ∑ j ∈ Oi, p j = ∑ u : Fin m, p (e u).1 := by
      rw [← Finset.sum_coe_sort Oi p]
      exact (Equiv.sum_comp e (fun x : {x // x ∈ Oi} => p x.1)).symm
    -- Minimality forces some `j ∈ Oi` with `p j + 3 * ∑ k ∈ O_j ∩ Oi, p k ≤ p(Oi)`.
    have hex_j : ∃ j ∈ Oi, p j + 3 * ∑ k ∈ D.outNbrs j ∩ Oi, p k ≤ ∑ u ∈ Oi, p u := by
      by_contra hall; push Not at hall
      let f (u : Fin m) : ℝ := (p (e u).1 + 3 * ∑ v ∈ D'.outNbrs u, p (e v).1) / ∑ u ∈ Oi, p u
      have hf_gt : ∀ u : Fin m, 1 < f u := fun u => by
        dsimp [f]; rw [one_lt_div (hPO_pos i)]
        have hsum_eq : ∑ v ∈ D'.outNbrs u, p (e v).1 = ∑ k ∈ D.outNbrs (e u).1 ∩ Oi, p k := by
          refine Finset.sum_bij (fun v _ => (e v).1)
            (fun v hv => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hv).2⟩, (e v).2⟩)
            (fun v1 _ v2 _ heq => e.injective (Subtype.ext heq))
            (fun k hk => by
              have ⟨hk1, hk2⟩ := Finset.mem_inter.mp hk
              exact ⟨e.symm ⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change D.adj (e u).1 (e (e.symm ⟨k, hk2⟩)).1 = true
                rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hk1).2⟩,
                congrArg Subtype.val (e.apply_symm_apply ⟨k, hk2⟩)⟩)
            (fun _ _ => rfl)
        rw [hsum_eq]; exact hall (e u).1 (e u).2
      let M : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm_pos)) f
      have hM_gt : 1 < M := (Finset.lt_inf'_iff _).mpr fun u _ => hf_gt u
      have hM_pos : 0 < M := by linarith
      let q : Fin m → ℝ := fun u => p (e u).1 / (M * ∑ x ∈ Oi, p x)
      have hce' : WeightedCH3CE m D' q := by
        refine ⟨hm_pos, hD'_nt, fun u => div_pos (hp _) (mul_pos hM_pos (hPO_pos i)), fun u => ?_, ?_⟩
        · dsimp [q]
          have hle_f : M ≤ f u := Finset.inf'_le f (Finset.mem_univ u)
          have h1 : M * ∑ x ∈ Oi, p x ≤ p (e u).1 + 3 * ∑ v ∈ D'.outNbrs u, p (e v).1 := by
            have := (le_div_iff₀ (hPO_pos i)).mp hle_f; linarith
          calc (1 : ℝ) ≤ (p (e u).1 + 3 * ∑ v ∈ D'.outNbrs u, p (e v).1) / (M * ∑ x ∈ Oi, p x) :=
                  (one_le_div (mul_pos hM_pos (hPO_pos i))).mpr h1
            _ = p (e u).1 / (M * ∑ x ∈ Oi, p x) + 3 * ∑ v ∈ D'.outNbrs u, p (e v).1 / (M * ∑ x ∈ Oi, p x) := by
                  rw [add_div, mul_div_assoc, ← Finset.sum_div]
        · dsimp [q]; rw [← Finset.sum_div, ← hPO_eq, div_lt_one (mul_pos hM_pos (hPO_pos i))]
          nlinarith [hM_gt, hPO_pos i]
      exact hno_smaller m hm_lt D' q hce'
    obtain ⟨j, hj_Oi, hj_le⟩ := hex_j
    have hsub : D.outNbrs j ⊆ (D.outNbrs j ∩ Oi) ∪ D.secondOutNbrs i := by
      intro k hk
      by_cases hk_Oi : k ∈ Oi
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, hk_Oi⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hk_Oi, ?_, j, hj_Oi, (Finset.mem_filter.mp hk).2⟩)
        · intro heq; rw [heq] at hk
          have h1 := (Finset.mem_filter.mp hj_Oi).2
          have h2 := (Finset.mem_filter.mp hk).2
          rw [D.antisymm i j h1] at h2; cases h2
        · intro hk_I
          exact hnt ⟨i, j, k, (Finset.mem_filter.mp hj_Oi).2,
            (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hk_I).2⟩
    have hsum_le : ∑ k ∈ D.outNbrs j, p k ≤
        (∑ k ∈ D.outNbrs j ∩ Oi, p k) + (∑ k ∈ D.secondOutNbrs i, p k) := by
      have hdisj : Disjoint (D.outNbrs j ∩ Oi) (D.secondOutNbrs i) :=
        Finset.disjoint_left.mpr fun k h1 h2 =>
          (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_inter.mp h1).2
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => le_of_lt (hp k)
    linarith [hrow j, hj_le, hsum_le]
  have hP_gt : 8 / 9 < ∑ i : Fin n, p i := by
    let P := ∑ i : Fin n, p i
    let O (i : Fin n) : ℝ := ∑ j ∈ D.outNbrs i, p j
    let I (i : Fin n) : ℝ := ∑ j ∈ D.inNbrs i, p j
    let S (i : Fin n) : ℝ := ∑ k ∈ D.secondOutNbrs i, p k
    have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hp i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    have hpart : ∀ i : Fin n, p i + O i + I i + S i ≤ P := fun i => by
      have hdiO : i ∉ D.outNbrs i := fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl i] at this; cases this
      have hdiI : i ∉ D.inNbrs i := fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl i] at this; cases this
      have hOI : Disjoint (D.outNbrs i) (D.inNbrs i) := Finset.disjoint_left.mpr fun k h1 h2 => by
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [D.antisymm i k a1] at a2; cases a2
      have hS_disj : Disjoint (insert i (D.outNbrs i ∪ D.inNbrs i)) (D.secondOutNbrs i) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have ⟨hni, hnO, hnI, _⟩ := (Finset.mem_filter.mp h2).2
          simp only [Finset.mem_insert, Finset.mem_union] at h1
          rcases h1 with rfl | hO | hI
          · exact hni rfl
          · exact hnO hO
          · exact hnI hI
      have hle := Finset.sum_le_univ_sum_of_nonneg (s := insert i (D.outNbrs i ∪ D.inNbrs i) ∪ D.secondOutNbrs i)
        fun j => le_of_lt (hp j)
      rw [Finset.sum_union hS_disj, Finset.sum_insert (by simp [hdiO, hdiI]),
          Finset.sum_union hOI] at hle
      dsimp [P, O, I, S]; linarith
    have hIO_eq : ∑ i : Fin n, p i * I i = ∑ i : Fin n, p i * O i := by
      have h1 : ∀ (f : Fin n → Fin n → Bool),
          ∑ i : Fin n, p i * ∑ j ∈ Finset.univ.filter (fun j => f i j = true), p j =
          ∑ i : Fin n, ∑ j : Fin n, if f i j = true then p i * p j else 0 := fun f =>
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      dsimp [I, O, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
      rw [h1 (fun i j => D.adj j i), h1 (fun i j => D.adj i j), Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    have hrow_sum : P ≤ (∑ i : Fin n, p i ^ 2) + 3 * ∑ i : Fin n, p i * O i := by
      calc P = ∑ i : Fin n, p i * 1 := (Finset.sum_congr rfl fun _ _ => mul_one _).symm
        _ ≤ ∑ i : Fin n, p i * (p i + 3 * O i) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (le_of_lt (hp i))
        _ = (∑ i : Fin n, p i ^ 2) + 3 * ∑ i : Fin n, p i * O i := by
              have hexp : ∀ i : Fin n, p i * (p i + 3 * O i) = p i ^ 2 + 3 * (p i * O i) := fun _ => by ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsec_sum : 3 * (∑ i : Fin n, p i ^ 2) + 5 * (∑ i : Fin n, p i * O i) + P ≤ 3 * P ^ 2 := by
      have hpt : ∀ i : Fin n, 3 * p i + 2 * O i + 3 * I i + 1 ≤ 3 * P := fun i => by
        linarith [hpart i, hsec i]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt i) (le_of_lt (hp i))
      have hl : ∑ i : Fin n, p i * (3 * p i + 2 * O i + 3 * I i + 1) =
          3 * (∑ i, p i ^ 2) + 2 * (∑ i, p i * O i) + 3 * (∑ i, p i * I i) + P := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        congr 1; congr 1
        · congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hr : ∑ i : Fin n, p i * (3 * P) = 3 * P ^ 2 := by
        rw [← Finset.sum_mul]; dsimp [P]; ring
      rw [hl, hr, hIO_eq] at hs; linarith
    have hS2_pos : 0 < ∑ i : Fin n, p i ^ 2 :=
      Finset.sum_pos (fun i _ => sq_pos_of_pos (hp i)) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    nlinarith [hrow_sum, hsec_sum, hS2_pos, hP_pos]
  exact ⟨hsec, hP_gt⟩

/-- **Open-Goal Bridge A3:** Nonnegative weighted second-out-neighborhood dominance
    `∑ w_i (p(O_i^{(2)}) + p(I_i) - 2 p(O_i)) ≥ 0` on every `MinimalWeightedCH3CE` closes `LiteralCH3`. -/
theorem weighted_second_nbr_closes_literal_CH3
    (hdom : ∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ), MinimalWeightedCH3CE n D p →
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (0 < ∑ i, w i) ∧
        0 ≤ ∑ i : Fin n, w i *
          ((∑ k ∈ D.secondOutNbrs i, p k) + (∑ j ∈ D.inNbrs i, p j) -
            2 * (∑ j ∈ D.outNbrs i, p j))) :
    LiteralCH3 := by
  refine no_minimal_weighted_CE_implies_literal_CH3 fun n D p hmin => ?_
  have ⟨⟨_, _, hp, hrow, hP_lt⟩, _⟩ := hmin
  obtain ⟨w, hw_nn, hw_pos, hw_ge⟩ := hdom n D p hmin
  have hpt : ∀ i : Fin n,
      (∑ k ∈ D.secondOutNbrs i, p k) + (∑ j ∈ D.inNbrs i, p j) - 2 * (∑ j ∈ D.outNbrs i, p j) ≤
      (∑ j : Fin n, p j) - 1 := fun i => by
    have hdiO : i ∉ D.outNbrs i := fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [D.irrefl i] at this; cases this
    have hdiI : i ∉ D.inNbrs i := fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [D.irrefl i] at this; cases this
    have hOI : Disjoint (D.outNbrs i) (D.inNbrs i) := Finset.disjoint_left.mpr fun k h1 h2 => by
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
      rw [D.antisymm i k a1] at a2; cases a2
    have hS_disj : Disjoint (insert i (D.outNbrs i ∪ D.inNbrs i)) (D.secondOutNbrs i) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have ⟨hni, hnO, hnI, _⟩ := (Finset.mem_filter.mp h2).2
        simp only [Finset.mem_insert, Finset.mem_union] at h1
        rcases h1 with rfl | hO | hI
        · exact hni rfl
        · exact hnO hO
        · exact hnI hI
    have hle := Finset.sum_le_univ_sum_of_nonneg (s := insert i (D.outNbrs i ∪ D.inNbrs i) ∪ D.secondOutNbrs i)
      fun j => le_of_lt (hp j)
    rw [Finset.sum_union hS_disj, Finset.sum_insert (by simp [hdiO, hdiI]),
        Finset.sum_union hOI] at hle
    linarith [hle, hrow i]
  have hup : ∑ i : Fin n, w i *
      ((∑ k ∈ D.secondOutNbrs i, p k) + (∑ j ∈ D.inNbrs i, p j) - 2 * (∑ j ∈ D.outNbrs i, p j)) ≤
      (∑ i : Fin n, w i) * ((∑ j : Fin n, p j) - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw_nn i)
  have hneg : (∑ i : Fin n, w i) * ((∑ j : Fin n, p j) - 1) < 0 :=
    mul_neg_of_pos_of_neg hw_pos (by linarith)
  linarith

/-- **Open-Goal Bridge A4 (`w = p` specialization):** If every `MinimalWeightedCH3CE` satisfies
    `∑ p_i p(O_i) ≤ ∑ p_i p(O_i^{(2)})`, then `LiteralCH3` holds. -/
theorem p_weighted_second_nbr_closes_literal_CH3
    (hdom : ∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ), MinimalWeightedCH3CE n D p →
      ∑ i : Fin n, p i * (∑ j ∈ D.outNbrs i, p j) ≤
      ∑ i : Fin n, p i * (∑ k ∈ D.secondOutNbrs i, p k)) :
    LiteralCH3 := by
  refine weighted_second_nbr_closes_literal_CH3 fun n D p hmin => ?_
  have ⟨⟨hn, _, hp, _, _⟩, _⟩ := hmin
  have hIO_eq : ∑ i : Fin n, p i * (∑ j ∈ D.inNbrs i, p j) =
      ∑ i : Fin n, p i * (∑ j ∈ D.outNbrs i, p j) := by
    have h1 : ∀ (f : Fin n → Fin n → Bool),
        ∑ i : Fin n, p i * ∑ j ∈ Finset.univ.filter (fun j => f i j = true), p j =
        ∑ i : Fin n, ∑ j : Fin n, if f i j = true then p i * p j else 0 := fun f =>
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    dsimp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs]
    rw [h1 (fun i j => D.adj j i), h1 (fun i j => D.adj i j), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  refine ⟨p, fun i => le_of_lt (hp i),
    Finset.sum_pos (fun i _ => hp i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)), ?_⟩
  have hrew : ∑ i : Fin n, p i *
      ((∑ k ∈ D.secondOutNbrs i, p k) + (∑ j ∈ D.inNbrs i, p j) - 2 * (∑ j ∈ D.outNbrs i, p j)) =
      (∑ i, p i * ∑ k ∈ D.secondOutNbrs i, p k) + (∑ i, p i * ∑ j ∈ D.inNbrs i, p j) -
      2 * (∑ i, p i * ∑ j ∈ D.outNbrs i, p j) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, hIO_eq]; linarith [hdom n D p hmin]

/-! ### §5.2 Universal Hodge–DATG, Subgraph Correlation, Concavity & 5-Cutoff Engines -/

/-- Common out-neighborhood weight matrix `m_{vw} = (C X Cᵀ)_{vw} = ∑_z x_z C_{vz} C_{wz}`. -/
def commonOutMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun v w => ∑ z : Fin n, x z * C v z * C w z

/-- Common in-neighborhood weight matrix `m^{out}_{vw} = (Cᵀ X C)_{vw} = ∑_z x_z C_{zv} C_{zw}`. -/
def commonInMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun v w => ∑ z : Fin n, x z * C z v * C z w

/-- In-star / common-out-neighbor expectation `S_in = E[G_{vw} m_{vw}]`. -/
def SIn {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, ∑ w : Fin n, x v * x w * gapMat C v w * commonOutMat C x v w

/-- Out-star / common-in-neighbor expectation `S_out = E[G_{vw} m^{out}_{vw}]`. -/
def SOut {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, ∑ w : Fin n, x v * x w * gapMat C v w * commonInMat C x v w

/-- Common gap-neighborhood weight matrix `q^H_{vw} = (H X H)_{vw} = ∑_z x_z H_{vz} H_{wz}`. -/
def commonGapMat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun v w => ∑ z : Fin n, x z * H v z * H w z

/-- Subgraph gap-triangle density `Z(H) = E[H_{vw} q^H_{vw}]`. -/
def subGapTriple {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, ∑ w : Fin n, x v * x w * H v w * commonGapMat H x v w

/-- Subgraph 4-vertex diamond-with-gap expectation `K_4(H; G)`. -/
def subK4 {n : ℕ} (H G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ u1 : Fin n, ∑ u2 : Fin n, ∑ u3 : Fin n, ∑ z : Fin n,
    x u1 * x u2 * x u3 * x z *
      H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3 * G u1 z

/-- Active symmetric weight matrix `W = J - G = C + Cᵀ`. -/
def activeMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - gapMat C i j

/-- Full skew part `U = C - Cᵀ`, so `C = (W + U) / 2`. -/
def skewFull {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => C i j - C j i

/-- Normalized Fredholm–Binomial quotient (`Turn 65 §4.1 Eq. (22)`). -/
noncomputable def fredholmNorm (q : ℕ) (T : ℕ → ℝ) (a : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc 3 q,
      (6 / (j : ℝ)) * T j * ∏ k ∈ Finset.Ico 3 j, (((q : ℝ) - k) / ((q : ℝ) * a - 1))) -
    6 * ((q : ℝ) * a - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2))

lemma tracePow_three_triple {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    tracePow C x 3 = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * C u v * C v w * C w u := by
  unfold tracePow Matrix.trace
  simp only [pow_succ, pow_zero, one_mul, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc ∑ j : Fin n, (∑ j_1 : Fin n, (C * Matrix.diagonal x) u j_1 * (C * Matrix.diagonal x) j_1 j) *
          (C * Matrix.diagonal x) j u
      = ∑ j : Fin n, ∑ j_1 : Fin n,
          (C * Matrix.diagonal x) u j_1 * (C * Matrix.diagonal x) j_1 j * (C * Matrix.diagonal x) j u :=
          Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C v w * C w u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          simp only [Matrix.mul_diagonal]; ring

/-- Exact cyclic shift `(u, v, w) ↦ (v, w, u)` for triple sums. -/
private lemma triple_sum_cyc {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, f v w u =
    ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, f u v w := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext v; rw [Finset.sum_comm]

/-- Exact inverse cyclic shift `(u, v, w) ↦ (w, u, v)` for triple sums. -/
private lemma triple_sum_cyc2 {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, f w u v =
    ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, f u v w := by
  rw [← triple_sum_cyc (fun u v w => f w u v)]

/-- **Universal Upgrade 1 (`Neon Hodge-DATG Round 1 Theorem 1`):**
    The four exact representations of the sharp cubic defect `2 T_3 - (3a - 1)^2`
    on every feasible equalized soft kernel `(C, x)`. -/
theorem hodge_theorem1_identities {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) :
    (SIn C x - SOut C x = gapVar C x) ∧
    (2 * tracePow C x 3 - (3 * a - 1) ^ 2 = 3 * SIn C x - gapTriple C x) ∧
    (2 * tracePow C x 3 - (3 * a - 1) ^ 2 = 3 * gapVar C x + 3 * SOut C x - gapTriple C x) ∧
    (2 * tracePow C x 3 - (3 * a - 1) ^ 2 =
      (3 / 4) * (meanGap C x * (1 - 2 * meanGap C x)) - (1 / 4) * gapTriple C x +
      (3 / 4) * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C v w * skewFull C u v * skewFull C u w) := by
  set g := meanGap C x
  have hg_eq : g = 1 - 2 * a := meanGap_eq_of_rowEq h.x_sum heq
  have h1_sum : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w = 1 := by
    simp_rw [← Finset.mul_sum, h.x_sum, mul_one]
    have : ∑ u : Fin n, ∑ v : Fin n, x u * x v = (∑ u : Fin n, x u) * (∑ v : Fin n, x v) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [this, h.x_sum, mul_one]
  -- Useful second-moment identities for `G`
  have hsum_G1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * gapMat C v w = g := by
    have : ∀ u v : Fin n, ∑ w : Fin n, x u * x v * x w * gapMat C v w =
        x u * (x v * ∑ w : Fin n, gapMat C v w * x w) := fun u v => by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [this]
    have : ∀ u : Fin n, ∑ v : Fin n, x u * (x v * gapDeg C x v) = x u * g := fun u => by
      rw [← Finset.mul_sum]; rfl
    simp_rw [show ∀ u : Fin n, ∑ v : Fin n, x u * (x v * ∑ w, gapMat C v w * x w) = x u * g
      from this, ← Finset.sum_mul, h.x_sum, one_mul]
  have hsum_G2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * gapMat C u v * gapMat C u w = g ^ 2 + gapVar C x := by
    have hinner : ∀ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C u v * gapMat C u w = x u * gapDeg C x u ^ 2 := fun u => by
      dsimp only [gapDeg]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hinner]
    have hvar : gapVar C x = (∑ u : Fin n, x u * gapDeg C x u ^ 2) - g ^ 2 := by
      unfold gapVar
      have hexp : ∀ u : Fin n, x u * (gapDeg C x u - meanGap C x) ^ 2 =
          x u * gapDeg C x u ^ 2 - 2 * g * (x u * gapDeg C x u) + g ^ 2 * x u := fun u => by
        dsimp only [g]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hmg : ∑ u : Fin n, x u * gapDeg C x u = g := rfl
      rw [hmg, h.x_sum]; ring
    linarith [hvar]
  have hsum_G2_uv_vw : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * gapMat C u v * gapMat C v w = g ^ 2 + gapVar C x := by
    rw [← hsum_G2]
    refine (triple_sum_cyc2 (fun u v w => x u * x v * x w * gapMat C u v * gapMat C v w)).symm.trans ?_
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => by rw [gapMat_symm C u w]; ring
  have hsum_G2_vw_wu : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * gapMat C v w * gapMat C w u = g ^ 2 + gapVar C x := by
    rw [← hsum_G2]
    refine (triple_sum_cyc (fun u v w => x u * x v * x w * gapMat C v w * gapMat C w u)).symm.trans ?_
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => by rw [gapMat_symm C u w]; ring
  -- Rewrites for `SOut` and `SIn` in terms of triple sums
  have hSOut_eq : SOut C x = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * gapMat C v w * C u v * C u w := by
    unfold SOut commonInMat
    calc ∑ v : Fin n, ∑ w : Fin n, x v * x w * gapMat C v w * (∑ u : Fin n, x u * C u v * C u w)
        = ∑ v : Fin n, ∑ u : Fin n, ∑ w : Fin n, x u * x v * x w * gapMat C v w * C u v * C u w :=
            Finset.sum_congr rfl fun v _ => by
              calc ∑ w, x v * x w * gapMat C v w * ∑ u, x u * C u v * C u w
                  = ∑ w, ∑ u, x u * x v * x w * gapMat C v w * C u v * C u w :=
                      Finset.sum_congr rfl fun w _ => by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
                _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hSIn_eq : SIn C x = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * gapMat C v w * C v u * C w u := by
    unfold SIn commonOutMat
    calc ∑ v : Fin n, ∑ w : Fin n, x v * x w * gapMat C v w * (∑ u : Fin n, x u * C v u * C w u)
        = ∑ v : Fin n, ∑ u : Fin n, ∑ w : Fin n, x u * x v * x w * gapMat C v w * C v u * C w u :=
            Finset.sum_congr rfl fun v _ => by
              calc ∑ w, x v * x w * gapMat C v w * ∑ u, x u * C v u * C w u
                  = ∑ w, ∑ u, x u * x v * x w * gapMat C v w * C v u * C w u :=
                      Finset.sum_congr rfl fun w _ => by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
                _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- Source-grouped transitive triangles: `E[C_{uv} C_{uw} (1 - G_{vw})] = a² - SOut`
  have hTrans_src : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * C u v * C u w * (C v w + C w v) = a ^ 2 - SOut C x := by
    have hsplit : ∀ u v w : Fin n,
        x u * x v * x w * C u v * C u w * (C v w + C w v) =
        x u * x v * x w * C u v * C u w - x u * x v * x w * gapMat C v w * C u v * C u w :=
      fun u v w => by dsimp [gapMat]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← hSOut_eq]
    have ha2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C u w = a ^ 2 := by
      have h1 : ∀ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C u w =
          x u * (rowScore C x u) ^ 2 := fun u => by
        dsimp only [rowScore]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [Finset.sum_congr rfl fun u _ => h1 u]
      have h2 : ∑ u : Fin n, x u * rowScore C x u ^ 2 = ∑ u : Fin n, x u * a ^ 2 :=
        Finset.sum_congr rfl fun u _ => by rw [heq u]
      rw [h2, ← Finset.sum_mul, h.x_sum, one_mul]
    rw [ha2]
  -- Sink-grouped transitive triangles: `E[C_{vu} C_{wu} (1 - G_{vw})] = a² + σ² - SIn`
  have hTrans_snk : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * C v u * C w u * (C v w + C w v) = a ^ 2 + gapVar C x - SIn C x := by
    have hsplit : ∀ u v w : Fin n,
        x u * x v * x w * C v u * C w u * (C v w + C w v) =
        x u * x v * x w * C v u * C w u - x u * x v * x w * gapMat C v w * C v u * C w u :=
      fun u v w => by dsimp [gapMat]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← hSIn_eq]
    have hcol : ∀ u : Fin n, ∑ v : Fin n, C v u * x v = a - (gapDeg C x u - g) := fun u => by
      have htot : ∑ v : Fin n, (C u v + C v u + gapMat C u v) * x v = 1 := by
        have : ∀ v, (C u v + C v u + gapMat C u v) * x v = x v := fun v => by dsimp [gapMat]; ring
        simp_rw [this]; exact h.x_sum
      simp_rw [add_mul, Finset.sum_add_distrib] at htot
      have hrow_u : ∑ v : Fin n, C u v * x v = a := heq u
      have hgap_u : ∑ v : Fin n, gapMat C u v * x v = gapDeg C x u := rfl
      linarith [htot, hrow_u, hgap_u, hg_eq]
    have ha2s : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C v u * C w u =
        a ^ 2 + gapVar C x := by
      have h1 : ∀ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C v u * C w u =
          x u * (a - (gapDeg C x u - g)) ^ 2 := fun u => by
        rw [← hcol u, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      simp_rw [h1]
      have hexp : ∀ u : Fin n, x u * (a - (gapDeg C x u - g)) ^ 2 =
          a ^ 2 * x u - 2 * a * (x u * gapDeg C x u) + 2 * a * g * x u +
          x u * (gapDeg C x u - meanGap C x) ^ 2 := fun u => by dsimp only [g]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hmg : ∑ u : Fin n, x u * gapDeg C x u = g := rfl
      rw [h.x_sum, hmg]; unfold gapVar; ring
    rw [ha2s]
  -- Symmetry: source-grouped transitive sum = sink-grouped transitive sum!
  have hTrans_eq :
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C u w * (C v w + C w v) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C v u * C w u * (C v w + C w v) := by
    have h1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C u w * C v w =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C v u * C w u * C w v := by
      -- relabel `(u, v, w) ↦ (w, v, u)`
      calc ∑ u, ∑ v, ∑ w, x u * x v * x w * C u v * C u w * C v w
          = ∑ u, ∑ w, ∑ v, x u * x v * x w * C u v * C u w * C v w :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, x u * x v * x w * C u v * C u w * C v w := Finset.sum_comm
        _ = ∑ w, ∑ v, ∑ u, x u * x v * x w * C u v * C u w * C v w :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C u w * C w v =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C v u * C w u * C v w := by
      -- swap inner `v ↔ w` on both sides and invoke `h1`
      calc ∑ u, ∑ v, ∑ w, x u * x v * x w * C u v * C u w * C w v
          = ∑ u, ∑ w, ∑ v, x u * x v * x w * C u v * C u w * C w v :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ w, x u * x v * x w * C u v * C u w * C v w :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ u, ∑ v, ∑ w, x u * x v * x w * C v u * C w u * C w v := h1
        _ = ∑ u, ∑ w, ∑ v, x u * x v * x w * C v u * C w u * C w v :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith [h1, h2]
  have hVarLaw : SIn C x - SOut C x = gapVar C x := by linarith [hTrans_src, hTrans_snk, hTrans_eq]
  -- Expand `1 = E[(C_{uv}+C_{vu}+G_{uv})(C_{vw}+C_{wv}+G_{vw})(C_{wu}+C_{uw}+G_{wu})]`
  have hT3_eq : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * (C u v * C v w * C w u + C v u * C u w * C w v) = 2 * tracePow C x 3 := by
    rw [tracePow_three_triple]
    have hrev : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C v u * C u w * C w v =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C v w * C w u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    have : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * (C v u * C u w * C w v) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C v u * C u w * C w v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * (C u v * C v w * C w u) =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * C u v * C v w * C w u :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    linarith [hrev]
  have h1_exp :
      (1 : ℝ) = 2 * tracePow C x 3 + 3 * (a ^ 2 + gapVar C x - SIn C x) +
        3 * g - 3 * (g ^ 2 + gapVar C x) + gapTriple C x := by
    have hpt : ∀ u v w : Fin n,
        x u * x v * x w =
        x u * x v * x w * (C u v * C v w * C w u + C v u * C u w * C w v) +
        x u * x v * x w * C v u * C w u * (C v w + C w v) +
        x u * x v * x w * C w v * C u v * (C w u + C u w) +
        x u * x v * x w * C u w * C v w * (C u v + C v u) +
        (x u * x v * x w * gapMat C v w + x u * x v * x w * gapMat C w u +
          x u * x v * x w * gapMat C u v) -
        (x u * x v * x w * gapMat C u v * gapMat C u w +
          x u * x v * x w * gapMat C u v * gapMat C v w +
          x u * x v * x w * gapMat C v w * gapMat C w u) +
        x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u := fun u v w => by
      dsimp [gapMat]; ring
    have hsum_pt : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w =
        (∑ u, ∑ v, ∑ w, x u * x v * x w * (C u v * C v w * C w u + C v u * C u w * C w v)) +
        (∑ u, ∑ v, ∑ w, x u * x v * x w * C v u * C w u * (C v w + C w v)) +
        (∑ u, ∑ v, ∑ w, x u * x v * x w * C w v * C u v * (C w u + C u w)) +
        (∑ u, ∑ v, ∑ w, x u * x v * x w * C u w * C v w * (C u v + C v u)) +
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C v w) +
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C w u) +
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C u v) -
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C u v * gapMat C u w) -
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C u v * gapMat C v w) -
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C v w * gapMat C w u) +
        gapTriple C x := by
      unfold gapTriple
      have : ∀ u v : Fin n,
          ∑ w : Fin n, x u * x v * x w =
          (∑ w, x u * x v * x w * (C u v * C v w * C w u + C v u * C u w * C w v)) +
          (∑ w, x u * x v * x w * C v u * C w u * (C v w + C w v)) +
          (∑ w, x u * x v * x w * C w v * C u v * (C w u + C u w)) +
          (∑ w, x u * x v * x w * C u w * C v w * (C u v + C v u)) +
          (∑ w, x u * x v * x w * gapMat C v w) +
          (∑ w, x u * x v * x w * gapMat C w u) +
          (∑ w, x u * x v * x w * gapMat C u v) -
          (∑ w, x u * x v * x w * gapMat C u v * gapMat C u w) -
          (∑ w, x u * x v * x w * gapMat C u v * gapMat C v w) -
          (∑ w, x u * x v * x w * gapMat C v w * gapMat C w u) +
          (∑ w, x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u) := fun u v => by
        rw [Finset.sum_congr rfl fun w _ => hpt u v w]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => this u v]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc_tr1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * C w v * C u v * (C w u + C u w) = a ^ 2 + gapVar C x - SIn C x := by
      rw [← hTrans_snk, ← triple_sum_cyc2 (fun u v w => x u * x v * x w * C w v * C u v * (C w u + C u w))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have hc_tr2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * C u w * C v w * (C u v + C v u) = a ^ 2 + gapVar C x - SIn C x := by
      rw [← hTrans_snk, ← triple_sum_cyc (fun u v w => x u * x v * x w * C u w * C v w * (C u v + C v u))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have hc_g1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C w u = g := by
      rw [← hsum_G1, ← triple_sum_cyc2 (fun u v w => x u * x v * x w * gapMat C w u)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have hc_g2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C u v = g := by
      rw [← hsum_G1, ← triple_sum_cyc (fun u v w => x u * x v * x w * gapMat C u v)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [h1_sum, hT3_eq, hTrans_snk, hc_tr1, hc_tr2, hsum_G1, hc_g1, hc_g2,
        hsum_G2, hsum_G2_uv_vw, hsum_G2_vw_wu] at hsum_pt
    linarith [hsum_pt]
  have hD_in : 2 * tracePow C x 3 - (3 * a - 1) ^ 2 = 3 * SIn C x - gapTriple C x := by
    have : 1 - 3 * a ^ 2 - 3 * g + 3 * g ^ 2 = (3 * a - 1) ^ 2 := by rw [hg_eq]; ring
    linarith [h1_exp, this]
  have hD_out : 2 * tracePow C x 3 - (3 * a - 1) ^ 2 =
      3 * gapVar C x + 3 * SOut C x - gapTriple C x := by linarith [hD_in, hVarLaw]
  have hD_curv : 2 * tracePow C x 3 - (3 * a - 1) ^ 2 =
      (3 / 4) * (g * (1 - 2 * g)) - (1 / 4) * gapTriple C x +
      (3 / 4) * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C v w * skewFull C u v * skewFull C u w := by
    have hW_exp : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C v w * activeMat C u v * activeMat C u w =
        g * (1 - 2 * g) - 2 * gapVar C x + gapTriple C x := by
      have hpt : ∀ u v w : Fin n,
          x u * x v * x w * gapMat C v w * activeMat C u v * activeMat C u w =
          x u * x v * x w * gapMat C v w -
          x u * x v * x w * gapMat C u v * gapMat C v w -
          x u * x v * x w * gapMat C v w * gapMat C w u +
          x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u := fun u v w => by
        dsimp [activeMat]; rw [gapMat_symm C u w]; ring
      have hstep : ∀ u v : Fin n,
          ∑ w : Fin n, x u * x v * x w * gapMat C v w * activeMat C u v * activeMat C u w =
          (∑ w, x u * x v * x w * gapMat C v w) -
          (∑ w, x u * x v * x w * gapMat C u v * gapMat C v w) -
          (∑ w, x u * x v * x w * gapMat C v w * gapMat C w u) +
          (∑ w, x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u) := fun u v => by
        rw [Finset.sum_congr rfl fun w _ => hpt u v w]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hstep u v]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum_G1, hsum_G2_uv_vw, hsum_G2_vw_wu]; unfold gapTriple; ring
    have h2S : 2 * (SIn C x + SOut C x) =
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C v w * activeMat C u v * activeMat C u w) +
        (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C v w * skewFull C u v * skewFull C u w) := by
      have hpt : ∀ u v w : Fin n,
          2 * (x u * x v * x w * gapMat C v w * C v u * C w u +
            x u * x v * x w * gapMat C v w * C u v * C u w) =
          x u * x v * x w * gapMat C v w * activeMat C u v * activeMat C u w +
          x u * x v * x w * gapMat C v w * skewFull C u v * skewFull C u w := fun u v w => by
        dsimp [activeMat, skewFull, gapMat]; ring
      rw [hSIn_eq, hSOut_eq]
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => hpt u v w
    linarith [hD_in, hD_out, hW_exp, h2S]
  exact ⟨hVarLaw, hD_in, hD_out, hD_curv⟩

/-- **Corollary 1a (`Z = 0`):** Every equalized soft kernel with zero gap-triangle density
    satisfies `SharpCubicHolds`. -/
theorem sharp_cubic_of_gap_triple_zero {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (hZ : gapTriple C x = 0) :
    SharpCubicHolds C x a := by
  by_cases ha : 3 * a - 1 ≤ 0
  · unfold SharpCubicHolds; rw [max_eq_left ha, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (tracePow_nonneg h 3)
  · push Not at ha
    have hD := (hodge_theorem1_identities h heq).2.1
    have hSin_nn : 0 ≤ SIn C x := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg v) (h.x_nonneg w)) (gapMat_nonneg h v w))
        (by dsimp only [commonOutMat, Matrix.of_apply]
            exact Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (h.x_nonneg z) (h.C_nonneg v z)) (h.C_nonneg w z))
    unfold SharpCubicHolds; rw [max_eq_right (le_of_lt ha)]; linarith

/-- **Corollary 1b (`3 σ² ≥ Z`):** Every equalized soft kernel with high gap-degree variance
    satisfies `SharpCubicHolds`. -/
theorem sharp_cubic_of_high_gap_var {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (hvar : gapTriple C x ≤ 3 * gapVar C x) :
    SharpCubicHolds C x a := by
  by_cases ha : 3 * a - 1 ≤ 0
  · unfold SharpCubicHolds; rw [max_eq_left ha, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (tracePow_nonneg h 3)
  · push Not at ha
    have hD := (hodge_theorem1_identities h heq).2.2.1
    have hSout_nn : 0 ≤ SOut C x := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg v) (h.x_nonneg w)) (gapMat_nonneg h v w))
        (by dsimp only [commonInMat, Matrix.of_apply]
            exact Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (h.x_nonneg z) (h.C_nonneg z v)) (h.C_nonneg z w))
    unfold SharpCubicHolds; rw [max_eq_right (le_of_lt ha)]; linarith

/-- **Corollary 1c (`U = 0 ∧ g ≤ 1/3`, via 2-line Loomis–Whitney):**
    Every symmetric equalized soft kernel with `meanGap C x ≤ 1/3` satisfies `SharpCubicHolds`. -/
theorem sharp_cubic_of_symmetric_le_third {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (hsym : ∀ i j : Fin n, C i j = C j i) (hg : meanGap C x ≤ 1 / 3) :
    SharpCubicHolds C x a := by
  by_cases ha : 3 * a - 1 ≤ 0
  · unfold SharpCubicHolds; rw [max_eq_left ha, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (tracePow_nonneg h 3)
  · push Not at ha
    have hD := (hodge_theorem1_identities h heq).2.2.2
    have hU0 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C v w * skewFull C u v * skewFull C u w = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => by
        dsimp [skewFull]; rw [hsym u v]; ring
    -- 2-line Loomis–Whitney: `Z² ≤ (∑ x_i x_j G_{ij}²)³ ≤ g³`
    let f : Fin n → Fin n → ℝ := fun i j => Real.sqrt (x i) * Real.sqrt (x j) * gapMat C i j
    let s : Fin n → ℝ := fun i => ∑ k : Fin n, f i k ^ 2
    set S := ∑ i : Fin n, s i
    have hf_nn : ∀ i j, 0 ≤ f i j := fun i j =>
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (gapMat_nonneg h i j)
    have hf_sym : ∀ i j, f i j = f j i := fun i j => by
      dsimp [f]; rw [gapMat_symm C j i]; ring
    have hs_nn : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hs_nn i
    have hS_le_g : S ≤ meanGap C x := by
      calc S = ∑ i : Fin n, ∑ k : Fin n, x i * x k * gapMat C i k ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
                dsimp [f]
                have hi := Real.mul_self_sqrt (h.x_nonneg i)
                have hk := Real.mul_self_sqrt (h.x_nonneg k)
                linear_combination (gapMat C i k ^ 2 * x k) * hi + (gapMat C i k ^ 2 * Real.sqrt (x i) ^ 2) * hk
        _ ≤ ∑ i : Fin n, ∑ k : Fin n, x i * x k * gapMat C i k :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (by nlinarith [gapMat_nonneg h i k, gapMat_le_one h i k])
                  (mul_nonneg (h.x_nonneg i) (h.x_nonneg k))
        _ = meanGap C x := Finset.sum_congr rfl fun i _ => by
              dsimp [gapDeg]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hZ_eq : gapTriple C x = ∑ i : Fin n, ∑ j : Fin n, f i j * ∑ k : Fin n, f j k * f k i := by
      unfold gapTriple
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [f]
      have hi : Real.sqrt (x i) ^ 2 = x i := Real.sq_sqrt (h.x_nonneg i)
      have hj : Real.sqrt (x j) ^ 2 = x j := Real.sq_sqrt (h.x_nonneg j)
      have hk : Real.sqrt (x k) ^ 2 = x k := Real.sq_sqrt (h.x_nonneg k)
      calc x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i
          = Real.sqrt (x i) ^ 2 * Real.sqrt (x j) ^ 2 * Real.sqrt (x k) ^ 2 *
              gapMat C i j * gapMat C j k * gapMat C k i := by rw [hi, hj, hk]
        _ = _ := by ring
    have hZ_le_cs : gapTriple C x ≤
        ∑ i : Fin n, ∑ j : Fin n, f i j * (Real.sqrt (s i) * Real.sqrt (s j)) := by
      rw [hZ_eq]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (hf_nn i j)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => f j k) (fun k => f k i)
      have hki : ∑ k : Fin n, f k i ^ 2 = s i :=
        Finset.sum_congr rfl fun k _ => by rw [hf_sym k i]
      rw [hki] at hcs
      have hsq : (∑ k, f j k * f k i) ^ 2 ≤ (Real.sqrt (s i) * Real.sqrt (s j)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hs_nn i), Real.sq_sqrt (hs_nn j)]; linarith [hcs]
      exact le_of_abs_le ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs]))
    have hZ_nn : 0 ≤ gapTriple C x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
          (h.x_nonneg k)) (gapMat_nonneg h i j)) (gapMat_nonneg h j k)) (gapMat_nonneg h k i)
    have hZ2_le_S3 : gapTriple C x ^ 2 ≤ S ^ 3 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
        (fun p : Fin n × Fin n => f p.1 p.2)
        (fun p : Fin n × Fin n => Real.sqrt (s p.1) * Real.sqrt (s p.2))
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
      have hs1 : ∑ i : Fin n, ∑ j : Fin n, f i j ^ 2 = S := rfl
      have hs2 : ∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (s i) * Real.sqrt (s j)) ^ 2 = S ^ 2 := by
        have : ∀ i j : Fin n, (Real.sqrt (s i) * Real.sqrt (s j)) ^ 2 = s i * s j := fun i j => by
          rw [mul_pow, Real.sq_sqrt (hs_nn i), Real.sq_sqrt (hs_nn j)]
        simp_rw [this]
        rw [show ∑ i, ∑ j, s i * s j = (∑ i, s i) * (∑ j, s j) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm, sq]
      rw [hs1, hs2] at hcs
      have hsq_mono : gapTriple C x ^ 2 ≤
          (∑ i, ∑ j, f i j * (Real.sqrt (s i) * Real.sqrt (s j))) ^ 2 :=
        pow_le_pow_left₀ hZ_nn hZ_le_cs 2
      linarith [hsq_mono, hcs, show S * S ^ 2 = S ^ 3 by ring]
    have hg_nn : 0 ≤ meanGap C x := meanGap_nonneg h
    have hZ_le_3g : gapTriple C x ≤ 3 * (meanGap C x * (1 - 2 * meanGap C x)) := by
      have h1 : S ^ 3 ≤ meanGap C x ^ 3 := pow_le_pow_left₀ hS_nn hS_le_g 3
      have h2 : meanGap C x ^ 3 ≤ meanGap C x ^ 2 := by nlinarith [hg_nn, hg]
      have h3 : meanGap C x ^ 2 ≤ (3 * (meanGap C x * (1 - 2 * meanGap C x))) ^ 2 := by
        have : meanGap C x ≤ 3 * (meanGap C x * (1 - 2 * meanGap C x)) := by nlinarith [hg_nn, hg]
        nlinarith [hg_nn]
      exact (sq_le_sq₀ hZ_nn (by nlinarith [hg_nn, hg])).mp (le_trans hZ2_le_S3 (le_trans h1 (le_trans h2 h3)))
    unfold SharpCubicHolds; rw [max_eq_right (le_of_lt ha)]; linarith [hD, hU0, hZ_le_3g]

/-- **Universal Upgrade 2 (`Neon Hodge-DATG Round 1 Theorem 2`):**
    Subgraph 3-vertex correlation inequality for every symmetric `0 ≤ H ≤ G`. -/
theorem subgraph_three_vertex_correlation {n : ℕ}
    {C H : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (hH_sym : ∀ i j : Fin n, H i j = H j i)
    (hH_nn : ∀ i j : Fin n, 0 ≤ H i j)
    (hH_le : ∀ i j : Fin n, H i j ≤ gapMat C i j) :
    (subK4 H (gapMat C) x ≤
      ∑ v : Fin n, ∑ w : Fin n, x v * x w * H v w * (commonGapMat H x v w) ^ 2) ∧
    ((3 * a - 1) * subGapTriple H x +
      (3 / 2) * (∑ v : Fin n, ∑ w : Fin n, x v * x w * H v w * (commonGapMat H x v w) ^ 2) -
      (1 / 2) * subK4 H (gapMat C) x ≤
      3 * ∑ v : Fin n, ∑ w : Fin n,
        x v * x w * H v w * commonGapMat H x v w * commonOutMat C x v w) ∧
    ((3 * a - 1) * subGapTriple H x +
      (∑ v : Fin n, ∑ w : Fin n, x v * x w * H v w * (commonGapMat H x v w) ^ 2) ≤
      3 * ∑ v : Fin n, ∑ w : Fin n,
        x v * x w * H v w * commonGapMat H x v w * commonOutMat C x v w) := by
  set Q2 := ∑ v : Fin n, ∑ w : Fin n, x v * x w * H v w * (commonGapMat H x v w) ^ 2
  have hQ2_eq : Q2 = ∑ u1 : Fin n, ∑ u2 : Fin n, ∑ u3 : Fin n, ∑ z : Fin n,
      x u1 * x u2 * x u3 * x z * H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3 := by
    have hstep : ∀ u2 u3 : Fin n,
        x u2 * x u3 * H u2 u3 * (commonGapMat H x u2 u3) ^ 2 =
        ∑ u1 : Fin n, ∑ z : Fin n,
          x u1 * x u2 * x u3 * x z * H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3 := fun u2 u3 => by
      dsimp [commonGapMat]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by
        rw [hH_sym u2 u1, hH_sym u3 u1, hH_sym u2 z, hH_sym u3 z]; ring
    calc Q2 = ∑ u2, ∑ u3, ∑ u1, ∑ z,
            x u1 * x u2 * x u3 * x z * H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3 :=
            Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => hstep u2 u3
      _ = ∑ u2, ∑ u1, ∑ u3, ∑ z,
            x u1 * x u2 * x u3 * x z * H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hK4_le : subK4 H (gapMat C) x ≤ Q2 := by
    rw [hQ2_eq]; unfold subK4
    refine Finset.sum_le_sum fun u1 _ => Finset.sum_le_sum fun u2 _ =>
      Finset.sum_le_sum fun u3 _ => Finset.sum_le_sum fun z _ => ?_
    have hpref : 0 ≤ x u1 * x u2 * x u3 * x z * H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (h.x_nonneg u1) (h.x_nonneg u2)) (h.x_nonneg u3))
        (h.x_nonneg z)) (hH_nn u2 u3)) (hH_nn u1 u2)) (hH_nn u1 u3)) (hH_nn z u2)) (hH_nn z u3)
    calc _ ≤ (x u1 * x u2 * x u3 * x z * H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3) * 1 :=
          mul_le_mul_of_nonneg_left (gapMat_le_one h u1 z) hpref
      _ = _ := mul_one _
  -- Pointwise 6-line multilinear cut-cone inequality
  have hpt : ∀ u1 u2 u3 z : Fin n,
      (C u1 z + C u2 z + C u3 z - 1) +
        gapMat C u1 z * H u2 z * H u3 z +
        (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z) ≤
      C u1 z * C u2 z + C u2 z * C u3 z + C u3 z * C u1 z := fun u1 u2 u3 z => by
    set p1 := C u1 z; set p2 := C u2 z; set p3 := C u3 z
    set c1 := C z u1; set c2 := C z u2; set c3 := C z u3
    set g1 := gapMat C u1 z; set g2 := gapMat C u2 z; set g3 := gapMat C u3 z
    set h1 := H u1 z; set h2 := H u2 z; set h3 := H u3 z
    have h1p1 : 1 - p1 = c1 + g1 := by dsimp [p1, c1, g1, gapMat]; ring
    have h1p2 : 1 - p2 = c2 + g2 := by dsimp [p2, c2, g2, gapMat]; ring
    have h1p3 : 1 - p3 = c3 + g3 := by dsimp [p3, c3, g3, gapMat]; ring
    have hid : p1 * p2 + p2 * p3 + p3 * p1 =
        (p1 + p2 + p3 - 1) + (1 - p1) * (1 - p2) * (1 - p3) + p1 * p2 * p3 := by ring
    have hprod_ge : g1 * h2 * h3 + (c1 * h2 * h3 + c2 * h3 * h1 + c3 * h1 * h2) ≤
        (c1 + g1) * (c2 + g2) * (c3 + g3) := by
      have hexp : (c1 + g1) * (c2 + g2) * (c3 + g3) =
          g1 * g2 * g3 + (c1 * g2 * g3 + c2 * g3 * g1 + c3 * g1 * g2) +
          (c1 * c2 * g3 + c1 * g2 * c3 + g1 * c2 * c3 + c1 * c2 * c3) := by ring
      have ht0 : g1 * h2 * h3 ≤ g1 * g2 * g3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hH_le u2 z) (gapMat_nonneg h u1 z))
          (hH_le u3 z) (hH_nn u3 z) (mul_nonneg (gapMat_nonneg h u1 z) (gapMat_nonneg h u2 z))
      have ht1 : c1 * h2 * h3 ≤ c1 * g2 * g3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hH_le u2 z) (h.C_nonneg z u1))
          (hH_le u3 z) (hH_nn u3 z) (mul_nonneg (h.C_nonneg z u1) (gapMat_nonneg h u2 z))
      have ht2 : c2 * h3 * h1 ≤ c2 * g3 * g1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hH_le u3 z) (h.C_nonneg z u2))
          (hH_le u1 z) (hH_nn u1 z) (mul_nonneg (h.C_nonneg z u2) (gapMat_nonneg h u3 z))
      have ht3 : c3 * h1 * h2 ≤ c3 * g1 * g2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hH_le u1 z) (h.C_nonneg z u3))
          (hH_le u2 z) (hH_nn u2 z) (mul_nonneg (h.C_nonneg z u3) (gapMat_nonneg h u1 z))
      have hrest : 0 ≤ c1 * c2 * g3 + c1 * g2 * c3 + g1 * c2 * c3 + c1 * c2 * c3 := by
        have := h.C_nonneg z u1; have := h.C_nonneg z u2; have := h.C_nonneg z u3
        have := gapMat_nonneg h u1 z; have := gapMat_nonneg h u2 z; have := gapMat_nonneg h u3 z
        positivity
      linarith
    have hp123 : 0 ≤ p1 * p2 * p3 :=
      mul_nonneg (mul_nonneg (h.C_nonneg u1 z) (h.C_nonneg u2 z)) (h.C_nonneg u3 z)
    rw [hid, h1p1, h1p2, h1p3]; linarith
  -- Multiply by `w = x1 x2 x3 xz H12 H23 H31 ≥ 0` and sum over `(u1, u2, u3, z)`
  let W4 (u1 u2 u3 z : Fin n) : ℝ :=
    x u1 * x u2 * x u3 * x z * H u1 u2 * H u2 u3 * H u3 u1
  have hsum_ineq :
      (∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C u1 z + C u2 z + C u3 z - 1)) +
      (∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (gapMat C u1 z * H u2 z * H u3 z)) +
      (∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z *
        (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z)) ≤
      ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z *
        (C u1 z * C u2 z + C u2 z * C u3 z + C u3 z * C u1 z) := by
    have h1 := Finset.sum_le_sum fun u1 (_ : u1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun u2 (_ : u2 ∈ Finset.univ) =>
      Finset.sum_le_sum fun u3 (_ : u3 ∈ Finset.univ) =>
      Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt u1 u2 u3 z)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (h.x_nonneg u1) (h.x_nonneg u2)) (h.x_nonneg u3)) (h.x_nonneg z))
            (hH_nn u1 u2)) (hH_nn u2 u3)) (hH_nn u3 u1))
    have hadd : ∀ u1 u2 u3 : Fin n,
        ∑ z : Fin n, W4 u1 u2 u3 z * ((C u1 z + C u2 z + C u3 z - 1) +
          gapMat C u1 z * H u2 z * H u3 z +
          (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z)) =
        (∑ z, W4 u1 u2 u3 z * (C u1 z + C u2 z + C u3 z - 1)) +
        (∑ z, W4 u1 u2 u3 z * (gapMat C u1 z * H u2 z * H u3 z)) +
        (∑ z, W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z)) :=
      fun u1 u2 u3 => by
        rw [Finset.sum_congr rfl fun z _ => show
          W4 u1 u2 u3 z * ((C u1 z + C u2 z + C u3 z - 1) +
            gapMat C u1 z * H u2 z * H u3 z +
            (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z)) =
          W4 u1 u2 u3 z * (C u1 z + C u2 z + C u3 z - 1) +
          W4 u1 u2 u3 z * (gapMat C u1 z * H u2 z * H u3 z) +
          W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z) by ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ =>
      Finset.sum_congr rfl fun u3 _ => hadd u1 u2 u3] at h1
    simp only [Finset.sum_add_distrib] at h1
    exact h1
  -- Helper: cyclic shift of triple outer sum `(u1, u2, u3)`
  have hcyc4 : ∀ (F : Fin n → Fin n → Fin n → Fin n → ℝ),
      ∑ u1, ∑ u2, ∑ u3, ∑ z, F u2 u3 u1 z = ∑ u1, ∑ u2, ∑ u3, ∑ z, F u1 u2 u3 z :=
    fun F => triple_sum_cyc (fun u1 u2 u3 => ∑ z, F u1 u2 u3 z)
  have hcyc4_2 : ∀ (F : Fin n → Fin n → Fin n → Fin n → ℝ),
      ∑ u1, ∑ u2, ∑ u3, ∑ z, F u3 u1 u2 z = ∑ u1, ∑ u2, ∑ u3, ∑ z, F u1 u2 u3 z :=
    fun F => triple_sum_cyc2 (fun u1 u2 u3 => ∑ z, F u1 u2 u3 z)
  have hW4_cyc : ∀ u1 u2 u3 z, W4 u2 u3 u1 z = W4 u1 u2 u3 z := fun u1 u2 u3 z => by
    dsimp [W4]; ring
  have hW4_cyc2 : ∀ u1 u2 u3 z, W4 u3 u1 u2 z = W4 u1 u2 u3 z := fun u1 u2 u3 z => by
    dsimp [W4]; ring
  -- Evaluate Term 0 (RHS): `3 * E[H q^H m]`
  have hRHS : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z *
      (C u1 z * C u2 z + C u2 z * C u3 z + C u3 z * C u1 z) =
      3 * ∑ v : Fin n, ∑ w : Fin n, x v * x w * H v w * commonGapMat H x v w * commonOutMat C x v w := by
    have hsingle : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C u1 z * C u2 z) =
        ∑ v, ∑ w, x v * x w * H v w * commonGapMat H x v w * commonOutMat C x v w := by
      have hmid : ∀ u1 u2 : Fin n, ∑ u3 : Fin n, ∑ z : Fin n, W4 u1 u2 u3 z * (C u1 z * C u2 z) =
          x u1 * x u2 * H u1 u2 * commonGapMat H x u1 u2 * commonOutMat C x u1 u2 := fun u1 u2 => by
        calc _ = ∑ u3, (x u3 * H u1 u3 * H u2 u3) *
                (x u1 * x u2 * H u1 u2 * ∑ z, x z * C u1 z * C u2 z) :=
                Finset.sum_congr rfl fun u3 _ => by
                  rw [Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z _ => by
                    dsimp [W4]; rw [hH_sym u2 u3, hH_sym u3 u1]; ring
          _ = (∑ u3, x u3 * H u1 u3 * H u2 u3) *
                (x u1 * x u2 * H u1 u2 * commonOutMat C x u1 u2) := (Finset.sum_mul _ _ _).symm
          _ = _ := by dsimp [commonGapMat]; ring
      exact Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => hmid u1 u2
    have h2 : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C u2 z * C u3 z) =
        ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C u1 z * C u2 z) := by
      rw [← hcyc4 (fun u1 u2 u3 z => W4 u1 u2 u3 z * (C u1 z * C u2 z))]
      exact Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ =>
        Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun z _ => by
          dsimp only [W4]; ring
    have h3 : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C u3 z * C u1 z) =
        ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C u1 z * C u2 z) := by
      rw [← hcyc4_2 (fun u1 u2 u3 z => W4 u1 u2 u3 z * (C u1 z * C u2 z))]
      exact Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ =>
        Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun z _ => by
          dsimp only [W4]; ring
    have hsplit : ∀ u1 u2 u3 : Fin n,
        ∑ z, W4 u1 u2 u3 z * (C u1 z * C u2 z + C u2 z * C u3 z + C u3 z * C u1 z) =
        (∑ z, W4 u1 u2 u3 z * (C u1 z * C u2 z)) + (∑ z, W4 u1 u2 u3 z * (C u2 z * C u3 z)) +
        (∑ z, W4 u1 u2 u3 z * (C u3 z * C u1 z)) := fun _ _ _ => by simp_rw [mul_add, Finset.sum_add_distrib]
    simp_rw [hsplit, Finset.sum_add_distrib]
    linarith [hsingle, h2, h3]
  -- Evaluate Term 1 (LHS): `(3a - 1) * Z(H)`
  have hT1 : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C u1 z + C u2 z + C u3 z - 1) =
      (3 * a - 1) * subGapTriple H x := by
    have hz : ∀ u1 u2 u3 : Fin n,
        ∑ z, W4 u1 u2 u3 z * (C u1 z + C u2 z + C u3 z - 1) =
        (x u1 * x u2 * x u3 * H u1 u2 * H u2 u3 * H u3 u1) * (3 * a - 1) := fun u1 u2 u3 => by
      have : ∀ z, W4 u1 u2 u3 z * (C u1 z + C u2 z + C u3 z - 1) =
          (x u1 * x u2 * x u3 * H u1 u2 * H u2 u3 * H u3 u1) *
            (C u1 z * x z + C u2 z * x z + C u3 z * x z - x z) := fun z => by dsimp [W4]; ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have r1 : ∑ z, C u1 z * x z = a := heq u1
      have r2 : ∑ z, C u2 z * x z = a := heq u2
      have r3 : ∑ z, C u3 z * x z = a := heq u3
      rw [r1, r2, r3, h.x_sum]; ring
    simp_rw [hz, ← Finset.sum_mul]
    have hZH : ∑ u1, ∑ u2, ∑ u3, x u1 * x u2 * x u3 * H u1 u2 * H u2 u3 * H u3 u1 = subGapTriple H x := by
      unfold subGapTriple commonGapMat
      refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      dsimp only [Matrix.of_apply]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u3 _ => by
        rw [hH_sym u2 u3, hH_sym u3 u1]; ring
    rw [hZH]; ring
  -- Evaluate Term 2 (LHS): `subK4 H (gapMat C) x`
  have hT2 : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (gapMat C u1 z * H u2 z * H u3 z) =
      subK4 H (gapMat C) x := by
    unfold subK4
    exact Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ =>
      Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun z _ => by
        dsimp [W4]; rw [hH_sym u3 u1, hH_sym u2 z, hH_sym u3 z]; ring
  -- Evaluate Term 3 (LHS): `(3/2) * Q2 - (3/2) * subK4 H (gapMat C) x` via `u1 ↔ z` symmetrization
  have hT3 : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z *
      (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z) =
      (3 / 2) * Q2 - (3 / 2) * subK4 H (gapMat C) x := by
    have hsingle_sym : 2 * ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z) =
        Q2 - subK4 H (gapMat C) x := by
      let A (u1 u2 u3 z : Fin n) : ℝ :=
        x u1 * x u2 * x u3 * x z * H u2 u3 * H u1 u2 * H u1 u3 * H z u2 * H z u3
      have hA_eq : ∀ u1 u2 u3 z, W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z) = A u1 u2 u3 z * C z u1 :=
        fun u1 u2 u3 z => by dsimp [W4, A]; rw [hH_sym u3 u1, hH_sym u2 z, hH_sym u3 z]; ring
      have hA_swap : ∑ u1, ∑ u2, ∑ u3, ∑ z, A u1 u2 u3 z * C z u1 =
          ∑ u1, ∑ u2, ∑ u3, ∑ z, A u1 u2 u3 z * C u1 z := by
        -- swap u1 and z
        calc ∑ u1, ∑ u2, ∑ u3, ∑ z, A u1 u2 u3 z * C z u1
            = ∑ u1, ∑ z, ∑ u2, ∑ u3, A u1 u2 u3 z * C z u1 :=
                Finset.sum_congr rfl fun u1 _ => by
                  calc ∑ u2, ∑ u3, ∑ z, A u1 u2 u3 z * C z u1
                      = ∑ u2, ∑ z, ∑ u3, A u1 u2 u3 z * C z u1 :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = _ := Finset.sum_comm
          _ = ∑ z, ∑ u1, ∑ u2, ∑ u3, A u1 u2 u3 z * C z u1 := Finset.sum_comm
          _ = ∑ u1, ∑ z, ∑ u2, ∑ u3, A u1 u2 u3 z * C u1 z :=
                Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun z _ =>
                  Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => by
                    dsimp [A]; ring
          _ = ∑ u1, ∑ u2, ∑ u3, ∑ z, A u1 u2 u3 z * C u1 z :=
                Finset.sum_congr rfl fun u1 _ => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hsum_eq : (∑ u1, ∑ u2, ∑ u3, ∑ z, A u1 u2 u3 z * C z u1) +
          (∑ u1, ∑ u2, ∑ u3, ∑ z, A u1 u2 u3 z * C u1 z) = Q2 - subK4 H (gapMat C) x := by
        rw [hQ2_eq]; unfold subK4
        have hstep : ∀ u1 u2 u3 z, A u1 u2 u3 z * C z u1 + A u1 u2 u3 z * C u1 z =
            A u1 u2 u3 z - A u1 u2 u3 z * gapMat C u1 z := fun u1 u2 u3 z => by
          dsimp [gapMat]; ring
        simp_rw [← Finset.sum_add_distrib, hstep, Finset.sum_sub_distrib]; rfl
      simp_rw [hA_eq]; linarith [hA_swap, hsum_eq]
    have h2 : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C z u2 * H u3 z * H u1 z) =
        ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z) := by
      rw [← hcyc4 (fun u1 u2 u3 z => W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z))]
      exact Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ =>
        Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun z _ => by
          dsimp only [W4]; ring
    have h3 : ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C z u3 * H u1 z * H u2 z) =
        ∑ u1, ∑ u2, ∑ u3, ∑ z, W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z) := by
      rw [← hcyc4_2 (fun u1 u2 u3 z => W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z))]
      exact Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ =>
        Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun z _ => by
          dsimp only [W4]; ring
    have hsplit : ∀ u1 u2 u3 : Fin n,
        ∑ z, W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z + C z u2 * H u3 z * H u1 z + C z u3 * H u1 z * H u2 z) =
        (∑ z, W4 u1 u2 u3 z * (C z u1 * H u2 z * H u3 z)) +
        (∑ z, W4 u1 u2 u3 z * (C z u2 * H u3 z * H u1 z)) +
        (∑ z, W4 u1 u2 u3 z * (C z u3 * H u1 z * H u2 z)) := fun _ _ _ => by simp_rw [mul_add, Finset.sum_add_distrib]
    simp_rw [hsplit, Finset.sum_add_distrib]
    linarith [hsingle_sym, h2, h3]
  have hmain : (3 * a - 1) * subGapTriple H x + (3 / 2) * Q2 - (1 / 2) * subK4 H (gapMat C) x ≤
      3 * ∑ v, ∑ w, x v * x w * H v w * commonGapMat H x v w * commonOutMat C x v w := by
    linarith [hsum_ineq, hRHS, hT1, hT2, hT3]
  exact ⟨hK4_le, hmain, by linarith [hmain, hK4_le]⟩

/-- **Corollary 2A (Edge-Triangle-Regular Closure, `Round 1 Cor 2A`):**
    If `q_{vw} = q_0 > 0` on all gap pairs `G_{vw} > 0`, then
    `2 T_3 - (3a - 1)² ≥ ((3a - 1) / q_0) Z`, closing `SharpCubicHolds` for all `a ≥ 1/3`. -/
theorem edge_triangle_regular_sharp_cubic {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a q0 : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (hq0 : 0 < q0)
    (hreg : ∀ v w : Fin n, 0 < gapMat C v w → commonGapMat (gapMat C) x v w = q0) :
    (((3 * a - 1) / q0) * gapTriple C x ≤ 2 * tracePow C x 3 - (3 * a - 1) ^ 2) ∧
    (1 / 3 ≤ a → SharpCubicHolds C x a) := by
  have hcorr := (subgraph_three_vertex_correlation h heq (fun i j => gapMat_symm C j i)
    (gapMat_nonneg h) (fun _ _ => le_rfl)).2.2
  have hZ_eq : subGapTriple (gapMat C) x = gapTriple C x := by
    unfold subGapTriple commonGapMat gapTriple
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    change x v * x w * gapMat C v w * ∑ z : Fin n, x z * gapMat C v z * gapMat C w z = _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by
      rw [gapMat_symm C z v]; ring
  have hQ2_eq : ∑ v : Fin n, ∑ w : Fin n, x v * x w * gapMat C v w * (commonGapMat (gapMat C) x v w) ^ 2 =
      q0 * gapTriple C x := by
    rw [← hZ_eq]; unfold subGapTriple
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hg : 0 < gapMat C v w
    · rw [hreg v w hg]; ring
    · have hz : gapMat C v w = 0 := le_antisymm (le_of_not_gt hg) (gapMat_nonneg h v w)
      simp [hz]
  have hS_eq : ∑ v : Fin n, ∑ w : Fin n,
      x v * x w * gapMat C v w * commonGapMat (gapMat C) x v w * commonOutMat C x v w =
      q0 * SIn C x := by
    unfold SIn; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hg : 0 < gapMat C v w
    · rw [hreg v w hg]; ring
    · have hz : gapMat C v w = 0 := le_antisymm (le_of_not_gt hg) (gapMat_nonneg h v w)
      simp [hz]
  rw [hZ_eq, hQ2_eq, hS_eq] at hcorr
  have h3S : ((3 * a - 1) / q0) * gapTriple C x + gapTriple C x ≤ 3 * SIn C x := by
    have hdiv := div_le_div_of_nonneg_right hcorr (le_of_lt hq0)
    have hl : ((3 * a - 1) * gapTriple C x + q0 * gapTriple C x) / q0 =
        ((3 * a - 1) / q0) * gapTriple C x + gapTriple C x := by
      field_simp [ne_of_gt hq0]
    have hr : 3 * (q0 * SIn C x) / q0 = 3 * SIn C x := by field_simp [ne_of_gt hq0]
    linarith [hdiv, hl, hr]
  have hD := (hodge_theorem1_identities h heq).2.1
  have hbound : ((3 * a - 1) / q0) * gapTriple C x ≤ 2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
    linarith [h3S, hD]
  refine ⟨hbound, fun ha => ?_⟩
  have hZ_nn : 0 ≤ gapTriple C x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (h.x_nonneg k)) (gapMat_nonneg h i j)) (gapMat_nonneg h j k)) (gapMat_nonneg h k i)
  unfold SharpCubicHolds; rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)]
  have hnn : 0 ≤ ((3 * a - 1) / q0) * gapTriple C x :=
    mul_nonneg (div_nonneg (by linarith) (le_of_lt hq0)) hZ_nn
  linarith [hbound, hnn]

/-- **Universal Upgrade 3a (`Neon Hodge-DATG Round 1 Theorem 4`):**
    Exact Weighted Simplicial Bochner–Weitzenböck Identity on `Σ(W)`:
    `‖δ₁ u‖²_{2,w} + ‖δ₀* u‖₀² = (1/2) ∑ x_i x_j W_{ij} t_{ij} u_{ij}² + ∑ x_u x_v x_w G_{vw} U_{uv} U_{uw}`. -/
theorem weighted_bochner_weitzenbock {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hskew : ∀ i j : Fin n, u j i = -u i j) :
    let W := activeMat C
    let G := gapMat C
    let U : Fin n → Fin n → ℝ := fun i j => W i j * u i j
    let t : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, x k * W i k * W j k
    (1 / 6) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * (W i j * W j k * W k i) * (u i j + u j k + u k i) ^ 2) +
      (∑ i : Fin n, x i * (∑ j : Fin n, x j * W i j * u i j) ^ 2) =
    (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, x i * x j * W i j * t i j * u i j ^ 2) +
      (∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        x v * x w * x z * G w z * U v w * U v z) := by
  intro W G U t
  have hW_sym : ∀ i j : Fin n, W i j = W j i := fun i j => by
    dsimp [W, activeMat]; rw [gapMat_symm C j i]
  have hU_skew : ∀ i j : Fin n, U j i = -U i j := fun i j => by
    dsimp [U]; rw [hW_sym j i, hskew i j]; ring
  let w3 (i j k : Fin n) : ℝ := x i * x j * x k * (W i j * W j k * W k i)
  have hw3_cyc : ∀ i j k, w3 j k i = w3 i j k := fun i j k => by dsimp [w3]; ring
  have hsq_term : ∑ i, ∑ j, ∑ k, w3 i j k * u i j ^ 2 =
      ∑ i, ∑ j, x i * x j * W i j * t i j * u i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [w3, t]; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [hW_sym k i]; ring
  have hsq_c1 : ∑ i, ∑ j, ∑ k, w3 i j k * u j k ^ 2 = ∑ i, ∑ j, ∑ k, w3 i j k * u i j ^ 2 := by
    rw [← triple_sum_cyc (fun i j k => w3 i j k * u i j ^ 2)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by dsimp only [w3]; ring
  have hsq_c2 : ∑ i, ∑ j, ∑ k, w3 i j k * u k i ^ 2 = ∑ i, ∑ j, ∑ k, w3 i j k * u i j ^ 2 := by
    rw [← triple_sum_cyc2 (fun i j k => w3 i j k * u i j ^ 2)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by dsimp only [w3]; ring
  have hcr_c1 : ∑ i, ∑ j, ∑ k, w3 i j k * (u j k * u k i) =
      ∑ i, ∑ j, ∑ k, w3 i j k * (u i j * u j k) := by
    rw [← triple_sum_cyc (fun i j k => w3 i j k * (u i j * u j k))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by dsimp only [w3]; ring
  have hcr_c2 : ∑ i, ∑ j, ∑ k, w3 i j k * (u k i * u i j) =
      ∑ i, ∑ j, ∑ k, w3 i j k * (u i j * u j k) := by
    rw [← triple_sum_cyc2 (fun i j k => w3 i j k * (u i j * u j k))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by dsimp only [w3]; ring
  have hd1_exp : ∑ i, ∑ j, ∑ k, w3 i j k * (u i j + u j k + u k i) ^ 2 =
      3 * (∑ i, ∑ j, x i * x j * W i j * t i j * u i j ^ 2) +
      6 * (∑ i, ∑ j, ∑ k, w3 i j k * (u i j * u j k)) := by
    have hexp : ∀ i j k, w3 i j k * (u i j + u j k + u k i) ^ 2 =
        w3 i j k * u i j ^ 2 + w3 i j k * u j k ^ 2 + w3 i j k * u k i ^ 2 +
        2 * (w3 i j k * (u i j * u j k)) + 2 * (w3 i j k * (u j k * u k i)) +
        2 * (w3 i j k * (u k i * u i j)) := fun _ _ _ => by ring
    have hstep : ∀ i j, ∑ k, w3 i j k * (u i j + u j k + u k i) ^ 2 =
        (∑ k, w3 i j k * u i j ^ 2) + (∑ k, w3 i j k * u j k ^ 2) + (∑ k, w3 i j k * u k i ^ 2) +
        2 * (∑ k, w3 i j k * (u i j * u j k)) + 2 * (∑ k, w3 i j k * (u j k * u k i)) +
        2 * (∑ k, w3 i j k * (u k i * u i j)) := fun i j => by
      rw [Finset.sum_congr rfl fun k _ => hexp i j k]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hsq_term, hsq_c1, hsq_c2, hcr_c1, hcr_c2]
  have hcross_split : ∑ i, ∑ j, ∑ k, w3 i j k * (u i j * u j k) =
      (∑ v, ∑ w, ∑ z, x v * x w * x z * G w z * U v w * U v z) -
      (∑ i, x i * (∑ j, x j * W i j * u i j) ^ 2) := by
    have hpt : ∀ i j k, w3 i j k * (u i j * u j k) =
        x i * x j * x k * U i j * U j k - x i * x j * x k * G k i * U i j * U j k := fun i j k => by
      dsimp [w3, U, W, G, activeMat]; ring
    have hstep : ∀ i j, ∑ k, w3 i j k * (u i j * u j k) =
        (∑ k, x i * x j * x k * U i j * U j k) -
        (∑ k, x i * x j * x k * G k i * U i j * U j k) := fun i j => by
      rw [Finset.sum_congr rfl fun k _ => hpt i j k, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j]
    simp only [Finset.sum_sub_distrib]
    have hpart1 : ∑ i, ∑ j, ∑ k, x i * x j * x k * U i j * U j k =
        -(∑ i, x i * (∑ j, x j * W i j * u i j) ^ 2) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hU_eq : ∀ i, U j i = W j i * u j i := fun _ => rfl
      have hinner : ∑ i, ∑ k, x i * x j * x k * U i j * U j k =
          -(x j * (∑ i, x i * U j i) * (∑ k, x k * U j k)) := by
        calc ∑ i, ∑ k, x i * x j * x k * U i j * U j k
            = ∑ i, -(x j * (x i * U j i) * ∑ k, x k * U j k) :=
                Finset.sum_congr rfl fun i _ => by
                  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun k _ => by rw [hU_skew j i]; ring
          _ = -(x j * (∑ i, x i * U j i) * ∑ k, x k * U j k) := by
                rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hinner, show x j * (∑ i, x i * U j i) * (∑ k, x k * U j k) =
          x j * (∑ i, x i * U j i) ^ 2 by ring]
      dsimp [U]
      have : ∑ i, x i * (W j i * u j i) = ∑ i, x i * W j i * u j i :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
    have hpart2 : ∑ i, ∑ j, ∑ k, x i * x j * x k * G k i * U i j * U j k =
        -(∑ v, ∑ w, ∑ z, x v * x w * x z * G w z * U v w * U v z) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        rw [hU_skew j i]; dsimp [G]; rw [gapMat_symm C i k]; ring
    linarith [hpart1, hpart2]
  linarith [hd1_exp, hcross_split]

/-- **Universal Upgrade 3b (`Neon Hodge-DATG Round 1 Theorem 8(1)`):**
    Exact Reduced Tournament-Completion Concavity along `C + t • Δ` for any balanced
    orientation `Δ ≥ 0` of `G` (`Δ + Δᵀ = G`, `Δ x = (g / 2) 1`). -/
theorem reduced_tournament_completion_concavity {n : ℕ}
    {C Δ : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a t : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (hΔ_nn : ∀ i j : Fin n, 0 ≤ Δ i j)
    (hΔ_sum : ∀ i j : Fin n, Δ i j + Δ j i = gapMat C i j)
    (hΔ_bal : ∀ i : Fin n, rowScore Δ x i = meanGap C x / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let Ct : Matrix (Fin n) (Fin n) ℝ := C + t • Δ
    let at_ : ℝ := a + t * meanGap C x / 2
    let BΔ : ℝ := 6 * (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w * gapMat C v w * C v u * Δ w u) + 2 * gapTriple C x
    let D0 : ℝ := 2 * tracePow C x 3 - (3 * a - 1) ^ 2
    (2 * tracePow Ct x 3 - (3 * at_ - 1) ^ 2 =
      (1 - t) * (D0 + BΔ * t - 2 * tracePow Δ x 3 * t ^ 2)) ∧
    (0 ≤ D0 + BΔ - 2 * tracePow Δ x 3) ∧
    (0 ≤ tracePow Δ x 3) := by
  intro Ct at_ BΔ D0
  have hCt_sk : SoftKernel Ct x :=
    { x_nonneg := h.x_nonneg
      x_sum := h.x_sum
      C_nonneg := fun i j => add_nonneg (h.C_nonneg i j) (mul_nonneg ht0 (hΔ_nn i j))
      pair_le_one := fun i j => by
        change (C i j + t * Δ i j) + (C j i + t * Δ j i) ≤ 1
        have hstep : (C i j + t * Δ i j) + (C j i + t * Δ j i) =
            C i j + C j i + t * gapMat C i j := by rw [← hΔ_sum i j]; ring
        have hg_nn : 0 ≤ gapMat C i j := gapMat_nonneg h i j
        have hg_def : gapMat C i j = 1 - C i j - C j i := rfl
        nlinarith [hstep, hg_nn, hg_def, ht1] }
  have hCt_eq : RowEqualized Ct x at_ := fun i => by
    dsimp [rowScore, Ct, at_]
    have hexp : ∀ j : Fin n, (C i j + t * Δ i j) * x j = C i j * x j + t * (Δ i j * x j) :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrC : ∑ j, C i j * x j = a := heq i
    have hrΔ : ∑ j, Δ i j * x j = meanGap C x / 2 := hΔ_bal i
    rw [hrC, hrΔ]; ring
  have hGt : ∀ i j : Fin n, gapMat Ct i j = (1 - t) * gapMat C i j := fun i j => by
    have h1 : Δ i j + Δ j i = 1 - C i j - C j i := hΔ_sum i j
    change 1 - (C i j + t * Δ i j) - (C j i + t * Δ j i) = (1 - t) * (1 - C i j - C j i)
    linear_combination -t * h1
  have hZt : gapTriple Ct x = (1 - t) ^ 3 * gapTriple C x := by
    unfold gapTriple; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hGt i j, hGt j k, hGt k i]; ring
  let M1 := ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    x u * x v * x w * gapMat C v w * C v u * Δ w u
  let M2 := ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    x u * x v * x w * gapMat C v w * Δ v u * Δ w u
  have hSIn_eq : SIn C x = ∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C v w * C v u * C w u := by
    unfold SIn commonOutMat
    calc ∑ v, ∑ w, x v * x w * gapMat C v w * ∑ u, x u * C v u * C w u
        = ∑ v, ∑ u, ∑ w, x u * x v * x w * gapMat C v w * C v u * C w u :=
            Finset.sum_congr rfl fun v _ => by
              calc ∑ w, x v * x w * gapMat C v w * ∑ u, x u * C v u * C w u
                  = ∑ w, ∑ u, x u * x v * x w * gapMat C v w * C v u * C w u :=
                      Finset.sum_congr rfl fun w _ => by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
                _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hSInt : SIn Ct x = (1 - t) * (SIn C x + 2 * t * M1 + t ^ 2 * M2) := by
    have hswap : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat C v w * Δ v u * C w u = M1 := by
      dsimp [M1]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
        rw [gapMat_symm C w v]; ring
    have h1 : SIn Ct x = ∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat Ct v w * Ct v u * Ct w u := by
      unfold SIn commonOutMat
      calc ∑ v, ∑ w, x v * x w * gapMat Ct v w * ∑ u, x u * Ct v u * Ct w u
          = ∑ v, ∑ u, ∑ w, x u * x v * x w * gapMat Ct v w * Ct v u * Ct w u :=
              Finset.sum_congr rfl fun v _ => by
                calc ∑ w, x v * x w * gapMat Ct v w * ∑ u, x u * Ct v u * Ct w u
                    = ∑ w, ∑ u, x u * x v * x w * gapMat Ct v w * Ct v u * Ct w u :=
                        Finset.sum_congr rfl fun w _ => by
                          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
                  _ = _ := Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h1, hSIn_eq]
    have hpt : ∀ u v w, x u * x v * x w * gapMat Ct v w * Ct v u * Ct w u =
        (1 - t) * (x u * x v * x w * gapMat C v w * C v u * C w u +
          t * (x u * x v * x w * gapMat C v w * C v u * Δ w u) +
          t * (x u * x v * x w * gapMat C v w * Δ v u * C w u) +
          t ^ 2 * (x u * x v * x w * gapMat C v w * Δ v u * Δ w u)) := fun u v w => by
      rw [hGt v w]; dsimp [Ct]; ring
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => hpt u v w]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    dsimp [M1, M2]; ring
  -- Exact identity `Z = 2 T_3(Δ) + 3 M2`
  have hZ_split : gapTriple C x = 2 * tracePow Δ x 3 + 3 * M2 := by
    have hT3_Δ : tracePow Δ x 3 = ∑ u, ∑ v, ∑ w, x u * x v * x w * Δ u v * Δ v w * Δ w u :=
      tracePow_three_triple Δ x
    have hrev : ∑ u, ∑ v, ∑ w, x u * x v * x w * Δ v u * Δ u w * Δ w v = tracePow Δ x 3 := by
      rw [hT3_Δ, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have hpt : ∀ u v w, x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u =
        x u * x v * x w * (Δ u v * Δ v w * Δ w u + Δ v u * Δ u w * Δ w v) +
        x u * x v * x w * gapMat C v w * Δ v u * Δ w u +
        x u * x v * x w * gapMat C w u * Δ w v * Δ u v +
        x u * x v * x w * gapMat C u v * Δ u w * Δ v w := fun u v w => by
      rw [← hΔ_sum u v, ← hΔ_sum v w, ← hΔ_sum w u]; ring
    have hc1 : ∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C w u * Δ w v * Δ u v = M2 := by
      dsimp [M2]
      rw [← triple_sum_cyc2 (fun u v w => x u * x v * x w * gapMat C w u * Δ w v * Δ u v)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have hc2 : ∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat C u v * Δ u w * Δ v w = M2 := by
      dsimp [M2]
      rw [← triple_sum_cyc (fun u v w => x u * x v * x w * gapMat C u v * Δ u w * Δ v w)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    unfold gapTriple
    have hstep : ∀ u v, ∑ w, x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u =
        (∑ w, x u * x v * x w * Δ u v * Δ v w * Δ w u) +
        (∑ w, x u * x v * x w * Δ v u * Δ u w * Δ w v) +
        (∑ w, x u * x v * x w * gapMat C v w * Δ v u * Δ w u) +
        (∑ w, x u * x v * x w * gapMat C w u * Δ w v * Δ u v) +
        (∑ w, x u * x v * x w * gapMat C u v * Δ u w * Δ v w) := fun u v => by
      have : ∀ w, x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u =
          x u * x v * x w * Δ u v * Δ v w * Δ w u +
          x u * x v * x w * Δ v u * Δ u w * Δ w v +
          x u * x v * x w * gapMat C v w * Δ v u * Δ w u +
          x u * x v * x w * gapMat C w u * Δ w v * Δ u v +
          x u * x v * x w * gapMat C u v * Δ u w * Δ v w := fun w => by linarith [hpt u v w]
      rw [Finset.sum_congr rfl fun w _ => this w]
      simp only [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hstep u v]
    simp only [Finset.sum_add_distrib]
    linarith [hT3_Δ, hrev, hc1, hc2]
  have hD0_id : D0 = 3 * SIn C x - gapTriple C x := (hodge_theorem1_identities h heq).2.1
  have hDt_id : 2 * tracePow Ct x 3 - (3 * at_ - 1) ^ 2 = 3 * SIn Ct x - gapTriple Ct x :=
    (hodge_theorem1_identities hCt_sk hCt_eq).2.1
  have hQ : 2 * tracePow Ct x 3 - (3 * at_ - 1) ^ 2 =
      (1 - t) * (D0 + BΔ * t - 2 * tracePow Δ x 3 * t ^ 2) := by
    rw [hDt_id, hSInt, hZt, hD0_id]
    have hD0_raw : D0 = 3 * SIn C x - gapTriple C x := hD0_id
    change 3 * ((1 - t) * (SIn C x + 2 * t * M1 + t ^ 2 * M2)) - (1 - t) ^ 3 * gapTriple C x =
      (1 - t) * ((3 * SIn C x - gapTriple C x) + (6 * M1 + 2 * gapTriple C x) * t -
        2 * tracePow Δ x 3 * t ^ 2)
    linear_combination -(1 - t) * t ^ 2 * hZ_split
  have hQ1_nn : 0 ≤ D0 + BΔ - 2 * tracePow Δ x 3 := by
    have heq1 : D0 + BΔ - 2 * tracePow Δ x 3 =
        3 * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * gapMat C v w * (C v u + Δ v u) * (C w u + Δ w u) := by
      rw [hD0_id, hSIn_eq]; dsimp [BΔ, M1, M2] at *
      have hswap : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * gapMat C v w * Δ v u * C w u = M1 := by
        dsimp [M1]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
          rw [gapMat_symm C w v]; ring
      have hpt : ∀ u v w,
          x u * x v * x w * gapMat C v w * (C v u + Δ v u) * (C w u + Δ w u) =
          x u * x v * x w * gapMat C v w * C v u * C w u +
          x u * x v * x w * gapMat C v w * C v u * Δ w u +
          x u * x v * x w * gapMat C v w * Δ v u * C w u +
          x u * x v * x w * gapMat C v w * Δ v u * Δ w u := fun _ _ _ => by ring
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => hpt u v w]
      simp only [Finset.sum_add_distrib, hswap]
      linarith [hZ_split]
    rw [heq1]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      Finset.sum_nonneg fun w _ => ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (h.x_nonneg u) (h.x_nonneg v)) (h.x_nonneg w))
      (gapMat_nonneg h v w)) (add_nonneg (h.C_nonneg v u) (hΔ_nn v u)))
      (add_nonneg (h.C_nonneg w u) (hΔ_nn w u))
  have hT3Δ_nn : 0 ≤ tracePow Δ x 3 := by
    rw [tracePow_three_triple]
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg u) (h.x_nonneg v))
        (h.x_nonneg w)) (hΔ_nn u v)) (hΔ_nn v w)) (hΔ_nn w u)
  exact ⟨hQ, hQ1_nn, hT3Δ_nn⟩

/-- Helper: exact ratio identity relating `FredholmBinomialHolds` to `fredholmNorm`
    for `q ≥ 3` and `q * a - 1 > 0`. -/
private lemma fredholm_sub_eq_norm_mul {q : ℕ} (hq : 3 ≤ q) (T : ℕ → ℝ) {a : ℝ}
    (hh : 0 < (q : ℝ) * a - 1) :
    (∑ j ∈ Finset.Icc 3 q, ((q : ℝ) * a - 1) ^ (q - j) / ((q - j).factorial : ℝ) * (T j / (j : ℝ))) -
      ((q : ℝ) * a - 1) ^ (q - 1) / (q.factorial : ℝ) =
    ((((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) / 6) * ((q : ℝ) * a - 1) ^ (q - 3) / (q.factorial : ℝ)) *
      fredholmNorm q T a := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hqf_ne : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos q).ne'
  have hdesc : ∀ j : ℕ, 3 ≤ j → j ≤ q →
      (q.factorial : ℝ) / ((q - j).factorial : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ∏ k ∈ Finset.Ico 3 j, ((q : ℝ) - k) := by
    intro j hj3 hjq
    induction j with
    | zero => omega
    | succ j ih =>
        by_cases hj2 : j = 2
        · subst hj2
          simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
          have hfac : q.factorial = q * (q - 1) * (q - 2) * (q - 3).factorial := by
            have h1 : q.factorial = q * (q - 1).factorial := by
              cases q with | zero => omega | succ m => simp [Nat.factorial_succ]
            have h2 : (q - 1).factorial = (q - 1) * (q - 2).factorial := by
              cases q with | zero => omega | succ m =>
                cases m with | zero => omega | succ r => simp [Nat.factorial_succ]
            have h3 : (q - 2).factorial = (q - 2) * (q - 3).factorial := by
              cases q with | zero => omega | succ m =>
                cases m with | zero => omega | succ r =>
                  cases r with | zero => omega | succ s => simp [Nat.factorial_succ]
            rw [h1, h2, h3]; ring
          have hq3_ne : ((q - 3).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (q - 3)).ne'
          rw [hfac]; push_cast [show 1 ≤ q by omega, show 2 ≤ q by omega]
          field_simp [hq3_ne]
        · have hj3' : 3 ≤ j := by omega
          have ih' := ih hj3' (by omega)
          rw [Finset.prod_Ico_succ_top hj3']
          have hsub : (q - j).factorial = (q - j) * (q - (j + 1)).factorial := by
            have : q - j = (q - (j + 1)) + 1 := by omega
            rw [this, Nat.factorial_succ]
          have hqjf_ne : ((q - (j + 1)).factorial : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.factorial_pos (q - (j + 1))).ne'
          have hqjf2_ne : ((q - j).factorial : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.factorial_pos (q - j)).ne'
          have hcast : ((q - j : ℕ) : ℝ) = (q : ℝ) - (j : ℝ) := by
            rw [Nat.cast_sub (by omega : j ≤ q)]
          calc (q.factorial : ℝ) / ((q - (j + 1)).factorial : ℝ)
              = ((q.factorial : ℝ) / ((q - j).factorial : ℝ)) * ((q - j : ℕ) : ℝ) := by
                  rw [hsub]; push_cast
                  have hne : ((q - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - j ≠ 0)
                  field_simp [hqjf_ne, hne]
            _ = _ := by rw [ih', hcast]; ring
  set coeff : ℝ := (((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) / 6) * ((q : ℝ) * a - 1) ^ (q - 3) / (q.factorial : ℝ)
  unfold fredholmNorm
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj3, hjq⟩ := Finset.mem_Icc.mp hj
    have hpow : ((q : ℝ) * a - 1) ^ (q - 3) = ((q : ℝ) * a - 1) ^ (q - j) * ((q : ℝ) * a - 1) ^ (j - 3) := by
      rw [← pow_add]; congr 1; omega
    have hprod_div : (∏ k ∈ Finset.Ico 3 j, (((q : ℝ) - k) / ((q : ℝ) * a - 1))) =
        (∏ k ∈ Finset.Ico 3 j, ((q : ℝ) - k)) / ((q : ℝ) * a - 1) ^ (j - 3) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
    have hhd := hdesc j hj3 hjq
    have hqjf_ne : ((q - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (q - j)).ne'
    have hph_ne : ((q : ℝ) * a - 1) ^ (j - 3) ≠ 0 := pow_ne_zero _ (ne_of_gt hh)
    have hden : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    rw [hprod_div]; dsimp only [coeff]; rw [hpow]
    calc ((q : ℝ) * a - 1) ^ (q - j) / ((q - j).factorial : ℝ) * (T j / (j : ℝ))
        = (((q.factorial : ℝ) / ((q - j).factorial : ℝ)) / (q.factorial : ℝ)) *
            ((q : ℝ) * a - 1) ^ (q - j) * (T j / (j : ℝ)) := by field_simp [hqf_ne, hqjf_ne, hden]
      _ = _ := by rw [hhd]; field_simp [hqf_ne, hph_ne, hden]
  · dsimp only [coeff]
    have hpow : ((q : ℝ) * a - 1) ^ (q - 1) = ((q : ℝ) * a - 1) ^ (q - 3) * ((q : ℝ) * a - 1) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [hqf_ne, ne_of_gt hq_pos, ne_of_gt hq1_pos, ne_of_gt hq2_pos]

/-- Monotonicity of `fredholmNorm q T a` for all `q ≥ 7`, `a ≥ 1/3`, `T ≥ 0` (`Turn 65 §4.1 Eq. (22)`). -/
private lemma fredholmNorm_step_mono {q : ℕ} (hq : 7 ≤ q) {T : ℕ → ℝ} (hT : ∀ j, 0 ≤ T j)
    {a : ℝ} (ha : 1 / 3 ≤ a) :
    fredholmNorm q T a ≤ fredholmNorm (q + 1) T a := by
  have hqR : (7 : ℝ) ≤ q := by exact_mod_cast hq
  have hh1 : 0 < (q : ℝ) * a - 1 := by nlinarith
  have hh2 : 0 < ((q + 1 : ℕ) : ℝ) * a - 1 := by push_cast; nlinarith
  have hL : ∑ j ∈ Finset.Icc 3 q,
      (6 / (j : ℝ)) * T j * ∏ k ∈ Finset.Ico 3 j, (((q : ℝ) - k) / ((q : ℝ) * a - 1)) ≤
      ∑ j ∈ Finset.Icc 3 (q + 1),
      (6 / (j : ℝ)) * T j * ∏ k ∈ Finset.Ico 3 j, ((((q + 1 : ℕ) : ℝ) - k) / (((q + 1 : ℕ) : ℝ) * a - 1)) := by
    have hsub : Finset.Icc 3 q ⊆ Finset.Icc 3 (q + 1) :=
      Finset.Icc_subset_Icc_right (Nat.le_succ q)
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_)
    · obtain ⟨hj3, hjq⟩ := Finset.mem_Icc.mp hj
      have hc_nn : 0 ≤ (6 / (j : ℝ)) * T j :=
        mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg j)) (hT j)
      refine mul_le_mul_of_nonneg_left ?_ hc_nn
      have hpm : ∀ m : ℕ, 3 ≤ m → m ≤ q →
          (∏ k ∈ Finset.Ico 3 m, (((q : ℝ) - k) / ((q : ℝ) * a - 1))) ≤
          (∏ k ∈ Finset.Ico 3 m, ((((q + 1 : ℕ) : ℝ) - k) / (((q + 1 : ℕ) : ℝ) * a - 1))) := by
        intro m hm3 hmq
        induction m, hm3 using Nat.le_induction with
        | base => simp
        | succ r hr3 ih =>
            rw [Finset.prod_Ico_succ_top hr3, Finset.prod_Ico_succ_top hr3]
            have hnn1 : 0 ≤ ∏ k ∈ Finset.Ico 3 r, (((q : ℝ) - k) / ((q : ℝ) * a - 1)) :=
              Finset.prod_nonneg fun k hk => by
                have : (k : ℝ) < q := by
                  have := (Finset.mem_Ico.mp hk).2; exact_mod_cast (by omega : k < q)
                exact div_nonneg (by linarith) (le_of_lt hh1)
            have hfac_nn : 0 ≤ ((q : ℝ) - r) / ((q : ℝ) * a - 1) := by
              have : (r : ℝ) < q := by exact_mod_cast (by omega : r < q)
              exact div_nonneg (by linarith) (le_of_lt hh1)
            have hfac_le : ((q : ℝ) - r) / ((q : ℝ) * a - 1) ≤
                (((q + 1 : ℕ) : ℝ) - r) / (((q + 1 : ℕ) : ℝ) * a - 1) := by
              have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
              rw [div_le_div_iff₀ hh1 hh2]; push_cast; nlinarith [ha, hr3R]
            exact mul_le_mul (ih (by omega)) hfac_le hfac_nn
              (le_trans hnn1 (ih (by omega)))
      exact hpm j hj3 hjq
    · have hc_nn : 0 ≤ (6 / (j : ℝ)) * T j :=
        mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg j)) (hT j)
      have hjq1 := (Finset.mem_Icc.mp hj).2
      refine mul_nonneg hc_nn (Finset.prod_nonneg fun k hk => ?_)
      have hk_lt : (k : ℝ) < (q + 1 : ℕ) := by
        have := (Finset.mem_Ico.mp hk).2; exact_mod_cast (by omega : k < q + 1)
      exact div_nonneg (by linarith) (le_of_lt hh2)
  have hR : 6 * (((q + 1 : ℕ) : ℝ) * a - 1) ^ 2 / (((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - 1) * (((q + 1 : ℕ) : ℝ) - 2)) ≤
      6 * ((q : ℝ) * a - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) := by
    have hd1 : 0 < ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - 1) * (((q + 1 : ℕ) : ℝ) - 2) := by
      push_cast; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hd2 : 0 < (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rw [div_le_div_iff₀ hd1 hd2]; push_cast
    have ha_pos : 0 < a := by linarith
    set p : ℝ := (q : ℝ) - 7
    set b : ℝ := 3 - 1 / a
    have hp_nn : 0 ≤ p := by dsimp [p]; linarith
    have hb_nn : 0 ≤ b := by
      dsimp [b]; rw [sub_nonneg, div_le_iff₀ ha_pos]; linarith
    have hpoly : 0 ≤ 3 * b ^ 2 + 4 * b * p + 14 * b + p ^ 2 + 5 * p + 3 := by positivity
    have hfact :
        6 * ((q : ℝ) * a - 1) ^ 2 * (((q : ℝ) + 1) * ((q : ℝ) + 1 - 1) * ((q : ℝ) + 1 - 2)) -
        6 * (((q : ℝ) + 1) * a - 1) ^ 2 * ((q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2)) =
        6 * (q : ℝ) * ((q : ℝ) - 1) * a ^ 2 *
          (3 * b ^ 2 + 4 * b * p + 14 * b + p ^ 2 + 5 * p + 3) := by
      dsimp [p, b]; field_simp [ne_of_gt ha_pos]; ring
    have hpos_rhs : 0 ≤ 6 * (q : ℝ) * ((q : ℝ) - 1) * a ^ 2 *
        (3 * b ^ 2 + 4 * b * p + 14 * b + p ^ 2 + 5 * p + 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg a)) hpoly
    linarith [hfact, hpos_rhs]
  unfold fredholmNorm; linarith

/-- **Universal Upgrade 4 (`Turn 65 §4.1 Eq. (21)`):**
    Exact 5-cutoff all-`q` Fredholm–Binomial reduction for every soft kernel with `a ≥ 1/3`:
    checking `q ∈ {3, 4, 5, 6, 7}` is necessary and sufficient for **all `q ≥ 3`**. -/
theorem fredholm_five_cutoff_equiv {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (ha : 1 / 3 ≤ a) :
    (∀ q : ℕ, 3 ≤ q → FredholmBinomialHolds q C x a) ↔
    (∀ q ∈ Finset.Icc 3 7, FredholmBinomialHolds q C x a) := by
  constructor
  · intro hall q hq; exact hall q (Finset.mem_Icc.mp hq).1
  · intro h5 q hq
    by_cases hle7 : q ≤ 7
    · exact h5 q (Finset.mem_Icc.mpr ⟨hq, hle7⟩)
    · push Not at hle7
      have h7 := h5 7 (by decide)
      have hiff : ∀ r : ℕ, 7 ≤ r → (FredholmBinomialHolds r C x a ↔ 0 ≤ fredholmNorm r (tracePow C x) a) := by
        intro r hr
        have hhh : 0 < (r : ℝ) * a - 1 := by
          have : (7 : ℝ) ≤ r := by exact_mod_cast hr
          nlinarith
        have hpos_c : 0 < ((((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2)) / 6) *
            ((r : ℝ) * a - 1) ^ (r - 3) / (r.factorial : ℝ)) := by
          have hrR : (7 : ℝ) ≤ r := by exact_mod_cast hr
          have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
          exact div_pos (mul_pos (div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
            (by norm_num)) (pow_pos hhh _)) hfac
        unfold FredholmBinomialHolds
        rw [max_eq_right (le_of_lt hhh)]
        have hid := fredholm_sub_eq_norm_mul (by omega : 3 ≤ r) (tracePow C x) hhh
        constructor
        · intro hF
          have hnn : 0 ≤ (∑ j ∈ Finset.Icc 3 r, ((r : ℝ) * a - 1) ^ (r - j) /
              ((r - j).factorial : ℝ) * (tracePow C x j / (j : ℝ))) -
              ((r : ℝ) * a - 1) ^ (r - 1) / (r.factorial : ℝ) := sub_nonneg.mpr hF
          rw [hid] at hnn; exact nonneg_of_mul_nonneg_right hnn hpos_c
        · intro hn; have := mul_nonneg (le_of_lt hpos_c) hn; linarith [hid]
      have h7n : 0 ≤ fredholmNorm 7 (tracePow C x) a := (hiff 7 le_rfl).mp h7
      have hqn : 0 ≤ fredholmNorm q (tracePow C x) a := by
        have hmono : ∀ r : ℕ, 7 ≤ r → fredholmNorm 7 (tracePow C x) a ≤ fredholmNorm r (tracePow C x) a := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base => exact le_rfl
          | succ m hm ih => exact le_trans ih (fredholmNorm_step_mono hm (tracePow_nonneg h) ha)
        exact le_trans h7n (hmono q (le_of_lt hle7))
      exact (hiff q (le_of_lt hle7)).mpr hqn

/-- **Supercritical 5-Cutoff Corollary (`Turn 65 §4.1`):**
    If every soft kernel with `a ≥ 1/3` satisfies `FredholmBinomialHolds` at `q ∈ {3, 4, 5, 6, 7}`,
    then `FredholmBinomialHolds q` — and hence `∃ j ∈ [3, q], T_j > 0` for `a > 1/3` — holds
    for **every `q ≥ 3`**. -/
theorem fredholm_five_cutoff_supercritical_allQ
    (h5 : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → HasMinScore C x a → 1 / 3 ≤ a →
      ∀ q ∈ Finset.Icc 3 7, FredholmBinomialHolds q C x a) :
    ∀ (q : ℕ), 3 ≤ q → ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → HasMinScore C x a → 1 / 3 ≤ a →
      FredholmBinomialHolds q C x a ∧ (1 / 3 < a → ∃ j ∈ Finset.Icc 3 q, 0 < tracePow C x j) := by
  intro q hq n C x a hSK hMin ha
  have hF := (fredholm_five_cutoff_equiv hSK ha).mpr (h5 n C x a hSK hMin ha) q hq
  refine ⟨hF, fun ha_gt => ?_⟩
  have hq_inv : 1 / (q : ℝ) ≤ 1 / 3 := by
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
    exact one_div_le_one_div_of_le (by norm_num) hqR
  exact fredholm_binomial_implies_weighted_allQCH hq (lt_of_le_of_lt hq_inv ha_gt) hF

/-- **Open-Goal Bridge B (Sharpened Residual Wall — Upgraded with Hodge Thm 1):**
    To prove unrestricted `LiteralCH3`, it suffices to prove `SharpCubicHolds` ONLY on a
    finite least-order half-diagonal soft kernel counterexample inside `1 / 3 < a < (9 - √33) / 8`,
    with `max_i d_i ≤ 1 / 4`, PSD weighted-gap, `Z = 0`, `3 σ² ≥ Z`, and symmetric `C = Cᵀ`
    all already unconditionally excluded whenever row-equalized! -/
theorem sharp_cubic_residual_implies_literal_CH3
    (hres : ∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → IsHalfDiag C → HasMinScore C x a →
      1 / 3 < a → a < (9 - Real.sqrt 33) / 8 →
      (∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
        SoftKernel C' x' → IsHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a') →
      (RowEqualized C x a → ∃ i : Fin n, 1 / 4 < gapDeg C x i) →
      (RowEqualized C x a →
        ¬(Matrix.diagonal (fun i => Real.sqrt (x i)) * gapMat C *
          Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef) →
      (RowEqualized C x a → 0 < gapTriple C x) →
      (RowEqualized C x a → 3 * gapVar C x < gapTriple C x) →
      (RowEqualized C x a → ¬∀ i j : Fin n, C i j = C j i) →
      SharpCubicHolds C x a) :
    LiteralCH3 := by
  classical
  refine sharp_cubic_implies_literal_CH3 ?_
  by_contra hnotall
  have hex : ∃ n : ℕ, ∃ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x ∧ IsHalfDiag C ∧ HasMinScore C x a ∧ ¬SharpCubicHolds C x a := by
    push Not at hnotall; exact hnotall
  let n0 : ℕ := Nat.find hex
  obtain ⟨C0, x0, a0, hSK0, hHalf0, hMin0, hFail0⟩ := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra hle
    have hz : n0 = 0 := by omega
    have hsum := hSK0.x_sum
    have hzero : ∑ i : Fin n0, x0 i = 0 :=
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [hzero] at hsum; norm_num at hsum
  have hlo0 : 1 / 3 < a0 := by
    by_contra hle; push Not at hle
    apply hFail0
    unfold SharpCubicHolds
    rw [max_eq_left (by linarith : 3 * a0 - 1 ≤ 0), zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (tracePow_nonneg hSK0 3)
  have hhi0 : a0 < (9 - Real.sqrt 33) / 8 := by
    by_contra hle; push Not at hle
    exact hFail0 (frontier_mean_gap_threshold hSK0 hMin0 hle)
  have hLeast0 : ∀ (m : ℕ), m < n0 →
      ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
        SoftKernel C' x' → IsHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a' := by
    intro m hm C' x' a' hSK' hHalf' hMin'
    by_contra hfail'
    exact Nat.find_min hex hm ⟨C', x', a', hSK', hHalf', hMin', hfail'⟩
  have hNotQuarter0 : RowEqualized C0 x0 a0 → ∃ i : Fin n0, 1 / 4 < gapDeg C0 x0 i := by
    intro heq0
    by_contra hle; push Not at hle
    exact hFail0 (frontier_max_gap_quarter hn0_pos hSK0 heq0 hle)
  have hNotPSD0 : RowEqualized C0 x0 a0 →
      ¬(Matrix.diagonal (fun i => Real.sqrt (x0 i)) * gapMat C0 *
        Matrix.diagonal (fun i => Real.sqrt (x0 i))).PosSemidef := by
    intro heq0 hpsd0
    have hs5 : (5 : ℝ) < Real.sqrt 33 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have ha0_hi : a0 ≤ 1 / 2 := by linarith
    exact hFail0 (frontier_psd_gap hSK0 heq0 hlo0 ha0_hi hpsd0)
  have hPosZ0 : RowEqualized C0 x0 a0 → 0 < gapTriple C0 x0 := by
    intro heq0
    have hZnn : 0 ≤ gapTriple C0 x0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hSK0.x_nonneg i)
          (hSK0.x_nonneg j)) (hSK0.x_nonneg k)) (gapMat_nonneg hSK0 i j))
          (gapMat_nonneg hSK0 j k)) (gapMat_nonneg hSK0 k i)
    by_contra hle; push Not at hle
    exact hFail0 (sharp_cubic_of_gap_triple_zero hSK0 heq0 (le_antisymm hle hZnn))
  have hLowVar0 : RowEqualized C0 x0 a0 → 3 * gapVar C0 x0 < gapTriple C0 x0 := by
    intro heq0
    by_contra hle; push Not at hle
    exact hFail0 (sharp_cubic_of_high_gap_var hSK0 heq0 hle)
  have hNotSym0 : RowEqualized C0 x0 a0 → ¬∀ i j : Fin n0, C0 i j = C0 j i := by
    intro heq0 hsym0
    have hg0 : meanGap C0 x0 ≤ 1 / 3 := by
      rw [meanGap_eq_of_rowEq hSK0.x_sum heq0]; linarith
    exact hFail0 (sharp_cubic_of_symmetric_le_third hSK0 heq0 hsym0 hg0)
  exact hFail0 (hres n0 hn0_pos C0 x0 a0 hSK0 hHalf0 hMin0 hlo0 hhi0 hLeast0 hNotQuarter0
    hNotPSD0 hPosZ0 hLowVar0 hNotSym0)

/-- **Open-Goal Bridge C1:** `PureCutUniformDescent q` implies `WeightedAllQCH q`. -/
theorem pure_cut_descent_implies_weighted_allQCH {q : ℕ} (hq : 3 ≤ q)
    (hcut : PureCutUniformDescent q) : WeightedAllQCH q := by
  intro n C x a h hzd hmin ha_lo
  have hobj := hcut n C x a h hzd hmin
  unfold cutObjective at hobj
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hf_pos : 0 < fCH q a := by
    unfold fCH
    have hdiff : 0 < a - 1 / (q : ℝ) := by linarith
    rw [max_eq_right (le_of_lt hdiff)]
    positivity
  have hsum_pos : 0 < ∑ j ∈ Finset.Icc 3 q, (6 / (j : ℝ)) * tracePow C x j := by linarith
  by_contra hnone; push Not at hnone
  have hle : ∑ j ∈ Finset.Icc 3 q, (6 / (j : ℝ)) * tracePow C x j ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (Nat.cast_nonneg j)) (hnone j hj)
  linarith

/-- **Open-Goal Bridge C2:** `PureCutUniformDescent q` implies strict literal all-`q` CH
    (`q * outDeg v > n → hasDirectedCycleLe q`). -/
theorem pure_cut_descent_implies_strict_allQCH {q : ℕ} (hq : 3 ≤ q)
    (hcut : PureCutUniformDescent q) :
    ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      (∀ v : Fin n, n < q * D.outDeg v) → D.hasDirectedCycleLe q := by
  intro n hn D hdeg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hsk : SoftKernel D.adjMat x :=
    { C_nonneg := D.adjMat_nonneg
      pair_le_one := D.adjMat_pair_le_one
      x_nonneg := fun _ => by dsimp [x]; positivity
      x_sum := by simp [x, Finset.sum_const, ne_of_gt hnR] }
  have hzd : IsZeroDiag D.adjMat := D.adjMat_diag
  let d : ℕ := n / q + 1
  have hqd : n < q * d := by
    dsimp [d]; have := Nat.div_add_mod n q; have := Nat.mod_lt n (by omega : 0 < q); nlinarith
  let a : ℝ := (d : ℝ) / n
  have ha_lo : 1 / (q : ℝ) < a := by
    dsimp [a]; rw [div_lt_div_iff₀ hq_pos hnR]
    have : (n : ℝ) < (q : ℝ) * (d : ℝ) := by exact_mod_cast hqd
    linarith
  have hmin : HasMinScore D.adjMat x a := fun v => by
    dsimp [rowScore, x, a]; rw [← Finset.sum_mul, D.adjMat_row_sum v, ← div_eq_mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hnR)
    have hdv : d ≤ D.outDeg v := by
      have hv := hdeg v
      have : n / q < D.outDeg v := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by linarith [hv])
      dsimp [d]; omega
    exact_mod_cast hdv
  obtain ⟨j, hj, hTpos⟩ := pure_cut_descent_implies_weighted_allQCH hq hcut n D.adjMat x a hsk hzd hmin ha_lo
  rw [tracePow_uniform_eq] at hTpos
  have htr_pos : 0 < (D.adjMat ^ j).trace := by
    by_contra hle; push Not at hle
    exact absurd (div_nonpos_of_nonpos_of_nonneg hle (pow_nonneg (le_of_lt hnR) j)) (not_le_of_gt hTpos)
  obtain ⟨v, hv⟩ := D.adjMat_pow_trace_pos_iff_walk j htr_pos
  have hj_mem := Finset.mem_Icc.mp hj
  exact ⟨j, by omega, hj_mem.2, v, hv⟩

/-- **Universal `(1/3, 3/8)` Wall Engine (`Neon Round 2 Theorem D2`):
    Universal Strict Resolvent Accretivity.**
    For EVERY row-equalized soft kernel `(C, x)` with `1/4 < a ≤ 1/2` (`g = 1 - 2a`),
    `0 ≤ z`, and `z √(g - g²) < 2` (in particular **`z = 3` for ALL `1/3 ≤ a ≤ 1/2`** and
    **`z = 4` for ALL `1/4 < a ≤ 1/2`**), the symmetrized matrix `1 + z • Mtilde` has
    strictly positive definite symmetric part (and hence is invertible!). -/
theorem universal_resolvent_accretivity {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a z : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (ha_lo : 1 / 4 < a) (ha_hi : a ≤ 1 / 2)
    (hz_nn : 0 ≤ z) (hz_lt : z * Real.sqrt ((1 - 2 * a) - (1 - 2 * a) ^ 2) < 2) :
    let v : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Mtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal v * C * Matrix.diagonal v
    let g : ℝ := 1 - 2 * a
    (∀ y : Fin n → ℝ,
      (1 - (z / 2) * Real.sqrt (g - g ^ 2)) * (∑ i : Fin n, y i ^ 2) ≤
        ∑ i : Fin n, y i * (y i + z * ∑ j : Fin n, Mtilde i j * y j)) ∧
    (∀ y : Fin n → ℝ, y ≠ 0 →
      0 < ∑ i : Fin n, y i * (y i + z * ∑ j : Fin n, Mtilde i j * y j)) ∧
    (∀ y : Fin n → ℝ, (∀ i : Fin n, y i + z * ∑ j : Fin n, Mtilde i j * y j = 0) → y = 0) := by
  intro v Mtilde g
  have hg_nn : 0 ≤ g := by dsimp [g]; linarith
  have hg_lt : g < 1 / 2 := by dsimp [g]; linarith
  have h1g_pos : 0 < 1 - g := by linarith
  have hv_sq : ∀ i : Fin n, v i * v i = x i := fun i => Real.mul_self_sqrt (h.x_nonneg i)
  have hG_eq : meanGap C x = g := meanGap_eq_of_rowEq h.x_sum heq
  have hbound : ∀ y : Fin n → ℝ,
      (1 - (z / 2) * Real.sqrt (g - g ^ 2)) * (∑ i : Fin n, y i ^ 2) ≤
        ∑ i : Fin n, y i * (y i + z * ∑ j : Fin n, Mtilde i j * y j) := by
    intro y
    let Gtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal v * gapMat C * Matrix.diagonal v
    have hM_ent : ∀ i j, Mtilde i j = v i * v j * C i j := fun _ _ => by
      simp [Mtilde, Matrix.mul_apply, Matrix.diagonal_apply]; ring
    have hG_ent : ∀ i j, Gtilde i j = v i * v j * gapMat C i j := fun _ _ => by
      simp [Gtilde, Matrix.mul_apply, Matrix.diagonal_apply]; ring
    let α : ℝ := ∑ i : Fin n, v i * y i
    let w : Fin n → ℝ := fun i => y i - α * v i
    have hvw : ∑ i : Fin n, v i * w i = 0 := by
      have hexp : ∀ i : Fin n, v i * w i = v i * y i - α * (v i * v i) := fun i => by dsimp [w]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sq, h.x_sum, mul_one]
      exact sub_self α
    have hy_norm : ∑ i : Fin n, y i ^ 2 = α ^ 2 + ∑ i : Fin n, w i ^ 2 := by
      have : ∀ i : Fin n, y i ^ 2 = α ^ 2 * (v i * v i) + 2 * α * (v i * w i) + w i ^ 2 := fun i => by
        dsimp [w]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sq, h.x_sum, hvw]; ring
    have hquad_eq : ∑ i : Fin n, y i * (y i + z * ∑ j : Fin n, Mtilde i j * y j) =
        (∑ i : Fin n, y i ^ 2) + (z / 2) * (α ^ 2 - ∑ i : Fin n, ∑ j : Fin n, y i * Gtilde i j * y j) := by
      have hsym : 2 * (∑ i : Fin n, ∑ j : Fin n, y i * Mtilde i j * y j) =
          α ^ 2 - ∑ i : Fin n, ∑ j : Fin n, y i * Gtilde i j * y j := by
        have hsw : ∑ i : Fin n, ∑ j : Fin n, y i * Mtilde j i * y j =
            ∑ i : Fin n, ∑ j : Fin n, y i * Mtilde i j * y j :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
        have hadd : ∀ i j, Mtilde i j + Mtilde j i = v i * v j - Gtilde i j := fun i j => by
          rw [hM_ent i j, hM_ent j i, hG_ent i j]; dsimp [gapMat]; ring
        have hα2 : ∑ i : Fin n, ∑ j : Fin n, y i * (v i * v j) * y j = α ^ 2 := by
          dsimp [α]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        calc 2 * ∑ i, ∑ j, y i * Mtilde i j * y j
            = ∑ i, ∑ j, y i * (Mtilde i j + Mtilde j i) * y j := by
                simp_rw [mul_add, add_mul, Finset.sum_add_distrib, hsw]; ring
          _ = (∑ i, ∑ j, y i * (v i * v j) * y j) - ∑ i, ∑ j, y i * Gtilde i j * y j := by
                simp_rw [hadd, mul_sub, sub_mul, Finset.sum_sub_distrib]
          _ = α ^ 2 - ∑ i, ∑ j, y i * Gtilde i j * y j := by rw [hα2]
      have hMsum : ∑ i : Fin n, y i * (y i + z * ∑ j : Fin n, Mtilde i j * y j) =
          (∑ i : Fin n, y i ^ 2) + z * ∑ i : Fin n, ∑ j : Fin n, y i * Mtilde i j * y j := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hMsum, show z * ∑ i, ∑ j, y i * Mtilde i j * y j =
          (z / 2) * (2 * ∑ i, ∑ j, y i * Mtilde i j * y j) by ring, hsym]
    -- Orthogonal decomposition `yᵀ G̃ y = g α² + 2 α uᵀ w + wᵀ G_P w`!
    let u : Fin n → ℝ := fun i => v i * (gapDeg C x i - g)
    have hGv : ∀ i : Fin n, ∑ j : Fin n, Gtilde i j * v j = v i * gapDeg C x i := fun i => by
      dsimp [gapDeg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG_ent i j]; linear_combination (v i * gapMat C i j) * hv_sq j
    have hu_sq : ∑ i : Fin n, u i ^ 2 = gapVar C x := by
      dsimp [u, gapVar]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hG_eq]
      linear_combination (gapDeg C x i - meanGap C x) ^ 2 * hv_sq i
    have hGu_eq : ∑ i : Fin n, ∑ j : Fin n, y i * Gtilde i j * y j =
        g * α ^ 2 + 2 * α * (∑ i : Fin n, u i * w i) + ∑ i : Fin n, ∑ j : Fin n, w i * Gtilde i j * w j := by
      have hvGv : ∑ i : Fin n, ∑ j : Fin n, v i * Gtilde i j * v j = g := by
        have h1 : ∀ i, ∑ j, v i * Gtilde i j * v j = x i * gapDeg C x i := fun i => by
          calc _ = v i * ∑ j, Gtilde i j * v j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = v i * (v i * gapDeg C x i) := by rw [hGv i]
            _ = x i * gapDeg C x i := by rw [← mul_assoc, hv_sq i]
        simp_rw [h1]; exact hG_eq
      have hvGw : ∑ i : Fin n, ∑ j : Fin n, v i * Gtilde i j * w j = ∑ i : Fin n, u i * w i := by
        rw [Finset.sum_comm]
        have hsub : ∑ j, (v j * gapDeg C x j) * w j = ∑ j, u j * w j := by
          dsimp [u]
          have : ∀ j, v j * (gapDeg C x j - g) * w j = (v j * gapDeg C x j) * w j - g * (v j * w j) := fun _ => by ring
          simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hvw, mul_zero, sub_zero]
        rw [← hsub]; exact Finset.sum_congr rfl fun j _ => by
          have : ∑ i, v i * Gtilde i j * w j = (∑ i, Gtilde j i * v i) * w j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by
              rw [hG_ent i j, hG_ent j i, gapMat_symm C j i]; ring
          rw [this, hGv j]
      have hwGv : ∑ i : Fin n, ∑ j : Fin n, w i * Gtilde i j * v j = ∑ i : Fin n, u i * w i := by
        rw [← hvGw, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hG_ent i j, hG_ent j i, gapMat_symm C j i]; ring
      have hexp : ∀ i j, y i * Gtilde i j * y j =
          α ^ 2 * (v i * Gtilde i j * v j) + α * (v i * Gtilde i j * w j) +
          α * (w i * Gtilde i j * v j) + w i * Gtilde i j * w j := fun i j => by
        dsimp [w]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hvGv, hvGw, hwGv]; ring
    -- Frobenius norm of projected `G_P`: `tr(G_P²) = tr(G̃²) - g² - 2 σ² ≤ g - g² - 2 σ²`!
    let GP : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      Gtilde i j - g * v i * v j - v i * u j - u i * v j
    have hwGw_eq : ∑ i : Fin n, ∑ j : Fin n, w i * Gtilde i j * w j =
        ∑ i : Fin n, ∑ j : Fin n, w i * GP i j * w j := by
      have hv_zero1 : ∑ i : Fin n, ∑ j : Fin n, w i * (g * v i * v j) * w j = 0 := by
        have h1 : ∀ i, ∑ j, w i * (g * v i * v j) * w j = (g * w i * v i) * ∑ j, v j * w j := fun i => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h1, hvw, mul_zero, Finset.sum_const_zero]
      have hv_zero2 : ∑ i : Fin n, ∑ j : Fin n, w i * (v i * u j) * w j = 0 := by
        rw [Finset.sum_comm]
        have h1 : ∀ j, ∑ i, w i * (v i * u j) * w j = (u j * w j) * ∑ i, v i * w i := fun j => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h1, hvw, mul_zero, Finset.sum_const_zero]
      have hv_zero3 : ∑ i : Fin n, ∑ j : Fin n, w i * (u i * v j) * w j = 0 := by
        have h1 : ∀ i, ∑ j, w i * (u i * v j) * w j = (u i * w i) * ∑ j, v j * w j := fun i => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h1, hvw, mul_zero, Finset.sum_const_zero]
      dsimp [GP]; simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, hv_zero1, hv_zero2, hv_zero3, sub_zero]
    have hGP_frob : ∑ i : Fin n, ∑ j : Fin n, GP i j ^ 2 ≤ g - g ^ 2 - 2 * gapVar C x := by
      have hvu : ∑ i : Fin n, v i * u i = 0 := by
        dsimp [u]
        have : ∀ i, v i * (v i * (gapDeg C x i - g)) = x i * gapDeg C x i - g * x i := fun i => by
          linear_combination (gapDeg C x i - g) * hv_sq i
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h.x_sum, mul_one]; exact sub_eq_zero.mpr hG_eq
      have htr_GP : ∑ i : Fin n, ∑ j : Fin n, GP i j ^ 2 =
          (∑ i : Fin n, ∑ j : Fin n, Gtilde i j ^ 2) - g ^ 2 - 2 * gapVar C x := by
        have hexp : ∀ i j, GP i j ^ 2 =
            Gtilde i j ^ 2 - 2 * g * (Gtilde i j * v i * v j) - 2 * (Gtilde i j * v i * u j) -
            2 * (Gtilde i j * u i * v j) + g ^ 2 * (x i * x j) + 2 * g * (x i * (v j * u j)) +
            2 * g * ((v i * u i) * x j) + x i * u j ^ 2 + u i ^ 2 * x j +
            2 * ((v i * u i) * (v j * u j)) := fun i j => by
          dsimp [GP]
          linear_combination
            (g ^ 2 * v j ^ 2 + 2 * g * v j * u j + u j ^ 2) * hv_sq i +
            (g ^ 2 * x i + 2 * g * (v i * u i) + u i ^ 2) * hv_sq j
        have ht1 : ∑ i, ∑ j, Gtilde i j * v i * v j = g := by
          have h1 : ∀ i, ∑ j, Gtilde i j * v i * v j = x i * gapDeg C x i := fun i => by
            calc _ = v i * ∑ j, Gtilde i j * v j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = v i * (v i * gapDeg C x i) := by rw [hGv i]
              _ = x i * gapDeg C x i := by rw [← mul_assoc, hv_sq i]
          simp_rw [h1]; exact hG_eq
        have ht2 : ∑ i, ∑ j, Gtilde i j * v i * u j = gapVar C x := by
          rw [Finset.sum_comm]
          have h1 : ∀ j, ∑ i, Gtilde i j * v i * u j = u j ^ 2 + g * (v j * u j) := fun j => by
            calc _ = (∑ i, Gtilde j i * v i) * u j := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by
                      rw [hG_ent i j, hG_ent j i, gapMat_symm C j i]; ring
              _ = (v j * gapDeg C x j) * u j := by rw [hGv j]
              _ = u j ^ 2 + g * (v j * u j) := by dsimp [u]; ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hu_sq, hvu, mul_zero, add_zero]
        have ht3 : ∑ i, ∑ j, Gtilde i j * u i * v j = gapVar C x := by
          rw [← ht2, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hG_ent i j, hG_ent j i, gapMat_symm C j i]; ring
        have hsum_step : ∀ (i : Fin n),
            ∑ j : Fin n, GP i j ^ 2 =
            (∑ j, Gtilde i j ^ 2) - 2 * g * (∑ j, Gtilde i j * v i * v j) -
            2 * (∑ j, Gtilde i j * v i * u j) - 2 * (∑ j, Gtilde i j * u i * v j) +
            g ^ 2 * (∑ j, x i * x j) + 2 * g * (∑ j, x i * (v j * u j)) +
            2 * g * (∑ j, (v i * u i) * x j) + (∑ j, x i * u j ^ 2) +
            (∑ j, u i ^ 2 * x j) + 2 * (∑ j, (v i * u i) * (v j * u j)) := fun i => by
          rw [show ∑ j : Fin n, GP i j ^ 2 =
              ∑ j : Fin n,
                (Gtilde i j ^ 2 - 2 * g * (Gtilde i j * v i * v j) - 2 * (Gtilde i j * v i * u j) -
                  2 * (Gtilde i j * u i * v j) + g ^ 2 * (x i * x j) + 2 * g * (x i * (v j * u j)) +
                  2 * g * ((v i * u i) * x j) + x i * u j ^ 2 + u i ^ 2 * x j +
                  2 * ((v i * u i) * (v j * u j))) from Finset.sum_congr rfl fun j _ => hexp i j]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [show ∑ i : Fin n, ∑ j : Fin n, GP i j ^ 2 =
            ∑ i : Fin n,
              ((∑ j, Gtilde i j ^ 2) - 2 * g * (∑ j, Gtilde i j * v i * v j) -
                2 * (∑ j, Gtilde i j * v i * u j) - 2 * (∑ j, Gtilde i j * u i * v j) +
                g ^ 2 * (∑ j, x i * x j) + 2 * g * (∑ j, x i * (v j * u j)) +
                2 * g * (∑ j, (v i * u i) * x j) + (∑ j, x i * u j ^ 2) +
                (∑ j, u i ^ 2 * x j) + 2 * (∑ j, (v i * u i) * (v j * u j))) from
            Finset.sum_congr rfl fun i _ => hsum_step i]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [ht1, ht2, ht3, h.x_sum, hu_sq, hvu, mul_zero, mul_one, Finset.sum_const_zero]
        rw [← Finset.sum_mul, h.x_sum]
        ring
      have hG2_le : ∑ i : Fin n, ∑ j : Fin n, Gtilde i j ^ 2 ≤ g := by
        calc _ = ∑ i, ∑ j, x i * x j * gapMat C i j ^ 2 :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  rw [hG_ent i j]; linear_combination (gapMat C i j ^ 2 * v j ^ 2) * hv_sq i +
                    (gapMat C i j ^ 2 * x i) * hv_sq j
          _ ≤ ∑ i, ∑ j, x i * x j * gapMat C i j :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (by nlinarith [gapMat_nonneg h i j, gapMat_le_one h i j])
                    (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
          _ = meanGap C x := by
                unfold meanGap gapDeg; exact Finset.sum_congr rfl fun i _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = g := hG_eq
      linarith [htr_GP, hG2_le]
    -- Cauchy–Schwarz bounds on `wᵀ G_P w` and `2 α (uᵀ w)`
    set W2 := ∑ i : Fin n, w i ^ 2
    have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hσ2_nn : 0 ≤ gapVar C x := gapVar_nonneg h
    have hFP_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, GP i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hwGP_le : ∑ i : Fin n, ∑ j : Fin n, w i * GP i j * w j ≤
        Real.sqrt (g - g ^ 2 - 2 * gapVar C x) * W2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
        (fun p : Fin n × Fin n => GP p.1 p.2) (fun p : Fin n × Fin n => w p.1 * w p.2)
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
      have hsq_w : ∑ i : Fin n, ∑ j : Fin n, (w i * w j) ^ 2 = W2 ^ 2 := by
        dsimp [W2]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hLHS_eq : ∑ i : Fin n, ∑ j : Fin n, GP i j * (w i * w j) =
          ∑ i : Fin n, ∑ j : Fin n, w i * GP i j * w j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hsq_w, hLHS_eq] at hcs
      have hsq_le : (∑ i, ∑ j, w i * GP i j * w j) ^ 2 ≤ (Real.sqrt (g - g ^ 2 - 2 * gapVar C x) * W2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_trans hFP_nn hGP_frob)]
        exact le_trans hcs (mul_le_mul_of_nonneg_right hGP_frob (sq_nonneg W2))
      have hrhs_nn : 0 ≤ Real.sqrt (g - g ^ 2 - 2 * gapVar C x) * W2 := by positivity
      exact le_of_abs_le ((sq_le_sq₀ (abs_nonneg _) hrhs_nn).mp (by rwa [sq_abs]))
    have hcross_le : 2 * α * (∑ i : Fin n, u i * w i) ≤ (1 - g) * α ^ 2 + gapVar C x / (1 - g) * W2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
      rw [hu_sq] at hcs
      have h1 : (∑ i, u i * w i) ^ 2 ≤ gapVar C x * W2 := hcs
      have hsq : 0 ≤ (Real.sqrt (1 - g) * α - (∑ i, u i * w i) / Real.sqrt (1 - g)) ^ 2 := sq_nonneg _
      have hs1 : Real.sqrt (1 - g) ^ 2 = 1 - g := Real.sq_sqrt (le_of_lt h1g_pos)
      have hs_pos : 0 < Real.sqrt (1 - g) := Real.sqrt_pos.mpr h1g_pos
      have h2 : 2 * α * (∑ i, u i * w i) ≤ (1 - g) * α ^ 2 + (∑ i, u i * w i) ^ 2 / (1 - g) := by
        have hid : (Real.sqrt (1 - g) * α - (∑ i, u i * w i) / Real.sqrt (1 - g)) ^ 2 =
            (1 - g) * α ^ 2 - 2 * α * (∑ i, u i * w i) + (∑ i, u i * w i) ^ 2 / (1 - g) := by
          field_simp [ne_of_gt hs_pos]; rw [hs1]; ring
        linarith
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt h1g_pos)
      rw [show gapVar C x * W2 / (1 - g) = gapVar C x / (1 - g) * W2 by ring] at hdiv
      linarith [h2, hdiv]
    -- Scalar inequality `√(g - g² - 2 σ²) + σ² / (1 - g) ≤ √(g - g²)` for `g < 1/2`!
    have hscalar : Real.sqrt (g - g ^ 2 - 2 * gapVar C x) + gapVar C x / (1 - g) ≤ Real.sqrt (g - g ^ 2) := by
      have hdisc_nn : 0 ≤ g - g ^ 2 - 2 * gapVar C x := le_trans hFP_nn hGP_frob
      have hgg_nn : 0 ≤ g - g ^ 2 := by nlinarith
      set s1 := Real.sqrt (g - g ^ 2)
      set s2 := Real.sqrt (g - g ^ 2 - 2 * gapVar C x)
      have hs1_le : s1 ≤ 1 - g := by
        have hsq : s1 ^ 2 ≤ (1 - g) ^ 2 := by rw [Real.sq_sqrt hgg_nn]; nlinarith
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (le_of_lt h1g_pos)).mp hsq
      have hs2_le : s2 ≤ s1 := Real.sqrt_le_sqrt (by linarith)
      have hdiff : s1 ^ 2 - s2 ^ 2 = 2 * gapVar C x := by
        rw [Real.sq_sqrt hgg_nn, Real.sq_sqrt hdisc_nn]; ring
      have hprod : (s1 - s2) * (s1 + s2) = 2 * gapVar C x := by linarith [hdiff]
      have hsum_le : s1 + s2 ≤ 2 * (1 - g) := by linarith [hs1_le, hs2_le]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hs2_le)
      rw [hprod] at hmul
      have := (div_le_iff₀ h1g_pos).mpr (by linarith : gapVar C x ≤ (s1 - s2) * (1 - g))
      linarith
    have hgap_le : (∑ i : Fin n, ∑ j : Fin n, y i * Gtilde i j * y j) - α ^ 2 ≤
        Real.sqrt (g - g ^ 2) * (∑ i : Fin n, y i ^ 2) := by
      have h1 : (∑ i, ∑ j, y i * Gtilde i j * y j) - α ^ 2 ≤
          (Real.sqrt (g - g ^ 2 - 2 * gapVar C x) + gapVar C x / (1 - g)) * W2 := by
        rw [hGu_eq, hwGw_eq]; linarith [hcross_le, hwGP_le]
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_right hscalar hW2_nn)
      have h3 : W2 ≤ ∑ i : Fin n, y i ^ 2 := by rw [hy_norm]; linarith [sq_nonneg α]
      exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
    rw [hquad_eq]; nlinarith [hgap_le, hz_nn]
  refine ⟨hbound, fun y hy => ?_, fun y hy0 => ?_⟩
  · have hpos_y : 0 < ∑ i : Fin n, y i ^ 2 := by
      by_contra hle; push Not at hle
      apply hy; funext i
      have hle_i := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (le_trans hle_i hle) (sq_nonneg (y i)))
    have hpos_c : 0 < 1 - (z / 2) * Real.sqrt (g - g ^ 2) := by linarith [hz_lt]
    exact lt_of_lt_of_le (mul_pos hpos_c hpos_y) (hbound y)
  · by_contra hne
    have hpos_y : 0 < ∑ i : Fin n, y i ^ 2 := by
      by_contra hle; push Not at hle
      apply hne; funext i
      have hle_i := Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (le_trans hle_i hle) (sq_nonneg (y i)))
    have hpos_c : 0 < 1 - (z / 2) * Real.sqrt (g - g ^ 2) := by linarith [hz_lt]
    have hzero : ∑ i : Fin n, y i * (y i + z * ∑ j : Fin n, Mtilde i j * y j) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hy0 i, mul_zero]
    linarith [mul_pos hpos_c hpos_y, hbound y, hzero]

/-- **Specialization (`z = 3`):** On every row-equalized soft kernel with `1/3 ≤ a ≤ 1/2`,
    `1 + 3 • Mtilde` is strictly accretive (hence invertible!). -/
theorem universal_resolvent_accretivity_z3 {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (ha_lo : 1 / 3 ≤ a) (ha_hi : a ≤ 1 / 2) :
    let v : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Mtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal v * C * Matrix.diagonal v
    (∀ y : Fin n → ℝ, y ≠ 0 →
      0 < ∑ i : Fin n, y i * (y i + 3 * ∑ j : Fin n, Mtilde i j * y j)) ∧
    (∀ y : Fin n → ℝ, (∀ i : Fin n, y i + 3 * ∑ j : Fin n, Mtilde i j * y j = 0) → y = 0) := by
  have hz : 3 * Real.sqrt ((1 - 2 * a) - (1 - 2 * a) ^ 2) < 2 := by
    have hsq : ((1 - 2 * a) - (1 - 2 * a) ^ 2) < 4 / 9 := by nlinarith [ha_lo, ha_hi]
    have hrt : Real.sqrt ((1 - 2 * a) - (1 - 2 * a) ^ 2) < 2 / 3 := by
      have := Real.sqrt_lt_sqrt (by nlinarith [ha_lo, ha_hi]) hsq
      rwa [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    linarith
  obtain ⟨_, hpos, hinv⟩ := universal_resolvent_accretivity h heq (by linarith) ha_hi (by norm_num) hz
  exact ⟨hpos, hinv⟩

/-- **Specialization (`z = 4`):** On every row-equalized soft kernel with `1/4 < a ≤ 1/2`,
    `1 + 4 • Mtilde` is strictly accretive (hence invertible!). -/
theorem universal_resolvent_accretivity_z4 {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (ha_lo : 1 / 4 < a) (ha_hi : a ≤ 1 / 2) :
    let v : Fin n → ℝ := fun i => Real.sqrt (x i)
    let Mtilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal v * C * Matrix.diagonal v
    (∀ y : Fin n → ℝ, y ≠ 0 →
      0 < ∑ i : Fin n, y i * (y i + 4 * ∑ j : Fin n, Mtilde i j * y j)) ∧
    (∀ y : Fin n → ℝ, (∀ i : Fin n, y i + 4 * ∑ j : Fin n, Mtilde i j * y j = 0) → y = 0) := by
  have hz : 4 * Real.sqrt ((1 - 2 * a) - (1 - 2 * a) ^ 2) < 2 := by
    have hsq : ((1 - 2 * a) - (1 - 2 * a) ^ 2) < 1 / 4 := by
      have : (1 / 4 : ℝ) - ((1 - 2 * a) - (1 - 2 * a) ^ 2) = (1 / 2 - (1 - 2 * a)) ^ 2 := by ring
      nlinarith [sq_pos_of_pos (show 0 < 1 / 2 - (1 - 2 * a) by linarith)]
    have hrt : Real.sqrt ((1 - 2 * a) - (1 - 2 * a) ^ 2) < 1 / 2 := by
      have := Real.sqrt_lt_sqrt (by nlinarith [ha_lo, ha_hi]) hsq
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    linarith
  obtain ⟨_, hpos, hinv⟩ := universal_resolvent_accretivity h heq ha_lo ha_hi (by norm_num) hz
  exact ⟨hpos, hinv⟩

/-! ### §5.3 Unequalized Hodge, `LinkTri` / Active-Odd-Cycle Packing & Finite-Minimal `hLeast` Engines -/

/-- Mean row score `s̄ = ∑_i x_i (C x)_i = (1 - g) / 2`. -/
def meanScore {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * rowScore C x i

/-- Out-score variance `Var(s) = ∑_i x_i ((C x)_i - s̄)²`. -/
def outScoreVar {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (rowScore C x i - meanScore C x) ^ 2

/-- Weighted skew divergence norm squared `‖U x‖_x² = ∑_i x_i (∑_j U_{ij} x_j)²`. -/
def skewDivSq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (∑ j : Fin n, skewFull C i j * x j) ^ 2

/-- Unequalized Sharp Cubic functional (`Neon #2 Thm 5.1`, Conjecture U-SC):
    `Φ(C, x) = 2 T_3(C, x) + 3 Var(s) - (3 s̄ - 1)²`. -/
def unequalizedPhi {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  2 * tracePow C x 3 + 3 * outScoreVar C x - (3 * meanScore C x - 1) ^ 2

/-- Exact identity `g = 1 - 2 s̄` for every `SoftKernel C x` (no `RowEqualized` needed). -/
lemma meanGap_eq_one_sub_two_meanScore {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x) :
    meanGap C x = 1 - 2 * meanScore C x := by
  unfold meanGap gapDeg meanScore rowScore
  have hsw : ∑ i : Fin n, ∑ j : Fin n, x i * x j * C j i =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * C i j :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have h1 : ∑ i : Fin n, ∑ j : Fin n, x i * x j = 1 := by
    rw [show ∑ i : Fin n, ∑ j : Fin n, x i * x j = (∑ i, x i) * (∑ j, x j) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm,
      h.x_sum, mul_one]
  have hL : ∑ i : Fin n, x i * ∑ j : Fin n, gapMat C i j * x j =
      (∑ i, ∑ j, x i * x j) - (∑ i, ∑ j, x i * x j * C i j) - (∑ i, ∑ j, x i * x j * C j i) := by
    have hstep : ∀ i : Fin n, x i * ∑ j : Fin n, gapMat C i j * x j =
        (∑ j, x i * x j) - (∑ j, x i * x j * C i j) - (∑ j, x i * x j * C j i) := fun i => by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => show
        x i * (gapMat C i j * x j) = x i * x j - x i * x j * C i j - x i * x j * C j i by
        dsimp [gapMat]; ring]
      simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => hstep i]
    simp only [Finset.sum_sub_distrib]
  have hms : ∑ i : Fin n, x i * ∑ j : Fin n, C i j * x j =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * C i j :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, h1, hsw, hms]; ring

/-- **Universal Upgrade A1 (`Neon #2 Theorem 5.1`):**
    Exact Unequalized Hodge Identity for **every** `SoftKernel C x`
    (no `RowEqualized`, no `HasMinScore`, no `IsHalfDiag`):
    `Φ(C, x) = 3 S_out + 3 σ² - Z` and `Φ(Cᵀ, x) = 3 S_in + 3 σ² - Z`. -/
theorem unequalized_hodge_identity {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x) :
    (unequalizedPhi C x = 3 * SOut C x + 3 * gapVar C x - gapTriple C x) ∧
    (unequalizedPhi C.transpose x = 3 * SIn C x + 3 * gapVar C x - gapTriple C x) := by
  have hmain : ∀ (D : Matrix (Fin n) (Fin n) ℝ), SoftKernel D x →
      unequalizedPhi D x = 3 * SOut D x + 3 * gapVar D x - gapTriple D x := by
    intro D hD
    set g := meanGap D x
    set sbar := meanScore D x
    have hg_eq : g = 1 - 2 * sbar := meanGap_eq_one_sub_two_meanScore hD
    have h1_sum : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w = 1 := by
      simp_rw [← Finset.mul_sum, hD.x_sum, mul_one]
      rw [show ∑ u : Fin n, ∑ v : Fin n, x u * x v = (∑ u, x u) * (∑ v, x v) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm,
        hD.x_sum, mul_one]
    have hsum_G1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * gapMat D v w = g := by
      have : ∀ u v : Fin n, ∑ w : Fin n, x u * x v * x w * gapMat D v w =
          x u * (x v * gapDeg D x v) := fun u v => by
        dsimp [gapDeg]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [this, ← Finset.mul_sum]
      have : ∑ u : Fin n, x u * g = g := by rw [← Finset.sum_mul, hD.x_sum, one_mul]
      exact this
    have hsum_G2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat D u v * gapMat D u w = g ^ 2 + gapVar D x := by
      have hinner : ∀ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * gapMat D u v * gapMat D u w = x u * gapDeg D x u ^ 2 := fun u => by
        dsimp only [gapDeg]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hinner]
      have hvar : gapVar D x = (∑ u : Fin n, x u * gapDeg D x u ^ 2) - g ^ 2 := by
        unfold gapVar
        have hexp : ∀ u : Fin n, x u * (gapDeg D x u - meanGap D x) ^ 2 =
            x u * gapDeg D x u ^ 2 - 2 * g * (x u * gapDeg D x u) + g ^ 2 * x u := fun u => by
          dsimp only [g]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hmg : ∑ u : Fin n, x u * gapDeg D x u = g := rfl
        rw [hmg, hD.x_sum]; ring
      linarith [hvar]
    have hsum_G2_uv_vw : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat D u v * gapMat D v w = g ^ 2 + gapVar D x := by
      rw [← hsum_G2]
      refine (triple_sum_cyc2 (fun u v w => x u * x v * x w * gapMat D u v * gapMat D v w)).symm.trans ?_
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by rw [gapMat_symm D u w]; ring
    have hsum_G2_vw_wu : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat D v w * gapMat D w u = g ^ 2 + gapVar D x := by
      rw [← hsum_G2]
      refine (triple_sum_cyc (fun u v w => x u * x v * x w * gapMat D v w * gapMat D w u)).symm.trans ?_
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by rw [gapMat_symm D u w]; ring
    have hSOut_eq : SOut D x = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * gapMat D v w * D u v * D u w := by
      unfold SOut commonInMat
      calc ∑ v, ∑ w, x v * x w * gapMat D v w * ∑ u, x u * D u v * D u w
          = ∑ v, ∑ u, ∑ w, x u * x v * x w * gapMat D v w * D u v * D u w :=
              Finset.sum_congr rfl fun v _ => by
                calc ∑ w, x v * x w * gapMat D v w * ∑ u, x u * D u v * D u w
                    = ∑ w, ∑ u, x u * x v * x w * gapMat D v w * D u v * D u w :=
                        Finset.sum_congr rfl fun w _ => by
                          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = _ := Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hTrans_src : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * D u v * D u w * (D v w + D w v) =
        sbar ^ 2 + outScoreVar D x - SOut D x := by
      have hsplit : ∀ u v w : Fin n,
          x u * x v * x w * D u v * D u w * (D v w + D w v) =
          x u * x v * x w * D u v * D u w - x u * x v * x w * gapMat D v w * D u v * D u w :=
        fun u v w => by dsimp [gapMat]; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← hSOut_eq]
      have hs2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * D u v * D u w =
          sbar ^ 2 + outScoreVar D x := by
        have h1 : ∀ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * D u v * D u w =
            x u * rowScore D x u ^ 2 := fun u => by
          dsimp only [rowScore]; rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h1]
        have hvar : outScoreVar D x = (∑ u : Fin n, x u * rowScore D x u ^ 2) - sbar ^ 2 := by
          unfold outScoreVar
          have hexp : ∀ u : Fin n, x u * (rowScore D x u - meanScore D x) ^ 2 =
              x u * rowScore D x u ^ 2 - 2 * sbar * (x u * rowScore D x u) + sbar ^ 2 * x u :=
            fun u => by dsimp only [sbar]; ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hms : ∑ u : Fin n, x u * rowScore D x u = sbar := rfl
          rw [hms, hD.x_sum]; ring
        linarith [hvar]
      rw [hs2]
    have hT3_eq : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w * (D u v * D v w * D w u + D v u * D u w * D w v) =
        2 * tracePow D x 3 := by
      rw [tracePow_three_triple]
      have hrev : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * D v u * D u w * D w v =
          ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w * D u v * D v w * D w u := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      have hstep : ∀ u v w : Fin n,
          x u * x v * x w * (D u v * D v w * D w u + D v u * D u w * D w v) =
          x u * x v * x w * D u v * D v w * D w u + x u * x v * x w * D v u * D u w * D w v :=
        fun _ _ _ => by ring
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => hstep u v w]
      simp only [Finset.sum_add_distrib]
      linarith [hrev]
    have h1_exp : (1 : ℝ) = 2 * tracePow D x 3 + 3 * (sbar ^ 2 + outScoreVar D x - SOut D x) +
        3 * g - 3 * (g ^ 2 + gapVar D x) + gapTriple D x := by
      have hpt : ∀ u v w : Fin n,
          x u * x v * x w =
          x u * x v * x w * (D u v * D v w * D w u + D v u * D u w * D w v) +
          x u * x v * x w * D u v * D u w * (D v w + D w v) +
          x u * x v * x w * D v w * D v u * (D w u + D u w) +
          x u * x v * x w * D w u * D w v * (D u v + D v u) +
          (x u * x v * x w * gapMat D v w + x u * x v * x w * gapMat D w u +
            x u * x v * x w * gapMat D u v) -
          (x u * x v * x w * gapMat D u v * gapMat D u w +
            x u * x v * x w * gapMat D u v * gapMat D v w +
            x u * x v * x w * gapMat D v w * gapMat D w u) +
          x u * x v * x w * gapMat D u v * gapMat D v w * gapMat D w u := fun u v w => by
        dsimp [gapMat]; ring
      have hsum_pt : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, x u * x v * x w =
          (∑ u, ∑ v, ∑ w, x u * x v * x w * (D u v * D v w * D w u + D v u * D u w * D w v)) +
          (∑ u, ∑ v, ∑ w, x u * x v * x w * D u v * D u w * (D v w + D w v)) +
          (∑ u, ∑ v, ∑ w, x u * x v * x w * D v w * D v u * (D w u + D u w)) +
          (∑ u, ∑ v, ∑ w, x u * x v * x w * D w u * D w v * (D u v + D v u)) +
          (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat D v w) +
          (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat D w u) +
          (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat D u v) -
          (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat D u v * gapMat D u w) -
          (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat D u v * gapMat D v w) -
          (∑ u, ∑ v, ∑ w, x u * x v * x w * gapMat D v w * gapMat D w u) +
          gapTriple D x := by
        unfold gapTriple
        have hstep : ∀ u v : Fin n, ∑ w : Fin n, x u * x v * x w =
            (∑ w, x u * x v * x w * (D u v * D v w * D w u + D v u * D u w * D w v)) +
            (∑ w, x u * x v * x w * D u v * D u w * (D v w + D w v)) +
            (∑ w, x u * x v * x w * D v w * D v u * (D w u + D u w)) +
            (∑ w, x u * x v * x w * D w u * D w v * (D u v + D v u)) +
            (∑ w, x u * x v * x w * gapMat D v w) +
            (∑ w, x u * x v * x w * gapMat D w u) +
            (∑ w, x u * x v * x w * gapMat D u v) -
            (∑ w, x u * x v * x w * gapMat D u v * gapMat D u w) -
            (∑ w, x u * x v * x w * gapMat D u v * gapMat D v w) -
            (∑ w, x u * x v * x w * gapMat D v w * gapMat D w u) +
            (∑ w, x u * x v * x w * gapMat D u v * gapMat D v w * gapMat D w u) := fun u v => by
          rw [Finset.sum_congr rfl fun w _ => hpt u v w]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
        rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hstep u v]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hc_tr1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * D v w * D v u * (D w u + D u w) =
          sbar ^ 2 + outScoreVar D x - SOut D x := by
        rw [← hTrans_src, ← triple_sum_cyc (fun u v w => x u * x v * x w * D u v * D u w * (D v w + D w v))]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      have hc_tr2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * D w u * D w v * (D u v + D v u) =
          sbar ^ 2 + outScoreVar D x - SOut D x := by
        rw [← hTrans_src, ← triple_sum_cyc2 (fun u v w => x u * x v * x w * D u v * D u w * (D v w + D w v))]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      have hc_g1 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * gapMat D w u = g := by
        rw [← hsum_G1, ← triple_sum_cyc2 (fun u v w => x u * x v * x w * gapMat D w u)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      have hc_g2 : ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          x u * x v * x w * gapMat D u v = g := by
        rw [← hsum_G1, ← triple_sum_cyc (fun u v w => x u * x v * x w * gapMat D u v)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [h1_sum, hT3_eq, hTrans_src, hc_tr1, hc_tr2, hsum_G1, hc_g1, hc_g2,
          hsum_G2, hsum_G2_uv_vw, hsum_G2_vw_wu] at hsum_pt
      linarith [hsum_pt]
    have hsq : 1 - 3 * sbar ^ 2 - 3 * g + 3 * g ^ 2 = (3 * sbar - 1) ^ 2 := by rw [hg_eq]; ring
    unfold unequalizedPhi; linarith [h1_exp, hsq]
  have hCt_sk : SoftKernel C.transpose x :=
    { x_nonneg := h.x_nonneg
      x_sum := h.x_sum
      C_nonneg := fun i j => h.C_nonneg j i
      pair_le_one := fun i j => by change C j i + C i j ≤ 1; linarith [h.pair_le_one i j] }
  have hG_eq : gapMat C.transpose = gapMat C := by
    ext i j; dsimp [gapMat]; ring
  have hSOut_t : SOut C.transpose x = SIn C x := by
    unfold SOut SIn commonInMat commonOutMat; rw [hG_eq]; rfl
  have hvar_t : gapVar C.transpose x = gapVar C x := by
    unfold gapVar meanGap gapDeg; rw [hG_eq]
  have hZ_t : gapTriple C.transpose x = gapTriple C x := by
    unfold gapTriple; rw [hG_eq]
  refine ⟨hmain C h, ?_⟩
  have ht := hmain C.transpose hCt_sk
  rw [hSOut_t, hvar_t, hZ_t] at ht
  exact ht

/-- **Universal Upgrade A2 (`Neon #1 Theorem 23` — Degree-Free Coffee-Drop Identity):**
    Holds for **every** `SoftKernel C x` with zero `RowEqualized` hypothesis! -/
theorem degree_free_coffee_drop_identity {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x) :
    (3 / 2) * gapVar C x + (3 / 2) * (SIn C x + SOut C x) - gapTriple C x =
    2 * tracePow C x 3 - (3 * meanScore C x - 1) ^ 2 +
      (3 / 4) * (skewDivSq C x - gapVar C x) := by
  obtain ⟨h1, h2⟩ := unequalized_hodge_identity h
  have hT3_t : tracePow C.transpose x 3 = tracePow C x 3 := by
    rw [tracePow_three_triple, tracePow_three_triple, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by dsimp [Matrix.transpose_apply]; ring
  have hms_t : meanScore C.transpose x = meanScore C x := by
    unfold meanScore rowScore
    have hsw : ∑ i : Fin n, ∑ j : Fin n, x i * (C j i * x j) =
        ∑ i : Fin n, ∑ j : Fin n, x i * (C i j * x j) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    simp_rw [Finset.mul_sum]; exact hsw
  have hpar : outScoreVar C x + outScoreVar C.transpose x = (1 / 2) * (gapVar C x + skewDivSq C x) := by
    have hpt : ∀ i : Fin n,
        (rowScore C x i - meanScore C x) ^ 2 + (rowScore C.transpose x i - meanScore C x) ^ 2 =
        (1 / 2) * ((gapDeg C x i - meanGap C x) ^ 2 + (∑ j : Fin n, skewFull C i j * x j) ^ 2) := by
      intro i
      have hadd : rowScore C x i + rowScore C.transpose x i = 1 - gapDeg C x i := by
        unfold rowScore gapDeg gapMat
        have : ∑ j : Fin n, (C i j * x j + C j i * x j + (1 - C i j - C j i) * x j) = ∑ j, x j :=
          Finset.sum_congr rfl fun _ _ => by ring
        simp only [Finset.sum_add_distrib] at this
        have ht : ∑ j : Fin n, C.transpose i j * x j = ∑ j : Fin n, C j i * x j := rfl
        have hg : ∑ j : Fin n, Matrix.of (fun i j => 1 - C i j - C j i) i j * x j =
            ∑ j : Fin n, (1 - C i j - C j i) * x j := rfl
        rw [ht, hg]; linarith [this, h.x_sum]
      have hsub : rowScore C x i - rowScore C.transpose x i = ∑ j : Fin n, skewFull C i j * x j := by
        unfold rowScore skewFull
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [Matrix.of_apply, Matrix.transpose_apply]; ring
      have hmg : meanGap C x = 1 - 2 * meanScore C x := meanGap_eq_one_sub_two_meanScore h
      rw [show rowScore C x i = (1 - gapDeg C x i + ∑ j, skewFull C i j * x j) / 2 by linarith,
          show rowScore C.transpose x i = (1 - gapDeg C x i - ∑ j, skewFull C i j * x j) / 2 by linarith,
          show meanScore C x = (1 - meanGap C x) / 2 by linarith]
      ring
    unfold outScoreVar gapVar skewDivSq
    rw [hms_t, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc x i * (rowScore C x i - meanScore C x) ^ 2 + x i * (rowScore C.transpose x i - meanScore C x) ^ 2
        = x i * ((rowScore C x i - meanScore C x) ^ 2 + (rowScore C.transpose x i - meanScore C x) ^ 2) := by ring
      _ = x i * ((1 / 2) * ((gapDeg C x i - meanGap C x) ^ 2 + (∑ j, skewFull C i j * x j) ^ 2)) := by
            rw [hpt i]
      _ = (1 / 2) * (x i * (gapDeg C x i - meanGap C x) ^ 2 +
            x i * (∑ j, skewFull C i j * x j) ^ 2) := by ring
  unfold unequalizedPhi at h1 h2
  rw [hT3_t, hms_t] at h2
  linarith [h1, h2, hpar]

/-- **Universal Upgrade A3 (`Neon #1 Corollary 23A`):**
    On every regular `g = 1/3` gap matrix (`σ² = 0`), `(3/2)(S_in + S_out) - Z ≥ 0`
    holds unconditionally for **every** skew orientation (no `RowEqualized` needed!). -/
theorem regular_third_pure_skew_nonneg {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x)
    (hg : meanGap C x = 1 / 3) (hσ : gapVar C x = 0) :
    0 ≤ (3 / 2) * (SIn C x + SOut C x) - gapTriple C x := by
  have hid := degree_free_coffee_drop_identity h
  have hms : meanScore C x = 1 / 3 := by linarith [meanGap_eq_one_sub_two_meanScore h, hg]
  have hskew_nn : 0 ≤ skewDivSq C x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.x_nonneg i) (sq_nonneg _)
  rw [hσ, hms] at hid
  linarith [hid, tracePow_nonneg h 3, hskew_nn]

/-! ### Upgrade B: Scalar `LinkTri`, Canonical Packing (`Thm 20`), & Link-Local Packing (`Thm 21 + 25`) -/

/-- Link-local vertex weight `w_{z, i} = x_i · W_{zi}` (retaining diagonal `W_{zz} = 1`, `Thm 25`). -/
def linkWeight {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (z i : Fin n) : ℝ :=
  x i * activeMat C z i

/-- Link-local common-gap density `q^{(z)}_{vw} = ∑_k w_{z, k} G_{vk} G_{wk}`. -/
def linkCommonGap {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (z v w : Fin n) : ℝ :=
  ∑ k : Fin n, linkWeight C x z k * gapMat C v k * gapMat C w k

/-- Normalized skew 1-cochain `u_{ij} = (C_{ij} - C_{ji}) / W_{ij}` (`0` if `W_{ij} = 0`). -/
noncomputable def normSkew {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if activeMat C i j = 0 then 0 else skewFull C i j / activeMat C i j

/-- Pure-algebraic link-local triangle-packing bound (`Neon #1 Theorems 21 + 25`). -/
noncomputable def thm21Bound {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (3 / 2) * gapVar C x +
  (1 / 2) * (∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    linkWeight C x z u * linkWeight C x z v * linkWeight C x z w *
      (let qm := max (linkCommonGap C x z u v) (max (linkCommonGap C x z v w) (linkCommonGap C x z w u))
       if qm = 0 then 0 else gapMat C u v * gapMat C v w * gapMat C w u / qm)) -
  gapTriple C x

/-- Canonical link-local packed triangle tensor `τ^{(z)}_{uvw}`. -/
noncomputable def linkTau {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (z u v w : Fin n) : ℝ :=
  let qm := max (linkCommonGap C x z u v) (max (linkCommonGap C x z v w) (linkCommonGap C x z w u))
  if qm = 0 then 0 else gapMat C u v * gapMat C v w * gapMat C w u / qm

/-- Canonical link-local edge marginal `φ^{(z)}_{uv} = ∑_w w_{z, w} τ^{(z)}_{uvw} ≤ G_{uv}`. -/
noncomputable def linkPhi {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (z u v : Fin n) : ℝ :=
  ∑ w : Fin n, linkWeight C x z w * linkTau C x z u v w

/-- Canonical link-local residual gap tensor `R^{(z)}_{uv} = G_{uv} - φ^{(z)}_{uv} ≥ 0`. -/
noncomputable def linkRes {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (z u v : Fin n) : ℝ :=
  gapMat C u v - linkPhi C x z u v

private lemma activeMat_symm {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    activeMat C i j = activeMat C j i := by
  dsimp [activeMat]; rw [gapMat_symm C j i]

private lemma activeMat_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : 0 ≤ activeMat C i j := by
  dsimp [activeMat, gapMat]; linarith [h.C_nonneg i j, h.C_nonneg j i]

private lemma activeMat_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : activeMat C i j ≤ 1 := by
  dsimp [activeMat]; linarith [gapMat_nonneg h i j]

private lemma normSkew_skew {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    normSkew C j i = -normSkew C i j := by
  unfold normSkew; rw [activeMat_symm C j i]
  by_cases h0 : activeMat C i j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; dsimp [skewFull]; ring

private lemma normSkew_abs_le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (i j : Fin n) : |normSkew C i j| ≤ 1 := by
  unfold normSkew
  by_cases h0 : activeMat C i j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < activeMat C i j := lt_of_le_of_ne (activeMat_nonneg h i j) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have heq : activeMat C i j = C i j + C j i := by dsimp [activeMat, gapMat]; ring
    rw [heq]; dsimp [skewFull]
    exact abs_le.mpr ⟨by linarith [h.C_nonneg i j], by linarith [h.C_nonneg j i]⟩

private lemma pair_C_eq_link_skew {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (z u v : Fin n) :
    2 * (C u z * C v z + C z u * C z v) =
    activeMat C z u * activeMat C z v * (1 + normSkew C z u * normSkew C z v) := by
  have hmul : ∀ i j : Fin n, activeMat C i j * normSkew C i j = skewFull C i j := fun i j => by
    unfold normSkew
    by_cases h0 : activeMat C i j = 0
    · have heq : C i j + C j i = 0 := by
        have : activeMat C i j = C i j + C j i := by dsimp [activeMat, gapMat]; ring
        linarith
      have hc1 : C i j = 0 := le_antisymm (by linarith [h.C_nonneg j i]) (h.C_nonneg i j)
      have hc2 : C j i = 0 := le_antisymm (by linarith [h.C_nonneg i j]) (h.C_nonneg j i)
      simp [h0, skewFull, hc1, hc2]
    · simp only [h0, ↓reduceIte]; field_simp [h0]
  have h1 := hmul z u; have h2 := hmul z v
  calc 2 * (C u z * C v z + C z u * C z v)
      = activeMat C z u * activeMat C z v + skewFull C z u * skewFull C z v := by
          dsimp [activeMat, skewFull, gapMat]; ring
    _ = activeMat C z u * activeMat C z v +
          (activeMat C z u * normSkew C z u) * (activeMat C z v * normSkew C z v) := by
          rw [h1, h2]
    _ = _ := by ring

/-- **Scalar `LinkTri` Cut (`Neon #1 Theorem 16`):**
    For all `u1, u2, u3 ∈ [-1, 1]`, `0 ≤ 1 + u1*u2 + u2*u3 + u3*u1`. -/
theorem scalar_linkTri_nonneg {u1 u2 u3 : ℝ}
    (h1 : |u1| ≤ 1) (h2 : |u2| ≤ 1) (h3 : |u3| ≤ 1) :
    0 ≤ 1 + u1 * u2 + u2 * u3 + u3 * u1 := by
  have ⟨h1l, h1r⟩ := abs_le.mp h1
  have ⟨h2l, h2r⟩ := abs_le.mp h2
  have ⟨h3l, h3r⟩ := abs_le.mp h3
  by_cases hs : 0 ≤ u2 + u3
  · have : -(u2 + u3) ≤ u1 * (u2 + u3) := by nlinarith
    have : 0 ≤ (1 - u2) * (1 - u3) := mul_nonneg (by linarith) (by linarith)
    linarith
  · push Not at hs
    have : u2 + u3 ≤ u1 * (u2 + u3) := by nlinarith
    have : 0 ≤ (1 + u2) * (1 + u3) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Core exact residual decomposition for ANY valid link-local symmetric triangle packing `τ`
    (`0 ≤ τ`, `∑_w w_{z,w} τ_{z,u,v,w} ≤ G_{uv}`). Yields Theorems 20, 21, 24, and 25! -/
private lemma link_local_residual_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (τ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hτ_nn : ∀ z u v w, 0 ≤ τ z u v w)
    (hτ_cyc : ∀ z u v w, τ z v w u = τ z u v w)
    (_hτ_cap : ∀ z u v, ∑ w : Fin n, linkWeight C x z w * τ z u v w ≤ gapMat C u v) :
    (3 / 2) * gapVar C x +
      (1 / 2) * (∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w) +
      (3 / 4) * (∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v *
          (gapMat C u v - ∑ w : Fin n, linkWeight C x z w * τ z u v w) *
          (1 + normSkew C z u * normSkew C z v)) -
      gapTriple C x ≤
    2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
  obtain ⟨hVar, hDin, _, _⟩ := hodge_theorem1_identities h heq
  have hS_avg : 2 * tracePow C x 3 - (3 * a - 1) ^ 2 =
      (3 / 2) * gapVar C x + (3 / 2) * (SIn C x + SOut C x) - gapTriple C x := by
    linarith [hVar, hDin]
  have hS_eq : SIn C x + SOut C x =
      (1 / 2) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * gapMat C u v *
          (1 + normSkew C z u * normSkew C z v) := by
    have hpt : ∀ z u v : Fin n,
        x u * x v * gapMat C u v * (x z * C u z * C v z + x z * C z u * C z v) =
        (1 / 2) * (x z * (linkWeight C x z u * linkWeight C x z v * gapMat C u v *
          (1 + normSkew C z u * normSkew C z v))) := fun z u v => by
      have hp := pair_C_eq_link_skew h z u v
      dsimp [linkWeight]
      linear_combination (1 / 2) * x z * x u * x v * gapMat C u v * hp
    calc SIn C x + SOut C x
        = ∑ u, ∑ v, ∑ z, x u * x v * gapMat C u v * (x z * C u z * C v z + x z * C z u * C z v) := by
            unfold SIn SOut commonOutMat commonInMat
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            change x u * x v * gapMat C u v * ∑ z, x z * C u z * C v z +
              x u * x v * gapMat C u v * ∑ z, x z * C z u * C z v = _
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ z, ∑ u, ∑ v, x u * x v * gapMat C u v * (x z * C u z * C v z + x z * C z u * C z v) := by
            calc _ = ∑ u, ∑ z, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
      _ = (1 / 2) * ∑ z, x z * ∑ u, ∑ v,
            linkWeight C x z u * linkWeight C x z v * gapMat C u v *
              (1 + normSkew C z u * normSkew C z v) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => hpt z u v
  -- Per-vertex `LinkTri` inequality: `∑ w1 w2 w3 τ ≤ (3/2) ∑ w1 w2 φ (1 + u1 u2)`
  have hlink_ineq : ∀ z : Fin n,
      ∑ u, ∑ v, ∑ w, linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w ≤
      (3 / 2) * ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
        (∑ w, linkWeight C x z w * τ z u v w) * (1 + normSkew C z u * normSkew C z v) := fun z => by
    have hpt : ∀ u v w : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w ≤
        (1 / 2) * (linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w) *
          ((1 + normSkew C z u * normSkew C z v) +
           (1 + normSkew C z v * normSkew C z w) +
           (1 + normSkew C z w * normSkew C z u)) := fun u v w => by
      have hw_nn : 0 ≤ linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w :=
        mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (h.x_nonneg u) (activeMat_nonneg h z u))
          (mul_nonneg (h.x_nonneg v) (activeMat_nonneg h z v)))
          (mul_nonneg (h.x_nonneg w) (activeMat_nonneg h z w))) (hτ_nn z u v w)
      have hlt := scalar_linkTri_nonneg
        (normSkew_abs_le_one h z u) (normSkew_abs_le_one h z v) (normSkew_abs_le_one h z w)
      nlinarith
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpt u v w
    let F3 (u v w : Fin n) : ℝ :=
      linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w
    have hF3_cyc : ∀ u v w, F3 v w u = F3 u v w := fun u v w => by
      dsimp [F3]; rw [hτ_cyc z u v w]; ring
    have hc1 : ∑ u, ∑ v, ∑ w, F3 u v w * (1 + normSkew C z v * normSkew C z w) =
        ∑ u, ∑ v, ∑ w, F3 u v w * (1 + normSkew C z u * normSkew C z v) := by
      rw [← triple_sum_cyc (fun u v w => F3 u v w * (1 + normSkew C z u * normSkew C z v))]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by
          have : F3 v w u = F3 u v w := hF3_cyc u v w
          rw [this]
    have hc2 : ∑ u, ∑ v, ∑ w, F3 u v w * (1 + normSkew C z w * normSkew C z u) =
        ∑ u, ∑ v, ∑ w, F3 u v w * (1 + normSkew C z u * normSkew C z v) := by
      rw [← triple_sum_cyc2 (fun u v w => F3 u v w * (1 + normSkew C z u * normSkew C z v))]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => by
          have : F3 w u v = F3 u v w := by
            have h1 := hF3_cyc w u v; have h2 := hF3_cyc u v w; linarith
          rw [this]
    have hRHS_eq : ∑ u, ∑ v, ∑ w, (1 / 2) * F3 u v w *
        ((1 + normSkew C z u * normSkew C z v) +
         (1 + normSkew C z v * normSkew C z w) +
         (1 + normSkew C z w * normSkew C z u)) =
        (3 / 2) * ∑ u, ∑ v, ∑ w, F3 u v w * (1 + normSkew C z u * normSkew C z v) := by
      have hsp : ∀ u v w, (1 / 2) * F3 u v w *
          ((1 + normSkew C z u * normSkew C z v) +
           (1 + normSkew C z v * normSkew C z w) +
           (1 + normSkew C z w * normSkew C z u)) =
          (1 / 2) * (F3 u v w * (1 + normSkew C z u * normSkew C z v)) +
          (1 / 2) * (F3 u v w * (1 + normSkew C z v * normSkew C z w)) +
          (1 / 2) * (F3 u v w * (1 + normSkew C z w * normSkew C z u)) := fun _ _ _ => by ring
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun w _ => hsp u v w]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hc1, hc2]
    have hfactor : ∑ u, ∑ v, ∑ w, F3 u v w * (1 + normSkew C z u * normSkew C z v) =
        ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
          (∑ w, linkWeight C x z w * τ z u v w) * (1 + normSkew C z u * normSkew C z v) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by dsimp [F3]; ring
    linarith [hsum, hRHS_eq, hfactor]
  have hsum_z : (1 / 2) * ∑ z, x z * ∑ u, ∑ v, ∑ w,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w ≤
      (3 / 4) * ∑ z, x z * ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
        (∑ w, linkWeight C x z w * τ z u v w) * (1 + normSkew C z u * normSkew C z v) := by
    have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hlink_ineq z) (h.x_nonneg z)
    have hr : ∑ z, x z * ((3 / 2) * ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
          (∑ w, linkWeight C x z w * τ z u v w) * (1 + normSkew C z u * normSkew C z v)) =
        (3 / 2) * ∑ z, x z * ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
          (∑ w, linkWeight C x z w * τ z u v w) * (1 + normSkew C z u * normSkew C z v) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [this, hr]
  have hsplit : ∑ z, x z * ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
        gapMat C u v * (1 + normSkew C z u * normSkew C z v) =
      (∑ z, x z * ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
        (∑ w, linkWeight C x z w * τ z u v w) * (1 + normSkew C z u * normSkew C z v)) +
      (∑ z, x z * ∑ u, ∑ v, linkWeight C x z u * linkWeight C x z v *
        (gapMat C u v - ∑ w, linkWeight C x z w * τ z u v w) * (1 + normSkew C z u * normSkew C z v)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hS_avg, hS_eq, hsplit]; linarith [hsum_z]

private lemma linkTau_props {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) :
    (∀ z u v w, 0 ≤ linkTau C x z u v w) ∧
    (∀ z u v w, linkTau C x z v w u = linkTau C x z u v w) ∧
    (∀ z u v, linkPhi C x z u v ≤ gapMat C u v) ∧
    (∀ z u v, linkPhi C x z u v = linkPhi C x z v u) ∧
    (∀ z u v, 0 ≤ linkRes C x z u v) ∧
    (∀ z u v, linkRes C x z u v = linkRes C x z v u) := by
  have hlcg_nn : ∀ z u v, 0 ≤ linkCommonGap C x z u v := fun z u v =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg
      (mul_nonneg (h.x_nonneg k) (activeMat_nonneg h z k)) (gapMat_nonneg h u k)) (gapMat_nonneg h v k)
  have hlcg_sym : ∀ z u v, linkCommonGap C x z v u = linkCommonGap C x z u v := fun z u v =>
    Finset.sum_congr rfl fun _ _ => by ring
  have hτ_nn : ∀ z u v w, 0 ≤ linkTau C x z u v w := fun z u v w => by
    unfold linkTau; dsimp only
    split_ifs with h0
    · exact le_rfl
    · have hm : 0 ≤ max (linkCommonGap C x z u v) (max (linkCommonGap C x z v w) (linkCommonGap C x z w u)) :=
        le_trans (hlcg_nn z u v) (le_max_left _ _)
      exact div_nonneg (mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w))
        (gapMat_nonneg h w u)) hm
  have hτ_cyc : ∀ z u v w, linkTau C x z v w u = linkTau C x z u v w := fun z u v w => by
    unfold linkTau; dsimp only
    have hmax : max (linkCommonGap C x z v w) (max (linkCommonGap C x z w u) (linkCommonGap C x z u v)) =
        max (linkCommonGap C x z u v) (max (linkCommonGap C x z v w) (linkCommonGap C x z w u)) := by
      simp only [max_comm, max_left_comm]
    rw [hmax]; split_ifs <;> ring
  have hτ_swap : ∀ z u v w, linkTau C x z v u w = linkTau C x z u v w := fun z u v w => by
    unfold linkTau; dsimp only
    have hmax : max (linkCommonGap C x z v u) (max (linkCommonGap C x z u w) (linkCommonGap C x z w v)) =
        max (linkCommonGap C x z u v) (max (linkCommonGap C x z v w) (linkCommonGap C x z w u)) := by
      rw [hlcg_sym z u v, hlcg_sym z w u, hlcg_sym z v w,
          max_comm (linkCommonGap C x z w u) (linkCommonGap C x z v w)]
    rw [hmax]; split_ifs with h0
    · rfl
    · rw [gapMat_symm C u v, gapMat_symm C w u, gapMat_symm C v w]; ring
  have hφ_le : ∀ z u v, linkPhi C x z u v ≤ gapMat C u v := fun z u v => by
    unfold linkPhi
    by_cases hq : linkCommonGap C x z u v = 0
    · have hzero : ∀ w, linkWeight C x z w * linkTau C x z u v w = 0 := fun w => by
        have hterm_nn : 0 ≤ linkWeight C x z w * gapMat C u w * gapMat C v w :=
          mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg w) (activeMat_nonneg h z w))
            (gapMat_nonneg h u w)) (gapMat_nonneg h v w)
        have hle := Finset.single_le_sum (f := fun k => linkWeight C x z k * gapMat C u k * gapMat C v k)
          (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg k) (activeMat_nonneg h z k))
            (gapMat_nonneg h u k)) (gapMat_nonneg h v k)) (Finset.mem_univ w)
        have ht0 : linkWeight C x z w * gapMat C u w * gapMat C v w = 0 :=
          le_antisymm (by
            have : ∑ k, linkWeight C x z k * gapMat C u k * gapMat C v k = linkCommonGap C x z u v := rfl
            linarith) hterm_nn
        unfold linkTau; dsimp only
        split_ifs with h0
        · simp
        · rw [gapMat_symm C u w, mul_div_assoc',
              show linkWeight C x z w * (gapMat C u v * gapMat C v w * gapMat C u w) =
                gapMat C u v * (linkWeight C x z w * gapMat C u w * gapMat C v w) by ring,
              ht0, mul_zero, zero_div]
      rw [Finset.sum_eq_zero fun w _ => hzero w]; exact gapMat_nonneg h u v
    · have hq_pos : 0 < linkCommonGap C x z u v :=
        lt_of_le_of_ne (hlcg_nn z u v) (Ne.symm hq)
      calc ∑ w, linkWeight C x z w * linkTau C x z u v w
          ≤ ∑ w, linkWeight C x z w * (gapMat C u v * gapMat C v w * gapMat C w u /
              linkCommonGap C x z u v) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by
                unfold linkTau; dsimp only
                split_ifs with h0
                · exact absurd (le_antisymm (le_trans (le_max_left _ _) (le_of_eq h0)) (hlcg_nn z u v)) hq
                · exact div_le_div_of_nonneg_left
                    (mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w)) (gapMat_nonneg h w u))
                    hq_pos (le_max_left _ _))
                (mul_nonneg (h.x_nonneg w) (activeMat_nonneg h z w))
        _ = (gapMat C u v / linkCommonGap C x z u v) * linkCommonGap C x z u v := by
              unfold linkCommonGap; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
              rw [gapMat_symm C u w]; ring
        _ = gapMat C u v := by field_simp [ne_of_gt hq_pos]
  have hφ_sym : ∀ z u v, linkPhi C x z u v = linkPhi C x z v u := fun z u v =>
    Finset.sum_congr rfl fun w _ => by rw [hτ_swap z u v w]
  exact ⟨hτ_nn, hτ_cyc, hφ_le, hφ_sym,
    fun z u v => sub_nonneg.mpr (hφ_le z u v),
    fun z u v => by unfold linkRes; rw [gapMat_symm C v u, hφ_sym z u v]⟩

/-- **Universal Upgrade B1 (`Neon #1 Theorem 20` — 4-Line Canonical Triangle Packing):**
    Universal bound with `q_max, q_mid, q_min` sorted explicitly via `max`/`min`. -/
theorem universal_canonical_triangle_packing_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) :
    (3 / 2) * gapVar C x +
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      x u * x v * x w *
        (let q1 := commonGapMat (gapMat C) x u v
         let q2 := commonGapMat (gapMat C) x v w
         let q3 := commonGapMat (gapMat C) x w u
         let qm := max q1 (max q2 q3)
         if qm = 0 then 0 else
           gapMat C u v * gapMat C v w * gapMat C w u *
           ((1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) + q1 + q2 + q3 -
             (∑ z : Fin n, x z * gapMat C z u * gapMat C z v * gapMat C z w) - 2 * qm) / (2 * qm))) ≤
    2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
  let τ0 : Fin n → Fin n → Fin n → ℝ := fun u v w =>
    let qm := max (commonGapMat (gapMat C) x u v)
      (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u))
    if qm = 0 then 0 else gapMat C u v * gapMat C v w * gapMat C w u / qm
  let τ : Fin n → Fin n → Fin n → Fin n → ℝ := fun _ => τ0
  have hcg_nn : ∀ u v, 0 ≤ commonGapMat (gapMat C) x u v := fun u v => by
    dsimp only [commonGapMat, Matrix.of_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (h.x_nonneg k) (gapMat_nonneg h u k)) (gapMat_nonneg h v k)
  have hτ_nn : ∀ z u v w, 0 ≤ τ z u v w := fun _ u v w => by
    dsimp [τ, τ0]
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w))
        (gapMat_nonneg h w u)) (le_trans (hcg_nn u v) (le_max_left _ _))
  have hτ_cyc : ∀ z u v w, τ z v w u = τ z u v w := fun _ u v w => by
    dsimp [τ, τ0]
    have hmax : max (commonGapMat (gapMat C) x v w)
          (max (commonGapMat (gapMat C) x w u) (commonGapMat (gapMat C) x u v)) =
        max (commonGapMat (gapMat C) x u v)
          (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) := by
      simp only [max_comm, max_left_comm]
    rw [hmax]; split_ifs <;> ring
  have hτ_cap : ∀ z u v, ∑ w : Fin n, linkWeight C x z w * τ z u v w ≤ gapMat C u v := fun z u v => by
    have hle1 : ∑ w, linkWeight C x z w * τ z u v w ≤ ∑ w, x w * τ0 u v w :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right
        (by dsimp [linkWeight]; exact mul_le_of_le_one_right (h.x_nonneg w) (activeMat_le_one h z w))
        (hτ_nn z u v w)
    refine le_trans hle1 ?_
    by_cases hq : commonGapMat (gapMat C) x u v = 0
    · have hz : ∀ w, x w * τ0 u v w = 0 := fun w => by
        have htnn : 0 ≤ x w * gapMat C u w * gapMat C v w :=
          mul_nonneg (mul_nonneg (h.x_nonneg w) (gapMat_nonneg h u w)) (gapMat_nonneg h v w)
        have hls := Finset.single_le_sum
          (fun k _ => mul_nonneg (mul_nonneg (h.x_nonneg k) (gapMat_nonneg h u k)) (gapMat_nonneg h v k))
          (Finset.mem_univ w)
        have ht0 : x w * gapMat C u w * gapMat C v w = 0 :=
          le_antisymm (by change _ ≤ commonGapMat (gapMat C) x u v at hls; linarith) htnn
        dsimp [τ0]; split_ifs
        · simp
        · rw [gapMat_symm C u w, mul_div_assoc',
              show x w * (gapMat C u v * gapMat C v w * gapMat C u w) =
                gapMat C u v * (x w * gapMat C u w * gapMat C v w) by ring, ht0, mul_zero, zero_div]
      rw [Finset.sum_eq_zero fun w _ => hz w]; exact gapMat_nonneg h u v
    · have hq_pos : 0 < commonGapMat (gapMat C) x u v := lt_of_le_of_ne (hcg_nn u v) (Ne.symm hq)
      calc ∑ w, x w * τ0 u v w
          ≤ ∑ w, x w * (gapMat C u v * gapMat C v w * gapMat C w u / commonGapMat (gapMat C) x u v) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by
                dsimp [τ0]; split_ifs with h0
                · exact absurd (le_antisymm (le_trans (le_max_left _ _) (le_of_eq h0)) (hcg_nn u v)) hq
                · exact div_le_div_of_nonneg_left
                    (mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w)) (gapMat_nonneg h w u))
                    hq_pos (le_max_left _ _)) (h.x_nonneg w)
        _ = (gapMat C u v / commonGapMat (gapMat C) x u v) * commonGapMat (gapMat C) x u v := by
              change _ = (gapMat C u v / commonGapMat (gapMat C) x u v) *
                ∑ w, x w * gapMat C u w * gapMat C v w
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
              rw [gapMat_symm C u w]; ring
        _ = gapMat C u v := by field_simp [ne_of_gt hq_pos]
  have hbase := link_local_residual_bound h heq τ hτ_nn hτ_cyc hτ_cap
  have hres_nn : 0 ≤ ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
      linkWeight C x z u * linkWeight C x z v *
        (gapMat C u v - ∑ w, linkWeight C x z w * τ z u v w) *
        (1 + normSkew C z u * normSkew C z v) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (h.x_nonneg z)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (h.x_nonneg u) (activeMat_nonneg h z u))
          (mul_nonneg (h.x_nonneg v) (activeMat_nonneg h z v)))
          (sub_nonneg.mpr (hτ_cap z u v)))
          (by have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h z u)
              have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h z v); nlinarith))
  -- Exact inclusion-exclusion for `∑_z x_z W_{zu} W_{zv} W_{zw}`
  have hIE : ∀ u v w : Fin n,
      ∑ z : Fin n, x z * activeMat C z u * activeMat C z v * activeMat C z w =
      (1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) +
        commonGapMat (gapMat C) x u v + commonGapMat (gapMat C) x v w + commonGapMat (gapMat C) x w u -
        (∑ z : Fin n, x z * gapMat C z u * gapMat C z v * gapMat C z w) := fun u v w => by
    have hpt : ∀ z : Fin n, x z * activeMat C z u * activeMat C z v * activeMat C z w =
        x z - gapMat C u z * x z - gapMat C v z * x z - gapMat C w z * x z +
        x z * gapMat C u z * gapMat C v z + x z * gapMat C v z * gapMat C w z +
        x z * gapMat C w z * gapMat C u z -
        x z * gapMat C z u * gapMat C z v * gapMat C z w := fun z => by
      dsimp [activeMat]
      rw [gapMat_symm C u z, gapMat_symm C v z, gapMat_symm C w z]; ring
    rw [Finset.sum_congr rfl fun z _ => hpt z]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h.x_sum]
    rfl
  have hZ_eq : gapTriple C x = ∑ u, ∑ v, ∑ w, x u * x v * x w *
      (let qm := max (commonGapMat (gapMat C) x u v)
         (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u))
       if qm = 0 then 0 else gapMat C u v * gapMat C v w * gapMat C w u) := by
    unfold gapTriple
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    split_ifs with h0
    · have hq1 : commonGapMat (gapMat C) x u v = 0 :=
        le_antisymm (le_trans (le_max_left _ _) (le_of_eq h0)) (hcg_nn u v)
      have htnn : 0 ≤ x w * gapMat C u w * gapMat C v w :=
        mul_nonneg (mul_nonneg (h.x_nonneg w) (gapMat_nonneg h u w)) (gapMat_nonneg h v w)
      have hls := Finset.single_le_sum (f := fun k => x k * gapMat C u k * gapMat C v k)
        (fun k _ => mul_nonneg (mul_nonneg (h.x_nonneg k) (gapMat_nonneg h u k)) (gapMat_nonneg h v k))
        (Finset.mem_univ w)
      have ht0 : x w * gapMat C u w * gapMat C v w = 0 :=
        le_antisymm (by
          have : ∑ k, x k * gapMat C u k * gapMat C v k = commonGapMat (gapMat C) x u v := rfl
          linarith) htnn
      rw [show x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u =
        x u * x v * gapMat C u v * (x w * gapMat C u w * gapMat C v w) by
        rw [gapMat_symm C u w]; ring, ht0, mul_zero]; ring
    · ring
  have hsum_swap : ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w =
      ∑ u, ∑ v, ∑ w, x u * x v * x w * τ0 u v w *
        (∑ z, x z * activeMat C z u * activeMat C z v * activeMat C z w) := by
    have h1 : ∀ z : Fin n, x z * ∑ u, ∑ v, ∑ w,
          linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w =
        ∑ u, ∑ v, ∑ w, x u * x v * x w * τ0 u v w *
          (x z * activeMat C z u * activeMat C z v * activeMat C z w) := fun z => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by dsimp [linkWeight, τ]; ring
    rw [Finset.sum_congr rfl fun z _ => h1 z]
    let g4 (z u v w : Fin n) : ℝ :=
      x u * x v * x w * τ0 u v w * (x z * activeMat C z u * activeMat C z v * activeMat C z w)
    change ∑ z, ∑ u, ∑ v, ∑ w, g4 z u v w = _
    calc ∑ z, ∑ u, ∑ v, ∑ w, g4 z u v w
        = ∑ u, ∑ z, ∑ v, ∑ w, g4 z u v w := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ z, ∑ w, g4 z u v w := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ w, ∑ z, g4 z u v w :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
  have hcomb : (1 / 2) * (∑ z, x z * ∑ u, ∑ v, ∑ w,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w) -
      gapTriple C x =
      ∑ u, ∑ v, ∑ w, x u * x v * x w *
        (let q1 := commonGapMat (gapMat C) x u v
         let q2 := commonGapMat (gapMat C) x v w
         let q3 := commonGapMat (gapMat C) x w u
         let qm := max q1 (max q2 q3)
         if qm = 0 then 0 else
           gapMat C u v * gapMat C v w * gapMat C w u *
           ((1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) + q1 + q2 + q3 -
             (∑ z, x z * gapMat C z u * gapMat C z v * gapMat C z w) - 2 * qm) / (2 * qm)) := by
    rw [hsum_swap, hZ_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hIE u v w]; dsimp [τ0]
    split_ifs with h0
    · ring
    · field_simp [h0]
  linarith [hbase, hres_nn, hcomb]

/-- **Corollary 20C (`Neon #1 Cor 20C` — Universal Balanced-Triangle Closure for ALL `a`):**
    If every gap triangle satisfies `q_max(T) ≤ q_mid(T)` (equivalently `2 q_max ≤ q1 + q2 + q3 - k4`)
    and `d_u + d_v + d_w ≤ 1`, then `SharpCubicHolds C x a` holds unconditionally. -/
theorem balanced_triangle_sharp_cubic {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (hbal : ∀ u v w : Fin n, 0 < gapMat C u v * gapMat C v w * gapMat C w u →
      gapDeg C x u + gapDeg C x v + gapDeg C x w ≤ 1 ∧
      2 * max (commonGapMat (gapMat C) x u v)
            (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) ≤
        commonGapMat (gapMat C) x u v + commonGapMat (gapMat C) x v w +
          commonGapMat (gapMat C) x w u -
          ∑ z : Fin n, x z * gapMat C z u * gapMat C z v * gapMat C z w) :
    SharpCubicHolds C x a := by
  by_cases ha : 3 * a - 1 ≤ 0
  · unfold SharpCubicHolds; rw [max_eq_left ha, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (tracePow_nonneg h 3)
  · push Not at ha
    have hbd := universal_canonical_triangle_packing_bound h heq
    have hsum_nn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w *
          (let q1 := commonGapMat (gapMat C) x u v
           let q2 := commonGapMat (gapMat C) x v w
           let q3 := commonGapMat (gapMat C) x w u
           let qm := max q1 (max q2 q3)
           if qm = 0 then 0 else
             gapMat C u v * gapMat C v w * gapMat C w u *
             ((1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) + q1 + q2 + q3 -
               (∑ z, x z * gapMat C z u * gapMat C z v * gapMat C z w) - 2 * qm) / (2 * qm)) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => by
        refine mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg u) (h.x_nonneg v)) (h.x_nonneg w)) ?_
        dsimp only
        split_ifs with h0
        · exact le_rfl
        · have htri_nn : 0 ≤ gapMat C u v * gapMat C v w * gapMat C w u :=
            mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w)) (gapMat_nonneg h w u)
          by_cases ht : 0 < gapMat C u v * gapMat C v w * gapMat C w u
          · obtain ⟨hd, hq⟩ := hbal u v w ht
            have hqm_nn : 0 ≤ max (commonGapMat (gapMat C) x u v)
                (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) := by
              refine le_trans ?_ (le_max_left _ _)
              dsimp only [commonGapMat, Matrix.of_apply]
              exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (h.x_nonneg k)
                (gapMat_nonneg h u k)) (gapMat_nonneg h v k)
            exact div_nonneg (mul_nonneg htri_nn (by linarith)) (by linarith)
          · have htz : gapMat C u v * gapMat C v w * gapMat C w u = 0 :=
              le_antisymm (le_of_not_gt ht) htri_nn
            simp [htz]
    unfold SharpCubicHolds; rw [max_eq_right (le_of_lt ha)]
    linarith [hbd, hsum_nn, gapVar_nonneg h]

/-- **Universal Upgrade B2 (`Neon #1 Theorems 21 + 25`):**
    Pure Link-Local Triangle-Packing Bound with exact diagonal retention (`W_{zz} = 1`). -/
theorem link_local_triangle_packing_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) :
    thm21Bound C x ≤ 2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
  obtain ⟨hτ_nn, hτ_cyc, hφ_le, _, _, _⟩ := linkTau_props h
  have hbase := link_local_residual_bound h heq (linkTau C x) hτ_nn hτ_cyc hφ_le
  have hres_nn : 0 ≤ ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
      linkWeight C x z u * linkWeight C x z v *
        (gapMat C u v - linkPhi C x z u v) * (1 + normSkew C z u * normSkew C z v) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (h.x_nonneg z)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (h.x_nonneg u) (activeMat_nonneg h z u))
          (mul_nonneg (h.x_nonneg v) (activeMat_nonneg h z v)))
          (sub_nonneg.mpr (hφ_le z u v)))
          (by have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h z u)
              have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h z v); nlinarith))
  have hbase' : (3 / 2) * gapVar C x +
      (1 / 2) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * linkTau C x z u v w +
      (3 / 4) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * (gapMat C u v - linkPhi C x z u v) *
          (1 + normSkew C z u * normSkew C z v) -
      gapTriple C x ≤ 2 * tracePow C x 3 - (3 * a - 1) ^ 2 := hbase
  unfold thm21Bound
  have htau_eq : ∀ z u v w,
      (let qm := max (linkCommonGap C x z u v) (max (linkCommonGap C x z v w) (linkCommonGap C x z w u))
       if qm = 0 then (0 : ℝ) else gapMat C u v * gapMat C v w * gapMat C w u / qm) =
      linkTau C x z u v w := fun _ _ _ _ => rfl
  simp_rw [htau_eq]
  linarith [hbase', hres_nn]

/-! ### Upgrade C: Pure-Algebraic Active-Odd-Cycle Frustration (`Lemma 24A` & `Theorem 24`) -/

/-- **Universal Upgrade C1 (`Neon #1 Lemma 24A` — 3-Line Active-`(2k+1)`-Cycle Frustration):**
    For every odd cycle `v : Fin (2*k+1) → Fin n`, spokes `r`, and skew `u ∈ [-1, 1]^{n×n}`,
    the total frustrated energy is at least `2`. -/
theorem active_odd_cycle_frustration {n k : ℕ}
    (v r : Fin (2 * k + 1) → Fin n) (u : Fin n → Fin n → ℝ)
    (hskew : ∀ i j : Fin n, u j i = -u i j)
    (hbnd : ∀ i j : Fin n, |u i j| ≤ 1) :
    (2 : ℝ) ≤ ∑ i : Fin (2 * k + 1),
      ((1 + u (v i) (v (i + 1)) * u (v i) (r i)) +
       (1 + u (v i) (v (i - 1)) * u (v i) (r i))) := by
  let a : Fin (2 * k + 1) → ℝ := fun i => u (v i) (v (i + 1))
  let s : Fin (2 * k + 1) → ℝ := fun i => u (v i) (r i)
  let ε : Fin (2 * k + 1) → ℝ := fun i => if 0 ≤ a i - a (i - 1) then 1 else -1
  have hstep : ∀ i : Fin (2 * k + 1),
      2 - ε i * (a i - a (i - 1)) ≤
      (1 + u (v i) (v (i + 1)) * u (v i) (r i)) + (1 + u (v i) (v (i - 1)) * u (v i) (r i)) := by
    intro i
    have hsk : u (v i) (v (i - 1)) = -a (i - 1) := by
      dsimp [a]; rw [sub_add_cancel]; exact hskew _ _
    have habs : |a i - a (i - 1)| = ε i * (a i - a (i - 1)) := by
      dsimp [ε]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
    have ⟨hsl, hsr⟩ := abs_le.mp (hbnd (v i) (r i))
    have hmul_abs : |(a i - a (i - 1)) * s i| ≤ |a i - a (i - 1)| := by
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hbnd (v i) (r i)) (abs_nonneg _)) (le_of_eq (mul_one _))
    have hmul : -|a i - a (i - 1)| ≤ (a i - a (i - 1)) * s i := (abs_le.mp hmul_abs).1
    change 2 - ε i * (a i - a (i - 1)) ≤ (1 + a i * s i) + (1 + u (v i) (v (i - 1)) * s i)
    rw [hsk, ← habs]; linarith [hmul]
  have hsum_lb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  have hsbp : ∑ i : Fin (2 * k + 1), ε i * (a i - a (i - 1)) =
      ∑ i : Fin (2 * k + 1), (ε i - ε (i + 1)) * a i := by
    have hshift : ∑ i : Fin (2 * k + 1), ε i * a (i - 1) =
        ∑ i : Fin (2 * k + 1), ε (i + 1) * a i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * k + 1))) (fun i => ε i * a (i - 1)) |>.symm.trans
        (Finset.sum_congr rfl fun i _ => by simp [Equiv.addRight])
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]; linarith [hshift]
  have htrans_le : ∑ i : Fin (2 * k + 1), (ε i - ε (i + 1)) * a i ≤
      2 * ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i ≠ ε (i + 1)).card : ℝ) := by
    have hpt : ∀ i : Fin (2 * k + 1),
        (ε i - ε (i + 1)) * a i ≤ if ε i ≠ ε (i + 1) then (2 : ℝ) else 0 := fun i => by
      by_cases heq : ε i = ε (i + 1)
      · simp [heq]
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
        have ⟨hal, har⟩ := abs_le.mp (hbnd (v i) (v (i + 1)))
        dsimp [ε] at heq ⊢
        split_ifs at heq ⊢ <;> first | exact absurd rfl heq | linarith
    calc _ ≤ ∑ i : Fin (2 * k + 1), if ε i ≠ ε (i + 1) then (2 : ℝ) else 0 :=
            Finset.sum_le_sum fun i _ => hpt i
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  -- Parity of sign changes on `Fin (2 * k + 1)`: product of `ε i * ε (i + 1)` is `1`!
  have hprod : (∏ i : Fin (2 * k + 1), (ε i * ε (i + 1))) = 1 := by
    rw [Finset.prod_mul_distrib]
    have hsh : ∏ i : Fin (2 * k + 1), ε (i + 1) = ∏ i : Fin (2 * k + 1), ε i :=
      Equiv.prod_comp (Equiv.addRight (1 : Fin (2 * k + 1))) ε
    rw [hsh, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by dsimp [ε]; split_ifs <;> norm_num
  have hsign : (∏ i : Fin (2 * k + 1), (ε i * ε (i + 1))) =
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i ≠ ε (i + 1)).card := by
    have hpt : ∀ i : Fin (2 * k + 1), ε i * ε (i + 1) = if ε i ≠ ε (i + 1) then -1 else 1 := fun i => by
      have hε : ∀ j, ε j = 1 ∨ ε j = -1 := fun j => by dsimp only [ε]; split_ifs <;> simp
      rcases hε i with h1 | h1 <;> rcases hε (i + 1) with h2 | h2 <;> (simp [h1, h2]; try norm_num)
    simp_rw [hpt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have heven : Even (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i ≠ ε (i + 1)).card := by
    rw [hsign] at hprod
    by_contra hnot
    have hodd : Odd (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i ≠ ε (i + 1)).card :=
      Nat.not_even_iff_odd.mp hnot
    rw [Odd.neg_one_pow hodd] at hprod; norm_num at hprod
  have hcard_le : (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i ≠ ε (i + 1)).card ≤ 2 * k := by
    have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin (2 * k + 1) => ε i ≠ ε (i + 1))
    simp only [Fintype.card_fin] at hle
    obtain ⟨m, hm⟩ := heven; omega
  have hconst : ∑ _i : Fin (2 * k + 1), (2 : ℝ) = 2 * (2 * (k : ℝ) + 1) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hcardR : ((Finset.univ.filter fun i : Fin (2 * k + 1) => ε i ≠ ε (i + 1)).card : ℝ) ≤ 2 * k := by
    exact_mod_cast hcard_le
  simp only [Finset.sum_sub_distrib, hconst] at hsum_lb
  linarith [hsum_lb, hsbp, htrans_le, hcardR]

/-- Residual corner degree `d_res(a; b, r)` (`Neon #1 Theorem 24`). -/
noncomputable def dRes {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (a b r : Fin n) : ℝ :=
  ∑ c ∈ Finset.univ.erase b, x c * activeMat C a c * activeMat C b c * linkRes C x a c r

/-- Asymmetric wedge-capacity multiplier `ρ_a(b, r)` (`Neon #1 Theorem 24`). -/
noncomputable def rhoRes {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (a b r : Fin n) : ℝ :=
  if dRes C x a b r = 0 then 0 else 2 / (dRes C x a b r + dRes C x a r b)

/-- Active-triangle corner capacity `K(a; b, c)` (`Neon #1 Theorem 24`). -/
noncomputable def cornerCap {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (a b c : Fin n) : ℝ :=
  ∑ r : Fin n, x r * activeMat C a b * activeMat C b c * activeMat C c a *
    activeMat C a r * linkRes C x a b r * linkRes C x a c r *
    min (rhoRes C x a b r) (rhoRes C x a c r)

/-- Pure-algebraic active-triangle 6-cycle packing lower bound (`Neon #1 Theorem 24 Eq. (24.3)`). -/
noncomputable def thm24Bound {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  thm21Bound C x +
  (3 / 2) * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b => a < b),
    ∑ c ∈ Finset.univ.filter (fun c => b < c),
      x a * x b * x c * min (cornerCap C x a b c) (min (cornerCap C x b c a) (cornerCap C x c a b))

/-- **Universal Upgrade C2 (`Neon #1 Theorem 24 Eq. (24.3)`):**
    Pure-algebraic active-triangle frustrated-6-cycle packing bound on every `SoftKernel`
    with `RowEqualized C x a` (zero eigenvalues, zero SDP). -/
theorem pure_algebraic_six_cycle_packing_lower_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) :
    thm24Bound C x ≤ 2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
  obtain ⟨hτ_nn, hτ_cyc, hφ_le, _, hR_nn, hR_sym⟩ := linkTau_props h
  have hbase := link_local_residual_bound h heq (linkTau C x) hτ_nn hτ_cyc hφ_le
  -- Define `H_v(b, c; r)` and `m(a, b, c)`
  let H (v b c r : Fin n) : ℝ :=
    activeMat C v b * activeMat C b c * activeMat C c v *
    activeMat C v r * linkRes C x v b r * linkRes C x v c r *
    min (rhoRes C x v b r) (rhoRes C x v c r)
  let mTri (v1 v2 v3 : Fin n) : ℝ :=
    min (cornerCap C x v1 v2 v3) (min (cornerCap C x v2 v3 v1) (cornerCap C x v3 v1 v2))
  have hd_nn : ∀ v b r, 0 ≤ dRes C x v b r := fun v b r =>
    Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (mul_nonneg
      (h.x_nonneg c) (activeMat_nonneg h v c)) (activeMat_nonneg h b c)) (hR_nn v c r)
  have hρ_nn : ∀ v b r, 0 ≤ rhoRes C x v b r := fun v b r => by
    unfold rhoRes; split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (by norm_num) (add_nonneg (hd_nn v b r) (hd_nn v r b))
  have hH_nn : ∀ v b c r, 0 ≤ H v b c r := fun v b c r =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (activeMat_nonneg h v b) (activeMat_nonneg h b c)) (activeMat_nonneg h c v))
      (activeMat_nonneg h v r)) (hR_nn v b r)) (hR_nn v c r))
      (le_min (hρ_nn v b r) (hρ_nn v c r))
  have hH_sym : ∀ v b c r, H v c b r = H v b c r := fun v b c r => by
    dsimp [H]
    rw [activeMat_symm C c b, activeMat_symm C v c, activeMat_symm C b v,
        min_comm (rhoRes C x v c r) (rhoRes C x v b r)]; ring
  have hK_nn : ∀ v b c, 0 ≤ cornerCap C x v b c := fun v b c => by
    unfold cornerCap; exact Finset.sum_nonneg fun r _ => by
      have := mul_nonneg (h.x_nonneg r) (hH_nn v b c r)
      dsimp only [H] at this
      exact le_of_le_of_eq this (by ring)
  have hK_sym : ∀ v b c, cornerCap C x v c b = cornerCap C x v b c := fun v b c =>
    Finset.sum_congr rfl fun r _ => by
      have hh := hH_sym v b c r; dsimp only [H] at hh
      calc x r * activeMat C v c * activeMat C c b * activeMat C b v * activeMat C v r *
              linkRes C x v c r * linkRes C x v b r * min (rhoRes C x v c r) (rhoRes C x v b r)
          = x r * (activeMat C v c * activeMat C c b * activeMat C b v * activeMat C v r *
              linkRes C x v c r * linkRes C x v b r * min (rhoRes C x v c r) (rhoRes C x v b r)) := by ring
        _ = x r * (activeMat C v b * activeMat C b c * activeMat C c v * activeMat C v r *
              linkRes C x v b r * linkRes C x v c r * min (rhoRes C x v b r) (rhoRes C x v c r)) := by rw [hh]
        _ = _ := by ring
  have hm_nn : ∀ v1 v2 v3, 0 ≤ mTri v1 v2 v3 := fun v1 v2 v3 =>
    le_min (hK_nn v1 v2 v3) (le_min (hK_nn v2 v3 v1) (hK_nn v3 v1 v2))
  -- Shorthand for nonnegative wedge energy `E_v(b, r) = 1 + u_{vb} u_{vr}`
  let Ew (v b r : Fin n) : ℝ := 1 + normSkew C v b * normSkew C v r
  have hEw_nn : ∀ v b r, 0 ≤ Ew v b r := fun v b r => by
    have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h v b)
    have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h v r)
    dsimp [Ew]; nlinarith
  have hEw_sym : ∀ v b r, Ew v r b = Ew v b r := fun v b r => by dsimp [Ew]; ring
  -- Per ordered triple `(v1, v2, v3)` with `v1 < v2 < v3`, apply `active_odd_cycle_frustration` (`k=1`)!
  have htri_pack : ∀ v1 v2 v3 : Fin n,
      2 * (x v1 * x v2 * x v3 * mTri v1 v2 v3) ≤
      (∑ r, x v1 * x v2 * x v3 * x r * H v1 v2 v3 r * (Ew v1 v2 r + Ew v1 v3 r)) +
      (∑ r, x v2 * x v3 * x v1 * x r * H v2 v3 v1 r * (Ew v2 v3 r + Ew v2 v1 r)) +
      (∑ r, x v3 * x v1 * x v2 * x r * H v3 v1 v2 r * (Ew v3 v1 r + Ew v3 v2 r)) := fun v1 v2 v3 => by
    by_cases hm0 : mTri v1 v2 v3 = 0
    · rw [hm0, mul_zero, mul_zero]
      have hterm : ∀ a b c : Fin n, 0 ≤ ∑ r, x a * x b * x c * x r * H a b c r * (Ew a b r + Ew a c r) :=
        fun a b c => Finset.sum_nonneg fun r _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (h.x_nonneg a) (h.x_nonneg b)) (h.x_nonneg c)) (h.x_nonneg r))
            (hH_nn a b c r)) (add_nonneg (hEw_nn a b r) (hEw_nn a c r))
      linarith [hterm v1 v2 v3, hterm v2 v3 v1, hterm v3 v1 v2]
    · have hm_pos : 0 < mTri v1 v2 v3 := lt_of_le_of_ne (hm_nn v1 v2 v3) (Ne.symm hm0)
      have hK1 : 0 < cornerCap C x v1 v2 v3 := lt_of_lt_of_le hm_pos (min_le_left _ _)
      have hK2 : 0 < cornerCap C x v2 v3 v1 := lt_of_lt_of_le hm_pos (le_trans (min_le_right _ _) (min_le_left _ _))
      have hK3 : 0 < cornerCap C x v3 v1 v2 := lt_of_lt_of_le hm_pos (le_trans (min_le_right _ _) (min_le_right _ _))
      let p1 (r : Fin n) : ℝ := x r * H v1 v2 v3 r / cornerCap C x v1 v2 v3
      let p2 (r : Fin n) : ℝ := x r * H v2 v3 v1 r / cornerCap C x v2 v3 v1
      let p3 (r : Fin n) : ℝ := x r * H v3 v1 v2 r / cornerCap C x v3 v1 v2
      have hp1_s : ∑ r, p1 r = 1 := by
        dsimp [p1]; rw [← Finset.sum_div]; refine (div_eq_one_iff_eq (ne_of_gt hK1)).mpr ?_
        unfold cornerCap; exact Finset.sum_congr rfl fun _ _ => by dsimp [H]; ring
      have hp2_s : ∑ r, p2 r = 1 := by
        dsimp [p2]; rw [← Finset.sum_div]; refine (div_eq_one_iff_eq (ne_of_gt hK2)).mpr ?_
        unfold cornerCap; exact Finset.sum_congr rfl fun _ _ => by dsimp [H]; ring
      have hp3_s : ∑ r, p3 r = 1 := by
        dsimp [p3]; rw [← Finset.sum_div]; refine (div_eq_one_iff_eq (ne_of_gt hK3)).mpr ?_
        unfold cornerCap; exact Finset.sum_congr rfl fun _ _ => by dsimp [H]; ring
      have hp_nn : ∀ (a b c r : Fin n), 0 < cornerCap C x a b c → 0 ≤ x r * H a b c r / cornerCap C x a b c :=
        fun a b c r hK => div_nonneg (mul_nonneg (h.x_nonneg r) (hH_nn a b c r)) (le_of_lt hK)
      have hprob_lb : (2 : ℝ) ≤
          (∑ r, p1 r * (Ew v1 v2 r + Ew v1 v3 r)) +
          (∑ r, p2 r * (Ew v2 v3 r + Ew v2 v1 r)) +
          (∑ r, p3 r * (Ew v3 v1 r + Ew v3 v2 r)) := by
        have hstep := Finset.sum_le_sum fun r1 (_ : r1 ∈ Finset.univ) =>
          Finset.sum_le_sum fun r2 (_ : r2 ∈ Finset.univ) =>
          Finset.sum_le_sum fun r3 (_ : r3 ∈ Finset.univ) =>
            mul_le_mul_of_nonneg_left
              (active_odd_cycle_frustration (k := 1)
                (fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3)
                (fun i => match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3)
                (normSkew C) (normSkew_skew C) (normSkew_abs_le_one h))
              (mul_nonneg (mul_nonneg (hp_nn v1 v2 v3 r1 hK1) (hp_nn v2 v3 v1 r2 hK2)) (hp_nn v3 v1 v2 r3 hK3))
        have hL : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (2 : ℝ) = 2 := by
          have : ∀ r1 r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (2 : ℝ) = p1 r1 * p2 r2 * 2 := fun r1 r2 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hp3_s, mul_one]
          simp_rw [this]
          have : ∀ r1, ∑ r2, p1 r1 * p2 r2 * (2 : ℝ) = p1 r1 * 2 := fun r1 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hp2_s, mul_one]
          simp_rw [this]
          rw [← Finset.sum_mul, hp1_s, one_mul]
        have hR1 : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) =
            ∑ r1, p1 r1 * (Ew v1 v2 r1 + Ew v1 v3 r1) := by
          have : ∀ r1 r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) =
              p1 r1 * p2 r2 * (Ew v1 v2 r1 + Ew v1 v3 r1) := fun r1 r2 => by
            calc _ = (p1 r1 * p2 r2 * (Ew v1 v2 r1 + Ew v1 v3 r1)) * ∑ r3, p3 r3 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [hp3_s, mul_one]
          simp_rw [this]
          refine Finset.sum_congr rfl fun r1 _ => ?_
          calc _ = (p1 r1 * (Ew v1 v2 r1 + Ew v1 v3 r1)) * ∑ r2, p2 r2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [hp2_s, mul_one]
        have hR2 : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) =
            ∑ r2, p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2) := by
          have : ∀ r1 r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) =
              p1 r1 * p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2) := fun r1 r2 => by
            calc _ = (p1 r1 * p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2)) * ∑ r3, p3 r3 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [hp3_s, mul_one]
          simp_rw [this]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r2 _ => ?_
          calc _ = (p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2)) * ∑ r1, p1 r1 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [hp1_s, mul_one]
        have hR3 : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) =
            ∑ r3, p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) := by
          have : ∀ r1 r2 r3, p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) =
              p1 r1 * (p2 r2 * (p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3))) := fun _ _ _ => by ring
          simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, hp2_s, one_mul, hp1_s, one_mul]
        have hR_split : ∀ r1 r2 r3 : Fin n,
            p1 r1 * p2 r2 * p3 r3 *
              ∑ i : Fin 3, ((1 + normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) (i + 1)) *
                normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3) i)) +
               (1 + normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) (i - 1)) *
                normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3) i))) =
            p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) +
            p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) +
            p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) := fun r1 r2 r3 => by
          rw [Fin.sum_univ_three]; dsimp [Ew]; ring
        have hstep' : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (2 : ℝ) ≤
            ∑ r1, ∑ r2, ∑ r3,
              (p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) +
               p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) +
               p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3)) :=
          le_trans hstep (le_of_eq (Finset.sum_congr rfl fun r1 _ =>
            Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r3 _ => hR_split r1 r2 r3))
        simp only [Finset.sum_add_distrib] at hstep'
        linarith [hstep', hL, hR1, hR2, hR3]
      have hscale : ∀ (a b c : Fin n), 0 < cornerCap C x a b c → mTri v1 v2 v3 ≤ cornerCap C x a b c →
          mTri v1 v2 v3 * ∑ r, (x r * H a b c r / cornerCap C x a b c) * (Ew a b r + Ew a c r) ≤
          ∑ r, x r * H a b c r * (Ew a b r + Ew a c r) := fun a b c hK hm_le => by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        have hr_nn : 0 ≤ x r * H a b c r * (Ew a b r + Ew a c r) :=
          mul_nonneg (mul_nonneg (h.x_nonneg r) (hH_nn a b c r)) (add_nonneg (hEw_nn a b r) (hEw_nn a c r))
        have hrat : mTri v1 v2 v3 / cornerCap C x a b c ≤ 1 := (div_le_one hK).mpr hm_le
        calc mTri v1 v2 v3 * (x r * H a b c r / cornerCap C x a b c * (Ew a b r + Ew a c r))
            = (mTri v1 v2 v3 / cornerCap C x a b c) * (x r * H a b c r * (Ew a b r + Ew a c r)) := by ring
          _ ≤ 1 * (x r * H a b c r * (Ew a b r + Ew a c r)) := mul_le_mul_of_nonneg_right hrat hr_nn
          _ = _ := one_mul _
      have hs1 := hscale v1 v2 v3 hK1 (min_le_left _ _)
      have hs2 := hscale v2 v3 v1 hK2 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hs3 := hscale v3 v1 v2 hK3 (le_trans (min_le_right _ _) (min_le_right _ _))
      have hx_nn : 0 ≤ x v1 * x v2 * x v3 :=
        mul_nonneg (mul_nonneg (h.x_nonneg v1) (h.x_nonneg v2)) (h.x_nonneg v3)
      have hmul_lb := mul_le_mul_of_nonneg_left hprob_lb hx_nn
      have hmul_sc := mul_le_mul_of_nonneg_left (by linarith [hs1, hs2, hs3] :
        mTri v1 v2 v3 * ((∑ r, p1 r * (Ew v1 v2 r + Ew v1 v3 r)) +
          (∑ r, p2 r * (Ew v2 v3 r + Ew v2 v1 r)) +
          (∑ r, p3 r * (Ew v3 v1 r + Ew v3 v2 r))) ≤
        (∑ r, x r * H v1 v2 v3 r * (Ew v1 v2 r + Ew v1 v3 r)) +
        (∑ r, x r * H v2 v3 v1 r * (Ew v2 v3 r + Ew v2 v1 r)) +
        (∑ r, x r * H v3 v1 v2 r * (Ew v3 v1 r + Ew v3 v2 r))) hx_nn
      have hpull : ∀ a b c : Fin n,
          x a * x b * x c * ∑ r, x r * H a b c r * (Ew a b r + Ew a c r) =
          ∑ r, x a * x b * x c * x r * H a b c r * (Ew a b r + Ew a c r) := fun a b c => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have := mul_le_mul_of_nonneg_left hprob_lb (mul_nonneg hx_nn (le_of_lt hm_pos))
      linarith [this, hmul_sc, hpull v1 v2 v3, hpull v2 v3 v1, hpull v3 v1 v2,
        show x v1 * x v2 * x v3 * ∑ r, x r * H v2 v3 v1 r * (Ew v2 v3 r + Ew v2 v1 r) =
          x v2 * x v3 * x v1 * ∑ r, x r * H v2 v3 v1 r * (Ew v2 v3 r + Ew v2 v1 r) by ring,
        show x v1 * x v2 * x v3 * ∑ r, x r * H v3 v1 v2 r * (Ew v3 v1 r + Ew v3 v2 r) =
          x v3 * x v1 * x v2 * ∑ r, x r * H v3 v1 v2 r * (Ew v3 v1 r + Ew v3 v2 r) by ring]
  -- Sum over all `a < b < c` and embed into unordered corner-pair sums `(v, b, c)` with `c ≠ b`!
  let Fterm (v b c : Fin n) : ℝ :=
    ∑ r, x v * x b * x c * x r * H v b c r * Ew v b r
  have hordered_le :
      2 * (∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
        ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c), x v1 * x v2 * x v3 * mTri v1 v2 v3) ≤
      ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
    have hF_nn : ∀ v b c, 0 ≤ Fterm v b c := fun v b c =>
      Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (h.x_nonneg v) (h.x_nonneg b)) (h.x_nonneg c)) (h.x_nonneg r)) (hH_nn v b c r)) (hEw_nn v b r)
    have htri_sum := Finset.sum_le_sum fun v1 (_ : v1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun v2 (_ : v2 ∈ Finset.univ.filter (fun b => v1 < b)) =>
      Finset.sum_le_sum fun v3 (_ : v3 ∈ Finset.univ.filter (fun c => v2 < c)) =>
        htri_pack v1 v2 v3
    have hF_eq : ∀ a b c : Fin n,
        ∑ r, x a * x b * x c * x r * H a b c r * (Ew a b r + Ew a c r) =
        Fterm a b c + Fterm a c b := fun a b c => by
      dsimp [Fterm]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hH_sym a b c r]; ring
    have hLHS : 2 * (∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
          ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c), x v1 * x v2 * x v3 * mTri v1 v2 v3) =
        ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
          ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c), 2 * (x v1 * x v2 * x v3 * mTri v1 v2 v3) := by
      simp_rw [Finset.mul_sum]
    -- Embed the 6 disjoint orderings `(v, b, c)` (`v ≠ b, v ≠ c, b ≠ c`) into `∑ v, ∑ b, ∑ c ≠ b`
    have hRHS_eq : ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
          ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c),
            ((Fterm v1 v2 v3 + Fterm v1 v3 v2) + (Fterm v2 v3 v1 + Fterm v2 v1 v3) +
             (Fterm v3 v1 v2 + Fterm v3 v2 v1)) ≤
        ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
      let S3 : Finset (Fin n × Fin n × Fin n) :=
        Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1
      let P_ord (t : Fin n × Fin n × Fin n) : Prop := t.1 < t.2.1 ∧ t.2.1 < t.2.2
      have hsub_le : ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
            ((Fterm t.1 t.2.1 t.2.2 + Fterm t.1 t.2.2 t.2.1) +
             (Fterm t.2.1 t.2.2 t.1 + Fterm t.2.1 t.1 t.2.2) +
             (Fterm t.2.2 t.1 t.2.1 + Fterm t.2.2 t.2.1 t.1)) ≤
          ∑ t ∈ S3, Fterm t.1 t.2.1 t.2.2 := by
        let T := Finset.univ.filter fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2
        have hdisj_sum : ∑ t ∈ T, (Fterm t.1 t.2.1 t.2.2 + Fterm t.1 t.2.2 t.2.1 +
            Fterm t.2.1 t.2.2 t.1 + Fterm t.2.1 t.1 t.2.2 +
            Fterm t.2.2 t.1 t.2.1 + Fterm t.2.2 t.2.1 t.1) =
            ∑ t ∈ S3, Fterm t.1 t.2.1 t.2.2 := by
          let f1 (t : Fin n × Fin n × Fin n) := (t.1, t.2.1, t.2.2)
          let f2 (t : Fin n × Fin n × Fin n) := (t.1, t.2.2, t.2.1)
          let f3 (t : Fin n × Fin n × Fin n) := (t.2.1, t.2.2, t.1)
          let f4 (t : Fin n × Fin n × Fin n) := (t.2.1, t.1, t.2.2)
          let f5 (t : Fin n × Fin n × Fin n) := (t.2.2, t.1, t.2.1)
          let f6 (t : Fin n × Fin n × Fin n) := (t.2.2, t.2.1, t.1)
          have hS_eq : S3 = T.image f1 ∪ T.image f2 ∪ T.image f3 ∪ T.image f4 ∪ T.image f5 ∪ T.image f6 := by
            ext ⟨a, b, c⟩
            simp only [Finset.mem_union, Finset.mem_image, T, S3, Finset.mem_filter,
              Finset.mem_univ, true_and, f1, f2, f3, f4, f5, f6, Prod.mk.injEq]
            constructor
            · rintro ⟨hab, hbc, hca⟩
              rcases lt_or_gt_of_ne hab with h1 | h1 <;>
              rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
              rcases lt_or_gt_of_ne hca with h3 | h3
              · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(a, b, c), ⟨h1, h2⟩, rfl, rfl, rfl⟩))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(c, a, b), ⟨h3, h1⟩, rfl, rfl, rfl⟩)))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, c, b), ⟨h3, h2⟩, rfl, rfl, rfl⟩))))
              · exact Or.inl (Or.inr ⟨(b, c, a), ⟨h2, h3⟩, rfl, rfl, rfl⟩)
              · exact Or.inl (Or.inl (Or.inr ⟨(b, a, c), ⟨h1, h3⟩, rfl, rfl, rfl⟩))
              · exact Or.inr ⟨(c, b, a), ⟨h2, h1⟩, rfl, rfl, rfl⟩
              · exact absurd (lt_trans h2 h1) (not_lt_of_gt h3)
            · rintro (((((⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩ | ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) |
                ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) | ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) |
                ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) | ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) <;>
              exact ⟨by omega, by omega, by omega⟩
          have hd : ∀ (p q : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n),
              (∀ t ∈ T, ∀ s ∈ T, p t ≠ q s) → Disjoint (T.image p) (T.image q) :=
            fun p q hne => Finset.disjoint_left.mpr fun _ h1 h2 => by
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h2
              exact hne t ht s hs he.symm
          have hsum_img : ∀ (g : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n),
              Function.Injective g → ∑ t ∈ T.image g, Fterm t.1 t.2.1 t.2.2 =
                ∑ t ∈ T, Fterm (g t).1 (g t).2.1 (g t).2.2 := fun g hg =>
            Finset.sum_image fun _ _ _ _ he => hg he
          have hi1 : Function.Injective f1 := fun _ _ h => by simpa [f1] using h
          have hi2 : Function.Injective f2 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f2, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
          have hi3 : Function.Injective f3 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f3, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
          have hi4 : Function.Injective f4 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f4, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
          have hi5 : Function.Injective f5 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f5, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
          have hi6 : Function.Injective f6 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f6, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
          rw [hS_eq]
          have hd12 : Disjoint (T.image f1) (T.image f2) := hd f1 f2 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f2, Prod.mk.injEq] at h1 h2 he; omega
          have hd123 : Disjoint (T.image f1 ∪ T.image f2) (T.image f3) :=
            Finset.disjoint_union_left.mpr ⟨hd f1 f3 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f3, Prod.mk.injEq] at h1 h2 he; omega,
              hd f2 f3 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f3, Prod.mk.injEq] at h1 h2 he; omega⟩
          have hd1234 : Disjoint (T.image f1 ∪ T.image f2 ∪ T.image f3) (T.image f4) :=
            Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨
              hd f1 f4 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f4, Prod.mk.injEq] at h1 h2 he; omega,
              hd f2 f4 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f4, Prod.mk.injEq] at h1 h2 he; omega⟩,
              hd f3 f4 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f3, f4, Prod.mk.injEq] at h1 h2 he; omega⟩
          have hd12345 : Disjoint (T.image f1 ∪ T.image f2 ∪ T.image f3 ∪ T.image f4) (T.image f5) :=
            Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨
              hd f1 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f5, Prod.mk.injEq] at h1 h2 he; omega,
              hd f2 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f5, Prod.mk.injEq] at h1 h2 he; omega⟩,
              hd f3 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f3, f5, Prod.mk.injEq] at h1 h2 he; omega⟩,
              hd f4 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f4, f5, Prod.mk.injEq] at h1 h2 he; omega⟩
          have hd123456 : Disjoint (T.image f1 ∪ T.image f2 ∪ T.image f3 ∪ T.image f4 ∪ T.image f5) (T.image f6) :=
            Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨
              hd f1 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f6, Prod.mk.injEq] at h1 h2 he; omega,
              hd f2 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f6, Prod.mk.injEq] at h1 h2 he; omega⟩,
              hd f3 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f3, f6, Prod.mk.injEq] at h1 h2 he; omega⟩,
              hd f4 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f4, f6, Prod.mk.injEq] at h1 h2 he; omega⟩,
              hd f5 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f5, f6, Prod.mk.injEq] at h1 h2 he; omega⟩
          rw [Finset.sum_union hd123456, Finset.sum_union hd12345, Finset.sum_union hd1234,
              Finset.sum_union hd123, Finset.sum_union hd12,
              hsum_img f1 hi1, hsum_img f2 hi2, hsum_img f3 hi3,
              hsum_img f4 hi4, hsum_img f5 hi5, hsum_img f6 hi6]
          simp only [Finset.sum_add_distrib, f1, f2, f3, f4, f5, f6]
        refine le_of_eq ((Finset.sum_congr rfl fun _ _ => by ring).trans hdisj_sum)
      have hS3_le : ∑ t ∈ S3, Fterm t.1 t.2.1 t.2.2 ≤
          ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
        let S_big : Finset (Fin n × Fin n × Fin n) :=
          Finset.univ.filter fun t => t.2.2 ≠ t.2.1
        have hsub : S3 ⊆ S_big := fun t ht => by
          simp only [S3, S_big, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.2.1.symm
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hF_nn t.1 t.2.1 t.2.2
        have hbig_eq : ∑ t ∈ S_big, Fterm t.1 t.2.1 t.2.2 =
            ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
          rw [show S_big = Finset.univ.biUnion fun v => Finset.univ.biUnion fun b =>
              (Finset.univ.erase b).image fun c => (v, b, c) by
            ext ⟨v, b, c⟩; simp [S_big, ne_comm]]
          rw [Finset.sum_biUnion (fun v1 _ v2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
            obtain ⟨b1, c1, _, he1⟩ := h1
            obtain ⟨b2, c2, _, he2⟩ := h2
            exact hne (congrArg Prod.fst (he1.2.trans he2.2.symm)))]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
            simp only [Finset.mem_image, Finset.mem_erase] at h1 h2
            obtain ⟨c1, _, rfl⟩ := h1
            obtain ⟨c2, _, he⟩ := h2
            exact hne (congrArg (fun p : Fin n × Fin n × Fin n => p.2.1) he).symm)]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_image (fun c1 _ c2 _ he => by simpa using he)]
        exact le_trans hle (le_of_eq hbig_eq)
      have hT_nest : ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
            ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c),
              ((Fterm v1 v2 v3 + Fterm v1 v3 v2) + (Fterm v2 v3 v1 + Fterm v2 v1 v3) +
               (Fterm v3 v1 v2 + Fterm v3 v2 v1)) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2),
            ((Fterm t.1 t.2.1 t.2.2 + Fterm t.1 t.2.2 t.2.1) +
             (Fterm t.2.1 t.2.2 t.1 + Fterm t.2.1 t.1 t.2.2) +
             (Fterm t.2.2 t.1 t.2.1 + Fterm t.2.2 t.2.1 t.1)) := by
        rw [show (Finset.univ.filter fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2) =
            Finset.univ.biUnion fun v1 => (Finset.univ.filter fun b => v1 < b).biUnion fun v2 =>
              (Finset.univ.filter fun c => v2 < c).image fun v3 => (v1, v2, v3) by
          ext ⟨a, b, c⟩; simp]
        rw [Finset.sum_biUnion (fun a1 _ a2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h1 h2
          obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, he⟩ := h2
          exact hne (congrArg Prod.fst he).symm)]
        refine Finset.sum_congr rfl fun v1 _ => ?_
        rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
          exact hne (congrArg (fun p => p.2.1) he).symm)]
        refine Finset.sum_congr rfl fun v2 _ => ?_
        rw [Finset.sum_image (fun c1 _ c2 _ he => by simpa using he)]
      linarith [hT_nest, hsub_le, hS3_le]
    simp_rw [hF_eq] at htri_sum
    linarith [hLHS, htri_sum, hRHS_eq]
  -- Bound `∑ c ≠ b, Fterm v b c` by `θ_v(b, r) · W_{vb} W_{vr} R^{(v)}_{br} · Ew v b r`
  have hbudget : ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c ≤
      ∑ v : Fin n, x v * ∑ b : Fin n, ∑ r : Fin n,
        linkWeight C x v b * linkWeight C x v r * linkRes C x v b r * Ew v b r := by
    refine Finset.sum_le_sum fun v _ => ?_
    let θ (b r : Fin n) : ℝ := rhoRes C x v b r * dRes C x v b r
    have hθ_sum : ∀ b r : Fin n, θ b r + θ r b ≤ 2 := fun b r => by
      dsimp [θ, rhoRes]
      by_cases h1 : dRes C x v b r = 0 <;> by_cases h2 : dRes C x v r b = 0
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, zero_mul, zero_add]
        have hpos : 0 < dRes C x v r b := lt_of_le_of_ne (hd_nn v r b) (Ne.symm h2)
        field_simp [ne_of_gt hpos]; linarith
      · simp only [h1, h2, ↓reduceIte, zero_mul, add_zero]
        have hpos : 0 < dRes C x v b r := lt_of_le_of_ne (hd_nn v b r) (Ne.symm h1)
        field_simp [ne_of_gt hpos]; linarith
      · simp only [h1, h2, ↓reduceIte]
        have hpos : 0 < dRes C x v b r + dRes C x v r b :=
          add_pos (lt_of_le_of_ne (hd_nn v b r) (Ne.symm h1)) (lt_of_le_of_ne (hd_nn v r b) (Ne.symm h2))
        rw [add_comm (dRes C x v r b) (dRes C x v b r)]
        field_simp [ne_of_gt hpos]; linarith
    have hstep_b : ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c ≤
        x v * ∑ b : Fin n, ∑ r : Fin n,
          θ b r * (linkWeight C x v b * linkWeight C x v r * linkRes C x v b r * Ew v b r) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      have hfac : ∑ c ∈ Finset.univ.erase b, x v * x b * x c * x r * H v b c r * Ew v b r ≤
          x v * (θ b r * (linkWeight C x v b * linkWeight C x v r * linkRes C x v b r * Ew v b r)) := by
        have hle1 : ∑ c ∈ Finset.univ.erase b, x c * H v b c r ≤
            θ b r * (activeMat C v b * activeMat C v r * linkRes C x v b r) := by
          calc ∑ c ∈ Finset.univ.erase b, x c * H v b c r
              ≤ ∑ c ∈ Finset.univ.erase b,
                  (rhoRes C x v b r * (activeMat C v b * activeMat C v r * linkRes C x v b r)) *
                  (x c * activeMat C v c * activeMat C b c * linkRes C x v c r) :=
                  Finset.sum_le_sum fun c _ => by
                    dsimp [H]
                    have hm : min (rhoRes C x v b r) (rhoRes C x v c r) ≤ rhoRes C x v b r :=
                      min_le_left _ _
                    have hpre : 0 ≤ x c * activeMat C v b * activeMat C b c * activeMat C c v *
                        activeMat C v r * linkRes C x v b r * linkRes C x v c r :=
                      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                        (h.x_nonneg c) (activeMat_nonneg h v b)) (activeMat_nonneg h b c))
                        (activeMat_nonneg h c v)) (activeMat_nonneg h v r)) (hR_nn v b r)) (hR_nn v c r)
                    rw [activeMat_symm C c v] at hpre ⊢
                    calc x c * (activeMat C v b * activeMat C b c * activeMat C v c *
                            activeMat C v r * linkRes C x v b r * linkRes C x v c r *
                            min (rhoRes C x v b r) (rhoRes C x v c r))
                        ≤ x c * (activeMat C v b * activeMat C b c * activeMat C v c *
                            activeMat C v r * linkRes C x v b r * linkRes C x v c r *
                            rhoRes C x v b r) := by
                            have := mul_le_mul_of_nonneg_left hm hpre; linarith
                      _ = _ := by ring
            _ = (rhoRes C x v b r * (activeMat C v b * activeMat C v r * linkRes C x v b r)) *
                  dRes C x v b r := (Finset.mul_sum _ _ _).symm
            _ = _ := by dsimp [θ]; ring
        have hmul := mul_le_mul_of_nonneg_left hle1
          (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg v) (h.x_nonneg b)) (h.x_nonneg r)) (hEw_nn v b r))
        have hL : x v * x b * x r * Ew v b r * ∑ c ∈ Finset.univ.erase b, x c * H v b c r =
            ∑ c ∈ Finset.univ.erase b, x v * x b * x c * x r * H v b c r * Ew v b r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hR : x v * x b * x r * Ew v b r *
            (θ b r * (activeMat C v b * activeMat C v r * linkRes C x v b r)) =
            x v * (θ b r * (linkWeight C x v b * linkWeight C x v r * linkRes C x v b r * Ew v b r)) := by
          dsimp [linkWeight]; ring
        linarith [hmul, hL, hR]
      exact hfac
    have hsym_cap : ∑ b : Fin n, ∑ r : Fin n,
          θ b r * (linkWeight C x v b * linkWeight C x v r * linkRes C x v b r * Ew v b r) ≤
        ∑ b : Fin n, ∑ r : Fin n,
          linkWeight C x v b * linkWeight C x v r * linkRes C x v b r * Ew v b r := by
      let G2 (b r : Fin n) : ℝ := linkWeight C x v b * linkWeight C x v r * linkRes C x v b r * Ew v b r
      have hG2_nn : ∀ b r, 0 ≤ G2 b r := fun b r =>
        mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (h.x_nonneg b) (activeMat_nonneg h v b))
          (mul_nonneg (h.x_nonneg r) (activeMat_nonneg h v r))) (hR_nn v b r)) (hEw_nn v b r)
      have hG2_sym : ∀ b r, G2 r b = G2 b r := fun b r => by
        dsimp [G2]; rw [hR_sym v b r, hEw_sym v b r]; ring
      have hsw : ∑ b, ∑ r, θ b r * G2 b r = ∑ b, ∑ r, θ r b * G2 b r :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun r _ => by rw [hG2_sym b r])
      have havg : 2 * ∑ b, ∑ r, θ b r * G2 b r = ∑ b, ∑ r, (θ b r + θ r b) * G2 b r := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← hsw]; ring
      have hle := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
        Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_right (hθ_sum b r) (hG2_nn b r)
      have hr : ∑ b, ∑ r, (2 : ℝ) * G2 b r = 2 * ∑ b, ∑ r, G2 b r := by simp_rw [← Finset.mul_sum]
      linarith [havg, hle, hr]
    linarith [hstep_b, mul_le_mul_of_nonneg_left hsym_cap (h.x_nonneg v)]
  have hres_lb : (3 / 2) * (∑ a_ : Fin n, ∑ b ∈ Finset.univ.filter (fun b => a_ < b),
        ∑ c ∈ Finset.univ.filter (fun c => b < c), x a_ * x b * x c * mTri a_ b c) ≤
      (3 / 4) * (∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkRes C x z u v *
          (1 + normSkew C z u * normSkew C z v)) := by
    linarith [hordered_le, hbudget]
  have hbase' : (3 / 2) * gapVar C x +
      (1 / 2) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * linkTau C x z u v w +
      (3 / 4) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkRes C x z u v *
          (1 + normSkew C z u * normSkew C z v) -
      gapTriple C x ≤ 2 * tracePow C x 3 - (3 * a - 1) ^ 2 := hbase
  unfold thm24Bound thm21Bound
  have htau_eq : ∀ z u v w,
      (let qm := max (linkCommonGap C x z u v) (max (linkCommonGap C x z v w) (linkCommonGap C x z w u))
       if qm = 0 then (0 : ℝ) else gapMat C u v * gapMat C v w * gapMat C w u / qm) =
      linkTau C x z u v w := fun _ _ _ _ => rfl
  simp_rw [htau_eq]
  change (3 / 2) * gapVar C x + (1 / 2) * _ - gapTriple C x + (3 / 2) * _ ≤ _
  linarith [hbase', hres_lb]

/-! ### Upgrade D: Finite-Minimal `hLeast` Engines (`Neon #2 Lemma 1.1`, `Thm 2.1`, `Thm 3.1`) -/

/-- **Universal Upgrade D1 (`Neon #2 Lemma 1.1`):**
    On any least-order half-diagonal counterexample to `SharpCubicHolds` in `(1/3, 1/2)`:
    1. `∀ i, 0 < x i`,
    2. `∑ i, x i ^ 3 < 4 * (3 * a - 1) ^ 2`,
    3. `∀ i, x i < 2 * a`,
    4. Off-diagonal row-scaling produces a `RowEqualized` half-diagonal counterexample
       `(C', x, a)` of the **exact same** least order `n`! -/
theorem least_ce_strict_pos_and_row_equalized {n : ℕ} (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (hSK : SoftKernel C x) (hHalf : IsHalfDiag C) (hMin : HasMinScore C x a)
    (hlo : 1 / 3 < a) (hhi : a < 1 / 2) (hFail : ¬SharpCubicHolds C x a)
    (hLeast : ∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
      SoftKernel C' x' → IsHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a') :
    (∀ i : Fin n, 0 < x i) ∧
    (∑ i : Fin n, x i ^ 3 < 4 * (3 * a - 1) ^ 2) ∧
    (∀ i : Fin n, x i < 2 * a) ∧
    (∃ C' : Matrix (Fin n) (Fin n) ℝ,
      SoftKernel C' x ∧ IsHalfDiag C' ∧ RowEqualized C' x a ∧
      (∀ i j : Fin n, C' i j ≤ C i j) ∧
      tracePow C' x 3 ≤ tracePow C x 3 ∧
      ¬SharpCubicHolds C' x a) := by
  have hlt_SC : 2 * tracePow C x 3 < (3 * a - 1) ^ 2 := by
    unfold SharpCubicHolds at hFail
    rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)] at hFail; linarith
  -- 1. Strict positivity `0 < x i`
  have hxpos : ∀ i : Fin n, 0 < x i := fun i0 => by
    by_contra hle
    have hx0 : x i0 = 0 := le_antisymm (le_of_not_gt hle) (hSK.x_nonneg i0)
    have hcard : Fintype.card {i : Fin n // i ≠ i0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let e : Fin (n - 1) ≃ {i : Fin n // i ≠ i0} := (Fintype.equivFinOfCardEq hcard).symm
    let C' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun u v => C (e u).1 (e v).1
    let x' : Fin (n - 1) → ℝ := fun u => x (e u).1
    have hsum_drop : ∀ (f : Fin n → ℝ), f i0 = 0 → ∑ u : Fin (n - 1), f (e u).1 = ∑ i : Fin n, f i :=
      fun f hf0 => by
        rw [Equiv.sum_comp e (fun p : {i : Fin n // i ≠ i0} => f p.1)]
        rw [← Finset.sum_subtype (Finset.univ.erase i0) (fun i => by simp) f]
        have : ∑ i : Fin n, f i = f i0 + ∑ i ∈ Finset.univ.erase i0, f i :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
        rw [this, hf0, zero_add]
    have hSK' : SoftKernel C' x' :=
      { x_nonneg := fun u => hSK.x_nonneg (e u).1
        x_sum := by rw [hsum_drop x hx0]; exact hSK.x_sum
        C_nonneg := fun u v => hSK.C_nonneg (e u).1 (e v).1
        pair_le_one := fun u v => hSK.pair_le_one (e u).1 (e v).1 }
    have hHalf' : IsHalfDiag C' := fun u => hHalf (e u).1
    have hMin' : HasMinScore C' x' a := fun u => by
      dsimp [rowScore, C', x']
      rw [hsum_drop (fun i => C (e u).1 i * x i) (by simp [hx0])]
      exact hMin (e u).1
    have hT3' : tracePow C' x' 3 = tracePow C x 3 := by
      rw [tracePow_three_triple, tracePow_three_triple]
      have hdrop3 : ∀ (F : Fin n → Fin n → Fin n → ℝ),
          (∀ v w, F i0 v w = 0) → (∀ u w, F u i0 w = 0) → (∀ u v, F u v i0 = 0) →
          ∑ u : Fin (n - 1), ∑ v : Fin (n - 1), ∑ w : Fin (n - 1), F (e u).1 (e v).1 (e w).1 =
          ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, F u v w := fun F h1 h2 h3 => by
        have hw : ∀ u v, ∑ w : Fin (n - 1), F u v (e w).1 = ∑ w : Fin n, F u v w :=
          fun u v => hsum_drop (fun w => F u v w) (h3 u v)
        simp_rw [hw]
        have hv : ∀ u, ∑ v : Fin (n - 1), ∑ w : Fin n, F u (e v).1 w = ∑ v : Fin n, ∑ w : Fin n, F u v w :=
          fun u => hsum_drop (fun v => ∑ w, F u v w) (Finset.sum_eq_zero fun w _ => h2 u w)
        simp_rw [hv]
        exact hsum_drop (fun u => ∑ v, ∑ w, F u v w)
          (Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => h1 v w)
      exact hdrop3 (fun u v w => x u * x v * x w * C u v * C v w * C w u)
        (fun _ _ => by simp [hx0]) (fun _ _ => by simp [hx0]) (fun _ _ => by simp [hx0])
    have hSC' := hLeast (n - 1) (by omega) C' x' a hSK' hHalf' hMin'
    unfold SharpCubicHolds at hSC'
    rw [hT3', max_eq_right (by linarith : 0 ≤ 3 * a - 1)] at hSC'
    linarith [hlt_SC, hSC']
  -- 2. Diagonal cube floor: `∑ x_i³ ≤ 8 T_3 < 4 (3a - 1)²`
  have hdiag_lb : (1 / 4) * ∑ i : Fin n, x i ^ 3 ≤ 2 * tracePow C x 3 := by
    rw [tracePow_three_triple]
    have hpt : ∀ i : Fin n, (1 / 8) * x i ^ 3 ≤
        ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * C i j * C j k * C k i := fun i => by
      have h1 := Finset.single_le_sum (f := fun k => x i * x i * x k * C i i * C i k * C k i)
        (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (hSK.x_nonneg i) (hSK.x_nonneg i)) (hSK.x_nonneg k)) (hSK.C_nonneg i i))
          (hSK.C_nonneg i k)) (hSK.C_nonneg k i)) (Finset.mem_univ i)
      have h2 := Finset.single_le_sum (f := fun j => ∑ k, x i * x j * x k * C i j * C j k * C k i)
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (hSK.x_nonneg i) (hSK.x_nonneg j)) (hSK.x_nonneg k)) (hSK.C_nonneg i j))
          (hSK.C_nonneg j k)) (hSK.C_nonneg k i)) (Finset.mem_univ i)
      have hdiag : x i * x i * x i * C i i * C i i * C i i = (1 / 8) * x i ^ 3 := by
        rw [hHalf i]; ring
      linarith [h1, h2, hdiag]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [← Finset.mul_sum] at hs; linarith
  have hcube_lt : ∑ i : Fin n, x i ^ 3 < 4 * (3 * a - 1) ^ 2 := by linarith [hdiag_lb, hlt_SC]
  -- 3. Pointwise mass cap `x_i < 2 * a`
  have hx_lt_2a : ∀ i : Fin n, x i < 2 * a := fun i => by
    have hsingle : x i ^ 3 ≤ ∑ j : Fin n, x j ^ 3 :=
      Finset.single_le_sum (fun j _ => pow_nonneg (hSK.x_nonneg j) 3) (Finset.mem_univ i)
    have hpoly : 4 * (3 * a - 1) ^ 2 < (2 * a) ^ 3 := by
      have : (2 * a) ^ 3 - 4 * (3 * a - 1) ^ 2 = 4 * (2 * a - 1) * (a ^ 2 - 4 * a + 1) := by ring
      have hq : a ^ 2 - 4 * a + 1 < 0 := by nlinarith [hlo, hhi]
      nlinarith
    have hxi3 : x i ^ 3 < (2 * a) ^ 3 := by linarith
    by_contra hge; push Not at hge
    have : (2 * a) ^ 3 ≤ x i ^ 3 := pow_le_pow_left₀ (by linarith) hge 3
    linarith
  -- 4. Off-diagonal row-scaling equalization `C'`
  let s (i : Fin n) : ℝ := (a - x i / 2) / (rowScore C x i - x i / 2)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i =>
    div_pos (by linarith [hx_lt_2a i]) (by linarith [hMin i, hx_lt_2a i])
  have hs_le1 : ∀ i : Fin n, s i ≤ 1 := fun i =>
    (div_le_one (by linarith [hMin i, hx_lt_2a i])).mpr (by linarith [hMin i])
  let C' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = j then 1 / 2 else s i * C i j
  have hC'_le : ∀ i j : Fin n, C' i j ≤ C i j := fun i j => by
    dsimp [C']; split_ifs with heq
    · subst heq; rw [hHalf i]
    · exact mul_le_of_le_one_left (hSK.C_nonneg i j) (hs_le1 i)
  have hC'_nn : ∀ i j : Fin n, 0 ≤ C' i j := fun i j => by
    dsimp [C']; split_ifs
    · norm_num
    · exact mul_nonneg (le_of_lt (hs_pos i)) (hSK.C_nonneg i j)
  have hC'_sk : SoftKernel C' x :=
    { x_nonneg := hSK.x_nonneg
      x_sum := hSK.x_sum
      C_nonneg := hC'_nn
      pair_le_one := fun i j => by linarith [hC'_le i j, hC'_le j i, hSK.pair_le_one i j] }
  have hC'_half : IsHalfDiag C' := fun i => by simp [C']
  have hC'_eq : RowEqualized C' x a := fun i => by
    unfold rowScore
    have h1 := (Finset.add_sum_erase Finset.univ (fun j => C' i j * x j) (Finset.mem_univ i)).symm
    have h2 := (Finset.add_sum_erase Finset.univ (fun j => C i j * x j) (Finset.mem_univ i)).symm
    have hoff : ∑ j ∈ Finset.univ.erase i, C' i j * x j =
        s i * ∑ j ∈ Finset.univ.erase i, C i j * x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [C', hne, mul_assoc]
    have hrem : ∑ j ∈ Finset.univ.erase i, C i j * x j = rowScore C x i - x i / 2 := by
      have hd : C i i * x i = x i / 2 := by rw [hHalf i]; ring
      change rowScore C x i = C i i * x i + _ at h2; linarith
    have hden_ne : rowScore C x i - x i / 2 ≠ 0 := ne_of_gt (by linarith [hMin i, hx_lt_2a i])
    rw [h1, hC'_half i, hoff, hrem]; dsimp [s]
    have hmul : (a - x i / 2) / (rowScore C x i - x i / 2) * (rowScore C x i - x i / 2) = a - x i / 2 :=
      div_mul_cancel₀ _ hden_ne
    rw [hmul]; ring
  have hT3_le : tracePow C' x 3 ≤ tracePow C x 3 := by
    rw [tracePow_three_triple, tracePow_three_triple]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      Finset.sum_le_sum fun w _ => ?_
    have hxw : 0 ≤ x u * x v * x w :=
      mul_nonneg (mul_nonneg (hSK.x_nonneg u) (hSK.x_nonneg v)) (hSK.x_nonneg w)
    have hprod : C' u v * C' v w * C' w u ≤ C u v * C v w * C w u :=
      mul_le_mul (mul_le_mul (hC'_le u v) (hC'_le v w) (hC'_nn v w) (hSK.C_nonneg u v))
        (hC'_le w u) (hC'_nn w u) (mul_nonneg (hSK.C_nonneg u v) (hSK.C_nonneg v w))
    calc x u * x v * x w * C' u v * C' v w * C' w u
        = x u * x v * x w * (C' u v * C' v w * C' w u) := by ring
      _ ≤ x u * x v * x w * (C u v * C v w * C w u) := mul_le_mul_of_nonneg_left hprod hxw
      _ = _ := by ring
  have hFail' : ¬SharpCubicHolds C' x a := by
    unfold SharpCubicHolds; rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)]; linarith [hlt_SC, hT3_le]
  exact ⟨hxpos, hcube_lt, hx_lt_2a, C', hC'_sk, hC'_half, hC'_eq, hC'_le, hT3_le, hFail'⟩

/-- **Universal Upgrade D2 (`Neon #2 Theorem 2.1` — Exact Pair-Contraction Cubic Jump):**
    On any half-diagonal `SoftKernel C x` and distinct `u, v` with `x u + x v > 0` and
    `G_{uv} = 0`, merging `{u, v}` preserves `SoftKernel`, `IsHalfDiag`, `RowEqualized a`,
    and obeys the exact cubic jump
    `2 T_3(C / {u,v}) - 2 T_3(C) = (6 x_u x_v / (x_u + x_v)) · (T_{uv} + T_{vu} - T_{uu} - T_{vv})`. -/
theorem gap_free_pair_contraction_jump {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (hSK : SoftKernel C x) (hHalf : IsHalfDiag C)
    {u v : Fin n} (huv : u ≠ v) (hxs_pos : 0 < x u + x v) (hG0 : gapMat C u v = 0) :
    let e : Fin (n - 1) ≃ {i : Fin n // i ≠ v} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
    let x' : Fin (n - 1) → ℝ := fun i => if (e i).1 = u then x u + x v else x (e i).1
    let C' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun i j =>
      if (e i).1 = u ∧ (e j).1 = u then 1 / 2
      else if (e i).1 = u then (x u * C u (e j).1 + x v * C v (e j).1) / (x u + x v)
      else if (e j).1 = u then (x u * C (e i).1 u + x v * C (e i).1 v) / (x u + x v)
      else C (e i).1 (e j).1
    let Tmat : Matrix (Fin n) (Fin n) ℝ :=
      C * Matrix.diagonal x * C * Matrix.diagonal x * C
    SoftKernel C' x' ∧ IsHalfDiag C' ∧
    (RowEqualized C x a → RowEqualized C' x' a) ∧
    (2 * tracePow C' x' 3 - 2 * tracePow C x 3 =
      (6 * x u * x v / (x u + x v)) * (Tmat u v + Tmat v u - Tmat u u - Tmat v v)) := by
  intro e x' C' Tmat
  have hsum_drop : ∀ (f : Fin n → ℝ),
      ∑ i : Fin (n - 1), f (e i).1 = ∑ k ∈ Finset.univ.erase v, f k := fun f => by
    rw [Equiv.sum_comp e (fun p : {i : Fin n // i ≠ v} => f p.1)]
    exact (Finset.sum_subtype (Finset.univ.erase v) (p := fun i => i ≠ v) (fun _ => by simp) f).symm
  have hC'_sk : SoftKernel C' x' :=
    { x_nonneg := fun i => by dsimp [x']; split_ifs; exact le_of_lt hxs_pos; exact hSK.x_nonneg _
      x_sum := by
        calc ∑ i : Fin (n - 1), x' i
            = ∑ k ∈ Finset.univ.erase v, (if k = u then x u + x v else x k) :=
                hsum_drop (fun k => if k = u then x u + x v else x k)
          _ = (x u + x v) + ∑ k ∈ (Finset.univ.erase v).erase u, x k := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
                simp only [↓reduceIte]; congr 1
                refine Finset.sum_congr rfl fun k hk => by simp [(Finset.ne_of_mem_erase hk)]
          _ = x v + (x u + ∑ k ∈ (Finset.univ.erase v).erase u, x k) := by ring
          _ = x v + ∑ k ∈ Finset.univ.erase v, x k := by
                rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
          _ = 1 := by rw [Finset.add_sum_erase _ _ (Finset.mem_univ v)]; exact hSK.x_sum
      C_nonneg := fun i j => by
        dsimp [C']; split_ifs
        · norm_num
        · exact div_nonneg (add_nonneg (mul_nonneg (hSK.x_nonneg u) (hSK.C_nonneg u _))
            (mul_nonneg (hSK.x_nonneg v) (hSK.C_nonneg v _))) (le_of_lt hxs_pos)
        · exact div_nonneg (add_nonneg (mul_nonneg (hSK.x_nonneg u) (hSK.C_nonneg _ u))
            (mul_nonneg (hSK.x_nonneg v) (hSK.C_nonneg _ v))) (le_of_lt hxs_pos)
        · exact hSK.C_nonneg _ _
      pair_le_one := fun i j => by
        dsimp [C']
        by_cases hi : (e i).1 = u <;> by_cases hj : (e j).1 = u
        · simp [hi, hj]; norm_num
        · simp only [hi, hj, and_false, false_and, ↓reduceIte]
          rw [← add_div, div_le_one hxs_pos]
          nlinarith [hSK.pair_le_one u (e j).1, hSK.pair_le_one v (e j).1,
            hSK.x_nonneg u, hSK.x_nonneg v]
        · simp only [hi, hj, true_and, false_and, ↓reduceIte]
          rw [← add_div, div_le_one hxs_pos]
          nlinarith [hSK.pair_le_one (e i).1 u, hSK.pair_le_one (e i).1 v,
            hSK.x_nonneg u, hSK.x_nonneg v]
        · simp only [hi, hj, and_false, ↓reduceIte]; exact hSK.pair_le_one _ _ }
  have hC'_half : IsHalfDiag C' := fun i => by
    dsimp [C']; by_cases hi : (e i).1 = u
    · simp [hi]
    · simp [hi, hHalf (e i).1]
  have hC'_eq : RowEqualized C x a → RowEqualized C' x' a := fun heq i => by
    unfold rowScore
    have hpull : ∀ (f : Fin n → ℝ), ∑ j : Fin (n - 1), f (e j).1 = ∑ k ∈ Finset.univ.erase v, f k := hsum_drop
    have hpair_eq : C u v + C v u = 1 := by dsimp [gapMat] at hG0; linarith
    by_cases hi : (e i).1 = u
    · have hsum_j : ∑ j : Fin (n - 1), C' i j * x' j =
          (x u * rowScore C x u + x v * rowScore C x v) / (x u + x v) := by
        calc ∑ j : Fin (n - 1), C' i j * x' j
            = ∑ k ∈ Finset.univ.erase v,
                (if k = u then (1 / 2) * (x u + x v)
                 else (x u * C u k + x v * C v k) / (x u + x v) * x k) := by
                rw [← hpull]; refine Finset.sum_congr rfl fun j _ => ?_
                dsimp [C', x']; by_cases hj : (e j).1 = u <;> simp [hi, hj]
          _ = (1 / 2) * (x u + x v) + ∑ k ∈ (Finset.univ.erase v).erase u,
                (x u * C u k + x v * C v k) / (x u + x v) * x k := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
                simp only [↓reduceIte]; congr 1
                refine Finset.sum_congr rfl fun k hk => by simp [(Finset.ne_of_mem_erase hk)]
          _ = (x u * (C u u * x u + C u v * x v + ∑ k ∈ (Finset.univ.erase v).erase u, C u k * x k) +
               x v * (C v u * x u + C v v * x v + ∑ k ∈ (Finset.univ.erase v).erase u, C v k * x k)) /
              (x u + x v) := by
                have hs : ∑ k ∈ (Finset.univ.erase v).erase u,
                      (x u * C u k + x v * C v k) / (x u + x v) * x k =
                    (x u * ∑ k ∈ (Finset.univ.erase v).erase u, C u k * x k +
                     x v * ∑ k ∈ (Finset.univ.erase v).erase u, C v k * x k) / (x u + x v) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [hs, hHalf u, hHalf v]; field_simp [ne_of_gt hxs_pos]
                linear_combination -2 * x u * x v * hpair_eq
          _ = (x u * rowScore C x u + x v * rowScore C x v) / (x u + x v) := by
                congr 1; congr 1
                · congr 1; unfold rowScore
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
                      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]; ring
                · congr 1; unfold rowScore
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
                      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]; ring
      rw [hsum_j, heq u, heq v]; field_simp [ne_of_gt hxs_pos]
    · have hsum_j : ∑ j : Fin (n - 1), C' i j * x' j = rowScore C x (e i).1 := by
        calc ∑ j : Fin (n - 1), C' i j * x' j
            = ∑ k ∈ Finset.univ.erase v,
                (if k = u then C (e i).1 u * x u + C (e i).1 v * x v else C (e i).1 k * x k) := by
                rw [← hpull]; refine Finset.sum_congr rfl fun j _ => ?_
                dsimp [C', x']; by_cases hj : (e j).1 = u
                · simp only [hi, hj, false_and, ↓reduceIte]
                  field_simp [ne_of_gt hxs_pos]
                · simp [hi, hj]
          _ = (C (e i).1 u * x u + C (e i).1 v * x v) +
                ∑ k ∈ (Finset.univ.erase v).erase u, C (e i).1 k * x k := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
                simp only [↓reduceIte]; congr 1
                refine Finset.sum_congr rfl fun k hk => by simp [(Finset.ne_of_mem_erase hk)]
          _ = rowScore C x (e i).1 := by
                unfold rowScore
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
                    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]; ring
      rw [hsum_j, heq (e i).1]
  -- Exact operator proof: `M' ≃ P M P` with `P = I - e_uv e_uvᵀ`, `e_uvᵀ M e_uv = 0`!
  have hjump : 2 * tracePow C' x' 3 - 2 * tracePow C x 3 =
      (6 * x u * x v / (x u + x v)) * (Tmat u v + Tmat v u - Tmat u u - Tmat v v) := by
    let sv : Fin n → ℝ := fun i => Real.sqrt (x i)
    have hsv_sq : ∀ i, sv i ^ 2 = x i := fun i => Real.sq_sqrt (hSK.x_nonneg i)
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal sv * C * Matrix.diagonal sv
    let ev : Fin n → ℝ := fun i =>
      if i = u then sv v / Real.sqrt (x u + x v)
      else if i = v then -sv u / Real.sqrt (x u + x v)
      else 0
    have hM_ent : ∀ i j, M i j = sv i * C i j * sv j := fun i j => by
      simp [M, Matrix.mul_apply, Matrix.diagonal_apply]
    have hev_norm : ∑ i, ev i ^ 2 = 1 := by
      have h1 : ∑ i, ev i ^ 2 = ev u ^ 2 + ev v ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hz : ∑ i ∈ (Finset.univ.erase u).erase v, ev i ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hnv : i ≠ v := Finset.ne_of_mem_erase hi
            have hnu : i ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [ev, hnu, hnv]
        rw [hz, add_zero]
      rw [h1]; dsimp [ev]
      simp only [huv.symm, ↓reduceIte, div_pow, neg_sq, Real.sq_sqrt (le_of_lt hxs_pos), hsv_sq]
      field_simp [ne_of_gt hxs_pos]; ring
    have heMe : ∑ i, ∑ j, ev i * M i j * ev j = 0 := by
      have hpair : ∀ (f : Fin n → Fin n → ℝ), (∀ i j, i ≠ u → i ≠ v → f i j = 0) →
          (∀ i j, j ≠ u → j ≠ v → f i j = 0) →
          ∑ i, ∑ j, f i j = f u u + f u v + f v u + f v v := fun f h1 h2 => by
        have hin : ∀ i, ∑ j, f i j = f i u + f i v := fun i => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
          have hz : ∑ j ∈ (Finset.univ.erase u).erase v, f i j = 0 :=
            Finset.sum_eq_zero fun j hj => h2 i j
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
          rw [hz, add_zero]
        simp_rw [hin]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hz : ∑ i ∈ (Finset.univ.erase u).erase v, (f i u + f i v) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hnv : i ≠ v := Finset.ne_of_mem_erase hi
            have hnu : i ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            rw [h1 i u hnu hnv, h1 i v hnu hnv, add_zero]
        rw [hz, add_zero]; ring
      rw [hpair (fun i j => ev i * M i j * ev j)
        (fun i _ hnu hnv => by simp [ev, hnu, hnv]) (fun _ j hnu hnv => by simp [ev, hnu, hnv])]
      simp only [hM_ent, ev, huv.symm, ↓reduceIte, hHalf u, hHalf v]
      have hG : C u v + C v u = 1 := by dsimp [gapMat] at hG0; linarith
      have hden : Real.sqrt (x u + x v) ^ 2 = x u + x v := Real.sq_sqrt (le_of_lt hxs_pos)
      calc _ = (sv u ^ 2 * sv v ^ 2 / Real.sqrt (x u + x v) ^ 2) * (1 - C u v - C v u) := by ring
        _ = 0 := by rw [show 1 - C u v - C v u = 0 by linarith, mul_zero]
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ev i * ev j
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - E
    have hE_idem : E * E = E := by
      ext i j; simp only [E, Matrix.mul_apply, Matrix.of_apply]
      calc ∑ k, (ev i * ev k) * (ev k * ev j)
          = (ev i * ev j) * ∑ k, ev k ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ev i * ev j := by rw [hev_norm, mul_one]
    have hEME : E * M * E = 0 := by
      ext i j; simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      calc ∑ k, (∑ l, ev i * ev l * M l k) * (ev k * ev j)
          = (ev i * ev j) * ∑ l, ∑ k, ev l * M l k * ev k := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [heMe, mul_zero]
    -- Trace shift: `tr((P M P)^3) = tr(M^3) - 3 * tr(E * M^3)`!
    have htr_PMP : ((P * M * P) ^ 3).trace = (M ^ 3).trace - 3 * (E * M ^ 3).trace := by
      have hP_idem : P * P = P := by
        dsimp [P]; rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, hE_idem]; simp [sub_eq_add_neg]
      have htr_pow : ((P * M * P) ^ 3).trace = ((P * M) ^ 3).trace := by
        have h1 : (P * M * P) ^ 3 = P * M * P * M * P * M * P := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          rw [← mul_assoc P P, hP_idem, ← mul_assoc P P, hP_idem]
        have h2 : (P * M) ^ 3 = P * M * P * M * P * M := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [h1, h2, Matrix.trace_mul_comm (P * M * P * M * P * M) P]
        have hassoc : P * (P * M * P * M * P * M) = (P * P) * M * P * M * P * M := by simp only [mul_assoc]
        rw [hassoc, hP_idem]
      have hexp : (P * M) ^ 3 = M ^ 3 - E * M ^ 3 - M * E * M ^ 2 - M ^ 2 * E * M +
          (E * M * E) * M ^ 2 + (E * M ^ 2 * E) * M + M * (E * M * E) * M -
          (E * M * E) * M * E * M := by
        dsimp [P]
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, mul_assoc]
        abel
      have htr_cyc : ∀ (A B : Matrix (Fin n) (Fin n) ℝ), (A * B).trace = (B * A).trace :=
        Matrix.trace_mul_comm
      have h1 : (M * E * M ^ 2).trace = (E * M ^ 3).trace := by
        rw [mul_assoc, htr_cyc M (E * M ^ 2), mul_assoc, ← pow_succ]
      have h2 : (M ^ 2 * E * M).trace = (E * M ^ 3).trace := by
        rw [mul_assoc, htr_cyc (M ^ 2) (E * M), mul_assoc,
            show M * M ^ 2 = M ^ 3 by rw [← pow_succ']]
      have h3 : ((E * M ^ 2 * E) * M).trace = 0 := by
        have hass : (E * M ^ 2 * E) * M = (E * M ^ 2) * (E * M) := by simp only [mul_assoc]
        rw [hass, htr_cyc]
        have hass2 : E * M * (E * M ^ 2) = (E * M * E) * M ^ 2 := by simp only [mul_assoc]
        rw [hass2, hEME, zero_mul, Matrix.trace_zero]
      have h4 : ((E * M * E) * M ^ 2).trace = 0 := by rw [hEME, zero_mul, Matrix.trace_zero]
      have h5 : (M * (E * M * E) * M).trace = 0 := by rw [hEME, mul_zero, zero_mul, Matrix.trace_zero]
      have h6 : ((E * M * E) * M * E * M).trace = 0 := by rw [hEME, zero_mul, zero_mul, zero_mul, Matrix.trace_zero]
      rw [htr_pow, hexp,
          Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          h1, h2, h3, h4, h5, h6]
      ring
    -- Identify `tr(M^3) = tracePow C x 3` and `tr((PMP)^3) = tracePow C' x' 3`
    have htr_M3 : (M ^ 3).trace = tracePow C x 3 := by
      rw [tracePow_three_triple]; unfold Matrix.trace
      simp only [pow_succ, pow_zero, one_mul, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ k, (∑ j, M i j * M j k) * M k i
          = ∑ k, ∑ j, M i j * M j k * M k i := Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
        _ = ∑ j, ∑ k, x i * x j * x k * C i j * C j k * C k i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              simp only [hM_ent]
              calc sv i * C i j * sv j * (sv j * C j k * sv k) * (sv k * C k i * sv i)
                  = sv i ^ 2 * sv j ^ 2 * sv k ^ 2 * C i j * C j k * C k i := by ring
                _ = _ := by rw [hsv_sq, hsv_sq, hsv_sq]
    -- Identify `tr(E * M^3) = (x u * x v / (x u + x v)) * (Tmat u u + Tmat v v - Tmat u v - Tmat v u)`
    have htr_EM3 : (E * M ^ 3).trace =
        (x u * x v / (x u + x v)) * (Tmat u u + Tmat v v - Tmat u v - Tmat v u) := by
      have hM3_ent : ∀ i j, (M ^ 3) i j = sv i * Tmat i j * sv j := fun i j => by
        simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, hM_ent, Tmat, Matrix.diagonal_apply]
        calc ∑ k, (∑ l, sv i * C i l * sv l * (sv l * C l k * sv k)) * (sv k * C k j * sv j)
            = ∑ k, ∑ l, sv i * (C i l * x l * C l k * x k * C k j) * sv j :=
                Finset.sum_congr rfl fun k _ => by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
                  calc sv i * C i l * sv l * (sv l * C l k * sv k) * (sv k * C k j * sv j)
                      = sv i * (C i l * sv l ^ 2 * C l k * sv k ^ 2 * C k j) * sv j := by ring
                    _ = _ := by rw [hsv_sq, hsv_sq]
          _ = sv i * (∑ k, ∑ l, C i l * x l * C l k * x k * C k j) * sv j := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = _ := by
                congr 2; refine Finset.sum_congr rfl fun k _ => ?_
                simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                  Finset.sum_mul]
      have htr_eq : (E * M ^ 3).trace = ∑ i, ∑ j, ev i * (M ^ 3) j i * ev j := by
        unfold Matrix.trace; simp only [Matrix.diag_apply, Matrix.mul_apply, E, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hin : ∀ i, ∑ j, ev i * (M ^ 3) j i * ev j =
          ev i * (M ^ 3) u i * ev u + ev i * (M ^ 3) v i * ev v := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hz : ∑ j ∈ (Finset.univ.erase u).erase v, ev i * (M ^ 3) j i * ev j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp [ev, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj), Finset.ne_of_mem_erase hj]
        rw [hz, add_zero]
      rw [htr_eq]; simp_rw [hin]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hz : ∑ i ∈ (Finset.univ.erase u).erase v,
          (ev i * (M ^ 3) u i * ev u + ev i * (M ^ 3) v i * ev v) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [ev, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi]
      rw [hz, add_zero]
      simp only [hM3_ent, ev, huv.symm, ↓reduceIte]
      have hden : Real.sqrt (x u + x v) ^ 2 = x u + x v := Real.sq_sqrt (le_of_lt hxs_pos)
      calc _ = (sv u ^ 2 * sv v ^ 2 / Real.sqrt (x u + x v) ^ 2) *
              (Tmat u u + Tmat v v - Tmat u v - Tmat v u) := by ring
        _ = _ := by rw [hsv_sq, hsv_sq, hden]
    -- Identify `tr((PMP)^3) = tracePow C' x' 3` via isometric embedding `Q : Fin (n-1) → Fin n`
    let Q : Matrix (Fin (n - 1)) (Fin n) ℝ := Matrix.of fun i k =>
      if (e i).1 = u then
        if k = u then sv u / Real.sqrt (x u + x v)
        else if k = v then sv v / Real.sqrt (x u + x v)
        else 0
      else if k = (e i).1 then 1 else 0
    let M' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
      Matrix.diagonal (fun i => Real.sqrt (x' i)) * C' * Matrix.diagonal (fun i => Real.sqrt (x' i))
    have hQQ : Q * Q.transpose = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Q, Matrix.one_apply]
      by_cases hi : (e i).1 = u <;> by_cases hj : (e j).1 = u
      · have hij : i = j := e.injective (Subtype.ext (by rw [hi, hj]))
        subst hij; simp only [hi, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hz : ∑ k ∈ (Finset.univ.erase u).erase v,
            (if k = u then sv u / Real.sqrt (x u + x v) else if k = v then sv v / Real.sqrt (x u + x v) else 0) *
            (if k = u then sv u / Real.sqrt (x u + x v) else if k = v then sv v / Real.sqrt (x u + x v) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
        rw [hz, add_zero]; simp only [huv.symm, ↓reduceIte, ← sq, div_pow, hsv_sq, Real.sq_sqrt (le_of_lt hxs_pos)]
        field_simp [ne_of_gt hxs_pos]
      · have hne : i ≠ j := fun he => hj (by rw [← he, hi])
        simp only [hi, hj, hne, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ => by
          by_cases hk : k = (e j).1
          · subst hk; simp [hj, (e j).2]
          · simp [hk]
      · have hne : i ≠ j := fun he => hi (by rw [he, hj])
        simp only [hi, hj, hne, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ => by
          by_cases hk : k = (e i).1
          · subst hk; simp [hi, (e i).2]
          · simp [hk]
      · simp only [hi, hj, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          rw [Finset.sum_eq_single (e i).1 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        · have hne : (e i).1 ≠ (e j).1 := fun he => hij (e.injective (Subtype.ext he))
          simp only [hij, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ => by
            by_cases hk : k = (e i).1
            · subst hk; simp [hne]
            · simp [hk]
    have hQtQ : Q.transpose * Q = P := by
      ext k l; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Q, P, E,
        Matrix.sub_apply, Matrix.one_apply]
      rw [hsum_drop (fun a =>
        (if a = u then if k = u then sv u / Real.sqrt (x u + x v) else if k = v then sv v / Real.sqrt (x u + x v) else 0
         else if k = a then 1 else 0) *
        (if a = u then if l = u then sv u / Real.sqrt (x u + x v) else if l = v then sv v / Real.sqrt (x u + x v) else 0
         else if l = a then 1 else 0))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)]
      simp only [↓reduceIte]
      have hden : Real.sqrt (x u + x v) ^ 2 = x u + x v := Real.sq_sqrt (le_of_lt hxs_pos)
      have hz_sum : ∀ (p q : Fin n), p = u ∨ p = v ∨ q = u ∨ q = v →
          ∑ a ∈ (Finset.univ.erase v).erase u,
            (if a = u then if p = u then sv u / Real.sqrt (x u + x v) else if p = v then sv v / Real.sqrt (x u + x v) else 0
             else if p = a then 1 else 0) *
            (if a = u then if q = u then sv u / Real.sqrt (x u + x v) else if q = v then sv v / Real.sqrt (x u + x v) else 0
             else if q = a then 1 else 0) = 0 := fun p q hpq =>
        Finset.sum_eq_zero fun a ha => by
          have hau : a ≠ u := Finset.ne_of_mem_erase ha
          have hav : a ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
          simp only [hau, ↓reduceIte]
          rcases hpq with rfl | rfl | rfl | rfl
          · simp [hau.symm]
          · simp [hav.symm]
          · simp [hau.symm]
          · simp [hav.symm]
      by_cases hku : k = u <;> by_cases hkv : k = v <;> by_cases hlu : l = u <;> by_cases hlv : l = v
      all_goals try exact absurd (hku.symm.trans hkv) huv
      all_goals try exact absurd (hlu.symm.trans hlv) huv
      · rw [hku, hlu, hz_sum u u (Or.inl rfl)]
        simp only [add_zero, ev, ↓reduceIte, ← sq]
        have : sv u ^ 2 + sv v ^ 2 = Real.sqrt (x u + x v) ^ 2 := by rw [hsv_sq, hsv_sq, hden]
        field_simp [ne_of_gt hxs_pos]; linarith [this]
      · rw [hku, hlv, hz_sum u v (Or.inl rfl)]
        simp only [add_zero, ev, ↓reduceIte, huv, huv.symm, div_mul_div_comm, ← sq, hden]
        field_simp [ne_of_gt hxs_pos]; ring
      · rw [hku, hz_sum u l (Or.inl rfl)]
        simp [ev, hlu, hlv, Ne.symm hlu]
      · rw [hkv, hlu, hz_sum v u (Or.inr (Or.inl rfl))]
        simp only [add_zero, ev, ↓reduceIte, huv.symm, div_mul_div_comm, ← sq, hden]
        field_simp [ne_of_gt hxs_pos]; ring
      · rw [hkv, hlv, hz_sum v v (Or.inr (Or.inl rfl))]
        simp only [add_zero, ev, ↓reduceIte, huv.symm, ← sq]
        have : sv u ^ 2 + sv v ^ 2 = Real.sqrt (x u + x v) ^ 2 := by rw [hsv_sq, hsv_sq, hden]
        field_simp [ne_of_gt hxs_pos]; linarith [this]
      · rw [hkv, hz_sum v l (Or.inr (Or.inl rfl))]
        simp [ev, hlu, hlv, Ne.symm hlv]
      · rw [hlu, hz_sum k u (Or.inr (Or.inr (Or.inl rfl)))]
        simp [ev, hku, hkv]
      · rw [hlv, hz_sum k v (Or.inr (Or.inr (Or.inr rfl)))]
        simp [ev, hku, hkv]
      · simp only [hku, hkv, hlu, hlv, ↓reduceIte, zero_add, ev, mul_zero, sub_zero]
        by_cases hkl : k = l
        · subst hkl
          rw [Finset.sum_eq_single k
            (fun a ha hne => by simp [Finset.ne_of_mem_erase ha, Ne.symm hne])
            (fun hn => absurd (Finset.mem_erase.mpr ⟨hku, Finset.mem_erase.mpr ⟨hkv, Finset.mem_univ k⟩⟩) hn)]
          simp [hku]
        · simp only [hkl, ↓reduceIte]
          exact Finset.sum_eq_zero fun a ha => by
            simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]
            by_cases hka : k = a
            · subst hka; simp [Ne.symm hkl]
            · simp [hka]
    have hM'_eq : Q * M * Q.transpose = M' := by
      ext i j
      have hM'_ent : M' i j = Real.sqrt (x' i) * C' i j * Real.sqrt (x' j) := by
        simp [M', Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hM'_ent]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply]
      have hrow_u : ∀ k, ∑ l, (if l = u then sv u / Real.sqrt (x u + x v) else if l = v then sv v / Real.sqrt (x u + x v) else 0) * M l k =
          (x u * C u k + x v * C v k) / Real.sqrt (x u + x v) * sv k := fun k => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hz : ∑ l ∈ (Finset.univ.erase u).erase v,
            (if l = u then sv u / Real.sqrt (x u + x v) else if l = v then sv v / Real.sqrt (x u + x v) else 0) * M l k = 0 :=
          Finset.sum_eq_zero fun l hl => by
            simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl), Finset.ne_of_mem_erase hl]
        rw [hz, add_zero]; simp only [huv.symm, ↓reduceIte, hM_ent]
        calc sv u / Real.sqrt (x u + x v) * (sv u * C u k * sv k) +
              sv v / Real.sqrt (x u + x v) * (sv v * C v k * sv k)
            = (sv u ^ 2 * C u k + sv v ^ 2 * C v k) / Real.sqrt (x u + x v) * sv k := by ring
          _ = _ := by rw [hsv_sq, hsv_sq]
      by_cases hi : (e i).1 = u <;> by_cases hj : (e j).1 = u
      · simp only [hi, hj, ↓reduceIte, hrow_u, x', C']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hz : ∑ k ∈ (Finset.univ.erase u).erase v,
            (x u * C u k + x v * C v k) / Real.sqrt (x u + x v) * sv k *
              (if k = u then sv u / Real.sqrt (x u + x v) else if k = v then sv v / Real.sqrt (x u + x v) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
        rw [hz, add_zero]; simp only [huv.symm, ↓reduceIte, hHalf u, hHalf v, Matrix.of_apply, hi, hj, and_self]
        have hpair : C u v + C v u = 1 := by dsimp [gapMat] at hG0; linarith
        have hden : Real.sqrt (x u + x v) ^ 2 = x u + x v := Real.sq_sqrt (le_of_lt hxs_pos)
        calc _ = (sv u ^ 2 * x u / 2 + sv v ^ 2 * x v / 2 + x u * sv v ^ 2 * C u v + x v * sv u ^ 2 * C v u) /
                Real.sqrt (x u + x v) ^ 2 := by ring
          _ = (x u ^ 2 + x v ^ 2 + 2 * x u * x v * (C u v + C v u)) / (2 * (x u + x v)) := by
                rw [hsv_sq, hsv_sq, hden]; field_simp [ne_of_gt hxs_pos]; ring
          _ = (x u + x v) / 2 := by rw [hpair]; field_simp [ne_of_gt hxs_pos]; ring
          _ = _ := by rw [show Real.sqrt (x u + x v) * (1 / 2) * Real.sqrt (x u + x v) =
                Real.sqrt (x u + x v) ^ 2 / 2 by ring, hden]
      · simp only [hi, hj, ↓reduceIte, hrow_u, x', C', Matrix.of_apply, and_false]
        rw [Finset.sum_eq_single (e j).1 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, mul_one]
        have hsq : Real.sqrt (x u + x v) ^ 2 = x u + x v := Real.sq_sqrt (le_of_lt hxs_pos)
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hxs_pos)]
        rw [hsq]
      · simp only [hi, hj, ↓reduceIte, x', C', Matrix.of_apply, false_and]
        have hinner : ∀ k, ∑ l, (if l = (e i).1 then (1 : ℝ) else 0) * M l k = M (e i).1 k := fun k => by
          rw [Finset.sum_eq_single (e i).1 (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        simp_rw [hinner]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have hz : ∑ k ∈ (Finset.univ.erase u).erase v,
            M (e i).1 k * (if k = u then sv u / Real.sqrt (x u + x v) else if k = v then sv v / Real.sqrt (x u + x v) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
        rw [hz, add_zero]; simp only [huv.symm, ↓reduceIte, hM_ent]
        have hsq : Real.sqrt (x u + x v) ^ 2 = x u + x v := Real.sq_sqrt (le_of_lt hxs_pos)
        calc sv (e i).1 * C (e i).1 u * sv u * (sv u / Real.sqrt (x u + x v)) +
              sv (e i).1 * C (e i).1 v * sv v * (sv v / Real.sqrt (x u + x v))
            = sv (e i).1 * (sv u ^ 2 * C (e i).1 u + sv v ^ 2 * C (e i).1 v) / Real.sqrt (x u + x v) := by ring
          _ = sv (e i).1 * (x u * C (e i).1 u + x v * C (e i).1 v) / Real.sqrt (x u + x v) := by rw [hsv_sq, hsv_sq]
          _ = _ := by field_simp [ne_of_gt (Real.sqrt_pos.mpr hxs_pos)]; rw [hsq]; dsimp [sv]; ring
      · simp only [hi, hj, ↓reduceIte, x', C', Matrix.of_apply, and_false]
        have hinner : ∀ k, ∑ l, (if l = (e i).1 then (1 : ℝ) else 0) * M l k = M (e i).1 k := fun k => by
          rw [Finset.sum_eq_single (e i).1 (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        simp_rw [hinner]
        rw [Finset.sum_eq_single (e j).1 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [hM_ent, sv]
    have htr_M'3 : (M' ^ 3).trace = tracePow C' x' 3 := by
      rw [tracePow_three_triple]; unfold Matrix.trace
      simp only [pow_succ, pow_zero, one_mul, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ k, (∑ j, M' i j * M' j k) * M' k i
          = ∑ k, ∑ j, M' i j * M' j k * M' k i := Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
        _ = ∑ j, ∑ k, x' i * x' j * x' k * C' i j * C' j k * C' k i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              have hme : ∀ p q, M' p q = Real.sqrt (x' p) * C' p q * Real.sqrt (x' q) := fun p q => by
                simp [M', Matrix.mul_apply, Matrix.diagonal_apply]
              simp only [hme]
              calc _ = Real.sqrt (x' i) ^ 2 * Real.sqrt (x' j) ^ 2 * Real.sqrt (x' k) ^ 2 *
                      C' i j * C' j k * C' k i := by ring
                _ = _ := by rw [Real.sq_sqrt (hC'_sk.x_nonneg i), Real.sq_sqrt (hC'_sk.x_nonneg j),
                                Real.sq_sqrt (hC'_sk.x_nonneg k)]
    have htr_eq : tracePow C' x' 3 = ((P * M * P) ^ 3).trace := by
      rw [← htr_M'3, ← hM'_eq]
      calc ((Q * M * Q.transpose) ^ 3).trace
          = (Q * M * Q.transpose * (Q * M * Q.transpose) * (Q * M * Q.transpose)).trace := by
              rw [pow_succ, pow_succ, pow_one]
        _ = ((Q * M * (Q.transpose * Q) * M * (Q.transpose * Q) * M) * Q.transpose).trace := by
              congr 1; simp only [Matrix.mul_assoc]
        _ = (Q.transpose * (Q * M * P * M * P * M)).trace := by
              rw [Matrix.trace_mul_comm, hQtQ]
        _ = (P * M * P * M * P * M).trace := by
              have hass : Q.transpose * (Q * M * P * M * P * M) =
                  (Q.transpose * Q) * M * P * M * P * M := by simp only [Matrix.mul_assoc]
              rw [hass, hQtQ]
        _ = ((P * M * P) ^ 3).trace := by
              have hP_id : P * P = P := by
                dsimp [P]; rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, hE_idem]; simp [sub_eq_add_neg]
              have h1 : (P * M * P) ^ 3 = P * M * P * M * P * M * P := by
                rw [pow_succ, pow_succ, pow_one]
                simp only [mul_assoc]
                rw [← mul_assoc P P, hP_id, ← mul_assoc P P, hP_id]
              rw [h1, Matrix.trace_mul_comm (P * M * P * M * P * M) P]
              have hassoc : P * (P * M * P * M * P * M) = (P * P) * M * P * M * P * M := by simp only [mul_assoc]
              rw [hassoc, hP_id]
    rw [htr_eq, htr_PMP, htr_M3, htr_EM3]; ring
  exact ⟨hC'_sk, hC'_half, hC'_eq, hjump⟩

/-- **Universal Upgrade D3 (`Neon #2 Theorem 3.1` — Fractional-Packing `hLeast` Lower Bound):**
    For any probability vectors `y r` with strictly smaller support (`∃ i, y r i = 0`)
    and `α r ≥ 0` with `∑ r, α r * y r z ≤ x z`, under `hLeast` we have
    `∑ r, α r ^ 3 * (max 0 (3 * a_r r - 1)) ^ 2 ≤ 2 * tracePow C x 3`. -/
theorem fractional_packing_hLeast_lower_bound {n k : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hSK : SoftKernel C x) (hHalf : IsHalfDiag C)
    (hLeast : ∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
      SoftKernel C' x' → IsHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a')
    (y : Fin k → Fin n → ℝ) (α a_r : Fin k → ℝ)
    (hy_nn : ∀ r i, 0 ≤ y r i)
    (hy_sum : ∀ r, ∑ i, y r i = 1)
    (hy_zero : ∀ r, ∃ i : Fin n, y r i = 0)
    (hα_nn : ∀ r, 0 ≤ α r)
    (hpack : ∀ z : Fin n, ∑ r : Fin k, α r * y r z ≤ x z)
    (hmin_r : ∀ r i, 0 < y r i → a_r r ≤ rowScore C (y r) i) :
    ∑ r : Fin k, α r ^ 3 * (max 0 (3 * a_r r - 1)) ^ 2 ≤ 2 * tracePow C x 3 := by
  have hper_r : ∀ r : Fin k, (max 0 (3 * a_r r - 1)) ^ 2 ≤ 2 * tracePow C (y r) 3 := fun r => by
    let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < y r i
    have hcard_lt : S.card < n := by
      obtain ⟨i0, hi0⟩ := hy_zero r
      have hnot : i0 ∉ S := by simp [S, hi0]
      have hlt : S.card < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hU => hnot (hU ▸ Finset.mem_univ i0))
      simpa using hlt
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let Cr : Matrix (Fin S.card) (Fin S.card) ℝ := Matrix.of fun u v => C (e u).1 (e v).1
    let yr : Fin S.card → ℝ := fun u => y r (e u).1
    have hsum_S : ∀ (f : Fin n → ℝ), (∀ i, y r i = 0 → f i = 0) →
        ∑ u : Fin S.card, f (e u).1 = ∑ i : Fin n, f i := fun f hf0 => by
      rw [Equiv.sum_comp e (fun p : S => f p.1), Finset.sum_coe_sort]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hni => ?_
      have hz : y r i = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
        exact le_antisymm hni (hy_nn r i)
      exact hf0 i hz
    have hSKr : SoftKernel Cr yr :=
      { x_nonneg := fun u => hy_nn r (e u).1
        x_sum := by rw [hsum_S (y r) fun _ h0 => h0]; exact hy_sum r
        C_nonneg := fun u v => hSK.C_nonneg (e u).1 (e v).1
        pair_le_one := fun u v => hSK.pair_le_one (e u).1 (e v).1 }
    have hHalfr : IsHalfDiag Cr := fun u => hHalf (e u).1
    have hMinr : HasMinScore Cr yr (a_r r) := fun u => by
      dsimp [rowScore, Cr, yr]
      rw [hsum_S (fun i => C (e u).1 i * y r i) fun i hz => by simp [hz]]
      exact hmin_r r (e u).1 (Finset.mem_filter.mp (e u).2).2
    have hT3r : tracePow Cr yr 3 = tracePow C (y r) 3 := by
      rw [tracePow_three_triple, tracePow_three_triple]
      dsimp only [Cr, yr, Matrix.of_apply]
      have hw : ∀ u v, ∑ w : Fin S.card, y r u * y r v * y r (e w).1 *
            C u v * C v (e w).1 * C (e w).1 u =
          ∑ w : Fin n, y r u * y r v * y r w * C u v * C v w * C w u := fun u v =>
        hsum_S (fun w => y r u * y r v * y r w * C u v * C v w * C w u) fun _ hz => by simp [hz]
      simp_rw [hw]
      have hv : ∀ u, ∑ v : Fin S.card, ∑ w : Fin n, y r u * y r (e v).1 * y r w *
            C u (e v).1 * C (e v).1 w * C w u =
          ∑ v : Fin n, ∑ w : Fin n, y r u * y r v * y r w * C u v * C v w * C w u := fun u =>
        hsum_S (fun v => ∑ w : Fin n, y r u * y r v * y r w * C u v * C v w * C w u)
          fun _ hz => Finset.sum_eq_zero fun _ _ => by simp [hz]
      simp_rw [hv]
      exact hsum_S (fun u => ∑ v : Fin n, ∑ w : Fin n, y r u * y r v * y r w * C u v * C v w * C w u)
        fun _ hz => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hz]
    have hSC := hLeast S.card hcard_lt Cr yr (a_r r) hSKr hHalfr hMinr
    unfold SharpCubicHolds at hSC; rwa [hT3r] at hSC
  have htriple_le : ∀ z1 z2 z3 : Fin n,
      ∑ r : Fin k, α r ^ 3 * (y r z1 * y r z2 * y r z3) ≤ x z1 * x z2 * x z3 := fun z1 z2 z3 => by
    have hprod_le : ∑ r : Fin k, (α r * y r z1) * (α r * y r z2) * (α r * y r z3) ≤
        (∑ r : Fin k, α r * y r z1) * (∑ r : Fin k, α r * y r z2) * (∑ r : Fin k, α r * y r z3) := by
      calc ∑ r : Fin k, (α r * y r z1) * (α r * y r z2) * (α r * y r z3)
          ≤ ∑ r1 : Fin k, ∑ r2 : Fin k, ∑ r3 : Fin k,
              (α r1 * y r1 z1) * (α r2 * y r2 z2) * (α r3 * y r3 z3) :=
              Finset.sum_le_sum fun r1 _ => by
                have h1 := Finset.single_le_sum
                  (f := fun r3 => (α r1 * y r1 z1) * (α r1 * y r1 z2) * (α r3 * y r3 z3))
                  (fun r3 _ => mul_nonneg (mul_nonneg (mul_nonneg (hα_nn r1) (hy_nn r1 z1))
                    (mul_nonneg (hα_nn r1) (hy_nn r1 z2))) (mul_nonneg (hα_nn r3) (hy_nn r3 z3)))
                  (Finset.mem_univ r1)
                have h2 := Finset.single_le_sum
                  (f := fun r2 => ∑ r3, (α r1 * y r1 z1) * (α r2 * y r2 z2) * (α r3 * y r3 z3))
                  (fun r2 _ => Finset.sum_nonneg fun r3 _ => mul_nonneg (mul_nonneg (mul_nonneg (hα_nn r1)
                    (hy_nn r1 z1)) (mul_nonneg (hα_nn r2) (hy_nn r2 z2))) (mul_nonneg (hα_nn r3) (hy_nn r3 z3)))
                  (Finset.mem_univ r1)
                exact le_trans h1 h2
        _ = (∑ r, α r * y r z1) * (∑ r, α r * y r z2) * (∑ r, α r * y r z3) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r1 _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r2 _ => ?_
              rw [Finset.sum_mul]
    have h1 := mul_le_mul (mul_le_mul (hpack z1) (hpack z2)
      (Finset.sum_nonneg fun r _ => mul_nonneg (hα_nn r) (hy_nn r z2)) (hSK.x_nonneg z1))
      (hpack z3) (Finset.sum_nonneg fun r _ => mul_nonneg (hα_nn r) (hy_nn r z3))
      (mul_nonneg (hSK.x_nonneg z1) (hSK.x_nonneg z2))
    have heq : ∑ r : Fin k, α r ^ 3 * (y r z1 * y r z2 * y r z3) =
        ∑ r : Fin k, (α r * y r z1) * (α r * y r z2) * (α r * y r z3) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]; exact le_trans hprod_le h1
  calc ∑ r : Fin k, α r ^ 3 * (max 0 (3 * a_r r - 1)) ^ 2
      ≤ ∑ r : Fin k, α r ^ 3 * (2 * tracePow C (y r) 3) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hper_r r) (pow_nonneg (hα_nn r) 3)
    _ = 2 * ∑ z1, ∑ z2, ∑ z3, (∑ r, α r ^ 3 * (y r z1 * y r z2 * y r z3)) *
          (C z1 z2 * C z2 z3 * C z3 z1) := by
          have hl : ∀ r, α r ^ 3 * (2 * tracePow C (y r) 3) =
              2 * ∑ z1, ∑ z2, ∑ z3, α r ^ 3 * (y r z1 * y r z2 * y r z3) *
                (C z1 z2 * C z2 z3 * C z3 z1) := fun r => by
            rw [tracePow_three_triple]
            calc α r ^ 3 * (2 * ∑ z1, ∑ z2, ∑ z3, y r z1 * y r z2 * y r z3 * C z1 z2 * C z2 z3 * C z3 z1)
                = 2 * (α r ^ 3 * ∑ z1, ∑ z2, ∑ z3, y r z1 * y r z2 * y r z3 * C z1 z2 * C z2 z3 * C z3 z1) := by ring
              _ = 2 * ∑ z1, ∑ z2, ∑ z3, α r ^ 3 * (y r z1 * y r z2 * y r z3) * (C z1 z2 * C z2 z3 * C z3 z1) := by
                    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z1 _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z2 _ => ?_
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hl, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z2 _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z3 _ => (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ∑ z1, ∑ z2, ∑ z3, x z1 * x z2 * x z3 * (C z1 z2 * C z2 z3 * C z3 z1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z1 _ => Finset.sum_le_sum fun z2 _ =>
              Finset.sum_le_sum fun z3 _ => mul_le_mul_of_nonneg_right (htriple_le z1 z2 z3)
                (mul_nonneg (mul_nonneg (hSK.C_nonneg z1 z2) (hSK.C_nonneg z2 z3)) (hSK.C_nonneg z3 z1)))
            (by norm_num)
    _ = 2 * tracePow C x 3 := by
          rw [tracePow_three_triple]; congr 1
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- **Open-Goal Bridge B' (Equalized Sharp Cubic Residual Wall — `Lemma 1.1` + `Thms 21, 24, 25`):**
    Strictly sharper than `sharp_cubic_residual_implies_literal_CH3` (which is kept untouched!):
    exposes **`heq : RowEqualized C x a`**, **`hxpos : ∀ i, 0 < x i`**, **`hx_max : ∀ i, x i < 2 * a`**,
    **`hNotQuarter`**, **`hNotPSD`**, **`hPosZ`**, **`hLowVar`**, **`hNotSym`**,
    **`hThm21Neg : thm21Bound C x < 0`**, and **`hThm24Neg : thm24Bound C x < 0`** unconditionally! -/
theorem sharp_cubic_equalized_residual_implies_literal_CH3
    (hres : ∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → IsHalfDiag C → RowEqualized C x a →
      (∀ i : Fin n, 0 < x i) → (∀ i : Fin n, x i < 2 * a) →
      1 / 3 < a → a < (9 - Real.sqrt 33) / 8 →
      (∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
        SoftKernel C' x' → IsHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a') →
      (∃ i : Fin n, 1 / 4 < gapDeg C x i) →
      ¬(Matrix.diagonal (fun i => Real.sqrt (x i)) * gapMat C *
        Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef →
      0 < gapTriple C x →
      3 * gapVar C x < gapTriple C x →
      (¬∀ i j : Fin n, C i j = C j i) →
      thm21Bound C x < 0 →
      thm24Bound C x < 0 →
      SharpCubicHolds C x a) :
    LiteralCH3 := by
  refine sharp_cubic_residual_implies_literal_CH3 ?_
  intro n hn C x a hSK hHalf hMin hlo hhi hLeast _ _ _ _ _
  have hs5 : (5 : ℝ) < Real.sqrt 33 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi_half : a < 1 / 2 := by linarith
  by_contra hFail
  obtain ⟨hxpos, _, hx_max, C', hSK', hHalf', heq', _, _, hFail'⟩ :=
    least_ce_strict_pos_and_row_equalized hn hSK hHalf hMin hlo hhi_half hFail hLeast
  have hMin' : HasMinScore C' x a := fun i => le_of_eq (heq' i).symm
  have hlt_SC' : 2 * tracePow C' x 3 - (3 * a - 1) ^ 2 < 0 := by
    unfold SharpCubicHolds at hFail'
    rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)] at hFail'; linarith
  have hNotQ : ∃ i : Fin n, 1 / 4 < gapDeg C' x i := by
    by_contra hle; push Not at hle
    exact hFail' (frontier_max_gap_quarter hn hSK' heq' hle)
  have hNotP : ¬(Matrix.diagonal (fun i => Real.sqrt (x i)) * gapMat C' *
      Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef := fun hpsd =>
    hFail' (frontier_psd_gap hSK' heq' hlo (le_of_lt hhi_half) hpsd)
  have hZnn : 0 ≤ gapTriple C' x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (hSK'.x_nonneg i) (hSK'.x_nonneg j)) (hSK'.x_nonneg k)) (gapMat_nonneg hSK' i j))
      (gapMat_nonneg hSK' j k)) (gapMat_nonneg hSK' k i)
  have hPosZ : 0 < gapTriple C' x := by
    by_contra hle; push Not at hle
    exact hFail' (sharp_cubic_of_gap_triple_zero hSK' heq' (le_antisymm hle hZnn))
  have hLowVar : 3 * gapVar C' x < gapTriple C' x := by
    by_contra hle; push Not at hle
    exact hFail' (sharp_cubic_of_high_gap_var hSK' heq' hle)
  have hNotSym : ¬∀ i j : Fin n, C' i j = C' j i := fun hsym =>
    hFail' (sharp_cubic_of_symmetric_le_third hSK' heq' hsym (by
      rw [meanGap_eq_of_rowEq hSK'.x_sum heq']; linarith))
  have h21 : thm21Bound C' x < 0 := lt_of_le_of_lt (link_local_triangle_packing_bound hSK' heq') hlt_SC'
  have h24 : thm24Bound C' x < 0 := lt_of_le_of_lt (pure_algebraic_six_cycle_packing_lower_bound hSK' heq') hlt_SC'
  exact hFail' (hres n hn C' x a hSK' hHalf' heq' hxpos hx_max hlo hhi hLeast
    hNotQ hNotP hPosZ hLowVar hNotSym h21 h24)

/-- **Universal Upgrade A4 (`Neon #2 Conjecture U-SC → LiteralCH3`, 3-Line Bridge):**
    Proving `unequalizedPhi C x ≥ 0` on every `SoftKernel C x` with `meanGap C x ≤ 1/3`
    immediately closes unrestricted `LiteralCH3`. -/
theorem unequalized_sharp_cubic_implies_literal_CH3
    (hUSC : ∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
      SoftKernel C x → meanGap C x ≤ 1 / 3 → 0 ≤ unequalizedPhi C x) :
    LiteralCH3 := by
  refine sharp_cubic_equalized_residual_implies_literal_CH3 ?_
  intro n hn C x a hSK _ heq _ _ hlo _ _ _ _ _ _ _ _ _
  have hg : meanGap C x ≤ 1 / 3 := by rw [meanGap_eq_of_rowEq hSK.x_sum heq]; linarith
  have hφ := hUSC n hn C x hSK hg
  have hms : meanScore C x = a := by
    unfold meanScore
    calc ∑ i, x i * rowScore C x i = ∑ i, x i * a := Finset.sum_congr rfl fun i _ => by rw [heq i]
      _ = (∑ i, x i) * a := (Finset.sum_mul _ _ _).symm
      _ = a := by rw [hSK.x_sum, one_mul]
  have hov : outScoreVar C x = 0 := by
    unfold outScoreVar; rw [hms]
    exact Finset.sum_eq_zero fun i _ => by rw [heq i, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  unfold unequalizedPhi at hφ; rw [hms, hov] at hφ
  unfold SharpCubicHolds; rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)]; linarith

/-- **Living Open-Goal Manifest (`DATG_CH3_OpenGoalManifest`):**
    Single machine-verified summary of every exact open goal sufficient to close
    CH(3) and all-`q` CH in `DATG.Capstone`. -/
theorem DATG_CH3_OpenGoalManifest :
    -- Goal 1 (Sharpened Sharp Cubic residual window): least-order half-diag CE in `1/3 < a < (9 - √33)/8`,
    -- with `max_i d_i ≤ 1/4`, PSD weighted-gap, `Z = 0`, `3 σ² ≥ Z`, and symmetric `C = Cᵀ` excluded when equalized!
    ((∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
        SoftKernel C x → IsHalfDiag C → HasMinScore C x a →
        1 / 3 < a → a < (9 - Real.sqrt 33) / 8 →
        (∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
          SoftKernel C' x' → IsHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a') →
        (RowEqualized C x a → ∃ i : Fin n, 1 / 4 < gapDeg C x i) →
        (RowEqualized C x a →
          ¬(Matrix.diagonal (fun i => Real.sqrt (x i)) * gapMat C *
            Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef) →
        (RowEqualized C x a → 0 < gapTriple C x) →
        (RowEqualized C x a → 3 * gapVar C x < gapTriple C x) →
        (RowEqualized C x a → ¬∀ i j : Fin n, C i j = C j i) →
        SharpCubicHolds C x a) → LiteralCH3) ∧
    -- Goal 2 (All-`q` Fredholm–Binomial series):
    (∀ (q : ℕ), 3 ≤ q →
      (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
        SoftKernel C x → HasMinScore C x a → FredholmBinomialHolds q C x a) → LiteralAllQCH q) ∧
    -- Goal 3 (Combinatorial vertex-minimal weighted CH(3) counterexample):
    ((∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ), ¬MinimalWeightedCH3CE n D p) → LiteralCH3) ∧
    -- Goal 4 (Weighted second-out-neighborhood dominance on minimal CE):
    ((∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ), MinimalWeightedCH3CE n D p →
        ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (0 < ∑ i, w i) ∧
          0 ≤ ∑ i : Fin n, w i *
            ((∑ k ∈ D.secondOutNbrs i, p k) + (∑ j ∈ D.inNbrs i, p j) -
              2 * (∑ j ∈ D.outNbrs i, p j))) → LiteralCH3) ∧
    -- Goal 5 (`p`-weighted second-out-neighborhood dominance on minimal CE):
    ((∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ), MinimalWeightedCH3CE n D p →
        ∑ i : Fin n, p i * (∑ j ∈ D.outNbrs i, p j) ≤
        ∑ i : Fin n, p i * (∑ k ∈ D.secondOutNbrs i, p k)) → LiteralCH3) ∧
    -- Goal 6 (All-`q` pure cut-game uniform descent):
    (∀ (q : ℕ), 3 ≤ q → PureCutUniformDescent q → WeightedAllQCH q) :=
  ⟨sharp_cubic_residual_implies_literal_CH3,
   fun _ hq hFB => fredholm_binomial_implies_literal_allQCH hq hFB,
   no_minimal_weighted_CE_implies_literal_CH3,
   weighted_second_nbr_closes_literal_CH3,
   p_weighted_second_nbr_closes_literal_CH3,
   fun _ hq hcut => pure_cut_descent_implies_weighted_allQCH hq hcut⟩

/-! ==========================================================================
    §5.4. Universal Dense-Core SOS, Irregular `a ≥ 3/8` Balanced-Triangle
          Closure, Eclipse-Complement Conservation & Coupled Skew-Symmetry
          (`Neon #1 Round 5` Thms 27–29 & `Neon #2 Round 2` Thms R2-2, R2-4, R2-5)
    ========================================================================== -/

/-! ### Upgrade A: Exact 1-Line Dense-Core SOS Identity & Unified Dual (`Neon #1 Lemma 27A`, `Thm 27`) -/

/-- **Universal Upgrade A1 (`Neon #1 Lemma 27A` — Exact 1-Line Dense-Core SOS Identity):**
    For any subset `S : Finset (Fin n)`, weights `w`, symmetric `G` with `G i i = 0`,
    cap `α`, and `u : Fin n → ℝ`:
    `∑_{i,j∈S} w_i w_j G_{ij} (1 + u_i u_j)` equals
    `2 e(S) - α M_S^2 + α (∑ w_i u_i)^2 + ∑_{i≠j∈S} w_i w_j (α - G_{ij})(1 - u_i u_j) + α ∑_{i∈S} w_i^2 (1 - u_i^2)`,
    and when `w ≥ 0`, `0 ≤ α`, `0 ≤ G_{ij} ≤ α`, `|u_i| ≤ 1`, this is `≥ 2 e(S) - α M_S^2`. -/
theorem dense_core_sos_identity {n : ℕ}
    (S : Finset (Fin n)) (w u : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (α : ℝ)
    (hG_diag : ∀ i ∈ S, G i i = 0) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j * (1 + u i * u j) =
      2 * (∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j) -
        α * (∑ i ∈ S, w i) ^ 2 +
        α * (∑ i ∈ S, w i * u i) ^ 2 +
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * (α - G i j) * (1 - u i * u j) +
        α * ∑ i ∈ S, w i ^ 2 * (1 - u i ^ 2)) ∧
    ((∀ i ∈ S, 0 ≤ w i) → 0 ≤ α →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ G i j ∧ G i j ≤ α) →
      (∀ i ∈ S, |u i| ≤ 1) →
      2 * (∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j) - α * (∑ i ∈ S, w i) ^ 2 ≤
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j * (1 + u i * u j)) := by
  have hdiag_drop : ∀ (f : Fin n → Fin n → ℝ),
      (∀ i ∈ S, f i i = 0) →
      ∑ i ∈ S, ∑ j ∈ S, f i j = ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := fun f hf =>
    Finset.sum_congr rfl fun i hi => by
      rw [← Finset.add_sum_erase S (f i) hi, hf i hi, zero_add]
  have hsq_split : ∀ (f : Fin n → ℝ),
      (∑ i ∈ S, f i) ^ 2 = (∑ i ∈ S, f i ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, f i * f j := fun f => by
    calc (∑ i ∈ S, f i) ^ 2
        = ∑ i ∈ S, ∑ j ∈ S, f i * f j := by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ i ∈ S, (f i * f i + ∑ j ∈ S.erase i, f i * f j) :=
            Finset.sum_congr rfl fun i hi => (Finset.add_sum_erase S (fun j => f i * f j) hi).symm
      _ = (∑ i ∈ S, f i ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, f i * f j := by
            rw [Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  have hid : ∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j * (1 + u i * u j) =
      2 * (∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j) -
        α * (∑ i ∈ S, w i) ^ 2 +
        α * (∑ i ∈ S, w i * u i) ^ 2 +
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * (α - G i j) * (1 - u i * u j) +
        α * ∑ i ∈ S, w i ^ 2 * (1 - u i ^ 2) := by
    have hL : ∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j * (1 + u i * u j) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * G i j * (1 + u i * u j) :=
      hdiag_drop _ fun i hi => by rw [hG_diag i hi]; ring
    have hE : ∑ i ∈ S, ∑ j ∈ S, w i * w j * G i j =
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * G i j :=
      hdiag_drop _ fun i hi => by rw [hG_diag i hi]; ring
    have hM := hsq_split w
    have hU := hsq_split (fun i => w i * u i)
    have hRem : ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * (α - G i j) * (1 - u i * u j) =
        α * (∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j) -
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * G i j -
        α * (∑ i ∈ S, ∑ j ∈ S.erase i, (w i * u i) * (w j * u j)) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * G i j * (u i * u j) := by
      have hpt : ∀ i j : Fin n, w i * w j * (α - G i j) * (1 - u i * u j) =
          α * (w i * w j) - w i * w j * G i j - α * ((w i * u i) * (w j * u j)) +
          w i * w j * G i j * (u i * u j) := fun _ _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hD : α * ∑ i ∈ S, w i ^ 2 * (1 - u i ^ 2) =
        α * (∑ i ∈ S, w i ^ 2) - α * (∑ i ∈ S, (w i * u i) ^ 2) := by
      have hpt : ∀ i : Fin n, w i ^ 2 * (1 - u i ^ 2) = w i ^ 2 - (w i * u i) ^ 2 := fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, mul_sub]
    have hL' : ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * G i j * (1 + u i * u j) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * G i j +
        ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * G i j * (u i * u j) := by
      have hpt : ∀ i j : Fin n, w i * w j * G i j * (1 + u i * u j) =
          w i * w j * G i j + w i * w j * G i j * (u i * u j) := fun _ _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib]
    rw [hL, hL', hE, hM, hU, hRem, hD]; ring
  refine ⟨hid, fun hw hα hG hu => ?_⟩
  have ht1 : 0 ≤ α * (∑ i ∈ S, w i * u i) ^ 2 := mul_nonneg hα (sq_nonneg _)
  have ht2 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * (α - G i j) * (1 - u i * u j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => by
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      have ⟨_, hle⟩ := hG i hi j hjS hne
      have ⟨h1l, h1r⟩ := abs_le.mp (hu i hi)
      have ⟨h2l, h2r⟩ := abs_le.mp (hu j hjS)
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw i hi) (hw j hjS)) (sub_nonneg.mpr hle))
        (by nlinarith)
  have ht3 : 0 ≤ α * ∑ i ∈ S, w i ^ 2 * (1 - u i ^ 2) :=
    mul_nonneg hα (Finset.sum_nonneg fun i hi => by
      have ⟨h1l, h1r⟩ := abs_le.mp (hu i hi)
      exact mul_nonneg (sq_nonneg _) (by nlinarith))
  linarith [hid, ht1, ht2, ht3]

/-- Generalized residual corner degree `d_res(a; b, r; R)` for ANY symmetric nonnegative `R`. -/
noncomputable def dResOf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (R : Fin n → Fin n → Fin n → ℝ) (a b r : Fin n) : ℝ :=
  ∑ c ∈ Finset.univ.erase b, x c * activeMat C a c * activeMat C b c * R a c r

/-- Generalized asymmetric wedge-capacity multiplier `ρ_a(b, r; R)`. -/
noncomputable def rhoResOf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (R : Fin n → Fin n → Fin n → ℝ) (a b r : Fin n) : ℝ :=
  if dResOf C x R a b r = 0 then 0 else 2 / (dResOf C x R a b r + dResOf C x R a r b)

/-- Generalized active-triangle corner capacity `K(a; b, c; R)`. -/
noncomputable def cornerCapOf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (R : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) : ℝ :=
  ∑ r : Fin n, x r * activeMat C a b * activeMat C b c * activeMat C c a *
    activeMat C a r * R a b r * R a c r * min (rhoResOf C x R a b r) (rhoResOf C x R a c r)

/-- Generalized active-triangle frustrated-6-cycle packing term on ANY symmetric residual `R`. -/
noncomputable def sixCycleCapOf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (R : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  (3 / 2) * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b => a < b),
    ∑ c ∈ Finset.univ.filter (fun c => b < c),
      x a * x b * x c *
        min (cornerCapOf C x R a b c) (min (cornerCapOf C x R b c a) (cornerCapOf C x R c a b))

/-- Exact residual-energy lower bound by frustrated active-triangle 6-cycles for ANY
    symmetric nonnegative residual `R` (reused by `dense_core_sos_unified_bound`). -/
private lemma six_cycle_energy_lower_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (R : Fin n → Fin n → Fin n → ℝ)
    (hR_nn : ∀ z u v, 0 ≤ R z u v) (hR_sym : ∀ z u v, R z v u = R z u v) :
    sixCycleCapOf C x R ≤
      (3 / 4) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * R z u v *
          (1 + normSkew C z u * normSkew C z v) := by
  let H (v b c r : Fin n) : ℝ :=
    activeMat C v b * activeMat C b c * activeMat C c v *
    activeMat C v r * R v b r * R v c r *
    min (rhoResOf C x R v b r) (rhoResOf C x R v c r)
  let mTri (v1 v2 v3 : Fin n) : ℝ :=
    min (cornerCapOf C x R v1 v2 v3)
      (min (cornerCapOf C x R v2 v3 v1) (cornerCapOf C x R v3 v1 v2))
  have hd_nn : ∀ v b r, 0 ≤ dResOf C x R v b r := fun v b r =>
    Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg c)
      (activeMat_nonneg h v c)) (activeMat_nonneg h b c)) (hR_nn v c r)
  have hρ_nn : ∀ v b r, 0 ≤ rhoResOf C x R v b r := fun v b r => by
    unfold rhoResOf; split_ifs; exact le_rfl
    exact div_nonneg (by norm_num) (add_nonneg (hd_nn v b r) (hd_nn v r b))
  have hH_nn : ∀ v b c r, 0 ≤ H v b c r := fun v b c r =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (activeMat_nonneg h v b) (activeMat_nonneg h b c)) (activeMat_nonneg h c v))
      (activeMat_nonneg h v r)) (hR_nn v b r)) (hR_nn v c r))
      (le_min (hρ_nn v b r) (hρ_nn v c r))
  have hH_sym : ∀ v b c r, H v c b r = H v b c r := fun v b c r => by
    dsimp [H]
    rw [activeMat_symm C c b, activeMat_symm C v c, activeMat_symm C b v,
        min_comm (rhoResOf C x R v c r) (rhoResOf C x R v b r)]; ring
  have hK_nn : ∀ v b c, 0 ≤ cornerCapOf C x R v b c := fun v b c =>
    Finset.sum_nonneg fun r _ => by
      have := mul_nonneg (h.x_nonneg r) (hH_nn v b c r)
      dsimp only [H] at this
      exact le_of_le_of_eq this (by ring)
  have hK_sym : ∀ v b c, cornerCapOf C x R v c b = cornerCapOf C x R v b c := fun v b c =>
    Finset.sum_congr rfl fun r _ => by
      have hh := hH_sym v b c r; dsimp only [H] at hh
      calc x r * activeMat C v c * activeMat C c b * activeMat C b v * activeMat C v r *
              R v c r * R v b r * min (rhoResOf C x R v c r) (rhoResOf C x R v b r)
          = x r * (activeMat C v c * activeMat C c b * activeMat C b v * activeMat C v r *
              R v c r * R v b r * min (rhoResOf C x R v c r) (rhoResOf C x R v b r)) := by ring
        _ = x r * (activeMat C v b * activeMat C b c * activeMat C c v * activeMat C v r *
              R v b r * R v c r * min (rhoResOf C x R v b r) (rhoResOf C x R v c r)) := by rw [hh]
        _ = _ := by ring
  have hm_nn : ∀ v1 v2 v3, 0 ≤ mTri v1 v2 v3 := fun v1 v2 v3 =>
    le_min (hK_nn v1 v2 v3) (le_min (hK_nn v2 v3 v1) (hK_nn v3 v1 v2))
  let Ew (v b r : Fin n) : ℝ := 1 + normSkew C v b * normSkew C v r
  have hEw_nn : ∀ v b r, 0 ≤ Ew v b r := fun v b r => by
    have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h v b)
    have ⟨_, _⟩ := abs_le.mp (normSkew_abs_le_one h v r)
    dsimp [Ew]; nlinarith
  have hEw_sym : ∀ v b r, Ew v r b = Ew v b r := fun v b r => by dsimp [Ew]; ring
  have htri_pack : ∀ v1 v2 v3 : Fin n,
      2 * (x v1 * x v2 * x v3 * mTri v1 v2 v3) ≤
        (∑ r, x v1 * x v2 * x v3 * x r * H v1 v2 v3 r * (Ew v1 v2 r + Ew v1 v3 r)) +
        (∑ r, x v2 * x v3 * x v1 * x r * H v2 v3 v1 r * (Ew v2 v3 r + Ew v2 v1 r)) +
        (∑ r, x v3 * x v1 * x v2 * x r * H v3 v1 v2 r * (Ew v3 v1 r + Ew v3 v2 r)) := by
    intro v1 v2 v3
    by_cases hm0 : mTri v1 v2 v3 = 0
    · rw [hm0, mul_zero, mul_zero]
      have hterm : ∀ a b c : Fin n, 0 ≤ ∑ r, x a * x b * x c * x r * H a b c r * (Ew a b r + Ew a c r) :=
        fun a b c => Finset.sum_nonneg fun r _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (h.x_nonneg a) (h.x_nonneg b)) (h.x_nonneg c)) (h.x_nonneg r))
            (hH_nn a b c r)) (add_nonneg (hEw_nn a b r) (hEw_nn a c r))
      linarith [hterm v1 v2 v3, hterm v2 v3 v1, hterm v3 v1 v2]
    · have hm_pos : 0 < mTri v1 v2 v3 := lt_of_le_of_ne (hm_nn v1 v2 v3) (Ne.symm hm0)
      have hK1 : 0 < cornerCapOf C x R v1 v2 v3 := lt_of_lt_of_le hm_pos (min_le_left _ _)
      have hK2 : 0 < cornerCapOf C x R v2 v3 v1 := lt_of_lt_of_le hm_pos (le_trans (min_le_right _ _) (min_le_left _ _))
      have hK3 : 0 < cornerCapOf C x R v3 v1 v2 := lt_of_lt_of_le hm_pos (le_trans (min_le_right _ _) (min_le_right _ _))
      let p1 (r : Fin n) : ℝ := x r * H v1 v2 v3 r / cornerCapOf C x R v1 v2 v3
      let p2 (r : Fin n) : ℝ := x r * H v2 v3 v1 r / cornerCapOf C x R v2 v3 v1
      let p3 (r : Fin n) : ℝ := x r * H v3 v1 v2 r / cornerCapOf C x R v3 v1 v2
      have hp1_s : ∑ r, p1 r = 1 := by
        dsimp [p1]; rw [← Finset.sum_div]; refine (div_eq_one_iff_eq (ne_of_gt hK1)).mpr ?_
        unfold cornerCapOf; exact Finset.sum_congr rfl fun _ _ => by dsimp [H]; ring
      have hp2_s : ∑ r, p2 r = 1 := by
        dsimp [p2]; rw [← Finset.sum_div]; refine (div_eq_one_iff_eq (ne_of_gt hK2)).mpr ?_
        unfold cornerCapOf; exact Finset.sum_congr rfl fun _ _ => by dsimp [H]; ring
      have hp3_s : ∑ r, p3 r = 1 := by
        dsimp [p3]; rw [← Finset.sum_div]; refine (div_eq_one_iff_eq (ne_of_gt hK3)).mpr ?_
        unfold cornerCapOf; exact Finset.sum_congr rfl fun _ _ => by dsimp [H]; ring
      have hp_nn : ∀ (a b c r : Fin n), 0 < cornerCapOf C x R a b c → 0 ≤ x r * H a b c r / cornerCapOf C x R a b c :=
        fun a b c r hK => div_nonneg (mul_nonneg (h.x_nonneg r) (hH_nn a b c r)) (le_of_lt hK)
      have hprob_lb : (2 : ℝ) ≤
          (∑ r, p1 r * (Ew v1 v2 r + Ew v1 v3 r)) +
          (∑ r, p2 r * (Ew v2 v3 r + Ew v2 v1 r)) +
          (∑ r, p3 r * (Ew v3 v1 r + Ew v3 v2 r)) := by
        have hstep := Finset.sum_le_sum fun r1 (_ : r1 ∈ Finset.univ) =>
          Finset.sum_le_sum fun r2 (_ : r2 ∈ Finset.univ) =>
          Finset.sum_le_sum fun r3 (_ : r3 ∈ Finset.univ) =>
            mul_le_mul_of_nonneg_left
              (active_odd_cycle_frustration (k := 1)
                (fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3)
                (fun i => match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3)
                (normSkew C) (normSkew_skew C) (normSkew_abs_le_one h))
              (mul_nonneg (mul_nonneg (hp_nn v1 v2 v3 r1 hK1) (hp_nn v2 v3 v1 r2 hK2)) (hp_nn v3 v1 v2 r3 hK3))
        have hL : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (2 : ℝ) = 2 := by
          have : ∀ r1 r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (2 : ℝ) = p1 r1 * p2 r2 * 2 := fun r1 r2 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hp3_s, mul_one]
          simp_rw [this]
          have : ∀ r1, ∑ r2, p1 r1 * p2 r2 * (2 : ℝ) = p1 r1 * 2 := fun r1 => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hp2_s, mul_one]
          simp_rw [this]; rw [← Finset.sum_mul, hp1_s, one_mul]
        have hR1 : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) =
            ∑ r1, p1 r1 * (Ew v1 v2 r1 + Ew v1 v3 r1) := by
          have : ∀ r1 r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) =
              p1 r1 * p2 r2 * (Ew v1 v2 r1 + Ew v1 v3 r1) := fun r1 r2 => by
            calc _ = (p1 r1 * p2 r2 * (Ew v1 v2 r1 + Ew v1 v3 r1)) * ∑ r3, p3 r3 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [hp3_s, mul_one]
          simp_rw [this]; refine Finset.sum_congr rfl fun r1 _ => ?_
          calc _ = (p1 r1 * (Ew v1 v2 r1 + Ew v1 v3 r1)) * ∑ r2, p2 r2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [hp2_s, mul_one]
        have hR2 : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) =
            ∑ r2, p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2) := by
          have : ∀ r1 r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) =
              p1 r1 * p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2) := fun r1 r2 => by
            calc _ = (p1 r1 * p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2)) * ∑ r3, p3 r3 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [hp3_s, mul_one]
          simp_rw [this]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r2 _ => ?_
          calc _ = (p2 r2 * (Ew v2 v3 r2 + Ew v2 v1 r2)) * ∑ r1, p1 r1 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [hp1_s, mul_one]
        have hR3 : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) =
            ∑ r3, p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) := by
          have : ∀ r1 r2 r3, p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) =
              p1 r1 * (p2 r2 * (p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3))) := fun _ _ _ => by ring
          simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, hp2_s, one_mul, hp1_s, one_mul]
        have hR_split : ∀ r1 r2 r3 : Fin n,
            p1 r1 * p2 r2 * p3 r3 *
              ∑ i : Fin 3, ((1 + normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) (i + 1)) *
                normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3) i)) +
               (1 + normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) (i - 1)) *
                normSkew C ((fun i => match i with | ⟨0, _⟩ => v1 | ⟨1, _⟩ => v2 | ⟨2, _⟩ => v3) i)
                ((fun i => match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3) i))) =
            p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) +
            p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) +
            p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3) := fun r1 r2 r3 => by
          rw [Fin.sum_univ_three]; dsimp [Ew]; ring
        have hstep' : ∑ r1, ∑ r2, ∑ r3, p1 r1 * p2 r2 * p3 r3 * (2 : ℝ) ≤
            ∑ r1, ∑ r2, ∑ r3,
              (p1 r1 * p2 r2 * p3 r3 * (Ew v1 v2 r1 + Ew v1 v3 r1) +
               p1 r1 * p2 r2 * p3 r3 * (Ew v2 v3 r2 + Ew v2 v1 r2) +
               p1 r1 * p2 r2 * p3 r3 * (Ew v3 v1 r3 + Ew v3 v2 r3)) :=
          le_trans hstep (le_of_eq (Finset.sum_congr rfl fun r1 _ =>
            Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r3 _ => hR_split r1 r2 r3))
        simp only [Finset.sum_add_distrib] at hstep'
        linarith [hstep', hL, hR1, hR2, hR3]
      have hscale : ∀ (a b c : Fin n), 0 < cornerCapOf C x R a b c → mTri v1 v2 v3 ≤ cornerCapOf C x R a b c →
          mTri v1 v2 v3 * ∑ r, (x r * H a b c r / cornerCapOf C x R a b c) * (Ew a b r + Ew a c r) ≤
          ∑ r, x r * H a b c r * (Ew a b r + Ew a c r) := fun a b c hK hm_le => by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        have hnn : 0 ≤ x r * H a b c r * (Ew a b r + Ew a c r) :=
          mul_nonneg (mul_nonneg (h.x_nonneg r) (hH_nn a b c r)) (add_nonneg (hEw_nn a b r) (hEw_nn a c r))
        calc mTri v1 v2 v3 * (x r * H a b c r / cornerCapOf C x R a b c * (Ew a b r + Ew a c r))
            = (mTri v1 v2 v3 / cornerCapOf C x R a b c) * (x r * H a b c r * (Ew a b r + Ew a c r)) := by ring
          _ ≤ 1 * (x r * H a b c r * (Ew a b r + Ew a c r)) :=
                mul_le_mul_of_nonneg_right ((div_le_one hK).mpr hm_le) hnn
          _ = _ := one_mul _
      have hm1 := hscale v1 v2 v3 hK1 (min_le_left _ _)
      have hm2 := hscale v2 v3 v1 hK2 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hm3 := hscale v3 v1 v2 hK3 (le_trans (min_le_right _ _) (min_le_right _ _))
      have hmul_prob := mul_le_mul_of_nonneg_left hprob_lb (le_of_lt hm_pos)
      have hcomb : 2 * mTri v1 v2 v3 ≤
          (∑ r, x r * H v1 v2 v3 r * (Ew v1 v2 r + Ew v1 v3 r)) +
          (∑ r, x r * H v2 v3 v1 r * (Ew v2 v3 r + Ew v2 v1 r)) +
          (∑ r, x r * H v3 v1 v2 r * (Ew v3 v1 r + Ew v3 v2 r)) := by
        linarith [hmul_prob, hm1, hm2, hm3]
      have hx_mul := mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg (mul_nonneg (h.x_nonneg v1) (h.x_nonneg v2)) (h.x_nonneg v3))
      have hr : ∀ a b c : Fin n, x a * x b * x c * ∑ r, x r * H a b c r * (Ew a b r + Ew a c r) =
          ∑ r, x a * x b * x c * x r * H a b c r * (Ew a b r + Ew a c r) := fun a b c => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith [hx_mul, hr v1 v2 v3, hr v2 v3 v1, hr v3 v1 v2]
  let Fterm (v b c : Fin n) : ℝ := ∑ r, x v * x b * x c * x r * H v b c r * Ew v b r
  have hF_nn : ∀ v b c, 0 ≤ Fterm v b c := fun v b c =>
    Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (h.x_nonneg v) (h.x_nonneg b)) (h.x_nonneg c)) (h.x_nonneg r)) (hH_nn v b c r)) (hEw_nn v b r)
  have hordered_le : 2 * ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
        ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c), x v1 * x v2 * x v3 * mTri v1 v2 v3 ≤
      ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
    have htri_sum := Finset.sum_le_sum fun v1 (_ : v1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun v2 (_ : v2 ∈ Finset.univ.filter fun b => v1 < b) =>
      Finset.sum_le_sum fun v3 (_ : v3 ∈ Finset.univ.filter fun c => v2 < c) => htri_pack v1 v2 v3
    have hF_eq : ∀ a b c : Fin n,
        ∑ r, x a * x b * x c * x r * H a b c r * (Ew a b r + Ew a c r) = Fterm a b c + Fterm a c b :=
      fun a b c => by
        dsimp [Fterm]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by rw [hH_sym a b c r]; ring
    have hLHS : 2 * ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
          ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c), x v1 * x v2 * x v3 * mTri v1 v2 v3 =
        ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
          ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c), 2 * (x v1 * x v2 * x v3 * mTri v1 v2 v3) := by
      simp_rw [Finset.mul_sum]
    have hRHS_eq : ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
          ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c),
            ((Fterm v1 v2 v3 + Fterm v1 v3 v2) + (Fterm v2 v3 v1 + Fterm v2 v1 v3) +
             (Fterm v3 v1 v2 + Fterm v3 v2 v1)) ≤
        ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
      let S3 : Finset (Fin n × Fin n × Fin n) :=
        Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1
      let T := Finset.univ.filter fun t : Fin n × Fin n × Fin n => t.1 < t.2.1 ∧ t.2.1 < t.2.2
      have hsub_le : ∑ t ∈ T,
            ((Fterm t.1 t.2.1 t.2.2 + Fterm t.1 t.2.2 t.2.1) +
             (Fterm t.2.1 t.2.2 t.1 + Fterm t.2.1 t.1 t.2.2) +
             (Fterm t.2.2 t.1 t.2.1 + Fterm t.2.2 t.2.1 t.1)) ≤
          ∑ t ∈ S3, Fterm t.1 t.2.1 t.2.2 := by
        let f1 (t : Fin n × Fin n × Fin n) := (t.1, t.2.1, t.2.2)
        let f2 (t : Fin n × Fin n × Fin n) := (t.1, t.2.2, t.2.1)
        let f3 (t : Fin n × Fin n × Fin n) := (t.2.1, t.2.2, t.1)
        let f4 (t : Fin n × Fin n × Fin n) := (t.2.1, t.1, t.2.2)
        let f5 (t : Fin n × Fin n × Fin n) := (t.2.2, t.1, t.2.1)
        let f6 (t : Fin n × Fin n × Fin n) := (t.2.2, t.2.1, t.1)
        have hS_eq : S3 = T.image f1 ∪ T.image f2 ∪ T.image f3 ∪ T.image f4 ∪ T.image f5 ∪ T.image f6 := by
          ext ⟨a, b, c⟩
          simp only [Finset.mem_union, Finset.mem_image, T, S3, Finset.mem_filter,
            Finset.mem_univ, true_and, f1, f2, f3, f4, f5, f6, Prod.mk.injEq]
          constructor
          · rintro ⟨hab, hbc, hca⟩
            rcases lt_or_gt_of_ne hab with h1 | h1 <;>
            rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
            rcases lt_or_gt_of_ne hca with h3 | h3
            · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(a, b, c), ⟨h1, h2⟩, rfl, rfl, rfl⟩))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(c, a, b), ⟨h3, h1⟩, rfl, rfl, rfl⟩)))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, c, b), ⟨h3, h2⟩, rfl, rfl, rfl⟩))))
            · exact Or.inl (Or.inr ⟨(b, c, a), ⟨h2, h3⟩, rfl, rfl, rfl⟩)
            · exact Or.inl (Or.inl (Or.inr ⟨(b, a, c), ⟨h1, h3⟩, rfl, rfl, rfl⟩))
            · exact Or.inr ⟨(c, b, a), ⟨h2, h1⟩, rfl, rfl, rfl⟩
            · exact absurd (lt_trans h2 h1) (not_lt_of_gt h3)
          · rintro (((((⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩ | ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) |
              ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) | ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) |
              ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) | ⟨⟨x,y,z⟩, ⟨h1,h2⟩, rfl, rfl, rfl⟩) <;>
            exact ⟨by omega, by omega, by omega⟩
        have hd : ∀ (p q : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n),
            (∀ t ∈ T, ∀ s ∈ T, p t ≠ q s) → Disjoint (T.image p) (T.image q) :=
          fun p q hne => Finset.disjoint_left.mpr fun _ h1 h2 => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h2
            exact hne t ht s hs he.symm
        have hsum_img : ∀ (g : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n),
            Function.Injective g → ∑ t ∈ T.image g, Fterm t.1 t.2.1 t.2.2 =
              ∑ t ∈ T, Fterm (g t).1 (g t).2.1 (g t).2.2 := fun g hg =>
          Finset.sum_image fun _ _ _ _ he => hg he
        have hi1 : Function.Injective f1 := fun _ _ h => by simpa [f1] using h
        have hi2 : Function.Injective f2 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f2, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        have hi3 : Function.Injective f3 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f3, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        have hi4 : Function.Injective f4 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f4, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        have hi5 : Function.Injective f5 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f5, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        have hi6 : Function.Injective f6 := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simp only [f6, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        have hd12 : Disjoint (T.image f1) (T.image f2) := hd f1 f2 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f2, Prod.mk.injEq] at h1 h2 he; omega
        have hd123 : Disjoint (T.image f1 ∪ T.image f2) (T.image f3) :=
          Finset.disjoint_union_left.mpr ⟨hd f1 f3 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f3, Prod.mk.injEq] at h1 h2 he; omega,
            hd f2 f3 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f3, Prod.mk.injEq] at h1 h2 he; omega⟩
        have hd1234 : Disjoint (T.image f1 ∪ T.image f2 ∪ T.image f3) (T.image f4) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨
            hd f1 f4 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f4, Prod.mk.injEq] at h1 h2 he; omega,
            hd f2 f4 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f4, Prod.mk.injEq] at h1 h2 he; omega⟩,
            hd f3 f4 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f3, f4, Prod.mk.injEq] at h1 h2 he; omega⟩
        have hd12345 : Disjoint (T.image f1 ∪ T.image f2 ∪ T.image f3 ∪ T.image f4) (T.image f5) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨
            hd f1 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f5, Prod.mk.injEq] at h1 h2 he; omega,
            hd f2 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f5, Prod.mk.injEq] at h1 h2 he; omega⟩,
            hd f3 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f3, f5, Prod.mk.injEq] at h1 h2 he; omega⟩,
            hd f4 f5 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f4, f5, Prod.mk.injEq] at h1 h2 he; omega⟩
        have hd123456 : Disjoint (T.image f1 ∪ T.image f2 ∪ T.image f3 ∪ T.image f4 ∪ T.image f5) (T.image f6) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨
            hd f1 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f1, f6, Prod.mk.injEq] at h1 h2 he; omega,
            hd f2 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f2, f6, Prod.mk.injEq] at h1 h2 he; omega⟩,
            hd f3 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f3, f6, Prod.mk.injEq] at h1 h2 he; omega⟩,
            hd f4 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f4, f6, Prod.mk.injEq] at h1 h2 he; omega⟩,
            hd f5 f6 fun ⟨a,b,c⟩ h1 ⟨d,e,f⟩ h2 he => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f5, f6, Prod.mk.injEq] at h1 h2 he; omega⟩
        have hsum_eq : ∑ t ∈ S3, Fterm t.1 t.2.1 t.2.2 =
            ∑ t ∈ T, (Fterm t.1 t.2.1 t.2.2 + Fterm t.1 t.2.2 t.2.1 +
              Fterm t.2.1 t.2.2 t.1 + Fterm t.2.1 t.1 t.2.2 +
              Fterm t.2.2 t.1 t.2.1 + Fterm t.2.2 t.2.1 t.1) := by
          rw [hS_eq, Finset.sum_union hd123456, Finset.sum_union hd12345, Finset.sum_union hd1234,
              Finset.sum_union hd123, Finset.sum_union hd12,
              hsum_img f1 hi1, hsum_img f2 hi2, hsum_img f3 hi3,
              hsum_img f4 hi4, hsum_img f5 hi5, hsum_img f6 hi6]
          simp only [Finset.sum_add_distrib, f1, f2, f3, f4, f5, f6]
        exact le_of_eq ((Finset.sum_congr rfl fun _ _ => by ring).trans hsum_eq.symm)
      have hS3_le : ∑ t ∈ S3, Fterm t.1 t.2.1 t.2.2 ≤
          ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
        let S_big : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun t => t.2.2 ≠ t.2.1
        have hsub : S3 ⊆ S_big := fun t ht => by
          simp only [S3, S_big, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2.1.symm
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hF_nn t.1 t.2.1 t.2.2
        have hbig_eq : ∑ t ∈ S_big, Fterm t.1 t.2.1 t.2.2 =
            ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c := by
          rw [show S_big = Finset.univ.biUnion fun v => Finset.univ.biUnion fun b =>
              (Finset.univ.erase b).image fun c => (v, b, c) by
            ext ⟨v, b, c⟩; simp [S_big, ne_comm]]
          rw [Finset.sum_biUnion (fun v1 _ v2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
            obtain ⟨b1, c1, _, he1⟩ := h1; obtain ⟨b2, c2, _, he2⟩ := h2
            exact hne (congrArg Prod.fst (he1.2.trans he2.2.symm)))]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
            simp only [Finset.mem_image, Finset.mem_erase] at h1 h2
            obtain ⟨c1, _, rfl⟩ := h1; obtain ⟨c2, _, he⟩ := h2
            exact hne (congrArg (fun p : Fin n × Fin n × Fin n => p.2.1) he).symm)]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_image (fun c1 _ c2 _ he => by simpa using he)]
        exact le_trans hle (le_of_eq hbig_eq)
      have hT_nest : ∑ v1 : Fin n, ∑ v2 ∈ Finset.univ.filter (fun b => v1 < b),
            ∑ v3 ∈ Finset.univ.filter (fun c => v2 < c),
              ((Fterm v1 v2 v3 + Fterm v1 v3 v2) + (Fterm v2 v3 v1 + Fterm v2 v1 v3) +
               (Fterm v3 v1 v2 + Fterm v3 v2 v1)) =
          ∑ t ∈ T, ((Fterm t.1 t.2.1 t.2.2 + Fterm t.1 t.2.2 t.2.1) +
            (Fterm t.2.1 t.2.2 t.1 + Fterm t.2.1 t.1 t.2.2) +
            (Fterm t.2.2 t.1 t.2.1 + Fterm t.2.2 t.2.1 t.1)) := by
        rw [show T = Finset.univ.biUnion fun v1 => (Finset.univ.filter fun b => v1 < b).biUnion fun v2 =>
              (Finset.univ.filter fun c => v2 < c).image fun v3 => (v1, v2, v3) by
          ext ⟨a, b, c⟩; simp [T]]
        rw [Finset.sum_biUnion (fun a1 _ a2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h1 h2
          obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, he⟩ := h2
          exact hne (congrArg Prod.fst he).symm)]
        refine Finset.sum_congr rfl fun v1 _ => ?_
        rw [Finset.sum_biUnion (fun b1 _ b2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 => by
          simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, he⟩ := h2
          exact hne (congrArg (fun p : Fin n × Fin n × Fin n => p.2.1) he).symm)]
        refine Finset.sum_congr rfl fun v2 _ => ?_
        rw [Finset.sum_image (fun c1 _ c2 _ he => by simpa using he)]
      linarith [hT_nest, hsub_le, hS3_le]
    simp_rw [hF_eq] at htri_sum
    linarith [hLHS, htri_sum, hRHS_eq]
  have hbudget : ∑ v : Fin n, ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c ≤
      ∑ v : Fin n, x v * ∑ b : Fin n, ∑ r : Fin n,
        linkWeight C x v b * linkWeight C x v r * R v b r * Ew v b r := by
    refine Finset.sum_le_sum fun v _ => ?_
    let θ (b r : Fin n) : ℝ := rhoResOf C x R v b r * dResOf C x R v b r
    have hθ_sum : ∀ b r : Fin n, θ b r + θ r b ≤ 2 := fun b r => by
      dsimp [θ, rhoResOf]
      by_cases h1 : dResOf C x R v b r = 0 <;> by_cases h2 : dResOf C x R v r b = 0
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, zero_mul, zero_add]
        have hpos : 0 < dResOf C x R v r b := lt_of_le_of_ne (hd_nn v r b) (Ne.symm h2)
        field_simp [ne_of_gt hpos]; linarith
      · simp only [h1, h2, ↓reduceIte, zero_mul, add_zero]
        have hpos : 0 < dResOf C x R v b r := lt_of_le_of_ne (hd_nn v b r) (Ne.symm h1)
        field_simp [ne_of_gt hpos]; linarith
      · simp only [h1, h2, ↓reduceIte]
        have hpos : 0 < dResOf C x R v b r + dResOf C x R v r b :=
          add_pos (lt_of_le_of_ne (hd_nn v b r) (Ne.symm h1)) (lt_of_le_of_ne (hd_nn v r b) (Ne.symm h2))
        rw [add_comm (dResOf C x R v r b) (dResOf C x R v b r)]
        field_simp [ne_of_gt hpos]; linarith
    have hstep_b : ∑ b : Fin n, ∑ c ∈ Finset.univ.erase b, Fterm v b c ≤
        x v * ∑ b : Fin n, ∑ r : Fin n,
          θ b r * (linkWeight C x v b * linkWeight C x v r * R v b r * Ew v b r) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      have hle1 : ∑ c ∈ Finset.univ.erase b, x c * H v b c r ≤
          θ b r * (activeMat C v b * activeMat C v r * R v b r) := by
        calc ∑ c ∈ Finset.univ.erase b, x c * H v b c r
            ≤ ∑ c ∈ Finset.univ.erase b,
                (rhoResOf C x R v b r * (activeMat C v b * activeMat C v r * R v b r)) *
                (x c * activeMat C v c * activeMat C b c * R v c r) :=
                Finset.sum_le_sum fun c _ => by
                  dsimp [H]
                  have hm : min (rhoResOf C x R v b r) (rhoResOf C x R v c r) ≤ rhoResOf C x R v b r :=
                    min_le_left _ _
                  have hpre : 0 ≤ x c * activeMat C v b * activeMat C b c * activeMat C c v *
                      activeMat C v r * R v b r * R v c r :=
                    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                      (h.x_nonneg c) (activeMat_nonneg h v b)) (activeMat_nonneg h b c))
                      (activeMat_nonneg h c v)) (activeMat_nonneg h v r)) (hR_nn v b r)) (hR_nn v c r)
                  rw [activeMat_symm C c v] at hpre ⊢
                  calc x c * (activeMat C v b * activeMat C b c * activeMat C v c *
                          activeMat C v r * R v b r * R v c r *
                          min (rhoResOf C x R v b r) (rhoResOf C x R v c r))
                      ≤ x c * (activeMat C v b * activeMat C b c * activeMat C v c *
                          activeMat C v r * R v b r * R v c r * rhoResOf C x R v b r) := by
                          have := mul_le_mul_of_nonneg_left hm hpre; linarith
                    _ = _ := by ring
          _ = (rhoResOf C x R v b r * (activeMat C v b * activeMat C v r * R v b r)) *
                dResOf C x R v b r := (Finset.mul_sum _ _ _).symm
          _ = _ := by dsimp [θ]; ring
      have hmul := mul_le_mul_of_nonneg_left hle1
        (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg v) (h.x_nonneg b)) (h.x_nonneg r)) (hEw_nn v b r))
      have hL : x v * x b * x r * Ew v b r * ∑ c ∈ Finset.univ.erase b, x c * H v b c r =
          ∑ c ∈ Finset.univ.erase b, x v * x b * x c * x r * H v b c r * Ew v b r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hR : x v * x b * x r * Ew v b r *
          (θ b r * (activeMat C v b * activeMat C v r * R v b r)) =
          x v * (θ b r * (linkWeight C x v b * linkWeight C x v r * R v b r * Ew v b r)) := by
        dsimp [linkWeight]; ring
      linarith [hmul, hL, hR]
    have hsym_cap : ∑ b : Fin n, ∑ r : Fin n,
          θ b r * (linkWeight C x v b * linkWeight C x v r * R v b r * Ew v b r) ≤
        ∑ b : Fin n, ∑ r : Fin n,
          linkWeight C x v b * linkWeight C x v r * R v b r * Ew v b r := by
      let G2 (b r : Fin n) : ℝ := linkWeight C x v b * linkWeight C x v r * R v b r * Ew v b r
      have hG2_nn : ∀ b r, 0 ≤ G2 b r := fun b r =>
        mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (h.x_nonneg b) (activeMat_nonneg h v b))
          (mul_nonneg (h.x_nonneg r) (activeMat_nonneg h v r))) (hR_nn v b r)) (hEw_nn v b r)
      have hG2_sym : ∀ b r, G2 r b = G2 b r := fun b r => by
        dsimp [G2]; rw [hR_sym v b r, hEw_sym v b r]; ring
      have hsw : ∑ b, ∑ r, θ b r * G2 b r = ∑ b, ∑ r, θ r b * G2 b r :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun r _ => by rw [hG2_sym b r])
      have havg : 2 * ∑ b, ∑ r, θ b r * G2 b r = ∑ b, ∑ r, (θ b r + θ r b) * G2 b r := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← hsw]; ring
      have hle := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
        Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_right (hθ_sum b r) (hG2_nn b r)
      have hr : ∑ b, ∑ r, (2 : ℝ) * G2 b r = 2 * ∑ b, ∑ r, G2 b r := by simp_rw [← Finset.mul_sum]
      linarith [havg, hle, hr]
    linarith [hstep_b, mul_le_mul_of_nonneg_left hsym_cap (h.x_nonneg v)]
  unfold sixCycleCapOf
  linarith [hordered_le, hbudget]

/-- **Universal Upgrade A2 (`Neon #1 Theorem 27` — Unified Pure-Algebraic Dual
    `Dense-Core SOS + LinkTri + Frustrated-6-Cycle`):**
    For any per-link family of pairwise-disjoint subsets `S z t ⊆ Fin n` with caps `α z t ≥ 0`,
    any valid link-local triangle packing `τ` inside the remaining edges `G_rem = G - G|_cores`,
    and residual `R z u v = G_rem z u v - ∑_w w_{z,w} τ_{z,u,v,w} ≥ 0`, we have the
    100% pure-algebraic lower bound (zero eigenvalues, zero SDP!):
    `(3/2) σ² + (3/4) E_z[∑_t (2 e_z(S_t) - α_t M_{S_t}²) + (2/3) e_z(φ)] + sixCycleCapOf C x R - Z
       ≤ 2 T_3 - (3a - 1)²`. -/
theorem dense_core_sos_unified_bound {n k : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) (heq : RowEqualized C x a)
    (S : Fin n → Fin k → Finset (Fin n))
    (hdisj : ∀ z : Fin n, ∀ t1 t2 : Fin k, t1 ≠ t2 → Disjoint (S z t1) (S z t2))
    (α : Fin n → Fin k → ℝ) (hα_nn : ∀ z t, 0 ≤ α z t)
    (hα_cap : ∀ z t, ∀ i ∈ S z t, ∀ j ∈ S z t, i ≠ j → gapMat C i j ≤ α z t)
    (τ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hτ_nn : ∀ z u v w, 0 ≤ τ z u v w)
    (hτ_cyc : ∀ z u v w, τ z v w u = τ z u v w)
    (hτ_sym : ∀ z u v w, τ z v u w = τ z u v w)
    (hφ_le : ∀ z u v,
      ∑ w : Fin n, linkWeight C x z w * τ z u v w ≤
        (if ∃ t : Fin k, u ∈ S z t ∧ v ∈ S z t then 0 else gapMat C u v)) :
    let coreGap (z u v : Fin n) : ℝ :=
      if ∃ t : Fin k, u ∈ S z t ∧ v ∈ S z t then gapMat C u v else 0
    let R (z u v : Fin n) : ℝ :=
      gapMat C u v - coreGap z u v - ∑ w : Fin n, linkWeight C x z w * τ z u v w
    (3 / 2) * gapVar C x +
      (3 / 4) * ∑ z : Fin n, x z * ∑ t : Fin k,
        (2 * (∑ i ∈ S z t, ∑ j ∈ S z t,
            linkWeight C x z i * linkWeight C x z j * gapMat C i j) -
          α z t * (∑ i ∈ S z t, linkWeight C x z i) ^ 2) +
      (1 / 2) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w +
      sixCycleCapOf C x R - gapTriple C x ≤
    2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
  intro coreGap R
  have hrem_eq : ∀ z u v, gapMat C u v - coreGap z u v =
      if ∃ t : Fin k, u ∈ S z t ∧ v ∈ S z t then 0 else gapMat C u v := fun z u v => by
    dsimp [coreGap]; split_ifs <;> ring
  have hR_nn : ∀ z u v, 0 ≤ R z u v := fun z u v => by
    dsimp [R]; rw [hrem_eq]; linarith [hφ_le z u v]
  have hR_sym : ∀ z u v, R z v u = R z u v := fun z u v => by
    dsimp [R, coreGap]
    have hex : (∃ t, v ∈ S z t ∧ u ∈ S z t) ↔ (∃ t, u ∈ S z t ∧ v ∈ S z t) :=
      exists_congr fun _ => and_comm
    have hφs : ∑ w, linkWeight C x z w * τ z v u w = ∑ w, linkWeight C x z w * τ z u v w :=
      Finset.sum_congr rfl fun w _ => by rw [hτ_sym]
    rw [gapMat_symm C u v, if_congr hex rfl rfl, hφs]
  have hτ_cap : ∀ z u v, ∑ w : Fin n, linkWeight C x z w * τ z u v w ≤ gapMat C u v :=
    fun z u v => by
      have h1 := hφ_le z u v
      have h2 : (if ∃ t : Fin k, u ∈ S z t ∧ v ∈ S z t then (0 : ℝ) else gapMat C u v) ≤ gapMat C u v := by
        split_ifs; exact gapMat_nonneg h u v; exact le_rfl
      linarith
  have hbase := link_local_residual_bound h heq τ hτ_nn hτ_cyc hτ_cap
  have hcore_split : ∀ z : Fin n,
      ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * coreGap z u v *
          (1 + normSkew C z u * normSkew C z v) =
      ∑ t : Fin k, ∑ u ∈ S z t, ∑ v ∈ S z t,
        linkWeight C x z u * linkWeight C x z v * gapMat C u v *
          (1 + normSkew C z u * normSkew C z v) := fun z => by
    let F (u v : Fin n) : ℝ :=
      linkWeight C x z u * linkWeight C x z v * gapMat C u v *
        (1 + normSkew C z u * normSkew C z v)
    have hLHS : ∑ u : Fin n, ∑ v : Fin n,
          linkWeight C x z u * linkWeight C x z v * coreGap z u v *
            (1 + normSkew C z u * normSkew C z v) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ∃ t : Fin k, p.1 ∈ S z t ∧ p.2 ∈ S z t),
          F p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      dsimp [coreGap, F]; split_ifs <;> ring
    have hset : Finset.univ.filter (fun p : Fin n × Fin n => ∃ t : Fin k, p.1 ∈ S z t ∧ p.2 ∈ S z t) =
        Finset.univ.biUnion fun t : Fin k => S z t ×ˢ S z t := by
      ext ⟨u, v⟩; simp
    rw [hLHS, hset, Finset.sum_biUnion (fun t1 _ t2 _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [Finset.mem_product] at h1 h2
      exact Finset.disjoint_left.mp (hdisj z t1 t2 hne) h1.1 h2.1)]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_product _ _ _
  have hcore_lb : ∀ z : Fin n,
      ∑ t : Fin k, (2 * (∑ i ∈ S z t, ∑ j ∈ S z t,
            linkWeight C x z i * linkWeight C x z j * gapMat C i j) -
          α z t * (∑ i ∈ S z t, linkWeight C x z i) ^ 2) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * coreGap z u v *
          (1 + normSkew C z u * normSkew C z v) := fun z => by
    rw [hcore_split z]
    refine Finset.sum_le_sum fun t _ => ?_
    exact (dense_core_sos_identity (S z t) (linkWeight C x z) (normSkew C z) (gapMat C) (α z t)
      (fun i _ => by dsimp only [gapMat, Matrix.of_apply]; linarith [hHalf i])).2
      (fun i _ => mul_nonneg (h.x_nonneg i) (activeMat_nonneg h z i))
      (hα_nn z t)
      (fun i hi j hj hne => ⟨gapMat_nonneg h i j, hα_cap z t i hi j hj hne⟩)
      (fun i _ => normSkew_abs_le_one h z i)
  have hcore_sum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hcore_lb z) (h.x_nonneg z)
  have hres_split : ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v *
          (gapMat C u v - ∑ w : Fin n, linkWeight C x z w * τ z u v w) *
          (1 + normSkew C z u * normSkew C z v) =
      (∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * coreGap z u v *
          (1 + normSkew C z u * normSkew C z v)) +
      (∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n,
        linkWeight C x z u * linkWeight C x z v * R z u v *
          (1 + normSkew C z u * normSkew C z v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by dsimp [R]; ring
  have h6 := six_cycle_energy_lower_bound h R hR_nn hR_sym
  linarith [hbase, hres_split, hcore_sum, h6]

/-- Compact predicate: `dense_core_sos_unified_bound`'s pure-algebraic lower bound is nonnegative
    for some valid per-link core decomposition `(S, α)` and residual triangle packing `τ`. -/
def DenseCoreUnifiedNonneg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ (k : ℕ) (S : Fin n → Fin k → Finset (Fin n)) (α : Fin n → Fin k → ℝ)
    (τ : Fin n → Fin n → Fin n → Fin n → ℝ),
    (∀ z t1 t2, t1 ≠ t2 → Disjoint (S z t1) (S z t2)) ∧
    (∀ z t, 0 ≤ α z t) ∧
    (∀ z t, ∀ i ∈ S z t, ∀ j ∈ S z t, i ≠ j → gapMat C i j ≤ α z t) ∧
    (∀ z u v w, 0 ≤ τ z u v w) ∧
    (∀ z u v w, τ z v w u = τ z u v w) ∧
    (∀ z u v w, τ z v u w = τ z u v w) ∧
    (∀ z u v, ∑ w : Fin n, linkWeight C x z w * τ z u v w ≤
      if ∃ t : Fin k, u ∈ S z t ∧ v ∈ S z t then 0 else gapMat C u v) ∧
    0 ≤ (3 / 2) * gapVar C x +
      (3 / 4) * ∑ z : Fin n, x z * ∑ t : Fin k,
        (2 * (∑ i ∈ S z t, ∑ j ∈ S z t,
            linkWeight C x z i * linkWeight C x z j * gapMat C i j) -
          α z t * (∑ i ∈ S z t, linkWeight C x z i) ^ 2) +
      (1 / 2) * ∑ z : Fin n, x z * ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        linkWeight C x z u * linkWeight C x z v * linkWeight C x z w * τ z u v w +
      sixCycleCapOf C x (fun z u v =>
        gapMat C u v - (if ∃ t : Fin k, u ∈ S z t ∧ v ∈ S z t then gapMat C u v else 0) -
          ∑ w : Fin n, linkWeight C x z w * τ z u v w) -
      gapTriple C x

/-! ### Upgrade B: Feasibility Gap-Degree Cap & Irregular `a ≥ 3/8` Balanced-Triangle Closure
    (`Neon #1 Thm 26(1)`, `Thm 28`, `Cor 28A`) -/

/-- **Universal Upgrade B1 (`Neon #1 Thm 26(1)`):**
    Every `RowEqualized C x a` soft kernel obeys `gapDeg C x i ≤ (1 + meanGap C x) / 2` for all `i`. -/
theorem feasible_gap_deg_le_half_one_add_meanGap {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) :
    ∀ i : Fin n, gapDeg C x i ≤ (1 + meanGap C x) / 2 := fun i => by
  have hg : meanGap C x = 1 - 2 * a := meanGap_eq_of_rowEq h.x_sum heq
  have hsum : rowScore C x i + gapDeg C x i ≤ 1 := by
    unfold rowScore gapDeg gapMat
    rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin n, (C i j * x j + (1 - C i j - C j i) * x j)
        = ∑ j : Fin n, (1 - C j i) * x j := Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ j : Fin n, 1 * x j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (by linarith [h.C_nonneg j i]) (h.x_nonneg j)
      _ = 1 := by simp only [one_mul]; exact h.x_sum
  linarith [heq i, hg, hsum]

private lemma q1_region_I2_I0 (d1 d2 g : ℝ)
    (hg_nn : 0 ≤ g) (hg : g ≤ 1 / 4) (h2a : d2 ≤ g) (h1b : 3 / 8 < d1) (hd1_max : d1 ≤ 5 / 8) :
    0 ≤ (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
        (d1 - g) * (-(3 / 2) * (d2 - g)) - d1 * ((6 / 5) * (d1 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + d2) - 1) := by
  have hd2g : d2 - g ≤ 0 := sub_nonpos.mpr h2a
  have hd1g : d1 - g - 3 / 2 ≤ 0 := by linarith
  have ha : 0 ≤ (d2 - g) * (d1 - g - 3 / 2) := mul_nonneg_of_nonpos_of_nonpos hd2g hd1g
  have hb : 0 ≤ (3 / 2) * (d2 - g) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hstep1_eq : ((3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
        (d1 - g) * (-(3 / 2) * (d2 - g)) - d1 * ((6 / 5) * (d1 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + d2) - 1)) -
      ((3 / 2) * (d1 - g) ^ 2 - d1 * ((6 / 5) * (d1 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + g) - 1)) =
      (3 / 2) * (d2 - g) ^ 2 + (d2 - g) * (d1 - g - 3 / 2) := by ring
  have hc : 0 ≤ 1 / 4 - g := sub_nonneg.mpr hg
  have hd : 0 ≤ 3 * (d1 - g) + 3 * (d1 - 1 / 4) + 3 := by linarith
  have hstep2_eq : ((3 / 2) * (d1 - g) ^ 2 - d1 * ((6 / 5) * (d1 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + g) - 1)) -
      ((3 / 2) * (d1 - 1 / 4) ^ 2 - d1 * ((6 / 5) * (d1 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + 1 / 4) - 1)) =
      (1 / 4 - g) * (3 * (d1 - g) + 3 * (d1 - 1 / 4) + 3) / 2 := by ring
  have hstep2_nn : 0 ≤ (1 / 4 - g) * (3 * (d1 - g) + 3 * (d1 - 1 / 4) + 3) / 2 :=
    div_nonneg (mul_nonneg hc hd) (by norm_num)
  have hstep3_eq : (3 / 2) * (d1 - 1 / 4) ^ 2 - d1 * ((6 / 5) * (d1 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + 1 / 4) - 1) =
      (48 * ((d1 - 5 / 8) * (d1 - 11 / 8)) + 7 / 4) / 160 := by ring
  have he : 0 ≤ (d1 - 5 / 8) * (d1 - 11 / 8) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hd1_max) (by linarith)
  linarith only [ha, hb, hstep1_eq, hstep2_eq, hstep2_nn, hstep3_eq, he]

private lemma q1_region_I2_I1 (d1 d2 g : ℝ)
    (hg_nn : 0 ≤ g) (hg : g ≤ 1 / 4) (h2a : g < d2) (h2b : d2 ≤ 3 / 8)
    (h1b : 3 / 8 < d1) (hd1_max : d1 ≤ 5 / 8) :
    0 ≤ (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
        (d1 - g) * ((5 / 2) * (d2 - g)) - d1 * ((6 / 5) * (d1 - 3 / 8)) - d2 * 0 +
        (6 / 5) * (d1 - 3 / 8) + 0 - ((3 / 2) * (d1 + d2) - 1) := by
  by_cases hd2_q : d2 ≤ 1 / 4
  · have hred : ((3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
          (d1 - g) * ((5 / 2) * (d2 - g)) - d1 * ((6 / 5) * (d1 - 3 / 8)) - d2 * 0 +
          (6 / 5) * (d1 - 3 / 8) + 0 - ((3 / 2) * (d1 + d2) - 1)) =
        8 * (d2 - g) * (d1 - g) +
        ((3 / 2) * ((d1 - d2) ^ 2 + (d2 - d2) ^ 2) + (d2 - d2) * ((5 / 2) * (d1 - d2)) +
          (d1 - d2) * (-(3 / 2) * (d2 - d2)) - d1 * ((6 / 5) * (d1 - 3 / 8)) +
          (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + d2) - 1)) := by ring
    have hpos : 0 ≤ 8 * (d2 - g) * (d1 - g) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [h2a])) (by linarith only [h1b, hg])
    have hbase := q1_region_I2_I0 d1 d2 d2 (by linarith only [hg_nn, h2a]) hd2_q le_rfl h1b hd1_max
    linarith only [hred, hpos, hbase]
  · push Not at hd2_q
    have hgm : 0 ≤ 8 * (1 / 4 - g) * (d1 + d2 - g - 1 / 4) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hg]))
        (by linarith only [h1b, hd2_q, hg])
    have hQ1_at : (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
          (d1 - g) * ((5 / 2) * (d2 - g)) -
          d1 * ((6 / 5) * (d1 - 3 / 8)) - d2 * 0 + (6 / 5) * (d1 - 3 / 8) + 0 -
          ((3 / 2) * (d1 + d2) - 1) =
        8 * (1 / 4 - g) * (d1 + d2 - g - 1 / 4) +
        ((3 / 2) * ((d1 - 1 / 4) ^ 2 + (d2 - 1 / 4) ^ 2) + 5 * (d1 - 1 / 4) * (d2 - 1 / 4) -
          d1 * ((6 / 5) * (d1 - 3 / 8)) + (6 / 5) * (d1 - 3 / 8) -
          ((3 / 2) * (d1 + d2) - 1)) := by ring
    set d2s := 7 / 6 - (5 / 3) * d1
    have hsq_eq : (3 / 2) * ((d1 - 1 / 4) ^ 2 + (d2 - 1 / 4) ^ 2) +
          5 * (d1 - 1 / 4) * (d2 - 1 / 4) - d1 * ((6 / 5) * (d1 - 3 / 8)) +
          (6 / 5) * (d1 - 3 / 8) - ((3 / 2) * (d1 + d2) - 1) =
        (3 / 2) * (d2 - d2s) ^ 2 - (464 * d1 ^ 2 - 478 * d1 + 119) / 120 := by
      dsimp [d2s]; ring
    have hcomp : 0 ≤ (3 / 2) * (d2 - d2s) ^ 2 - (464 * d1 ^ 2 - 478 * d1 + 119) / 120 := by
      by_cases hc1 : d1 ≤ 19 / 40
      · have hd_le : (3 / 8 - d2s) ^ 2 ≤ (d2 - d2s) ^ 2 := by
          have hdiff : (d2 - d2s) ^ 2 - (3 / 8 - d2s) ^ 2 = (3 / 8 - d2) * (2 * d2s - d2 - 3 / 8) := by ring
          have hnn : 0 ≤ (3 / 8 - d2) * (2 * d2s - d2 - 3 / 8) :=
            mul_nonneg (by linarith only [h2b]) (by dsimp only [d2s]; linarith only [hc1, h2b])
          linarith only [hdiff, hnn]
        have hf : (3 / 2) * (3 / 8 - d2s) ^ 2 - (464 * d1 ^ 2 - 478 * d1 + 119) / 120 =
            (8 * d1 - 3) * (24 * d1 + 11) / 640 := by dsimp [d2s]; ring
        have hf_nn : 0 ≤ (8 * d1 - 3) * (24 * d1 + 11) / 640 :=
          div_nonneg (mul_nonneg (by linarith only [h1b]) (by linarith only [h1b])) (by norm_num)
        linarith only [hd_le, hf, hf_nn]
      · by_cases hc2 : 11 / 20 ≤ d1
        · have hd_le : (1 / 4 - d2s) ^ 2 ≤ (d2 - d2s) ^ 2 := by
            have hdiff : (d2 - d2s) ^ 2 - (1 / 4 - d2s) ^ 2 = (d2 - 1 / 4) * (d2 + 1 / 4 - 2 * d2s) := by ring
            have hnn : 0 ≤ (d2 - 1 / 4) * (d2 + 1 / 4 - 2 * d2s) :=
              mul_nonneg (by linarith only [hd2_q]) (by dsimp only [d2s]; linarith only [hc2, hd2_q])
            linarith only [hdiff, hnn]
          have hf : (3 / 2) * (1 / 4 - d2s) ^ 2 - (464 * d1 ^ 2 - 478 * d1 + 119) / 120 =
              (48 * (d1 - 1) ^ 2 - 5) / 160 := by dsimp [d2s]; ring
          have hsq1 : (3 / 8 : ℝ) ^ 2 ≤ (d1 - 1) ^ 2 := by
            have hdiff : (d1 - 1) ^ 2 - (3 / 8 : ℝ) ^ 2 = (5 / 8 - d1) * (11 / 8 - d1) := by ring
            have hnn : 0 ≤ (5 / 8 - d1) * (11 / 8 - d1) :=
              mul_nonneg (by linarith only [hd1_max]) (by linarith only [hd1_max])
            linarith only [hdiff, hnn]
          linarith only [hd_le, hf, hsq1]
        · push Not at hc1 hc2
          have hquad : 464 * d1 ^ 2 - 478 * d1 + 119 =
              464 * ((d1 - 19 / 40) * (d1 - 11 / 20)) - (12 / 5) * d1 - 111 / 50 := by ring
          have hnp : (d1 - 19 / 40) * (d1 - 11 / 20) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith only [hc1]) (by linarith only [hc2])
          linarith only [sq_nonneg (d2 - d2s), hquad, hnp, h1b]
    linarith only [hQ1_at, hgm, hsq_eq, hcomp]

private lemma q1_region_I2_I2 (d1 d2 g : ℝ)
    (hg : g ≤ 1 / 4) (h2b : 3 / 8 < d2) (h21 : d2 ≤ d1) (hd1_max : d1 ≤ 5 / 8) :
    0 ≤ (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
        (d1 - g) * ((5 / 2) * (d2 - g)) -
        d1 * ((6 / 5) * (d1 - 3 / 8)) - d2 * ((6 / 5) * (d2 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) + (6 / 5) * (d2 - 3 / 8) - ((3 / 2) * (d1 + d2) - 1) := by
  have hgm : 0 ≤ 8 * (1 / 4 - g) * (d1 + d2 - g - 1 / 4) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hg]))
      (by linarith only [h2b, h21, hg])
  have hQ1_at : (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
        (d1 - g) * ((5 / 2) * (d2 - g)) -
        d1 * ((6 / 5) * (d1 - 3 / 8)) - d2 * ((6 / 5) * (d2 - 3 / 8)) +
        (6 / 5) * (d1 - 3 / 8) + (6 / 5) * (d2 - 3 / 8) - ((3 / 2) * (d1 + d2) - 1) =
      8 * (1 / 4 - g) * (d1 + d2 - g - 1 / 4) +
      ((3 / 10) * (d1 ^ 2 + d2 ^ 2) + 5 * d1 * d2 - (37 / 20) * (d1 + d2) + 3 / 5) := by ring
  set s := d1 + d2; set δ := d1 - d2
  have hrewrite : (3 / 10) * (d1 ^ 2 + d2 ^ 2) + 5 * d1 * d2 -
        (37 / 20) * (d1 + d2) + 3 / 5 =
      (7 / 5) * s ^ 2 - (37 / 20) * s + 3 / 5 - (11 / 10) * δ ^ 2 := by
    dsimp [s, δ]; ring
  have hcomp : 0 ≤ (7 / 5) * s ^ 2 - (37 / 20) * s + 3 / 5 - (11 / 10) * δ ^ 2 := by
    by_cases hs1 : s ≤ 1
    · have hδ : δ ^ 2 ≤ (s - 3 / 4) ^ 2 := by
        have hdiff : (s - 3 / 4) ^ 2 - δ ^ 2 = (s - 3 / 4 - δ) * (s - 3 / 4 + δ) := by ring
        have hnn : 0 ≤ (s - 3 / 4 - δ) * (s - 3 / 4 + δ) :=
          mul_nonneg (by linarith only [h2b]) (by linarith only [h2b, h21])
        linarith only [hdiff, hnn]
      have hf : (7 / 5) * s ^ 2 - (37 / 20) * s + 3 / 5 - (11 / 10) * (s - 3 / 4) ^ 2 =
          (4 * s - 3) * (12 * s + 1) / 160 := by ring
      have hf_nn : 0 ≤ (4 * s - 3) * (12 * s + 1) / 160 :=
        div_nonneg (mul_nonneg (by linarith only [h2b, h21]) (by linarith only [h2b, h21])) (by norm_num)
      linarith only [hδ, hf, hf_nn]
    · push Not at hs1
      have hδ : δ ^ 2 ≤ (5 / 4 - s) ^ 2 := by
        have hdiff : (5 / 4 - s) ^ 2 - δ ^ 2 = (5 / 4 - s - δ) * (5 / 4 - s + δ) := by ring
        have hnn : 0 ≤ (5 / 4 - s - δ) * (5 / 4 - s + δ) :=
          mul_nonneg (by linarith only [hd1_max]) (by linarith only [hd1_max, h21])
        linarith only [hdiff, hnn]
      have hf : (7 / 5) * s ^ 2 - (37 / 20) * s + 3 / 5 - (11 / 10) * (5 / 4 - s) ^ 2 =
          (48 * (s - 1) ^ 2 + 240 * (s - 1) + 13) / 160 := by ring
      linarith only [hδ, hf, sq_nonneg (s - 1), hs1]
  linarith only [hQ1_at, hgm, hrewrite, hcomp]

private lemma q0_ord_nn (g d1 d2 : ℝ) (_hg_nn : 0 ≤ g) (hg : g ≤ 1 / 4)
    (hd2 : 0 ≤ d2) (h21 : d2 ≤ d1) (hd1 : d1 ≤ (1 + g) / 2) :
    let αf (d : ℝ) : ℝ := (6 / 5) * max 0 (d - 3 / 8)
    let ψf (u : ℝ) : ℝ := if u ≤ 0 then -(3 / 2) * u else (5 / 2) * u
    0 ≤ (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ψf (d1 - g) + (d1 - g) * ψf (d2 - g) -
        d1 * αf d1 - d2 * αf d2 := by
  intro αf ψf
  have hψ_le : ∀ u : ℝ, u ≤ 0 → ψf u = -(3 / 2) * u := fun u hu => by simp [ψf, hu]
  have hψ_gt : ∀ u : ℝ, 0 < u → ψf u = (5 / 2) * u := fun u hu => by simp [ψf, not_le_of_gt hu]
  have h12_max : d1 ≤ 5 / 8 := by linarith only [hd1, hg]
  by_cases h1a : d1 ≤ g
  · have h2a : d2 ≤ g := le_trans h21 h1a
    have hα1 : αf d1 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h1a, hg])]; ring
    have hα2 : αf d2 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h2a, hg])]; ring
    have hψ1 : ψf (d1 - g) = -(3 / 2) * (d1 - g) := hψ_le _ (by linarith only [h1a])
    have hψ2 : ψf (d2 - g) = -(3 / 2) * (d2 - g) := hψ_le _ (by linarith only [h2a])
    rw [hα1, hα2, hψ1, hψ2]; nlinarith [sq_nonneg (d1 - d2)]
  · push Not at h1a
    have hψ1 : ψf (d1 - g) = (5 / 2) * (d1 - g) := hψ_gt _ (by linarith only [h1a])
    by_cases h1b : d1 ≤ 3 / 8
    · have hα1 : αf d1 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h1b])]; ring
      have hα2 : αf d2 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h21, h1b])]; ring
      by_cases h2a : d2 ≤ g
      · have hψ2 : ψf (d2 - g) = -(3 / 2) * (d2 - g) := hψ_le _ (by linarith only [h2a])
        rw [hα1, hα2, hψ1, hψ2]
        nlinarith [sq_nonneg (d1 + d2 - 2 * g), sq_nonneg (d1 - g), sq_nonneg (d2 - g)]
      · push Not at h2a
        have hψ2 : ψf (d2 - g) = (5 / 2) * (d2 - g) := hψ_gt _ (by linarith only [h2a])
        rw [hα1, hα2, hψ1, hψ2]; nlinarith
    · push Not at h1b
      have hα1 : αf d1 = (6 / 5) * (d1 - 3 / 8) := by dsimp [αf]; rw [max_eq_right (by linarith only [h1b])]
      by_cases h2a : d2 ≤ g
      · have hα2 : αf d2 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h2a, hg])]; ring
        have hψ2 : ψf (d2 - g) = -(3 / 2) * (d2 - g) := hψ_le _ (by linarith only [h2a])
        rw [hα1, hα2, hψ1, hψ2]
        have hsq : 0 ≤ (3 / 2) * ((d2 - g) + (d1 - g) / 3) ^ 2 := by positivity
        have hmono : (4 / 3) * (d1 - 1 / 4) ^ 2 ≤ (4 / 3) * (d1 - g) ^ 2 := by nlinarith
        have hfac : 0 ≤ (4 / 3) * (d1 - 1 / 4) ^ 2 - (6 / 5) * d1 * (d1 - 3 / 8) := by
          have : (4 / 3) * (d1 - 1 / 4) ^ 2 - (6 / 5) * d1 * (d1 - 3 / 8) =
              (1 - d1) * (5 - 8 * d1) / 60 := by ring
          rw [this]; nlinarith
        linarith
      · push Not at h2a
        have hψ2 : ψf (d2 - g) = (5 / 2) * (d2 - g) := hψ_gt _ (by linarith only [h2a])
        have hpart1 : 0 ≤ (3 / 2) * (d1 - g) ^ 2 - (6 / 5) * d1 * (d1 - 3 / 8) := by
          have hmono : (3 / 2) * (d1 - 1 / 4) ^ 2 ≤ (3 / 2) * (d1 - g) ^ 2 := by nlinarith
          have hfac : 0 ≤ (3 / 2) * (d1 - 1 / 4) ^ 2 - (6 / 5) * d1 * (d1 - 3 / 8) := by
            have : (3 / 2) * (d1 - 1 / 4) ^ 2 - (6 / 5) * d1 * (d1 - 3 / 8) =
                3 * ((4 * d1 - 2) ^ 2 + 1) / 160 := by ring
            rw [this]; positivity
          linarith
        by_cases h2b : d2 ≤ 3 / 8
        · have hα2 : αf d2 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h2b])]; ring
          rw [hα1, hα2, hψ1, hψ2]; nlinarith
        · push Not at h2b
          have hα2 : αf d2 = (6 / 5) * (d2 - 3 / 8) := by dsimp [αf]; rw [max_eq_right (by linarith only [h2b])]
          have hpart2 : 0 ≤ (3 / 2) * (d2 - g) ^ 2 - (6 / 5) * d2 * (d2 - 3 / 8) := by
            have hmono : (3 / 2) * (d2 - 1 / 4) ^ 2 ≤ (3 / 2) * (d2 - g) ^ 2 := by nlinarith
            have hfac : 0 ≤ (3 / 2) * (d2 - 1 / 4) ^ 2 - (6 / 5) * d2 * (d2 - 3 / 8) := by
              have : (3 / 2) * (d2 - 1 / 4) ^ 2 - (6 / 5) * d2 * (d2 - 3 / 8) =
                  3 * ((4 * d2 - 2) ^ 2 + 1) / 160 := by ring
              rw [this]; positivity
            linarith
          rw [hα1, hα2, hψ1, hψ2]; nlinarith

private lemma q1_ord_nn (g d1 d2 : ℝ) (hg_nn : 0 ≤ g) (hg : g ≤ 1 / 4)
    (hd2 : 0 ≤ d2) (h21 : d2 ≤ d1) (hd1 : d1 ≤ (1 + g) / 2) :
    let αf (d : ℝ) : ℝ := (6 / 5) * max 0 (d - 3 / 8)
    let ψf (u : ℝ) : ℝ := if u ≤ 0 then -(3 / 2) * u else (5 / 2) * u
    0 ≤ (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ψf (d1 - g) + (d1 - g) * ψf (d2 - g) -
        d1 * αf d1 - d2 * αf d2 + αf d1 + αf d2 - max 0 ((3 / 2) * (d1 + d2) - 1) := by
  intro αf ψf
  have hψ_le : ∀ u : ℝ, u ≤ 0 → ψf u = -(3 / 2) * u := fun u hu => by simp [ψf, hu]
  have hψ_gt : ∀ u : ℝ, 0 < u → ψf u = (5 / 2) * u := fun u hu => by simp [ψf, not_le_of_gt hu]
  have hα_nn : ∀ d, 0 ≤ αf d := fun d => mul_nonneg (by norm_num) (le_max_left _ _)
  by_cases hM : (3 / 2) * (d1 + d2) - 1 ≤ 0
  · rw [max_eq_left hM]
    have h0 := q0_ord_nn g d1 d2 hg_nn hg hd2 h21 hd1
    have ha1 := hα_nn d1; have ha2 := hα_nn d2
    dsimp only [αf, ψf] at h0 ha1 ha2 ⊢
    linarith only [h0, ha1, ha2]
  · push Not at hM
    rw [max_eq_right (le_of_lt hM)]
    have hs_lb : 2 / 3 ≤ d1 + d2 := by linarith only [hM]
    have hd1_max : d1 ≤ 5 / 8 := by linarith only [hd1, hg]
    have h1a : g < d1 := by linarith only [hs_lb, h21, hg]
    have hψ1 : ψf (d1 - g) = (5 / 2) * (d1 - g) := hψ_gt _ (by linarith only [h1a])
    by_cases h1b : d1 ≤ 3 / 8
    · have h2a : g < d2 := by linarith only [hs_lb, h1b, hg]
      have hψ2 : ψf (d2 - g) = (5 / 2) * (d2 - g) := hψ_gt _ (by linarith only [h2a])
      have hα1 : αf d1 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h1b])]; ring
      have hα2 : αf d2 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h21, h1b])]; ring
      rw [hα1, hα2, hψ1, hψ2]
      set s := d1 + d2; set δ := d1 - d2
      have hδ : δ ^ 2 ≤ (3 / 4 - s) ^ 2 := by
        have hdiff : (3 / 4 - s) ^ 2 - δ ^ 2 = (3 / 4 - s - δ) * (3 / 4 - s + δ) := by ring
        have hnn : 0 ≤ (3 / 4 - s - δ) * (3 / 4 - s + δ) :=
          mul_nonneg (by linarith only [h1b]) (by linarith only [h1b, h21])
        linarith only [hdiff, hnn]
      have hg_m : 2 * (s - 1 / 2) ^ 2 ≤ 2 * (s - 2 * g) ^ 2 := by
        have hdiff : 2 * (s - 2 * g) ^ 2 - 2 * (s - 1 / 2) ^ 2 = 4 * (1 / 2 - 2 * g) * (s - g - 1 / 4) := by ring
        have hnn : 0 ≤ 4 * (1 / 2 - 2 * g) * (s - g - 1 / 4) :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hg])) (by linarith only [hs_lb, hg])
        linarith only [hdiff, hnn]
      have hfac : 0 ≤ 2 * (s - 1 / 2) ^ 2 - (1 / 2) * (3 / 4 - s) ^ 2 - (3 / 2) * s + 1 := by
        have hfeq : 2 * (s - 1 / 2) ^ 2 - (1 / 2) * (3 / 4 - s) ^ 2 - (3 / 2) * s + 1 =
            (3 - 4 * s) * (13 - 12 * s) / 32 := by ring
        rw [hfeq]
        exact div_nonneg (mul_nonneg (by linarith only [h1b, h21]) (by linarith only [h1b, h21])) (by norm_num)
      have hrew : (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ((5 / 2) * (d1 - g)) +
            (d1 - g) * ((5 / 2) * (d2 - g)) - d1 * 0 - d2 * 0 + 0 + 0 - ((3 / 2) * (d1 + d2) - 1) =
          2 * (s - 2 * g) ^ 2 - (1 / 2) * δ ^ 2 - (3 / 2) * s + 1 := by dsimp [s, δ]; ring
      linarith only [hrew, hδ, hg_m, hfac]
    · push Not at h1b
      have hα1 : αf d1 = (6 / 5) * (d1 - 3 / 8) := by dsimp [αf]; rw [max_eq_right (by linarith only [h1b])]
      by_cases h2a : d2 ≤ g
      · have hα2 : αf d2 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h2a, hg])]; ring
        have hψ2 : ψf (d2 - g) = -(3 / 2) * (d2 - g) := hψ_le _ (by linarith only [h2a])
        rw [hα1, hα2, hψ1, hψ2]
        simp only [mul_zero, sub_zero, add_zero]
        exact q1_region_I2_I0 d1 d2 g hg_nn hg h2a h1b hd1_max
      · push Not at h2a
        have hψ2 : ψf (d2 - g) = (5 / 2) * (d2 - g) := hψ_gt _ (by linarith only [h2a])
        by_cases h2b : d2 ≤ 3 / 8
        · have hα2 : αf d2 = 0 := by dsimp [αf]; rw [max_eq_left (by linarith only [h2b])]; ring
          rw [hα1, hα2, hψ1, hψ2]
          exact q1_region_I2_I1 d1 d2 g hg_nn hg h2a h2b h1b hd1_max
        · push Not at h2b
          have hα2 : αf d2 = (6 / 5) * (d2 - 3 / 8) := by dsimp [αf]; rw [max_eq_right (by linarith only [h2b])]
          rw [hα1, hα2, hψ1, hψ2]
          exact q1_region_I2_I2 d1 d2 g hg h2b h21 hd1_max

/-- **Universal Upgrade B2 (`Neon #1 Theorem 28` — Exact 6-Region Symbolic Variance Inequality):**
    For every `SoftKernel C x` with `meanGap C x ≤ 1/4` and `∀ i, gapDeg C x i ≤ (1 + meanGap C x)/2`:
    `∑ i j, x i * x j * G i j * max 0 ((3/2)*(d i + d j) - 1) ≤ 3 * gapVar C x`. -/
theorem irregular_quarter_variance_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (hg : meanGap C x ≤ 1 / 4)
    (hcap : ∀ i : Fin n, gapDeg C x i ≤ (1 + meanGap C x) / 2) :
    ∑ i : Fin n, ∑ j : Fin n,
      x i * x j * gapMat C i j * max 0 ((3 / 2) * (gapDeg C x i + gapDeg C x j) - 1) ≤
    3 * gapVar C x := by
  set g := meanGap C x
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun i _ =>
    mul_nonneg (h.x_nonneg i) (Finset.sum_nonneg fun j _ => mul_nonneg (gapMat_nonneg h i j) (h.x_nonneg j))
  have hd_nn : ∀ i : Fin n, 0 ≤ gapDeg C x i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (gapMat_nonneg h i j) (h.x_nonneg j)
  let αf (d : ℝ) : ℝ := (6 / 5) * max 0 (d - 3 / 8)
  let ψf (u : ℝ) : ℝ := if u ≤ 0 then -(3 / 2) * u else (5 / 2) * u
  let Mf (d1 d2 : ℝ) : ℝ := max 0 ((3 / 2) * (d1 + d2) - 1)
  let Q0 (d1 d2 : ℝ) : ℝ :=
    (3 / 2) * ((d1 - g) ^ 2 + (d2 - g) ^ 2) + (d2 - g) * ψf (d1 - g) + (d1 - g) * ψf (d2 - g) -
      d1 * αf d1 - d2 * αf d2
  let Q1 (d1 d2 : ℝ) : ℝ := Q0 d1 d2 + αf d1 + αf d2 - Mf d1 d2
  have hQ0_sym : ∀ d1 d2, Q0 d2 d1 = Q0 d1 d2 := fun _ _ => by dsimp [Q0]; ring
  have hQ1_sym : ∀ d1 d2, Q1 d2 d1 = Q1 d1 d2 := fun d1 d2 => by
    dsimp [Q1, Mf]; rw [hQ0_sym]; ring
  have hQ0_ord : ∀ d1 d2 : ℝ, 0 ≤ d2 → d2 ≤ d1 → d1 ≤ (1 + g) / 2 → 0 ≤ Q0 d1 d2 :=
    fun d1 d2 hd2 h21 hd1 => q0_ord_nn g d1 d2 hg_nn hg hd2 h21 hd1
  have hQ1_ord : ∀ d1 d2 : ℝ, 0 ≤ d2 → d2 ≤ d1 → d1 ≤ (1 + g) / 2 → 0 ≤ Q1 d1 d2 :=
    fun d1 d2 hd2 h21 hd1 => q1_ord_nn g d1 d2 hg_nn hg hd2 h21 hd1
  have hQ0_nn : ∀ i j : Fin n, 0 ≤ Q0 (gapDeg C x i) (gapDeg C x j) := fun i j => by
    rcases le_total (gapDeg C x j) (gapDeg C x i) with hle | hle
    · exact hQ0_ord _ _ (hd_nn j) hle (hcap i)
    · rw [hQ0_sym]; exact hQ0_ord _ _ (hd_nn i) hle (hcap j)
  have hQ1_nn : ∀ i j : Fin n, 0 ≤ Q1 (gapDeg C x i) (gapDeg C x j) := fun i j => by
    rcases le_total (gapDeg C x j) (gapDeg C x i) with hle | hle
    · exact hQ1_ord _ _ (hd_nn j) hle (hcap i)
    · rw [hQ1_sym]; exact hQ1_ord _ _ (hd_nn i) hle (hcap j)
  -- Exact identity (28.3): `3 σ² - ∑ G M = ∑ x_i x_j ((1 - G_ij) Q0 + G_ij Q1) ≥ 0`!
  have hid : 3 * gapVar C x - ∑ i, ∑ j, x i * x j * gapMat C i j * Mf (gapDeg C x i) (gapDeg C x j) =
      ∑ i, ∑ j, x i * x j * ((1 - gapMat C i j) * Q0 (gapDeg C x i) (gapDeg C x j) +
        gapMat C i j * Q1 (gapDeg C x i) (gapDeg C x j)) := by
    have hψ_zero : ∑ i, ∑ j, x i * x j *
        ((gapDeg C x j - g) * ψf (gapDeg C x i - g) + (gapDeg C x i - g) * ψf (gapDeg C x j - g)) = 0 := by
      have hu_sum : ∑ j : Fin n, x j * (gapDeg C x j - g) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.x_sum, one_mul]
        exact sub_self g
      have h1 : ∑ i, ∑ j, x i * x j * ((gapDeg C x j - g) * ψf (gapDeg C x i - g)) = 0 := by
        calc _ = ∑ i, (x i * ψf (gapDeg C x i - g)) * ∑ j, x j * (gapDeg C x j - g) :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by simp [hu_sum]
      have h2 : ∑ i, ∑ j, x i * x j * ((gapDeg C x i - g) * ψf (gapDeg C x j - g)) = 0 := by
        rw [Finset.sum_comm]
        calc _ = ∑ j, (x j * ψf (gapDeg C x j - g)) * ∑ i, x i * (gapDeg C x i - g) :=
              Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by simp [hu_sum]
      simp_rw [mul_add, Finset.sum_add_distrib]; linarith
    have hvar_eq : ∑ i, ∑ j, x i * x j * ((3 / 2) * ((gapDeg C x i - g) ^ 2 + (gapDeg C x j - g) ^ 2)) =
        3 * gapVar C x := by
      have h1 : ∑ i, ∑ j, x i * x j * (gapDeg C x i - g) ^ 2 = gapVar C x := by
        unfold gapVar
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ j, x i * x j * (gapDeg C x i - g) ^ 2
            = (x i * (gapDeg C x i - g) ^ 2) * ∑ j, x j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [h.x_sum, mul_one]
      have h2 : ∑ i, ∑ j, x i * x j * (gapDeg C x j - g) ^ 2 = gapVar C x := by
        rw [Finset.sum_comm]
        calc ∑ j, ∑ i, x i * x j * (gapDeg C x j - g) ^ 2
            = ∑ j, ∑ i, x j * x i * (gapDeg C x j - g) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = gapVar C x := h1
      have hexp : ∀ i j, x i * x j * ((3 / 2) * ((gapDeg C x i - g) ^ 2 + (gapDeg C x j - g) ^ 2)) =
          (3 / 2) * (x i * x j * (gapDeg C x i - g) ^ 2) +
          (3 / 2) * (x i * x j * (gapDeg C x j - g) ^ 2) := fun _ _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
    have hα_cancel : ∑ i, ∑ j, x i * x j *
        (gapMat C i j * (αf (gapDeg C x i) + αf (gapDeg C x j)) -
          gapDeg C x i * αf (gapDeg C x i) - gapDeg C x j * αf (gapDeg C x j)) = 0 := by
      have h1 : ∑ i, ∑ j, x i * x j * (gapMat C i j * αf (gapDeg C x i)) =
          ∑ i, x i * gapDeg C x i * αf (gapDeg C x i) :=
        Finset.sum_congr rfl fun i _ => by
          dsimp [gapDeg]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ i, ∑ j, x i * x j * (gapMat C i j * αf (gapDeg C x j)) =
          ∑ j, x j * gapDeg C x j * αf (gapDeg C x j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [gapDeg]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [gapMat_symm C j i]; ring
      have h3 : ∑ i, ∑ j, x i * x j * (gapDeg C x i * αf (gapDeg C x i)) =
          ∑ i, x i * gapDeg C x i * αf (gapDeg C x i) :=
        Finset.sum_congr rfl fun i _ => by
          calc ∑ j, x i * x j * (gapDeg C x i * αf (gapDeg C x i))
              = (x i * gapDeg C x i * αf (gapDeg C x i)) * ∑ j, x j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [h.x_sum, mul_one]
      have h4 : ∑ i, ∑ j, x i * x j * (gapDeg C x j * αf (gapDeg C x j)) =
          ∑ j, x j * gapDeg C x j * αf (gapDeg C x j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i, x i * x j * (gapDeg C x j * αf (gapDeg C x j))
            = (x j * gapDeg C x j * αf (gapDeg C x j)) * ∑ i, x i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [h.x_sum, mul_one]
      have hpt : ∀ i j, x i * x j *
          (gapMat C i j * (αf (gapDeg C x i) + αf (gapDeg C x j)) -
            gapDeg C x i * αf (gapDeg C x i) - gapDeg C x j * αf (gapDeg C x j)) =
          x i * x j * (gapMat C i j * αf (gapDeg C x i)) +
          x i * x j * (gapMat C i j * αf (gapDeg C x j)) -
          x i * x j * (gapDeg C x i * αf (gapDeg C x i)) -
          x i * x j * (gapDeg C x j * αf (gapDeg C x j)) := fun _ _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith [h1, h2, h3, h4]
    have hRHS_exp : ∀ i j, x i * x j * ((1 - gapMat C i j) * Q0 (gapDeg C x i) (gapDeg C x j) +
          gapMat C i j * Q1 (gapDeg C x i) (gapDeg C x j)) =
        x i * x j * ((3 / 2) * ((gapDeg C x i - g) ^ 2 + (gapDeg C x j - g) ^ 2)) +
        x i * x j * ((gapDeg C x j - g) * ψf (gapDeg C x i - g) +
          (gapDeg C x i - g) * ψf (gapDeg C x j - g)) +
        x i * x j * (gapMat C i j * (αf (gapDeg C x i) + αf (gapDeg C x j)) -
          gapDeg C x i * αf (gapDeg C x i) - gapDeg C x j * αf (gapDeg C x j)) -
        x i * x j * gapMat C i j * Mf (gapDeg C x i) (gapDeg C x j) := fun _ _ => by
      dsimp [Q0, Q1]; ring
    simp_rw [hRHS_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hvar_eq, hψ_zero, hα_cancel]
  have hRHS_nn : 0 ≤ ∑ i, ∑ j, x i * x j *
      ((1 - gapMat C i j) * Q0 (gapDeg C x i) (gapDeg C x j) +
        gapMat C i j * Q1 (gapDeg C x i) (gapDeg C x j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (add_nonneg (mul_nonneg (sub_nonneg.mpr (gapMat_le_one h i j)) (hQ0_nn i j))
          (mul_nonneg (gapMat_nonneg h i j) (hQ1_nn i j)))
  linarith [hid, hRHS_nn]

/-- **Universal Upgrade B3 (`Neon #1 Corollary 28A` — Irregular `a ≥ 3/8` Balanced-Triangle Closure):**
    Every `RowEqualized C x a` soft kernel with `3 / 8 ≤ a` whose gap triangles are balanced
    (`2 q_max ≤ q_1 + q_2 + q_3 - k_4`) satisfies `SharpCubicHolds C x a` unconditionally,
    with ZERO regularity assumption! -/
theorem irregular_balanced_triangle_three_eighths_closure {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a) (ha : 3 / 8 ≤ a)
    (hbal : ∀ u v w : Fin n, 0 < gapMat C u v * gapMat C v w * gapMat C w u →
      2 * max (commonGapMat (gapMat C) x u v)
            (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) ≤
        commonGapMat (gapMat C) x u v + commonGapMat (gapMat C) x v w +
          commonGapMat (gapMat C) x w u -
          ∑ z : Fin n, x z * gapMat C z u * gapMat C z v * gapMat C z w) :
    SharpCubicHolds C x a := by
  have hg : meanGap C x ≤ 1 / 4 := by rw [meanGap_eq_of_rowEq h.x_sum heq]; linarith
  have hvar := irregular_quarter_variance_bound h hg (feasible_gap_deg_le_half_one_add_meanGap h heq)
  have hbd := universal_canonical_triangle_packing_bound h heq
  let τ0 (u v w : Fin n) : ℝ :=
    let qm := max (commonGapMat (gapMat C) x u v)
      (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u))
    if qm = 0 then 0 else gapMat C u v * gapMat C v w * gapMat C w u / qm
  let φ (u v : Fin n) : ℝ := ∑ w : Fin n, x w * τ0 u v w
  have hcg_nn : ∀ u v, 0 ≤ commonGapMat (gapMat C) x u v := fun u v => by
    dsimp only [commonGapMat, Matrix.of_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (h.x_nonneg k) (gapMat_nonneg h u k))
      (gapMat_nonneg h v k)
  have hφ_nn : ∀ u v, 0 ≤ φ u v := fun u v =>
    Finset.sum_nonneg fun w _ => mul_nonneg (h.x_nonneg w) (by
      dsimp [τ0]; split_ifs; exact le_rfl
      have hqm_nn : 0 ≤ max (commonGapMat (gapMat C) x u v)
          (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) :=
        le_trans (hcg_nn u v) (le_max_left _ _)
      exact div_nonneg (mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w))
        (gapMat_nonneg h w u)) hqm_nn)
  have hφ_le : ∀ u v, φ u v ≤ gapMat C u v := fun u v => by
    dsimp [φ]
    by_cases hq : commonGapMat (gapMat C) x u v = 0
    · have hz : ∀ w, x w * τ0 u v w = 0 := fun w => by
        have ht_nn : 0 ≤ x w * gapMat C u w * gapMat C v w :=
          mul_nonneg (mul_nonneg (h.x_nonneg w) (gapMat_nonneg h u w)) (gapMat_nonneg h v w)
        have hls := Finset.single_le_sum (f := fun k => x k * gapMat C u k * gapMat C v k)
          (fun k _ => mul_nonneg (mul_nonneg (h.x_nonneg k) (gapMat_nonneg h u k)) (gapMat_nonneg h v k))
          (Finset.mem_univ w)
        have ht0 : x w * gapMat C u w * gapMat C v w = 0 :=
          le_antisymm (by have : ∑ k, x k * gapMat C u k * gapMat C v k = commonGapMat (gapMat C) x u v := rfl; linarith) ht_nn
        dsimp [τ0]; split_ifs
        · ring
        · rw [gapMat_symm C u w, mul_div_assoc',
              show x w * (gapMat C u v * gapMat C v w * gapMat C u w) =
                gapMat C u v * (x w * gapMat C u w * gapMat C v w) by ring, ht0, mul_zero, zero_div]
      rw [Finset.sum_eq_zero fun w _ => hz w]; exact gapMat_nonneg h u v
    · have hq_pos : 0 < commonGapMat (gapMat C) x u v := lt_of_le_of_ne (hcg_nn u v) (Ne.symm hq)
      calc ∑ w, x w * τ0 u v w
          ≤ ∑ w, x w * (gapMat C u v * gapMat C v w * gapMat C w u / commonGapMat (gapMat C) x u v) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by
                dsimp [τ0]; split_ifs with h0
                · exact absurd (le_antisymm (le_trans (le_max_left _ _) (le_of_eq h0)) (hcg_nn u v)) hq
                · exact div_le_div_of_nonneg_left
                    (mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w))
                      (gapMat_nonneg h w u)) hq_pos (le_max_left _ _)) (h.x_nonneg w)
        _ = (gapMat C u v / commonGapMat (gapMat C) x u v) * commonGapMat (gapMat C) x u v := by
              rw [show commonGapMat (gapMat C) x u v = ∑ w, x w * gapMat C u w * gapMat C v w from rfl,
                  Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by rw [gapMat_symm C u w]; ring
        _ = gapMat C u v := div_mul_cancel₀ _ hq
  have hτ_cyc : ∀ u v w, τ0 v w u = τ0 u v w := fun u v w => by
    dsimp [τ0]
    have hmax : max (commonGapMat (gapMat C) x v w)
          (max (commonGapMat (gapMat C) x w u) (commonGapMat (gapMat C) x u v)) =
        max (commonGapMat (gapMat C) x u v)
          (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) := by
      simp only [max_comm, max_left_comm]
    rw [hmax]; split_ifs <;> ring
  have hdrop : ∑ u, ∑ v, ∑ w, x u * x v * x w * τ0 u v w *
        (1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) ≤
      2 * ∑ u, ∑ v, ∑ w, x u * x v * x w *
        (let q1 := commonGapMat (gapMat C) x u v
         let q2 := commonGapMat (gapMat C) x v w
         let q3 := commonGapMat (gapMat C) x w u
         let qm := max q1 (max q2 q3)
         if qm = 0 then 0 else
           gapMat C u v * gapMat C v w * gapMat C w u *
           ((1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) + q1 + q2 + q3 -
             (∑ z, x z * gapMat C z u * gapMat C z v * gapMat C z w) - 2 * qm) / (2 * qm)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
    dsimp [τ0]; split_ifs with h0
    · ring_nf; exact le_rfl
    · have htri_nn : 0 ≤ gapMat C u v * gapMat C v w * gapMat C w u :=
        mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w)) (gapMat_nonneg h w u)
      by_cases ht : 0 < gapMat C u v * gapMat C v w * gapMat C w u
      · have hbq := hbal u v w ht
        have hqm_pos : 0 < max (commonGapMat (gapMat C) x u v)
            (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) :=
          lt_of_le_of_ne (le_trans (hcg_nn u v) (le_max_left _ _)) (Ne.symm h0)
        have hx_nn : 0 ≤ x u * x v * x w :=
          mul_nonneg (mul_nonneg (h.x_nonneg u) (h.x_nonneg v)) (h.x_nonneg w)
        field_simp [h0]
        have hpos_m : 0 ≤ x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u :=
          mul_nonneg (mul_nonneg (mul_nonneg hx_nn (gapMat_nonneg h u v)) (gapMat_nonneg h v w)) (gapMat_nonneg h w u)
        nlinarith [mul_nonneg hpos_m (show 0 ≤ commonGapMat (gapMat C) x u v + commonGapMat (gapMat C) x v w +
          commonGapMat (gapMat C) x w u - (∑ z, x z * gapMat C z u * gapMat C z v * gapMat C z w) -
          2 * max (commonGapMat (gapMat C) x u v) (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) by linarith)]
      · have htz : gapMat C u v * gapMat C v w * gapMat C w u = 0 := le_antisymm (le_of_not_gt ht) htri_nn
        simp [htz]
  have hcyc_d : ∑ u, ∑ v, ∑ w, x u * x v * x w * τ0 u v w *
        (gapDeg C x u + gapDeg C x v + gapDeg C x w) =
      (3 / 2) * ∑ u, ∑ v, x u * x v * φ u v * (gapDeg C x u + gapDeg C x v) := by
    let F (u v w : Fin n) : ℝ := x u * x v * x w * τ0 u v w
    have hFc : ∀ u v w, F v w u = F u v w := fun u v w => by dsimp [F]; rw [hτ_cyc]; ring
    have hd1 : ∑ u, ∑ v, ∑ w, F u v w * gapDeg C x v = ∑ u, ∑ v, ∑ w, F u v w * gapDeg C x u := by
      calc _ = ∑ v, ∑ w, ∑ u, F u v w * gapDeg C x v := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v, ∑ w, ∑ u, F v w u * gapDeg C x v :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by rw [← hFc]
    have hd2 : ∑ u, ∑ v, ∑ w, F u v w * gapDeg C x w = ∑ u, ∑ v, ∑ w, F u v w * gapDeg C x u := by
      calc _ = ∑ w, ∑ u, ∑ v, F u v w * gapDeg C x w := by
              calc _ = ∑ u, ∑ w, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
        _ = ∑ w, ∑ u, ∑ v, F w u v * gapDeg C x w :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by rw [← hFc, ← hFc]
    have hφ_sum : ∑ u, ∑ v, x u * x v * φ u v * (gapDeg C x u + gapDeg C x v) =
        ∑ u, ∑ v, ∑ w, F u v w * gapDeg C x u + ∑ u, ∑ v, ∑ w, F u v w * gapDeg C x v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [φ, F]; rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change ∑ u, ∑ v, ∑ w, F u v w * (gapDeg C x u + gapDeg C x v + gapDeg C x w) = _
    have hpt : ∀ u v w, F u v w * (gapDeg C x u + gapDeg C x v + gapDeg C x w) =
        F u v w * gapDeg C x u + F u v w * gapDeg C x v + F u v w * gapDeg C x w := fun _ _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib]; linarith [hd1, hd2, hφ_sum]
  have h1_φ : ∑ u, ∑ v, ∑ w, x u * x v * x w * τ0 u v w = ∑ u, ∑ v, x u * x v * φ u v :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      dsimp [φ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hcomb : -∑ u, ∑ v, x u * x v * gapMat C u v *
        max 0 ((3 / 2) * (gapDeg C x u + gapDeg C x v) - 1) ≤
      ∑ u, ∑ v, ∑ w, x u * x v * x w * τ0 u v w *
        (1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) := by
    have hlhs : ∑ u, ∑ v, ∑ w, x u * x v * x w * τ0 u v w *
          (1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) =
        ∑ u, ∑ v, x u * x v * φ u v * (1 - (3 / 2) * (gapDeg C x u + gapDeg C x v)) := by
      have hpt : ∀ u v w, x u * x v * x w * τ0 u v w * (1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) =
          x u * x v * x w * τ0 u v w - x u * x v * x w * τ0 u v w *
            (gapDeg C x u + gapDeg C x v + gapDeg C x w) := fun _ _ _ => by ring
      have hpt2 : ∀ u v, x u * x v * φ u v * (1 - (3 / 2) * (gapDeg C x u + gapDeg C x v)) =
          x u * x v * φ u v - (3 / 2) * (x u * x v * φ u v * (gapDeg C x u + gapDeg C x v)) :=
        fun _ _ => by ring
      simp_rw [hpt, hpt2, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [h1_φ, hcyc_d]
    rw [hlhs, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hxy : 0 ≤ x u * x v := mul_nonneg (h.x_nonneg u) (h.x_nonneg v)
    have hmax_le : φ u v * ((3 / 2) * (gapDeg C x u + gapDeg C x v) - 1) ≤
        gapMat C u v * max 0 ((3 / 2) * (gapDeg C x u + gapDeg C x v) - 1) :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (hφ_nn u v))
        (mul_le_mul_of_nonneg_right (hφ_le u v) (le_max_left _ _))
    nlinarith
  unfold SharpCubicHolds
  rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)]
  linarith [hbd, hvar, hdrop, hcomb]

/-! ### Upgrade C: Exact Regular Eclipse-Complement Degree Conservation (`Neon #1 Thm 29`) -/

/-- **Universal Upgrade C1 (`Neon #1 Theorem 29` — Exact Eclipse-Complement Conservation):**
    On any regular symmetric gap matrix (`∀ i, gapDeg C x i = g`) partitioned into pairwise-disjoint
    `A, S, E, R` with `G = 1` on `A × S` and `E × S`, the internal gap mass inside `R` obeys:
    `g * (1 - 2 * q) - 2 * e * (g - q) - a0 * (2 * g - q) ≤ ∑_{u,v ∈ R} x_u x_v G_{uv}`. -/
theorem regular_eclipse_complement_edge_lower_bound {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {g : ℝ}
    (h : SoftKernel C x) (hreg : ∀ i : Fin n, gapDeg C x i = g)
    (A S E R : Finset (Fin n))
    (hpart : A ∪ S ∪ E ∪ R = Finset.univ)
    (hAS : Disjoint A S) (hAE : Disjoint A E) (hAR : Disjoint A R)
    (hSE : Disjoint S E) (hSR : Disjoint S R) (hER : Disjoint E R)
    (hG_AS : ∀ u ∈ A, ∀ v ∈ S, gapMat C u v = 1)
    (hG_ES : ∀ u ∈ E, ∀ v ∈ S, gapMat C u v = 1) :
    let a0 := ∑ u ∈ A, x u
    let q := ∑ u ∈ S, x u
    let e := ∑ u ∈ E, x u
    g * (1 - 2 * q) - 2 * e * (g - q) - a0 * (2 * g - q) ≤
      ∑ u ∈ R, ∑ v ∈ R, x u * x v * gapMat C u v := by
  intro a0 q e
  have hsum_part : ∀ (f : Fin n → ℝ),
      ∑ i : Fin n, f i = ∑ i ∈ A, f i + ∑ i ∈ S, f i + ∑ i ∈ E, f i + ∑ i ∈ R, f i := fun f => by
    rw [← hpart,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAR, hSR⟩, hER⟩),
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAE, hSE⟩),
        Finset.sum_union hAS]
  have hmR : ∑ u ∈ R, x u = 1 - a0 - q - e := by
    have := hsum_part x; rw [h.x_sum] at this; linarith
  have hSR_le : ∑ u ∈ S, ∑ v ∈ R, x u * x v * gapMat C u v ≤ q * (g - e - a0) := by
    have hpt : ∀ u ∈ S, ∑ v ∈ R, x v * gapMat C u v ≤ g - e - a0 := fun u hu => by
      have hd := hsum_part (fun v => gapMat C u v * x v)
      have hdeg : ∑ i : Fin n, gapMat C u i * x i = g := hreg u
      have hA_eq : ∑ v ∈ A, gapMat C u v * x v = a0 :=
        Finset.sum_congr rfl fun v hv => by rw [gapMat_symm C v u, hG_AS v hv u hu, one_mul]
      have hE_eq : ∑ v ∈ E, gapMat C u v * x v = e :=
        Finset.sum_congr rfl fun v hv => by rw [gapMat_symm C v u, hG_ES v hv u hu, one_mul]
      have hS_nn : 0 ≤ ∑ v ∈ S, gapMat C u v * x v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (gapMat_nonneg h u v) (h.x_nonneg v)
      have hR_eq : ∑ v ∈ R, gapMat C u v * x v = ∑ v ∈ R, x v * gapMat C u v :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    calc ∑ u ∈ S, ∑ v ∈ R, x u * x v * gapMat C u v
        = ∑ u ∈ S, x u * ∑ v ∈ R, x v * gapMat C u v :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ u ∈ S, x u * (g - e - a0) :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (h.x_nonneg u)
      _ = q * (g - e - a0) := (Finset.sum_mul _ _ _).symm
  have hER_le : ∑ u ∈ E, ∑ v ∈ R, x u * x v * gapMat C u v ≤ e * (g - q) := by
    have hpt : ∀ u ∈ E, ∑ v ∈ R, x v * gapMat C u v ≤ g - q := fun u hu => by
      have hd := hsum_part (fun v => gapMat C u v * x v)
      have hdeg : ∑ i : Fin n, gapMat C u i * x i = g := hreg u
      have hS_eq : ∑ v ∈ S, gapMat C u v * x v = q :=
        Finset.sum_congr rfl fun v hv => by rw [hG_ES u hu v hv, one_mul]
      have hA_nn : 0 ≤ ∑ v ∈ A, gapMat C u v * x v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (gapMat_nonneg h u v) (h.x_nonneg v)
      have hE_nn : 0 ≤ ∑ v ∈ E, gapMat C u v * x v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (gapMat_nonneg h u v) (h.x_nonneg v)
      have hR_eq : ∑ v ∈ R, gapMat C u v * x v = ∑ v ∈ R, x v * gapMat C u v :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    calc ∑ u ∈ E, ∑ v ∈ R, x u * x v * gapMat C u v
        = ∑ u ∈ E, x u * ∑ v ∈ R, x v * gapMat C u v :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ u ∈ E, x u * (g - q) :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (h.x_nonneg u)
      _ = e * (g - q) := (Finset.sum_mul _ _ _).symm
  have hAR_le : ∑ u ∈ A, ∑ v ∈ R, x u * x v * gapMat C u v ≤ a0 * (g - q) := by
    have hpt : ∀ u ∈ A, ∑ v ∈ R, x v * gapMat C u v ≤ g - q := fun u hu => by
      have hd := hsum_part (fun v => gapMat C u v * x v)
      have hdeg : ∑ i : Fin n, gapMat C u i * x i = g := hreg u
      have hS_eq : ∑ v ∈ S, gapMat C u v * x v = q :=
        Finset.sum_congr rfl fun v hv => by rw [hG_AS u hu v hv, one_mul]
      have hA_nn : 0 ≤ ∑ v ∈ A, gapMat C u v * x v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (gapMat_nonneg h u v) (h.x_nonneg v)
      have hE_nn : 0 ≤ ∑ v ∈ E, gapMat C u v * x v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (gapMat_nonneg h u v) (h.x_nonneg v)
      have hR_eq : ∑ v ∈ R, gapMat C u v * x v = ∑ v ∈ R, x v * gapMat C u v :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    calc ∑ u ∈ A, ∑ v ∈ R, x u * x v * gapMat C u v
        = ∑ u ∈ A, x u * ∑ v ∈ R, x v * gapMat C u v :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ u ∈ A, x u * (g - q) :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (h.x_nonneg u)
      _ = a0 * (g - q) := (Finset.sum_mul _ _ _).symm
  have hR_tot : g * (1 - a0 - q - e) =
      (∑ u ∈ A, ∑ v ∈ R, x u * x v * gapMat C u v) +
      (∑ u ∈ S, ∑ v ∈ R, x u * x v * gapMat C u v) +
      (∑ u ∈ E, ∑ v ∈ R, x u * x v * gapMat C u v) +
      (∑ u ∈ R, ∑ v ∈ R, x u * x v * gapMat C u v) := by
    have hsw : ∀ (T : Finset (Fin n)),
        ∑ u ∈ R, ∑ v ∈ T, x u * x v * gapMat C u v =
        ∑ u ∈ T, ∑ v ∈ R, x u * x v * gapMat C u v := fun T =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => by rw [gapMat_symm C u v]; ring)
    calc g * (1 - a0 - q - e)
        = ∑ u ∈ R, x u * g := by rw [← Finset.sum_mul, hmR]; ring
      _ = ∑ u ∈ R, ∑ v : Fin n, x u * x v * gapMat C u v :=
            Finset.sum_congr rfl fun u _ => by
              rw [← hreg u]; dsimp [gapDeg]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ u ∈ R, ∑ v ∈ A, x u * x v * gapMat C u v) +
          (∑ u ∈ R, ∑ v ∈ S, x u * x v * gapMat C u v) +
          (∑ u ∈ R, ∑ v ∈ E, x u * x v * gapMat C u v) +
          (∑ u ∈ R, ∑ v ∈ R, x u * x v * gapMat C u v) := by
            simp_rw [hsum_part, Finset.sum_add_distrib]
      _ = _ := by rw [hsw A, hsw S, hsw E]
  have ha0_q_nn : 0 ≤ a0 * q :=
    mul_nonneg (Finset.sum_nonneg fun u _ => h.x_nonneg u) (Finset.sum_nonneg fun u _ => h.x_nonneg u)
  linarith [hR_tot, hAR_le, hSR_le, hER_le, ha0_q_nn]

/-! ### Upgrade D: Disconnected-Gap, Irregular Triangle-Degree & Coupled-Eclipse Engines
    (`Neon #2 Round 2` Thm R2-2, Thm R2-4(5,6), Thm R2-5(1,2)) -/

/-- **Universal Upgrade D1 (`Neon #2 Thm R2-4(6)` — 1-Line Gap-Triple Variance Bound):**
    `gapTriple C x ≤ (meanGap C x) ^ 2 + gapVar C x` for every `SoftKernel C x`. -/
theorem gap_triple_le_meanGap_sq_add_gapVar {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x) :
    gapTriple C x ≤ meanGap C x ^ 2 + gapVar C x := by
  have hvar : meanGap C x ^ 2 + gapVar C x = ∑ i : Fin n, x i * gapDeg C x i ^ 2 := by
    unfold gapVar
    have hpt : ∀ i : Fin n, x i * (gapDeg C x i - meanGap C x) ^ 2 =
        x i * gapDeg C x i ^ 2 - 2 * meanGap C x * (x i * gapDeg C x i) + meanGap C x ^ 2 * x i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmg : ∑ i : Fin n, x i * gapDeg C x i = meanGap C x := rfl
    rw [hmg, h.x_sum]; ring
  rw [hvar]; unfold gapTriple
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ j, ∑ k, x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i
      ≤ ∑ j, ∑ k, x i * (gapMat C i j * x j) * (gapMat C i k * x k) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
            have hle := gapMat_le_one h j k
            have hnn : 0 ≤ x i * x j * x k * gapMat C i j * gapMat C k i :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
                (h.x_nonneg k)) (gapMat_nonneg h i j)) (gapMat_nonneg h k i)
            rw [gapMat_symm C k i]; nlinarith
    _ = x i * gapDeg C x i ^ 2 := by
          dsimp [gapDeg]; rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Universal Upgrade D2 (`Neon #2 Thm R2-2(1)` — Exact Disconnected-Gap Decomposition):**
    When `V = A ∪ B` disjoint with `G(A, B) = 0`, `p = x(A) > 0`, `q = x(B) > 0`:
    `unequalizedPhi C x = p^3 Φ(A) + q^3 Φ(B) + 3 p q (p g_A - q g_B)^2 + 3 S_{B→A} + 3 S_{A→B}`. -/
theorem unequalized_disconnected_gap_decomp {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x)
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) (hpart : A ∪ B = Finset.univ)
    (hp : 0 < ∑ i ∈ A, x i) (hq : 0 < ∑ i ∈ B, x i)
    (hG0 : ∀ i ∈ A, ∀ j ∈ B, gapMat C i j = 0) :
    let p := ∑ i ∈ A, x i
    let q := ∑ i ∈ B, x i
    let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let CA : Matrix (Fin A.card) (Fin A.card) ℝ := Matrix.of fun u v => C (eA u).1 (eA v).1
    let CB : Matrix (Fin B.card) (Fin B.card) ℝ := Matrix.of fun u v => C (eB u).1 (eB v).1
    let xA : Fin A.card → ℝ := fun u => x (eA u).1 / p
    let xB : Fin B.card → ℝ := fun u => x (eB u).1 / q
    let S_BA := ∑ z ∈ B, ∑ i ∈ A, ∑ j ∈ A, x z * x i * x j * gapMat C i j * C z i * C z j
    let S_AB := ∑ z ∈ A, ∑ i ∈ B, ∑ j ∈ B, x z * x i * x j * gapMat C i j * C z i * C z j
    unequalizedPhi C x =
      p ^ 3 * unequalizedPhi CA xA + q ^ 3 * unequalizedPhi CB xB +
      3 * p * q * (p * meanGap CA xA - q * meanGap CB xB) ^ 2 +
      3 * S_BA + 3 * S_AB := by
  intro p q eA eB CA CB xA xB S_BA S_AB
  have hpq : p + q = 1 := by rw [← Finset.sum_union hdisj, hpart]; exact h.x_sum
  have hsum_AB : ∀ (f : Fin n → ℝ), ∑ i : Fin n, f i = ∑ i ∈ A, f i + ∑ i ∈ B, f i := fun f => by
    rw [← hpart, Finset.sum_union hdisj]
  have hsumA : ∀ (f : Fin n → ℝ), ∑ u : Fin A.card, f (eA u).1 = ∑ i ∈ A, f i := fun f => by
    rw [Equiv.sum_comp eA (fun s : A => f s.1), Finset.sum_coe_sort]
  have hsumB : ∀ (f : Fin n → ℝ), ∑ u : Fin B.card, f (eB u).1 = ∑ i ∈ B, f i := fun f => by
    rw [Equiv.sum_comp eB (fun s : B => f s.1), Finset.sum_coe_sort]
  have hSKA : SoftKernel CA xA :=
    { x_nonneg := fun u => div_nonneg (h.x_nonneg _) (le_of_lt hp)
      x_sum := by dsimp [xA]; rw [← Finset.sum_div, hsumA]; exact div_self (ne_of_gt hp)
      C_nonneg := fun u v => h.C_nonneg _ _
      pair_le_one := fun u v => h.pair_le_one _ _ }
  have hSKB : SoftKernel CB xB :=
    { x_nonneg := fun u => div_nonneg (h.x_nonneg _) (le_of_lt hq)
      x_sum := by dsimp [xB]; rw [← Finset.sum_div, hsumB]; exact div_self (ne_of_gt hq)
      C_nonneg := fun u v => h.C_nonneg _ _
      pair_le_one := fun u v => h.pair_le_one _ _ }
  have hG0' : ∀ j ∈ B, ∀ i ∈ A, gapMat C j i = 0 := fun j hj i hi => by
    rw [gapMat_symm C i j]; exact hG0 i hi j hj
  have hp_inv : p * p⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
  have hq_inv : q * q⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hq)
  -- Express `d_i = p * d^A_i` on `A` and `q * d^B_j` on `B`
  have hdA : ∀ u : Fin A.card, gapDeg C x (eA u).1 = p * gapDeg CA xA u := fun u => by
    unfold gapDeg; rw [hsum_AB]
    have hz : ∑ j ∈ B, gapMat C (eA u).1 j * x j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hG0 (eA u).1 (eA u).2 j hj, zero_mul]
    rw [hz, add_zero, ← hsumA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by
      dsimp [CA, xA, gapMat]; simp only [div_eq_mul_inv]; ring_nf; simp only [mul_assoc, hp_inv, mul_one]
  have hdB : ∀ u : Fin B.card, gapDeg C x (eB u).1 = q * gapDeg CB xB u := fun u => by
    unfold gapDeg; rw [hsum_AB]
    have hz : ∑ i ∈ A, gapMat C (eB u).1 i * x i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hG0' (eB u).1 (eB u).2 i hi, zero_mul]
    rw [hz, zero_add, ← hsumB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by
      dsimp [CB, xB, gapMat]; simp only [div_eq_mul_inv]; ring_nf; simp only [mul_assoc, hq_inv, mul_one]
  have hg_split : meanGap C x = p ^ 2 * meanGap CA xA + q ^ 2 * meanGap CB xB := by
    unfold meanGap; rw [hsum_AB, ← hsumA, ← hsumB]
    have h1 : ∑ u : Fin A.card, x (eA u).1 * gapDeg C x (eA u).1 = p ^ 2 * ∑ u, xA u * gapDeg CA xA u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [hdA u]; dsimp [xA]; field_simp [ne_of_gt hp]
    have h2 : ∑ u : Fin B.card, x (eB u).1 * gapDeg C x (eB u).1 = q ^ 2 * ∑ u, xB u * gapDeg CB xB u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [hdB u]; dsimp [xB]; field_simp [ne_of_gt hq]
    linarith
  have hvar_split : gapVar C x = p ^ 3 * gapVar CA xA + q ^ 3 * gapVar CB xB +
      p * q * (p * meanGap CA xA - q * meanGap CB xB) ^ 2 := by
    have hsq : ∀ {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ), SoftKernel D y →
        gapVar D y = (∑ i, y i * gapDeg D y i ^ 2) - meanGap D y ^ 2 := fun D y hy => by
      unfold gapVar
      have hpt : ∀ i, y i * (gapDeg D y i - meanGap D y) ^ 2 =
          y i * gapDeg D y i ^ 2 - 2 * meanGap D y * (y i * gapDeg D y i) + meanGap D y ^ 2 * y i :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have : ∑ i, y i * gapDeg D y i = meanGap D y := rfl
      rw [this, hy.x_sum]; ring
    rw [hsq C x h, hsq CA xA hSKA, hsq CB xB hSKB, hg_split]
    have h2_tot : ∑ i : Fin n, x i * gapDeg C x i ^ 2 =
        p ^ 3 * ∑ u, xA u * gapDeg CA xA u ^ 2 + q ^ 3 * ∑ u, xB u * gapDeg CB xB u ^ 2 := by
      rw [hsum_AB, ← hsumA, ← hsumB]
      have h1 : ∑ u : Fin A.card, x (eA u).1 * gapDeg C x (eA u).1 ^ 2 =
          p ^ 3 * ∑ u, xA u * gapDeg CA xA u ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [hdA u]; dsimp [xA]; field_simp [ne_of_gt hp]
      have h2 : ∑ u : Fin B.card, x (eB u).1 * gapDeg C x (eB u).1 ^ 2 =
          q ^ 3 * ∑ u, xB u * gapDeg CB xB u ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [hdB u]; dsimp [xB]; field_simp [ne_of_gt hq]
      linarith
    rw [h2_tot, show q = 1 - p by linarith]; ring
  have hZ_split : gapTriple C x = p ^ 3 * gapTriple CA xA + q ^ 3 * gapTriple CB xB := by
    unfold gapTriple; rw [hsum_AB]
    have hA_part : ∑ i ∈ A, ∑ j, ∑ k, x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i =
        p ^ 3 * ∑ u, ∑ v, ∑ w, xA u * xA v * xA w * gapMat CA u v * gapMat CA v w * gapMat CA w u := by
      rw [← hsumA, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [hsum_AB]; have hzb : ∑ j ∈ B, ∑ k, x (eA u).1 * x j * x k *
          gapMat C (eA u).1 j * gapMat C j k * gapMat C k (eA u).1 = 0 :=
        Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => by
          rw [hG0 (eA u).1 (eA u).2 j hj]; ring
      rw [hzb, add_zero, ← hsumA, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [hsum_AB]; have hzc : ∑ k ∈ B, x (eA u).1 * x (eA v).1 * x k *
          gapMat C (eA u).1 (eA v).1 * gapMat C (eA v).1 k * gapMat C k (eA u).1 = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hG0 (eA v).1 (eA v).2 k hk]; ring
      rw [hzc, add_zero, ← hsumA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        have hpx : x (eA u).1 * x (eA v).1 * x (eA w).1 = p ^ 3 * (xA u * xA v * xA w) := by
          dsimp only [xA]; field_simp [ne_of_gt hp]; exact (mul_div_cancel_right₀ _ (ne_of_gt hp)).symm
        have hG1 : gapMat CA u v = gapMat C (eA u).1 (eA v).1 := rfl
        have hG2 : gapMat CA v w = gapMat C (eA v).1 (eA w).1 := rfl
        have hG3 : gapMat CA w u = gapMat C (eA w).1 (eA u).1 := rfl
        rw [hG1, hG2, hG3, hpx]; ring
    have hB_part : ∑ i ∈ B, ∑ j, ∑ k, x i * x j * x k * gapMat C i j * gapMat C j k * gapMat C k i =
        q ^ 3 * ∑ u, ∑ v, ∑ w, xB u * xB v * xB w * gapMat CB u v * gapMat CB v w * gapMat CB w u := by
      rw [← hsumB, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [hsum_AB]; have hza : ∑ j ∈ A, ∑ k, x (eB u).1 * x j * x k *
          gapMat C (eB u).1 j * gapMat C j k * gapMat C k (eB u).1 = 0 :=
        Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => by
          rw [hG0' (eB u).1 (eB u).2 j hj]; ring
      rw [hza, zero_add, ← hsumB, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [hsum_AB]; have hzc : ∑ k ∈ A, x (eB u).1 * x (eB v).1 * x k *
          gapMat C (eB u).1 (eB v).1 * gapMat C (eB v).1 k * gapMat C k (eB u).1 = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hG0' (eB v).1 (eB v).2 k hk]; ring
      rw [hzc, zero_add, ← hsumB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        have hqx : x (eB u).1 * x (eB v).1 * x (eB w).1 = q ^ 3 * (xB u * xB v * xB w) := by
          dsimp only [xB]; field_simp [ne_of_gt hq]; exact (mul_div_cancel_right₀ _ (ne_of_gt hq)).symm
        have hG1 : gapMat CB u v = gapMat C (eB u).1 (eB v).1 := rfl
        have hG2 : gapMat CB v w = gapMat C (eB v).1 (eB w).1 := rfl
        have hG3 : gapMat CB w u = gapMat C (eB w).1 (eB u).1 := rfl
        rw [hG1, hG2, hG3, hqx]; ring
    linarith
  have hSout_split : SOut C x = p ^ 3 * SOut CA xA + q ^ 3 * SOut CB xB + S_BA + S_AB := by
    have hrew : ∀ {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ),
        SOut D y = ∑ z, ∑ i, ∑ j, y z * y i * y j * gapMat D i j * D z i * D z j := fun D y => by
      unfold SOut commonInMat
      calc ∑ i, ∑ j, y i * y j * gapMat D i j * ∑ z, y z * D z i * D z j
          = ∑ i, ∑ z, ∑ j, y z * y i * y j * gapMat D i j * D z i * D z j :=
              Finset.sum_congr rfl fun i _ => by
                rw [show ∑ j, y i * y j * gapMat D i j * ∑ z, y z * D z i * D z j =
                  ∑ j, ∑ z, y z * y i * y j * gapMat D i j * D z i * D z j from
                  Finset.sum_congr rfl fun j _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
                exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hrew C x, hrew CA xA, hrew CB xB, hsum_AB]
    have hinner : ∀ z : Fin n,
        ∑ i, ∑ j, x z * x i * x j * gapMat C i j * C z i * C z j =
        (∑ i ∈ A, ∑ j ∈ A, x z * x i * x j * gapMat C i j * C z i * C z j) +
        (∑ i ∈ B, ∑ j ∈ B, x z * x i * x j * gapMat C i j * C z i * C z j) := fun z => by
      rw [hsum_AB]; congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsum_AB]
        have hz : ∑ j ∈ B, x z * x i * x j * gapMat C i j * C z i * C z j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hG0 i hi j hj]; ring
        rw [hz, add_zero]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsum_AB]
        have hz : ∑ j ∈ A, x z * x i * x j * gapMat C i j * C z i * C z j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hG0' i hi j hj]; ring
        rw [hz, zero_add]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hAA : ∑ z ∈ A, ∑ i ∈ A, ∑ j ∈ A, x z * x i * x j * gapMat C i j * C z i * C z j =
        p ^ 3 * ∑ u, ∑ v, ∑ w, xA u * xA v * xA w * gapMat CA v w * CA u v * CA u w := by
      rw [← hsumA, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hsumA, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hsumA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        have hpx : x (eA u).1 * x (eA v).1 * x (eA w).1 = p ^ 3 * (xA u * xA v * xA w) := by
          dsimp only [xA]; field_simp [ne_of_gt hp]; exact (mul_div_cancel_right₀ _ (ne_of_gt hp)).symm
        have hG1 : gapMat CA v w = gapMat C (eA v).1 (eA w).1 := rfl
        have hC1 : CA u v = C (eA u).1 (eA v).1 := rfl
        have hC2 : CA u w = C (eA u).1 (eA w).1 := rfl
        rw [hG1, hC1, hC2, hpx]; ring
    have hBB : ∑ z ∈ B, ∑ i ∈ B, ∑ j ∈ B, x z * x i * x j * gapMat C i j * C z i * C z j =
        q ^ 3 * ∑ u, ∑ v, ∑ w, xB u * xB v * xB w * gapMat CB v w * CB u v * CB u w := by
      rw [← hsumB, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hsumB, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hsumB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        have hqx : x (eB u).1 * x (eB v).1 * x (eB w).1 = q ^ 3 * (xB u * xB v * xB w) := by
          dsimp only [xB]; field_simp [ne_of_gt hq]; exact (mul_div_cancel_right₀ _ (ne_of_gt hq)).symm
        have hG1 : gapMat CB v w = gapMat C (eB v).1 (eB w).1 := rfl
        have hC1 : CB u v = C (eB u).1 (eB v).1 := rfl
        have hC2 : CB u w = C (eB u).1 (eB w).1 := rfl
        rw [hG1, hC1, hC2, hqx]; ring
    dsimp [S_BA, S_AB]; linarith
  have h1 := (unequalized_hodge_identity h).1
  have h2 := (unequalized_hodge_identity hSKA).1
  have h3 := (unequalized_hodge_identity hSKB).1
  rw [h1, h2, h3, hSout_split, hvar_split, hZ_split]; ring

/-- **Universal Upgrade D3 (`Neon #2 Thm R2-2(3)` — Unconditional Isolated-Dust Closure):**
    If `B` consists of isolated vertices in `G` (`∀ i ∈ B, ∀ j, gapMat C i j = 0`),
    `meanGap C x ≤ 1/3`, and either `1/3 < meanGap CA xA` or `p ≤ 2/3`, then
    `0 ≤ unequalizedPhi C x` holds **unconditionally** (zero `hLeast`!). -/
theorem unequalized_isolated_dust_closure {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (h : SoftKernel C x)
    (A B : Finset (Fin n)) (hdisj : Disjoint A B) (hpart : A ∪ B = Finset.univ)
    (hp : 0 < ∑ i ∈ A, x i) (hq : 0 < ∑ i ∈ B, x i)
    (hB_iso : ∀ j ∈ B, ∀ i : Fin n, gapMat C j i = 0)
    (hg_le : meanGap C x ≤ 1 / 3)
    (hcase : (let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
              1 / 3 < meanGap (Matrix.of fun u v => C (eA u).1 (eA v).1)
                (fun u => x (eA u).1 / ∑ i ∈ A, x i)) ∨ ∑ i ∈ A, x i ≤ 2 / 3) :
    0 ≤ unequalizedPhi C x := by
  set p := ∑ i ∈ A, x i
  set q := ∑ i ∈ B, x i
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let CA : Matrix (Fin A.card) (Fin A.card) ℝ := Matrix.of fun u v => C (eA u).1 (eA v).1
  let CB : Matrix (Fin B.card) (Fin B.card) ℝ := Matrix.of fun u v => C (eB u).1 (eB v).1
  let xA : Fin A.card → ℝ := fun u => x (eA u).1 / p
  let xB : Fin B.card → ℝ := fun u => x (eB u).1 / q
  have hG0 : ∀ i ∈ A, ∀ j ∈ B, gapMat C i j = 0 := fun i _ j hj => by
    rw [gapMat_symm C j i]; exact hB_iso j hj i
  have hdec := unequalized_disconnected_gap_decomp h A B hdisj hpart hp hq hG0
  have hpq : p + q = 1 := by rw [← Finset.sum_union hdisj, hpart]; exact h.x_sum
  have hSKA : SoftKernel CA xA :=
    { x_nonneg := fun u => div_nonneg (h.x_nonneg _) (le_of_lt hp)
      x_sum := by
        dsimp [xA]; rw [← Finset.sum_div, Equiv.sum_comp eA (fun s : A => x s.1), Finset.sum_coe_sort]
        exact div_self (ne_of_gt hp)
      C_nonneg := fun _ _ => h.C_nonneg _ _
      pair_le_one := fun _ _ => h.pair_le_one _ _ }
  have hSKB : SoftKernel CB xB :=
    { x_nonneg := fun u => div_nonneg (h.x_nonneg _) (le_of_lt hq)
      x_sum := by
        dsimp [xB]; rw [← Finset.sum_div, Equiv.sum_comp eB (fun s : B => x s.1), Finset.sum_coe_sort]
        exact div_self (ne_of_gt hq)
      C_nonneg := fun _ _ => h.C_nonneg _ _
      pair_le_one := fun _ _ => h.pair_le_one _ _ }
  have hGB0 : ∀ u v : Fin B.card, gapMat CB u v = 0 := fun u v => hB_iso (eB u).1 (eB u).2 (eB v).1
  have hgB0 : meanGap CB xB = 0 := by
    unfold meanGap gapDeg
    exact Finset.sum_eq_zero fun u _ => by rw [Finset.sum_eq_zero fun v _ => by rw [hGB0, zero_mul], mul_zero]
  have hΦB0 : unequalizedPhi CB xB = 0 := by
    have h1 := (unequalized_hodge_identity hSKB).1
    have h2 : SOut CB xB = 0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
      rw [hGB0]; ring
    have h3 : gapVar CB xB = 0 := by
      unfold gapVar; rw [hgB0]
      exact Finset.sum_eq_zero fun u _ => by
        rw [show gapDeg CB xB u = 0 from Finset.sum_eq_zero fun v _ => by rw [hGB0, zero_mul]]; ring
    have h4 : gapTriple CB xB = 0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
      Finset.sum_eq_zero fun w _ => by rw [hGB0]; ring
    linarith
  have hSAB0 : ∑ z ∈ A, ∑ i ∈ B, ∑ j ∈ B, x z * x i * x j * gapMat C i j * C z i * C z j = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
      rw [hB_iso i hi j]; ring
  have hSBA_nn : 0 ≤ ∑ z ∈ B, ∑ i ∈ A, ∑ j ∈ A, x z * x i * x j * gapMat C i j * C z i * C z j :=
    Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg z) (h.x_nonneg i))
        (h.x_nonneg j)) (gapMat_nonneg h i j)) (h.C_nonneg z i)) (h.C_nonneg z j)
  have hbase : p ^ 3 * (unequalizedPhi CA xA + 3 * q * meanGap CA xA ^ 2) ≤ unequalizedPhi C x := by
    rw [hdec, hgB0, hΦB0, hSAB0]; nlinarith
  rcases hcase with hgA_gt | hp_le
  · by_cases hp23 : p ≤ 2 / 3
    · have hΦA_lb : -meanGap CA xA ^ 2 ≤ unequalizedPhi CA xA := by
        have h1 := (unequalized_hodge_identity hSKA).1
        have h2 := gap_triple_le_meanGap_sq_add_gapVar hSKA
        have hSout_nn : 0 ≤ SOut CA xA := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hSKA.x_nonneg i) (hSKA.x_nonneg j)) (gapMat_nonneg hSKA i j))
            (by dsimp only [commonInMat, Matrix.of_apply]
                exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hSKA.x_nonneg k) (hSKA.C_nonneg k i)) (hSKA.C_nonneg k j))
        linarith [h1, h2, hSout_nn, gapVar_nonneg hSKA]
      have : 0 ≤ p ^ 3 * (unequalizedPhi CA xA + 3 * q * meanGap CA xA ^ 2) :=
        mul_nonneg (pow_nonneg (le_of_lt hp) 3) (by nlinarith [sq_nonneg (meanGap CA xA)])
      linarith
    · push Not at hp23
      have hmg : meanGap C x = p ^ 2 * meanGap CA xA := by
        have hsumA : ∀ (f : Fin n → ℝ), ∑ u : Fin A.card, f (eA u).1 = ∑ i ∈ A, f i := fun f => by
          rw [Equiv.sum_comp eA (fun s : A => f s.1), Finset.sum_coe_sort]
        have hdA : ∀ u : Fin A.card, gapDeg C x (eA u).1 = p * gapDeg CA xA u := fun u => by
          unfold gapDeg; rw [← hpart, Finset.sum_union hdisj]
          have hzB : ∑ j ∈ B, gapMat C (eA u).1 j * x j = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hG0 (eA u).1 (eA u).2 j hj, zero_mul]
          rw [hzB, add_zero, ← hsumA, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by
            have hp_inv : p * p⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
            dsimp [CA, xA, gapMat]; simp only [div_eq_mul_inv]; ring_nf; simp only [mul_assoc, hp_inv, mul_one]
        unfold meanGap; rw [← hpart, Finset.sum_union hdisj]
        have hzB : ∑ j ∈ B, x j * gapDeg C x j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [show gapDeg C x j = 0 from Finset.sum_eq_zero fun i _ => by rw [hB_iso j hj i, zero_mul], mul_zero]
        rw [hzB, add_zero, ← hsumA, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [hdA u]; dsimp [xA]; field_simp [ne_of_gt hp]
      have hp2g : p ^ 2 * meanGap CA xA ≤ 1 / 3 := by linarith
      have hΦA_lb : -(3 * meanGap CA xA - 1) ^ 2 / 4 ≤ unequalizedPhi CA xA := by
        unfold unequalizedPhi
        have hm := meanGap_eq_one_sub_two_meanScore hSKA
        have ht_nn : 0 ≤ tracePow CA xA 3 := tracePow_nonneg hSKA 3
        have hv_nn : 0 ≤ outScoreVar CA xA := Finset.sum_nonneg fun i _ =>
          mul_nonneg (hSKA.x_nonneg i) (sq_nonneg _)
        have hsq : (3 * meanScore CA xA - 1) ^ 2 = (3 * meanGap CA xA - 1) ^ 2 / 4 := by
          rw [show meanScore CA xA = (1 - meanGap CA xA) / 2 by linarith]; ring
        linarith
      have hrat : 3 * meanGap CA xA - 1 ≤ 3 * meanGap CA xA * (1 - p ^ 2) := by linarith
      have hpos_h : 0 ≤ 4 - 3 * (1 - p) * (1 + p) ^ 2 := by
        have hp_le1 : p ≤ 1 := by linarith
        nlinarith [sq_nonneg (p - 1 / 3)]
      have hmid : 0 ≤ 3 * q * meanGap CA xA ^ 2 - (3 * meanGap CA xA - 1) ^ 2 / 4 := by
        have hsq_le : (3 * meanGap CA xA - 1) ^ 2 ≤ (3 * meanGap CA xA * (1 - p ^ 2)) ^ 2 := by nlinarith
        have hfac : 3 * q * meanGap CA xA ^ 2 - (3 * meanGap CA xA * (1 - p ^ 2)) ^ 2 / 4 =
            (3 / 4) * (1 - p) * meanGap CA xA ^ 2 * (4 - 3 * (1 - p) * (1 + p) ^ 2) := by
          rw [show q = 1 - p by linarith]; ring
        have : 0 ≤ (3 / 4) * (1 - p) * meanGap CA xA ^ 2 * (4 - 3 * (1 - p) * (1 + p) ^ 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) hpos_h
        linarith
      have : 0 ≤ p ^ 3 * (unequalizedPhi CA xA + 3 * q * meanGap CA xA ^ 2) :=
        mul_nonneg (pow_nonneg (le_of_lt hp) 3) (by linarith)
      linarith
  · have hΦA_lb : -meanGap CA xA ^ 2 ≤ unequalizedPhi CA xA := by
      have h1 := (unequalized_hodge_identity hSKA).1
      have h2 := gap_triple_le_meanGap_sq_add_gapVar hSKA
      have hSout_nn : 0 ≤ SOut CA xA := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hSKA.x_nonneg i) (hSKA.x_nonneg j)) (gapMat_nonneg hSKA i j))
          (by dsimp only [commonInMat, Matrix.of_apply]
              exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hSKA.x_nonneg k) (hSKA.C_nonneg k i)) (hSKA.C_nonneg k j))
      linarith [h1, h2, hSout_nn, gapVar_nonneg hSKA]
    have : 0 ≤ p ^ 3 * (unequalizedPhi CA xA + 3 * q * meanGap CA xA ^ 2) :=
      mul_nonneg (pow_nonneg (le_of_lt hp) 3) (by nlinarith [sq_nonneg (meanGap CA xA)])
    linarith

/-- **Universal Upgrade D4 (`Neon #2 Thm R2-4(5)` — Irregular Triangle-Degree Closure):**
    Strictly upgrades `frontier_max_gap_quarter`: if every gap triangle `(u, v, w)` with
    `0 < x u * x v * x w * G u v * G v w * G w u` obeys
    `d u + d v + d w + max (q u v) (max (q v w) (q w u)) ≤ 1`, then `SharpCubicHolds C x a`! -/
theorem irregular_triangle_degree_sharp_cubic {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (heq : RowEqualized C x a)
    (htri : ∀ u v w : Fin n, 0 < x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u →
      gapDeg C x u + gapDeg C x v + gapDeg C x w +
        max (commonGapMat (gapMat C) x u v)
          (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) ≤ 1) :
    SharpCubicHolds C x a := by
  by_cases ha : 3 * a - 1 ≤ 0
  · unfold SharpCubicHolds; rw [max_eq_left ha, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (tracePow_nonneg h 3)
  · push Not at ha
    have hbd := universal_canonical_triangle_packing_bound h heq
    have hcg_nn : ∀ u v, 0 ≤ commonGapMat (gapMat C) x u v := fun u v => by
      dsimp only [commonGapMat, Matrix.of_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (h.x_nonneg k) (gapMat_nonneg h u k))
        (gapMat_nonneg h v k)
    have hsum_nn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        x u * x v * x w *
          (let q1 := commonGapMat (gapMat C) x u v
           let q2 := commonGapMat (gapMat C) x v w
           let q3 := commonGapMat (gapMat C) x w u
           let qm := max q1 (max q2 q3)
           if qm = 0 then 0 else
             gapMat C u v * gapMat C v w * gapMat C w u *
             ((1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) + q1 + q2 + q3 -
               (∑ z, x z * gapMat C z u * gapMat C z v * gapMat C z w) - 2 * qm) / (2 * qm)) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => by
        dsimp only
        split_ifs with h0
        · rw [mul_zero]
        · set q1 := commonGapMat (gapMat C) x u v
          set q2 := commonGapMat (gapMat C) x v w
          set q3 := commonGapMat (gapMat C) x w u
          set qm := max q1 (max q2 q3)
          set k4 := ∑ z : Fin n, x z * gapMat C z u * gapMat C z v * gapMat C z w
          have htri_nn : 0 ≤ x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (h.x_nonneg u) (h.x_nonneg v)) (h.x_nonneg w)) (gapMat_nonneg h u v))
              (gapMat_nonneg h v w)) (gapMat_nonneg h w u)
          by_cases ht : 0 < x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u
          · have hdeg := htri u v w ht
            have hk1 : k4 ≤ q1 := Finset.sum_le_sum fun z _ => by
              have hle := gapMat_le_one h z w
              have hnn : 0 ≤ x z * gapMat C z u * gapMat C z v :=
                mul_nonneg (mul_nonneg (h.x_nonneg z) (gapMat_nonneg h z u)) (gapMat_nonneg h z v)
              calc x z * gapMat C z u * gapMat C z v * gapMat C z w
                  ≤ x z * gapMat C z u * gapMat C z v * 1 := mul_le_mul_of_nonneg_left hle hnn
                _ = x z * gapMat C u z * gapMat C v z := by rw [mul_one, gapMat_symm C u z, gapMat_symm C v z]
            have hk2 : k4 ≤ q2 := Finset.sum_le_sum fun z _ => by
              have hle := gapMat_le_one h z u
              have hnn : 0 ≤ x z * gapMat C z v * gapMat C z w :=
                mul_nonneg (mul_nonneg (h.x_nonneg z) (gapMat_nonneg h z v)) (gapMat_nonneg h z w)
              calc x z * gapMat C z u * gapMat C z v * gapMat C z w
                  = (x z * gapMat C z v * gapMat C z w) * gapMat C z u := by ring
                _ ≤ (x z * gapMat C z v * gapMat C z w) * 1 := mul_le_mul_of_nonneg_left hle hnn
                _ = x z * gapMat C v z * gapMat C w z := by rw [mul_one, gapMat_symm C v z, gapMat_symm C w z]
            have hk3 : k4 ≤ q3 := Finset.sum_le_sum fun z _ => by
              have hle := gapMat_le_one h z v
              have hnn : 0 ≤ x z * gapMat C z w * gapMat C z u :=
                mul_nonneg (mul_nonneg (h.x_nonneg z) (gapMat_nonneg h z w)) (gapMat_nonneg h z u)
              calc x z * gapMat C z u * gapMat C z v * gapMat C z w
                  = (x z * gapMat C z w * gapMat C z u) * gapMat C z v := by ring
                _ ≤ (x z * gapMat C z w * gapMat C z u) * 1 := mul_le_mul_of_nonneg_left hle hnn
                _ = x z * gapMat C w z * gapMat C u z := by rw [mul_one, gapMat_symm C w z, gapMat_symm C u z]
            have hq_lb : qm ≤ q1 + q2 + q3 - k4 := by
              have h1 := hcg_nn u v; have h2 := hcg_nn v w; have h3 := hcg_nn w u
              rcases max_choice q1 (max q2 q3) with heq1 | heq1
              · rw [show qm = q1 from heq1]; linarith
              · rcases max_choice q2 q3 with heq2 | heq2
                · rw [show qm = q2 from heq1.trans heq2]; linarith
                · rw [show qm = q3 from heq1.trans heq2]; linarith
            have hqm_pos : 0 < qm := lt_of_le_of_ne (le_trans (hcg_nn u v) (le_max_left _ _)) (Ne.symm h0)
            have hx_nn : 0 ≤ x u * x v * x w :=
              mul_nonneg (mul_nonneg (h.x_nonneg u) (h.x_nonneg v)) (h.x_nonneg w)
            have hg_nn : 0 ≤ gapMat C u v * gapMat C v w * gapMat C w u :=
              mul_nonneg (mul_nonneg (gapMat_nonneg h u v) (gapMat_nonneg h v w)) (gapMat_nonneg h w u)
            exact mul_nonneg hx_nn (div_nonneg (mul_nonneg hg_nn (by linarith)) (by linarith))
          · have htz : x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u = 0 :=
              le_antisymm (le_of_not_gt ht) htri_nn
            have : x u * x v * x w * (gapMat C u v * gapMat C v w * gapMat C w u *
                ((1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) + q1 + q2 + q3 - k4 - 2 * qm) / (2 * qm)) =
              (x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u) *
                (((1 - gapDeg C x u - gapDeg C x v - gapDeg C x w) + q1 + q2 + q3 - k4 - 2 * qm) / (2 * qm)) := by ring
            rw [this, htz, zero_mul]
    unfold SharpCubicHolds; rw [max_eq_right (le_of_lt ha)]
    linarith [hbd, hsum_nn, gapVar_nonneg h]

/-- **Universal Upgrade D5 (`Neon #2 Thm R2-5(1)` — Odd-`W`-Cycle Frustration Lemma):**
    For every `m ≥ 1` and `s : Fin (2*m + 1) → ℝ` with `∀ r, |s r| ≤ 1`:
    `∑ r, |s r - s (r - 1)| ≤ 4 * m`. -/
theorem odd_w_cycle_frustration {m : ℕ} (_hm : 1 ≤ m)
    (s : Fin (2 * m + 1) → ℝ) (hs : ∀ r : Fin (2 * m + 1), |s r| ≤ 1) :
    ∑ r : Fin (2 * m + 1), |s r - s (r - 1)| ≤ 4 * (m : ℝ) := by
  let t (r : Fin (2 * m + 1)) : ℝ := s r - s (r - 1)
  have ht_sum : ∑ r : Fin (2 * m + 1), t r = 0 := by
    dsimp [t]; rw [Finset.sum_sub_distrib]
    have hsh : ∑ r : Fin (2 * m + 1), s (r - 1) = ∑ r : Fin (2 * m + 1), s r :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin (2 * m + 1))) s
    rw [hsh, sub_self]
  have ht_bnd : ∀ r : Fin (2 * m + 1), |t r| ≤ 2 := fun r =>
    le_trans (abs_sub (s r) (s (r - 1))) (by linarith [hs r, hs (r - 1)])
  let Pos := Finset.univ.filter fun r : Fin (2 * m + 1) => 0 < t r
  let Neg := Finset.univ.filter fun r : Fin (2 * m + 1) => t r < 0
  have hpos_eq_neg : ∑ r ∈ Pos, t r = ∑ r ∈ Neg, (-t r) := by
    have hsplit : ∑ r : Fin (2 * m + 1), t r = ∑ r ∈ Pos, t r + ∑ r ∈ Neg, t r := by
      have hsub : ∑ r ∈ Pos ∪ Neg, t r = ∑ r : Fin (2 * m + 1), t r :=
        Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => by
          simp only [Finset.mem_union, Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_lt] at hnot
          exact le_antisymm hnot.1 hnot.2
      rw [← hsub, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 => by
        simp only [Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith)]
    rw [ht_sum] at hsplit; simp only [Finset.sum_neg_distrib]; linarith
  have habs_eq : ∑ r : Fin (2 * m + 1), |t r| = 2 * ∑ r ∈ Pos, t r := by
    have hsplit : ∑ r : Fin (2 * m + 1), |t r| = ∑ r ∈ Pos, |t r| + ∑ r ∈ Neg, |t r| := by
      have hsub : ∑ r ∈ Pos ∪ Neg, |t r| = ∑ r : Fin (2 * m + 1), |t r| :=
        Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => by
          simp only [Finset.mem_union, Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_lt] at hnot
          rw [le_antisymm hnot.1 hnot.2, abs_zero]
      rw [← hsub, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 => by
        simp only [Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith)]
    have h1 : ∑ r ∈ Pos, |t r| = ∑ r ∈ Pos, t r :=
      Finset.sum_congr rfl fun r hr => abs_of_pos (Finset.mem_filter.mp hr).2
    have h2 : ∑ r ∈ Neg, |t r| = ∑ r ∈ Neg, (-t r) :=
      Finset.sum_congr rfl fun r hr => abs_of_neg (Finset.mem_filter.mp hr).2
    rw [hsplit, h1, h2, ← hpos_eq_neg]; ring
  have hdisj : Disjoint Pos Neg := Finset.disjoint_left.mpr fun r h1 h2 => by
    simp only [Pos, Neg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
  have hcard_sum : Pos.card + Neg.card ≤ 2 * m + 1 := by
    have := Finset.card_le_univ (Pos ∪ Neg)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this; exact this
  have hmin_card : Pos.card ≤ m ∨ Neg.card ≤ m := by omega
  rcases hmin_card with hp | hn
  · have hsum_le : ∑ r ∈ Pos, t r ≤ 2 * (Pos.card : ℝ) := by
      calc ∑ r ∈ Pos, t r ≤ ∑ _r ∈ Pos, (2 : ℝ) :=
              Finset.sum_le_sum fun r _ => (abs_le.mp (ht_bnd r)).2
        _ = 2 * (Pos.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hc : (Pos.card : ℝ) ≤ m := by exact_mod_cast hp
    linarith [habs_eq, hsum_le, hc]
  · have hsum_le : ∑ r ∈ Neg, (-t r) ≤ 2 * (Neg.card : ℝ) := by
      calc ∑ r ∈ Neg, (-t r) ≤ ∑ _r ∈ Neg, (2 : ℝ) :=
              Finset.sum_le_sum fun r _ => by linarith [(abs_le.mp (ht_bnd r)).1]
        _ = 2 * (Neg.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hc : (Neg.card : ℝ) ≤ m := by exact_mod_cast hn
    linarith [habs_eq, hpos_eq_neg, hsum_le, hc]

/-- **Universal Upgrade D6 (`Neon #2 Thm R2-5(2)` — 4-Vertex Coupled Eclipse-Matching Identity):**
    Exact 4-vertex coupled skew-symmetry factorization + same-sign lower bound. -/
theorem four_vertex_coupled_eclipse_identity (u1z u1y u2z u2y : ℝ)
    (h1z : |u1z| ≤ 1) (h1y : |u1y| ≤ 1) (h2z : |u2z| ≤ 1) :
    ((1 + u1z * u1y) + (1 + u2z * u2y) + (1 + (-u1z) * (-u2z)) + (1 + (-u1y) * (-u2y)) =
      4 + (u1z + u2y) * (u1y + u2z)) ∧
    (2 ≤ (1 + u1z * u1y) + (1 + u2z * u1y) + (1 + u1z * u2z)) := by
  refine ⟨by ring, ?_⟩
  have hlt := scalar_linkTri_nonneg h1z h2z h1y
  linarith

/-- **Open-Goal Bridge B'' (Ultra-Tight Equalized Sharp Cubic Residual Wall — §5.4):**
    Strictly sharpens `sharp_cubic_equalized_residual_implies_literal_CH3` by additionally
    exposing:
    - **`hGapCap : ∀ i, gapDeg C x i ≤ (1 + meanGap C x) / 2`** (`Neon #1 Thm 26(1)`),
    - **`hHeavyTri`** (negation of `irregular_triangle_degree_sharp_cubic`, strictly stronger than `hNotQuarter`!),
    - **`hDenseCoreNeg : ¬DenseCoreUnifiedNonneg C x`** (negation of `dense_core_sos_unified_bound`!). -/
theorem sharp_cubic_equalized_residual_s54_implies_literal_CH3
    (hres : ∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → IsHalfDiag C → RowEqualized C x a →
      (∀ i : Fin n, 0 < x i) → (∀ i : Fin n, x i < 2 * a) →
      (∀ i : Fin n, gapDeg C x i ≤ (1 + meanGap C x) / 2) →
      1 / 3 < a → a < (9 - Real.sqrt 33) / 8 →
      (∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
        SoftKernel C' x' → IsHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a') →
      (∃ i : Fin n, 1 / 4 < gapDeg C x i) →
      (∃ u v w : Fin n, 0 < x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u ∧
        1 < gapDeg C x u + gapDeg C x v + gapDeg C x w +
          max (commonGapMat (gapMat C) x u v)
            (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u))) →
      ¬(Matrix.diagonal (fun i => Real.sqrt (x i)) * gapMat C *
        Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef →
      0 < gapTriple C x →
      3 * gapVar C x < gapTriple C x →
      (¬∀ i j : Fin n, C i j = C j i) →
      thm21Bound C x < 0 →
      thm24Bound C x < 0 →
      ¬DenseCoreUnifiedNonneg C x →
      SharpCubicHolds C x a) :
    LiteralCH3 := by
  refine sharp_cubic_equalized_residual_implies_literal_CH3 ?_
  intro n hn C x a hSK hHalf heq hxpos hx_max hlo hhi hLeast
    hNotQ hNotP hPosZ hLowVar hNotSym h21 h24
  have hs5 : (5 : ℝ) < Real.sqrt 33 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  by_contra hFail
  have hlt_SC : 2 * tracePow C x 3 - (3 * a - 1) ^ 2 < 0 := by
    unfold SharpCubicHolds at hFail
    rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)] at hFail; linarith
  have hGapCap := feasible_gap_deg_le_half_one_add_meanGap hSK heq
  have hHeavyTri : ∃ u v w : Fin n, 0 < x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u ∧
      1 < gapDeg C x u + gapDeg C x v + gapDeg C x w +
        max (commonGapMat (gapMat C) x u v)
          (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u)) := by
    by_contra hle; push Not at hle
    exact hFail (irregular_triangle_degree_sharp_cubic hSK heq hle)
  have hDCNeg : ¬DenseCoreUnifiedNonneg C x := by
    rintro ⟨k, S, α, τ, hdisj, hα_nn, hα_cap, hτ_nn, hτ_cyc, hτ_sym, hφ_le, hnn⟩
    have hbd := dense_core_sos_unified_bound hSK hHalf heq S hdisj α hα_nn hα_cap τ hτ_nn hτ_cyc hτ_sym hφ_le
    linarith [hbd, hnn, hlt_SC]
  exact hFail (hres n hn C x a hSK hHalf heq hxpos hx_max hGapCap hlo hhi hLeast
    hNotQ hHeavyTri hNotP hPosZ hLowVar hNotSym h21 h24 hDCNeg)

/-! ==========================================================================
    §5.5. Exact `ψ_CX` Quadratic Form, Gershgorin `Z ≤ 2σ²` Closure,
          Weighted Simplicial Bochner–Weitzenböck Identity (`Neon #1 Thm 45`),
          and Exact `q = 3 ↔ q = 4` Coupling (`Neon #1 Thm 40`)
    *(Note: Pure vector-relaxed `VSG`/`VSG-CX` without the 2-coboundary floor
     was falsified at `n = 992` by Barrier 13 in Neon #1 Round 10; only the
     100%-true theorems and exact Bochner–Weitzenböck identity appear below.)*
    ========================================================================== -/

/-- Colab's unequalized 2-term trace functional `Ψ_CX(C, x)` (`Neon #2 Thm R5-1(4)`). -/
noncomputable def psiCX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  meanGap C x * (1 - 2 * meanGap C x) + SOut C x -
    2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * C i j * C j k * gapMat C k i

/-- Symmetrized partner `Ψ_CX^sym(C, x) = (3/2)(S_out + S_in) + 2σ² - Z`. -/
noncomputable def psiCXSym {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (3 / 2) * (SOut C x + SIn C x) + 2 * gapVar C x - gapTriple C x

/-- Pure-graph symmetric gap kernel `(G, x)` (no orientation matrix `C`!). -/
structure IsGapKernel {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop where
  symm : ∀ i j : Fin n, G j i = G i j
  nonneg : ∀ i j : Fin n, 0 ≤ G i j
  le_one : ∀ i j : Fin n, G i j ≤ 1
  diag_zero : ∀ i : Fin n, G i i = 0
  x_nonneg : ∀ i : Fin n, 0 ≤ x i
  x_sum : ∑ i : Fin n, x i = 1

/-- Pure-graph gap degree `d_i = (Gx)_i`. -/
def gapDegG {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, G i j * x j

/-- Pure-graph mean gap `g = xᵀ G x`. -/
def meanGapG {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * gapDegG G x i

/-- Pure-graph gap variance `σ² = ∑ x_i (d_i - g)²`. -/
def gapVarG {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * (gapDegG G x i - meanGapG G x) ^ 2

/-- Pure-graph gap triangle density `Z = ∑ x_i x_j x_k G_ij G_jk G_ki`. -/
def gapTripleG {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    x i * x j * x k * G i j * G j k * G k i

/-- Off-diagonal complement kernel `Woff i j = if i = j then 0 else 1 - G i j`. -/
noncomputable def Woff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else 1 - G i j

/-- Pure-graph dual SDP certificate `VSG` (symmetric, no irregular linear term). -/
def VSGDualHolds {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ d : Fin n → Fin n → ℝ,
    (∀ i j : Fin n, 0 ≤ d i j) ∧
    (∀ u : Fin n → Fin n → ℝ, (∀ i j : Fin n, u j i = -u i j) →
      -∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * u k i * u k j ≤
        (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, d i j * u i j ^ 2) ∧
    (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, d i j ≤
      meanGapG G x * (1 - 2 * meanGapG G x) + (2 / 3) * gapVarG G x - (1 / 3) * gapTripleG G x

/-- Helper: exact pure-graph expansion `∑ k i j, x_k x_i x_j G_ij W_ki W_kj = g(1 - 2g) - 2σ² + Z`. -/
lemma trWWG_eq {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) :
    ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) =
    meanGapG G x * (1 - 2 * meanGapG G x) - 2 * gapVarG G x + gapTripleG G x := by
  have hvar : gapVarG G x = (∑ i : Fin n, x i * gapDegG G x i ^ 2) - meanGapG G x ^ 2 := by
    unfold gapVarG
    have hpt : ∀ i, x i * (gapDegG G x i - meanGapG G x) ^ 2 =
        x i * gapDegG G x i ^ 2 - 2 * meanGapG G x * (x i * gapDegG G x i) +
          meanGapG G x ^ 2 * x i := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hm : ∑ i : Fin n, x i * gapDegG G x i = meanGapG G x := rfl
    rw [hm, hG.x_sum]; ring
  have h1 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j = meanGapG G x := by
    calc _ = (∑ k, x k) * ∑ i, x i * ∑ j, G i j * x j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = meanGapG G x := by rw [hG.x_sum, one_mul]; rfl
  have h2 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * G k i =
      ∑ i : Fin n, x i * gapDegG G x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold gapDegG
    calc ∑ k : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * G k i
        = ∑ k : Fin n, (x i * (G i k * x k)) * ∑ j : Fin n, G i j * x j :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hG.symm i k]; ring
      _ = (x i * ∑ k : Fin n, G i k * x k) * ∑ j : Fin n, G i j * x j := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = x i * (∑ j : Fin n, G i j * x j) ^ 2 := by ring
  have h3 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * G k j =
      ∑ i : Fin n, x i * gapDegG G x i ^ 2 := by
    have hsw : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * G k j =
        ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, x k * x j * x i * G j i * G k j :=
      Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by rw [hG.symm i j]; ring
    rw [hsw]; exact h2
  have h4 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * G k i * G k j =
      gapTripleG G x := by
    unfold gapTripleG
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hG.symm j k]; ring
  have hexp : ∀ k i j : Fin n,
      x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) =
      x k * x i * x j * G i j - x k * x i * x j * G i j * G k i -
      x k * x i * x j * G i j * G k j + x k * x i * x j * G i j * G k i * G k j := fun _ _ _ => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4, hvar]; ring

/-- Helper: `SoftKernel` + `IsHalfDiag` gives `IsGapKernel (gapMat C) x`. -/
private lemma isGapKernel_of_softKernel {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) : IsGapKernel (gapMat C) x :=
  { symm := gapMat_symm C
    nonneg := gapMat_nonneg h
    le_one := fun i j => by
      dsimp only [gapMat, Matrix.of_apply]; linarith [h.C_nonneg i j, h.C_nonneg j i]
    diag_zero := fun i => by
      dsimp only [gapMat, Matrix.of_apply]; linarith [hHalf i]
    x_nonneg := h.x_nonneg
    x_sum := h.x_sum }

/-- **Exact `W/U` Quadratic Identities for `ψ_CX^sym` and `ψ_CX` (`Neon #2 Thm R5-1(4) & R5-2(1)`):**
    For any `SoftKernel C x` with `IsHalfDiag C`:
    1. `psiCX C x = 2 * SOut C x + SIn C x + 2 * gapVar C x - gapTriple C x`.
    2. `(4/3) * psiCXSym C x = g(1 - 2g) + (2/3)σ² - (1/3)Z + ∑ k i j, x_k x_i x_j G_ij U_ki U_kj`.
    3. `(4/3) * psiCX C x = g(1 - 2g) + (2/3)σ² - (1/3)Z + ∑ k i j, x_k x_i x_j G_ij U_ki U_kj - (1/3) ∑ i j, x_i x_j U_ij (d_i - d_j)`. -/
theorem psiCX_WU_identities {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) :
    (psiCX C x = 2 * SOut C x + SIn C x + 2 * gapVar C x - gapTriple C x) ∧
    ((4 / 3 : ℝ) * psiCXSym C x =
      meanGap C x * (1 - 2 * meanGap C x) + (2 / 3) * gapVar C x - (1 / 3) * gapTriple C x -
      (-∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * gapMat C i j * skewFull C k i * skewFull C k j)) ∧
    ((4 / 3 : ℝ) * psiCX C x =
      meanGap C x * (1 - 2 * meanGap C x) + (2 / 3) * gapVar C x - (1 / 3) * gapTriple C x -
      (-∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * gapMat C i j * skewFull C k i * skewFull C k j) -
      (1 / 3) * ∑ i : Fin n, ∑ j : Fin n,
        x i * x j * skewFull C i j * (gapDeg C x i - gapDeg C x j)) := by
  have hG := isGapKernel_of_softKernel h hHalf
  have hWWG : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * gapMat C i j * (1 - gapMat C k i) * (1 - gapMat C k j) =
    meanGap C x * (1 - 2 * meanGap C x) - 2 * gapVar C x + gapTriple C x := trWWG_eq hG
  set S_UU := ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    x k * x i * x j * gapMat C i j * skewFull C k i * skewFull C k j
  -- Rewrite `SOut`, `SIn`, and `T_CCG` using `C = (W + U)/2`
  have hSOut_eq : SOut C x = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * gapMat C i j * C k i * C k j := by
    unfold SOut commonInMat
    calc ∑ i, ∑ j, x i * x j * gapMat C i j * Matrix.of (fun v w => ∑ k, x k * C k v * C k w) i j
        = ∑ i, ∑ k, ∑ j, x k * x i * x j * gapMat C i j * C k i * C k j :=
            Finset.sum_congr rfl fun i _ => by
              rw [show ∑ j, x i * x j * gapMat C i j *
                    Matrix.of (fun v w => ∑ k, x k * C k v * C k w) i j =
                  ∑ j, ∑ k, x k * x i * x j * gapMat C i j * C k i * C k j from
                Finset.sum_congr rfl fun _ _ => by
                  dsimp only [Matrix.of_apply]
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
              exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hSIn_eq : SIn C x = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * gapMat C i j * C i k * C j k := by
    unfold SIn commonOutMat
    calc ∑ i, ∑ j, x i * x j * gapMat C i j * Matrix.of (fun v w => ∑ k, x k * C v k * C w k) i j
        = ∑ i, ∑ k, ∑ j, x k * x i * x j * gapMat C i j * C i k * C j k :=
            Finset.sum_congr rfl fun i _ => by
              rw [show ∑ j, x i * x j * gapMat C i j *
                    Matrix.of (fun v w => ∑ k, x k * C v k * C w k) i j =
                  ∑ j, ∑ k, x k * x i * x j * gapMat C i j * C i k * C j k from
                Finset.sum_congr rfl fun _ _ => by
                  dsimp only [Matrix.of_apply]
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
              exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hTCCG_eq : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * C i j * C j k * gapMat C k i) =
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * gapMat C i j * C i k * C k j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [gapMat_symm C j i]; ring
  have hsum_pair : SOut C x + SIn C x =
      (1 / 2) * (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * gapMat C i j * (1 - gapMat C k i) * (1 - gapMat C k j) + S_UU) := by
    rw [hSOut_eq, hSIn_eq]; dsimp only [S_UU]
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          dsimp only [gapMat, skewFull, Matrix.of_apply]; ring
  have hTCCG_WU : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * gapMat C i j * C i k * C k j =
      (1 / 4) * (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * gapMat C i j * (1 - gapMat C k i) * (1 - gapMat C k j) - S_UU) := by
    have hsw : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x k * x i * x j * gapMat C i j * C i k * C k j =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x k * x i * x j * gapMat C i j * C j k * C k i :=
      Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by rw [gapMat_symm C j i]; ring
    have h2 : 2 * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x k * x i * x j * gapMat C i j * C i k * C k j =
        (1 / 2) * (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x k * x i * x j * gapMat C i j * (1 - gapMat C k i) * (1 - gapMat C k j) - S_UU) := by
      have hadd : 2 * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * C i k * C k j =
          ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * (C i k * C k j + C j k * C k i) := by
        calc _ = (∑ k, ∑ i, ∑ j, x k * x i * x j * gapMat C i j * C i k * C k j) +
                 (∑ k, ∑ i, ∑ j, x k * x i * x j * gapMat C i j * C j k * C k i) := by rw [← hsw]; ring
          _ = _ := by
                simp_rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
      rw [hadd, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            dsimp only [gapMat, skewFull, Matrix.of_apply]; ring
    linarith [h2]
  have hdiff_pair : SOut C x - SIn C x =
      -(1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
        x i * x j * skewFull C i j * (gapDeg C x i - gapDeg C x j) := by
    have hdiff_raw : SOut C x - SIn C x =
        ∑ k : Fin n, ∑ i : Fin n, x k * x i * skewFull C k i * gapDeg C x i := by
      rw [hSOut_eq, hSIn_eq]
      have hsub : (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * C k i * C k j) -
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * C i k * C j k) =
          (1 / 2) * (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j *
              ((1 - gapMat C k i) * skewFull C k j + (1 - gapMat C k j) * skewFull C k i)) := by
        rw [Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by
            dsimp only [gapMat, skewFull, Matrix.of_apply]; ring
      rw [hsub]
      have hsym_terms : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * ((1 - gapMat C k i) * skewFull C k j) =
          ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * ((1 - gapMat C k j) * skewFull C k i) :=
        Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by rw [gapMat_symm C j i]; ring
      have hadd_W : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x k * x i * x j * gapMat C i j * ((1 - gapMat C k j) * skewFull C k i) =
          ∑ k : Fin n, ∑ i : Fin n, x k * x i * skewFull C k i * gapDeg C x i := by
        -- Use `∑_j x_j G_ij (1 - G_kj) = d_i - ∑_j x_j G_ij G_kj` and skew-symmetry of `U_ki`!
        have hsym_GG : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * gapMat C k j * skewFull C k i = 0 := by
          have hneg : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              x k * x i * x j * gapMat C i j * gapMat C k j * skewFull C k i =
              -(∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              x k * x i * x j * gapMat C i j * gapMat C k j * skewFull C k i) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => by
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by
                  have hU : skewFull C i k = -skewFull C k i := by
                    dsimp only [skewFull, Matrix.of_apply]; ring
                  rw [hU]; ring
          linarith
        have hsplit : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              x k * x i * x j * gapMat C i j * ((1 - gapMat C k j) * skewFull C k i) =
            (∑ k : Fin n, ∑ i : Fin n, x k * x i * skewFull C k i * gapDeg C x i) -
            (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              x k * x i * x j * gapMat C i j * gapMat C k j * skewFull C k i) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          unfold gapDeg
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsplit, hsym_GG, sub_zero]
      have hsimp : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j *
              ((1 - gapMat C k i) * skewFull C k j + (1 - gapMat C k j) * skewFull C k i) =
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * ((1 - gapMat C k i) * skewFull C k j)) +
          (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * gapMat C i j * ((1 - gapMat C k j) * skewFull C k i)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsimp, hsym_terms, hadd_W]; ring
    rw [hdiff_raw]
    have hflip : ∑ i : Fin n, ∑ j : Fin n, x i * x j * skewFull C i j * gapDeg C x i =
        -(∑ i : Fin n, ∑ j : Fin n, x i * x j * skewFull C i j * gapDeg C x j) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by
          have hU : skewFull C j i = -skewFull C i j := by
            dsimp only [skewFull, Matrix.of_apply]; ring
          rw [hU]; ring
    have hsub : ∑ i : Fin n, ∑ j : Fin n,
          x i * x j * skewFull C i j * (gapDeg C x i - gapDeg C x j) =
        (∑ i : Fin n, ∑ j : Fin n, x i * x j * skewFull C i j * gapDeg C x i) -
        (∑ i : Fin n, ∑ j : Fin n, x i * x j * skewFull C i j * gapDeg C x j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hflip]; ring
  have h1 : psiCX C x = 2 * SOut C x + SIn C x + 2 * gapVar C x - gapTriple C x := by
    unfold psiCX; rw [hTCCG_eq, hTCCG_WU, hWWG]
    linarith [hsum_pair, hWWG]
  have h2 : (4 / 3 : ℝ) * psiCXSym C x =
      meanGap C x * (1 - 2 * meanGap C x) + (2 / 3) * gapVar C x - (1 / 3) * gapTriple C x - (-S_UU) := by
    unfold psiCXSym; linarith [hsum_pair, hWWG]
  have h3 : (4 / 3 : ℝ) * psiCX C x =
      meanGap C x * (1 - 2 * meanGap C x) + (2 / 3) * gapVar C x - (1 / 3) * gapTriple C x -
      (-S_UU) - (1 / 3) * ∑ i : Fin n, ∑ j : Fin n,
        x i * x j * skewFull C i j * (gapDeg C x i - gapDeg C x j) := by
    have hpsi_sym : psiCX C x = psiCXSym C x + (1 / 2) * (SOut C x - SIn C x) := by
      unfold psiCXSym; linarith [h1]
    rw [hpsi_sym]; linarith [h2, hdiff_pair]
  exact ⟨h1, h2, h3⟩

/-- On every `RowEqualized` half-diagonal kernel, `psiCX C x = 2 T_3 - (3a - 1)²`. -/
theorem psiCX_eq_two_T3_sub_sq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) (heq : RowEqualized C x a) :
    psiCX C x = 2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
  have h1 := (psiCX_WU_identities h hHalf).1
  have ⟨hIO, _, hD, _⟩ := hodge_theorem1_identities h heq
  linarith [h1, hIO, hD]

/-- **2-Line Gershgorin Theorem (`Neon #2 Thm R5-2(3)`):**
    For every pure-graph gap kernel `(G, x)` with `Z ≤ 2 σ²`, `VSGDualHolds G x` holds unconditionally. -/
theorem vsg_dual_holds_of_gapTriple_le_two_gapVar {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (hZ : gapTripleG G x ≤ 2 * gapVarG G x) :
    VSGDualHolds G x := by
  let d : Fin n → Fin n → ℝ := fun k i =>
    x k * x i * (1 - G k i) *
      ((∑ j : Fin n, x j * G i j * (1 - G k j)) + (∑ j : Fin n, x j * G k j * (1 - G i j)))
  refine ⟨d, ?_, ?_, ?_⟩
  · intro k i
    exact mul_nonneg (mul_nonneg (mul_nonneg (hG.x_nonneg k) (hG.x_nonneg i)) (by linarith [hG.le_one k i]))
      (add_nonneg
        (Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hG.x_nonneg j) (hG.nonneg i j)) (by linarith [hG.le_one k j]))
        (Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hG.x_nonneg j) (hG.nonneg k j)) (by linarith [hG.le_one i j])))
  · intro u hu
    have hpt : ∀ k i j : Fin n,
        -(x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * u k i * u k j) ≤
        (1 / 2) * (x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * (u k i ^ 2 + u k j ^ 2)) :=
      fun k i j => by
        have hw : 0 ≤ x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hG.x_nonneg k) (hG.x_nonneg i))
            (hG.x_nonneg j)) (hG.nonneg i j)) (by linarith [hG.le_one k i])) (by linarith [hG.le_one k j])
        nlinarith [sq_nonneg (u k i + u k j)]
    have hsum_le : -∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * u k i * u k j ≤
        (1 / 2) * ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * (u k i ^ 2 + u k j ^ 2) := by
      simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hpt k i j
    have hRHS_eq : (1 / 2) * ∑ k, ∑ i, ∑ j,
          x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * (u k i ^ 2 + u k j ^ 2) =
        (1 / 2) * ∑ k, ∑ i, d k i * u k i ^ 2 := by
      have hsym_sq : ∑ k, ∑ i, ∑ j,
            x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * u k j ^ 2 =
          ∑ k, ∑ i, ∑ j,
            x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * u k i ^ 2 :=
        Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by rw [hG.symm j i]; ring
      have hhalf : (1 / 2) * ∑ k, ∑ i, ∑ j,
            x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * (u k i ^ 2 + u k j ^ 2) =
          ∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G i j * (1 - G k j)) * u k i ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hsym_sq]
        have h2 : ∑ k, ∑ i, ∑ j,
            x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) * u k i ^ 2 =
            ∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G i j * (1 - G k j)) * u k i ^ 2 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h2]; ring
      have hswap : ∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G k j * (1 - G i j)) * u k i ^ 2 =
          ∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G i j * (1 - G k j)) * u k i ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by
            have hu2 : u i k ^ 2 = u k i ^ 2 := by rw [hu k i]; ring
            rw [hG.symm i k, hu2]; ring
      have hd_exp : ∑ k, ∑ i, d k i * u k i ^ 2 =
          (∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G i j * (1 - G k j)) * u k i ^ 2) +
          (∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G k j * (1 - G i j)) * u k i ^ 2) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by dsimp only [d]; ring
      rw [hhalf, hd_exp, hswap]; ring
    linarith [hsum_le, hRHS_eq]
  · have hd_sum : (1 / 2) * ∑ k, ∑ i, d k i =
        ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) := by
      have hswap : ∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G k j * (1 - G i j)) =
          ∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G i j * (1 - G k j)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by rw [hG.symm i k]; ring
      have hd_exp : ∑ k, ∑ i, d k i =
          (∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G i j * (1 - G k j))) +
          (∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G k j * (1 - G i j))) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by dsimp only [d]; ring
      have hcoll : ∑ k, ∑ i, x k * x i * (1 - G k i) * (∑ j, x j * G i j * (1 - G k j)) =
          ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd_exp, hswap, hcoll]; ring
    rw [hd_sum, trWWG_eq hG]; linarith

/-- **2-Line Gershgorin Closure on `Ψ_CX^sym` (`Neon #2 Thm R5-2(3)`):**
    For every `SoftKernel C x` with `IsHalfDiag C` and `Z ≤ 2 σ²`, `0 ≤ psiCXSym C x`
    (closes all triangle-free gap graphs `Z = 0` unconditionally, sharper than `3σ² < Z`!). -/
theorem psiCXSym_nonneg_of_gapTriple_le_two_gapVar {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) (hZ : gapTriple C x ≤ 2 * gapVar C x) :
    0 ≤ psiCXSym C x := by
  have hG := isGapKernel_of_softKernel h hHalf
  have hWWG := trWWG_eq hG
  have hquad : -∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * gapMat C i j * skewFull C k i * skewFull C k j ≤
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * gapMat C i j * (1 - gapMat C k i) * (1 - gapMat C k j) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_
    have h1 : -skewFull C k i ≤ 1 - gapMat C k i := by
      dsimp only [skewFull, gapMat, Matrix.of_apply]; linarith [h.C_nonneg k i]
    have h2 : skewFull C k i ≤ 1 - gapMat C k i := by
      dsimp only [skewFull, gapMat, Matrix.of_apply]; linarith [h.C_nonneg i k]
    have h3 : -skewFull C k j ≤ 1 - gapMat C k j := by
      dsimp only [skewFull, gapMat, Matrix.of_apply]; linarith [h.C_nonneg k j]
    have h4 : skewFull C k j ≤ 1 - gapMat C k j := by
      dsimp only [skewFull, gapMat, Matrix.of_apply]; linarith [h.C_nonneg j k]
    have hprod : -(skewFull C k i * skewFull C k j) ≤ (1 - gapMat C k i) * (1 - gapMat C k j) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h4),
                 mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]
    have hw : 0 ≤ x k * x i * x j * gapMat C i j :=
      mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg k) (h.x_nonneg i)) (h.x_nonneg j))
        (gapMat_nonneg h i j)
    nlinarith [hprod, hw]
  have hid := (psiCX_WU_identities h hHalf).2.1
  have hWWG' : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * gapMat C i j * (1 - gapMat C k i) * (1 - gapMat C k j) =
      meanGap C x * (1 - 2 * meanGap C x) - 2 * gapVar C x + gapTriple C x := hWWG
  linarith [hid, hquad, hWWG', hZ]

/-- **Exact Weighted Simplicial Bochner–Weitzenböck Identity (`Neon #1 Thm 45`):**
    For EVERY pure-graph gap kernel `(G, x)` and EVERY skew 1-cochain `u` (`u j i = -u i j`),
    letting `V i j := Woff G i j * u i j`:
    `-∑_{k,i,j} x_k x_i x_j G_{ij} V_{ki} V_{kj}
      = ∑_{k,i} x_k x_i² Woff_{ki}² u_{ki}²
        + (1/2) ∑_{i,j,k} x_i x_j x_k Woff_{ij} Woff_{jk} Woff_{ki} u_{ij}²
        - ∑_k x_k (∑_i x_i V_{ki})²
        - (1/6) ∑_{i,j,k} x_i x_j x_k Woff_{ij} Woff_{jk} Woff_{ki} (u_{ij} + u_{jk} + u_{ki})²`.
    *(Zero remainder, arbitrary fractional `G` and irregular `x`, exact Hodge decomposition
     `A_VSG = D_tot(W) - Δ_1^down(W) - Δ_1^up(W)`!)* -/
theorem weighted_simplicial_bochner_weitzenbock {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (u : Fin n → Fin n → ℝ) (hu : ∀ i j : Fin n, u j i = -u i j) :
    let V (i j : Fin n) : ℝ := Woff G i j * u i j;
    -(∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * G i j * V k i * V k j) =
      (∑ k : Fin n, ∑ i : Fin n, x k * x i ^ 2 * Woff G k i ^ 2 * u k i ^ 2) +
      (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * u i j ^ 2) -
      (∑ k : Fin n, x k * (∑ i : Fin n, x i * V k i) ^ 2) -
      (1 / 6) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i *
          (u i j + u j k + u k i) ^ 2) := by
  intro V
  have hW_sym : ∀ i j : Fin n, Woff G j i = Woff G i j := fun i j => by
    dsimp only [Woff]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h, hG.symm i j]
  have hpart : ∀ i j : Fin n, (if i = j then (1 : ℝ) else 0) + Woff G i j + G i j = 1 :=
    fun i j => by
      dsimp only [Woff]
      by_cases h : i = j
      · subst h; simp [hG.diag_zero i]
      · simp [h]
  -- Step 1: Down-Laplacian expansion via `1 = δ_{ij} + Woff_{ij} + G_{ij}`
  have hdown : ∑ k : Fin n, x k * (∑ i : Fin n, x i * V k i) ^ 2 =
      (∑ k : Fin n, ∑ i : Fin n, x k * x i ^ 2 * Woff G k i ^ 2 * u k i ^ 2) +
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * Woff G i j * V k i * V k j) +
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * G i j * V k i * V k j) := by
    have hsq : ∑ k : Fin n, x k * (∑ i : Fin n, x i * V k i) ^ 2 =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * V k i * V k j :=
      Finset.sum_congr rfl fun k _ => by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsq]
    have hsplit : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * V k i * V k j =
        (∑ k, ∑ i, ∑ j, x k * x i * x j * (if i = j then (1 : ℝ) else 0) * V k i * V k j) +
        (∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * V k i * V k j) +
        (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * V k i * V k j) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by
          have hp := hpart i j
          calc x k * x i * x j * V k i * V k j
              = x k * x i * x j * ((if i = j then (1 : ℝ) else 0) + Woff G i j + G i j) *
                  V k i * V k j := by rw [hp, mul_one]
            _ = _ := by ring
    have hdiag : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x k * x i * x j * (if i = j then (1 : ℝ) else 0) * V k i * V k j =
        ∑ k : Fin n, ∑ i : Fin n, x k * x i ^ 2 * Woff G k i ^ 2 * u k i ^ 2 :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        have hif : ∑ j : Fin n,
              x k * x i * x j * (if i = j then (1 : ℝ) else 0) * V k i * V k j =
            x k * x i * x i * V k i * V k i := by
          trans (∑ j : Fin n, if i = j then x k * x i * x j * V k i * V k j else 0)
          · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          · simp
        rw [hif]; dsimp only [V]; ring
    rw [hsplit, hdiag]
  -- Step 2: Up-Laplacian expansion via cyclic symmetry & skew-symmetry of `u`
  have hup : (1 / 6 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * (u i j + u j k + u k i) ^ 2) =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * u i j ^ 2) -
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * Woff G i j * V k i * V k j) := by
    let wt (i j k : Fin n) : ℝ := x i * x j * x k * Woff G i j * Woff G j k * Woff G k i
    have hcyc_wt : ∀ i j k : Fin n, wt j k i = wt i j k := fun _ _ _ => by dsimp only [wt]; ring
    have hsq_u : ∑ i, ∑ j, ∑ k, wt i j k * u j k ^ 2 = ∑ i, ∑ j, ∑ k, wt i j k * u i j ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, wt i j k * u j k ^ 2
          = ∑ j, ∑ i, ∑ k, wt i j k * u j k ^ 2 := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, wt j k i * u j k ^ 2 :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun i _ => by rw [hcyc_wt i j k]
    have hsq_u2 : ∑ i, ∑ j, ∑ k, wt i j k * u k i ^ 2 = ∑ i, ∑ j, ∑ k, wt i j k * u i j ^ 2 := by
      have h1 : ∑ i, ∑ j, ∑ k, wt i j k * u k i ^ 2 = ∑ j, ∑ k, ∑ i, wt j k i * u k i ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => by rw [hcyc_wt i j k]
      rw [h1]; exact hsq_u
    have hcross_eq : ∀ i j k : Fin n,
        wt i j k * (u i j * u j k) = -(x j * x i * x k * Woff G i k * V j i * V j k) :=
      fun i j k => by
        dsimp only [wt, V]
        rw [hW_sym j i, hW_sym k i, hu i j]; ring
    have hcr1 : ∑ i, ∑ j, ∑ k, wt i j k * (u i j * u j k) =
        -(∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * V k i * V k j) := by
      simp_rw [hcross_eq, Finset.sum_neg_distrib]
      congr 1; rw [Finset.sum_comm]
    have hcr2 : ∑ i, ∑ j, ∑ k, wt i j k * (u j k * u k i) =
        ∑ i, ∑ j, ∑ k, wt i j k * (u i j * u j k) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => by rw [hcyc_wt i j k]
    have hcr3 : ∑ i, ∑ j, ∑ k, wt i j k * (u k i * u i j) =
        ∑ i, ∑ j, ∑ k, wt i j k * (u j k * u k i) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun i _ => by rw [hcyc_wt i j k]
    have hexp : ∑ i, ∑ j, ∑ k, wt i j k * (u i j + u j k + u k i) ^ 2 =
        (∑ i, ∑ j, ∑ k, wt i j k * u i j ^ 2) +
        (∑ i, ∑ j, ∑ k, wt i j k * u j k ^ 2) +
        (∑ i, ∑ j, ∑ k, wt i j k * u k i ^ 2) +
        2 * (∑ i, ∑ j, ∑ k, wt i j k * (u i j * u j k)) +
        2 * (∑ i, ∑ j, ∑ k, wt i j k * (u j k * u k i)) +
        2 * (∑ i, ∑ j, ∑ k, wt i j k * (u k i * u i j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
    change (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, wt i j k * (u i j + u j k + u k i) ^ 2) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, wt i j k * u i j ^ 2) -
      (∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * V k i * V k j)
    rw [hexp, hsq_u, hsq_u2, hcr3, hcr2, hcr1]; ring
  linarith [hdown, hup]

/-- **Exact 4-Line `q = 3 ↔ q = 4` Coupling Identity (`Neon #1 Thm 40(2)`):**
    For every `RowEqualized` `SoftKernel C x` (regular OR irregular, any `a`):
    `T_4 + 2 a T_3 = a² (3a - 1) + a S_out + ⟨W, P ∘ Pᵀ⟩_X + ⟨G, (A + F) ∘ (A + Fᵀ)⟩_X`. -/
theorem q3_q4_exact_coupling_identity {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) (heq : RowEqualized C x a) :
    let P (i j : Fin n) : ℝ := ∑ k : Fin n, C i k * x k * C k j
    let A (i j : Fin n) : ℝ := ∑ k : Fin n, C i k * x k * C j k
    let F (i j : Fin n) : ℝ := ∑ k : Fin n, C i k * x k * gapMat C k j
    tracePow C x 4 + 2 * a * tracePow C x 3 =
      a ^ 2 * (3 * a - 1) + a * SOut C x +
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * (1 - gapMat C i j) * P i j * P j i) +
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * (A i j + F i j) * (A j i + F j i)) := by
  intro P A F
  have hPAF : ∀ i j : Fin n, P i j + A i j + F i j = a := fun i j => by
    dsimp only [P, A, F]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ k : Fin n, C i k * x k * C k j + C i k * x k * C j k +
        C i k * x k * gapMat C k j = C i k * x k := fun k => by
      dsimp only [gapMat, Matrix.of_apply]; ring
    simp_rw [hpt]; exact heq i
  have hT4_eq : tracePow C x 4 = ∑ i : Fin n, ∑ j : Fin n, x i * x j * P i j * P j i := by
    unfold tracePow
    have hsq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
        (M ^ 2) i j = ∑ k : Fin n, M i k * M k j := fun M i j => by
      rw [sq, Matrix.mul_apply]
    have hpow4 : (C * Matrix.diagonal x) ^ 4 =
        ((C * Matrix.diagonal x) ^ 2) * ((C * Matrix.diagonal x) ^ 2) := by
      rw [← pow_add]
    rw [hpow4, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsq, hsq]
    have hM : ∀ u v : Fin n, (C * Matrix.diagonal x) u v = C u v * x v := fun u v => by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hM]; dsimp only [P]
    rw [show (∑ k : Fin n, C i k * x k * (C k j * x j)) = (∑ k, C i k * x k * C k j) * x j by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [show (∑ k : Fin n, C j k * x k * (C k i * x i)) = (∑ k, C j k * x k * C k i) * x i by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, x i * x j * P i j * P j i =
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * (1 - gapMat C i j) * P i j * P j i) +
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j * P j i) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hGP_sym : ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * (P i j + P j i) =
      2 * ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j := by
    have hsw : ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P j i =
        ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => by rw [gapMat_symm C j i]; ring
    simp_rw [mul_add, Finset.sum_add_distrib]; rw [hsw]; ring
  have hGP_id : ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j * P j i =
      2 * a * (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j) -
      a ^ 2 * meanGap C x +
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * (A i j + F i j) * (A j i + F j i)) := by
    have hpt : ∀ i j : Fin n,
        P i j * P j i = a * (P i j + P j i) - a ^ 2 + (A i j + F i j) * (A j i + F j i) :=
      fun i j => by
        have h1 : P i j = a - (A i j + F i j) := by linarith [hPAF i j]
        have h2 : P j i = a - (A j i + F j i) := by linarith [hPAF j i]
        rw [h1, h2]; ring
    have hrew : ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j * P j i =
        a * (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * (P i j + P j i)) -
        a ^ 2 * (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j) +
        (∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * (A i j + F i j) * (A j i + F j i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          rw [show x i * x j * gapMat C i j * P i j * P j i =
            x i * x j * gapMat C i j * (P i j * P j i) by ring, hpt i j]; ring
    have hmg : ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j = meanGap C x := by
      unfold meanGap gapDeg
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, hGP_sym, hmg]; ring
  have h2GP : 2 * ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j =
      a ^ 2 + SOut C x - 2 * tracePow C x 3 := by
    have hpsi := psiCX_eq_two_T3_sub_sq h hHalf heq
    unfold psiCX at hpsi
    have hg_eq := meanGap_eq_of_rowEq h.x_sum heq
    have hmatch : ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j * P i j =
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          x i * x k * x j * C i k * C k j * gapMat C j i :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [P]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [gapMat_symm C j i]; ring
    have hmatch2 : ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          x i * x k * x j * C i k * C k j * gapMat C j i =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * x j * x k * C i j * C j k * gapMat C k i := rfl
    rw [hmatch, hmatch2]; rw [hg_eq] at hpsi; linarith
  have hg_eq := meanGap_eq_of_rowEq h.x_sum heq
  have ha2GP := congrArg (a * ·) h2GP
  rw [hT4_eq, hsplit, hGP_id, hg_eq]
  linarith [ha2GP]

/-- **Unconditional Supercritical `q = 4` Closure (`Neon #1 Cor 40A`):**
    For every `RowEqualized` `SoftKernel C x` with `IsHalfDiag C` and `1/3 < a`:
    `a² (3a - 1) ≤ T_4 + 2 a T_3`, and in particular `0 < T_3 ∨ 0 < T_4`! -/
theorem rowEqualized_q4_supercritical_closure {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) (heq : RowEqualized C x a) (ha : 1 / 3 < a) :
    a ^ 2 * (3 * a - 1) ≤ tracePow C x 4 + 2 * a * tracePow C x 3 ∧
    (0 < tracePow C x 3 ∨ 0 < tracePow C x 4) := by
  have hid := q3_q4_exact_coupling_identity h hHalf heq
  dsimp only at hid
  have hSOut_nn : 0 ≤ SOut C x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j)) (gapMat_nonneg h i j))
        (by
          dsimp only [commonInMat, Matrix.of_apply]
          exact Finset.sum_nonneg fun k _ =>
            mul_nonneg (mul_nonneg (h.x_nonneg k) (h.C_nonneg k i)) (h.C_nonneg k j))
  have hP_nn : ∀ i j : Fin n, 0 ≤ ∑ k : Fin n, C i k * x k * C k j := fun i j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (h.C_nonneg i k) (h.x_nonneg k)) (h.C_nonneg k j)
  have hAF_nn : ∀ i j : Fin n, 0 ≤ (∑ k : Fin n, C i k * x k * C j k) +
      (∑ k : Fin n, C i k * x k * gapMat C k j) := fun i j =>
    add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (h.C_nonneg i k) (h.x_nonneg k)) (h.C_nonneg j k))
      (Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (h.C_nonneg i k) (h.x_nonneg k)) (gapMat_nonneg h k j))
  have hW_term : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * x j * (1 - gapMat C i j) *
      (∑ k : Fin n, C i k * x k * C k j) * (∑ k : Fin n, C j k * x k * C k i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (by dsimp only [gapMat, Matrix.of_apply]; linarith [h.C_nonneg i j, h.C_nonneg j i]))
        (hP_nn i j)) (hP_nn j i)
  have hG_term : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapMat C i j *
      ((∑ k : Fin n, C i k * x k * C j k) + (∑ k : Fin n, C i k * x k * gapMat C k j)) *
      ((∑ k : Fin n, C j k * x k * C i k) + (∑ k : Fin n, C j k * x k * gapMat C k i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h.x_nonneg i) (h.x_nonneg j))
        (gapMat_nonneg h i j)) (hAF_nn i j)) (hAF_nn j i)
  have hlb : a ^ 2 * (3 * a - 1) ≤ tracePow C x 4 + 2 * a * tracePow C x 3 := by
    have haS : 0 ≤ a * SOut C x := mul_nonneg (by linarith) hSOut_nn
    linarith [hid, haS, hW_term, hG_term]
  have hpos : 0 < a ^ 2 * (3 * a - 1) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  refine ⟨hlb, ?_⟩
  by_contra hneg; push Not at hneg
  nlinarith [hlb, hpos, hneg.1, hneg.2]


end DATG.Capstone
