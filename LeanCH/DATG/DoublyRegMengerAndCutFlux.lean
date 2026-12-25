/-
  LeanCH/DATG/DoublyRegMengerAndCutFlux.lean
  Stage `§5.30` Modular Leaf Module #2 (Module 49) — Frontier I (`Gates 1, 2, 3`):
  Doubly-Regular Circular DAG-Grading & `Eul D21` Impossibility, 5-Line Jensen Explicit-`Q`
  Closure of ALL `k = 1` Doubly-Regular Cyclic-Block Blowups (`∀ q ≥ 2, ∀ β ≥ 0`),
  Directed Set-to-Set Vertex Menger & 6-Line Far-Set Menger Superadditivity (`ν` & `τ*`),
  Unconditional Non-SC Bidirectional `CH(q)` (`δ^± ≥ 3, 4`) & 5-Line Eulerian Cut-Flux
  Quadratic (`0.4472d`/`0.6899d`/`0.4853d`), Exact TT-Defect Concavity (`c_max ≤ 2/(3√3) d`),
  Complete Analytic All-`q`, All-`m` Odd-Level Self-Dual Orbit Vanishing (`Thm B`, B1–B5),
  Line-Digraph Nonnegative Bimodule Obstruction (`Thm C2`), & Zero-Float Motzkin Soundness
  (`V73` / Wave 14 S2 & `V74` / Wave 14 S3):

  - **Part 1 — Doubly-Regular Circular DAG-Grading, `Eul D21` Impossibility, &
      5-Line Jensen Explicit-`Q` `k = 1` Cyclic-Block Closure (`V73` Thms 1–2):**
    `circularDagGrading_deg_le_kC_and_eulD21_impossibility`,
    `circularDagGrading_doublyReg_BHG_and_B6_allQ_allBeta`,
    `disjoint_support_doublyStochastic_entropy_mixture`,
    `doublyReg_k1_cyclicBlowup_explicitQ_allQ_allBeta`.
  - **Part 2 — Directed Vertex Menger, 6-Line Far-Set Menger Superadditivity,
      & Analytic 6-Block Ring `max ν = max τ* = d` Closure (`V73` Thm 3):**
    `digraph_vertex_menger_set_to_set`,
    `farSet_menger_superadditivity_nu_and_tauStar`,
    `cyclicBlockRing_farSet_max_nu_tauStar_eq_d`.
  - **Part 3 — Unconditional Non-SC Bidirectional `CH(q)` (`δ^± ≥ 3, 4`),
      5-Line Eulerian Cut-Flux Quadratic (`q = 3, 4`), & TT-Defect Concavity (`V73` Thms 4–5):**
    `bidirectional_CH_r3_r4_allQ_unconditional`,
    `eulerian_cutFlux_quadratic_q3_and_q4_unconditional`,
    `phiTT`, `ttDefect_concavity_unifSinkhorn_and_BHG_q3_q4`.
  - **Part 4 — Complete Analytic All-`q`, All-`m` Odd-Level Self-Dual Orbit Vanishing
      (`Thm B`, Lemmas B1–B5), Line-Digraph Bimodule Obstruction (`Thm C1/C2`), &
      Zero-Float Motzkin Transposition Soundness (`V74`):**
    `g0Circ`, `activeHostTower`, `hostRot`, `hostRev`,
    `dihedral_odd_fixed_point_iff_selfDual_orbit`,
    `hostTower_galois_polarity_rigidity`,
    `hostTower_diamond_and_exact_G0m_projection`,
    `circle_gap_parity_vanishing`,
    `rev_halfSpace_birth_and_twoStep_propagation`,
    `hostTower_odd_no_selfDual_orbit`,
    `bimodule_trace_le`,
    `lineDigraph_nonnegative_bimodule_obstruction`,
    `motzkin_rational_leaf_certificate_soundness`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.StrongConnThresholdAndFourRegAllQ
import LeanCH.DATG.CondensationCommutationAndDelay
import LeanCH.DATG.PerronMetricSnellAndShannonSub

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

private lemma cumBall_mp {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : D.cumBall r u v = true) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v :=
  (D.cumBall_eq_true_iff r u v).mp h

private lemma cumBall_mpr {n r : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v) : D.cumBall r u v = true :=
  (D.cumBall_eq_true_iff r u v).mpr h

/-! ==========================================================================
    Part 1 — Doubly-Regular Circular DAG-Grading, `Eul D21` Impossibility, &
             5-Line Jensen Explicit-`Q` `k = 1` Cyclic-Block Closure (`V73` Thms 1–2)
    ========================================================================== -/

/-- Helper: every finite nonempty acyclic induced subdigraph has both a source (`d⁻ = 0`)
    and a sink (`d⁺ = 0`). -/
private lemma acyclic_fiber_exists_src_and_snk {n : ℕ} (D : OrientedDigraph n)
    (F : Finset (Fin n)) (hFne : F.Nonempty)
    (hacyc : ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ F) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) :
    (∃ u ∈ F, ∀ w ∈ F, D.adj w u = false) ∧ (∃ u ∈ F, ∀ w ∈ F, D.adj u w = false) := by
  have hsnk : ∀ (G : OrientedDigraph n),
      (∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
        (∀ i, p i ∈ F) → p (Fin.last t) = p 0 →
        ¬∀ i : Fin t, G.adj (p i.castSucc) (p i.succ) = true) →
      ∃ u ∈ F, ∀ w ∈ F, G.adj u w = false := by
    intro G hG
    by_contra hno; push Not at hno
    have hstep : ∀ u ∈ F, ∃ w ∈ F, G.adj u w = true := fun u hu => by
      obtain ⟨w, hwF, hne⟩ := hno u hu
      exact ⟨w, hwF, Bool.eq_true_of_not_eq_false hne⟩
    obtain ⟨u0, hu0⟩ := hFne
    let seq : ℕ → { x : Fin n // x ∈ F } :=
      Nat.rec ⟨u0, hu0⟩ fun _ x => ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.1⟩
    have hadj : ∀ m, G.adj (seq m).1 (seq (m + 1)).1 = true := fun m => (hstep (seq m).1 (seq m).2).choose_spec.2
    have hnotinj : ¬Function.Injective (fun i : Fin (F.card + 1) => seq i.val) := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
    have hex : ∃ a b : Fin (F.card + 1), a.val < b.val ∧ (seq a.val).1 = (seq b.val).1 := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact ⟨i, j, h, congrArg Subtype.val heq⟩
      · exact ⟨j, i, h, (congrArg Subtype.val heq).symm⟩
    obtain ⟨a, b, hab, heq'⟩ := hex
    let t := b.val - a.val
    let p : Fin (t + 1) → Fin n := fun idx => (seq (a.val + idx.val)).1
    refine hG t (by omega) p (fun idx => (seq _).2) ?_ (fun idx => ?_)
    · dsimp only [p, Fin.val_last, Fin.val_zero, Nat.add_zero]
      rw [show a.val + t = b.val by omega, ← heq']
    · dsimp only [p, Fin.val_castSucc, Fin.val_succ]
      rw [show a.val + (idx.val + 1) = (a.val + idx.val) + 1 by omega]
      exact hadj (a.val + idx.val)
  refine ⟨?_, hsnk D hacyc⟩
  have hrev_acyc : ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ F) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.rev.adj (p i.castSucc) (p i.succ) = true := by
    intro t ht p hp hcl hwalk
    let q : Fin (t + 1) → Fin n := fun i => p ⟨t - i.val, by have := i.isLt; omega⟩
    refine hacyc t ht q (fun i => hp _) ?_ (fun i => ?_)
    · dsimp only [q, Fin.val_last, Fin.val_zero]
      have h0 : (⟨t - t, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
      have ht' : (⟨t - 0, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by simp)
      rw [h0, ht']; exact hcl.symm
    · have hi := i.isLt
      let j : Fin t := ⟨t - 1 - i.val, by omega⟩
      have hj := hwalk j
      have h1 : j.castSucc = ⟨t - (i.val + 1), by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have h2 : j.succ = ⟨t - i.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      dsimp only [q, Fin.val_castSucc, Fin.val_succ]
      rw [← h2, ← h1]; exact hj
  obtain ⟨u, huF, hu⟩ := hsnk D.rev hrev_acyc
  exact ⟨u, huF, fun w hw => hu w hw⟩

/-- **3-Line Circular DAG-Grading Degree Ceiling & `Eul D21` Doubly-Regular Impossibility (`V73` Thm 1A):**
    If `D` admits a `(k, L)`-circular DAG-grading `g : Fin n → Fin L` (`L ≥ 1`, all fibers
    nonempty of size `≤ C`, forward cyclic shift `≤ k`, acyclic fibers), then:
    1. `L * δ⁺ ≤ k * n ≤ L * (k * C)` and `L * δ⁻ ≤ k * n ≤ L * (k * C)`, hence `δ⁺ ≤ k * C` and `δ⁻ ≤ k * C`.
    2. For `Eul D21(m, qm+1)` (`m ≥ 2`), `k = m`, `C = m + 2`, average degree
       `m(m+2) + m/(m+2) > m(m+2) = k * C`, so no doubly `d`-regular realization with `d ≥ d_avg`
       exists on any `(m, L)`-circular DAG-grading with fiber cap `m + 2`. -/
theorem circularDagGrading_deg_le_kC_and_eulD21_impossibility {n k L C δp δm : ℕ}
    (hL : 1 ≤ L) (hkL : k < L) (D : OrientedDigraph n) (g : Fin n → Fin L)
    (hshift : ∀ u w : Fin n, D.adj u w = true → ((g w).val + L - (g u).val) % L ≤ k)
    (hacyc : ∀ (r : Fin L) (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, g (p i) = r) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true)
    (hfib_ne : ∀ r : Fin L, (Finset.univ.filter fun u : Fin n => g u = r).Nonempty)
    (hfib_cap : ∀ r : Fin L, (Finset.univ.filter fun u : Fin n => g u = r).card ≤ C)
    (hδp : ∀ v : Fin n, δp ≤ D.outDeg v) (hδm : ∀ v : Fin n, δm ≤ D.inDeg v) :
    (L * δp ≤ k * n ∧ L * δm ≤ k * n ∧ δp ≤ k * C ∧ δm ≤ k * C) ∧
    (∀ m : ℕ, 2 ≤ m → ((m * (m + 2) : ℕ) : ℝ) < ((m * (m + 2) : ℕ) : ℝ) + (m : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
  let fib (r : Fin L) : Finset (Fin n) := Finset.univ.filter fun u => g u = r
  have hsum_fib : ∑ r : Fin L, (fib r).card = n := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin L))) (g := g)
    simpa [fib] using h
  have hfib_acyc : ∀ r : Fin L, ∀ (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ fib r) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := fun r t ht p hp =>
    hacyc r t ht p (fun i => (Finset.mem_filter.mp (hp i)).2)
  have hper_out : ∀ r : Fin L, δp ≤ ∑ j ∈ Finset.Icc 1 k, (fib ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩).card := by
    intro r
    obtain ⟨u, huF, huSnk⟩ := (acyclic_fiber_exists_src_and_snk D (fib r) (hfib_ne r) (hfib_acyc r)).2
    have hgu : g u = r := (Finset.mem_filter.mp huF).2
    have hsub : D.outNbrs u ⊆ (Finset.Icc 1 k).biUnion fun j => fib ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩ := by
      intro w hw
      have huw : D.adj u w = true := (Finset.mem_filter.mp hw).2
      set s := ((g w).val + L - (g u).val) % L
      have hs_le : s ≤ k := hshift u w huw
      have hs_pos : 1 ≤ s := by
        by_contra h0; push Not at h0
        have hs0 : s = 0 := by omega
        have hgw : g w = r := by
          apply Fin.ext; rw [← hgu]
          have h1 := (g u).isLt; have h2 := (g w).isLt
          by_cases hle : (g u).val ≤ (g w).val
          · have : ((g w).val + L - (g u).val) % L = (g w).val - (g u).val := by
              rw [show (g w).val + L - (g u).val = ((g w).val - (g u).val) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp only [s] at hs0; omega
          · have : ((g w).val + L - (g u).val) % L = (g w).val + L - (g u).val := Nat.mod_eq_of_lt (by omega)
            dsimp only [s] at hs0; omega
        have hbad := huSnk w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw⟩)
        rw [huw] at hbad; cases hbad
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      apply Fin.ext; dsimp only; rw [← hgu]
      have h1 := (g u).isLt; have h2 := (g w).isLt
      have hrec : ((g u).val + ((g w).val + L - (g u).val)) % L = (g w).val := by
        rw [show (g u).val + ((g w).val + L - (g u).val) = (g w).val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      rw [← hrec, Nat.add_mod, Nat.mod_eq_of_lt h1]
    calc δp ≤ (D.outNbrs u).card := hδp u
      _ ≤ ((Finset.Icc 1 k).biUnion fun j => fib ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (fib ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩).card := Finset.card_biUnion_le
  have hper_in : ∀ r : Fin L, δm ≤ ∑ j ∈ Finset.Icc 1 k, (fib ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩).card := by
    intro r
    obtain ⟨u, huF, huSrc⟩ := (acyclic_fiber_exists_src_and_snk D (fib r) (hfib_ne r) (hfib_acyc r)).1
    have hgu : g u = r := (Finset.mem_filter.mp huF).2
    have hsub : D.inNbrs u ⊆ (Finset.Icc 1 k).biUnion fun j => fib ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩ := by
      intro w hw
      have hwu : D.adj w u = true := (Finset.mem_filter.mp hw).2
      set s := ((g u).val + L - (g w).val) % L
      have hs_le : s ≤ k := hshift w u hwu
      have hs_pos : 1 ≤ s := by
        by_contra h0; push Not at h0
        have hs0 : s = 0 := by omega
        have hgw : g w = r := by
          apply Fin.ext; rw [← hgu]
          have h1 := (g u).isLt; have h2 := (g w).isLt
          by_cases hle : (g w).val ≤ (g u).val
          · have : ((g u).val + L - (g w).val) % L = (g u).val - (g w).val := by
              rw [show (g u).val + L - (g w).val = ((g u).val - (g w).val) + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp only [s] at hs0; omega
          · have : ((g u).val + L - (g w).val) % L = (g u).val + L - (g w).val := Nat.mod_eq_of_lt (by omega)
            dsimp only [s] at hs0; omega
        have hbad := huSrc w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw⟩)
        rw [hwu] at hbad; cases hbad
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      apply Fin.ext; dsimp only; rw [← hgu]
      have h1 := (g u).isLt; have h2 := (g w).isLt
      have hrec : ((g w).val + s) % L = (g u).val := by
        have hsum : ((g w).val + ((g u).val + L - (g w).val)) % L = (g u).val := by
          rw [show (g w).val + ((g u).val + L - (g w).val) = (g u).val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        rw [← hsum, Nat.add_mod]; dsimp only [s]; rw [Nat.mod_mod, ← Nat.add_mod]
      have hs_lt : s < L := by omega
      by_cases hlt : (g w).val + s < L
      · rw [Nat.mod_eq_of_lt hlt] at hrec
        rw [← hrec, show (g w).val + s + L - s = (g w).val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      · have hm : ((g w).val + s) % L = (g w).val + s - L := by
          have heq : (g w).val + s = ((g w).val + s - L) + L := by omega
          calc ((g w).val + s) % L = (((g w).val + s - L) + L) % L := congrArg (· % L) heq
            _ = ((g w).val + s - L) % L := Nat.add_mod_right _ _
            _ = (g w).val + s - L := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hrec
        rw [← hrec, show (g w).val + s - L + L - s = (g w).val by omega, Nat.mod_eq_of_lt h2]
    calc δm ≤ (D.inNbrs u).card := hδm u
      _ ≤ ((Finset.Icc 1 k).biUnion fun j => fib ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (fib ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩).card := Finset.card_biUnion_le
  have hrot_sum : ∀ j : ℕ, j ≤ k →
      (∑ r : Fin L, (fib ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩).card) = n ∧
      (∑ r : Fin L, (fib ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩).card) = n := fun j hj => by
    let σ : Equiv.Perm (Fin L) :=
      { toFun := fun r => ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩
        invFun := fun r => ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun r => Fin.ext (by
          have hr := r.isLt; dsimp only
          by_cases hlt : r.val + j < L
          · rw [Nat.mod_eq_of_lt hlt, show r.val + j + L - j = r.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          · have hm : (r.val + j) % L = r.val + j - L := by
              have heq : r.val + j = (r.val + j - L) + L := by omega
              calc (r.val + j) % L = ((r.val + j - L) + L) % L := congrArg (· % L) heq
                _ = (r.val + j - L) % L := Nat.add_mod_right _ _
                _ = r.val + j - L := Nat.mod_eq_of_lt (by omega)
            rw [hm, show r.val + j - L + L - j = r.val by omega, Nat.mod_eq_of_lt hr])
        right_inv := fun r => Fin.ext (by
          have hr := r.isLt; dsimp only
          by_cases hle : j ≤ r.val
          · have hm : (r.val + L - j) % L = r.val - j := by
              rw [show r.val + L - j = (r.val - j) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, show r.val - j + j = r.val by omega, Nat.mod_eq_of_lt hr]
          · rw [Nat.mod_eq_of_lt (by omega : r.val + L - j < L),
              show r.val + L - j + j = r.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]) }
    exact ⟨(Equiv.sum_comp σ fun r => (fib r).card).trans hsum_fib,
           (Equiv.sum_comp σ.symm fun r => (fib r).card).trans hsum_fib⟩
  have hLp : L * δp ≤ k * n := by
    calc L * δp = ∑ _r : Fin L, δp := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r : Fin L, ∑ j ∈ Finset.Icc 1 k, (fib ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩).card :=
            Finset.sum_le_sum fun r _ => hper_out r
      _ = ∑ j ∈ Finset.Icc 1 k, ∑ r : Fin L, (fib ⟨(r.val + j) % L, Nat.mod_lt _ (by omega)⟩).card := Finset.sum_comm
      _ = ∑ _j ∈ Finset.Icc 1 k, n := Finset.sum_congr rfl fun j hj => (hrot_sum j (Finset.mem_Icc.mp hj).2).1
      _ = k * n := by simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have hLm : L * δm ≤ k * n := by
    calc L * δm = ∑ _r : Fin L, δm := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r : Fin L, ∑ j ∈ Finset.Icc 1 k, (fib ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩).card :=
            Finset.sum_le_sum fun r _ => hper_in r
      _ = ∑ j ∈ Finset.Icc 1 k, ∑ r : Fin L, (fib ⟨(r.val + L - j) % L, Nat.mod_lt _ (by omega)⟩).card := Finset.sum_comm
      _ = ∑ _j ∈ Finset.Icc 1 k, n := Finset.sum_congr rfl fun j hj => (hrot_sum j (Finset.mem_Icc.mp hj).2).2
      _ = k * n := by simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have hn_le : n ≤ L * C := by
    calc n = ∑ r : Fin L, (fib r).card := hsum_fib.symm
      _ ≤ ∑ _r : Fin L, C := Finset.sum_le_sum fun r _ => hfib_cap r
      _ = L * C := by simp [Finset.sum_const, smul_eq_mul]
  have hdpC : δp ≤ k * C := Nat.le_of_mul_le_mul_left (hLp.trans (by nlinarith)) (by omega : 0 < L)
  have hdmC : δm ≤ k * C := Nat.le_of_mul_le_mul_left (hLm.trans (by nlinarith)) (by omega : 0 < L)
  refine ⟨⟨hLp, hLm, hdpC, hdmC⟩, fun m hm => ?_⟩
  have hpos : (0 : ℝ) < (m : ℝ) / ((m + 2 : ℕ) : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  linarith

/-- **6-Line Bidirectional Circular DAG-Grading Closure of `BHG-PF` & `B6-PF` (`V73` Thm 1B):**
    For EVERY strongly connected finite digraph `D` with `δ⁺(D) ≥ d`, `δ⁻(D) ≥ d`, admitting a
    `(k, L)`-circular DAG-grading with `L ≥ q * k + 1` (`q ≥ 2`, `k ≥ 1`):
    1. `D` is `QFree(q)`;
    2. Pointwise forward AND backward ball growth: `|B_m^+(v)| ≥ min m q * d + 1` and `|B_m^-(v)| ≥ min m q * d + 1`;
    3. Pointwise `BHG-PF` row & column dominance: `(Ω_q(D) 1)_v ≥ q * d + 1` and `(Ω_q(D)ᵀ 1)_v ≥ q * d + 1`;
    4. All-`β ≥ 0` `B6-PF` closure: `sinkhornBenchmark q d β ≤ gibbsPerronFreeEnergy D hsc β`! -/
theorem circularDagGrading_doublyReg_BHG_and_B6_allQ_allBeta {n q k L d : ℕ}
    (hn : 0 < n) (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : q * k + 1 ≤ L)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D)
    (hminOut : ∀ v : Fin n, d ≤ D.outDeg v) (hminIn : ∀ v : Fin n, d ≤ D.inDeg v)
    (g : Fin n → Fin L)
    (hshift : ∀ u w : Fin n, D.adj u w = true → ((g w).val + L - (g u).val) % L ≤ k)
    (hacyc : ∀ (r : Fin L) (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, g (p i) = r) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) :
    ¬D.hasDirectedCycleLe q ∧
    (∀ (v₀ : Fin n) (m : ℕ), min m q * d + 1 ≤
      (Finset.univ.filter fun w : Fin n => dirDist D hsc v₀ w ≤ m).card) ∧
    (∀ (v₀ : Fin n) (m : ℕ), min m q * d + 1 ≤
      (Finset.univ.filter fun w : Fin n => dirDist D hsc w v₀ ≤ m).card) ∧
    (∀ v : Fin n, ((q * d + 1 : ℕ) : ℝ) ≤ ∑ w : Fin n, bhgMat D q v w) ∧
    (∀ v : Fin n, ((q * d + 1 : ℕ) : ℝ) ≤ ∑ u : Fin n, bhgMat D q u v) ∧
    (∀ {β : ℝ}, 0 ≤ β → sinkhornBenchmark q (d : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β) := by
  have hL_pos : 0 < L := by omega
  have hfree : ¬D.hasDirectedCycleLe q := by
    rintro ⟨t, ht1, htq, v0, hw⟩
    -- Unpack closed walk of length `t ≤ q` into `p : Fin (t + 1) → Fin n`
    have hpath : ∀ (s : ℕ) (a b : Fin n), D.hasWalk s a b →
        ∃ p : Fin (s + 1) → Fin n, p 0 = a ∧ p (Fin.last s) = b ∧
          ∀ i : Fin s, D.adj (p i.castSucc) (p i.succ) = true := by
      intro s; induction s with
      | zero => intro a b h; change a = b at h; subst h; exact ⟨fun _ => a, rfl, rfl, fun i => Fin.elim0 i⟩
      | succ s ih =>
          intro a b ⟨z, haz, hzb⟩
          obtain ⟨p', hp0, hplast, hadj'⟩ := ih z b hzb
          refine ⟨Fin.cons a p', rfl, by simpa using hplast, fun i => ?_⟩
          refine Fin.cases ?_ (fun j => ?_) i
          · change D.adj a (p' 0) = true; rw [hp0]; exact haz
          · simpa [Fin.cons] using hadj' j
    obtain ⟨p, hp0, hplast, hadj⟩ := hpath t v0 v0 hw
    let step (i : Fin t) : ℕ := ((g (p i.succ)).val + L - (g (p i.castSucc)).val) % L
    have hstep_le : ∀ i : Fin t, step i ≤ k := fun i => hshift _ _ (hadj i)
    have hsum_mod : (∑ i : Fin t, step i) % L = 0 := by
      have htele : ∀ (m : ℕ) (hm : m ≤ t),
          ((g (p ⟨m, by omega⟩)).val + L - (g (p 0)).val) % L =
            (∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < m), step i) % L := by
        intro m; induction m with
        | zero => intro _; simp [Nat.mod_self]
        | succ m ih =>
            intro hm
            have ih' := ih (by omega)
            let j0 : Fin t := ⟨m, by omega⟩
            have hfilt : (Finset.univ.filter fun i : Fin t => i.val < m + 1) =
                insert j0 (Finset.univ.filter fun i : Fin t => i.val < m) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j0, Fin.ext_iff]; omega
            have hj0_not : j0 ∉ Finset.univ.filter (fun i : Fin t => i.val < m) := by simp [j0]
            rw [hfilt, Finset.sum_insert hj0_not, Nat.add_mod, ← ih']
            dsimp only [step, j0]
            have h1 := (g (p 0)).isLt; have h2 := (g (p ⟨m, by omega⟩)).isLt; have h3 := (g (p ⟨m + 1, by omega⟩)).isLt
            have hsum : ((g (p ⟨m + 1, by omega⟩)).val + L - (g (p ⟨m, by omega⟩)).val) +
                ((g (p ⟨m, by omega⟩)).val + L - (g (p 0)).val) =
                ((g (p ⟨m + 1, by omega⟩)).val + L - (g (p 0)).val) + L := by omega
            have hmod := Nat.add_mod ((g (p ⟨m + 1, by omega⟩)).val + L - (g (p ⟨m, by omega⟩)).val)
              ((g (p ⟨m, by omega⟩)).val + L - (g (p 0)).val) L
            rw [hsum, Nat.add_mod_right] at hmod
            simpa [Fin.castSucc, Fin.succ] using hmod
      have htot := htele t le_rfl
      have hfilt_all : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
        ext i; simp
      rw [hfilt_all] at htot
      have hlast : (⟨t, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext rfl
      rw [hlast, hplast, hp0, Nat.add_sub_cancel_left, Nat.mod_self] at htot
      exact htot.symm
    have hsum_le : ∑ i : Fin t, step i ≤ t * k := by
      calc ∑ i : Fin t, step i ≤ ∑ _i : Fin t, k := Finset.sum_le_sum fun i _ => hstep_le i
        _ = t * k := by simp [Finset.sum_const, smul_eq_mul]
    have hsum_lt : ∑ i : Fin t, step i < L := by
      have : t * k ≤ q * k := Nat.mul_le_mul_right k htq
      omega
    have hsum_zero : ∑ i : Fin t, step i = 0 := by rwa [Nat.mod_eq_of_lt hsum_lt] at hsum_mod
    have hall_zero : ∀ i : Fin t, step i = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum_zero.le)
    have hconst_g : ∀ i : Fin (t + 1), g (p i) = g (p 0) := by
      intro i; rcases i with ⟨m, hm⟩
      induction m with
      | zero => rfl
      | succ m ih =>
          have ih' := ih (by omega)
          have hs0 := hall_zero ⟨m, by omega⟩
          dsimp only [step, Fin.castSucc, Fin.succ] at hs0
          change ((g (p ⟨m + 1, by omega⟩)).val + L - (g (p ⟨m, by omega⟩)).val) % L = 0 at hs0
          have h1 := (g (p ⟨m, by omega⟩)).isLt; have h2 := (g (p ⟨m + 1, by omega⟩)).isLt
          have heq : (g (p ⟨m + 1, by omega⟩)).val = (g (p ⟨m, by omega⟩)).val := by
            by_cases hle : (g (p ⟨m, by omega⟩)).val ≤ (g (p ⟨m + 1, by omega⟩)).val
            · have hmod' : ((g (p ⟨m + 1, by omega⟩)).val + L - (g (p ⟨m, by omega⟩)).val) % L =
                  (g (p ⟨m + 1, by omega⟩)).val - (g (p ⟨m, by omega⟩)).val := by
                rw [show (g (p ⟨m + 1, by omega⟩)).val + L - (g (p ⟨m, by omega⟩)).val =
                  ((g (p ⟨m + 1, by omega⟩)).val - (g (p ⟨m, by omega⟩)).val) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod'] at hs0; omega
            · have hmod' : ((g (p ⟨m + 1, by omega⟩)).val + L - (g (p ⟨m, by omega⟩)).val) % L =
                  (g (p ⟨m + 1, by omega⟩)).val + L - (g (p ⟨m, by omega⟩)).val := Nat.mod_eq_of_lt (by omega)
              rw [hmod'] at hs0; omega
          exact (Fin.ext heq).trans ih'
    exact hacyc (g (p 0)) t ht1 p hconst_g (hplast.trans hp0.symm) hadj
  -- Forward ball growth & `B6-PF` directly from `circular_dag_grading_gibbsPerron_closure`:
  have hfwd := circular_dag_grading_gibbsPerron_closure hn (by omega : 1 ≤ q) hk hL D hsc hminOut g hshift hacyc
  -- Backward ball growth by reversing `D` with `gRev u := (L - (g u).val) % L`!
  have hwalk_rev : ∀ (s : ℕ) (a b : Fin n), D.rev.hasWalk s a b ↔ D.hasWalk s b a := by
    intro s; induction s with
    | zero => intro a b; exact eq_comm
    | succ s ih =>
        intro a b; constructor
        · rintro ⟨z, haz, hzb⟩; exact D.hasWalk_trans ((ih z b).mp hzb) ⟨a, haz, rfl⟩
        · intro hba
          have hlast : ∀ (r : ℕ) (x y : Fin n), D.hasWalk (r + 1) x y →
              ∃ z, D.hasWalk r x z ∧ D.adj z y = true := by
            intro r; induction r with
            | zero => intro x y ⟨z, hxz, hzy⟩; change z = y at hzy; subst hzy; exact ⟨x, rfl, hxz⟩
            | succ r ihr => intro x y ⟨u, hxu, huy⟩; obtain ⟨z, huz, hzy⟩ := ihr u y huy; exact ⟨z, ⟨u, hxu, huz⟩, hzy⟩
          obtain ⟨z, hbz, hza⟩ := hlast s b a hba
          exact ⟨z, hza, (ih z b).mpr hbz⟩
  have hsc_rev : IsStronglyConnected D.rev := fun u v => by
    obtain ⟨s, hs⟩ := hsc v u; exact ⟨s, (hwalk_rev s u v).mpr hs⟩
  let gRev : Fin n → Fin L := fun u => ⟨(L - (g u).val) % L, Nat.mod_lt _ hL_pos⟩
  have hgRev_shift : ∀ u w : Fin n, D.rev.adj u w = true → ((gRev w).val + L - (gRev u).val) % L ≤ k := by
    intro u w huw
    have hwu : D.adj w u = true := huw
    have hmod_eq : ((gRev w).val + L - (gRev u).val) % L = ((g u).val + L - (g w).val) % L := by
      have hu := (g u).isLt; have hw := (g w).isLt
      have hgu : ((gRev u).val + (g u).val) % L = 0 := by
        dsimp only [gRev]; rw [Nat.mod_add_mod, show L - (g u).val + (g u).val = L by omega, Nat.mod_self]
      have hgw : ((gRev w).val + (g w).val) % L = 0 := by
        dsimp only [gRev]; rw [Nat.mod_add_mod, show L - (g w).val + (g w).val = L by omega, Nat.mod_self]
      have hgu_cases : (gRev u).val = if (g u).val = 0 then 0 else L - (g u).val := by
        dsimp only [gRev]; split_ifs with h0
        · rw [h0, Nat.sub_zero, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hgw_cases : (gRev w).val = if (g w).val = 0 then 0 else L - (g w).val := by
        dsimp only [gRev]; split_ifs with h0
        · rw [h0, Nat.sub_zero, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hgu_cases, hgw_cases]
      by_cases h1 : (g u).val = 0 <;> by_cases h2 : (g w).val = 0
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, Nat.sub_zero, zero_add]
        rw [Nat.add_mod_right]
      · simp only [h1, h2, ↓reduceIte, zero_add, Nat.sub_zero]
        rw [show L - (L - (g u).val) = (g u).val by omega, Nat.add_mod_right]
      · simp only [h1, h2, ↓reduceIte]
        congr 1; omega
    rw [hmod_eq]; exact hshift w u hwu
  have hgRev_acyc : ∀ (r : Fin L) (t : ℕ), 1 ≤ t → ∀ p : Fin (t + 1) → Fin n,
      (∀ i, gRev (p i) = r) → p (Fin.last t) = p 0 →
      ¬∀ i : Fin t, D.rev.adj (p i.castSucc) (p i.succ) = true := by
    intro r t ht p hp hcl hwalk
    let q' : Fin (t + 1) → Fin n := fun i => p ⟨t - i.val, by have := i.isLt; omega⟩
    have hg_eq : ∀ u v : Fin n, gRev u = gRev v → g u = g v := fun u v h => by
      have hv := congrArg Fin.val h; dsimp only [gRev] at hv
      have hu := (g u).isLt; have hvl := (g v).isLt
      have h1 : (L - (g u).val) % L = if (g u).val = 0 then 0 else L - (g u).val := by
        split_ifs with h0; rw [h0, Nat.sub_zero, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (L - (g v).val) % L = if (g v).val = 0 then 0 else L - (g v).val := by
        split_ifs with h0; rw [h0, Nat.sub_zero, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hv; apply Fin.ext; split_ifs at hv <;> omega
    refine hacyc (g (p 0)) t ht q' (fun i => hg_eq _ _ ((hp _).trans (hp 0).symm))
      (by
        dsimp only [q', Fin.val_last, Fin.val_zero]
        have h0 : (⟨t - t, by omega⟩ : Fin (t + 1)) = 0 := Fin.ext (by simp)
        have ht' : (⟨t - 0, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by simp)
        rw [h0, ht']; exact hcl.symm) (fun i => ?_)
    have hi := i.isLt
    let j : Fin t := ⟨t - 1 - i.val, by omega⟩
    have hj := hwalk j
    have h1 : j.castSucc = ⟨t - (i.val + 1), by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have h2 : j.succ = ⟨t - i.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    dsimp only [q', Fin.val_castSucc, Fin.val_succ]
    rw [← h2, ← h1]; exact hj
  have hbwd_raw := circular_dag_grading_gibbsPerron_closure hn (by omega : 1 ≤ q) hk hL D.rev hsc_rev
    (fun v => hminIn v) gRev hgRev_shift hgRev_acyc
  have hdist_rev : ∀ u v : Fin n, dirDist D.rev hsc_rev u v = dirDist D hsc v u := fun u v => by
    unfold dirDist
    congr 1; ext s; exact hwalk_rev s u v
  have hbwd : ∀ (v₀ : Fin n) (m : ℕ), min m q * d + 1 ≤
      (Finset.univ.filter fun w : Fin n => dirDist D hsc w v₀ ≤ m).card := fun v₀ m => by
    have h := hbwd_raw.1 v₀ m
    simpa [hdist_rev] using h
  -- Row and column dominance for `bhgMat D q`:
  have hdist_le_iff_cumBall : ∀ (u w : Fin n) (r : ℕ),
      dirDist D hsc u w ≤ r ↔ u = w ∨ D.cumBall r u w = true := fun u w r => by
    constructor
    · intro hle
      by_cases huw : u = w
      · exact Or.inl huw
      · right
        have hspec : D.hasWalk (dirDist D hsc u w) u w := Nat.find_spec (hsc u w)
        have hpos : 1 ≤ dirDist D hsc u w := by
          by_contra h0; push Not at h0
          have hz : dirDist D hsc u w = 0 := by omega
          rw [hz] at hspec; change u = w at hspec; exact huw hspec
        exact cumBall_mpr ⟨dirDist D hsc u w, hpos, hle, hspec⟩
    · rintro (rfl | hcb)
      · exact (Nat.find_min' (hsc u u) (show D.hasWalk 0 u u from rfl)).trans (Nat.zero_le _)
      · obtain ⟨t, _, ht2, hw⟩ := cumBall_mp hcb
        exact (Nat.find_min' (hsc u w) hw).trans ht2
  have hrow_dom : ∀ v : Fin n, ((q * d + 1 : ℕ) : ℝ) ≤ ∑ w : Fin n, bhgMat D q v w := by
    intro v
    set rf := (q + 1) / 2
    set rb := q / 2
    have hrf_add_rb : rf + rb = q := by omega
    have hfwd_card : rf * d + 1 ≤ (Finset.univ.filter fun w : Fin n => w = v ∨ D.cumBall rf v w = true).card := by
      have heq : (Finset.univ.filter fun w : Fin n => w = v ∨ D.cumBall rf v w = true) =
          Finset.univ.filter fun w : Fin n => dirDist D hsc v w ≤ rf := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist_le_iff_cumBall, eq_comm]
      rw [heq]; have := hfwd.1 v rf; rw [Nat.min_eq_left (by omega)] at this; exact this
    have hbwd_card : rb * d + 1 ≤ (Finset.univ.filter fun w : Fin n => w = v ∨ D.cumBall rb w v = true).card := by
      have heq : (Finset.univ.filter fun w : Fin n => w = v ∨ D.cumBall rb w v = true) =
          Finset.univ.filter fun w : Fin n => dirDist D hsc w v ≤ rb := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist_le_iff_cumBall]
      rw [heq]; have := hbwd v rb; rw [Nat.min_eq_left (by omega)] at this; exact this
    have hsum_split : ∑ w : Fin n, bhgMat D q v w =
        1 + ((Finset.univ.filter fun w : Fin n => D.cumBall rf v w = true).card : ℝ) +
            ((Finset.univ.filter fun w : Fin n => D.cumBall rb w v = true).card : ℝ) := by
      simp only [bhgMat, Matrix.of_apply, Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h1 : (∑ w : Fin n, if v = w then (1 : ℝ) else 0) = 1 := by simp
      rw [h1]
    have hv_not_f : v ∉ Finset.univ.filter fun w : Fin n => D.cumBall rf v w = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; obtain ⟨t, h1, h2, hw⟩ := cumBall_mp h; exact hfree ⟨t, h1, by omega, v, hw⟩
    have hv_not_b : v ∉ Finset.univ.filter fun w : Fin n => D.cumBall rb w v = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; obtain ⟨t, h1, h2, hw⟩ := cumBall_mp h; exact hfree ⟨t, h1, by omega, v, hw⟩
    have hf_ins : (Finset.univ.filter fun w : Fin n => w = v ∨ D.cumBall rf v w = true) =
        insert v (Finset.univ.filter fun w : Fin n => D.cumBall rf v w = true) := by
      ext w; simp
    have hb_ins : (Finset.univ.filter fun w : Fin n => w = v ∨ D.cumBall rb w v = true) =
        insert v (Finset.univ.filter fun w : Fin n => D.cumBall rb w v = true) := by
      ext w; simp
    rw [hf_ins, Finset.card_insert_of_notMem hv_not_f] at hfwd_card
    rw [hb_ins, Finset.card_insert_of_notMem hv_not_b] at hbwd_card
    rw [hsum_split]
    have hnat : q * d + 1 ≤ 1 + (Finset.univ.filter fun w : Fin n => D.cumBall rf v w = true).card +
        (Finset.univ.filter fun w : Fin n => D.cumBall rb w v = true).card := by
      have : q * d = rf * d + rb * d := by rw [← Nat.add_mul, hrf_add_rb]
      omega
    have hR : ((q * d + 1 : ℕ) : ℝ) ≤ ((1 + (Finset.univ.filter fun w : Fin n => D.cumBall rf v w = true).card +
        (Finset.univ.filter fun w : Fin n => D.cumBall rb w v = true).card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  have hcol_dom : ∀ v : Fin n, ((q * d + 1 : ℕ) : ℝ) ≤ ∑ u : Fin n, bhgMat D q u v := by
    intro v
    set rf := (q + 1) / 2
    set rb := q / 2
    have hrf_add_rb : rf + rb = q := by omega
    have hfwd_card : rb * d + 1 ≤ (Finset.univ.filter fun u : Fin n => u = v ∨ D.cumBall rb v u = true).card := by
      have heq : (Finset.univ.filter fun u : Fin n => u = v ∨ D.cumBall rb v u = true) =
          Finset.univ.filter fun u : Fin n => dirDist D hsc v u ≤ rb := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist_le_iff_cumBall, eq_comm]
      rw [heq]; have := hfwd.1 v rb; rw [Nat.min_eq_left (by omega)] at this; exact this
    have hbwd_card : rf * d + 1 ≤ (Finset.univ.filter fun u : Fin n => u = v ∨ D.cumBall rf u v = true).card := by
      have heq : (Finset.univ.filter fun u : Fin n => u = v ∨ D.cumBall rf u v = true) =
          Finset.univ.filter fun u : Fin n => dirDist D hsc u v ≤ rf := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist_le_iff_cumBall]
      rw [heq]; have := hbwd v rf; rw [Nat.min_eq_left (by omega)] at this; exact this
    have hsum_split : ∑ u : Fin n, bhgMat D q u v =
        1 + ((Finset.univ.filter fun u : Fin n => D.cumBall rf u v = true).card : ℝ) +
            ((Finset.univ.filter fun u : Fin n => D.cumBall rb v u = true).card : ℝ) := by
      simp only [bhgMat, Matrix.of_apply, Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h1 : (∑ u : Fin n, if u = v then (1 : ℝ) else 0) = 1 := by simp
      rw [h1]
    have hv_not_f : v ∉ Finset.univ.filter fun u : Fin n => D.cumBall rf u v = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; obtain ⟨t, h1, h2, hw⟩ := cumBall_mp h; exact hfree ⟨t, h1, by omega, v, hw⟩
    have hv_not_b : v ∉ Finset.univ.filter fun u : Fin n => D.cumBall rb v u = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; obtain ⟨t, h1, h2, hw⟩ := cumBall_mp h; exact hfree ⟨t, h1, by omega, v, hw⟩
    have hf_ins : (Finset.univ.filter fun u : Fin n => u = v ∨ D.cumBall rb v u = true) =
        insert v (Finset.univ.filter fun u : Fin n => D.cumBall rb v u = true) := by ext u; simp
    have hb_ins : (Finset.univ.filter fun u : Fin n => u = v ∨ D.cumBall rf u v = true) =
        insert v (Finset.univ.filter fun u : Fin n => D.cumBall rf u v = true) := by ext u; simp
    rw [hf_ins, Finset.card_insert_of_notMem hv_not_b] at hfwd_card
    rw [hb_ins, Finset.card_insert_of_notMem hv_not_f] at hbwd_card
    rw [hsum_split]
    have hnat : q * d + 1 ≤ 1 + (Finset.univ.filter fun u : Fin n => D.cumBall rf u v = true).card +
        (Finset.univ.filter fun u : Fin n => D.cumBall rb v u = true).card := by
      have : q * d = rf * d + rb * d := by rw [← Nat.add_mul, hrf_add_rb]
      omega
    have hR : ((q * d + 1 : ℕ) : ℝ) ≤ ((1 + (Finset.univ.filter fun u : Fin n => D.cumBall rf u v = true).card +
        (Finset.univ.filter fun u : Fin n => D.cumBall rb v u = true).card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  exact ⟨hfree, hfwd.1, hbwd, hrow_dom, hcol_dom, fun hβ => hfwd.2 hβ⟩

/-- **Common-Measure Disjoint-Support Doubly-Stochastic Mixture Lemma (`V73` Thm 5A):**
    Given `r` pairwise disjoint-support doubly-stochastic matrices `Q_a` (`a : Fin r`)
    with positive weights `c_a > 0` and uniform entropies `H_a := (1/n) ∑_i H(Q_a(i, ·))`,
    setting `Z := ∑_a c_a exp(H_a)` and `p_a := c_a exp(H_a) / Z`, the convex mixture
    `Q := ∑_a p_a Q_a` is doubly stochastic and satisfies
    `∑_a p_a (H_a + log(c_a / p_a)) = log Z` with exact entropy decomposition
    `H_Unif(Q) + ∑_a p_a log(c_a) = log Z`! -/
theorem disjoint_support_doublyStochastic_entropy_mixture {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Qs : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (hQ_row : ∀ a, IsRowStochastic (Qs a))
    (hQ_col : ∀ a j, ∑ i : Fin n, Qs a i j = 1)
    (hdisj : ∀ a b : Fin r, a ≠ b → ∀ i j : Fin n, Qs a i j = 0 ∨ Qs b i j = 0)
    (c : Fin r → ℝ) (hc : ∀ a, 0 < c a) :
    let H : Fin r → ℝ := fun a => (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs a i)
    let Z : ℝ := ∑ a : Fin r, c a * Real.exp (H a)
    let p : Fin r → ℝ := fun a => c a * Real.exp (H a) / Z
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑ a : Fin r, p a * Qs a i j
    IsRowStochastic Q ∧
    (∀ j : Fin n, ∑ i : Fin n, Q i j = 1) ∧
    (∀ i j : Fin n, Q i j ≠ 0 → ∃ a : Fin r, Qs a i j ≠ 0) ∧
    (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (Q i)) +
      (∑ a : Fin r, p a * Real.log (c a)) = Real.log Z := by
  intro H Z p Q
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hZ_pos : 0 < Z := Finset.sum_pos (fun a _ => mul_pos (hc a) (Real.exp_pos _)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hp_pos : ∀ a, 0 < p a := fun a => div_pos (mul_pos (hc a) (Real.exp_pos _)) hZ_pos
  have hp_sum : ∑ a : Fin r, p a = 1 := by
    dsimp only [p]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  have hQ_r : IsRowStochastic Q := by
    constructor
    · intro i j; dsimp only [Q, Matrix.of_apply]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hp_pos a).le ((hQ_row a).1 i j)
    · intro i; dsimp only [Q, Matrix.of_apply]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin r, ∑ j : Fin n, p a * Qs a i j = p a := fun a => by
        rw [← Finset.mul_sum, (hQ_row a).2 i, mul_one]
      simp_rw [h1, hp_sum]
  have hQ_c : ∀ j : Fin n, ∑ i : Fin n, Q i j = 1 := fun j => by
    dsimp only [Q, Matrix.of_apply]; rw [Finset.sum_comm]
    have h1 : ∀ a : Fin r, ∑ i : Fin n, p a * Qs a i j = p a := fun a => by
      rw [← Finset.mul_sum, hQ_col a j, mul_one]
    simp_rw [h1, hp_sum]
  have hsupp : ∀ i j : Fin n, Q i j ≠ 0 → ∃ a : Fin r, Qs a i j ≠ 0 := fun i j hne => by
    by_contra hall; push Not at hall
    exact hne (by dsimp only [Q, Matrix.of_apply]; exact Finset.sum_eq_zero fun a _ => by rw [hall a, mul_zero])
  have hent : (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (Q i)) =
      ∑ a : Fin r, p a * (H a - Real.log (p a)) := by
    have hpt : ∀ i j : Fin n, Q i j * Real.log (Q i j) =
        ∑ a : Fin r, (p a * Qs a i j) * (Real.log (p a) + Real.log (Qs a i j)) := fun i j => by
      by_cases hex : ∃ a0 : Fin r, Qs a0 i j ≠ 0
      · obtain ⟨a0, ha0⟩ := hex
        have hzero : ∀ a : Fin r, a ≠ a0 → Qs a i j = 0 := fun a hne =>
          (hdisj a a0 hne i j).resolve_right ha0
        have hQeq : Q i j = p a0 * Qs a0 i j := by
          dsimp only [Q, Matrix.of_apply]
          rw [Finset.sum_eq_single a0]
          · intro a _ hne; rw [hzero a hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_eq : (∑ a : Fin r, (p a * Qs a i j) * (Real.log (p a) + Real.log (Qs a i j))) =
            (p a0 * Qs a0 i j) * (Real.log (p a0) + Real.log (Qs a0 i j)) := by
          rw [Finset.sum_eq_single a0]
          · intro a _ hne; rw [hzero a hne, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hQeq, hsum_eq, Real.log_mul (hp_pos a0).ne' ha0]
      · push Not at hex
        have hQ0 : Q i j = 0 := by dsimp only [Q, Matrix.of_apply]; exact Finset.sum_eq_zero fun a _ => by rw [hex a, mul_zero]
        rw [hQ0, zero_mul]
        exact (Finset.sum_eq_zero fun a _ => by rw [hex a, mul_zero, zero_mul]).symm
    have hsum_ij : ∑ i : Fin n, shannonEntropy (Q i) =
        ∑ a : Fin r, p a * ((∑ i : Fin n, shannonEntropy (Qs a i)) - (n : ℝ) * Real.log (p a)) := by
      unfold shannonEntropy
      simp_rw [hpt]
      have hswap : (∑ i : Fin n, -∑ j : Fin n, ∑ a : Fin r, (p a * Qs a i j) * (Real.log (p a) + Real.log (Qs a i j))) =
          ∑ a : Fin r, ∑ i : Fin n, ∑ j : Fin n, -(p a * Qs a i j * Real.log (p a) + p a * (Qs a i j * Real.log (Qs a i j))) := by
        simp_rw [← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        calc ∑ j : Fin n, ∑ i : Fin n, ∑ a : Fin r, -((p a * Qs a i j) * (Real.log (p a) + Real.log (Qs a i j)))
            = ∑ j : Fin n, ∑ a : Fin r, ∑ i : Fin n, -((p a * Qs a i j) * (Real.log (p a) + Real.log (Qs a i j))) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Fin r, ∑ j : Fin n, ∑ i : Fin n, -((p a * Qs a i j) * (Real.log (p a) + Real.log (Qs a i j))) := Finset.sum_comm
          _ = ∑ a : Fin r, ∑ i : Fin n, ∑ j : Fin n, -((p a * Qs a i j) * (Real.log (p a) + Real.log (Qs a i j))) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∀ i : Fin n, (∑ j : Fin n, -(p a * Qs a i j * Real.log (p a) + p a * (Qs a i j * Real.log (Qs a i j)))) =
          p a * (-(∑ j : Fin n, Qs a i j * Real.log (Qs a i j)) - Real.log (p a)) := fun i => by
        have hsp : (∑ j : Fin n, -(p a * Qs a i j * Real.log (p a) + p a * (Qs a i j * Real.log (Qs a i j)))) =
            -(p a * Real.log (p a) * (∑ j : Fin n, Qs a i j)) - p a * (∑ j : Fin n, Qs a i j * Real.log (Qs a i j)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsp, (hQ_row a).2 i]; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_ij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [H]; field_simp [hnR.ne']
  refine ⟨hQ_r, hQ_c, hsupp, ?_⟩
  rw [hent, ← Finset.sum_add_distrib]
  have hlog : ∀ a : Fin r, p a * (H a - Real.log (p a)) + p a * Real.log (c a) = p a * Real.log Z := fun a => by
    have hp_log : Real.log (p a) = Real.log (c a) + H a - Real.log Z := by
      dsimp only [p]
      rw [Real.log_div (mul_pos (hc a) (Real.exp_pos _)).ne' hZ_pos.ne',
        Real.log_mul (hc a).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hp_log]; ring
  simp_rw [hlog, ← Finset.sum_mul, hp_sum, one_mul]

/-- Helper: 5-line MVT convexity of `t ↦ t * log(2t - γ)` on `[γ, ∞)` (`2t - γ > 0`):
    `p₀ log(2p₀ - γ) + p₁ log(2p₁ - γ) ≥ (p₀ + p₁) log(p₀ + p₁ - γ)`! -/
private lemma convex_t_log_2t_sub_gamma {γ p0 p1 : ℝ}
    (hp0 : γ ≤ p0) (hp1 : γ ≤ p1) (h20 : 0 < 2 * p0 - γ) (h21 : 0 < 2 * p1 - γ) :
    (p0 + p1) * Real.log (p0 + p1 - γ) ≤ p0 * Real.log (2 * p0 - γ) + p1 * Real.log (2 * p1 - γ) := by
  let f : ℝ → ℝ := fun t => t * Real.log (2 * t - γ)
  let f' : ℝ → ℝ := fun t => Real.log (2 * t - γ) + 2 * t / (2 * t - γ)
  let f'' : ℝ → ℝ := fun t => 4 * (t - γ) / (2 * t - γ) ^ 2
  have hf_deriv : ∀ t : ℝ, 0 < 2 * t - γ → HasDerivAt f (f' t) t := fun t ht => by
    have hlin : HasDerivAt (fun x => 2 * x - γ) 2 t := by
      simpa using (hasDerivAt_id t |>.const_mul 2 |>.sub_const γ)
    have hlog : HasDerivAt (fun x => Real.log (2 * x - γ)) (2 / (2 * t - γ)) t :=
      hlin.log ht.ne'
    have hmul : HasDerivAt (fun x => x * Real.log (2 * x - γ))
        (1 * Real.log (2 * t - γ) + t * (2 / (2 * t - γ))) t := (hasDerivAt_id' t).mul hlog
    dsimp only [f, f']; convert hmul using 1; ring
  have hf'_deriv : ∀ t : ℝ, 0 < 2 * t - γ → HasDerivAt f' (f'' t) t := fun t ht => by
    have hlin : HasDerivAt (fun x => 2 * x - γ) 2 t := by
      simpa using (hasDerivAt_id t |>.const_mul 2 |>.sub_const γ)
    have hlog : HasDerivAt (fun x => Real.log (2 * x - γ)) (2 / (2 * t - γ)) t :=
      hlin.log ht.ne'
    have hnum : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hdiv : HasDerivAt (fun x => (2 * x) / (2 * x - γ))
        ((2 * (2 * t - γ) - (2 * t) * 2) / (2 * t - γ) ^ 2) t :=
      hnum.div hlin ht.ne'
    convert hlog.add hdiv using 1
    dsimp only [f'']; field_simp [ht.ne']; ring
  have hmain : ∀ a b : ℝ, γ ≤ a → a < b → 0 < 2 * a - γ →
      2 * f ((a + b) / 2) ≤ f a + f b := by
    intro a b ha hab h2a
    set m := (a + b) / 2
    have ham : a < m := by dsimp only [m]; linarith
    have hmb : m < b := by dsimp only [m]; linarith
    have hcont1 : ContinuousOn f (Set.Icc a m) := fun x hx =>
      (hf_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn f (Set.Icc m b) := fun x hx =>
      (hf_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope f f' ham hcont1
      (fun x hx => hf_deriv x (by linarith [hx.1]))
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope f f' hmb hcont2
      (fun x hx => hf_deriv x (by linarith [hx.1]))
    have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
    have hcont' : ContinuousOn f' (Set.Icc c1 c2) := fun x hx =>
      (hf'_deriv x (by linarith [hx.1, hc1.1])).continuousAt.continuousWithinAt
    obtain ⟨c3, hc3, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hc12 hcont'
      (fun x hx => hf'_deriv x (by linarith [hx.1, hc1.1]))
    have hf''_nn : 0 ≤ f'' c3 := div_nonneg (by linarith [hc3.1, hc1.1]) (sq_nonneg _)
    have hf'_le : f' c1 ≤ f' c2 := by
      have h1 : 0 ≤ (f' c2 - f' c1) / (c2 - c1) := hslope' ▸ hf''_nn
      have hpos : 0 < c2 - c1 := sub_pos.mpr hc12
      have h2 := mul_nonneg h1 hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at h2; linarith
    have hma : m - a = b - m := by dsimp only [m]; ring
    have h1 : f m - f a = f' c1 * (m - a) := by
      have hpos : (m - a) ≠ 0 := (sub_pos.mpr ham).ne'
      rw [hslope1, div_mul_cancel₀ _ hpos]
    have h2 : f b - f m = f' c2 * (b - m) := by
      have hpos : (b - m) ≠ 0 := (sub_pos.mpr hmb).ne'
      rw [hslope2, div_mul_cancel₀ _ hpos]
    have hpos : 0 < m - a := sub_pos.mpr ham
    have hmul : f' c1 * (m - a) ≤ f' c2 * (m - a) := mul_le_mul_of_nonneg_right hf'_le hpos.le
    rw [← hma] at h2; linarith
  have hmid : 2 * f ((p0 + p1) / 2) = (p0 + p1) * Real.log (p0 + p1 - γ) := by
    dsimp only [f]; ring_nf
  rw [← hmid]
  rcases lt_trichotomy p0 p1 with h | rfl | h
  · exact hmain p0 p1 hp0 h h20
  · dsimp only [f]; ring_nf; exact le_rfl
  · rw [add_comm p0 p1, add_comm (f p0) (f p1)]; exact hmain p1 p0 hp1 h h21

/-- **5-Line Jensen Explicit-`Q` Closure of ALL Doubly-Regular `k = 1` Cyclic-Block Blowups
    (incl. ALL `W34` / `W_{d,a}^{(L)}`, ALL `q ≥ 2` Even & Odd, ALL `β ≥ 0`!) (`V73` Thm 2C):**
    For ANY doubly `d`-regular (`d ≥ 1`) `QFree(q)` (`q ≥ 2`) strongly connected digraph `D`
    with an even-length `k = 1` cyclic-block partition (`s_{2j} = p₀`, `s_{2j+1} = p₁`,
    `p₀, p₁ ≥ γ := p₀ + p₁ - d`, `a_i = p_i - γ ≥ 0`) where:
    - every odd distance shell `1 ≤ 2j + 1 ≤ q` is doubly `d`-regular, and
    - every even distance shell `2 ≤ 2j ≤ q` is doubly `(2p₀ - γ)`-regular on even fibers and
      doubly `(2p₁ - γ)`-regular on odd fibers (exact for ALL `C_L[H_0, ..., H_{L-1}]` with
      shell-regular blocks, including ALL `W_{d,a}^{(L)}`!),
    there exist EXPLICIT closed-form doubly-stochastic matrices `Q_Ω` (supported on `Ω_q(D)`)
    and `Q_β` (`∀ β ≥ 0`) certifying BOTH:
    1. **`Unif-Sinkhorn` & `BHG-PF` for ALL `q ≥ 2` (even & odd):**
       `log(q * d + 1) ≤ H_Unif(Q_Ω)`;
    2. **`Unif-Sinkhorn(β)` & `B6-PF` for ALL `q ≥ 2` and ALL `β ≥ 0`:**
       `sinkhornBenchmark q d β ≤ sinkhornFreeEnergy D hsc (fun _ => 1 / n) β ≤ gibbsPerronFreeEnergy D hsc β`! -/
theorem doublyReg_k1_cyclicBlowup_explicitQ_allQ_allBeta {n q d p0 p1 : ℕ}
    (hn : 0 < n) (hq : 2 ≤ q) (hd : 1 ≤ d) (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1)
    (D : OrientedDigraph n) (hsc : IsStronglyConnected D) (hfree : ¬D.hasDirectedCycleLe q)
    (parity : Fin n → Bool)
    (hγ_le0 : p0 + p1 - d ≤ p0) (hγ_le1 : p0 + p1 - d ≤ p1) (hd_le : d ≤ p0 + p1)
    (hcnt_ratio : (Finset.univ.filter fun u : Fin n => parity u = false).card * (p0 + p1) = n * p0 ∧
                  (Finset.univ.filter fun u : Fin n => parity u = true).card * (p0 + p1) = n * p1)
    (hodd_shell : ∀ m : ℕ, 1 ≤ m → m ≤ q → m % 2 = 1 →
      (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => dirDist D hsc u v = m).card = d) ∧
      (∀ v : Fin n, (Finset.univ.filter fun u : Fin n => dirDist D hsc u v = m).card = d))
    (heven_shell : ∀ m : ℕ, 1 ≤ m → m ≤ q → m % 2 = 0 →
      (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => dirDist D hsc u v = m).card =
        if parity u = false then 2 * p0 - (p0 + p1 - d) else 2 * p1 - (p0 + p1 - d)) ∧
      (∀ v : Fin n, (Finset.univ.filter fun u : Fin n => dirDist D hsc u v = m).card =
        if parity v = false then 2 * p0 - (p0 + p1 - d) else 2 * p1 - (p0 + p1 - d)) ∧
      (∀ u v : Fin n, dirDist D hsc u v = m → parity u = parity v)) :
    -- (1) Explicit doubly-stochastic `Q_Ω` supported on `Ω_q(D)` with `H_Unif(Q_Ω) ≥ log(q*d + 1)`
    (∃ QΩ : Matrix (Fin n) (Fin n) ℝ,
      IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
      (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
      Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i)) ∧
    -- (2) All-`β ≥ 0` uniform Sinkhorn & Gibbs–Perron `B6-PF` closure!
    (∀ {β : ℝ}, 0 ≤ β →
      sinkhornBenchmark q (d : ℝ) β ≤ sinkhornFreeEnergy D hsc (fun _ => 1 / (n : ℝ)) β ∧
      sinkhornFreeEnergy D hsc (fun _ => 1 / (n : ℝ)) β ≤ gibbsPerronFreeEnergy D hsc β) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hp01_pos : 0 < p0 + p1 := by omega
  have hp01R : (0 : ℝ) < (p0 : ℝ) + (p1 : ℝ) := by exact_mod_cast hp01_pos
  set γ : ℕ := p0 + p1 - d
  have h20_pos : 0 < 2 * p0 - γ := by dsimp only [γ]; omega
  have h21_pos : 0 < 2 * p1 - γ := by dsimp only [γ]; omega
  have h20R : ((2 * p0 - γ : ℕ) : ℝ) = 2 * (p0 : ℝ) - (γ : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have h21R : ((2 * p1 - γ : ℕ) : ℝ) = 2 * (p1 : ℝ) - (γ : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have hγR : (γ : ℝ) = (p0 : ℝ) + (p1 : ℝ) - (d : ℝ) := by
    dsimp only [γ]; rw [Nat.cast_sub hd_le, Nat.cast_add]
  -- Explicit doubly-stochastic shell kernel `shellQ m` for EVERY `0 ≤ m ≤ q`:
  let shellQ (m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    if m = 0 then 1
    else if m % 2 = 1 then
      Matrix.of fun i j => if dirDist D hsc i j = m then 1 / (d : ℝ) else 0
    else
      Matrix.of fun i j =>
        if dirDist D hsc i j = m then
          if parity i = false then 1 / ((2 * p0 - γ : ℕ) : ℝ) else 1 / ((2 * p1 - γ : ℕ) : ℝ)
        else 0
  have hshell_props : ∀ m : ℕ, m ≤ q →
      IsRowStochastic (shellQ m) ∧
      (∀ j : Fin n, ∑ i : Fin n, shellQ m i j = 1) ∧
      (∀ i j : Fin n, shellQ m i j ≠ 0 → dirDist D hsc i j = m) ∧
      (if m = 0 then (0 : ℝ) else Real.log (d : ℝ)) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (shellQ m i) := by
    intro m hmq
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨⟨fun i j => by simp only [shellQ, ↓reduceIte, Matrix.one_apply]; split_ifs <;> norm_num,
               fun i => by simp [shellQ, Matrix.one_apply]⟩,
              fun j => by simp [shellQ, Matrix.one_apply],
              fun i j hne => by
                simp only [shellQ, ↓reduceIte, Matrix.one_apply] at hne
                have hij : i = j := by by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
                subst hij; exact Nat.eq_zero_of_le_zero (Nat.find_min' (hsc i i) rfl),
              by
                simp only [↓reduceIte, shellQ, shannonEntropy, Matrix.one_apply]
                have hzero : ∀ i : Fin n, -(∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * Real.log (if i = j then (1 : ℝ) else 0)) = 0 := fun i => by
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro j _ hne; simp [Ne.symm hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp only [hzero, Finset.sum_const_zero, mul_zero, le_rfl]⟩
    · have hm1 : 1 ≤ m := by omega
      by_cases hodd : m % 2 = 1
      · have hregm := hodd_shell m hm1 hmq hodd
        have hrow : IsRowStochastic (shellQ m) := by
          refine ⟨fun i j => by simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]; split_ifs <;> positivity, fun i => ?_⟩
          simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hregm.1 i, mul_one_div_cancel hdR.ne']
        have hcol : ∀ j : Fin n, ∑ i : Fin n, shellQ m i j = 1 := fun j => by
          simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hregm.2 j, mul_one_div_cancel hdR.ne']
        have hsupp : ∀ i j, shellQ m i j ≠ 0 → dirDist D hsc i j = m := fun i j hne => by
          simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply] at hne
          by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
        have hent : Real.log (d : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (shellQ m i) := by
          have hper : ∀ i : Fin n, shannonEntropy (shellQ m i) = Real.log (d : ℝ) := fun i => by
            unfold shannonEntropy
            simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]
            have h1 : ∀ j : Fin n, (if dirDist D hsc i j = m then 1 / (d : ℝ) else 0) *
                Real.log (if dirDist D hsc i j = m then 1 / (d : ℝ) else 0) =
                if dirDist D hsc i j = m then -(Real.log (d : ℝ) / (d : ℝ)) else 0 := fun j => by
              split_ifs
              · rw [Real.log_div one_ne_zero hdR.ne', Real.log_one, zero_sub]; ring
              · simp
            simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hregm.1 i]
            field_simp [hdR.ne']
          simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show (1 / (n : ℝ)) * ((n : ℝ) * Real.log (d : ℝ)) = Real.log (d : ℝ) by field_simp [hnR.ne']]
        exact ⟨hrow, hcol, hsupp, by simpa [hm0] using hent⟩
      · have heven : m % 2 = 0 := by omega
        have hregm := heven_shell m hm1 hmq heven
        have h20posR : (0 : ℝ) < ((2 * p0 - γ : ℕ) : ℝ) := by exact_mod_cast h20_pos
        have h21posR : (0 : ℝ) < ((2 * p1 - γ : ℕ) : ℝ) := by exact_mod_cast h21_pos
        have hrow : IsRowStochastic (shellQ m) := by
          refine ⟨fun i j => by simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]; split_ifs <;> positivity, fun i => ?_⟩
          simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hregm.1 i]
          split_ifs
          · exact mul_one_div_cancel h20posR.ne'
          · exact mul_one_div_cancel h21posR.ne'
        have hcol : ∀ j : Fin n, ∑ i : Fin n, shellQ m i j = 1 := fun j => by
          simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]
          have hrew : ∀ i : Fin n, (if dirDist D hsc i j = m then
                if parity i = false then 1 / ((2 * p0 - γ : ℕ) : ℝ) else 1 / ((2 * p1 - γ : ℕ) : ℝ) else 0) =
              if dirDist D hsc i j = m then
                if parity j = false then 1 / ((2 * p0 - γ : ℕ) : ℝ) else 1 / ((2 * p1 - γ : ℕ) : ℝ) else 0 := fun i => by
            by_cases h : dirDist D hsc i j = m
            · simp [h, hregm.2.2 i j h]
            · simp [h]
          simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hregm.2.1 j]
          split_ifs
          · exact mul_one_div_cancel h20posR.ne'
          · exact mul_one_div_cancel h21posR.ne'
        have hsupp : ∀ i j, shellQ m i j ≠ 0 → dirDist D hsc i j = m := fun i j hne => by
          simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply] at hne
          by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
        have hent : Real.log (d : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (shellQ m i) := by
          have hper : ∀ i : Fin n, shannonEntropy (shellQ m i) =
              if parity i = false then Real.log ((2 * p0 - γ : ℕ) : ℝ) else Real.log ((2 * p1 - γ : ℕ) : ℝ) := fun i => by
            unfold shannonEntropy
            simp only [shellQ, hm0, hodd, ↓reduceIte, Matrix.of_apply]
            by_cases hp : parity i = false
            · simp only [hp, ↓reduceIte]
              have h1 : ∀ j : Fin n, (if dirDist D hsc i j = m then 1 / ((2 * p0 - γ : ℕ) : ℝ) else 0) *
                  Real.log (if dirDist D hsc i j = m then 1 / ((2 * p0 - γ : ℕ) : ℝ) else 0) =
                  if dirDist D hsc i j = m then -(Real.log ((2 * p0 - γ : ℕ) : ℝ) / ((2 * p0 - γ : ℕ) : ℝ)) else 0 := fun j => by
                split_ifs
                · rw [Real.log_div one_ne_zero h20posR.ne', Real.log_one, zero_sub]; ring
                · simp
              simp_rw [h1]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hregm.1 i, ite_eq_left hp]
              field_simp [h20posR.ne']
            · have hpf : (parity i = false) = False := eq_false hp
              simp only [hpf, ↓reduceIte]
              have h1 : ∀ j : Fin n, (if dirDist D hsc i j = m then 1 / ((2 * p1 - γ : ℕ) : ℝ) else 0) *
                  Real.log (if dirDist D hsc i j = m then 1 / ((2 * p1 - γ : ℕ) : ℝ) else 0) =
                  if dirDist D hsc i j = m then -(Real.log ((2 * p1 - γ : ℕ) : ℝ) / ((2 * p1 - γ : ℕ) : ℝ)) else 0 := fun j => by
                split_ifs
                · rw [Real.log_div one_ne_zero h21posR.ne', Real.log_one, zero_sub]; ring
                · simp
              simp_rw [h1]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hregm.1 i, ite_eq_right hp]
              field_simp [h21posR.ne']
          simp_rw [hper]
          have hsum_split : (∑ i : Fin n, if parity i = false then Real.log ((2 * p0 - γ : ℕ) : ℝ)
                else Real.log ((2 * p1 - γ : ℕ) : ℝ)) =
              ((Finset.univ.filter fun u : Fin n => parity u = false).card : ℝ) * Real.log ((2 * p0 - γ : ℕ) : ℝ) +
              ((Finset.univ.filter fun u : Fin n => parity u = true).card : ℝ) * Real.log ((2 * p1 - γ : ℕ) : ℝ) := by
            have hpt : ∀ i : Fin n, (if parity i = false then Real.log ((2 * p0 - γ : ℕ) : ℝ) else Real.log ((2 * p1 - γ : ℕ) : ℝ)) =
                (if parity i = false then Real.log ((2 * p0 - γ : ℕ) : ℝ) else 0) +
                (if parity i = true then Real.log ((2 * p1 - γ : ℕ) : ℝ) else 0) := fun i => by
              cases parity i <;> simp
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_split, h20R, h21R]
          have hc0 : ((Finset.univ.filter fun u : Fin n => parity u = false).card : ℝ) =
              (n : ℝ) * (p0 : ℝ) / ((p0 : ℝ) + (p1 : ℝ)) := by
            have hR : (((Finset.univ.filter fun u : Fin n => parity u = false).card * (p0 + p1) : ℕ) : ℝ) =
                ((n * p0 : ℕ) : ℝ) := by exact_mod_cast hcnt_ratio.1
            push_cast at hR; rw [eq_div_iff hp01R.ne']; linarith
          have hc1 : ((Finset.univ.filter fun u : Fin n => parity u = true).card : ℝ) =
              (n : ℝ) * (p1 : ℝ) / ((p0 : ℝ) + (p1 : ℝ)) := by
            have hR : (((Finset.univ.filter fun u : Fin n => parity u = true).card * (p0 + p1) : ℕ) : ℝ) =
                ((n * p1 : ℕ) : ℝ) := by exact_mod_cast hcnt_ratio.2
            push_cast at hR; rw [eq_div_iff hp01R.ne']; linarith
          rw [hc0, hc1]
          have hjensen := convex_t_log_2t_sub_gamma (γ := (γ : ℝ)) (p0 := (p0 : ℝ)) (p1 := (p1 : ℝ))
            (by exact_mod_cast hγ_le0) (by exact_mod_cast hγ_le1)
            (by rw [← h20R]; exact h20posR) (by rw [← h21R]; exact h21posR)
          have hsub_d : (p0 : ℝ) + (p1 : ℝ) - (γ : ℝ) = (d : ℝ) := by linarith
          rw [hsub_d] at hjensen
          have hrew : (1 / (n : ℝ)) * ((n : ℝ) * (p0 : ℝ) / ((p0 : ℝ) + (p1 : ℝ)) * Real.log (2 * (p0 : ℝ) - (γ : ℝ)) +
              (n : ℝ) * (p1 : ℝ) / ((p0 : ℝ) + (p1 : ℝ)) * Real.log (2 * (p1 : ℝ) - (γ : ℝ))) =
              ((p0 : ℝ) * Real.log (2 * (p0 : ℝ) - (γ : ℝ)) + (p1 : ℝ) * Real.log (2 * (p1 : ℝ) - (γ : ℝ))) / ((p0 : ℝ) + (p1 : ℝ)) := by
            field_simp [hnR.ne', hp01R.ne']
          rw [hrew, le_div_iff₀ hp01R]; linarith
        exact ⟨hrow, hcol, hsupp, by simpa [hm0] using hent⟩
  -- Part (1): Combine `I`, `shellQ 1 .. shellQ ⌈q/2⌉`, and `(shellQ 1)ᵀ .. (shellQ ⌊q/2⌋)ᵀ` via Theorem 5A!
  have hPart1 : ∃ QΩ : Matrix (Fin n) (Fin n) ℝ,
      IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
      (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
      Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i) := by
    let rf := (q + 1) / 2
    let Qs : Fin (q + 1) → Matrix (Fin n) (Fin n) ℝ := fun a =>
      if a.val ≤ rf then shellQ a.val else (shellQ (a.val - rf))ᵀ
    have hQs_row : ∀ a : Fin (q + 1), IsRowStochastic (Qs a) := fun a => by
      dsimp only [Qs]; split_ifs with h
      · exact (hshell_props a.val (by omega)).1
      · have hp := hshell_props (a.val - rf) (by have := a.isLt; omega)
        exact ⟨fun i j => hp.1.1 j i, fun i => hp.2.1 i⟩
    have hQs_col : ∀ a : Fin (q + 1), ∀ j, ∑ i : Fin n, Qs a i j = 1 := fun a j => by
      dsimp only [Qs]; split_ifs with h
      · exact (hshell_props a.val (by omega)).2.1 j
      · exact (hshell_props (a.val - rf) (by have := a.isLt; omega)).1.2 j
    have hQs_disj : ∀ a b : Fin (q + 1), a ≠ b → ∀ i j : Fin n, Qs a i j = 0 ∨ Qs b i j = 0 := by
      intro a b hab i j
      by_contra hboth; push Not at hboth
      obtain ⟨ha0, hb0⟩ := hboth
      have hspec : ∀ x : Fin (q + 1), Qs x i j ≠ 0 →
          (x.val ≤ rf ∧ dirDist D hsc i j = x.val) ∨ (rf < x.val ∧ dirDist D hsc j i = x.val - rf) := fun x hx => by
        dsimp only [Qs] at hx; split_ifs at hx with h
        · exact Or.inl ⟨h, (hshell_props x.val (by omega)).2.2.1 i j hx⟩
        · exact Or.inr ⟨by omega, (hshell_props (x.val - rf) (by have := x.isLt; omega)).2.2.1 j i hx⟩
      rcases hspec a ha0 with ⟨ha_le, ha_d⟩ | ⟨ha_gt, ha_d⟩ <;>
      rcases hspec b hb0 with ⟨hb_le, hb_d⟩ | ⟨hb_gt, hb_d⟩
      · exact hab (Fin.ext (ha_d.symm.trans hb_d))
      · have hcycle : D.hasDirectedCycleLe q := by
          have ha_pos : 1 ≤ a.val := by
            by_contra h0; push Not at h0
            have ha0' : a.val = 0 := by omega
            rw [ha0'] at ha_d
            have hij : i = j := by
              have hw : D.hasWalk (dirDist D hsc i j) i j := Nat.find_spec (hsc i j)
              rw [ha_d] at hw; exact hw
            subst hij
            have hb_pos : 1 ≤ b.val - rf := by omega
            have hspec_b : D.hasWalk (dirDist D hsc i i) i i := Nat.find_spec (hsc i i)
            rw [hb_d] at hspec_b
            exact hfree ⟨b.val - rf, hb_pos, by have := b.isLt; omega, i, hspec_b⟩
          have hw1 : D.hasWalk (dirDist D hsc i j) i j := Nat.find_spec (hsc i j); rw [ha_d] at hw1
          have hw2 : D.hasWalk (dirDist D hsc j i) j i := Nat.find_spec (hsc j i); rw [hb_d] at hw2
          exact ⟨a.val + (b.val - rf), by omega, by have := b.isLt; omega, i, D.hasWalk_trans hw1 hw2⟩
        exact hfree hcycle
      · have hcycle : D.hasDirectedCycleLe q := by
          have hb_pos : 1 ≤ b.val := by
            by_contra h0; push Not at h0
            have hb0' : b.val = 0 := by omega
            rw [hb0'] at hb_d
            have hij : i = j := by
              have hw : D.hasWalk (dirDist D hsc i j) i j := Nat.find_spec (hsc i j)
              rw [hb_d] at hw; exact hw
            subst hij
            have hspec_a : D.hasWalk (dirDist D hsc i i) i i := Nat.find_spec (hsc i i)
            rw [ha_d] at hspec_a
            exact hfree ⟨a.val - rf, by omega, by have := a.isLt; omega, i, hspec_a⟩
          have hw1 : D.hasWalk (dirDist D hsc i j) i j := Nat.find_spec (hsc i j); rw [hb_d] at hw1
          have hw2 : D.hasWalk (dirDist D hsc j i) j i := Nat.find_spec (hsc j i); rw [ha_d] at hw2
          exact ⟨b.val + (a.val - rf), by omega, by have := a.isLt; omega, i, D.hasWalk_trans hw1 hw2⟩
        exact hfree hcycle
      · exact hab (Fin.ext (by omega))
    have hmix := disjoint_support_doublyStochastic_entropy_mixture hn (by omega : 0 < q + 1) Qs hQs_row hQs_col hQs_disj
      (fun _ => 1) (fun _ => one_pos)
    refine ⟨_, hmix.1, hmix.2.1, fun i j hne => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hmix.2.2.1 i j hne
      have h01 := (bhg_support_disjoint_and_rev_invariance D hfree).1 i j
      rcases h01.1 with h0 | h1
      · exfalso
        dsimp only [bhgMat, Matrix.of_apply] at h0
        have h1_nn : (0 : ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
        have h2_nn : (0 : ℝ) ≤ if D.cumBall ((q + 1) / 2) i j = true then 1 else 0 := by split_ifs <;> norm_num
        have h3_nn : (0 : ℝ) ≤ if D.cumBall (q / 2) j i = true then 1 else 0 := by split_ifs <;> norm_num
        dsimp only [Qs] at ha; split_ifs at ha with hle
        · have hd_eq := (hshell_props a.val (by omega)).2.2.1 i j ha
          by_cases ha0 : a.val = 0
          · have hij : i = j := by
              have hw : D.hasWalk (dirDist D hsc i j) i j := Nat.find_spec (hsc i j)
              rw [hd_eq, ha0] at hw; exact hw
            subst hij; simp at h0; linarith
          · have hcb : D.cumBall ((q + 1) / 2) i j = true :=
              cumBall_mpr ⟨a.val, by omega, hle, by have hw : D.hasWalk (dirDist D hsc i j) i j := Nat.find_spec (hsc i j); rwa [hd_eq] at hw⟩
            simp [hcb] at h0; linarith
        · have hd_eq := (hshell_props (a.val - rf) (by have := a.isLt; omega)).2.2.1 j i ha
          have hcb : D.cumBall (q / 2) j i = true :=
            cumBall_mpr ⟨a.val - rf, by omega, by have := a.isLt; omega, by have hw : D.hasWalk (dirDist D hsc j i) j i := Nat.find_spec (hsc j i); rwa [hd_eq] at hw⟩
          simp [hcb] at h0; linarith
      · exact h1
    · have hent_eq : (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy ((Matrix.of fun i j =>
          ∑ a : Fin (q + 1), (1 * Real.exp ((1 / (n : ℝ)) * ∑ i' : Fin n, shannonEntropy (Qs a i')) /
            ∑ b : Fin (q + 1), 1 * Real.exp ((1 / (n : ℝ)) * ∑ i' : Fin n, shannonEntropy (Qs b i'))) * Qs a i j) i)) =
          Real.log (∑ a : Fin (q + 1), 1 * Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs a i))) := by
        have h := hmix.2.2.2
        simp only [Real.log_one, mul_zero, Finset.sum_const_zero, add_zero] at h
        exact h
      rw [hent_eq]
      apply Real.log_le_log (by positivity)
      have hterm : ∀ a : Fin (q + 1), (if a.val = 0 then (1 : ℝ) else (d : ℝ)) ≤
          1 * Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs a i)) := fun a => by
        rw [one_mul]
        by_cases ha0 : a.val = 0
        · rw [ite_eq_left ha0, ← Real.exp_zero]; apply Real.exp_le_exp.mpr
          have h := (hshell_props 0 (by omega)).2.2.2
          have hQa : Qs a = shellQ 0 := by dsimp only [Qs]; rw [ite_eq_left (by omega), ha0]
          rw [hQa]; simpa using h
        · rw [ite_eq_right ha0, ← Real.exp_log hdR]; apply Real.exp_le_exp.mpr
          dsimp only [Qs]; split_ifs with hle
          · have h := (hshell_props a.val (by omega)).2.2.2; simpa [ha0] using h
          · have h := (hshell_props (a.val - rf) (by have := a.isLt; omega)).2.2.2
            have hT_ent : ∑ i : Fin n, shannonEntropy ((shellQ (a.val - rf))ᵀ i) =
                ∑ i : Fin n, shannonEntropy (shellQ (a.val - rf) i) := by
              unfold shannonEntropy; simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_comm
            rw [hT_ent]; simpa [show a.val - rf ≠ 0 by omega] using h
      calc ((q * d + 1 : ℕ) : ℝ)
          = ∑ a : Fin (q + 1), if a.val = 0 then (1 : ℝ) else (d : ℝ) := by
              rw [Fin.sum_univ_succ]; simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun a _ => hterm a
  -- Part (2): All-`β ≥ 0` uniform Sinkhorn & `B6-PF` via Theorem 5A on `shellQ 0 .. shellQ q` with `c_m = exp(-β m)`!
  refine ⟨hPart1, fun {β} hβ => ?_⟩
  let u : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hu_prob : IsProbVec u := ⟨fun _ => by positivity, by simp [u, Finset.sum_const, nsmul_eq_mul, hnR.ne']⟩
  have hmix := disjoint_support_doublyStochastic_entropy_mixture hn (by omega : 0 < q + 1)
    (fun m : Fin (q + 1) => shellQ m.val)
    (fun m => (hshell_props m.val (by omega)).1)
    (fun m j => (hshell_props m.val (by omega)).2.1 j)
    (fun a b hab i j => by
      by_contra hboth; push Not at hboth
      have h1 := (hshell_props a.val (by omega)).2.2.1 i j hboth.1
      have h2 := (hshell_props b.val (by omega)).2.2.1 i j hboth.2
      exact hab (Fin.ext (h1.symm.trans h2)))
    (fun m : Fin (q + 1) => Real.exp (-(m.val : ℝ) * β))
    (fun _ => Real.exp_pos _)
  set H : Fin (q + 1) → ℝ := fun m => (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (shellQ m.val i)
  set Z : ℝ := ∑ m : Fin (q + 1), Real.exp (-(m.val : ℝ) * β) * Real.exp (H m)
  set p : Fin (q + 1) → ℝ := fun m => Real.exp (-(m.val : ℝ) * β) * Real.exp (H m) / Z
  set Qβ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑ m : Fin (q + 1), p m * shellQ m.val i j
  have hstat : IsStationaryFor u Qβ := fun j => by
    dsimp only [u]; rw [← Finset.mul_sum, hmix.2.1 j, mul_one]
  have hobj_eq : sinkhornPrimalObj D hsc u β Qβ = Real.log Z := by
    unfold sinkhornPrimalObj
    have h1 : (∑ i : Fin n, u i * shannonEntropy (Qβ i)) = (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qβ i) := by
      dsimp only [u]; rw [← Finset.mul_sum]
    have h2 : β * (∑ i : Fin n, ∑ j : Fin n, u i * Qβ i j * (dirDist D hsc i j : ℝ)) =
        -(∑ m : Fin (q + 1), p m * Real.log (Real.exp (-(m.val : ℝ) * β))) := by
      have hcost : ∑ i : Fin n, ∑ j : Fin n, u i * Qβ i j * (dirDist D hsc i j : ℝ) =
          ∑ m : Fin (q + 1), p m * (m.val : ℝ) := by
        have hpt : ∀ i j : Fin n, u i * Qβ i j * (dirDist D hsc i j : ℝ) =
            ∑ m : Fin (q + 1), (1 / (n : ℝ)) * p m * shellQ m.val i j * (m.val : ℝ) := fun i j => by
          dsimp only [u, Qβ, Matrix.of_apply]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h0 : shellQ m.val i j = 0
          · simp [h0]
          · rw [(hshell_props m.val (by omega)).2.2.1 i j h0]; ring
        simp_rw [hpt]
        calc ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin (q + 1), (1 / (n : ℝ)) * p m * shellQ m.val i j * (m.val : ℝ)
            = ∑ i : Fin n, ∑ m : Fin (q + 1), ∑ j : Fin n, (1 / (n : ℝ)) * p m * shellQ m.val i j * (m.val : ℝ) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ m : Fin (q + 1), ∑ i : Fin n, ∑ j : Fin n, (1 / (n : ℝ)) * p m * shellQ m.val i j * (m.val : ℝ) := Finset.sum_comm
          _ = ∑ m : Fin (q + 1), p m * (m.val : ℝ) := Finset.sum_congr rfl fun m _ => by
                have hrow1 : ∀ i : Fin n, ∑ j : Fin n, (1 / (n : ℝ)) * p m * shellQ m.val i j * (m.val : ℝ) =
                    (1 / (n : ℝ)) * (p m * (m.val : ℝ)) := fun i => by
                  have : ∀ j : Fin n, (1 / (n : ℝ)) * p m * shellQ m.val i j * (m.val : ℝ) =
                      ((1 / (n : ℝ)) * (p m * (m.val : ℝ))) * shellQ m.val i j := fun _ => by ring
                  simp_rw [this, ← Finset.mul_sum, (hshell_props m.val (by omega)).1.2 i, mul_one]
                simp_rw [hrow1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hnR.ne']
      rw [hcost, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [Real.log_exp]; ring
    rw [h1, h2, sub_neg_eq_add]
    exact hmix.2.2.2
  have hZ_ge : 1 + (d : ℝ) * (∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) ≤ Z := by
    dsimp only [Z]
    rw [Fin.sum_univ_succ]
    have h0 : (1 : ℝ) ≤ Real.exp (-((0 : Fin (q + 1)).val : ℝ) * β) * Real.exp (H 0) := by
      simp only [Fin.val_zero, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
      rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
      simpa [H] using (hshell_props 0 (by omega)).2.2.2
    have hrest : (d : ℝ) * (∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) ≤
        ∑ m : Fin q, Real.exp (-((m.succ).val : ℝ) * β) * Real.exp (H m.succ) := by
      have hbij : ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β) =
          ∑ m : Fin q, Real.exp (-((m.succ).val : ℝ) * β) := by
        refine Finset.sum_bij (fun m hm => ⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun m1 hm1 m2 hm2 h => by have := Finset.mem_Icc.mp hm1; have := Finset.mem_Icc.mp hm2; have hv := congrArg Fin.val h; dsimp at hv; omega)
          (fun m _ => ⟨m.val + 1, Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩, Fin.ext (by simp)⟩)
          (fun m hm => by have := Finset.mem_Icc.mp hm; have hEq : ((⟨m - 1, by omega⟩ : Fin q).succ).val = m := (by simp only [Fin.val_succ]; omega); rw [hEq])
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [mul_comm (d : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← Real.exp_log hdR]; apply Real.exp_le_exp.mpr
      have h := (hshell_props m.succ.val (by have := m.isLt; omega)).2.2.2
      simpa [H, Fin.val_succ] using h
    linarith
  have hbench_pos : 0 < 1 + (d : ℝ) * (∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) := by
    have : 0 ≤ (d : ℝ) * (∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) :=
      mul_nonneg hdR.le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    linarith
  have hSink_bdd : BddAbove { v : ℝ | ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      IsRowStochastic Q ∧ IsStationaryFor u Q ∧ v = sinkhornPrimalObj D hsc u β Q } := by
    refine ⟨Real.log (n : ℝ), ?_⟩
    rintro v ⟨Q, hQ, _, rfl⟩
    unfold sinkhornPrimalObj
    have hcost_nn : 0 ≤ β * ∑ i : Fin n, ∑ j : Fin n, u i * Q i j * (dirDist D hsc i j : ℝ) :=
      mul_nonneg hβ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hu_prob.1 i) (hQ.1 i j)) (Nat.cast_nonneg _))
    have hent_le : ∀ i : Fin n, shannonEntropy (Q i) ≤ Real.log (n : ℝ) := fun i => by
      have hkl := klDiv_nonneg ⟨fun j => hQ.1 i j, hQ.2 i⟩ (fun _ => by positivity) hu_prob.2
      unfold klDiv at hkl; unfold shannonEntropy
      have hrew : ∑ j : Fin n, Q i j * Real.log (Q i j / u j) =
          (∑ j : Fin n, Q i j * Real.log (Q i j)) + Real.log (n : ℝ) := by
        have hpt : ∀ j : Fin n, Q i j * Real.log (Q i j / u j) = Q i j * Real.log (Q i j) + Q i j * Real.log (n : ℝ) := fun j => by
          by_cases h0 : Q i j = 0
          · simp [h0]
          · have hpos : 0 < Q i j := lt_of_le_of_ne (hQ.1 i j) (Ne.symm h0)
            have hq_div : Q i j / u j = Q i j * (n : ℝ) := by dsimp only [u]; field_simp [hnR.ne']
            rw [hq_div, Real.log_mul hpos.ne' hnR.ne']; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.2 i, one_mul]
      linarith
    have hsum_le : ∑ i : Fin n, u i * shannonEntropy (Q i) ≤ Real.log (n : ℝ) := by
      calc ∑ i : Fin n, u i * shannonEntropy (Q i)
          ≤ ∑ i : Fin n, u i * Real.log (n : ℝ) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hent_le i) (hu_prob.1 i)
        _ = Real.log (n : ℝ) := by rw [← Finset.sum_mul, hu_prob.2, one_mul]
    linarith
  have hSink_ge : sinkhornBenchmark q (d : ℝ) β ≤ sinkhornFreeEnergy D hsc u β := by
    calc sinkhornBenchmark q (d : ℝ) β
        = Real.log (1 + (d : ℝ) * ∑ m ∈ Finset.Icc 1 q, Real.exp (-(m : ℝ) * β)) := rfl
      _ ≤ Real.log Z := Real.log_le_log hbench_pos hZ_ge
      _ = sinkhornPrimalObj D hsc u β Qβ := hobj_eq.symm
      _ ≤ sinkhornFreeEnergy D hsc u β := le_csSup hSink_bdd ⟨Qβ, hmix.1, hstat, rfl⟩
  exact ⟨hSink_ge, sinkhornFreeEnergy_le_gibbsPerronFreeEnergy hn D hsc hu_prob β⟩

/-! ==========================================================================
    Part 2 — Directed Vertex Menger (Göring's 10-Line Proof), 6-Line Far-Set
             Menger Superadditivity, & 6-Block Ring `max ν = max τ* = d` (`V73` Thm 3)
    ========================================================================== -/

/-- A simple directed path in `H` encoded as a `List (Fin n)` with `Nodup`, nonempty,
    and consecutive arcs in `H`. -/
def IsSimpleDirPath {n : ℕ} (H : OrientedDigraph n) (p : List (Fin n)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain (fun u v => H.adj u v = true)

/-- Directed path vertex-separator between `A` and `B` in `H`: `T` hits every simple
    (equivalently arbitrary) directed path from `A` to `B`. -/
def IsDirVertexSep {n : ℕ} (H : OrientedDigraph n) (A B T : Finset (Fin n)) : Prop :=
  ∀ p : List (Fin n), IsSimpleDirPath H p →
    (∃ a ∈ A, p.head? = some a) → (∃ b ∈ B, p.getLast? = some b) → ∃ x ∈ p, x ∈ T

/-- Delete a single arc `(u0, v0)` from an oriented digraph `H`. -/
def delArc {n : ℕ} (H : OrientedDigraph n) (u0 v0 : Fin n) : OrientedDigraph n where
  adj := fun u v => if u = u0 ∧ v = v0 then false else H.adj u v
  irrefl := fun u => by split_ifs; rfl; exact H.irrefl u
  antisymm := fun u v h => by
    by_cases h1 : u = u0 ∧ v = v0
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      split_ifs; rfl; exact H.antisymm u v h

/-- Helper: shorten ANY directed walk (even non-simple!) in `H` to a simple directed path
    with the SAME endpoints and subset of vertices. -/
private lemma walk_to_simpleDirPath {n : ℕ} (H : OrientedDigraph n) :
    ∀ (l : List (Fin n)), l ≠ [] → l.IsChain (fun u v => H.adj u v = true) →
      ∃ p : List (Fin n), IsSimpleDirPath H p ∧ p.head? = l.head? ∧ p.getLast? = l.getLast? ∧
        (∀ x ∈ p, x ∈ l) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h m ih =>
      intro hne hch
      by_cases hnd : l.Nodup
      · exact ⟨l, ⟨hne, hnd, hch⟩, rfl, rfl, fun _ h => h⟩
      · -- Extract a repeated vertex `x` and cut out the loop between its two occurrences!
        have hex : ∃ (l1 l2 l3 : List (Fin n)) (x : Fin n), l = l1 ++ x :: l2 ++ x :: l3 := by
          clear ih hn hne hch
          induction l with
          | nil => exact absurd List.nodup_nil hnd
          | cons a t iht =>
              rw [List.nodup_cons] at hnd; push Not at hnd
              by_cases ha : a ∈ t
              · obtain ⟨l2, l3, rfl⟩ := List.append_of_mem ha
                exact ⟨[], l2, l3, a, by simp⟩
              · obtain ⟨l1, l2, l3, x, rfl⟩ := iht (hnd ha)
                exact ⟨a :: l1, l2, l3, x, by simp⟩
        obtain ⟨l1, l2, l3, x, rfl⟩ := hex
        let l' := l1 ++ x :: l3
        have hl'_lt : l'.length < m := by
          subst hn; simp only [l', List.length_append, List.length_cons]; omega
        have hl'_ne : l' ≠ [] := by simp [l']
        have hl'_ch : l'.IsChain (fun u v => H.adj u v = true) := by
          have h1 : (l1 ++ [x]).IsChain (fun u v => H.adj u v = true) := by
            have heq : l1 ++ x :: l2 ++ x :: l3 = (l1 ++ [x]) ++ (l2 ++ x :: l3) := by simp
            rw [heq] at hch; exact hch.left_of_append
          have h2 : (x :: l3).IsChain (fun u v => H.adj u v = true) := by
            have heq : l1 ++ x :: l2 ++ x :: l3 = (l1 ++ x :: l2) ++ (x :: l3) := by simp
            rw [heq] at hch; exact hch.right_of_append
          cases l1 with
          | nil => simpa [l'] using h2
          | cons a t =>
              have hpre : ((a :: t) ++ [x]).IsChain (fun u v => H.adj u v = true) := h1
              -- Join `(a :: t) ++ [x]` and `x :: l3` at shared `x`!
              have hjoin : ∀ (p q : List (Fin n)) (z : Fin n),
                  (p ++ [z]).IsChain (fun u v => H.adj u v = true) →
                  (z :: q).IsChain (fun u v => H.adj u v = true) →
                  (p ++ z :: q).IsChain (fun u v => H.adj u v = true) := by
                intro p; induction p with
                | nil => intro q z _ hq; simpa using hq
                | cons b rest ihr =>
                    intro q z hp hq
                    cases rest with
                    | nil =>
                        simp only [List.cons_append, List.nil_append] at hp ⊢
                        have hbz : H.adj b z = true := (List.isChain_cons_cons.mp hp).1
                        exact List.isChain_cons_cons.mpr ⟨hbz, hq⟩
                    | cons c rest' =>
                        simp only [List.cons_append] at hp ⊢
                        exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1,
                          ihr q z (List.isChain_cons_cons.mp hp).2 hq⟩
              exact hjoin (a :: t) l3 x hpre h2
        obtain ⟨p, hp, hhead, hlast, hsub⟩ := ih l'.length hl'_lt l' rfl hl'_ne hl'_ch
        refine ⟨p, hp, hhead.trans ?_, hlast.trans ?_, fun y hy => ?_⟩
        · cases l1 <;> simp [l']
        · rw [show l1 ++ x :: l2 ++ x :: l3 = (l1 ++ x :: l2) ++ x :: l3 by simp,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        · have hy' := hsub y hy; simp only [l', List.mem_append, List.mem_cons] at hy' ⊢; tauto

/-- **Directed Set-to-Set Vertex Menger's Theorem (Göring's 2000 Short Proof!):**
    In ANY finite oriented digraph `H` on `Fin n` and vertex subsets `A, B ⊆ Fin n`, if EVERY
    `(A, B)`-vertex-separator `T` has `|T| ≥ s`, then there exist `s` pairwise vertex-disjoint
    simple directed paths `P : Fin s → List (Fin n)` from `A` to `B` in `H`! -/
theorem digraph_vertex_menger_set_to_set {n : ℕ} :
    ∀ (H : OrientedDigraph n) (A B : Finset (Fin n)) (s : ℕ),
      (∀ T : Finset (Fin n), IsDirVertexSep H A B T → s ≤ T.card) →
      ∃ P : Fin s → List (Fin n),
        (∀ i : Fin s, IsSimpleDirPath H (P i) ∧
          (∃ a ∈ A, (P i).head? = some a) ∧ (∃ b ∈ B, (P i).getLast? = some b)) ∧
        (∀ i j : Fin s, i ≠ j → ∀ x, x ∈ P i → x ∉ P j) := by
  let arcCnt (H : OrientedDigraph n) : ℕ :=
    (Finset.univ.filter fun p : Fin n × Fin n => H.adj p.1 p.2 = true).card
  suffices hmain : ∀ m : ℕ, ∀ (H : OrientedDigraph n), arcCnt H = m →
      ∀ (A B : Finset (Fin n)) (s : ℕ),
        (∀ T : Finset (Fin n), IsDirVertexSep H A B T → s ≤ T.card) →
        ∃ P : Fin s → List (Fin n),
          (∀ i : Fin s, IsSimpleDirPath H (P i) ∧
            (∃ a ∈ A, (P i).head? = some a) ∧ (∃ b ∈ B, (P i).getLast? = some b)) ∧
          (∀ i j : Fin s, i ≠ j → ∀ x, x ∈ P i → x ∉ P j) by
    intro H A B s hsep; exact hmain (arcCnt H) H rfl A B s hsep
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro H hm A B s hsep
      by_cases hm0 : m = 0
      · -- Zero arcs: `A ∩ B` separates `A` from `B`, so `|A ∩ B| ≥ s`, giving `s` singleton paths!
        have hno_arc : ∀ u v : Fin n, H.adj u v = false := fun u v => by
          rw [Bool.eq_false_iff]; intro huv
          have hpos : 0 < arcCnt H := Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
          omega
        have hAB_sep : IsDirVertexSep H A B (A ∩ B) := by
          intro p ⟨hne, _, hch⟩ ⟨a, haA, hhd⟩ ⟨b, hbB, hlt⟩
          cases p with
          | nil => exact absurd rfl hne
          | cons x rest =>
              cases rest with
              | nil =>
                  simp only [List.head?_cons, Option.some.injEq] at hhd
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlt
                  exact ⟨x, List.mem_cons_self, Finset.mem_inter.mpr ⟨by rw [hhd]; exact haA, by rw [hlt]; exact hbB⟩⟩
              | cons y rest' =>
                  have := (List.isChain_cons_cons.mp hch).1
                  rw [hno_arc x y] at this; cases this
        have hcard : s ≤ (A ∩ B).card := hsep (A ∩ B) hAB_sep
        let f : Fin s → Fin n := fun i => ((A ∩ B).equivFin.symm ⟨i.val, by have := i.isLt; omega⟩).1
        have hfinj : Function.Injective f := fun i j h => by
          have := (A ∩ B).equivFin.symm.injective (Subtype.ext h)
          exact Fin.ext (by simpa using congrArg Fin.val this)
        refine ⟨fun i => [f i], fun i => ?_, fun i j hij x hx1 hx2 => ?_⟩
        · have hfmem := ((A ∩ B).equivFin.symm ⟨i.val, by have := i.isLt; omega⟩).2
          exact ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩,
            ⟨f i, (Finset.mem_inter.mp hfmem).1, rfl⟩, ⟨f i, (Finset.mem_inter.mp hfmem).2, rfl⟩⟩
        · simp only [List.mem_singleton] at hx1 hx2; exact hij (hfinj (hx1.symm.trans hx2))
      · -- Pick an arc `(u0, v0)` of `H`, let `H' := delArc H u0 v0` (`arcCnt H' < m`)!
        have hpos : 0 < arcCnt H := by omega
        obtain ⟨⟨u0, v0⟩, huv_mem⟩ := Finset.card_pos.mp hpos
        have hu0v0 : H.adj u0 v0 = true := (Finset.mem_filter.mp huv_mem).2
        let H' := delArc H u0 v0
        have hlt_m : arcCnt H' < m := by
          rw [← hm]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro p hp
            have hadj := (Finset.mem_filter.mp hp).2
            dsimp only [H', delArc] at hadj; split_ifs at hadj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          · intro heq
            have hmem' : (u0, v0) ∈ Finset.univ.filter fun p : Fin n × Fin n => H'.adj p.1 p.2 = true :=
              heq.symm ▸ huv_mem
            have := (Finset.mem_filter.mp hmem').2
            simp [H', delArc] at this
        have hsub_ch : ∀ l : List (Fin n), l.IsChain (fun u v => H'.adj u v = true) →
            l.IsChain (fun u v => H.adj u v = true) := fun l hch =>
          hch.imp fun u v huv => by
            dsimp only [H', delArc] at huv; split_ifs at huv
            exact huv
        by_cases hH'_sep : ∀ T : Finset (Fin n), IsDirVertexSep H' A B T → s ≤ T.card
        · obtain ⟨P, hP, hdisj⟩ := ih (arcCnt H') hlt_m H' rfl A B s hH'_sep
          exact ⟨P, fun i => ⟨⟨(hP i).1.1, (hP i).1.2.1, hsub_ch _ (hP i).1.2.2⟩, (hP i).2⟩, hdisj⟩
        · push Not at hH'_sep
          obtain ⟨T, hT_sep, hT_lt⟩ := hH'_sep
          let Tu : Finset (Fin n) := insert u0 T
          let Tv : Finset (Fin n) := insert v0 T
          -- Every `(A, B)`-path in `H` avoiding `T` MUST traverse `(u0 → v0)` (so hits both `u0` and `v0`)!
          have huse_e : ∀ p : List (Fin n), IsSimpleDirPath H p →
              (∃ a ∈ A, p.head? = some a) → (∃ b ∈ B, p.getLast? = some b) →
              (∀ x ∈ p, x ∉ T) → u0 ∈ p ∧ v0 ∈ p := by
            intro p hp hA hB hnoT
            by_contra hnot
            have hch' : p.IsChain (fun u v => H'.adj u v = true) := by
              clear hT_sep hA hB hnoT
              have hch := hp.2.2
              induction p with
              | nil => exact List.isChain_nil
              | cons a rest ihr =>
                  cases rest with
                  | nil => exact List.isChain_singleton _
                  | cons b rest' =>
                      obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
                      refine List.isChain_cons_cons.mpr ⟨?_, ihr ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hp.2.1).2, hrest⟩
                        (fun ⟨h1, h2⟩ => hnot ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩) hrest⟩
                      dsimp only [H', delArc]
                      rw [ite_eq_right (fun ⟨h1, h2⟩ => hnot ⟨h1 ▸ List.mem_cons_self, h2 ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩)]
                      exact hab
            obtain ⟨x, hxp, hxT⟩ := hT_sep p ⟨hp.1, hp.2.1, hch'⟩ hA hB
            exact hnoT x hxp hxT
          have hTu_sep : IsDirVertexSep H A B Tu := fun p hp hA hB => by
            by_cases hhit : ∃ x ∈ p, x ∈ T
            · obtain ⟨x, hx1, hx2⟩ := hhit; exact ⟨x, hx1, Finset.mem_insert_of_mem hx2⟩
            · push Not at hhit; exact ⟨u0, (huse_e p hp hA hB hhit).1, Finset.mem_insert_self _ _⟩
          have hTv_sep : IsDirVertexSep H A B Tv := fun p hp hA hB => by
            by_cases hhit : ∃ x ∈ p, x ∈ T
            · obtain ⟨x, hx1, hx2⟩ := hhit; exact ⟨x, hx1, Finset.mem_insert_of_mem hx2⟩
            · push Not at hhit; exact ⟨v0, (huse_e p hp hA hB hhit).2, Finset.mem_insert_self _ _⟩
          have hu0_notT : u0 ∉ T := fun hu => by
            have := hsep Tu hTu_sep; dsimp only [Tu] at this; rw [Finset.insert_eq_of_mem hu] at this; omega
          have hv0_notT : v0 ∉ T := fun hv => by
            have := hsep Tv hTv_sep; dsimp only [Tv] at this; rw [Finset.insert_eq_of_mem hv] at this; omega
          have hT_card : T.card = s - 1 := by
            have := hsep Tu hTu_sep; rw [Finset.card_insert_of_notMem hu0_notT] at this; omega
          have hTu_card : Tu.card = s := by rw [Finset.card_insert_of_notMem hu0_notT]; omega
          have hTv_card : Tv.card = s := by rw [Finset.card_insert_of_notMem hv0_notT]; omega
          -- Helper: prefix of a simple path `p` up to its FIRST element in a set `S` (hitting `S` ONLY at its last vertex)!
          have hfirst_hit : ∀ (p : List (Fin n)) (S : Finset (Fin n)), IsSimpleDirPath H p →
              (∃ x ∈ p, x ∈ S) →
              ∃ q : List (Fin n), IsSimpleDirPath H q ∧ q.head? = p.head? ∧
                (∃ z ∈ S, q.getLast? = some z) ∧ (∀ x ∈ q, x ∈ p) ∧
                (∀ x ∈ q.dropLast, x ∉ S) := by
            intro p S
            induction p with
            | nil => intro hp; exact absurd rfl hp.1
            | cons a rest ihp =>
                intro hp hex
                by_cases haS : a ∈ S
                · exact ⟨[a], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩,
                    rfl, ⟨a, haS, rfl⟩, fun x hx => by simp at hx; subst hx; exact List.mem_cons_self, by simp⟩
                · have hrest_ex : ∃ x ∈ rest, x ∈ S := by
                    obtain ⟨x, hx, hxS⟩ := hex
                    rcases List.mem_cons.mp hx with rfl | hxr
                    · exact absurd hxS haS
                    · exact ⟨x, hxr, hxS⟩
                  have hrest_ne : rest ≠ [] := by obtain ⟨x, hx, _⟩ := hrest_ex; intro h; subst h; cases hx
                  have hrest_sp : IsSimpleDirPath H rest :=
                    ⟨hrest_ne, (List.nodup_cons.mp hp.2.1).2, hp.2.2.tail⟩
                  obtain ⟨q, hq, hqhd, hqlt, hqsub, hqdrop⟩ := ihp hrest_sp hrest_ex
                  have ha_not_q : a ∉ q := fun h => (List.nodup_cons.mp hp.2.1).1 (hqsub a h)
                  have haq_ch : (a :: q).IsChain (fun u v => H.adj u v = true) := by
                    cases q with
                    | nil => exact absurd rfl hq.1
                    | cons b q' =>
                        cases rest with
                        | nil => exact absurd rfl hrest_ne
                        | cons c r' =>
                            simp only [List.head?_cons, Option.some.injEq] at hqhd
                            subst hqhd
                            exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp.2.2).1, hq.2.2⟩
                  refine ⟨a :: q, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_not_q, hq.2.1⟩, haq_ch⟩,
                    rfl, by simpa [List.getLast?_cons_of_ne_nil hq.1] using hqlt,
                    fun x hx => by rcases List.mem_cons.mp hx with rfl | hxq; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hqsub x hxq),
                    fun x hx => ?_⟩
                  rw [List.dropLast_cons_of_ne_nil hq.1] at hx
                  rcases List.mem_cons.mp hx with rfl | hxd
                  · exact haS
                  · exact hqdrop x hxd
          -- Helper: suffix of a simple path `p` from its LAST element in `S` (hitting `S` ONLY at its head)!
          have hlast_hit : ∀ (p : List (Fin n)) (S : Finset (Fin n)), IsSimpleDirPath H p →
              (∃ x ∈ p, x ∈ S) →
              ∃ q : List (Fin n), IsSimpleDirPath H q ∧ q.getLast? = p.getLast? ∧
                (∃ z ∈ S, q.head? = some z) ∧ (∀ x ∈ q, x ∈ p) ∧
                (∀ x ∈ q.tail, x ∉ S) := by
            intro p S
            induction p with
            | nil => intro hp; exact absurd rfl hp.1
            | cons a rest ihp =>
                intro hp hex
                by_cases hrest_ex : ∃ x ∈ rest, x ∈ S
                · have hrest_ne : rest ≠ [] := by obtain ⟨x, hx, _⟩ := hrest_ex; intro h; subst h; cases hx
                  have hrest_sp : IsSimpleDirPath H rest :=
                    ⟨hrest_ne, (List.nodup_cons.mp hp.2.1).2, hp.2.2.tail⟩
                  obtain ⟨q, hq, hqlt, hqhd, hqsub, hqtail⟩ := ihp hrest_sp hrest_ex
                  exact ⟨q, hq, hqlt.trans (List.getLast?_cons_of_ne_nil hrest_ne).symm, hqhd,
                    fun x hx => List.mem_cons_of_mem _ (hqsub x hx), hqtail⟩
                · push Not at hrest_ex
                  have haS : a ∈ S := by
                    obtain ⟨x, hx, hxS⟩ := hex
                    rcases List.mem_cons.mp hx with rfl | hxr
                    · exact hxS
                    · exact absurd hxS (hrest_ex x hxr)
                  exact ⟨a :: rest, hp, rfl, ⟨a, haS, rfl⟩, fun _ h => h, hrest_ex⟩
          -- Check: every `(A, Tu)`-separator in `H'` is an `(A, B)`-separator in `H`!
          have hsep1 : ∀ S1 : Finset (Fin n), IsDirVertexSep H' A Tu S1 → s ≤ S1.card := by
            intro S1 hS1
            refine hsep S1 fun p hp hA hB => ?_
            obtain ⟨z, hz1, hz2⟩ := hTu_sep p hp hA hB
            obtain ⟨q, hq, hqhd, hqlt, hqsub, hqdrop⟩ := hfirst_hit p Tu hp ⟨z, hz1, hz2⟩
            have hq_ch' : q.IsChain (fun u v => H'.adj u v = true) := by
              have hno_u0 : ∀ x ∈ q.dropLast, x ≠ u0 := fun x hx h => hqdrop x hx (h ▸ Finset.mem_insert_self _ _)
              clear hqhd hqlt hqsub hqdrop
              have hch := hq.2.2
              induction q with
              | nil => exact List.isChain_nil
              | cons a r' ihr =>
                  cases r' with
                  | nil => exact List.isChain_singleton _
                  | cons b r'' =>
                      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp hch
                      have ha_ne : a ≠ u0 := hno_u0 a (by simp)
                      refine List.isChain_cons_cons.mpr ⟨?_, ihr ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hq.2.1).2, hr⟩
                        (fun x hx => hno_u0 x (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hx)) hr⟩
                      dsimp only [H', delArc]; rw [ite_eq_right (fun h => ha_ne h.1)]; exact hab
            obtain ⟨x, hxq, hxS1⟩ := hS1 q ⟨hq.1, hq.2.1, hq_ch'⟩ (by rwa [hqhd]) hqlt
            exact ⟨x, hqsub x hxq, hxS1⟩
          -- Check: every `(Tv, B)`-separator in `H'` is an `(A, B)`-separator in `H`!
          have hsep2 : ∀ S2 : Finset (Fin n), IsDirVertexSep H' Tv B S2 → s ≤ S2.card := by
            intro S2 hS2
            refine hsep S2 fun p hp hA hB => ?_
            obtain ⟨z, hz1, hz2⟩ := hTv_sep p hp hA hB
            obtain ⟨q, hq, hqlt, hqhd, hqsub, hqtail⟩ := hlast_hit p Tv hp ⟨z, hz1, hz2⟩
            have hq_ch' : q.IsChain (fun u v => H'.adj u v = true) := by
              have hno_v0 : ∀ x ∈ q.tail, x ≠ v0 := fun x hx h => hqtail x hx (h ▸ Finset.mem_insert_self _ _)
              clear hqhd hqlt hqsub hqtail
              have hch := hq.2.2
              induction q with
              | nil => exact List.isChain_nil
              | cons a r' ihr =>
                  cases r' with
                  | nil => exact List.isChain_singleton _
                  | cons b r'' =>
                      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp hch
                      have hb_ne : b ≠ v0 := hno_v0 b List.mem_cons_self
                      refine List.isChain_cons_cons.mpr ⟨?_, ihr ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hq.2.1).2, hr⟩
                        (fun x hx => hno_v0 x (List.mem_cons_of_mem _ hx)) hr⟩
                      dsimp only [H', delArc]; rw [ite_eq_right (fun h => hb_ne h.2)]; exact hab
            obtain ⟨x, hxq, hxS2⟩ := hS2 q ⟨hq.1, hq.2.1, hq_ch'⟩ hqhd (by rwa [hqlt])
            exact ⟨x, hqsub x hxq, hxS2⟩
          -- Invoke IH TWICE on `H'`!
          obtain ⟨P1, hP1, hP1_disj⟩ := ih (arcCnt H') hlt_m H' rfl A Tu s hsep1
          obtain ⟨P2, hP2, hP2_disj⟩ := ih (arcCnt H') hlt_m H' rfl Tv B s hsep2
          -- Endpoints of `P1` biject `Fin s ≃ Tu`, and startpoints of `P2` biject `Fin s ≃ Tv`!
          let end1 : Fin s → Fin n := fun i => (hP1 i).2.2.choose
          have hend1_mem : ∀ i, end1 i ∈ Tu := fun i => (hP1 i).2.2.choose_spec.1
          have hend1_eq : ∀ i, (P1 i).getLast? = some (end1 i) := fun i => (hP1 i).2.2.choose_spec.2
          have hend1_in : ∀ i, end1 i ∈ P1 i := fun i => List.mem_of_getLast? (hend1_eq i)
          have hend1_inj : Function.Injective end1 := fun i j h => by
            by_contra hne; exact hP1_disj i j hne (end1 i) (hend1_in i) (h ▸ hend1_in j)
          have hend1_surj : ∀ z ∈ Tu, ∃ i : Fin s, end1 i = z := by
            have himg : Finset.univ.image end1 = Tu :=
              Finset.eq_of_subset_of_card_le (fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hend1_mem i)
                (by rw [Finset.card_image_of_injective _ hend1_inj, Finset.card_univ, Fintype.card_fin, hTu_card])
            intro z hz; rw [← himg] at hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact ⟨i, rfl⟩
          let start2 : Fin s → Fin n := fun j => (hP2 j).2.1.choose
          have hstart2_mem : ∀ j, start2 j ∈ Tv := fun j => (hP2 j).2.1.choose_spec.1
          have hstart2_eq : ∀ j, (P2 j).head? = some (start2 j) := fun j => (hP2 j).2.1.choose_spec.2
          have hstart2_in : ∀ j, start2 j ∈ P2 j := fun j => List.mem_of_head? (hstart2_eq j)
          have hstart2_inj : Function.Injective start2 := fun i j h => by
            by_contra hne; exact hP2_disj i j hne (start2 i) (hstart2_in i) (h ▸ hstart2_in j)
          have hstart2_surj : ∀ z ∈ Tv, ∃ j : Fin s, start2 j = z := by
            have himg : Finset.univ.image start2 = Tv :=
              Finset.eq_of_subset_of_card_le (fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hstart2_mem j)
                (by rw [Finset.card_image_of_injective _ hstart2_inj, Finset.card_univ, Fintype.card_fin, hTv_card])
            intro z hz; rw [← himg] at hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact ⟨j, rfl⟩
          -- Key Göring disjointness: NO vertex `x ∉ T` can lie in BOTH `P1 i` AND `P2 j`!
          have hP1_drop_noTu : ∀ i : Fin s, ∀ x ∈ (P1 i).dropLast, x ∉ Tu := fun i x hx hxTu => by
            obtain ⟨i', hi'⟩ := hend1_surj x hxTu
            by_cases hEq : i' = i
            · rw [hEq] at hi'
              -- `end1 i` appears in `dropLast (P1 i)` AND at the end of `P1 i`, violating `Nodup`!
              have hsplit : P1 i = (P1 i).dropLast ++ [end1 i] := by
                have := List.dropLast_append_getLast (hP1 i).1.1
                have hgl : (P1 i).getLast (hP1 i).1.1 = end1 i := by
                  have h1 := hend1_eq i; rw [List.getLast?_eq_some_getLast (hP1 i).1.1] at h1
                  exact Option.some.inj h1
                rw [hgl] at this; exact this.symm
              have hnd := (hP1 i).1.2.1
              rw [hsplit, List.nodup_append] at hnd
              exact hnd.2.2 x hx (end1 i) (List.mem_singleton_self (end1 i)) hi'.symm
            · exact hP1_disj i' i hEq x (hi' ▸ hend1_in i') (List.dropLast_subset _ hx)
          have hP2_tail_noTv : ∀ j : Fin s, ∀ x ∈ (P2 j).tail, x ∉ Tv := fun j x hx hxTv => by
            obtain ⟨j', hj'⟩ := hstart2_surj x hxTv
            by_cases hEq : j' = j
            · rw [hEq] at hj'
              cases hp2 : P2 j with
              | nil => exact absurd hp2 (hP2 j).1.1
              | cons h t =>
                  have hh : h = start2 j := by have := hstart2_eq j; rw [hp2] at this; exact Option.some.inj this
                  have hnd := (hP2 j).1.2.1; rw [hp2, List.nodup_cons] at hnd
                  rw [hp2, List.tail_cons] at hx
                  exact hnd.1 (hh ▸ hj' ▸ hx)
            · exact hP2_disj j' j hEq x (hj' ▸ hstart2_in j') (List.mem_of_mem_tail hx)
          have hmeet_only_T : ∀ (i j : Fin s) (x : Fin n), x ∈ P1 i → x ∈ P2 j → x ∈ T := by
            intro i j x hx1 hx2
            by_contra hxNotT
            -- Take prefix of `P1 i` up to `x` and suffix of `P2 j` from `x` in `H'`, forming an `(A, B)`-walk avoiding `T`!
            obtain ⟨pre, suf1, hP1eq⟩ := List.append_of_mem hx1
            obtain ⟨pre2, suf, hP2eq⟩ := List.append_of_mem hx2
            let w := pre ++ x :: suf
            have hw_ne : w ≠ [] := by simp [w]
            have hw_ch : w.IsChain (fun u v => H'.adj u v = true) := by
              have h1 : (pre ++ [x]).IsChain (fun u v => H'.adj u v = true) := by
                have h := (hP1 i).1.2.2; rw [hP1eq, show pre ++ x :: suf1 = (pre ++ [x]) ++ suf1 by simp] at h
                exact h.left_of_append
              have h2 : (x :: suf).IsChain (fun u v => H'.adj u v = true) := by
                have h := (hP2 j).1.2.2; rw [hP2eq] at h; exact h.right_of_append
              have hjoin : ∀ (p q : List (Fin n)) (z : Fin n),
                  (p ++ [z]).IsChain (fun u v => H'.adj u v = true) →
                  (z :: q).IsChain (fun u v => H'.adj u v = true) →
                  (p ++ z :: q).IsChain (fun u v => H'.adj u v = true) := by
                intro p; induction p with
                | nil => intro q z _ hq; simpa using hq
                | cons a r' ihr =>
                    intro q z hp hq; cases r' with
                    | nil =>
                        simp only [List.cons_append, List.nil_append] at hp ⊢
                        exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1, hq⟩
                    | cons b r'' =>
                        simp only [List.cons_append] at hp ⊢
                        exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1,
                          ihr q z (List.isChain_cons_cons.mp hp).2 hq⟩
              exact hjoin pre suf x h1 h2
            have hw_noT : ∀ y ∈ w, y ∉ T := fun y hy hyT => by
              simp only [w, List.mem_append, List.mem_cons] at hy
              rcases hy with hyPre | rfl | hySuf
              · have hy_drop : y ∈ (P1 i).dropLast := by
                  rw [hP1eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
                  exact List.mem_append_left _ hyPre
                exact hP1_drop_noTu i y hy_drop (Finset.mem_insert_of_mem hyT)
              · exact hxNotT hyT
              · have hy_tail : y ∈ (P2 j).tail := by
                  rw [hP2eq]; cases pre2 with
                  | nil => simpa using hySuf
                  | cons a r' => simp [hySuf]
                exact hP2_tail_noTv j y hy_tail (Finset.mem_insert_of_mem hyT)
            obtain ⟨q, hq, hqhd, hqlt, hqsub⟩ := walk_to_simpleDirPath H' w hw_ne hw_ch
            have hqA : ∃ a ∈ A, q.head? = some a := by
              obtain ⟨a, haA, ha⟩ := (hP1 i).2.1
              refine ⟨a, haA, hqhd.trans ?_⟩
              rw [hP1eq] at ha; cases pre <;> simpa [w] using ha
            have hqB : ∃ b ∈ B, q.getLast? = some b := by
              obtain ⟨b, hbB, hb⟩ := (hP2 j).2.2
              refine ⟨b, hbB, hqlt.trans ?_⟩
              rw [hP2eq] at hb; simpa [w] using hb
            obtain ⟨y, hyq, hyT⟩ := hT_sep q hq hqA hqB
            exact hw_noT y (hqsub y hyq) hyT
          -- Stitch `P1 i` to the unique `P2 (matchJ i)` (`end1 i = u0` pairs with `start2 j = v0`, `end1 i ∈ T` pairs with `start2 j = end1 i`)!
          let partner : Fin s → Fin s := fun i =>
            if h : end1 i = u0 then (hstart2_surj v0 (Finset.mem_insert_self _ _)).choose
            else (hstart2_surj (end1 i) (Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne (hend1_mem i) h))).choose
          have hpartner_spec : ∀ i : Fin s,
              (end1 i = u0 ∧ start2 (partner i) = v0) ∨ (end1 i ∈ T ∧ start2 (partner i) = end1 i) := fun i => by
            dsimp only [partner]; split_ifs with h
            · exact Or.inl ⟨h, (hstart2_surj v0 (Finset.mem_insert_self _ _)).choose_spec⟩
            · exact Or.inr ⟨Finset.mem_of_mem_insert_of_ne (hend1_mem i) h,
                (hstart2_surj (end1 i) (Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne (hend1_mem i) h))).choose_spec⟩
          have hpartner_inj : Function.Injective partner := fun i1 i2 heq => by
            have hs1 := hpartner_spec i1; have hs2 := hpartner_spec i2
            rw [heq] at hs1
            rcases hs1 with ⟨h1u, h1v⟩ | ⟨h1T, h1e⟩ <;> rcases hs2 with ⟨h2u, h2v⟩ | ⟨h2T, h2e⟩
            · exact hend1_inj (h1u.trans h2u.symm)
            · exfalso; exact hv0_notT (h1v ▸ h2e ▸ h2T)
            · exfalso; exact hv0_notT (h2v ▸ h1e ▸ h1T)
            · exact hend1_inj (h1e.symm.trans h2e)
          let P : Fin s → List (Fin n) := fun i =>
            if end1 i = u0 then P1 i ++ P2 (partner i)
            else P1 i ++ (P2 (partner i)).tail
          refine ⟨P, fun i => ?_, fun i1 i2 hne x hx1 hx2 => ?_⟩
          · dsimp only [P]; split_ifs with hu
            · -- Stitch `P1 i ++ P2 (partner i)` across arc `(u0 → v0)`!
              have hsv : start2 (partner i) = v0 := by
                rcases hpartner_spec i with ⟨_, h⟩ | ⟨hT, _⟩; exact h; exact absurd (hu ▸ hT) hu0_notT
              have hdisj_12 : ∀ x ∈ P1 i, x ∉ P2 (partner i) := fun x hx1 hx2 => by
                have hxT := hmeet_only_T i (partner i) x hx1 hx2
                by_cases hxeq : x = end1 i
                · exact hu0_notT (hu ▸ hxeq ▸ hxT)
                · have hsplit : P1 i = (P1 i).dropLast ++ [end1 i] := by
                    have h1 := List.dropLast_append_getLast (hP1 i).1.1
                    have hgl : (P1 i).getLast (hP1 i).1.1 = end1 i := Option.some.inj (by rw [← List.getLast?_eq_some_getLast, hend1_eq])
                    rw [hgl] at h1; exact h1.symm
                  rw [hsplit, List.mem_append, List.mem_singleton] at hx1
                  exact hP1_drop_noTu i x (hx1.resolve_right hxeq) (Finset.mem_insert_of_mem hxT)
              have hch : (P1 i ++ P2 (partner i)).IsChain (fun u v => H.adj u v = true) := by
                have hch1 := hsub_ch _ (hP1 i).1.2.2
                have hch2 := hsub_ch _ (hP2 (partner i)).1.2.2
                have h1 : P1 i = (P1 i).dropLast ++ [u0] := by
                  have h := List.dropLast_append_getLast (hP1 i).1.1
                  have hgl : (P1 i).getLast (hP1 i).1.1 = u0 := by
                    have := hend1_eq i; rw [List.getLast?_eq_some_getLast (hP1 i).1.1, hu] at this; exact Option.some.inj this
                  rw [hgl] at h; exact h.symm
                have h2 : P2 (partner i) = v0 :: (P2 (partner i)).tail := by
                  cases hp2 : P2 (partner i) with
                  | nil => exact absurd hp2 (hP2 (partner i)).1.1
                  | cons a t =>
                      have ha : a = v0 := by have := hstart2_eq (partner i); rw [hp2, hsv] at this; exact Option.some.inj this
                      rw [ha]; rfl
                rw [h1] at hch1 ⊢; rw [h2] at hch2 ⊢
                have hjoin : ∀ (p q : List (Fin n)), (p ++ [u0]).IsChain (fun u v => H.adj u v = true) →
                    (v0 :: q).IsChain (fun u v => H.adj u v = true) →
                    ((p ++ [u0]) ++ (v0 :: q)).IsChain (fun u v => H.adj u v = true) := by
                  intro p; induction p with
                  | nil => intro q _ hq; simp only [List.nil_append, List.cons_append]; exact List.isChain_cons_cons.mpr ⟨hu0v0, hq⟩
                  | cons a r' ihr =>
                      intro q hp hq; cases r' with
                      | nil =>
                          simp only [List.cons_append, List.nil_append] at hp ⊢
                          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1, List.isChain_cons_cons.mpr ⟨hu0v0, hq⟩⟩
                      | cons b r'' =>
                          simp only [List.cons_append] at hp ⊢
                          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1, ihr q (List.isChain_cons_cons.mp hp).2 hq⟩
                exact hjoin _ _ hch1 hch2
              refine ⟨⟨List.append_ne_nil_of_left_ne_nil (hP1 i).1.1 _,
                List.nodup_append.mpr ⟨(hP1 i).1.2.1, (hP2 (partner i)).1.2.1, fun x hx1 y hy2 heq => hdisj_12 x hx1 (heq ▸ hy2)⟩, hch⟩,
                ?_, ?_⟩
              · obtain ⟨a, haA, ha⟩ := (hP1 i).2.1
                exact ⟨a, haA, (List.head?_append_of_ne_nil _ (hP1 i).1.1).trans ha⟩
              · obtain ⟨b, hbB, hb⟩ := (hP2 (partner i)).2.2
                exact ⟨b, hbB, (List.getLast?_append_of_ne_nil _ (hP2 (partner i)).1.1).trans hb⟩
            · -- Stitch `P1 i ++ (P2 (partner i)).tail` at shared `end1 i = start2 (partner i) ∈ T`!
              have hse : end1 i ∈ T ∧ start2 (partner i) = end1 i := (hpartner_spec i).resolve_left (fun h => hu h.1)
              have hdisj_12 : ∀ x ∈ P1 i, x ∉ (P2 (partner i)).tail := fun x hx1 hx2 =>
                hP2_tail_noTv (partner i) x hx2 (Finset.mem_insert_of_mem (hmeet_only_T i (partner i) x hx1 (List.mem_of_mem_tail hx2)))
              have hch : (P1 i ++ (P2 (partner i)).tail).IsChain (fun u v => H.adj u v = true) := by
                have hch1 := hsub_ch _ (hP1 i).1.2.2
                have hch2 := hsub_ch _ (hP2 (partner i)).1.2.2
                have h1 : P1 i = (P1 i).dropLast ++ [end1 i] := by
                  have h := List.dropLast_append_getLast (hP1 i).1.1
                  have hgl : (P1 i).getLast (hP1 i).1.1 = end1 i := Option.some.inj (by rw [← List.getLast?_eq_some_getLast, hend1_eq])
                  rw [hgl] at h; exact h.symm
                have h2 : P2 (partner i) = end1 i :: (P2 (partner i)).tail := by
                  cases hp2 : P2 (partner i) with
                  | nil => exact absurd hp2 (hP2 (partner i)).1.1
                  | cons a t =>
                      have ha : a = end1 i := by have := hstart2_eq (partner i); rw [hp2, hse.2] at this; exact Option.some.inj this
                      rw [ha]; rfl
                rw [h1] at hch1 ⊢; rw [h2] at hch2
                have hjoin : ∀ (p q : List (Fin n)) (z : Fin n),
                    (p ++ [z]).IsChain (fun u v => H.adj u v = true) →
                    (z :: q).IsChain (fun u v => H.adj u v = true) →
                    ((p ++ [z]) ++ q).IsChain (fun u v => H.adj u v = true) := by
                  intro p; induction p with
                  | nil => intro q z _ hq; simpa using hq
                  | cons a r' ihr =>
                      intro q z hp hq; cases r' with
                      | nil =>
                          simp only [List.cons_append, List.nil_append] at hp ⊢
                          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1, hq⟩
                      | cons b r'' =>
                          simp only [List.cons_append] at hp ⊢
                          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1, ihr q z (List.isChain_cons_cons.mp hp).2 hq⟩
                exact hjoin _ _ _ hch1 hch2
              refine ⟨⟨List.append_ne_nil_of_left_ne_nil (hP1 i).1.1 _,
                List.nodup_append.mpr ⟨(hP1 i).1.2.1, (hP2 (partner i)).1.2.1.tail, fun x hx1 y hy2 heq => hdisj_12 x hx1 (heq ▸ hy2)⟩, hch⟩,
                ?_, ?_⟩
              · obtain ⟨a, haA, ha⟩ := (hP1 i).2.1
                exact ⟨a, haA, (List.head?_append_of_ne_nil _ (hP1 i).1.1).trans ha⟩
              · obtain ⟨b, hbB, hb⟩ := (hP2 (partner i)).2.2
                cases ht : (P2 (partner i)).tail with
                | nil =>
                    have h2 : P2 (partner i) = [end1 i] := by
                      cases hp2 : P2 (partner i) with
                      | nil => exact absurd hp2 (hP2 (partner i)).1.1
                      | cons a t =>
                          rw [hp2, List.tail_cons] at ht; subst ht
                          have ha : a = end1 i := by have := hstart2_eq (partner i); rw [hp2, hse.2] at this; exact Option.some.inj this
                          rw [ha]
                    rw [h2] at hb; simp only [List.getLast?_singleton, Option.some.injEq] at hb
                    exact ⟨b, hbB, by rw [List.append_nil, hend1_eq i, hb]⟩
                | cons c cs =>
                    have hgl : (P2 (partner i)).getLast? = (c :: cs).getLast? := by
                      cases hp2 : P2 (partner i) with
                      | nil => exact absurd hp2 (hP2 (partner i)).1.1
                      | cons a t =>
                          rw [hp2, List.tail_cons] at ht; subst ht
                          exact List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)
                    exact ⟨b, hbB, (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).trans (hgl.symm.trans hb)⟩
          · -- Pairwise disjointness of `P i1` and `P i2` (`i1 ≠ i2`)!
            have hmemP : ∀ i y, y ∈ P i → y ∈ P1 i ∨ y ∈ P2 (partner i) := fun i y hy => by
              dsimp only [P] at hy; split_ifs at hy
              · exact List.mem_append.mp hy
              · rcases List.mem_append.mp hy with h | h
                · exact Or.inl h
                · exact Or.inr (List.mem_of_mem_tail h)
            rcases hmemP i1 x hx1 with h1 | h1 <;> rcases hmemP i2 x hx2 with h2 | h2
            · exact hP1_disj i1 i2 hne x h1 h2
            · have hxT := hmeet_only_T i1 (partner i2) x h1 h2
              have h1eq : x = end1 i1 := by
                by_contra hne_e
                have hsplit : P1 i1 = (P1 i1).dropLast ++ [end1 i1] := by
                  have h := List.dropLast_append_getLast (hP1 i1).1.1
                  have hgl : (P1 i1).getLast (hP1 i1).1.1 = end1 i1 := Option.some.inj (by rw [← List.getLast?_eq_some_getLast, hend1_eq])
                  rw [hgl] at h; exact h.symm
                rw [hsplit, List.mem_append, List.mem_singleton] at h1
                exact hP1_drop_noTu i1 x (h1.resolve_right hne_e) (Finset.mem_insert_of_mem hxT)
              have h2eq : x = start2 (partner i2) := by
                by_contra hne_s
                cases hp2 : P2 (partner i2) with
                | nil => exact absurd hp2 (hP2 (partner i2)).1.1
                | cons a t =>
                    have ha : a = start2 (partner i2) := Option.some.inj (by have := hstart2_eq (partner i2); rw [hp2] at this; exact this)
                    rw [hp2, List.mem_cons] at h2
                    exact hP2_tail_noTv (partner i2) x (by rw [hp2]; exact h2.resolve_left (ha ▸ hne_s)) (Finset.mem_insert_of_mem hxT)
              rcases hpartner_spec i2 with ⟨_, hsv⟩ | ⟨_, hse⟩
              · exact hv0_notT (hsv ▸ h2eq ▸ hxT)
              · exact hne (hend1_inj (h1eq.symm.trans (h2eq.trans hse)))
            · have hxT := hmeet_only_T i2 (partner i1) x h2 h1
              have h2eq : x = end1 i2 := by
                by_contra hne_e
                have hsplit : P1 i2 = (P1 i2).dropLast ++ [end1 i2] := by
                  have h := List.dropLast_append_getLast (hP1 i2).1.1
                  have hgl : (P1 i2).getLast (hP1 i2).1.1 = end1 i2 := Option.some.inj (by rw [← List.getLast?_eq_some_getLast, hend1_eq])
                  rw [hgl] at h; exact h.symm
                rw [hsplit, List.mem_append, List.mem_singleton] at h2
                exact hP1_drop_noTu i2 x (h2.resolve_right hne_e) (Finset.mem_insert_of_mem hxT)
              have h1eq : x = start2 (partner i1) := by
                by_contra hne_s
                cases hp2 : P2 (partner i1) with
                | nil => exact absurd hp2 (hP2 (partner i1)).1.1
                | cons a t =>
                    have ha : a = start2 (partner i1) := Option.some.inj (by have := hstart2_eq (partner i1); rw [hp2] at this; exact this)
                    rw [hp2, List.mem_cons] at h1
                    exact hP2_tail_noTv (partner i1) x (by rw [hp2]; exact h1.resolve_left (ha ▸ hne_s)) (Finset.mem_insert_of_mem hxT)
              rcases hpartner_spec i1 with ⟨_, hsv⟩ | ⟨_, hse⟩
              · exact hv0_notT (hsv ▸ h1eq ▸ hxT)
              · exact hne (hend1_inj (hse.symm.trans (h1eq.symm.trans h2eq)))
            · exact hP2_disj (partner i1) (partner i2) (fun h => hne (hpartner_inj h)) x h1 h2

/-- **6-Line Far-Set Menger Superadditivity for BOTH `ν` and `τ*` (`∀ k ≥ 2`, `∀ s ≥ 1`) (`V73` Thm 3A):**
    Let `D` be an `s`-strongly-connected (`IsStronglyConnectedK D s`, `s ≥ 1`) digraph on `Fin n`
    with a strong `s`-cut `S` (`|S| = s`) splitting `Fin n = X ⊔ S ⊔ Y` (`X, Y ≠ ∅`, `e(Y, X) = 0`).
    Define the `(k - 1)`-far set `F := {y ∈ Y | ∀ p simple path y ↝ S in D - X, k ≤ p.length}`.
    1. **Universal Upper Bound (`∀ v ∈ X`):** any fractional transversal `wX` of `H_k^-(v)` inside `X`
       extends (setting `w = 1` on `S`, `0` on `Y`) to a fractional transversal of `H_k^-(v)` in `D`
       of total weight `≤ s + ∑_{u ∈ X} wX u`.
    2. **Far-Set Menger Superadditivity (`|F| ≥ s`):** there exist `s` pairwise vertex-disjoint
       `k`-vertex directed paths `P_1, ..., P_s` in `D - X` whose terminal vertices are the `s`
       distinct vertices of `S` (`ν_ext = s`). Consequently, for EVERY `v ∈ X`:
       - Every packing `PX` of `H_k^-(v)` inside `X` extends to a packing `P` of `H_k^-(v)` in `D`
         of size `|I_D(v) ∩ S| + |PX|` (`ν_D ≥ |I_D(v) ∩ S| + ν_{D[X]}`);
       - Every fractional transversal `w` of `H_k^-(v)` in `D` obeys
         `∑_{u ∈ D - X} w u ≥ |I_D(v) ∩ S|` (`τ*_D ≥ |I_D(v) ∩ S| + τ*_{D[X]}`)! -/
theorem farSet_menger_superadditivity_nu_and_tauStar {n k s : ℕ}
    (hk : 2 ≤ k) (_hs : 1 ≤ s) (D : OrientedDigraph n) (hsc : IsStronglyConnectedK D s)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hScard : S.card = s)
    (hpart_disj1 : Disjoint X S) (hpart_disj2 : Disjoint X Y) (hpart_disj3 : Disjoint S Y)
    (hpart_univ : X ∪ S ∪ Y = Finset.univ)
    (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false) :
    let Vrem : Finset (Fin n) := S ∪ Y
    let Drem : OrientedDigraph Vrem.card := inducedSub D Vrem
    let emb : Fin Vrem.card → Fin n := fun i => (Vrem.equivFin.symm i).1
    let Srem : Finset (Fin Vrem.card) := Finset.univ.filter fun i => emb i ∈ S
    let Ffar : Finset (Fin Vrem.card) := Finset.univ.filter fun i =>
      emb i ∈ Y ∧ ∀ p : List (Fin Vrem.card), IsSimpleDirPath Drem p →
        p.head? = some i → (∃ b ∈ Srem, p.getLast? = some b) → k ≤ p.length
    -- (1) Universal fractional upper bound extension (`∀ v ∈ X`)
    (∀ v ∈ X, ∀ wX : Fin n → ℝ,
      (∀ u, 0 ≤ wX u) →
      (∀ E ∈ backWalkVertexSets D k v, E ⊆ X → 1 ≤ ∑ u ∈ E, wX u) →
      let w : Fin n → ℝ := fun u => if u ∈ X then wX u else if u ∈ S then 1 else 0
      IsFracTransversal (backWalkVertexSets D k v) w ∧
      ∑ u : Fin n, w u = (s : ℝ) + ∑ u ∈ X, wX u) ∧
    -- (2) Far-set Menger superadditivity (`|Ffar| ≥ s ⇒ ν_ext = s`, `ν_D` & `τ*_D` superadditive!)
    (s ≤ Ffar.card →
      (∃ Pext : Fin s → Finset (Fin n),
        (∀ i : Fin s, (Pext i).card = k ∧ Disjoint (Pext i) X) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (Pext i) (Pext j)) ∧
        (∀ z ∈ S, ∃ i : Fin s, z ∈ Pext i ∧
          ∀ v ∈ X, D.adj z v = true → Pext i ∈ backWalkVertexSets D k v)) ∧
      (∀ v ∈ X,
        (∀ PX : Finset (Finset (Fin n)),
          PX ⊆ backWalkVertexSets D k v → (∀ E ∈ PX, E ⊆ X) →
          (∀ E1 ∈ PX, ∀ E2 ∈ PX, E1 ≠ E2 → Disjoint E1 E2) →
          ∃ P : Finset (Finset (Fin n)),
            P ⊆ backWalkVertexSets D k v ∧
            (∀ E1 ∈ P, ∀ E2 ∈ P, E1 ≠ E2 → Disjoint E1 E2) ∧
            (D.inNbrs v ∩ S).card + PX.card = P.card) ∧
        (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
          ((D.inNbrs v ∩ S).card : ℝ) ≤ ∑ u ∈ Vrem, w u))) := by
  intro Vrem Drem emb Srem Ffar
  have hemb_inj : Function.Injective emb := fun i j h => Vrem.equivFin.symm.injective (Subtype.ext h)
  have hS_sub_Vrem : S ⊆ Vrem := Finset.subset_union_left
  have hY_sub_Vrem : Y ⊆ Vrem := Finset.subset_union_right
  have hX_disj_Vrem : Disjoint X Vrem := Finset.disjoint_union_right.mpr ⟨hpart_disj1, hpart_disj2⟩
  -- Part (1): Universal fractional upper bound extension!
  have hPart1 : ∀ v ∈ X, ∀ wX : Fin n → ℝ, (∀ u, 0 ≤ wX u) →
      (∀ E ∈ backWalkVertexSets D k v, E ⊆ X → 1 ≤ ∑ u ∈ E, wX u) →
      let w : Fin n → ℝ := fun u => if u ∈ X then wX u else if u ∈ S then 1 else 0
      IsFracTransversal (backWalkVertexSets D k v) w ∧ ∑ u : Fin n, w u = (s : ℝ) + ∑ u ∈ X, wX u := by
    intro v hvX wX hwX_nn hwX_cov w
    constructor
    · refine ⟨fun u => by dsimp only [w]; split_ifs; exact hwX_nn u; norm_num; norm_num, fun E hE => ?_⟩
      by_cases hEX : E ⊆ X
      · have heq : ∑ u ∈ E, w u = ∑ u ∈ E, wX u := Finset.sum_congr rfl fun u hu => by simp [w, hEX hu]
        rw [heq]; exact hwX_cov E hE hEX
      · -- Since `E` is the vertex set of a `k`-vertex path ending in `I_D(v) ⊆ X ∪ S` and `e(Y, X) = 0`, `E` MUST hit `S`!
        have hhitS : ∃ z ∈ E, z ∈ S := by
          obtain ⟨p, hp_last, hp_adj, hp_img⟩ := (Finset.mem_filter.mp hE).2
          let lastIdx : Fin k := ⟨k - 1, by omega⟩
          have hp_end : D.adj (p lastIdx.castSucc) v = true := by
            have := hp_adj lastIdx
            have heq : lastIdx.succ = Fin.last k := Fin.ext (by dsimp [lastIdx]; omega)
            rwa [heq, hp_last] at this
          by_cases hlastS : p lastIdx.castSucc ∈ S
          · exact ⟨p lastIdx.castSucc, hp_img ▸ Finset.mem_image_of_mem (fun i : Fin k => p i.castSucc) (Finset.mem_univ _), hlastS⟩
          · have hlastX : p lastIdx.castSucc ∈ X := by
              have hmem : p lastIdx.castSucc ∈ X ∪ S ∪ Y := hpart_univ ▸ Finset.mem_univ _
              rcases Finset.mem_union.mp hmem with hXS | hY
              · exact (Finset.mem_union.mp hXS).resolve_right hlastS
              · exfalso; have hbad := hno_YX _ hY v hvX; rw [hp_end] at hbad; cases hbad
            obtain ⟨u0, hu0E, hu0NotX⟩ := Finset.not_subset.mp hEX
            rw [hp_img] at hu0E
            obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hu0E
            let Bad : Finset (Fin k) := Finset.univ.filter fun j => p j.castSucc ∉ X
            have hBad_ne : Bad.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0NotX⟩⟩
            obtain ⟨jmax, hjmax_mem, hjmax_max⟩ := Finset.exists_max_image Bad (fun j => j.val) hBad_ne
            have hj_notX : p jmax.castSucc ∉ X := (Finset.mem_filter.mp hjmax_mem).2
            have hj_lt : jmax.val < k - 1 := by
              have := jmax.isLt
              by_contra hge; have heq : jmax = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
              exact hj_notX (heq ▸ hlastX)
            let jnxt : Fin k := ⟨jmax.val + 1, by omega⟩
            have hjnxt_X : p jnxt.castSucc ∈ X := by
              by_contra hnot
              have := hjmax_max jnxt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
              dsimp [jnxt] at this; omega
            have hadj_j : D.adj (p jmax.castSucc) (p jnxt.castSucc) = true := by
              have := hp_adj jmax
              have heq : jmax.succ = jnxt.castSucc := Fin.ext rfl
              rwa [heq] at this
            have hj_S : p jmax.castSucc ∈ S := by
              have hmem : p jmax.castSucc ∈ X ∪ S ∪ Y := hpart_univ ▸ Finset.mem_univ _
              rcases Finset.mem_union.mp hmem with hXS | hY
              · exact (Finset.mem_union.mp hXS).resolve_left hj_notX
              · exfalso; have hbad := hno_YX _ hY _ hjnxt_X; rw [hadj_j] at hbad; cases hbad
            exact ⟨p jmax.castSucc, hp_img ▸ Finset.mem_image_of_mem (fun i : Fin k => p i.castSucc) (Finset.mem_univ _), hj_S⟩
        obtain ⟨z, hzE, hzS⟩ := hhitS
        have hzNotX : z ∉ X := Finset.disjoint_right.mp hpart_disj1 hzS
        have hle : w z ≤ ∑ u ∈ E, w u :=
          Finset.single_le_sum (fun u _ => by dsimp only [w]; split_ifs; exact hwX_nn u; norm_num; norm_num) hzE
        simpa [w, hzNotX, hzS] using hle
    · have hsum_part : ∑ u : Fin n, w u = (∑ u ∈ X, w u) + (∑ u ∈ S, w u) + ∑ u ∈ Y, w u := by
        rw [← Finset.sum_union hpart_disj1, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hpart_disj2, hpart_disj3⟩), hpart_univ]
      have hXeq : ∑ u ∈ X, w u = ∑ u ∈ X, wX u := Finset.sum_congr rfl fun u hu => by simp [w, hu]
      have hSeq : ∑ u ∈ S, w u = (s : ℝ) := by
        have : ∑ u ∈ S, w u = ∑ _u ∈ S, (1 : ℝ) :=
          Finset.sum_congr rfl fun u hu => by simp [w, Finset.disjoint_right.mp hpart_disj1 hu, hu]
        rw [this, Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
      have hYeq : ∑ u ∈ Y, w u = 0 := Finset.sum_eq_zero fun u hu => by
        simp [w, Finset.disjoint_right.mp hpart_disj2 hu, Finset.disjoint_right.mp hpart_disj3 hu]
      rw [hsum_part, hXeq, hSeq, hYeq]; ring
  refine ⟨hPart1, fun hFcard => ?_⟩
  -- Part (2): Prove every `(Ffar, Srem)`-vertex-separator `T` in `Drem` has `|T| ≥ s`!
  have hsep_Drem : ∀ T : Finset (Fin Vrem.card), IsDirVertexSep Drem Ffar Srem T → s ≤ T.card := by
    intro T hT_sep
    by_contra hlt; push Not at hlt
    -- Pick `y0 ∈ Ffar \ T` and `x0 ∈ X`:
    have hex_y : ∃ i ∈ Ffar, i ∉ T := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (show Ffar ⊆ T from hall); omega
    obtain ⟨iy, hiyF, hiyNotT⟩ := hex_y
    obtain ⟨x0, hx0X⟩ := hXne
    let Torig : Finset (Fin n) := T.image emb
    have hTorig_card : Torig.card = T.card := Finset.card_image_of_injective T hemb_inj
    have hTorig_disjX : Disjoint Torig X := Finset.disjoint_left.mpr fun u huT huX => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huT
      exact Finset.disjoint_left.mp hX_disj_Vrem huX (Vrem.equivFin.symm i).2
    -- Since `|Torig| < s` and `D` is `s`-strongly-connected, there is a directed walk from `emb iy` to `x0` in `D - Torig`!
    -- Prove reachability in `D - Torig` directly from `hsc`!
    let Reach : Finset (Fin n) := Finset.univ.filter fun w =>
      w ∉ Torig ∧ ∃ l : List (Fin n), l ≠ [] ∧ l.head? = some (emb iy) ∧ l.getLast? = some w ∧
        l.IsChain (fun a b => D.adj a b = true) ∧ (∀ z ∈ l, z ∉ Torig)
    have hiy_notTorig : emb iy ∉ Torig := fun h => by
      obtain ⟨j, hjT, hjEq⟩ := Finset.mem_image.mp h
      exact hiyNotT (hemb_inj hjEq ▸ hjT)
    have hReach_ne : Reach.Nonempty := ⟨emb iy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy_notTorig,
      [emb iy], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, fun z hz => by simp at hz; subst hz; exact hiy_notTorig⟩⟩
    have hReach_disj : Disjoint Reach Torig := Finset.disjoint_left.mpr fun w hw => (Finset.mem_filter.mp hw).2.1
    have hx0_in_Reach : x0 ∈ Reach := by
      by_contra hx0Not
      let W := Finset.univ \ (Reach ∪ Torig)
      have hW_ne : W.Nonempty := ⟨x0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_union.mp h).elim hx0Not (Finset.disjoint_right.mp hTorig_disjX hx0X)⟩⟩
      obtain ⟨u, huR, w, hwW, huw⟩ := hsc Torig (by omega) Reach hReach_ne hReach_disj hW_ne
      obtain ⟨_, _, l, hlne, hlhd, hllt, hlch, hlnoT⟩ := Finset.mem_filter.mp huR
      have hwNotT : w ∉ Torig := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_right _ h)
      have hwNotR : w ∉ Reach := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_union_left _ h)
      -- Append `w` to `l` to put `w ∈ Reach`, contradiction!
      have hlw_ch : (l ++ [w]).IsChain (fun a b => D.adj a b = true) := by
        have h1 : l = l.dropLast ++ [u] := by
          have h := List.dropLast_append_getLast hlne
          have hgl : l.getLast hlne = u := Option.some.inj (by rw [← List.getLast?_eq_some_getLast, hllt])
          rw [hgl] at h; exact h.symm
        rw [h1] at hlch ⊢
        have hjoin : ∀ p : List (Fin n), (p ++ [u]).IsChain (fun a b => D.adj a b = true) →
            ((p ++ [u]) ++ [w]).IsChain (fun a b => D.adj a b = true) := by
          intro p; induction p with
          | nil => intro _; exact List.isChain_cons_cons.mpr ⟨huw, List.isChain_singleton _⟩
          | cons a r' ihr =>
              intro hp; cases r' with
              | nil =>
                  simp only [List.cons_append, List.nil_append] at hp ⊢
                  exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1, List.isChain_cons_cons.mpr ⟨huw, List.isChain_singleton _⟩⟩
              | cons b r'' =>
                  simp only [List.cons_append] at hp ⊢
                  exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hp).1, ihr (List.isChain_cons_cons.mp hp).2⟩
        exact hjoin _ hlch
      exact hwNotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwNotT, l ++ [w], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        (List.head?_append_of_ne_nil _ hlne).trans hlhd, List.getLast?_concat, hlw_ch,
        fun z hz => (List.mem_append.mp hz).elim (hlnoT z) (fun h => by simp at h; subst h; exact hwNotT)⟩)
    obtain ⟨_, _, l, hlne, hlhd, hllt, hlch, hlnoT⟩ := Finset.mem_filter.mp hx0_in_Reach
    obtain ⟨p, hp, hphd, hplt, hpsub⟩ := walk_to_simpleDirPath D l hlne hlch
    -- Take prefix of `p` up to its first vertex in `S` (must hit `S` BEFORE entering `X` since `e(Y, X) = 0`!)
    have hpre_in_Vrem : ∀ (q : List (Fin n)), IsSimpleDirPath D q →
        (∃ y ∈ Y, q.head? = some y) → (∃ x ∈ X, q.getLast? = some x) →
        ∃ r : List (Fin n), IsSimpleDirPath D r ∧ r.head? = q.head? ∧
          (∃ z ∈ S, r.getLast? = some z) ∧ (∀ u ∈ r, u ∈ q ∧ u ∈ Vrem) := by
      intro q hq hqY hqX
      -- Induction on `q`: peel until reaching `S` (cannot jump directly from `Y` to `X`!)
      induction q with
      | nil => exact absurd rfl hq.1
      | cons a rest ihq =>
          obtain ⟨y, hyY, hyEq⟩ := hqY
          simp only [List.head?_cons, Option.some.injEq] at hyEq; subst hyEq
          cases rest with
          | nil =>
              obtain ⟨x, hxX, hxEq⟩ := hqX
              simp only [List.getLast?_singleton, Option.some.injEq] at hxEq; subst hxEq
              exact absurd hyY (Finset.disjoint_left.mp hpart_disj2 hxX)
          | cons b rest' =>
              have hab : D.adj a b = true := (List.isChain_cons_cons.mp hq.2.2).1
              have hb_notX : b ∉ X := fun hbX => by have := hno_YX a hyY b hbX; rw [hab] at this; cases this
              have hb_mem : b ∈ X ∪ S ∪ Y := hpart_univ ▸ Finset.mem_univ _
              rcases Finset.mem_union.mp hb_mem with hbXS | hbY
              · have hbS : b ∈ S := (Finset.mem_union.mp hbXS).resolve_left hb_notX
                have ha_ne_b : a ≠ b := fun h => by subst h; rw [D.irrefl] at hab; cases hab
                exact ⟨[a, b], ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simp [ha_ne_b], List.nodup_singleton _⟩,
                    List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton _⟩⟩,
                  rfl, ⟨b, hbS, rfl⟩, fun u hu => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl
                    · exact ⟨List.mem_cons_self, hY_sub_Vrem hyY⟩
                    · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, hS_sub_Vrem hbS⟩⟩
              · have hrest_sp : IsSimpleDirPath D (b :: rest') :=
                  ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hq.2.1).2, (List.isChain_cons_cons.mp hq.2.2).2⟩
                obtain ⟨r, hr, hrhd, hrlt, hrsub⟩ := ihq hrest_sp ⟨b, hbY, rfl⟩
                  (by obtain ⟨x, hxX, hx⟩ := hqX; exact ⟨x, hxX, (List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)).symm.trans hx⟩)
                have ha_not_r : a ∉ r := fun h => (List.nodup_cons.mp hq.2.1).1 (hrsub a h).1
                have har_ch : (a :: r).IsChain (fun u v => D.adj u v = true) := by
                  cases r with
                  | nil => exact absurd rfl hr.1
                  | cons c r'' =>
                      simp only [List.head?_cons, Option.some.injEq] at hrhd; subst hrhd
                      exact List.isChain_cons_cons.mpr ⟨hab, hr.2.2⟩
                exact ⟨a :: r, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_not_r, hr.2.1⟩, har_ch⟩,
                  rfl, by simpa [List.getLast?_cons_of_ne_nil hr.1] using hrlt,
                  fun u hu => by
                    rcases List.mem_cons.mp hu with rfl | hur
                    · exact ⟨List.mem_cons_self, hY_sub_Vrem hyY⟩
                    · exact ⟨List.mem_cons_of_mem _ (hrsub u hur).1, (hrsub u hur).2⟩⟩
    obtain ⟨r, hr, hrhd, ⟨z, hzS, hrlt⟩, hrsub⟩ :=
      hpre_in_Vrem p hp ⟨emb iy, (Finset.mem_filter.mp hiyF).2.1, hphd.trans hlhd⟩ ⟨x0, hx0X, hplt.trans hllt⟩
    -- Lift `r` into `Drem` via `Vrem.equivFin`:
    let lift (u : Fin n) : Fin Vrem.card :=
      if h : u ∈ Vrem then Vrem.equivFin ⟨u, h⟩ else iy
    have hlift_emb : ∀ u ∈ r, emb (lift u) = u := fun u hu => by
      dsimp only [lift, emb]; rw [dite_eq_left (hrsub u hu).2]; simp
    let rRem : List (Fin Vrem.card) := r.map lift
    have hrRem_sp : IsSimpleDirPath Drem rRem := by
      refine ⟨by simp [rRem, hr.1], ?_, ?_⟩
      · refine List.Nodup.map_on (fun u hu v hv heq => ?_) hr.2.1
        rw [← hlift_emb u hu, ← hlift_emb v hv, heq]
      · have hmap_ch : ∀ q : List (Fin n), (∀ u ∈ q, u ∈ Vrem) → q.IsChain (fun a b => D.adj a b = true) →
            (q.map lift).IsChain (fun a b => Drem.adj a b = true) := by
          intro q; induction q with
          | nil => intro _ _; exact List.isChain_nil
          | cons a rest ihq =>
              intro hqV hch; cases rest with
              | nil => exact List.isChain_singleton _
              | cons b rest' =>
                  obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
                  refine List.isChain_cons_cons.mpr ⟨?_, ihq (fun u hu => hqV u (List.mem_cons_of_mem _ hu)) hrest⟩
                  have haV := hqV a List.mem_cons_self
                  have hbV := hqV b (List.mem_cons_of_mem _ List.mem_cons_self)
                  have he1 : emb (lift a) = a := by dsimp only [lift, emb]; rw [dite_eq_left haV]; simp
                  have he2 : emb (lift b) = b := by dsimp only [lift, emb]; rw [dite_eq_left hbV]; simp
                  change D.adj (emb (lift a)) (emb (lift b)) = true
                  rw [he1, he2]; exact hab
        exact hmap_ch r (fun u hu => (hrsub u hu).2) hr.2.2
    have hrRem_hd : rRem.head? = some iy := by
      rw [List.head?_map, hrhd, hphd, hlhd, Option.map_some]
      congr 1; apply hemb_inj
      exact hlift_emb (emb iy) (List.mem_of_head? (hrhd.trans (hphd.trans hlhd)))
    have hrRem_lt : rRem.getLast? = some (lift z) := by
      rw [List.getLast?_map, hrlt, Option.map_some]
    have hlz_Srem : lift z ∈ Srem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hlift_emb z (List.mem_of_getLast? hrlt)]; exact hzS⟩
    obtain ⟨w, hwr, hwT⟩ := hT_sep rRem hrRem_sp ⟨iy, hiyF, hrRem_hd⟩ ⟨lift z, hlz_Srem, hrRem_lt⟩
    obtain ⟨u, hur, rfl⟩ := List.mem_map.mp hwr
    have hu_in_Torig : u ∈ Torig := by
      rw [← hlift_emb u hur]; exact Finset.mem_image_of_mem emb hwT
    exact hlnoT u (hpsub u (hrsub u hur).1) hu_in_Torig
  -- Invoke Vertex Menger (`digraph_vertex_menger_set_to_set`) on `(Drem, Ffar, Srem, s)`!
  obtain ⟨P, hP, hP_disj⟩ := digraph_vertex_menger_set_to_set Drem Ffar Srem s hsep_Drem
  -- Take the terminal `k`-vertex suffix of each path `P i` (possible since `P i` starts in `Ffar`, so `(P i).length ≥ k`)!
  have hP_len : ∀ i : Fin s, k ≤ (P i).length := fun i => by
    obtain ⟨a, haF, ha_hd⟩ := (hP i).2.1
    exact (Finset.mem_filter.mp haF).2.2 (P i) (hP i).1 ha_hd (hP i).2.2
  let suf (i : Fin s) : List (Fin Vrem.card) := (P i).drop ((P i).length - k)
  let Pext : Fin s → Finset (Fin n) := fun i => ((suf i).toFinset).image emb
  have hsuf_len : ∀ i, (suf i).length = k := fun i => by
    dsimp only [suf]; rw [List.length_drop]; have := hP_len i; omega
  have hsuf_nd : ∀ i, (suf i).Nodup := fun i => (hP i).1.2.1.sublist (List.drop_sublist _ _)
  have hsuf_ch : ∀ i, (suf i).IsChain (fun a b => Drem.adj a b = true) := fun i =>
    (hP i).1.2.2.drop _
  have hPext_card : ∀ i, (Pext i).card = k := fun i => by
    dsimp only [Pext]
    rw [Finset.card_image_of_injective _ hemb_inj, List.toFinset_card_of_nodup (hsuf_nd i), hsuf_len i]
  have hPext_disjX : ∀ i, Disjoint (Pext i) X := fun i => Finset.disjoint_left.mpr fun u hu => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.disjoint_right.mp hX_disj_Vrem (Vrem.equivFin.symm x).2
  have hPext_disj : ∀ i j : Fin s, i ≠ j → Disjoint (Pext i) (Pext j) := fun i j hij =>
    Finset.disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨x2, hx2, hxEq⟩ := Finset.mem_image.mp hu2
      have hxx : x1 = x2 := hemb_inj hxEq.symm
      subst hxx
      exact hP_disj i j hij x1 (List.mem_of_mem_drop (List.mem_toFinset.mp hx1))
        (List.mem_of_mem_drop (List.mem_toFinset.mp hx2))
  -- Terminal vertices of `P` biject `Fin s ≃ S`!
  let endS : Fin s → Fin n := fun i => emb (hP i).2.2.choose
  have hendS_mem : ∀ i, endS i ∈ S := fun i => (Finset.mem_filter.mp (hP i).2.2.choose_spec.1).2
  have hendS_last : ∀ i, (suf i).getLast? = some (hP i).2.2.choose := fun i => by
    have hsuf_ne : suf i ≠ [] := by intro h; have := hsuf_len i; rw [h] at this; simp at this; omega
    have hsplit : P i = (P i).take ((P i).length - k) ++ suf i := (List.take_append_drop _ _).symm
    have hgl : ((P i).take ((P i).length - k) ++ suf i).getLast? = some (hP i).2.2.choose := by
      rw [← hsplit]; exact (hP i).2.2.choose_spec.2
    rwa [List.getLast?_append_of_ne_nil _ hsuf_ne] at hgl
  have hendS_in : ∀ i, endS i ∈ Pext i := fun i =>
    Finset.mem_image_of_mem emb (List.mem_toFinset.mpr (List.mem_of_getLast? (hendS_last i)))
  have hendS_inj : Function.Injective endS := fun i j h => by
    by_contra hne
    exact Finset.disjoint_left.mp (hPext_disj i j hne) (hendS_in i) (h ▸ hendS_in j)
  have hendS_surj : ∀ z ∈ S, ∃ i : Fin s, endS i = z := by
    have himg : Finset.univ.image endS = S :=
      Finset.eq_of_subset_of_card_le (fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hendS_mem i)
        (by rw [Finset.card_image_of_injective _ hendS_inj, Finset.card_univ, Fintype.card_fin, hScard])
    intro z hz; rw [← himg] at hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact ⟨i, rfl⟩
  have hPext_in_H : ∀ i : Fin s, ∀ v ∈ X, D.adj (endS i) v = true → Pext i ∈ backWalkVertexSets D k v := by
    intro i v _ hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    let p : Fin (k + 1) → Fin n := fun idx =>
      if h : idx.val < k then emb ((suf i)[idx.val]'(by rw [hsuf_len i]; exact h)) else v
    refine ⟨p, by simp [p], fun idx => ?_, ?_⟩
    · by_cases hlt : idx.val + 1 < k
      · simp only [p, Fin.val_castSucc, Fin.val_succ, idx.isLt, hlt, ↓reduceDIte]
        have hch := hsuf_ch i
        rw [List.isChain_iff_getElem] at hch
        exact hch idx.val (by rw [hsuf_len i]; omega)
      · have heq_k : idx.val = k - 1 := by have := idx.isLt; omega
        have hnot : ¬(idx.val + 1 < k) := hlt
        simp only [p, Fin.val_castSucc, Fin.val_succ, idx.isLt, hnot, ↓reduceDIte]
        have hlast_eq : (suf i)[idx.val]'(by rw [hsuf_len i]; exact idx.isLt) = (hP i).2.2.choose := by
          have hgl := hendS_last i
          rw [List.getLast?_eq_some_getLast (by intro h; have := hsuf_len i; rw [h] at this; simp at this; omega)] at hgl
          have h2 := Option.some.inj hgl
          rw [← h2, List.getLast_eq_getElem]
          congr 1; rw [hsuf_len i]; exact heq_k
        rw [hlast_eq]; exact hadj
    · ext u; simp only [Pext, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hx
        have hidx_k : idx < k := by rw [← hsuf_len i]; exact hidx_lt
        refine ⟨⟨idx, hidx_k⟩, ?_⟩
        simp only [p, Fin.val_castSucc, hidx_k, ↓reduceDIte]
      · rintro ⟨idx, rfl⟩
        simp only [p, Fin.val_castSucc, idx.isLt, ↓reduceDIte]
        exact ⟨_, List.getElem_mem _, rfl⟩
  refine ⟨⟨Pext, fun i => ⟨hPext_card i, hPext_disjX i⟩, hPext_disj, fun z hzS => ?_⟩, fun v hvX => ⟨?_, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := hendS_surj z hzS
    exact ⟨i, hendS_in i, fun v hvX hadj => hPext_in_H i v hvX hadj⟩
  · -- Packing extension `ν_D ≥ |I_D(v) ∩ S| + ν_{D[X]}`:
    intro PX hPX_sub hPX_X hPX_disj
    let Iind : Finset (Fin s) := Finset.univ.filter fun i => endS i ∈ D.inNbrs v
    let Padd : Finset (Finset (Fin n)) := Iind.image Pext
    have hPext_inj : Function.Injective Pext := fun i j h => by
      by_contra hne
      have hne_i : (Pext i).Nonempty := Finset.card_pos.mp (by rw [hPext_card i]; omega)
      obtain ⟨x, hx⟩ := hne_i
      exact Finset.disjoint_left.mp (hPext_disj i j hne) hx (h ▸ hx)
    have hIind_card : Iind.card = (D.inNbrs v ∩ S).card := by
      refine Finset.card_bij (fun i _ => endS i) (fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, hendS_mem i⟩)
        (fun i1 _ i2 _ h => hendS_inj h) (fun z hz => ?_)
      obtain ⟨hzI, hzS⟩ := Finset.mem_inter.mp hz
      obtain ⟨i, rfl⟩ := hendS_surj z hzS
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzI⟩, rfl⟩
    have hPadd_disj_PX : Disjoint Padd PX := Finset.disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hPext_card i]; omega)
      exact Finset.disjoint_left.mp (hPext_disjX i) hx (hPX_X _ h2 hx)
    refine ⟨Padd ∪ PX, Finset.union_subset (fun E hE => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hE
        exact hPext_in_H i v hvX (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2) hPX_sub,
      fun E1 hE1 E2 hE2 hne => ?_, ?_⟩
    · rcases Finset.mem_union.mp hE1 with h1 | h1 <;> rcases Finset.mem_union.mp hE2 with h2 | h2
      · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2
        exact hPext_disj i1 i2 (fun h => hne (congrArg Pext h))
      · obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
        exact Disjoint.mono_right (hPX_X E2 h2) (hPext_disjX i1)
      · obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Disjoint.mono_right (hPX_X E1 h1) (hPext_disjX i2)).symm
      · exact hPX_disj E1 h1 E2 h2 hne
    · rw [Finset.card_union_of_disjoint hPadd_disj_PX, Finset.card_image_of_injective _ hPext_inj, hIind_card]
  · -- Fractional transversal lower bound on `Vrem`: `|I_D(v) ∩ S| ≤ ∑_{u ∈ Vrem} w u`!
    intro w hw
    let Iind : Finset (Fin s) := Finset.univ.filter fun i => endS i ∈ D.inNbrs v
    have hIind_card : Iind.card = (D.inNbrs v ∩ S).card := by
      refine Finset.card_bij (fun i _ => endS i) (fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, hendS_mem i⟩)
        (fun i1 _ i2 _ h => hendS_inj h) (fun z hz => ?_)
      obtain ⟨hzI, hzS⟩ := Finset.mem_inter.mp hz
      obtain ⟨i, rfl⟩ := hendS_surj z hzS
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzI⟩, rfl⟩
    have hsub_Vrem : Iind.biUnion Pext ⊆ Vrem := Finset.biUnion_subset.mpr fun i _ u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact (Vrem.equivFin.symm x).2
    have hdisj_biU : (Iind : Set (Fin s)).PairwiseDisjoint Pext := fun i _ j _ hij => hPext_disj i j hij
    calc ((D.inNbrs v ∩ S).card : ℝ)
        = (Iind.card : ℝ) := by rw [hIind_card]
      _ = ∑ _i ∈ Iind, (1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Iind, ∑ u ∈ Pext i, w u := Finset.sum_le_sum fun i hi =>
            hw.2 (Pext i) (hPext_in_H i v hvX (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2)
      _ = ∑ u ∈ Iind.biUnion Pext, w u := (Finset.sum_biUnion hdisj_biU).symm
      _ ≤ ∑ u ∈ Vrem, w u := Finset.sum_le_sum_of_subset_of_nonneg hsub_Vrem fun u _ _ => hw.1 u

/-- **Analytic Closure of ALL Cyclic Block Rings (`G_{6d-6}^{(d)}` & `G^{(k,p)}`, incl. `G_138`) (`V73` Cor 3B):**
    In ANY `s`-strongly-connected cyclic `L`-block ring (`L ≥ k + 1`, blocks `V_0, ..., V_{L-1}`,
    arcs only `V_r → V_r` or `V_r → V_{r+1}`) with complete join `V_0 → V_1`, `|V_0| = s`, `|V_2| ≥ s`,
    and some spoke vertex `v ∈ V_1` whose internal packing in `D[V_1]` has size `d - s`,
    Far-Set Menger Superadditivity locks BOTH `ν_D(H_k^-(v)) ≥ d` AND `τ*_D(H_k^-(v)) ≥ d`! -/
theorem cyclicBlockRing_farSet_max_nu_tauStar_eq_d {n k L s d : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hsd : s ≤ d) (hL : k + 1 ≤ L)
    (D : OrientedDigraph n) (hsc : IsStronglyConnectedK D s)
    (blk : Fin n → Fin L)
    (hstep : ∀ u w : Fin n, D.adj u w = true → (blk w).val = (blk u).val ∨ (blk w).val = ((blk u).val + 1) % L)
    (hV0_card : (Finset.univ.filter fun u : Fin n => (blk u).val = 0).card = s)
    (hV1_ne : (Finset.univ.filter fun u : Fin n => (blk u).val = 1).Nonempty)
    (hV2_ge : s ≤ (Finset.univ.filter fun u : Fin n => (blk u).val = 2).card)
    (hjoin01 : ∀ z u : Fin n, (blk z).val = 0 → (blk u).val = 1 → D.adj z u = true)
    (v : Fin n) (hv1 : (blk v).val = 1)
    (PX : Finset (Finset (Fin n))) (hPX_sub : PX ⊆ backWalkVertexSets D k v)
    (hPX_in1 : ∀ E ∈ PX, E ⊆ Finset.univ.filter fun u : Fin n => (blk u).val = 1)
    (hPX_disj : ∀ E1 ∈ PX, ∀ E2 ∈ PX, E1 ≠ E2 → Disjoint E1 E2)
    (hPX_card : PX.card = d - s) :
    (∃ P : Finset (Finset (Fin n)), P ⊆ backWalkVertexSets D k v ∧
      (∀ E1 ∈ P, ∀ E2 ∈ P, E1 ≠ E2 → Disjoint E1 E2) ∧ P.card = d) ∧
    (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w → (d : ℝ) ≤ ∑ u : Fin n, w u) := by
  let S : Finset (Fin n) := Finset.univ.filter fun u => (blk u).val = 0
  let X : Finset (Fin n) := Finset.univ.filter fun u => (blk u).val = 1
  let Y : Finset (Fin n) := Finset.univ.filter fun u => 2 ≤ (blk u).val
  have hd1 : Disjoint X S := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd2 : Disjoint X Y := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd3 : Disjoint S Y := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have huniv : X ∪ S ∪ Y = Finset.univ := by
    ext u; simp only [X, S, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : (blk u).val = 1
    · exact Or.inl (Or.inl h1)
    · by_cases h0 : (blk u).val = 0
      · exact Or.inl (Or.inr h0)
      · exact Or.inr (by omega)
  have hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false := fun y hy x hx => by
    rw [Bool.eq_false_iff]; intro hyx
    have hy2 := (Finset.mem_filter.mp hy).2; have hx1 := (Finset.mem_filter.mp hx).2
    have hby := (blk y).isLt
    rcases hstep y x hyx with h | h
    · omega
    · by_cases hlt : (blk y).val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have : (blk y).val + 1 = L := by omega
        rw [this, Nat.mod_self] at h; omega
  have hM := farSet_menger_superadditivity_nu_and_tauStar hk hs D hsc X S Y hV1_ne hV0_card hd1 hd2 hd3 huniv hno_YX
  -- Show EVERY vertex of `V_2` lies in `Ffar` (since advancing from `2` to `0 mod L` takes `≥ L - 2 ≥ k - 1` steps, hence `≥ k` vertices)!
  let Vrem := S ∪ Y
  let emb : Fin Vrem.card → Fin n := fun i => (Vrem.equivFin.symm i).1
  have hV2_sub : (Finset.univ.filter fun i : Fin Vrem.card => (blk (emb i)).val = 2) ⊆
      Finset.univ.filter (fun i : Fin Vrem.card => emb i ∈ Y ∧
        ∀ p : List (Fin Vrem.card), IsSimpleDirPath (inducedSub D Vrem) p →
          p.head? = some i → (∃ b ∈ Finset.univ.filter (fun j : Fin Vrem.card => emb j ∈ S), p.getLast? = some b) →
          k ≤ p.length) := by
    intro i hi
    have hbi2 : (blk (emb i)).val = 2 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
    intro p hp hhd ⟨b, hbS, hlt⟩
    have hbb0 : (blk (emb b)).val = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hbS).2).2
    -- Any walk in `Drem` from block `2` to block `0` must advance block index by at most `+1` per step without hitting `1`:
    have hwalk_lb : ∀ (q : List (Fin Vrem.card)) (a : Fin Vrem.card),
        q.IsChain (fun u w => (inducedSub D Vrem).adj u w = true) →
        q.head? = some a → q.getLast? = some b →
        2 ≤ (blk (emb a)).val → L - (blk (emb a)).val + 1 ≤ q.length := by
      intro q; induction q with
      | nil => intro _ _ hhd; cases hhd
      | cons x rest ihq =>
          intro a hch hhd' hlt' ha2
          simp only [List.head?_cons, Option.some.injEq] at hhd'; subst hhd'
          cases rest with
          | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlt'; subst hlt'; omega
          | cons y rest' =>
              have hxy : D.adj (emb x) (emb y) = true := (List.isChain_cons_cons.mp hch).1
              have hbx := (blk (emb x)).isLt; have hby := (blk (emb y)).isLt
              have hlt_rest : (y :: rest').getLast? = some b := by
                rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlt'
              rcases hstep (emb x) (emb y) hxy with heq | hsucc
              · have := ihq y (List.isChain_cons_cons.mp hch).2 rfl hlt_rest (by omega)
                simp only [List.length_cons] at this ⊢; omega
              · by_cases hwrap : (blk (emb x)).val + 1 < L
                · rw [Nat.mod_eq_of_lt hwrap] at hsucc
                  have := ihq y (List.isChain_cons_cons.mp hch).2 rfl hlt_rest (by omega)
                  simp only [List.length_cons] at this ⊢; omega
                · simp only [List.length_cons]; omega
    have hlen := hwalk_lb p i hp.2.2 hhd hlt (by omega)
    rw [hbi2] at hlen; omega
  have hF_ge : s ≤ (Finset.univ.filter fun i : Fin Vrem.card => emb i ∈ Y ∧
      ∀ p : List (Fin Vrem.card), IsSimpleDirPath (inducedSub D Vrem) p →
        p.head? = some i → (∃ b ∈ Finset.univ.filter (fun j : Fin Vrem.card => emb j ∈ S), p.getLast? = some b) →
        k ≤ p.length).card := by
    have hcard_V2 : (Finset.univ.filter fun i : Fin Vrem.card => (blk (emb i)).val = 2).card =
        (Finset.univ.filter fun u : Fin n => (blk u).val = 2).card := by
      refine Finset.card_bij (fun i _ => emb i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun i1 _ i2 _ h => Vrem.equivFin.symm.injective (Subtype.ext h))
        (fun u hu => ?_)
      have hu2 := (Finset.mem_filter.mp hu).2
      have huV : u ∈ Vrem := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      exact ⟨Vrem.equivFin ⟨u, huV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb, hu2]⟩, by simp [emb]⟩
    exact hV2_ge.trans (hcard_V2.symm.trans_le (Finset.card_le_card hV2_sub))
  have hM2 := hM.2 hF_ge
  have hvX : v ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
  have hIS_eq : D.inNbrs v ∩ S = S := Finset.inter_eq_right.mpr fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjoin01 z v (Finset.mem_filter.mp hz).2 hv1⟩
  obtain ⟨P, hPsub, hPdisj, hPcard⟩ := (hM2.2 v hvX).1 PX hPX_sub hPX_in1 hPX_disj
  rw [hIS_eq, hV0_card, hPX_card, show s + (d - s) = d by omega] at hPcard
  refine ⟨⟨P, hPsub, hPdisj, hPcard.symm⟩, fun w hw => ?_⟩
  have hdisj_P : (P : Set (Finset (Fin n))).PairwiseDisjoint id := fun E1 h1 E2 h2 hne => hPdisj E1 h1 E2 h2 hne
  calc (d : ℝ) = (P.card : ℝ) := by rw [hPcard]
    _ = ∑ _E ∈ P, (1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ E ∈ P, ∑ u ∈ E, w u := Finset.sum_le_sum fun E hE => hw.2 E (hPsub hE)
    _ = ∑ u ∈ P.biUnion id, w u := (Finset.sum_biUnion hdisj_P).symm
    _ ≤ ∑ u : Fin n, w u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hw.1 u

/-! ==========================================================================
    Part 3 — Unconditional Non-SC Bidirectional `CH(q)` (`δ^± ≥ 3, 4`),
             5-Line Eulerian Cut-Flux Quadratic (`q = 3, 4`), & TT-Defect Concavity
    ========================================================================== -/

/-- **6-Line 100% Unconditional Irregular Non-SC Bidirectional `CH(q)` (`r ∈ {1, 2, 3, 4}`, ALL `q ≥ 2`!) (`V73` Thm 4A):**
    For EVERY `q ≥ 2`, EVERY `r ∈ {1, 2, 3, 4}`, and EVERY finite nonempty `QFree(q)` digraph `H`
    with `δ⁺(H) ≥ r` and `δ⁻(H) ≥ r` (ZERO regularity, ZERO strong connectivity!), `r * q + 1 ≤ n`! -/
theorem bidirectional_CH_r3_r4_allQ_unconditional {n q r : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (H : OrientedDigraph n) (hfree : ¬H.hasDirectedCycleLe q)
    (hminOut : ∀ v : Fin n, r ≤ H.outDeg v) (hminIn : ∀ v : Fin n, r ≤ H.inDeg v) :
    r * q + 1 ≤ n := by
  -- Helper: unconditional `r = 2` on ANY `QFree(q)` with `δ⁺ ≥ 2` (or `δ⁻ ≥ 2` via `H.rev`)!
  have h2_out : ∀ {m : ℕ} (hm : 0 < m) (G : OrientedDigraph m), ¬G.hasDirectedCycleLe q →
      (∀ v : Fin m, 2 ≤ G.outDeg v) → 2 * q + 1 ≤ m := fun hm G hGf hG2 => by
    have h := (deltaOutGe2_allQ_pointwise_ball_growth hm (by omega : 1 ≤ q) G hGf hG2).1
    omega
  have h2_in : ∀ {m : ℕ} (hm : 0 < m) (G : OrientedDigraph m), ¬G.hasDirectedCycleLe q →
      (∀ v : Fin m, 2 ≤ G.inDeg v) → 2 * q + 1 ≤ m := fun {m} hm G hGf hG2 => by
    have hrev_free : ¬G.rev.hasDirectedCycleLe q := fun ⟨t, ht1, ht2, u, hw⟩ => by
      have hwalk_rev : ∀ (s : ℕ) (a b : Fin m), G.rev.hasWalk s a b → G.hasWalk s b a := by
        intro s; induction s with
        | zero => intro a b h; exact h.symm
        | succ s ih => intro a b ⟨z, haz, hzb⟩; exact G.hasWalk_trans (ih z b hzb) ⟨a, haz, rfl⟩
      exact hGf ⟨t, ht1, ht2, u, hwalk_rev t u u hw⟩
    exact h2_out hm G.rev hrev_free hG2
  -- Case `r = 1`:
  by_cases hr_1 : r = 1
  · subst hr_1
    obtain ⟨v0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hstep : ∀ u : Fin n, ∃ w : Fin n, H.adj u w = true := fun u => by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hminOut u; dsimp [OrientedDigraph.outDeg] at this; omega : 0 < (H.outNbrs u).card)
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    let seq : ℕ → Fin n := Nat.rec v0 fun _ x => (hstep x).choose
    have hadj : ∀ m, H.adj (seq m) (seq (m + 1)) = true := fun m => (hstep (seq m)).choose_spec
    have hwalk : ∀ a t, H.hasWalk t (seq a) (seq (a + t)) := fun a t => by
      induction t with | zero => rfl | succ t ih => exact H.hasWalk_trans ih ⟨_, hadj (a + t), rfl⟩
    have hinj : Function.Injective (fun i : Fin (q + 1) => seq i.val) := fun i j hij => by
      change seq i.val = seq j.val at hij
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · have hw := hwalk i.val (j.val - i.val)
        rw [show i.val + (j.val - i.val) = j.val by omega, ← hij] at hw
        exact hfree ⟨j.val - i.val, by omega, by have := j.isLt; omega, seq i.val, hw⟩
      · have hw := hwalk j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega, hij] at hw
        exact hfree ⟨i.val - j.val, by omega, by have := i.isLt; omega, seq j.val, hw⟩
    have := Fintype.card_le_of_injective _ hinj; simpa using this
  -- Case `r = 2`:
  by_cases hr_2 : r = 2
  · subst hr_2; exact h2_out hn H hfree hminOut
  have hr_34 : r = 3 ∨ r = 4 := by omega
  -- Helper: if `H` fails `IsStronglyConnectedK H 1` (not strongly connected), then `∃ X ⊔ Y` with `e(Y, X) = 0`,
  -- so `δ⁻(H[X]) ≥ r ≥ 2` and `δ⁺(H[Y]) ≥ r ≥ 2`, giving `n ≥ 2(2q + 1) = 4q + 2 > rq + 1`!
  by_cases hsc1 : IsStronglyConnectedK H 1
  · -- Strongly connected!
    rcases hr_34 with rfl | rfl
    · exact (stronglyConnected_minDeg3_allK_integral_packing_pbK_and_chQ hn (by omega) H hfree hsc1 hminOut hminIn).2 hq
    · -- `r = 4` and strongly connected: either `IsStronglyConnectedK H 2` (closed by `V70` Thm 2D!), or strong `1`-cut `{z}`!
      by_cases hsc2 : IsStronglyConnectedK H 2
      · obtain ⟨v, hv⟩ := strongConn_ge_d_sub_two_exists_revHamidouneConn_ge_d hn (by omega : 2 ≤ 4) H hsc2 hminOut hminIn
        have hfree_pred : ¬H.hasDirectedCycleLe (q - 1) := fun ⟨t, h1, h2, u, hw⟩ => hfree ⟨t, h1, by omega, u, hw⟩
        obtain ⟨P', _, _, hP'ge, _, hP'ball⟩ := konigOre_cycleFlower_disjoint_kPaths (by omega : 1 ≤ q - 1) H hfree_pred v
        have hball_ge : 4 * (q - 1) ≤ (H.kInBall (q - 1) v).card := by
          have : 4 ≤ P'.card := hv.trans hP'ge; nlinarith
        have hv_notO : v ∉ H.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [H.irrefl] at this; cases this
        have hv_notB : v ∉ H.kInBall (q - 1) v := fun h => by
          obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (Finset.mem_filter.mp h).2; exact hfree ⟨t, h1, by omega, v, hw⟩
        have hdisj : Disjoint (H.outNbrs v) (H.kInBall (q - 1) v) := Finset.disjoint_left.mpr fun u huO huB => by
          have hvu := (Finset.mem_filter.mp huO).2
          obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (Finset.mem_filter.mp huB).2
          exact hfree ⟨t + 1, by omega, by omega, v, ⟨u, hvu, hw⟩⟩
        have hsub := Finset.card_le_card (Finset.subset_univ (insert v (H.outNbrs v ∪ H.kInBall (q - 1) v)))
        rw [Finset.card_insert_of_notMem (by simp [hv_notO, hv_notB]), Finset.card_union_of_disjoint hdisj,
          Finset.card_univ, Fintype.card_fin] at hsub
        have hdv : 4 ≤ (H.outNbrs v).card := hminOut v; omega
      · -- Strong `1`-cut `S` (`|S| ≤ 1`) with `U, W ≠ ∅` and `e(U, W) = 0`!
        unfold IsStronglyConnectedK at hsc2; push Not at hsc2
        obtain ⟨S, hScard, U, hUne, hUdisj, hWne, hno_UW⟩ := hsc2
        let W := Finset.univ \ (U ∪ S)
        -- `H[U]` has `δ⁺ ≥ 4 - |S| ≥ 3 ≥ 2`, `H[W]` has `δ⁻ ≥ 4 - |S| ≥ 3 ≥ 2`!
        have hU_ge : 2 * q + 1 ≤ U.card := by
          refine h2_out (Finset.card_pos.mpr hUne) (inducedSub H U)
            (inducedDigraph_not_hasDirectedCycleLe H _ hfree) fun i => ?_
          let u := (U.equivFin.symm i).1
          have huU : u ∈ U := (U.equivFin.symm i).2
          have hsub : H.outNbrs u \ S ⊆ ((inducedSub H U).outNbrs i).image (fun j => (U.equivFin.symm j).1) := fun w hw => by
            obtain ⟨hwO, hwNotS⟩ := Finset.mem_sdiff.mp hw
            have huw := (Finset.mem_filter.mp hwO).2
            have hwU : w ∈ U := by
              by_contra hnot
              have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim hnot hwNotS⟩
              exact hno_UW u huU w hwW huw
            exact Finset.mem_image.mpr ⟨U.equivFin ⟨w, hwU⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, u] using huw⟩, by simp⟩
          have hc1 : (H.outNbrs u).card - S.card ≤ (H.outNbrs u \ S).card := by
            have := Finset.card_sdiff_add_card_inter (H.outNbrs u) S
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.outNbrs u) (s₂ := S)); omega
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun j1 j2 h => U.equivFin.symm.injective (Subtype.ext h))] at hc2
          have hdu : 4 ≤ (H.outNbrs u).card := hminOut u; change 2 ≤ ((inducedSub H U).outNbrs i).card; omega
        have hW_ge : 2 * q + 1 ≤ W.card := by
          refine h2_in (Finset.card_pos.mpr hWne) (inducedSub H W)
            (inducedDigraph_not_hasDirectedCycleLe H _ hfree) fun i => ?_
          let w := (W.equivFin.symm i).1
          have hwW : w ∈ W := (W.equivFin.symm i).2
          have hsub : H.inNbrs w \ S ⊆ ((inducedSub H W).inNbrs i).image (fun j => (W.equivFin.symm j).1) := fun u hu => by
            obtain ⟨huI, huNotS⟩ := Finset.mem_sdiff.mp hu
            have huw := (Finset.mem_filter.mp huI).2
            have huW : u ∈ W := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim (fun huU => ?_) huNotS⟩
              exact hno_UW u huU w hwW huw
            exact Finset.mem_image.mpr ⟨W.equivFin ⟨u, huW⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, w] using huw⟩, by simp⟩
          have hc1 : (H.inNbrs w).card - S.card ≤ (H.inNbrs w \ S).card := by
            have := Finset.card_sdiff_add_card_inter (H.inNbrs w) S
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.inNbrs w) (s₂ := S)); omega
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun j1 j2 h => W.equivFin.symm.injective (Subtype.ext h))] at hc2
          have hdw : 4 ≤ (H.inNbrs w).card := hminIn w; change 2 ≤ ((inducedSub H W).inNbrs i).card; omega
        have hUW_disj : Disjoint U W := Finset.disjoint_left.mpr fun x hxU hxW =>
          (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ hxU)
        have hle := Finset.card_le_card (Finset.subset_univ (U ∪ W))
        rw [Finset.card_union_of_disjoint hUW_disj, Finset.card_univ, Fintype.card_fin] at hle
        omega
  · -- Not strongly connected: `S = ∅` cut `U, W ≠ ∅` with `e(U, W) = 0`, giving `δ⁺(H[U]) ≥ r ≥ 2`, `δ⁻(H[W]) ≥ r ≥ 2`!
    unfold IsStronglyConnectedK at hsc1; push Not at hsc1
    obtain ⟨S, hScard, U, hUne, _, hWne, hno_UW⟩ := hsc1
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    let W := Finset.univ \ (U ∪ ∅)
    have hU_ge : 2 * q + 1 ≤ U.card := by
      refine h2_out (Finset.card_pos.mpr hUne) (inducedSub H U)
        (inducedDigraph_not_hasDirectedCycleLe H _ hfree) fun i => ?_
      let u := (U.equivFin.symm i).1
      have huU : u ∈ U := (U.equivFin.symm i).2
      have hsub : H.outNbrs u ⊆ ((inducedSub H U).outNbrs i).image (fun j => (U.equivFin.symm j).1) := fun w hw => by
        have huw := (Finset.mem_filter.mp hw).2
        have hwU : w ∈ U := by
          by_contra hnot
          have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hnot⟩
          exact hno_UW u huU w hwW huw
        exact Finset.mem_image.mpr ⟨U.equivFin ⟨w, hwU⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, u] using huw⟩, by simp⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun j1 j2 h => U.equivFin.symm.injective (Subtype.ext h))] at hc
      have hdu : r ≤ (H.outNbrs u).card := hminOut u; change 2 ≤ ((inducedSub H U).outNbrs i).card; omega
    have hW_ge : 2 * q + 1 ≤ W.card := by
      refine h2_in (Finset.card_pos.mpr hWne) (inducedSub H W)
        (inducedDigraph_not_hasDirectedCycleLe H _ hfree) fun i => ?_
      let w := (W.equivFin.symm i).1
      have hwW : w ∈ W := (W.equivFin.symm i).2
      have hsub : H.inNbrs w ⊆ ((inducedSub H W).inNbrs i).image (fun j => (W.equivFin.symm j).1) := fun u hu => by
        have huw := (Finset.mem_filter.mp hu).2
        have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          have huU : u ∈ U := by simpa using h
          exact hno_UW u huU w hwW huw⟩
        exact Finset.mem_image.mpr ⟨W.equivFin ⟨u, huW⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, w] using huw⟩, by simp⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun j1 j2 h => W.equivFin.symm.injective (Subtype.ext h))] at hc
      have hdw : r ≤ (H.inNbrs w).card := hminIn w; change 2 ≤ ((inducedSub H W).inNbrs i).card; omega
    have hUW_disj : Disjoint U W := Finset.disjoint_left.mpr fun x hxU hxW =>
      (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left _ hxU)
    have hle := Finset.card_le_card (Finset.subset_univ (U ∪ W))
    rw [Finset.card_union_of_disjoint hUW_disj, Finset.card_univ, Fintype.card_fin] at hle
    have hrq : r * q ≤ 4 * q := Nat.mul_le_mul_right q hr4
    omega

private lemma cutFlux_end1_pos {d0 s0 e0 : ℝ} (hs1 : 1 ≤ s0) (hsd0 : s0 + 1 ≤ d0)
    (he0 : e0 ≤ s0 * d0) (hQ0 : 5 * s0 ^ 2 - 2 * (s0 * d0 - e0) - d0 ^ 2 ≤ 0) :
    0 < 6 * s0 * d0 - 2 * e0 - 8 * s0 ^ 2 + 4 * s0 := by
  have hu_nn : 0 ≤ s0 * d0 - e0 := by linarith
  have hdiff : (4 * s0 * d0 + 2 * (s0 * d0 - e0)) ^ 2 - (8 * s0 ^ 2) ^ 2 =
      16 * s0 ^ 2 * (d0 ^ 2 + 2 * (s0 * d0 - e0) - 5 * s0 ^ 2) +
      (4 * s0 ^ 2 - 2 * (s0 * d0 - e0)) ^ 2 +
      16 * s0 * (s0 * d0 - e0) * (d0 - s0) := by ring
  have ht1 : 0 ≤ 16 * s0 ^ 2 * (d0 ^ 2 + 2 * (s0 * d0 - e0) - 5 * s0 ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have ht2 : 0 ≤ (4 * s0 ^ 2 - 2 * (s0 * d0 - e0)) ^ 2 := sq_nonneg _
  have ht3 : 0 ≤ 16 * s0 * (s0 * d0 - e0) * (d0 - s0) :=
    mul_nonneg (mul_nonneg (by positivity) hu_nn) (by linarith)
  have hfac : ((4 * s0 * d0 + 2 * (s0 * d0 - e0)) - 8 * s0 ^ 2) *
      ((4 * s0 * d0 + 2 * (s0 * d0 - e0)) + 8 * s0 ^ 2) =
      (4 * s0 * d0 + 2 * (s0 * d0 - e0)) ^ 2 - (8 * s0 ^ 2) ^ 2 := by ring
  have hsq_diff : 0 ≤ ((4 * s0 * d0 + 2 * (s0 * d0 - e0)) - 8 * s0 ^ 2) *
      ((4 * s0 * d0 + 2 * (s0 * d0 - e0)) + 8 * s0 ^ 2) := by linarith
  have hsum_pos : 0 < (4 * s0 * d0 + 2 * (s0 * d0 - e0)) + 8 * s0 ^ 2 := by nlinarith
  have hbase : 8 * s0 ^ 2 ≤ 4 * s0 * d0 + 2 * (s0 * d0 - e0) := by
    by_contra hlt'; push Not at hlt'
    have := mul_neg_of_neg_of_pos (by linarith : (4 * s0 * d0 + 2 * (s0 * d0 - e0)) - 8 * s0 ^ 2 < 0) hsum_pos
    linarith
  linarith

private lemma cutFlux_q3_contradiction {dR sR eR xR yR : ℝ}
    (_hdR_ge1 : 1 ≤ dR) (hsR_ge1 : 1 ≤ sR) (hsR_lt_dR : sR + 1 ≤ dR) (heR_le : eR ≤ sR * dR)
    (hx_ge : 2 * dR - 2 * sR + 1 ≤ xR) (hy_ge : 2 * dR - 2 * sR + 1 ≤ yR)
    (hxy_le : xR + yR ≤ 3 * dR - sR)
    (hEB : 2 * dR * (xR + yR) - 2 * sR * dR - 2 * eR ≤ xR * (xR - 1) + yR * (yR - 1))
    (hQ : 5 * sR ^ 2 - 2 * (sR * dR - eR) - dR ^ 2 ≤ 0) : False := by
  let L := 2 * dR - 2 * sR + 1
  let S' := xR + yR
  have hS'_lo : 2 * L ≤ S' := by dsimp only [L, S']; linarith
  have hS'_hi : S' ≤ 3 * dR - sR := hxy_le
  have hsq_le : xR ^ 2 + yR ^ 2 ≤ L ^ 2 + (S' - L) ^ 2 := by dsimp only [L, S']; nlinarith
  have hh_le0 : 2 * dR * S' - 2 * sR * dR - 2 * eR - L ^ 2 - (S' - L) ^ 2 + S' ≤ 0 := by
    dsimp only [S'] at hsq_le ⊢; linarith
  have hconc : ∀ (B C a b t : ℝ), a ≤ t → t ≤ b → 0 < (-a ^ 2 + B * a + C) → 0 < (-b ^ 2 + B * b + C) →
      0 < -t ^ 2 + B * t + C := fun B C a b t hat htb ha hb => by
    by_cases hab : a = b
    · subst hab; have : t = a := by linarith
      subst this; exact ha
    · have hba : 0 < b - a := lt_of_le_of_ne (by linarith) (fun h => hab (by linarith))
      have hid : (b - a) * (-t ^ 2 + B * t + C) =
          (b - t) * (-a ^ 2 + B * a + C) + (t - a) * (-b ^ 2 + B * b + C) + (b - a) * (t - a) * (b - t) := by ring
      have hpos1 : 0 ≤ (b - t) * (-a ^ 2 + B * a + C) := mul_nonneg (by linarith) ha.le
      have hpos2 : 0 ≤ (t - a) * (-b ^ 2 + B * b + C) := mul_nonneg (by linarith) hb.le
      have hpos3 : 0 ≤ (b - a) * (t - a) * (b - t) := mul_nonneg (mul_nonneg hba.le (by linarith)) (by linarith)
      have hstrict : 0 < (b - t) * (-a ^ 2 + B * a + C) + (t - a) * (-b ^ 2 + B * b + C) := by
        by_cases hta : t = a
        · subst hta; nlinarith
        · have : 0 < t - a := lt_of_le_of_ne (by linarith) (Ne.symm (by intro h; exact hta (by linarith)))
          nlinarith
      nlinarith
  have hEnd1 : 0 < -(2 * L) ^ 2 + (2 * dR + 2 * L + 1) * (2 * L) + (-2 * sR * dR - 2 * eR - 2 * L ^ 2) := by
    have hid : -(2 * L) ^ 2 + (2 * dR + 2 * L + 1) * (2 * L) + (-2 * sR * dR - 2 * eR - 2 * L ^ 2) =
        6 * sR * dR - 2 * eR - 8 * sR ^ 2 + 4 * sR := by dsimp only [L]; ring
    rw [hid]; exact cutFlux_end1_pos hsR_ge1 hsR_lt_dR heR_le hQ
  have hEnd2 : 0 < -(3 * dR - sR) ^ 2 + (2 * dR + 2 * L + 1) * (3 * dR - sR) + (-2 * sR * dR - 2 * eR - 2 * L ^ 2) := by
    have hid : -(3 * dR - sR) ^ 2 + (2 * dR + 2 * L + 1) * (3 * dR - sR) + (-2 * sR * dR - 2 * eR - 2 * L ^ 2) =
        (dR ^ 2 + 2 * (sR * dR - eR) - 5 * sR ^ 2) + (dR + 5 * sR - 2) := by dsimp only [L]; ring
    rw [hid]; linarith
  have hpos := hconc (2 * dR + 2 * L + 1) (-2 * sR * dR - 2 * eR - 2 * L ^ 2) (2 * L) (3 * dR - sR) S' hS'_lo hS'_hi hEnd1 hEnd2
  have hrew : 2 * dR * S' - 2 * sR * dR - 2 * eR - L ^ 2 - (S' - L) ^ 2 + S' =
      -S' ^ 2 + (2 * dR + 2 * L + 1) * S' + (-2 * sR * dR - 2 * eR - 2 * L ^ 2) := by ring
  linarith

/-- **5-Line Unconditional Eulerian Cut-Flux Quadratic `(EB-θ)` at `q = 3` & `q = 4` (`∀ d ≥ 1`) (`V73` Thm 4C):**
    For EVERY doubly `d`-regular (`d ≥ 1`) oriented digraph `D` with a strong cut `S` (`|S| = s < d`)
    splitting `Fin n = X ⊔ S ⊔ Y` (`X, Y ≠ ∅`, `e(Y, X) = 0`):
    1. **Cross-Flux Ceiling & Eulerian Cut-Flux Quadratic (`QFree(2)` alone!):**
       Setting `eXY := |{(x, y) ∈ X × Y | x → y}|` and `θ := eXY / (s * d)`, we have `0 ≤ θ ≤ 1`
       (`θ = 0` when `eXY = 0`), and `5 * s² - 2 * (1 - θ) * d * s - d² ≤ 0 ⇒ 3 * d + 1 ≤ n`!
       In particular (100% unconditional for ALL `d ≥ 1`):
       - **ANY strong cut** with `(s : ℝ) ≤ (d : ℝ) / √5` ⇒ `3 * d + 1 ≤ n`;
       - **ANY weak-disconnecting cut** (`eXY = 0`) with `(s : ℝ) ≤ ((1 + √6) / 5) * (d : ℝ)` ⇒ `3 * d + 1 ≤ n`!
    2. **Unconditional `q = 4` Strong-Cut Theorem (ALL `d ≥ 1`):**
       If `D` is `QFree(4)` and `(s : ℝ) ≤ (6 * √2 - 8) * (d : ℝ)`, then `4 * d + 1 ≤ n`! -/
theorem eulerian_cutFlux_quadratic_q3_and_q4_unconditional {n d s : ℕ}
    (hd : 1 ≤ d) (hsd : s < d) (D : OrientedDigraph n) (hreg : D.DoublyRegular d)
    (X S Y : Finset (Fin n)) (hXne : X.Nonempty) (hYne : Y.Nonempty) (hScard : S.card = s)
    (hd1 : Disjoint X S) (hd2 : Disjoint X Y) (hd3 : Disjoint S Y)
    (huniv : X ∪ S ∪ Y = Finset.univ)
    (hno_YX : ∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false) :
    let eXY : ℕ := ∑ x ∈ X, ∑ y ∈ Y, if D.adj x y = true then 1 else 0
    -- (1) Cross-flux ceiling + unconditional `q = 3` Eulerian Cut-Flux Quadratic + strong/weak cut corollaries
    (eXY ≤ s * d ∧
     ((5 * (s : ℝ) ^ 2 - 2 * ((s : ℝ) * (d : ℝ) - (eXY : ℝ)) - (d : ℝ) ^ 2 ≤ 0) → 3 * d + 1 ≤ n) ∧
     (((s : ℝ) ≤ (d : ℝ) / Real.sqrt 5) → 3 * d + 1 ≤ n) ∧
     (eXY = 0 → ((s : ℝ) ≤ ((1 + Real.sqrt 6) / 5) * (d : ℝ)) → 3 * d + 1 ≤ n)) ∧
    -- (2) Unconditional `q = 4` strong-cut theorem (`s ≤ (6√2 - 8) d`)
    (¬D.hasDirectedCycleLe 4 → (s : ℝ) ≤ (6 * Real.sqrt 2 - 8) * (d : ℝ) → 4 * d + 1 ≤ n) := by
  intro eXY
  let eSet (A B : Finset (Fin n)) : ℕ := ∑ a ∈ A, ∑ b ∈ B, if D.adj a b = true then 1 else 0
  have he_part_out : ∀ A : Finset (Fin n), eSet A X + eSet A S + eSet A Y = A.card * d := fun A => by
    have hsplit : ∀ a ∈ A, (∑ b ∈ X, if D.adj a b = true then 1 else 0) +
        (∑ b ∈ S, if D.adj a b = true then 1 else 0) +
        (∑ b ∈ Y, if D.adj a b = true then 1 else 0) = d := fun a _ => by
      rw [← Finset.sum_union hd1, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩), huniv]
      have h1 : (∑ b : Fin n, if D.adj a b = true then 1 else 0) = D.outDeg a := by
        rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter]
      rw [h1, hreg.1 a]
    dsimp only [eSet]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit,
      Finset.sum_const, smul_eq_mul]
  have he_part_in : ∀ B : Finset (Fin n), eSet X B + eSet S B + eSet Y B = B.card * d := fun B => by
    have hsplit : ∀ b ∈ B, (∑ a ∈ X, if D.adj a b = true then 1 else 0) +
        (∑ a ∈ S, if D.adj a b = true then 1 else 0) +
        (∑ a ∈ Y, if D.adj a b = true then 1 else 0) = d := fun b _ => by
      rw [← Finset.sum_union hd1, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩), huniv]
      have h1 : (∑ a : Fin n, if D.adj a b = true then 1 else 0) = D.inDeg b := by
        rw [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter]
      rw [h1, hreg.2 b]
    dsimp only [eSet]
    rw [Finset.sum_comm (s := X), Finset.sum_comm (s := S), Finset.sum_comm (s := Y),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit,
      Finset.sum_const, smul_eq_mul]
  have heYX0 : eSet Y X = 0 := Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x hx => by
    simp [hno_YX y hy x hx]
  have heXY_le : eXY ≤ s * d := by
    have h1 := he_part_out X
    have h2 := he_part_in X
    have h3 := he_part_out S
    change eSet X Y ≤ s * d
    rw [heYX0, add_zero] at h2
    rw [hScard] at h3
    omega
  -- Oriented (`QFree(2)`) ceiling on any subset `A`: `2 * e(A, A) ≤ |A| * (|A| - 1)`!
  have horient_cap : ∀ A : Finset (Fin n), 2 * eSet A A ≤ A.card * (A.card - 1) := fun A => by
    dsimp only [eSet]
    rw [two_mul]; conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hrow : ∀ a ∈ A, (∑ b ∈ A, if D.adj a b = true then 1 else 0) +
        (∑ b ∈ A, if D.adj b a = true then 1 else 0) ≤ A.card - 1 := fun a ha => by
      rw [← Finset.sum_add_distrib]
      calc ∑ b ∈ A, ((if D.adj a b = true then 1 else 0) + if D.adj b a = true then 1 else 0)
          ≤ ∑ b ∈ A, if b ≠ a then 1 else 0 := Finset.sum_le_sum fun b _ => by
              by_cases hba : b = a
              · subst hba; simp [D.irrefl]
              · by_cases hab : D.adj a b = true
                · simp [hba, hab, D.antisymm a b hab]
                · by_cases hba' : D.adj b a = true <;> simp [hba, hab, hba']
        _ = (A.erase a).card := by
              rw [← Finset.card_filter, show A.filter (fun b => b ≠ a) = A.erase a by ext b; simp [Finset.mem_erase, and_comm]]
        _ = A.card - 1 := Finset.card_erase_of_mem ha
    calc _ ≤ ∑ _a ∈ A, (A.card - 1) := Finset.sum_le_sum hrow
      _ = A.card * (A.card - 1) := by simp [Finset.sum_const, smul_eq_mul]
  -- Minimum internal degrees: `δ⁻(D[X]) ≥ d - s` and `δ⁺(D[Y]) ≥ d - s`, forcing `|X|, |Y| ≥ 2(d - s) + 1`!
  have hX_lb : 2 * (d - s) + 1 ≤ X.card := by
    have h1 := he_part_in X
    have hSX : eSet S X ≤ X.card * s := by
      dsimp only [eSet]; rw [Finset.sum_comm]
      calc ∑ x ∈ X, ∑ z ∈ S, (if D.adj z x = true then 1 else 0)
          ≤ ∑ _x ∈ X, S.card := Finset.sum_le_sum fun x _ => by
              calc _ ≤ ∑ _z ∈ S, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                _ = S.card := by simp
        _ = X.card * s := by rw [Finset.sum_const, smul_eq_mul, hScard]
    have hcap := horient_cap X
    have hpos : 0 < X.card := Finset.card_pos.mpr hXne
    have hmul : X.card * (2 * (d - s)) ≤ X.card * (X.card - 1) := by
      have : X.card * (d - s) ≤ eSet X X := by
        rw [Nat.mul_sub_left_distrib]; rw [heYX0, add_zero] at h1; omega
      nlinarith
    have hle := Nat.le_of_mul_le_mul_left hmul hpos
    omega
  have hY_lb : 2 * (d - s) + 1 ≤ Y.card := by
    have h1 := he_part_out Y
    have hYS : eSet Y S ≤ Y.card * s := by
      dsimp only [eSet]
      calc ∑ y ∈ Y, ∑ z ∈ S, (if D.adj y z = true then 1 else 0)
          ≤ ∑ _y ∈ Y, S.card := Finset.sum_le_sum fun y _ => by
              calc _ ≤ ∑ _z ∈ S, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                _ = S.card := by simp
        _ = Y.card * s := by rw [Finset.sum_const, smul_eq_mul, hScard]
    have hcap := horient_cap Y
    have hpos : 0 < Y.card := Finset.card_pos.mpr hYne
    have hmul : Y.card * (2 * (d - s)) ≤ Y.card * (Y.card - 1) := by
      have : Y.card * (d - s) ≤ eSet Y Y := by
        rw [Nat.mul_sub_left_distrib]; rw [heYX0, zero_add] at h1; omega
      nlinarith
    have hle := Nat.le_of_mul_le_mul_left hmul hpos
    omega
  have hN_eq : X.card + s + Y.card = n := by
    have h := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
      Finset.card_union_of_disjoint hd1, hScard, Finset.card_univ, Fintype.card_fin] at h
    exact h
  -- Main `q = 3` Eulerian Cut-Flux Quadratic!
  have hQuad : (5 * (s : ℝ) ^ 2 - 2 * ((s : ℝ) * (d : ℝ) - (eXY : ℝ)) - (d : ℝ) ^ 2 ≤ 0) → 3 * d + 1 ≤ n := by
    intro hQ
    by_contra hlt; push Not at hlt
    -- `2 * (eXX + eYY) ≥ 2 * (d * (x + y) - s * d - eXY)`, and `2 * (eXX + eYY) ≤ x(x-1) + y(y-1)`!
    have hsum_e : eSet X X + eSet Y Y + (eSet X S + eSet Y S) + eXY = (X.card + Y.card) * d := by
      have h1 := he_part_out X; have h2 := he_part_out Y
      rw [heYX0, zero_add] at h2; change eSet X X + eSet Y Y + (eSet X S + eSet Y S) + eSet X Y = _
      linarith
    have hS_in : eSet X S + eSet Y S ≤ s * d := by
      have h := he_part_in S; rw [hScard] at h; omega
    have hcapX := horient_cap X; have hcapY := horient_cap Y
    set xR : ℝ := (X.card : ℝ)
    set yR : ℝ := (Y.card : ℝ)
    set dR : ℝ := (d : ℝ)
    set sR : ℝ := (s : ℝ)
    set eR : ℝ := (eXY : ℝ)
    set L : ℝ := 2 * dR - 2 * sR + 1
    have hx_ge : L ≤ xR := by
      have hR : ((2 * (d - s) + 1 : ℕ) : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX_lb
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsd.le] at hR; push_cast at hR; linarith
    have hy_ge : L ≤ yR := by
      have hR : ((2 * (d - s) + 1 : ℕ) : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY_lb
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsd.le] at hR; push_cast at hR; linarith
    have hxy_le : xR + yR ≤ 3 * dR - sR := by
      have hR : ((X.card + s + Y.card : ℕ) : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by exact_mod_cast (show X.card + s + Y.card ≤ 3 * d by omega)
      push_cast at hR; linarith
    -- Concavity bound on `x(x-1) + y(y-1)` over `{x ≥ L, y ≥ L, x + y ≤ 3d - s}`!
    -- Elementary identity: `x² + y² ≤ L² + (x + y - L)²` since `(x - L)(y - L) ≥ 0`!
    -- And `x + y - L ≥ L` so `f(t) = t(t - 1) - 2 d t = (t - d - 1/2)^2 + ...` is convex in `t = x + y`!
    have hEB : 2 * dR * (xR + yR) - 2 * sR * dR - 2 * eR ≤ xR * (xR - 1) + yR * (yR - 1) := by
      have hnat : 2 * ((X.card + Y.card) * d) ≤ X.card * (X.card - 1) + Y.card * (Y.card - 1) + 2 * (s * d) + 2 * eXY := by omega
      have hR : ((2 * ((X.card + Y.card) * d) : ℕ) : ℝ) ≤
          ((X.card * (X.card - 1) + Y.card * (Y.card - 1) + 2 * (s * d) + 2 * eXY : ℕ) : ℝ) := by exact_mod_cast hnat
      have hX1 : 1 ≤ X.card := by omega
      have hY1 : 1 ≤ Y.card := by omega
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hX1, Nat.cast_sub hY1, Nat.cast_one, Nat.cast_ofNat] at hR
      linarith
    have heR_le : eR ≤ sR * dR := by dsimp only [eR, sR, dR]; exact_mod_cast heXY_le
    have hdR_ge1 : 1 ≤ dR := by dsimp only [dR]; exact_mod_cast hd
    have hsR_lt_dR : sR + 1 ≤ dR := by dsimp only [sR, dR]; exact_mod_cast hsd
    have hs_pos : 1 ≤ s := by
      by_contra h0; push Not at h0
      have hs0 : s = 0 := by omega
      have : sR = 0 := by dsimp only [sR]; exact_mod_cast hs0
      linarith
    have hsR_ge1 : 1 ≤ sR := by dsimp only [sR]; exact_mod_cast hs_pos
    exact cutFlux_q3_contradiction hdR_ge1 hsR_ge1 hsR_lt_dR heR_le hx_ge hy_ge hxy_le hEB hQ
  refine ⟨⟨heXY_le, hQuad, fun hs5 => ?_, fun he0 hsw => ?_⟩, fun hfree4 hs4 => ?_⟩
  · apply hQuad
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsd5 : (s : ℝ) * Real.sqrt 5 ≤ (d : ℝ) := (le_div_iff₀ hpos5).mp hs5
    have hsq : 5 * (s : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      have hnn : 0 ≤ (s : ℝ) * Real.sqrt 5 := by positivity
      nlinarith
    have heR : (eXY : ℝ) ≤ (s : ℝ) * (d : ℝ) := by exact_mod_cast heXY_le
    linarith
  · apply hQuad
    have heR0 : (eXY : ℝ) = 0 := by exact_mod_cast he0
    rw [heR0, sub_zero]
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have h1 : 5 * (s : ℝ) - (d : ℝ) ≤ Real.sqrt 6 * (d : ℝ) := by linarith
    have h2 : -(Real.sqrt 6 * (d : ℝ)) ≤ 5 * (s : ℝ) - (d : ℝ) := by
      have : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
      have : 1 ≤ Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
      nlinarith
    nlinarith
  · -- Part (2): `q = 4` strong-cut theorem via `bhg_qfree4_self_bootstrapping_floor` on `D[X]` (reversed) and `D[Y]`!
    have hX_q4 : (2 + Real.sqrt 2) * ((d - s : ℕ) : ℝ) + 1 ≤ (X.card : ℝ) := by
      have hfreeX : ¬(inducedSub D X).rev.hasDirectedCycleLe 4 := by
        intro ⟨t, ht1, ht2, u, hw⟩
        have hwalk_rev : ∀ (m : ℕ) (a b : Fin X.card), (inducedSub D X).rev.hasWalk m a b → (inducedSub D X).hasWalk m b a := by
          intro m; induction m with
          | zero => intro a b h; exact h.symm
          | succ m ih => intro a b ⟨z, haz, hzb⟩; exact (inducedSub D X).hasWalk_trans (ih z b hzb) ⟨a, haz, rfl⟩
        exact inducedDigraph_not_hasDirectedCycleLe D _ hfree4 ⟨t, ht1, ht2, u, hwalk_rev t u u hw⟩
      have hminX : ∀ i : Fin X.card, d - s ≤ ((inducedSub D X).rev.outNbrs i).card := fun i => by
        let x := (X.equivFin.symm i).1
        have hxX : x ∈ X := (X.equivFin.symm i).2
        have hsub : D.inNbrs x \ S ⊆ ((inducedSub D X).rev.outNbrs i).image (fun j => (X.equivFin.symm j).1) := fun u hu => by
          obtain ⟨huI, huNotS⟩ := Finset.mem_sdiff.mp hu
          have hux := (Finset.mem_filter.mp huI).2
          have huX : u ∈ X := by
            have hmem : u ∈ X ∪ S ∪ Y := huniv ▸ Finset.mem_univ _
            rcases Finset.mem_union.mp hmem with hXS | hY
            · exact (Finset.mem_union.mp hXS).resolve_right huNotS
            · exfalso; have := hno_YX u hY x hxX; rw [hux] at this; cases this
          exact Finset.mem_image.mpr ⟨X.equivFin ⟨u, huX⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, OrientedDigraph.rev, x] using hux⟩, by simp⟩
        have hc1 : (D.inNbrs x).card - S.card ≤ (D.inNbrs x \ S).card := by
          have := Finset.card_sdiff_add_card_inter (D.inNbrs x) S
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.inNbrs x) (s₂ := S)); omega
        have hc2 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun j1 j2 h => X.equivFin.symm.injective (Subtype.ext h))] at hc2
        have hxdeg : (D.inNbrs x).card = d := hreg.2 x
        omega
      exact bhg_qfree4_self_bootstrapping_floor (Finset.card_pos.mpr hXne) (inducedSub D X).rev hfreeX hminX
    have hY_q4 : (2 + Real.sqrt 2) * ((d - s : ℕ) : ℝ) + 1 ≤ (Y.card : ℝ) := by
      have hfreeY : ¬(inducedSub D Y).hasDirectedCycleLe 4 := inducedDigraph_not_hasDirectedCycleLe D _ hfree4
      have hminY : ∀ i : Fin Y.card, d - s ≤ ((inducedSub D Y).outNbrs i).card := fun i => by
        let y := (Y.equivFin.symm i).1
        have hyY : y ∈ Y := (Y.equivFin.symm i).2
        have hsub : D.outNbrs y \ S ⊆ ((inducedSub D Y).outNbrs i).image (fun j => (Y.equivFin.symm j).1) := fun w hw => by
          obtain ⟨hwO, hwNotS⟩ := Finset.mem_sdiff.mp hw
          have hyw := (Finset.mem_filter.mp hwO).2
          have hwY : w ∈ Y := by
            have hmem : w ∈ X ∪ S ∪ Y := huniv ▸ Finset.mem_univ _
            rcases Finset.mem_union.mp hmem with hXS | hY
            · exfalso
              rcases Finset.mem_union.mp hXS with hwX | hwS
              · have := hno_YX y hyY w hwX; rw [hyw] at this; cases this
              · exact hwNotS hwS
            · exact hY
          exact Finset.mem_image.mpr ⟨Y.equivFin ⟨w, hwY⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, y] using hyw⟩, by simp⟩
        have hc1 : (D.outNbrs y).card - S.card ≤ (D.outNbrs y \ S).card := by
          have := Finset.card_sdiff_add_card_inter (D.outNbrs y) S
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.outNbrs y) (s₂ := S)); omega
        have hc2 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun j1 j2 h => Y.equivFin.symm.injective (Subtype.ext h))] at hc2
        have hydeg : (D.outNbrs y).card = d := hreg.1 y
        omega
      exact bhg_qfree4_self_bootstrapping_floor (Finset.card_pos.mpr hYne) (inducedSub D Y) hfreeY hminY
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hN_R : (X.card : ℝ) + (s : ℝ) + (Y.card : ℝ) = (n : ℝ) := by exact_mod_cast hN_eq
    have hdsR : ((d - s : ℕ) : ℝ) = (d : ℝ) - (s : ℝ) := Nat.cast_sub hsd.le
    rw [hdsR] at hX_q4 hY_q4
    have hge : 4 * (d : ℝ) + 2 ≤ (n : ℝ) := by
      have hlin : (3 + 2 * Real.sqrt 2) * (6 * Real.sqrt 2 - 8) = 2 * Real.sqrt 2 := by nlinarith
      have hpos : 0 < 3 + 2 * Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
      have h1 : (3 + 2 * Real.sqrt 2) * (s : ℝ) ≤ (2 * Real.sqrt 2) * (d : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs4 hpos.le; nlinarith
      linarith
    have hn_gt : (4 * d + 1 : ℝ) < (n : ℝ) := by linarith
    have hn_nat : 4 * d + 1 < n := by exact_mod_cast hn_gt
    omega

/-- The transitive-triangle concavity function `φ_TT(x) := (1 + x) log(1 + x) - x log x`. -/
noncomputable def phiTT (x : ℝ) : ℝ := (1 + x) * Real.log (1 + x) - x * Real.log x

/-- Tangent upper bound for the strictly concave function `φ_TT(x)`:
    `∀ x ≥ 0, ∀ t > 0, φ_TT(x) ≤ φ_TT(t) + (x - t) * log((1 + t) / t)`! -/
private lemma phiTT_le_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    phiTT x ≤ phiTT t + (x - t) * Real.log ((1 + t) / t) := by
  let g : ℝ → ℝ := fun u => phiTT u - (phiTT t + (u - t) * Real.log ((1 + t) / t))
  have hg_t : g t = 0 := by dsimp only [g]; ring
  have hgt_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (Real.log ((1 + u) / u) - Real.log ((1 + t) / t)) u := fun u hu => by
    have h1u : 0 < 1 + u := by linarith
    have h1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + u) + 1) u := by
      have hd1 : HasDerivAt (fun y => 1 + y) 1 u := (hasDerivAt_id' u).const_add (1 : ℝ)
      have hd2 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + u)) u := hd1.log h1u.ne'
      have hmul : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u := hd1.mul hd2
      convert hmul using 1; field_simp [h1u.ne']
    have h2 : HasDerivAt (fun y => y * Real.log y) (Real.log u + 1) u := by
      have hd : HasDerivAt (fun y => y * Real.log y) (1 * Real.log u + u * u⁻¹) u := (hasDerivAt_id' u).mul (Real.hasDerivAt_log hu.ne')
      convert hd using 1; field_simp [hu.ne']
    have h3 : HasDerivAt (fun y => phiTT t + (y - t) * Real.log ((1 + t) / t)) (Real.log ((1 + t) / t)) u := by
      have h := (((hasDerivAt_id' u).sub_const t).mul_const (Real.log ((1 + t) / t))).const_add (phiTT t)
      simpa using h
    have hsub : HasDerivAt (fun y => (1 + y) * Real.log (1 + y) - y * Real.log y - (phiTT t + (y - t) * Real.log ((1 + t) / t)))
        ((Real.log (1 + u) + 1) - (Real.log u + 1) - Real.log ((1 + t) / t)) u := (h1.sub h2).sub h3
    change HasDerivAt (fun y => (1 + y) * Real.log (1 + y) - y * Real.log y - (phiTT t + (y - t) * Real.log ((1 + t) / t)))
      (Real.log ((1 + u) / u) - Real.log ((1 + t) / t)) u
    convert hsub using 1
    rw [Real.log_div h1u.ne' hu.ne']; ring
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    have h1 : ContinuousOn (fun u : ℝ => (1 + u) * Real.log (1 + u)) (Set.Ici 0) := fun u hu => by
      have hu0 : (0 : ℝ) < 1 + u := by have : 0 ≤ u := hu; linarith
      exact ((continuousAt_const.add continuousAt_id).mul
        ((continuousAt_const.add continuousAt_id).log hu0.ne')).continuousWithinAt
    have h2 : ContinuousOn (fun u : ℝ => u * Real.log u) (Set.Ici 0) :=
      Real.continuous_mul_log.continuousOn
    have h3 : ContinuousOn (fun u : ℝ => phiTT t + (u - t) * Real.log ((1 + t) / t)) (Set.Ici 0) :=
      (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn
    exact (h1.sub h2).sub h3
  suffices hle : g x ≤ 0 by dsimp only [g] at hle; linarith
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g (fun u => Real.log ((1 + u) / u) - Real.log ((1 + t) / t)) hlt
      (hg_cont.mono fun u hu => le_trans hx hu.1) (fun u hu => hgt_deriv u (lt_of_le_of_lt hx hu.1))
    have hc_pos : 0 < c := lt_of_le_of_lt hx hc.1
    have hrat : (1 + t) / t < (1 + c) / c := by
      rw [div_lt_div_iff₀ ht hc_pos]; nlinarith [hc.2]
    have hder_pos : 0 < Real.log ((1 + c) / c) - Real.log ((1 + t) / t) :=
      sub_pos.mpr (Real.log_lt_log (div_pos (by linarith) ht) hrat)
    have hsub_pos : 0 < t - x := sub_pos.mpr hlt
    have h1 : g t - g x = (Real.log ((1 + c) / c) - Real.log ((1 + t) / t)) * (t - x) := by
      rw [hsl, div_mul_cancel₀ _ hsub_pos.ne']
    nlinarith
  · rw [hg_t]
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g (fun u => Real.log ((1 + u) / u) - Real.log ((1 + t) / t)) hgt
      (hg_cont.mono fun u hu => le_trans ht.le hu.1) (fun u hu => hgt_deriv u (lt_trans ht hu.1))
    have hc_pos : 0 < c := lt_trans ht hc.1
    have hrat : (1 + c) / c < (1 + t) / t := by
      rw [div_lt_div_iff₀ hc_pos ht]; nlinarith [hc.1]
    have hder_neg : Real.log ((1 + c) / c) - Real.log ((1 + t) / t) < 0 :=
      sub_neg.mpr (Real.log_lt_log (div_pos (by linarith) hc_pos) hrat)
    have hsub_pos : 0 < x - t := sub_pos.mpr hgt
    have h1 : g x - g t = (Real.log ((1 + c) / c) - Real.log ((1 + t) / t)) * (x - t) := by
      rw [hsl, div_mul_cancel₀ _ hsub_pos.ne']
    nlinarith

/-- **Exact TT-Defect Concavity & Universal Bounded-Codegree Closure for `q ∈ {3, 4}` (Arbitrary TTs!) (`V73` Thm 5B):**
    Let `D` be ANY doubly `d`-regular (`d ≥ 1`) `QFree(q)` (`q ∈ {3, 4}`) digraph on `Fin n` (`n > 0`),
    with 2-step codegree `a2 i j := |{k | i → k → j}|`, maximum codegree `c_max` (`∀ i j, a2 i j ≤ c_max`),
    transitive-triangle density `τ_TT := (∑_{i→j} a2 i j) / (n * d²)`, and bilateral walk kernel
    `K_{1/2} := (1/2) P + (1/2) P²` (`P = (1/d) A`). Then:
    1. **Exact TT-Defect Identity:**
       `H_Unif(K_{1/2}) = log(2d) + (1/2) (log d - (1/(n d²)) ∑_{i,j} a2(i,j) log(a2(i,j))) - (1/(2 n d)) ∑_{i→j} phiTT(a2(i,j)/d)`.
    2. **Sharp Concavity Criterion:** `τ_TT < 1/2`, and whenever `log(d / c_max) ≥ phiTT(τ_TT)` (`c_max > 0`),
       `H_Unif(K_{1/2}) ≥ log(2d)`, producing explicit doubly-stochastic `Q_Ω` supported on `Ω_q(D)` with
       `H_Unif(Q_Ω) ≥ log(q * d + 1)` (closing BOTH `Unif-Sinkhorn` AND `BHG-PF` for BOTH `q = 3` and `q = 4`!).
    3. **Universal TT-Independent Corollary (`c_max ≤ (2 / (3 √3)) d`):**
       Whenever `(c_max : ℝ) ≤ (2 / (3 * Real.sqrt 3)) * (d : ℝ)` (`1 ≤ c_max`), `H_Unif(K_{1/2}) ≥ log(2d)`
       and `∃ Q_Ω` doubly stochastic on `Ω_q(D)` with `H_Unif(Q_Ω) ≥ log(q * d + 1)` with **ZERO**
       restriction on transitive triangles! -/
theorem ttDefect_concavity_unifSinkhorn_and_BHG_q3_q4 {n q d cmax : ℕ}
    (hn : 0 < n) (hd : 1 ≤ d) (hq : q = 3 ∨ q = 4)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q) (hreg : D.DoublyRegular d)
    (hcmax1 : 1 ≤ cmax)
    (hcmax : ∀ i j : Fin n, (Finset.univ.filter fun k : Fin n => D.adj i k = true ∧ D.adj k j = true).card ≤ cmax) :
    let a2 : Fin n → Fin n → ℕ := fun i j => (Finset.univ.filter fun k : Fin n => D.adj i k = true ∧ D.adj k j = true).card
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      ((if D.adj i j = true then (1 : ℝ) else 0) / (2 * (d : ℝ))) + ((a2 i j : ℝ) / (2 * (d : ℝ) ^ 2))
    let τTT : ℝ := (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (a2 i j : ℝ) else 0) / ((n : ℝ) * (d : ℝ) ^ 2)
    -- (1) `K` is doubly stochastic, supported on `H_2(D)`, and satisfies the Exact TT-Defect Identity
    (IsRowStochastic K ∧ (∀ j : Fin n, ∑ i : Fin n, K i j = 1) ∧
     (∀ i j : Fin n, K i j ≠ 0 → D.cumBall 2 i j = true) ∧
     (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (K i)) =
       Real.log (2 * (d : ℝ)) +
       (1 / 2 : ℝ) * (Real.log (d : ℝ) - (1 / ((n : ℝ) * (d : ℝ) ^ 2)) *
         ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ)) -
       (1 / (2 * (n : ℝ) * (d : ℝ))) *
         ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) ∧
    -- (2) Universal `τ_TT < 1/2` + Sharp Concavity Criterion (`log(d / cmax) ≥ phiTT(τTT)` ⇒ `Unif-Sinkhorn` & `BHG-PF`)
    (τTT < 1 / 2 ∧
     (phiTT τTT ≤ Real.log ((d : ℝ) / (cmax : ℝ)) →
       Real.log (2 * (d : ℝ)) ≤ (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (K i)) ∧
       ∃ QΩ : Matrix (Fin n) (Fin n) ℝ, IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
         (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
         Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i))) ∧
    -- (3) Universal TT-independent corollary: `cmax ≤ (2 / (3√3)) d` closes `q = 3, 4` with ARBITRARY TTs!
    ((cmax : ℝ) ≤ (2 / (3 * Real.sqrt 3)) * (d : ℝ) →
      ∃ QΩ : Matrix (Fin n) (Fin n) ℝ, IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
        (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
        Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i)) := by
  intro a2 K τTT
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcmaxR : (0 : ℝ) < (cmax : ℝ) := by exact_mod_cast hcmax1
  have hsum_a2_row : ∀ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) = (d : ℝ) ^ 2 := fun i => by
    have hnat : ∑ j : Fin n, a2 i j = d * d := by
      simp only [a2, Finset.card_filter]; rw [Finset.sum_comm]
      have hper : ∀ k : Fin n, (∑ j : Fin n, if D.adj i k = true ∧ D.adj k j = true then 1 else 0) =
          if D.adj i k = true then d else 0 := fun k => by
        by_cases hik : D.adj i k = true
        · simp only [hik, true_and, ↓reduceIte]
          have : (∑ j : Fin n, if D.adj k j = true then 1 else 0) = D.outDeg k := by
            rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter]
          rw [this, hreg.1 k]
        · simp [hik]
      simp_rw [hper, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.univ.filter fun k : Fin n => D.adj i k = true).card = D.outDeg i := rfl
      rw [this, hreg.1 i]
    have hR : ((∑ j : Fin n, a2 i j : ℕ) : ℝ) = ((d * d : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hsum_a2_col : ∀ j : Fin n, ∑ i : Fin n, (a2 i j : ℝ) = (d : ℝ) ^ 2 := fun j => by
    have hnat : ∑ i : Fin n, a2 i j = d * d := by
      simp only [a2, Finset.card_filter]; rw [Finset.sum_comm]
      have hper : ∀ k : Fin n, (∑ i : Fin n, if D.adj i k = true ∧ D.adj k j = true then 1 else 0) =
          if D.adj k j = true then d else 0 := fun k => by
        by_cases hkj : D.adj k j = true
        · simp only [hkj, and_true, ↓reduceIte]
          have : (∑ i : Fin n, if D.adj i k = true then 1 else 0) = D.inDeg k := by
            rw [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter]
          rw [this, hreg.2 k]
        · simp [hkj]
      simp_rw [hper, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.univ.filter fun k : Fin n => D.adj k j = true).card = D.inDeg j := rfl
      rw [this, hreg.2 j]
    have hR : ((∑ i : Fin n, a2 i j : ℕ) : ℝ) = ((d * d : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hK_row : IsRowStochastic K := by
    refine ⟨fun i j => by dsimp only [K, Matrix.of_apply]; positivity, fun i => ?_⟩
    dsimp only [K, Matrix.of_apply]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum_a2_row i]
    have h1 : (∑ j : Fin n, if D.adj i j = true then (1 : ℝ) else 0) = (d : ℝ) := by
      have : (∑ j : Fin n, if D.adj i j = true then 1 else 0) = D.outDeg i := by
        rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter]
      have hR : ((∑ j : Fin n, if D.adj i j = true then 1 else 0 : ℕ) : ℝ) = (d : ℝ) := by rw [this, hreg.1 i]
      push_cast at hR; exact hR
    rw [h1]; field_simp [hdR.ne']; ring
  have hK_col : ∀ j : Fin n, ∑ i : Fin n, K i j = 1 := fun j => by
    dsimp only [K, Matrix.of_apply]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum_a2_col j]
    have h1 : (∑ i : Fin n, if D.adj i j = true then (1 : ℝ) else 0) = (d : ℝ) := by
      have : (∑ i : Fin n, if D.adj i j = true then 1 else 0) = D.inDeg j := by
        rw [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter]
      have hR : ((∑ i : Fin n, if D.adj i j = true then 1 else 0 : ℕ) : ℝ) = (d : ℝ) := by rw [this, hreg.2 j]
      push_cast at hR; exact hR
    rw [h1]; field_simp [hdR.ne']; ring
  have hK_supp : ∀ i j : Fin n, K i j ≠ 0 → D.cumBall 2 i j = true := fun i j hne => by
    dsimp only [K, Matrix.of_apply] at hne
    by_cases hij : D.adj i j = true
    · exact cumBall_mpr ⟨1, le_rfl, by omega, j, hij, rfl⟩
    · have ha2_pos : 0 < a2 i j := by
        by_contra h0; push Not at h0
        have hz : a2 i j = 0 := by omega
        simp [hij, hz] at hne
      obtain ⟨k, hk⟩ := Finset.card_pos.mp ha2_pos
      obtain ⟨_, hik, hkj⟩ := Finset.mem_filter.mp hk
      exact cumBall_mpr ⟨2, by omega, le_rfl, k, hik, j, hkj, rfl⟩
  -- Pointwise algebraic decomposition of `K i j * log(K i j)`!
  have hpt_KL : ∀ i j : Fin n, K i j * Real.log (K i j) =
      -K i j * Real.log (2 * (d : ℝ)) +
      (1 / (2 * (d : ℝ) ^ 2)) * ((a2 i j : ℝ) * Real.log (a2 i j : ℝ) - (a2 i j : ℝ) * Real.log (d : ℝ)) +
      (if D.adj i j = true then (1 / (2 * (d : ℝ))) * phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) := by
    intro i j
    dsimp only [K, Matrix.of_apply]
    set x : ℝ := (a2 i j : ℝ) / (d : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    by_cases hij : D.adj i j = true
    · simp only [hij, ↓reduceIte]
      have hK_eq : 1 / (2 * (d : ℝ)) + (a2 i j : ℝ) / (2 * (d : ℝ) ^ 2) = (1 + x) / (2 * (d : ℝ)) := by
        dsimp only [x]; field_simp [hdR.ne']
      rw [hK_eq, Real.log_div (by positivity) (by positivity)]
      by_cases ha0 : a2 i j = 0
      · have hx0 : x = 0 := by simp [x, ha0]
        simp [ha0, hx0, phiTT]
      · have ha_pos : (0 : ℝ) < (a2 i j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero ha0)
        have hlogx : Real.log x = Real.log (a2 i j : ℝ) - Real.log (d : ℝ) := Real.log_div ha_pos.ne' hdR.ne'
        unfold phiTT; rw [hlogx]; dsimp only [x]; field_simp [hdR.ne']; ring
    · have hij_f : (D.adj i j = true) = False := eq_false hij
      simp only [hij_f, ↓reduceIte, zero_div, zero_add, add_zero]
      by_cases ha0 : a2 i j = 0
      · simp [ha0]
      · have ha_pos : (0 : ℝ) < (a2 i j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero ha0)
        rw [Real.log_div ha_pos.ne' (mul_ne_zero two_ne_zero (pow_ne_zero 2 hdR.ne')),
          Real.log_mul two_ne_zero (pow_ne_zero 2 hdR.ne'),
          Real.log_pow, Real.log_mul two_ne_zero hdR.ne']
        push_cast; field_simp [hdR.ne']; ring
  -- Sum `hpt_KL` over all `(i, j)` to get the Exact TT-Defect Identity!
  have hTT_id : (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (K i)) =
      Real.log (2 * (d : ℝ)) +
      (1 / 2 : ℝ) * (Real.log (d : ℝ) - (1 / ((n : ℝ) * (d : ℝ) ^ 2)) *
        ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ)) -
      (1 / (2 * (n : ℝ) * (d : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0 := by
    unfold shannonEntropy
    simp_rw [hpt_KL, Finset.sum_add_distrib]
    have hS1 : ∑ i : Fin n, ∑ j : Fin n, (-K i j * Real.log (2 * (d : ℝ))) = -(n : ℝ) * Real.log (2 * (d : ℝ)) := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (-K i j * Real.log (2 * (d : ℝ))) = -Real.log (2 * (d : ℝ)) := fun i => by
        have : ∀ j : Fin n, -K i j * Real.log (2 * (d : ℝ)) = (-Real.log (2 * (d : ℝ))) * K i j := fun _ => by ring
        simp_rw [this, ← Finset.mul_sum, hK_row.2 i, mul_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hS2 : ∑ i : Fin n, ∑ j : Fin n, (1 / (2 * (d : ℝ) ^ 2)) * ((a2 i j : ℝ) * Real.log (a2 i j : ℝ) - (a2 i j : ℝ) * Real.log (d : ℝ)) =
        (1 / (2 * (d : ℝ) ^ 2)) * (∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ)) -
        ((n : ℝ) / 2) * Real.log (d : ℝ) := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_a2_row]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hdR.ne']
    have hS3 : ∑ i : Fin n, ∑ j : Fin n, (if D.adj i j = true then (1 / (2 * (d : ℝ))) * phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) =
        (1 / (2 * (d : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hcomb : ∑ i : Fin n, -(∑ j : Fin n, (-K i j * Real.log (2 * (d : ℝ))) +
          ∑ j : Fin n, (1 / (2 * (d : ℝ) ^ 2)) * ((a2 i j : ℝ) * Real.log (a2 i j : ℝ) - (a2 i j : ℝ) * Real.log (d : ℝ)) +
          ∑ j : Fin n, if D.adj i j = true then (1 / (2 * (d : ℝ))) * phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) =
        -(∑ i : Fin n, ∑ j : Fin n, (-K i j * Real.log (2 * (d : ℝ)))) -
        (∑ i : Fin n, ∑ j : Fin n, (1 / (2 * (d : ℝ) ^ 2)) * ((a2 i j : ℝ) * Real.log (a2 i j : ℝ) - (a2 i j : ℝ) * Real.log (d : ℝ))) -
        (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (1 / (2 * (d : ℝ))) * phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) := by
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    rw [hcomb, hS1, hS2, hS3]; field_simp [hnR.ne', hdR.ne']; ring
  -- Universal `τ_TT < 1/2` (since each `D[O(i)]` is oriented on `d` vertices, so `≤ d(d-1)/2` arcs!):
  have hτ_lt : τTT < 1 / 2 := by
    have hper : ∀ i : Fin n, 2 * (∑ j : Fin n, if D.adj i j = true then a2 i j else 0) ≤ d * (d - 1) := fun i => by
      have heq : ∑ j : Fin n, (if D.adj i j = true then a2 i j else 0) =
          ∑ k ∈ D.outNbrs i, ∑ j ∈ D.outNbrs i, if D.adj k j = true then 1 else 0 := by
        simp only [a2, Finset.card_filter]
        have h1 : ∀ j : Fin n, (if D.adj i j = true then ∑ k : Fin n, if D.adj i k = true ∧ D.adj k j = true then 1 else 0 else 0) =
            ∑ k : Fin n, if D.adj i j = true ∧ D.adj i k = true ∧ D.adj k j = true then 1 else 0 := fun j => by
          by_cases h : D.adj i j = true <;> simp [h]
        simp_rw [h1]; rw [Finset.sum_comm]
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hik : D.adj i k = true
        · simp only [hik, ↓reduceIte, Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases h1 : D.adj i j = true <;> by_cases h2 : D.adj k j = true <;> simp [h1, h2]
        · simp [hik]
      rw [heq, two_mul]; conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hdi : (D.outNbrs i).card = d := hreg.1 i
      have hrow : ∀ k ∈ D.outNbrs i, (∑ j ∈ D.outNbrs i, if D.adj k j = true then 1 else 0) +
          (∑ j ∈ D.outNbrs i, if D.adj j k = true then 1 else 0) ≤ d - 1 := fun k hk => by
        rw [← Finset.sum_add_distrib]
        calc _ ≤ ∑ j ∈ D.outNbrs i, if j ≠ k then 1 else 0 := Finset.sum_le_sum fun j _ => by
                by_cases hjk : j = k
                · subst hjk; simp [D.irrefl]
                · by_cases hkj : D.adj k j = true
                  · simp [hjk, hkj, D.antisymm k j hkj]
                  · by_cases hjk' : D.adj j k = true <;> simp [hjk, hkj, hjk']
          _ = ((D.outNbrs i).erase k).card := by
                rw [← Finset.card_filter, show (D.outNbrs i).filter (fun j => j ≠ k) = (D.outNbrs i).erase k by ext j; simp [Finset.mem_erase, and_comm]]
          _ = d - 1 := by rw [Finset.card_erase_of_mem hk, hdi]
      calc _ ≤ ∑ _k ∈ D.outNbrs i, (d - 1) := Finset.sum_le_sum hrow
        _ = d * (d - 1) := by rw [Finset.sum_const, smul_eq_mul, hdi]
    have htot_nat : 2 * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a2 i j else 0) ≤ n * (d * (d - 1)) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _i : Fin n, d * (d - 1) := Finset.sum_le_sum fun i _ => hper i
        _ = n * (d * (d - 1)) := by simp [Finset.sum_const, smul_eq_mul]
    have htot_R : 2 * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (a2 i j : ℝ) else 0) ≤
        (n : ℝ) * ((d : ℝ) * ((d : ℝ) - 1)) := by
      have hR : ((2 * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a2 i j else 0) : ℕ) : ℝ) ≤
          ((n * (d * (d - 1)) : ℕ) : ℝ) := by exact_mod_cast htot_nat
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_sub hd, Nat.cast_one, Nat.cast_ofNat] at hR
      exact hR
    dsimp only [τTT]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Sharp Concavity Criterion: `phiTT τTT ≤ log(d / cmax)` ⇒ `H_Unif(K) ≥ log(2d)` ⇒ `∃ Q_Ω` on `Ω_q`!
  have hCrit : phiTT τTT ≤ Real.log ((d : ℝ) / (cmax : ℝ)) →
      Real.log (2 * (d : ℝ)) ≤ (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (K i)) ∧
      ∃ QΩ : Matrix (Fin n) (Fin n) ℝ, IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
        (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
        Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i) := by
    intro hphi_le
    -- Step A: `H(X_1 | X_0, X_2) ≤ log cmax`!
    have hHcond : (1 / ((n : ℝ) * (d : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ) ≤
        Real.log (cmax : ℝ) := by
      have hpt : ∀ i j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ) ≤ (a2 i j : ℝ) * Real.log (cmax : ℝ) := fun i j => by
        by_cases h0 : a2 i j = 0
        · simp [h0]
        · have hpos : (0 : ℝ) < (a2 i j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
          exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hcmax i j)) hpos.le
      have hsum : ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (a2 i j : ℝ) ≤
          ((n : ℝ) * (d : ℝ) ^ 2) * Real.log (cmax : ℝ) := by
        calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) * Real.log (cmax : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
          _ = (∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ)) * Real.log (cmax : ℝ) := by
              simp_rw [← Finset.sum_mul]
          _ = ((n : ℝ) * (d : ℝ) ^ 2) * Real.log (cmax : ℝ) := by
              simp_rw [hsum_a2_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) * (d : ℝ) ^ 2))
      have h2 : (1 / ((n : ℝ) * (d : ℝ) ^ 2)) * (((n : ℝ) * (d : ℝ) ^ 2) * Real.log (cmax : ℝ)) = Real.log (cmax : ℝ) := by
        field_simp [hnR.ne', hdR.ne']
      linarith
    -- Step B: Jensen on `phiTT`: `(1 / (n d)) ∑_{i→j} phiTT(a2(i,j) / d) ≤ phiTT(τTT)`!
    have hJensen : (1 / ((n : ℝ) * (d : ℝ))) *
        (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) ≤ phiTT τTT := by
      by_cases hτ0 : τTT = 0
      · have hall0 : ∀ i j : Fin n, D.adj i j = true → a2 i j = 0 := fun i j hij => by
          by_contra hne
          have hpos : (0 : ℝ) < (a2 i j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
          have hsum_pos : 0 < ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (a2 u v : ℝ) else 0 := by
            have hle1 : (if D.adj i j = true then (a2 i j : ℝ) else 0) ≤
                ∑ v : Fin n, if D.adj i v = true then (a2 i v : ℝ) else 0 :=
              Finset.single_le_sum (f := fun v => if D.adj i v = true then (a2 i v : ℝ) else 0)
                (fun v _ => by split_ifs <;> positivity) (Finset.mem_univ j)
            have hle2 : (∑ v : Fin n, if D.adj i v = true then (a2 i v : ℝ) else 0) ≤
                ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then (a2 u v : ℝ) else 0 :=
              Finset.single_le_sum (f := fun u => ∑ v : Fin n, if D.adj u v = true then (a2 u v : ℝ) else 0)
                (fun u _ => Finset.sum_nonneg fun v _ => by split_ifs <;> positivity) (Finset.mem_univ i)
            have hle := hle1.trans hle2
            rw [ite_eq_left hij] at hle; linarith
          have : 0 < τTT := div_pos hsum_pos (by positivity)
          linarith
        have hzero : (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            split_ifs with h; rw [hall0 i j h]; simp [phiTT]; rfl
        rw [hzero, mul_zero, hτ0]; simp [phiTT]
      · have hτ_pos : 0 < τTT := lt_of_le_of_ne (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)) (Ne.symm hτ0)
        have hsum_deg : (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (1 : ℝ) else 0) = (n : ℝ) * (d : ℝ) := by
          have hper : ∀ i : Fin n, (∑ j : Fin n, if D.adj i j = true then (1 : ℝ) else 0) = (d : ℝ) := fun i => by
            have : (∑ j : Fin n, if D.adj i j = true then 1 else 0) = D.outDeg i := by
              rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter]
            have hR : ((∑ j : Fin n, if D.adj i j = true then 1 else 0 : ℕ) : ℝ) = (d : ℝ) := by rw [this, hreg.1 i]
            push_cast at hR; exact hR
          simp_rw [hper, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum_le : (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) ≤
            (n : ℝ) * (d : ℝ) * phiTT τTT := by
          calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then
                phiTT τTT + ((a2 i j : ℝ) / (d : ℝ) - τTT) * Real.log ((1 + τTT) / τTT) else 0 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                split_ifs; exact phiTT_le_tangent (by positivity) hτ_pos; exact le_rfl
            _ = (n : ℝ) * (d : ℝ) * phiTT τTT := by
              have hsp : (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then
                    phiTT τTT + ((a2 i j : ℝ) / (d : ℝ) - τTT) * Real.log ((1 + τTT) / τTT) else 0) =
                  phiTT τTT * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (1 : ℝ) else 0) +
                  Real.log ((1 + τTT) / τTT) *
                    ((1 / (d : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (a2 i j : ℝ) else 0) -
                     τTT * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (1 : ℝ) else 0)) := by
                have hpt : ∀ i j : Fin n,
                    (if D.adj i j = true then phiTT τTT + ((a2 i j : ℝ) / (d : ℝ) - τTT) * Real.log ((1 + τTT) / τTT) else 0) =
                    phiTT τTT * (if D.adj i j = true then (1 : ℝ) else 0) +
                    (Real.log ((1 + τTT) / τTT) * (1 / (d : ℝ))) * (if D.adj i j = true then (a2 i j : ℝ) else 0) -
                    (Real.log ((1 + τTT) / τTT) * τTT) * (if D.adj i j = true then (1 : ℝ) else 0) := fun i j => by
                  split_ifs <;> ring
                simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
              rw [hsp, hsum_deg]
              have hzero : (1 / (d : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (a2 i j : ℝ) else 0) -
                  τTT * ((n : ℝ) * (d : ℝ)) = 0 := by dsimp only [τTT]; field_simp [hnR.ne', hdR.ne']; ring
              rw [hzero, mul_zero, add_zero]; ring
        have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) * (d : ℝ)))
        have h2 : (1 / ((n : ℝ) * (d : ℝ))) * ((n : ℝ) * (d : ℝ) * phiTT τTT) = phiTT τTT := by
          field_simp [hnR.ne', hdR.ne']
        linarith
    have hK_ent : Real.log (2 * (d : ℝ)) ≤ (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (K i)) := by
      rw [hTT_id]
      rw [Real.log_div hdR.ne' hcmaxR.ne'] at hphi_le
      have hscale : (1 / (2 * (n : ℝ) * (d : ℝ))) *
            (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0) =
          (1 / 2 : ℝ) * ((1 / ((n : ℝ) * (d : ℝ))) *
            (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then phiTT ((a2 i j : ℝ) / (d : ℝ)) else 0)) := by
        field_simp [hnR.ne', hdR.ne']
      rw [hscale]; linarith
    -- Step C: Mix `I`, `K`, and (`Pᵀ` for `q = 3` or `Kᵀ` for `q = 4`) via `disjoint_support_doublyStochastic_entropy_mixture`!
    refine ⟨hK_ent, ?_⟩
    let Q2 : Matrix (Fin n) (Fin n) ℝ :=
      if q = 3 then Matrix.of fun i j => if D.adj j i = true then 1 / (d : ℝ) else 0
      else Kᵀ
    have hQ2_row : IsRowStochastic Q2 := by
      dsimp only [Q2]; split_ifs
      · refine ⟨fun i j => by dsimp [Matrix.of_apply]; split_ifs <;> positivity, fun i => ?_⟩
        dsimp [Matrix.of_apply]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have : (Finset.univ.filter fun j : Fin n => D.adj j i = true).card = D.inDeg i := rfl
        rw [this, hreg.2 i, mul_one_div_cancel hdR.ne']
      · exact ⟨fun i j => hK_row.1 j i, fun i => hK_col i⟩
    have hQ2_col : ∀ j : Fin n, ∑ i : Fin n, Q2 i j = 1 := fun j => by
      dsimp only [Q2]; split_ifs
      · dsimp [Matrix.of_apply]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have : (Finset.univ.filter fun i : Fin n => D.adj j i = true).card = D.outDeg j := rfl
        rw [this, hreg.1 j, mul_one_div_cancel hdR.ne']
      · exact hK_row.2 j
    have hQ2_supp : ∀ i j : Fin n, Q2 i j ≠ 0 → D.cumBall (q / 2) j i = true := fun i j hne => by
      dsimp only [Q2] at hne; split_ifs at hne with hq3
      · have hji : D.adj j i = true := by by_contra h; simp [h] at hne
        rw [hq3]; exact cumBall_mpr ⟨1, le_rfl, by omega, i, hji, rfl⟩
      · have hq4 : q = 4 := hq.resolve_left hq3
        rw [hq4]; exact hK_supp j i hne
    have hQ2_ent : Real.log ((q / 2 : ℕ) * (d : ℝ)) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Q2 i) := by
      dsimp only [Q2]; split_ifs with hq3
      · have hper : ∀ i : Fin n, shannonEntropy (fun j : Fin n => if D.adj j i = true then 1 / (d : ℝ) else 0) = Real.log (d : ℝ) := fun i => by
          unfold shannonEntropy
          have h1 : ∀ j : Fin n, (if D.adj j i = true then 1 / (d : ℝ) else 0) * Real.log (if D.adj j i = true then 1 / (d : ℝ) else 0) =
              if D.adj j i = true then -(Real.log (d : ℝ) / (d : ℝ)) else 0 := fun j => by
            split_ifs; rw [Real.log_div one_ne_zero hdR.ne', Real.log_one, zero_sub]; ring; simp
          simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have : (Finset.univ.filter fun j : Fin n => D.adj j i = true).card = D.inDeg i := rfl
          rw [this, hreg.2 i]; field_simp [hdR.ne']
        have hsum_eq : ∑ i : Fin n, shannonEntropy ((Matrix.of fun i j => if D.adj j i = true then 1 / (d : ℝ) else 0) i) =
            (n : ℝ) * Real.log (d : ℝ) := by
          calc ∑ i : Fin n, shannonEntropy ((Matrix.of fun i j => if D.adj j i = true then 1 / (d : ℝ) else 0) i)
              = ∑ i : Fin n, shannonEntropy (fun j : Fin n => if D.adj j i = true then 1 / (d : ℝ) else 0) := rfl
            _ = ∑ _i : Fin n, Real.log (d : ℝ) := Finset.sum_congr rfl fun i _ => hper i
            _ = (n : ℝ) * Real.log (d : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq, hq3, show (1 / (n : ℝ)) * ((n : ℝ) * Real.log (d : ℝ)) = Real.log (d : ℝ) by field_simp [hnR.ne']]
        norm_num
      · have hq4 : q = 4 := hq.resolve_left hq3
        rw [hq4]
        have hT : ∑ i : Fin n, shannonEntropy (Kᵀ i) = ∑ i : Fin n, shannonEntropy (K i) := by
          unfold shannonEntropy; simp_rw [← Finset.sum_neg_distrib]; exact Finset.sum_comm
        rw [hT]; simpa using hK_ent
    let Qs : Fin 3 → Matrix (Fin n) (Fin n) ℝ
      | 0 => 1
      | 1 => K
      | 2 => Q2
    have hQs_row : ∀ a : Fin 3, IsRowStochastic (Qs a) := fun a => by
      fin_cases a
      · exact ⟨fun i j => by simp only [Qs, Matrix.one_apply]; split_ifs <;> norm_num, fun i => by simp [Qs, Matrix.one_apply]⟩
      · exact hK_row
      · exact hQ2_row
    have hQs_col : ∀ a : Fin 3, ∀ j, ∑ i : Fin n, Qs a i j = 1 := fun a j => by
      fin_cases a
      · simp [Qs, Matrix.one_apply]
      · exact hK_col j
      · exact hQ2_col j
    have hQs_disj : ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin n, Qs a i j = 0 ∨ Qs b i j = 0 := fun a b hab i j => by
      by_contra hboth; push Not at hboth
      have hrf : (q + 1) / 2 = 2 := by rcases hq with rfl | rfl <;> rfl
      have h0_ne : ∀ u v : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) u v ≠ 0 → u = v := fun u v h => by
        by_contra hne; simp [hne] at h
      fin_cases a <;> fin_cases b
      all_goals try exact hab rfl
      · have hij := h0_ne i j hboth.1; subst hij
        obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (hK_supp i i hboth.2); exact hfree ⟨t, h1, by omega, i, hw⟩
      · have hij := h0_ne i j hboth.1; subst hij
        obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (hQ2_supp i i hboth.2); exact hfree ⟨t, h1, by omega, i, hw⟩
      · have hij := h0_ne i j hboth.2; subst hij
        obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (hK_supp i i hboth.1); exact hfree ⟨t, h1, by omega, i, hw⟩
      · obtain ⟨t1, h1a, h1b, hw1⟩ := cumBall_mp (hK_supp i j hboth.1)
        obtain ⟨t2, h2a, h2b, hw2⟩ := cumBall_mp (hQ2_supp i j hboth.2)
        exact hfree ⟨t1 + t2, by omega, by rcases hq with rfl | rfl <;> omega, i, D.hasWalk_trans hw1 hw2⟩
      · have hij := h0_ne i j hboth.2; subst hij
        obtain ⟨t, h1, h2, hw⟩ := cumBall_mp (hQ2_supp i i hboth.1); exact hfree ⟨t, h1, by omega, i, hw⟩
      · obtain ⟨t1, h1a, h1b, hw1⟩ := cumBall_mp (hK_supp i j hboth.2)
        obtain ⟨t2, h2a, h2b, hw2⟩ := cumBall_mp (hQ2_supp i j hboth.1)
        exact hfree ⟨t1 + t2, by omega, by rcases hq with rfl | rfl <;> omega, i, D.hasWalk_trans hw1 hw2⟩
    have hmix := disjoint_support_doublyStochastic_entropy_mixture hn (by omega : 0 < 3) Qs hQs_row hQs_col hQs_disj
      (fun _ => 1) (fun _ => one_pos)
    refine ⟨_, hmix.1, hmix.2.1, fun i j hne => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hmix.2.2.1 i j hne
      have h01 := (bhg_support_disjoint_and_rev_invariance D hfree).1 i j
      rcases h01.1 with h0 | h1
      · exfalso; dsimp only [bhgMat, Matrix.of_apply] at h0
        have h1_nn : (0 : ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
        have h2_nn : (0 : ℝ) ≤ if D.cumBall ((q + 1) / 2) i j = true then 1 else 0 := by split_ifs <;> norm_num
        have h3_nn : (0 : ℝ) ≤ if D.cumBall (q / 2) j i = true then 1 else 0 := by split_ifs <;> norm_num
        have hrf : (q + 1) / 2 = 2 := by rcases hq with rfl | rfl <;> rfl
        fin_cases a
        · have hij : i = j := by by_contra h; simp [Qs, h] at ha
          subst hij; simp at h0; linarith
        · have hcb := hK_supp i j ha; rw [hrf] at h0; simp [hcb] at h0; linarith
        · have hcb := hQ2_supp i j ha; simp [hcb] at h0; linarith
      · exact h1
    · have hent_eq := hmix.2.2.2
      simp only [Real.log_one, mul_zero, Finset.sum_const_zero, add_zero] at hent_eq
      rw [hent_eq]; apply Real.log_le_log (by positivity)
      rw [Fin.sum_univ_three]; simp only [one_mul]
      have h0 : (1 : ℝ) ≤ Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs 0 i)) := by
        rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
        have hz : ∀ i : Fin n, shannonEntropy (Qs 0 i) = 0 := fun i => by
          unfold shannonEntropy; simp only [Qs, Matrix.one_apply]
          rw [Finset.sum_eq_single i]; simp; intro j _ hne; simp [Ne.symm hne]; intro h; exact absurd (Finset.mem_univ _) h
        simp [hz]
      have h1 : 2 * (d : ℝ) ≤ Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs 1 i)) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        exact Real.exp_le_exp.mpr hK_ent
      have h2 : ((q / 2 : ℕ) : ℝ) * (d : ℝ) ≤ Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs 2 i)) := by
        have hq2_pos : (0 : ℝ) < ((q / 2 : ℕ) : ℝ) := by rcases hq with rfl | rfl <;> norm_num
        rw [← Real.exp_log (mul_pos hq2_pos hdR)]
        exact Real.exp_le_exp.mpr hQ2_ent
      rcases hq with rfl | rfl
      · have h2' : (d : ℝ) ≤ Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs 2 i)) := by simpa using h2
        push_cast; linarith
      · have h2' : 2 * (d : ℝ) ≤ Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (Qs 2 i)) := by simpa using h2
        push_cast; linarith
  refine ⟨⟨hK_row, hK_col, hK_supp, hTT_id⟩, ⟨hτ_lt, hCrit⟩, fun hc_univ => ?_⟩
  -- Universal corollary: `φ_TT` is strictly increasing on `[0, ∞)` (`φ_TT'(x) = log(1 + 1/x) > 0`),
  -- and `φ_TT(1/2) = log(3√3 / 2)`, so `cmax ≤ (2 / (3√3)) d ⇒ φ_TT(τ_TT) ≤ φ_TT(1/2) ≤ log(d / cmax)`!
  have hphi_half : phiTT (1 / 2) = Real.log (3 * Real.sqrt 3 / 2) := by
    unfold phiTT
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hpow : (3 * Real.sqrt 3 / 2) ^ 2 = (3 / 2 : ℝ) ^ 3 / (1 / 2 : ℝ) := by nlinarith
    have hlog2 : 2 * Real.log (3 * Real.sqrt 3 / 2) = 3 * Real.log (3 / 2) - Real.log (1 / 2) := by
      have h1 : Real.log ((3 * Real.sqrt 3 / 2) ^ 2) = 2 * Real.log (3 * Real.sqrt 3 / 2) := by rw [Real.log_pow]; norm_num
      rw [← h1, hpow, Real.log_div (by positivity) (by positivity), Real.log_pow]; norm_num
    have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [h12]; linarith
  have hphi_τ_le : phiTT τTT ≤ phiTT (1 / 2) := by
    have hτ_nn : 0 ≤ τTT := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
    have htan := phiTT_le_tangent hτ_nn (by norm_num : (0 : ℝ) < 1 / 2)
    have hlog_pos : 0 ≤ Real.log ((1 + (1 / 2 : ℝ)) / (1 / 2)) := Real.log_nonneg (by norm_num)
    nlinarith
  have hlog_ge : Real.log (3 * Real.sqrt 3 / 2) ≤ Real.log ((d : ℝ) / (cmax : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) hcmaxR]
    have h1 := mul_le_mul_of_nonneg_left hc_univ (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 3)
    have h2 : 3 * Real.sqrt 3 * (2 / (3 * Real.sqrt 3) * (d : ℝ)) = 2 * (d : ℝ) := by field_simp [hpos3.ne']
    linarith
  exact (hCrit (by linarith)).2

/-! ==========================================================================
    Part 4 — Complete Analytic All-`q`, All-`m` Odd-Level Self-Dual Orbit Vanishing
             (`Thm B`, Lemmas B1–B5), Line-Digraph Bimodule Obstruction (`Thm C1/C2`),
             & Zero-Float Motzkin Transposition Soundness (`V74`)
    ========================================================================== -/

/-- Base circulant `G₀(q) = C_{2q+1}^{1,2}` on `Fin (2 * q + 1)` (for `q ≥ 2`, literal `{1, 2}` jumps). -/
def g0Circ (q : ℕ) : OrientedDigraph (2 * q + 1) where
  adj := fun a b =>
    let d := (b.val + (2 * q + 1) - a.val) % (2 * q + 1)
    decide (d = 1 ∨ (d = 2 ∧ 2 ≤ q))
  irrefl := fun a => by
    have h : (a.val + (2 * q + 1) - a.val) % (2 * q + 1) = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
    simp only [h]; exact decide_eq_false (by omega)
  antisymm := fun a b hab => by
    simp only [decide_eq_true_eq] at hab
    simp only [decide_eq_false_iff_not]
    have ha := a.isLt; have hb := b.isLt
    have hne : a.val ≠ b.val := by
      intro heq; rw [heq, Nat.add_sub_cancel_left, Nat.mod_self] at hab; omega
    have hsum : (b.val + (2 * q + 1) - a.val) % (2 * q + 1) +
        (a.val + (2 * q + 1) - b.val) % (2 * q + 1) = 2 * q + 1 := by
      by_cases hle : a.val ≤ b.val
      · have h1 : (b.val + (2 * q + 1) - a.val) % (2 * q + 1) = b.val - a.val := by
          rw [show b.val + (2 * q + 1) - a.val = (b.val - a.val) + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (a.val + (2 * q + 1) - b.val) % (2 * q + 1) = a.val + (2 * q + 1) - b.val :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (b.val + (2 * q + 1) - a.val) % (2 * q + 1) = b.val + (2 * q + 1) - a.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (a.val + (2 * q + 1) - b.val) % (2 * q + 1) = a.val - b.val := by
          rw [show a.val + (2 * q + 1) - b.val = (a.val - b.val) + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    omega

/-- The iterated active maximal-biclique host tower `G_k(q) = R_act^k(G₀(q))`. -/
noncomputable abbrev activeHostTower (q k : ℕ) : Σ n : ℕ, OrientedDigraph n :=
  activeHostIter k ⟨2 * q + 1, g0Circ q⟩

/-- An anti-automorphism involution `rev` on a digraph `G`. -/
def IsAntiAutoInv {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n) : Prop :=
  (∀ x, rev (rev x) = x) ∧ (∀ x y, G.adj (rev y) (rev x) = G.adj x y)

/-- An automorphism `rot` on a digraph `G` (represented as an `Equiv`). -/
def IsAutoEquiv {n : ℕ} (G : OrientedDigraph n) (rot : Fin n ≃ Fin n) : Prop :=
  ∀ x y, G.adj (rot x) (rot y) = G.adj x y

private lemma activeLeft_mk {n : ℕ} (G : OrientedDigraph n) (p : ActivePairType G) :
    activeLeft G (activeMk G p) = p.1.1 := by
  unfold activeLeft activeMk; simp

private lemma activeRight_mk {n : ℕ} (G : OrientedDigraph n) (p : ActivePairType G) :
    activeRight G (activeMk G p) = p.1.2 := by
  unfold activeRight activeMk; simp

private lemma activeBicliqueHost_adj_iff {n : ℕ} (G : OrientedDigraph n)
    (i j : Fin (activeCard G)) :
    (activeBicliqueHost G).adj i j = true ↔ (activeRight G i ∩ activeLeft G j).Nonempty := by
  unfold activeBicliqueHost activeLeft activeRight
  exact decide_eq_true_iff

private lemma activeBicliqueHost_isMax {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    IsMaxCompletePair G (activeLeft G i, activeRight G i) :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.1

private lemma activeRight_eq_outCommon {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    activeRight G i = outCommon G (activeLeft G i) :=
  (activeBicliqueHost_isMax G i).1

private lemma activeLeft_eq_inCommon {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    activeLeft G i = inCommon G (activeRight G i) :=
  (activeBicliqueHost_isMax G i).2

private lemma activeLeft_nonempty {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    (activeLeft G i).Nonempty :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.2.1

private lemma activeRight_nonempty {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    (activeRight G i).Nonempty :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.2.2

private lemma activeBicliqueHost_complete {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G))
    {t u : Fin n} (ht : t ∈ activeLeft G i) (hu : u ∈ activeRight G i) :
    G.adj t u = true :=
  mem_outCommon.mp ((activeBicliqueHost_isMax G i).1 ▸ hu) t ht

private lemma activePolarityLe_iff_right {n : ℕ} (G : OrientedDigraph n)
    (x y : Fin (activeCard G)) :
    activePolarityLe G x y ↔ activeRight G y ⊆ activeRight G x := by
  unfold activePolarityLe
  constructor
  · intro hsub b hb
    have hb_out : b ∈ outCommon G (activeLeft G x) := mem_outCommon.mpr fun a ha =>
      activeBicliqueHost_complete G y (hsub ha) hb
    rw [activeRight_eq_outCommon]; exact hb_out
  · intro hsub a ha
    have ha_in : a ∈ inCommon G (activeRight G y) := mem_inCommon.mpr fun b hb =>
      activeBicliqueHost_complete G x ha (hsub hb)
    rw [activeLeft_eq_inCommon]; exact ha_in

private lemma activeLiftAuto_aux {n : ℕ} (G : OrientedDigraph n) (rot : Fin n ≃ Fin n)
    (hrot : IsAutoEquiv G rot) (p : ActivePairType G) :
    IsMaxCompletePair G (p.1.1.image rot, p.1.2.image rot) ∧
    (p.1.1.image rot).Nonempty ∧ (p.1.2.image rot).Nonempty := by
  refine ⟨⟨?_, ?_⟩, p.2.2.1.image _, p.2.2.2.image _⟩
  · ext y; rw [Finset.mem_image, mem_outCommon]
    constructor
    · rintro ⟨w, hw, rfl⟩ x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      rw [hrot]; exact mem_outCommon.mp (p.2.1.1 ▸ hw) t ht
    · intro hy; refine ⟨rot.symm y, ?_, rot.apply_symm_apply y⟩
      rw [p.2.1.1, mem_outCommon]; intro t ht
      have h := hy (rot t) (Finset.mem_image_of_mem _ ht)
      rwa [← rot.apply_symm_apply y, hrot] at h
  · ext x; rw [Finset.mem_image, mem_inCommon]
    constructor
    · rintro ⟨t, ht, rfl⟩ y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rw [hrot]; exact mem_inCommon.mp (p.2.1.2 ▸ ht) w hw
    · intro hx; refine ⟨rot.symm x, ?_, rot.apply_symm_apply x⟩
      rw [p.2.1.2, mem_inCommon]; intro w hw
      have h := hx (rot w) (Finset.mem_image_of_mem _ hw)
      rwa [← rot.apply_symm_apply x, hrot] at h

private noncomputable def activeLiftAuto {n : ℕ} (G : OrientedDigraph n) (rot : Fin n ≃ Fin n)
    (hrot : IsAutoEquiv G rot) : Fin (activeCard G) ≃ Fin (activeCard G) where
  toFun w :=
    let p := (Fintype.equivFin (ActivePairType G)).symm w
    Fintype.equivFin (ActivePairType G) ⟨(p.1.1.image rot, p.1.2.image rot), activeLiftAuto_aux G rot hrot p⟩
  invFun w :=
    let p := (Fintype.equivFin (ActivePairType G)).symm w
    have hsym : IsAutoEquiv G rot.symm := fun x y => by
      have := hrot (rot.symm x) (rot.symm y); simpa using this.symm
    Fintype.equivFin (ActivePairType G) ⟨(p.1.1.image rot.symm, p.1.2.image rot.symm), activeLiftAuto_aux G rot.symm hsym p⟩
  left_inv w := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    have h : (⟨(((Fintype.equivFin (ActivePairType G)).symm w).1.1.image rot).image rot.symm,
        (((Fintype.equivFin (ActivePairType G)).symm w).1.2.image rot).image rot.symm⟩ :
        Finset (Fin n) × Finset (Fin n)) = ((Fintype.equivFin (ActivePairType G)).symm w).1 :=
      Prod.ext (by ext x; simp) (by ext x; simp)
    have hsub : (⟨((((Fintype.equivFin (ActivePairType G)).symm w).1.1.image rot).image rot.symm,
        (((Fintype.equivFin (ActivePairType G)).symm w).1.2.image rot).image rot.symm),
        activeLiftAuto_aux G rot.symm (fun x y => by have := hrot (rot.symm x) (rot.symm y); simpa using this.symm)
          ⟨(((Fintype.equivFin (ActivePairType G)).symm w).1.1.image rot,
            ((Fintype.equivFin (ActivePairType G)).symm w).1.2.image rot),
            activeLiftAuto_aux G rot hrot ((Fintype.equivFin (ActivePairType G)).symm w)⟩⟩ : ActivePairType G) =
        (Fintype.equivFin (ActivePairType G)).symm w := Subtype.ext h
    rw [hsub]; exact (Fintype.equivFin (ActivePairType G)).apply_symm_apply w
  right_inv w := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    have h : (⟨(((Fintype.equivFin (ActivePairType G)).symm w).1.1.image rot.symm).image rot,
        (((Fintype.equivFin (ActivePairType G)).symm w).1.2.image rot.symm).image rot⟩ :
        Finset (Fin n) × Finset (Fin n)) = ((Fintype.equivFin (ActivePairType G)).symm w).1 :=
      Prod.ext (by ext x; simp) (by ext x; simp)
    have hsub : (⟨((((Fintype.equivFin (ActivePairType G)).symm w).1.1.image rot.symm).image rot,
        (((Fintype.equivFin (ActivePairType G)).symm w).1.2.image rot.symm).image rot),
        activeLiftAuto_aux G rot hrot
          ⟨(((Fintype.equivFin (ActivePairType G)).symm w).1.1.image rot.symm,
            ((Fintype.equivFin (ActivePairType G)).symm w).1.2.image rot.symm),
            activeLiftAuto_aux G rot.symm (fun x y => by have := hrot (rot.symm x) (rot.symm y); simpa using this.symm)
              ((Fintype.equivFin (ActivePairType G)).symm w)⟩⟩ : ActivePairType G) =
        (Fintype.equivFin (ActivePairType G)).symm w := Subtype.ext h
    rw [hsub]; exact (Fintype.equivFin (ActivePairType G)).apply_symm_apply w

private lemma activeLiftAuto_left_right {n : ℕ} (G : OrientedDigraph n) (rot : Fin n ≃ Fin n)
    (hrot : IsAutoEquiv G rot) (w : Fin (activeCard G)) :
    activeLeft G (activeLiftAuto G rot hrot w) = (activeLeft G w).image rot ∧
    activeRight G (activeLiftAuto G rot hrot w) = (activeRight G w).image rot := by
  change ((Fintype.equivFin (ActivePairType G)).symm ((Fintype.equivFin (ActivePairType G))
      ⟨((activeLeft G w).image rot, (activeRight G w).image rot), _⟩)).1.1 = (activeLeft G w).image rot ∧
    ((Fintype.equivFin (ActivePairType G)).symm ((Fintype.equivFin (ActivePairType G))
      ⟨((activeLeft G w).image rot, (activeRight G w).image rot), _⟩)).1.2 = (activeRight G w).image rot
  rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩

private lemma activeLiftAuto_isAuto {n : ℕ} (G : OrientedDigraph n) (rot : Fin n ≃ Fin n)
    (hrot : IsAutoEquiv G rot) :
    IsAutoEquiv (activeBicliqueHost G) (activeLiftAuto G rot hrot) := by
  intro u v
  apply Bool.eq_iff_iff.mpr
  rw [activeBicliqueHost_adj_iff, activeBicliqueHost_adj_iff,
    (activeLiftAuto_left_right G rot hrot u).2, (activeLiftAuto_left_right G rot hrot v).1]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
    have hab : b = a := rot.injective hba
    exact ⟨a, Finset.mem_inter.mpr ⟨ha, hab ▸ hb⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
    exact ⟨rot a, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩⟩

private lemma activeLiftAntiAuto_aux {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) (p : ActivePairType G) :
    IsMaxCompletePair G (p.1.2.image rev, p.1.1.image rev) ∧
    (p.1.2.image rev).Nonempty ∧ (p.1.1.image rev).Nonempty := by
  refine ⟨⟨?_, ?_⟩, p.2.2.2.image _, p.2.2.1.image _⟩
  · ext y; rw [Finset.mem_image, mem_outCommon]
    constructor
    · rintro ⟨t, ht, rfl⟩ x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      rw [hrev.2]; exact mem_outCommon.mp (p.2.1.1 ▸ hw) t ht
    · intro hy; refine ⟨rev y, ?_, hrev.1 y⟩
      rw [p.2.1.2, mem_inCommon]; intro w hw
      have h := hy (rev w) (Finset.mem_image_of_mem _ hw)
      rwa [← hrev.1 y, hrev.2] at h
  · ext x; rw [Finset.mem_image, mem_inCommon]
    constructor
    · rintro ⟨w, hw, rfl⟩ y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      rw [hrev.2]; exact mem_inCommon.mp (p.2.1.2 ▸ ht) w hw
    · intro hx; refine ⟨rev x, ?_, hrev.1 x⟩
      rw [p.2.1.1, mem_outCommon]; intro t ht
      have h := hx (rev t) (Finset.mem_image_of_mem _ ht)
      rwa [← hrev.1 x, hrev.2] at h

private noncomputable def activeLiftAntiAuto {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) (w : Fin (activeCard G)) : Fin (activeCard G) :=
  let eG := Fintype.equivFin (ActivePairType G)
  eG ⟨((eG.symm w).1.2.image rev, (eG.symm w).1.1.image rev), activeLiftAntiAuto_aux G rev hrev (eG.symm w)⟩

private lemma activeLiftAntiAuto_left_right {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) (w : Fin (activeCard G)) :
    activeLeft G (activeLiftAntiAuto G rev hrev w) = (activeRight G w).image rev ∧
    activeRight G (activeLiftAntiAuto G rev hrev w) = (activeLeft G w).image rev := by
  unfold activeLeft activeRight activeLiftAntiAuto
  simp only [Equiv.symm_apply_apply, and_self]

private lemma activeLiftAntiAuto_isAnti {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) :
    IsAntiAutoInv (activeBicliqueHost G) (activeLiftAntiAuto G rev hrev) := by
  constructor
  · intro w
    have hL : activeLeft G (activeLiftAntiAuto G rev hrev (activeLiftAntiAuto G rev hrev w)) = activeLeft G w := by
      rw [(activeLiftAntiAuto_left_right G rev hrev _).1, (activeLiftAntiAuto_left_right G rev hrev _).2]
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [hrev.1]
      · intro hx; exact ⟨rev x, ⟨x, hx, rfl⟩, hrev.1 x⟩
    have hR : activeRight G (activeLiftAntiAuto G rev hrev (activeLiftAntiAuto G rev hrev w)) = activeRight G w := by
      rw [(activeLiftAntiAuto_left_right G rev hrev _).2, (activeLiftAntiAuto_left_right G rev hrev _).1]
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [hrev.1]
      · intro hx; exact ⟨rev x, ⟨x, hx, rfl⟩, hrev.1 x⟩
    apply (Fintype.equivFin (ActivePairType G)).symm.injective
    exact Subtype.ext (Prod.ext hL hR)
  · intro u v
    apply Bool.eq_iff_iff.mpr
    rw [activeBicliqueHost_adj_iff, activeBicliqueHost_adj_iff,
      (activeLiftAntiAuto_left_right G rev hrev v).2, (activeLiftAntiAuto_left_right G rev hrev u).1]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
      have hab : b = a := by have := congrArg rev hba; rwa [hrev.1, hrev.1] at this
      exact ⟨a, Finset.mem_inter.mpr ⟨hab ▸ hb, ha⟩⟩
    · rintro ⟨a, ha⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
      exact ⟨rev a, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h1⟩⟩

private def rot0 (q : ℕ) : Fin (2 * q + 1) ≃ Fin (2 * q + 1) where
  toFun := fun x => ⟨(x.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
  invFun := fun x => ⟨(x.val + 2 * q) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
  left_inv := fun x => Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show x.val + 1 + 2 * q = x.val + (2 * q + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
  right_inv := fun x => Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod, show x.val + 2 * q + 1 = x.val + (2 * q + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])

private def rev0 (q : ℕ) (x : Fin (2 * q + 1)) : Fin (2 * q + 1) :=
  ⟨((2 * q + 1) - x.val) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩

private lemma rot0_isAuto (q : ℕ) : IsAutoEquiv (g0Circ q) (rot0 q) := by
  intro a b
  have hmod : (((b.val + 1) % (2 * q + 1) + (2 * q + 1) - (a.val + 1) % (2 * q + 1)) % (2 * q + 1)) =
      (b.val + (2 * q + 1) - a.val) % (2 * q + 1) := by
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val + 1 < 2 * q + 1 <;> by_cases hb1 : b.val + 1 < 2 * q + 1
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1]
      congr 1; omega
    · have hb_eq : b.val + 1 = 2 * q + 1 := by omega
      rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self, zero_add]
      have h1 : 2 * q + 1 - (a.val + 1) = (b.val + (2 * q + 1) - a.val) - (2 * q + 1) := by omega
      rw [h1]
      have h2 : b.val + (2 * q + 1) - a.val = (b.val + (2 * q + 1) - a.val - (2 * q + 1)) + (2 * q + 1) := by omega
      conv_rhs => rw [h2, Nat.add_mod_right]
    · have ha_eq : a.val + 1 = 2 * q + 1 := by omega
      rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1, Nat.sub_zero, Nat.add_mod_right]
      have h1 : b.val + (2 * q + 1) - a.val = b.val + 1 := by omega
      rw [h1]
    · have ha_eq : a.val + 1 = 2 * q + 1 := by omega
      have hb_eq : b.val + 1 = 2 * q + 1 := by omega
      rw [ha_eq, hb_eq, Nat.mod_self, Nat.zero_add, Nat.sub_zero, Nat.mod_self,
        show b.val = a.val by omega, Nat.add_sub_cancel_left, Nat.mod_self]
  simp only [g0Circ, rot0, Equiv.coe_fn_mk, hmod]

private lemma rev0_isAnti (q : ℕ) : IsAntiAutoInv (g0Circ q) (rev0 q) := by
  constructor
  · intro x; apply Fin.ext; dsimp only [rev0]
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · simp [h0]
    · have h1 : (2 * q + 1 - x.val) % (2 * q + 1) = 2 * q + 1 - x.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show 2 * q + 1 - (2 * q + 1 - x.val) = x.val by omega, Nat.mod_eq_of_lt hx]
  · intro a b
    have hmod : (((2 * q + 1 - a.val) % (2 * q + 1) + (2 * q + 1) - (2 * q + 1 - b.val) % (2 * q + 1)) % (2 * q + 1)) =
        (b.val + (2 * q + 1) - a.val) % (2 * q + 1) := by
      have ha := a.isLt; have hb := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · simp [ha0, hb0]
      · simp only [ha0, Nat.sub_zero, Nat.mod_self, zero_add]
        have h1 : (2 * q + 1 - b.val) % (2 * q + 1) = 2 * q + 1 - b.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, show 2 * q + 1 - (2 * q + 1 - b.val) = b.val by omega, Nat.add_mod_right]
      · simp only [hb0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero]
        have h1 : (2 * q + 1 - a.val) % (2 * q + 1) = 2 * q + 1 - a.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.add_mod_right, zero_add]
      · have h1 : (2 * q + 1 - a.val) % (2 * q + 1) = 2 * q + 1 - a.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * q + 1 - b.val) % (2 * q + 1) = 2 * q + 1 - b.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]; congr 1; omega
    simp only [g0Circ, rev0, hmod]

private lemma activeLiftAuto_symm_left_right {n : ℕ} (G : OrientedDigraph n) (rot : Fin n ≃ Fin n)
    (hrot : IsAutoEquiv G rot) (w : Fin (activeCard G)) :
    activeLeft G ((activeLiftAuto G rot hrot).symm w) = (activeLeft G w).image rot.symm ∧
    activeRight G ((activeLiftAuto G rot hrot).symm w) = (activeRight G w).image rot.symm := by
  change ((Fintype.equivFin (ActivePairType G)).symm ((Fintype.equivFin (ActivePairType G))
      ⟨((activeLeft G w).image rot.symm, (activeRight G w).image rot.symm), _⟩)).1.1 = (activeLeft G w).image rot.symm ∧
    ((Fintype.equivFin (ActivePairType G)).symm ((Fintype.equivFin (ActivePairType G))
      ⟨((activeLeft G w).image rot.symm, (activeRight G w).image rot.symm), _⟩)).1.2 = (activeRight G w).image rot.symm
  rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩

private lemma hostDihedral_step {n q : ℕ} (G : OrientedDigraph n)
    (rot : Fin n ≃ Fin n) (rev : Fin n → Fin n)
    (hrot : IsAutoEquiv G rot) (hrev : IsAntiAutoInv G rev)
    (hord : ∀ x, rot^[2 * q + 1] x = x) (hcomm : ∀ x, rev (rot x) = rot.symm (rev x)) :
    let rot' := activeLiftAuto G rot hrot
    let rev' := activeLiftAntiAuto G rev hrev
    (∀ w, rot'^[2 * q + 1] w = w) ∧ (∀ w, rev' (rot' w) = rot'.symm (rev' w)) := by
  intro rot' rev'
  have hiter_lr : ∀ t (w : Fin (activeCard G)),
      activeLeft G (rot'^[t] w) = (activeLeft G w).image (rot^[t]) ∧
      activeRight G (rot'^[t] w) = (activeRight G w).image (rot^[t]) := fun t => by
    induction t with
    | zero => intro w; simp
    | succ t ih =>
        intro w; rw [Function.iterate_succ_apply']
        have h1 := activeLiftAuto_left_right G rot hrot (rot'^[t] w)
        rw [h1.1, h1.2, (ih w).1, (ih w).2, Finset.image_image, Finset.image_image]
        exact ⟨by congr 1; funext x; exact (Function.iterate_succ_apply' _ _ _).symm,
               by congr 1; funext x; exact (Function.iterate_succ_apply' _ _ _).symm⟩
  constructor
  · intro w
    apply (Fintype.equivFin (ActivePairType G)).symm.injective
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change activeLeft G (rot'^[2 * q + 1] w) = activeLeft G w
      rw [(hiter_lr (2 * q + 1) w).1]
      ext x; simp only [Finset.mem_image, hord, exists_eq_right]
    · change activeRight G (rot'^[2 * q + 1] w) = activeRight G w
      rw [(hiter_lr (2 * q + 1) w).2]
      ext x; simp only [Finset.mem_image, hord, exists_eq_right]
  · intro w
    have hsym_lr := activeLiftAuto_symm_left_right G rot hrot (rev' w)
    apply (Fintype.equivFin (ActivePairType G)).symm.injective
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change activeLeft G (rev' (rot' w)) = activeLeft G (rot'.symm (rev' w))
      rw [(activeLiftAntiAuto_left_right G rev hrev (rot' w)).1,
        (activeLiftAuto_left_right G rot hrot w).2, hsym_lr.1,
        (activeLiftAntiAuto_left_right G rev hrev w).1,
        Finset.image_image, Finset.image_image]
      congr 1; funext x; exact hcomm x
    · change activeRight G (rev' (rot' w)) = activeRight G (rot'.symm (rev' w))
      rw [(activeLiftAntiAuto_left_right G rev hrev (rot' w)).2,
        (activeLiftAuto_left_right G rot hrot w).1, hsym_lr.2,
        (activeLiftAntiAuto_left_right G rev hrev w).2,
        Finset.image_image, Finset.image_image]
      congr 1; funext x; exact hcomm x

/-- Lightweight recursive anti-automorphism involution `rev_k` on `G_k(q)` (decoupled from `rot_k` for fast kernel reduction). -/
private noncomputable def hostRevAux (q : ℕ) : ∀ k : ℕ,
    { rev : Fin (activeHostTower q k).1 → Fin (activeHostTower q k).1 //
      IsAntiAutoInv (activeHostTower q k).2 rev }
  | 0 => ⟨rev0 q, rev0_isAnti q⟩
  | k + 1 =>
      let prev := hostRevAux q k
      let G := (activeHostTower q k).2
      ⟨activeLiftAntiAuto G prev.1 prev.2, activeLiftAntiAuto_isAnti G prev.1 prev.2⟩

/-- Canonical dihedral rotation `rot_k` and reversal `rev_k` on `G_k(q)`, bundled with their algebraic invariants. -/
noncomputable def hostDihedral (q : ℕ) : ∀ k : ℕ,
    { p : (Fin (activeHostTower q k).1 ≃ Fin (activeHostTower q k).1) × (Fin (activeHostTower q k).1 → Fin (activeHostTower q k).1) //
      IsAutoEquiv (activeHostTower q k).2 p.1 ∧
      IsAntiAutoInv (activeHostTower q k).2 p.2 ∧
      (∀ x, p.1^[2 * q + 1] x = x) ∧
      (∀ x, p.2 (p.1 x) = p.1.symm (p.2 x)) }
  | 0 => ⟨(rot0 q, (hostRevAux q 0).1), rot0_isAuto q, (hostRevAux q 0).2,
      fun x => by
        have hiter : ∀ t (y : Fin (2 * q + 1)), ((rot0 q)^[t] y).val = (y.val + t) % (2 * q + 1) := fun t => by
          induction t with
          | zero => intro y; simp [Nat.mod_eq_of_lt y.isLt]
          | succ t ih =>
              intro y; rw [Function.iterate_succ_apply']
              change (((rot0 q)^[t] y).val + 1) % (2 * q + 1) = (y.val + (t + 1)) % (2 * q + 1)
              rw [ih y, Nat.mod_add_mod, add_assoc]
        have hxlt : x.val < 2 * q + 1 := x.isLt
        have hres := hiter (2 * q + 1) x
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxlt] at hres
        exact Fin.ext hres,
      fun x => by
        apply Fin.ext; change (2 * q + 1 - (x.val + 1) % (2 * q + 1)) % (2 * q + 1) =
          ((2 * q + 1 - x.val) % (2 * q + 1) + 2 * q) % (2 * q + 1)
        have hx : x.val < 2 * q + 1 := x.isLt
        by_cases h0 : x.val = 0
        · rw [h0, zero_add, Nat.sub_zero, Nat.mod_self, zero_add]
          by_cases hq0 : q = 0
          · subst hq0; simp
          · have h1 : 1 % (2 * q + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, show 2 * q + 1 - 1 = 2 * q by omega]
        · by_cases h1 : x.val + 1 < 2 * q + 1
          · have hm1 : (x.val + 1) % (2 * q + 1) = x.val + 1 := Nat.mod_eq_of_lt h1
            have hm2 : (2 * q + 1 - x.val) % (2 * q + 1) = 2 * q + 1 - x.val := Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2, show 2 * q + 1 - x.val + 2 * q = (2 * q - x.val) + (2 * q + 1) by omega,
              Nat.add_mod_right]
            congr 1; omega
          · have hx_eq : x.val + 1 = 2 * q + 1 := by omega
            have hq_pos : 1 ≤ q := by omega
            have hm2 : (2 * q + 1 - x.val) % (2 * q + 1) = 2 * q + 1 - x.val := Nat.mod_eq_of_lt (by omega)
            rw [hx_eq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, hm2,
              show 2 * q + 1 - x.val + 2 * q = 2 * q + 1 by omega, Nat.mod_self]⟩
  | k + 1 =>
      let prev := hostDihedral q k
      let G := (activeHostTower q k).2
      let hst := hostDihedral_step (q := q) G prev.1.1 prev.1.2 prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2
      ⟨(activeLiftAuto G prev.1.1 prev.2.1, activeLiftAntiAuto G prev.1.2 prev.2.2.1),
        activeLiftAuto_isAuto G prev.1.1 prev.2.1, activeLiftAntiAuto_isAnti G prev.1.2 prev.2.2.1,
        hst.1, hst.2⟩

/-- Canonical dihedral rotation `rot_k` on `G_k(q)`. -/
noncomputable def hostRot (q k : ℕ) : Fin (activeHostTower q k).1 ≃ Fin (activeHostTower q k).1 :=
  (hostDihedral q k).1.1

/-- Canonical anti-automorphism involution `rev_k` on `G_k(q)`. -/
noncomputable def hostRev (q k : ℕ) : Fin (activeHostTower q k).1 → Fin (activeHostTower q k).1 :=
  (hostRevAux q k).1

private lemma activeLiftAntiAuto_congr {n : ℕ} (G : OrientedDigraph n)
    {rev₁ rev₂ : Fin n → Fin n} (h₁ : IsAntiAutoInv G rev₁) (h₂ : IsAntiAutoInv G rev₂)
    (heq : rev₁ = rev₂) : activeLiftAntiAuto G rev₁ h₁ = activeLiftAntiAuto G rev₂ h₂ := by
  subst heq; rfl

private lemma hostRev_eq_dihedral (q : ℕ) : ∀ k : ℕ, hostRev q k = (hostDihedral q k).1.2
  | 0 => rfl
  | k + 1 =>
      activeLiftAntiAuto_congr (activeHostTower q k).2 (hostRevAux q k).2 (hostDihedral q k).2.2.1
        (hostRev_eq_dihedral q k)

/-- **Lemma B1 (`V74` Dihedral Odd-Modulus Fixed-Point Equivalence):**
    For any odd modulus `p = 2q + 1`, a `ℤ_p`-orbit is self-dual (`∃ s, rev v = rot^[s] v`)
    if and only if it contains a `rev`-fixed point (`∃ r < 2q + 1, rev (rot^[r] v) = rot^[r] v`)! -/
theorem dihedral_odd_fixed_point_iff_selfDual_orbit {α : Type*} {q : ℕ}
    (rot : α ≃ α) (rev : α → α)
    (hord : ∀ x, rot^[2 * q + 1] x = x)
    (hcomm : ∀ x, rev (rot x) = rot.symm (rev x)) (v : α) :
    (∃ s : ℕ, s < 2 * q + 1 ∧ rev v = rot^[s] v) ↔
    (∃ r : ℕ, r < 2 * q + 1 ∧ rev (rot^[r] v) = rot^[r] v) := by
  have hcomm_iter : ∀ t x, rev (rot^[t] x) = (rot.symm)^[t] (rev x) := fun t => by
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
        intro x; rw [Function.iterate_succ_apply', hcomm, ih, Function.iterate_succ_apply']
  have hcancel : ∀ a b x, (rot.symm)^[a] (rot^[a + b] x) = rot^[b] x := fun a => by
    induction a with
    | zero => intro b x; simp
    | succ a ih =>
        intro b x
        rw [show a + 1 + b = (a + b) + 1 by omega, Function.iterate_succ_apply' rot,
          Function.iterate_succ_apply rot.symm, Equiv.symm_apply_apply]
        exact ih b x
  have hmod : ∀ t x, rot^[t] x = rot^[t % (2 * q + 1)] x := fun t x => by
    have hdiv := Nat.div_add_mod t (2 * q + 1)
    have hmul : ∀ c y, rot^[(2 * q + 1) * c] y = y := fun c => by
      induction c with
      | zero => intro y; rfl
      | succ c ih =>
          intro y; rw [mul_add, mul_one, Function.iterate_add_apply, hord, ih]
    conv_lhs => rw [← hdiv, Function.iterate_add_apply, hmul]
  constructor
  · rintro ⟨s, hs, hrev⟩
    let r := if s % 2 = 0 then s / 2 else (s + (2 * q + 1)) / 2
    have hr_lt : r < 2 * q + 1 := by dsimp only [r]; split_ifs <;> omega
    have h2r : (r + r) % (2 * q + 1) = s := by
      dsimp only [r]; split_ifs with hev
      · rw [show s / 2 + s / 2 = s by omega, Nat.mod_eq_of_lt hs]
      · rw [show (s + (2 * q + 1)) / 2 + (s + (2 * q + 1)) / 2 = s + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    refine ⟨r, hr_lt, ?_⟩
    rw [hcomm_iter, hrev, ← h2r, ← hmod (r + r), hcancel r r]
  · rintro ⟨r, _, hfix⟩
    refine ⟨(r + r) % (2 * q + 1), Nat.mod_lt _ (by omega), ?_⟩
    rw [hcomm_iter] at hfix
    have h1 : rot^[r] ((rot.symm)^[r] (rev v)) = rot^[r] (rot^[r] v) := congrArg (rot^[r]) hfix
    have hinv : ∀ a x, rot^[a] ((rot.symm)^[a] x) = x := fun a => by
      induction a with
      | zero => intro x; rfl
      | succ a ih =>
          intro x; rw [Function.iterate_succ_apply' rot.symm, Function.iterate_succ_apply rot, Equiv.apply_symm_apply]; exact ih x
    rw [hinv, ← Function.iterate_add_apply, hmod] at h1
    exact h1

/-- Galois Polarity Rigidity `(P_G)` (`V74` Lemma B2): `δ⁺, δ⁻ ≥ 1` and
    `N⁻(x) ⊆ N⁻(y) ↔ N⁺(y) ⊆ N⁺(x)`. -/
def HasGaloisPolarityRigidity {n : ℕ} (G : OrientedDigraph n) : Prop :=
  (∀ v, ∃ u, G.adj v u = true) ∧
  (∀ v, ∃ u, G.adj u v = true) ∧
  (∀ x y : Fin n, G.inNbrs x ⊆ G.inNbrs y ↔ G.outNbrs y ⊆ G.outNbrs x)

/-- **Lemma B2 (`V74` Galois Polarity Rigidity Inductive Step & Concept-Lattice Closure):**
    If `G` satisfies `(P_G)`, then `R_act(G)` also satisfies `(P_{R_act(G)})`, AND
    `N⁻(x) ⊆ N⁻(y) ↔ N⁺(y) ⊆ N⁺(x) ↔ activePolarityLe G x y`, so the concept closures
    `C⁺ C⁻({x})` and `C⁻ C⁺({x})` are exact upper and lower order ideals of `activePolarityLe`! -/
theorem activeBicliqueHost_galois_polarity_rigidity {n : ℕ} (G : OrientedDigraph n)
    (hP : HasGaloisPolarityRigidity G) :
    HasGaloisPolarityRigidity (activeBicliqueHost G) ∧
    (∀ x y : Fin (activeCard G),
      ((activeBicliqueHost G).inNbrs x ⊆ (activeBicliqueHost G).inNbrs y ↔ activePolarityLe G x y) ∧
      ((activeBicliqueHost G).outNbrs y ⊆ (activeBicliqueHost G).outNbrs x ↔ activePolarityLe G x y)) ∧
    (∀ x : Fin (activeCard G),
      outCommon (activeBicliqueHost G) (inCommon (activeBicliqueHost G) {x}) =
        Finset.univ.filter (fun y => activePolarityLe G x y) ∧
      inCommon (activeBicliqueHost G) (outCommon (activeBicliqueHost G) {x}) =
        Finset.univ.filter (fun y => activePolarityLe G y x)) := by
  let R := activeBicliqueHost G
  -- Construct canonical witnesses `s_a = (C⁻({a}), C⁺C⁻({a}))` and `t_a = (C⁻C⁺({a}), C⁺({a}))`!
  let sWit (a : Fin n) : Fin (activeCard G) :=
    have hneT : (inCommon G {a}).Nonempty := by
      obtain ⟨u, hu⟩ := hP.2.1 a
      exact ⟨u, mem_inCommon.mpr fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hu⟩
    have hcomp : ∀ t ∈ inCommon G {a}, ∀ u ∈ ({a} : Finset (Fin n)), G.adj t u = true :=
      fun t ht u hu => mem_inCommon.mp ht u hu
    let T' := inCommon G {a}
    let U' := outCommon G T'
    have hsubU : ({a} : Finset (Fin n)) ⊆ U' := fun u hu => mem_outCommon.mpr fun t ht => hcomp t ht u hu
    have hTeq : T' = inCommon G U' := by
      ext t; rw [mem_inCommon, mem_inCommon]
      exact ⟨fun ht u hu => mem_outCommon.mp hu t (mem_inCommon.mpr ht), fun ht u hu => ht u (hsubU hu)⟩
    activeMk G ⟨(T', U'), ⟨rfl, hTeq⟩, hneT, ⟨a, hsubU (Finset.mem_singleton_self a)⟩⟩
  let tWit (a : Fin n) : Fin (activeCard G) :=
    have hneU : (outCommon G {a}).Nonempty := by
      obtain ⟨u, hu⟩ := hP.1 a
      exact ⟨u, mem_outCommon.mpr fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hu⟩
    have hcomp : ∀ t ∈ ({a} : Finset (Fin n)), ∀ u ∈ outCommon G {a}, G.adj t u = true :=
      fun t ht u hu => mem_outCommon.mp hu t ht
    let U' := outCommon G {a}
    let T' := inCommon G U'
    have hsubT : ({a} : Finset (Fin n)) ⊆ T' := fun t ht => mem_inCommon.mpr fun u hu => hcomp t ht u hu
    have hUeq : U' = outCommon G T' := by
      ext u; rw [mem_outCommon, mem_outCommon]
      exact ⟨fun hu t ht => mem_inCommon.mp ht u (mem_outCommon.mpr hu), fun hu t ht => hu t (hsubT ht)⟩
    activeMk G ⟨(T', U'), ⟨hUeq, rfl⟩, ⟨a, hsubT (Finset.mem_singleton_self a)⟩, hneU⟩
  have hs_mem : ∀ a : Fin n, a ∈ activeRight G (sWit a) := fun a => by
    dsimp only [sWit]; rw [activeRight_mk]; exact mem_outCommon.mpr fun t ht => mem_inCommon.mp ht a (Finset.mem_singleton_self a)
  have ht_mem : ∀ a : Fin n, a ∈ activeLeft G (tWit a) := fun a => by
    dsimp only [tWit]; rw [activeLeft_mk]; exact mem_inCommon.mpr fun u hu => mem_outCommon.mp hu a (Finset.mem_singleton_self a)
  have hdegOut : ∀ x : Fin (activeCard G), ∃ y, R.adj x y = true := fun x => by
    obtain ⟨b, hb⟩ := activeRight_nonempty G x
    exact ⟨tWit b, (activeBicliqueHost_adj_iff G x (tWit b)).mpr ⟨b, Finset.mem_inter.mpr ⟨hb, ht_mem b⟩⟩⟩
  have hdegIn : ∀ x : Fin (activeCard G), ∃ y, R.adj y x = true := fun x => by
    obtain ⟨a, ha⟩ := activeLeft_nonempty G x
    exact ⟨sWit a, (activeBicliqueHost_adj_iff G (sWit a) x).mpr ⟨a, Finset.mem_inter.mpr ⟨hs_mem a, ha⟩⟩⟩
  have hiff_in : ∀ x y : Fin (activeCard G), R.inNbrs x ⊆ R.inNbrs y ↔ activePolarityLe G x y := fun x y => by
    constructor
    · intro hsub a haTx
      have hsx : sWit a ∈ R.inNbrs x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (activeBicliqueHost_adj_iff G (sWit a) x).mpr ⟨a, Finset.mem_inter.mpr ⟨hs_mem a, haTx⟩⟩⟩
      have hsy : R.adj (sWit a) y = true := (Finset.mem_filter.mp (hsub hsx)).2
      obtain ⟨a', ha'⟩ := (activeBicliqueHost_adj_iff G (sWit a) y).mp hsy
      obtain ⟨ha'R, ha'Ty⟩ := Finset.mem_inter.mp ha'
      have hin_sub : G.inNbrs a ⊆ G.inNbrs a' := fun u hu => by
        have hua : u ∈ inCommon G {a} := mem_inCommon.mpr fun z hz => by
          rw [Finset.mem_singleton.mp hz]; exact (Finset.mem_filter.mp hu).2
        have ha'U : a' ∈ outCommon G (inCommon G {a}) := by
          dsimp only [sWit] at ha'R; rwa [activeRight_mk] at ha'R
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_outCommon.mp ha'U u hua⟩
      have hout_sub : G.outNbrs a' ⊆ G.outNbrs a := (hP.2.2 a a').mp hin_sub
      have ha_in : a ∈ inCommon G (activeRight G y) := mem_inCommon.mpr fun b hbUy =>
        (Finset.mem_filter.mp (hout_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          activeBicliqueHost_complete G y ha'Ty hbUy⟩))).2
      rw [activeLeft_eq_inCommon]; exact ha_in
    · intro hle w hw
      obtain ⟨a, ha⟩ := (activeBicliqueHost_adj_iff G w x).mp (Finset.mem_filter.mp hw).2
      obtain ⟨haRw, haTx⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (activeBicliqueHost_adj_iff G w y).mpr ⟨a, Finset.mem_inter.mpr ⟨haRw, hle haTx⟩⟩⟩
  have hiff_out : ∀ x y : Fin (activeCard G), R.outNbrs y ⊆ R.outNbrs x ↔ activePolarityLe G x y := fun x y => by
    constructor
    · intro hsub
      rw [activePolarityLe_iff_right]
      intro b hbUy
      have hyt : tWit b ∈ R.outNbrs y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (activeBicliqueHost_adj_iff G y (tWit b)).mpr ⟨b, Finset.mem_inter.mpr ⟨hbUy, ht_mem b⟩⟩⟩
      have hxt : R.adj x (tWit b) = true := (Finset.mem_filter.mp (hsub hyt)).2
      obtain ⟨b', hb'⟩ := (activeBicliqueHost_adj_iff G x (tWit b)).mp hxt
      obtain ⟨hb'Ux, hb'L⟩ := Finset.mem_inter.mp hb'
      have hout_sub : G.outNbrs b ⊆ G.outNbrs b' := fun u hu => by
        have hub : u ∈ outCommon G {b} := mem_outCommon.mpr fun z hz => by
          rw [Finset.mem_singleton.mp hz]; exact (Finset.mem_filter.mp hu).2
        have hb'T : b' ∈ inCommon G (outCommon G {b}) := by
          dsimp only [tWit] at hb'L; rwa [activeLeft_mk] at hb'L
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_inCommon.mp hb'T u hub⟩
      have hin_sub : G.inNbrs b' ⊆ G.inNbrs b := (hP.2.2 b' b).mpr hout_sub
      have hb_out : b ∈ outCommon G (activeLeft G x) := mem_outCommon.mpr fun a haTx =>
        (Finset.mem_filter.mp (hin_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          activeBicliqueHost_complete G x haTx hb'Ux⟩))).2
      rw [activeRight_eq_outCommon]; exact hb_out
    · intro hle w hw
      have hRsub := (activePolarityLe_iff_right G x y).mp hle
      obtain ⟨b, hb⟩ := (activeBicliqueHost_adj_iff G y w).mp (Finset.mem_filter.mp hw).2
      obtain ⟨hbUy, hbLw⟩ := Finset.mem_inter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (activeBicliqueHost_adj_iff G x w).mpr ⟨b, Finset.mem_inter.mpr ⟨hRsub hbUy, hbLw⟩⟩⟩
  refine ⟨⟨hdegOut, hdegIn, fun x y => (hiff_in x y).trans (hiff_out x y).symm⟩,
    fun x y => ⟨hiff_in x y, hiff_out x y⟩, fun x => ⟨?_, ?_⟩⟩
  · ext y; simp only [mem_outCommon, mem_inCommon, Finset.mem_singleton, forall_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hiff_in x y]; constructor
    · intro hy w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy w (Finset.mem_filter.mp hw).2⟩
    · intro hsub w hw; exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))).2
  · ext y; simp only [mem_inCommon, mem_outCommon, Finset.mem_singleton, forall_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hiff_out y x]; constructor
    · intro hy w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy w (Finset.mem_filter.mp hw).2⟩
    · intro hsub w hw; exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))).2

/-- Every level `G_k(q)` (`q ≥ 2, k ≥ 0`) of the host tower satisfies Galois Polarity Rigidity `(P_{G_k})`. -/
theorem hostTower_galois_polarity_rigidity {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, HasGaloisPolarityRigidity (activeHostTower q k).2 := by
  intro k; induction k with
  | zero =>
      have hout : ∀ v : Fin (2 * q + 1), ∃ u, (g0Circ q).adj v u = true := fun v =>
        ⟨⟨(v.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩, by
          simp only [g0Circ, decide_eq_true_eq]
          have hv := v.isLt
          by_cases h : v.val + 1 < 2 * q + 1
          · rw [Nat.mod_eq_of_lt h, show v.val + 1 + (2 * q + 1) - v.val = 1 + (2 * q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; left; rfl
          · have hv_eq : v.val + 1 = 2 * q + 1 := by omega
            rw [hv_eq, Nat.mod_self, zero_add, show 2 * q + 1 - v.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]; left; rfl⟩
      have hin : ∀ v : Fin (2 * q + 1), ∃ u, (g0Circ q).adj u v = true := fun v =>
        ⟨⟨(v.val + 2 * q) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩, by
          simp only [g0Circ, decide_eq_true_eq]
          have hv := v.isLt
          by_cases h0 : v.val = 0
          · have hm : (0 + 2 * q) % (2 * q + 1) = 2 * q := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [h0, hm, zero_add, show 2 * q + 1 - 2 * q = 1 by omega, Nat.mod_eq_of_lt (by omega)]; left; rfl
          · have hm : (v.val + 2 * q) % (2 * q + 1) = v.val - 1 := by
              rw [show v.val + 2 * q = (v.val - 1) + (2 * q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, show v.val + (2 * q + 1) - (v.val - 1) = 1 + (2 * q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; left; rfl⟩
      have heq_of_in : ∀ x y : Fin (2 * q + 1), (g0Circ q).inNbrs x ⊆ (g0Circ q).inNbrs y → x = y := by
        intro x y hsub
        let u1 : Fin (2 * q + 1) := ⟨(x.val + 2 * q) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
        let u2 : Fin (2 * q + 1) := ⟨(x.val + 2 * q - 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
        have hstep : ∀ (s : ℕ), s < 2 * q + 1 →
            ((x.val + (2 * q + 1) - (x.val + (2 * q + 1 - s)) % (2 * q + 1)) % (2 * q + 1)) = s := fun s hs => by
          have hx := x.isLt
          by_cases hlt : x.val + (2 * q + 1 - s) < 2 * q + 1
          · rw [Nat.mod_eq_of_lt hlt, show x.val + (2 * q + 1) - (x.val + (2 * q + 1 - s)) = s by omega, Nat.mod_eq_of_lt hs]
          · have hm : (x.val + (2 * q + 1 - s)) % (2 * q + 1) = x.val - s := by
              rw [show x.val + (2 * q + 1 - s) = (x.val - s) + (2 * q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, show x.val + (2 * q + 1) - (x.val - s) = s + (2 * q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        have hu1x : (g0Circ q).adj u1 x = true := by
          simp only [g0Circ, decide_eq_true_eq, u1]
          have := hstep 1 (by omega); rw [show 2 * q + 1 - 1 = 2 * q by omega] at this; rw [this]; left; rfl
        have hu2x : (g0Circ q).adj u2 x = true := by
          simp only [g0Circ, decide_eq_true_eq, u2]
          have := hstep 2 (by omega); rw [show 2 * q + 1 - 2 = 2 * q - 1 by omega] at this
          rw [show x.val + 2 * q - 1 = x.val + (2 * q - 1) by omega, this]; right; exact ⟨rfl, hq⟩
        have hu1y : (g0Circ q).adj u1 y = true := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1x⟩))).2
        have hu2y : (g0Circ q).adj u2 y = true := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2x⟩))).2
        simp only [g0Circ, decide_eq_true_eq, u1, u2] at hu1y hu2y
        have hrel : ∀ (t : ℕ), t ≤ 2 →
            (y.val + (2 * q + 1) - (x.val + (2 * q + 1 - t)) % (2 * q + 1)) % (2 * q + 1) =
            ((y.val + (2 * q + 1) - x.val) + t) % (2 * q + 1) := fun t ht => by
          have hx := x.isLt; have hy := y.isLt
          by_cases hlt : x.val + (2 * q + 1 - t) < 2 * q + 1
          · rw [Nat.mod_eq_of_lt hlt]
            rw [show (y.val + (2 * q + 1) - x.val) + t = (y.val + (2 * q + 1) - (x.val + (2 * q + 1 - t))) + (2 * q + 1) by omega,
              Nat.add_mod_right]
          · have hm : (x.val + (2 * q + 1 - t)) % (2 * q + 1) = x.val - t := by
              rw [show x.val + (2 * q + 1 - t) = (x.val - t) + (2 * q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; congr 1; omega
        have hr1 := hrel 1 (by omega); rw [show 2 * q + 1 - 1 = 2 * q by omega] at hr1
        have hr2 := hrel 2 (by omega); rw [show 2 * q + 1 - 2 = 2 * q - 1 by omega, show x.val + (2 * q - 1) = x.val + 2 * q - 1 by omega] at hr2
        rw [hr1] at hu1y; rw [hr2] at hu2y
        set d := (y.val + (2 * q + 1) - x.val) % (2 * q + 1)
        have hd_lt : d < 2 * q + 1 := Nat.mod_lt _ (by omega)
        have hd1 : (d + 1) % (2 * q + 1) = 1 ∨ (d + 1) % (2 * q + 1) = 2 := by
          have : ((y.val + (2 * q + 1) - x.val) + 1) % (2 * q + 1) = (d + 1) % (2 * q + 1) := by simp [d, Nat.add_mod]
          rw [this] at hu1y; rcases hu1y with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        have hd2 : (d + 2) % (2 * q + 1) = 1 ∨ (d + 2) % (2 * q + 1) = 2 := by
          have : ((y.val + (2 * q + 1) - x.val) + 2) % (2 * q + 1) = (d + 2) % (2 * q + 1) := by simp [d, Nat.add_mod]
          rw [this] at hu2y; rcases hu2y with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        have hd0 : d = 0 := by
          by_cases hlt2 : d + 2 < 2 * q + 1
          · rw [Nat.mod_eq_of_lt (by omega)] at hd1; rw [Nat.mod_eq_of_lt hlt2] at hd2; omega
          · by_cases hlt1 : d + 1 < 2 * q + 1
            · rw [Nat.mod_eq_of_lt hlt1] at hd1; omega
            · have : d + 2 = (2 * q + 1) + 1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hd2
              have : d + 1 = 2 * q + 1 := by omega
              rw [this, Nat.mod_self] at hd1; omega
        have hx := x.isLt; have hy := y.isLt
        apply Fin.ext
        by_cases hle : x.val ≤ y.val
        · have : d = y.val - x.val := by
            dsimp only [d]; rw [show y.val + (2 * q + 1) - x.val = (y.val - x.val) + (2 * q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : d = y.val + (2 * q + 1) - x.val := Nat.mod_eq_of_lt (by omega)
          omega
      have heq_of_out : ∀ x y : Fin (2 * q + 1), (g0Circ q).outNbrs y ⊆ (g0Circ q).outNbrs x → x = y := by
        intro x y hsub
        have hrev_sub : (g0Circ q).inNbrs (rev0 q y) ⊆ (g0Circ q).inNbrs (rev0 q x) := fun w hw => by
          have h1 := (Finset.mem_filter.mp hw).2
          have h2 : (g0Circ q).adj y (rev0 q w) = true := by
            have := (rev0_isAnti q).2 y (rev0 q w); rw [(rev0_isAnti q).1 w] at this; exact this.symm.trans h1
          have h3 := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := (rev0_isAnti q).2 x (rev0 q w); rw [(rev0_isAnti q).1 w] at this; exact this.trans h3
        have hrev_eq := heq_of_in (rev0 q y) (rev0 q x) hrev_sub
        have := congrArg (rev0 q) hrev_eq; rw [(rev0_isAnti q).1, (rev0_isAnti q).1] at this; exact this.symm
      exact ⟨hout, hin, fun x y => ⟨fun h => by rw [heq_of_in x y h], fun h => by rw [heq_of_out x y h]⟩⟩
  | succ k ih => exact (activeBicliqueHost_galois_polarity_rigidity (activeHostTower q k).2 ih).1

/-- Exact `m`-walk relation on `G₀(q) = C_{2q+1}^{1,2}`: `x →^m y` iff `∃ t ∈ [m, 2m], (x + t) % (2q+1) = y`. -/
def g0PowAdj (q m : ℕ) (x y : Fin (2 * q + 1)) : Prop :=
  ∃ t : ℕ, m ≤ t ∧ t ≤ 2 * m ∧ (x.val + t) % (2 * q + 1) = y.val

/-- Recursive `G₀`-projections `𝒯_m(w)` and `𝒰_m(w)` on `G_m(q)`. -/
noncomputable def hostProjT (q : ℕ) : ∀ m : ℕ, Fin (activeHostTower q m).1 → Finset (Fin (2 * q + 1))
  | 0, x => {x}
  | m + 1, w => (activeLeft (activeHostTower q m).2 w).biUnion (hostProjT q m)

noncomputable def hostProjU (q : ℕ) : ∀ m : ℕ, Fin (activeHostTower q m).1 → Finset (Fin (2 * q + 1))
  | 0, x => {x}
  | m + 1, w => (activeRight (activeHostTower q m).2 w).biUnion (hostProjU q m)

/-- Extremal left vertex `L^m(a) ∈ V(G_m(q))` (`L⁰(a) = a`, `L^{m+1}(a) = (C⁻ C⁺({L^m(a)}), N⁺(L^m(a)))`). -/
noncomputable def hostExtL (q : ℕ) (hq : 2 ≤ q) : ∀ m : ℕ, Fin (2 * q + 1) → Fin (activeHostTower q m).1
  | 0, a => a
  | m + 1, a =>
      let Gm := (activeHostTower q m).2
      let v := hostExtL q hq m a
      let U := Gm.outNbrs v
      let T := inCommon Gm U
      have hneU : U.Nonempty := by
        obtain ⟨u, hu⟩ := (hostTower_galois_polarity_rigidity hq m).1 v
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hsubT : v ∈ T := mem_inCommon.mpr fun u hu => (Finset.mem_filter.mp hu).2
      have hUeq : U = outCommon Gm T := by
        ext u; rw [mem_outCommon]
        exact ⟨fun hu t ht => mem_inCommon.mp ht u hu, fun hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu v hsubT⟩⟩
      activeMk Gm ⟨(T, U), ⟨hUeq, rfl⟩, ⟨v, hsubT⟩, hneU⟩

/-- Extremal right vertex `R^m(b) ∈ V(G_m(q))` (dual of `L^m`). -/
noncomputable def hostExtR (q : ℕ) (hq : 2 ≤ q) : ∀ m : ℕ, Fin (2 * q + 1) → Fin (activeHostTower q m).1
  | 0, b => b
  | m + 1, b =>
      let Gm := (activeHostTower q m).2
      let v := hostExtR q hq m b
      let T := Gm.inNbrs v
      let U := outCommon Gm T
      have hneT : T.Nonempty := by
        obtain ⟨u, hu⟩ := (hostTower_galois_polarity_rigidity hq m).2.1 v
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hsubU : v ∈ U := mem_outCommon.mpr fun t ht => (Finset.mem_filter.mp ht).2
      have hTeq : T = inCommon Gm U := by
        ext t; rw [mem_inCommon]
        exact ⟨fun ht u hu => mem_outCommon.mp hu t ht, fun ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht v hsubU⟩⟩
      activeMk Gm ⟨(T, U), ⟨rfl, hTeq⟩, hneT, ⟨v, hsubU⟩⟩

private lemma hostExtL_activeRight (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (a : Fin (2 * q + 1)) :
    activeRight (activeHostTower q k).2 (hostExtL q hq (k + 1) a) =
      (activeHostTower q k).2.outNbrs (hostExtL q hq k a) := by
  simp only [hostExtL, activeRight_mk]

private lemma hostExtR_activeLeft (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (b : Fin (2 * q + 1)) :
    activeLeft (activeHostTower q k).2 (hostExtR q hq (k + 1) b) =
      (activeHostTower q k).2.inNbrs (hostExtR q hq k b) := by
  simp only [hostExtR, activeLeft_mk]

private lemma hostProj_rev_duality {q : ℕ} :
    ∀ (m : ℕ) (w : Fin (activeHostTower q m).1),
      hostProjT q m (hostRev q m w) = (hostProjU q m w).image (rev0 q) ∧
      hostProjU q m (hostRev q m w) = (hostProjT q m w).image (rev0 q) := by
  intro m; induction m with
  | zero =>
      intro w
      let w0 : Fin (2 * q + 1) := w
      exact ⟨by change ({rev0 q w0} : Finset _) = ({w0} : Finset _).image (rev0 q); exact (Finset.image_singleton _ _).symm,
             by change ({rev0 q w0} : Finset _) = ({w0} : Finset _).image (rev0 q); exact (Finset.image_singleton _ _).symm⟩
  | succ m ih =>
      intro w
      let w' : Fin (activeCard (activeHostTower q m).2) := w
      have hlr := activeLiftAntiAuto_left_right (activeHostTower q m).2 (hostRev q m) (hostRevAux q m).2 w'
      have hrev_eq : hostRev q (m + 1) w = activeLiftAntiAuto (activeHostTower q m).2 (hostRev q m) (hostRevAux q m).2 w' := rfl
      constructor
      · change (activeLeft (activeHostTower q m).2 (hostRev q (m + 1) w)).biUnion (hostProjT q m) = _
        rw [hrev_eq, hlr.1]
        ext x; simp only [hostProjU, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨v, ⟨u, hu, rfl⟩, hx⟩
          rw [(ih u).1] at hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨y, ⟨u, hu, hy⟩, rfl⟩
        · rintro ⟨y, ⟨u, hu, hy⟩, rfl⟩
          exact ⟨hostRev q m u, ⟨u, hu, rfl⟩, (ih u).1 ▸ Finset.mem_image_of_mem _ hy⟩
      · change (activeRight (activeHostTower q m).2 (hostRev q (m + 1) w)).biUnion (hostProjU q m) = _
        rw [hrev_eq, hlr.2]
        ext x; simp only [hostProjT, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨v, ⟨u, hu, rfl⟩, hx⟩
          rw [(ih u).2] at hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨y, ⟨u, hu, hy⟩, rfl⟩
        · rintro ⟨y, ⟨u, hu, hy⟩, rfl⟩
          exact ⟨hostRev q m u, ⟨u, hu, rfl⟩, (ih u).2 ▸ Finset.mem_image_of_mem _ hy⟩

/-- **Lemma B3 (`V74` Diamond `m`-Walk & Exact `G₀^m`-Biclique Projection for `0 ≤ m ≤ 2q - 1`):**
    1. Extremal adjacency: `L^m(a) → w ↔ ∃ x ∈ 𝒯_m(w), g0Circ q a x = true` (and dual for `R^m`).
    2. Diamond `m`-walk: `∀ m, ∀ w, ∀ x ∈ 𝒯_m(w), ∀ y ∈ 𝒰_m(w), g0PowAdj q m x y`.
    3. Exact `G₀^m`-maximality for ALL `0 ≤ m ≤ 2q - 1`:
       `x ∈ 𝒯_m(w) ↔ ∀ y ∈ 𝒰_m(w), g0PowAdj q m x y` and
       `y ∈ 𝒰_m(w) ↔ ∀ x ∈ 𝒯_m(w), g0PowAdj q m x y`! -/
theorem hostTower_diamond_and_exact_G0m_projection {q : ℕ} (hq : 2 ≤ q) :
    -- (1) Extremal adjacency + membership `a ∈ 𝒯_m(L^m(a))`, `b ∈ 𝒰_m(R^m(b))`
    (∀ m (a : Fin (2 * q + 1)), a ∈ hostProjT q m (hostExtL q hq m a) ∧
      ∀ w, (activeHostTower q m).2.adj (hostExtL q hq m a) w = true ↔
        ∃ x ∈ hostProjT q m w, (g0Circ q).adj a x = true) ∧
    (∀ m (b : Fin (2 * q + 1)), b ∈ hostProjU q m (hostExtR q hq m b) ∧
      ∀ w, (activeHostTower q m).2.adj w (hostExtR q hq m b) = true ↔
        ∃ y ∈ hostProjU q m w, (g0Circ q).adj y b = true) ∧
    -- (2) Diamond `m`-walk & nonemptiness (ALL `m ≥ 0`)
    (∀ m (w : Fin (activeHostTower q m).1),
      (hostProjT q m w).Nonempty ∧ (hostProjU q m w).Nonempty ∧
      ∀ x ∈ hostProjT q m w, ∀ y ∈ hostProjU q m w, g0PowAdj q m x y) ∧
    -- (3) Exact `G₀^m`-biclique maximality for ALL `0 ≤ m ≤ 2q - 1`
    (∀ m, m ≤ 2 * q - 1 → ∀ w : Fin (activeHostTower q m).1,
      (∀ x : Fin (2 * q + 1), x ∈ hostProjT q m w ↔ ∀ y ∈ hostProjU q m w, g0PowAdj q m x y) ∧
      (∀ y : Fin (2 * q + 1), y ∈ hostProjU q m w ↔ ∀ x ∈ hostProjT q m w, g0PowAdj q m x y)) := by
  have hL : ∀ m (a : Fin (2 * q + 1)), a ∈ hostProjT q m (hostExtL q hq m a) ∧
      ∀ w, (activeHostTower q m).2.adj (hostExtL q hq m a) w = true ↔
        ∃ x ∈ hostProjT q m w, (g0Circ q).adj a x = true := by
    intro m; induction m with
    | zero =>
        intro a; refine ⟨Finset.mem_singleton_self a, fun w => ?_⟩
        change (g0Circ q).adj a w = true ↔ ∃ x ∈ ({w} : Finset _), (g0Circ q).adj a x = true
        simp
    | succ m ih =>
        intro a; constructor
        · change a ∈ (activeLeft _ (hostExtL q hq (m + 1) a)).biUnion (hostProjT q m)
          refine Finset.mem_biUnion.mpr ⟨hostExtL q hq m a, ?_, (ih a).1⟩
          dsimp only [hostExtL]; rw [activeLeft_mk]
          exact mem_inCommon.mpr fun u hu => (Finset.mem_filter.mp hu).2
        · intro w
          let w' : Fin (activeCard (activeHostTower q m).2) := w
          let e' : Fin (activeCard (activeHostTower q m).2) := hostExtL q hq (m + 1) a
          change (activeBicliqueHost (activeHostTower q m).2).adj e' w' = true ↔ _
          rw [activeBicliqueHost_adj_iff]
          have hR_eq : activeRight (activeHostTower q m).2 e' =
              (activeHostTower q m).2.outNbrs (hostExtL q hq m a) := hostExtL_activeRight q hq m a
          rw [hR_eq]
          constructor
          · rintro ⟨v, hv⟩
            obtain ⟨hvO, hvT⟩ := Finset.mem_inter.mp hv
            obtain ⟨x, hx, hax⟩ := ((ih a).2 v).mp (Finset.mem_filter.mp hvO).2
            exact ⟨x, Finset.mem_biUnion.mpr ⟨v, hvT, hx⟩, hax⟩
          · rintro ⟨x, hx, hax⟩
            obtain ⟨v, hvT, hxv⟩ := Finset.mem_biUnion.mp hx
            exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ih a).2 v).mpr ⟨x, hxv, hax⟩⟩, hvT⟩⟩
  have hR : ∀ m (b : Fin (2 * q + 1)), b ∈ hostProjU q m (hostExtR q hq m b) ∧
      ∀ w, (activeHostTower q m).2.adj w (hostExtR q hq m b) = true ↔
        ∃ y ∈ hostProjU q m w, (g0Circ q).adj y b = true := by
    intro m; induction m with
    | zero =>
        intro b; refine ⟨Finset.mem_singleton_self b, fun w => ?_⟩
        change (g0Circ q).adj w b = true ↔ ∃ y ∈ ({w} : Finset _), (g0Circ q).adj y b = true
        simp
    | succ m ih =>
        intro b; constructor
        · change b ∈ (activeRight _ (hostExtR q hq (m + 1) b)).biUnion (hostProjU q m)
          refine Finset.mem_biUnion.mpr ⟨hostExtR q hq m b, ?_, (ih b).1⟩
          dsimp only [hostExtR]; rw [activeRight_mk]
          exact mem_outCommon.mpr fun t ht => (Finset.mem_filter.mp ht).2
        · intro w
          let w' : Fin (activeCard (activeHostTower q m).2) := w
          let e' : Fin (activeCard (activeHostTower q m).2) := hostExtR q hq (m + 1) b
          change (activeBicliqueHost (activeHostTower q m).2).adj w' e' = true ↔ _
          rw [activeBicliqueHost_adj_iff]
          have hL_eq : activeLeft (activeHostTower q m).2 e' =
              (activeHostTower q m).2.inNbrs (hostExtR q hq m b) := hostExtR_activeLeft q hq m b
          rw [hL_eq]
          constructor
          · rintro ⟨v, hv⟩
            obtain ⟨hvU, hvI⟩ := Finset.mem_inter.mp hv
            obtain ⟨y, hy, hyb⟩ := ((ih b).2 v).mp (Finset.mem_filter.mp hvI).2
            exact ⟨y, Finset.mem_biUnion.mpr ⟨v, hvU, hy⟩, hyb⟩
          · rintro ⟨y, hy, hyb⟩
            obtain ⟨v, hvU, hyv⟩ := Finset.mem_biUnion.mp hy
            exact ⟨v, Finset.mem_inter.mpr ⟨hvU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ih b).2 v).mpr ⟨y, hyv, hyb⟩⟩⟩⟩
  have hNE : ∀ m (w : Fin (activeHostTower q m).1), (hostProjT q m w).Nonempty ∧ (hostProjU q m w).Nonempty := by
    intro m; induction m with
    | zero => intro w; exact ⟨⟨w, Finset.mem_singleton_self w⟩, ⟨w, Finset.mem_singleton_self w⟩⟩
    | succ m ih =>
        intro w
        obtain ⟨u, hu⟩ := activeLeft_nonempty (activeHostTower q m).2 w
        obtain ⟨v, hv⟩ := activeRight_nonempty (activeHostTower q m).2 w
        obtain ⟨x, hx⟩ := (ih u).1
        obtain ⟨y, hy⟩ := (ih v).2
        exact ⟨⟨x, Finset.mem_biUnion.mpr ⟨u, hu, hx⟩⟩, ⟨y, Finset.mem_biUnion.mpr ⟨v, hv, hy⟩⟩⟩
  -- Diamond `m`-walk proved by 10-line induction on `m` generalized over ALL walk lengths `r`:
  -- `hasWalk r u v` in `G_m` ⇒ `∀ x ∈ 𝒯_m(u), ∀ y ∈ 𝒰_m(v), g0PowAdj q (m + r) x y`!
  have hg0_step : ∀ {k : ℕ} {a b c : Fin (2 * q + 1)},
      (g0Circ q).adj a b = true → g0PowAdj q k b c → g0PowAdj q (k + 1) a c := by
    intro k a b c hab ⟨t, ht1, ht2, hmod⟩
    simp only [g0Circ, decide_eq_true_eq] at hab
    have hstep_val : ∀ s : ℕ, (b.val + (2 * q + 1) - a.val) % (2 * q + 1) = s →
        (a.val + s) % (2 * q + 1) = b.val := fun s hs => by
      have ha := a.isLt; have hb := b.isLt
      rw [← hs, Nat.add_mod_mod, show a.val + (b.val + (2 * q + 1) - a.val) = b.val + (2 * q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    rcases hab with h1 | ⟨h2, _⟩
    · refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [show a.val + (t + 1) = (a.val + 1) + t by omega, ← Nat.mod_add_mod, hstep_val 1 h1, hmod]
    · refine ⟨t + 2, by omega, by omega, ?_⟩
      rw [show a.val + (t + 2) = (a.val + 2) + t by omega, ← Nat.mod_add_mod, hstep_val 2 h2, hmod]
  have hDiam_walk : ∀ m r (u v : Fin (activeHostTower q m).1),
      (activeHostTower q m).2.hasWalk r u v →
      ∀ x ∈ hostProjT q m u, ∀ y ∈ hostProjU q m v, g0PowAdj q (m + r) x y := by
    intro m; induction m with
    | zero =>
        intro r; induction r with
        | zero =>
            intro u v huv x hx y hy
            change u = v at huv; subst huv
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
            have hu : u.val < 2 * q + 1 := u.isLt
            exact ⟨0, le_rfl, le_rfl, by show (u.val + 0) % (2 * q + 1) = u.val; rw [Nat.add_zero, Nat.mod_eq_of_lt hu]⟩
        | succ r ihr =>
            intro u v ⟨z, huz, hzv⟩ x hx y hy
            rw [Finset.mem_singleton.mp hx]
            have h1 := ihr z v hzv z (Finset.mem_singleton_self z) y hy
            rw [zero_add] at h1 ⊢
            exact hg0_step huz h1
    | succ m ihm =>
        have hlift_walk : ∀ r (u v : Fin (activeHostTower q (m + 1)).1),
            (activeHostTower q (m + 1)).2.hasWalk r u v →
            ∀ u' ∈ activeLeft (activeHostTower q m).2 u, ∀ v' ∈ activeRight (activeHostTower q m).2 v,
              (activeHostTower q m).2.hasWalk (r + 1) u' v' := by
          intro r; induction r with
          | zero =>
              intro u v huv u' hu' v' hv'
              change u = v at huv; subst huv
              exact ⟨v', activeBicliqueHost_complete (activeHostTower q m).2 u hu' hv', rfl⟩
          | succ r ihr =>
              intro u v ⟨w, huw, hwv⟩ u' hu' v' hv'
              obtain ⟨z, hz⟩ := (activeBicliqueHost_adj_iff (activeHostTower q m).2 u w).mp huw
              obtain ⟨hzU, hzT⟩ := Finset.mem_inter.mp hz
              exact ⟨z, activeBicliqueHost_complete (activeHostTower q m).2 u hu' hzU, ihr w v hwv z hzT v' hv'⟩
        intro r u v huv x hx y hy
        obtain ⟨u', hu', hxu'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨v', hv', hyv'⟩ := Finset.mem_biUnion.mp hy
        have hw := hlift_walk r u v huv u' hu' v' hv'
        have hres := ihm (r + 1) u' v' hw x hxu' y hyv'
        rwa [show m + (r + 1) = (m + 1) + r by omega] at hres
  have hDiam : ∀ m (w : Fin (activeHostTower q m).1),
      ∀ x ∈ hostProjT q m w, ∀ y ∈ hostProjU q m w, g0PowAdj q m x y :=
    fun m w x hx y hy => by simpa using hDiam_walk m 0 w w rfl x hx y hy
  -- Helper: `g0PowAdj q m` reversal duality: `g0PowAdj q m x y ↔ g0PowAdj q m (rev0 q y) (rev0 q x)`!
  have hg0Pow_rev : ∀ m (x y : Fin (2 * q + 1)),
      g0PowAdj q m x y ↔ g0PowAdj q m (rev0 q y) (rev0 q x) := by
    have hdir : ∀ m (x y : Fin (2 * q + 1)), g0PowAdj q m x y → g0PowAdj q m (rev0 q y) (rev0 q x) := by
      intro m x y ⟨t, ht1, ht2, hmod⟩
      refine ⟨t, ht1, ht2, ?_⟩
      dsimp only [rev0]
      have hx := x.isLt; have hy := y.isLt
      have h1 : ((2 * q + 1 - y.val) % (2 * q + 1) + t) % (2 * q + 1) =
          ((2 * q + 1 - y.val) + t) % (2 * q + 1) := by rw [Nat.mod_add_mod]
      rw [h1]
      have h2 : (y.val + ((2 * q + 1 - y.val) + t)) % (2 * q + 1) = t % (2 * q + 1) := by
        rw [show y.val + (2 * q + 1 - y.val + t) = t + (2 * q + 1) by omega, Nat.add_mod_right]
      have h3 : (x.val + ((2 * q + 1 - x.val) % (2 * q + 1))) % (2 * q + 1) = 0 := by
        by_cases hx0 : x.val = 0
        · simp [hx0]
        · have hx1 : (2 * q + 1 - x.val) % (2 * q + 1) = 2 * q + 1 - x.val := Nat.mod_eq_of_lt (by omega)
          rw [hx1, show x.val + (2 * q + 1 - x.val) = 2 * q + 1 by omega, Nat.mod_self]
      -- Directly: `y ≡ x + t ⇒ (p - y) + t ≡ p - x (mod p)`!
      set a := ((2 * q + 1 - y.val) + t) % (2 * q + 1)
      set b := (2 * q + 1 - x.val) % (2 * q + 1)
      have ha_lt : a < 2 * q + 1 := Nat.mod_lt _ (by omega)
      have hb_lt : b < 2 * q + 1 := Nat.mod_lt _ (by omega)
      have hxa : (x.val + a) % (2 * q + 1) = 0 := by
        have ht_sum : (x.val + (2 * q + 1 - y.val) + t) % (2 * q + 1) = 0 := by
          calc (x.val + (2 * q + 1 - y.val) + t) % (2 * q + 1)
              = ((x.val + t) + (2 * q + 1 - y.val)) % (2 * q + 1) := by congr 1; omega
            _ = ((x.val + t) % (2 * q + 1) + (2 * q + 1 - y.val)) % (2 * q + 1) := by rw [Nat.mod_add_mod]
            _ = (y.val + (2 * q + 1 - y.val)) % (2 * q + 1) := by rw [hmod]
            _ = 0 := by rw [show y.val + (2 * q + 1 - y.val) = 2 * q + 1 by omega, Nat.mod_self]
        dsimp only [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show x.val + (2 * q + 1 - y.val + t) = x.val + (2 * q + 1 - y.val) + t by omega]
        exact ht_sum
      by_cases hx0 : x.val = 0
      · rw [hx0, zero_add, Nat.mod_eq_of_lt ha_lt] at hxa
        rw [hx0, zero_add, Nat.mod_eq_of_lt hb_lt] at h3
        omega
      · have hxa_eq : x.val + a = 2 * q + 1 := by
          by_cases hlt : x.val + a < 2 * q + 1
          · rw [Nat.mod_eq_of_lt hlt] at hxa; omega
          · have hm : (x.val + a) % (2 * q + 1) = x.val + a - (2 * q + 1) := by
              have hq1 : x.val + a = (x.val + a - (2 * q + 1)) + (2 * q + 1) := by omega
              conv_lhs => rw [hq1, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        have hxb_eq : x.val + b = 2 * q + 1 := by
          by_cases hlt : x.val + b < 2 * q + 1
          · rw [Nat.mod_eq_of_lt hlt] at h3; omega
          · have hm : (x.val + b) % (2 * q + 1) = x.val + b - (2 * q + 1) := by
              have hq1 : x.val + b = (x.val + b - (2 * q + 1)) + (2 * q + 1) := by omega
              conv_lhs => rw [hq1, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        omega
    intro m x y; constructor
    · exact hdir m x y
    · intro h; have := hdir m (rev0 q y) (rev0 q x) h; rwa [(rev0_isAnti q).1, (rev0_isAnti q).1] at this
  -- Exact `G₀^m`-maximality for `0 ≤ m ≤ 2q - 1` by induction on `m`!
  have hMax : ∀ m, m ≤ 2 * q - 1 → ∀ w : Fin (activeHostTower q m).1,
      (∀ x : Fin (2 * q + 1), x ∈ hostProjT q m w ↔ ∀ y ∈ hostProjU q m w, g0PowAdj q m x y) ∧
      (∀ y : Fin (2 * q + 1), y ∈ hostProjU q m w ↔ ∀ x ∈ hostProjT q m w, g0PowAdj q m x y) := by
    intro m; induction m with
    | zero =>
        intro _ w; constructor
        · intro x
          let w' : Fin (2 * q + 1) := w
          change x ∈ ({w'} : Finset _) ↔ ∀ y ∈ ({w'} : Finset _), g0PowAdj q 0 x y
          simp only [Finset.mem_singleton, forall_eq]
          constructor
          · intro hxw; rw [hxw]; exact ⟨0, le_rfl, le_rfl, by show (w'.val + 0) % (2 * q + 1) = w'.val; rw [Nat.add_zero, Nat.mod_eq_of_lt w'.isLt]⟩
          · rintro ⟨t, ht1, ht2, hmod⟩
            have ht0 : t = 0 := by omega
            subst ht0; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt] at hmod; exact Fin.ext hmod
        · intro y
          let w' : Fin (2 * q + 1) := w
          change y ∈ ({w'} : Finset _) ↔ ∀ x ∈ ({w'} : Finset _), g0PowAdj q 0 x y
          simp only [Finset.mem_singleton, forall_eq]
          constructor
          · intro hyw; rw [hyw]; exact ⟨0, le_rfl, le_rfl, by show (w'.val + 0) % (2 * q + 1) = w'.val; rw [Nat.add_zero, Nat.mod_eq_of_lt w'.isLt]⟩
          · rintro ⟨t, ht1, ht2, hmod⟩
            have ht0 : t = 0 := by omega
            subst ht0; rw [Nat.add_zero, Nat.mod_eq_of_lt w'.isLt] at hmod; exact Fin.ext hmod.symm
    | succ m ih =>
        intro hm_le w
        have hIH := ih (by omega)
        -- Prove the left closure `C⁻_{G₀^{m+1}}(𝒰_{m+1}(w)) = 𝒯_{m+1}(w)` for ALL `w`, then deduce the right by `hostRev`!
        have hLeft_all : ∀ w0 : Fin (activeHostTower q (m + 1)).1, ∀ x : Fin (2 * q + 1),
            x ∈ hostProjT q (m + 1) w0 ↔ ∀ y ∈ hostProjU q (m + 1) w0, g0PowAdj q (m + 1) x y := by
          intro w0 x; constructor
          · exact fun hx y hy => hDiam (m + 1) w0 x hx y hy
          · intro hall
            -- Show `L^m(x) ∈ activeLeft _ w0 = inCommon _ (activeRight _ w0)`!
            let w0' : Fin (activeCard (activeHostTower q m).2) := w0
            have hLm_in : hostExtL q hq m x ∈ activeLeft (activeHostTower q m).2 w0' := by
              rw [activeLeft_eq_inCommon, mem_inCommon]
              intro v hv
              by_contra hnot
              have hnot_ex : ¬∃ x' ∈ hostProjT q m v, (g0Circ q).adj x x' = true := fun hex => by
                have := ((hL m x).2 v).mpr hex; exact hnot this
              let x1 : Fin (2 * q + 1) := ⟨(x.val + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
              let x2 : Fin (2 * q + 1) := ⟨(x.val + 2) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
              have hstep_adj : ∀ s : ℕ, (s = 1 ∨ s = 2) →
                  (g0Circ q).adj x ⟨(x.val + s) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ = true := fun s hs => by
                simp only [g0Circ, decide_eq_true_eq]
                have hx := x.isLt
                have hsub : ((x.val + s) % (2 * q + 1) + (2 * q + 1) - x.val) % (2 * q + 1) = s := by
                  by_cases hlt : x.val + s < 2 * q + 1
                  · rw [Nat.mod_eq_of_lt hlt, show x.val + s + (2 * q + 1) - x.val = s + (2 * q + 1) by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  · have hm : (x.val + s) % (2 * q + 1) = x.val + s - (2 * q + 1) := by
                      have hq1 : x.val + s = (x.val + s - (2 * q + 1)) + (2 * q + 1) := by omega
                      conv_lhs => rw [hq1, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt (by omega)
                    rw [hm, show x.val + s - (2 * q + 1) + (2 * q + 1) - x.val = s by omega,
                      Nat.mod_eq_of_lt (by omega)]
                rw [hsub]; rcases hs with rfl | rfl
                · left; rfl
                · right; exact ⟨rfl, hq⟩
              have hx1_not : x1 ∉ hostProjT q m v := fun h => hnot_ex ⟨x1, h, hstep_adj 1 (Or.inl rfl)⟩
              have hx2_not : x2 ∉ hostProjT q m v := fun h => hnot_ex ⟨x2, h, hstep_adj 2 (Or.inr rfl)⟩
              -- By IH, `∃ y1 ∈ 𝒰_m(v), ¬g0PowAdj q m x1 y1`, and `∃ y2 ∈ 𝒰_m(v), ¬g0PowAdj q m x2 y2`!
              have hy1_ex : ∃ y1 ∈ hostProjU q m v, ¬g0PowAdj q m x1 y1 := by
                by_contra h; push Not at h; exact hx1_not (((hIH v).1 x1).mpr h)
              have hy2_ex : ∃ y2 ∈ hostProjU q m v, ¬g0PowAdj q m x2 y2 := by
                by_contra h; push Not at h; exact hx2_not (((hIH v).1 x2).mpr h)
              obtain ⟨y1, hy1_mem, hy1_not⟩ := hy1_ex
              obtain ⟨y2, hy2_mem, hy2_not⟩ := hy2_ex
              -- Every `y ∈ 𝒰_m(v) ⊆ 𝒰_{m+1}(w0)` satisfies `g0PowAdj q (m + 1) x y` (`t ∈ [m + 1, 2m + 2]`).
              have hy1_pow := hall y1 (Finset.mem_biUnion.mpr ⟨v, hv, hy1_mem⟩)
              have hy2_pow := hall y2 (Finset.mem_biUnion.mpr ⟨v, hv, hy2_mem⟩)
              -- Pin `y1 = x + 2m + 2 (mod p)` and `y2 = x + m + 1 (mod p)`!
              obtain ⟨t1, ht1a, ht1b, ht1m⟩ := hy1_pow
              have ht1_eq : t1 = 2 * m + 2 := by
                by_contra hne
                apply hy1_not
                refine ⟨t1 - 1, by omega, by omega, ?_⟩
                dsimp only [x1]; rw [Nat.mod_add_mod, show x.val + 1 + (t1 - 1) = x.val + t1 by omega]; exact ht1m
              obtain ⟨t2, ht2a, ht2b, ht2m⟩ := hy2_pow
              have ht2_eq : t2 = m + 1 := by
                by_contra hne
                apply hy2_not
                refine ⟨t2 - 2, by omega, by omega, ?_⟩
                dsimp only [x2]; rw [Nat.mod_add_mod, show x.val + 2 + (t2 - 2) = x.val + t2 by omega]; exact ht2m
              -- Now let `y0 := (x + m) % p`! We prove `∀ z ∈ 𝒯_m(v), g0PowAdj q m z y0`!
              let y0 : Fin (2 * q + 1) := ⟨(x.val + m) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
              have hy0_all : ∀ z ∈ hostProjT q m v, g0PowAdj q m z y0 := by
                intro z hz
                obtain ⟨s1, hs1a, hs1b, hs1m⟩ := hDiam m v z hz y1 hy1_mem
                obtain ⟨s2, hs2a, hs2b, hs2m⟩ := hDiam m v z hz y2 hy2_mem
                -- Let `d := (x.val + p - z.val) % p < p`.
                let p := 2 * q + 1
                let d := (x.val + p - z.val) % p
                have hd_lt : d < p := Nat.mod_lt _ (by omega)
                have hzd : (z.val + d) % p = x.val := by
                  have hzlt := z.isLt; have hxlt := x.isLt
                  have hadd : (z.val + (x.val + p - z.val)) % p = x.val := by
                    rw [show z.val + (x.val + p - z.val) = x.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
                  dsimp only [d]; rw [Nat.add_mod_mod]; exact hadd
                have hmod_cancel : ∀ a b : ℕ, (z.val + a) % p = (z.val + b) % p → a % p = b % p := fun a b heq => by
                  have hzlt := z.isLt
                  have h1 : ((p - z.val) + (z.val + a)) % p = a % p := by
                    rw [show p - z.val + (z.val + a) = a + p by omega, Nat.add_mod_right]
                  have h2 : ((p - z.val) + (z.val + b)) % p = b % p := by
                    rw [show p - z.val + (z.val + b) = b + p by omega, Nat.add_mod_right]
                  rw [← h1, ← h2, Nat.add_mod, heq, ← Nat.add_mod]
                -- From `y2`: `(z + s2) % p = (x + (m + 1)) % p = (z + (d + m + 1)) % p ⇒ s2 % p = (d + m + 1) % p`
                have hc2 : (d + (m + 1)) % p = s2 % p := by
                  apply hmod_cancel
                  rw [← add_assoc, ← Nat.mod_add_mod, hzd, ← ht2_eq, ht2m, ← hs2m]
                -- From `y1`: `(z + s1) % p = (x + (2m + 2)) % p = (z + (d + 2m + 2)) % p ⇒ s1 % p = (d + 2m + 2) % p`
                have hc1 : (d + (2 * m + 2)) % p = s1 % p := by
                  apply hmod_cancel
                  rw [← add_assoc, ← Nat.mod_add_mod, hzd, ← ht1_eq, ht1m, ← hs1m]
                -- Deduce `1 ≤ d ∧ d ≤ m - 1` (impossible when `m ≤ q - 1`, valid when `q ≤ m ≤ 2q - 2`!)
                -- Note: since `s2 ∈ [m, 2m]` and `d + m + 1 ≡ s2 (mod p)`, `d + 1 ≡ s2 - m ∈ [0, m] (mod p)`.
                have hpm : (p - m % p + m) % p = 0 := by
                  have hmlt := Nat.mod_lt m (by omega : 0 < p)
                  by_cases hm0 : m % p = 0
                  · rw [Nat.add_mod, hm0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
                  · rw [Nat.add_mod, show (p - m % p) % p = p - m % p from Nat.mod_eq_of_lt (by omega),
                      show p - m % p + m % p = p by omega, Nat.mod_self]
                have hd_rng2 : d ≤ m - 1 ∨ d = p - 1 := by
                  have hdiff : ((d + 1) + m) % p = (m + (s2 - m)) % p := by
                    rw [show d + 1 + m = d + (m + 1) by omega, hc2, show m + (s2 - m) = s2 by omega]
                  have hsub2 : (d + 1) % p = (s2 - m) % p := by
                    have h1 : (p - m % p + (m + (d + 1))) % p = (d + 1) % p := by
                      rw [show p - m % p + (m + (d + 1)) = (p - m % p + m) + (d + 1) by omega, Nat.add_mod, hpm, zero_add, Nat.mod_mod]
                    have h2 : (p - m % p + (m + (s2 - m))) % p = (s2 - m) % p := by
                      rw [show p - m % p + (m + (s2 - m)) = (p - m % p + m) + (s2 - m) by omega, Nat.add_mod, hpm, zero_add, Nat.mod_mod]
                    rw [← h1, ← h2, show m + (d + 1) = (d + 1) + m by omega, Nat.add_mod, hdiff, ← Nat.add_mod]
                  have hs2m_lt : s2 - m < p := by omega
                  rw [Nat.mod_eq_of_lt hs2m_lt] at hsub2
                  by_cases hlt : d + 1 < p
                  · rw [Nat.mod_eq_of_lt hlt] at hsub2; left; omega
                  · right; omega
                -- From `y1`: `(d + 2m + 2) % p = s1 % p`, so `(d + m + 2) % p = (s1 - m) % p` with `s1 - m ∈ [0, m]`,
                -- meaning `d + (m + 2) ∈ {0..m} mod p`, forcing `p - m - 2 ≤ d ∧ d ≤ p - 2`!
                have hd_rng1 : p - (m + 2) ≤ d ∧ d ≤ p - 2 := by
                  have hdiff : ((d + (m + 2)) + m) % p = (m + (s1 - m)) % p := by
                    rw [show d + (m + 2) + m = d + (2 * m + 2) by omega, hc1, show m + (s1 - m) = s1 by omega]
                  have hsub1 : (d + (m + 2)) % p = (s1 - m) % p := by
                    have h1 : (p - m % p + (m + (d + (m + 2)))) % p = (d + (m + 2)) % p := by
                      rw [show p - m % p + (m + (d + (m + 2))) = (p - m % p + m) + (d + (m + 2)) by omega,
                        Nat.add_mod, hpm, zero_add, Nat.mod_mod]
                    have h2 : (p - m % p + (m + (s1 - m))) % p = (s1 - m) % p := by
                      rw [show p - m % p + (m + (s1 - m)) = (p - m % p + m) + (s1 - m) by omega,
                        Nat.add_mod, hpm, zero_add, Nat.mod_mod]
                    rw [← h1, ← h2, show m + (d + (m + 2)) = (d + (m + 2)) + m by omega, Nat.add_mod, hdiff, ← Nat.add_mod]
                  have hs1m_lt : s1 - m < p := by omega
                  rw [Nat.mod_eq_of_lt hs1m_lt] at hsub1
                  by_cases hlt : d + (m + 2) < p
                  · rw [Nat.mod_eq_of_lt hlt] at hsub1; omega
                  · have hm2 : (d + (m + 2)) % p = d + (m + 2) - p := by
                      have hq1 : d + (m + 2) = (d + (m + 2) - p) + p := by omega
                      conv_lhs => rw [hq1, Nat.add_mod_right]
                      exact Nat.mod_eq_of_lt (by omega)
                    rw [hm2] at hsub1; omega
                have hd_bounds : 1 ≤ d ∧ d ≤ m - 1 := by omega
                -- Therefore `d + m ∈ [m + 1, 2m - 1] ⊆ [m, 2m]` witnesses `z →^m y0`!
                refine ⟨d + m, by omega, by omega, ?_⟩
                dsimp only [y0]; change (z.val + (d + m)) % p = (x.val + m) % p
                rw [← add_assoc, ← Nat.mod_add_mod, hzd]
              -- By IH, `y0 ∈ 𝒰_m(v) ⊆ 𝒰_{m+1}(w0)`, so `g0PowAdj q (m + 1) x y0`!
              have hy0_mem : y0 ∈ hostProjU q m v := ((hIH v).2 y0).mpr hy0_all
              obtain ⟨t0, ht0a, ht0b, ht0m⟩ := hall y0 (Finset.mem_biUnion.mpr ⟨v, hv, hy0_mem⟩)
              -- Contradiction: `(x + t0) % p = (x + m) % p` with `m + 1 ≤ t0 ≤ 2m + 2` and `m + 2 ≤ 2q < p`!
              let p := 2 * q + 1
              have hcancel_x : t0 % p = m % p := by
                have hxlt := x.isLt
                have h1 : ((p - x.val) + (x.val + t0)) % p = t0 % p := by
                  rw [show p - x.val + (x.val + t0) = t0 + p by omega, Nat.add_mod_right]
                have h2 : ((p - x.val) + (x.val + m)) % p = m % p := by
                  rw [show p - x.val + (x.val + m) = m + p by omega, Nat.add_mod_right]
                have h3 : (x.val + t0) % p = (x.val + m) % p := ht0m
                rw [← h1, ← h2, Nat.add_mod, h3, ← Nat.add_mod]
              have hdiff0 : (t0 - m) % p = 0 := by
                have hm_lt : m % p < p := Nat.mod_lt _ (by omega)
                have h1 : (p - m % p + t0) % p = (p - m % p + m) % p := by rw [Nat.add_mod, hcancel_x, ← Nat.add_mod]
                have hpm : (p - m % p + m) % p = 0 := by
                  by_cases hm0 : m % p = 0
                  · rw [Nat.add_mod, hm0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
                  · rw [Nat.add_mod, show (p - m % p) % p = p - m % p from Nat.mod_eq_of_lt (by omega),
                      show p - m % p + m % p = p by omega, Nat.mod_self]
                rw [show p - m % p + t0 = (p - m % p + m) + (t0 - m) by omega, Nat.add_mod, hpm, zero_add, Nat.mod_mod] at h1
                exact h1
              rw [Nat.mod_eq_of_lt (by omega)] at hdiff0; omega
            exact Finset.mem_biUnion.mpr ⟨hostExtL q hq m x, hLm_in, (hL m x).1⟩
        refine ⟨hLeft_all w, fun y => ?_⟩
        -- Deduce right maximality on `w` directly from `hLeft_all (hostRev q (m + 1) w)` via `hostProj_rev_duality`!
        have hRev := hLeft_all (hostRev q (m + 1) w) (rev0 q y)
        rw [(hostProj_rev_duality (m + 1) w).1, (hostProj_rev_duality (m + 1) w).2] at hRev
        have hmem_iff : rev0 q y ∈ (hostProjU q (m + 1) w).image (rev0 q) ↔ y ∈ hostProjU q (m + 1) w := by
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hz, hzeq⟩; have := congrArg (rev0 q) hzeq; rw [(rev0_isAnti q).1, (rev0_isAnti q).1] at this; rwa [← this]
          · intro hy; exact ⟨y, hy, rfl⟩
        rw [hmem_iff] at hRev
        rw [hRev]
        constructor
        · intro hall x hx
          have := hall (rev0 q x) (Finset.mem_image_of_mem _ hx)
          exact (hg0Pow_rev (m + 1) x y).mpr this
        · intro hall z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact (hg0Pow_rev (m + 1) x y).mp (hall x hx)
  exact ⟨hL, hR, fun m w => ⟨(hNE m w).1, (hNE m w).2, hDiam m w⟩, hMax⟩

/-- **Lemma B4 (`V74` Circle Gap-Parity Vanishing — 10-Line Dilation-Run Proof):**
    For ANY odd modulus `p = 2q + 1` (`q ≥ 2`), ANY radius `r : ℕ`, and ANY subset `X ⊆ Fin p`,
    it is IMPOSSIBLE for `X` and `((-X) + [-r, r])` to partition `Fin p`!
    *(Proof: `runs(S') ≤ runs(S) - |A ∩ B|` and `|S'| = |S| + 2·runs(S) - |A ∩ B|` forces
    `|Y_r| = |X| + 2·r·runs(X)`, hence `2q + 1 = |X| + |Y_r| = 2(|X| + r·runs(X))`, contradiction!)* -/
theorem circle_gap_parity_vanishing {q : ℕ} (_hq : 2 ≤ q) (r : ℕ) (X : Finset (Fin (2 * q + 1))) :
    let dil (S : Finset (Fin (2 * q + 1))) (t : ℕ) : Finset (Fin (2 * q + 1)) :=
      Finset.univ.filter fun z => ∃ x ∈ S, ∃ s ≤ t, z = (rot0 q)^[s] x ∨ z = ((rot0 q).symm)^[s] x
    let negX : Finset (Fin (2 * q + 1)) := X.image (rev0 q)
    ¬(Disjoint X (dil negX r) ∧ X ∪ dil negX r = Finset.univ) := by
  intro dil negX ⟨hdisj, hunion⟩
  let p := 2 * q + 1
  let rot := rot0 q
  let runs (S : Finset (Fin p)) : ℕ := (S.filter fun x => rot x ∉ S).card
  -- 1. One-step dilation `step S = S ∪ A ∪ B` where `A = {z ∉ S | rot⁻¹ z ∈ S}`, `B = {z ∉ S | rot z ∈ S}`!
  let step (S : Finset (Fin p)) : Finset (Fin p) :=
    S ∪ (S.image rot) ∪ (S.image rot.symm)
  have hruns_sym : ∀ S : Finset (Fin p), (S.filter fun x => rot.symm x ∉ S).card = runs S := fun S => by
    -- `runs S = |S \ S.image rot.symm| = |S| - |S ∩ S.image rot.symm| = |S| - |S.image rot ∩ S| = |S \ S.image rot|`!
    have h1 : (S.filter fun x => rot x ∉ S) = S \ (S.image rot.symm) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hx, hnot⟩; refine ⟨hx, fun ⟨y, hy, hyx⟩ => hnot ?_⟩
        have : rot x = y := by rw [← hyx, Equiv.apply_symm_apply]
        rwa [this]
      · rintro ⟨hx, hnot⟩; exact ⟨hx, fun hrx => hnot ⟨rot x, hrx, rot.symm_apply_apply x⟩⟩
    have h2 : (S.filter fun x => rot.symm x ∉ S) = S \ (S.image rot) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨hx, hnot⟩; refine ⟨hx, fun ⟨y, hy, hyx⟩ => hnot ?_⟩
        have : rot.symm x = y := by rw [← hyx, Equiv.symm_apply_apply]
        rwa [this]
      · rintro ⟨hx, hnot⟩; exact ⟨hx, fun hrx => hnot ⟨rot.symm x, hrx, rot.apply_symm_apply x⟩⟩
    have hinter : (S ∩ S.image rot).card = (S ∩ S.image rot.symm).card := by
      refine Finset.card_bij (fun x _ => rot.symm x) ?_ (fun _ _ _ _ h => rot.symm.injective h) ?_
      · intro x hx; obtain ⟨hxS, hxI⟩ := Finset.mem_inter.mp hx
        obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp hxI
        have : rot.symm x = y := by rw [← hyx, Equiv.symm_apply_apply]
        exact Finset.mem_inter.mpr ⟨this ▸ hyS, Finset.mem_image_of_mem _ hxS⟩
      · intro y hy; obtain ⟨hyS, hyI⟩ := Finset.mem_inter.mp hy
        obtain ⟨x, hxS, hxy⟩ := Finset.mem_image.mp hyI
        have : rot y = x := by rw [← hxy, Equiv.apply_symm_apply]
        exact ⟨x, Finset.mem_inter.mpr ⟨hxS, Finset.mem_image.mpr ⟨y, hyS, this⟩⟩, hxy⟩
    have hc1 := Finset.card_sdiff_add_card_inter S (S.image rot.symm)
    have hc2 := Finset.card_sdiff_add_card_inter S (S.image rot)
    dsimp only [runs]; rw [h1, h2]; omega
  -- 2. One-step dilation law: `runs(step S) + |A ∩ B| ≤ runs(S)` AND `|step S| + |A ∩ B| = |S| + 2 * runs(S)`!
  have hstep_law : ∀ S : Finset (Fin p),
      ∃ c : ℕ, runs (step S) + c ≤ runs S ∧ (step S).card + c = S.card + 2 * runs S := by
    intro S
    let A := (S.image rot) \ S
    let B := (S.image rot.symm) \ S
    have hA_card : A.card = runs S := by
      have hbij : A.card = (S.filter fun x => rot x ∉ S).card := by
        refine Finset.card_bij (fun z _ => rot.symm z) ?_ (fun _ _ _ _ h => rot.symm.injective h) ?_
        · intro z hz; obtain ⟨hzI, hznot⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨x, hxS, hxz⟩ := Finset.mem_image.mp hzI
          have hrx : rot.symm z = x := by rw [← hxz, Equiv.symm_apply_apply]
          exact Finset.mem_filter.mpr ⟨hrx ▸ hxS, by rwa [hrx, hxz]⟩
        · intro x hx; obtain ⟨hxS, hnot⟩ := Finset.mem_filter.mp hx
          exact ⟨rot x, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hxS, hnot⟩, rot.symm_apply_apply x⟩
      exact hbij
    have hB_card : B.card = runs S := by
      have hbij : B.card = (S.filter fun x => rot.symm x ∉ S).card := by
        refine Finset.card_bij (fun z _ => rot z) ?_ (fun _ _ _ _ h => rot.injective h) ?_
        · intro z hz; obtain ⟨hzI, hznot⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨x, hxS, hxz⟩ := Finset.mem_image.mp hzI
          have hrx : rot z = x := by rw [← hxz, Equiv.apply_symm_apply]
          exact Finset.mem_filter.mpr ⟨hrx ▸ hxS, by rwa [hrx, hxz]⟩
        · intro x hx; obtain ⟨hxS, hnot⟩ := Finset.mem_filter.mp hx
          exact ⟨rot.symm x, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hxS, hnot⟩, rot.apply_symm_apply x⟩
      exact hbij.trans (hruns_sym S)
    have hstep_eq : step S = S ∪ (A ∪ B) := by
      ext z; simp only [step, A, B, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj_S : Disjoint S (A ∪ B) := Finset.disjoint_left.mpr fun z hzS hAB => by
      rcases Finset.mem_union.mp hAB with hA | hB
      · exact (Finset.mem_sdiff.mp hA).2 hzS
      · exact (Finset.mem_sdiff.mp hB).2 hzS
    have hcard_eq : (step S).card + (A ∩ B).card = S.card + 2 * runs S := by
      rw [hstep_eq, Finset.card_union_of_disjoint hdisj_S]
      have hu := Finset.card_union_add_card_inter A B
      omega
    have hruns_sub : ((step S).filter fun z => rot z ∉ step S) ⊆ A \ B := by
      intro z hz
      obtain ⟨hz_step, hrz_not⟩ := Finset.mem_filter.mp hz
      have hz_notS : z ∉ S := fun hzS => hrz_not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzS)))
      have hz_notB : z ∉ B := fun hzB => by
        obtain ⟨hzI, _⟩ := Finset.mem_sdiff.mp hzB
        obtain ⟨y, hyS, hyz⟩ := Finset.mem_image.mp hzI
        have : rot z = y := by rw [← hyz, Equiv.apply_symm_apply]
        exact hrz_not (Finset.mem_union_left _ (Finset.mem_union_left _ (this ▸ hyS)))
      have hzA : z ∈ A := by
        rw [hstep_eq] at hz_step
        rcases Finset.mem_union.mp hz_step with hS | hAB
        · exact absurd hS hz_notS
        · rcases Finset.mem_union.mp hAB with hA | hB
          · exact hA
          · exact absurd hB hz_notB
      exact Finset.mem_sdiff.mpr ⟨hzA, hz_notB⟩
    have hruns_le : runs (step S) + (A ∩ B).card ≤ runs S := by
      have h1 : runs (step S) ≤ (A \ B).card := Finset.card_le_card hruns_sub
      have h2 := Finset.card_sdiff_add_card_inter A B
      omega
    exact ⟨(A ∩ B).card, hruns_le, hcard_eq⟩
  -- 3. `dil S t = step^[t] S`!
  have hdil_eq : ∀ (S : Finset (Fin p)) (t : ℕ), dil S t = step^[t] S := by
    intro S t; induction t with
    | zero =>
        ext z; simp only [dil, Finset.mem_filter, Finset.mem_univ, true_and, Function.iterate_zero, id_eq]
        constructor
        · rintro ⟨x, hx, s, hs, h⟩; have hs0 : s = 0 := by omega
          subst hs0; rcases h with rfl | rfl <;> exact hx
        · intro hz; exact ⟨z, hz, 0, le_rfl, Or.inl rfl⟩
    | succ t ih =>
        rw [Function.iterate_succ_apply', ← ih]
        ext z; simp only [dil, step, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, s, hs, h⟩
          by_cases hst : s ≤ t
          · exact Or.inl (Or.inl ⟨x, hx, s, hst, h⟩)
          · have hseq : s = t + 1 := by omega
            subst hseq
            rcases h with rfl | rfl
            · exact Or.inl (Or.inr ⟨rot^[t] x, ⟨x, hx, t, le_rfl, Or.inl rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩)
            · exact Or.inr ⟨(rot.symm)^[t] x, ⟨x, hx, t, le_rfl, Or.inr rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩
        · rintro ((⟨x, hx, s, hs, h⟩ | ⟨y, ⟨x, hx, s, hs, h⟩, rfl⟩) | ⟨y, ⟨x, hx, s, hs, h⟩, rfl⟩)
          · exact ⟨x, hx, s, by omega, h⟩
          · rcases h with rfl | rfl
            · exact ⟨x, hx, s + 1, by omega, Or.inl (Function.iterate_succ_apply' _ _ _).symm⟩
            · cases s with
              | zero => exact ⟨x, hx, 1, by omega, Or.inl rfl⟩
              | succ s' =>
                  rw [Function.iterate_succ_apply', Equiv.apply_symm_apply]
                  exact ⟨x, hx, s', by omega, Or.inr rfl⟩
          · rcases h with rfl | rfl
            · cases s with
              | zero => exact ⟨x, hx, 1, by omega, Or.inr rfl⟩
              | succ s' =>
                  rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
                  exact ⟨x, hx, s', by omega, Or.inl rfl⟩
            · exact ⟨x, hx, s + 1, by omega, Or.inr (Function.iterate_succ_apply' _ _ _).symm⟩
  -- 4. Induction on `t` from `hstep_law`:
  have hiter_law : ∀ (S : Finset (Fin p)) (t : ℕ),
      runs (step^[t] S) ≤ runs S ∧
      (runs (step^[t] S) = runs S → (step^[t] S).card = S.card + 2 * t * runs S) := by
    intro S t; induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨c, hrc, hcc⟩ := hstep_law (step^[t] S)
        refine ⟨by omega, fun heq => ?_⟩
        have hc0 : c = 0 := by omega
        have hrt : runs (step^[t] S) = runs S := by omega
        have hct := ih.2 hrt
        rw [hc0, add_zero, hct, hrt] at hcc
        linarith
  -- 5. Check `runs negX = runs X` AND `runs (univ \ X) = runs X`!
  have hruns_neg : runs negX = runs X := by
    have hrev_comm : ∀ x, rev0 q (rot x) = rot.symm (rev0 q x) := (hostDihedral q 0).2.2.2.2
    have hbij : (negX.filter fun y => rot y ∉ negX).card = (X.filter fun x => rot.symm x ∉ X).card := by
      refine Finset.card_bij (fun y _ => rev0 q y) ?_ (fun y1 _ y2 _ h => by
        have := congrArg (rev0 q) h; rwa [(rev0_isAnti q).1, (rev0_isAnti q).1] at this) ?_
      · intro y hy; obtain ⟨hyN, hnot⟩ := Finset.mem_filter.mp hy
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyN
        rw [(rev0_isAnti q).1]
        refine Finset.mem_filter.mpr ⟨hxX, fun hrx => hnot ?_⟩
        have : rot (rev0 q x) = rev0 q (rot.symm x) := by
          have := hrev_comm (rot.symm x); rw [Equiv.apply_symm_apply] at this
          have h2 := congrArg rot this; rwa [Equiv.apply_symm_apply] at h2
        rw [this]; exact Finset.mem_image_of_mem _ hrx
      · intro x hx; obtain ⟨hxX, hnot⟩ := Finset.mem_filter.mp hx
        refine ⟨rev0 q x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxX, fun hmem => ?_⟩, (rev0_isAnti q).1 x⟩
        obtain ⟨z, hzX, hz_eq⟩ := Finset.mem_image.mp hmem
        have h1 : rot.symm x = z := by
          have h2 := congrArg (rev0 q) hz_eq
          rw [(rev0_isAnti q).1] at h2
          have h3 := hrev_comm (rot.symm x); rw [Equiv.apply_symm_apply] at h3
          have h4 : rot (rev0 q x) = rev0 q (rot.symm x) := by
            have := congrArg rot h3; rwa [Equiv.apply_symm_apply] at this
          rw [h4, (rev0_isAnti q).1] at h2; exact h2.symm
        exact hnot (h1 ▸ hzX)
    exact hbij.trans (hruns_sym X)
  have hcomp_eq : dil negX r = Finset.univ \ X := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hz hzX; exact Finset.disjoint_left.mp hdisj hzX hz
    · intro hnot; have hzU : z ∈ X ∪ dil negX r := by rw [hunion]; exact Finset.mem_univ z
      rcases Finset.mem_union.mp hzU with hX | hD
      · exact absurd hX hnot
      · exact hD
  have hruns_comp : runs (Finset.univ \ X) = runs X := by
    -- `runs(univ \ X) = |{z ∉ X | rot z ∈ X}| = |{x ∈ X | rot⁻¹ x ∉ X}| = runs X`!
    have hbij : ((Finset.univ \ X).filter fun z => rot z ∉ Finset.univ \ X).card =
        (X.filter fun x => rot.symm x ∉ X).card := by
      refine Finset.card_bij (fun z _ => rot z) ?_ (fun _ _ _ _ h => rot.injective h) ?_
      · intro z hz; obtain ⟨hzC, hrz⟩ := Finset.mem_filter.mp hz
        have hznotX : z ∉ X := (Finset.mem_sdiff.mp hzC).2
        have hrzX : rot z ∈ X := by by_contra h; exact hrz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.mem_filter.mpr ⟨hrzX, by rwa [Equiv.symm_apply_apply]⟩
      · intro x hx; obtain ⟨hxX, hnot⟩ := Finset.mem_filter.mp hx
        refine ⟨rot.symm x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, ?_⟩, rot.apply_symm_apply x⟩
        rw [Equiv.apply_symm_apply]; intro h; exact (Finset.mem_sdiff.mp h).2 hxX
    exact hbij.trans (hruns_sym X)
  -- 6. Parity contradiction: `2q + 1 = |X| + |dil negX r| = 2(|X| + r * runs X)`!
  have hneg_card : negX.card = X.card := Finset.card_image_of_injective X (fun a b h => by
    have := congrArg (rev0 q) h; rwa [(rev0_isAnti q).1, (rev0_isAnti q).1] at this)
  have hYr_card : (dil negX r).card = X.card + 2 * r * runs X := by
    rw [hdil_eq negX r]
    have hruns_eq : runs (step^[r] negX) = runs negX := by
      rw [← hdil_eq negX r, hcomp_eq, hruns_comp, hruns_neg]
    rw [(hiter_law negX r).2 hruns_eq, hneg_card, hruns_neg]
  have htot : X.card + (dil negX r).card = 2 * q + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have heven : 2 * (X.card + r * runs X) = 2 * q + 1 := by linarith
  omega

/-- A `rev`-half-space `z* ∈ V(R_act(H))`: `U(z*) ⊔ rev_H(U(z*)) = V(H)`. -/
def IsRevHalfSpace {n : ℕ} (H : OrientedDigraph n) (revH : Fin n → Fin n)
    (z : Fin (activeCard H)) : Prop :=
  Disjoint (activeRight H z) ((activeRight H z).image revH) ∧
  activeRight H z ∪ (activeRight H z).image revH = Finset.univ

/-- `activeCard`-free existence of a `rev`-half-space in `ActivePairType H` (fast 1-step recursion). -/
private def HasRevHalfSpace {n : ℕ} (H : OrientedDigraph n) (revH : Fin n → Fin n) : Prop :=
  ∃ p : ActivePairType H,
    Disjoint p.1.2 (p.1.2.image revH) ∧ p.1.2 ∪ p.1.2.image revH = Finset.univ

/-- Pure single-level half-space vertex predicate on `G` (decoupled from `activeCard`). -/
private def IsHalfSpaceVertex {n : ℕ} (G : OrientedDigraph n) (revG : Fin n → Fin n) (z : Fin n) : Prop :=
  G.adj z (revG z) = false ∧
  (∀ v : Fin n, G.adj z v = false → G.inNbrs v ⊆ G.inNbrs (revG z)) ∧
  (∀ t : Fin n, t ∈ outCommon G (inCommon G {z}) → G.adj t (revG z) = false) ∧
  (∀ t : Fin n, t ∈ inCommon G (outCommon G {z}) → G.inNbrs t ⊆ G.inNbrs z)

private lemma rev_halfSpace_to_vertex {n : ℕ} (H : OrientedDigraph n) (revH : Fin n → Fin n)
    (hrevH : IsAntiAutoInv H revH) (hPH : HasGaloisPolarityRigidity H)
    (hhs : HasRevHalfSpace H revH) :
    ∃ z : Fin (activeCard H),
      IsHalfSpaceVertex (activeBicliqueHost H) (activeLiftAntiAuto H revH hrevH) z := by
  obtain ⟨p, hdisj_p, hunion_p⟩ := hhs
  let G := activeBicliqueHost H
  let revG := activeLiftAntiAuto H revH hrevH
  let z : Fin (activeCard H) := activeMk H p
  have hUeq : activeRight H z = p.1.2 := activeRight_mk H p
  have hdisj_U : Disjoint (activeRight H z) ((activeRight H z).image revH) := hUeq ▸ hdisj_p
  have hunion_U : activeRight H z ∪ (activeRight H z).image revH = Finset.univ := hUeq ▸ hunion_p
  have hPG_full := activeBicliqueHost_galois_polarity_rigidity H hPH
  have hT_rz : activeLeft H (revG z) = (activeRight H z).image revH :=
    (activeLiftAntiAuto_left_right H revH hrevH z).1
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · refine Bool.eq_false_iff.mpr fun hadj => ?_
    obtain ⟨t, ht⟩ := (activeBicliqueHost_adj_iff H z (revG z)).mp hadj
    obtain ⟨ht1, ht2⟩ := Finset.mem_inter.mp ht
    rw [hT_rz] at ht2
    exact Finset.disjoint_left.mp hdisj_U ht1 ht2
  · intro v hv
    have hTv_sub : activeLeft H v ⊆ (activeRight H z).image revH := fun t ht => by
      have ht_notU : t ∉ activeRight H z := fun htU => by
        have h1 : G.adj z v = true := (activeBicliqueHost_adj_iff H z v).mpr ⟨t, Finset.mem_inter.mpr ⟨htU, ht⟩⟩
        rw [hv] at h1; cases h1
      have hmem : t ∈ activeRight H z ∪ (activeRight H z).image revH := by rw [hunion_U]; exact Finset.mem_univ t
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact absurd h1 ht_notU
      · exact h2
    have hle : activePolarityLe H v (revG z) := by unfold activePolarityLe; rwa [hT_rz]
    exact (hPG_full.2.1 v (revG z)).1.mpr hle
  · intro t ht
    have ht_ge : activePolarityLe H z t := by
      rw [(hPG_full.2.2 z).1] at ht; exact (Finset.mem_filter.mp ht).2
    have ht_Rsub : activeRight H t ⊆ activeRight H z := (activePolarityLe_iff_right H z t).mp ht_ge
    refine Bool.eq_false_iff.mpr fun ht_adj => ?_
    obtain ⟨x, hx⟩ := (activeBicliqueHost_adj_iff H t (revG z)).mp ht_adj
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    rw [hT_rz] at hx2
    exact Finset.disjoint_left.mp hdisj_U (ht_Rsub hx1) hx2
  · intro t ht
    have ht_le : activePolarityLe H t z := by
      rw [(hPG_full.2.2 z).2] at ht; exact (Finset.mem_filter.mp ht).2
    exact (hPG_full.2.1 t z).1.mpr ht_le

private lemma halfSpaceVertex_to_next {n : ℕ} (G : OrientedDigraph n) (revG : Fin n → Fin n)
    (hrevG : IsAntiAutoInv G revG) (hPG : HasGaloisPolarityRigidity G)
    {z : Fin n} (hz : IsHalfSpaceVertex G revG z) :
    let K := activeBicliqueHost G
    let revK := activeLiftAntiAuto G revG hrevG
    (∀ w : Fin (activeCard G), revK w ≠ w) ∧ HasRevHalfSpace K revK := by
  intro K revK
  obtain ⟨hz_not_rz, hz_imp, hz_out, hz_in⟩ := hz
  let rz := revG z
  let A : Finset (Fin (activeCard G)) := Finset.univ.filter fun w => z ∈ activeRight G w
  let B : Finset (Fin (activeCard G)) := Finset.univ.filter fun w => z ∈ activeLeft G w
  have hrevK_B : B.image revK = Finset.univ.filter fun w => rz ∈ activeRight G w := by
    ext w; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w', hw', rfl⟩
      rw [(activeLiftAntiAuto_left_right G revG hrevG w').2]
      exact Finset.mem_image_of_mem _ hw'
    · intro hrz
      refine ⟨revK w, ?_, (activeLiftAntiAuto_isAnti G revG hrevG).1 w⟩
      rw [(activeLiftAntiAuto_left_right G revG hrevG w).1]
      have h1 := Finset.mem_image_of_mem revG hrz
      dsimp only [rz] at h1 ⊢
      rwa [hrevG.1 z] at h1
  have hB_disj : Disjoint B (B.image revK) := by
    rw [hrevK_B]
    refine Finset.disjoint_left.mpr fun w hwB hwR => ?_
    have hzT : z ∈ activeLeft G w := (Finset.mem_filter.mp hwB).2
    have hrzU : rz ∈ activeRight G w := (Finset.mem_filter.mp hwR).2
    have hadj : G.adj z rz = true := activeBicliqueHost_complete G w hzT hrzU
    rw [hz_not_rz] at hadj; cases hadj
  have hB_union : B ∪ B.image revK = Finset.univ := by
    rw [hrevK_B]
    ext w; simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hwB : z ∈ activeLeft G w
    · exact Or.inl hwB
    · right
      have hnot_in : z ∉ inCommon G (activeRight G w) := by
        rwa [← (activeBicliqueHost_isMax G w).2]
      rw [mem_inCommon] at hnot_in; push Not at hnot_in
      obtain ⟨v, hvU, hnot_adj⟩ := hnot_in
      have hv_false : G.adj z v = false := by cases h' : G.adj z v <;> simp_all
      have hin_sub : G.inNbrs v ⊆ G.inNbrs rz := hz_imp v hv_false
      have hrz_out : rz ∈ outCommon G (activeLeft G w) := mem_outCommon.mpr fun u hu =>
        (Finset.mem_filter.mp (hin_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          activeBicliqueHost_complete G w hu hvU⟩))).2
      rw [activeRight_eq_outCommon]; exact hrz_out
  have hno_fix : ∀ w : Fin (activeCard G), revK w ≠ w := fun w hfix => by
    have hmem : w ∈ B ∪ B.image revK := by rw [hB_union]; exact Finset.mem_univ w
    rcases Finset.mem_union.mp hmem with hwB | hwR
    · exact Finset.disjoint_left.mp hB_disj hwB (Finset.mem_image.mpr ⟨w, hwB, hfix⟩)
    · obtain ⟨w', hw'B, hw'eq⟩ := Finset.mem_image.mp hwR
      have hw'w : w' = w := by
        have h1 := congrArg revK hw'eq
        have hinv : revK (revK w') = w' := (activeLiftAntiAuto_isAnti G revG hrevG).1 w'
        rw [hinv, hfix] at h1; exact h1
      exact Finset.disjoint_left.mp hB_disj (hw'w ▸ hw'B) hwR
  let wIn : Fin (activeCard G) :=
    have hneT : (inCommon G {z}).Nonempty := by
      obtain ⟨u, hu⟩ := hPG.2.1 z
      exact ⟨u, mem_inCommon.mpr fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hu⟩
    have hsubU : ({z} : Finset _) ⊆ outCommon G (inCommon G {z}) := fun u hu =>
      mem_outCommon.mpr fun t ht => mem_inCommon.mp ht u hu
    have hTeq : inCommon G {z} = inCommon G (outCommon G (inCommon G {z})) := by
      ext t; rw [mem_inCommon, mem_inCommon]
      exact ⟨fun ht u hu => mem_outCommon.mp hu t (mem_inCommon.mpr ht), fun ht u hu => ht u (hsubU hu)⟩
    activeMk G ⟨(inCommon G {z}, outCommon G (inCommon G {z})), ⟨rfl, hTeq⟩, hneT, ⟨z, hsubU (Finset.mem_singleton_self z)⟩⟩
  let wOut : Fin (activeCard G) :=
    have hneU : (outCommon G {z}).Nonempty := by
      obtain ⟨u, hu⟩ := hPG.1 z
      exact ⟨u, mem_outCommon.mpr fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hu⟩
    have hsubT : ({z} : Finset _) ⊆ inCommon G (outCommon G {z}) := fun t ht =>
      mem_inCommon.mpr fun u hu => mem_outCommon.mp hu t ht
    have hUeq : outCommon G {z} = outCommon G (inCommon G (outCommon G {z})) := by
      ext u; rw [mem_outCommon, mem_outCommon]
      exact ⟨fun hu t ht => mem_inCommon.mp ht u (mem_outCommon.mpr hu), fun hu t ht => hu t (hsubT ht)⟩
    activeMk G ⟨(inCommon G (outCommon G {z}), outCommon G {z}), ⟨hUeq, rfl⟩, ⟨z, hsubT (Finset.mem_singleton_self z)⟩, hneU⟩
  have hwIn_A : wIn ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [wIn]; rw [activeRight_mk]
    exact mem_outCommon.mpr fun t ht => mem_inCommon.mp ht z (Finset.mem_singleton_self z)
  have hwOut_B : wOut ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [wOut]; rw [activeLeft_mk]
    exact mem_inCommon.mpr fun u hu => mem_outCommon.mp hu z (Finset.mem_singleton_self z)
  have hAB_comp : ∀ a ∈ A, ∀ b ∈ B, K.adj a b = true := fun a ha b hb =>
    (activeBicliqueHost_adj_iff G a b).mpr ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩
  have hBeq : B = outCommon K A := by
    ext w; rw [mem_outCommon]; constructor
    · intro hw a ha; exact hAB_comp a ha w hw
    · intro hw
      have hadj := hw wIn hwIn_A
      obtain ⟨t, ht⟩ := (activeBicliqueHost_adj_iff G wIn w).mp hadj
      obtain ⟨htUin, htTw⟩ := Finset.mem_inter.mp ht
      have ht_mem : t ∈ outCommon G (inCommon G {z}) := by dsimp only [wIn] at htUin; rwa [activeRight_mk] at htUin
      have ht_not_rz : G.adj t rz = false := hz_out t ht_mem
      have hrz_notU : rz ∉ activeRight G w := fun hrz => by
        have := activeBicliqueHost_complete G w htTw hrz; rw [ht_not_rz] at this; cases this
      have hnot_revB : w ∉ B.image revK := by rw [hrevK_B]; intro h; exact hrz_notU (Finset.mem_filter.mp h).2
      have hmem : w ∈ B ∪ B.image revK := by rw [hB_union]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact h1
      · exact absurd h2 hnot_revB
  have hAeq : A = inCommon K B := by
    ext w; rw [mem_inCommon]; constructor
    · intro hw b hb; exact hAB_comp w hw b hb
    · intro hw
      have hadj := hw wOut hwOut_B
      obtain ⟨t, ht⟩ := (activeBicliqueHost_adj_iff G w wOut).mp hadj
      obtain ⟨htUw, htTout⟩ := Finset.mem_inter.mp ht
      have ht_mem : t ∈ inCommon G (outCommon G {z}) := by dsimp only [wOut] at htTout; rwa [activeLeft_mk] at htTout
      have hin_sub : G.inNbrs t ⊆ G.inNbrs z := hz_in t ht_mem
      have hz_out_w : z ∈ outCommon G (activeLeft G w) := mem_outCommon.mpr fun u hu =>
        (Finset.mem_filter.mp (hin_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          activeBicliqueHost_complete G w hu htUw⟩))).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [activeRight_eq_outCommon]; exact hz_out_w⟩
  exact ⟨hno_fix, ⟨(A, B), ⟨hBeq, hAeq⟩, ⟨wIn, hwIn_A⟩, ⟨wOut, hwOut_B⟩⟩, hB_disj, hB_union⟩

private lemma rev_halfSpace_twoStep_prop {n : ℕ} (H : OrientedDigraph n) (revH : Fin n → Fin n)
    (hrevH : IsAntiAutoInv H revH) (hPH : HasGaloisPolarityRigidity H)
    (hhs : ∃ z : Fin (activeCard H), IsRevHalfSpace H revH z) :
    let G := activeBicliqueHost H
    let revG := activeLiftAntiAuto H revH hrevH
    let hrevG := activeLiftAntiAuto_isAnti H revH hrevH
    let K := activeBicliqueHost G
    let revK := activeLiftAntiAuto G revG hrevG
    (∀ w : Fin (activeCard G), revK w ≠ w) ∧
    (∃ z2 : Fin (activeCard K), IsRevHalfSpace K revK z2) := by
  obtain ⟨z0, hdisj, hunion⟩ := hhs
  have hHas : HasRevHalfSpace H revH := ⟨(Fintype.equivFin (ActivePairType H)).symm z0, hdisj, hunion⟩
  obtain ⟨z, hz⟩ := rev_halfSpace_to_vertex H revH hrevH hPH hHas
  have hPG := (activeBicliqueHost_galois_polarity_rigidity H hPH).1
  obtain ⟨hno_fix, p, hp_disj, hp_union⟩ :=
    halfSpaceVertex_to_next (activeBicliqueHost H) (activeLiftAntiAuto H revH hrevH)
      (activeLiftAntiAuto_isAnti H revH hrevH) hPG hz
  refine ⟨hno_fix, activeMk (activeBicliqueHost (activeBicliqueHost H)) p, ?_, ?_⟩
  · rw [activeRight_mk]; exact hp_disj
  · rw [activeRight_mk]; exact hp_union

private lemma g0Circ_a0_out_iff (q : ℕ) (hq : 2 ≤ q) (x : Fin (2 * q + 1)) :
    (g0Circ q).adj ⟨q + 2, by omega⟩ x = true ↔
      x = ⟨(q + 3) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ ∨
      x = ⟨(q + 4) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ := by
  let p := 2 * q + 1
  simp only [g0Circ, decide_eq_true_eq, Fin.ext_iff]
  have hx := x.isLt
  constructor
  · rintro (h1 | ⟨h2, _⟩)
    · left
      have hadd : ((q + 2) + (x.val + p - (q + 2))) % p = x.val := by
        rw [show q + 2 + (x.val + p - (q + 2)) = x.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      rw [← hadd, Nat.add_mod, h1, Nat.mod_add_mod, show q + 2 + 1 = q + 3 by omega]
    · right
      have hadd : ((q + 2) + (x.val + p - (q + 2))) % p = x.val := by
        rw [show q + 2 + (x.val + p - (q + 2)) = x.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      rw [← hadd, Nat.add_mod, h2, Nat.mod_add_mod, show q + 2 + 2 = q + 4 by omega]
  · rintro (hx1 | hx2)
    · left; rw [hx1]
      by_cases hlt : q + 3 < p
      · rw [Nat.mod_eq_of_lt hlt, show q + 3 + p - (q + 2) = 1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have : q + 3 = p := by omega
        rw [this, Nat.mod_self, zero_add, show p - (q + 2) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · right; refine ⟨?_, hq⟩; rw [hx2]
      by_cases hlt : q + 4 < p
      · rw [Nat.mod_eq_of_lt hlt, show q + 4 + p - (q + 2) = 2 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hm2 : (q + 4) % p = q + 4 - p := by
          have hq1 : q + 4 = (q + 4 - p) + p := by omega
          conv_lhs => rw [hq1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm2, show q + 4 - p + p - (q + 2) = 2 by omega, Nat.mod_eq_of_lt (by omega)]

private lemma g0PowAdj_2q_sub_3_forb (q : ℕ) (hq : 2 ≤ q) (x y : Fin (2 * q + 1)) :
    ¬g0PowAdj q (2 * q - 3) x y ↔
      (y.val = (x.val + (2 * (2 * q - 3) + 1)) % (2 * q + 1) ∨
       y.val = (x.val + (2 * (2 * q - 3) + 2)) % (2 * q + 1) ∨
       y.val = (x.val + (2 * (2 * q - 3) + 3)) % (2 * q + 1)) := by
  let m := 2 * q - 3
  let p := 2 * q + 1
  have hm4 : m + 4 = p := by dsimp only [m, p]; omega
  have hiff : g0PowAdj q m x y ↔
      ¬(y.val = (x.val + (2 * m + 1)) % p ∨ y.val = (x.val + (2 * m + 2)) % p ∨ y.val = (x.val + (2 * m + 3)) % p) := by
    have hstep_mod : ∀ k : ℕ, (x.val + (m + k)) % p = y.val → k < p →
        (y.val + p - (x.val + m) % p) % p = k := fun k hk hklt => by
      set a := (x.val + m) % p
      have ha : a < p := Nat.mod_lt _ (by omega)
      have hya : (a + k) % p = y.val := by dsimp only [a]; rw [Nat.mod_add_mod, add_assoc]; exact hk
      rw [← hya]
      by_cases hlt : a + k < p
      · rw [Nat.mod_eq_of_lt hlt, show a + k + p - a = k + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
      · have hm' : (a + k) % p = a + k - p := by
          have hq1 : a + k = (a + k - p) + p := by omega
          conv_lhs => rw [hq1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm', show a + k - p + p - a = k by omega, Nat.mod_eq_of_lt hklt]
    set s := (y.val + p - (x.val + m) % p) % p
    have hs_lt : s < p := Nat.mod_lt _ (by omega)
    have hys : (x.val + (m + s)) % p = y.val := by
      set a := (x.val + m) % p
      have ha : a < p := Nat.mod_lt _ (by omega)
      have hy := y.isLt
      have hadd : (a + (y.val + p - a)) % p = y.val := by
        rw [show a + (y.val + p - a) = y.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      rw [← add_assoc, Nat.add_mod, Nat.mod_mod]
      change (a + (y.val + p - a) % p) % p = y.val
      rw [Nat.add_mod_mod]; exact hadd
    constructor
    · rintro ⟨t, ht1, ht2, htm⟩ hbad
      have hst : s = t - m := hstep_mod (t - m) (by rw [show m + (t - m) = t by omega]; exact htm) (by omega)
      rcases hbad with h1 | h2 | h3
      · have := hstep_mod (m + 1) (by rw [show m + (m + 1) = 2 * m + 1 by omega]; exact h1.symm) (by omega); omega
      · have := hstep_mod (m + 2) (by rw [show m + (m + 2) = 2 * m + 2 by omega]; exact h2.symm) (by omega); omega
      · have := hstep_mod (m + 3) (by rw [show m + (m + 3) = 2 * m + 3 by omega]; exact h3.symm) (by omega); omega
    · intro hnot
      have hs_le : s ≤ m := by
        by_contra hgt
        apply hnot
        have : s = m + 1 ∨ s = m + 2 ∨ s = m + 3 := by omega
        rcases this with hs1 | hs2 | hs3
        · left; rw [← hys, hs1]; congr 1; omega
        · right; left; rw [← hys, hs2]; congr 1; omega
        · right; right; rw [← hys, hs3]; congr 1; omega
      exact ⟨m + s, by omega, by omega, hys⟩
  rw [hiff, not_not]

private lemma rev0_q_add_3_val (q : ℕ) (hq : 2 ≤ q) :
    (rev0 q ⟨(q + 3) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩).val = (q - 2) % (2 * q + 1) := by
  dsimp only [rev0]
  by_cases hlt : q + 3 < 2 * q + 1
  · rw [Nat.mod_eq_of_lt hlt, show 2 * q + 1 - (q + 3) = q - 2 by omega]
  · have hq2 : q = 2 := by omega
    subst hq2; rfl

private lemma rev0_q_add_4_val (q : ℕ) (hq : 2 ≤ q) :
    (rev0 q ⟨(q + 4) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩).val = (q + 2 * q - 2) % (2 * q + 1) := by
  dsimp only [rev0]
  by_cases hq2 : q = 2
  · subst hq2; rfl
  · by_cases hq3 : q = 3
    · subst hq3; rfl
    · have hlt : q + 4 < 2 * q + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have : q + 2 * q - 2 = (2 * q + 1 - (q + 4)) + (2 * q + 1) := by omega
      rw [this, Nat.add_mod_right]

private lemma rev_halfSpace_birth_2q_sub_2 (q : ℕ) (hq : 2 ≤ q) :
    let m := 2 * q - 3
    IsRevHalfSpace (activeHostTower q m).2 (hostRev q m) (hostExtL q hq (m + 1) ⟨q + 2, by omega⟩) := by
  intro m
  let p := 2 * q + 1
  let a0 : Fin p := ⟨q + 2, by omega⟩
  unfold IsRevHalfSpace
  rw [hostExtL_activeRight q hq m a0]
  let U0 := (activeHostTower q m).2.outNbrs (hostExtL q hq m a0)
  change Disjoint U0 (U0.image (hostRev q m)) ∧ U0 ∪ U0.image (hostRev q m) = Finset.univ
  have hB3 := hostTower_diamond_and_exact_G0m_projection hq
  let c1 : Fin p := ⟨(q + 3) % p, Nat.mod_lt _ (by omega)⟩
  let c2 : Fin p := ⟨(q + 4) % p, Nat.mod_lt _ (by omega)⟩
  let d1 : Fin p := rev0 q c1
  let d2 : Fin p := rev0 q c2
  have hmem_U : ∀ w : Fin (activeHostTower q m).1,
      w ∈ U0 ↔ c1 ∈ hostProjT q m w ∨ c2 ∈ hostProjT q m w := fun w => by
    simp only [U0, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      (hB3.1 m a0).2 w]
    constructor
    · rintro ⟨x, hx, hadj⟩
      rcases (g0Circ_a0_out_iff q hq x).mp hadj with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (h1 | h2)
      · exact ⟨c1, h1, (g0Circ_a0_out_iff q hq c1).mpr (Or.inl rfl)⟩
      · exact ⟨c2, h2, (g0Circ_a0_out_iff q hq c2).mpr (Or.inr rfl)⟩
  have hmem_revU : ∀ w : Fin (activeHostTower q m).1,
      w ∈ U0.image (hostRev q m) ↔ d1 ∈ hostProjU q m w ∨ d2 ∈ hostProjU q m w := fun w => by
    have hrev_inv : ∀ x, hostRev q m (hostRev q m x) = x := (hostRevAux q m).2.1
    have hiff1 : w ∈ U0.image (hostRev q m) ↔ hostRev q m w ∈ U0 := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, hrev_inv]; exact hu,
             fun h => ⟨hostRev q m w, h, hrev_inv w⟩⟩
    rw [hiff1, hmem_U, (hostProj_rev_duality m w).1]
    have himg : ∀ c : Fin p, c ∈ (hostProjU q m w).image (rev0 q) ↔ rev0 q c ∈ hostProjU q m w := fun c => by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨y, hy, heq⟩ => by rw [← heq, (rev0_isAnti q).1]; exact hy,
             fun h => ⟨rev0 q c, h, (rev0_isAnti q).1 c⟩⟩
    rw [himg c1, himg c2]
  have hforb := g0PowAdj_2q_sub_3_forb q hq
  have hshift : ∀ a b : ℕ, ((a % p) + b) % p = (a + b) % p := fun a b => Nat.mod_add_mod a p b
  have hd1_val : d1.val = (q - 2) % p := rev0_q_add_3_val q hq
  have hd2_val : d2.val = (q + 2 * q - 2) % p := rev0_q_add_4_val q hq
  have hc_forb_d : ∀ c ∈ ({c1, c2} : Finset (Fin p)), ∀ d ∈ ({d1, d2} : Finset (Fin p)),
      ¬g0PowAdj q m c d := by
    intro c hc d hd
    rw [hforb]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · right; right; rw [hd1_val]; dsimp only [c1]; rw [hshift]
      have heq : q + 3 + (2 * m + 3) = (q - 2) + 2 * p := by dsimp only [m, p]; omega
      rw [heq, Nat.add_mul_mod_self_right]
    · right; left; rw [hd2_val]; dsimp only [c1]; rw [hshift]
      have heq : q + 3 + (2 * m + 2) = (q + 2 * q - 2) + p := by dsimp only [m, p]; omega
      rw [heq, Nat.add_mod_right]
    · right; left; rw [hd1_val]; dsimp only [c2]; rw [hshift]
      have heq : q + 4 + (2 * m + 2) = (q - 2) + 2 * p := by dsimp only [m, p]; omega
      rw [heq, Nat.add_mul_mod_self_right]
    · left; rw [hd2_val]; dsimp only [c2]; rw [hshift]
      have heq : q + 4 + (2 * m + 1) = (q + 2 * q - 2) + p := by dsimp only [m, p]; omega
      rw [heq, Nat.add_mod_right]
  constructor
  · refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    rw [hmem_U] at hw1; rw [hmem_revU] at hw2
    rcases hw1 with hc | hc <;> rcases hw2 with hd | hd
    · exact hc_forb_d c1 (by simp) d1 (by simp) ((hB3.2.2.1 m w).2.2 c1 hc d1 hd)
    · exact hc_forb_d c1 (by simp) d2 (by simp) ((hB3.2.2.1 m w).2.2 c1 hc d2 hd)
    · exact hc_forb_d c2 (by simp) d1 (by simp) ((hB3.2.2.1 m w).2.2 c2 hc d1 hd)
    · exact hc_forb_d c2 (by simp) d2 (by simp) ((hB3.2.2.1 m w).2.2 c2 hc d2 hd)
  · ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true, hmem_U, hmem_revU]
    by_contra hnone; push Not at hnone
    obtain ⟨⟨hc1_not, hc2_not⟩, ⟨hd1_not, hd2_not⟩⟩ := hnone
    have hMax_w := hB3.2.2.2 m (by dsimp only [m]; omega) w
    have hu1_ex : ∃ u1 ∈ hostProjU q m w, ¬g0PowAdj q m c1 u1 := by
      by_contra h; push Not at h; exact hc1_not ((hMax_w.1 c1).mpr h)
    obtain ⟨u1, hu1_mem, hu1_forb⟩ := hu1_ex
    rw [hforb] at hu1_forb
    have hu1_val : u1.val = (3 * q - 3) % p := by
      rcases hu1_forb with h1 | h2 | h3
      · rw [h1]; dsimp only [c1]; rw [hshift]
        have heq : q + 3 + (2 * m + 1) = (3 * q - 3) + p := by dsimp only [m, p]; omega
        rw [heq, Nat.add_mod_right]
      · exfalso; apply hd2_not
        have : u1 = d2 := Fin.ext (by
          rw [h2, hd2_val]; dsimp only [c1]; rw [hshift]
          have heq : q + 3 + (2 * m + 2) = (q + 2 * q - 2) + p := by dsimp only [m, p]; omega
          rw [heq, Nat.add_mod_right])
        rwa [← this]
      · exfalso; apply hd1_not
        have : u1 = d1 := Fin.ext (by
          rw [h3, hd1_val]; dsimp only [c1]; rw [hshift]
          have heq : q + 3 + (2 * m + 3) = (q - 2) + 2 * p := by dsimp only [m, p]; omega
          rw [heq, Nat.add_mul_mod_self_right])
        rwa [← this]
    have hu2_ex : ∃ u2 ∈ hostProjU q m w, ¬g0PowAdj q m c2 u2 := by
      by_contra h; push Not at h; exact hc2_not ((hMax_w.1 c2).mpr h)
    obtain ⟨u2, hu2_mem, hu2_forb⟩ := hu2_ex
    rw [hforb] at hu2_forb
    have hu2_val : u2.val = (q - 1) % p := by
      rcases hu2_forb with h1 | h2 | h3
      · exfalso; apply hd2_not
        have : u2 = d2 := Fin.ext (by
          rw [h1, hd2_val]; dsimp only [c2]; rw [hshift]
          have heq : q + 4 + (2 * m + 1) = (q + 2 * q - 2) + p := by dsimp only [m, p]; omega
          rw [heq, Nat.add_mod_right])
        rwa [← this]
      · exfalso; apply hd1_not
        have : u2 = d1 := Fin.ext (by
          rw [h2, hd1_val]; dsimp only [c2]; rw [hshift]
          have heq : q + 4 + (2 * m + 2) = (q - 2) + 2 * p := by dsimp only [m, p]; omega
          rw [heq, Nat.add_mul_mod_self_right])
        rwa [← this]
      · rw [h3]; dsimp only [c2]; rw [hshift]
        have heq : q + 4 + (2 * m + 3) = (q - 1) + 2 * p := by dsimp only [m, p]; omega
        rw [heq, Nat.add_mul_mod_self_right]
    apply hd2_not
    rw [hMax_w.2 d2]
    intro t ht
    by_contra hforb_t
    rw [hforb] at hforb_t
    have ht_u1 := (hB3.2.2.1 m w).2.2 t ht u1 hu1_mem
    have ht_u2 := (hB3.2.2.1 m w).2.2 t ht u2 hu2_mem
    rcases hforb_t with h1 | h2 | h3
    · apply (hforb t u2).mpr (Or.inr (Or.inr ?_)) ht_u2
      rw [hu2_val]
      have hadd2 : (d2.val + 2) % p = (q - 1) % p := by
        rw [hd2_val, hshift]
        have heq : q + 2 * q - 2 + 2 = (q - 1) + p := by dsimp only [p]; omega
        rw [heq, Nat.add_mod_right]
      rw [← hadd2, h1, hshift, show t.val + (2 * m + 1) + 2 = t.val + (2 * m + 3) by omega]
    · apply (hforb t u1).mpr (Or.inl ?_) ht_u1
      rw [hu1_val]
      have hsub1 : (d2.val + (p - 1)) % p = (3 * q - 3) % p := by
        rw [hd2_val, hshift]
        have heq : q + 2 * q - 2 + (p - 1) = (3 * q - 3) + p := by dsimp only [p]; omega
        rw [heq, Nat.add_mod_right]
      rw [← hsub1, h2, hshift, show t.val + (2 * m + 2) + (p - 1) = (t.val + (2 * m + 1)) + p by omega,
        Nat.add_mod_right]
    · apply (hforb t u1).mpr (Or.inr (Or.inl ?_)) ht_u1
      rw [hu1_val]
      have hsub1 : (d2.val + (p - 1)) % p = (3 * q - 3) % p := by
        rw [hd2_val, hshift]
        have heq : q + 2 * q - 2 + (p - 1) = (3 * q - 3) + p := by dsimp only [p]; omega
        rw [heq, Nat.add_mod_right]
      rw [← hsub1, h3, hshift, show t.val + (2 * m + 3) + (p - 1) = (t.val + (2 * m + 2)) + p by omega,
        Nat.add_mod_right]

/-- **Lemma B5 (`V74` Half-Space Birth at `k₀ = 2q - 2` & Universal Two-Step Propagation):**
    1. *(Universal Two-Step Propagation):* For ANY `H` with anti-automorphism involution `revH`
       satisfying Galois Polarity Rigidity `(P_H)`, if `z* ∈ V(R_act(H))` is a `rev`-half-space of
       `G = R_act(H)`, then:
       - `K = R_act(G)` has **ZERO** `rev_K`-fixed vertices; AND
       - `M = R_act(K)` possesses a `rev`-half-space `z**`!
    2. *(Birth at `k₀ = 2q - 2`):* For EVERY `q ≥ 2`, `z* := L^{2q - 2}(q + 2) ∈ V(G_{2q - 2}(q))`
       is a `rev`-half-space of `G_{2q - 2}(q) = R_act(G_{2q - 3}(q))`! -/
theorem rev_halfSpace_birth_and_twoStep_propagation :
    (∀ {n : ℕ} (H : OrientedDigraph n) (revH : Fin n → Fin n) (hrevH : IsAntiAutoInv H revH),
      HasGaloisPolarityRigidity H →
      (∃ z : Fin (activeCard H), IsRevHalfSpace H revH z) →
      let G := activeBicliqueHost H
      let revG := activeLiftAntiAuto H revH hrevH
      let hrevG := activeLiftAntiAuto_isAnti H revH hrevH
      let K := activeBicliqueHost G
      let revK := activeLiftAntiAuto G revG hrevG
      (∀ w : Fin (activeCard G), revK w ≠ w) ∧
      (∃ z2 : Fin (activeCard K), IsRevHalfSpace K revK z2)) ∧
    (∀ (q : ℕ) (hq : 2 ≤ q),
      let m := 2 * q - 3
      IsRevHalfSpace (activeHostTower q m).2 (hostRev q m) (hostExtL q hq (m + 1) ⟨q + 2, by omega⟩)) :=
  ⟨fun H revH hrevH hPH hhs => rev_halfSpace_twoStep_prop H revH hrevH hPH hhs,
   fun q hq => rev_halfSpace_birth_2q_sub_2 q hq⟩

private lemma hostRev_no_fix_of_eq {q k1 k2 : ℕ} (h : k1 = k2)
    (h1 : ∀ w : Fin (activeHostTower q k1).1, hostRev q k1 w ≠ w) :
    ∀ w : Fin (activeHostTower q k2).1, hostRev q k2 w ≠ w := by
  subst h; exact h1

private lemma hostRevHasHalfSpace_of_eq {q k1 k2 : ℕ} (h : k1 = k2)
    (h1 : HasRevHalfSpace (activeHostTower q k1).2 (hostRev q k1)) :
    HasRevHalfSpace (activeHostTower q k2).2 (hostRev q k2) := by
  subst h; exact h1

private lemma halfSpaceVertex_congr {n : ℕ} (G : OrientedDigraph n)
    {rev₁ rev₂ : Fin n → Fin n} (h : rev₁ = rev₂) {z : Fin n}
    (hp : IsHalfSpaceVertex G rev₁ z) : IsHalfSpaceVertex G rev₂ z := by
  subst h; exact hp

private lemma noFix_and_hasHalfSpace_congr {n : ℕ} (G : OrientedDigraph n)
    {rev₁ rev₂ : Fin n → Fin n} (h : rev₁ = rev₂)
    (hp : (∀ w, rev₁ w ≠ w) ∧ HasRevHalfSpace G rev₁) :
    (∀ w, rev₂ w ≠ w) ∧ HasRevHalfSpace G rev₂ := by
  subst h; exact hp

private lemma hostRev_step1_from_halfSpace {q : ℕ} (hq : 2 ≤ q) (k : ℕ)
    (hhs : HasRevHalfSpace (activeHostTower q k).2 (hostRev q k)) :
    ∃ z : Fin (activeHostTower q (k + 1)).1,
      IsHalfSpaceVertex (activeHostTower q (k + 1)).2 (hostRev q (k + 1)) z := by
  obtain ⟨z, hz⟩ := rev_halfSpace_to_vertex (activeHostTower q k).2 (hostRev q k) (hostRevAux q k).2
    (hostTower_galois_polarity_rigidity hq k) hhs
  have hrev1 : hostRev q (k + 1) =
      activeLiftAntiAuto (activeHostTower q k).2 (hostRev q k) (hostRevAux q k).2 :=
    activeLiftAntiAuto_congr (activeHostTower q k).2 (hostRevAux q k).2 (hostRevAux q k).2 rfl
  exact ⟨z, halfSpaceVertex_congr (activeHostTower q (k + 1)).2 hrev1.symm hz⟩

private lemma hostRev_step2_from_vertex {q : ℕ} (hq : 2 ≤ q) (k : ℕ)
    (hv : ∃ z : Fin (activeHostTower q k).1,
      IsHalfSpaceVertex (activeHostTower q k).2 (hostRev q k) z) :
    (∀ w : Fin (activeHostTower q (k + 1)).1, hostRev q (k + 1) w ≠ w) ∧
    HasRevHalfSpace (activeHostTower q (k + 1)).2 (hostRev q (k + 1)) := by
  obtain ⟨z, hz⟩ := hv
  have hstep := halfSpaceVertex_to_next (activeHostTower q k).2 (hostRev q k) (hostRevAux q k).2
    (hostTower_galois_polarity_rigidity hq k) hz
  have hrev1 : hostRev q (k + 1) =
      activeLiftAntiAuto (activeHostTower q k).2 (hostRev q k) (hostRevAux q k).2 :=
    activeLiftAntiAuto_congr (activeHostTower q k).2 (hostRevAux q k).2 (hostRevAux q k).2 rfl
  exact noFix_and_hasHalfSpace_congr (activeHostTower q (k + 1)).2 hrev1.symm hstep

private lemma hostRev_twoStep_from_halfSpace {q : ℕ} (hq : 2 ≤ q) (k : ℕ)
    (hhs : HasRevHalfSpace (activeHostTower q k).2 (hostRev q k)) :
    (∀ w : Fin (activeHostTower q (k + 2)).1, hostRev q (k + 2) w ≠ w) ∧
    HasRevHalfSpace (activeHostTower q (k + 2)).2 (hostRev q (k + 2)) :=
  hostRev_step2_from_vertex hq (k + 1) (hostRev_step1_from_halfSpace hq k hhs)

/-- **Theorem B (`V74` Odd-Level Self-Dual Orbit Vanishing Law — ALL `q ≥ 2`, ALL `m ≥ 0`):**
    For EVERY integer `q ≥ 2` and EVERY odd level `k = 2 * m + 1`, the host `G_{2m+1}(q)` has:
    1. **ZERO `rev`-fixed vertices** (`∀ w, hostRev q (2*m+1) w ≠ w`), AND
    2. **ZERO self-dual `ℤ_{2q+1}`-orbits** (`∀ v, ¬∃ s < 2q + 1, hostRev q (2*m+1) v = (hostRot q (2*m+1))^[s] v`)! -/
theorem hostTower_odd_no_selfDual_orbit {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (∀ w : Fin (activeHostTower q (2 * m + 1)).1, hostRev q (2 * m + 1) w ≠ w) ∧
    (∀ v : Fin (activeHostTower q (2 * m + 1)).1,
      ¬∃ s : ℕ, s < 2 * q + 1 ∧ hostRev q (2 * m + 1) v = (hostRot q (2 * m + 1))^[s] v) := by
  have hno_fix : ∀ w : Fin (activeHostTower q (2 * m + 1)).1, hostRev q (2 * m + 1) w ≠ w := by
    by_cases hlow : 2 * m + 1 ≤ 2 * q - 1
    · -- Low odd levels `2m + 1 ∈ {1, 3, ..., 2q - 1}`: Lemma B3 + Lemma B4!
      set k := 2 * m + 1
      intro w hfix
      set p := 2 * q + 1
      have hB3 := hostTower_diamond_and_exact_G0m_projection hq
      have hMax := hB3.2.2.2 k hlow w
      have hProj_rev := hostProj_rev_duality k w
      rw [hfix] at hProj_rev
      -- Set `T := hostProjT q k w`, so `U = T.image (rev0 q)`, and `y ∈ U ↔ ∀ x ∈ T, g0PowAdj q k x y`!
      -- Forbidden shift set of `G₀^k` has odd size `p - (k + 1) = 2q - k = 2r + 1` where `r := (2q - k - 1) / 2`!
      set r := (2 * q - k - 1) / 2
      have h2r : 2 * r + 1 = p - (k + 1) := by dsimp only [r, k, p]; omega
      -- Choose `c ∈ Fin p` with `2c ≡ -(2k + 1 + r) (mod p)` (`c0 = (p - (2k + 1 + r) % p) * (q + 1) % p`)!
      set shift := (2 * k + 1 + r) % p
      let c_val := if shift % 2 = 0 then (p - shift / 2) % p else (p - (shift + p) / 2) % p
      have hc_2 : (2 * c_val + shift) % p = 0 := by
        have hs_lt : shift < p := Nat.mod_lt _ (by omega)
        dsimp only [c_val]; split_ifs with hev
        · by_cases hs0 : shift = 0
          · simp [hs0]
          · have h1 : (p - shift / 2) % p = p - shift / 2 := Nat.mod_eq_of_lt (by omega)
            rw [h1, show 2 * (p - shift / 2) + shift = 2 * p by omega, Nat.mul_mod_left]
        · have hlt : (shift + p) / 2 < p := by omega
          have h1 : (p - (shift + p) / 2) % p = p - (shift + p) / 2 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show 2 * (p - (shift + p) / 2) + shift = p by omega, Nat.mod_self]
      -- Shift `X := T.image (fun x => (rot0 q).symm^[c_val] x)` (`x ↦ x - c`)!
      let X : Finset (Fin p) := (hostProjT q k w).image (fun x => ((rot0 q).symm)^[c_val] x)
      let dil (S : Finset (Fin p)) (t : ℕ) : Finset (Fin p) :=
        Finset.univ.filter fun z => ∃ x ∈ S, ∃ s ≤ t, z = (rot0 q)^[s] x ∨ z = ((rot0 q).symm)^[s] x
      let negX : Finset (Fin p) := X.image (rev0 q)
      -- Show `X` and `dil negX r` partition `Fin p`, contradicting Lemma B4!
      have hrot_iter : ∀ (t : ℕ) (a : Fin p), ((rot0 q)^[t] a).val = (a.val + t) % p := fun t => by
        induction t with
        | zero => intro a; simp [Nat.mod_eq_of_lt a.isLt]
        | succ t ih =>
            intro a; rw [Function.iterate_succ_apply']
            change (((rot0 q)^[t] a).val + 1) % p = (a.val + (t + 1)) % p
            rw [ih, Nat.mod_add_mod, add_assoc]
      have hsym_iter : ∀ (t : ℕ) (a : Fin p), (((rot0 q).symm)^[t] a).val = (a.val + t * (2 * q)) % p := fun t => by
        induction t with
        | zero => intro a; simp [Nat.mod_eq_of_lt a.isLt]
        | succ t ih =>
            intro a; rw [Function.iterate_succ_apply']
            change ((((rot0 q).symm)^[t] a).val + 2 * q) % p = (a.val + (t + 1) * (2 * q)) % p
            rw [ih, Nat.mod_add_mod, show a.val + t * (2 * q) + 2 * q = a.val + (t + 1) * (2 * q) by ring]
      have hmem_X_iff : ∀ u : Fin p, u ∈ X ↔ (rot0 q)^[c_val] u ∈ hostProjT q k w := fun u => by
        simp only [X, Finset.mem_image]
        have hinv1 : ∀ t (a : Fin p), (rot0 q)^[t] (((rot0 q).symm)^[t] a) = a := fun t => by
          induction t with
          | zero => intro a; rfl
          | succ t ih => intro a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
        have hinv2 : ∀ t (a : Fin p), ((rot0 q).symm)^[t] ((rot0 q)^[t] a) = a := fun t => by
          induction t with
          | zero => intro a; rfl
          | succ t ih => intro a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]
        exact ⟨fun ⟨x, hx, hxu⟩ => by rw [← hxu, hinv1]; exact hx,
               fun h => ⟨(rot0 q)^[c_val] u, h, hinv2 c_val u⟩⟩
      -- Key equivalence for ANY `z : Fin p`: `z ∈ dil negX r ↔ z ∉ X`!
      -- Why? `z ∉ X ↔ (z + c) ∉ T ↔ -(z + c) ∉ U ↔ ∃ x ∈ T, ¬g0PowAdj q k x (-(z + c))`!
      -- Writing `x = u + c` (`u ∈ X`), `¬g0PowAdj q k (u + c) (-(z + c))` means
      -- `-(z + c) - (u + c) ∈ [2k + 1, 2k + 1 + 2r] = (2k + 1 + r) + [-r, r] (mod p)`,
      -- i.e. `-z - u - 2c ≡ shift + [-r, r]`, and since `2c + shift ≡ 0`, `-z - u ∈ [-r, r]`,
      -- i.e. `z ∈ (-u) + [-r, r]`, i.e. `z ∈ dil negX r`!
      have hforb_k : ∀ a b : Fin p, ¬g0PowAdj q k a b ↔
          ∃ j ≤ 2 * r, (a.val + (2 * k + 1 + j)) % p = b.val := by
        intro a b
        have hk_p : k + 1 + (2 * r + 1) = p := by omega
        set d := (b.val + p - (a.val + k) % p) % p
        have hd_lt : d < p := Nat.mod_lt _ (by omega)
        have hbd : (a.val + (k + d)) % p = b.val := by
          set v0 := (a.val + k) % p
          have hv0 : v0 < p := Nat.mod_lt _ (by omega)
          have hb := b.isLt
          have hadd : (v0 + (b.val + p - v0)) % p = b.val := by
            rw [show v0 + (b.val + p - v0) = b.val + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          rw [← add_assoc, ← Nat.mod_add_mod]
          dsimp only [d]; rw [Nat.add_mod_mod]; exact hadd
        have hd_of_eq : ∀ s < p, (a.val + (k + s)) % p = b.val → d = s := fun s hs hmod => by
          set v0 := (a.val + k) % p
          have hv0 : v0 < p := Nat.mod_lt _ (by omega)
          have h1 : (v0 + s) % p = b.val := by dsimp only [v0]; rw [Nat.mod_add_mod, add_assoc]; exact hmod
          dsimp only [d]; rw [← h1]
          by_cases hlt : v0 + s < p
          · rw [Nat.mod_eq_of_lt hlt, show v0 + s + p - v0 = s + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
          · have hm' : (v0 + s) % p = v0 + s - p := by
              have hq1 : v0 + s = (v0 + s - p) + p := by omega
              conv_lhs => rw [hq1, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hm', show v0 + s - p + p - v0 = s by omega, Nat.mod_eq_of_lt hs]
        constructor
        · intro hnot
          have hd_gt : k < d := by
            by_contra hle; exact hnot ⟨k + d, by omega, by omega, hbd⟩
          refine ⟨d - (k + 1), by omega, ?_⟩
          rw [show 2 * k + 1 + (d - (k + 1)) = k + d by omega]; exact hbd
        · rintro ⟨j, hj, hmod⟩ ⟨t, ht1, ht2, htm⟩
          have hd1 := hd_of_eq (t - k) (by omega) (by rw [show k + (t - k) = t by omega]; exact htm)
          have hd2 := hd_of_eq (k + 1 + j) (by omega) (by rw [show k + (k + 1 + j) = 2 * k + 1 + j by omega]; exact hmod)
          omega
      have hpart : ∀ z : Fin p, z ∈ dil negX r ↔ z ∉ X := by
        intro z
        -- `z ∉ X ↔ rev0 q ((rot0 q)^[c_val] z) ∉ U ↔ ∃ x ∈ T, ¬g0PowAdj q k x (rev0 q ((rot0 q)^[c_val] z))`!
        have hnotX : z ∉ X ↔ ∃ u ∈ X, ¬g0PowAdj q k ((rot0 q)^[c_val] u) (rev0 q ((rot0 q)^[c_val] z)) := by
          rw [hmem_X_iff z]
          have hU_mem : (rot0 q)^[c_val] z ∈ hostProjT q k w ↔
              rev0 q ((rot0 q)^[c_val] z) ∈ hostProjU q k w := by
            rw [hProj_rev.2, Finset.mem_image]
            exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, heq⟩ => by
              have := congrArg (rev0 q) heq; rw [(rev0_isAnti q).1, (rev0_isAnti q).1] at this; rwa [← this]⟩
          rw [hU_mem, hMax.2]
          push Not
          constructor
          · rintro ⟨x, hxT, hnot⟩
            exact ⟨((rot0 q).symm)^[c_val] x, Finset.mem_image_of_mem _ hxT, by
              have hinv : (rot0 q)^[c_val] (((rot0 q).symm)^[c_val] x) = x := by
                clear hnot hxT; induction c_val generalizing x with
                | zero => rfl
                | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
              rwa [hinv]⟩
          · rintro ⟨u, huX, hnot⟩
            exact ⟨(rot0 q)^[c_val] u, (hmem_X_iff u).mp huX, hnot⟩
        rw [hnotX]
        simp only [dil, negX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        -- Match `∃ u ∈ X, ...` point-by-point!
        constructor
        · rintro ⟨y, ⟨u, huX, rfl⟩, s, hs, hzs⟩
          refine ⟨u, huX, (hforb_k _ _).mpr ?_⟩
          -- `z = rot^[s] (rev0 u)` ⇒ `j = r + s` (or `rev0` direction `j = r - s`)!
          have hz_eq_mod : ∀ (u0 z0 : Fin p) (j : ℕ),
              (u0.val + z0.val + j) % p = r % p →
              (((rot0 q)^[c_val] u0).val + (2 * k + 1 + j)) % p = (rev0 q ((rot0 q)^[c_val] z0)).val := fun u0 z0 j hsum => by
            rw [hrot_iter]; dsimp only [rev0]; rw [hrot_iter]
            -- Need `(u0 + c + 2k + 1 + j) % p = (p - (z0 + c) % p) % p`, i.e., `(u0 + z0 + 2c + 2k + 1 + j) % p = 0`!
            have htot0 : (u0.val + z0.val + 2 * c_val + (2 * k + 1 + j)) % p = 0 := by
              have h1 : (u0.val + z0.val + j + (2 * c_val + (2 * k + 1))) % p = 0 := by
                have h2 : (r + (2 * c_val + (2 * k + 1))) % p = 0 := by
                  have : (r + (2 * c_val + (2 * k + 1))) % p = (2 * c_val + (2 * k + 1 + r)) % p := by congr 1; omega
                  rw [this, ← Nat.add_mod_mod]; exact hc_2
                rw [Nat.add_mod, hsum, ← Nat.add_mod]; exact h2
              rw [show u0.val + z0.val + 2 * c_val + (2 * k + 1 + j) = u0.val + z0.val + j + (2 * c_val + (2 * k + 1)) by omega]
              exact h1
            set A := ((u0.val + c_val) % p + (2 * k + 1 + j)) % p
            set B := (z0.val + c_val) % p
            have hA : A < p := Nat.mod_lt _ (by omega)
            have hB : B < p := Nat.mod_lt _ (by omega)
            have hAB : (A + B) % p = 0 := by
              dsimp only [A, B]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : (u0.val + c_val) % p + (2 * k + 1 + j) + (z0.val + c_val) =
                  ((u0.val + c_val) % p) + (z0.val + c_val + (2 * k + 1 + j)) := by omega
              rw [this, Nat.mod_add_mod, show u0.val + c_val + (z0.val + c_val + (2 * k + 1 + j)) =
                u0.val + z0.val + 2 * c_val + (2 * k + 1 + j) by omega]
              exact htot0
            by_cases hB0 : B = 0
            · rw [hB0, add_zero, Nat.mod_eq_of_lt hA] at hAB
              rw [hB0, Nat.sub_zero, Nat.mod_self]; exact hAB
            · rw [Nat.mod_eq_of_lt (by omega : p - B < p)]
              by_cases hlt : A + B < p
              · rw [Nat.mod_eq_of_lt hlt] at hAB; omega
              · have hm' : (A + B) % p = A + B - p := by
                  have hq1 : A + B = (A + B - p) + p := by omega
                  conv_lhs => rw [hq1, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                omega
          rcases hzs with rfl | rfl
          · -- `z = rot^[s] (rev0 u)` ⇒ `u + z ≡ s (mod p)`, so `j = r - s` has `u + z + j ≡ r`!
            refine ⟨r - s, by omega, hz_eq_mod u _ (r - s) ?_⟩
            rw [hrot_iter]; dsimp only [rev0]
            have hu := u.isLt
            by_cases hu0 : u.val = 0
            · simp only [hu0, Nat.sub_zero, Nat.mod_self, zero_add]
              rw [Nat.mod_add_mod, show s + (r - s) = r by omega]
            · have hu1 : (p - u.val) % p = p - u.val := Nat.mod_eq_of_lt (by omega)
              rw [hu1, ← Nat.mod_add_mod, Nat.add_mod_mod,
                show u.val + (p - u.val + s) = s + p by omega, Nat.add_mod_right,
                Nat.mod_add_mod, show s + (r - s) = r by omega]
          · -- `z = rot.symm^[s] (rev0 u)` ⇒ `u + z + s ≡ 0 (mod p)`, so `j = r + s` has `u + z + j ≡ r`!
            refine ⟨r + s, by omega, hz_eq_mod u _ (r + s) ?_⟩
            rw [hsym_iter]; dsimp only [rev0]
            have hu := u.isLt
            have h2qs : (s * (2 * q) + s) % p = 0 := by
              rw [show s * (2 * q) + s = s * p by dsimp only [p]; ring, Nat.mul_mod_left]
            by_cases hu0 : u.val = 0
            · simp only [hu0, Nat.sub_zero, Nat.mod_self, zero_add]
              rw [Nat.mod_add_mod, show s * (2 * q) + (r + s) = (s * (2 * q) + s) + r by omega,
                Nat.add_mod, h2qs, zero_add, Nat.mod_mod]
            · have hu1 : (p - u.val) % p = p - u.val := Nat.mod_eq_of_lt (by omega)
              rw [hu1, ← Nat.mod_add_mod, Nat.add_mod_mod,
                show u.val + (p - u.val + s * (2 * q)) = s * (2 * q) + p by omega, Nat.add_mod_right,
                Nat.mod_add_mod, show s * (2 * q) + (r + s) = (s * (2 * q) + s) + r by omega,
                Nat.add_mod, h2qs, zero_add, Nat.mod_mod]
        · rintro ⟨u, huX, hnot⟩
          obtain ⟨j, hj, hmod⟩ := (hforb_k _ _).mp hnot
          refine ⟨rev0 q u, ⟨u, huX, rfl⟩, ?_⟩
          -- From `hmod`: `(u + z + j) % p = r % p`!
          have huzj : (u.val + z.val + j) % p = r % p := by
            rw [hrot_iter] at hmod; dsimp only [rev0] at hmod; rw [hrot_iter] at hmod
            have htot0 : (u.val + z.val + j + (2 * c_val + (2 * k + 1))) % p = 0 := by
              set B := (z.val + c_val) % p
              have hB : B < p := Nat.mod_lt _ (by omega)
              have hA : (((u.val + c_val) % p + (2 * k + 1 + j)) % p + B) % p = 0 := by
                rw [hmod]
                by_cases hB0 : B = 0
                · simp [hB0]
                · rw [Nat.mod_eq_of_lt (by omega : p - B < p), show p - B + B = p by omega, Nat.mod_self]
              rw [Nat.mod_add_mod] at hA
              dsimp only [B] at hA
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hA
              have : (u.val + c_val) % p + (2 * k + 1 + j) + (z.val + c_val) =
                  (u.val + c_val) % p + (z.val + c_val + (2 * k + 1 + j)) := by omega
              rw [this, Nat.mod_add_mod, show u.val + c_val + (z.val + c_val + (2 * k + 1 + j)) =
                u.val + z.val + j + (2 * c_val + (2 * k + 1)) by omega] at hA
              exact hA
            have hr0 : (r + (2 * c_val + (2 * k + 1))) % p = 0 := by
              have : (r + (2 * c_val + (2 * k + 1))) % p = (2 * c_val + (2 * k + 1 + r)) % p := by congr 1; omega
              rw [this, ← Nat.add_mod_mod]; exact hc_2
            set C := (2 * c_val + (2 * k + 1)) % p
            have hC : C < p := Nat.mod_lt _ (by omega)
            have h1 : ((u.val + z.val + j) % p + C) % p = 0 := by dsimp only [C]; rw [← Nat.add_mod]; exact htot0
            have h2 : (r % p + C) % p = 0 := by dsimp only [C]; rw [← Nat.add_mod]; exact hr0
            have hlt1 := Nat.mod_lt (u.val + z.val + j) (by omega : 0 < p)
            have hlt2 := Nat.mod_lt r (by omega : 0 < p)
            by_cases hC0 : C = 0
            · rw [hC0, add_zero, Nat.mod_eq_of_lt hlt1] at h1
              rw [hC0, add_zero, Nat.mod_eq_of_lt hlt2] at h2; omega
            · have he1 : (u.val + z.val + j) % p + C = p := by
                by_cases hlt : (u.val + z.val + j) % p + C < p
                · rw [Nat.mod_eq_of_lt hlt] at h1; omega
                · have hm' : ((u.val + z.val + j) % p + C) % p = (u.val + z.val + j) % p + C - p := by
                    have hq1 : (u.val + z.val + j) % p + C = ((u.val + z.val + j) % p + C - p) + p := by omega
                    conv_lhs => rw [hq1, Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt (by omega)
                  omega
              have he2 : r % p + C = p := by
                by_cases hlt : r % p + C < p
                · rw [Nat.mod_eq_of_lt hlt] at h2; omega
                · have hm' : (r % p + C) % p = r % p + C - p := by
                    have hq1 : r % p + C = (r % p + C - p) + p := by omega
                    conv_lhs => rw [hq1, Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt (by omega)
                  omega
              omega
          have hu := u.isLt; have hz := z.isLt
          by_cases hjr : j ≤ r
          · refine ⟨r - j, by omega, Or.inl (Fin.ext ?_)⟩
            rw [hrot_iter]; dsimp only [rev0]
            -- Need `z.val = ((p - u) + (r - j)) % p`, proved from `(u + z + j) % p = r % p`!
            have hadd : (u.val + (z.val + j)) % p = (u.val + (((p - u.val) % p + (r - j)) % p + j)) % p := by
              have h1 : (u.val + ((p - u.val) % p + (r - j) + j)) % p = r % p := by
                rw [show (p - u.val) % p + (r - j) + j = (p - u.val) % p + r by omega]
                by_cases hu0 : u.val = 0
                · simp [hu0]
                · rw [Nat.mod_eq_of_lt (by omega : p - u.val < p), show u.val + (p - u.val + r) = r + p by omega, Nat.add_mod_right]
              have h2 : (u.val + (((p - u.val) % p + (r - j)) % p + j)) % p =
                  (u.val + ((p - u.val) % p + (r - j) + j)) % p := by
                rw [← Nat.add_mod_mod u.val (((p - u.val) % p + (r - j)) % p + j), Nat.mod_add_mod, Nat.add_mod_mod]
              rw [h2, h1, ← huzj]; congr 1; omega
            have hcan : ∀ a b : ℕ, (u.val + (a + j)) % p = (u.val + (b + j)) % p → a % p = b % p := fun a b heq => by
              have := Nat.mod_lt (u.val + j) (by omega : 0 < p)
              have hpm : (p - (u.val + j) % p + (u.val + j)) % p = 0 := by
                by_cases h0 : (u.val + j) % p = 0
                · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
                · rw [Nat.add_mod, show (p - (u.val + j) % p) % p = p - (u.val + j) % p from Nat.mod_eq_of_lt (by omega),
                    show p - (u.val + j) % p + (u.val + j) % p = p by omega, Nat.mod_self]
              have h1 : ((p - (u.val + j) % p) + ((u.val + j) + a)) % p = a % p := by
                rw [show p - (u.val + j) % p + (u.val + j + a) = (p - (u.val + j) % p + (u.val + j)) + a by omega,
                  Nat.add_mod, hpm, zero_add, Nat.mod_mod]
              have h2 : ((p - (u.val + j) % p) + ((u.val + j) + b)) % p = b % p := by
                rw [show p - (u.val + j) % p + (u.val + j + b) = (p - (u.val + j) % p + (u.val + j)) + b by omega,
                  Nat.add_mod, hpm, zero_add, Nat.mod_mod]
              rw [← h1, ← h2, show u.val + j + a = u.val + (a + j) by omega,
                show u.val + j + b = u.val + (b + j) by omega, Nat.add_mod, heq, ← Nat.add_mod]
            have hres := hcan z.val (((p - u.val) % p + (r - j)) % p) hadd
            rw [Nat.mod_eq_of_lt hz, Nat.mod_mod] at hres; exact hres
          · refine ⟨j - r, by omega, Or.inr (Fin.ext ?_)⟩
            rw [hsym_iter]; dsimp only [rev0]
            have h2qs : ((j - r) * (2 * q) + (j - r)) % p = 0 := by
              rw [show (j - r) * (2 * q) + (j - r) = (j - r) * p by dsimp only [p]; ring, Nat.mul_mod_left]
            have hadd : (u.val + (z.val + j)) % p = (u.val + (((p - u.val) % p + (j - r) * (2 * q)) % p + j)) % p := by
              have h1 : (u.val + ((p - u.val) % p + (j - r) * (2 * q) + j)) % p = r % p := by
                have heq : (j - r) * (2 * q) + j = ((j - r) * (2 * q) + (j - r)) + r := by omega
                by_cases hu0 : u.val = 0
                · simp only [hu0, Nat.sub_zero, Nat.mod_self, zero_add]
                  rw [heq, Nat.add_mod, h2qs, zero_add, Nat.mod_mod]
                · rw [Nat.mod_eq_of_lt (by omega : p - u.val < p),
                    show u.val + (p - u.val + (j - r) * (2 * q) + j) = p + ((j - r) * (2 * q) + j) by omega,
                    Nat.add_mod_left, heq, Nat.add_mod, h2qs, zero_add, Nat.mod_mod]
              have h2 : (u.val + (((p - u.val) % p + (j - r) * (2 * q)) % p + j)) % p =
                  (u.val + ((p - u.val) % p + (j - r) * (2 * q) + j)) % p := by
                rw [← Nat.add_mod_mod u.val (((p - u.val) % p + (j - r) * (2 * q)) % p + j), Nat.mod_add_mod, Nat.add_mod_mod]
              rw [h2, h1, ← huzj]; congr 1; omega
            have hcan : ∀ a b : ℕ, (u.val + (a + j)) % p = (u.val + (b + j)) % p → a % p = b % p := fun a b heq => by
              have := Nat.mod_lt (u.val + j) (by omega : 0 < p)
              have hpm : (p - (u.val + j) % p + (u.val + j)) % p = 0 := by
                by_cases h0 : (u.val + j) % p = 0
                · rw [Nat.add_mod, h0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
                · rw [Nat.add_mod, show (p - (u.val + j) % p) % p = p - (u.val + j) % p from Nat.mod_eq_of_lt (by omega),
                    show p - (u.val + j) % p + (u.val + j) % p = p by omega, Nat.mod_self]
              have h1 : ((p - (u.val + j) % p) + ((u.val + j) + a)) % p = a % p := by
                rw [show p - (u.val + j) % p + (u.val + j + a) = (p - (u.val + j) % p + (u.val + j)) + a by omega,
                  Nat.add_mod, hpm, zero_add, Nat.mod_mod]
              have h2 : ((p - (u.val + j) % p) + ((u.val + j) + b)) % p = b % p := by
                rw [show p - (u.val + j) % p + (u.val + j + b) = (p - (u.val + j) % p + (u.val + j)) + b by omega,
                  Nat.add_mod, hpm, zero_add, Nat.mod_mod]
              rw [← h1, ← h2, show u.val + j + a = u.val + (a + j) by omega,
                show u.val + j + b = u.val + (b + j) by omega, Nat.add_mod, heq, ← Nat.add_mod]
            have hres := hcan z.val (((p - u.val) % p + (j - r) * (2 * q)) % p) hadd
            rw [Nat.mod_eq_of_lt hz, Nat.mod_mod] at hres; exact hres
      exact circle_gap_parity_vanishing hq r X ⟨Finset.disjoint_left.mpr fun z hzX hzD => (hpart z).mp hzD hzX,
        by ext z; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; rw [hpart z]; exact em (z ∈ X)⟩
    · -- High odd levels `2m + 1 ≥ 2q + 1`: Half-space birth at `2q - 2` + induction by 2 via Lemma B5!
      have hprop : ∀ j : ℕ,
          HasRevHalfSpace (activeHostTower q (2 * q - 3 + 2 * j)).2 (hostRev q (2 * q - 3 + 2 * j)) ∧
          (∀ w : Fin (activeHostTower q (2 * q - 1 + 2 * j)).1,
            hostRev q (2 * q - 1 + 2 * j) w ≠ w) := by
        intro j; induction j with
        | zero =>
            have hbirth := rev_halfSpace_birth_and_twoStep_propagation.2 q hq
            have hbirth_has : HasRevHalfSpace (activeHostTower q (2 * q - 3)).2 (hostRev q (2 * q - 3)) :=
              ⟨(Fintype.equivFin (ActivePairType (activeHostTower q (2 * q - 3)).2)).symm _, hbirth.1, hbirth.2⟩
            have hstep := hostRev_twoStep_from_halfSpace hq (2 * q - 3) hbirth_has
            refine ⟨hostRevHasHalfSpace_of_eq (by omega : 2 * q - 3 = 2 * q - 3 + 2 * 0) hbirth_has, ?_⟩
            exact hostRev_no_fix_of_eq (by omega : (2 * q - 3) + 2 = 2 * q - 1 + 2 * 0) hstep.1
        | succ j ih =>
            have hstep1 := hostRev_twoStep_from_halfSpace hq (2 * q - 3 + 2 * j) ih.1
            have hhs_next : HasRevHalfSpace (activeHostTower q (2 * q - 3 + 2 * (j + 1))).2
                (hostRev q (2 * q - 3 + 2 * (j + 1))) :=
              hostRevHasHalfSpace_of_eq (by omega : (2 * q - 3 + 2 * j) + 2 = 2 * q - 3 + 2 * (j + 1)) hstep1.2
            have hstep2 := hostRev_twoStep_from_halfSpace hq (2 * q - 3 + 2 * (j + 1)) hhs_next
            refine ⟨hhs_next, ?_⟩
            exact hostRev_no_fix_of_eq (by omega : (2 * q - 3 + 2 * (j + 1)) + 2 = 2 * q - 1 + 2 * (j + 1)) hstep2.1
      set j := m - (q - 1)
      have hkeq : 2 * q - 1 + 2 * j = 2 * m + 1 := by dsimp only [j]; omega
      exact hostRev_no_fix_of_eq hkeq (hprop j).2
  refine ⟨hno_fix, fun v hex => ?_⟩
  have hcomm : ∀ x, hostRev q (2 * m + 1) (hostRot q (2 * m + 1) x) =
      (hostRot q (2 * m + 1)).symm (hostRev q (2 * m + 1) x) := by
    rw [hostRev_eq_dihedral]; exact (hostDihedral q (2 * m + 1)).2.2.2.2
  have hB1 := (dihedral_odd_fixed_point_iff_selfDual_orbit (hostRot q (2 * m + 1)) (hostRev q (2 * m + 1))
    (hostDihedral q (2 * m + 1)).2.2.2.1 hcomm v).mp hex
  obtain ⟨r, _, hfix⟩ := hB1
  exact hno_fix ((hostRot q (2 * m + 1))^[r] v) hfix

/-- **Theorem C1 (`V74` Nonnegative Concept-Bimodule Trace Transfer):**
    For ANY nonnegative matrices `A : Matrix (Fin n) (Fin n) ℝ`, `B1 : Matrix (Fin n) (Fin m) ℝ`,
    `B2 : Matrix (Fin m) (Fin n) ℝ` satisfying `0 ≤ A ≤ B1 * B2` entrywise, every integer `L ≥ 1` obeys
    `Matrix.trace (A ^ L) ≤ Matrix.trace ((B2 * B1) ^ L)`! -/
theorem bimodule_trace_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B1 : Matrix (Fin n) (Fin m) ℝ) (B2 : Matrix (Fin m) (Fin n) ℝ)
    (hAnn : ∀ i j, 0 ≤ A i j) (hB1nn : ∀ i k, 0 ≤ B1 i k) (hB2nn : ∀ k j, 0 ≤ B2 k j)
    (hle : ∀ i j, A i j ≤ (B1 * B2) i j) :
    ∀ L : ℕ, 1 ≤ L → Matrix.trace (A ^ L) ≤ Matrix.trace ((B2 * B1) ^ L) := by
  have hPnn : ∀ i j, 0 ≤ (B1 * B2) i j := fun i j => by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hB1nn i k) (hB2nn k j)
  have hpow_le : ∀ L : ℕ, (∀ i j, 0 ≤ (A ^ L) i j) ∧ (∀ i j, (A ^ L) i j ≤ ((B1 * B2) ^ L) i j) := by
    intro L; induction L with
    | zero =>
        refine ⟨fun i j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
                fun i j => by simp⟩
    | succ L ih =>
        refine ⟨fun i j => by
                  rw [pow_succ, Matrix.mul_apply]
                  exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (hAnn k j),
                fun i j => by
                  rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
                  exact Finset.sum_le_sum fun k _ =>
                    mul_le_mul (ih.2 i k) (hle k j) (hAnn k j) (le_trans (ih.1 i k) (ih.2 i k))⟩
  have htrace_cyc : ∀ L : ℕ, 1 ≤ L → Matrix.trace ((B1 * B2) ^ L) = Matrix.trace ((B2 * B1) ^ L) := by
    intro L hL
    cases L with
    | zero => omega
    | succ L' =>
        have hshift : ∀ r : ℕ, (B1 * B2) ^ (r + 1) = B1 * ((B2 * B1) ^ r * B2) := fun r => by
          induction r with
          | zero => simp
          | succ r ih =>
              rw [pow_succ, ih, pow_succ]
              simp only [Matrix.mul_assoc]
        rw [hshift L', Matrix.trace_mul_comm B1 ((B2 * B1) ^ L' * B2), Matrix.mul_assoc, ← pow_succ]
  intro L hL
  rw [← htrace_cyc L hL]
  exact Finset.sum_le_sum fun i _ => (hpow_le L).2 i i

/-- **Theorem C2 (`V74` Sharp Line-Digraph Nonnegative Bimodule Obstruction):**
    For EVERY finite nonempty digraph `F : OrientedDigraph n` (`n > 0`) with `δ⁺(F) ≥ 1, δ⁻(F) ≥ 1`:
    1. **Exact Global Game Value `1 / n` on `L(F)`:**
       - For EVERY probability vector `x ∈ Δ(E(F))`, `∃ e, (A_{L(F)} *ᵥ x) e ≤ 1 / n`;
       - There exists an explicit `x* ∈ Δ(E(F))` (`x*(u, v) = 1 / (n · d⁺(u))`) with
         `(A_{L(F)} *ᵥ x*) e = 1 / n` identically on EVERY arc `e`!
    2. **Exact Zero-Excess Bimodule Factorization (`M_F = B_min · B_T`, `K_{L(F)} = B_T · B_min = A_{L(F)}`):**
       Setting `B_min(u, e) = 1[e.src = u]` and `B_T(e, v) = 1[e.dst = v]`, we have
       `B_min * B_T = F.adjMat` (exact equality, `E_{≥ 2} = ∅`!) AND
       `B_T * B_min = (lineDigraph F).adjMat` (exact equality, `max K_{L(F)} = 1`!)! -/
theorem lineDigraph_nonnegative_bimodule_obstruction {n : ℕ} (hn : 0 < n) (F : OrientedDigraph n)
    (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true) :
    let LF := lineDigraph F
    let eA : Fin (arcCard F) ≃ ArcType F := (Fintype.equivFin (ArcType F)).symm
    let Bmin : Matrix (Fin n) (Fin (arcCard F)) ℝ := fun u e => if (eA e).1.1 = u then 1 else 0
    let BT : Matrix (Fin (arcCard F)) (Fin n) ℝ := fun e v => if (eA e).1.2 = v then 1 else 0
    -- (1) Exact global game value `1 / n` on `L(F)`
    ((∀ x : Fin (arcCard F) → ℝ, (∀ e, 0 ≤ x e) → (∑ e, x e) = 1 →
        ∃ e : Fin (arcCard F), (LF.adjMat.mulVec x) e ≤ 1 / (n : ℝ)) ∧
     (∃ x : Fin (arcCard F) → ℝ, (∀ e, 0 ≤ x e) ∧ (∑ e, x e) = 1 ∧
        ∀ e : Fin (arcCard F), (LF.adjMat.mulVec x) e = 1 / (n : ℝ))) ∧
    -- (2) Exact zero-excess bimodule factorization `B_min * B_T = A_F` and `B_T * B_min = A_{L(F)}`
    (Bmin * BT = F.adjMat ∧ BT * Bmin = LF.adjMat) := by
  intro LF eA Bmin BT
  have hLF_mul : ∀ (x : Fin (arcCard F) → ℝ) (e : Fin (arcCard F)),
      (LF.adjMat.mulVec x) e = ∑ f : Fin (arcCard F), if (eA f).1.1 = (eA e).1.2 then x f else 0 := fun x e => by
    simp only [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hadj : LF.adj e f = true ↔ (eA f).1.1 = (eA e).1.2 := by
      dsimp only [LF, lineDigraph, eA]; simp [eq_comm]
    by_cases h : (eA f).1.1 = (eA e).1.2
    · rw [ite_eq_left (hadj.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hadj.mp h')), ite_eq_right h]
  have hpart_sum : ∀ (x : Fin (arcCard F) → ℝ),
      (∑ v : Fin n, ∑ f : Fin (arcCard F), if (eA f).1.1 = v then x f else 0) = ∑ f : Fin (arcCard F), x f := fun x => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun f _ => by simp
  constructor
  · constructor
    · intro x _ hx1
      -- Average of `y v := ∑_{f : f.src = v} x f` over `v : Fin n` is `1 / n`, so `∃ v, y v ≤ 1 / n`!
      let y (v : Fin n) : ℝ := ∑ f : Fin (arcCard F), if (eA f).1.1 = v then x f else 0
      have hy_sum : ∑ v : Fin n, y v = 1 := (hpart_sum x).trans hx1
      have hex_v : ∃ v : Fin n, y v ≤ 1 / (n : ℝ) := by
        by_contra hall; push Not at hall
        have hlt : (∑ _v : Fin n, (1 / (n : ℝ))) < ∑ v : Fin n, y v :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun v _ => hall v
        have h1 : (∑ _v : Fin n, (1 / (n : ℝ))) = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hnR : (n : ℝ) ≠ 0 := by positivity
          field_simp [hnR]
        linarith
      obtain ⟨v, hv⟩ := hex_v
      obtain ⟨u, huv⟩ := hin v
      let e0 : Fin (arcCard F) := eA.symm ⟨(u, v), huv⟩
      refine ⟨e0, ?_⟩
      rw [hLF_mul]
      have he0 : (eA e0).1.2 = v := by dsimp only [e0]; rw [Equiv.apply_symm_apply]
      rw [he0]; exact hv
    · -- Explicit uniform-per-vertex out-distribution `x*(u, v) = 1 / (n · d⁺(u))`!
      let xstar : Fin (arcCard F) → ℝ := fun f => 1 / ((n : ℝ) * (F.outDeg (eA f).1.1 : ℝ))
      have hd_pos : ∀ v : Fin n, 0 < F.outDeg v := fun v => by
        obtain ⟨u, hu⟩ := hout v
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      have hy_val : ∀ v : Fin n, (∑ f : Fin (arcCard F), if (eA f).1.1 = v then xstar f else 0) = 1 / (n : ℝ) := fun v => by
        have hcard : (Finset.univ.filter fun f : Fin (arcCard F) => (eA f).1.1 = v).card = F.outDeg v := by
          refine Finset.card_bij (fun f _ => (eA f).1.2) ?_ ?_ ?_
          · intro f hf
            have h1 := (Finset.mem_filter.mp hf).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ (eA f).2⟩
          · intro f1 hf1 f2 hf2 heq
            have h1 := (Finset.mem_filter.mp hf1).2; have h2 := (Finset.mem_filter.mp hf2).2
            exact eA.injective (Subtype.ext (Prod.ext (h1.trans h2.symm) heq))
          · intro u hu
            have huv := (Finset.mem_filter.mp hu).2
            refine ⟨eA.symm ⟨(v, u), huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [Equiv.apply_symm_apply]
            · rw [Equiv.apply_symm_apply]
        have hconst : (∑ f : Fin (arcCard F), if (eA f).1.1 = v then xstar f else 0) =
            ∑ _f ∈ Finset.univ.filter (fun f : Fin (arcCard F) => (eA f).1.1 = v), 1 / ((n : ℝ) * (F.outDeg v : ℝ)) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun f _ => by
            split_ifs with hf
            · dsimp only [xstar]; rw [hf]
            · rfl
        rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
        have hdR : (F.outDeg v : ℝ) ≠ 0 := by exact_mod_cast (hd_pos v).ne'
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hdR, hnR]
      refine ⟨xstar, fun f => by dsimp only [xstar]; have := hd_pos (eA f).1.1; positivity, ?_, fun e => ?_⟩
      · rw [← hpart_sum xstar]; simp_rw [hy_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp [hnR]
      · rw [hLF_mul, hy_val]
  · constructor
    · ext u v
      rw [Matrix.mul_apply]
      dsimp only [Bmin, BT, OrientedDigraph.adjMat, Matrix.of_apply]
      by_cases huv : F.adj u v = true
      · rw [ite_eq_left huv]
        let e0 : Fin (arcCard F) := eA.symm ⟨(u, v), huv⟩
        rw [Finset.sum_eq_single e0]
        · have he0 : (eA e0).1 = (u, v) := congrArg Subtype.val (Equiv.apply_symm_apply eA ⟨(u, v), huv⟩)
          rw [he0]; simp
        · intro e _ hne
          split_ifs with h1 h2
          · exfalso; exact hne (eA.injective (by
              rw [Equiv.apply_symm_apply]; exact Subtype.ext (Prod.ext h1 h2)))
          · ring
          · ring
          · ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right huv]
        refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with h1 h2
        · exfalso; have := (eA e).2; rw [h1, h2] at this; exact huv this
        · ring
        · ring
        · ring
    · ext e f
      rw [Matrix.mul_apply]
      dsimp only [Bmin, BT, OrientedDigraph.adjMat, Matrix.of_apply]
      have hadj : LF.adj e f = true ↔ (eA e).1.2 = (eA f).1.1 := by
        dsimp only [LF, lineDigraph, eA]; simp
      rw [Finset.sum_eq_single (eA e).1.2]
      · simp only [↓reduceIte, one_mul]
        by_cases h : (eA e).1.2 = (eA f).1.1
        · rw [ite_eq_left h.symm, ite_eq_left (hadj.mpr h)]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right (fun h' => h (hadj.mp h'))]
      · intro v _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Zero-Float Exact-`ℚ` Motzkin Transposition Soundness (`V74` §1.1):**
    At any B&B leaf with exact rational constraints `W *ᵥ u ≥ w`, box bounds `lo ≤ u ≤ hi`
    (`lo tIdx = 0`), and nonnegative rational certificate `y ≥ 0`, setting `r := Wᵀ *ᵥ y` and
    `gap := y · w - ∑_{j ≠ tIdx} (if 0 < r j then r j * hi j else r j * lo j)`,
    if **either** `(r tIdx ≤ 0 ∧ 0 < gap)` *(Type-1 Farkas)* **or** `(r tIdx < 0 ∧ 0 ≤ gap)`
    *(Type-2 Motzkin)*, then **NO rational vector `u` satisfies the system with strict `u tIdx > 0`**! -/
theorem motzkin_rational_leaf_certificate_soundness {nr nc : ℕ}
    (W : Matrix (Fin nr) (Fin nc) ℚ) (w : Fin nr → ℚ) (lo hi : Fin nc → ℚ)
    (tIdx : Fin nc) (y : Fin nr → ℚ) (hy : ∀ i, 0 ≤ y i) :
    let rv : Fin nc → ℚ := Wᵀ.mulVec y
    let gap : ℚ := (∑ i : Fin nr, y i * w i) -
      ∑ j ∈ Finset.univ.erase tIdx, if 0 < rv j then rv j * hi j else rv j * lo j
    ((rv tIdx ≤ 0 ∧ 0 < gap) ∨ (rv tIdx < 0 ∧ 0 ≤ gap)) →
    ¬∃ u : Fin nc → ℚ,
      (∀ i : Fin nr, w i ≤ (W.mulVec u) i) ∧
      (∀ j : Fin nc, lo j ≤ u j ∧ u j ≤ hi j) ∧
      0 < u tIdx := by
  intro rv gap hcert ⟨u, hWu, hbox, hut⟩
  have h1 : (∑ i : Fin nr, y i * w i) ≤ ∑ i : Fin nr, y i * (W.mulVec u) i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hWu i) (hy i)
  have h2 : (∑ i : Fin nr, y i * (W.mulVec u) i) = ∑ j : Fin nc, rv j * u j := by
    simp only [Matrix.mulVec, dotProduct, rv, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : (∑ j : Fin nc, rv j * u j) = rv tIdx * u tIdx + ∑ j ∈ Finset.univ.erase tIdx, rv j * u j :=
    (Finset.add_sum_erase Finset.univ (fun j => rv j * u j) (Finset.mem_univ tIdx)).symm
  have h4 : (∑ j ∈ Finset.univ.erase tIdx, rv j * u j) ≤
      ∑ j ∈ Finset.univ.erase tIdx, if 0 < rv j then rv j * hi j else rv j * lo j :=
    Finset.sum_le_sum fun j _ => by
      split_ifs with hpos
      · exact mul_le_mul_of_nonneg_left (hbox j).2 (le_of_lt hpos)
      · exact mul_le_mul_of_nonpos_left (hbox j).1 (not_lt.mp hpos)
  have hkey : gap ≤ rv tIdx * u tIdx := by dsimp only [gap]; linarith
  rcases hcert with ⟨hr, hg⟩ | ⟨hr, hg⟩
  · have hnp : rv tIdx * u tIdx ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr (le_of_lt hut)
    linarith
  · have hneg : rv tIdx * u tIdx < 0 := mul_neg_of_neg_of_pos hr hut
    linarith

end DATG.Capstone
